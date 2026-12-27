//! Easy local web UI for non-programmers (`symbol-engine ui`).
//!
//! Mohamed's order (2026-12-18): easy download, connect your own
//! API key (remote provider or local model endpoint), enter the
//! model inside the program, see the conversation/context with the
//! program, watch the score live during the run, and get a final
//! report (strength range, weakness range, score per test/track).
//! The terminal CLI stays for experts; this is an added door, the
//! headline ruler is unchanged.
//!
//! Security invariants:
//! * The API key lives only in process memory for the session. It
//!   is never written to disk, never logged, never echoed back to
//!   the browser (status reports only `key_present: bool`), and
//!   never placed in a child-process argument list: the provider
//!   call goes through `curl -K -`, whose config (including the
//!   Authorization header) is fed on stdin.
//! * The server binds 127.0.0.1 by default. Binding elsewhere is
//!   an explicit `--host` choice and is warned about, because the
//!   UI can spend the connected key.
//! * Every process start mints a fresh random UI token. The
//!   printed/opened URL carries it once (`?t=...`); the page then
//!   sends it as `X-Mizan-Token` on every API call, and the
//!   server rejects page/API requests without it. The token is
//!   never in status/report JSON. It stops other local processes,
//!   LAN neighbours and websites from driving the UI; it does not
//!   protect against someone who can read the printed URL or the
//!   process memory (same-user malware is out of scope).
//! * A running measurement can be cancelled (`POST
//!   /api/run/cancel`, naming the run id): no further provider
//!   calls are made and an in-flight provider call is killed.
//!   Disconnecting also cancels, so dropping the key really stops
//!   spending it. Cancelled runs keep their completed rows and
//!   are labelled cancelled; unrun tasks are no-data, never
//!   failures.
//! * Std only, like the rest of the engine: hand-rolled HTTP/1.1,
//!   embedded HTML/CSS/JS, no external crates, no CDN assets.
//!   HTTPS provider calls use the system `curl` (present on
//!   Windows 10+, macOS and mainstream Linux); local
//!   OpenAI-compatible endpoints (Ollama, LM Studio, llama.cpp)
//!   work the same way, with the key optional.
//!
//! Provider detection: the page may send a key and/or a site URL
//! to `/api/detect`; only the key prefix shape is inspected, the
//! key is not stored by detection, not logged, and never echoed.
//! `/api/models` lists models from the provider's OpenAI-compatible
//! `/models` endpoint and classifies free/paid from pricing fields
//! when present (unknown pricing is labelled unknown, never guessed
//! as free). Any OpenAI-compatible base URL + key works manually
//! when detection is unsure.
//!
//! Scoring in the UI run: verdict 1 iff the reply rows exactly
//! equal the proven ideal rows of the generated task; content
//! error is the mismatched-cell fraction against that ideal.
//! This is the same fixed verdict core; the full CLI `score`
//! path (rule/form diagnostics) is unchanged for experts.

use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::Duration;

use crate::battery::{generate_battery, BatteryProfile};
use crate::custom::JsonValue;
use crate::diagnostic::profile_json;
use crate::error_patterns::{
    attack_report_json, attack_rounds_json, escalation_input_guard, full_comparison_json,
    parse_attack_rounds, parse_pattern_observations, EscalationState,
};
use crate::extension::Registry;
use crate::json_str;
use crate::manual_tests::manual_from_json;
use crate::thinking_trace::{space_from_json, trace_from_json};

/// One connected model session. The key is memory-only.
#[derive(Clone, Default)]
struct Session {
    base_url: String,
    model: String,
    api_key: String,
    demo: bool,
}

/// One scored task in a run (also the transcript entry).
#[derive(Clone)]
struct TaskResult {
    family: String,
    size: usize,
    prompt: String,
    reply: String,
    verdict: f64,
    content_error: f64,
    provider_error: Option<String>,
}

impl TaskResult {
    /// Measured rows, the one validity contract: no provider
    /// error, verdict exactly 0 or 1 (the binary fixed-ruler
    /// verdict — 0.5, -1, 2 and NaN/inf are all invalid), and
    /// content error finite in [0, 1]. Verdict 1 with content
    /// error above 0 is invalid too: both producers guarantee
    /// it cannot happen (`score_reply` gives 1 only when
    /// exact; the extension registry rejects verdict 1 below
    /// content score 1), so seeing it means the scorer broke.
    /// Verdict 0 with content error 0 stays measured:
    /// content-perfect form slips are legitimate model
    /// results, explicitly allowed by the registry.
    /// Invariant: completed = scored + provider_errors
    /// + engine_errors.
    fn is_scored(&self) -> bool {
        self.provider_error.is_none()
            && (self.verdict == 0.0 || self.verdict == 1.0)
            && self.content_error.is_finite()
            && (0.0..=1.0).contains(&self.content_error)
            && !(self.verdict == 1.0 && self.content_error > 0.0)
    }
    /// An invalid verdict/content pair from an upstream
    /// scorer is an engine error, not a model result: the
    /// task was not measured. It is excluded from every
    /// scored denominator, mean, range and profile and
    /// counted in its own `engine_errors` count — never a
    /// model failure (which would penalize the model for an
    /// engine error) and never a success. A row already
    /// carrying a provider error stays in that bucket only,
    /// never double-counted, whatever values it carries.
    fn is_engine_error(&self) -> bool {
        self.provider_error.is_none() && !self.is_scored()
    }
}

/// Live run state, polled by the page while tasks execute.
#[derive(Default)]
struct RunState {
    running: bool,
    done: bool,
    /// Monotonic id of this run (0 = no run yet). Cancel must
    /// name it, so a stale page cannot cancel a newer run.
    run_id: u64,
    /// Operator cancelled this run: completed rows stand, the
    /// rest never ran (no-data, not failures).
    cancelled: bool,
    total: usize,
    results: Vec<TaskResult>,
    error: Option<String>,
    /// Run identity, exactly as chosen when the run started
    /// (preset, requested count before clamping, seed_start).
    /// Printed in the final report so two runs with different
    /// task sets are visibly not the same ruler. `None` until
    /// a run starts — reported as null (no data), never
    /// invented. Shown to the operator only, never to the
    /// tested model.
    preset: Option<String>,
    requested_count: Option<usize>,
    seed_start: Option<u64>,
}

impl RunState {
    fn strict(&self) -> usize {
        // Scored verdict-1 rows only: an engine-error or
        // provider-error row carrying verdict 1 is not a
        // measured success.
        self.results
            .iter()
            .filter(|r| r.is_scored() && r.verdict == 1.0)
            .count()
    }
    fn provider_errors(&self) -> usize {
        self.results
            .iter()
            .filter(|r| r.provider_error.is_some())
            .count()
    }
    fn engine_errors(&self) -> usize {
        self.results.iter().filter(|r| r.is_engine_error()).count()
    }
    /// Per-family (strict, scored total, mean content error,
    /// provider errors, engine errors). A family whose tasks
    /// all failed at the provider or the engine stays present
    /// with total 0 and a null mean (no data), never silently
    /// absent and never zero error.
    fn per_family(&self) -> BTreeMap<String, (usize, usize, Option<f64>, usize, usize)> {
        // (strict, scored total, content-error sum, provider
        // errors, engine errors). Every scored row carries a
        // valid content error by contract, so the family mean
        // is over exactly the scored total — no separate
        // finite-only denominator. Provider/engine rows enter
        // neither the total nor the mean.
        let mut map: BTreeMap<String, (usize, usize, f64, usize, usize)> = BTreeMap::new();
        for r in &self.results {
            let e = map.entry(r.family.clone()).or_default();
            if r.provider_error.is_some() {
                e.3 += 1;
                continue;
            }
            if r.is_engine_error() {
                e.4 += 1;
                continue;
            }
            e.1 += 1;
            if r.verdict == 1.0 {
                e.0 += 1;
            }
            e.2 += r.content_error;
        }
        map.into_iter()
            .map(|(f, (s, t, sum, pe, ee))| (f, (s, t, (t > 0).then_some(sum / t as f64), pe, ee)))
            .collect()
    }
    fn to_json(&self) -> String {
        let scored = self.results.iter().filter(|r| r.is_scored()).count();
        // No scored tasks = no data (null), never a perfect
        // 0.0000 mean content error. Every scored row carries
        // a valid content error by contract, so the mean is
        // over exactly the scored denominator; provider/engine
        // rows contribute no error at all.
        let mean_err: Option<f64> = (scored > 0).then(|| {
            self.results
                .iter()
                .filter(|r| r.is_scored())
                .map(|r| r.content_error)
                .sum::<f64>()
                / scored as f64
        });
        let fmt_opt = |x: Option<f64>| match x {
            Some(v) if v.is_finite() => format!("{v:.4}"),
            _ => "null".to_string(),
        };
        let fams: Vec<String> = self
            .per_family()
            .iter()
            .map(|(f, (s, t, e, pe, ee))| {
                format!(
                    "{{\"family\":{},\"strict\":{},\"total\":{},\"mean_content_error\":{},\"provider_errors\":{},\"engine_errors\":{}}}",
                    json_str(f),
                    s,
                    t,
                    fmt_opt(*e),
                    pe,
                    ee
                )
            })
            .collect();
        // Strength range = families at/above half strict; weakness
        // range = families below half (only families with data).
        let (mut strong, mut weak) = (Vec::new(), Vec::new());
        for (f, (s, t, _, _, _)) in self.per_family() {
            if t > 0 && (s as f64) >= 0.5 * t as f64 {
                strong.push(json_str(&f));
            } else if t > 0 {
                weak.push(json_str(&f));
            }
        }
        let transcript: Vec<String> = self
            .results
            .iter()
            .map(|r| {
                // Provider-error and engine-error (invalid
                // verdict/content pair) rows carry no verdict
                // or content error: null, never a fabricated
                // 0 / 1.0 model failure and never the invalid
                // values themselves. The reply itself is kept.
                // A scored row's pair is valid by contract, so
                // it prints as-is (never a bare NaN/inf token).
                let (verdict, content_error) = if !r.is_scored() {
                    ("null".to_string(), "null".to_string())
                } else {
                    (r.verdict.to_string(), format!("{:.4}", r.content_error))
                };
                format!(
                    "{{\"family\":{},\"size\":{},\"prompt\":{},\"reply\":{},\"verdict\":{},\"content_error\":{},\"provider_error\":{}}}",
                    json_str(&r.family),
                    r.size,
                    json_str(&r.prompt),
                    json_str(&r.reply),
                    verdict,
                    content_error,
                    r.provider_error
                        .as_deref()
                        .map(json_str)
                        .unwrap_or_else(|| "null".into())
                )
            })
            .collect();
        // Weakness profile from the diagnostic module (separate
        // from the headline score, as everywhere in the engine).
        let obs: Vec<String> = self
            .results
            .iter()
            .filter(|r| r.is_scored() && r.family != "relational-rules")
            .map(|r| {
                let level = match r.size {
                    0..=17 => 4,
                    18..=25 => 8,
                    26..=33 => 12,
                    34..=41 => 16,
                    _ => 20,
                };
                format!(
                    "spatial:size:{}:{}",
                    level,
                    if r.verdict == 1.0 { 1 } else { 0 }
                )
            })
            .collect();
        let profile = if obs.is_empty() {
            "null".to_string()
        } else {
            match crate::diagnostic::parse_observations(&obs.join(",")) {
                Ok(rows) => profile_json(&rows),
                Err(_) => "null".to_string(),
            }
        };
        let preset_json = self
            .preset
            .as_deref()
            .map(json_str)
            .unwrap_or_else(|| "null".into());
        let requested_json = self
            .requested_count
            .map(|n| n.to_string())
            .unwrap_or_else(|| "null".into());
        let seed_json = self
            .seed_start
            .map(|n| n.to_string())
            .unwrap_or_else(|| "null".into());
        format!(
            "{{\"running\":{},\"done\":{},\"run_id\":{},\"cancelled\":{},\"preset\":{},\"requested_count\":{},\"seed_start\":{},\"total\":{},\"completed\":{},\"strict\":{},\"scored\":{},\"provider_errors\":{},\"engine_errors\":{},\"mean_content_error\":{},\"per_family\":[{}],\"strength_range\":[{}],\"weakness_range\":[{}],\"weakness_profile\":{},\"transcript\":[{}],\"error\":{}}}",
            self.running,
            self.done,
            self.run_id,
            self.cancelled,
            preset_json,
            requested_json,
            seed_json,
            self.total,
            self.results.len(),
            self.strict(),
            scored,
            self.provider_errors(),
            self.engine_errors(),
            fmt_opt(mean_err),
            fams.join(","),
            strong.join(","),
            weak.join(","),
            profile,
            transcript.join(","),
            self.error
                .as_deref()
                .map(json_str)
                .unwrap_or_else(|| "null".into())
        )
    }
}

/// Lock a UI mutex, recovering the guard if a previous holder
/// panicked while holding it (poisoned mutex). Without this, one
/// panicking worker thread would brick every later request:
/// each `lock().unwrap()` would panic in turn. The guarded
/// state is plain session/run data, so recovering it is safe;
/// a half-updated run state is still reported as-is, never
/// silently reset to a fabricated clean state.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|e| e.into_inner())
}

struct App {
    session: Mutex<Option<Session>>,
    run: Mutex<RunState>,
    /// Per-process UI token (see module docs). Memory only.
    token: String,
    /// Cancel request for the current run; reset at run start.
    cancel: Arc<AtomicBool>,
    /// Live connection handlers (slow-loris bound).
    active: std::sync::atomic::AtomicUsize,
}

impl App {
    fn new(token: String) -> Self {
        App {
            session: Mutex::new(None),
            run: Mutex::new(RunState::default()),
            token,
            cancel: Arc::new(AtomicBool::new(false)),
            active: std::sync::atomic::AtomicUsize::new(0),
        }
    }
}

/// Fresh 128-bit UI token, hex. OS randomness where std can
/// reach it (`/dev/urandom`); the fallback mixes several
/// OS-seeded `RandomState` hashers with time and pid, so tokens
/// are not guessable from the port, the clock alone, or a
/// previous process.
fn generate_token() -> String {
    let mut bytes = [0u8; 16];
    #[cfg(unix)]
    {
        use std::io::Read as _;
        if let Ok(mut f) = std::fs::File::open("/dev/urandom") {
            if f.read_exact(&mut bytes).is_ok() {
                return bytes.iter().map(|b| format!("{b:02x}")).collect();
            }
        }
    }
    use std::collections::hash_map::RandomState;
    use std::hash::{BuildHasher, Hasher};
    let seed = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0)
        ^ u128::from(std::process::id()) << 64;
    for (i, chunk) in bytes.chunks_mut(8).enumerate() {
        let mut h = RandomState::new().build_hasher();
        h.write_u128(seed ^ (i as u128).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        chunk.copy_from_slice(&h.finish().to_le_bytes()[..chunk.len()]);
    }
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Constant-time token comparison (lengths are not secret).
fn token_matches(given: &str, expected: &str) -> bool {
    let (g, e) = (given.as_bytes(), expected.as_bytes());
    if g.len() != e.len() || e.is_empty() {
        return false;
    }
    g.iter().zip(e).fold(0u8, |acc, (a, b)| acc | (a ^ b)) == 0
}

/// Authorization gate: the page itself needs `?t=<token>` (the
/// printed/opened URL), every API call needs the
/// `X-Mizan-Token` header the page sends. Nothing is served
/// unauthenticated — there is deliberately no open health route,
/// because status/transcript leak the model and the run.
fn request_authorized(head: &str, path: &str, query: &str, token: &str) -> bool {
    if path == "/" {
        // Exactly one t parameter: a duplicated t (wrong then
        // right) was accepted by any() (fuzz round 2).
        let mut seen = query
            .split('&')
            .filter_map(|kv| kv.split_once('='))
            .filter(|(k, _)| *k == "t");
        return match (seen.next(), seen.next()) {
            (Some((_, v)), None) => token_matches(v, token),
            _ => false,
        };
    }
    header_value(head, "x-mizan-token").is_some_and(|v| token_matches(v, token))
}

/// Score a reply against the proven ideal rows: verdict 1 iff
/// exact; content error = mismatched cells / ideal cells.
fn score_reply(ideal_rows: &[String], reply: &str) -> (f64, f64) {
    // Audit 2026-12-20: plain-symbol ideal rows (semantic /
    // compositional, one character per cell, no commas) were
    // tokenised as one token per row, so content error was
    // per-row, not per-cell — one wrong cell in a 41-wide row
    // read as a whole row wrong. Score those cell by cell;
    // verdict stays exact-lines only.
    let plain = !ideal_rows.is_empty()
        && ideal_rows
            .iter()
            .all(|r| !r.contains(',') && !r.contains('=') && !r.contains(char::is_whitespace));
    if plain {
        let ideal: Vec<Vec<char>> = ideal_rows.iter().map(|r| r.chars().collect()).collect();
        let total: usize = ideal.iter().map(|r| r.len()).sum();
        if total == 0 {
            return (0.0, 1.0);
        }
        let got: Vec<Vec<char>> = reply
            .lines()
            .map(|r| r.chars().filter(|c| !c.is_whitespace()).collect::<Vec<_>>())
            .filter(|r: &Vec<char>| !r.is_empty())
            .collect();
        let mut mismatched = 0usize;
        for (i, row) in ideal.iter().enumerate() {
            for (j, cell) in row.iter().enumerate() {
                if got.get(i).and_then(|r| r.get(j)) != Some(cell) {
                    mismatched += 1;
                }
            }
        }
        let extra: usize = got
            .iter()
            .enumerate()
            .map(|(i, row)| {
                row.len()
                    .saturating_sub(ideal.get(i).map_or(0, |r| r.len()))
            })
            .sum();
        // Declared whitespace equivalence (fairness architecture):
        // blank lines / edge whitespace are a form defect only,
        // never a verdict zero when content is exact.
        let exact = reply
            .lines()
            .map(str::trim)
            .filter(|r| !r.is_empty())
            .collect::<Vec<_>>()
            == ideal_rows.iter().map(|r| r.as_str()).collect::<Vec<_>>();
        return (
            if exact { 1.0 } else { 0.0 },
            ((mismatched + extra) as f64 / total as f64).min(1.0),
        );
    }
    let ideal: Vec<Vec<&str>> = ideal_rows
        .iter()
        .map(|r| {
            r.split(|c: char| c.is_whitespace() || c == ',')
                .filter(|t| !t.is_empty())
                .collect()
        })
        .collect();
    let got: Vec<Vec<&str>> = reply
        .lines()
        .map(|r| {
            r.split(|c: char| c.is_whitespace() || c == ',')
                .filter(|t| !t.is_empty())
                .collect::<Vec<_>>()
        })
        .filter(|r: &Vec<&str>| !r.is_empty())
        .collect();
    let total: usize = ideal.iter().map(|r| r.len()).sum();
    if total == 0 {
        return (0.0, 1.0);
    }
    let mut mismatched = 0usize;
    for (i, row) in ideal.iter().enumerate() {
        for (j, cell) in row.iter().enumerate() {
            if got.get(i).and_then(|r| r.get(j)) != Some(cell) {
                mismatched += 1;
            }
        }
    }
    let extra: usize = got
        .iter()
        .enumerate()
        .map(|(i, row)| {
            row.len()
                .saturating_sub(ideal.get(i).map_or(0, |r| r.len()))
        })
        .sum();
    // Verdict form must match the prompt/scorer form (audit
    // 2026-12-20): exactly the ideal number of lines, each line
    // comma-separated into exactly the ideal cell count.
    // Space-separated cells or blank lines keep their content
    // error (0 when the cells are right) but verdict 0, as in
    // `verify_answer`; token trimming matches that parser.
    // Blank lines / edge whitespace: form defect only (declared
    // equivalence); internal separator form still exact.
    let reply_lines: Vec<&str> = reply
        .lines()
        .map(str::trim)
        .filter(|r| !r.is_empty())
        .collect();
    let exact = mismatched == 0
        && extra == 0
        && got.len() == ideal.len()
        && got.iter().zip(&ideal).all(|(g, i)| g.len() == i.len())
        && reply_lines.len() == ideal_rows.len()
        && reply_lines
            .iter()
            .zip(&ideal)
            .all(|(line, row)| line.split(',').count() == row.len());
    (
        if exact { 1.0 } else { 0.0 },
        ((mismatched + extra) as f64 / total as f64).min(1.0),
    )
}

/// Build the chat-completions request body (OpenAI-compatible).
fn chat_body(model: &str, prompt: &str) -> String {
    format!(
        "{{\"model\":{},\"temperature\":0,\"messages\":[{{\"role\":\"user\",\"content\":{}}}]}}",
        json_str(model),
        json_str(prompt)
    )
}

/// Extract assistant text from an OpenAI-compatible response.
fn extract_reply(body: &str) -> Result<String, String> {
    let v = JsonValue::parse(body).map_err(|e| format!("provider returned non-JSON: {e}"))?;
    if let Some(err) = v.get("error") {
        let msg = err
            .get("message")
            .and_then(|m| m.as_str())
            .unwrap_or("provider error");
        return Err(msg.to_string());
    }
    let choices = match v.get("choices") {
        Some(JsonValue::Arr(a)) => a,
        _ => return Err("provider response has no choices".into()),
    };
    let first = choices.first().ok_or("provider returned no choices")?;
    let content = first
        .get("message")
        .and_then(|m| m.get("content"))
        .and_then(|c| c.as_str())
        .ok_or("provider response has no message content")?;
    // Locked attrition rule (2026-12-22 fairness fix, gap 5),
    // decided before data: a provider failure is no-data,
    // never a model zero. Failure = declared failed/error
    // finish_reason, or empty content with no positive usage
    // (the Sol wave-2 shape: 7 rows scored 0, swinging the
    // wave by 3.76pp). An empty reply WITH positive usage is
    // a genuine model answer and scores zero in-denominator.
    let finish = first
        .get("finish_reason")
        .and_then(|f| f.as_str())
        .unwrap_or("");
    if matches!(finish, "failed" | "error" | "provider_error") {
        return Err(format!(
            "provider failure (finish_reason={finish}); no-data, not a model zero"
        ));
    }
    if content.trim().is_empty() {
        let usage_positive = ["completion_tokens", "total_tokens", "output_tokens"]
            .iter()
            .any(|k| {
                matches!(
                    v.get("usage").and_then(|u| u.get(k)),
                    Some(JsonValue::Int(n)) if n.parse::<i64>().unwrap_or(0) > 0
                ) || matches!(
                    v.get("usage").and_then(|u| u.get(k)),
                    Some(JsonValue::Float(n)) if *n > 0.0
                )
            });
        if !usage_positive {
            return Err("provider failure (empty reply, no positive usage); \
                 no-data, not a model zero"
                .into());
        }
    }
    Ok(content.to_string())
}

/// Call the provider through system curl; the key travels only in
/// the stdin config, never in argv, logs, or disk.
/// Provider-call error text when the operator cancelled; the
/// run loop treats it as no-data (task never measured), never
/// as a provider failure row.
const CANCELLED: &str = "cancelled by operator";

fn call_provider(session: &Session, prompt: &str, cancel: &AtomicBool) -> Result<String, String> {
    if session.demo {
        return Ok(".\n.".to_string());
    }
    let url = format!(
        "{}/chat/completions",
        guess_base_url(&session.base_url).trim_end_matches('/')
    );
    let body = provider_http(
        "POST",
        &url,
        &session.api_key,
        Some(&chat_body(&session.model, prompt)),
        Some(cancel),
    )?;
    extract_reply(&body)
}

/// Known provider: display name, OpenAI-compatible base URL,
/// key prefixes (shape only), site/API domains.
struct ProviderInfo {
    name: &'static str,
    base: &'static str,
    prefixes: &'static [&'static str],
    domains: &'static [&'static str],
    default_paid: bool,
}
const PROVIDERS: &[ProviderInfo] = &[
    ProviderInfo {
        name: "OpenRouter",
        base: "https://openrouter.ai/api/v1",
        prefixes: &["sk-or-"],
        domains: &["openrouter.ai"],
        default_paid: false,
    },
    ProviderInfo {
        name: "Anthropic",
        base: "https://api.anthropic.com/v1",
        prefixes: &["sk-ant-"],
        domains: &["anthropic.com", "claude.ai"],
        default_paid: true,
    },
    ProviderInfo {
        name: "Google Gemini",
        base: "https://generativelanguage.googleapis.com/v1beta/openai",
        prefixes: &["AIza"],
        domains: &[
            "generativelanguage.googleapis.com",
            "aistudio.google.com",
            "ai.google.dev",
        ],
        default_paid: false,
    },
    ProviderInfo {
        name: "Groq",
        base: "https://api.groq.com/openai/v1",
        prefixes: &["gsk_"],
        domains: &["groq.com"],
        default_paid: false,
    },
    ProviderInfo {
        name: "xAI",
        base: "https://api.x.ai/v1",
        prefixes: &["xai-"],
        domains: &["x.ai"],
        default_paid: true,
    },
    ProviderInfo {
        name: "Perplexity",
        base: "https://api.perplexity.ai",
        prefixes: &["pplx-"],
        domains: &["perplexity.ai"],
        default_paid: true,
    },
    ProviderInfo {
        name: "Hugging Face",
        base: "https://router.huggingface.co/v1",
        prefixes: &["hf_"],
        domains: &["huggingface.co"],
        default_paid: false,
    },
    ProviderInfo {
        name: "Cerebras",
        base: "https://api.cerebras.ai/v1",
        prefixes: &["csk-"],
        domains: &["cerebras.ai"],
        default_paid: false,
    },
    ProviderInfo {
        name: "Fireworks",
        base: "https://api.fireworks.ai/inference/v1",
        prefixes: &["fw_"],
        domains: &["fireworks.ai"],
        default_paid: true,
    },
    ProviderInfo {
        name: "DeepSeek",
        base: "https://api.deepseek.com/v1",
        prefixes: &[],
        domains: &["deepseek.com"],
        default_paid: true,
    },
    ProviderInfo {
        name: "Mistral",
        base: "https://api.mistral.ai/v1",
        prefixes: &[],
        domains: &["mistral.ai"],
        default_paid: true,
    },
    ProviderInfo {
        name: "Together",
        base: "https://api.together.xyz/v1",
        prefixes: &[],
        domains: &["together.xyz", "together.ai"],
        default_paid: true,
    },
    ProviderInfo {
        name: "OpenAI",
        base: "https://api.openai.com/v1",
        prefixes: &["sk-proj-", "sk-"],
        domains: &["openai.com"],
        default_paid: true,
    },
];
fn host_of(url: &str) -> String {
    let u = url
        .trim()
        .trim_start_matches("https://")
        .trim_start_matches("http://");
    u.split('/')
        .next()
        .unwrap_or("")
        .split(':')
        .next()
        .unwrap_or("")
        .to_ascii_lowercase()
}
/// Guess an OpenAI-compatible base URL from any site/API URL.
fn guess_base_url(url: &str) -> String {
    let u = url.trim().trim_end_matches('/');
    if u.is_empty() {
        return String::new();
    }
    let host = host_of(u);
    if host == "localhost" || host == "127.0.0.1" {
        if u.contains("/v1") {
            return u.to_string();
        }
        return format!("{u}/v1");
    }
    for p in PROVIDERS {
        if p.domains
            .iter()
            .any(|d| host == *d || host.ends_with(&format!(".{d}")))
        {
            return p.base.to_string();
        }
    }
    // Generic OpenAI-compatible guess: keep explicit path, else /v1.
    let after = u.split_once("://").map(|x| x.1).unwrap_or(u);
    if after.contains('/') {
        u.to_string()
    } else {
        format!("https://{host}/v1")
    }
}
/// Detect provider from key prefix shape and/or site URL.
/// Returns (name, base_url, confidence, source). Never returns key.
fn detect_provider(api_key: &str, site_url: &str) -> (String, String, &'static str, &'static str) {
    let key = api_key.trim();
    let host = host_of(site_url);
    // Domain evidence first when present (sk- is ambiguous).
    if !host.is_empty() {
        for p in PROVIDERS {
            if p.domains
                .iter()
                .any(|d| host == *d || host.ends_with(&format!(".{d}")))
            {
                return (p.name.into(), p.base.into(), "high", "site_url");
            }
        }
    }
    if !key.is_empty() {
        for p in PROVIDERS {
            if p.prefixes.iter().any(|pre| key.starts_with(pre)) {
                let conf = if *p.prefixes.first().unwrap_or(&"") == "sk-" {
                    "medium"
                } else {
                    "high"
                };
                return (p.name.into(), p.base.into(), conf, "key_prefix");
            }
        }
    }
    if !site_url.trim().is_empty() {
        return (
            "OpenAI-compatible (manual)".into(),
            guess_base_url(site_url),
            "low",
            "guessed_url",
        );
    }
    ("unknown".into(), String::new(), "none", "none")
}
fn detect_json(api_key: &str, site_url: &str) -> String {
    let (name, base, conf, src) = detect_provider(api_key, site_url);
    format!(
        "{{\"provider\":{},\"base_url\":{},\"confidence\":{},\"source\":{},\"key_present\":{}}}",
        json_str(&name),
        json_str(&base),
        json_str(conf),
        json_str(src),
        !api_key.trim().is_empty()
    )
}
/// Classify a model entry: "free", "paid", or "unknown".
fn classify_model(id: &str, entry: &JsonValue, base_url: &str) -> &'static str {
    if id.ends_with(":free") {
        return "free";
    }
    if let Some(pricing) = entry.get("pricing") {
        let num = |k: &str| {
            pricing.get(k).and_then(|v| match v {
                JsonValue::Str(s) => s.parse::<f64>().ok(),
                JsonValue::Int(s) => s.parse::<f64>().ok(),
                JsonValue::Float(f) => Some(*f),
                _ => None,
            })
        };
        if let (Some(a), Some(b)) = (num("prompt"), num("completion")) {
            return if a == 0.0 && b == 0.0 { "free" } else { "paid" };
        }
    }
    let host = host_of(base_url);
    if host == "localhost" || host == "127.0.0.1" {
        return "free";
    }
    for p in PROVIDERS {
        if host_of(p.base) == host && p.default_paid {
            return "paid";
        }
    }
    "unknown"
}
/// Rank a model id against a search query: exact, prefix of the
/// id or any name segment, normalized prefix, then substring.
/// `None` means no match. Empty query matches everything.
fn model_search_rank(id: &str, query: &str) -> Option<usize> {
    let q = query.trim().to_lowercase();
    if q.is_empty() {
        return Some(3);
    }
    let raw = id.to_lowercase();
    let norm = |s: &str| {
        s.chars()
            .filter(|c| !matches!(c, ' ' | '_' | '-'))
            .collect::<String>()
    };
    if raw == q {
        Some(0)
    } else if raw.starts_with(&q)
        || raw
            .split(|c: char| !c.is_ascii_alphanumeric())
            .any(|part| part.starts_with(&q))
    {
        Some(1)
    } else if norm(&raw).starts_with(&norm(&q)) {
        Some(2)
    } else if raw.contains(&q) || norm(&raw).contains(&norm(&q)) {
        Some(3)
    } else {
        None
    }
}
/// Parse an OpenAI-compatible /models body, filter by free/paid/all
/// and by a name search query, best matches first.
fn models_json(body: &str, base_url: &str, filter: &str, search: &str) -> Result<String, String> {
    let v = JsonValue::parse(body).map_err(|e| format!("provider returned non-JSON: {e}"))?;
    if let Some(err) = v.get("error") {
        return Err(err
            .get("message")
            .and_then(|m| m.as_str())
            .unwrap_or("provider error")
            .to_string());
    }
    let data = match v.get("data") {
        Some(JsonValue::Arr(a)) => a,
        _ => return Err("provider model list has no data array".into()),
    };
    let mut ranked: Vec<(usize, String, &'static str)> = Vec::new();
    let (mut free, mut paid, mut unknown) = (0usize, 0usize, 0usize);
    // Rows without a model id are counted, never silently hidden
    // from the displayed total.
    let mut skipped = 0usize;
    for e in data {
        let id = match e.get("id").and_then(|x| x.as_str()) {
            Some(i) => i,
            None => {
                skipped += 1;
                continue;
            }
        };
        let kind = classify_model(id, e, base_url);
        match kind {
            "free" => free += 1,
            "paid" => paid += 1,
            _ => unknown += 1,
        }
        if filter == "all" || filter == kind {
            if let Some(rank) = model_search_rank(id, search) {
                ranked.push((rank, id.to_string(), kind));
            }
        }
    }
    ranked.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let shown = ranked.len();
    let out: Vec<String> = ranked
        .iter()
        .map(|(_, id, kind)| format!("{{\"id\":{},\"kind\":{}}}", json_str(id), json_str(kind)))
        .collect();
    Ok(format!("{{\"models\":[{}],\"counts\":{{\"free\":{},\"paid\":{},\"unknown\":{},\"total\":{},\"skipped\":{}}},\"filter\":{},\"search\":{},\"shown\":{}}}",out.join(","),free,paid,unknown,free+paid+unknown,skipped,json_str(filter),json_str(search.trim()),shown))
}

/// Provider URL gate (2026-12-21 audit HIGH 2): only http/https,
/// no userinfo, query or fragment in the base URL (the fragment
/// trick turned `/models` into a metadata-path fetch), non-empty
/// host. Local-model endpoints (127.0.0.1/localhost) stay allowed
/// by design; link-local metadata addresses are rejected.
fn validate_provider_url(url: &str) -> Result<(), String> {
    let rest = url
        .strip_prefix("https://")
        .or_else(|| url.strip_prefix("http://"))
        .ok_or("provider URL must start with https:// or http://")?;
    if url.chars().any(|c| c.is_control() || c == ' ' || c == '\\') {
        return Err("provider URL must not contain whitespace, control or backslash".into());
    }
    if rest.contains('#') || rest.contains('?') {
        return Err("provider URL must not contain query or fragment".into());
    }
    let authority = rest.split('/').next().unwrap_or("");
    if authority.is_empty() || authority.contains('@') {
        return Err("provider URL host is missing or carries userinfo".into());
    }
    // Port, when present, must be a real port: `:99999` and
    // `:abc` were stored happily and only failed inside curl.
    // Digits only: `+443` parsed as a port here but is not a
    // URL port spelling (fuzz round 2, 2026-12-23).
    if let Some(port) = authority_port(authority) {
        let ok = !port.is_empty()
            && port.bytes().all(|b| b.is_ascii_digit())
            && port.parse::<u32>().is_ok_and(|n| n <= 65535);
        if !ok {
            return Err(format!("provider URL port {port:?} is not a valid port"));
        }
    }
    let host = authority_host(authority);
    if host.is_empty() {
        return Err("provider URL host is missing".into());
    }
    // Authority shape (fuzz round 2): a second colon in a
    // non-bracket authority (`example.com:443:443`), a
    // percent-encoded or non-ASCII host (IDNA dot mapping
    // turned 169。254。169。254 into a metadata spelling
    // downstream), and empty DNS labels were all stored.
    // Punycode (xn--) remains available for real IDN hosts.
    if !authority.starts_with('[') && authority.matches(':').count() > 1 {
        return Err("provider URL authority is malformed".into());
    }
    // Bracketed authority must be exactly [host] or
    // [host]:port — `[::1]junk` was stored (prior fuzz round).
    if let Some(rest) = authority.strip_prefix('[') {
        match rest.split_once(']') {
            Some((_, "")) => {}
            Some((_, after)) if after.starts_with(':') => {}
            _ => return Err("provider URL authority is malformed".into()),
        }
    }
    if !host.is_ascii() || host.contains('%') {
        return Err("provider URL host must be ASCII (use punycode) without %".into());
    }
    if host
        .trim_end_matches('.')
        .split('.')
        .any(|label| label.is_empty())
    {
        return Err("provider URL host has an empty label".into());
    }
    if is_metadata_host(host) {
        return Err("provider URL targets a cloud metadata endpoint".into());
    }
    Ok(())
}

/// Port part of an authority (`host:port`, `[v6]:port`), if any.
fn authority_port(authority: &str) -> Option<&str> {
    if let Some(rest) = authority.strip_prefix('[') {
        let (_, after) = rest.split_once(']')?;
        return after.strip_prefix(':');
    }
    authority.rsplit_once(':').map(|(_, port)| port)
}

/// Cloud-metadata / link-local host in any spelling curl would
/// resolve (fuzz 2026-12-23): the exact-string check was
/// bypassed by the decimal form 2852039166 (= 169.254.169.254),
/// a trailing dot on the metadata name, and the IPv4-mapped
/// IPv6 form [::ffff:169.254.169.254]. Local-model endpoints
/// (loopback, LAN) stay allowed by design.
fn is_metadata_host(host: &str) -> bool {
    let h = host.trim_end_matches('.').to_ascii_lowercase();
    if h == "metadata.google.internal" || h == "metadata" {
        return true;
    }
    if let Some(v4) = decode_ipv4(&h) {
        return v4[0] == 169 && v4[1] == 254;
    }
    // Zone id (`fe80::1%25eth0`, `fe80::1%eth0`): strip it
    // before parsing or the link-local check never fires
    // (fuzz round 2, 2026-12-23).
    let h = h.split('%').next().unwrap_or(&h).to_string();
    if let Ok(ip) = h.parse::<std::net::Ipv6Addr>() {
        if let Some(v4) = ip.to_ipv4_mapped() {
            let o = v4.octets();
            return o[0] == 169 && o[1] == 254;
        }
        // IPv4-compatible ::a.b.c.d / ::a9fe:a9fe: embedded
        // link-local v4 in the low 32 bits (fuzz round 2).
        let seg = ip.segments();
        if seg[..6].iter().all(|x| *x == 0) {
            return seg[6] == 0xa9fe;
        }
        // fe80::/10 link-local.
        return (seg[0] & 0xffc0) == 0xfe80;
    }
    false
}

/// Decode an IPv4 host in inet_aton spellings: dotted parts or
/// one number, each decimal, octal (leading 0) or hex (0x).
/// `None` when the host is not a numeric IPv4 form at all.
fn decode_ipv4(host: &str) -> Option<[u8; 4]> {
    fn part(text: &str) -> Option<u64> {
        if text.is_empty() {
            return None;
        }
        let (digits, radix) = if let Some(hex) = text.strip_prefix("0x") {
            (hex, 16)
        } else if text.len() > 1 && text.starts_with('0') {
            (text, 8)
        } else {
            (text, 10)
        };
        if digits.is_empty() || !digits.chars().all(|c| c.is_digit(radix)) {
            return None;
        }
        u64::from_str_radix(digits, radix).ok()
    }
    let parts: Vec<&str> = host.split('.').collect();
    if parts.len() > 4 {
        return None;
    }
    let mut nums = Vec::new();
    for p in &parts {
        nums.push(part(p)?);
    }
    // inet_aton: the last part fills the remaining bytes.
    let last_bits = 8 * (5 - nums.len()) as u32;
    if nums[..nums.len() - 1].iter().any(|n| *n > 255) || *nums.last()? >= (1u64 << last_bits) {
        return None;
    }
    let mut addr: u32 = 0;
    for (i, n) in nums[..nums.len() - 1].iter().enumerate() {
        addr |= (*n as u32) << (24 - 8 * i);
    }
    addr |= *nums.last()? as u32;
    Some(addr.to_be_bytes())
}

/// Generic provider HTTP via curl stdin config; key never in argv.
/// With a cancel flag, the curl child is killed as soon as the
/// operator cancels, so a hung/slow provider call does not keep
/// spending (or block the run) for the full 120s timeout.
fn provider_http(
    method: &str,
    url: &str,
    api_key: &str,
    body: Option<&str>,
    cancel: Option<&AtomicBool>,
) -> Result<String, String> {
    validate_provider_url(url)?;
    if api_key.chars().any(char::is_control) {
        return Err("api key contains control characters".into());
    }
    let mut config = String::from("silent\nshow-error\nmax-time = 120\n");
    config.push_str(&format!("url = {}\n", json_str(url)));
    config.push_str(&format!("request = {}\n", json_str(method)));
    if body.is_some() {
        config.push_str("header = \"Content-Type: application/json\"\n");
    }
    if !api_key.is_empty() {
        config.push_str(&format!(
            "header = {}\n",
            json_str(&format!("Authorization: Bearer {api_key}"))
        ));
    }
    if let Some(b) = body {
        config.push_str(&format!("data = {}\n", json_str(b)));
    }
    let mut child = Command::new("curl")
        .args([
            "-q",
            "-K",
            "-",
            "--proto",
            "=http,https",
            "--max-filesize",
            "8388608",
            "--connect-timeout",
            "10",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run system curl (needed for provider calls): {e}"))?;
    {
        let mut stdin = child.stdin.take().ok_or("curl stdin unavailable")?;
        stdin
            .write_all(config.as_bytes())
            .map_err(|e| e.to_string())?;
    } // stdin closed: curl reads the config to EOF
      // Drain stdout/stderr on threads so polling the child for
      // cancellation cannot deadlock on a full pipe.
    let drain = |pipe: Option<Box<dyn Read + Send>>| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            if let Some(r) = pipe {
                // Cap the drain: stdout is bounded by curl's
                // --max-filesize, stderr was not bounded at all.
                let _ = r.take(16 * 1024 * 1024).read_to_end(&mut buf);
            }
            buf
        })
    };
    let out_thread = drain(
        child
            .stdout
            .take()
            .map(|r| Box::new(r) as Box<dyn Read + Send>),
    );
    let err_thread = drain(
        child
            .stderr
            .take()
            .map(|r| Box::new(r) as Box<dyn Read + Send>),
    );
    let status = loop {
        if cancel.is_some_and(|c| c.load(Ordering::SeqCst)) {
            let _ = child.kill();
            let _ = child.wait();
            let _ = out_thread.join();
            let _ = err_thread.join();
            return Err(CANCELLED.into());
        }
        match child.try_wait().map_err(|e| e.to_string())? {
            Some(status) => break status,
            None => std::thread::sleep(Duration::from_millis(25)),
        }
    };
    let stdout = out_thread.join().unwrap_or_default();
    let stderr = err_thread.join().unwrap_or_default();
    if !status.success() {
        return Err(format!(
            "provider call failed: {}",
            String::from_utf8_lossy(&stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&stdout).to_string())
}
fn fetch_models(
    base_url: &str,
    api_key: &str,
    filter: &str,
    search: &str,
) -> Result<String, String> {
    let base = guess_base_url(base_url);
    if base.is_empty() {
        return Err("base_url or site URL is required".into());
    }
    let body = provider_http(
        "GET",
        &format!("{}/models", base.trim_end_matches('/')),
        api_key,
        None,
        None,
    )?;
    models_json(&body, &base, filter, search)
}

/// True when the operator cancelled run `run_id` (the flag is
/// reset at every run start, and the id check keeps a late
/// worker from obeying a newer run's cancel).
fn cancel_requested(app: &App, run_id: u64) -> bool {
    app.cancel.load(Ordering::SeqCst) && lock(&app.run).run_id == run_id
}

fn run_measurement(app: Arc<App>, preset: String, count: usize, seed_start: u64) {
    let run_id = lock(&app.run).run_id;
    let session = match lock(&app.session).clone() {
        Some(s) => s,
        None => {
            let mut run = lock(&app.run);
            run.error = Some("connect a model first".into());
            run.done = true;
            run.running = false;
            return;
        }
    };
    let mut profile = match BatteryProfile::preset(&preset) {
        Ok(p) => p,
        Err(e) => {
            let mut run = lock(&app.run);
            run.error = Some(e);
            run.done = true;
            run.running = false;
            return;
        }
    };
    let total_count = count.clamp(1, 200);
    // Reserve a quarter of the run for dynamic relational-rules
    // tasks (Mohamed 2026-12-18), scored by the extension itself;
    // total task count is unchanged.
    let relational_count = (total_count / 4).max(1).min(total_count);
    profile.count = total_count - relational_count;
    profile.seed_start = seed_start;
    let battery = match generate_battery(&profile) {
        Ok(b) => b,
        Err(e) => {
            let mut run = lock(&app.run);
            run.error = Some(e);
            run.done = true;
            run.running = false;
            return;
        }
    };
    {
        let mut run = lock(&app.run);
        run.total = battery.entries.len() + relational_count;
    }
    for entry in &battery.entries {
        if cancel_requested(&app, run_id) {
            break;
        }
        let result = if !entry.generated {
            TaskResult {
                family: entry.combo.family.clone(),
                size: entry.combo.size,
                prompt: entry.prompt.clone(),
                reply: String::new(),
                verdict: 0.0,
                content_error: 1.0,
                provider_error: Some("task not generated (unproven)".into()),
            }
        } else {
            match call_provider(&session, &entry.prompt, &app.cancel) {
                Ok(reply) => {
                    let (verdict, content_error) = score_reply(&entry.ideal_rows, &reply);
                    TaskResult {
                        family: entry.combo.family.clone(),
                        size: entry.combo.size,
                        prompt: entry.prompt.clone(),
                        reply,
                        verdict,
                        content_error,
                        provider_error: None,
                    }
                }
                Err(e) => TaskResult {
                    family: entry.combo.family.clone(),
                    size: entry.combo.size,
                    prompt: entry.prompt.clone(),
                    reply: String::new(),
                    verdict: 0.0,
                    content_error: 1.0,
                    provider_error: Some(e),
                },
            }
        };
        if cancel_requested(&app, run_id) && result.provider_error.as_deref() == Some(CANCELLED) {
            break; // in-flight call killed: task not measured
        }
        lock(&app.run).results.push(result);
    }
    // Relational-rules share: level follows the preset.
    let level = match preset.as_str() {
        "easy" => 4,
        "medium" => 8,
        "hard" => 13,
        _ => 18,
    };
    let registry = Registry::with_builtins();
    let params = vec![
        ("level".to_string(), level.to_string()),
        ("mode".to_string(), "board".to_string()),
    ];
    if !cancel_requested(&app, run_id) {
        match registry.generate_battery(
            "relational-rules",
            seed_start.wrapping_add(1_000_003),
            relational_count,
            &params,
            4096,
        ) {
            Ok(battery) => {
                for task in &battery.tasks {
                    if cancel_requested(&app, run_id) {
                        break;
                    }
                    let result = match call_provider(&session, &task.prompt, &app.cancel) {
                        Ok(reply) => {
                            // Re-certify through the registry at scoring
                            // time; never score an extension task directly.
                            let score = registry.score_task("relational-rules", task, &reply);
                            // An engine scoring failure is not a model
                            // failure: count it separately (in the
                            // provider/engine-error bucket), never as
                            // verdict 0 with content error 1.
                            let (verdict, content_error, engine_error) = match score {
                                Ok(sc) => (sc.verdict, sc.content_error_rate(), None),
                                Err(e) => (0.0, 1.0, Some(format!("engine scoring error: {e}"))),
                            };
                            TaskResult {
                                family: "relational-rules".into(),
                                size: task.meta("size").and_then(|v| v.parse().ok()).unwrap_or(0),
                                prompt: task.prompt.clone(),
                                reply,
                                verdict,
                                content_error,
                                provider_error: engine_error,
                            }
                        }
                        Err(e) => TaskResult {
                            family: "relational-rules".into(),
                            size: 0,
                            prompt: task.prompt.clone(),
                            reply: String::new(),
                            verdict: 0.0,
                            content_error: 1.0,
                            provider_error: Some(e),
                        },
                    };
                    if cancel_requested(&app, run_id)
                        && result.provider_error.as_deref() == Some(CANCELLED)
                    {
                        break;
                    }
                    lock(&app.run).results.push(result);
                }
            }
            Err(e) => {
                let mut run = lock(&app.run);
                run.error = Some(format!("relational-rules: {e}"));
            }
        }
    }
    let mut run = lock(&app.run);
    // Cancelled only if it actually cut the run short; a cancel
    // landing after the last task completed changes nothing.
    run.cancelled = app.cancel.load(Ordering::SeqCst) && run.results.len() < run.total;
    run.running = false;
    run.done = true;
}

fn status_json(app: &App) -> String {
    match &*lock(&app.session) {
        Some(s) => format!(
            "{{\"connected\":true,\"model\":{},\"base_url\":{},\"key_present\":{},\"demo\":{}}}",
            json_str(&s.model),
            json_str(&s.base_url),
            !s.api_key.is_empty(),
            s.demo
        ),
        None => "{\"connected\":false}".to_string(),
    }
}

/// Start a run state: fresh id, cancel flag cleared, identity
/// recorded synchronously before the worker spawns.
#[cfg(test)]
fn begin_run(app: &App, preset: &str, count: usize, seed_start: u64) -> u64 {
    let mut run = lock(&app.run);
    begin_run_locked(app, &mut run, preset, count, seed_start)
}

/// Atomic check-and-set for POST /api/run: two concurrent
/// requests both passed the old separate `running` check and
/// both spawned workers (fuzz 2026-12-23). `None` = a run is
/// already in progress (409). `begin_run` above stays the
/// unconditional form the worker/tests use to model the next
/// run after the previous one finished.
fn try_begin_run(app: &App, preset: &str, count: usize, seed_start: u64) -> Option<u64> {
    let mut run = lock(&app.run);
    if run.running {
        return None;
    }
    Some(begin_run_locked(app, &mut run, preset, count, seed_start))
}

fn begin_run_locked(
    app: &App,
    run: &mut RunState,
    preset: &str,
    count: usize,
    seed_start: u64,
) -> u64 {
    app.cancel.store(false, Ordering::SeqCst);
    let run_id = run.run_id + 1;
    *run = RunState {
        running: true,
        run_id,
        preset: Some(preset.to_string()),
        requested_count: Some(count),
        seed_start: Some(seed_start),
        ..Default::default()
    };
    run_id
}

/// Cancel the running measurement. Naming the run id is the
/// guard against cancelling the wrong (newer) run from a stale
/// page: a mismatched id is a 409 and changes nothing. With no
/// run in progress it is an idempotent no-op (200), so double
/// clicks and cancel-after-finish are safe and never poison the
/// next run.
fn request_cancel(app: &App, run_id: Option<u64>) -> (u16, String) {
    let mut run = lock(&app.run);
    if !run.running {
        return (
            200,
            "{\"cancelled\":false,\"reason\":\"no run in progress\"}".to_string(),
        );
    }
    if let Some(id) = run_id {
        if id != run.run_id {
            return (
                409,
                err_json("run_id does not match the running run; nothing cancelled"),
            );
        }
    }
    app.cancel.store(true, Ordering::SeqCst);
    run.cancelled = true;
    (
        200,
        format!("{{\"cancelled\":true,\"run_id\":{}}}", run.run_id),
    )
}

/// Typed field access for API bodies (fuzz 2026-12-23): a
/// wrong-typed field (`"count": -5`, `"count": "2"`,
/// `"run_id": "1"`, `"start": "5"`) was silently replaced by a
/// default, so the UI ran/cancelled something other than what
/// was asked. Present-but-wrong-type is now a loud 400; absent
/// keeps the documented default.
fn field_str<'a>(v: &'a JsonValue, key: &str) -> Result<Option<&'a str>, String> {
    match v.get(key) {
        None => Ok(None),
        Some(JsonValue::Str(s)) => Ok(Some(s)),
        Some(_) => Err(format!("field {key:?} must be a string")),
    }
}
fn field_bool(v: &JsonValue, key: &str) -> Result<Option<bool>, String> {
    match v.get(key) {
        None => Ok(None),
        Some(JsonValue::Bool(b)) => Ok(Some(*b)),
        Some(_) => Err(format!("field {key:?} must be a boolean")),
    }
}
fn field_u64(v: &JsonValue, key: &str) -> Result<Option<u64>, String> {
    match v.get(key) {
        None => Ok(None),
        Some(JsonValue::Int(s)) => s
            .parse::<u64>()
            .map(Some)
            .map_err(|_| format!("field {key:?} must be a non-negative integer")),
        Some(_) => Err(format!("field {key:?} must be a non-negative integer")),
    }
}
fn parse_body(body: &str) -> Result<JsonValue, String> {
    JsonValue::parse(body).map_err(|e| format!("invalid JSON: {e}"))
}

fn handle(app: &Arc<App>, method: &str, path: &str, body: &str) -> (u16, &'static str, String) {
    match (method, path) {
        ("GET", "/") => (200, "text/html; charset=utf-8", PAGE.to_string()),
        ("GET", "/api/status") => (200, "application/json", status_json(app)),
        ("GET", "/api/run/status") => (200, "application/json", lock(&app.run).to_json()),
        ("POST", "/api/connect") => {
            let v = match JsonValue::parse(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let (demo, base_url, model, api_key, site_url) = match (
                field_bool(&v, "demo"),
                field_str(&v, "base_url"),
                field_str(&v, "model"),
                field_str(&v, "api_key"),
                field_str(&v, "site_url"),
            ) {
                (Ok(d), Ok(b), Ok(m), Ok(k), Ok(s)) => (
                    d.unwrap_or(false),
                    b.unwrap_or("").trim().to_string(),
                    m.unwrap_or("").trim().to_string(),
                    k.unwrap_or("").trim().to_string(),
                    s.unwrap_or("").trim().to_string(),
                ),
                (Err(e), ..)
                | (_, Err(e), ..)
                | (_, _, Err(e), ..)
                | (_, _, _, Err(e), ..)
                | (_, _, _, _, Err(e)) => {
                    return (400, "application/json", err_json(&e));
                }
            };
            // Validate the raw URL before guessing: guessing a
            // known provider domain silently dropped a query,
            // fragment or bad port from the typed URL.
            if !demo && base_url.contains("://") {
                if let Err(e) = validate_provider_url(&base_url) {
                    return (400, "application/json", err_json(&e));
                }
            }
            let base_url = if base_url.is_empty() {
                detect_provider(&api_key, &site_url).1
            } else {
                guess_base_url(&base_url)
            };
            if !demo && (base_url.is_empty() || model.is_empty()) {
                return (
                    400,
                    "application/json",
                    err_json("base_url and model are required (key optional for local models)"),
                );
            }
            if !demo {
                // Validate at connect, not first spend: userinfo,
                // query/fragment, bad ports and metadata hosts
                // were stored happily (fuzz 2026-12-23).
                if let Err(e) = validate_provider_url(&base_url) {
                    return (400, "application/json", err_json(&e));
                }
                if model.chars().any(char::is_control) || api_key.chars().any(char::is_control) {
                    return (
                        400,
                        "application/json",
                        err_json("model and api_key must not contain control characters"),
                    );
                }
            }
            *lock(&app.session) = Some(Session {
                base_url: if demo { "demo".into() } else { base_url },
                model: if demo { "demo-model".into() } else { model },
                // Demo never spends a key; do not retain one.
                api_key: if demo { String::new() } else { api_key },
                demo,
            });
            (200, "application/json", status_json(app))
        }
        ("POST", "/api/detect") => {
            let v = match JsonValue::parse(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let (key, site) = match (field_str(&v, "api_key"), field_str(&v, "site_url")) {
                (Ok(k), Ok(s)) => (k.unwrap_or(""), s.unwrap_or("")),
                (Err(e), _) | (_, Err(e)) => {
                    return (400, "application/json", err_json(&e));
                }
            };
            (200, "application/json", detect_json(key, site))
        }
        ("POST", "/api/models") => {
            let v = match JsonValue::parse(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let (key, site, mut base, filter, search) = match (
                field_str(&v, "api_key"),
                field_str(&v, "site_url"),
                field_str(&v, "base_url"),
                field_str(&v, "filter"),
                field_str(&v, "search"),
            ) {
                (Ok(k), Ok(s), Ok(b), Ok(f), Ok(q)) => (
                    k.unwrap_or("").trim().to_string(),
                    s.unwrap_or("").trim().to_string(),
                    b.unwrap_or("").trim().to_string(),
                    f.unwrap_or("all"),
                    q.unwrap_or(""),
                ),
                (Err(e), ..)
                | (_, Err(e), ..)
                | (_, _, Err(e), ..)
                | (_, _, _, Err(e), ..)
                | (_, _, _, _, Err(e)) => {
                    return (400, "application/json", err_json(&e));
                }
            };
            if base.is_empty() {
                base = detect_provider(&key, &site).1;
            }
            if !["free", "paid", "all"].contains(&filter) {
                return (
                    400,
                    "application/json",
                    err_json("filter must be free, paid, or all"),
                );
            }
            match fetch_models(&base, &key, filter, search) {
                Ok(j) => (200, "application/json", j),
                Err(e) => (502, "application/json", err_json(&e)),
            }
        }
        ("POST", "/api/disconnect") => {
            // Dropping the session drops the only copy of the key,
            // and cancels any running measurement: the worker holds
            // a session clone, so without this it would keep
            // spending the key after disconnect.
            if lock(&app.run).running {
                app.cancel.store(true, Ordering::SeqCst);
                lock(&app.run).cancelled = true;
            }
            *lock(&app.session) = None;
            (200, "application/json", status_json(app))
        }
        ("POST", "/api/run") => {
            let v = match parse_body(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let (preset, count, seed_start) = match (
                field_str(&v, "preset"),
                field_u64(&v, "count"),
                field_u64(&v, "seed_start"),
            ) {
                (Ok(p), Ok(c), Ok(s)) => (
                    p.unwrap_or("easy").to_string(),
                    c.unwrap_or(12),
                    s.unwrap_or(1),
                ),
                (Err(e), ..) | (_, Err(e), ..) | (_, _, Err(e)) => {
                    return (400, "application/json", err_json(&e));
                }
            };
            // Validate before consuming a run id: a bogus preset
            // or out-of-range count used to start a run that
            // then errored, and count was silently clamped.
            if let Err(e) = BatteryProfile::preset(&preset) {
                return (400, "application/json", err_json(&e));
            }
            if !(1..=200).contains(&count) {
                return (
                    400,
                    "application/json",
                    err_json(&format!("count {count} outside 1..=200")),
                );
            }
            let count = count as usize;
            let run_id = match try_begin_run(app, &preset, count, seed_start) {
                Some(id) => id,
                None => {
                    return (
                        409,
                        "application/json",
                        err_json("a run is already in progress"),
                    );
                }
            };
            let app2 = Arc::clone(app);
            std::thread::spawn(move || run_measurement(app2, preset, count, seed_start));
            (
                200,
                "application/json",
                format!("{{\"started\":true,\"run_id\":{run_id}}}"),
            )
        }
        ("POST", "/api/run/cancel") => {
            let v = if body.trim().is_empty() {
                JsonValue::Null
            } else {
                match JsonValue::parse(body) {
                    Ok(v) => v,
                    Err(e) => {
                        return (
                            400,
                            "application/json",
                            err_json(&format!("invalid JSON: {e}")),
                        )
                    }
                }
            };
            // A wrong-typed run_id ("1", 1.5) used to read as
            // "no id" and cancel whatever run was current,
            // defeating the stale-page guard.
            let run_id = match field_u64(&v, "run_id") {
                Ok(id) => id,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let (code, payload) = request_cancel(app, run_id);
            (code, "application/json", payload)
        }
        ("POST", "/api/escalate") => {
            // Open-ended ceiling escalation past 100% (Rust engine).
            let v = match parse_body(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let (start, budget, outcomes) = match (
                field_u64(&v, "start"),
                field_u64(&v, "budget"),
                field_str(&v, "outcomes"),
            ) {
                (Ok(s), Ok(b), Ok(o)) => (s.unwrap_or(0), b.unwrap_or(32), o.unwrap_or("")),
                (Err(e), ..) | (_, Err(e), ..) | (_, _, Err(e)) => {
                    return (400, "application/json", err_json(&e));
                }
            };
            let budget = match usize::try_from(budget) {
                Ok(b) => b,
                Err(_) => {
                    return (400, "application/json", err_json("budget too large"));
                }
            };
            if let Err(e) = escalation_input_guard(start, budget, outcomes) {
                return (400, "application/json", err_json(&e));
            }
            match EscalationState::new(start, budget)
                .and_then(|mut st| st.replay(outcomes).map(|p| (p, st)))
            {
                Ok((probed, st)) => (
                    200,
                    "application/json",
                    format!(
                        "{{\"probed_levels\":[{}],\"report\":{}}}",
                        probed
                            .iter()
                            .map(|l| l.to_string())
                            .collect::<Vec<_>>()
                            .join(","),
                        st.to_json()
                    ),
                ),
                Err(e) => (400, "application/json", err_json(&e)),
            }
        }
        ("POST", "/api/attack") => {
            // Error-pattern attack design + attack rounds to 0%.
            let v = match parse_body(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let (obs, rounds) = match (field_str(&v, "observations"), field_str(&v, "rounds")) {
                (Ok(o), Ok(r)) => (o.unwrap_or(""), r.unwrap_or("")),
                (Err(e), _) | (_, Err(e)) => {
                    return (400, "application/json", err_json(&e));
                }
            };
            if obs.len() > 1_000_000 || rounds.len() > 1_000_000 {
                return (
                    400,
                    "application/json",
                    err_json("observations/rounds exceed the 1000000 limit"),
                );
            }
            let mut parts: Vec<String> = Vec::new();
            if !obs.trim().is_empty() {
                match parse_pattern_observations(obs) {
                    Ok(rows) => {
                        parts.push(format!("\"patterns\":{}", attack_report_json(&rows, 3)))
                    }
                    Err(e) => return (400, "application/json", err_json(&e)),
                }
            }
            if !rounds.trim().is_empty() {
                match parse_attack_rounds(rounds) {
                    Ok(r) => parts.push(format!("\"attack_rounds\":{}", attack_rounds_json(&r, 0))),
                    Err(e) => return (400, "application/json", err_json(&e)),
                }
            }
            if parts.is_empty() {
                return (
                    400,
                    "application/json",
                    err_json("observations or rounds required"),
                );
            }
            (200, "application/json", format!("{{{}}}", parts.join(",")))
        }
        ("POST", "/api/compare") => {
            // Two models, same tasks: error-pattern comparison.
            let v = match parse_body(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let (a, b, allow) = match (
                field_str(&v, "a"),
                field_str(&v, "b"),
                field_bool(&v, "allow_intersection"),
            ) {
                (Ok(a), Ok(b), Ok(al)) => (a.unwrap_or(""), b.unwrap_or(""), al.unwrap_or(false)),
                (Err(e), ..) | (_, Err(e), ..) | (_, _, Err(e)) => {
                    return (400, "application/json", err_json(&e));
                }
            };
            if a.len() > 1_000_000 || b.len() > 1_000_000 {
                return (
                    400,
                    "application/json",
                    err_json("observations exceed the 1000000 limit"),
                );
            }
            let parsed = parse_pattern_observations(a)
                .and_then(|ra| parse_pattern_observations(b).map(|rb| (ra, rb)));
            match parsed.and_then(|(ra, rb)| full_comparison_json(&ra, &rb, allow)) {
                Ok(cmp) => (200, "application/json", cmp),
                Err(e) => (400, "application/json", err_json(&e)),
            }
        }
        ("POST", "/api/manual") => {
            // Manual user-authored test, separate criteria,
            // never headline: ideal/possible answers, rubric
            // points, threshold bands, two-model error-pattern
            // comparison. Body is the manual JSON itself.
            match JsonValue::parse(body)
                .map_err(|e| format!("invalid JSON: {e}"))
                .and_then(|v| manual_from_json(&v))
            {
                Ok(out) => (200, "application/json", out),
                Err(e) => (400, "application/json", err_json(&e)),
            }
        }
        ("POST", "/api/trace") => match JsonValue::parse(body)
            .map_err(|e| format!("invalid JSON: {e}"))
            .and_then(|v| trace_from_json(&v))
        {
            Ok(out) => (200, "application/json", out),
            Err(e) => (400, "application/json", err_json(&e)),
        },
        ("POST", "/api/space") => match JsonValue::parse(body)
            .map_err(|e| format!("invalid JSON: {e}"))
            .and_then(|v| space_from_json(&v))
        {
            Ok(out) => (200, "application/json", out),
            Err(e) => (400, "application/json", err_json(&e)),
        },
        _ => (404, "application/json", err_json("not found")),
    }
}

fn err_json(msg: &str) -> String {
    format!("{{\"error\":{}}}", json_str(msg))
}

/// Maximum request body. The UI takes small JSON; an unbounded
/// `Content-Length` was a memory-exhaustion hole (2026-12-21
/// Atlas-priority audit).
const MAX_BODY_BYTES: usize = 1_000_000;

fn header_value<'a>(head: &'a str, name: &str) -> Option<&'a str> {
    head.lines().find_map(|l| {
        let (k, v) = l.split_once(':')?;
        if k.trim().eq_ignore_ascii_case(name) {
            Some(v.trim())
        } else {
            None
        }
    })
}

/// Host part of an authority/origin, without scheme or port.
fn authority_host(authority: &str) -> &str {
    let a = authority
        .strip_prefix("http://")
        .or_else(|| authority.strip_prefix("https://"))
        .unwrap_or(authority);
    let a = a.split('/').next().unwrap_or(a);
    // Userinfo is not the host: `http://127.0.0.1:7878@evil`
    // has host `evil`, but the old parse read the loopback
    // userinfo as the host and allowed the origin (fuzz
    // 2026-12-23). The host follows the last '@'.
    let a = a.rsplit('@').next().unwrap_or(a);
    if let Some(rest) = a.strip_prefix('[') {
        return rest.split(']').next().unwrap_or(rest);
    }
    a.rsplit_once(':').map(|(h, _)| h).unwrap_or(a)
}

/// Local-UI request gate (2026-12-21 audit): a website the user
/// visits must not be able to POST to 127.0.0.1 and spend the
/// connected key (CSRF / DNS rebinding). Browsers always send
/// `Origin` on POST and `Host` always. An Origin is allowed only
/// when it is this server's own authority (same host:port as
/// `Host`, which keeps explicit `--host` LAN use working) or a
/// loopback origin; any other Origin — including an attacker
/// site served from a bare IP literal, which an earlier
/// "any IP is local" check wrongly allowed — is rejected. A
/// named non-localhost Host (rebinding) is rejected; IP-literal
/// Host stays allowed for LAN use. Absent headers (curl) pass
/// this gate but still need the UI token. This gate is defence
/// in depth; the token is the actual authorization.
fn request_allowed(head: &str) -> bool {
    fn is_loopback(host: &str) -> bool {
        // Trailing-dot localhost. is the same host (fuzz
        // round 2: it was fail-closed rejected).
        host.trim_end_matches('.').eq_ignore_ascii_case("localhost")
            || host
                .parse::<std::net::IpAddr>()
                .is_ok_and(|ip| ip.is_loopback())
    }
    fn is_local_host(host: &str) -> bool {
        host.trim_end_matches('.').eq_ignore_ascii_case("localhost")
            || host.parse::<std::net::IpAddr>().is_ok()
    }
    let host = header_value(head, "host");
    if let Some(origin) = header_value(head, "origin") {
        // Scheme is case-insensitive; HTTP://127.0.0.1 was
        // fail-closed rejected (fuzz round 2).
        let lower = origin.to_ascii_lowercase();
        let origin_authority = lower
            .strip_prefix("http://")
            .or_else(|| lower.strip_prefix("https://"))
            .unwrap_or(origin)
            .split('/')
            .next()
            .unwrap_or("");
        let same_authority = host.is_some_and(|h| h.eq_ignore_ascii_case(origin_authority));
        if !same_authority && !is_loopback(authority_host(origin_authority)) {
            return false;
        }
    }
    if let Some(host) = host {
        if !is_local_host(authority_host(host)) {
            return false;
        }
    }
    true
}

fn serve_conn(app: Arc<App>, mut stream: TcpStream) {
    // Strict HTTP parsing (fuzz 2026-12-23): garbage/negative/
    // overflowing Content-Length read as 0 and the request
    // executed with an empty body; duplicate Host/Origin/
    // Content-Length headers were first-wins; a truncated body
    // was handled anyway; LF-only or slow-drip requests held a
    // thread until the 30s per-read timeout, repeatedly.
    // Now: 64 KiB head cap, one overall 30s deadline for
    // head+body, exactly-one checks on sensitive headers,
    // digits-only Content-Length, incomplete body = 400, and
    // every rejection gets a response (no silent drop).
    let deadline = std::time::Instant::now() + Duration::from_secs(30);
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    let header_end;
    loop {
        if let Some(pos) = find_head_end(&buf) {
            header_end = pos;
            break;
        }
        if buf.len() > 65_536 {
            respond(
                &mut stream,
                431,
                "application/json",
                &err_json("request head too large"),
            );
            drain_client(&mut stream);
            return;
        }
        if !read_more(&mut stream, &mut buf, &mut chunk, deadline) {
            return;
        }
    }
    let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = head.lines();
    let request_line = lines.next().unwrap_or("");
    let mut parts = request_line.split(' ');
    let (method, target, version) = (parts.next(), parts.next(), parts.next());
    let is_http11 = version == Some("HTTP/1.1");
    let (method, target) = match (method, target, version, parts.next()) {
        (Some(m), Some(t), Some(v), None)
            if !m.is_empty()
                && m.chars().all(|c| c.is_ascii_uppercase())
                && t.starts_with('/')
                && (v == "HTTP/1.1" || v == "HTTP/1.0") =>
        {
            (m.to_string(), t.to_string())
        }
        _ => {
            respond(
                &mut stream,
                400,
                "application/json",
                &err_json("malformed request line"),
            );
            return;
        }
    };
    // Strict header lines (fuzz round 2, 2026-12-23): a line
    // with no colon, a space before the colon, obs-fold
    // continuation, or control/NUL bytes was silently ignored
    // or trimmed into a real header — smuggling shapes a
    // proxy and this server could read differently.
    for line in head.lines().skip(1).filter(|l| !l.is_empty()) {
        let malformed = line.starts_with([' ', '\t'])
            || line.chars().any(|c| (c as u32) < 0x20 && c != '\t')
            || match line.split_once(':') {
                Some((k, _)) => {
                    k.is_empty()
                        || !k.chars().all(|c| {
                            c.is_ascii_alphanumeric()
                                || matches!(
                                    c,
                                    '-' | '_'
                                        | '!'
                                        | '#'
                                        | '$'
                                        | '%'
                                        | '&'
                                        | '\''
                                        | '*'
                                        | '+'
                                        | '.'
                                        | '^'
                                        | '`'
                                        | '|'
                                        | '~'
                                )
                        })
                }
                None => true,
            };
        if malformed {
            respond(
                &mut stream,
                400,
                "application/json",
                &err_json("malformed header line"),
            );
            return;
        }
    }
    // Sensitive headers must appear at most once; a second
    // Host/Origin/token/Content-Length is a smuggling shape,
    // never first-wins.
    for name in [
        "host",
        "origin",
        "x-mizan-token",
        "content-length",
        "transfer-encoding",
    ] {
        if header_values(&head, name).len() > 1 {
            respond(
                &mut stream,
                400,
                "application/json",
                &err_json(&format!("duplicate {name} header")),
            );
            return;
        }
    }
    if is_http11 && header_value(&head, "host").is_none() {
        respond(
            &mut stream,
            400,
            "application/json",
            &err_json("HTTP/1.1 request without Host"),
        );
        return;
    }
    if header_value(&head, "transfer-encoding").is_some() {
        respond(
            &mut stream,
            400,
            "application/json",
            &err_json("transfer-encoding is not supported; send Content-Length"),
        );
        return;
    }
    let content_length: usize = match header_value(&head, "content-length") {
        None => 0,
        Some(v) if !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()) => {
            match v.parse::<usize>() {
                Ok(n) => n,
                Err(_) => {
                    respond(
                        &mut stream,
                        413,
                        "application/json",
                        &err_json("request body too large"),
                    );
                    return;
                }
            }
        }
        Some(_) => {
            respond(
                &mut stream,
                400,
                "application/json",
                &err_json("bad Content-Length"),
            );
            return;
        }
    };
    if content_length > MAX_BODY_BYTES {
        respond(
            &mut stream,
            413,
            "application/json",
            &err_json("request body too large"),
        );
        drain_client(&mut stream);
        return;
    }
    while buf.len() < header_end + content_length {
        if !read_more(&mut stream, &mut buf, &mut chunk, deadline) {
            respond(
                &mut stream,
                400,
                "application/json",
                &err_json("incomplete request body"),
            );
            return;
        }
    }
    let body = String::from_utf8_lossy(&buf[header_end..header_end + content_length]).to_string();
    let (path, query) = target.split_once('?').unwrap_or((target.as_str(), ""));
    let (code, ctype, payload) = if !request_allowed(&head) {
        (403, "application/json", err_json("forbidden origin/host"))
    } else if !request_authorized(&head, path, query, &app.token) {
        (
            403,
            "application/json",
            err_json("missing or wrong UI token; open the URL printed by the program"),
        )
    } else {
        handle(&app, &method, path, &body)
    };
    respond(&mut stream, code, ctype, &payload);
}

/// End of the request head (`\r\n\r\n`, or bare `\n\n` so an
/// LF-only client gets an answer instead of a 30s hang).
fn find_head_end(buf: &[u8]) -> Option<usize> {
    // Earliest terminator wins: preferring CRLFCRLF cut an
    // LF-terminated head at a CRLFCRLF inside the body
    // (parser differential, prior fuzz round).
    let crlf = buf.windows(4).position(|w| w == b"\r\n\r\n").map(|p| p + 4);
    let lf = buf.windows(2).position(|w| w == b"\n\n").map(|p| p + 2);
    match (crlf, lf) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

/// One read bounded by the overall connection deadline.
/// False = EOF, error, or deadline exceeded.
fn read_more(
    stream: &mut TcpStream,
    buf: &mut Vec<u8>,
    chunk: &mut [u8],
    deadline: std::time::Instant,
) -> bool {
    let remaining = deadline.saturating_duration_since(std::time::Instant::now());
    if remaining.is_zero() {
        return false;
    }
    let _ = stream.set_read_timeout(Some(remaining));
    match stream.read(chunk) {
        Ok(0) | Err(_) => false,
        Ok(n) => {
            buf.extend_from_slice(&chunk[..n]);
            true
        }
    }
}

fn header_values<'a>(head: &'a str, name: &str) -> Vec<&'a str> {
    head.lines()
        .filter_map(|l| {
            let (k, v) = l.split_once(':')?;
            if k.trim().eq_ignore_ascii_case(name) {
                Some(v.trim())
            } else {
                None
            }
        })
        .collect()
}

/// Drain what the client already sent so closing the socket
/// does not RST an error response away before it is read.
fn drain_client(stream: &mut TcpStream) {
    let _ = stream.shutdown(std::net::Shutdown::Write);
    let _ = stream.set_read_timeout(Some(Duration::from_millis(200)));
    let mut sink = [0u8; 8192];
    let mut drained = 0usize;
    while drained < 2_000_000 {
        match stream.read(&mut sink) {
            Ok(0) | Err(_) => break,
            Ok(n) => drained += n,
        }
    }
}

fn respond(stream: &mut TcpStream, code: u16, ctype: &str, payload: &str) {
    let reason = match code {
        200 => "OK",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        409 => "Conflict",
        413 => "Payload Too Large",
        431 => "Request Header Fields Too Large",
        503 => "Service Unavailable",
        502 => "Bad Gateway",
        _ => "Error",
    };
    let resp = format!(
        "HTTP/1.1 {code} {reason}\r\nContent-Type: {ctype}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n{payload}",
        payload.len()
    );
    let _ = stream.write_all(resp.as_bytes());
}

/// Entry point for `symbol-engine ui [--host H] [--port P]`.
pub fn cmd_ui(args: &[String]) -> Result<String, String> {
    let mut host = "127.0.0.1".to_string();
    let mut port: u16 = 7878;
    let mut seen: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            flag @ ("--host" | "--port") if i + 1 < args.len() => {
                if seen.contains(&flag) {
                    return Err(format!("duplicate ui argument {flag}"));
                }
                seen.push(flag);
                if flag == "--host" {
                    host = args[i + 1].clone();
                } else {
                    port = args[i + 1].parse().map_err(|_| "bad --port".to_string())?;
                }
                i += 2;
            }
            other => {
                return Err(format!(
                    "unknown ui argument {other:?} (expected --host H --port P)"
                ))
            }
        }
    }
    if host != "127.0.0.1" && host != "localhost" {
        eprintln!("warning: binding {host} exposes the UI (and the connected key's spending) to the network");
    }
    let listener = TcpListener::bind((host.as_str(), port))
        .map_err(|e| format!("cannot bind {host}:{port}: {e}"))?;
    // --port 0 binds an ephemeral port; the printed/opened URL
    // must carry the real one, not 0 (fuzz 2026-12-23). An
    // IPv6 host needs brackets in the URL.
    let port = listener.local_addr().map(|a| a.port()).unwrap_or(port);
    let token = generate_token();
    let url_host = if host.contains(':') && !host.starts_with('[') {
        format!("[{host}]")
    } else {
        host.clone()
    };
    let url = format!("http://{url_host}:{port}/?t={token}");
    println!("Mizan UI: {url}  (Ctrl-C to stop; the API key stays in memory only; the token in this URL is the UI password for this run — do not share it)");
    open_browser(&url);
    let app = Arc::new(App::new(token));
    for stream in listener.incoming() {
        match stream {
            Ok(mut s) => {
                // Bound handler threads: excess connections get
                // an immediate 503 instead of a thread each.
                if app.active.fetch_add(1, Ordering::SeqCst) >= 64 {
                    app.active.fetch_sub(1, Ordering::SeqCst);
                    respond(
                        &mut s,
                        503,
                        "application/json",
                        &err_json("too many connections"),
                    );
                    continue;
                }
                let app = Arc::clone(&app);
                std::thread::spawn(move || {
                    serve_conn(Arc::clone(&app), s);
                    app.active.fetch_sub(1, Ordering::SeqCst);
                });
            }
            Err(_) => continue,
        }
    }
    Ok(String::new())
}

/// Best-effort: open the UI in the default browser so a
/// double-clicked download lands on the page with no typing.
/// Failure is silent — the printed URL always works manually.
/// Only ever called with our own loopback URL, never user input.
fn open_browser(url: &str) {
    fn quiet(cmd: &mut std::process::Command) {
        let _ = cmd
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn();
    }
    #[cfg(target_os = "windows")]
    quiet(std::process::Command::new("cmd").args(["/C", "start", "", url]));
    #[cfg(target_os = "macos")]
    quiet(std::process::Command::new("open").arg(url));
    #[cfg(all(unix, not(target_os = "macos")))]
    quiet(std::process::Command::new("xdg-open").arg(url));
}

/// Embedded Arabic-first accessible page. No external assets.
const PAGE: &str = include_str!("ui.html");

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn status_never_echoes_key() {
        let mut app = App::new("test-token".into());
        *app.session.get_mut().unwrap() = Some(Session {
            base_url: "https://example.invalid/v1".into(),
            model: "m".into(),
            api_key: "SECRET-KEY-123".into(),
            demo: false,
        });
        let s = status_json(&app);
        assert!(!s.contains("SECRET-KEY-123"), "key leaked in status: {s}");
        assert!(s.contains("\"key_present\":true"));
    }

    #[test]
    fn origin_host_gate_blocks_csrf_and_rebinding() {
        // Local page / curl: allowed.
        assert!(request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: 127.0.0.1:7878\r\nOrigin: http://127.0.0.1:7878\r\n\r\n"));
        assert!(request_allowed("GET / HTTP/1.1\r\n\r\n"));
        assert!(request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: localhost:7878\r\n\r\n"
        ));
        // Attacker website POSTing to loopback: blocked.
        assert!(!request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: 127.0.0.1:7878\r\nOrigin: https://evil.example\r\n\r\n"));
        // DNS rebinding: attacker domain in Host: blocked.
        assert!(!request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: evil.example:7878\r\n\r\n"
        ));
        // Explicit LAN bind via IP literal: still allowed.
        assert!(request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: 192.168.1.5:7878\r\nOrigin: http://192.168.1.5:7878\r\n\r\n"));
        // Attacker site served from a bare public IP literal:
        // blocked (an earlier "any IP is local" check allowed it).
        assert!(!request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: 127.0.0.1:7878\r\nOrigin: http://93.184.216.34\r\n\r\n"));
        // Another LAN host's page is not this server: blocked.
        assert!(!request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: 192.168.1.5:7878\r\nOrigin: http://192.168.1.9:7878\r\n\r\n"));
        // Opaque origin: blocked.
        assert!(!request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: 127.0.0.1:7878\r\nOrigin: null\r\n\r\n"
        ));
    }

    #[test]
    fn provider_url_gate_blocks_ssrf_shapes() {
        assert!(validate_provider_url("https://openrouter.ai/api/v1/models").is_ok());
        assert!(validate_provider_url("http://127.0.0.1:11434/v1/chat/completions").is_ok());
        assert!(validate_provider_url("file:///tmp/x/models").is_err());
        assert!(validate_provider_url(
            "http://169.254.169.254/latest/meta-data/iam/security-credentials#/models"
        )
        .is_err());
        assert!(validate_provider_url("https://user:pass@example.com/v1").is_err());
        assert!(validate_provider_url("https://example.com/v1?x=1").is_err());
        assert!(validate_provider_url("gopher://example.com/").is_err());
    }

    #[test]
    fn scoring_exact_and_partial() {
        let ideal = vec!["red=+,blue=-".to_string(), "blue=-,red=+".to_string()];
        assert_eq!(
            score_reply(&ideal, "red=+,blue=-\nblue=-,red=+"),
            (1.0, 0.0)
        );
        // Right cells, wrong form: content error 0, verdict 0.
        let (v, e) = score_reply(&ideal, "red=+ blue=-\nblue=- red=+");
        assert_eq!((v, e), (0.0, 0.0));
        // Blank line alone: declared equivalence, verdict stays 1.
        let (v, e) = score_reply(&ideal, "red=+,blue=-\n\nblue=-,red=+");
        assert_eq!((v, e), (1.0, 0.0));
        let (v, e) = score_reply(&ideal, " red=+,blue=- \nblue=-,red=+ ");
        assert_eq!((v, e), (1.0, 0.0));
        let (v, e) = score_reply(&ideal, "red=+,blue=-\nblue=-,blue=-");
        assert_eq!(v, 0.0);
        assert!((e - 0.25).abs() < 1e-9);
        assert_eq!(score_reply(&ideal, ""), (0.0, 1.0));
        // Plain-symbol rows: content error is per cell, not
        // per row (audit 2026-12-20); verdict exact-lines only.
        let plain = vec!["+.+.".to_string(), ".+.+".to_string()];
        assert_eq!(score_reply(&plain, "+.+.\n.+.+"), (1.0, 0.0));
        let (v, e) = score_reply(&plain, "-.+.\n.+.+");
        assert_eq!(v, 0.0);
        assert!((e - 0.125).abs() < 1e-9, "{e}");
        let (v, e) = score_reply(&plain, "+ . + .\n.+.+");
        assert_eq!(v, 0.0);
        assert_eq!(e, 0.0);
    }

    #[test]
    fn extract_reply_and_errors() {
        let body = r#"{"choices":[{"message":{"content":"hello"}}]}"#;
        assert_eq!(extract_reply(body).unwrap(), "hello");
        assert!(extract_reply(r#"{"error":{"message":"quota"}}"#).is_err());
        assert!(extract_reply("not json").is_err());
        // Gap-5 attrition regression: failed/empty-no-usage is
        // provider no-data; empty with positive usage is a
        // genuine model zero; real text with failed finish is
        // no-data under the locked rule.
        assert!(extract_reply(
            r#"{"choices":[{"message":{"content":""},"finish_reason":"failed"}]}"#
        )
        .is_err());
        assert!(extract_reply(r#"{"choices":[{"message":{"content":""}}]}"#).is_err());
        assert_eq!(
            extract_reply(
                r#"{"choices":[{"message":{"content":""}}],"usage":{"completion_tokens":3}}"#
            )
            .unwrap(),
            ""
        );
        assert!(extract_reply(
            r#"{"choices":[{"message":{"content":"real text"},"finish_reason":"failed"}]}"#
        )
        .is_err());
        assert_eq!(
            extract_reply(r#"{"choices":[{"message":{"content":"ok"},"finish_reason":"stop"}]}"#)
                .unwrap(),
            "ok"
        );
    }

    #[test]
    fn run_json_live_and_final_fields() {
        let mut run = RunState {
            running: true,
            total: 2,
            ..Default::default()
        };
        run.results.push(TaskResult {
            family: "symmetry".into(),
            size: 13,
            prompt: "p".into(),
            reply: "r".into(),
            verdict: 1.0,
            content_error: 0.0,
            provider_error: None,
        });
        let j = run.to_json();
        for field in [
            "\"strict\":1",
            "\"per_family\"",
            "\"strength_range\"",
            "\"weakness_range\"",
            "\"transcript\"",
            "\"weakness_profile\"",
        ] {
            assert!(j.contains(field), "missing {field} in {j}");
        }
    }

    #[test]
    fn empty_and_all_provider_error_runs_are_no_data_not_perfect() {
        // Empty run: mean content error is null, not 0.0000.
        let empty = RunState::default().to_json();
        assert!(empty.contains("\"scored\":0"), "{empty}");
        assert!(empty.contains("\"mean_content_error\":null"), "{empty}");
        // All tasks provider-error: family stays visible with
        // total 0 / null mean, transcript verdict is null.
        let mut run = RunState {
            done: true,
            total: 2,
            ..Default::default()
        };
        for _ in 0..2 {
            run.results.push(TaskResult {
                family: "symmetry".into(),
                size: 13,
                prompt: "p".into(),
                reply: String::new(),
                verdict: 0.0,
                content_error: 1.0,
                provider_error: Some("quota".into()),
            });
        }
        let j = run.to_json();
        assert!(j.contains("\"scored\":0"), "{j}");
        assert!(j.contains("\"provider_errors\":2"), "{j}");
        assert!(j.contains("\"mean_content_error\":null"), "{j}");
        assert!(
            j.contains(
                "\"family\":\"symmetry\",\"strict\":0,\"total\":0,\"mean_content_error\":null,\"provider_errors\":2,\"engine_errors\":0"
            ),
            "{j}"
        );
        assert!(j.contains("\"verdict\":null,\"content_error\":null"), "{j}");
        assert!(!j.contains("\"weakness_range\":[\"symmetry\"]"), "{j}");
    }

    #[test]
    fn page_never_renders_null_mean_as_zero_percent() {
        // The backend sends null mean_content_error for empty /
        // all-provider-error runs; the page must show no-data,
        // never (100*null).toFixed(1) == "0.0%" (a perfect score
        // for no data). Pin the finite-only helpers and forbid
        // the old unguarded expressions.
        assert!(PAGE.contains("Number.isFinite(x)"), "finite guard missing");
        assert!(PAGE.contains("pct(s.mean_content_error)"), "{PAGE}");
        assert!(PAGE.contains("pct(f.mean_content_error)"));
        assert!(PAGE.contains("pct(t.content_error)"));
        for bad in [
            "(100*s.mean_content_error)",
            "(100*f.mean_content_error)",
            "(100*t.content_error)",
            "(100*m.fraction)",
            "(100*a.redundancy)",
            "r.space_log10.toFixed",
            "tokens_per_correct_step.toFixed",
        ] {
            assert!(!PAGE.contains(bad), "unguarded display expression: {bad}");
        }
        // Provider-only families and unequal denominators are
        // named in the report, and a run-level error is shown.
        assert!(PAGE.contains("f.provider_errors"));
        assert!(PAGE.contains("تنبيه مقارنة"));
        assert!(PAGE.contains("s.error"));
        assert!(PAGE.contains("لا بيانات مقاسة بعد"));
        // Clean-run wording is unchanged.
        assert!(PAGE.contains("صحيحة تمامًا من "));
        assert!(PAGE.contains("أخطاء مزود: 0"));
    }

    #[test]
    fn lock_recovers_from_poisoned_mutex() {
        // A holder panicking must not brick later locking.
        let mutex = Arc::new(Mutex::new(41_u32));
        let holder = Arc::clone(&mutex);
        let joined = std::thread::spawn(move || {
            let mut guard = lock(&holder);
            *guard += 1;
            panic!("simulated worker panic while holding the lock");
        })
        .join();
        assert!(joined.is_err());
        assert_eq!(*lock(&mutex), 42);
    }

    #[test]
    fn run_json_carries_identity_and_nulls_before_any_run() {
        // Before any run: identity is null (no data), never an
        // invented preset/count/seed.
        let empty = RunState::default().to_json();
        for field in [
            "\"preset\":null",
            "\"requested_count\":null",
            "\"seed_start\":null",
        ] {
            assert!(empty.contains(field), "missing {field} in {empty}");
        }
        // A started run reports exactly what was chosen, so two
        // runs with different task sets are visibly different.
        let run = RunState {
            done: true,
            total: 12,
            preset: Some("hard".into()),
            requested_count: Some(12),
            seed_start: Some(424_242),
            ..Default::default()
        };
        let j = run.to_json();
        for field in [
            "\"preset\":\"hard\"",
            "\"requested_count\":12",
            "\"seed_start\":424242",
            "\"total\":12",
            "\"completed\":0",
        ] {
            assert!(j.contains(field), "missing {field} in {j}");
        }
    }

    #[test]
    fn run_start_stores_identity_before_spawning() {
        // POST /api/run records preset/count/seed_start in the
        // run state synchronously (the worker thread may fail
        // with no session, but the identity is already known).
        let app = Arc::new(App::new("test-token".into()));
        let (code, _, _) = handle(
            &app,
            "POST",
            "/api/run",
            r#"{"preset":"hard","count":12,"seed_start":424242}"#,
        );
        assert_eq!(code, 200);
        let j = lock(&app.run).to_json();
        assert!(j.contains("\"preset\":\"hard\""), "{j}");
        assert!(j.contains("\"requested_count\":12"), "{j}");
        assert!(j.contains("\"seed_start\":424242"), "{j}");
    }

    #[test]
    fn page_report_prints_identity_and_range_counts() {
        // Final report names the run identity and warns that a
        // different seed/preset/count is a different task set.
        for needle in [
            "هوية التشغيل",
            "بذرة البداية",
            "مهام مطلوبة",
            "s.seed_start",
            "s.preset",
            "s.requested_count",
            "مجموعة مهام مختلفة",
            "نفس المسطرة",
        ] {
            assert!(PAGE.contains(needle), "report identity missing: {needle}");
        }
        // Strength/weakness families carry strict x/y counts
        // beside the 50% threshold, looked up from per_family.
        assert!(PAGE.contains("famByName"), "range count lookup missing");
        assert!(PAGE.contains("f.strict+'/'+f.total"), "strict x/y missing");
        assert!(PAGE.contains("50% فأكثر صحيحة تمامًا"));
        assert!(PAGE.contains("أقل من 50% صحيحة تمامًا"));
        // Missing identity renders as no data, never invented.
        assert!(PAGE.contains("v==null?'لا بيانات':v"));
    }

    #[test]
    fn models_json_counts_rows_without_id_as_skipped() {
        let body = r#"{"data":[{"id":"a"},{"pricing":{}},42,{"id":"b"}]}"#;
        let j = models_json(body, "https://openrouter.ai/api/v1", "all", "").unwrap();
        assert!(j.contains("\"total\":2"), "{j}");
        assert!(j.contains("\"skipped\":2"), "{j}");
    }

    #[test]
    fn provider_detection_key_and_site() {
        assert_eq!(detect_provider("sk-or-secret", "").0, "OpenRouter");
        assert_eq!(
            detect_provider("gsk_secret", "").1,
            "https://api.groq.com/openai/v1"
        );
        assert_eq!(detect_provider("AIzaSecret", "").0, "Google Gemini");
        // Ambiguous sk- resolved by site domain.
        assert_eq!(
            detect_provider("sk-secret", "https://platform.deepseek.com").0,
            "DeepSeek"
        );
        assert_eq!(
            detect_provider("", "https://openrouter.ai/keys").1,
            "https://openrouter.ai/api/v1"
        );
        assert_eq!(
            detect_provider("", "https://example.com").1,
            "https://example.com/v1"
        );
        assert_eq!(detect_provider("", "").3, "none");
        let j = detect_json("sk-or-SECRET-KEY-123", "");
        assert!(!j.contains("SECRET-KEY-123"), "key leaked in detect: {j}");
    }

    #[test]
    fn model_filter_free_paid_unknown() {
        let body = r#"{"data":[
          {"id":"a:free","pricing":{"prompt":"0","completion":"0"}},
          {"id":"b","pricing":{"prompt":"0.000001","completion":"0.000002"}},
          {"id":"c"}]}"#;
        let free = models_json(body, "https://openrouter.ai/api/v1", "free", "").unwrap();
        assert!(free.contains("a:free") && !free.contains("\"b\""));
        let paid = models_json(body, "https://openrouter.ai/api/v1", "paid", "").unwrap();
        assert!(paid.contains("\"b\"") && !paid.contains("a:free"));
        let all = models_json(body, "https://openrouter.ai/api/v1", "all", "").unwrap();
        assert!(all.contains("\"unknown\":1") && all.contains("\"total\":3"));
        // Local models are free; known paid provider defaults paid.
        assert!(models_json(body, "http://localhost:11434/v1", "free", "")
            .unwrap()
            .contains("\"c\""));
    }

    #[test]
    fn model_search_narrows_and_ranks_with_filter() {
        let body = r#"{"data":[
          {"id":"deepseek/deepseek-v4:free","pricing":{"prompt":"0","completion":"0"}},
          {"id":"openai/gpt-5","pricing":{"prompt":"1","completion":"2"}},
          {"id":"deepseek/deepseek-r2","pricing":{"prompt":"1","completion":"2"}},
          {"id":"meta/llama-deep","pricing":{"prompt":"0","completion":"0"}}]}"#;
        // First letters narrow to the matching family, prefix first.
        let r = models_json(body, "https://openrouter.ai/api/v1", "all", "de").unwrap();
        assert!(r.contains("\"shown\":3"), "{r}");
        assert!(r.find("deepseek/deepseek-r2").unwrap() < r.find("meta/llama-deep").unwrap());
        // Search composes with the free/paid filter.
        let free = models_json(body, "https://openrouter.ai/api/v1", "free", "deep").unwrap();
        assert!(free.contains("deepseek-v4:free") && !free.contains("deepseek-r2"));
        let paid = models_json(body, "https://openrouter.ai/api/v1", "paid", "gpt").unwrap();
        assert!(paid.contains("openai/gpt-5") && paid.contains("\"shown\":1"));
        // No match is an empty shown list, counts still complete.
        let none = models_json(body, "https://openrouter.ai/api/v1", "all", "zzz").unwrap();
        assert!(none.contains("\"shown\":0") && none.contains("\"total\":4"));
        assert_eq!(model_search_rank("openai/gpt-5", "gpt"), Some(1));
        assert_eq!(model_search_rank("openai/gpt-5", ""), Some(3));
    }

    #[test]
    fn page_is_arabic_accessible() {
        assert!(PAGE.contains("dir=\"rtl\""));
        assert!(PAGE.contains("aria-live"));
        assert!(PAGE.contains("ميزان"));
        // Model search box: type first letters, narrow, click to pick.
        assert!(PAGE.contains("model-search"));
        assert!(PAGE.contains("model-results"));
        assert!(PAGE.contains("renderModels"));
    }

    #[test]
    fn nonfinite_result_values_render_null_and_skip_means() {
        // A scorer returning NaN content error (empty-evidence
        // reports now carry NaN upstream) or NaN verdict makes
        // that row an engine error: it must not poison the
        // family/run mean, enter the scored denominator, or
        // emit bare NaN tokens (invalid JSON the page cannot
        // parse at all).
        let mut run = RunState {
            done: true,
            total: 3,
            ..Default::default()
        };
        for (verdict, content_error) in [(1.0, 0.0), (0.0, f64::NAN), (f64::NAN, 0.5)] {
            run.results.push(TaskResult {
                family: "relational-rules".into(),
                size: 13,
                prompt: "p".into(),
                reply: "r".into(),
                verdict,
                content_error,
                provider_error: None,
            });
        }
        let j = run.to_json();
        assert!(!j.contains("NaN") && !j.contains("inf"), "{j}");
        // Both NaN rows (verdict and content error) are engine
        // errors: excluded from the scored total and the mean,
        // counted in engine_errors. Mean over the one scored
        // row (error 0) only.
        assert!(j.contains("\"scored\":1"), "{j}");
        assert!(j.contains("\"engine_errors\":2"), "{j}");
        assert!(j.contains("\"mean_content_error\":0.0000"), "{j}");
        assert!(
            j.contains("\"family\":\"relational-rules\",\"strict\":1,\"total\":1,\"mean_content_error\":0.0000,\"provider_errors\":0,\"engine_errors\":2"),
            "{j}"
        );
        // NaN rows show null verdict/content error in transcript.
        assert_eq!(
            j.matches("\"verdict\":null,\"content_error\":null").count(),
            2,
            "{j}"
        );
        // All-nonfinite family: mean is null (no data), not NaN.
        let mut run = RunState {
            done: true,
            total: 1,
            ..Default::default()
        };
        run.results.push(TaskResult {
            family: "relational-rules".into(),
            size: 13,
            prompt: "p".into(),
            reply: "r".into(),
            verdict: 0.0,
            content_error: f64::INFINITY,
            provider_error: None,
        });
        let j = run.to_json();
        // The inf content error alone: no scored rows at all.
        assert!(j.contains("\"scored\":0"), "{j}");
        assert!(j.contains("\"engine_errors\":1"), "{j}");
        assert!(j.contains("\"mean_content_error\":null"), "{j}");
        assert!(!j.contains("inf"), "{j}");
    }

    use engine_core::fnv1a;

    fn row(
        family: &str,
        verdict: f64,
        content_error: f64,
        provider_error: Option<&str>,
    ) -> TaskResult {
        TaskResult {
            family: family.into(),
            size: 13,
            prompt: "p".into(),
            reply: "r".into(),
            verdict,
            content_error,
            provider_error: provider_error.map(str::to_string),
        }
    }

    #[test]
    fn valid_run_json_fingerprint() {
        // Fixed valid run (strict + failed + provider error):
        // bytes must not move except the explicitly added
        // engine_errors count fields (0 here).
        let run = RunState {
            done: true,
            total: 3,
            preset: Some("hard".into()),
            requested_count: Some(3),
            seed_start: Some(7),
            results: vec![
                row("relational-rules", 1.0, 0.0, None),
                row("relational-rules", 0.0, 0.5, None),
                TaskResult {
                    reply: String::new(),
                    ..row("symmetry", 0.0, 1.0, Some("quota"))
                },
            ],
            ..Default::default()
        };
        let j = run.to_json();
        assert_eq!(
            j,
            "{\"running\":false,\"done\":true,\"run_id\":0,\"cancelled\":false,\"preset\":\"hard\",\"requested_count\":3,\"seed_start\":7,\"total\":3,\"completed\":3,\"strict\":1,\"scored\":2,\"provider_errors\":1,\"engine_errors\":0,\"mean_content_error\":0.2500,\"per_family\":[{\"family\":\"relational-rules\",\"strict\":1,\"total\":2,\"mean_content_error\":0.2500,\"provider_errors\":0,\"engine_errors\":0},{\"family\":\"symmetry\",\"strict\":0,\"total\":0,\"mean_content_error\":null,\"provider_errors\":1,\"engine_errors\":0}],\"strength_range\":[\"relational-rules\"],\"weakness_range\":[],\"weakness_profile\":null,\"transcript\":[{\"family\":\"relational-rules\",\"size\":13,\"prompt\":\"p\",\"reply\":\"r\",\"verdict\":1,\"content_error\":0.0000,\"provider_error\":null},{\"family\":\"relational-rules\",\"size\":13,\"prompt\":\"p\",\"reply\":\"r\",\"verdict\":0,\"content_error\":0.5000,\"provider_error\":null},{\"family\":\"symmetry\",\"size\":13,\"prompt\":\"p\",\"reply\":\"\",\"verdict\":null,\"content_error\":null,\"provider_error\":\"quota\"}],\"error\":null}"
        );
        assert_eq!(j.len(), 931, "fingerprint len {}", j.len());
        assert_eq!(
            fnv1a(&j),
            0x2fda_b105_8890_6639,
            "fingerprint {:016x}",
            fnv1a(&j)
        );
    }

    #[test]
    fn nonfinite_verdict_rows_are_engine_errors_not_model_failures() {
        // 4 valid rows (3 strict, 1 failed) + 1 NaN-verdict row
        // + 1 inf-verdict row + 1 provider-error row. The two
        // non-finite verdicts are engine errors: excluded from
        // the scored denominator and from the mean, counted in
        // their own engine_errors count, never model failures.
        // completed(7) = scored(4) + provider_errors(1)
        //              + engine_errors(2).
        let run = RunState {
            done: true,
            total: 7,
            preset: Some("hard".into()),
            requested_count: Some(7),
            seed_start: Some(7),
            results: vec![
                row("symmetry", 1.0, 0.0, None),
                row("symmetry", 1.0, 0.0, None),
                row("symmetry", 1.0, 0.0, None),
                row("symmetry", 0.0, 0.5, None),
                row("relational-rules", f64::NAN, 0.5, None),
                row("relational-rules", f64::INFINITY, 0.0, None),
                row("relational-rules", 0.0, 1.0, Some("quota")),
            ],
            ..Default::default()
        };
        let j = run.to_json();
        for field in [
            "\"requested_count\":7",
            "\"total\":7",
            "\"completed\":7",
            "\"strict\":3",
            "\"scored\":4",
            "\"provider_errors\":1",
            "\"engine_errors\":2",
            // Mean over the 4 scored rows only: 0.5/4. The NaN
            // row's finite 0.5 error must not enter it.
            "\"mean_content_error\":0.1250",
            "{\"family\":\"relational-rules\",\"strict\":0,\"total\":0,\"mean_content_error\":null,\"provider_errors\":1,\"engine_errors\":2}",
            "{\"family\":\"symmetry\",\"strict\":3,\"total\":4,\"mean_content_error\":0.1250,\"provider_errors\":0,\"engine_errors\":0}",
            "\"strength_range\":[\"symmetry\"]",
            "\"weakness_range\":[]",
            // Engine-error transcript rows: no verdict, no
            // content error, no provider error, reply kept.
            "\"reply\":\"r\",\"verdict\":null,\"content_error\":null,\"provider_error\":null",
        ] {
            assert!(j.contains(field), "missing {field} in {j}");
        }
        assert!(!j.contains("NaN") && !j.contains("inf"), "{j}");
    }

    #[test]
    fn all_nonfinite_verdict_and_empty_runs_are_no_data() {
        // All verdicts non-finite (+ one provider row whose
        // verdict is also NaN: counted once, as provider):
        // scored 0, no-data mean, no strength/weakness family.
        let run = RunState {
            done: true,
            total: 3,
            results: vec![
                row("symmetry", f64::NAN, 0.5, None),
                row("symmetry", f64::NEG_INFINITY, 0.0, None),
                row("symmetry", f64::NAN, 1.0, Some("quota")),
            ],
            ..Default::default()
        };
        let j = run.to_json();
        for field in [
            "\"completed\":3",
            "\"strict\":0",
            "\"scored\":0",
            "\"provider_errors\":1",
            "\"engine_errors\":2",
            "\"mean_content_error\":null",
            "{\"family\":\"symmetry\",\"strict\":0,\"total\":0,\"mean_content_error\":null,\"provider_errors\":1,\"engine_errors\":2}",
            "\"strength_range\":[]",
            "\"weakness_range\":[]",
            "\"weakness_profile\":null",
        ] {
            assert!(j.contains(field), "missing {field} in {j}");
        }
        // Empty run: every count zero, mean no-data.
        let j = RunState::default().to_json();
        for field in [
            "\"completed\":0",
            "\"strict\":0",
            "\"scored\":0",
            "\"provider_errors\":0",
            "\"engine_errors\":0",
            "\"mean_content_error\":null",
        ] {
            assert!(j.contains(field), "missing {field} in {j}");
        }
    }

    #[test]
    fn invalid_verdict_or_content_rows_are_engine_errors() {
        // Contract: a scored row needs verdict exactly 0 or 1
        // and content error finite in [0, 1]. Anything else
        // without a provider error is an engine error, excluded
        // from denominator, mean, ranges and profile alike.
        // Verdict 1 with content error > 0 is also an engine
        // error: both producers guarantee it cannot happen
        // (score_reply is exact-only; the registry rejects
        // verdict 1 below content 1). Verdict 0 with content
        // error 0 stays scored: content-perfect form slips are
        // legitimate and the registry explicitly allows them.
        // 3 valid + 3 odd verdicts (0.5, -1, 2) + 4 bad
        // content errors (NaN, inf, -0.5, 1.5) + 1 inconsistent
        // (1, 0.25) + 3 provider rows carrying such values
        // (counted once, as provider).
        // completed(14) = scored(3) + provider(3) + engine(8).
        let valid = vec![
            row("symmetry", 1.0, 0.0, None),
            row("symmetry", 0.0, 0.5, None),
            row("symmetry", 0.0, 0.0, None),
        ];
        let mut results = valid.clone();
        results.extend([
            row("bad-verdict", 0.5, 0.0, None),
            row("bad-verdict", -1.0, 0.5, None),
            row("bad-verdict", 2.0, 0.0, None),
            row("bad-content", 0.0, f64::NAN, None),
            row("bad-content", 0.0, f64::INFINITY, None),
            row("bad-content", 0.0, -0.5, None),
            row("bad-content", 0.0, 1.5, None),
            row("inconsistent", 1.0, 0.25, None),
            row("bad-verdict", 0.5, f64::NAN, Some("quota")),
            row("bad-content", 1.0, 1.5, Some("quota")),
            row("inconsistent", 2.0, -1.0, Some("quota")),
        ]);
        let run = RunState {
            done: true,
            total: 14,
            results,
            ..Default::default()
        };
        let j = run.to_json();
        for field in [
            "\"completed\":14",
            // Strict counts scored verdict-1 rows only: the
            // inconsistent row and the provider row carrying
            // verdict 1 must not inflate it.
            "\"strict\":1",
            "\"scored\":3",
            "\"provider_errors\":3",
            "\"engine_errors\":8",
            // Mean over the 3 scored rows only: 0.5/3.
            "\"mean_content_error\":0.1667",
            "{\"family\":\"bad-content\",\"strict\":0,\"total\":0,\"mean_content_error\":null,\"provider_errors\":1,\"engine_errors\":4}",
            "{\"family\":\"bad-verdict\",\"strict\":0,\"total\":0,\"mean_content_error\":null,\"provider_errors\":1,\"engine_errors\":3}",
            "{\"family\":\"inconsistent\",\"strict\":0,\"total\":0,\"mean_content_error\":null,\"provider_errors\":1,\"engine_errors\":1}",
            "{\"family\":\"symmetry\",\"strict\":1,\"total\":3,\"mean_content_error\":0.1667,\"provider_errors\":0,\"engine_errors\":0}",
            "\"strength_range\":[]",
            "\"weakness_range\":[\"symmetry\"]",
        ] {
            assert!(j.contains(field), "missing {field} in {j}");
        }
        assert!(!j.contains("NaN") && !j.contains("inf"), "{j}");
        // Engine-error transcript rows: nulls, reply kept, no
        // provider error invented. 8 engine + 3 provider rows
        // carry null verdict/content error; 3 valid rows do not.
        assert_eq!(
            j.matches("\"verdict\":null,\"content_error\":null").count(),
            11,
            "{j}"
        );
        assert_eq!(
            j.matches("\"verdict\":null,\"content_error\":null,\"provider_error\":null")
                .count(),
            8,
            "{j}"
        );
        // Weakness profile sees the valid rows only: identical
        // to the profile of a run with just those rows.
        let profile_of = |json: &str| {
            let start = json.find("\"weakness_profile\":").unwrap() + 19;
            let end = json[start..].find(",\"transcript\"").unwrap() + start;
            json[start..end].to_string()
        };
        let valid_only = RunState {
            done: true,
            total: 3,
            results: valid,
            ..Default::default()
        }
        .to_json();
        assert_eq!(profile_of(&j), profile_of(&valid_only), "{j}");
    }

    #[test]
    fn ui_token_gates_page_and_api() {
        let tok = "0123456789abcdef0123456789abcdef";
        // Page: only with the token in the printed URL.
        assert!(request_authorized(
            "GET /?t=x HTTP/1.1\r\n\r\n",
            "/",
            &format!("t={tok}"),
            tok
        ));
        assert!(!request_authorized("GET / HTTP/1.1\r\n\r\n", "/", "", tok));
        assert!(!request_authorized(
            "GET / HTTP/1.1\r\n\r\n",
            "/",
            "t=wrongwrongwrongwrongwrongwrong12",
            tok
        ));
        // API: only with the header the page sends. No open
        // health/status route: wrong/absent token is rejected
        // everywhere, correct token still works (refutation).
        let good = format!("GET /api/status HTTP/1.1\r\nX-Mizan-Token: {tok}\r\n\r\n");
        assert!(request_authorized(&good, "/api/status", "", tok));
        assert!(!request_authorized(
            "GET /api/status HTTP/1.1\r\n\r\n",
            "/api/status",
            "",
            tok
        ));
        assert!(!request_authorized(
            "POST /api/run HTTP/1.1\r\nX-Mizan-Token: nope\r\n\r\n",
            "/api/run",
            "",
            tok
        ));
        // Query token does not authorize API calls, header does
        // not authorize the page: each channel is separate.
        assert!(!request_authorized(
            "GET /api/status HTTP/1.1\r\n\r\n",
            "/api/status",
            &format!("t={tok}"),
            tok
        ));
        // Generated tokens: 128-bit hex, fresh per process start.
        let (a, b) = (generate_token(), generate_token());
        assert_eq!(a.len(), 32);
        assert!(a.chars().all(|c| c.is_ascii_hexdigit()));
        assert_ne!(a, b);
        // Token never leaks into status JSON or the static page.
        let app = App::new(tok.into());
        assert!(!status_json(&app).contains(tok));
        assert!(!PAGE.contains(tok));
        assert!(PAGE.contains("X-Mizan-Token"));
        assert!(PAGE.contains("sessionStorage"));
    }

    #[test]
    fn cancel_wrong_id_finished_and_correct() {
        let app = Arc::new(App::new("test-token".into()));
        // No run yet / finished run: idempotent no-op, flag stays
        // clear so the next run is not poisoned.
        let (code, payload) = request_cancel(&app, None);
        assert_eq!(code, 200);
        assert!(payload.contains("\"cancelled\":false"), "{payload}");
        assert!(!app.cancel.load(Ordering::SeqCst));
        // Running run 1: wrong id cancels nothing.
        let id = begin_run(&app, "easy", 12, 1);
        assert_eq!(id, 1);
        let (code, _) = request_cancel(&app, Some(999));
        assert_eq!(code, 409);
        assert!(!app.cancel.load(Ordering::SeqCst));
        assert!(!lock(&app.run).cancelled);
        // Correct id cancels; status JSON labels it.
        let (code, payload) = request_cancel(&app, Some(id));
        assert_eq!(code, 200);
        assert!(payload.contains("\"cancelled\":true"), "{payload}");
        assert!(app.cancel.load(Ordering::SeqCst));
        let j = lock(&app.run).to_json();
        assert!(j.contains("\"run_id\":1"), "{j}");
        assert!(j.contains("\"cancelled\":true"), "{j}");
        // Next run: new id, flag cleared (cancel does not leak
        // into it), session untouched.
        let id2 = begin_run(&app, "easy", 12, 2);
        assert_eq!(id2, 2);
        assert!(!app.cancel.load(Ordering::SeqCst));
        assert!(!cancel_requested(&app, id2));
        // Endpoint shape through handle().
        let (code, _, payload) = handle(&app, "POST", "/api/run/cancel", "{\"run_id\":2}");
        assert_eq!(code, 200);
        assert!(payload.contains("\"cancelled\":true"), "{payload}");
        let (code, _, _) = handle(&app, "POST", "/api/run/cancel", "not json");
        assert_eq!(code, 400);
    }

    #[test]
    fn cancelled_run_makes_no_provider_calls() {
        // Demo session + cancel already requested before the
        // worker starts: zero tasks run, run ends done+cancelled,
        // completed 0 of total (no-data, not failures).
        let app = Arc::new(App::new("test-token".into()));
        *lock(&app.session) = Some(Session {
            base_url: "demo".into(),
            model: "demo-model".into(),
            api_key: String::new(),
            demo: true,
        });
        let id = begin_run(&app, "easy", 4, 7);
        let (code, _) = request_cancel(&app, Some(id));
        assert_eq!(code, 200);
        run_measurement(Arc::clone(&app), "easy".into(), 4, 7);
        let run = lock(&app.run);
        assert!(run.done && !run.running && run.cancelled);
        assert_eq!(run.results.len(), 0);
        assert!(run.total > 0);
        // Disconnect during a run also cancels it (the worker's
        // session clone must not keep spending the dropped key).
        drop(run);
        let id = begin_run(&app, "easy", 4, 8);
        let (code, _, _) = handle(&app, "POST", "/api/disconnect", "{}");
        assert_eq!(code, 200);
        assert!(cancel_requested(&app, id));
        assert!(lock(&app.session).is_none());
    }

    #[test]
    fn cancel_kills_in_flight_provider_call() {
        // A provider endpoint that accepts and never answers:
        // without cancel this would block for curl's 120s
        // max-time; cancel must kill it promptly.
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        std::thread::spawn(move || {
            if let Ok((stream, _)) = listener.accept() {
                std::thread::sleep(Duration::from_secs(30));
                drop(stream);
            }
        });
        let cancel = Arc::new(AtomicBool::new(false));
        let flag = Arc::clone(&cancel);
        std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(300));
            flag.store(true, Ordering::SeqCst);
        });
        let started = std::time::Instant::now();
        let err = provider_http(
            "POST",
            &format!("http://127.0.0.1:{port}/v1/chat/completions"),
            "",
            Some("{}"),
            Some(&cancel),
        )
        .unwrap_err();
        assert_eq!(err, CANCELLED);
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "cancel took {:?}",
            started.elapsed()
        );
    }

    #[test]
    fn page_escapes_every_interpolated_string() {
        // The escaper itself: exactly the five HTML-significant
        // characters, so Arabic and grid symbols are untouched.
        assert!(PAGE.contains("replace(/[&<>\"']/g"), "escaper missing");
        for entity in ["&amp;", "&lt;", "&gt;", "&quot;", "&#39;"] {
            assert!(PAGE.contains(entity), "entity missing: {entity}");
        }
        // Every user/model/server string that reaches innerHTML
        // goes through esc(); the raw concatenations that were
        // the XSS hole (error text, preset, family, model names,
        // patterns, certificate) must not reappear.
        for raw in [
            // textContent uses of r.error are safe; the HTML
            // concatenation shape is the hole.
            "خطأ: '+r.error+'</p>",
            "'+e.message+'",
            "'+t.family+",
            "'+f.family+",
            "'+s.preset",
            "'+m.model+",
            "'+a.model+",
            "'+p.pattern+",
            "'+p.intent+",
            "'+r.certificate+",
            "'+r.mode+",
            "'+r.report.stop_reason+",
            "'+i.id+",
            "'+a.first_error+",
        ] {
            assert!(!PAGE.contains(raw), "unescaped interpolation: {raw}");
        }
        for wrapped in [
            "esc(r.error)",
            "esc(t.family)",
            "esc(s.preset)",
            "esc(m.model)",
            "esc(a.model)",
            "esc(r.certificate)",
        ] {
            assert!(PAGE.contains(wrapped), "missing {wrapped}");
        }
        // Prompt/reply stay textContent (never innerHTML), and
        // the cancel button is wired to the run id.
        assert!(PAGE.contains("p.textContent"));
        assert!(PAGE.contains("id=\"cancel\""));
        assert!(PAGE.contains("/api/run/cancel"));
        assert!(PAGE.contains("run_id:currentRunId"));
    }

    #[test]
    fn json_layer_preserves_arabic_symbols_and_markup_as_data() {
        // Markup, quotes, Arabic and grid symbols in model/user
        // text are data: JSON round-trips them exactly (the page
        // then renders via esc()/textContent, never as HTML).
        let nasty = "<img src=x onerror=\"alert(1)\"> ي +.#= \\ \n";
        let j = err_json(nasty);
        let v = JsonValue::parse(&j).unwrap();
        assert_eq!(v.get("error").and_then(|x| x.as_str()), Some(nasty));
        assert!(j.contains('ي'), "Arabic must not be mangled: {j}");
        let mut run = RunState {
            done: true,
            total: 1,
            ..Default::default()
        };
        run.results.push(TaskResult {
            family: "symmetry".into(),
            size: 13,
            prompt: "ارسم ي".into(),
            reply: nasty.into(),
            verdict: 0.0,
            content_error: 0.5,
            provider_error: None,
        });
        let j = run.to_json();
        let v = JsonValue::parse(&j).unwrap();
        let transcript = match v.get("transcript") {
            Some(JsonValue::Arr(a)) => a,
            _ => panic!("no transcript in {j}"),
        };
        assert_eq!(
            transcript[0].get("reply").and_then(|x| x.as_str()),
            Some(nasty)
        );
        assert_eq!(
            transcript[0].get("prompt").and_then(|x| x.as_str()),
            Some("ارسم ي")
        );
    }

    #[test]
    fn page_shows_engine_errors_as_not_measured() {
        // The page names the engine-error count separately
        // whenever it is nonzero and treats it as unequal
        // denominators; clean-run wording is unchanged.
        for needle in [
            "s.engine_errors",
            "f.engine_errors",
            "حكم أو خطأ محتوى غير صالح",
            "لم تدخل المقام",
        ] {
            assert!(
                PAGE.contains(needle),
                "page engine-error handling missing: {needle}"
            );
        }
        assert!(PAGE.contains("أخطاء مزود: 0"));
    }

    #[test]
    fn fuzz_provider_url_metadata_spellings_and_origin_userinfo() {
        for bad in [
            "https://2852039166/latest/meta-data",
            "https://0xa9fea9fe/latest",
            "https://169.254.169.254./latest",
            "https://metadata.google.internal./",
            "https://[::ffff:169.254.169.254]/",
            "https://[fe80::1]/",
            "https://:8080/v1",
            "https://api.openai.com:99999/v1",
            "https://api.openai.com:abc/v1",
            "https://api.openai.com /v1",
        ] {
            assert!(validate_provider_url(bad).is_err(), "{bad}");
        }
        for good in [
            "https://api.openai.com/v1",
            "http://127.0.0.1:11434/v1",
            "http://localhost:11434/v1",
            "https://192.168.1.5:8080/v1",
        ] {
            assert!(validate_provider_url(good).is_ok(), "{good}");
        }
        // Origin userinfo trick: host is evil.example.
        assert!(!request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: 127.0.0.1:7878\r\nOrigin: http://127.0.0.1:7878@evil.example\r\n\r\n"
        ));
    }

    #[test]
    fn fuzz_api_type_confusion_is_loud_not_defaulted() {
        let app = Arc::new(App::new("test-token".into()));
        // Demo connect, then wrong-typed run fields must 400 and
        // must not start a run.
        let (code, _, _) = handle(&app, "POST", "/api/connect", "{\"demo\":true}");
        assert_eq!(code, 200);
        for body in [
            "{\"preset\":\"easy\",\"count\":-5}",
            "{\"preset\":\"easy\",\"count\":2.5}",
            "{\"preset\":\"easy\",\"count\":\"2\"}",
            "{\"preset\":\"easy\",\"count\":0}",
            "{\"preset\":\"easy\",\"count\":201}",
            "{\"preset\":\"bogus\",\"count\":1}",
            "{\"preset\":42,\"count\":1}",
            "{\"preset\":\"easy\",\"count\":1,\"seed_start\":-1}",
        ] {
            let (code, _, out) = handle(&app, "POST", "/api/run", body);
            assert_eq!(code, 400, "{body} -> {out}");
            assert!(!lock(&app.run).running, "{body} started a run");
        }
        // Wrong-typed run_id must not cancel the current run.
        let run_id = begin_run(&app, "easy", 12, 7);
        let (code, _, _) = handle(&app, "POST", "/api/run/cancel", "{\"run_id\":\"1\"}");
        assert_eq!(code, 400);
        assert!(!app.cancel.load(Ordering::SeqCst));
        let (code, _, _) = handle(
            &app,
            "POST",
            "/api/run/cancel",
            &format!("{{\"run_id\":{run_id}}}"),
        );
        assert_eq!(code, 200);
        assert!(app.cancel.load(Ordering::SeqCst));
        // Second begin while running is refused atomically.
        assert!(try_begin_run(&app, "easy", 12, 7).is_none());
        // Escalate garbage / wrong types / overflow: 400, no panic.
        for body in [
            "{oops",
            "{\"start\":\"5\"}",
            "{\"start\":18446744073709551615,\"outcomes\":\"111\"}",
            "{\"budget\":18446744073709551615,\"outcomes\":\"111\"}",
        ] {
            let (code, _, out) = handle(&app, "POST", "/api/escalate", body);
            assert_eq!(code, 400, "{body} -> {out}");
        }
        // Connect rejects metadata/userinfo/query bases and
        // demo retains no key.
        for body in [
            "{\"base_url\":\"https://2852039166/latest\",\"model\":\"m\"}",
            "{\"base_url\":\"https://user:pass@api.openai.com/v1\",\"model\":\"m\"}",
            "{\"base_url\":\"https://api.openai.com/v1?x=1\",\"model\":\"m\"}",
            "{\"base_url\":\"https://api.openai.com/v1\",\"model\":\"m\",\"api_key\":\"k\\nInjected: 1\"}",
        ] {
            let (code, _, out) = handle(&app, "POST", "/api/connect", body);
            assert_eq!(code, 400, "{body} -> {out}");
        }
        let (code, _, _) = handle(
            &app,
            "POST",
            "/api/connect",
            "{\"demo\":true,\"api_key\":\"SECRET-DEMO\"}",
        );
        assert_eq!(code, 200);
        assert!(status_json(&app).contains("\"key_present\":false"));
    }

    #[test]
    fn fuzz_round2_metadata_spellings_headers_and_token() {
        for bad in [
            "http://[fe80::1%25eth0]/v1",
            "http://[::169.254.169.254]/v1",
            "http://[::a9fe:a9fe]/v1",
            "http://%31%36%39.254.169.254/v1",
            "http://169\u{3002}254\u{3002}169\u{3002}254/v1",
            "https://example.com:+443/v1",
            "https://example.com:443:443/v1",
            "https://example..com/v1",
            "http://[::1]junk/v1",
            "http://[::ffff:169.254.169.254%25eth0]/v1",
        ] {
            assert!(validate_provider_url(bad).is_err(), "{bad}");
        }
        for good in [
            "https://example.com:0443/v1",
            "https://example.com./v1",
            "http://[::1]:11434/v1",
            "http://127.0.0.1:11434/v1",
        ] {
            assert!(validate_provider_url(good).is_ok(), "{good}");
        }
        // localhost. and uppercase scheme are the same local
        // origin, not an attacker origin.
        assert!(request_allowed(
            "POST /api/run HTTP/1.1\r\nHost: localhost.:7878\r\nOrigin: HTTP://localhost.:7878\r\n\r\n"
        ));
        // Exactly one t parameter.
        assert!(request_authorized("", "/", "t=abc", "abc"));
        assert!(!request_authorized("", "/", "t=wrong&t=abc", "abc"));
        assert!(!request_authorized("", "/", "t=abc&t=abc", "abc"));
        assert!(!request_authorized("", "/", "t=", "abc"));
        // Earliest head terminator wins (LF head, CRLFCRLF
        // inside the body must not be the cut point).
        let buf = b"GET / HTTP/1.1\nHost: x\n\nbody\r\n\r\nmore";
        assert_eq!(find_head_end(buf), Some(24));
        assert_eq!(find_head_end(b"GET / HTTP/1.1\r\n\r\nx"), Some(18));
        assert_eq!(find_head_end(b"no terminator"), None);
    }

    #[test]
    fn empirical_laws_token_authority_metadata() {
        // Correspondence for lean/EmpiricalCliUi.lean.
        assert!(token_matches("abc", "abc"));
        assert!(!token_matches("abd", "abc"));
        assert!(!token_matches("ab", "abc"));
        assert!(!token_matches("", ""));
        assert_eq!(authority_host("http://user@127.0.0.1:7878/x"), "127.0.0.1");
        assert_eq!(authority_host("[::1]:7878"), "::1");
        assert_eq!(authority_host("example.com:443"), "example.com");
        assert_eq!(authority_port("example.com:443"), Some("443"));
        assert_eq!(authority_port("[::1]:7878"), Some("7878"));
        assert_eq!(authority_port("example.com"), None);
        for h in [
            "169.254.169.254",
            "2852039166",
            "0xa9fea9fe",
            "metadata",
            "fe80::1",
        ] {
            assert!(is_metadata_host(h), "{h}");
        }
        for h in ["127.0.0.1", "8.8.8.8", "example.com", "::1"] {
            assert!(!is_metadata_host(h), "{h}");
        }
        assert_eq!(decode_ipv4("169.254.169.254"), Some([169, 254, 169, 254]));
        assert_eq!(decode_ipv4("2852039166"), Some([169, 254, 169, 254]));
        assert_eq!(decode_ipv4("example.com"), None);
        assert_eq!(decode_ipv4("999.1.1.1"), None);
        // Model search rank order: exact < prefix < substring.
        assert_eq!(model_search_rank("gpt-x", "gpt-x"), Some(0));
        assert_eq!(model_search_rank("gpt-x", "gpt"), Some(1));
        assert_eq!(model_search_rank("gpt-x", "pt-"), Some(3));
        assert_eq!(model_search_rank("gpt-x", "zzz"), None);
        assert_eq!(model_search_rank("gpt-x", ""), Some(3));
    }
}
