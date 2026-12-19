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
use std::sync::{Arc, Mutex};
use std::time::Duration;

use crate::battery::{generate_battery, BatteryProfile};
use crate::custom::JsonValue;
use crate::diagnostic::profile_json;
use crate::error_patterns::{
    attack_report_json, attack_rounds_json, full_comparison_json, parse_attack_rounds,
    parse_pattern_observations, EscalationState,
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

/// Live run state, polled by the page while tasks execute.
#[derive(Default)]
struct RunState {
    running: bool,
    done: bool,
    total: usize,
    results: Vec<TaskResult>,
    error: Option<String>,
}

impl RunState {
    fn strict(&self) -> usize {
        self.results.iter().filter(|r| r.verdict == 1.0).count()
    }
    fn provider_errors(&self) -> usize {
        self.results
            .iter()
            .filter(|r| r.provider_error.is_some())
            .count()
    }
    /// Per-family (strict, total, mean content error).
    fn per_family(&self) -> BTreeMap<String, (usize, usize, f64)> {
        let mut map: BTreeMap<String, (usize, usize, f64)> = BTreeMap::new();
        for r in &self.results {
            if r.provider_error.is_some() {
                continue;
            }
            let e = map.entry(r.family.clone()).or_default();
            e.1 += 1;
            if r.verdict == 1.0 {
                e.0 += 1;
            }
            e.2 += r.content_error;
        }
        for e in map.values_mut() {
            if e.1 > 0 {
                e.2 /= e.1 as f64;
            }
        }
        map
    }
    fn to_json(&self) -> String {
        let scored = self.results.len() - self.provider_errors();
        let mean_err = if scored > 0 {
            self.results
                .iter()
                .filter(|r| r.provider_error.is_none())
                .map(|r| r.content_error)
                .sum::<f64>()
                / scored as f64
        } else {
            0.0
        };
        let fams: Vec<String> = self
            .per_family()
            .iter()
            .map(|(f, (s, t, e))| {
                format!(
                    "{{\"family\":{},\"strict\":{},\"total\":{},\"mean_content_error\":{:.4}}}",
                    json_str(f),
                    s,
                    t,
                    e
                )
            })
            .collect();
        // Strength range = families at/above half strict; weakness
        // range = families below half (only families with data).
        let (mut strong, mut weak) = (Vec::new(), Vec::new());
        for (f, (s, t, _)) in self.per_family() {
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
                format!(
                    "{{\"family\":{},\"size\":{},\"prompt\":{},\"reply\":{},\"verdict\":{},\"content_error\":{:.4},\"provider_error\":{}}}",
                    json_str(&r.family),
                    r.size,
                    json_str(&r.prompt),
                    json_str(&r.reply),
                    r.verdict,
                    r.content_error,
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
            .filter(|r| r.provider_error.is_none() && r.family != "relational-rules")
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
        format!(
            "{{\"running\":{},\"done\":{},\"total\":{},\"completed\":{},\"strict\":{},\"scored\":{},\"provider_errors\":{},\"mean_content_error\":{:.4},\"per_family\":[{}],\"strength_range\":[{}],\"weakness_range\":[{}],\"weakness_profile\":{},\"transcript\":[{}],\"error\":{}}}",
            self.running,
            self.done,
            self.total,
            self.results.len(),
            self.strict(),
            scored,
            self.provider_errors(),
            mean_err,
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

struct App {
    session: Mutex<Option<Session>>,
    run: Mutex<RunState>,
}

/// Score a reply against the proven ideal rows: verdict 1 iff
/// exact; content error = mismatched cells / ideal cells.
fn score_reply(ideal_rows: &[String], reply: &str) -> (f64, f64) {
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
    let exact = mismatched == 0
        && extra == 0
        && got.len() == ideal.len()
        && got.iter().zip(&ideal).all(|(g, i)| g.len() == i.len());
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
    Ok(content.to_string())
}

/// Call the provider through system curl; the key travels only in
/// the stdin config, never in argv, logs, or disk.
fn call_provider(session: &Session, prompt: &str) -> Result<String, String> {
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
    for e in data {
        let id = match e.get("id").and_then(|x| x.as_str()) {
            Some(i) => i,
            None => continue,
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
    Ok(format!("{{\"models\":[{}],\"counts\":{{\"free\":{},\"paid\":{},\"unknown\":{},\"total\":{}}},\"filter\":{},\"search\":{},\"shown\":{}}}",out.join(","),free,paid,unknown,free+paid+unknown,json_str(filter),json_str(search.trim()),shown))
}
/// Generic provider HTTP via curl stdin config; key never in argv.
fn provider_http(
    method: &str,
    url: &str,
    api_key: &str,
    body: Option<&str>,
) -> Result<String, String> {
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
        .args(["-K", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run system curl (needed for provider calls): {e}"))?;
    child
        .stdin
        .as_mut()
        .ok_or("curl stdin unavailable")?
        .write_all(config.as_bytes())
        .map_err(|e| e.to_string())?;
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!(
            "provider call failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).to_string())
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
    )?;
    models_json(&body, &base, filter, search)
}

fn run_measurement(app: Arc<App>, preset: String, count: usize, seed_start: u64) {
    let session = match app.session.lock().unwrap().clone() {
        Some(s) => s,
        None => {
            let mut run = app.run.lock().unwrap();
            run.error = Some("connect a model first".into());
            run.done = true;
            return;
        }
    };
    let mut profile = match BatteryProfile::preset(&preset) {
        Ok(p) => p,
        Err(e) => {
            let mut run = app.run.lock().unwrap();
            run.error = Some(e);
            run.done = true;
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
            let mut run = app.run.lock().unwrap();
            run.error = Some(e);
            run.done = true;
            return;
        }
    };
    {
        let mut run = app.run.lock().unwrap();
        run.total = battery.entries.len() + relational_count;
    }
    for entry in &battery.entries {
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
            match call_provider(&session, &entry.prompt) {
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
        app.run.lock().unwrap().results.push(result);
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
    match registry.generate_battery(
        "relational-rules",
        seed_start.wrapping_add(1_000_003),
        relational_count,
        &params,
        4096,
    ) {
        Ok(battery) => {
            for task in &battery.tasks {
                let result = match call_provider(&session, &task.prompt) {
                    Ok(reply) => {
                        // Re-certify through the registry at scoring
                        // time; never score an extension task directly.
                        let score = registry.score_task("relational-rules", task, &reply);
                        let (verdict, content_error) = match score {
                            Ok(sc) => (sc.verdict, sc.content_error_rate()),
                            Err(_) => (0.0, 1.0),
                        };
                        TaskResult {
                            family: "relational-rules".into(),
                            size: task.meta("size").and_then(|v| v.parse().ok()).unwrap_or(0),
                            prompt: task.prompt.clone(),
                            reply,
                            verdict,
                            content_error,
                            provider_error: None,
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
                app.run.lock().unwrap().results.push(result);
            }
        }
        Err(e) => {
            let mut run = app.run.lock().unwrap();
            run.error = Some(format!("relational-rules: {e}"));
        }
    }
    let mut run = app.run.lock().unwrap();
    run.running = false;
    run.done = true;
}

fn status_json(app: &App) -> String {
    match &*app.session.lock().unwrap() {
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

fn handle(app: &Arc<App>, method: &str, path: &str, body: &str) -> (u16, &'static str, String) {
    match (method, path) {
        ("GET", "/") => (200, "text/html; charset=utf-8", PAGE.to_string()),
        ("GET", "/api/status") => (200, "application/json", status_json(app)),
        ("GET", "/api/run/status") => (200, "application/json", app.run.lock().unwrap().to_json()),
        ("POST", "/api/connect") => {
            let v = match JsonValue::parse(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let demo = matches!(v.get("demo"), Some(JsonValue::Bool(true)));
            let base_url = v
                .get("base_url")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .trim()
                .to_string();
            let model = v
                .get("model")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .trim()
                .to_string();
            let api_key = v
                .get("api_key")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .trim()
                .to_string();
            let site_url = v
                .get("site_url")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .trim()
                .to_string();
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
            if !demo && !(base_url.starts_with("https://") || base_url.starts_with("http://")) {
                return (
                    400,
                    "application/json",
                    err_json("base_url must start with https:// or http://"),
                );
            }
            *app.session.lock().unwrap() = Some(Session {
                base_url: if demo { "demo".into() } else { base_url },
                model: if demo { "demo-model".into() } else { model },
                api_key,
                demo,
            });
            (200, "application/json", status_json(app))
        }
        ("POST", "/api/detect") => {
            let v = match JsonValue::parse(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let key = v.get("api_key").and_then(|x| x.as_str()).unwrap_or("");
            let site = v.get("site_url").and_then(|x| x.as_str()).unwrap_or("");
            (200, "application/json", detect_json(key, site))
        }
        ("POST", "/api/models") => {
            let v = match JsonValue::parse(body) {
                Ok(v) => v,
                Err(e) => return (400, "application/json", err_json(&e)),
            };
            let key = v
                .get("api_key")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .trim()
                .to_string();
            let site = v
                .get("site_url")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .trim()
                .to_string();
            let mut base = v
                .get("base_url")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .trim()
                .to_string();
            if base.is_empty() {
                base = detect_provider(&key, &site).1;
            }
            let filter = v.get("filter").and_then(|x| x.as_str()).unwrap_or("all");
            if !["free", "paid", "all"].contains(&filter) {
                return (
                    400,
                    "application/json",
                    err_json("filter must be free, paid, or all"),
                );
            }
            let search = v.get("search").and_then(|x| x.as_str()).unwrap_or("");
            match fetch_models(&base, &key, filter, search) {
                Ok(j) => (200, "application/json", j),
                Err(e) => (502, "application/json", err_json(&e)),
            }
        }
        ("POST", "/api/disconnect") => {
            // Dropping the session drops the only copy of the key.
            *app.session.lock().unwrap() = None;
            (200, "application/json", status_json(app))
        }
        ("POST", "/api/run") => {
            if app.run.lock().unwrap().running {
                return (
                    409,
                    "application/json",
                    err_json("a run is already in progress"),
                );
            }
            let v = JsonValue::parse(body).unwrap_or(JsonValue::Null);
            let preset = v
                .get("preset")
                .and_then(|x| x.as_str())
                .unwrap_or("easy")
                .to_string();
            let count = match v.get("count") {
                Some(JsonValue::Int(s)) => s.parse().unwrap_or(12),
                _ => 12,
            };
            let seed_start = match v.get("seed_start") {
                Some(JsonValue::Int(s)) => s.parse().unwrap_or(1),
                _ => 1,
            };
            *app.run.lock().unwrap() = RunState {
                running: true,
                ..Default::default()
            };
            let app2 = Arc::clone(app);
            std::thread::spawn(move || run_measurement(app2, preset, count, seed_start));
            (200, "application/json", "{\"started\":true}".to_string())
        }
        ("POST", "/api/escalate") => {
            // Open-ended ceiling escalation past 100% (Rust engine).
            let v = JsonValue::parse(body).unwrap_or(JsonValue::Null);
            let start = match v.get("start") {
                Some(JsonValue::Int(s)) => s.parse().unwrap_or(0),
                _ => 0,
            };
            let budget = match v.get("budget") {
                Some(JsonValue::Int(s)) => s.parse().unwrap_or(32),
                _ => 32,
            };
            let outcomes = v.get("outcomes").and_then(|x| x.as_str()).unwrap_or("");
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
            let v = JsonValue::parse(body).unwrap_or(JsonValue::Null);
            let obs = v.get("observations").and_then(|x| x.as_str()).unwrap_or("");
            let rounds = v.get("rounds").and_then(|x| x.as_str()).unwrap_or("");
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
            let v = JsonValue::parse(body).unwrap_or(JsonValue::Null);
            let a = v.get("a").and_then(|x| x.as_str()).unwrap_or("");
            let b = v.get("b").and_then(|x| x.as_str()).unwrap_or("");
            let allow = matches!(v.get("allow_intersection"), Some(JsonValue::Bool(true)));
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

fn serve_conn(app: Arc<App>, mut stream: TcpStream) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    let header_end;
    loop {
        match stream.read(&mut chunk) {
            Ok(0) => return,
            Ok(n) => {
                buf.extend_from_slice(&chunk[..n]);
                if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                    header_end = pos + 4;
                    break;
                }
                if buf.len() > 1_000_000 {
                    return;
                }
            }
            Err(_) => return,
        }
    }
    let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut parts = head.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let path = parts
        .next()
        .unwrap_or("/")
        .split('?')
        .next()
        .unwrap_or("/")
        .to_string();
    let content_length: usize = head
        .lines()
        .find_map(|l| {
            let (k, v) = l.split_once(':')?;
            if k.trim().eq_ignore_ascii_case("content-length") {
                v.trim().parse().ok()
            } else {
                None
            }
        })
        .unwrap_or(0);
    while buf.len() < header_end + content_length {
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => buf.extend_from_slice(&chunk[..n]),
            Err(_) => break,
        }
    }
    let body = String::from_utf8_lossy(&buf[header_end..]).to_string();
    let (code, ctype, payload) = handle(&app, &method, &path, &body);
    let reason = match code {
        200 => "OK",
        400 => "Bad Request",
        404 => "Not Found",
        409 => "Conflict",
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
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--host" if i + 1 < args.len() => {
                host = args[i + 1].clone();
                i += 2;
            }
            "--port" if i + 1 < args.len() => {
                port = args[i + 1].parse().map_err(|_| "bad --port".to_string())?;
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
    println!("Mizan UI: http://{host}:{port}  (Ctrl-C to stop; the API key stays in memory only)");
    open_browser(&format!("http://{host}:{port}"));
    let app = Arc::new(App {
        session: Mutex::new(None),
        run: Mutex::new(RunState::default()),
    });
    for stream in listener.incoming() {
        match stream {
            Ok(s) => {
                let app = Arc::clone(&app);
                std::thread::spawn(move || serve_conn(app, s));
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
        let app = App {
            session: Mutex::new(Some(Session {
                base_url: "https://example.invalid/v1".into(),
                model: "m".into(),
                api_key: "SECRET-KEY-123".into(),
                demo: false,
            })),
            run: Mutex::new(RunState::default()),
        };
        let s = status_json(&app);
        assert!(!s.contains("SECRET-KEY-123"), "key leaked in status: {s}");
        assert!(s.contains("\"key_present\":true"));
    }

    #[test]
    fn scoring_exact_and_partial() {
        let ideal = vec!["red=+ blue=-".to_string(), "blue=- red=+".to_string()];
        assert_eq!(
            score_reply(&ideal, "red=+ blue=-\nblue=- red=+"),
            (1.0, 0.0)
        );
        let (v, e) = score_reply(&ideal, "red=+ blue=-\nblue=- blue=-");
        assert_eq!(v, 0.0);
        assert!((e - 0.25).abs() < 1e-9);
        assert_eq!(score_reply(&ideal, ""), (0.0, 1.0));
    }

    #[test]
    fn extract_reply_and_errors() {
        let body = r#"{"choices":[{"message":{"content":"hello"}}]}"#;
        assert_eq!(extract_reply(body).unwrap(), "hello");
        assert!(extract_reply(r#"{"error":{"message":"quota"}}"#).is_err());
        assert!(extract_reply("not json").is_err());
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
}
