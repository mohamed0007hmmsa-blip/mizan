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
use crate::json_str;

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
            .filter(|r| r.provider_error.is_none())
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
    let exact = mismatched == 0 && got.len() == ideal.len();
    (
        if exact { 1.0 } else { 0.0 },
        mismatched as f64 / total as f64,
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
        // Built-in demo model so anyone can try the UI with no
        // key: answers a blank-ish grid, scored honestly low.
        return Ok(".\n.".to_string());
    }
    let url = format!(
        "{}/chat/completions",
        session.base_url.trim_end_matches('/')
    );
    let mut config = String::new();
    config.push_str("silent\nshow-error\nmax-time = 600\n");
    config.push_str(&format!("url = {}\n", json_str(&url)));
    config.push_str("request = \"POST\"\n");
    config.push_str("header = \"Content-Type: application/json\"\n");
    if !session.api_key.is_empty() {
        config.push_str(&format!(
            "header = {}\n",
            json_str(&format!("Authorization: Bearer {}", session.api_key))
        ));
    }
    config.push_str(&format!(
        "data = {}\n",
        json_str(&chat_body(&session.model, prompt))
    ));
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
        // stderr from curl never contains the key (it was stdin).
        return Err(format!(
            "provider call failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    extract_reply(&String::from_utf8_lossy(&out.stdout))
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
    profile.count = count.clamp(1, 200);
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
        run.total = battery.entries.len();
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
    fn page_is_arabic_accessible() {
        assert!(PAGE.contains("dir=\"rtl\""));
        assert!(PAGE.contains("aria-live"));
        assert!(PAGE.contains("ميزان"));
    }
}
