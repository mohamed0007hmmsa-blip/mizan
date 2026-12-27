//! Conversion of tools/independent_reproduction.py (1076 lines),
//! including the READ leg re-routed to a Rust read-leg binary
//! (see read-prototype/) instead of the deleted Python engine.*
//! package. The seal subset needed by tamper tests 8/9 is
//! re-implemented from tools/integrity_seal.py (build/verify/
//! classify for run seals) and differential-checked against it.
//!
//! Declared fixes vs the Python as-is in the current tree:
//! - READ imports no longer crash the whole harness (the point).
//! - rescore_spatial's UNEXPLAINED branch referenced an undefined
//!   `task` (NameError if ever hit); here it uses tasks\[tid], the
//!   evident intent, matching rescore_extension.

use crate::json::{parse, Value};
use crate::sha256::{sha256, sha256_hex};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub const TOL: f64 = 1e-9;

#[derive(Clone)]
pub struct Ctx {
    pub root: PathBuf,     // rust/
    pub bin: PathBuf,      // symbol-engine
    pub read_bin: PathBuf, // read-leg prototype binary
}

impl Ctx {
    pub fn runs(&self) -> PathBuf {
        self.root.join("runs")
    }
    pub fn find_bin(root: &Path) -> PathBuf {
        if let Ok(env) = std::env::var("MIZAN_BIN") {
            if !env.is_empty() {
                return PathBuf::from(env);
            }
        }
        for profile in ["release", "debug"] {
            let cand = root.join("target").join(profile).join("symbol-engine");
            if cand.is_file() {
                return cand;
            }
        }
        root.join("target/release/symbol-engine")
    }
    pub fn find_read_bin() -> PathBuf {
        if let Ok(env) = std::env::var("MIZAN_READ_BIN") {
            if !env.is_empty() {
                return PathBuf::from(env);
            }
        }
        if let Ok(exe) = std::env::current_exe() {
            if let Some(dir) = exe.parent() {
                for cand in [dir.join("read-leg"), dir.join("../read-leg")] {
                    if cand.is_file() {
                        return cand;
                    }
                }
            }
        }
        PathBuf::from("read-leg")
    }
}

pub fn sha256_text(s: &str) -> String {
    sha256_hex(s.as_bytes())
}
pub fn sha256_file(path: &Path) -> Result<String, String> {
    std::fs::read(path)
        .map(|b| sha256_hex(&b))
        .map_err(|e| format!("{}: {}", path.display(), e))
}

/// cli(args, stdin) -> (ok, parsed_json_or_error_text as Value::Str)
pub fn cli(ctx: &Ctx, args: &[String], stdin: Option<&str>) -> (bool, Value) {
    if !ctx.bin.is_file() {
        return (
            false,
            Value::Str(format!(
                "engine binary not found: {} (build it or set MIZAN_BIN)",
                ctx.bin.display()
            )),
        );
    }
    let mut cmd = Command::new(&ctx.bin);
    cmd.args(args).stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin.is_some() {
        cmd.stdin(Stdio::piped());
    }
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => return (false, Value::Str(e.to_string())),
    };
    if let Some(input) = stdin {
        let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
    }
    let out = match child.wait_with_output() {
        Ok(o) => o,
        Err(e) => return (false, Value::Str(e.to_string())),
    };
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        let text = if !stderr.is_empty() {
            stderr
        } else {
            String::from_utf8_lossy(&out.stdout).into_owned()
        };
        return (false, Value::Str(text.trim().chars().take(300).collect()));
    }
    match parse(&String::from_utf8_lossy(&out.stdout)) {
        Ok(v) => (true, v),
        Err(e) => (false, Value::Str(format!("non-json CLI output: {}", e))),
    }
}

fn cli_args(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|s| s.to_string()).collect()
}

pub fn load_json(ctx: &Ctx, name: &str) -> Result<Value, String> {
    let path = ctx.runs().join(name);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {}", path.display(), e))?;
    parse(&text)
}

pub fn load_jsonl(ctx: &Ctx, name: &str) -> Result<(Vec<Value>, i64), String> {
    let path = ctx.runs().join(name);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {}", path.display(), e))?;
    Ok(parse_jsonl_lenient(&text))
}

pub fn parse_jsonl_lenient(text: &str) -> (Vec<Value>, i64) {
    let mut rows = Vec::new();
    let mut bad = 0i64;
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        match parse(line) {
            Ok(v) => rows.push(v),
            Err(_) => bad += 1,
        }
    }
    (rows, bad)
}

// ---------- scoring primitives ----------

pub fn extract_grid(reply: &str) -> Vec<String> {
    reply
        .trim()
        .split('\n')
        .map(|l| l.trim_end().to_string())
        .filter(|l| !l.trim_start().starts_with("```"))
        .collect()
}

pub fn unpermute_reply(reply: &str, swap: &BTreeMap<String, String>) -> String {
    reply
        .split('\n')
        .map(|line| {
            let mut chars: Vec<char> = line.chars().collect();
            let mut i = 0;
            while i + 1 < chars.len() {
                if let Some(rep) = swap.get(&chars[i].to_string()) {
                    if let Some(c) = rep.chars().next() {
                        chars[i] = c;
                    }
                }
                i += 2;
            }
            chars.into_iter().collect::<String>()
        })
        .collect::<Vec<_>>()
        .join("\n")
}

pub fn permute_prompt_current(prompt_symbol: &str) -> String {
    // re.sub(r"(?<![A-Za-z])([RBGY])(?![A-Za-z])", swap)
    let swap = |c: char| match c {
        'R' => 'B',
        'B' => 'R',
        'G' => 'Y',
        'Y' => 'G',
        other => other,
    };
    let chars: Vec<char> = prompt_symbol.chars().collect();
    let mut out = String::new();
    for (i, c) in chars.iter().enumerate() {
        let prev_alpha = i > 0 && chars[i - 1].is_ascii_alphabetic();
        let next_alpha = i + 1 < chars.len() && chars[i + 1].is_ascii_alphabetic();
        if "RBGY".contains(*c) && !prev_alpha && !next_alpha {
            out.push(swap(*c));
        } else {
            out.push(*c);
        }
    }
    out
}

pub fn score_plain(task: &Value, reply: &str, count_extra_ink: bool) -> Value {
    let ideal: Vec<String> = task
        .get("ideal_rows")
        .and_then(|v| v.as_arr())
        .map(|a| {
            a.iter()
                .map(|r| r.as_str().unwrap_or("").to_string())
                .collect()
        })
        .unwrap_or_default();
    let w = task.get("width").and_then(|v| v.as_f64()).unwrap_or(0.0) as usize;
    let h = task.get("height").and_then(|v| v.as_f64()).unwrap_or(0.0) as usize;
    let lines = extract_grid(reply);
    let mut form_issues = if lines.len() != h {
        (lines.len() as i64 - h as i64).unsigned_abs() as usize
    } else {
        0
    };
    let mut match_count = 0usize;
    for y in 0..h {
        let line = lines.get(y).cloned().unwrap_or_default();
        let line_chars: Vec<char> = line.chars().collect();
        if line_chars.len() != w {
            form_issues += 1;
        }
        let ideal_chars: Vec<char> = ideal.get(y).cloned().unwrap_or_default().chars().collect();
        for x in 0..w {
            if x < line_chars.len() && x < ideal_chars.len() && line_chars[x] == ideal_chars[x] {
                match_count += 1;
            }
        }
    }
    let mut extra = 0usize;
    if count_extra_ink {
        for (y, line) in lines.iter().enumerate() {
            for (x, ch) in line.chars().enumerate() {
                if (y >= h || x >= w) && ch != ' ' && ch != '.' {
                    extra += 1;
                }
            }
        }
    }
    let denom = (w * h + extra) as f64;
    let exact = lines == ideal;
    crate::json::obj(vec![
        ("verdict", Value::Float(if exact { 1.0 } else { 0.0 })),
        (
            "content_error_rate",
            Value::Float(1.0 - match_count as f64 / denom),
        ),
        (
            "form_error_rate",
            Value::Float((form_issues as f64 / (h.max(1)) as f64).min(1.0)),
        ),
        ("exact_ideal", Value::Bool(exact)),
    ])
}

/// (current, as_recorded_or_None, causes)
pub fn score_spatial(
    ctx: &Ctx,
    task: &Value,
    reply: &str,
) -> Result<(Value, Option<Value>, Vec<String>), String> {
    let kind = task.get("kind").and_then(|v| v.as_str()).unwrap_or("");
    if kind == "plain" {
        let cur = score_plain(task, reply, true);
        let old = score_plain(task, reply, false);
        if cur != old {
            return Ok((cur, Some(old), vec!["plain-extra-ink-rule".into()]));
        }
        return Ok((cur, None, vec![]));
    }
    let ans = extract_grid(reply).join("\n");
    if kind == "permuted" {
        let prompt_was_unpermuted =
            task.get("prompt") == task.get("task").and_then(|t| t.get("prompt_symbol"));
        let swap: BTreeMap<String, String> = task
            .get("swap")
            .and_then(|v| v.as_obj())
            .map(|m| {
                m.iter()
                    .map(|(k, v)| (k.clone(), v.as_str().unwrap_or("").to_string()))
                    .collect()
            })
            .unwrap_or_default();
        let as_recorded_ans = unpermute_reply(&ans, &swap);
        let payload = crate::json::obj(vec![
            ("task", task.get("task").cloned().unwrap_or(Value::Null)),
            ("answer", Value::Str(as_recorded_ans)),
        ]);
        let (ok, as_recorded) = cli(
            ctx,
            &cli_args(&["score"]),
            Some(&payload.dumps_flavor(None, false, false, crate::json::Flavor::SmallTools)),
        );
        if !ok {
            return Err(format!(
                "score CLI failed: {}",
                as_recorded.py_str_flavor(crate::json::Flavor::SmallTools)
            ));
        }
        if prompt_was_unpermuted {
            let payload = crate::json::obj(vec![
                ("task", task.get("task").cloned().unwrap_or(Value::Null)),
                ("answer", Value::Str(ans)),
            ]);
            let (ok, corrected) = cli(
                ctx,
                &cli_args(&["score"]),
                Some(&payload.dumps_flavor(None, false, false, crate::json::Flavor::SmallTools)),
            );
            if !ok {
                return Err(format!(
                    "score CLI failed: {}",
                    corrected.py_str_flavor(crate::json::Flavor::SmallTools)
                ));
            }
            return Ok((
                corrected,
                Some(as_recorded),
                vec!["permuted-prompt-byte-identical-bug".into()],
            ));
        }
        return Ok((as_recorded, None, vec![]));
    }
    let payload = crate::json::obj(vec![
        ("task", task.get("task").cloned().unwrap_or(Value::Null)),
        ("answer", Value::Str(ans)),
    ]);
    let (ok, d) = cli(
        ctx,
        &cli_args(&["score"]),
        Some(&payload.dumps_flavor(None, false, false, crate::json::Flavor::SmallTools)),
    );
    if !ok {
        return Err(format!(
            "score CLI failed: {}",
            d.py_str_flavor(crate::json::Flavor::SmallTools)
        ));
    }
    Ok((d, None, vec![]))
}

pub fn score_extension(
    ctx: &Ctx,
    name: &str,
    seed: &Value,
    params: &Value,
    answer: &str,
) -> (Option<Value>, Option<String>) {
    let mut args = cli_args(&[
        "extension",
        "score",
        "--name",
        name,
        "--seed",
        &seed.py_str_flavor(crate::json::Flavor::SmallTools),
    ]);
    if let Some(m) = params.as_obj() {
        let mut sorted = m.clone();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        for (k, v) in sorted {
            args.push("--param".into());
            args.push(format!(
                "{}={}",
                k,
                v.py_str_flavor(crate::json::Flavor::SmallTools)
            ));
        }
    }
    let payload = crate::json::obj(vec![("answer", Value::Str(answer.to_string()))]);
    let (ok, d) = cli(
        ctx,
        &args,
        Some(&payload.dumps_flavor(None, false, false, crate::json::Flavor::SmallTools)),
    );
    if !ok {
        return (None, Some(d.py_str_flavor(crate::json::Flavor::SmallTools)));
    }
    (Some(d), None)
}

/// READ leg via the Rust read-leg binary (JSON stdin/stdout).
/// Returns (score_or_None, error_or_None) mirroring score_read.
pub fn score_read(
    ctx: &Ctx,
    family: &str,
    size: i64,
    seed: i64,
    answer: &str,
) -> (Option<Value>, Option<String>) {
    let payload = crate::json::obj(vec![
        ("family", Value::Str(family.to_string())),
        ("size", Value::int(size)),
        ("seed", Value::int(seed)),
        ("answer", Value::Str(answer.to_string())),
    ]);
    match read_leg(ctx, "score", &payload) {
        Ok(v) => {
            if let Some(err) = v.get("error").and_then(|e| e.as_str()) {
                return (None, Some(err.to_string()));
            }
            let correct = v.get("correct").map(|c| c.truthy()).unwrap_or(false);
            (
                Some(crate::json::obj(vec![
                    ("verdict", Value::Float(if correct { 1.0 } else { 0.0 })),
                    (
                        "content_error_rate",
                        Value::Float(if correct { 0.0 } else { 1.0 }),
                    ),
                    (
                        "form_error_rate",
                        Value::Float(if correct { 0.0 } else { 1.0 }),
                    ),
                    (
                        "economy",
                        v.get("economy").cloned().unwrap_or(Value::Float(0.0)),
                    ),
                ])),
                None,
            )
        }
        Err(e) => (None, Some(e)),
    }
}

pub fn read_leg(ctx: &Ctx, mode: &str, payload: &Value) -> Result<Value, String> {
    if !ctx.read_bin.is_file() {
        return Err(format!(
            "read-leg binary not found: {} (build read-prototype or set MIZAN_READ_BIN)",
            ctx.read_bin.display()
        ));
    }
    let mut child = Command::new(&ctx.read_bin)
        .arg(mode)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let _ = child.stdin.take().unwrap().write_all(
        payload
            .dumps_flavor(None, false, false, crate::json::Flavor::SmallTools)
            .as_bytes(),
    );
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr)
            .trim()
            .chars()
            .take(300)
            .collect());
    }
    parse(&String::from_utf8_lossy(&out.stdout))
}

// ---------- leg 1: regeneration ----------

pub const GEN_HEADER: &str = "You are solving a drawing task. No internet, no tools, no search. Think as long as you need, then answer with ONLY the drawing: {size} lines, each with {size} cells separated by commas. Each cell is colour=symbol (for example red=*), or . for an empty cell. No explanation, no extra text, just the drawing.\n\n";

fn refused(detail: String) -> Value {
    crate::json::obj(vec![
        ("status", Value::Str("refused-by-current-gate".into())),
        ("detail", Value::Str(detail)),
    ])
}
fn non_regenerable(detail: &str) -> Value {
    crate::json::obj(vec![
        (
            "status",
            Value::Str("non-regenerable-from-task-file".into()),
        ),
        ("detail", Value::Str(detail.into())),
    ])
}

pub fn py_repr(v: &Value) -> String {
    match v {
        Value::Str(s) => {
            if s.contains('\'') && !s.contains('"') {
                format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
            } else {
                format!("'{}'", s.replace('\\', "\\\\").replace('\'', "\\'"))
            }
        }
        other => other.py_str_flavor(crate::json::Flavor::SmallTools),
    }
}

pub fn semantic_spec_args(spec: &Value) -> (Option<Vec<String>>, Option<String>) {
    let m = match spec.as_obj() {
        Some(m) => m,
        None => return (None, Some("semantic_spec is not an object".into())),
    };
    let keys: Vec<&str> = m.iter().map(|(k, _)| k.as_str()).collect();
    let keyset = |want: &[&str]| keys.len() == want.len() && want.iter().all(|k| keys.contains(k));
    match spec.get("kind").and_then(|v| v.as_str()) {
        Some("arithmetic") => {
            if !keyset(&["kind", "a", "b", "op"]) {
                return (
                    None,
                    Some("arithmetic spec needs exactly kind/a/b/op".into()),
                );
            }
            let is_int = |v: Option<&Value>| matches!(v, Some(Value::Int(_)));
            if !is_int(spec.get("a")) || !is_int(spec.get("b")) {
                return (None, Some("arithmetic a/b must be integers".into()));
            }
            let op = spec.get("op").cloned().unwrap_or(Value::Null);
            if !matches!(op.as_str(), Some("+") | Some("-") | Some("*")) {
                return (
                    None,
                    Some(format!("arithmetic op {} not supported", py_repr(&op))),
                );
            }
            (
                Some(cli_args(&[
                    "semantic",
                    "--kind",
                    "arithmetic",
                    "--a",
                    &spec
                        .get("a")
                        .unwrap()
                        .py_str_flavor(crate::json::Flavor::SmallTools),
                    "--b",
                    &spec
                        .get("b")
                        .unwrap()
                        .py_str_flavor(crate::json::Flavor::SmallTools),
                    "--op",
                    op.as_str().unwrap(),
                ])),
                None,
            )
        }
        Some("glyph") => {
            let ch = spec.get("ch");
            if !keyset(&["kind", "ch"]) || !matches!(ch, Some(Value::Str(s)) if !s.is_empty()) {
                return (
                    None,
                    Some("glyph spec needs exactly kind/ch (non-empty)".into()),
                );
            }
            (
                Some(cli_args(&[
                    "semantic",
                    "--kind",
                    "glyph",
                    "--ch",
                    ch.unwrap().as_str().unwrap(),
                ])),
                None,
            )
        }
        Some("word") => {
            let word = spec.get("word");
            if !keyset(&["kind", "word"]) || !matches!(word, Some(Value::Str(s)) if !s.is_empty()) {
                return (
                    None,
                    Some("word spec needs exactly kind/word (non-empty)".into()),
                );
            }
            (
                Some(cli_args(&[
                    "semantic",
                    "--kind",
                    "word",
                    "--word",
                    word.unwrap().as_str().unwrap(),
                ])),
                None,
            )
        }
        _ => (
            None,
            Some(format!(
                "unknown semantic kind {}",
                py_repr(spec.get("kind").unwrap_or(&Value::Null))
            )),
        ),
    }
}

pub fn regen_spatial_task(ctx: &Ctx, task: &Value) -> Value {
    let kind = task.get("kind").and_then(|v| v.as_str()).unwrap_or("");
    if kind == "gen" || kind == "permuted" {
        let fam = task
            .get("family")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .replace("_permuted", "");
        let size = task.get("size").cloned().unwrap_or(Value::Null);
        let mut args = cli_args(&[
            "gen",
            "--seed",
            &task
                .get("seed")
                .map(|s| s.py_str_flavor(crate::json::Flavor::SmallTools))
                .unwrap_or_default(),
            "--family",
            &fam,
            "--size",
            &format!(
                "{}x{}",
                size.py_str_flavor(crate::json::Flavor::SmallTools),
                size.py_str_flavor(crate::json::Flavor::SmallTools)
            ),
        ]);
        if task.get("content").and_then(|v| v.as_str()) == Some("multi") || kind == "permuted" {
            args.extend(cli_args(&["--content", "multi"]));
        }
        let (ok, g) = cli(ctx, &args, None);
        if !ok {
            return refused(g.py_str_flavor(crate::json::Flavor::SmallTools));
        }
        let saved = task.get("task").cloned().unwrap_or(Value::Null);
        let expected_prompt = if kind == "gen" {
            GEN_HEADER.replace(
                "{size}",
                &size.py_str_flavor(crate::json::Flavor::SmallTools),
            ) + g.get("prompt").and_then(|v| v.as_str()).unwrap_or("")
        } else {
            permute_prompt_current(
                g.get("prompt_symbol")
                    .and_then(|v| v.as_str())
                    .unwrap_or(""),
            )
        };
        return crate::json::obj(vec![
            ("status", Value::Str("regenerated".into())),
            (
                "ideal_identical",
                Value::Bool(g.get("ideal_rows") == saved.get("ideal_rows")),
            ),
            (
                "rules_identical",
                Value::Bool(g.get("rules") == saved.get("rules")),
            ),
            (
                "description_identical",
                Value::Bool(g.get("description") == saved.get("description")),
            ),
            (
                "prompt_identical",
                Value::Bool(
                    Some(expected_prompt.as_str()) == task.get("prompt").and_then(|v| v.as_str()),
                ),
            ),
            (
                "saved_prompt_was_unpermuted",
                Value::Bool(kind == "permuted" && task.get("prompt") == saved.get("prompt_symbol")),
            ),
        ]);
    }
    if kind == "plain" && task.has("spec") {
        let (ok, g) = cli(
            ctx,
            &cli_args(&["custom"]),
            Some(&task.get("spec").unwrap().dumps_flavor(
                None,
                false,
                false,
                crate::json::Flavor::SmallTools,
            )),
        );
        if !ok {
            return refused(g.py_str_flavor(crate::json::Flavor::SmallTools));
        }
        return crate::json::obj(vec![
            ("status", Value::Str("regenerated".into())),
            (
                "ideal_identical",
                Value::Bool(g.get("ideal_rows") == task.get("ideal_rows")),
            ),
            (
                "prompt_identical",
                Value::Bool(g.get("prompt") == task.get("prompt")),
            ),
        ]);
    }
    if kind == "plain" && task.get("family").and_then(|v| v.as_str()) == Some("compositional") {
        let (ok, g) = cli(
            ctx,
            &cli_args(&[
                "compositional",
                "--seed",
                &task
                    .get("seed")
                    .map(|s| s.py_str_flavor(crate::json::Flavor::SmallTools))
                    .unwrap_or_default(),
            ]),
            None,
        );
        if !ok {
            return refused(g.py_str_flavor(crate::json::Flavor::SmallTools));
        }
        return crate::json::obj(vec![
            ("status", Value::Str("regenerated".into())),
            (
                "ideal_identical",
                Value::Bool(g.get("ideal_rows") == task.get("ideal_rows")),
            ),
            (
                "prompt_identical",
                Value::Bool(g.get("prompt") == task.get("prompt")),
            ),
        ]);
    }
    if kind == "plain"
        && task.get("family").and_then(|v| v.as_str()) == Some("semantic")
        && task.has("semantic_spec")
    {
        let (args, err) = semantic_spec_args(task.get("semantic_spec").unwrap());
        if let Some(err) = err {
            return refused(format!("invalid semantic_spec: {}", err));
        }
        let (ok, g) = cli(ctx, &args.unwrap(), None);
        if !ok {
            return refused(g.py_str_flavor(crate::json::Flavor::SmallTools));
        }
        return crate::json::obj(vec![
            ("status", Value::Str("regenerated".into())),
            (
                "ideal_identical",
                Value::Bool(g.get("ideal_rows") == task.get("ideal_rows")),
            ),
            (
                "prompt_identical",
                Value::Bool(g.get("prompt") == task.get("prompt")),
            ),
            (
                "answer_text_identical",
                Value::Bool(g.get("answer_text") == task.get("answer_text")),
            ),
        ]);
    }
    non_regenerable(
        "semantic generation inputs absent from saved task file (only answer_text/ideal_rows saved); ideal is saved so re-scoring still reproduces",
    )
}

fn hash_field_check(task: &Value, field: &str, value: &str) -> Option<bool> {
    let saved = task.get(field)?;
    if *saved == Value::Null {
        return None;
    }
    Some(saved.as_str() == Some(sha256_text(value).as_str()))
}

pub fn regen_extension_task(ctx: &Ctx, task: &Value) -> Value {
    let ext_ok = matches!(task.get("extension"), Some(Value::Str(s)) if !s.is_empty());
    let seed_ok = matches!(task.get("seed"), Some(Value::Int(_)));
    let params_ok = task
        .get("params")
        .map(|p| p.as_obj().is_some())
        .unwrap_or(false);
    let prompt_ok = matches!(task.get("prompt"), Some(Value::Str(_)));
    if !(ext_ok && seed_ok && params_ok && prompt_ok) {
        return non_regenerable(
            "extension/seed/params/prompt missing or malformed in saved task file",
        );
    }
    if let Some(spec) = task.get("extension_spec") {
        if *spec != Value::Null {
            let expected = crate::json::obj(vec![
                ("extension", task.get("extension").unwrap().clone()),
                ("seed", task.get("seed").unwrap().clone()),
                ("params", task.get("params").unwrap().clone()),
            ]);
            if *spec != expected {
                return refused(
                    "saved extension_spec disagrees with flat extension/seed/params fields".into(),
                );
            }
        }
    }
    if task.has("ideal") && !matches!(task.get("ideal"), Some(Value::Str(s)) if !s.is_empty()) {
        return refused("saved ideal is not a non-empty string".into());
    }
    let name = task.get("extension").unwrap().as_str().unwrap();
    let seed = task.get("seed").unwrap().clone();
    let params = task.get("params").unwrap().clone();
    let mut args = cli_args(&[
        "extension",
        "gen",
        "--name",
        name,
        "--seed",
        &seed.py_str_flavor(crate::json::Flavor::SmallTools),
    ]);
    if let Some(m) = params.as_obj() {
        let mut sorted = m.clone();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        for (k, v) in sorted {
            args.push("--param".into());
            args.push(format!(
                "{}={}",
                k,
                v.py_str_flavor(crate::json::Flavor::SmallTools)
            ));
        }
    }
    let (ok, g) = cli(ctx, &args, None);
    if !ok {
        return refused(g.py_str_flavor(crate::json::Flavor::SmallTools));
    }
    let g_ideal = g
        .get("ideal")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let (s, _err) = score_extension(ctx, name, &seed, &params, &g_ideal);
    let mut out = crate::json::obj(vec![
        ("status", Value::Str("regenerated".into())),
        (
            "prompt_identical",
            Value::Bool(g.get("prompt") == task.get("prompt")),
        ),
        (
            "ideal_scores_1",
            Value::Bool(
                s.as_ref()
                    .and_then(|v| v.get("verdict"))
                    .and_then(|v| v.as_f64())
                    == Some(1.0),
            ),
        ),
        (
            "unique",
            Value::Bool(g.get("unique") == Some(&Value::Bool(true))),
        ),
        (
            "equivalence_identical",
            Value::Bool(match task.get("equivalence") {
                None => true,
                Some(v) if *v == Value::Null => true,
                Some(v) => Some(v) == g.get("equivalence"),
            }),
        ),
    ]);
    if task.has("ideal") {
        out.set(
            "ideal_identical",
            Value::Bool(g.get("ideal") == task.get("ideal")),
        );
        out.set("ideal_saved", Value::Bool(true));
    } else if task
        .get("ideal_sha256")
        .map(|v| *v != Value::Null)
        .unwrap_or(false)
    {
        out.set(
            "ideal_identical",
            Value::Bool(
                task.get("ideal_sha256").and_then(|v| v.as_str())
                    == Some(sha256_text(&g_ideal).as_str()),
            ),
        );
        out.set("ideal_saved", Value::Str("hash-only".into()));
    } else {
        out.set("ideal_saved", Value::Bool(false));
    }
    let hash_value = task
        .get("ideal")
        .and_then(|v| v.as_str())
        .unwrap_or(&g_ideal)
        .to_string();
    if let Some(h) = hash_field_check(task, "ideal_sha256", &hash_value) {
        out.set("ideal_sha256_identical", Value::Bool(h));
    }
    if let Some(h) = hash_field_check(
        task,
        "prompt_sha256",
        task.get("prompt").and_then(|v| v.as_str()).unwrap_or(""),
    ) {
        out.set("prompt_sha256_identical", Value::Bool(h));
    }
    out
}

pub fn regen_read_task(ctx: &Ctx, task: &Value) -> Value {
    let fam_ok = matches!(task.get("family"), Some(Value::Str(s)) if !s.is_empty());
    let size_ok = matches!(task.get("size"), Some(Value::Int(_)));
    let seed_ok = matches!(task.get("seed"), Some(Value::Int(_)));
    let prompt_ok = matches!(task.get("prompt"), Some(Value::Str(_)));
    if !(fam_ok && size_ok && seed_ok && prompt_ok) {
        return non_regenerable("family/size/seed/prompt missing or malformed in saved task file");
    }
    if let Some(spec) = task.get("read_spec") {
        if *spec != Value::Null {
            let expected = crate::json::obj(vec![
                ("family", task.get("family").unwrap().clone()),
                ("size", task.get("size").unwrap().clone()),
                ("seed", task.get("seed").unwrap().clone()),
            ]);
            if *spec != expected {
                return refused(
                    "saved read_spec disagrees with flat family/size/seed fields".into(),
                );
            }
        }
    }
    let payload = crate::json::obj(vec![
        ("family", task.get("family").unwrap().clone()),
        ("size", task.get("size").unwrap().clone()),
        ("seed", task.get("seed").unwrap().clone()),
    ]);
    let g = match read_leg(ctx, "gen", &payload) {
        Ok(v) => v,
        Err(e) => return refused(e),
    };
    if let Some(err) = g.get("error").and_then(|e| e.as_str()) {
        return refused(err.to_string());
    }
    if g.get("task_null").map(|v| v.truthy()).unwrap_or(false) {
        return refused("generate_propagation_task returned None".into());
    }
    let mut out = crate::json::obj(vec![
        ("status", Value::Str("regenerated".into())),
        (
            "prompt_identical",
            Value::Bool(g.get("prompt") == task.get("prompt")),
        ),
        (
            "unique",
            Value::Bool(g.get("unique").map(|v| v.truthy()).unwrap_or(false)),
        ),
    ]);
    if task.has("canonical_description") {
        out.set(
            "canonical_description_identical",
            Value::Bool(g.get("canonical_description") == task.get("canonical_description")),
        );
        out.set("ideal_saved", Value::Bool(true));
        let canon_saved = task
            .get("canonical_description")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        if let Some(h) = hash_field_check(task, "canonical_description_sha256", &canon_saved) {
            out.set("canonical_description_sha256_identical", Value::Bool(h));
        }
    } else {
        out.set("ideal_saved", Value::Bool(false));
    }
    if let Some(h) = hash_field_check(
        task,
        "prompt_sha256",
        task.get("prompt").and_then(|v| v.as_str()).unwrap_or(""),
    ) {
        out.set("prompt_sha256_identical", Value::Bool(h));
    }
    out
}

pub fn summarise_regen(results: &BTreeMap<String, Value>) -> Value {
    let mut counts: BTreeMap<&str, i64> = BTreeMap::new();
    let mut mismatches: Vec<Value> = Vec::new();
    let bump = |counts: &mut BTreeMap<&str, i64>, k: &'static str| {
        *counts.entry(k).or_default() += 1;
    };
    for (tid, r) in results {
        match r.get("status").and_then(|v| v.as_str()).unwrap_or("") {
            "regenerated" => {
                bump(&mut counts, "regenerated");
                if let Some(v) = r.get("ideal_identical") {
                    bump(&mut counts, "ideal_checked");
                    if v.truthy() {
                        bump(&mut counts, "ideal_identical");
                    } else {
                        mismatches.push(crate::json::obj(vec![
                            ("id", Value::Str(tid.clone())),
                            ("what", Value::Str("ideal".into())),
                        ]));
                    }
                }
                for field in ["rules", "description"] {
                    let key = format!("{}_identical", field);
                    if let Some(v) = r.get(&key) {
                        bump(
                            &mut counts,
                            if field == "rules" {
                                "rules_checked"
                            } else {
                                "description_checked"
                            },
                        );
                        if v.truthy() {
                            bump(
                                &mut counts,
                                if field == "rules" {
                                    "rules_identical"
                                } else {
                                    "description_identical"
                                },
                            );
                        }
                    }
                }
                if let Some(v) = r.get("prompt_identical") {
                    bump(&mut counts, "prompt_checked");
                    if v.truthy() {
                        bump(&mut counts, "prompt_identical");
                    } else {
                        mismatches.push(crate::json::obj(vec![
                            ("id", Value::Str(tid.clone())),
                            ("what", Value::Str("prompt".into())),
                        ]));
                    }
                }
                if r.get("ideal_saved") == Some(&Value::Bool(false)) {
                    bump(&mut counts, "ideal_not_saved");
                }
                for field in [
                    "ideal_sha256",
                    "prompt_sha256",
                    "canonical_description",
                    "canonical_description_sha256",
                ] {
                    let key = format!("{}_identical", field);
                    if let Some(v) = r.get(&key) {
                        if !v.truthy() {
                            mismatches.push(crate::json::obj(vec![
                                ("id", Value::Str(tid.clone())),
                                ("what", Value::Str(field.into())),
                            ]));
                        }
                    }
                }
                if r.get("equivalence_identical") == Some(&Value::Bool(false)) {
                    mismatches.push(crate::json::obj(vec![
                        ("id", Value::Str(tid.clone())),
                        ("what", Value::Str("equivalence".into())),
                    ]));
                }
                if r.get("saved_prompt_was_unpermuted")
                    .map(|v| v.truthy())
                    .unwrap_or(false)
                {
                    mismatches.push(crate::json::obj(vec![
                        ("id", Value::Str(tid.clone())),
                        ("what", Value::Str("saved-prompt-unpermuted-bug".into())),
                    ]));
                }
            }
            "refused-by-current-gate" => {
                bump(&mut counts, "refused_by_current_gate");
                mismatches.push(crate::json::obj(vec![
                    ("id", Value::Str(tid.clone())),
                    ("what", Value::Str("refused".into())),
                    ("detail", r.get("detail").cloned().unwrap_or(Value::Null)),
                ]));
            }
            _ => bump(&mut counts, "non_regenerable_from_task_file"),
        }
    }
    let get = |k: &str| Value::int(*counts.get(k).unwrap_or(&0));
    crate::json::obj(vec![
        ("tasks", Value::int(results.len() as i64)),
        ("regenerated", get("regenerated")),
        ("refused_by_current_gate", get("refused_by_current_gate")),
        (
            "non_regenerable_from_task_file",
            get("non_regenerable_from_task_file"),
        ),
        ("ideal_identical", get("ideal_identical")),
        ("ideal_checked", get("ideal_checked")),
        ("rules_identical", get("rules_identical")),
        ("rules_checked", get("rules_checked")),
        ("description_identical", get("description_identical")),
        ("description_checked", get("description_checked")),
        ("prompt_identical", get("prompt_identical")),
        ("prompt_checked", get("prompt_checked")),
        ("ideal_not_saved", get("ideal_not_saved")),
        ("mismatches", Value::Arr(mismatches)),
    ])
}

// ---------- leg 2: re-scoring ----------

pub fn aggregate(pairs: &[(f64, f64, Option<f64>)]) -> Value {
    let n = pairs.len();
    if n == 0 {
        return crate::json::obj(vec![
            ("n", Value::int(0)),
            ("strict", Value::int(0)),
            ("content_perfect", Value::int(0)),
            ("mean_content_error", Value::Null),
            ("mean_form_error", Value::Null),
        ]);
    }
    let form: Vec<f64> = pairs.iter().filter_map(|p| p.2).collect();
    crate::json::obj(vec![
        ("n", Value::int(n as i64)),
        (
            "strict",
            Value::int(pairs.iter().filter(|p| p.0 == 1.0).count() as i64),
        ),
        (
            "content_perfect",
            Value::int(pairs.iter().filter(|p| p.1 == 0.0).count() as i64),
        ),
        (
            "mean_content_error",
            Value::Float(crate::common::py_sum(pairs.iter().map(|p| p.1)) / n as f64),
        ),
        (
            "mean_form_error",
            if form.is_empty() {
                Value::Null
            } else {
                Value::Float(crate::common::py_sum(form.iter().copied()) / form.len() as f64)
            },
        ),
        ("form_recorded_n", Value::int(form.len() as i64)),
    ])
}

pub fn close(a: Option<f64>, b: Option<f64>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => (a - b).abs() <= TOL,
        _ => false,
    }
}

pub fn compare_scores(
    recorded: &Value,
    current: &Value,
    as_recorded: Option<&Value>,
    causes: &[String],
) -> String {
    let matches = |s: &Value| -> bool {
        if !(close(
            recorded.get("verdict").and_then(|v| v.as_f64()),
            s.get("verdict").and_then(|v| v.as_f64()),
        ) && close(
            recorded.get("content_error_rate").and_then(|v| v.as_f64()),
            s.get("content_error_rate").and_then(|v| v.as_f64()),
        )) {
            return false;
        }
        match recorded.get("form_error_rate") {
            None => true,
            Some(v) if *v == Value::Null => true,
            Some(v) => close(
                v.as_f64(),
                s.get("form_error_rate").and_then(|x| x.as_f64()),
            ),
        }
    };
    if matches(current) {
        return "match".into();
    }
    if let Some(ar) = as_recorded {
        if matches(ar) {
            let c = if causes.is_empty() {
                "historical-scorer".to_string()
            } else {
                causes.join(",")
            };
            return format!("explained:{}", c);
        }
    }
    "UNEXPLAINED".into()
}

/// (scored_by_id in insertion order, provider_errors, raw, dup_disagree sorted)
pub fn dedupe_scored(rows: &[Value]) -> (Vec<(String, Value)>, i64, i64, Vec<String>) {
    let mut scored: Vec<(String, Value)> = Vec::new();
    let (mut provider_errors, mut raw_unscored) = (0i64, 0i64);
    let mut dup_disagree: Vec<String> = Vec::new();
    for r in rows {
        if r.get("error").map(|e| e.truthy()).unwrap_or(false) {
            provider_errors += 1;
            continue;
        }
        let verdict_ok = r
            .get("verdict")
            .and_then(|v| v.as_f64())
            .map(|v| v == 0.0 || v == 1.0)
            .unwrap_or(false);
        if verdict_ok && r.has("content_error_rate") {
            let id = r
                .get("id")
                .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
                .unwrap_or_default();
            if let Some((_, prev)) = scored.iter().find(|(k, _)| *k == id) {
                let reply =
                    |x: &Value| x.get("reply_verbatim").or_else(|| x.get("answer")).cloned();
                let same = prev.get("verdict") == r.get("verdict")
                    && prev.get("content_error_rate") == r.get("content_error_rate")
                    && prev.get("form_error_rate") == r.get("form_error_rate")
                    && reply(prev) == reply(r);
                if !same {
                    dup_disagree.push(id);
                }
            } else {
                scored.push((id, r.clone()));
            }
        } else if r.has("reply_verbatim") || r.has("answer") {
            raw_unscored += 1;
        }
    }
    dup_disagree.sort();
    dup_disagree.dedup();
    (scored, provider_errors, raw_unscored, dup_disagree)
}

fn classes_obj(per_task: &BTreeMap<String, Value>) -> Value {
    let mut counts: BTreeMap<String, i64> = BTreeMap::new();
    for v in per_task.values() {
        let c = v
            .get("class")
            .and_then(|x| x.as_str())
            .unwrap_or("")
            .to_string();
        *counts.entry(c).or_default() += 1;
    }
    Value::Obj(
        counts
            .into_iter()
            .map(|(k, v)| (k, Value::int(v)))
            .collect(),
    )
}

fn discrepancies_obj(per_task: &BTreeMap<String, Value>) -> Value {
    Value::Obj(
        per_task
            .iter()
            .filter(|(_, v)| v.get("class").and_then(|x| x.as_str()) != Some("match"))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect(),
    )
}

fn explained_signature(task: &Value, rec: &Value, cur: &Value) -> Option<String> {
    if task.get("extension").and_then(|v| v.as_str()) == Some("noise-channel")
        && rec.get("classification").and_then(|v| v.as_str()) == Some("right_answer_wrong_encoding")
        && rec.get("content_error_rate").and_then(|v| v.as_f64()) == Some(0.0)
        && cur.get("classification").and_then(|v| v.as_str()) == Some("both_wrong")
        && close(
            rec.get("form_error_rate").and_then(|v| v.as_f64()),
            cur.get("form_error_rate").and_then(|v| v.as_f64()),
        )
    {
        return Some("explained:noise-decoder-letters-only-to-token".into());
    }
    if task.get("extension").and_then(|v| v.as_str()) == Some("noise-distort-letter")
        && task
            .get("params")
            .and_then(|p| p.get("mode"))
            .map(|m| m.py_str_flavor(crate::json::Flavor::SmallTools))
            .unwrap_or_default()
            .starts_with("chain")
    {
        return Some("explained:distort-chain-acceptance-class-change".into());
    }
    None
}

pub fn rescore_spatial(
    ctx: &Ctx,
    battery_file: &str,
    run_file: &str,
    reply_field: &str,
    answers_file: Option<&str>,
) -> Result<Value, String> {
    let tasks_arr = load_json(ctx, battery_file)?;
    let mut tasks: BTreeMap<String, Value> = BTreeMap::new();
    for t in tasks_arr.as_arr().cloned().unwrap_or_default() {
        tasks.insert(
            t.get("id")
                .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
                .unwrap_or_default(),
            t,
        );
    }
    let (rows, bad) = load_jsonl(ctx, run_file)?;
    let (scored, provider_errors, raw, dup_disagree) = dedupe_scored(&rows);
    let mut answers: BTreeMap<String, String> = BTreeMap::new();
    if let Some(af) = answers_file {
        let (arows, _) = load_jsonl(ctx, af)?;
        for r in arows {
            let reply = r
                .get("reply")
                .or_else(|| r.get("answer"))
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string();
            answers.insert(
                r.get("id")
                    .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
                    .unwrap_or_default(),
                reply,
            );
        }
    }
    let mut scored_sorted = scored.clone();
    scored_sorted.sort_by(|a, b| a.0.cmp(&b.0));
    let mut per_task: BTreeMap<String, Value> = BTreeMap::new();
    let mut recorded_pairs = Vec::new();
    let mut current_pairs = Vec::new();
    let mut empty_scored = 0i64;
    for (tid, rec) in &scored_sorted {
        let reply = answers.get(tid).cloned().unwrap_or_else(|| {
            rec.get(reply_field)
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string()
        });
        if reply.trim().is_empty() {
            empty_scored += 1;
        }
        let task = tasks
            .get(tid)
            .ok_or_else(|| format!("task id {} not in battery", tid))?;
        let (cur, as_rec, causes) = score_spatial(ctx, task, &reply)?;
        let mut cls = compare_scores(rec, &cur, as_rec.as_ref(), &causes);
        if cls == "UNEXPLAINED" {
            if let Some(e) = explained_signature(task, rec, &cur) {
                cls = e;
            }
        }
        per_task.insert(
            tid.clone(),
            crate::json::obj(vec![
                ("class", Value::Str(cls)),
                (
                    "recorded_verdict",
                    rec.get("verdict").cloned().unwrap_or(Value::Null),
                ),
                (
                    "current_verdict",
                    cur.get("verdict").cloned().unwrap_or(Value::Null),
                ),
                (
                    "recorded_content_error",
                    rec.get("content_error_rate")
                        .cloned()
                        .unwrap_or(Value::Null),
                ),
                (
                    "current_content_error",
                    cur.get("content_error_rate")
                        .cloned()
                        .unwrap_or(Value::Null),
                ),
            ]),
        );
        recorded_pairs.push((
            rec.get("verdict").and_then(|v| v.as_f64()).unwrap_or(0.0),
            rec.get("content_error_rate")
                .and_then(|v| v.as_f64())
                .unwrap_or(0.0),
            rec.get("form_error_rate").and_then(|v| v.as_f64()),
        ));
        current_pairs.push((
            cur.get("verdict").and_then(|v| v.as_f64()).unwrap_or(0.0),
            cur.get("content_error_rate")
                .and_then(|v| v.as_f64())
                .unwrap_or(0.0),
            Some(
                cur.get("form_error_rate")
                    .and_then(|v| v.as_f64())
                    .unwrap_or(0.0),
            ),
        ));
    }
    Ok(crate::json::obj(vec![
        ("battery", Value::Str(battery_file.into())),
        ("run", Value::Str(run_file.into())),
        ("rows", Value::int(rows.len() as i64)),
        ("bad_json_lines", Value::int(bad)),
        ("provider_error_rows", Value::int(provider_errors)),
        ("raw_unscored_rows", Value::int(raw)),
        (
            "duplicate_scored_disagreements",
            Value::Arr(dup_disagree.into_iter().map(Value::Str).collect()),
        ),
        ("empty_replies_scored", Value::int(empty_scored)),
        ("recorded", aggregate(&recorded_pairs)),
        ("rescored_current", aggregate(&current_pairs)),
        ("classes", classes_obj(&per_task)),
        ("discrepancies", discrepancies_obj(&per_task)),
    ]))
}

pub fn rescore_extension(
    ctx: &Ctx,
    tasks_file: &str,
    run_file: &str,
    strip_reply: bool,
) -> Result<Value, String> {
    rescore_extension_files(ctx, &[tasks_file], run_file, strip_reply)
}

/// DECLARED FIX (2026-12-25): the Python main re-scores the Sol
/// run file (both waves, 216 scored ids) against the wave-1 task
/// file only (108 ids) and crashes KeyError
/// 'crosslingual-invariance-13' even with the READ leg restored.
/// Merging both wave task files (ids are disjoint: 108+108)
/// re-scores every scored row; the section is renamed
/// sol_all_branches_both_waves so the denominator is not mislabelled.
pub fn rescore_extension_files(
    ctx: &Ctx,
    tasks_files: &[&str],
    run_file: &str,
    strip_reply: bool,
) -> Result<Value, String> {
    let mut tasks: BTreeMap<String, Value> = BTreeMap::new();
    for tasks_file in tasks_files {
        let tasks_arr = load_json(ctx, tasks_file)?;
        for t in tasks_arr.as_arr().cloned().unwrap_or_default() {
            tasks.insert(
                t.get("id")
                    .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
                    .unwrap_or_default(),
                t,
            );
        }
    }
    let tasks_file = tasks_files.join("+");
    let (rows, bad) = load_jsonl(ctx, run_file)?;
    let (scored, provider_errors, raw, dup_disagree) = dedupe_scored(&rows);
    let mut scored_sorted = scored.clone();
    scored_sorted.sort_by(|a, b| a.0.cmp(&b.0));
    let mut per_task: BTreeMap<String, Value> = BTreeMap::new();
    let mut recorded_pairs = Vec::new();
    let mut current_pairs = Vec::new();
    let mut empty_scored = 0i64;
    let mut unscorable = Value::Obj(Vec::new());
    for (tid, rec) in &scored_sorted {
        let task = tasks
            .get(tid)
            .ok_or_else(|| format!("task id {} not in tasks file", tid))?;
        let mut reply = rec
            .get("reply_verbatim")
            .or_else(|| rec.get("answer"))
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        if strip_reply {
            reply = reply.trim().to_string();
        }
        if reply.trim().is_empty() {
            empty_scored += 1;
        }
        let (cur, err) = if task.get("branch").and_then(|v| v.as_str()) == Some("read")
            || task
                .get("extension")
                .map(|v| *v == Value::Null)
                .unwrap_or(true)
        {
            score_read(
                ctx,
                task.get("family").and_then(|v| v.as_str()).unwrap_or(""),
                task.get("size").and_then(|v| v.as_f64()).unwrap_or(0.0) as i64,
                task.get("seed").and_then(|v| v.as_f64()).unwrap_or(0.0) as i64,
                &reply,
            )
        } else {
            score_extension(
                ctx,
                task.get("extension").unwrap().as_str().unwrap_or(""),
                task.get("seed").unwrap_or(&Value::Null),
                task.get("params").unwrap_or(&Value::Null),
                &reply,
            )
        };
        let cur = match cur {
            Some(c) => c,
            None => {
                unscorable.set(tid, Value::Str(err.unwrap_or_default()));
                per_task.insert(
                    tid.clone(),
                    crate::json::obj(vec![(
                        "class",
                        Value::Str("unscorable-under-current-gate".into()),
                    )]),
                );
                continue;
            }
        };
        let mut cls = compare_scores(rec, &cur, None, &[]);
        if cls == "UNEXPLAINED" {
            if let Some(e) = explained_signature(task, rec, &cur) {
                cls = e;
            }
        }
        per_task.insert(
            tid.clone(),
            crate::json::obj(vec![
                ("class", Value::Str(cls)),
                (
                    "recorded_verdict",
                    rec.get("verdict").cloned().unwrap_or(Value::Null),
                ),
                (
                    "current_verdict",
                    cur.get("verdict").cloned().unwrap_or(Value::Null),
                ),
                (
                    "recorded_content_error",
                    rec.get("content_error_rate")
                        .cloned()
                        .unwrap_or(Value::Null),
                ),
                (
                    "current_content_error",
                    cur.get("content_error_rate")
                        .cloned()
                        .unwrap_or(Value::Null),
                ),
            ]),
        );
        recorded_pairs.push((
            rec.get("verdict").and_then(|v| v.as_f64()).unwrap_or(0.0),
            rec.get("content_error_rate")
                .and_then(|v| v.as_f64())
                .unwrap_or(0.0),
            rec.get("form_error_rate").and_then(|v| v.as_f64()),
        ));
        current_pairs.push((
            cur.get("verdict").and_then(|v| v.as_f64()).unwrap_or(0.0),
            cur.get("content_error_rate")
                .and_then(|v| v.as_f64())
                .unwrap_or(0.0),
            Some(
                cur.get("form_error_rate")
                    .and_then(|v| v.as_f64())
                    .unwrap_or(0.0),
            ),
        ));
    }
    Ok(crate::json::obj(vec![
        ("tasks", Value::Str(tasks_file)),
        ("run", Value::Str(run_file.into())),
        ("rows", Value::int(rows.len() as i64)),
        ("bad_json_lines", Value::int(bad)),
        ("provider_error_rows", Value::int(provider_errors)),
        ("raw_unscored_rows", Value::int(raw)),
        (
            "duplicate_scored_disagreements",
            Value::Arr(dup_disagree.into_iter().map(Value::Str).collect()),
        ),
        ("empty_replies_scored", Value::int(empty_scored)),
        ("unscorable_under_current_gate", unscorable),
        ("recorded", aggregate(&recorded_pairs)),
        ("rescored_current", aggregate(&current_pairs)),
        ("classes", classes_obj(&per_task)),
        ("discrepancies", discrepancies_obj(&per_task)),
    ]))
}

pub fn rescore_read_sol(ctx: &Ctx, run_file: &str) -> Result<Value, String> {
    let (rows, bad) = load_jsonl(ctx, run_file)?;
    let mut sorted = rows.clone();
    sorted.sort_by(|a, b| {
        a.get("id")
            .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
            .unwrap_or_default()
            .cmp(
                &b.get("id")
                    .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
                    .unwrap_or_default(),
            )
    });
    let mut per_task: BTreeMap<String, Value> = BTreeMap::new();
    let mut recorded_pairs = Vec::new();
    let mut current_pairs = Vec::new();
    for rec in &sorted {
        let id = rec
            .get("id")
            .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
            .unwrap_or_default();
        let seed: i64 = id
            .split('-')
            .nth(1)
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| format!("bad READ id {}", id))?;
        let (cur, err) = score_read(
            ctx,
            rec.get("family").and_then(|v| v.as_str()).unwrap_or(""),
            rec.get("size").and_then(|v| v.as_f64()).unwrap_or(0.0) as i64,
            seed,
            rec.get("answer").and_then(|v| v.as_str()).unwrap_or(""),
        );
        let cur = match cur {
            Some(c) => c,
            None => {
                per_task.insert(
                    id,
                    crate::json::obj(vec![
                        ("class", Value::Str("unscorable".into())),
                        ("detail", Value::Str(err.unwrap_or_default())),
                    ]),
                );
                continue;
            }
        };
        let cls = compare_scores(rec, &cur, None, &[]);
        per_task.insert(
            id,
            crate::json::obj(vec![
                ("class", Value::Str(cls)),
                (
                    "recorded_verdict",
                    rec.get("verdict").cloned().unwrap_or(Value::Null),
                ),
                (
                    "current_verdict",
                    cur.get("verdict").cloned().unwrap_or(Value::Null),
                ),
            ]),
        );
        recorded_pairs.push((
            rec.get("verdict").and_then(|v| v.as_f64()).unwrap_or(0.0),
            rec.get("content_error_rate")
                .and_then(|v| v.as_f64())
                .unwrap_or(0.0),
            rec.get("form_error_rate").and_then(|v| v.as_f64()),
        ));
        current_pairs.push((
            cur.get("verdict").and_then(|v| v.as_f64()).unwrap_or(0.0),
            cur.get("content_error_rate")
                .and_then(|v| v.as_f64())
                .unwrap_or(0.0),
            cur.get("form_error_rate").and_then(|v| v.as_f64()),
        ));
    }
    Ok(crate::json::obj(vec![
        ("run", Value::Str(run_file.into())),
        ("rows", Value::int(rows.len() as i64)),
        ("bad_json_lines", Value::int(bad)),
        ("prompt_saved", Value::Bool(false)),
        ("recorded", aggregate(&recorded_pairs)),
        ("rescored_current", aggregate(&current_pairs)),
        ("classes", classes_obj(&per_task)),
        ("discrepancies", discrepancies_obj(&per_task)),
    ]))
}

// ---------- integrity-seal subset (tamper tests 8/9) ----------

const SEAL_DOMAIN: &str = "mizan-integrity-seal-v1";

fn seal_leaf(category: &str, value: &Value) -> [u8; 32] {
    let mut data = format!("{}\0{}\0leaf\0", SEAL_DOMAIN, category).into_bytes();
    data.extend(value.canonical_bytes_flavor(crate::json::Flavor::SmallTools));
    sha256(&data)
}

pub fn merkle_root(category: &str, leaves: &[Value]) -> String {
    if leaves.is_empty() {
        return sha256_hex(format!("{}\0{}\0empty", SEAL_DOMAIN, category).as_bytes());
    }
    let mut level: Vec<Vec<u8>> = leaves
        .iter()
        .map(|l| seal_leaf(category, l).to_vec())
        .collect();
    while level.len() > 1 {
        let mut nxt = Vec::new();
        for i in (0..level.len()).step_by(2) {
            let mut data = format!("{}\0{}\0node\0", SEAL_DOMAIN, category).into_bytes();
            data.extend(&level[i]);
            if i + 1 < level.len() {
                data.extend(&level[i + 1]);
            }
            nxt.push(sha256(&data).to_vec());
        }
        level = nxt;
    }
    level[0].iter().map(|b| format!("{:02x}", b)).collect()
}

fn raw_rows(data: &[u8], path: &str) -> Result<Vec<Value>, String> {
    let text = String::from_utf8(data.to_vec()).map_err(|e| e.to_string())?;
    let mut rows = Vec::new();
    for (idx, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let row = parse(line)?;
        if row.as_obj().is_none() {
            return Err(format!("{}:{}: row not an object", path, idx + 1));
        }
        let mut entry = crate::json::obj(vec![
            ("path", Value::Str(path.into())),
            ("row", Value::int((idx + 1) as i64)),
            ("id", row.get("id").cloned().unwrap_or(Value::Null)),
            ("model", row.get("model").cloned().unwrap_or(Value::Null)),
            (
                "prompt_sha256",
                row.get("prompt_sha256").cloned().unwrap_or(Value::Null),
            ),
            (
                "row_sha256",
                Value::Str(sha256_hex(
                    &row.canonical_bytes_flavor(crate::json::Flavor::SmallTools),
                )),
            ),
        ]);
        if let Some(reply) = row.get("reply_verbatim").and_then(|v| v.as_str()) {
            entry.set("reply_sha256", Value::Str(sha256_text(reply)));
        }
        rows.push(entry);
    }
    Ok(rows)
}

fn chained_rows(data: &[u8], path: &str) -> Result<(Vec<Value>, String), String> {
    let mut rows = raw_rows(data, path).map_err(|e| {
        format!(
            "{}: not clean JSONL rows ({}); a truncated or corrupt run file fails closed, it is never sealed or verified as-is",
            path, e
        )
    })?;
    let mut chain = sha256_hex(format!("{}\0run-seal\0genesis\0{}", SEAL_DOMAIN, path).as_bytes());
    for entry in rows.iter_mut() {
        let row_sha = entry
            .get("row_sha256")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        chain = sha256_hex(
            format!("{}\0run-seal\0row\0{}\0{}", SEAL_DOMAIN, chain, row_sha).as_bytes(),
        );
        entry.set("chain_sha256", Value::Str(chain.clone()));
    }
    Ok((rows, chain))
}

fn normalize_segments(segments: &Value, rows: &[Value], path: &str) -> Result<Vec<Value>, String> {
    let segs = segments
        .as_arr()
        .filter(|a| !a.is_empty())
        .ok_or("run seal segments must be a non-empty list")?;
    let mut normalized: Vec<Value> = Vec::new();
    let mut cursor: i64 = 0;
    for segment in segs {
        if segment.as_obj().is_none() {
            return Err("run seal segment must be an object".into());
        }
        let kind = segment.get("kind").and_then(|v| v.as_str()).unwrap_or("");
        if kind != "at-write" && kind != "post-hoc" {
            return Err("run seal segment kind must be one of ('at-write', 'post-hoc')".into());
        }
        // Shared Value::Int is decimal text; as_i64 matches the
        // old Value::Int(i64) pattern (None for Bool/Float/Str).
        let start = segment.get("row_start").and_then(|v| v.as_i64());
        let end = segment.get("row_end").and_then(|v| v.as_i64());
        let (start, end) = match (start, end) {
            (Some(s), Some(e)) if s == cursor && cursor <= e && e <= rows.len() as i64 => (s, e),
            _ => {
                return Err(
                    "run seal segments must cover rows contiguously from 0 with no gap, overlap, or overrun"
                        .into(),
                )
            }
        };
        if let Some(last) = normalized.last_mut() {
            if last.get("kind").and_then(|v| v.as_str()) == Some(kind) {
                last.set("row_end", Value::int(end));
                cursor = end;
                continue;
            }
        }
        normalized.push(crate::json::obj(vec![
            ("kind", Value::Str(kind.into())),
            ("row_start", Value::int(start)),
            ("row_end", Value::int(end)),
        ]));
        cursor = end;
    }
    if cursor != rows.len() as i64 {
        return Err("run seal segments must cover every row".into());
    }
    for segment in normalized.iter_mut() {
        let end = segment.get("row_end").and_then(|v| v.as_f64()).unwrap() as usize;
        let head = if end == 0 {
            sha256_hex(format!("{}\0run-seal\0genesis\0{}", SEAL_DOMAIN, path).as_bytes())
        } else {
            rows[end - 1]
                .get("chain_sha256")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string()
        };
        segment.set("chain_head_sha256", Value::Str(head));
    }
    Ok(normalized)
}

fn segments_kind(segments: &[Value]) -> String {
    let mut kinds: Vec<&str> = segments
        .iter()
        .map(|s| s.get("kind").and_then(|v| v.as_str()).unwrap_or(""))
        .collect();
    kinds.sort();
    kinds.dedup();
    if kinds.len() == 1 {
        kinds[0].to_string()
    } else {
        "mixed".into()
    }
}

pub fn build_run_seal(
    data: &[u8],
    path: &str,
    kind: &str,
    recorded_at_utc: &str,
) -> Result<Value, String> {
    if !["at-write", "post-hoc", "mixed"].contains(&kind) {
        return Err("run seal kind must be one of ('at-write', 'post-hoc', 'mixed')".to_string());
    }
    let (rows, chain_head) = chained_rows(data, path)?;
    let segments = normalize_segments(
        &Value::Arr(vec![crate::json::obj(vec![
            ("kind", Value::Str(kind.into())),
            ("row_start", Value::int(0)),
            ("row_end", Value::int(rows.len() as i64)),
        ])]),
        &rows,
        path,
    )?;
    let limit2 = if kind == "post-hoc" {
        "Post-hoc seal: proves the bytes are unchanged since the recorded date only; it cannot prove the rows were honest when first written."
    } else if kind == "mixed" {
        "Mixed seal: post-hoc segments prove unchanged since their post-hoc sealing only; at-write segments prove unchanged since each append was sealed. Neither proves rows were honest when first written, and no post-hoc row is upgraded by later at-write appends."
    } else {
        "At-write seal: proves the bytes are unchanged since sealing; it cannot prove the rows were honest when first written."
    };
    let mut seal = crate::json::obj(vec![
        ("schema", Value::Str("mizan-run-seal-v1".into())),
        ("kind", Value::Str(kind.into())),
        ("segments", Value::Arr(segments)),
        ("path", Value::Str(path.into())),
        ("recorded_at_utc", Value::Str(recorded_at_utc.into())),
        (
            "timestamp",
            crate::json::obj(vec![
                ("source", Value::Str("local-system-clock".into())),
                ("trust", Value::Str("untrusted-retrospective".into())),
                ("external_anchor", Value::Null),
            ]),
        ),
        (
            "file",
            crate::json::obj(vec![
                ("path", Value::Str(path.into())),
                ("sha256", Value::Str(sha256_hex(data))),
                ("bytes", Value::int(data.len() as i64)),
            ]),
        ),
        ("row_count", Value::int(rows.len() as i64)),
        (
            "reply_count",
            Value::int(rows.iter().filter(|r| r.has("reply_sha256")).count() as i64),
        ),
        ("rows_root_sha256", Value::Str(merkle_root("run_rows", &rows))),
        ("chain_head_sha256", Value::Str(chain_head)),
        (
            "limits",
            Value::Arr(vec![
                Value::Str("Tamper-evident only against this seal: a consistent reply+score edit, row deletion/insertion/reordering, or truncation after sealing changes a digest and fails verification.".into()),
                Value::Str(limit2.into()),
                Value::Str("An attacker who rewrites both the run file and this seal is undetectable without an external anchor for seal_sha256 recorded before the tampering.".into()),
            ]),
        ),
    ]);
    // Python inserts "rows" before rows_root; order is irrelevant to
    // canonical hashing (sort_keys) but keep the dict shape complete.
    seal.set("rows", Value::Arr(rows));
    let digest = sha256_hex(&seal.canonical_bytes_flavor(crate::json::Flavor::SmallTools));
    seal.set("seal_sha256", Value::Str(digest));
    Ok(seal)
}

pub fn verify_run_seal(
    seal: &Value,
    data: &[u8],
    expected_path: Option<&str>,
) -> Result<Value, String> {
    if seal.as_obj().is_none() {
        return Err("run seal must be an object".into());
    }
    if seal.get("schema").and_then(|v| v.as_str()) != Some("mizan-run-seal-v1") {
        return Err("run seal schema must be 'mizan-run-seal-v1'".into());
    }
    let kind = seal.get("kind").and_then(|v| v.as_str()).unwrap_or("");
    if !["at-write", "post-hoc", "mixed"].contains(&kind) {
        return Err("run seal kind must be one of ('at-write', 'post-hoc', 'mixed')".into());
    }
    let path = seal.get("path").and_then(|v| v.as_str()).unwrap_or("");
    if path.trim().is_empty() {
        return Err("run seal path must be a non-empty string".into());
    }
    if let Some(expected) = expected_path {
        let basename = expected.rsplit('/').next().unwrap_or(expected);
        if !(path == expected || (!path.contains('/') && path == basename)) {
            return Err(format!("run seal is for '{}', not '{}'", path, expected));
        }
    }
    let expected_file = crate::json::obj(vec![
        ("path", Value::Str(path.into())),
        ("sha256", Value::Str(sha256_hex(data))),
        ("bytes", Value::int(data.len() as i64)),
    ]);
    if seal.get("file") != Some(&expected_file) {
        return Err(format!(
            "run seal: {} digest/size differs from the sealed original; a consistent reply+score edit is still an edit",
            path
        ));
    }
    let (rows, chain_head) = chained_rows(data, path)?;
    if seal.get("rows") != Some(&Value::Arr(rows.clone())) {
        return Err(format!(
            "run seal: {} rows do not re-derive (row edited, deleted, inserted, or reordered)",
            path
        ));
    }
    if seal.get("row_count").and_then(|v| v.as_f64()) != Some(rows.len() as f64) {
        return Err("run seal row_count mismatch".into());
    }
    if seal.get("rows_root_sha256").and_then(|v| v.as_str())
        != Some(merkle_root("run_rows", &rows).as_str())
    {
        return Err("run seal rows Merkle root does not recompute".into());
    }
    if seal.get("chain_head_sha256").and_then(|v| v.as_str()) != Some(chain_head.as_str()) {
        return Err("run seal hash-chain head does not recompute".into());
    }
    let segments = if let Some(segs) = seal.get("segments") {
        let normalized = normalize_segments(segs, &rows, path)?;
        if Value::Arr(normalized.clone()) != *segs {
            return Err(
                "run seal segments do not re-derive (boundary moved or chain head forged)".into(),
            );
        }
        if segments_kind(&normalized) != kind {
            return Err("run seal kind disagrees with its segments".into());
        }
        normalized
    } else {
        if kind == "mixed" {
            return Err("a mixed run seal requires explicit segments".into());
        }
        normalize_segments(
            &Value::Arr(vec![crate::json::obj(vec![
                ("kind", Value::Str(kind.into())),
                ("row_start", Value::int(0)),
                ("row_end", Value::int(rows.len() as i64)),
            ])]),
            &rows,
            path,
        )?
    };
    let mut body = seal.clone();
    if let Value::Obj(m) = &mut body {
        m.retain(|(k, _)| k != "seal_sha256");
    }
    if seal.get("seal_sha256").and_then(|v| v.as_str())
        != Some(sha256_hex(&body.canonical_bytes_flavor(crate::json::Flavor::SmallTools)).as_str())
    {
        return Err("run seal_sha256 does not recompute over the seal body; the seal file itself was edited".into());
    }
    Ok(crate::json::obj(vec![
        ("status", Value::Str("sealed-verified".into())),
        ("kind", Value::Str(kind.into())),
        ("segments", Value::Arr(segments)),
        ("path", Value::Str(path.into())),
        ("row_count", Value::int(rows.len() as i64)),
        (
            "reply_count",
            seal.get("reply_count").cloned().unwrap_or(Value::Null),
        ),
        (
            "seal_sha256",
            seal.get("seal_sha256").cloned().unwrap_or(Value::Null),
        ),
        ("chain_head_sha256", Value::Str(chain_head)),
    ]))
}

pub fn classify_run_file(data: &[u8], seal: Option<&Value>, expected_path: Option<&str>) -> Value {
    match seal {
        None => crate::json::obj(vec![
            ("status", Value::Str("legacy-unsealed".into())),
            (
                "path",
                expected_path
                    .map(|p| Value::Str(p.into()))
                    .unwrap_or(Value::Null),
            ),
            ("bytes", Value::int(data.len() as i64)),
            ("sha256_unanchored", Value::Str(sha256_hex(data))),
        ]),
        Some(s) => verify_run_seal(s, data, expected_path).unwrap_or_else(|e| {
            crate::json::obj(vec![
                ("status", Value::Str("error".into())),
                ("error", Value::Str(e)),
            ])
        }),
    }
}

// ---------- tamper tests ----------

pub fn tamper_tests(ctx: &Ctx) -> Result<Value, String> {
    let mut tests = Value::Obj(Vec::new());
    let tasks_arr = load_json(ctx, "current-retest-battery-20261220.json")?;
    let mut tasks: BTreeMap<String, Value> = BTreeMap::new();
    for t in tasks_arr.as_arr().cloned().unwrap_or_default() {
        tasks.insert(
            t.get("id")
                .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
                .unwrap_or_default(),
            t,
        );
    }
    let (rows, _) = load_jsonl(ctx, "current-retest-sol-20261220.jsonl")?;
    let (scored_list, _, _, _) = dedupe_scored(&rows);
    let scored: BTreeMap<String, Value> = scored_list.into_iter().collect();
    let strict_id = scored
        .keys()
        .find(|tid| {
            scored[*tid].get("verdict").and_then(|v| v.as_f64()) == Some(1.0)
                && tasks[*tid].get("kind").and_then(|v| v.as_str()) == Some("gen")
        })
        .cloned()
        .ok_or("no strict gen task")?;
    let reply = scored[&strict_id]
        .get("reply_verbatim")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let flipped = format!(
        "{}{}",
        if reply.starts_with('X') { "Y" } else { "X" },
        &reply[1.min(reply.len())..]
    );
    let (cur, _, _) = score_spatial(ctx, &tasks[&strict_id], &flipped)?;
    tests.set(
        "flip_reply_cell",
        crate::json::obj(vec![
            ("task", Value::Str(strict_id.clone())),
            (
                "detected",
                Value::Bool(
                    cur.get("verdict").and_then(|v| v.as_f64()) == Some(0.0)
                        && cur
                            .get("content_error_rate")
                            .and_then(|v| v.as_f64())
                            .unwrap_or(0.0)
                            > 0.0,
                ),
            ),
            (
                "verdict_after_flip",
                cur.get("verdict").cloned().unwrap_or(Value::Null),
            ),
        ]),
    );

    let t0 = tasks["sym25"].clone();
    let mut tampered = t0.clone();
    let seed = t0.get("seed").and_then(|v| v.as_f64()).unwrap_or(0.0) as i64;
    tampered.set("seed", Value::int(seed + 1));
    let r = regen_spatial_task(ctx, &tampered);
    tests.set(
        "flip_seed",
        crate::json::obj(vec![
            ("task", Value::Str("sym25".into())),
            (
                "detected",
                Value::Bool(
                    r.get("status").and_then(|v| v.as_str()) != Some("regenerated")
                        || !r
                            .get("ideal_identical")
                            .map(|v| v.truthy())
                            .unwrap_or(false)
                        || !r
                            .get("prompt_identical")
                            .map(|v| v.truthy())
                            .unwrap_or(false),
                ),
            ),
            (
                "regen_status",
                r.get("status").cloned().unwrap_or(Value::Null),
            ),
        ]),
    );

    let fail_id = scored
        .keys()
        .find(|tid| {
            scored[*tid].get("verdict").and_then(|v| v.as_f64()) == Some(0.0)
                && tasks[*tid].get("kind").and_then(|v| v.as_str()) == Some("gen")
                && tasks[*tid].get("size") == tasks[&strict_id].get("size")
        })
        .cloned()
        .ok_or("no fail gen task")?;
    let (cur_a, _, _) = score_spatial(
        ctx,
        &tasks[&strict_id],
        scored[&fail_id]
            .get("reply_verbatim")
            .and_then(|v| v.as_str())
            .unwrap_or(""),
    )?;
    let (cur_b, _, _) = score_spatial(
        ctx,
        &tasks[&fail_id],
        scored[&strict_id]
            .get("reply_verbatim")
            .and_then(|v| v.as_str())
            .unwrap_or(""),
    )?;
    tests.set(
        "swap_two_replies",
        crate::json::obj(vec![
            (
                "tasks",
                Value::Arr(vec![
                    Value::Str(strict_id.clone()),
                    Value::Str(fail_id.clone()),
                ]),
            ),
            (
                "detected",
                Value::Bool(
                    compare_scores(&scored[&strict_id], &cur_a, None, &[]) == "UNEXPLAINED"
                        && compare_scores(&scored[&fail_id], &cur_b, None, &[]) == "UNEXPLAINED",
                ),
            ),
        ]),
    );

    let text = std::fs::read_to_string(ctx.runs().join("sol-all-branches-20261220.jsonl"))
        .map_err(|e| e.to_string())?;
    let truncated = &text[..text.len() / 2];
    let mut bad = 0i64;
    for line in truncated.split('\n') {
        if !line.trim().is_empty() && parse(line).is_err() {
            bad += 1;
        }
    }
    tests.set(
        "truncate_run_file",
        crate::json::obj(vec![
            ("detected", Value::Bool(bad >= 1)),
            ("bad_lines", Value::int(bad)),
        ]),
    );

    let (base_scored, base_err, _, _) = dedupe_scored(&rows);
    let mut injected = rows.clone();
    injected.push(crate::json::obj(vec![
        ("id", Value::Str("sym25".into())),
        ("error", Value::Str("HTTP 503 injected".into())),
        ("verdict", Value::Null),
    ]));
    let (inj_scored, inj_err, _, _) = dedupe_scored(&injected);
    tests.set(
        "provider_error_excluded",
        crate::json::obj(vec![
            (
                "detected",
                Value::Bool(inj_scored.len() == base_scored.len() && inj_err == base_err + 1),
            ),
            ("scored_before", Value::int(base_scored.len() as i64)),
            (
                "scored_after_injection",
                Value::int(inj_scored.len() as i64),
            ),
        ]),
    );

    let (cur, _, _) = score_spatial(ctx, &tasks["sym25"], "")?;
    tests.set(
        "empty_reply_scored_zero",
        crate::json::obj(vec![
            (
                "detected",
                Value::Bool(
                    cur.get("verdict").and_then(|v| v.as_f64()) == Some(0.0)
                        && cur
                            .get("content_error_rate")
                            .and_then(|v| v.as_f64())
                            .unwrap_or(0.0)
                            > 0.9,
                ),
            ),
            (
                "verdict",
                cur.get("verdict").cloned().unwrap_or(Value::Null),
            ),
            (
                "content_error_rate",
                cur.get("content_error_rate")
                    .cloned()
                    .unwrap_or(Value::Null),
            ),
        ]),
    );

    let mut fake = scored[&fail_id].clone();
    fake.set("verdict", Value::Float(1.0));
    fake.set("content_error_rate", Value::Float(0.0));
    fake.set("form_error_rate", Value::Float(0.0));
    let (honest, _, _) = score_spatial(
        ctx,
        &tasks[&fail_id],
        scored[&fail_id]
            .get("reply_verbatim")
            .and_then(|v| v.as_str())
            .unwrap_or(""),
    )?;
    tests.set(
        "tamper_recorded_verdict",
        crate::json::obj(vec![
            ("task", Value::Str(fail_id.clone())),
            (
                "detected",
                Value::Bool(compare_scores(&fake, &honest, None, &[]) == "UNEXPLAINED"),
            ),
        ]),
    );

    let original = std::fs::read(ctx.runs().join("current-retest-sol-20261220.jsonl"))
        .map_err(|e| e.to_string())?;
    let seal = build_run_seal(
        &original,
        "runs/current-retest-sol-20261220.jsonl",
        "post-hoc",
        "2026-12-21T00:00:00Z",
    )?;
    let mut edited_rows: Vec<Value> = String::from_utf8_lossy(&original)
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| parse(l).unwrap())
        .collect();
    for row in edited_rows.iter_mut() {
        if row
            .get("id")
            .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
            .as_deref()
            == Some(fail_id.as_str())
            && row.get("verdict").and_then(|v| v.as_f64()) == Some(0.0)
        {
            row.set("reply_verbatim", Value::Str("consistent fake reply".into()));
            row.set("verdict", Value::Float(1.0));
            row.set("content_error_rate", Value::Float(0.0));
            row.set("form_error_rate", Value::Float(0.0));
        }
    }
    let edited = (edited_rows
        .iter()
        .map(|r| r.dumps_flavor(None, false, false, crate::json::Flavor::SmallTools))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n")
        .into_bytes();
    let seal_detected = verify_run_seal(
        &seal,
        &edited,
        Some("runs/current-retest-sol-20261220.jsonl"),
    )
    .is_err();
    tests.set(
        "consistent_reply_and_score_edit_vs_run_seal",
        crate::json::obj(vec![
            ("task", Value::Str(fail_id.clone())),
            ("detected", Value::Bool(seal_detected)),
            (
                "note",
                Value::Str("re-scoring alone cannot detect this; the run seal can, unless the seal is rewritten too (external anchor needed for that boundary)".into()),
            ),
        ]),
    );

    let legacy = classify_run_file(
        &original,
        None,
        Some("runs/current-retest-sol-20261220.jsonl"),
    );
    tests.set(
        "legacy_file_not_presented_as_sealed",
        crate::json::obj(vec![
            (
                "detected",
                Value::Bool(
                    legacy.get("status").and_then(|v| v.as_str()) == Some("legacy-unsealed"),
                ),
            ),
            (
                "status",
                legacy.get("status").cloned().unwrap_or(Value::Null),
            ),
        ]),
    );

    let noise = load_json(ctx, "noise-ladder-tasks-20261218.json")?
        .as_arr()
        .and_then(|a| a.first().cloned())
        .ok_or("no noise task")?;
    let mut args = cli_args(&[
        "extension",
        "gen",
        "--name",
        noise
            .get("extension")
            .and_then(|v| v.as_str())
            .unwrap_or(""),
        "--seed",
        &noise
            .get("seed")
            .map(|s| s.py_str_flavor(crate::json::Flavor::SmallTools))
            .unwrap_or_default(),
    ]);
    if let Some(m) = noise.get("params").and_then(|p| p.as_obj()) {
        let mut sorted = m.clone();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        for (k, v) in sorted {
            args.push("--param".into());
            args.push(format!(
                "{}={}",
                k,
                v.py_str_flavor(crate::json::Flavor::SmallTools)
            ));
        }
    }
    let (ok, g) = cli(ctx, &args, None);
    if !ok {
        return Err(format!(
            "extension gen failed: {}",
            g.py_str_flavor(crate::json::Flavor::SmallTools)
        ));
    }
    let g_ideal = g
        .get("ideal")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let mut saved = noise.clone();
    saved.set("ideal", Value::Str(g_ideal.clone()));
    saved.set("ideal_sha256", Value::Str(sha256_text(&g_ideal)));
    saved.set(
        "prompt_sha256",
        Value::Str(sha256_text(
            noise.get("prompt").and_then(|v| v.as_str()).unwrap_or(""),
        )),
    );
    saved.set(
        "extension_spec",
        crate::json::obj(vec![
            (
                "extension",
                noise.get("extension").cloned().unwrap_or(Value::Null),
            ),
            ("seed", noise.get("seed").cloned().unwrap_or(Value::Null)),
            (
                "params",
                noise.get("params").cloned().unwrap_or(Value::Null),
            ),
        ]),
    );
    let honest = regen_extension_task(ctx, &saved);
    let mut bad_ideal_task = saved.clone();
    bad_ideal_task.set("ideal", Value::Str(format!("{}X", g_ideal)));
    bad_ideal_task.set(
        "ideal_sha256",
        Value::Str(sha256_text(&format!("{}X", g_ideal))),
    );
    let bad_ideal = regen_extension_task(ctx, &bad_ideal_task);
    let mut bad_spec_task = saved.clone();
    bad_spec_task.set(
        "extension_spec",
        crate::json::obj(vec![
            (
                "extension",
                noise.get("extension").cloned().unwrap_or(Value::Null),
            ),
            (
                "seed",
                Value::int(noise.get("seed").and_then(|v| v.as_f64()).unwrap_or(0.0) as i64 + 1),
            ),
            (
                "params",
                noise.get("params").cloned().unwrap_or(Value::Null),
            ),
        ]),
    );
    let bad_spec = regen_extension_task(ctx, &bad_spec_task);
    let mut bad_hash_task = saved.clone();
    bad_hash_task.set("ideal_sha256", Value::Str(sha256_text("tampered")));
    let bad_hash = regen_extension_task(ctx, &bad_hash_task);
    tests.set(
        "tamper_saved_extension_ideal_spec_hash",
        crate::json::obj(vec![
            ("task", noise.get("id").cloned().unwrap_or(Value::Null)),
            (
                "detected",
                Value::Bool(
                    honest.get("ideal_identical") == Some(&Value::Bool(true))
                        && bad_ideal.get("ideal_identical") == Some(&Value::Bool(false))
                        && bad_spec.get("status").and_then(|v| v.as_str())
                            == Some("refused-by-current-gate")
                        && bad_hash.get("ideal_sha256_identical") == Some(&Value::Bool(false)),
                ),
            ),
        ]),
    );

    let hist = regen_extension_task(ctx, &noise);
    let mut no_spec_task = noise.clone();
    if let Value::Obj(m) = &mut no_spec_task {
        m.retain(|(k, _)| k != "params");
    }
    let no_spec = regen_extension_task(ctx, &no_spec_task);
    let noise_id = noise
        .get("id")
        .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
        .unwrap_or_default();
    let mut summary_map = BTreeMap::new();
    summary_map.insert(noise_id.clone(), hist.clone());
    let summary = summarise_regen(&summary_map);
    tests.set(
        "missing_extension_ideal_labelled_not_saved",
        crate::json::obj(vec![
            ("task", noise.get("id").cloned().unwrap_or(Value::Null)),
            (
                "detected",
                Value::Bool(
                    hist.get("ideal_saved") == Some(&Value::Bool(false))
                        && !hist.has("ideal_identical")
                        && summary.get("ideal_checked").and_then(|v| v.as_f64()) == Some(0.0)
                        && summary.get("ideal_not_saved").and_then(|v| v.as_f64()) == Some(1.0)
                        && no_spec.get("status").and_then(|v| v.as_str())
                            == Some("non-regenerable-from-task-file"),
                ),
            ),
        ]),
    );
    Ok(tests)
}

// ---------- main ----------

pub const SPATIAL_BATTERIES: [&str; 4] = [
    "current-retest-battery-20261220.json",
    "final-rust-battery-20261218.json",
    "muse-battery-20261218.json",
    "gemini-spatial-battery-20261218.json",
];
pub const EXTENSION_TASK_FILES: [&str; 4] = [
    "sol-all-branches-tasks-wave1-20261220.json",
    "sol-all-branches-tasks-wave2-20261220.json",
    "noise-ladder-tasks-20261218.json",
    "distort-ladder-tasks-20261218.json",
];

pub fn not_covered() -> Value {
    crate::json::obj(vec![
        (
            "transfer-*.jsonl / mercury-*.jsonl (2026-12-09..11)",
            Value::Str("historical rebuild-8 Python engine; no task battery file in rust/runs, ideals embedded per-row; seed regeneration would need the historical engine, not the current product tree".into()),
        ),
        (
            "deepseekv41flash-read-rebuild8-*.jsonl + deepseek-read-rescored",
            Value::Str("same historical READ engine; rescored file has no raw replies".into()),
        ),
        (
            "root runs/ (../runs) batteries (all-criteria, relational-compare, dynamic-attack, k-*)",
            Value::Str("outside the rust product tree; not shipped evidence for the headline numbers reproduced here".into()),
        ),
    ])
}

pub fn main_report(ctx: &Ctx) -> Result<Value, String> {
    let mut report = crate::json::obj(vec![
        ("harness", Value::Str("independent_reproduction.py".into())),
        (
            "scope",
            Value::Str("local artifacts only; no provider/model calls".into()),
        ),
        ("binary_sha256", Value::Str(sha256_file(&ctx.bin)?)),
        ("regeneration", Value::Obj(Vec::new())),
        ("rescoring", Value::Obj(Vec::new())),
        ("not_covered", not_covered()),
    ]);
    let mut regeneration = Value::Obj(Vec::new());
    for name in SPATIAL_BATTERIES {
        let tasks = load_json(ctx, name)?;
        let mut results: BTreeMap<String, Value> = BTreeMap::new();
        for t in tasks.as_arr().cloned().unwrap_or_default() {
            results.insert(
                t.get("id")
                    .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
                    .unwrap_or_default(),
                regen_spatial_task(ctx, &t),
            );
        }
        let mut summary = summarise_regen(&results);
        summary.set(
            "file_sha256",
            Value::Str(sha256_file(&ctx.runs().join(name))?),
        );
        regeneration.set(name, summary);
    }
    for name in EXTENSION_TASK_FILES {
        let tasks = load_json(ctx, name)?;
        let mut results: BTreeMap<String, Value> = BTreeMap::new();
        for t in tasks.as_arr().cloned().unwrap_or_default() {
            let r = if t.get("branch").and_then(|v| v.as_str()) == Some("read")
                || t.get("extension")
                    .map(|v| *v == Value::Null)
                    .unwrap_or(true)
            {
                regen_read_task(ctx, &t)
            } else {
                regen_extension_task(ctx, &t)
            };
            results.insert(
                t.get("id")
                    .map(|v| v.py_str_flavor(crate::json::Flavor::SmallTools))
                    .unwrap_or_default(),
                r,
            );
        }
        let mut summary = summarise_regen(&results);
        summary.set(
            "file_sha256",
            Value::Str(sha256_file(&ctx.runs().join(name))?),
        );
        regeneration.set(name, summary);
    }
    report.set("regeneration", regeneration);

    let mut rescoring = Value::Obj(Vec::new());
    rescoring.set(
        "sol_all_branches_both_waves",
        rescore_extension_files(
            ctx,
            &[
                "sol-all-branches-tasks-wave1-20261220.json",
                "sol-all-branches-tasks-wave2-20261220.json",
            ],
            "sol-all-branches-20261220.jsonl",
            true,
        )?,
    );
    rescoring.set(
        "current_retest_sol",
        rescore_spatial(
            ctx,
            "current-retest-battery-20261220.json",
            "current-retest-sol-20261220.jsonl",
            "reply_verbatim",
            None,
        )?,
    );
    rescoring.set(
        "current_retest_deepseek",
        rescore_spatial(
            ctx,
            "current-retest-battery-20261220.json",
            "current-retest-deepseek1214-20261220.jsonl",
            "reply_verbatim",
            None,
        )?,
    );
    for model in ["sol", "deepseek1214", "astra"] {
        rescoring.set(
            &format!("final_rust_{}", model),
            rescore_spatial(
                ctx,
                "final-rust-battery-20261218.json",
                &format!("final-rust-{}-20261218.jsonl", model),
                "reply_verbatim",
                None,
            )?,
        );
    }
    rescoring.set(
        "gemini_spatial",
        rescore_spatial(
            ctx,
            "gemini-spatial-battery-20261218.json",
            "gemini-spatial-20261218.jsonl",
            "reply_verbatim",
            None,
        )?,
    );
    rescoring.set(
        "muse_battery",
        rescore_spatial(
            ctx,
            "muse-battery-20261218.json",
            "muse-results-20261218.jsonl",
            "reply_verbatim",
            Some("muse-answers.jsonl"),
        )?,
    );
    for model in ["muse", "deepseek1214", "sol"] {
        rescoring.set(
            &format!("noise_ladder_{}", model),
            rescore_extension(
                ctx,
                "noise-ladder-tasks-20261218.json",
                &format!("noise-ladder-{}-20261218.jsonl", model),
                false,
            )?,
        );
    }
    for model in ["muse", "deepseek1214"] {
        rescoring.set(
            &format!("distort_ladder_{}", model),
            rescore_extension(
                ctx,
                "distort-ladder-tasks-20261218.json",
                &format!("distort-ladder-{}-20261218.jsonl", model),
                false,
            )?,
        );
    }
    rescoring.set(
        "read_sol_15",
        rescore_read_sol(ctx, "read-sol-20261218.jsonl")?,
    );
    report.set("rescoring", rescoring.clone());

    let tamper = tamper_tests(ctx)?;
    report.set("tamper_tests", tamper.clone());

    let mut unexplained: Vec<String> = Vec::new();
    if let Value::Obj(sections) = &rescoring {
        for (name, section) in sections {
            if let Some(disc) = section.get("discrepancies").and_then(|d| d.as_obj()) {
                for (tid, d) in disc {
                    if d.get("class").and_then(|v| v.as_str()) == Some("UNEXPLAINED") {
                        unexplained.push(format!("{}:{}", name, tid));
                    }
                }
            }
        }
    }
    unexplained.sort();
    let tamper_all = tamper
        .as_obj()
        .map(|m| {
            m.iter()
                .all(|(_, t)| t.get("detected").map(|v| v.truthy()).unwrap_or(false))
        })
        .unwrap_or(false);
    report.set(
        "unexplained_discrepancies",
        Value::Arr(unexplained.into_iter().map(Value::Str).collect()),
    );
    report.set("tamper_all_detected", Value::Bool(tamper_all));
    Ok(report)
}
