//! Legacy-generator equivalence dump: reads JSON spec lines
//! from stdin, prints one JSON result line per spec.
//! Driven by `rust/equivalence_legacy.py`, which owns the
//! battery and compares against Python `generate_task` /
//! `generate_full_task` / `generate_tasks` on identical
//! seeds/params.
//!
//! Spec: {"seed":N,"width":N,"height":N,"shape_kind":"...",
//!        "rule_kinds":[...],"n_rules":N,"symbol_mode":"...",
//!        "colors":[...],"symbols":[...],"unique_loop":bool,
//!        "node_budget":N,"max_discriminators":N}
//!   or  {"tasks":{"n":N,"seed":N, ...same options...}}
//! Result: {"ok":true,"task":{...}} / {"ok":true,"tasks":[...]}
//!      or {"ok":false,"error":"..."} (Python exception message).
//!
//! INTERNAL OPERATOR DUMP ONLY: every task object carries
//! `task_id`, `seed` and `ideal_rows`. Never send this output
//! (or any part of it) to a model being measured.
//!
//! Specs are validated strictly (audit 2026-12-20): a spec must
//! be one JSON object with no trailing text, no duplicate or
//! unknown keys, and correctly typed values (`null` means
//! "absent" for optional fields, mirroring Python `None`).
//! Anything else is one `{"ok":false,...}` line, never a
//! silently-defaulted (hence random-seeded) task and never a
//! panic that drops the remaining specs. Semantic errors
//! (bad shape, width 0, ...) still go to the generator so
//! their messages keep matching Python exactly.

use engine::drawing::{generate_full_task, generate_tasks, GenerateOptions};
use engine::json_str;
use engine::program::Task;
use engine_core::valid_json_number;
use std::io::Read;

// --- minimal JSON value + parser (std only) -------------------------------

#[derive(Clone, Debug, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(pairs) => pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    /// Strict integer: finite, integral, in `i64` range. The old
    /// `as` cast truncated 5.9 to 5 and saturated infinities.
    fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Num(n)
                if n.is_finite()
                    && n.fract() == 0.0
                    && *n >= i64::MIN as f64
                    && *n < 9_223_372_036_854_775_808.0_f64 =>
            {
                Some(*n as i64)
            }
            _ => None,
        }
    }
    /// Strict non-negative integer. The old cast wrapped -1 to
    /// `u64::MAX` (a different seed / an effectively unbounded
    /// budget). Seeds above 2^53 cannot be represented exactly
    /// by the f64 JSON number anyway and are rejected by the
    /// integral/range checks in practice via `as_i64` bounds
    /// only up to i64::MAX; that is the documented spec range.
    fn as_u64(&self) -> Option<u64> {
        self.as_i64().and_then(|n| u64::try_from(n).ok())
    }
    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }
    fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }
    fn as_str_vec(&self) -> Option<Vec<String>> {
        match self {
            Json::Arr(items) => items
                .iter()
                .map(|i| i.as_str().map(|s| s.to_string()))
                .collect(),
            _ => None,
        }
    }
}

struct Parser<'a> {
    chars: Vec<char>,
    pos: usize,
    depth: usize,
    _src: &'a str,
}

/// Specs nest at most 3 deep (tasks -> options -> string array).
/// The bound stops a deeply nested line from overflowing the
/// stack (100k '[' aborted the process before this audit).
const MAX_DEPTH: usize = 32;

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Parser<'a> {
        Parser {
            chars: src.chars().collect(),
            pos: 0,
            depth: 0,
            _src: src,
        }
    }
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }
    fn bump(&mut self) -> Option<char> {
        let c = self.peek();
        if c.is_some() {
            self.pos += 1;
        }
        c
    }
    fn ws(&mut self) {
        // JSON whitespace only (space/tab/LF/CR): NBSP and
        // other Unicode spaces were accepted (fuzz round 2).
        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
            self.pos += 1;
        }
    }
    fn expect(&mut self, want: char) -> Result<(), String> {
        self.ws();
        if self.bump() == Some(want) {
            Ok(())
        } else {
            Err(format!("expected {want:?} at {}", self.pos))
        }
    }
    fn value(&mut self) -> Result<Json, String> {
        self.ws();
        if matches!(self.peek(), Some('{') | Some('[')) {
            self.depth += 1;
            if self.depth > MAX_DEPTH {
                return Err(format!("spec nested deeper than {MAX_DEPTH}"));
            }
            let out = self.container();
            self.depth -= 1;
            return out;
        }
        match self.peek() {
            Some('"') => Ok(Json::Str(self.string()?)),
            Some('t') => self.literal("true", Json::Bool(true)),
            Some('f') => self.literal("false", Json::Bool(false)),
            Some('n') => self.literal("null", Json::Null),
            Some(_) => self.number(),
            None => Err("unexpected end of input".into()),
        }
    }
    fn container(&mut self) -> Result<Json, String> {
        match self.peek() {
            Some('{') => {
                self.bump();
                let mut pairs = Vec::new();
                self.ws();
                if self.peek() == Some('}') {
                    self.bump();
                    return Ok(Json::Obj(pairs));
                }
                loop {
                    let key = match self.value()? {
                        Json::Str(s) => s,
                        _ => return Err("object key must be a string".into()),
                    };
                    self.expect(':')?;
                    let val = self.value()?;
                    pairs.push((key, val));
                    self.ws();
                    match self.bump() {
                        Some(',') => continue,
                        Some('}') => break,
                        other => return Err(format!("bad object separator {other:?}")),
                    }
                }
                Ok(Json::Obj(pairs))
            }
            Some('[') => {
                self.bump();
                let mut items = Vec::new();
                self.ws();
                if self.peek() == Some(']') {
                    self.bump();
                    return Ok(Json::Arr(items));
                }
                loop {
                    items.push(self.value()?);
                    self.ws();
                    match self.bump() {
                        Some(',') => continue,
                        Some(']') => break,
                        other => return Err(format!("bad array separator {other:?}")),
                    }
                }
                Ok(Json::Arr(items))
            }
            _ => Err("expected object or array".into()),
        }
    }
    fn literal(&mut self, word: &str, value: Json) -> Result<Json, String> {
        for want in word.chars() {
            if self.bump() != Some(want) {
                return Err(format!("bad literal, wanted {word}"));
            }
        }
        Ok(value)
    }
    fn number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        while matches!(self.peek(), Some(c) if c.is_ascii_digit() || "-+.eE".contains(c)) {
            self.pos += 1;
        }
        let text: String = self.chars[start..self.pos].iter().collect();
        // Strict JSON number grammar + finite: 01, 1., -.5,
        // +5 and 1e999 (inf) were accepted (fuzz round 2).
        if !valid_json_number(&text) {
            return Err(format!("bad number {text:?}"));
        }
        match text.parse::<f64>() {
            Ok(n) if n.is_finite() => Ok(Json::Num(n)),
            _ => Err(format!("bad number {text:?}")),
        }
    }
    fn hex4(&mut self) -> Result<u32, String> {
        let hex: String = (0..4).filter_map(|_| self.bump()).collect();
        if hex.len() != 4 {
            return Err("bad \\u escape".into());
        }
        u32::from_str_radix(&hex, 16).map_err(|_| "bad \\u escape".to_string())
    }
    fn string(&mut self) -> Result<String, String> {
        self.expect('"')?;
        let mut out = String::new();
        loop {
            match self.bump() {
                None => return Err("unterminated string".into()),
                Some('"') => return Ok(out),
                Some('\\') => match self.bump() {
                    Some('"') => out.push('"'),
                    Some('\\') => out.push('\\'),
                    Some('/') => out.push('/'),
                    Some('b') => out.push('\u{8}'),
                    Some('f') => out.push('\u{c}'),
                    Some('n') => out.push('\n'),
                    Some('r') => out.push('\r'),
                    Some('t') => out.push('\t'),
                    Some('u') => {
                        let code = self.hex4()?;
                        if (0xD800..0xDC00).contains(&code) {
                            // High surrogate: a low-surrogate
                            // escape must follow. The old code
                            // emitted two U+FFFD, silently
                            // changing the requested symbol.
                            if self.bump() != Some('\\') || self.bump() != Some('u') {
                                return Err("lone high surrogate in string".into());
                            }
                            let low = self.hex4()?;
                            if !(0xDC00..0xE000).contains(&low) {
                                return Err("bad low surrogate in string".into());
                            }
                            let c = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                            out.push(char::from_u32(c).ok_or("bad surrogate pair in string")?);
                        } else if (0xDC00..0xE000).contains(&code) {
                            return Err("lone low surrogate in string".into());
                        } else {
                            out.push(char::from_u32(code).ok_or("bad \\u escape")?);
                        }
                    }
                    other => return Err(format!("bad escape {other:?}")),
                },
                // Raw control characters are not JSON strings
                // (fuzz round 2).
                Some(c) if (c as u32) < 0x20 => {
                    return Err("control character in string".into());
                }
                Some(c) => out.push(c),
            }
        }
    }
}

// --- spec -> options -------------------------------------------------------

const OPTION_KEYS: [&str; 12] = [
    "seed",
    "width",
    "height",
    "shape_kind",
    "rule_kinds",
    "n_rules",
    "symbol_mode",
    "colors",
    "symbols",
    "unique_loop",
    "node_budget",
    "max_discriminators",
];

fn check_keys(spec: &Json, extra: &[&str]) -> Result<(), String> {
    let pairs = match spec {
        Json::Obj(pairs) => pairs,
        _ => return Err("spec must be a JSON object".into()),
    };
    let mut seen: Vec<&str> = Vec::new();
    for (key, _) in pairs {
        if seen.contains(&key.as_str()) {
            return Err(format!("duplicate spec key {key:?}"));
        }
        seen.push(key.as_str());
        if !OPTION_KEYS.contains(&key.as_str()) && !extra.contains(&key.as_str()) {
            return Err(format!("unknown spec key {key:?}"));
        }
    }
    Ok(())
}

/// Optional field: absent or `null` (Python `None`) -> `None`;
/// present with the wrong type -> loud error, never a default.
fn opt<'a, T>(
    spec: &'a Json,
    key: &str,
    want: &str,
    f: impl Fn(&'a Json) -> Option<T>,
) -> Result<Option<T>, String> {
    match spec.get(key) {
        None | Some(Json::Null) => Ok(None),
        Some(v) => f(v)
            .map(Some)
            .ok_or_else(|| format!("spec {key:?} must be {want}")),
    }
}

fn options_from(spec: &Json) -> Result<GenerateOptions, String> {
    check_keys(spec, &[])?;
    let mut opts = GenerateOptions {
        seed: opt(spec, "seed", "a non-negative integer", |v| v.as_u64())?,
        width: opt(spec, "width", "an integer", |v| v.as_i64())?,
        height: opt(spec, "height", "an integer", |v| v.as_i64())?,
        shape_kind: opt(spec, "shape_kind", "a string", |v| {
            v.as_str().map(|s| s.to_string())
        })?,
        rule_kinds: opt(spec, "rule_kinds", "an array of strings", |v| {
            v.as_str_vec()
        })?,
        n_rules: opt(spec, "n_rules", "an integer", |v| v.as_i64())?,
        symbol_mode: opt(spec, "symbol_mode", "a string", |v| {
            v.as_str().map(|s| s.to_string())
        })?,
        colors: opt(spec, "colors", "an array of strings", |v| v.as_str_vec())?,
        symbols: opt(spec, "symbols", "an array of strings", |v| v.as_str_vec())?,
        ..GenerateOptions::default()
    };
    if let Some(b) = opt(spec, "unique_loop", "a boolean", |v| v.as_bool())? {
        opts.unique_loop = b;
    }
    if let Some(n) = opt(spec, "node_budget", "a non-negative integer", |v| {
        v.as_u64()
    })? {
        opts.node_budget = n;
    }
    if let Some(n) = opt(spec, "max_discriminators", "a non-negative integer", |v| {
        v.as_u64()
    })? {
        opts.max_discriminators =
            usize::try_from(n).map_err(|_| "spec \"max_discriminators\" too large")?;
    }
    Ok(opts)
}

fn task_json(task: &Task) -> String {
    let rules: Vec<String> = task
        .rules
        .iter()
        .map(|r| {
            let params: Vec<String> = r
                .params
                .iter()
                .map(|(k, v)| format!("{}: {}", json_str(k), json_str(v)))
                .collect();
            format!(
                "{{\"kind\": {}, \"params\": {{{}}}}}",
                json_str(&r.kind),
                params.join(", ")
            )
        })
        .collect();
    let rows: Vec<String> = task
        .ideal
        .rows_as_text()
        .iter()
        .map(|r| json_str(r))
        .collect();
    let symbols: Vec<String> = task.allowed_symbols.iter().map(|s| json_str(s)).collect();
    let colors: Vec<String> = task.allowed_colors.iter().map(|s| json_str(s)).collect();
    format!(
        "{{\"task_id\": {}, \"seed\": {}, \"width\": {}, \"height\": {}, \
         \"shape_kind\": {}, \"symbol_mode\": {}, \"allowed_symbols\": [{}], \
         \"allowed_colors\": [{}], \"rules\": [{}], \"ideal_rows\": [{}], \
         \"description\": {}, \"prompt\": {}, \"unique\": {}, \
         \"uniqueness_method\": {}, \"uniqueness_detail\": {}, \
         \"position_rule_fraction\": {}, \"global_only_unique\": {}}}",
        json_str(&task.task_id),
        task.seed,
        task.width,
        task.height,
        json_str(&task.shape_kind),
        json_str(&task.symbol_mode),
        symbols.join(", "),
        colors.join(", "),
        rules.join(", "),
        rows.join(", "),
        json_str(&task.description),
        json_str(&task.prompt),
        task.unique,
        json_str(&task.uniqueness_method),
        json_str(&task.uniqueness_detail),
        task.position_rule_fraction,
        task.global_only_unique,
    )
}

fn run_spec(spec: &Json) -> String {
    let err = |e: String| format!("{{\"ok\": false, \"error\": {}}}", json_str(&e));
    if let Err(e) = check_keys(spec, &["tasks"]) {
        return err(e);
    }
    if let Some(tasks_spec) = spec.get("tasks") {
        if let Json::Obj(pairs) = spec {
            if pairs.len() > 1 {
                return err("spec \"tasks\" must be the only top-level key".into());
            }
        }
        if !matches!(tasks_spec, Json::Obj(_)) {
            return err("spec \"tasks\" must be an object".into());
        }
        if let Err(e) = check_keys(tasks_spec, &["n"]) {
            return err(e);
        }
        let n = match tasks_spec.get("n") {
            Some(v) => match v.as_i64() {
                Some(n) => n,
                None => return err("spec \"n\" must be an integer".into()),
            },
            None => return err("spec \"tasks\" requires \"n\"".into()),
        };
        // n = 1000000 hung generating tasks (fuzz 2026-12-23).
        if !(0..=10_000).contains(&n) {
            return err(format!("spec \"n\" {n} outside 0..=10000"));
        }
        let seed = match opt(tasks_spec, "seed", "a non-negative integer", |v| v.as_u64()) {
            Ok(seed) => seed,
            Err(e) => return err(e),
        };
        // options_from re-checks keys without "n", so strip it.
        let stripped = match tasks_spec {
            Json::Obj(pairs) => {
                Json::Obj(pairs.iter().filter(|(k, _)| k != "n").cloned().collect())
            }
            _ => unreachable!(),
        };
        let opts = match options_from(&stripped) {
            Ok(opts) => opts,
            Err(e) => return err(e),
        };
        return match generate_tasks(n, seed, &opts) {
            Ok(tasks) => {
                let inner: Vec<String> = tasks.iter().map(task_json).collect();
                format!("{{\"ok\": true, \"tasks\": [{}]}}", inner.join(", "))
            }
            Err(e) => err(e),
        };
    }
    let opts = match options_from(spec) {
        Ok(opts) => opts,
        Err(e) => return err(e),
    };
    match generate_full_task(&opts) {
        Ok(task) => format!("{{\"ok\": true, \"task\": {}}}", task_json(&task)),
        Err(e) => err(e),
    }
}

/// One spec line -> one result line. Parse failures (including
/// trailing text after the JSON value) are an `ok:false` line,
/// never a panic dropping the remaining specs.
fn run_line(line: &str) -> String {
    let mut parser = Parser::new(line);
    let spec = match parser.value() {
        Ok(spec) => spec,
        Err(e) => {
            return format!(
                "{{\"ok\": false, \"error\": {}}}",
                json_str(&format!("bad spec: {e}"))
            )
        }
    };
    parser.ws();
    if parser.pos != parser.chars.len() {
        return format!(
            "{{\"ok\": false, \"error\": {}}}",
            json_str("bad spec: trailing text after JSON value")
        );
    }
    run_spec(&spec)
}

fn main() {
    if std::env::args().len() > 1 {
        eprintln!("usage: legacy_dump < specs.jsonl  (no arguments; specs on stdin)");
        std::process::exit(2);
    }
    let mut input = String::new();
    // Capped stdin: unbounded read exhausted memory on a stray
    // huge input before any spec was parsed (fuzz 2026-12-23).
    if let Err(e) = std::io::stdin()
        .take(16 * 1024 * 1024 + 1)
        .read_to_string(&mut input)
    {
        eprintln!("legacy_dump: reading stdin failed: {e}");
        std::process::exit(1);
    }
    if input.len() > 16 * 1024 * 1024 {
        eprintln!("legacy_dump: stdin exceeds the 16777216 byte limit");
        std::process::exit(1);
    }
    for line in input.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        println!("{}", run_line(line));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rejected(line: &str) -> bool {
        run_line(line).starts_with("{\"ok\": false")
    }

    #[test]
    fn malformed_specs_are_rejected_not_defaulted() {
        // Every one of these silently produced a (random-seeded)
        // task or an empty task list before the 2026-12-20 audit.
        for line in [
            "123",
            "\"hello\"",
            "[]",
            "null",
            "{\"seed\":\"5\"}",
            "{\"seed\":5.9,\"width\":5}",
            "{\"seed\":-1}",
            "{\"seed\":5} GARBAGE",
            "{\"seed\":5,\"seed\":999}",
            "{\"unknown_key\":1,\"seed\":5}",
            "{\"max_discriminators\":-1}",
            "{\"node_budget\":-1}",
            "{\"unique_loop\":\"yes\"}",
            "{\"colors\":[\"red\",2]}",
            "{\"tasks\":123}",
            "{\"tasks\":{\"n\":\"3\"}}",
            "{\"tasks\":{\"seed\":5}}",
            "{\"tasks\":{\"n\":1},\"seed\":5}",
            "not json",
            "{\"seed\":5",
            "{\"seed\":01}",
            "{\"seed\":+5}",
            "{\"seed\":1e999}",
            "{\"seed\":\u{a0}5}",
        ] {
            assert!(rejected(line), "accepted malformed spec: {line}");
        }
    }

    #[test]
    fn deeply_nested_spec_is_rejected_not_stack_overflow() {
        let line = "[".repeat(10_000) + &"]".repeat(10_000);
        assert!(rejected(&line));
    }

    #[test]
    fn surrogate_pairs_decode_and_lone_surrogates_reject() {
        let mut p = Parser::new("\"\\ud83d\\ude00\"");
        assert_eq!(p.value(), Ok(Json::Str("\u{1f600}".into())));
        assert!(rejected("{\"symbols\":[\"\\ud83d\"]}"));
        assert!(rejected("{\"symbols\":[\"\\ude00\"]}"));
    }

    #[test]
    fn valid_spec_shapes_still_parse() {
        // Null optional fields mirror Python None; semantic
        // errors still reach the generator (width 0 below is
        // the generator's message, not a spec-shape error).
        assert!(rejected("{\"seed\":43,\"width\":0,\"height\":5}"));
        let opts = options_from(&Parser::new("{\"seed\":null}").value().unwrap()).unwrap();
        assert_eq!(opts.seed, None);
        let opts = options_from(&Parser::new("{\"seed\":5,\"width\":5}").value().unwrap()).unwrap();
        assert_eq!(opts.seed, Some(5));
        assert_eq!(opts.width, Some(5));
    }

    #[test]
    fn empirical_laws_number_grammar_and_int_casts() {
        // Correspondence for lean/EmpiricalExamples.lean.
        assert!(valid_json_number("0"));
        assert!(valid_json_number("-12.5e-3"));
        for bad in ["", "-", "01", "1.", ".5", "+5", "1e", "--1"] {
            assert!(!valid_json_number(bad), "{bad:?}");
        }
        // as_i64/as_u64: integral finite in range only; the
        // old cast truncated 5.9 and saturated infinities.
        assert_eq!(Json::Num(5.0).as_i64(), Some(5));
        assert_eq!(Json::Num(5.9).as_i64(), None);
        assert_eq!(Json::Num(f64::INFINITY).as_i64(), None);
        assert_eq!(Json::Num(-1.0).as_u64(), None);
        assert_eq!(Json::Num(7.0).as_u64(), Some(7));
    }
}
