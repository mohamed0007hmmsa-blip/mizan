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

use engine::drawing::{generate_full_task, generate_tasks, GenerateOptions};
use engine::json_str;
use engine::program::Task;
use std::io::Read;

// --- minimal JSON value + parser (std only) -------------------------------

#[derive(Clone, Debug)]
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
    fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Num(n) => Some(*n as i64),
            _ => None,
        }
    }
    fn as_u64(&self) -> Option<u64> {
        self.as_i64().map(|n| n as u64)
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
    _src: &'a str,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Parser<'a> {
        Parser {
            chars: src.chars().collect(),
            pos: 0,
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
        while matches!(self.peek(), Some(c) if c.is_whitespace()) {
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
            Some('"') => Ok(Json::Str(self.string()?)),
            Some('t') => self.literal("true", Json::Bool(true)),
            Some('f') => self.literal("false", Json::Bool(false)),
            Some('n') => self.literal("null", Json::Null),
            Some(_) => self.number(),
            None => Err("unexpected end of input".into()),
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
        text.parse::<f64>()
            .map(Json::Num)
            .map_err(|_| format!("bad number {text:?}"))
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
                        let hex: String = (0..4).filter_map(|_| self.bump()).collect();
                        let code = u32::from_str_radix(&hex, 16)
                            .map_err(|_| "bad \\u escape".to_string())?;
                        // Surrogate pairs: battery specs are ASCII;
                        // lone surrogates become replacement chars.
                        out.push(char::from_u32(code).unwrap_or('\u{fffd}'));
                    }
                    other => return Err(format!("bad escape {other:?}")),
                },
                Some(c) => out.push(c),
            }
        }
    }
}

// --- spec -> options -------------------------------------------------------

fn options_from(spec: &Json) -> GenerateOptions {
    let mut opts = GenerateOptions::default();
    if let Some(v) = spec.get("seed") {
        opts.seed = v.as_u64();
    }
    if let Some(v) = spec.get("width") {
        opts.width = v.as_i64();
    }
    if let Some(v) = spec.get("height") {
        opts.height = v.as_i64();
    }
    if let Some(v) = spec.get("shape_kind") {
        opts.shape_kind = v.as_str().map(|s| s.to_string());
    }
    if let Some(v) = spec.get("rule_kinds") {
        opts.rule_kinds = v.as_str_vec();
    }
    if let Some(v) = spec.get("n_rules") {
        opts.n_rules = v.as_i64();
    }
    if let Some(v) = spec.get("symbol_mode") {
        opts.symbol_mode = v.as_str().map(|s| s.to_string());
    }
    if let Some(v) = spec.get("colors") {
        opts.colors = v.as_str_vec();
    }
    if let Some(v) = spec.get("symbols") {
        opts.symbols = v.as_str_vec();
    }
    if let Some(v) = spec.get("unique_loop") {
        if let Some(b) = v.as_bool() {
            opts.unique_loop = b;
        }
    }
    if let Some(v) = spec.get("node_budget") {
        if let Some(n) = v.as_u64() {
            opts.node_budget = n;
        }
    }
    if let Some(v) = spec.get("max_discriminators") {
        if let Some(n) = v.as_i64() {
            opts.max_discriminators = n as usize;
        }
    }
    opts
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
    if let Some(tasks_spec) = spec.get("tasks") {
        let n = tasks_spec.get("n").and_then(|v| v.as_i64()).unwrap_or(0);
        let seed = tasks_spec.get("seed").and_then(|v| v.as_u64());
        let opts = options_from(tasks_spec);
        return match generate_tasks(n, seed, &opts) {
            Ok(tasks) => {
                let inner: Vec<String> = tasks.iter().map(task_json).collect();
                format!("{{\"ok\": true, \"tasks\": [{}]}}", inner.join(", "))
            }
            Err(e) => format!("{{\"ok\": false, \"error\": {}}}", json_str(&e)),
        };
    }
    let opts = options_from(spec);
    match generate_full_task(&opts) {
        Ok(task) => format!("{{\"ok\": true, \"task\": {}}}", task_json(&task)),
        Err(e) => format!("{{\"ok\": false, \"error\": {}}}", json_str(&e)),
    }
}

fn main() {
    let mut input = String::new();
    std::io::stdin()
        .read_to_string(&mut input)
        .expect("read stdin");
    for line in input.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let spec = Parser::new(line)
            .value()
            .unwrap_or_else(|e| panic!("bad spec {line:?}: {e}"));
        println!("{}", run_spec(&spec));
    }
}
