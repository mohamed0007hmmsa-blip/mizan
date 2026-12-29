//! JSON value preserving object order and int/float distinction,
//! a parser producing Python `json` error strings for common defects,
//! and `json.dumps` formatting (indent / sort_keys / ensure_ascii).
//!
//! Nesting depth is capped at [`MAX_DEPTH`] (128, same bound as
//! the engine-cli parser): deeper input is a typed parse error,
//! never a stack-overflow abort (red measure 2026-12-26, M7:
//! depth 10,000 aborted the process, exit 134). Values built
//! programmatically deeper than the cap are the builder's
//! responsibility; `dumps`/drop recursion on such a value is a
//! declared residual, unreachable from parsed input.
//!
//! Declared scoped-out dimensions (LOCK4 D′, 2026-12-28; behavior
//! there is declared below, not Python semantics): integer-syntax
//! inputs whose value is outside i64 are refused with a typed
//! [`ParseError`] (never degraded to float, saturated, or wrapped;
//! float-syntax inputs are unaffected); nesting depth > 128 is
//! refused typed as above; unpaired `\uD800`–`\uDFFF` escapes
//! substitute U+FFFD (Rust `String` cannot hold a lone surrogate).
//! Duplicate object keys follow Python dict semantics: the later
//! value replaces, at the first insertion position; pair-list
//! preservation is not claimed.

use std::cmp::Ordering;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    List(Vec<Value>),
    Obj(Vec<(String, Value)>),
}

impl Value {
    pub fn get(&self, key: &str) -> Option<&Value> {
        match self {
            Value::Obj(pairs) => pairs.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_list(&self) -> Option<&[Value]> {
        match self {
            Value::List(l) => Some(l),
            _ => None,
        }
    }
    pub fn as_obj(&self) -> Option<&[(String, Value)]> {
        match self {
            Value::Obj(o) => Some(o),
            _ => None,
        }
    }
    pub fn truthy(&self) -> bool {
        match self {
            Value::Null => false,
            Value::Bool(b) => *b,
            Value::Int(i) => *i != 0,
            Value::Float(f) => *f != 0.0,
            Value::Str(s) => !s.is_empty(),
            Value::List(l) => !l.is_empty(),
            Value::Obj(o) => !o.is_empty(),
        }
    }
    /// Python type name for error messages.
    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Null => "NoneType",
            Value::Bool(_) => "bool",
            Value::Int(_) => "int",
            Value::Float(_) => "float",
            Value::Str(_) => "str",
            Value::List(_) => "list",
            Value::Obj(_) => "dict",
        }
    }
}

pub fn obj(pairs: Vec<(&str, Value)>) -> Value {
    Value::Obj(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}
pub fn s(v: &str) -> Value {
    Value::Str(v.to_string())
}

// ---------------- parser (Python json error strings) ----------------

pub struct ParseError(pub String);

/// Maximum array/object nesting depth accepted by [`parse`].
pub const MAX_DEPTH: usize = 128;

struct Parser<'a> {
    chars: Vec<char>,
    pos: usize, // char index
    depth: usize,
    _src: &'a str,
}

impl<'a> Parser<'a> {
    fn err(&self, msg: &str, pos: usize) -> ParseError {
        let mut line = 1usize;
        let mut col = 1usize;
        for (i, c) in self.chars.iter().enumerate() {
            if i >= pos {
                break;
            }
            if *c == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        }
        ParseError(format!("{msg}: line {line} column {col} (char {pos})"))
    }
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }
    fn ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
            self.pos += 1;
        }
    }
    fn value(&mut self) -> Result<Value, ParseError> {
        self.ws();
        match self.peek() {
            None => Err(self.err("Expecting value", self.pos)),
            Some('{') | Some('[') => {
                if self.depth >= MAX_DEPTH {
                    return Err(self.err(
                        &format!("Maximum nesting depth {MAX_DEPTH} exceeded"),
                        self.pos,
                    ));
                }
                self.depth += 1;
                let out = if self.peek() == Some('{') {
                    self.object()
                } else {
                    self.array()
                };
                self.depth -= 1;
                out
            }
            Some('"') => Ok(Value::Str(self.string()?)),
            Some('t') => self.lit("true", Value::Bool(true)),
            Some('f') => self.lit("false", Value::Bool(false)),
            Some('n') => self.lit("null", Value::Null),
            Some('N') => self.lit("NaN", Value::Float(f64::NAN)),
            Some('I') => self.lit("Infinity", Value::Float(f64::INFINITY)),
            Some('-') => {
                if self.chars.get(self.pos + 1) == Some(&'I') {
                    self.pos += 1;
                    let v = self.lit("Infinity", Value::Float(f64::NEG_INFINITY))?;
                    Ok(v)
                } else {
                    self.number()
                }
            }
            Some(c) if c.is_ascii_digit() => self.number(),
            Some(_) => Err(self.err("Expecting value", self.pos)),
        }
    }
    fn lit(&mut self, word: &str, v: Value) -> Result<Value, ParseError> {
        let start = self.pos;
        for c in word.chars() {
            if self.peek() != Some(c) {
                return Err(self.err("Expecting value", start));
            }
            self.pos += 1;
        }
        Ok(v)
    }
    fn number(&mut self) -> Result<Value, ParseError> {
        let start = self.pos;
        if self.peek() == Some('-') {
            self.pos += 1;
        }
        match self.peek() {
            Some('0') => self.pos += 1,
            Some(c) if c.is_ascii_digit() => {
                while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            _ => return Err(self.err("Expecting value", start)),
        }
        let mut is_float = false;
        if self.peek() == Some('.') {
            is_float = true;
            self.pos += 1;
            if !matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                return Err(self.err("Expecting value", start));
            }
            while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some('+' | '-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                return Err(self.err("Expecting value", start));
            }
            while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        let text: String = self.chars[start..self.pos].iter().collect();
        if is_float {
            Ok(Value::Float(text.parse().unwrap_or(f64::NAN)))
        } else {
            match text.parse::<i64>() {
                Ok(i) => Ok(Value::Int(i)),
                // Python ints are unbounded; Value::Int is i64.
                // Out-of-i64 integer syntax refuses loudly with a
                // typed error (LOCK4 Decision 3) — never silent
                // float degradation, saturation, or wrapping.
                // Manifest bytes never legitimately contain these.
                Err(_) => Err(self.err(
                    "Integer outside i64 range (scoped out, LOCK4 D')",
                    start,
                )),
            }
        }
    }
    fn string(&mut self) -> Result<String, ParseError> {
        let start = self.pos;
        self.pos += 1; // opening quote
        let mut out = String::new();
        loop {
            match self.peek() {
                None => return Err(self.err("Unterminated string starting at", start)),
                Some('"') => {
                    self.pos += 1;
                    return Ok(out);
                }
                Some('\\') => {
                    let esc_pos = self.pos;
                    self.pos += 1;
                    match self.peek() {
                        None => return Err(self.err("Unterminated string starting at", start)),
                        Some(c @ ('"' | '\\' | '/')) => {
                            out.push(c);
                            self.pos += 1;
                        }
                        Some('b') => {
                            out.push('\u{8}');
                            self.pos += 1;
                        }
                        Some('f') => {
                            out.push('\u{c}');
                            self.pos += 1;
                        }
                        Some('n') => {
                            out.push('\n');
                            self.pos += 1;
                        }
                        Some('r') => {
                            out.push('\r');
                            self.pos += 1;
                        }
                        Some('t') => {
                            out.push('\t');
                            self.pos += 1;
                        }
                        Some('u') => {
                            self.pos += 1;
                            let hi = self.hex4(esc_pos)?;
                            if (0xD800..0xDC00).contains(&hi)
                                && self.peek() == Some('\\')
                                && self.chars.get(self.pos + 1) == Some(&'u')
                            {
                                let save = self.pos;
                                self.pos += 2;
                                if let Ok(lo) = self.hex4(esc_pos) {
                                    if (0xDC00..0xE000).contains(&lo) {
                                        let cp = 0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00);
                                        out.push(char::from_u32(cp).unwrap_or('\u{fffd}'));
                                        continue;
                                    }
                                }
                                self.pos = save;
                                out.push('\u{fffd}');
                            } else if (0xD800..0xE000).contains(&hi) {
                                out.push('\u{fffd}');
                            } else {
                                out.push(char::from_u32(hi).unwrap_or('\u{fffd}'));
                            }
                        }
                        Some(_) => {
                            return Err(self.err("Invalid \\escape", esc_pos));
                        }
                    }
                }
                Some(c) if (c as u32) < 0x20 => {
                    return Err(self.err("Invalid control character at", self.pos));
                }
                Some(c) => {
                    out.push(c);
                    self.pos += 1;
                }
            }
        }
    }
    fn hex4(&mut self, esc_pos: usize) -> Result<u32, ParseError> {
        let mut v = 0u32;
        for _ in 0..4 {
            match self.peek().and_then(|c| c.to_digit(16)) {
                Some(d) => {
                    v = v * 16 + d;
                    self.pos += 1;
                }
                None => return Err(self.err("Invalid \\uXXXX escape", esc_pos)),
            }
        }
        Ok(v)
    }
    fn array(&mut self) -> Result<Value, ParseError> {
        self.pos += 1;
        let mut items = Vec::new();
        self.ws();
        if self.peek() == Some(']') {
            self.pos += 1;
            return Ok(Value::List(items));
        }
        loop {
            items.push(self.value()?);
            self.ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some(']') => {
                    self.pos += 1;
                    return Ok(Value::List(items));
                }
                _ => return Err(self.err("Expecting ',' delimiter", self.pos)),
            }
        }
    }
    fn object(&mut self) -> Result<Value, ParseError> {
        self.pos += 1;
        let mut pairs: Vec<(String, Value)> = Vec::new();
        self.ws();
        if self.peek() == Some('}') {
            self.pos += 1;
            return Ok(Value::Obj(pairs));
        }
        loop {
            self.ws();
            if self.peek() != Some('"') {
                return Err(self.err(
                    "Expecting property name enclosed in double quotes",
                    self.pos,
                ));
            }
            let key = self.string()?;
            self.ws();
            if self.peek() != Some(':') {
                return Err(self.err("Expecting ':' delimiter", self.pos));
            }
            self.pos += 1;
            let val = self.value()?;
            // Python dict: later duplicate key replaces value, keeps
            // first insertion position.
            if let Some(slot) = pairs.iter_mut().find(|(k, _)| *k == key) {
                slot.1 = val;
            } else {
                pairs.push((key, val));
            }
            self.ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some('}') => {
                    self.pos += 1;
                    return Ok(Value::Obj(pairs));
                }
                _ => return Err(self.err("Expecting ',' delimiter", self.pos)),
            }
        }
    }
}

pub fn parse(src: &str) -> Result<Value, ParseError> {
    let mut p = Parser {
        chars: src.chars().collect(),
        pos: 0,
        depth: 0,
        _src: src,
    };
    let v = p.value()?;
    p.ws();
    if p.pos != p.chars.len() {
        return Err(p.err("Extra data", p.pos));
    }
    Ok(v)
}

// ---------------- dumps (Python json.dumps) ----------------

fn escape_str(s: &str, ensure_ascii: bool, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if ensure_ascii && (c as u32) > 0x7e => {
                let cp = c as u32;
                if cp > 0xffff {
                    let v = cp - 0x10000;
                    out.push_str(&format!(
                        "\\u{:04x}\\u{:04x}",
                        0xd800 + (v >> 10),
                        0xdc00 + (v & 0x3ff)
                    ));
                } else {
                    out.push_str(&format!("\\u{cp:04x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Python `json.dumps` float rendering (shortest round-trip, `.0`
/// kept; specials `Infinity` / `-Infinity` / `NaN`, exactly as
/// Python's JSON encoder). Finite values render identically to
/// Python float `repr`; the specials differ — see [`py_float_repr`]
/// for the `repr`/`str` rendering. This is the rendering `dumps`
/// uses, so JSON round-trip through [`parse`] holds for specials.
pub fn py_float(f: f64) -> String {
    if f.is_nan() {
        return "NaN".into();
    }
    if f.is_infinite() {
        return if f > 0.0 {
            "Infinity".into()
        } else {
            "-Infinity".into()
        };
    }
    if f == 0.0 {
        return if f.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    // Rust {} gives shortest round-trip without exponent for many
    // values but never uses exponent; Python switches to exponent
    // for >=1e16 or <1e-4. Handle those ranges with format {:e}
    // normalised to Python style (e+XX / e-XX, at least two digits).
    let a = f.abs();
    if a >= 1e16 || a < 1e-4 {
        let s = format!("{f:e}"); // e.g. 1.5e16, 1e-5
        if let Some((mant, exp)) = s.split_once('e') {
            let exp: i32 = exp.parse().unwrap_or(0);
            let mant = if mant.contains('.') {
                mant.to_string()
            } else {
                format!("{mant}.0")
            };
            // Python: 1e+16 (no .0) actually repr(1e16)='1e+16'.
            let mant = mant.strip_suffix(".0").unwrap_or(&mant).to_string();
            return format!("{mant}e{}{:02}", if exp < 0 { "-" } else { "+" }, exp.abs());
        }
        return s;
    }
    let s = format!("{f}");
    if s.contains('.') {
        s
    } else {
        format!("{s}.0")
    }
}

/// Python float `repr` rendering (also `str(float)`): specials
/// `inf` / `-inf` / `nan`; finite values identical to [`py_float`]
/// (Python's JSON encoder uses float `repr` for finite values and
/// substitutes `Infinity`/`NaN` only for the specials). LOCK4
/// Decision 2: the two renderings are bound separately (ABB-08);
/// `dumps` must keep using [`py_float`], never this, or JSON
/// round-trip of specials breaks. Declared partial wiring: wired
/// repr/str-context callers outside json.rs still call `py_float`
/// and render specials as `Infinity`/`NaN` — a named unbound
/// caller divergence until a future lock migrates them.
pub fn py_float_repr(f: f64) -> String {
    if f.is_nan() {
        return "nan".into();
    }
    if f.is_infinite() {
        return if f > 0.0 { "inf".into() } else { "-inf".into() };
    }
    py_float(f)
}

pub struct DumpsOpts {
    pub indent: Option<usize>,
    pub sort_keys: bool,
    pub ensure_ascii: bool,
}

pub fn dumps(v: &Value, opts: &DumpsOpts) -> String {
    let mut out = String::new();
    write_value(v, opts, 0, &mut out);
    out
}

fn write_value(v: &Value, opts: &DumpsOpts, level: usize, out: &mut String) {
    match v {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Int(i) => out.push_str(&i.to_string()),
        Value::Float(f) => out.push_str(&py_float(*f)),
        Value::Str(s) => escape_str(s, opts.ensure_ascii, out),
        Value::List(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                if let Some(ind) = opts.indent {
                    out.push('\n');
                    out.push_str(&" ".repeat(ind * (level + 1)));
                } else if i > 0 {
                    out.push(' ');
                }
                write_value(item, opts, level + 1, out);
            }
            if let Some(ind) = opts.indent {
                out.push('\n');
                out.push_str(&" ".repeat(ind * level));
            }
            out.push(']');
        }
        Value::Obj(pairs) => {
            if pairs.is_empty() {
                out.push_str("{}");
                return;
            }
            let mut pairs: Vec<&(String, Value)> = pairs.iter().collect();
            if opts.sort_keys {
                pairs.sort_by(|a, b| a.0.cmp(&b.0));
            }
            out.push('{');
            for (i, (k, val)) in pairs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                if let Some(ind) = opts.indent {
                    out.push('\n');
                    out.push_str(&" ".repeat(ind * (level + 1)));
                } else if i > 0 {
                    out.push(' ');
                }
                escape_str(k, opts.ensure_ascii, out);
                out.push_str(": ");
                write_value(val, opts, level + 1, out);
            }
            if let Some(ind) = opts.indent {
                out.push('\n');
                out.push_str(&" ".repeat(ind * level));
            }
            out.push('}');
        }
    }
}

/// Python ordering for mixed str keys (codepoint order = byte order
/// for UTF-8, so plain cmp works).
pub fn cmp_str(a: &str, b: &str) -> Ordering {
    a.cmp(b)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deep_nesting_is_typed_error_not_abort() {
        // M7 planted fault: depth 10,000 aborted (exit 134).
        for depth in [MAX_DEPTH + 1, 1_000, 10_000] {
            let src = "[".repeat(depth) + &"]".repeat(depth);
            let err = parse(&src).expect_err("deep array must refuse");
            assert!(err.0.contains("Maximum nesting depth"), "{}", err.0);
            let src = "{\"a\":".repeat(depth) + "1" + &"}".repeat(depth);
            assert!(parse(&src).is_err(), "deep object {depth} must refuse");
        }
        // At the cap, honest nesting still parses.
        let src = "[".repeat(MAX_DEPTH) + &"]".repeat(MAX_DEPTH);
        assert!(parse(&src).is_ok());
        assert!(parse("{\"a\": [1, {\"b\": 2}]}").is_ok());
        println!("M7 planted: deep JSON refused 6/6, at-cap parses");
    }
}
