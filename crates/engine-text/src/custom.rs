//! Custom-question input: port of `engine/custom.py`.
//!
//! ANY external question with a known correct answer, converted to
//! a symbol-drawing task. Answers may be a single number / letter /
//! word / free text, or a MULTI-PART answer composed jointly in one
//! grid with one bounding box, one filled count, one private
//! constraint set and one verdict; per-part diagnostics are reported
//! alongside, never instead of, the joint verdict.
//!
//! Uniqueness / leak / normalization rules are exactly Python's
//! (see module docstring there): semantic uniqueness by caller
//! assertion + injective glyph composition on normalized answers
//! (ambiguous encodings rejected at input); private-constraint
//! uniqueness certified by `prove_unique`; public conditions alone
//! do NOT uniquely determine the drawing. The answer must not leak
//! into the question unless explicitly allowed; boilerplate leaks
//! fall back through clear/compact/coded prompt forms.

use crate::semantic::{arabic_glyphs, glyph_rows, SemanticResult};
use engine_core::blocks::{is_valid_token, Block, Drawing};
use engine_core::program::{Rule, Task};
use engine_core::{json_str, py_repr_str, py_repr_str_list};
use engine_uniqueness::propagate::prove_unique;
use engine_verify::verify::{verify_drawing, WriteResult};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

/// Answer types.
pub const ANSWER_TYPES: [&str; 4] = ["number", "word", "letter", "free_text"];
/// Relations.
pub const RELATIONS: [&str; 4] = ["below", "above", "right", "left"];

/// Punctuation glyphs extending the semantic table (custom only).
pub const PUNCT_GLYPHS: &[(&str, &[&str])] = &[
    (
        ".",
        &[
            ".....", ".....", ".....", ".....", ".....", ".##..", ".##..",
        ],
    ),
    (
        ",",
        &[
            ".....", ".....", ".....", ".....", ".##..", ".##..", ".#...",
        ],
    ),
    (
        ":",
        &[
            ".....", ".##..", ".##..", ".....", ".##..", ".##..", ".....",
        ],
    ),
    (
        ";",
        &[
            ".....", ".##..", ".##..", ".....", ".##..", ".##..", ".#...",
        ],
    ),
    (
        "?",
        &[
            ".###.", "#...#", "....#", "...#.", "..#..", ".....", "..#..",
        ],
    ),
    (
        "!",
        &[
            "..#..", "..#..", "..#..", "..#..", "..#..", ".....", "..#..",
        ],
    ),
    (
        "'",
        &[
            "..#..", "..#..", ".#...", ".....", ".....", ".....", ".....",
        ],
    ),
    (
        "\"",
        &[
            ".#.#.", ".#.#.", ".#.#.", ".....", ".....", ".....", ".....",
        ],
    ),
    (
        "(",
        &[
            "...#.", "..#..", ".#...", ".#...", ".#...", "..#..", "...#.",
        ],
    ),
    (
        ")",
        &[
            ".#...", "..#..", "...#.", "...#.", "...#.", "..#..", ".#...",
        ],
    ),
    (
        "/",
        &[
            "....#", "....#", "...#.", "..#..", ".#...", "#....", "#....",
        ],
    ),
    (
        "%",
        &[
            "##..#", "##.#.", "....#", "...#.", "..#..", ".#...", "#..##",
        ],
    ),
    (
        "=",
        &[
            ".....", ".....", "#####", ".....", "#####", ".....", ".....",
        ],
    ),
    (
        "<",
        &[
            "...#.", "..#..", ".#...", "#....", ".#...", "..#..", "...#.",
        ],
    ),
    (
        ">",
        &[
            ".#...", "..#..", "...#.", "....#", "...#.", "..#..", ".#...",
        ],
    ),
];

/// All custom glyph characters in Python `CUSTOM_GLYPHS` order
/// (semantic GLYPHS order, then punctuation).
pub fn custom_glyph_chars() -> Vec<&'static str> {
    let mut v = crate::semantic::glyph_chars();
    v.extend(PUNCT_GLYPHS.iter().map(|(c, _)| *c));
    v
}

/// Glyph rows for one character (semantic table + punctuation).
pub fn custom_glyph_rows(ch: &str) -> Result<&'static [&'static str], String> {
    for (c, rows) in PUNCT_GLYPHS {
        if *c == ch {
            return Ok(rows);
        }
    }
    glyph_rows(ch)
}

fn is_supported(ch: char) -> bool {
    let s = ch.to_string();
    custom_glyph_rows(&s).is_ok()
}

fn is_arabic_char(ch: char) -> bool {
    arabic_glyphs().iter().any(|c| c.starts_with(ch))
}
fn has_arabic(text: &str) -> bool {
    text.chars().any(is_arabic_char)
}

const CHAR_SPACING_PX: i64 = 1;
const WORD_GAP_PX: i64 = 3;
const LINE_GAP_PX: i64 = 2;
const PART_GAP_PX: i64 = 2;
const MAX_GRID_DIM: i64 = 1000;
const MAX_GRID_CELLS: i64 = 1_000_000;
const MAX_SCALE: i64 = 100;
const MAX_AUTO_SCALE: i64 = 64;
const MAX_QUESTION_CHARS: usize = 10_000;
const MAX_ANSWER_CHARS: usize = 500;
const MAX_CANDIDATES: usize = 64;
const MAX_PARTS: usize = 16;

const TOP_KEYS: [&str; 13] = [
    "question",
    "answer",
    "parts",
    "answer_type",
    "width",
    "height",
    "symbol",
    "dot_symbol",
    "scale",
    "candidates",
    "public_count",
    "allow_answer_in_question",
    "connect",
];
const PART_KEYS: [&str; 5] = ["answer", "text", "answer_type", "relation", "role"];

/// Python `CUSTOM_SCHEMA` as (key, description) pairs, in order.
pub const CUSTOM_SCHEMA: [(&str, &str); 13] = [
    ("question", "string, required, non-empty"),
    ("answer", "string (or int for number); required unless parts given"),
    ("parts", "list of {answer|text, answer_type?, relation?, role?}; alternative to answer, >= 2 parts"),
    ("answer_type", "number|word|letter|free_text; required with answer, default free_text for parts"),
    ("width", "int, optional grid width (auto if omitted)"),
    ("height", "int, optional grid height (auto if omitted)"),
    ("symbol", "single non-alphanumeric character, default '+'"),
    ("dot_symbol", "single character for Arabic dots, default '-'"),
    ("scale", "int >= 1, optional (auto from grid size, else 2)"),
    ("candidates", "list of alternative answers (same shape as answer; for parts, list of part lists) for classification"),
    ("public_count", "bool, default true: state exact filled count"),
    ("allow_answer_in_question", "bool, default false"),
    ("connect", "bool, default false: draw connector between parts"),
];

/// Schema / leak / ambiguity rejection, with every error found
/// (Python `CustomSpecError`, a `ValueError`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustomSpecError {
    /// Errors found.
    pub errors: Vec<String>,
}
impl CustomSpecError {
    /// Construct a new value.
    pub fn new(errors: Vec<String>) -> Self {
        CustomSpecError { errors }
    }
    /// Single.
    pub fn single(msg: impl Into<String>) -> Self {
        CustomSpecError {
            errors: vec![msg.into()],
        }
    }
}
impl std::fmt::Display for CustomSpecError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.errors.join("; "))
    }
}
impl std::error::Error for CustomSpecError {}

// ---------------------------------------------------------------------------
// Minimal JSON value (std only), distinguishing int from float and
// bool from int exactly as Python's json module does.
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
/// JSON value record (see the module documentation).
pub enum JsonValue {
    /// Null variant.
    Null,
    /// Boolean variant.
    Bool(bool),
    /// Integer literal, raw text (arbitrary precision preserved).
    Int(String),
    /// Float variant.
    Float(f64),
    /// String variant.
    Str(String),
    /// Array variant.
    Arr(Vec<JsonValue>),
    /// Object variant (key/value pairs in document order).
    Obj(Vec<(String, JsonValue)>),
}

impl JsonValue {
    /// Python dict lookup: last duplicate key wins.
    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        match self {
            JsonValue::Obj(pairs) => pairs.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    /// JSON type name.
    pub fn type_name(&self) -> &'static str {
        match self {
            JsonValue::Null => "NoneType",
            JsonValue::Bool(_) => "bool",
            JsonValue::Int(_) => "int",
            JsonValue::Float(_) => "float",
            JsonValue::Str(_) => "str",
            JsonValue::Arr(_) => "list",
            JsonValue::Obj(_) => "dict",
        }
    }
    /// Python truthiness of the value.
    pub fn truthy(&self) -> bool {
        match self {
            JsonValue::Null => false,
            JsonValue::Bool(b) => *b,
            JsonValue::Int(s) => !s.trim_start_matches('-').trim_start_matches('0').is_empty(),
            JsonValue::Float(f) => *f != 0.0,
            JsonValue::Str(s) => !s.is_empty(),
            JsonValue::Arr(a) => !a.is_empty(),
            JsonValue::Obj(o) => !o.is_empty(),
        }
    }
    /// Value as a string, if it is one.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonValue::Str(s) => Some(s),
            _ => None,
        }
    }
    /// Python `_is_int`: int and not bool.
    pub fn is_int(&self) -> bool {
        matches!(self, JsonValue::Int(_))
    }
    /// Value as i64, if it fits.
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            JsonValue::Int(s) => s.parse().ok(),
            _ => None,
        }
    }
    /// Python `repr()` of the value (for error messages).
    pub fn py_repr(&self) -> String {
        match self {
            JsonValue::Null => "None".into(),
            JsonValue::Bool(b) => if *b { "True" } else { "False" }.into(),
            JsonValue::Int(s) => {
                // Normalise leading zeros / -0 as Python int repr.
                let neg = s.starts_with('-');
                let digits = s.trim_start_matches('-').trim_start_matches('0');
                if digits.is_empty() {
                    "0".into()
                } else if neg {
                    format!("-{digits}")
                } else {
                    digits.to_string()
                }
            }
            JsonValue::Float(f) => py_float_repr(*f),
            JsonValue::Str(s) => py_repr_str(s),
            JsonValue::Arr(a) => {
                let inner: Vec<String> = a.iter().map(|v| v.py_repr()).collect();
                format!("[{}]", inner.join(", "))
            }
            JsonValue::Obj(o) => {
                // Python dict: last value, first-insertion key order.
                let mut keys: Vec<&String> = Vec::new();
                for (k, _) in o {
                    if !keys.contains(&k) {
                        keys.push(k);
                    }
                }
                let inner: Vec<String> = keys
                    .iter()
                    .map(|k| format!("{}: {}", py_repr_str(k), self.get(k).unwrap().py_repr()))
                    .collect();
                format!("{{{}}}", inner.join(", "))
            }
        }
    }

    /// Parse.
    pub fn parse(text: &str) -> Result<JsonValue, String> {
        let chars: Vec<char> = text.chars().collect();
        let mut pos = 0usize;
        let v = parse_value(&chars, &mut pos, 0)?;
        skip_ws(&chars, &mut pos);
        if pos != chars.len() {
            return Err(format!("Extra data: line 1 column {}", pos + 1));
        }
        Ok(v)
    }
}

/// Python `repr(float)` approximation for error messages.
pub(crate) fn py_float_repr(f: f64) -> String {
    if f.is_nan() {
        return "nan".into();
    }
    if f.is_infinite() {
        return if f > 0.0 { "inf" } else { "-inf" }.into();
    }
    let s = format!("{f}");
    if s.contains('.') || s.contains('e') {
        s
    } else {
        format!("{s}.0")
    }
}

fn skip_ws(chars: &[char], pos: &mut usize) {
    while *pos < chars.len() && matches!(chars[*pos], ' ' | '\t' | '\n' | '\r') {
        *pos += 1;
    }
}

fn parse_value(chars: &[char], pos: &mut usize, depth: usize) -> Result<JsonValue, String> {
    // A spec nests at most a handful of levels; unbounded
    // nesting overflowed the stack (abort, not a clean error).
    if depth > 128 {
        return Err("JSON nesting exceeds 128 levels".into());
    }
    skip_ws(chars, pos);
    match chars.get(*pos) {
        Some('{') => {
            *pos += 1;
            let mut pairs = Vec::new();
            skip_ws(chars, pos);
            if chars.get(*pos) == Some(&'}') {
                *pos += 1;
                return Ok(JsonValue::Obj(pairs));
            }
            loop {
                skip_ws(chars, pos);
                let key = match parse_value(chars, pos, depth + 1)? {
                    JsonValue::Str(s) => s,
                    _ => return Err(format!("Expecting property name at column {}", *pos + 1)),
                };
                skip_ws(chars, pos);
                if chars.get(*pos) != Some(&':') {
                    return Err(format!("Expecting ':' delimiter at column {}", *pos + 1));
                }
                *pos += 1;
                let value = parse_value(chars, pos, depth + 1)?;
                pairs.push((key, value));
                skip_ws(chars, pos);
                match chars.get(*pos) {
                    Some(',') => *pos += 1,
                    Some('}') => {
                        *pos += 1;
                        return Ok(JsonValue::Obj(pairs));
                    }
                    _ => return Err(format!("Expecting ',' delimiter at column {}", *pos + 1)),
                }
            }
        }
        Some('[') => {
            *pos += 1;
            let mut items = Vec::new();
            skip_ws(chars, pos);
            if chars.get(*pos) == Some(&']') {
                *pos += 1;
                return Ok(JsonValue::Arr(items));
            }
            loop {
                items.push(parse_value(chars, pos, depth + 1)?);
                skip_ws(chars, pos);
                match chars.get(*pos) {
                    Some(',') => *pos += 1,
                    Some(']') => {
                        *pos += 1;
                        return Ok(JsonValue::Arr(items));
                    }
                    _ => return Err(format!("Expecting ',' delimiter at column {}", *pos + 1)),
                }
            }
        }
        Some('"') => Ok(JsonValue::Str(parse_json_string(chars, pos)?)),
        Some('t') => parse_literal(chars, pos, "true", JsonValue::Bool(true)),
        Some('f') => parse_literal(chars, pos, "false", JsonValue::Bool(false)),
        Some('n') => parse_literal(chars, pos, "null", JsonValue::Null),
        Some(c) if *c == '-' || c.is_ascii_digit() => parse_number(chars, pos),
        _ => Err(format!("Expecting value at column {}", *pos + 1)),
    }
}

fn parse_literal(
    chars: &[char],
    pos: &mut usize,
    lit: &str,
    value: JsonValue,
) -> Result<JsonValue, String> {
    let l: Vec<char> = lit.chars().collect();
    if chars.len() >= *pos + l.len() && chars[*pos..*pos + l.len()] == l[..] {
        *pos += l.len();
        Ok(value)
    } else {
        Err(format!("Expecting value at column {}", *pos + 1))
    }
}

fn parse_number(chars: &[char], pos: &mut usize) -> Result<JsonValue, String> {
    let start = *pos;
    if chars.get(*pos) == Some(&'-') {
        *pos += 1;
    }
    let int_start = *pos;
    while chars.get(*pos).is_some_and(|c| c.is_ascii_digit()) {
        *pos += 1;
    }
    if *pos == int_start {
        return Err(format!("Expecting value at column {}", start + 1));
    }
    if *pos - int_start > 1 && chars[int_start] == '0' {
        // JSON forbids leading zeros; accepting "040" as 40
        // silently built a different spec than supplied.
        return Err(format!("Expecting value at column {}", start + 1));
    }
    let mut is_float = false;
    if chars.get(*pos) == Some(&'.') {
        is_float = true;
        *pos += 1;
        let fs = *pos;
        while chars.get(*pos).is_some_and(|c| c.is_ascii_digit()) {
            *pos += 1;
        }
        if *pos == fs {
            return Err(format!("Expecting value at column {}", start + 1));
        }
    }
    if matches!(chars.get(*pos), Some('e') | Some('E')) {
        is_float = true;
        *pos += 1;
        if matches!(chars.get(*pos), Some('+') | Some('-')) {
            *pos += 1;
        }
        let es = *pos;
        while chars.get(*pos).is_some_and(|c| c.is_ascii_digit()) {
            *pos += 1;
        }
        if *pos == es {
            return Err(format!("Expecting value at column {}", start + 1));
        }
    }
    let text: String = chars[start..*pos].iter().collect();
    if is_float {
        text.parse::<f64>()
            .map(JsonValue::Float)
            .map_err(|_| format!("bad number {text:?}"))
    } else {
        Ok(JsonValue::Int(text))
    }
}

fn parse_json_string(chars: &[char], pos: &mut usize) -> Result<String, String> {
    *pos += 1; // opening quote
    let mut out = String::new();
    loop {
        match chars.get(*pos) {
            None => return Err("Unterminated string".into()),
            Some('"') => {
                *pos += 1;
                return Ok(out);
            }
            Some('\\') => {
                *pos += 1;
                match chars.get(*pos) {
                    Some('"') => out.push('"'),
                    Some('\\') => out.push('\\'),
                    Some('/') => out.push('/'),
                    Some('b') => out.push('\u{8}'),
                    Some('f') => out.push('\u{c}'),
                    Some('n') => out.push('\n'),
                    Some('r') => out.push('\r'),
                    Some('t') => out.push('\t'),
                    Some('u') => {
                        let hex: String = chars
                            .get(*pos + 1..*pos + 5)
                            .unwrap_or(&[])
                            .iter()
                            .collect();
                        let code = u32::from_str_radix(&hex, 16)
                            .map_err(|_| "Invalid \\u escape".to_string())?;
                        *pos += 4;
                        if (0xD800..0xDC00).contains(&code) {
                            // A lone surrogate has no char; it
                            // used to become U+FFFD silently, so
                            // the prompt differed from the spec.
                            let paired = if chars.get(*pos + 1) == Some(&'\\')
                                && chars.get(*pos + 2) == Some(&'u')
                            {
                                let hex2: String = chars
                                    .get(*pos + 3..*pos + 7)
                                    .unwrap_or(&[])
                                    .iter()
                                    .collect();
                                u32::from_str_radix(&hex2, 16)
                                    .ok()
                                    .filter(|low| (0xDC00..0xE000).contains(low))
                            } else {
                                None
                            };
                            match paired {
                                Some(low) => {
                                    *pos += 6;
                                    let c = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                                    out.push(char::from_u32(c).unwrap_or('\u{FFFD}'));
                                }
                                None => return Err("Invalid lone surrogate in string".into()),
                            }
                        } else if (0xDC00..0xE000).contains(&code) {
                            return Err("Invalid lone surrogate in string".into());
                        } else {
                            out.push(char::from_u32(code).unwrap_or('\u{FFFD}'));
                        }
                    }
                    _ => return Err("Invalid \\escape".into()),
                }
                *pos += 1;
            }
            Some(c) if (*c as u32) < 0x20 => {
                return Err("Invalid control character in string".into())
            }
            Some(c) => {
                out.push(*c);
                *pos += 1;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Python string helpers
// ---------------------------------------------------------------------------

/// Python `str.isspace` character set.
pub(crate) fn py_isspace(ch: char) -> bool {
    ch.is_whitespace() || matches!(ch, '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{1f}')
}
pub(crate) fn py_strip(s: &str) -> &str {
    s.trim_matches(py_isspace)
}
pub(crate) fn py_upper(s: &str) -> String {
    s.chars().flat_map(|c| c.to_uppercase()).collect()
}
pub(crate) fn py_casefold(s: &str) -> String {
    // Approximation: full case folding (ß -> ss) plus lowercase.
    let mut out = String::new();
    for ch in s.chars() {
        if ch == 'ß' || ch == 'ẞ' {
            out.push_str("ss");
        } else {
            out.extend(ch.to_lowercase());
        }
    }
    out
}

/// Sorted distinct characters of `text` with no glyph.
pub fn unsupported_chars(text: &str) -> Vec<String> {
    let mut set: BTreeSet<char> = BTreeSet::new();
    for ch in text.chars() {
        if !is_supported(ch) {
            set.insert(ch);
        }
    }
    set.into_iter().map(|c| c.to_string()).collect()
}

fn check_mixed_tokens(text: &str, errors: &mut Vec<String>, what: &str) {
    for token in text.split(py_isspace).filter(|t| !t.is_empty()) {
        let arabic = token.chars().any(is_arabic_char);
        let latin_digit = token.chars().any(|c| c.is_ascii() && c.is_alphanumeric());
        if arabic && latin_digit {
            errors.push(format!(
                "{what} token {} mixes Arabic with Latin/digits; separate with spaces, a newline, or parts (direction would be ambiguous)",
                py_repr_str(token)
            ));
        }
    }
}

fn normalize_number(raw: &JsonValue, errors: &mut Vec<String>, what: &str) -> String {
    match raw {
        JsonValue::Bool(_) => {
            errors.push(format!("{what} must be a number string or int, got bool"));
            String::new()
        }
        JsonValue::Int(s) => {
            if s.trim_start_matches('-').len() > MAX_ANSWER_CHARS {
                errors.push(format!("{what} exceeds {MAX_ANSWER_CHARS} characters"));
                return String::new();
            }
            JsonValue::Int(s.clone()).py_repr()
        }
        JsonValue::Str(raw_s) => {
            if raw_s.chars().count() > MAX_ANSWER_CHARS {
                errors.push(format!("{what} exceeds {MAX_ANSWER_CHARS} characters"));
                return String::new();
            }
            let text = py_strip(raw_s);
            if !is_plain_number(text) {
                errors.push(format!(
                    "{what} {} is not a plain number (expected e.g. '105', '-3', '1.5')",
                    py_repr_str(raw_s)
                ));
                return String::new();
            }
            let (sign, rest) = if let Some(r) = text.strip_prefix('+') {
                ("+", r)
            } else if let Some(r) = text.strip_prefix('-') {
                ("-", r)
            } else {
                ("", text)
            };
            let (whole, frac) = match rest.split_once('.') {
                Some((w, f)) => (w, f.trim_end_matches('0')),
                None => (rest, ""),
            };
            let whole = {
                let w = whole.trim_start_matches('0');
                if w.is_empty() {
                    "0"
                } else {
                    w
                }
            };
            let out = if frac.is_empty() {
                whole.to_string()
            } else {
                format!("{whole}.{frac}")
            };
            if out == "0" {
                out
            } else if sign == "-" {
                format!("-{out}")
            } else {
                out
            }
        }
        other => {
            errors.push(format!(
                "{what} must be a string or int for answer_type number, got {}",
                other.type_name()
            ));
            String::new()
        }
    }
}

fn is_plain_number(text: &str) -> bool {
    // re.fullmatch(r"[+-]?\d+(\.\d+)?") -- \d is Unicode decimal;
    // ASCII here plus other Unicode digits via is_numeric check on
    // the digit positions is approximated with char::is_numeric.
    let mut chars = text.chars().peekable();
    if matches!(chars.peek(), Some('+') | Some('-')) {
        chars.next();
    }
    let mut int_digits = 0;
    while chars.peek().is_some_and(|c| c.is_ascii_digit()) {
        chars.next();
        int_digits += 1;
    }
    if int_digits == 0 {
        return false;
    }
    if chars.peek() == Some(&'.') {
        chars.next();
        let mut frac = 0;
        while chars.peek().is_some_and(|c| c.is_ascii_digit()) {
            chars.next();
            frac += 1;
        }
        if frac == 0 {
            return false;
        }
    }
    chars.next().is_none()
}

/// Normalize one answer value; raises (Err) CustomSpecError.
pub fn normalize_answer(
    raw: &JsonValue,
    answer_type: &str,
    what: &str,
) -> Result<String, CustomSpecError> {
    let mut errors = Vec::new();
    let out = normalize_answer_inner(raw, answer_type, what, &mut errors);
    if errors.is_empty() {
        Ok(out)
    } else {
        Err(CustomSpecError::new(errors))
    }
}

fn normalize_answer_inner(
    raw: &JsonValue,
    answer_type: &str,
    what: &str,
    errors: &mut Vec<String>,
) -> String {
    if answer_type == "number" {
        return normalize_number(raw, errors, what);
    }
    let raw_s = match raw {
        JsonValue::Str(s) => s.clone(),
        other => {
            errors.push(format!(
                "{what} must be a string, got {}",
                other.type_name()
            ));
            return String::new();
        }
    };
    if raw_s.chars().count() > MAX_ANSWER_CHARS {
        errors.push(format!("{what} exceeds {MAX_ANSWER_CHARS} characters"));
        return String::new();
    }

    let text: String = match answer_type {
        "letter" => {
            let t = py_upper(py_strip(&raw_s));
            if t.chars().count() != 1 {
                errors.push(format!(
                    "{what} {} is not a single letter",
                    py_repr_str(&raw_s)
                ));
                return String::new();
            }
            if !t.chars().all(|c| c.is_alphabetic()) {
                errors.push(format!("{what} {} is not a letter", py_repr_str(&raw_s)));
                return String::new();
            }
            t
        }
        "word" => {
            let t = py_upper(py_strip(&raw_s));
            if t.is_empty() || t.chars().any(py_isspace) {
                errors.push(format!(
                    "{what} {} is not a single word (use free_text for spaces/newlines)",
                    py_repr_str(&raw_s)
                ));
                return String::new();
            }
            if !t.chars().any(|c| c.is_alphanumeric() || is_arabic_char(c)) {
                errors.push(format!(
                    "{what} {} contains no letter or digit",
                    py_repr_str(&raw_s)
                ));
                return String::new();
            }
            t
        }
        "free_text" => {
            let mut lines: Vec<String> = Vec::new();
            for line in py_strip(&raw_s).split('\n') {
                let stripped = py_strip(line);
                // re.sub(r"[ \t]+", " ", stripped).upper()
                let mut collapsed = String::new();
                let mut in_run = false;
                for ch in stripped.chars() {
                    if ch == ' ' || ch == '\t' {
                        if !in_run {
                            collapsed.push(' ');
                        }
                        in_run = true;
                    } else {
                        collapsed.push(ch);
                        in_run = false;
                    }
                }
                let collapsed = py_upper(&collapsed);
                if collapsed.is_empty() {
                    errors.push(format!("{what} contains an empty line"));
                    return String::new();
                }
                lines.push(collapsed);
            }
            let t = lines.join("\n");
            if !t.chars().any(|c| c.is_alphanumeric() || is_arabic_char(c)) {
                errors.push(format!(
                    "{what} {} contains no letter or digit",
                    py_repr_str(&raw_s)
                ));
                return String::new();
            }
            t
        }
        other => {
            errors.push(format!("unknown answer_type {}", py_repr_str(other)));
            return String::new();
        }
    };
    let bad = unsupported_chars(&text.replace('\n', ""));
    if !bad.is_empty() {
        let bad_repr: Vec<String> = bad.iter().map(|c| py_repr_str(c)).collect();
        errors.push(format!(
            "{what} {} has characters with no glyph: {} (supported: digits, Latin A-Z, Arabic {}, space, - + . , : ; ? ! ' \" ( ) / % = < >)",
            py_repr_str(&raw_s),
            bad_repr.join(", "),
            arabic_glyphs().join("")
        ));
        return String::new();
    }
    check_mixed_tokens(&text, errors, what);
    if errors.is_empty() {
        text
    } else {
        String::new()
    }
}

/// Documented leak rule for one answer text in the question.
pub fn answer_leaks(answer: &str, answer_type: &str, question: &str) -> bool {
    match answer_type {
        "word" | "free_text" => {
            let q = py_casefold(question);
            answer
                .split('\n')
                .filter(|line| !line.is_empty())
                .any(|line| q.contains(&py_casefold(line)))
        }
        "number" => {
            // (?<!\d)answer(?!\d)
            let q: Vec<char> = question.chars().collect();
            let a: Vec<char> = answer.chars().collect();
            if a.is_empty() || a.len() > q.len() {
                return false;
            }
            (0..=q.len() - a.len()).any(|i| {
                q[i..i + a.len()] == a[..]
                    && (i == 0 || !q[i - 1].is_numeric())
                    && (i + a.len() == q.len() || !q[i + a.len()].is_numeric())
            })
        }
        _ => {
            // letter: standalone token, case-insensitive,
            // neighbours not in [A-Za-z\u0600-\u06FF].
            let q: Vec<char> = question.chars().collect();
            let a: Vec<char> = py_casefold(answer).chars().collect();
            if a.is_empty() || a.len() > q.len() {
                return false;
            }
            let in_class =
                |c: char| c.is_ascii_alphabetic() || ('\u{600}'..='\u{6ff}').contains(&c);
            (0..=q.len() - a.len()).any(|i| {
                let slice: String = q[i..i + a.len()].iter().collect();
                py_casefold(&slice) == a.iter().collect::<String>()
                    && (i == 0 || !in_class(q[i - 1]))
                    && (i + a.len() == q.len() || !in_class(q[i + a.len()]))
            })
        }
    }
}

// ---------------------------------------------------------------------------
// Composition
// ---------------------------------------------------------------------------

fn glyph_w(ch: char) -> i64 {
    custom_glyph_rows(&ch.to_string()).unwrap()[0]
        .chars()
        .count() as i64
}
fn word_width_px(word: &str) -> i64 {
    let chars: Vec<char> = word.chars().collect();
    chars.iter().map(|c| glyph_w(*c)).sum::<i64>() + CHAR_SPACING_PX * (chars.len() as i64 - 1)
}

fn wrap_line(line: &str, max_width_px: Option<i64>) -> Vec<String> {
    let Some(max_w) = max_width_px else {
        return vec![line.to_string()];
    };
    let mut lines: Vec<String> = Vec::new();
    let mut current = String::new();
    for word in line.split(' ') {
        let trial = if current.is_empty() {
            word.to_string()
        } else {
            format!("{current} {word}")
        };
        let trial_words: Vec<&str> = trial.split(' ').collect();
        let trial_w: i64 = trial_words.iter().map(|w| word_width_px(w)).sum::<i64>()
            + WORD_GAP_PX * (trial_words.len() as i64 - 1);
        if !current.is_empty() && trial_w > max_w {
            lines.push(current);
            current = word.to_string();
        } else {
            current = trial;
        }
    }
    if !current.is_empty() {
        lines.push(current);
    }
    lines
}

/// Compose normalized text into ink cells: `(cells, width, height)`
/// in grid cells; cells map (x, y) to ink class ('#' body, 'o'
/// Arabic dot). Explicit newlines are lines; lines wrap at word
/// boundaries when `max_width_px` is given. Arabic tokens are
/// internally right-to-left; tokens run left-to-right in logical
/// order; an Arabic-first line is right-aligned. Glyphs are
/// bottom-aligned within their line.
/// Composed glyph cells with their (width, height) in pixels.
pub type ComposedText = (BTreeMap<(i64, i64), char>, i64, i64);

/// Composed multi-part cells: cells, width, height, part bboxes.
pub type ComposedParts = (BTreeMap<(i64, i64), char>, i64, i64, Vec<BBox>);

/// Compose custom text.
pub fn compose_custom_text(
    text: &str,
    scale: i64,
    max_width_px: Option<i64>,
) -> Result<ComposedText, String> {
    if !(1..=MAX_SCALE).contains(&scale) {
        return Err(format!("scale must be 1..={MAX_SCALE}"));
    }
    if max_width_px.is_some_and(|w| w < 1) {
        return Err("max_width_px must be >= 1".into());
    }
    if text.chars().count() > 100_000 {
        return Err("text exceeds 100000 characters".into());
    }
    // Unsupported characters and inkless lines used to panic
    // on glyph-table unwraps below; they are clean errors.
    // (Validated answers/candidates never reach these.)
    for line in text.split('\n') {
        if !line.chars().any(|c| c != ' ') {
            return Err("text contains an inkless line".into());
        }
        for ch in line.chars() {
            if ch != ' ' && !is_supported(ch) {
                return Err(format!(
                    "no canonical glyph for {}",
                    py_repr_str(&ch.to_string())
                ));
            }
        }
    }
    // Bound the expanded ink before allocating it: a huge
    // scale used to loop scale^2 times per ink cell.
    let ink_px: i64 = text
        .chars()
        .filter(|c| *c != ' ' && *c != '\n')
        .map(|c| {
            custom_glyph_rows(&c.to_string())
                .map(|rows| {
                    rows.iter()
                        .map(|r| r.chars().filter(|ink| *ink != '.').count() as i64)
                        .sum::<i64>()
                })
                .unwrap_or(0)
        })
        .sum();
    if ink_px
        .checked_mul(scale)
        .and_then(|n| n.checked_mul(scale))
        .is_none_or(|cells| cells > MAX_GRID_CELLS)
    {
        return Err(format!("composed text exceeds {MAX_GRID_CELLS} ink cells"));
    }
    let mut wrapped: Vec<String> = Vec::new();
    for line in text.split('\n') {
        wrapped.extend(wrap_line(line, max_width_px));
    }
    if wrapped.is_empty() || wrapped.iter().any(|l| l.is_empty()) {
        // Python: max() over an empty line's glyphs raises.
        return Err("max() arg is an empty sequence".into());
    }
    let line_words: Vec<Vec<String>> = wrapped
        .iter()
        .map(|l| l.split(' ').map(|w| w.to_string()).collect())
        .collect();
    let line_widths: Vec<i64> = line_words
        .iter()
        .map(|words| {
            words.iter().map(|w| word_width_px(w)).sum::<i64>()
                + WORD_GAP_PX * (words.len() as i64 - 1)
        })
        .collect();
    let line_heights: Vec<i64> = line_words
        .iter()
        .map(|words| {
            words
                .iter()
                .flat_map(|w| w.chars())
                .map(|c| custom_glyph_rows(&c.to_string()).unwrap().len() as i64)
                .max()
                .unwrap()
        })
        .collect();
    let width_px = *line_widths.iter().max().unwrap();
    let height_px: i64 =
        line_heights.iter().sum::<i64>() + LINE_GAP_PX * (wrapped.len() as i64 - 1);
    let mut cells: BTreeMap<(i64, i64), char> = BTreeMap::new();
    let mut y_px: i64 = 0;
    for (li, words) in line_words.iter().enumerate() {
        let (lw, lh) = (line_widths[li], line_heights[li]);
        let arabic_first = has_arabic(&words[0]);
        let mut x_px: i64 = if arabic_first { width_px - lw } else { 0 };
        for (wi, word) in words.iter().enumerate() {
            let mut chars: Vec<char> = word.chars().collect();
            if has_arabic(word) {
                chars.reverse();
            }
            for ch in chars {
                let rows = custom_glyph_rows(&ch.to_string()).unwrap();
                let y_off = y_px + (lh - rows.len() as i64);
                for (gy, row) in rows.iter().enumerate() {
                    for (gx, ink) in row.chars().enumerate() {
                        if ink == '.' {
                            continue;
                        }
                        for dy in 0..scale {
                            for dx in 0..scale {
                                cells.insert(
                                    (
                                        (x_px + gx as i64) * scale + dx,
                                        (y_off + gy as i64) * scale + dy,
                                    ),
                                    ink,
                                );
                            }
                        }
                    }
                }
                x_px += glyph_w(ch) + CHAR_SPACING_PX;
            }
            x_px -= CHAR_SPACING_PX;
            if wi < words.len() - 1 {
                x_px += WORD_GAP_PX;
            }
        }
        y_px += lh + LINE_GAP_PX;
    }
    Ok((cells, width_px * scale, height_px * scale))
}

/// One normalized part of a multi-part answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustomPart {
    /// Answer.
    pub answer: String,
    /// Answer type tag.
    pub answer_type: String,
    /// Spatial relation tag.
    pub relation: String,
    /// Role tag.
    pub role: String,
}

type BBox = (i64, i64, i64, i64);

fn compose_parts(
    parts: &[CustomPart],
    scale: i64,
    max_width_px: Option<i64>,
    connect: bool,
) -> Result<ComposedParts, String> {
    if parts.is_empty() {
        return Err("a multi-part answer needs at least one part".into());
    }
    let mut blocks = Vec::new();
    for part in parts {
        blocks.push(compose_custom_text(&part.answer, scale, max_width_px)?);
    }
    let gap = PART_GAP_PX * scale;
    let mut origins: Vec<(i64, i64)> = vec![(0, 0)];
    for i in 1..parts.len() {
        let (px, py) = *origins.last().unwrap();
        let (pw, ph) = (blocks[i - 1].1, blocks[i - 1].2);
        let (w, h) = (blocks[i].1, blocks[i].2);
        let rel = parts[i].relation.as_str();
        let first_token = parts[i]
            .answer
            .split('\n')
            .next()
            .unwrap_or("")
            .split(' ')
            .next()
            .unwrap_or("");
        let arabic = has_arabic(first_token);
        match rel {
            "below" => origins.push((if arabic { px + pw - w } else { px }, py + ph + gap)),
            "above" => origins.push((if arabic { px + pw - w } else { px }, py - gap - h)),
            "right" => origins.push((px + pw + gap, py)),
            "left" => origins.push((px - gap - w, py)),
            other => return Err(format!("unknown relation {}", py_repr_str(other))),
        }
    }
    let min_x = origins.iter().map(|o| o.0).min().unwrap();
    let min_y = origins.iter().map(|o| o.1).min().unwrap();
    let origins: Vec<(i64, i64)> = origins
        .iter()
        .map(|(x, y)| (x - min_x, y - min_y))
        .collect();
    let width = origins
        .iter()
        .zip(&blocks)
        .map(|(o, b)| o.0 + b.1)
        .max()
        .unwrap();
    let height = origins
        .iter()
        .zip(&blocks)
        .map(|(o, b)| o.1 + b.2)
        .max()
        .unwrap();
    let mut cells: BTreeMap<(i64, i64), char> = BTreeMap::new();
    let mut bboxes: Vec<BBox> = Vec::new();
    for ((ox, oy), (bcells, w, h)) in origins.iter().zip(&blocks) {
        for ((x, y), ink) in bcells {
            // Parts can chain back over earlier parts (right
            // then left). Same-class overlap unions harmlessly,
            // but a body cell over a dot cell (or vice versa)
            // cannot satisfy both parts' prompt statements;
            // silently keeping the later ink made the ideal
            // contradict the prompt. Reject the conflict.
            match cells.get(&(ox + x, oy + y)) {
                Some(existing) if existing != ink => {
                    return Err(
                        "parts overlap with conflicting body/dot ink; choose other relations"
                            .into(),
                    );
                }
                _ => {
                    cells.insert((ox + x, oy + y), *ink);
                }
            }
        }
        bboxes.push((*ox, *oy, ox + w - 1, oy + h - 1));
    }
    if connect {
        for i in 1..parts.len() {
            let (x0, y0, x1, y1) = bboxes[i - 1];
            let (a0, b0, a1, b1) = bboxes[i];
            let rel = parts[i].relation.as_str();
            if rel == "below" || rel == "above" {
                let cx = if x0.max(a0) <= x1.min(a1) {
                    (x0.max(a0) + x1.min(a1)) / 2
                } else {
                    (x0 + x1) / 2
                };
                let (lo, hi) = if rel == "below" {
                    (y1 + 1, b0 - 1)
                } else {
                    (b1 + 1, y0 - 1)
                };
                for y in lo..=hi {
                    if cells.get(&(cx, y)) == Some(&'o') {
                        return Err(
                            "connector would overwrite dot ink; choose other relations".into()
                        );
                    }
                    cells.entry((cx, y)).or_insert('#');
                }
            } else {
                let cy = if y0.max(b0) <= y1.min(b1) {
                    (y0.max(b0) + y1.min(b1)) / 2
                } else {
                    (y0 + y1) / 2
                };
                let (lo, hi) = if rel == "right" {
                    (x1 + 1, a0 - 1)
                } else {
                    (a1 + 1, x0 - 1)
                };
                for x in lo..=hi {
                    if cells.get(&(x, cy)) == Some(&'o') {
                        return Err(
                            "connector would overwrite dot ink; choose other relations".into()
                        );
                    }
                    cells.entry((x, cy)).or_insert('#');
                }
            }
        }
    }
    Ok((cells, width, height, bboxes))
}

fn text_size_px(text: &str, max_width_px: Option<i64>) -> (i64, i64) {
    let mut wrapped: Vec<String> = Vec::new();
    for line in text.split('\n') {
        wrapped.extend(wrap_line(line, max_width_px));
    }
    let mut widths = Vec::new();
    let mut heights = Vec::new();
    for line in &wrapped {
        let words: Vec<&str> = line.split(' ').collect();
        widths.push(
            words.iter().map(|w| word_width_px(w)).sum::<i64>()
                + WORD_GAP_PX * (words.len() as i64 - 1),
        );
        heights.push(
            words
                .iter()
                .flat_map(|w| w.chars())
                .map(|c| custom_glyph_rows(&c.to_string()).unwrap().len() as i64)
                .max()
                .unwrap(),
        );
    }
    (
        *widths.iter().max().unwrap(),
        heights.iter().sum::<i64>() + LINE_GAP_PX * (wrapped.len() as i64 - 1),
    )
}

fn answer_size_px(
    answer_repr: &str,
    parts: Option<&[CustomPart]>,
    max_width_px: Option<i64>,
) -> (i64, i64) {
    let Some(parts) = parts else {
        return text_size_px(answer_repr, max_width_px);
    };
    let sizes: Vec<(i64, i64)> = parts
        .iter()
        .map(|p| text_size_px(&p.answer, max_width_px))
        .collect();
    let mut origins: Vec<(i64, i64)> = vec![(0, 0)];
    for i in 1..parts.len() {
        let (px, py) = *origins.last().unwrap();
        let (pw, ph) = sizes[i - 1];
        let (w, h) = sizes[i];
        let rel = parts[i].relation.as_str();
        let first_token = parts[i]
            .answer
            .split('\n')
            .next()
            .unwrap_or("")
            .split(' ')
            .next()
            .unwrap_or("");
        let arabic = has_arabic(first_token);
        match rel {
            "below" => origins.push((if arabic { px + pw - w } else { px }, py + ph + PART_GAP_PX)),
            "above" => origins.push((if arabic { px + pw - w } else { px }, py - PART_GAP_PX - h)),
            "right" => origins.push((px + pw + PART_GAP_PX, py)),
            _ => origins.push((px - PART_GAP_PX - w, py)), // left
        }
    }
    let min_x = origins.iter().map(|o| o.0).min().unwrap();
    let min_y = origins.iter().map(|o| o.1).min().unwrap();
    (
        origins
            .iter()
            .zip(&sizes)
            .map(|(o, sz)| o.0 - min_x + sz.0)
            .max()
            .unwrap(),
        origins
            .iter()
            .zip(&sizes)
            .map(|(o, sz)| o.1 - min_y + sz.1)
            .max()
            .unwrap(),
    )
}

fn compose_answer(
    answer_repr: &str,
    parts: Option<&[CustomPart]>,
    scale: i64,
    max_width_px: Option<i64>,
    connect: bool,
) -> Result<ComposedParts, String> {
    if let Some(parts) = parts {
        return compose_parts(parts, scale, max_width_px, connect);
    }
    let (cells, w, h) = compose_custom_text(answer_repr, scale, max_width_px)?;
    Ok((cells, w, h, vec![(0, 0, w - 1, h - 1)]))
}

// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
fn render(
    answer_repr: &str,
    parts: Option<&[CustomPart]>,
    width: i64,
    height: i64,
    scale: i64,
    internal_symbol: &str,
    internal_dot: Option<&str>,
    color: &str,
    connect: bool,
    max_width_px: Option<i64>,
    offset: Option<(i64, i64)>,
) -> Result<(Drawing, BBox, Vec<BBox>), String> {
    let (cells, cw, ch, part_boxes) =
        compose_answer(answer_repr, parts, scale, max_width_px, connect)?;
    if cw > width || ch > height {
        return Err(format!(
            "answer {} at scale {scale} needs {cw}x{ch}, grid is {width}x{height}",
            py_repr_str(answer_repr)
        ));
    }
    let (ox, oy) = offset.unwrap_or(((width - cw) / 2, (height - ch) / 2));
    if ox < 0 || oy < 0 || ox + cw > width || oy + ch > height {
        return Err("composition offset outside grid".into());
    }
    let blocks: Vec<Block> = cells
        .iter()
        .map(|((x, y), ink)| {
            let sym = if *ink == '#' {
                internal_symbol
            } else {
                internal_dot.unwrap_or(internal_symbol)
            };
            Block::new((ox + x) as usize, (oy + y) as usize, color, sym)
        })
        .collect();
    let drawing = Drawing::from_cells(width as usize, height as usize, blocks);
    let bbox = (ox, oy, ox + cw - 1, oy + ch - 1);
    let abs_boxes: Vec<BBox> = part_boxes
        .iter()
        .map(|(a, b, c, d)| (ox + a, oy + b, ox + c, oy + d))
        .collect();
    Ok((drawing, bbox, abs_boxes))
}

fn has_dot_ink(text: &str) -> bool {
    text.chars().any(|ch| {
        custom_glyph_rows(&ch.to_string())
            .map(|rows| rows.iter().any(|r| r.contains('o')))
            .unwrap_or(false)
    })
}

// ---------------------------------------------------------------------------
// Schema validation
// ---------------------------------------------------------------------------

fn validate_parts(
    raw_parts: &JsonValue,
    default_type: &str,
    errors: &mut Vec<String>,
    what: &str,
    template: Option<&[CustomPart]>,
) -> Option<Vec<CustomPart>> {
    let raw_list = match raw_parts {
        JsonValue::Arr(a) => a.clone(),
        _ => {
            errors.push(format!("{what} must be a list of part objects"));
            return None;
        }
    };
    if template.is_none() && raw_list.len() < 2 {
        errors.push(format!(
            "{what} needs at least 2 parts (use answer for a single-part answer)"
        ));
        return None;
    }
    if raw_list.len() > MAX_PARTS {
        errors.push(format!("{what} has more than {MAX_PARTS} parts"));
        return None;
    }
    if let Some(t) = template {
        if raw_list.len() != t.len() {
            errors.push(format!(
                "{what} has {} parts, answer has {}; candidates must match the answer's part structure",
                raw_list.len(),
                t.len()
            ));
            return None;
        }
    }
    let mut parts: Vec<CustomPart> = Vec::new();
    for (i, raw0) in raw_list.iter().enumerate() {
        let pwhat = format!("{what}[{i}]");
        // Candidate parts may be bare strings/ints (structure inherited).
        let raw_owned;
        let raw = if matches!(raw0, JsonValue::Str(_) | JsonValue::Int(_)) {
            raw_owned = JsonValue::Obj(vec![("answer".into(), raw0.clone())]);
            &raw_owned
        } else {
            raw0
        };
        let pairs = match raw {
            JsonValue::Obj(p) => p,
            _ => {
                errors.push(format!("{pwhat} must be an object"));
                continue;
            }
        };
        let mut keys: Vec<String> = Vec::new();
        for (k, _) in pairs {
            if !keys.contains(k) {
                keys.push(k.clone());
            }
        }
        let mut unknown: Vec<String> = keys
            .iter()
            .filter(|k| !PART_KEYS.contains(&k.as_str()))
            .cloned()
            .collect();
        unknown.sort();
        if !unknown.is_empty() {
            errors.push(format!(
                "{pwhat} has unknown keys: {}",
                py_repr_str_list(&unknown)
            ));
        }
        let has_answer = raw.get("answer").is_some();
        let has_text = raw.get("text").is_some();
        if has_answer && has_text {
            errors.push(format!(
                "{pwhat} gives both answer and text; give exactly one"
            ));
            continue;
        }
        if !has_answer && !has_text {
            errors.push(format!("{pwhat} is missing answer/text"));
            continue;
        }
        let ptype_owned;
        let ptype = match raw.get("answer_type") {
            None => default_type,
            Some(JsonValue::Str(s)) => {
                ptype_owned = s.clone();
                &ptype_owned
            }
            Some(other) => {
                errors.push(format!(
                    "{pwhat}.answer_type {} not in {}",
                    other.py_repr(),
                    py_repr_tuple(&ANSWER_TYPES)
                ));
                continue;
            }
        };
        if !ANSWER_TYPES.contains(&ptype) {
            errors.push(format!(
                "{pwhat}.answer_type {} not in {}",
                py_repr_str(ptype),
                py_repr_tuple(&ANSWER_TYPES)
            ));
            continue;
        }
        let ptype = ptype.to_string();
        let relation_raw = raw.get("relation").cloned();

        let relation: String = if i == 0 {
            let ok = matches!(&relation_raw, None | Some(JsonValue::Null))
                || matches!(&relation_raw, Some(JsonValue::Str(s)) if s == "start");
            if !ok {
                errors.push(format!(
                    "{pwhat}.relation must be omitted for the first part"
                ));
            }
            "start".into()
        } else {
            let rel = match &relation_raw {
                None | Some(JsonValue::Null) => {
                    if let Some(t) = template {
                        t[i].relation.clone()
                    } else {
                        "below".into()
                    }
                }
                Some(JsonValue::Str(s)) => s.clone(),
                Some(other) => {
                    errors.push(format!(
                        "{pwhat}.relation {} not in {} (spatial relation to previous part; use role for a semantic relation label)",
                        other.py_repr(),
                        py_repr_tuple(&RELATIONS)
                    ));
                    continue;
                }
            };
            if !RELATIONS.contains(&rel.as_str()) {
                errors.push(format!(
                    "{pwhat}.relation {} not in {} (spatial relation to previous part; use role for a semantic relation label)",
                    py_repr_str(&rel),
                    py_repr_tuple(&RELATIONS)
                ));
                continue;
            }
            if let Some(t) = template {
                if rel != t[i].relation {
                    errors.push(format!(
                        "{pwhat}.relation {} differs from answer part relation {}",
                        py_repr_str(&rel),
                        py_repr_str(&t[i].relation)
                    ));
                    continue;
                }
            }
            rel
        };
        let role = match raw.get("role") {
            None => String::new(),
            Some(JsonValue::Str(s)) => s.clone(),
            Some(_) => {
                errors.push(format!("{pwhat}.role must be a string"));
                continue;
            }
        };
        let value = if has_answer {
            raw.get("answer").unwrap()
        } else {
            raw.get("text").unwrap()
        };
        let text = normalize_answer_inner(value, &ptype, &pwhat, errors);
        if text.is_empty() {
            continue;
        }
        parts.push(CustomPart {
            answer: text,
            answer_type: ptype,
            relation,
            role,
        });
    }
    if !errors.is_empty() || parts.len() != raw_list.len() {
        return None;
    }
    Some(parts)
}

pub(crate) fn py_repr_tuple(items: &[&str]) -> String {
    let inner: Vec<String> = items.iter().map(|s| py_repr_str(s)).collect();
    if inner.len() == 1 {
        format!("({},)", inner[0])
    } else {
        format!("({})", inner.join(", "))
    }
}

fn parts_repr(parts: &[CustomPart]) -> String {
    parts
        .iter()
        .map(|p| p.answer.clone())
        .collect::<Vec<_>>()
        .join(" | ")
}

/// Normalized custom spec (Python `validate_custom_spec` return dict).
#[derive(Clone, Debug, PartialEq)]
pub struct CustomSpec {
    /// Question text.
    pub question: String,
    /// Answer.
    pub answer: String,
    /// Answer parts, for multi-part tasks.
    pub parts: Option<Vec<CustomPart>>,
    /// Answer type tag.
    pub answer_type: String,
    /// Grid width in cells.
    pub width: Option<i64>,
    /// Grid height in cells.
    pub height: Option<i64>,
    /// Drawing symbol.
    pub symbol: String,
    /// Dot symbol, when the glyph has dots.
    pub dot_symbol: Option<String>,
    /// Glyph scale factor.
    pub scale: Option<i64>,
    /// Candidate answers.
    pub candidates: Option<Vec<String>>,
    /// Candidate parts by answer text.
    pub candidate_parts: Option<Vec<Option<Vec<CustomPart>>>>,
    /// Whether the filled-cell count is stated publicly in the prompt.
    pub public_count: bool,
    /// Whether the answer may appear in the question.
    pub allow_answer_in_question: bool,
    /// Whether parts are connected.
    pub connect: bool,
}

/// Validate + normalize a custom spec. Err lists every problem:
/// missing/empty fields, unknown keys, bad types, unsupported
/// characters (listed), duplicate candidates, answer-in-question
/// leaks (unless explicitly allowed).
pub fn validate_custom_spec(spec: &JsonValue) -> Result<CustomSpec, CustomSpecError> {
    let mut errors: Vec<String> = Vec::new();
    let pairs = match spec {
        JsonValue::Obj(p) => p,
        other => {
            return Err(CustomSpecError::single(format!(
                "spec must be a JSON object, got {}",
                other.type_name()
            )))
        }
    };
    let mut keys: Vec<String> = Vec::new();
    for (k, _) in pairs {
        if !keys.contains(k) {
            keys.push(k.clone());
        }
    }
    let mut unknown: Vec<String> = keys
        .iter()
        .filter(|k| !TOP_KEYS.contains(&k.as_str()))
        .cloned()
        .collect();
    unknown.sort();
    if !unknown.is_empty() {
        let mut allowed: Vec<String> = TOP_KEYS.iter().map(|s| s.to_string()).collect();
        allowed.sort();
        errors.push(format!(
            "unknown keys: {} (allowed: {})",
            py_repr_str_list(&unknown),
            py_repr_str_list(&allowed)
        ));
    }

    let mut question = String::new();
    match spec.get("question") {
        Some(JsonValue::Str(s)) if !py_strip(s).is_empty() => {
            if s.chars().count() > MAX_QUESTION_CHARS {
                errors.push(format!("question exceeds {MAX_QUESTION_CHARS} characters"));
            }
            question = s.clone();
        }
        _ => errors.push("question is required and must be a non-empty string".into()),
    }

    let has_answer = spec.get("answer").is_some();
    let has_parts = spec.get("parts").is_some();
    if has_answer && has_parts {
        errors.push("give exactly one of answer / parts, not both".into());
    }
    if !has_answer && !has_parts {
        errors.push("missing answer (or parts for multi-part)".into());
    }

    let mut answer_type = match spec.get("answer_type") {
        None | Some(JsonValue::Null) => {
            if has_answer && !has_parts {
                errors.push(format!(
                    "answer_type is required with answer (one of {})",
                    py_repr_tuple(&ANSWER_TYPES)
                ));
            }
            "free_text".to_string()
        }
        Some(JsonValue::Str(s)) => s.clone(),
        Some(other) => {
            errors.push(format!(
                "answer_type {} not in {}",
                other.py_repr(),
                py_repr_tuple(&ANSWER_TYPES)
            ));
            "free_text".to_string()
        }
    };
    if !ANSWER_TYPES.contains(&answer_type.as_str()) {
        errors.push(format!(
            "answer_type {} not in {}",
            py_repr_str(&answer_type),
            py_repr_tuple(&ANSWER_TYPES)
        ));
        answer_type = "free_text".to_string();
    }

    let mut answer = String::new();
    let mut parts: Option<Vec<CustomPart>> = None;
    if has_parts && !has_answer {
        parts = validate_parts(
            spec.get("parts").unwrap(),
            &answer_type,
            &mut errors,
            "parts",
            None,
        );
        if let Some(p) = &parts {
            answer = parts_repr(p);
        }
    } else if has_answer && !has_parts {
        answer = normalize_answer_inner(
            spec.get("answer").unwrap(),
            &answer_type,
            "answer",
            &mut errors,
        );
    }

    let width_v = spec.get("width").cloned();
    let height_v = spec.get("height").cloned();
    let scale_v = spec.get("scale").cloned();
    for (name, value) in [
        ("width", &width_v),
        ("height", &height_v),
        ("scale", &scale_v),
    ] {
        if let Some(v) = value {
            if !matches!(v, JsonValue::Null) && !v.is_int() {
                errors.push(format!("{name} must be an integer, got {}", v.py_repr()));
            }
        }
    }
    let width = width_v.as_ref().and_then(|v| v.as_i64());
    let height = height_v.as_ref().and_then(|v| v.as_i64());
    let scale = scale_v.as_ref().and_then(|v| v.as_i64());
    // A huge int that does not fit i64 is out of range in Python too.
    let huge = |v: &Option<JsonValue>| {
        matches!(v, Some(JsonValue::Int(_))) && v.as_ref().unwrap().as_i64().is_none()
    };
    if (huge(&width_v) || width.is_some_and(|w| !(1..=MAX_GRID_DIM).contains(&w)))
        && width_v.as_ref().is_some_and(|v| v.is_int())
    {
        errors.push(format!("width must be 1..{MAX_GRID_DIM}"));
    }
    if (huge(&height_v) || height.is_some_and(|h| !(1..=MAX_GRID_DIM).contains(&h)))
        && height_v.as_ref().is_some_and(|v| v.is_int())
    {
        errors.push(format!("height must be 1..{MAX_GRID_DIM}"));
    }
    if let (Some(w), Some(h)) = (width, height) {
        if w * h > MAX_GRID_CELLS {
            errors.push(format!("grid {w}x{h} exceeds {MAX_GRID_CELLS} cells"));
        }
    }
    if (huge(&scale_v) || scale.is_some_and(|s| !(1..=MAX_SCALE).contains(&s)))
        && scale_v.as_ref().is_some_and(|v| v.is_int())
    {
        errors.push(format!("scale must be 1..{MAX_SCALE}"));
    }

    let symbol_v = spec
        .get("symbol")
        .cloned()
        .unwrap_or_else(|| JsonValue::Str("+".into()));
    let dot_v = spec
        .get("dot_symbol")
        .cloned()
        .unwrap_or_else(|| JsonValue::Str("-".into()));
    for (name, value) in [("symbol", &symbol_v), ("dot_symbol", &dot_v)] {
        if matches!(value, JsonValue::Null) && name == "dot_symbol" {
            continue;
        }
        let ok_str = match value {
            JsonValue::Str(s) => {
                s.chars().count() == 1
                    && s != "."
                    && !s.chars().any(py_isspace)
                    && !s.chars().any(|c| c.is_alphanumeric())
            }
            _ => false,
        };
        if !ok_str {
            errors.push(format!(
                "{name} must be a single non-alphanumeric character other than '.', got {}",
                value.py_repr()
            ));
        } else if internal_token(value.as_str().unwrap()).is_err() {
            errors.push(format!(
                "{name} {} cannot be an engine symbol token",
                value.py_repr()
            ));
        }
    }
    if let (JsonValue::Str(s), JsonValue::Str(d)) = (&symbol_v, &dot_v) {
        if s == d {
            errors.push("symbol and dot_symbol must differ".into());
        }
    }
    let symbol = symbol_v.as_str().unwrap_or("+").to_string();
    let dot_symbol: Option<String> = match &dot_v {
        JsonValue::Null => None,
        JsonValue::Str(s) => Some(s.clone()),
        _ => Some("-".into()), // invalid; errors already recorded
    };

    for name in ["public_count", "allow_answer_in_question", "connect"] {
        if let Some(v) = spec.get(name) {
            if !matches!(v, JsonValue::Bool(_)) {
                errors.push(format!("{name} must be a boolean"));
            }
        }
    }
    let public_count = spec.get("public_count").map(|v| v.truthy()).unwrap_or(true);
    let allow_leak = spec
        .get("allow_answer_in_question")
        .map(|v| v.truthy())
        .unwrap_or(false);
    let connect = spec.get("connect").map(|v| v.truthy()).unwrap_or(false);
    if connect && !has_parts {
        errors.push("connect only applies to multi-part answers".into());
    }

    let answer_texts: Vec<String> = match &parts {
        Some(p) => p.iter().map(|x| x.answer.clone()).collect(),
        None => vec![answer.clone()],
    };
    if !answer.is_empty()
        && answer_texts.iter().any(|t| has_dot_ink(t))
        && matches!(dot_v, JsonValue::Null)
    {
        errors.push(
            "answer contains Arabic dotted letters; dot_symbol must be set (distinct from symbol) or dotted/undotted letters encode identically"
                .into(),
        );
    }

    // Candidates.
    let mut candidates: Option<Vec<String>> = None;
    let mut candidate_parts: Vec<Option<Vec<CustomPart>>> = Vec::new();
    if let Some(raw_candidates) = spec.get("candidates") {
        if !matches!(raw_candidates, JsonValue::Null) {
            match raw_candidates {
                JsonValue::Arr(list) if !list.is_empty() => {
                    if list.len() > MAX_CANDIDATES {
                        errors.push(format!("candidates exceeds {MAX_CANDIDATES}"));
                    } else {
                        let mut cands: Vec<String> = Vec::new();
                        for (i, raw) in list.iter().enumerate() {
                            if let Some(p) = &parts {
                                let cparts = validate_parts(
                                    raw,
                                    &answer_type,
                                    &mut errors,
                                    &format!("candidates[{i}]"),
                                    Some(p),
                                );
                                if let Some(cp) = cparts {
                                    cands.push(parts_repr(&cp));
                                    candidate_parts.push(Some(cp));
                                }
                            } else {
                                let text = normalize_answer_inner(
                                    raw,
                                    &answer_type,
                                    &format!("candidates[{i}]"),
                                    &mut errors,
                                );
                                if !text.is_empty() {
                                    candidate_parts.push(None);
                                    cands.push(text);
                                }
                            }
                        }
                        if !answer.is_empty() {
                            let mut seen: BTreeSet<String> = BTreeSet::new();
                            for cand in &cands {
                                if *cand == answer {
                                    errors.push(format!(
                                        "candidate {} duplicates the answer after normalization (ambiguous)",
                                        py_repr_str(cand)
                                    ));
                                } else if seen.contains(cand) {
                                    errors.push(format!(
                                        "duplicate candidate {} after normalization (ambiguous encoding)",
                                        py_repr_str(cand)
                                    ));
                                }
                                seen.insert(cand.clone());
                            }
                        }
                        candidates = Some(cands);
                    }
                }
                _ => errors.push("candidates must be a non-empty list".into()),
            }
        }
    }

    // Leak rule.
    if !question.is_empty() && !answer.is_empty() && !allow_leak {
        if let Some(p) = &parts {
            for (i, part) in p.iter().enumerate() {
                if answer_leaks(&part.answer, &part.answer_type, &question) {
                    errors.push(format!(
                        "parts[{i}] answer {} leaks into the question text; rephrase the question or set allow_answer_in_question=true",
                        py_repr_str(&part.answer)
                    ));
                }
            }
        } else if answer_leaks(&answer, &answer_type, &question) {
            let rule = if answer_type == "word" || answer_type == "free_text" {
                "substring"
            } else {
                "standalone token"
            };
            errors.push(format!(
                "answer {} leaks into the question text ({rule} rule for {answer_type}); rephrase the question or set allow_answer_in_question=true",
                py_repr_str(&answer)
            ));
        }
    }

    if !errors.is_empty() {
        return Err(CustomSpecError::new(errors));
    }
    Ok(CustomSpec {
        question,
        answer,
        parts,
        answer_type,
        width,
        height,
        symbol,
        dot_symbol,
        scale,
        candidates: candidates.clone(),
        candidate_parts: if candidates.is_some() {
            Some(candidate_parts)
        } else {
            None
        },
        public_count,
        allow_answer_in_question: allow_leak,
        connect,
    })
}

fn auto_candidates(answer: &str, answer_type: &str, parts: Option<&[CustomPart]>) -> Vec<String> {
    if parts.is_some() {
        return vec![answer.to_string()];
    }
    if answer_type == "number" && {
        let t = answer.strip_prefix('-').unwrap_or(answer);
        !t.is_empty() && t.chars().all(|c| c.is_ascii_digit())
    } {
        if let Ok(value) = answer.parse::<i64>() {
            let mut set: BTreeSet<String> = BTreeSet::new();
            for d in -12..=12i64 {
                set.insert((value + d).to_string());
            }
            set.insert(answer.to_string());
            let mut v: Vec<String> = set.into_iter().collect();
            v.sort_by(|a, b| {
                let ka = (a.trim_start_matches('-').len(), a.clone());
                let kb = (b.trim_start_matches('-').len(), b.clone());
                ka.cmp(&kb)
            });
            return v;
        }
    }
    if answer_type == "letter" {
        if is_arabic_char(answer.chars().next().unwrap_or(' ')) {
            return arabic_glyphs().iter().map(|s| s.to_string()).collect();
        }
        return (b'A'..=b'Z').map(|c| (c as char).to_string()).collect();
    }
    vec![answer.to_string()]
}

// ---------------------------------------------------------------------------
// Private rules (semantic.py's set: minority-symbol pinning)
// ---------------------------------------------------------------------------

const PLAIN_ALIASES: [(&str, &str); 5] = [
    ("=", "eq"),
    (",", "comma"),
    (":", "colon"),
    (";", "semi"),
    ("|", "pipe"),
];

pub(crate) fn internal_token(plain: &str) -> Result<String, String> {
    if is_valid_token(plain) {
        return Ok(plain.to_string());
    }
    for (k, v) in PLAIN_ALIASES {
        if k == plain {
            return Ok(v.to_string());
        }
    }
    Err(format!(
        "symbol {} cannot be an engine token",
        py_repr_str(plain)
    ))
}

pub(crate) fn exclusion_cover_rules(ideal: &Drawing) -> Vec<Rule> {
    let filled: BTreeSet<(i64, i64)> = ideal
        .filled_cells()
        .iter()
        .map(|b| (b.x as i64, b.y as i64))
        .collect();
    let (width, height) = (ideal.width as i64, ideal.height as i64);
    let mut comp: Vec<Vec<(i64, i64)>> = Vec::new();
    for x in 0..width {
        let mut intervals: Vec<(i64, i64)> = Vec::new();
        for y in 0..height {
            if filled.contains(&(x, y)) {
                continue;
            }
            if let Some(last) = intervals.last_mut() {
                if y == last.1 + 1 {
                    last.1 = y;
                    continue;
                }
            }
            intervals.push((y, y));
        }
        comp.push(intervals);
    }
    let mut rules = Vec::new();
    let mut x = 0i64;
    while x < width {
        let mut x1 = x;
        while x1 + 1 < width && comp[(x1 + 1) as usize] == comp[x as usize] {
            x1 += 1;
        }
        for &(y0, y1) in &comp[x as usize] {
            rules.push(Rule::from_pairs(
                "exclusion",
                &[
                    ("x0", &x.to_string()),
                    ("y0", &y0.to_string()),
                    ("x1", &x1.to_string()),
                    ("y1", &y1.to_string()),
                ],
            ));
        }
        x = x1 + 1;
    }
    rules
}

/// Semantic private rules: exclusion cover + exact total + exact
/// count per symbol + minority-symbol position pinning.
pub(crate) fn semantic_private_rules(ideal: &Drawing, color: &str) -> Vec<Rule> {
    let mut rules = exclusion_cover_rules(ideal);
    rules.push(Rule::from_pairs(
        "equal_division",
        &[
            ("target", "color"),
            ("values", color),
            ("each", &ideal.n_filled().to_string()),
        ],
    ));
    for sym in ideal.symbols_used() {
        rules.push(Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", &sym),
                ("n", &ideal.count_by_symbol(&sym).to_string()),
                ("op", "=="),
            ],
        ));
    }
    let used = ideal.symbols_used();
    if used.len() > 1 {
        // Python min(used, key=count): first minimum wins.
        let mut minority = used[0].clone();
        for sym in &used[1..] {
            if ideal.count_by_symbol(sym) < ideal.count_by_symbol(&minority) {
                minority = sym.clone();
            }
        }
        for b in ideal.filled_cells() {
            if b.symbol == minority {
                rules.push(Rule::from_pairs(
                    "position",
                    &[
                        ("x", &b.x.to_string()),
                        ("y", &b.y.to_string()),
                        ("color", &b.color.clone()),
                        ("symbol", &b.symbol.clone()),
                    ],
                ));
            }
        }
    }
    rules
}

// ---------------------------------------------------------------------------
// SHA-256 (std only; Python hashlib.sha256 for the task digest)
// ---------------------------------------------------------------------------

pub(crate) fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    // `chunks_exact`, not `as_chunks` (stable 1.88 > MSRV 1.87);
    // msg length is a multiple of 64 by the padding above.
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (hi, v) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *hi = hi.wrapping_add(v);
        }
    }
    h.iter().map(|x| format!("{x:08x}")).collect()
}

/// Python `json.dumps(norm_without_candidate_parts, sort_keys=True,
/// ensure_ascii=False)` for the task digest.
fn canonical_spec_json(norm: &CustomSpec) -> String {
    fn js(s: &str) -> String {
        // json.dumps string, ensure_ascii=False.
        let mut out = String::from("\"");
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                '\u{8}' => out.push_str("\\b"),
                '\u{c}' => out.push_str("\\f"),
                c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }
    fn opt_int(v: Option<i64>) -> String {
        v.map(|x| x.to_string()).unwrap_or_else(|| "null".into())
    }
    fn opt_str(v: &Option<String>) -> String {
        v.as_ref().map(|s| js(s)).unwrap_or_else(|| "null".into())
    }
    let parts = match &norm.parts {
        None => "null".to_string(),
        Some(parts) => {
            let inner: Vec<String> = parts
                .iter()
                .map(|p| {
                    format!(
                        "{{\"answer\": {}, \"answer_type\": {}, \"relation\": {}, \"role\": {}}}",
                        js(&p.answer),
                        js(&p.answer_type),
                        js(&p.relation),
                        js(&p.role)
                    )
                })
                .collect();
            format!("[{}]", inner.join(", "))
        }
    };
    let candidates = match &norm.candidates {
        None => "null".to_string(),
        Some(c) => {
            let inner: Vec<String> = c.iter().map(|s| js(s)).collect();
            format!("[{}]", inner.join(", "))
        }
    };
    // Keys in Python sorted order.
    format!(
        "{{\"allow_answer_in_question\": {}, \"answer\": {}, \"answer_type\": {}, \"candidates\": {}, \"connect\": {}, \"dot_symbol\": {}, \"height\": {}, \"parts\": {}, \"public_count\": {}, \"question\": {}, \"scale\": {}, \"symbol\": {}, \"width\": {}}}",
        norm.allow_answer_in_question,
        js(&norm.answer),
        js(&norm.answer_type),
        candidates,
        norm.connect,
        opt_str(&norm.dot_symbol),
        opt_int(norm.height),
        parts,
        norm.public_count,
        js(&norm.question),
        opt_int(norm.scale),
        js(&norm.symbol),
        opt_int(norm.width)
    )
}

// ---------------------------------------------------------------------------
// Custom task
// ---------------------------------------------------------------------------

/// Render a float for JSON: finite values keep their exact
/// `Display` form; non-finite values (corrupt fields) become
/// `null`, never a bare `NaN`/`inf` token (2026-12-20 audit).
fn json_f64(x: f64) -> String {
    if x.is_finite() {
        format!("{x}")
    } else {
        "null".to_string()
    }
}

/// Per-part diagnostic of `verify_custom_answer`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustomPartDiagnostic {
    /// Part record.
    pub part: usize,
    /// Inclusive bounding box (x0, y0, x1, y1).
    pub bbox: BBox,
    /// Whether the answer is exact.
    pub exact: bool,
    /// Cells matching the ideal.
    pub cells_matching: usize,
    /// Total cells.
    pub cells_total: usize,
}

/// Joint verdict/classification + per-part diagnostics.
#[derive(Clone, Debug)]
pub struct CustomResult {
    /// Classification tag.
    pub classification: String,
    /// Binary verdict: 1.0 iff fully correct, else 0.0.
    pub verdict: f64,
    /// Whether the semantic answer is correct.
    pub semantic_correct: bool,
    /// Decoded text.
    pub decoded_text: Option<String>,
    /// Decode distance.
    pub decode_distance: Option<usize>,
    /// Answer parts, for multi-part tasks.
    pub parts: Vec<CustomPartDiagnostic>,
    /// WRITE verification result.
    pub write: WriteResult,
}

impl CustomResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let decoded = self
            .decoded_text
            .as_ref()
            .map(|t| json_str(t))
            .unwrap_or_else(|| "null".into());
        let distance = self
            .decode_distance
            .map(|d| d.to_string())
            .unwrap_or_else(|| "null".into());
        let parts: Vec<String> = self
            .parts
            .iter()
            .map(|p| {
                format!(
                    "{{\"part\": {}, \"bbox\": [{}, {}, {}, {}], \"exact\": {}, \"cells_matching\": {}, \"cells_total\": {}}}",
                    p.part, p.bbox.0, p.bbox.1, p.bbox.2, p.bbox.3, p.exact,
                    p.cells_matching, p.cells_total
                )
            })
            .collect();
        format!(
            "{{\"classification\": {}, \"verdict\": {}, \"semantic_correct\": {}, \"decoded_text\": {}, \"decode_distance\": {}, \"parts\": [{}], \"write\": {}}}",
            json_str(&self.classification),
            json_f64(self.verdict),
            self.semantic_correct,
            decoded,
            distance,
            parts.join(", "),
            self.write.to_json()
        )
    }
}

/// SemanticTask with kind='custom' plus the normalized spec.
/// Scoring mirrors Python: `verify_semantic_answer` gives the
/// binary verdict + content/form + classification, with the custom
/// `candidate_ideal` override (answer-origin rendering, custom
/// glyphs, multi-part composition).
#[derive(Clone, Debug)]
pub struct CustomTask {
    /// The underlying task.
    pub task: Task,
    /// Kind tag.
    pub kind: String,
    /// Question text.
    pub question: String,
    /// Correct answer text (engine-private; never in the prompt).
    pub answer_text: String,
    /// Candidate answers.
    pub candidates: Vec<String>,
    /// Drawing symbol.
    pub symbol: String,
    /// Stored dot symbol (candidate-based). It may be set even
    /// when the answer has no dot ink; the prompt promises it
    /// only when the answer itself has dot ink, and verification
    /// accepts it only then (2026-12-20 fixes).
    pub dot_symbol: Option<String>,
    /// Colour name.
    pub color: String,
    /// Glyph scale factor.
    pub scale: i64,
    /// Inclusive bounding box (x0, y0, x1, y1).
    pub bbox: BBox,
    /// Whether the filled-cell count is stated publicly in the prompt.
    pub public_count: bool,
    /// Internal (non-plain) symbol token.
    pub internal_symbol: String,
    /// Internal dot token, when present.
    pub internal_dot: Option<String>,
    /// Specification record.
    pub spec: CustomSpec,
    /// Answer type tag.
    pub answer_type: String,
    /// Answer parts, for multi-part tasks.
    pub parts: Option<Vec<CustomPart>>,
    /// Whether parts are connected.
    pub connect: bool,
    /// Whether answer leakage into the prompt is allowed.
    pub leak_allowed: bool,
    /// Prompt style tag.
    pub prompt_style: String,
    /// Part bounding boxes (inclusive).
    pub part_bboxes: Vec<BBox>,
    candidate_parts: Vec<(String, Option<Vec<CustomPart>>)>,
    max_width_px: Option<i64>,
}

impl CustomTask {
    /// Prompt text sent to the model.
    pub fn prompt(&self) -> &str {
        &self.task.prompt
    }
    /// Ideal (reference) drawing.
    pub fn ideal(&self) -> &Drawing {
        &self.task.ideal
    }

    fn candidate_parts_for(&self, text: &str) -> Option<Option<Vec<CustomPart>>> {
        // Python dict lookup (last insert wins).
        self.candidate_parts
            .iter()
            .rev()
            .find(|(k, _)| k == text)
            .map(|(_, v)| v.clone())
    }

    /// Ideal drawing for a candidate answer.
    pub fn candidate_ideal(&self, text: &str) -> Result<Drawing, String> {
        let known = self.candidate_parts_for(text);

        let cparts: Option<Vec<CustomPart>> = if known.is_none() && text != self.answer_text {
            if self.parts.is_some() {
                return Err(format!(
                    "{} is not a known candidate of this multi-part task",
                    py_repr_str(text)
                ));
            }
            None
        } else {
            let cparts = if text == self.answer_text && self.parts.is_some() {
                self.parts.clone()
            } else {
                known.flatten()
            };
            return self.render_candidate(text, cparts.as_deref());
        };
        self.render_candidate(text, cparts.as_deref())
    }

    fn render_candidate(
        &self,
        text: &str,
        cparts: Option<&[CustomPart]>,
    ) -> Result<Drawing, String> {
        // Hand-mutated colour/token fields must not panic in
        // Block::new during decode/candidate rendering.
        let color = if is_valid_token(&self.color) {
            self.color.as_str()
        } else {
            "red"
        };
        let internal_symbol = if is_valid_token(&self.internal_symbol) {
            self.internal_symbol.as_str()
        } else {
            "unknown-symbol"
        };
        let internal_dot = self
            .internal_dot
            .as_deref()
            .filter(|tok| is_valid_token(tok));
        // Render at the answer composition's origin; fall back to
        // centred only if the candidate overflows at that origin.
        let at_origin = render(
            text,
            cparts,
            self.task.width as i64,
            self.task.height as i64,
            self.scale,
            internal_symbol,
            internal_dot,
            color,
            self.connect,
            self.max_width_px,
            Some((self.bbox.0, self.bbox.1)),
        );
        match at_origin {
            Ok((drawing, _, _)) => Ok(drawing),
            Err(_) => {
                let (drawing, _, _) = render(
                    text,
                    cparts,
                    self.task.width as i64,
                    self.task.height as i64,
                    self.scale,
                    internal_symbol,
                    internal_dot,
                    color,
                    self.connect,
                    self.max_width_px,
                    None,
                )?;
                Ok(drawing)
            }
        }
    }

    /// Ideal as plain-grid lines (the model's answer format).
    pub fn ideal_plain_rows(&self) -> Vec<String> {
        self.ideal()
            .cells
            .iter()
            .map(|row| {
                row.iter()
                    .map(|cell| match cell {
                        None => ".".to_string(),
                        Some(b) => {
                            if b.symbol == self.internal_symbol {
                                self.symbol.clone()
                            } else if self.internal_dot.as_deref() == Some(b.symbol.as_str())
                                && self.dot_symbol.is_some()
                            {
                                self.dot_symbol.clone().unwrap()
                            } else {
                                b.symbol.clone()
                            }
                        }
                    })
                    .collect::<Vec<_>>()
                    .join("")
            })
            .collect()
    }

    fn decode(&self, drawing: &Drawing) -> (Option<String>, Option<usize>) {
        let diff = |a: &Drawing, b: &Drawing| -> usize {
            let mut n = 0;
            for y in 0..a.height {
                for x in 0..a.width {
                    if a.cells[y][x] != b.cells[y][x] {
                        n += 1;
                    }
                }
            }
            n
        };
        let mut scored: Vec<(usize, String)> = Vec::new();
        for text in &self.candidates {
            if let Ok(cand) = self.candidate_ideal(text) {
                scored.push((diff(drawing, &cand), text.clone()));
            }
        }
        if scored.is_empty() {
            return (None, None);
        }
        scored.sort();
        let (best_dist, best_text) = scored[0].clone();
        if scored.len() > 1 && scored[1].0 == best_dist && scored[1].1 != best_text {
            return (None, Some(best_dist));
        }
        if best_dist > 4.max(self.ideal().n_filled() / 2) {
            return (None, Some(best_dist));
        }
        (Some(best_text), Some(best_dist))
    }

    /// Score a plain-grid answer (Python `verify_semantic_answer`
    /// with the custom candidate rendering).
    pub fn verify_semantic_answer(&self, answer: &str) -> SemanticResult {
        let (width, height) = (self.task.width, self.task.height);
        if width == 0 || height == 0 {
            // Hand-mutated zero grid (mirrors semantic.rs):
            // Drawing::from_cells would panic; no answer can
            // be correct on a zero grid.
            let issue = format!("task grid is {width}x{height}; no answer can be correct");
            return SemanticResult {
                write: WriteResult {
                    result: 0.0,
                    all_satisfied: false,
                    test_a: None,
                    test_b: None,
                    rule_results: Vec::new(),
                    form_issues: vec![issue.clone()],
                    n_filled: 0,
                    reference_size: self.ideal().n_filled(),
                    verdict: 0.0,
                    rules_satisfied: 0,
                    rules_total: self.task.rules.len(),
                    contentful_rules_satisfied: 0,
                    cells_matching: 0,
                    cells_total: 0,
                    content_score: 0.0,
                    content_cells_matching: 0,
                    content_cells_total: self.ideal().n_filled(),
                    form_score: 0.0,
                    form_issue_count: 1,
                },
                classification: "undecodable".to_string(),
                decoded_text: None,
                decode_distance: None,
                semantic_correct: false,
                form_issues: vec![issue],
            };
        }
        // Declared line-whitespace equivalence (2026-12-21).
        let raw_lines: Vec<&str> = answer.lines().collect();
        // Edge whitespace is trimmed only when it is excess
        // beyond the grid width: a space cell inside the width
        // is content (unknown symbol), not padding.
        let owned_lines: Vec<String> = raw_lines
            .iter()
            .filter(|l| !l.trim().is_empty())
            .map(|l| {
                let t = l.trim();
                if l.chars().count() > width && t.chars().count() == width {
                    t.to_string()
                } else {
                    l.to_string()
                }
            })
            .collect();
        let whitespace_defect = owned_lines.len() != raw_lines.len()
            || owned_lines
                .iter()
                .zip(raw_lines.iter())
                .any(|(a, b)| a != b);
        let lines: Vec<&str> = owned_lines.iter().map(|l| l.as_str()).collect();
        let mut issues: Vec<String> = Vec::new();
        if lines.len() != height {
            issues.push(format!(
                "answer has {} lines, expected {height}",
                lines.len()
            ));
        }
        // The prompt promises a distinct dot symbol only when the
        // ANSWER itself has dot ink (2026-12-20 prompt fix); the
        // stored `dot_symbol` is candidate-based and may still be
        // set on a no-dot answer (dotted candidate, undotted
        // answer). Acceptance must match prompt + ideal exactly,
        // mirroring semantic.rs: a dot symbol is allowed only when
        // it is distinct from the body symbol (plain and internal),
        // the answer (or some answer part) has dot ink, AND the
        // ideal actually contains dot-token cells. Otherwise each
        // dot-symbol cell is a form issue, exactly like any other
        // unpromised symbol -- but the cell is still kept in the
        // drawing so the content error against the ideal is
        // counted cell for cell: substituted for body ink or added
        // on background, it mismatches the ideal either way, and
        // the form issue forces the binary verdict to 0. A wholly
        // unknown symbol (neither body nor the configured dot) is
        // kept the same way (2026-12-20 unknown-symbol residual,
        // mirroring semantic.rs): the prompt allows only the
        // stated symbol(s) and '.', so an unknown-symbol cell
        // differs from the ideal whatever the ideal holds there,
        // and dropping it hid the content error of extra ink on
        // background (verdict was already 0 via the form issue,
        // but content error read 0 and decode distance ignored
        // the ink entirely). It is kept under a sentinel token
        // distinct from both internal tokens and from every ideal
        // token -- the actual character may not be a valid engine
        // token at all (space, delimiters) -- in the task colour,
        // so each such cell is exactly one content mismatch plus
        // one form issue, the same accounting as an unpromised dot
        // symbol, never two content mismatches for one cell. When
        // the dot symbol equals the body symbol those cells arrive as
        // body cells (merged dots); generation rejects that
        // configuration, and content comparison then decides.
        let answer_has_dot_ink = match &self.parts {
            Some(parts) => parts.iter().any(|p| has_dot_ink(&p.answer)),
            None => has_dot_ink(&self.answer_text),
        };
        let dot_promised = match (&self.dot_symbol, &self.internal_dot) {
            (Some(plain), Some(token)) => {
                plain != &self.symbol
                    && token != &self.internal_symbol
                    && answer_has_dot_ink
                    && self
                        .ideal()
                        .filled_cells()
                        .iter()
                        .any(|b| &b.symbol == token)
            }
            _ => false,
        };
        // Sentinel for unknown-symbol cells (see above): a valid
        // token guaranteed distinct from both internal tokens and
        // from every token in the ideal, so no ideal cell can ever
        // match it. Distinct unknown characters collapse to it;
        // that loses nothing, since content is scored cell-by-cell
        // against the ideal and every such cell mismatches
        // regardless of which unknown character it was (the
        // character itself is preserved in the form issue).
        let mut unknown_token = "unknown-symbol".to_string();
        while unknown_token == self.internal_symbol
            || self.internal_dot.as_deref() == Some(unknown_token.as_str())
            || self
                .ideal()
                .filled_cells()
                .iter()
                .any(|b| b.symbol == unknown_token)
        {
            unknown_token.push('x');
        }
        // Hand-mutated colour/token fields that are not valid
        // engine tokens score as form issues, never panic in
        // Block::new; generated tasks are valid by construction.
        let block_color = if is_valid_token(&self.color) {
            self.color.clone()
        } else {
            issues.push(format!(
                "task colour {} is not a valid token",
                py_repr_str(&self.color)
            ));
            "red".to_string()
        };
        if self.ideal().n_filled() == 0 {
            // Empty evidence must not classify correct-perfect.
            issues.push("task ideal is empty; no answer can be correct".to_string());
        }
        let mut blocks: Vec<Block> = Vec::new();
        for (y, line) in lines.iter().take(height).enumerate() {
            let line_chars: Vec<char> = line.chars().collect();
            if line_chars.len() != width {
                issues.push(format!(
                    "line {y} has {} cells, expected {width}",
                    line_chars.len()
                ));
            }
            for (x, ch) in line_chars.iter().take(width).enumerate() {
                if *ch == '.' {
                    continue;
                }
                let ch_s = ch.to_string();
                let is_body = ch_s == self.symbol;
                let is_dot = !is_body && self.dot_symbol.as_deref() == Some(ch_s.as_str());
                if !is_body && !is_dot {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed",
                        py_repr_str(&ch_s)
                    ));
                    // Kept, not dropped: extra ink on background
                    // must count as a content mismatch exactly as
                    // allowed-symbol extra ink does; substitution
                    // for ideal ink was already one mismatch and
                    // stays exactly one.
                    blocks.push(Block::new(x, y, block_color.clone(), unknown_token.clone()));
                    continue;
                }
                if is_dot && !dot_promised {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed",
                        py_repr_str(&ch_s)
                    ));
                }
                let token = if is_body {
                    if is_valid_token(&self.internal_symbol) {
                        self.internal_symbol.clone()
                    } else {
                        issues.push(format!(
                            "line {y} cell {x}: symbol {} not allowed",
                            py_repr_str(&ch_s)
                        ));
                        unknown_token.clone()
                    }
                } else {
                    // Fall back to the token generation would have
                    // stored (never an empty token, which Block
                    // rejects) when no internal dot token is set.
                    self.internal_dot.clone().unwrap_or_else(|| {
                        internal_token(self.dot_symbol.as_deref().unwrap_or("-"))
                            .unwrap_or_else(|_| "unpromised-dot".to_string())
                    })
                };
                let token = if is_valid_token(&token) {
                    token
                } else {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed",
                        py_repr_str(&ch_s)
                    ));
                    unknown_token.clone()
                };
                blocks.push(Block::new(x, y, block_color.clone(), token));
            }
        }
        let drawing = Drawing::from_cells(width, height, blocks);
        let mut write = verify_drawing(&self.task, &drawing);
        if !issues.is_empty() {
            write.verdict = 0.0;
            write.result = 0.0;
            let mut form_issues = issues.clone();
            form_issues.extend(write.form_issues.iter().cloned());
            write.form_issues = form_issues;
            write.form_issue_count = write.form_issues.len();
            write.form_score = 0.0f64.max(1.0 - issues.len() as f64 / 1.max(height) as f64);
        }
        let (decoded, distance) = self.decode(&drawing);
        let semantic_correct = decoded.as_deref() == Some(self.answer_text.as_str());
        if whitespace_defect && write.verdict == 1.0 {
            write.form_score = write.form_score.min(0.99);
            write
                .form_issues
                .push("blank lines or edge whitespace (form defect only)".to_string());
            write.form_issue_count = write.form_issues.len();
        }
        let classification = if drawing == *self.ideal() && issues.is_empty() && !whitespace_defect
        {
            "correct-perfect"
        } else if decoded.is_none() {
            "undecodable"
        } else if semantic_correct {
            "correct-imperfect"
        } else if distance == Some(0) {
            "wrong-perfect"
        } else {
            "wrong-imperfect"
        };
        SemanticResult {
            write,
            classification: classification.to_string(),
            decoded_text: decoded,
            decode_distance: distance,
            semantic_correct,
            form_issues: issues,
        }
    }

    /// Joint verdict/classification + per-part diagnostics.
    pub fn verify_custom_answer(&self, answer: &str) -> CustomResult {
        let result = self.verify_semantic_answer(answer);
        let lines: Vec<Vec<char>> = answer
            .trim_matches('\n')
            .split('\n')
            .map(|ln| ln.chars().collect())
            .collect();
        let ideal_rows: Vec<Vec<char>> = self
            .ideal_plain_rows()
            .iter()
            .map(|r| r.chars().collect())
            .collect();
        let mut part_diag = Vec::new();
        for (i, &(x0, y0, x1, y1)) in self.part_bboxes.iter().enumerate() {
            // Intersect with the ideal grid: a hand-mutated
            // bbox outside it must not panic or loop over an
            // absurd range; it simply cannot be exact.
            let grid_h = ideal_rows.len() as i64;
            let grid_w = ideal_rows.first().map_or(0, |r| r.len()) as i64;
            let in_grid = x0 >= 0 && y0 >= 0 && x1 < grid_w && y1 < grid_h && x0 <= x1 && y0 <= y1;
            let (ix0, iy0) = (x0.max(0), y0.max(0));
            let (ix1, iy1) = (x1.min(grid_w - 1), y1.min(grid_h - 1));
            let total = if ix1 >= ix0 && iy1 >= iy0 {
                ((ix1 - ix0 + 1) * (iy1 - iy0 + 1)) as usize
            } else {
                0
            };
            let mut matching = 0usize;
            for y in iy0..=iy1 {
                for x in ix0..=ix1 {
                    let got = lines.get(y as usize).and_then(|line| line.get(x as usize));
                    if got == Some(&ideal_rows[y as usize][x as usize]) {
                        matching += 1;
                    }
                }
            }
            part_diag.push(CustomPartDiagnostic {
                part: i,
                bbox: (x0, y0, x1, y1),
                exact: in_grid && total > 0 && matching == total,
                cells_matching: matching,
                cells_total: total,
            });
        }
        CustomResult {
            classification: result.classification.clone(),
            verdict: result.write.verdict,
            semantic_correct: result.semantic_correct,
            decoded_text: result.decoded_text.clone(),
            decode_distance: result.decode_distance,
            parts: part_diag,
            write: result.write,
        }
    }
}

/// Audit the generated prompt: answer leak + ideal-row leak.
/// Returns [] when clean.
pub fn custom_leak_check(task: &CustomTask) -> Vec<String> {
    let mut leaks: Vec<String> = Vec::new();
    if let Some(parts) = &task.parts {
        for (i, part) in parts.iter().enumerate() {
            if answer_leaks(&part.answer, &part.answer_type, task.prompt()) {
                leaks.push(format!(
                    "parts[{i}] answer {} appears in prompt",
                    py_repr_str(&part.answer)
                ));
            }
        }
    } else if answer_leaks(&task.answer_text, &task.answer_type, task.prompt()) {
        leaks.push(format!(
            "answer {} appears in prompt",
            py_repr_str(&task.answer_text)
        ));
    }
    for row in task.ideal_plain_rows() {
        if !row.trim_matches('.').is_empty() && task.prompt().contains(&row) {
            leaks.push("ideal row appears in prompt".into());
            break;
        }
    }
    leaks
}

// ---------------------------------------------------------------------------
// Generation
// ---------------------------------------------------------------------------

fn boilerplate_leaks(
    answer: &str,
    answer_type: &str,
    parts: Option<&[CustomPart]>,
    boilerplate: &str,
) -> bool {
    if let Some(parts) = parts {
        return parts
            .iter()
            .any(|p| answer_leaks(&p.answer, &p.answer_type, boilerplate));
    }
    answer_leaks(answer, answer_type, boilerplate)
}

// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
fn connector_cells(parts: &[CustomPart], part_boxes: &[BBox]) -> Vec<(i64, i64)> {
    let mut out = Vec::new();
    for i in 1..parts.len() {
        let (x0, y0, x1, y1) = part_boxes[i - 1];
        let (a0, b0, a1, b1) = part_boxes[i];
        match parts[i].relation.as_str() {
            "below" | "above" => {
                let cx = if x0.max(a0) <= x1.min(a1) {
                    (x0.max(a0) + x1.min(a1)) / 2
                } else {
                    (x0 + x1) / 2
                };
                let (lo, hi) = if parts[i].relation == "below" {
                    (y1 + 1, b0 - 1)
                } else {
                    (b1 + 1, y0 - 1)
                };
                for y in lo..=hi {
                    out.push((cx, y));
                }
            }
            _ => {
                let cy = if y0.max(b0) <= y1.min(b1) {
                    (y0.max(b0) + y1.min(b1)) / 2
                } else {
                    (y0 + y1) / 2
                };
                let (lo, hi) = if parts[i].relation == "right" {
                    (x1 + 1, a0 - 1)
                } else {
                    (a1 + 1, x0 - 1)
                };
                for x in lo..=hi {
                    out.push((x, cy));
                }
            }
        }
    }
    out
}

/// Spell a non-negative integer in English words. Prompt
/// conventions (scale, spacing, glyph-cell size) are spelled out
/// rather than written as digits on purpose: a new standalone
/// digit in the prompt could coincide with a numeric answer and
/// trip the boilerplate leak check, changing which prompt form
/// (or, in compositional/axes, which task) is selected -- a
/// prompt-only fix must not do that. Shared by the sibling
/// prompt builders in `compositional` and `axes`.
pub(crate) fn spell_number(n: usize) -> String {
    const ONES: [&str; 20] = [
        "zero",
        "one",
        "two",
        "three",
        "four",
        "five",
        "six",
        "seven",
        "eight",
        "nine",
        "ten",
        "eleven",
        "twelve",
        "thirteen",
        "fourteen",
        "fifteen",
        "sixteen",
        "seventeen",
        "eighteen",
        "nineteen",
    ];
    const TENS: [&str; 10] = [
        "", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety",
    ];
    fn under_thousand(n: usize, ones: &[&str; 20], tens: &[&str; 10]) -> String {
        let mut parts: Vec<String> = Vec::new();
        if n >= 100 {
            parts.push(format!("{} hundred", ones[n / 100]));
        }
        let rest = n % 100;
        if rest >= 20 {
            if rest.is_multiple_of(10) {
                parts.push(tens[rest / 10].to_string());
            } else {
                parts.push(format!("{}-{}", tens[rest / 10], ones[rest % 10]));
            }
        } else if rest > 0 {
            parts.push(ones[rest].to_string());
        }
        parts.join(" ")
    }
    if n < 20 {
        return ONES[n].to_string();
    }
    let mut parts: Vec<String> = Vec::new();
    let mut rest = n;
    for (value, name) in [
        (1_000_000_000usize, "billion"),
        (1_000_000, "million"),
        (1_000, "thousand"),
    ] {
        if rest >= value {
            parts.push(format!(
                "{} {name}",
                under_thousand(rest / value, &ONES, &TENS)
            ));
            rest %= value;
        }
    }
    if rest > 0 {
        parts.push(under_thousand(rest, &ONES, &TENS));
    }
    parts.join(" ")
}

// Prompt-only fairness fix (prompt-wording siblings audit
// 2026-12-20, following the semantic fix): `dot_symbol` here is
// the DISPLAY dot symbol -- promised only when the ANSWER itself
// has dot ink. The caller keeps the stored task fields
// (candidate-based `dot_symbol`/`internal_dot`, symbol set,
// verifier acceptance) exactly as before; only what the prompt
// promises changes. The composition rectangle is named a block,
// not an ink bounding box: ink need not touch its sides. The
// clear forms state the composition conventions (glyph-cell
// size, scale, spacing, alignment, direction, wrapping, part
// placement); the compact form states them as terse tokens; the
// coded form stays minimal on purpose -- it is the last-resort
// leak-avoidance form, and adding words/digits to it could make
// previously buildable specs unbuildable, changing selection.
#[allow(clippy::too_many_arguments)]
fn prompt_texts(
    question: &str,
    width: i64,
    height: i64,
    symbol: &str,
    dot_symbol: Option<&str>,
    bbox: BBox,
    n_filled: usize,
    public_count: bool,
    parts: Option<&[CustomPart]>,
    connector: &[(i64, i64)],
    scale: i64,
    has_arabic_answer: bool,
    has_non_arabic_answer: bool,
    wraps: bool,
) -> Vec<(String, String, String)> {
    let (x0, y0, x1, y1) = bbox;
    let spelled = [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen",
    ];
    let (mut layout, mut layout_alt, mut layout_code, mut layout_code_alt) =
        (String::new(), String::new(), String::new(), String::new());
    if let Some(parts) = parts {
        let rels: Vec<String> = (1..parts.len())
            .map(|i| format!("part {} {} part {}", i + 1, parts[i].relation, i))
            .collect();
        layout = format!(
            " The answer has {} parts composed jointly in one grid: {}, in that order.",
            parts.len(),
            rels.join(", ")
        );
        let rels_alt: Vec<String> = (1..parts.len())
            .map(|i| {
                format!(
                    "part {} {} part {}",
                    (b'A' + i as u8) as char,
                    parts[i].relation,
                    (b'@' + i as u8) as char
                )
            })
            .collect();
        layout_alt = format!(
            " The answer has {} parts composed jointly in one grid: {}, in that order.",
            spelled[parts.len()],
            rels_alt.join(", ")
        );
        let code = |rel: &str| match rel {
            "below" => "B",
            "above" => "A",
            "right" => "R",
            _ => "L",
        };
        layout_code = format!(
            " LAYOUT={}",
            (1..parts.len())
                .map(|i| format!("{}:{}", i + 1, code(&parts[i].relation)))
                .collect::<Vec<_>>()
                .join(",")
        );
        layout_code_alt = format!(
            " LAYOUT={}",
            (1..parts.len())
                .map(|i| { format!("{}:{}", (b'A' + i as u8) as char, code(&parts[i].relation)) })
                .collect::<Vec<_>>()
                .join(",")
        );
    }
    let dot_text = match dot_symbol {
        Some(d) => format!(" for the body and {} for dots", py_repr_str(d)),
        None => String::new(),
    };
    let count_text = if public_count {
        format!(" Exactly {n_filled} cells are filled.")
    } else {
        String::new()
    };
    let connector_text = if connector.is_empty() {
        String::new()
    } else {
        format!(
            " A one-cell-wide connector in the body symbol joins consecutive parts through exactly these cells: {}.",
            connector.iter().map(|(x, y)| format!("({x},{y})")).collect::<Vec<_>>().join(", ")
        )
    };
    let connector_code = if connector.is_empty() {
        String::new()
    } else {
        format!(
            " CONNECT={}",
            connector
                .iter()
                .map(|(x, y)| format!("({x},{y})"))
                .collect::<Vec<_>>()
                .join(";")
        )
    };
    let output_text = if let Some(d) = dot_symbol {
        format!(
            "{} where a body cell is filled, {} where a dot cell is filled, '.' where empty",
            py_repr_str(symbol),
            py_repr_str(d)
        )
    } else {
        "the filled symbol where filled, '.' where empty".to_string()
    };
    // No dot ink in the answer: say so and name no dot symbol.
    // (Dot ink with no dot symbol cannot occur here: validation
    // rejects a dotted answer with dot_symbol=null, so there is
    // no merged-dot case in custom tasks.)
    let dot_sentence = if dot_symbol.is_none() {
        " There are no dot cells in this drawing."
    } else {
        ""
    };
    let cell_sizes = match (has_arabic_answer, has_non_arabic_answer) {
        (true, true) => "Arabic glyph cells are seven base pixels wide by nine tall and other glyph cells are five base pixels wide by seven tall",
        (true, false) => "each glyph cell is seven base pixels wide by nine tall",
        _ => "each glyph cell is five base pixels wide by seven tall",
    };
    let direction = if has_arabic_answer {
        "Arabic letters are drawn in their isolated forms, a word containing Arabic letters is laid out right to left (its first character is rightmost) with glyphs not mirrored, and words and other characters run left to right in their written order"
    } else {
        "characters and words are laid out left to right in their written order (the first character is leftmost)"
    };
    let block_name = if parts.is_some() {
        "its part block"
    } else {
        "the composition block"
    };
    let wrap_text = if wraps {
        "explicit line breaks are kept, and a line wider in base pixels than the grid width divided by the scale factor (rounded down) wraps at word boundaries"
    } else {
        "explicit line breaks are kept and lines are not wrapped"
    };
    let scale_word = spell_number(scale.max(0) as usize);
    let conventions = format!(
        " Glyph conventions: each character is drawn in the conventional block-letter form of a fixed pixel font; {cell_sizes}; the scale factor is {scale_word}, so each base pixel becomes a {scale_word} by {scale_word} block of cells; adjacent characters within a word are separated by exactly one blank base-pixel column (scaled with the glyphs), words in a line by exactly three blank base-pixel columns, and lines by exactly two blank base-pixel rows; glyph cells are bottom-aligned within their line; {direction}; a line whose first word contains Arabic letters is right-aligned within {block_name} and every other line is left-aligned; {wrap_text}."
    );
    let parts_conventions = if parts.is_some() {
        " Consecutive part blocks are separated by exactly two blank base-pixel rows or columns (scaled with the glyphs) in the stated direction; a part below or above the previous part shares its left edge, unless the part's first word contains Arabic letters, in which case it shares the previous part's right edge; a part to the right or left shares the previous part's top edge."
    } else {
        ""
    };
    let block_sentence = format!(
        "The composition block (the rectangle spanning the glyph cells and any spacing or part gaps between them, including any empty rows or columns at the edges of glyph cells) is exactly x {x0} to {x1}, y {y0} to {y1}; ink need not touch all four sides of this block, and every cell outside it is empty."
    );
    let clear = format!(
        "Draw the answer as glyphs on the specified grid. Grid width {width}, height {height}, x from 0 to {} left to right, y from 0 to {} top to bottom. Use only the symbol {}{dot_text}. {block_sentence}{dot_sentence}{count_text}{layout}{parts_conventions}{connector_text}{conventions} Output exactly {height} lines of exactly {width} characters each: {output_text}. No other text.",
        width - 1,
        height - 1,
        py_repr_str(symbol)
    );
    let clear_alt = format!(
        "Draw the answer as glyphs on the specified grid. Grid width {width}, height {height}. Use only the symbol {}{dot_text}. {block_sentence}{dot_sentence}{count_text}{layout_alt}{parts_conventions}{connector_text}{conventions} Output exactly {height} lines of exactly {width} characters each: {output_text}. No other text.",
        py_repr_str(symbol)
    );
    let compact_conventions = format!(
        " CBLOCK SC={scale_word} SP=one WG=three LG=two BOT-ALIGN DIR={}{}",
        if has_arabic_answer {
            "arabic-word-rtl"
        } else {
            "ltr"
        },
        if dot_symbol.is_none() { " NODOT" } else { "" }
    );
    let compact = |layout_part: &str| {
        format!(
            "[GRID {width}x{height} SYM={}{} BBOX={x0},{y0},{x1},{y1}{compact_conventions}{}{layout_part}{connector_code} OUT={height} lines x {width} chars, '.'=empty]",
            py_repr_str(symbol),
            match dot_symbol {
                Some(d) => format!(" DOT={}", py_repr_str(d)),
                None => String::new(),
            },
            if public_count {
                format!(" N={n_filled}")
            } else {
                String::new()
            }
        )
    };
    let coded = |layout_part: &str| {
        format!(
            "[{width}x{height} {}{} ({x0},{y0})-({x1},{y1}){}{layout_part}{connector_code} {height}x{width} '.']",
            py_repr_str(symbol),
            match dot_symbol {
                Some(d) => format!("/{}", py_repr_str(d)),
                None => String::new(),
            },
            if public_count {
                format!(" #{n_filled}")
            } else {
                String::new()
            }
        )
    };
    let attempts = [
        ("clear", clear),
        ("clear", clear_alt),
        ("compact", compact(&layout_code)),
        ("compact", compact(&layout_code_alt)),
        ("coded", coded(&layout_code)),
        ("coded", coded(&layout_code_alt)),
    ];
    attempts
        .into_iter()
        .map(|(style, boiler)| (style.to_string(), format!("{question}\n{boiler}"), boiler))
        .collect()
}

/// Build one custom task from a spec value. Err on any schema,
/// leak, ambiguity, or grid-fit problem. `certify=false` skips
/// prove_unique (task then issued unique=false).
pub fn generate_custom_task(
    spec: &JsonValue,
    certify: bool,
    padding: i64,
) -> Result<CustomTask, CustomSpecError> {
    let norm = validate_custom_spec(spec)?;
    generate_from_norm(norm, certify, padding)
}

/// Build one custom task from a JSON spec string.
pub fn generate_custom_task_json(
    spec_json: &str,
    certify: bool,
    padding: i64,
) -> Result<CustomTask, CustomSpecError> {
    let spec = JsonValue::parse(spec_json)
        .map_err(|e| CustomSpecError::single(format!("invalid JSON: {e}")))?;
    generate_custom_task(&spec, certify, padding)
}

fn generate_from_norm(
    norm: CustomSpec,
    certify: bool,
    padding: i64,
) -> Result<CustomTask, CustomSpecError> {
    if !(0..=10_000).contains(&padding) {
        return Err(CustomSpecError::single(format!(
            "padding must be 0..=10000, got {padding}"
        )));
    }
    let question = norm.question.clone();
    let answer = norm.answer.clone();
    let answer_type = norm.answer_type.clone();
    let parts = norm.parts.clone();
    let symbol = norm.symbol.clone();
    let dot_symbol = norm.dot_symbol.clone();
    let public_count = norm.public_count;
    let allow_leak = norm.allow_answer_in_question;
    let connect = norm.connect;
    let color = "red";
    let internal_symbol = internal_token(&symbol).map_err(CustomSpecError::single)?;
    let internal_dot = match &dot_symbol {
        Some(d) => Some(internal_token(d).map_err(CustomSpecError::single)?),
        None => None,
    };

    // Candidates + candidate-parts map (Python dict: last wins).
    let mut candidate_parts_map: Vec<(String, Option<Vec<CustomPart>>)> = Vec::new();
    let cand_texts: Vec<String>;
    if let Some(cands) = &norm.candidates {
        let mut texts = vec![answer.clone()];
        texts.extend(cands.iter().cloned());
        cand_texts = texts;
        candidate_parts_map.push((answer.clone(), parts.clone()));
        let supplied = norm.candidate_parts.clone().unwrap_or_default();
        for (text, cparts) in cands.iter().zip(supplied) {
            candidate_parts_map.push((text.clone(), cparts));
        }
    } else {
        cand_texts = auto_candidates(&answer, &answer_type, parts.as_deref());
        for text in &cand_texts {
            candidate_parts_map.push((
                text.clone(),
                if *text == answer { parts.clone() } else { None },
            ));
        }
    }
    if dot_symbol.is_none() && cand_texts.iter().any(|t| has_dot_ink(t)) {
        return Err(CustomSpecError::single(
            "a candidate contains Arabic dotted letters; dot_symbol must be set (distinct from symbol)",
        ));
    }
    let parts_for =
        |text: &str, map: &Vec<(String, Option<Vec<CustomPart>>)>| -> Option<Vec<CustomPart>> {
            map.iter()
                .rev()
                .find(|(k, _)| k == text)
                .and_then(|(_, v)| v.clone())
        };

    let (width_in, height_in, scale_in) = (norm.width, norm.height, norm.scale);

    let composed = |scale: i64, wrap: bool| -> (Vec<(i64, i64)>, Option<i64>) {
        let max_w_px = if wrap {
            width_in.map(|w| w.div_euclid(scale))
        } else {
            None
        };
        let sizes = cand_texts
            .iter()
            .map(|text| {
                let cp = parts_for(text, &candidate_parts_map);
                let (w_px, h_px) = answer_size_px(text, cp.as_deref(), max_w_px);
                (w_px * scale, h_px * scale)
            })
            .collect();
        (sizes, max_w_px)
    };
    let fits = |scale: i64, wrap: bool| -> bool {
        let (sizes, _) = composed(scale, wrap);
        sizes
            .iter()
            .all(|(w, h)| width_in.is_none_or(|wi| *w <= wi) && height_in.is_none_or(|hi| *h <= hi))
    };

    let (scale, sizes, max_width_px): (i64, Vec<(i64, i64)>, Option<i64>);
    if let Some(scale_in) = scale_in {
        scale = scale_in;
        let wrap = width_in.is_some();
        let (sz, mwp) = composed(scale, wrap);
        for (text, (w, h)) in cand_texts.iter().zip(&sz) {
            let who = if *text == answer {
                "answer".to_string()
            } else {
                format!("candidate {}", py_repr_str(text))
            };
            if let Some(wi) = width_in {
                if *w > wi {
                    return Err(CustomSpecError::single(format!(
                        "grid too small: {who} needs width {w} at scale {scale}, grid width is {wi}"
                    )));
                }
            }
            if let Some(hi) = height_in {
                if *h > hi {
                    return Err(CustomSpecError::single(format!(
                        "grid too small: {who} needs height {h} at scale {scale}, grid height is {hi}"
                    )));
                }
            }
        }
        sizes = sz;
        max_width_px = mwp;
    } else if width_in.is_none() && height_in.is_none() {
        scale = 2;
        let (sz, mwp) = composed(scale, false);
        sizes = sz;
        max_width_px = mwp;
    } else if width_in.is_some() && height_in.is_some() {
        match (1..=MAX_AUTO_SCALE).rev().find(|s| fits(*s, true)) {
            Some(s) => {
                scale = s;
                let (sz, mwp) = composed(scale, true);
                sizes = sz;
                max_width_px = mwp;
            }
            None => {
                let (sizes1, _) = composed(1, true);
                return Err(CustomSpecError::single(format!(
                    "grid too small: answer/candidates need {}x{} even at scale 1, grid is {}x{}",
                    sizes1.iter().map(|s| s.0).max().unwrap(),
                    sizes1.iter().map(|s| s.1).max().unwrap(),
                    width_in.unwrap(),
                    height_in.unwrap()
                )));
            }
        }
    } else {
        match (1..=MAX_AUTO_SCALE).rev().find(|s| fits(*s, false)) {
            Some(s) => {
                scale = s;
                let (sz, mwp) = composed(scale, false);
                sizes = sz;
                max_width_px = mwp;
            }
            None => return Err(CustomSpecError::single(
                "grid too small: answer/candidates do not fit the given dimension even at scale 1",
            )),
        }
    }

    let answer_idx = cand_texts.iter().position(|t| *t == answer).unwrap();
    let answer_size = sizes[answer_idx];
    let max_w = sizes.iter().map(|s| s.0).max().unwrap();
    let max_h = sizes.iter().map(|s| s.1).max().unwrap();

    let pad_options: Vec<i64> = if width_in.is_none() || height_in.is_none() {
        (0..=4).map(|d| padding + d).collect()
    } else {
        vec![padding]
    };
    let mut last_error: Option<String> = None;
    for pad in pad_options {
        let width = width_in.unwrap_or(max_w + 2 * pad);
        let height = height_in.unwrap_or(max_h + 2 * pad);
        if width
            .checked_mul(height)
            .is_none_or(|cells| cells > MAX_GRID_CELLS)
        {
            return Err(CustomSpecError::single(format!(
                "grid {width}x{height} exceeds {MAX_GRID_CELLS} cells"
            )));
        }
        let (cw, ch) = answer_size;
        let offsets = [
            ((width - cw) / 2, (height - ch) / 2),
            (0, 0),
            (width - cw, height - ch),
            (width - cw, 0),
            (0, height - ch),
        ];
        let mut seen_offsets: Vec<(i64, i64)> = Vec::new();
        for offset in offsets {
            if seen_offsets.contains(&offset) {
                continue;
            }
            seen_offsets.push(offset);
            let (ideal, bbox, part_boxes) = render(
                &answer,
                parts.as_deref(),
                width,
                height,
                scale,
                &internal_symbol,
                internal_dot.as_deref(),
                color,
                connect,
                max_width_px,
                Some(offset),
            )
            .map_err(CustomSpecError::single)?;
            let has_dots = internal_dot.is_some() && cand_texts.iter().any(|t| has_dot_ink(t));
            let prompt_dot: Option<String> = if has_dots { dot_symbol.clone() } else { None };
            // Display dot symbol for the prompt text only: promised
            // only when the ANSWER itself has dot ink (a dotted
            // candidate alone must not promise dot cells the ideal
            // does not contain). `prompt_dot` above still feeds the
            // stored task fields unchanged.
            let answer_texts: Vec<&str> = match &parts {
                Some(ps) => ps.iter().map(|p| p.answer.as_str()).collect(),
                None => vec![answer.as_str()],
            };
            let display_dot: Option<String> = if answer_texts.iter().any(|t| has_dot_ink(t)) {
                dot_symbol.clone()
            } else {
                None
            };
            let has_arabic_answer = answer_texts.iter().any(|t| has_arabic(t));
            let has_non_arabic_answer = answer_texts.iter().any(|t| {
                t.chars()
                    .any(|ch| ch != ' ' && ch != '\n' && !is_arabic_char(ch))
            });
            let connector = if connect {
                parts
                    .as_deref()
                    .map(|ps| connector_cells(ps, &part_boxes))
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            let mut chosen: Option<(String, String)> = None;
            for (style, prompt, boiler) in prompt_texts(
                &question,
                width,
                height,
                &symbol,
                display_dot.as_deref(),
                bbox,
                ideal.n_filled(),
                public_count,
                parts.as_deref(),
                &connector,
                scale,
                has_arabic_answer,
                has_non_arabic_answer,
                max_width_px.is_some(),
            ) {
                if !boilerplate_leaks(&answer, &answer_type, parts.as_deref(), &boiler) {
                    chosen = Some((style, prompt));
                    break;
                }
            }
            let Some((style, prompt)) = chosen else {
                last_error = Some("answer leaks into every prompt boilerplate form".into());
                continue;
            };
            // Ambiguity: rendered candidate ideals pairwise distinct.
            let mut rendered: Vec<(Drawing, String)> = vec![(ideal.clone(), answer.clone())];
            let mut ambiguous: Option<(String, String)> = None;
            for text in &cand_texts {
                if *text == answer {
                    continue;
                }
                let cp = parts_for(text, &candidate_parts_map);
                let cand_ideal = match render(
                    text,
                    cp.as_deref(),
                    width,
                    height,
                    scale,
                    &internal_symbol,
                    internal_dot.as_deref(),
                    color,
                    connect,
                    max_width_px,
                    Some(offset),
                ) {
                    Ok((d, _, _)) => d,
                    Err(_) => {
                        render(
                            text,
                            cp.as_deref(),
                            width,
                            height,
                            scale,
                            &internal_symbol,
                            internal_dot.as_deref(),
                            color,
                            connect,
                            max_width_px,
                            None,
                        )
                        .map_err(CustomSpecError::single)?
                        .0
                    }
                };
                if let Some((_, prev)) = rendered.iter().find(|(d, _)| *d == cand_ideal) {
                    ambiguous = Some((prev.clone(), text.clone()));
                    break;
                }
                rendered.push((cand_ideal, text.clone()));
            }
            if let Some((a, b)) = ambiguous {
                return Err(CustomSpecError::single(format!(
                    "ambiguous encoding: {} and {} encode to the identical drawing in this grid; change the answer, candidates, symbol/dot_symbol, or grid",
                    py_repr_str(&a),
                    py_repr_str(&b)
                )));
            }
            return finish_task(FinishArgs {
                norm: &norm,
                question: &question,
                answer: &answer,
                answer_type: &answer_type,
                parts: parts.clone(),
                symbol: &symbol,
                prompt_dot,
                internal_symbol: &internal_symbol,
                internal_dot: internal_dot.clone(),
                color,
                scale,
                width,
                height,
                ideal,
                bbox,
                part_boxes,
                prompt,
                style,
                cand_texts: cand_texts.clone(),
                candidate_parts_map: candidate_parts_map.clone(),
                max_width_px,
                public_count,
                allow_leak,
                connect,
                certify,
            });
        }
    }
    let mut hint = String::new();
    if answer_type == "number"
        || parts
            .as_ref()
            .is_some_and(|p| p.iter().any(|x| x.answer_type == "number"))
    {
        hint = " A numeric answer coinciding with the grid size, bounding box, or filled count leaks through the prompt metadata: change width/height/scale, or set public_count=false if the filled count is the coincidence.".into();
    }
    Err(CustomSpecError::single(format!(
        "cannot build a leak-free prompt: {}.{hint}",
        last_error.unwrap_or_default()
    )))
}

struct FinishArgs<'a> {
    norm: &'a CustomSpec,
    question: &'a str,
    answer: &'a str,
    answer_type: &'a str,
    parts: Option<Vec<CustomPart>>,
    symbol: &'a str,
    prompt_dot: Option<String>,
    internal_symbol: &'a str,
    internal_dot: Option<String>,
    color: &'a str,
    scale: i64,
    width: i64,
    height: i64,
    ideal: Drawing,
    bbox: BBox,
    part_boxes: Vec<BBox>,
    prompt: String,
    style: String,
    cand_texts: Vec<String>,
    candidate_parts_map: Vec<(String, Option<Vec<CustomPart>>)>,
    max_width_px: Option<i64>,
    public_count: bool,
    allow_leak: bool,
    connect: bool,
    certify: bool,
}

fn finish_task(kw: FinishArgs) -> Result<CustomTask, CustomSpecError> {
    let (width, height, scale) = (kw.width, kw.height, kw.scale);
    let rules = semantic_private_rules(&kw.ideal, kw.color);
    let mut symbol_set: BTreeSet<String> = BTreeSet::new();
    symbol_set.insert(kw.internal_symbol.to_string());
    if let (Some(d), Some(_)) = (&kw.internal_dot, &kw.prompt_dot) {
        symbol_set.insert(d.clone());
    }
    let symbols: Vec<String> = symbol_set.into_iter().collect();
    let mut unique = false;
    let mut method = "custom-construction".to_string();
    let mut detail = "ideal correct by construction from the supplied known answer; semantic uniqueness by caller-asserted single correct answer + injective glyph composition on normalized answers (ambiguous encodings rejected at input); private constraints pin the ideal; public conditions alone do not (see engine/custom.py)".to_string();
    if kw.allow_leak {
        detail += "; WARNING answer allowed in question (allow_answer_in_question=true): recognition, not recall/reasoning, weaker measurement";
    }
    if kw.certify {
        let t0 = Instant::now();
        let result = prove_unique(
            &rules,
            &kw.ideal,
            width as usize,
            height as usize,
            &[kw.color.to_string()],
            &symbols,
            true,
        );
        if result.status == "proven" {
            unique = true;
            method = "propagation(private-constraints)".to_string();
            detail += &format!(
                "; prove_unique certified in {:.2}s",
                t0.elapsed().as_secs_f64()
            );
        } else {
            detail += &format!(
                "; prove_unique status={} (not certified at this size)",
                result.status
            );
        }
    }
    let canonical = canonical_spec_json(kw.norm);
    let digest = sha256_hex(canonical.as_bytes());
    let seed = u64::from_str_radix(&digest[..8], 16).unwrap() % 1_000_000_000;
    let mut task = Task::new(
        format!("custom-{}", &digest[..12]),
        seed,
        width as usize,
        height as usize,
        "irregular",
        "constrained",
        symbols,
        vec![kw.color.to_string()],
        rules,
        kw.ideal,
    );
    task.description = format!(
        "CUSTOM {} answer={} scale={scale} bbox=({}, {}, {}, {})",
        kw.answer_type,
        py_repr_str(kw.answer),
        kw.bbox.0,
        kw.bbox.1,
        kw.bbox.2,
        kw.bbox.3
    );
    task.prompt = kw.prompt;
    task.unique = unique;
    task.uniqueness_method = method;
    task.uniqueness_detail = detail;
    task.position_rule_fraction = 0.0;
    task.global_only_unique = unique;
    let task_obj = CustomTask {
        task,
        kind: "custom".into(),
        question: kw.question.to_string(),
        answer_text: kw.answer.to_string(),
        candidates: kw.cand_texts,
        symbol: kw.symbol.to_string(),
        dot_symbol: kw.prompt_dot.clone(),
        color: kw.color.to_string(),
        scale,
        bbox: kw.bbox,
        public_count: kw.public_count,
        internal_symbol: kw.internal_symbol.to_string(),
        internal_dot: if kw.prompt_dot.is_some() {
            kw.internal_dot.clone()
        } else {
            None
        },
        spec: kw.norm.clone(),
        answer_type: kw.answer_type.to_string(),
        parts: kw.parts,
        connect: kw.connect,
        leak_allowed: kw.allow_leak,
        prompt_style: kw.style,
        part_bboxes: kw.part_boxes,
        candidate_parts: kw.candidate_parts_map,
        max_width_px: kw.max_width_px,
    };
    let leaks = custom_leak_check(&task_obj);
    if !leaks.is_empty() && !kw.allow_leak {
        return Err(CustomSpecError::single(format!(
            "generated prompt leaks: {}",
            py_repr_str_list(&leaks)
        )));
    }
    if leaks.iter().any(|l| l.contains("ideal row")) {
        return Err(CustomSpecError::single(format!(
            "generated prompt leaks: {}",
            py_repr_str_list(&leaks)
        )));
    }
    Ok(task_obj)
}

/// Build a finite custom test (list of specs) jointly; duplicate
/// questions with different answers are rejected.
pub fn generate_custom_tasks(
    specs: &[JsonValue],
    certify: bool,
) -> Result<Vec<CustomTask>, CustomSpecError> {
    let mut tasks = Vec::new();
    for s in specs {
        tasks.push(generate_custom_task(s, certify, 2)?);
    }
    let mut seen: Vec<(String, String)> = Vec::new();
    for task in &tasks {
        if let Some((_, prev)) = seen.iter().find(|(q, _)| *q == task.question) {
            if *prev != task.answer_text {
                return Err(CustomSpecError::single(format!(
                    "question {} appears with two different answers in one test",
                    py_repr_str(&task.question)
                )));
            }
        }
        seen.push((task.question.clone(), task.answer_text.clone()));
    }
    Ok(tasks)
}

/// Load a JSON file: one spec object, a list of specs, or
/// `{"items": [spec, ...]}`. Always returns a list.
pub fn load_custom_tasks(
    path: &std::path::Path,
    certify: bool,
) -> Result<Vec<CustomTask>, CustomSpecError> {
    let text = std::fs::read_to_string(path).map_err(|e| CustomSpecError::single(e.to_string()))?;
    let data = JsonValue::parse(&text)
        .map_err(|e| CustomSpecError::single(format!("invalid JSON: {e}")))?;
    let items = match &data {
        JsonValue::Obj(pairs) if pairs.len() == 1 && pairs[0].0 == "items" => match &pairs[0].1 {
            JsonValue::Arr(a) => a.clone(),
            _ => return Err(CustomSpecError::single(
                "custom file must contain a spec object, a list of specs, or {\"items\": [...]}",
            )),
        },
        JsonValue::Obj(_) => vec![data.clone()],
        JsonValue::Arr(a) => a.clone(),
        _ => {
            return Err(CustomSpecError::single(
                "custom file must contain a spec object, a list of specs, or {\"items\": [...]}",
            ))
        }
    };
    generate_custom_tasks(&items, certify)
}

/// Load a JSON file containing exactly one spec object.
pub fn load_custom_task(
    path: &std::path::Path,
    certify: bool,
) -> Result<CustomTask, CustomSpecError> {
    let text = std::fs::read_to_string(path).map_err(|e| CustomSpecError::single(e.to_string()))?;
    let data = JsonValue::parse(&text)
        .map_err(|e| CustomSpecError::single(format!("invalid JSON: {e}")))?;
    match &data {
        JsonValue::Obj(pairs)
            if !(pairs.len() == 1 && pairs[0].0 == "items") =>
        {
            generate_custom_task(&data, certify, 2)
        }
        _ => Err(CustomSpecError::single(
            "custom file must contain exactly one spec object (use load_custom_tasks for a test file)",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spec(json: &str) -> JsonValue {
        JsonValue::parse(json).unwrap()
    }

    #[test]
    fn glyph_table_distinct() {
        let mut seen: Vec<&[&str]> = Vec::new();
        for ch in custom_glyph_chars() {
            let rows = custom_glyph_rows(ch).unwrap();
            assert!(rows.iter().all(|r| r.len() == rows[0].len()), "{ch}");
            assert!(!seen.contains(&rows), "duplicate glyph {ch}");
            seen.push(rows);
        }
    }

    #[test]
    fn sha256_known() {
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }

    #[test]
    fn number_task_and_verify() {
        let t = generate_custom_task(
            &spec(
                r#"{"question":"What is six times seven?","answer":"42","answer_type":"number"}"#,
            ),
            true,
            2,
        )
        .unwrap();
        assert!(t.task.unique);
        assert_eq!(custom_leak_check(&t), Vec::<String>::new());
        let ideal = t.ideal_plain_rows().join("\n");
        let r = t.verify_custom_answer(&ideal);
        assert_eq!(r.classification, "correct-perfect");
        assert_eq!(r.verdict, 1.0);
        // Normalization: 042 -> 42 same task id.
        let t2 = generate_custom_task(
            &spec(
                r#"{"question":"What is six times seven?","answer":"042","answer_type":"number"}"#,
            ),
            false,
            2,
        )
        .unwrap();
        assert_eq!(t.task.task_id, t2.task.task_id);
        assert!(!t2.task.unique); // certify=false never claims unique
    }

    #[test]
    fn leak_and_ambiguity_rejected() {
        let e = generate_custom_task(
            &spec(r#"{"question":"Is the answer HELLO?","answer":"hello","answer_type":"word"}"#),
            true,
            2,
        )
        .unwrap_err();
        assert!(e.errors.iter().any(|x| x.contains("leaks")), "{e}");
        let e = generate_custom_task(
            &spec(r#"{"question":"Pick one","answer":"42","answer_type":"number","candidates":["042"]}"#),
            true,
            2,
        )
        .unwrap_err();
        assert!(e.errors.iter().any(|x| x.contains("duplicates")), "{e}");
    }

    #[test]
    fn multi_part_joint() {
        let t = generate_custom_task(
            &spec(r#"{"question":"Name and count?","parts":[{"answer":"STAR","answer_type":"word"},{"answer":"7","answer_type":"number","relation":"below"}],"connect":true,"scale":1}"#),
            true,
            2,
        )
        .unwrap();
        assert_eq!(t.part_bboxes.len(), 2);
        assert!(t.prompt().contains("connector"), "{}", t.prompt());
        assert!(t.prompt().contains("exactly these cells"), "{}", t.prompt());
        let ideal = t.ideal_plain_rows().join("\n");
        let r = t.verify_custom_answer(&ideal);
        assert_eq!(r.verdict, 1.0);
        assert!(r.parts.iter().all(|p| p.exact));
        // Mutant in part 0 only: joint verdict 0, part 1 exact.
        let mut rows: Vec<Vec<char>> = t
            .ideal_plain_rows()
            .iter()
            .map(|r| r.chars().collect())
            .collect();
        'outer: for row in rows.iter_mut() {
            for cell in row.iter_mut() {
                if *cell != '.' {
                    *cell = '.';
                    break 'outer;
                }
            }
        }
        let mutant: Vec<String> = rows.iter().map(|r| r.iter().collect()).collect();
        let r = t.verify_custom_answer(&mutant.join("\n"));
        assert_eq!(r.verdict, 0.0);
        assert!(!r.parts[0].exact);
    }

    #[test]
    fn prompt_dot_promised_only_when_answer_has_dot_ink() {
        // Dotted candidate, undotted answer: no dot promise, even
        // though the stored dot_symbol stays candidate-based.
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"سلام\",\"answer_type\":\"word\",\"candidates\":[\"كتاب\",\"نور\"],\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        assert_eq!(t.dot_symbol.as_deref(), Some("-"));
        assert!(!t.prompt().contains("for dots"), "{}", t.prompt());
        assert!(
            t.prompt()
                .contains("There are no dot cells in this drawing."),
            "{}",
            t.prompt()
        );
        assert!(t.prompt().contains("composition block"), "{}", t.prompt());
        assert!(t.prompt().contains("ink need not touch"), "{}", t.prompt());
        assert!(
            !t.prompt().contains("bounding box is exactly"),
            "{}",
            t.prompt()
        );
        assert!(t.prompt().contains("right to left"), "{}", t.prompt());
        assert!(t.prompt().contains("isolated forms"), "{}", t.prompt());
        assert!(t.prompt().contains("scale factor is one"), "{}", t.prompt());
        // Dotted answer: dot symbol promised.
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"كتاب\",\"answer_type\":\"word\",\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        assert!(t.prompt().contains("for dots"), "{}", t.prompt());
        assert!(!t.prompt().contains("no dot cells"), "{}", t.prompt());
    }

    #[test]
    fn spelled_conventions_do_not_leak_or_fall_back() {
        // Answer equals the scale factor; spelled-out conventions
        // must not trip the boilerplate leak check.
        let t = generate_custom_task(
            &spec(r#"{"question":"What is one plus one?","answer":"2","answer_type":"number","scale":2}"#),
            false,
            2,
        )
        .unwrap();
        assert_eq!(t.prompt_style, "clear");
        assert!(
            t.prompt().contains("the scale factor is two"),
            "{}",
            t.prompt()
        );
        // Compact fallback states conventions as tokens, no dot.
        let t = generate_custom_task(
            &spec(r#"{"question":"Q?","answer":"SYMBOL","answer_type":"word"}"#),
            false,
            2,
        )
        .unwrap();
        assert_eq!(t.prompt_style, "compact");
        assert!(t.prompt().contains("CBLOCK SC=two"), "{}", t.prompt());
        assert!(t.prompt().contains("NODOT"), "{}", t.prompt());
        assert!(!t.prompt().contains("DOT="), "{}", t.prompt());
    }

    #[test]
    fn parts_placement_conventions_stated() {
        let t = generate_custom_task(
            &spec(r#"{"question":"Name and count?","parts":[{"answer":"STAR","answer_type":"word"},{"answer":"7","answer_type":"number","relation":"below"}],"scale":1}"#),
            false,
            2,
        )
        .unwrap();
        assert!(
            t.prompt()
                .contains("exactly two blank base-pixel rows or columns"),
            "{}",
            t.prompt()
        );
        assert!(
            t.prompt().contains("shares its left edge"),
            "{}",
            t.prompt()
        );
    }

    #[test]
    fn arabic_word() {
        let t = generate_custom_task(
            &spec("{\"question\":\"What is the Arabic word for peace?\",\"answer\":\"سلام\",\"answer_type\":\"word\",\"scale\":1}"),
            true,
            2,
        )
        .unwrap();
        assert!(t.task.unique);
        let ideal = t.ideal_plain_rows().join("\n");
        assert_eq!(t.verify_custom_answer(&ideal).verdict, 1.0);
    }

    fn replace_first(text: &str, from: char, to: char) -> String {
        let mut done = false;
        text.chars()
            .map(|c| {
                if c == from && !done {
                    done = true;
                    to
                } else {
                    c
                }
            })
            .collect()
    }

    fn mismatches(result: &SemanticResult) -> usize {
        result.write.content_cells_total - result.write.content_cells_matching
    }

    #[test]
    fn no_dot_answer_dot_symbol_is_form_and_content_error() {
        // Adversarial (2026-12-20 sibling verify fix): undotted
        // answer, dotted candidate, so '-' stays stored as
        // dot_symbol while the prompt promises only '+' and says
        // there are no dot cells. Before the fix a '-' cell was
        // accepted as an allowed symbol (no form issue, full form
        // score); it already lost the verdict and counted as a
        // content mismatch, but acceptance contradicted the
        // prompt. Now it must be both form and content error.
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"سلام\",\"answer_type\":\"word\",\"candidates\":[\"كتاب\",\"نور\"],\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        assert_eq!(t.symbol, "+");
        assert_eq!(t.dot_symbol.as_deref(), Some("-"));
        assert!(t.prompt().contains("There are no dot cells"));
        let ideal = t.ideal_plain_rows().join("\n");
        assert!(ideal.contains('+') && !ideal.contains('-'));

        // Exact ideal still passes cleanly.
        let result = t.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);
        assert_eq!(t.verify_custom_answer(&ideal).verdict, 1.0);

        // One body cell drawn with the dot symbol.
        let answer = replace_first(&ideal, '+', '-');
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(result.write.result, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 1, "content error counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(
            result.form_issues[0].contains("symbol '-' not allowed"),
            "{:?}",
            result.form_issues
        );
        assert!(result.write.form_score < 1.0);
        assert_eq!(t.verify_custom_answer(&answer).verdict, 0.0);

        // Dot symbol as extra ink on background: kept in the
        // drawing, so the extra ink counts as content error too
        // (kept in the drawing, like a wholly unknown symbol).
        let answer = replace_first(&ideal, '.', '-');
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 1, "extra ink counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol '-' not allowed"));

        // Every body cell drawn with the dot symbol.
        let body_cells = ideal.matches('+').count();
        assert!(body_cells > 1);
        let answer = ideal.replace('+', "-");
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), body_cells);
        assert_eq!(result.form_issues.len(), body_cells);

        // Hand-mutated stored fields: dot symbol configured but
        // no internal dot token. Still form + content error,
        // never a pass.
        let mut mutated = t.clone();
        mutated.internal_dot = None;
        let answer = replace_first(&ideal, '.', '-');
        let result = mutated.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
    }

    #[test]
    fn dotted_answer_passes_and_dot_equals_body_never_passes() {
        // Symmetric case: the answer really has dot ink, so '-'
        // is promised and the exact ideal passes; confusing body
        // and dot symbols is a pure content error (both symbols
        // allowed, no form issue) and must never verdict-pass.
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"كتاب\",\"answer_type\":\"word\",\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        assert!(t.prompt().contains("for dots"));
        let ideal = t.ideal_plain_rows().join("\n");
        assert!(ideal.contains('+') && ideal.contains('-'));
        let result = t.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);

        for (from, to) in [('-', '+'), ('+', '-'), ('.', '-')] {
            let answer = replace_first(&ideal, from, to);
            let result = t.verify_semantic_answer(&answer);
            assert_eq!(result.write.verdict, 0.0, "{from}->{to}");
            assert_ne!(result.classification, "correct-perfect");
            assert_eq!(mismatches(&result), 1, "{from}->{to}");
            assert!(
                result.form_issues.is_empty(),
                "{from}->{to}: {:?}",
                result.form_issues
            );
        }

        // Full body/dot swap: every filled cell mismatches.
        let filled = ideal.matches(['+', '-']).count();
        let answer: String = ideal
            .chars()
            .map(|c| match c {
                '+' => '-',
                '-' => '+',
                other => other,
            })
            .collect();
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), filled);
        assert!(result.form_issues.is_empty());

        // Multi-part answer where only one part has dots: custom
        // has ONE symbol pair for the whole composition and the
        // prompt promises the dot symbol globally, so the exact
        // ideal passes and a dot cell in the undotted part is a
        // pure content error (unlike compositional, whose prompt
        // promises per part).
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"parts\":[{\"answer\":\"كتاب\",\"answer_type\":\"word\"},{\"answer\":\"سلام\",\"answer_type\":\"word\",\"relation\":\"below\"}],\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        assert!(t.prompt().contains("for dots"), "{}", t.prompt());
        let ideal = t.ideal_plain_rows().join("\n");
        assert!(ideal.contains('-'));
        assert_eq!(t.verify_custom_answer(&ideal).verdict, 1.0);
        let (x0, y0, x1, y1) = t.part_bboxes[1];
        let mut rows: Vec<Vec<char>> = t
            .ideal_plain_rows()
            .iter()
            .map(|r| r.chars().collect())
            .collect();
        let mut done = false;
        for y in y0..=y1 {
            for x in x0..=x1 {
                if !done && rows[y as usize][x as usize] == '+' {
                    rows[y as usize][x as usize] = '-';
                    done = true;
                }
            }
        }
        assert!(done);
        let answer: Vec<String> = rows.iter().map(|r| r.iter().collect()).collect();
        let result = t.verify_semantic_answer(&answer.join("\n"));
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 1);
        assert!(result.form_issues.is_empty(), "{:?}", result.form_issues);

        // Dot symbol == body symbol: generation rejects it.
        let e = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"كتاب\",\"answer_type\":\"word\",\"symbol\":\"+\",\"dot_symbol\":\"+\",\"scale\":1}"),
            false,
            2,
        )
        .unwrap_err();
        assert!(e.errors.iter().any(|x| x.contains("must differ")), "{e}");
        // Hand-mutated to dot == body on a dotted task: the
        // all-body-symbol rendering of the ideal must not pass;
        // every dot cell is a content mismatch.
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"كتاب\",\"answer_type\":\"word\",\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        let dot_cells = t.ideal_plain_rows().join("\n").matches('-').count();
        assert!(dot_cells > 0);
        let mut mutated = t.clone();
        mutated.dot_symbol = Some(mutated.symbol.clone());
        let answer = mutated.ideal_plain_rows().join("\n");
        assert!(!answer.contains('-'));
        let result = mutated.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), dot_cells);
        // On a no-dot task dot == body is just the body symbol:
        // the exact ideal still passes (merged equivalence).
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"سلام\",\"answer_type\":\"word\",\"candidates\":[\"كتاب\",\"نور\"],\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        let mut mutated = t.clone();
        mutated.dot_symbol = Some(mutated.symbol.clone());
        let ideal = mutated.ideal_plain_rows().join("\n");
        assert_eq!(mutated.verify_semantic_answer(&ideal).write.verdict, 1.0);

        // Hand-mutated internal dot token == internal body token
        // on a dotted task: the distinct plain dot symbol is no
        // longer promised, so each dot cell is a form issue and
        // the verdict cannot pass through this path.
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"كتاب\",\"answer_type\":\"word\",\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        let ideal = t.ideal_plain_rows().join("\n");
        let dot_cells = ideal.matches('-').count();
        let mut mutated = t.clone();
        mutated.internal_dot = Some(mutated.internal_symbol.clone());
        let result = mutated.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(result.form_issues.len(), dot_cells);
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        // Adversarial (2026-12-20 unknown-symbol residual,
        // mirroring semantic.rs): a wholly unknown symbol (neither
        // body '+' nor configured dot '-') was dropped from the
        // drawing with a form issue, so extra unknown ink on
        // background counted as content error 0 (verdict was
        // already 0). Now the cell is kept under a sentinel token
        // distinct from both internal tokens: exactly one content
        // mismatch plus one form issue per unknown cell, whether
        // it is extra ink or replaces ideal ink. Tightening only.
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"سلام\",\"answer_type\":\"word\",\"candidates\":[\"كتاب\",\"نور\"],\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        assert_eq!(t.symbol, "+");
        assert_eq!(t.dot_symbol.as_deref(), Some("-"));
        let ideal = t.ideal_plain_rows().join("\n");
        let body_cells = ideal.matches('+').count();
        let background_cells = ideal.matches('.').count();
        assert!(body_cells > 1 && background_cells > body_cells);

        // Exact ideal still passes cleanly.
        let result = t.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);

        // One unknown cell as extra ink on background: counted,
        // exactly like allowed-symbol extra ink in content.
        let answer = replace_first(&ideal, '.', 'X');
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(result.write.result, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 1, "extra unknown ink counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(
            result.form_issues[0].contains("symbol 'X' not allowed"),
            "{:?}",
            result.form_issues
        );
        assert_eq!(result.decode_distance, Some(1));
        assert!(result.write.form_score < 1.0);
        assert_eq!(t.verify_custom_answer(&answer).verdict, 0.0);
        let allowed_extra = t.verify_semantic_answer(&replace_first(&ideal, '.', '+'));
        assert!(allowed_extra.form_issues.is_empty());
        assert_eq!(
            mismatches(&result),
            mismatches(&allowed_extra),
            "unknown extra ink costs the same content as allowed extra ink"
        );

        // One unknown cell replacing body ink: was already one
        // content mismatch (dropped cell read as empty), stays
        // exactly one, never two.
        let answer = replace_first(&ideal, '+', 'X');
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol 'X' not allowed"));

        // Extra plus replacement together: two of each.
        let answer = replace_first(&replace_first(&ideal, '.', 'X'), '+', 'X');
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 2);
        assert_eq!(result.form_issues.len(), 2);

        // Unknown ink on every background cell: every such cell
        // mismatches (before the fix this read as content error
        // 0 with the exact body ink present).
        let answer = ideal.replace('.', "X");
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(result.write.result, 0.0);
        assert_eq!(mismatches(&result), background_cells);
        assert_eq!(result.form_issues.len(), background_cells);
        assert_eq!(result.classification, "undecodable");
        assert!(!result.semantic_correct);

        // Every body cell unknown: every filled cell mismatches.
        let answer = ideal.replace('+', "X");
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), body_cells);
        assert_eq!(result.form_issues.len(), body_cells);

        // Unknown characters that are not valid engine tokens
        // (space, tab, delimiters, alias letters) behave the
        // same as extra ink and as substitution.
        for ch in [' ', '\t', ',', ':', ';', '|', 'e', 'q'] {
            for from in ['.', '+'] {
                let answer = replace_first(&ideal, from, ch);
                let result = t.verify_semantic_answer(&answer);
                assert_eq!(result.write.verdict, 0.0, "{ch:?} over {from}");
                assert_eq!(mismatches(&result), 1, "{ch:?} over {from}");
                assert_eq!(result.form_issues.len(), 1, "{ch:?} over {from}");
            }
        }

        // Dotted answer: unknown replacing a dot cell, replacing
        // a body cell, and as extra ink are each one content
        // mismatch plus one form issue; exact ideal passes.
        let t = generate_custom_task(
            &spec("{\"question\":\"Q?\",\"answer\":\"كتاب\",\"answer_type\":\"word\",\"scale\":1}"),
            false,
            2,
        )
        .unwrap();
        let ideal = t.ideal_plain_rows().join("\n");
        assert!(ideal.contains('+') && ideal.contains('-'));
        let result = t.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);
        for from in ['-', '+', '.'] {
            let answer = replace_first(&ideal, from, 'X');
            let result = t.verify_semantic_answer(&answer);
            assert_eq!(result.write.verdict, 0.0, "X over {from}");
            assert_ne!(result.classification, "correct-perfect");
            assert_eq!(mismatches(&result), 1, "X over {from}");
            assert_eq!(result.form_issues.len(), 1, "X over {from}");
            assert!(result.form_issues[0].contains("symbol 'X' not allowed"));
        }
        // Unknown ink on every background cell of the dotted task.
        let background_cells = ideal.matches('.').count();
        let answer = ideal.replace('.', "X");
        let result = t.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), background_cells);
        assert_eq!(result.form_issues.len(), background_cells);
    }

    #[test]
    fn malformed_json_compose_and_corrupt_verify_are_clean() {
        // 2026-12-20 audit: deep nesting, leading zeros and
        // lone surrogates are clean JSON errors.
        assert!(JsonValue::parse(&"[".repeat(100_000)).is_err());
        assert!(generate_custom_task_json(
            "{\"question\":\"Q?\",\"answer\":\"42\",\"answer_type\":\"number\",\"width\":040,\"height\":20}",
            false, 2).is_err());
        assert!(JsonValue::parse("{\"question\":\"bad \\ud800 q\"}").is_err());
        assert!(JsonValue::parse("{\"question\":\"bad \\udc00 q\"}").is_err());
        // compose_custom_text: inkless/unsupported/huge inputs
        // are errors, never glyph-table panics or giant loops.
        assert!(compose_custom_text(" ", 1, None).is_err());
        assert!(compose_custom_text("abc", 1, None).is_err());
        assert!(compose_custom_text("HELLO WORLD", 1, Some(-5)).is_err());
        assert!(compose_custom_text("I", 1000, None).is_err());
        assert!(compose_custom_text("HELLO", 1, None).is_ok());
        // Padding overflow and over-long numbers are rejected.
        assert!(generate_custom_task_json(
            "{\"question\":\"Q?\",\"answer\":\"42\",\"answer_type\":\"number\"}",
            false,
            i64::MAX
        )
        .is_err());
        let big = format!(
            "{{\"question\":\"Big?\",\"answer\":\"{}\",\"answer_type\":\"number\"}}",
            "1".repeat(600)
        );
        assert!(generate_custom_task_json(&big, false, 2).is_err());
        // Parts chaining back over a dotted part with body ink
        // cannot satisfy both prompt statements: rejected.
        assert!(generate_custom_task_json(
            "{\"question\":\"Parts?\",\"parts\":[{\"answer\":\"ت\",\"answer_type\":\"letter\"},{\"answer\":\"A\",\"answer_type\":\"letter\",\"relation\":\"right\"},{\"answer\":\"EEE\",\"answer_type\":\"word\",\"relation\":\"left\"}]}",
            false, 2).is_err());
        // Hand-mutated bbox/colour/ideal/dims score, no panic;
        // empty ideal never classifies correct-perfect.
        let mut t = generate_custom_task_json(
            "{\"question\":\"Q?\",\"answer\":\"42\",\"answer_type\":\"number\"}",
            false,
            2,
        )
        .unwrap();
        let ideal = t.ideal_plain_rows().join("\n");
        assert!(t.candidate_ideal(" ").is_err());
        assert!(t.candidate_ideal("abc").is_err());
        t.part_bboxes = vec![(0, 0, 9999, 9999)];
        assert!(!t.verify_custom_answer(&ideal).parts[0].exact);
        t.color = "bad color!".into();
        assert_eq!(t.verify_custom_answer(&ideal).verdict, 0.0);
        t.color = "red".into();
        for row in t.task.ideal.cells.iter_mut() {
            for cell in row.iter_mut() {
                *cell = None;
            }
        }
        let blank = vec![".".repeat(t.task.width); t.task.height].join("\n");
        let result = t.verify_custom_answer(&blank);
        assert_eq!(result.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        t.task.width = 0;
        t.task.height = 0;
        assert_eq!(t.verify_custom_answer("").verdict, 0.0);
    }

    fn nested_fnv(s: &str) -> (usize, u64) {
        let mut h: u64 = 14695981039346656037;
        for b in s.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(1099511628211);
        }
        (s.len(), h)
    }

    fn nested_bare(s: &str) -> usize {
        s.matches("NaN").count() + s.matches("inf").count()
    }

    #[test]
    fn nested_json_nan_custom_corrupt_floats() {
        for v in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 1e308, -1e308] {
            let mut w = WriteResult {
                result: 0.5,
                all_satisfied: false,
                test_a: Some(100.0),
                test_b: None,
                rule_results: Vec::new(),
                form_issues: vec!["gap".to_string()],
                n_filled: 3,
                reference_size: 4,
                verdict: 0.0,
                rules_satisfied: 1,
                rules_total: 2,
                contentful_rules_satisfied: 1,
                cells_matching: 5,
                cells_total: 6,
                content_score: 0.75,
                content_cells_matching: 3,
                content_cells_total: 4,
                form_score: 0.25,
                form_issue_count: 1,
            };
            w.result = v;
            w.verdict = v;
            w.test_a = Some(v);
            w.test_b = Some(v);
            w.content_score = v;
            w.form_score = v;
            let result = CustomResult {
                classification: "gap".to_string(),
                verdict: v,
                semantic_correct: false,
                decoded_text: Some("hi".to_string()),
                decode_distance: Some(0),
                parts: vec![CustomPartDiagnostic {
                    part: 0,
                    bbox: (0, 0, 1, 1),
                    exact: false,
                    cells_matching: 5,
                    cells_total: 6,
                }],
                write: w,
            };
            let json = result.to_json();
            eprintln!(
                "custom v={v} bare={} nulls={}",
                nested_bare(&json),
                json.matches("null").count()
            );
            assert_eq!(nested_bare(&json), 0, "{json}");
            // Own verdict + 8 nested write.
            assert_eq!(
                json.matches("null").count(),
                if v.is_finite() { 0 } else { 9 },
                "{json}"
            );
        }
    }

    #[test]
    fn nested_json_valid_fingerprint() {
        let result = CustomResult {
            classification: "gap".to_string(),
            verdict: 1.0,
            semantic_correct: true,
            decoded_text: Some("hi".to_string()),
            decode_distance: Some(0),
            parts: vec![CustomPartDiagnostic {
                part: 0,
                bbox: (0, 0, 1, 1),
                exact: true,
                cells_matching: 6,
                cells_total: 6,
            }],
            write: WriteResult {
                result: 0.5,
                all_satisfied: false,
                test_a: Some(100.0),
                test_b: None,
                rule_results: Vec::new(),
                form_issues: vec!["gap".to_string()],
                n_filled: 3,
                reference_size: 4,
                verdict: 0.0,
                rules_satisfied: 1,
                rules_total: 2,
                contentful_rules_satisfied: 1,
                cells_matching: 5,
                cells_total: 6,
                content_score: 0.75,
                content_cells_matching: 3,
                content_cells_total: 4,
                form_score: 0.25,
                form_issue_count: 1,
            },
        };
        let json = result.to_json();
        assert_eq!(
            nested_fnv(&json),
            (762, 0x59c94d85ecf65779),
            "actual fingerprint for {json}"
        );
    }
}
