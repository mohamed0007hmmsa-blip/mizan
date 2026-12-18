//! Python/JSON string helpers shared by every crate.
//!
//! These lived in the old single crate's `lib.rs` root as
//! `crate::json_str` etc. They are core vocabulary (every
//! layer formats evidence strings and JSON the Python way),
//! so they live in `engine-core` and are re-exported at its
//! root: `engine_core::json_str`, `engine_core::py_repr_str`,
//! ... The `py_*` helpers were `pub(crate)` before the split;
//! across crates they must be `pub`, but they are engine
//! internals, not a stable public API.

/// Escape a string for inclusion inside a JSON string literal.
pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

/// A JSON string literal (quoted, escaped) for `s`.
pub fn json_str(s: &str) -> String {
    format!("\"{}\"", json_escape(s))
}

/// Python `repr()` of a string, for evidence/issue strings that must
/// match the Python engine byte for byte (single quotes unless the
/// string contains a single quote and no double quote).
pub fn py_repr_str(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(s.len() + 2);
    out.push(quote);
    for ch in s.chars() {
        match ch {
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || (c as u32) == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Python `repr()` of a list of strings: `['red', 'blue']`.
pub fn py_repr_str_list(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| py_repr_str(s)).collect();
    format!("[{}]", inner.join(", "))
}

/// Python `str.splitlines()`: splits on \n, \r, \r\n and the other
/// Unicode line boundaries Python recognises; a trailing boundary
/// does not produce a final empty line.
pub fn py_splitlines(text: &str) -> Vec<String> {
    let mut lines: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut chars = text.chars().peekable();
    let mut last_was_boundary = false;
    while let Some(ch) = chars.next() {
        match ch {
            '\n' | '\u{b}' | '\u{c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}'
            | '\u{2029}' => {
                lines.push(std::mem::take(&mut cur));
                last_was_boundary = true;
            }
            '\r' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                lines.push(std::mem::take(&mut cur));
                last_was_boundary = true;
            }
            c => {
                cur.push(c);
                last_was_boundary = false;
            }
        }
    }
    if !cur.is_empty() || (text.is_empty() && lines.is_empty()) {
        if !text.is_empty() {
            lines.push(cur);
        }
    } else if !last_was_boundary && !cur.is_empty() {
        lines.push(cur);
    }
    lines
}
