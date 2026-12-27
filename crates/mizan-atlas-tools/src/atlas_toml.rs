//! TOML parser for the Atlas graph builder (next31).
//!
//! Why a second parser beside `crate::toml`: the next30 parser
//! keeps only the first component of a dotted table header, so
//! `[workspace.dependencies]` lands directly under `workspace`
//! and `[target.'cfg(..)'.dependencies]` loses its nesting.
//! The graph builder reads Cargo manifests, where that nesting
//! is the data (workspace-inherited and target dependencies),
//! so this module implements dotted headers, array tables,
//! dotted keys, inline tables, arrays, basic/literal strings
//! (single + multiline), bool/int/float/datetime values, with
//! document order preserved (Python `tomllib` dict order).
//!
//! Declared differences from `tomllib`: parse-error strings are
//! not tomllib's; integers beyond i64 are an error (tomllib
//! accepts big ints); some invalid documents tomllib rejects
//! (e.g. defining a table both by dotted key and by header in
//! a few orders) may be accepted. Values and ordering for
//! valid documents match.

use crate::toml::TomlValue;

pub fn parse(src: &str) -> Result<Vec<(String, TomlValue)>, String> {
    let mut p = Parser {
        chars: src.chars().collect(),
        pos: 0,
    };
    p.document()
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

type Table = Vec<(String, TomlValue)>;

fn table_get_mut<'a>(table: &'a mut Table, key: &str) -> Option<&'a mut TomlValue> {
    table.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v)
}

/// Navigate/create nested tables along `path`; returns the table.
fn navigate<'a>(mut table: &'a mut Table, path: &[String]) -> Result<&'a mut Table, String> {
    for key in path {
        if table_get_mut(table, key).is_none() {
            table.push((key.clone(), TomlValue::Table(Vec::new())));
        }
        let v = table_get_mut(table, key).unwrap();
        table = match v {
            TomlValue::Table(inner) => inner,
            // [a] after [[a]]-style array of tables: last element.
            TomlValue::List(items) => match items.last_mut() {
                Some(TomlValue::Table(inner)) => inner,
                _ => return Err(format!("key {key:?} is not a table")),
            },
            _ => return Err(format!("key {key:?} is not a table")),
        };
    }
    Ok(table)
}

fn insert_path(table: &mut Table, path: &[String], val: TomlValue) -> Result<(), String> {
    let (last, parents) = path.split_last().ok_or("empty key")?;
    let target = navigate(table, parents)?;
    if target.iter().any(|(k, _)| k == last) {
        return Err(format!("duplicate key {last:?}"));
    }
    target.push((last.clone(), val));
    Ok(())
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }
    fn err(&self, msg: &str) -> String {
        format!("{msg} (at char {})", self.pos)
    }
    fn starts(&self, pat: &str) -> bool {
        let p: Vec<char> = pat.chars().collect();
        self.pos + p.len() <= self.chars.len() && self.chars[self.pos..self.pos + p.len()] == p[..]
    }
    fn skip_ws_comments_newlines(&mut self) {
        loop {
            match self.peek() {
                Some(' ' | '\t' | '\n' | '\r') => self.pos += 1,
                Some('#') => {
                    while let Some(c) = self.peek() {
                        if c == '\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }
    fn skip_inline_ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t')) {
            self.pos += 1;
        }
    }

    fn document(&mut self) -> Result<Table, String> {
        let mut root: Table = Vec::new();
        // Current table path; `array` = current is last elem of
        // the array-of-tables at that path.
        let mut current: Vec<String> = Vec::new();
        let mut defined_tables: Vec<Vec<String>> = Vec::new();
        loop {
            self.skip_ws_comments_newlines();
            match self.peek() {
                None => break,
                Some('[') => {
                    self.pos += 1;
                    let array_table = if self.peek() == Some('[') {
                        self.pos += 1;
                        true
                    } else {
                        false
                    };
                    self.skip_inline_ws();
                    let key = self.key_path()?;
                    self.skip_inline_ws();
                    if self.peek() != Some(']') {
                        return Err(self.err("expected ']'"));
                    }
                    self.pos += 1;
                    if array_table {
                        if self.peek() != Some(']') {
                            return Err(self.err("expected ']]'"));
                        }
                        self.pos += 1;
                        let (last, parents) = key.split_last().unwrap();
                        let parent = navigate(&mut root, parents).map_err(|e| self.err(&e))?;
                        if table_get_mut(parent, last).is_none() {
                            parent.push((last.clone(), TomlValue::List(Vec::new())));
                        }
                        match table_get_mut(parent, last).unwrap() {
                            TomlValue::List(items) => items.push(TomlValue::Table(Vec::new())),
                            _ => return Err(self.err("array table over non-array")),
                        }
                    } else {
                        if defined_tables.contains(&key) {
                            return Err(self.err("duplicate table definition"));
                        }
                        defined_tables.push(key.clone());
                        navigate(&mut root, &key).map_err(|e| self.err(&e))?;
                    }
                    current = key;
                    self.skip_inline_ws();
                    match self.peek() {
                        None | Some('\n' | '\r' | '#') => {}
                        Some(_) => return Err(self.err("expected newline after table header")),
                    }
                }
                Some(_) => {
                    let key = self.key_path()?;
                    self.skip_inline_ws();
                    if self.peek() != Some('=') {
                        return Err(self.err("expected '='"));
                    }
                    self.pos += 1;
                    self.skip_inline_ws();
                    let val = self.value()?;
                    let target = navigate(&mut root, &current).map_err(|e| self.err(&e))?;
                    insert_path(target, &key, val).map_err(|e| self.err(&e))?;
                    self.skip_inline_ws();
                    match self.peek() {
                        None | Some('\n' | '\r' | '#') => {}
                        Some(_) => return Err(self.err("expected newline")),
                    }
                }
            }
        }
        Ok(root)
    }

    fn key_path(&mut self) -> Result<Vec<String>, String> {
        let mut parts = Vec::new();
        loop {
            self.skip_inline_ws();
            match self.peek() {
                Some('"') => parts.push(self.basic_string()?),
                Some('\'') => parts.push(self.literal_string()?),
                Some(c) if c.is_ascii_alphanumeric() || c == '_' || c == '-' => {
                    let start = self.pos;
                    while matches!(self.peek(), Some(c) if c.is_ascii_alphanumeric() || c == '_' || c == '-')
                    {
                        self.pos += 1;
                    }
                    parts.push(self.chars[start..self.pos].iter().collect());
                }
                _ => return Err(self.err("expected a key")),
            }
            self.skip_inline_ws();
            if self.peek() == Some('.') {
                self.pos += 1;
            } else {
                break;
            }
        }
        Ok(parts)
    }

    fn value(&mut self) -> Result<TomlValue, String> {
        match self.peek() {
            Some('"') => {
                if self.starts("\"\"\"") {
                    Ok(TomlValue::Str(self.multiline_basic_string()?))
                } else {
                    Ok(TomlValue::Str(self.basic_string()?))
                }
            }
            Some('\'') => {
                if self.starts("'''") {
                    Ok(TomlValue::Str(self.multiline_literal_string()?))
                } else {
                    Ok(TomlValue::Str(self.literal_string()?))
                }
            }
            Some('[') => self.array(),
            Some('{') => self.inline_table(),
            Some(_) => {
                let start = self.pos;
                while let Some(c) = self.peek() {
                    if matches!(c, ',' | ']' | '}' | '#' | '\n' | '\r') {
                        break;
                    }
                    self.pos += 1;
                }
                let tok: String = self.chars[start..self.pos].iter().collect();
                self.bare_value(tok.trim())
            }
            None => Err(self.err("expected a value")),
        }
    }

    fn bare_value(&self, tok: &str) -> Result<TomlValue, String> {
        match tok {
            "true" => return Ok(TomlValue::Bool(true)),
            "false" => return Ok(TomlValue::Bool(false)),
            _ => {}
        }
        let clean: String = tok.chars().filter(|c| *c != '_').collect();
        // Integers: decimal, 0x, 0o, 0b, optional sign (decimal).
        let (sign, rest) = if let Some(r) = clean.strip_prefix('+') {
            (1i64, r)
        } else if let Some(r) = clean.strip_prefix('-') {
            (-1i64, r)
        } else {
            (1i64, clean.as_str())
        };
        let int_val = if let Some(hex) = rest.strip_prefix("0x") {
            i64::from_str_radix(hex, 16).ok()
        } else if let Some(oct) = rest.strip_prefix("0o") {
            i64::from_str_radix(oct, 8).ok()
        } else if let Some(bin) = rest.strip_prefix("0b") {
            i64::from_str_radix(bin, 2).ok()
        } else if !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()) {
            rest.parse::<i64>().ok()
        } else {
            None
        };
        if let Some(v) = int_val {
            return Ok(TomlValue::Int(sign * v));
        }
        // Floats (incl. inf/nan spellings).
        let float_tok = match clean.as_str() {
            "inf" | "+inf" => Some(f64::INFINITY),
            "-inf" => Some(f64::NEG_INFINITY),
            "nan" | "+nan" | "-nan" => Some(f64::NAN),
            _ => clean.parse::<f64>().ok().filter(|_| {
                clean
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_digit() || c == '+' || c == '-')
                    && clean.contains(['.', 'e', 'E'])
            }),
        };
        if let Some(v) = float_tok {
            return Ok(TomlValue::Float(v));
        }
        // Datetime-shaped bare token: kept opaque, like crate::toml.
        if tok.chars().next().is_some_and(|c| c.is_ascii_digit())
            && (tok.contains('-') || tok.contains(':'))
        {
            return Ok(TomlValue::Datetime(tok.to_string()));
        }
        Err(self.err(&format!("invalid value {tok:?}")))
    }

    fn array(&mut self) -> Result<TomlValue, String> {
        self.pos += 1; // [
        let mut items = Vec::new();
        loop {
            self.skip_ws_comments_newlines();
            match self.peek() {
                Some(']') => {
                    self.pos += 1;
                    return Ok(TomlValue::List(items));
                }
                None => return Err(self.err("unterminated array")),
                _ => {}
            }
            items.push(self.value()?);
            self.skip_ws_comments_newlines();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some(']') => {
                    self.pos += 1;
                    return Ok(TomlValue::List(items));
                }
                _ => return Err(self.err("expected ',' or ']' in array")),
            }
        }
    }

    fn inline_table(&mut self) -> Result<TomlValue, String> {
        self.pos += 1; // {
        let mut table: Table = Vec::new();
        loop {
            self.skip_inline_ws();
            match self.peek() {
                Some('}') => {
                    self.pos += 1;
                    return Ok(TomlValue::Table(table));
                }
                None => return Err(self.err("unterminated inline table")),
                _ => {}
            }
            let key = self.key_path()?;
            self.skip_inline_ws();
            if self.peek() != Some('=') {
                return Err(self.err("expected '=' in inline table"));
            }
            self.pos += 1;
            self.skip_inline_ws();
            let val = self.value()?;
            insert_path(&mut table, &key, val).map_err(|e| self.err(&e))?;
            self.skip_inline_ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some('}') => {
                    self.pos += 1;
                    return Ok(TomlValue::Table(table));
                }
                _ => return Err(self.err("expected ',' or '}' in inline table")),
            }
        }
    }

    fn basic_string(&mut self) -> Result<String, String> {
        self.pos += 1; // opening "
        let mut out = String::new();
        loop {
            match self.peek() {
                None | Some('\n') => return Err(self.err("unterminated string")),
                Some('"') => {
                    self.pos += 1;
                    return Ok(out);
                }
                Some('\\') => {
                    self.pos += 1;
                    out.push(self.escape()?);
                }
                Some(c) => {
                    out.push(c);
                    self.pos += 1;
                }
            }
        }
    }

    fn escape(&mut self) -> Result<char, String> {
        let c = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
        self.pos += 1;
        match c {
            'b' => Ok('\u{8}'),
            't' => Ok('\t'),
            'n' => Ok('\n'),
            'f' => Ok('\u{c}'),
            'r' => Ok('\r'),
            '"' => Ok('"'),
            '\\' => Ok('\\'),
            'u' | 'U' => {
                let n = if c == 'u' { 4 } else { 8 };
                let mut code = 0u32;
                for _ in 0..n {
                    let h = self.peek().ok_or_else(|| self.err("bad unicode escape"))?;
                    code = code * 16
                        + h.to_digit(16)
                            .ok_or_else(|| self.err("bad unicode escape"))?;
                    self.pos += 1;
                }
                char::from_u32(code).ok_or_else(|| self.err("bad unicode scalar"))
            }
            _ => Err(self.err("invalid escape")),
        }
    }

    fn multiline_basic_string(&mut self) -> Result<String, String> {
        self.pos += 3;
        if self.peek() == Some('\n') {
            self.pos += 1;
        } else if self.starts("\r\n") {
            self.pos += 2;
        }
        let mut out = String::new();
        loop {
            if self.starts("\"\"\"") {
                self.pos += 3;
                // Up to two extra quotes belong to the string.
                let mut extra = 0;
                while extra < 2 && self.peek() == Some('"') {
                    out.push('"');
                    self.pos += 1;
                    extra += 1;
                }
                return Ok(out);
            }
            match self.peek() {
                None => return Err(self.err("unterminated multiline string")),
                Some('\\') => {
                    // Line-ending backslash trims following whitespace.
                    let save = self.pos;
                    self.pos += 1;
                    let mut probe = self.pos;
                    while matches!(self.chars.get(probe), Some(' ' | '\t')) {
                        probe += 1;
                    }
                    if matches!(self.chars.get(probe), Some('\n' | '\r')) {
                        self.pos = probe;
                        self.skip_ws_comments_newlines_no_comment();
                    } else {
                        self.pos = save + 1;
                        out.push(self.escape()?);
                    }
                }
                Some(c) => {
                    out.push(c);
                    self.pos += 1;
                }
            }
        }
    }

    fn skip_ws_comments_newlines_no_comment(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
            self.pos += 1;
        }
    }

    fn literal_string(&mut self) -> Result<String, String> {
        self.pos += 1;
        let start = self.pos;
        loop {
            match self.peek() {
                None | Some('\n') => return Err(self.err("unterminated literal string")),
                Some('\'') => {
                    let out: String = self.chars[start..self.pos].iter().collect();
                    self.pos += 1;
                    return Ok(out);
                }
                Some(_) => self.pos += 1,
            }
        }
    }

    fn multiline_literal_string(&mut self) -> Result<String, String> {
        self.pos += 3;
        if self.peek() == Some('\n') {
            self.pos += 1;
        } else if self.starts("\r\n") {
            self.pos += 2;
        }
        let start = self.pos;
        loop {
            if self.pos >= self.chars.len() {
                return Err(self.err("unterminated multiline literal string"));
            }
            if self.starts("'''") {
                let mut out: String = self.chars[start..self.pos].iter().collect();
                self.pos += 3;
                let mut extra = 0;
                while extra < 2 && self.peek() == Some('\'') {
                    out.push('\'');
                    self.pos += 1;
                    extra += 1;
                }
                return Ok(out);
            }
            self.pos += 1;
        }
    }
}
