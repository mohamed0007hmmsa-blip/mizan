//! TOML subset sufficient for code-atlas.toml: top-level
//! key = value pairs, `[table]` headers, strings (basic/literal,
//! single/multiline), bool, int, float, arrays, inline tables,
//! comments. Parse error strings are NOT tomllib's (declared).

#[derive(Clone, Debug)]
pub enum TomlValue {
    Str(String),
    Bool(bool),
    Int(i64),
    Float(f64),
    List(Vec<TomlValue>),
    Table(Vec<(String, TomlValue)>),
    Datetime(String),
}

impl TomlValue {
    pub fn type_name(&self) -> &'static str {
        match self {
            TomlValue::Str(_) => "str",
            TomlValue::Bool(_) => "bool",
            TomlValue::Int(_) => "int",
            TomlValue::Float(_) => "float",
            TomlValue::List(_) => "list",
            TomlValue::Table(_) => "dict",
            TomlValue::Datetime(_) => "datetime",
        }
    }
}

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

impl Parser {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }
    fn err(&self, msg: &str) -> String {
        format!("{msg} (at char {})", self.pos)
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
    fn document(&mut self) -> Result<Vec<(String, TomlValue)>, String> {
        let mut root: Vec<(String, TomlValue)> = Vec::new();
        let mut current_table: Option<String> = None;
        loop {
            self.skip_ws_comments_newlines();
            match self.peek() {
                None => break,
                Some('[') => {
                    // [table] or [[array-table]]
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
                    }
                    let top = key[0].clone();
                    if !root.iter().any(|(k, _)| *k == top) {
                        let v = if array_table {
                            TomlValue::List(vec![TomlValue::Table(vec![])])
                        } else {
                            TomlValue::Table(vec![])
                        };
                        root.push((top.clone(), v));
                    }
                    current_table = Some(top);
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
                    // insert
                    let target: &mut Vec<(String, TomlValue)> = match &current_table {
                        None => &mut root,
                        Some(t) => {
                            let slot = root.iter_mut().find(|(k, _)| k == t).unwrap();
                            match &mut slot.1 {
                                TomlValue::Table(inner) => inner,
                                TomlValue::List(items) => match items.last_mut() {
                                    Some(TomlValue::Table(inner)) => inner,
                                    _ => return Err(self.err("bad table")),
                                },
                                _ => return Err(self.err("bad table")),
                            }
                        }
                    };
                    insert_path(target, &key, val).map_err(|e| self.err(&e))?;
                    // trailing comment / newline handled by loop head;
                    // anything else on the line is an error in TOML.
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
                if self.chars[self.pos..].starts_with(&['"', '"', '"']) {
                    Ok(TomlValue::Str(self.multiline_basic_string()?))
                } else {
                    Ok(TomlValue::Str(self.basic_string()?))
                }
            }
            Some('\'') => {
                if self.chars[self.pos..].starts_with(&['\'', '\'', '\'']) {
                    Ok(TomlValue::Str(self.multiline_literal_string()?))
                } else {
                    Ok(TomlValue::Str(self.literal_string()?))
                }
            }
            Some('[') => self.array(),
            Some('{') => self.inline_table(),
            Some(_) => {
                // bare token up to , ] } # newline
                let start = self.pos;
                while let Some(c) = self.peek() {
                    if matches!(c, ',' | ']' | '}' | '#' | '\n' | '\r') {
                        break;
                    }
                    self.pos += 1;
                }
                let tok: String = self.chars[start..self.pos].iter().collect();
                let tok = tok.trim().to_string();
                parse_bare(&tok).ok_or_else(|| self.err(&format!("invalid value {tok:?}")))
            }
            None => Err(self.err("expected a value")),
        }
    }
    fn array(&mut self) -> Result<TomlValue, String> {
        self.pos += 1;
        let mut items = Vec::new();
        loop {
            self.skip_ws_comments_newlines();
            match self.peek() {
                Some(']') => {
                    self.pos += 1;
                    return Ok(TomlValue::List(items));
                }
                None => return Err(self.err("unterminated array")),
                _ => {
                    items.push(self.value()?);
                    self.skip_ws_comments_newlines();
                    match self.peek() {
                        Some(',') => self.pos += 1,
                        Some(']') => {}
                        _ => return Err(self.err("expected ',' or ']'")),
                    }
                }
            }
        }
    }
    fn inline_table(&mut self) -> Result<TomlValue, String> {
        self.pos += 1;
        let mut pairs: Vec<(String, TomlValue)> = Vec::new();
        loop {
            self.skip_inline_ws();
            match self.peek() {
                Some('}') => {
                    self.pos += 1;
                    return Ok(TomlValue::Table(pairs));
                }
                None => return Err(self.err("unterminated inline table")),
                _ => {
                    let key = self.key_path()?;
                    self.skip_inline_ws();
                    if self.peek() != Some('=') {
                        return Err(self.err("expected '='"));
                    }
                    self.pos += 1;
                    self.skip_inline_ws();
                    let val = self.value()?;
                    insert_path(&mut pairs, &key, val).map_err(|e| self.err(&e))?;
                    self.skip_inline_ws();
                    match self.peek() {
                        Some(',') => self.pos += 1,
                        Some('}') => {}
                        _ => return Err(self.err("expected ',' or '}'")),
                    }
                }
            }
        }
    }
    fn basic_string(&mut self) -> Result<String, String> {
        self.pos += 1;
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
        let c = self.peek().ok_or_else(|| self.err("bad escape"))?;
        self.pos += 1;
        Ok(match c {
            'b' => '\u{8}',
            't' => '\t',
            'n' => '\n',
            'f' => '\u{c}',
            'r' => '\r',
            'e' => '\u{1b}',
            '"' => '"',
            '\\' => '\\',
            'u' => {
                let mut v = 0u32;
                for _ in 0..4 {
                    v = v * 16
                        + self
                            .peek()
                            .and_then(|c| c.to_digit(16))
                            .ok_or_else(|| self.err("bad \\u escape"))?;
                    self.pos += 1;
                }
                char::from_u32(v).ok_or_else(|| self.err("bad \\u escape"))?
            }
            'U' => {
                let mut v = 0u32;
                for _ in 0..8 {
                    v = v * 16
                        + self
                            .peek()
                            .and_then(|c| c.to_digit(16))
                            .ok_or_else(|| self.err("bad \\U escape"))?;
                    self.pos += 1;
                }
                char::from_u32(v).ok_or_else(|| self.err("bad \\U escape"))?
            }
            _ => return Err(self.err("bad escape")),
        })
    }
    fn literal_string(&mut self) -> Result<String, String> {
        self.pos += 1;
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c == '\'' {
                let s: String = self.chars[start..self.pos].iter().collect();
                self.pos += 1;
                return Ok(s);
            }
            if c == '\n' {
                break;
            }
            self.pos += 1;
        }
        Err(self.err("unterminated literal string"))
    }
    fn multiline_basic_string(&mut self) -> Result<String, String> {
        self.pos += 3;
        if self.peek() == Some('\n') {
            self.pos += 1;
        } else if self.peek() == Some('\r') {
            self.pos += 1;
            if self.peek() == Some('\n') {
                self.pos += 1;
            }
        }
        let mut out = String::new();
        loop {
            if self.chars[self.pos..].starts_with(&['"', '"', '"']) {
                self.pos += 3;
                return Ok(out);
            }
            match self.peek() {
                None => return Err(self.err("unterminated multiline string")),
                Some('\\') => {
                    // line-ending backslash trims whitespace
                    let save = self.pos;
                    self.pos += 1;
                    let mut j = self.pos;
                    while j < self.chars.len() && matches!(self.chars[j], ' ' | '\t') {
                        j += 1;
                    }
                    if j < self.chars.len() && self.chars[j] == '\n' {
                        self.pos = j + 1;
                        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
                            self.pos += 1;
                        }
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
    fn multiline_literal_string(&mut self) -> Result<String, String> {
        self.pos += 3;
        if self.peek() == Some('\n') {
            self.pos += 1;
        }
        let start = self.pos;
        loop {
            if self.chars[self.pos..].starts_with(&['\'', '\'', '\'']) {
                let s: String = self.chars[start..self.pos].iter().collect();
                self.pos += 3;
                return Ok(s);
            }
            if self.peek().is_none() {
                return Err(self.err("unterminated multiline literal string"));
            }
            self.pos += 1;
        }
    }
}

fn insert_path(
    target: &mut Vec<(String, TomlValue)>,
    key: &[String],
    val: TomlValue,
) -> Result<(), String> {
    if key.len() == 1 {
        if target.iter().any(|(k, _)| *k == key[0]) {
            return Err(format!("duplicate key {:?}", key[0]));
        }
        target.push((key[0].clone(), val));
        return Ok(());
    }
    let slot = match target.iter_mut().find(|(k, _)| *k == key[0]) {
        Some(s) => s,
        None => {
            target.push((key[0].clone(), TomlValue::Table(vec![])));
            target.last_mut().unwrap()
        }
    };
    match &mut slot.1 {
        TomlValue::Table(inner) => insert_path(inner, &key[1..], val),
        _ => Err("key conflicts with value".to_string()),
    }
}

fn parse_bare(tok: &str) -> Option<TomlValue> {
    match tok {
        "true" => return Some(TomlValue::Bool(true)),
        "false" => return Some(TomlValue::Bool(false)),
        _ => {}
    }
    // datetime-ish: contains '-' date or ':' time with digits
    let is_dt = (tok.len() >= 8
        && tok.as_bytes().get(4) == Some(&b'-')
        && tok.chars().take(4).all(|c| c.is_ascii_digit()))
        || (tok.len() >= 5
            && tok.as_bytes().get(2) == Some(&b':')
            && tok.chars().take(2).all(|c| c.is_ascii_digit()));
    if is_dt {
        return Some(TomlValue::Datetime(tok.to_string()));
    }
    let cleaned = tok.replace('_', "");
    if let Some(hex) = cleaned.strip_prefix("0x") {
        return i64::from_str_radix(hex, 16).ok().map(TomlValue::Int);
    }
    if let Some(oct) = cleaned.strip_prefix("0o") {
        return i64::from_str_radix(oct, 8).ok().map(TomlValue::Int);
    }
    if let Some(bin) = cleaned.strip_prefix("0b") {
        return i64::from_str_radix(bin, 2).ok().map(TomlValue::Int);
    }
    if let Ok(i) = cleaned.parse::<i64>() {
        return Some(TomlValue::Int(i));
    }
    match cleaned.as_str() {
        "inf" | "+inf" => return Some(TomlValue::Float(f64::INFINITY)),
        "-inf" => return Some(TomlValue::Float(f64::NEG_INFINITY)),
        "nan" | "+nan" | "-nan" => return Some(TomlValue::Float(f64::NAN)),
        _ => {}
    }
    if cleaned.chars().any(|c| c == '.' || c == 'e' || c == 'E') {
        if let Ok(f) = cleaned.parse::<f64>() {
            return Some(TomlValue::Float(f));
        }
    }
    None
}
