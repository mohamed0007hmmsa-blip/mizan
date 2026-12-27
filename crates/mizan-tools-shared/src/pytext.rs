//! Python `str` / `pathlib` / OSError semantics shared by the five
//! tool crates (gates-b `pytext`, atlas `py`, seal `pyutil`,
//! gates-a lib helpers, publish `json` repr helpers).
//!
//! Where copies genuinely differed, both semantics are kept behind
//! explicit names (REPORT.md D-PY1..D-PY4):
//! * [`py_repr_str`] = gates-b semantics (escapes non-printables);
//!   [`py_repr_str_seal`] = seal semantics (also escapes format
//!   chars such as U+00AD); [`py_repr_str_lenient`] = atlas /
//!   publish / gates-a semantics (only C0 controls + DEL escaped).
//! * [`os_error_str`] = gates-b/seal errno-table form;
//!   [`os_error_atlas`] = atlas form (`[Errno N] <Display>`).

use std::path::{Component, Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

/// Python `str.isspace()` character set.
pub fn is_py_space(c: char) -> bool {
    matches!(
        c,
        ' ' | '\t'
            | '\n'
            | '\r'
            | '\x0b'
            | '\x0c'
            | '\u{1c}'
            | '\u{1d}'
            | '\u{1e}'
            | '\u{1f}'
            | '\u{85}'
            | '\u{a0}'
            | '\u{1680}'
            | '\u{2000}'
            ..='\u{200a}' | '\u{2028}' | '\u{2029}' | '\u{202f}' | '\u{205f}' | '\u{3000}'
    )
}

/// Python regex `\w` on `str`: alphanumeric (Unicode) plus `_`.
pub fn is_py_word(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

/// Python regex `\d` on `str`: Unicode decimal digits (category Nd),
/// restricted to the common Nd blocks (gates-b table).
pub fn is_py_digit(c: char) -> bool {
    let u = c as u32;
    matches!(u,
        0x30..=0x39 | 0x660..=0x669 | 0x6f0..=0x6f9 | 0x7c0..=0x7c9
        | 0x966..=0x96f | 0x9e6..=0x9ef | 0xa66..=0xa6f | 0xae6..=0xae9
        | 0xb66..=0xb6f | 0xbe6..=0xbef | 0xc66..=0xc6f | 0xce6..=0xcef
        | 0xd66..=0xd6f | 0xde6..=0xdef | 0xe50..=0xe59 | 0xed0..=0xed9
        | 0xf20..=0xf29 | 0x1040..=0x1049 | 0x1090..=0x1099
        | 0x17e0..=0x17e9 | 0x1810..=0x1819 | 0x1946..=0x194f
        | 0x19d0..=0x19d9 | 0x1a80..=0x1a89 | 0x1a90..=0x1a99
        | 0x1b50..=0x1b59 | 0x1bb0..=0x1bb9 | 0x1c40..=0x1c49
        | 0x1c50..=0x1c59 | 0xa620..=0xa629 | 0xa8d0..=0xa8d9
        | 0xa900..=0xa909 | 0xa9d0..=0xa9d9 | 0xa9f0..=0xa9f9
        | 0xaa50..=0xaa59 | 0xabf0..=0xabf9 | 0xff10..=0xff19)
}

fn line_break_len(chars: &[char], i: usize) -> Option<usize> {
    match chars[i] {
        '\n' | '\u{b}' | '\u{c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}'
        | '\u{2029}' => Some(1),
        '\r' => Some(if chars.get(i + 1) == Some(&'\n') {
            2
        } else {
            1
        }),
        _ => None,
    }
}

/// Python `str.splitlines()` (no keepends). All four copies agreed
/// on every probed input (REPORT.md); this is the seal formulation.
pub fn splitlines(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut lines = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i < chars.len() {
        if let Some(n) = line_break_len(&chars, i) {
            lines.push(chars[start..i].iter().collect());
            i += n;
            start = i;
        } else {
            i += 1;
        }
    }
    if start < chars.len() {
        lines.push(chars[start..].iter().collect());
    }
    lines
}

/// `splitlines(keepends=True)` (seal only).
pub fn splitlines_keepends(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut lines = Vec::new();
    let mut start = 0;
    let mut i = 0;
    while i < chars.len() {
        if let Some(n) = line_break_len(&chars, i) {
            lines.push(chars[start..i + n].iter().collect());
            i += n;
            start = i;
        } else {
            i += 1;
        }
    }
    if start < chars.len() {
        lines.push(chars[start..].iter().collect());
    }
    lines
}

/// gates-a `splitlines_count` = `len(splitlines())` on probed inputs.
pub fn splitlines_count(text: &str) -> usize {
    splitlines(text).len()
}

/// Python `str.strip()` / `rstrip()`.
pub fn strip(s: &str) -> &str {
    s.trim_matches(is_py_space)
}
pub fn rstrip(s: &str) -> &str {
    s.trim_end_matches(is_py_space)
}

/// Python `str.split()` (whitespace runs, empties dropped).
pub fn split_ws(s: &str) -> Vec<&str> {
    s.split(is_py_space).filter(|p| !p.is_empty()).collect()
}

/// `" ".join(text.split())`.
pub fn flat_ws(s: &str) -> String {
    split_ws(s).join(" ")
}

/// First `n` chars (Python `s[:n]`); atlas `char_prefix` is identical.
pub fn take_chars(s: &str, n: usize) -> String {
    s.chars().take(n).collect()
}
pub fn char_len(s: &str) -> usize {
    s.chars().count()
}
pub fn lower(s: &str) -> String {
    s.to_lowercase()
}

/// Decode UTF-8 with U+FFFD replacement (`errors="replace"`, gates-b).
pub fn decode_replace(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Strict UTF-8 decode with CPython-style error message (seal).
pub fn decode_utf8(data: &[u8]) -> Result<String, String> {
    match std::str::from_utf8(data) {
        Ok(s) => Ok(s.to_string()),
        Err(e) => {
            let pos = e.valid_up_to();
            let byte = data[pos];
            let reason = match e.error_len() {
                None => "unexpected end of data",
                Some(_) if (0x80..0xC2).contains(&byte) => "invalid start byte",
                Some(_) => "invalid continuation byte",
            };
            Err(format!(
                "'utf-8' codec can't decode byte 0x{byte:02x} in position {pos}: {reason}"
            ))
        }
    }
}

/// Python text-mode read: universal newlines (gates-a).
pub fn universal_newlines(s: &str) -> String {
    if !s.contains('\r') {
        return s.to_string();
    }
    s.replace("\r\n", "\n").replace('\r', "\n")
}
pub fn read_text_py(path: &Path) -> std::io::Result<String> {
    let raw = std::fs::read(path)?;
    let s = String::from_utf8(raw)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
    Ok(universal_newlines(&s))
}

// ---------------------------------------------------------- pathlib
/// Normalise a POSIX path the way `pathlib.Path` prints it on Linux
/// (gates-b `py_path_str` = seal `normalize_path`, identical).
pub fn py_path_str(p: &str) -> String {
    if p.is_empty() {
        return ".".to_string();
    }
    let absolute = p.starts_with('/');
    let parts: Vec<&str> = p
        .split('/')
        .filter(|c| !c.is_empty() && *c != ".")
        .collect();
    if parts.is_empty() {
        return if absolute { "/".into() } else { ".".into() };
    }
    let joined = parts.join("/");
    if absolute {
        format!("/{joined}")
    } else {
        joined
    }
}

/// `Path(a) / b`: an absolute `b` replaces `a` (gates-b = seal).
pub fn py_join(a: &str, b: &str) -> String {
    if b.starts_with('/') {
        py_path_str(b)
    } else if a.is_empty() || a == "." {
        py_path_str(b)
    } else {
        py_path_str(&format!("{a}/{b}"))
    }
}

/// `Path(p).parent` as printed (gates-b).
pub fn py_parent(p: &str) -> String {
    let norm = py_path_str(p);
    if norm == "/" {
        return "/".into();
    }
    match norm.rfind('/') {
        None => ".".into(),
        Some(0) => "/".into(),
        Some(i) => norm[..i].to_string(),
    }
}

/// `Path(p).name` (gates-b). NOTE seal `basename` differs for
/// "/" and "." (returns "/" / "." instead of ""); see
/// [`basename_seal`].
pub fn py_name(p: &str) -> String {
    let norm = py_path_str(p);
    if norm == "/" || norm == "." {
        return String::new();
    }
    match norm.rfind('/') {
        Some(i) => norm[i + 1..].to_string(),
        None => norm,
    }
}
pub fn basename_seal(path: &str) -> String {
    let normalized = py_path_str(path);
    normalized.rsplit('/').next().unwrap_or("").to_string()
}

pub fn posix_is_absolute(rel: &str) -> bool {
    rel.starts_with('/')
}
pub fn posix_has_dotdot(rel: &str) -> bool {
    rel.split('/').any(|c| c == "..")
}

/// `Path(rel).suffix` (gates-b).
pub fn py_suffix(rel: &str) -> String {
    let name = rel.rsplit('/').next().unwrap_or(rel);
    match name.rfind('.') {
        None | Some(0) => String::new(),
        Some(i) if i + 1 == name.len() => String::new(),
        Some(i) => name[i..].to_string(),
    }
}

pub fn expanduser(p: &str) -> String {
    if p == "~" || p.starts_with("~/") {
        if let Ok(home) = std::env::var("HOME") {
            if !home.is_empty() {
                return format!("{}{}", home.trim_end_matches('/'), &p[1..]);
            }
        }
    }
    p.to_string()
}

/// os.path.relpath lexical (atlas).
pub fn relpath(path: &Path, start: &Path) -> String {
    fn comps(p: &Path) -> Vec<String> {
        p.components()
            .map(|c| match c {
                Component::RootDir => "/".to_string(),
                Component::CurDir => ".".to_string(),
                Component::ParentDir => "..".to_string(),
                Component::Normal(s) => s.to_string_lossy().into_owned(),
                Component::Prefix(pr) => pr.as_os_str().to_string_lossy().into_owned(),
            })
            .collect()
    }
    let p = comps(path);
    let s = comps(start);
    let mut i = 0;
    while i < p.len() && i < s.len() && p[i] == s[i] {
        i += 1;
    }
    let mut parts: Vec<String> = Vec::new();
    for _ in i..s.len() {
        parts.push("..".to_string());
    }
    parts.extend(p[i..].iter().cloned());
    if parts.is_empty() {
        ".".to_string()
    } else {
        parts.join("/")
    }
}

pub fn abspath(p: &Path) -> PathBuf {
    if p.is_absolute() {
        normalize(p)
    } else {
        let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("/"));
        normalize(&cwd.join(p))
    }
}

/// os.path.abspath normalisation (lexical . and .., atlas).
pub fn normalize(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::RootDir => out.push("/"),
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            Component::Normal(s) => out.push(s),
            Component::Prefix(pr) => out.push(pr.as_os_str()),
        }
    }
    if out.as_os_str().is_empty() {
        out.push(".");
    }
    out
}

// ------------------------------------------------------------- repr
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReprFlavor {
    /// gates-b: escapes py-space + control chars.
    GatesB,
    /// seal: escapes whitespace + format/control chars.
    Seal,
    /// atlas/publish/gates-a: escapes only C0 + DEL.
    Lenient,
}

fn is_printable_gb(c: char) -> bool {
    if c == ' ' {
        return true;
    }
    if is_py_space(c) {
        return false;
    }
    !c.is_control()
}
fn is_printable_seal(c: char) -> bool {
    if c == ' ' {
        return true;
    }
    !c.is_control()
        && !matches!(c,
            '\u{00ad}' | '\u{061c}' | '\u{180e}' | '\u{200b}'..='\u{200f}'
            | '\u{202a}'..='\u{202e}' | '\u{2060}'..='\u{2064}'
            | '\u{2066}'..='\u{206f}' | '\u{feff}' | '\u{fff0}'..='\u{ffff}')
        && !c.is_whitespace()
}

pub fn py_repr_str_flavor(s: &str, flavor: ReprFlavor) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::new();
    out.push(quote);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || (c as u32) == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c if flavor != ReprFlavor::Lenient
                && !match flavor {
                    ReprFlavor::GatesB => is_printable_gb(c),
                    ReprFlavor::Seal => is_printable_seal(c),
                    ReprFlavor::Lenient => true,
                } =>
            {
                let u = c as u32;
                if u <= 0xff {
                    out.push_str(&format!("\\x{u:02x}"));
                } else if u <= 0xffff {
                    out.push_str(&format!("\\u{u:04x}"));
                } else {
                    out.push_str(&format!("\\U{u:08x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Canonical repr = gates-b semantics.
pub fn py_repr_str(s: &str) -> String {
    py_repr_str_flavor(s, ReprFlavor::GatesB)
}
pub fn py_repr_str_seal(s: &str) -> String {
    py_repr_str_flavor(s, ReprFlavor::Seal)
}
pub fn py_repr_str_lenient(s: &str) -> String {
    py_repr_str_flavor(s, ReprFlavor::Lenient)
}
pub fn py_repr_str_list_flavor(items: &[String], flavor: ReprFlavor) -> String {
    let inner: Vec<String> = items
        .iter()
        .map(|s| py_repr_str_flavor(s, flavor))
        .collect();
    format!("[{}]", inner.join(", "))
}

// ---------------------------------------------------------- OSError
/// gates-b/seal form: errno table, fallback `"{err}: {repr}"`.
/// Seal's table additionally covers 28/30; gates-b falls back for
/// those. `seal_table` selects. Path repr uses the caller's flavor.
pub fn os_error_table(
    err: &std::io::Error,
    path: &str,
    seal_table: bool,
    flavor: ReprFlavor,
) -> String {
    let errno = err.raw_os_error().unwrap_or(0);
    let msg = match errno {
        1 => "Operation not permitted",
        2 => "No such file or directory",
        13 => "Permission denied",
        20 => "Not a directory",
        21 => "Is a directory",
        22 => "Invalid argument",
        28 if seal_table => "No space left on device",
        30 if seal_table => "Read-only file system",
        36 => "File name too long",
        40 => "Too many levels of symbolic links",
        _ => "",
    };
    if msg.is_empty() {
        format!("{err}: {}", py_repr_str_flavor(path, flavor))
    } else {
        format!(
            "[Errno {errno}] {msg}: {}",
            py_repr_str_flavor(path, flavor)
        )
    }
}
pub fn os_error_str(err: &std::io::Error, path: &str) -> String {
    os_error_table(err, path, false, ReprFlavor::GatesB)
}
pub fn os_error_seal(err: &std::io::Error, path: &str) -> String {
    os_error_table(err, path, true, ReprFlavor::Seal)
}
/// Atlas form: `[Errno N] <capitalised Display without suffix>`.
pub fn os_error_atlas(e: &std::io::Error, path: Option<&str>) -> String {
    let errno = e.raw_os_error().unwrap_or(0);
    let mut msg = e.to_string();
    if let Some(idx) = msg.rfind(" (os error ") {
        msg.truncate(idx);
    }
    let mut chars = msg.chars();
    let msg = match chars.next() {
        Some(c) => c.to_uppercase().collect::<String>() + chars.as_str(),
        None => msg,
    };
    match path {
        Some(p) => format!("[Errno {errno}] {msg}: {}", py_repr_str_lenient(p)),
        None => format!("[Errno {errno}] {msg}"),
    }
}

pub fn read_bytes(path: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| os_error_seal(&e, path))
}
pub fn write_text(path: &str, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| os_error_seal(&e, path))
}
pub fn is_file(path: &str) -> bool {
    Path::new(path).is_file()
}

// ------------------------------------------------------- timestamps
fn days_in_month(year: u32, month: u32) -> u32 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if (year.is_multiple_of(4) && !year.is_multiple_of(100)) || year.is_multiple_of(400) {
                29
            } else {
                28
            }
        }
        _ => 0,
    }
}

/// Approximate datetime.fromisoformat acceptance (atlas).
pub fn isoformat_valid(s: &str) -> bool {
    let b: Vec<char> = s.chars().collect();
    let digits = |b: &[char], start: usize, n: usize| -> Option<u32> {
        if start + n > b.len() {
            return None;
        }
        let mut v = 0u32;
        for i in 0..n {
            v = v * 10 + b[start + i].to_digit(10)?;
        }
        Some(v)
    };
    let (year, month, day) = match (
        digits(&b, 0, 4),
        b.get(4),
        digits(&b, 5, 2),
        b.get(7),
        digits(&b, 8, 2),
    ) {
        (Some(y), Some('-'), Some(m), Some('-'), Some(d)) => (y, m, d),
        _ => return false,
    };
    if !(1..=12).contains(&month) || day < 1 || day > days_in_month(year, month) || year == 0 {
        return false;
    }
    if b.len() == 10 {
        return true;
    }
    let mut i = 11;
    if i > b.len() {
        return false;
    }
    match digits(&b, i, 2) {
        Some(h) if h < 24 => {}
        _ => return false,
    }
    i += 2;
    if b.get(i) != Some(&':') {
        return false;
    }
    i += 1;
    match digits(&b, i, 2) {
        Some(m) if m < 60 => {}
        _ => return false,
    }
    i += 2;
    if b.get(i) == Some(&':') {
        i += 1;
        match digits(&b, i, 2) {
            Some(sec) if sec < 60 => {}
            _ => return false,
        }
        i += 2;
        if matches!(b.get(i), Some('.' | ',')) {
            i += 1;
            let start = i;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            if i == start {
                return false;
            }
        }
    }
    if i == b.len() {
        return true;
    }
    match b.get(i) {
        Some('+') | Some('-') => {
            i += 1;
            match digits(&b, i, 2) {
                Some(h) if h < 24 => {}
                _ => return false,
            }
            i += 2;
            if b.get(i) == Some(&':') {
                i += 1;
                match digits(&b, i, 2) {
                    Some(m) if m < 60 => {}
                    _ => return false,
                }
                i += 2;
                if b.get(i) == Some(&':') {
                    i += 1;
                    match digits(&b, i, 2) {
                        Some(sec) if sec < 60 => {}
                        _ => return false,
                    }
                    i += 2;
                    if matches!(b.get(i), Some('.' | ',')) {
                        i += 1;
                        let start = i;
                        while i < b.len() && b[i].is_ascii_digit() {
                            i += 1;
                        }
                        if i == start {
                            return false;
                        }
                    }
                }
            } else if i < b.len() {
                match digits(&b, i, 2) {
                    Some(m) if m < 60 => {}
                    _ => return false,
                }
                i += 2;
            }
            i == b.len()
        }
        _ => false,
    }
}

/// `datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ")` acceptance (seal).
pub fn valid_stamp(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let take_digits = |bytes: &[u8], i: &mut usize, max: usize| -> Option<u32> {
        let start = *i;
        let mut value: u32 = 0;
        while *i < bytes.len() && bytes[*i].is_ascii_digit() && *i - start < max {
            value = value * 10 + (bytes[*i] - b'0') as u32;
            *i += 1;
        }
        if *i == start {
            None
        } else {
            Some(value)
        }
    };
    let expect = |bytes: &[u8], i: &mut usize, c: u8| -> bool {
        if bytes.get(*i) == Some(&c) {
            *i += 1;
            true
        } else {
            false
        }
    };
    let Some(year) = take_digits(bytes, &mut i, 4) else {
        return false;
    };
    if !expect(bytes, &mut i, b'-') {
        return false;
    }
    let Some(month) = take_digits(bytes, &mut i, 2) else {
        return false;
    };
    if !expect(bytes, &mut i, b'-') {
        return false;
    }
    let Some(day) = take_digits(bytes, &mut i, 2) else {
        return false;
    };
    if !expect(bytes, &mut i, b'T') {
        return false;
    }
    let Some(hour) = take_digits(bytes, &mut i, 2) else {
        return false;
    };
    if !expect(bytes, &mut i, b':') {
        return false;
    }
    let Some(minute) = take_digits(bytes, &mut i, 2) else {
        return false;
    };
    if !expect(bytes, &mut i, b':') {
        return false;
    }
    let Some(second) = take_digits(bytes, &mut i, 2) else {
        return false;
    };
    if !expect(bytes, &mut i, b'Z') {
        return false;
    }
    if i != bytes.len() || year == 0 {
        return false;
    }
    if !(1..=12).contains(&month) || hour > 23 || minute > 59 || second > 59 {
        return false;
    }
    day >= 1 && day <= days_in_month(year, month)
}

pub fn civil_from_unix(secs: i64) -> (i64, u32, u32, u32, u32, u32) {
    let days = secs.div_euclid(86400);
    let rem = secs.rem_euclid(86400);
    let (hh, mm, ss) = (
        (rem / 3600) as u32,
        ((rem % 3600) / 60) as u32,
        (rem % 60) as u32,
    );
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    let y = if m <= 2 { y + 1 } else { y };
    (y, m, d, hh, mm, ss)
}

pub fn now_unix() -> (i64, u32) {
    let dur = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    (dur.as_secs() as i64, dur.subsec_micros())
}
pub fn now_isoformat_utc() -> String {
    let (secs, micros) = now_unix();
    let (y, mo, d, h, mi, s) = civil_from_unix(secs);
    if micros == 0 {
        format!("{y:04}-{mo:02}-{d:02}T{h:02}:{mi:02}:{s:02}+00:00")
    } else {
        format!("{y:04}-{mo:02}-{d:02}T{h:02}:{mi:02}:{s:02}.{micros:06}+00:00")
    }
}
pub fn now_stamp_utc() -> String {
    let (secs, _) = now_unix();
    let (y, mo, d, h, mi, _) = civil_from_unix(secs);
    format!("{y:04}-{mo:02}-{d:02} {h:02}:{mi:02} UTC")
}
/// Seal `%Y-%m-%dT%H:%M:%SZ` stamp.
pub fn now_utc_stamp() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    let (y, mo, d, h, mi, s) = civil_from_unix(secs);
    format!("{y:04}-{mo:02}-{d:02}T{h:02}:{mi:02}:{s:02}Z")
}

/// Python slice `items[:top]` length (gates-a).
pub fn slice_len(len: usize, top: i64) -> usize {
    if top >= 0 {
        (top as usize).min(len)
    } else {
        len.saturating_sub(top.unsigned_abs() as usize)
    }
}

/// Python `int(s)` variants: atlas returns None on i64 overflow;
/// gates-a clamps magnitude at 1e18. `clamp` selects gates-a.
pub fn py_int_flavor(s: &str, clamp: bool) -> Option<i64> {
    let t = s.trim();
    if t.is_empty() {
        return None;
    }
    let (sign, digits) = match t.strip_prefix('-') {
        Some(r) => (-1i128, r),
        None => (1i128, t.strip_prefix('+').unwrap_or(t)),
    };
    if digits.is_empty()
        || digits.starts_with('_')
        || digits.ends_with('_')
        || digits.contains("__")
        || !digits.chars().all(|c| c.is_ascii_digit() || c == '_')
    {
        return None;
    }
    if clamp {
        let clean: String = digits.chars().filter(|c| *c != '_').collect();
        let mut v: i128 = 0;
        for c in clean.chars() {
            v = v * 10 + (c as i128 - '0' as i128);
            if v > 1_000_000_000_000_000_000 {
                v = 1_000_000_000_000_000_000;
                break;
            }
        }
        Some((sign * v) as i64)
    } else {
        // Atlas: checked i64 accumulation on the magnitude, then
        // sign applied (so -9223372036854775808 is rejected).
        let mut val: i64 = 0;
        for c in digits.chars() {
            if c == '_' {
                continue;
            }
            let d = c.to_digit(10)? as i64;
            val = val.checked_mul(10)?.checked_add(d)?;
        }
        Some((sign as i64) * val)
    }
}
