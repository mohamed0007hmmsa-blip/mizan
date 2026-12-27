//! Python semantics helpers: repr, OSError strings, splitlines,
//! lower, char slicing, ISO-8601 validation (datetime.fromisoformat),
//! UTC stamp formatting, expanduser, lexical relpath.

use std::path::{Component, Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

/// Python repr() of a string.
pub fn repr_str(s: &str) -> String {
    let has_single = s.contains('\'');
    let has_double = s.contains('"');
    let quote = if has_single && !has_double { '"' } else { '\'' };
    let mut out = String::new();
    out.push(quote);
    for c in s.chars() {
        match c {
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

/// Python repr of a list of strings: ['a', 'b']
pub fn repr_str_list(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| repr_str(s)).collect();
    format!("[{}]", inner.join(", "))
}

/// str(OSError) for a path operation: "[Errno 2] No such file or
/// directory: 'path'". Rust's io::Error Display is
/// "No such file or directory (os error 2)".
pub fn os_error(e: &std::io::Error, path: Option<&str>) -> String {
    let errno = e.raw_os_error().unwrap_or(0);
    let mut msg = e.to_string();
    if let Some(idx) = msg.rfind(" (os error ") {
        msg.truncate(idx);
    }
    // Capitalise first letter like strerror.
    let mut chars = msg.chars();
    let msg = match chars.next() {
        Some(c) => c.to_uppercase().collect::<String>() + chars.as_str(),
        None => msg,
    };
    match path {
        Some(p) => format!("[Errno {errno}] {msg}: {}", repr_str(p)),
        None => format!("[Errno {errno}] {msg}"),
    }
}

/// Python str.splitlines(): splits on \n \r \r\n \v \f \x1c-\x1e
/// \x85 \u2028 \u2029, no trailing empty piece.
pub fn splitlines(text: &str) -> Vec<String> {
    let mut lines = Vec::new();
    let mut cur = String::new();
    let mut chars = text.chars().peekable();
    let mut any = false;
    while let Some(c) = chars.next() {
        any = true;
        match c {
            '\r' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                lines.push(std::mem::take(&mut cur));
            }
            '\n' | '\u{b}' | '\u{c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}'
            | '\u{2029}' => {
                lines.push(std::mem::take(&mut cur));
            }
            c => cur.push(c),
        }
    }
    if any && !cur.is_empty() {
        lines.push(cur);
    } else if any && text.is_empty() {
        // unreachable
    }
    // Python: "a\n" -> ["a"]; "" -> []; "\n" -> [""]
    lines
}

pub fn lower(s: &str) -> String {
    s.to_lowercase()
}

/// `s[:n]` by chars.
pub fn char_prefix(s: &str, n: usize) -> String {
    s.chars().take(n).collect()
}

pub fn char_len(s: &str) -> usize {
    s.chars().count()
}

/// Approximate datetime.fromisoformat acceptance (Python 3.11+):
/// `YYYY-MM-DD [ [Tt ] HH:MM[:SS[.frac]] [offset] ]` and offset forms
/// ±HH:MM[:SS[.frac]] / ±HHMM / ±HH. Also week dates are accepted by
/// 3.11+ fromisoformat; not replicated (declared limit).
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
    // date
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
    // separator: any single char? fromisoformat: separator may be
    // any character in 3.11+? Actually one char, commonly 'T'/' '.
    let mut i = 11;
    if i > b.len() {
        return false;
    }
    // time HH:MM
    let hour = match digits(&b, i, 2) {
        Some(h) if h < 24 => h,
        _ => return false,
    };
    let _ = hour;
    i += 2;
    if b.get(i) != Some(&':') {
        // HHMMSS compact form also accepted by 3.11+
        // fall through: try compact below by resetting
        // (kept simple: reject; declared limit)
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
    // offset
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
                // ±HHMM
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

// ---- civil date from unix time (Howard Hinnant's algorithm) ----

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

/// datetime.now(timezone.utc).isoformat()
pub fn now_isoformat_utc() -> String {
    let (secs, micros) = now_unix();
    let (y, mo, d, h, mi, s) = civil_from_unix(secs);
    if micros == 0 {
        format!("{y:04}-{mo:02}-{d:02}T{h:02}:{mi:02}:{s:02}+00:00")
    } else {
        format!("{y:04}-{mo:02}-{d:02}T{h:02}:{mi:02}:{s:02}.{micros:06}+00:00")
    }
}

/// strftime("%Y-%m-%d %H:%M UTC") in UTC.
pub fn now_stamp_utc() -> String {
    let (secs, _) = now_unix();
    let (y, mo, d, h, mi, _) = civil_from_unix(secs);
    format!("{y:04}-{mo:02}-{d:02} {h:02}:{mi:02} UTC")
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

/// os.path.relpath(path, start) lexical (both made absolute by caller
/// when needed); here: component-wise on the given paths.
pub fn relpath(path: &Path, start: &Path) -> String {
    let p: Vec<String> = path
        .components()
        .map(|c| match c {
            Component::RootDir => "/".to_string(),
            Component::CurDir => ".".to_string(),
            Component::ParentDir => "..".to_string(),
            Component::Normal(s) => s.to_string_lossy().into_owned(),
            Component::Prefix(pr) => pr.as_os_str().to_string_lossy().into_owned(),
        })
        .collect();
    let s: Vec<String> = start
        .components()
        .map(|c| match c {
            Component::RootDir => "/".to_string(),
            Component::CurDir => ".".to_string(),
            Component::ParentDir => "..".to_string(),
            Component::Normal(s) => s.to_string_lossy().into_owned(),
            Component::Prefix(pr) => pr.as_os_str().to_string_lossy().into_owned(),
        })
        .collect();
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

/// os.path.abspath normalisation (lexical . and ..).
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
