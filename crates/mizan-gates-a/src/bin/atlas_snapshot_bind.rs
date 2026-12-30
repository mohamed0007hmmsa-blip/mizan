//! Atlas snapshot binding (rungs atlasdepth14/15/16, 2026-12-29).
//!
//! Content-addressed immutable snapshot of the locked 42-file bound
//! set (36 denominator segments S01-S36 plus B37-B42), verify /
//! integrate-check against a named fingerprint, deterministic
//! mechanical generation of obligation candidates from snapshot
//! bytes only (rung15: call-graph-guided test selection exactly as
//! locked, distance 1 or 2 through a unique-leaf intermediate, up
//! to one planted mutation per enumerated class per fn), and
//! `verify-flips`, which mechanically derives the counted flip set
//! from candidate/flip records and per-leg output files, refusing
//! forged/survivor/equivalent/renamed/unflipped/compile-error
//! records by name. Std-only, no network, plain copies (never
//! hardlink or symlink creation).
#![allow(clippy::needless_range_loop)] // token indices are the parser state
//!
//! A snapshot proves only that these exact bytes were copied and
//! have not changed since; it proves nothing about correctness,
//! Rust=Lean, or the live tree. Bad headline beside every claim:
//! pass 0/11, fail 11/11, headline refused (diagnostic only).
//! `external_anchor` must stay null (pending Mohamed); a non-null
//! anchor refuses, it never verifies.

use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// Locked bound set, denominator order S01-S36 then B37-B42. Fixed
/// in code under the yellow lock; never derived from the live
/// registry, so a shrinking registry cannot shrink the denominator.
const BOUND: [&str; 42] = [
    "crates/mizan-atlas-tools/src/argparse.rs",       // S01
    "crates/mizan-atlas-tools/src/atlas_contract.rs", // S02
    "crates/mizan-atlas-tools/src/atlas_gate.rs",     // S03
    "crates/mizan-atlas-tools/src/atlas_graph.rs",    // S04
    "crates/mizan-atlas-tools/src/atlas_impact.rs",   // S05
    "crates/mizan-atlas-tools/src/atlas_items.rs",    // S06
    "crates/mizan-atlas-tools/src/atlas_modes.rs",    // S07
    "crates/mizan-atlas-tools/src/atlas_premise.rs",  // S08
    "crates/mizan-atlas-tools/src/atlas_repair.rs",   // S09
    "crates/mizan-atlas-tools/src/atlas_toml.rs",     // S10
    "crates/mizan-atlas-tools/src/atlas_write.rs",    // S11
    "crates/mizan-atlas-tools/src/bin/atlas_remote_diff.rs", // S12
    "crates/mizan-atlas-tools/src/bin/code_atlas.rs", // S13
    "crates/mizan-atlas-tools/src/bin/gen_code_map.rs", // S14
    "crates/mizan-atlas-tools/src/globmatch.rs",      // S15
    "crates/mizan-atlas-tools/src/hash.rs",           // S16
    "crates/mizan-atlas-tools/src/json.rs",           // S17
    "crates/mizan-atlas-tools/src/lib.rs",            // S18
    "crates/mizan-atlas-tools/src/py.rs",             // S19
    "crates/mizan-atlas-tools/src/toml.rs",           // S20
    "crates/mizan-atlas-tools/tests/atlas_cli.rs",    // S21
    "crates/mizan-atlas-tools/tests/atlas_repair.rs", // S22
    "crates/mizan-atlas-tools/tests/ported_atlas_remote_diff.rs", // S23
    "crates/mizan-atlas-tools/src/atlas_general_gate.rs", // S24
    "crates/mizan-atlas-tools/src/bin/atlas_general_gate.rs", // S25
    "crates/mizan-atlas-tools/tests/atlas_behavioral_binding.rs", // S26
    "crates/mizan-atlas-tools/tests/atlas_general_gate_cli.rs", // S27
    "crates/mizan-atlas-tools/tests/atlas_general_gate_oracle.rs", // S28
    "crates/mizan-atlas-tools/tests/atlas_obligations.rs", // S29
    "crates/mizan-atlas-tools/tests/atlas_obligations_lib.rs", // S30
    "crates/mizan-atlas-tools/tests/atlas_obligations_rung2.rs", // S31
    "crates/mizan-atlas-tools/tests/atlas_partition_binding.rs", // S32
    "crates/mizan-atlas-tools/tests/atlas_scoped_binding.rs", // S33
    "crates/mizan-small-tools/src/reproduce_atlas.rs", // S34
    "crates/mizan-small-tools/src/bin/reproduce_atlas.rs", // S35
    "crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs", // S36
    "proof-map/proof-map.json",                       // B37
    "proof-map/atlas-selfbind-registry.json",         // B38
    "proof-map/ATLAS-SELFBIND-EXPLANATION.md",        // B39
    "lean/AtlasSelfBind.lean",                        // B40
    "proof-map/atlas-anchor.json",                    // B41
    "crates/mizan-gates-a/atlas-obligations.json",    // B42
];
const REGISTRY_REL: &str = BOUND[37];
const ANCHOR_REL: &str = BOUND[40];
const OBLIGATIONS_REL: &str = BOUND[41];
/// 0-based indices of the 11 test segments S21-S23, S26-S33.
const TEST_SEG_IDX: [usize; 11] = [20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32];

// ---------------------------------------------------------------- SHA-256

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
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
                .wrapping_add(K256[i])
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
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    h.iter().map(|x| format!("{x:08x}")).collect()
}

// ---------------------------------------------------------------- JSON

#[derive(Clone, Debug, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(pairs) => pairs.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }
    fn as_arr(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }
    fn as_usize(&self) -> Option<usize> {
        match self {
            Json::Num(n) => n.parse().ok(),
            _ => None,
        }
    }
    fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Num(n) => n.parse().ok(),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }
    fn value(&mut self) -> Result<Json, String> {
        self.ws();
        match self.bytes.get(self.pos) {
            Some(b'{') => {
                self.pos += 1;
                let mut pairs = Vec::new();
                self.ws();
                if self.bytes.get(self.pos) == Some(&b'}') {
                    self.pos += 1;
                    return Ok(Json::Obj(pairs));
                }
                loop {
                    let key = match self.value()? {
                        Json::Str(s) => s,
                        _ => return Err(format!("object key not string at {}", self.pos)),
                    };
                    self.ws();
                    if self.bytes.get(self.pos) != Some(&b':') {
                        return Err(format!("expected ':' at {}", self.pos));
                    }
                    self.pos += 1;
                    let v = self.value()?;
                    pairs.push((key, v));
                    self.ws();
                    match self.bytes.get(self.pos) {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(Json::Obj(pairs));
                        }
                        _ => return Err(format!("expected ',' or '}}' at {}", self.pos)),
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                let mut items = Vec::new();
                self.ws();
                if self.bytes.get(self.pos) == Some(&b']') {
                    self.pos += 1;
                    return Ok(Json::Arr(items));
                }
                loop {
                    items.push(self.value()?);
                    self.ws();
                    match self.bytes.get(self.pos) {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(Json::Arr(items));
                        }
                        _ => return Err(format!("expected ',' or ']' at {}", self.pos)),
                    }
                }
            }
            Some(b'"') => Ok(Json::Str(self.string()?)),
            Some(b't') => self.lit("true", Json::Bool(true)),
            Some(b'f') => self.lit("false", Json::Bool(false)),
            Some(b'n') => self.lit("null", Json::Null),
            Some(c) if *c == b'-' || c.is_ascii_digit() => {
                let start = self.pos;
                while self.pos < self.bytes.len()
                    && matches!(
                        self.bytes[self.pos],
                        b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E'
                    )
                {
                    self.pos += 1;
                }
                Ok(Json::Num(
                    String::from_utf8_lossy(&self.bytes[start..self.pos]).into_owned(),
                ))
            }
            _ => Err(format!("unexpected byte at {}", self.pos)),
        }
    }
    fn lit(&mut self, word: &str, v: Json) -> Result<Json, String> {
        if self.bytes[self.pos..].starts_with(word.as_bytes()) {
            self.pos += word.len();
            Ok(v)
        } else {
            Err(format!("bad literal at {}", self.pos))
        }
    }
    fn string(&mut self) -> Result<String, String> {
        // self.bytes[self.pos] == '"'
        self.pos += 1;
        let mut out = String::new();
        loop {
            let c = *self.bytes.get(self.pos).ok_or("unterminated string")?;
            self.pos += 1;
            match c {
                b'"' => return Ok(out),
                b'\\' => {
                    let e = *self.bytes.get(self.pos).ok_or("unterminated escape")?;
                    self.pos += 1;
                    match e {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = |p: &JsonParser| -> Result<u32, String> {
                                let s = p.bytes.get(p.pos..p.pos + 4).ok_or("short \\u escape")?;
                                u32::from_str_radix(
                                    std::str::from_utf8(s).map_err(|_| "bad \\u")?,
                                    16,
                                )
                                .map_err(|_| "bad \\u".to_string())
                            };
                            let mut cp = hex(self)?;
                            self.pos += 4;
                            if (0xd800..0xdc00).contains(&cp)
                                && self.bytes.get(self.pos) == Some(&b'\\')
                                && self.bytes.get(self.pos + 1) == Some(&b'u')
                            {
                                self.pos += 2;
                                let lo = hex(self)?;
                                self.pos += 4;
                                cp = 0x10000 + ((cp - 0xd800) << 10) + lo.saturating_sub(0xdc00);
                            }
                            out.push(char::from_u32(cp).unwrap_or('\u{fffd}'));
                        }
                        _ => return Err("bad escape".to_string()),
                    }
                }
                _ => {
                    // Copy the full UTF-8 sequence starting at c.
                    let start = self.pos - 1;
                    let mut end = self.pos;
                    while end < self.bytes.len() && (self.bytes[end] & 0xc0) == 0x80 {
                        end += 1;
                    }
                    out.push_str(&String::from_utf8_lossy(&self.bytes[start..end]));
                    self.pos = end;
                }
            }
        }
    }
}

fn parse_json(bytes: &[u8]) -> Result<Json, String> {
    let mut p = JsonParser { bytes, pos: 0 };
    let v = p.value()?;
    p.ws();
    if p.pos != bytes.len() {
        return Err(format!("trailing bytes at {}", p.pos));
    }
    Ok(v)
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

// ---------------------------------------------------------------- extraction
// Line-anchored syntactic extraction, identical shape rules to
// check_atlas_selfbind (the registry's declared extraction_scope):
// trim_start, optional pub/pub(..), qualifiers in any order, then
// kind + ASCII identifier-prefix name. Comments/strings matching
// the shape ARE counted (declared scope limit).

fn slug(source: &str) -> String {
    let s = source
        .strip_prefix("crates/mizan-atlas-tools/")
        .or_else(|| source.strip_prefix("crates/"))
        .unwrap_or(source)
        .replace('/', "_")
        .trim_end_matches(".rs")
        .to_string();
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}
fn is_ident(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn take_word(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start();
    let mut end = 0;
    for (i, c) in s.char_indices() {
        if i == 0 {
            if !is_ident_start(c) {
                return None;
            }
        } else if !is_ident(c) {
            break;
        }
        end = i + c.len_utf8();
    }
    if end == 0 {
        None
    } else {
        Some((&s[..end], &s[end..]))
    }
}

/// (kind, name) extracted from one line, per the declared scope.
fn extract_line(line: &str) -> Option<(String, String)> {
    let mut s = line.trim_start();
    if let Some(rest) = s.strip_prefix("macro_rules!") {
        let (name, _) = take_word(rest)?;
        return Some(("macro".to_string(), name.to_string()));
    }
    if let Some((w, rest)) = take_word(s) {
        if w == "pub" {
            let r = rest.trim_start();
            if let Some(inner) = r.strip_prefix('(') {
                let close = inner.find(')')?;
                s = inner[close + 1..].trim_start();
            } else {
                s = r;
            }
        }
    }
    loop {
        let (w, rest) = take_word(s)?;
        match w {
            "default" | "async" | "unsafe" => s = rest.trim_start(),
            "pub" => {
                let r = rest.trim_start();
                if let Some(inner) = r.strip_prefix('(') {
                    let close = inner.find(')')?;
                    s = inner[close + 1..].trim_start();
                } else {
                    s = r;
                }
            }
            "extern" => {
                let r = rest.trim_start();
                if let Some(q) = r.strip_prefix('"') {
                    let close = q.find('"')?;
                    s = q[close + 1..].trim_start();
                } else {
                    s = r;
                }
            }
            "const" => {
                let next = take_word(rest).map(|(n, _)| n).unwrap_or("");
                if [
                    "fn", "async", "unsafe", "extern", "default", "const", "pub", "struct", "enum",
                    "trait", "type", "static", "mod", "union",
                ]
                .contains(&next)
                {
                    s = rest.trim_start();
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    if let Some(rest) = s.strip_prefix("macro_rules!") {
        let (name, _) = take_word(rest)?;
        return Some(("macro".to_string(), name.to_string()));
    }
    let (kind, rest) = take_word(s)?;
    if ![
        "fn", "struct", "enum", "trait", "type", "const", "static", "mod", "union",
    ]
    .contains(&kind)
    {
        return None;
    }
    let (name, rest) = take_word(rest)?;
    let name = if kind == "static" && name == "mut" {
        take_word(rest)?.0
    } else {
        name
    };
    Some((kind.to_string(), name.to_string()))
}

/// Extracted fns of a segment: (name, 1-based line), source order,
/// duplicates kept.
fn extracted_fns(text: &str) -> Vec<(String, usize)> {
    text.lines()
        .enumerate()
        .filter_map(|(i, line)| match extract_line(line) {
            Some((kind, name)) if kind == "fn" => Some((name, i + 1)),
            _ => None,
        })
        .collect()
}

/// Blank out Rust comments and string/char literals, preserving
/// char count and newlines (same algorithm as check_atlas_selfbind).
fn strip_rust_comments_strings(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out: Vec<char> = chars.clone();
    let blank = |out: &mut Vec<char>, from: usize, to: usize| {
        for c in out.iter_mut().take(to).skip(from) {
            if *c != '\n' {
                *c = ' ';
            }
        }
    };
    let mut i = 0usize;
    while i < chars.len() {
        if chars[i] == '/' && chars.get(i + 1) == Some(&'/') {
            let start = i;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            blank(&mut out, start, i);
        } else if chars[i] == '/' && chars.get(i + 1) == Some(&'*') {
            let start = i;
            let mut depth = 0usize;
            while i < chars.len() {
                if chars[i] == '/' && chars.get(i + 1) == Some(&'*') {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && chars.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            blank(&mut out, start, i);
        } else if chars[i] == 'r'
            && (i == 0 || !(chars[i - 1].is_alphanumeric() || chars[i - 1] == '_'))
            && {
                let mut j = i + 1;
                while chars.get(j) == Some(&'#') {
                    j += 1;
                }
                chars.get(j) == Some(&'"')
            }
        {
            let start = i;
            let mut j = i + 1;
            let mut hashes = 0usize;
            while chars.get(j) == Some(&'#') {
                hashes += 1;
                j += 1;
            }
            j += 1;
            i = j;
            while i < chars.len() {
                if chars[i] == '"' && (0..hashes).all(|h| chars.get(i + 1 + h) == Some(&'#')) {
                    i += 1 + hashes;
                    break;
                }
                i += 1;
            }
            blank(&mut out, start, i);
        } else if chars[i] == '"' {
            let start = i;
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' {
                    i += 2;
                } else if chars[i] == '"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            blank(&mut out, start, i.min(chars.len()));
        } else if chars[i] == '\'' {
            let mut j = i + 1;
            if chars.get(j) == Some(&'\\') {
                j += 2;
            } else {
                j += 1;
            }
            if chars.get(j) == Some(&'\'') {
                blank(&mut out, i, j + 1);
                i = j + 1;
            } else {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    out.into_iter().collect()
}

fn contains_word(haystack: &str, word: &str) -> bool {
    if word.is_empty() {
        return false;
    }
    let bytes: Vec<char> = haystack.chars().collect();
    let needle: Vec<char> = word.chars().collect();
    if needle.len() > bytes.len() {
        return false;
    }
    let word_char = |c: char| c.is_alphanumeric() || c == '_';
    (0..=bytes.len() - needle.len()).any(|i| {
        bytes[i..i + needle.len()] == needle[..]
            && (i == 0 || !word_char(bytes[i - 1]))
            && (i + needle.len() >= bytes.len() || !word_char(bytes[i + needle.len()]))
    })
}

/// Body (braces included, comments/strings stripped) of the fn
/// whose declaration starts at or after char offset `from` in the
/// stripped text; empty when no body (declaration only / not found).
fn fn_body_stripped_from(stripped: &str, from: usize) -> String {
    let chars: Vec<char> = stripped.chars().collect();
    fn_body_chars(&chars, from)
}

/// Body (braces included) from pre-collected stripped chars;
/// identical semantics to fn_body_stripped_from without
/// re-collecting the whole file per fn (rung15 performance:
/// call-graph edges need one body per unique eligible fn).
fn fn_body_chars(chars: &[char], from: usize) -> String {
    let mut depth_paren = 0i64;
    let mut i = from;
    let open = loop {
        if i >= chars.len() {
            return String::new();
        }
        match chars[i] {
            '(' | '[' => depth_paren += 1,
            ')' | ']' => depth_paren -= 1,
            '{' if depth_paren == 0 => break i,
            ';' if depth_paren == 0 => return String::new(),
            _ => {}
        }
        i += 1;
    };
    let mut depth = 0i64;
    for j in open..chars.len() {
        match chars[j] {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return chars[open..=j].iter().collect();
                }
            }
            _ => {}
        }
    }
    String::new()
}

/// Named test fn body, stripped; empty when not found. Same lookup
/// as check_atlas_selfbind (first `fn <test>(` occurrence).
fn test_fn_body_stripped(src: &str, test: &str) -> String {
    let stripped = strip_rust_comments_strings(src);
    let Some(pos) = stripped.find(&format!("fn {test}(")) else {
        return String::new();
    };
    let char_pos = stripped[..pos].chars().count();
    fn_body_stripped_from(&stripped, char_pos)
}

// ---------------------------------------------------------------- snapshot

type BoundBytes = BTreeMap<String, Vec<u8>>;

/// Canonical manifest bytes: 42 lines sorted bytewise by relpath,
/// `<relpath>\t<sha256>\t<bytes>\n`, LF only.
fn manifest_bytes(files: &BoundBytes) -> Vec<u8> {
    let mut rels: Vec<&String> = files.keys().collect();
    rels.sort();
    let mut out = String::new();
    for rel in rels {
        let data = &files[rel];
        out.push_str(&format!("{rel}\t{}\t{}\n", sha256_hex(data), data.len()));
    }
    out.into_bytes()
}

fn fail_lines(fails: &[String]) -> ExitCode {
    for f in fails {
        println!("FAIL {f}");
    }
    ExitCode::from(1)
}

/// Read the 42 bound files under `root`; each must be a regular
/// file, not a symlink (lstat). Returns bytes or named FAILs.
fn read_bound(root: &Path) -> Result<BoundBytes, Vec<String>> {
    let mut files = BTreeMap::new();
    let mut fails = Vec::new();
    for rel in BOUND {
        let path = root.join(rel);
        match std::fs::symlink_metadata(&path) {
            Err(_) => fails.push(format!("missing:{rel}")),
            Ok(md) if md.file_type().is_symlink() => fails.push(format!("symlink:{rel}")),
            Ok(md) if !md.is_file() => fails.push(format!("missing:{rel}")),
            Ok(_) => match std::fs::read(&path) {
                Ok(data) => {
                    files.insert(rel.to_string(), data);
                }
                Err(e) => fails.push(format!("missing:{rel} ({e})")),
            },
        }
    }
    if fails.is_empty() {
        Ok(files)
    } else {
        Err(fails)
    }
}

fn external_anchor_non_null(v: &Json) -> bool {
    match v {
        Json::Obj(pairs) => pairs.iter().any(|(k, val)| {
            (k == "external_anchor" && *val != Json::Null) || external_anchor_non_null(val)
        }),
        Json::Arr(items) => items.iter().any(external_anchor_non_null),
        _ => false,
    }
}

/// Registry denominator + anchor checks over bound bytes (create
/// and verify both refuse a forged anchor / shrunk denominator).
fn bound_content_checks(files: &BoundBytes) -> Vec<String> {
    let mut fails = Vec::new();
    match files.get(REGISTRY_REL).map(|b| parse_json(b)) {
        Some(Ok(reg)) => {
            let listed: Vec<&str> = reg
                .get("denominator_segments")
                .and_then(|v| v.as_arr())
                .map(|a| a.iter().filter_map(|v| v.as_str()).collect())
                .unwrap_or_default();
            if listed != BOUND[..36].to_vec() {
                fails.push(format!(
                    "registry-denominator:{REGISTRY_REL} denominator_segments != S01-S36 set/order"
                ));
            }
        }
        _ => fails.push(format!("registry-denominator:{REGISTRY_REL} unparseable")),
    }
    match files.get(ANCHOR_REL).map(|b| parse_json(b)) {
        Some(Ok(anchor)) => {
            if external_anchor_non_null(&anchor) {
                fails.push(format!(
                    "external-anchor:{ANCHOR_REL} non-null external_anchor refused (pending Mohamed)"
                ));
            }
        }
        _ => fails.push(format!("external-anchor:{ANCHOR_REL} unparseable")),
    }
    fails
}

struct WalkEntry {
    rel: String,
    is_dir: bool,
    is_symlink: bool,
    is_file: bool,
    mode: u32,
    nlink: u64,
}

fn walk_snapshot(dir: &Path) -> Vec<WalkEntry> {
    fn rec(base: &Path, cur: &Path, out: &mut Vec<WalkEntry>) {
        let Ok(rd) = std::fs::read_dir(cur) else {
            return;
        };
        let mut entries: Vec<_> = rd.filter_map(|e| e.ok()).collect();
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let path = entry.path();
            let Ok(md) = std::fs::symlink_metadata(&path) else {
                continue;
            };
            let rel = path
                .strip_prefix(base)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            let is_symlink = md.file_type().is_symlink();
            out.push(WalkEntry {
                rel,
                is_dir: md.is_dir(),
                is_symlink,
                is_file: md.is_file(),
                mode: md.permissions().mode(),
                nlink: md.nlink(),
            });
            if md.is_dir() && !is_symlink {
                rec(base, &path, out);
            }
        }
    }
    let mut out = Vec::new();
    rec(dir, dir, &mut out);
    out
}

/// Expected directory set inside a snapshot (relative paths).
fn expected_dirs() -> Vec<String> {
    let mut dirs = vec!["files".to_string()];
    for rel in BOUND {
        let mut cur = "files".to_string();
        let parts: Vec<&str> = rel.split('/').collect();
        for part in &parts[..parts.len() - 1] {
            cur = format!("{cur}/{part}");
            if !dirs.contains(&cur) {
                dirs.push(cur.clone());
            }
        }
    }
    dirs.sort();
    dirs
}

/// Full snapshot verification. Ok(fingerprint) or named FAILs.
fn verify_snapshot(dir: &Path, expect: Option<&str>) -> Result<String, Vec<String>> {
    let mut fails: Vec<String> = Vec::new();
    let name = dir
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let root_md = match std::fs::symlink_metadata(dir) {
        Ok(md) => md,
        Err(_) => return Err(vec![format!("missing:{name}")]),
    };
    if root_md.file_type().is_symlink() {
        return Err(vec![format!("symlink:{name}")]);
    }
    if !root_md.is_dir() {
        return Err(vec![format!("missing:{name}")]);
    }
    if root_md.permissions().mode() & 0o222 != 0 {
        fails.push(format!("writable:{name}"));
    }
    let entries = walk_snapshot(dir);
    let exp_dirs = expected_dirs();
    let mut exp_files: Vec<String> = vec!["MANIFEST.tsv".into(), "FINGERPRINT.txt".into()];
    for rel in BOUND {
        exp_files.push(format!("files/{rel}"));
    }
    for e in &entries {
        if e.is_symlink {
            fails.push(format!("symlink:{}", e.rel));
            continue;
        }
        if e.mode & 0o222 != 0 {
            fails.push(format!("writable:{}", e.rel));
        }
        if e.is_dir {
            if !exp_dirs.contains(&e.rel) {
                fails.push(format!("extra:{}", e.rel));
            }
        } else if e.is_file {
            if !exp_files.contains(&e.rel) {
                fails.push(format!("extra:{}", e.rel));
            }
            if e.nlink != 1 {
                fails.push(format!("hardlink:{}", e.rel));
            }
        } else {
            fails.push(format!("extra:{}", e.rel));
        }
    }
    for d in &exp_dirs {
        if !entries
            .iter()
            .any(|e| &e.rel == d && e.is_dir && !e.is_symlink)
        {
            fails.push(format!("missing:{d}"));
        }
    }
    for f in &exp_files {
        if !entries
            .iter()
            .any(|e| &e.rel == f && e.is_file && !e.is_symlink)
        {
            // A symlink in its place is already named symlink:<rel>.
            if !entries.iter().any(|e| &e.rel == f && e.is_symlink) {
                fails.push(format!("missing:{f}"));
            }
        }
    }
    // Bound bytes actually present (regular files only).
    let mut files: BoundBytes = BTreeMap::new();
    for rel in BOUND {
        let path = dir.join("files").join(rel);
        if let Ok(md) = std::fs::symlink_metadata(&path) {
            if md.is_file() && !md.file_type().is_symlink() {
                if let Ok(data) = std::fs::read(&path) {
                    files.insert(rel.to_string(), data);
                }
            }
        }
    }
    let manifest_stored = std::fs::read(dir.join("MANIFEST.tsv")).unwrap_or_default();
    // Parse stored manifest strictly; per-file tamper vs manifest-edit.
    let manifest_text = String::from_utf8_lossy(&manifest_stored).into_owned();
    let mut listed: Vec<(String, String, String)> = Vec::new();
    let mut manifest_wellformed = !manifest_stored.is_empty()
        && manifest_stored.ends_with(b"\n")
        && !manifest_stored.ends_with(b"\n\n")
        && !manifest_stored.contains(&b'\r');
    for line in manifest_text.lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        if parts.len() != 3
            || parts[1].len() != 64
            || !parts[1]
                .chars()
                .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
            || parts[2].is_empty()
            || !parts[2].chars().all(|c| c.is_ascii_digit())
            || (parts[2].len() > 1 && parts[2].starts_with('0'))
        {
            manifest_wellformed = false;
        } else {
            listed.push((parts[0].into(), parts[1].into(), parts[2].into()));
        }
    }
    let mut sorted_bound: Vec<&str> = BOUND.to_vec();
    sorted_bound.sort();
    if listed.len() != 42
        || listed
            .iter()
            .map(|(r, _, _)| r.as_str())
            .collect::<Vec<_>>()
            != sorted_bound
    {
        manifest_wellformed = false;
    }
    if !manifest_wellformed {
        fails.push("manifest-edit:MANIFEST.tsv".to_string());
    } else {
        for (rel, sha, len) in &listed {
            if let Some(data) = files.get(rel) {
                if &sha256_hex(data) != sha || data.len().to_string() != *len {
                    fails.push(format!("tamper:{rel}"));
                }
            }
        }
        // Canonical byte form of the listed entries must equal stored.
        let canonical: String = listed
            .iter()
            .map(|(r, s, l)| format!("{r}\t{s}\t{l}\n"))
            .collect();
        if canonical.as_bytes() != manifest_stored.as_slice() {
            fails.push("manifest-edit:MANIFEST.tsv".to_string());
        }
    }
    if files.len() == 42 {
        fails.extend(bound_content_checks(&files));
    }
    let fingerprint = sha256_hex(&manifest_stored);
    let fp_file = std::fs::read(dir.join("FINGERPRINT.txt")).unwrap_or_default();
    if fp_file != format!("{fingerprint}\n").into_bytes() {
        fails.push("fingerprint-mismatch:FINGERPRINT.txt".to_string());
    }
    let prefix_ok = name
        .strip_prefix("snapshot-")
        .map(|p| p.len() == 32 && fingerprint.starts_with(p))
        .unwrap_or(false);
    if !prefix_ok {
        fails.push(format!("fingerprint-rename:{name}"));
    }
    if let Some(exp) = expect {
        if exp != fingerprint {
            fails.push(format!(
                "fingerprint-mismatch:expected {exp} != computed {fingerprint}"
            ));
        }
    }
    fails.sort();
    fails.dedup();
    if fails.is_empty() {
        Ok(fingerprint)
    } else {
        Err(fails)
    }
}

fn set_modes_readonly(dir: &Path) -> std::io::Result<()> {
    for e in walk_snapshot(dir) {
        let path = dir.join(&e.rel);
        let mode = if e.is_dir { 0o555 } else { 0o444 };
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(mode))?;
    }
    std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o555))
}

fn remove_tree_writable(dir: &Path) {
    fn rec(cur: &Path) {
        if let Ok(md) = std::fs::symlink_metadata(cur) {
            let _ = std::fs::set_permissions(
                cur,
                std::fs::Permissions::from_mode(if md.is_dir() { 0o755 } else { 0o644 }),
            );
            if md.is_dir() && !md.file_type().is_symlink() {
                if let Ok(rd) = std::fs::read_dir(cur) {
                    for e in rd.filter_map(|e| e.ok()) {
                        rec(&e.path());
                    }
                }
            }
        }
    }
    rec(dir);
    let _ = std::fs::remove_dir_all(dir);
}

fn mode_create(live_root: &Path, out_root: &Path) -> ExitCode {
    let pass1 = match read_bound(live_root) {
        Ok(f) => f,
        Err(fails) => return fail_lines(&fails),
    };
    let content_fails = bound_content_checks(&pass1);
    if !content_fails.is_empty() {
        return fail_lines(&content_fails);
    }
    let manifest = manifest_bytes(&pass1);
    let fingerprint = sha256_hex(&manifest);
    let target = out_root.join(format!("snapshot-{}", &fingerprint[..32]));
    if std::fs::symlink_metadata(&target).is_ok() {
        return match verify_snapshot(&target, Some(&fingerprint)) {
            Ok(_) => {
                println!(
                    "EXISTING-VERIFIED snapshot={} fingerprint={fingerprint} 42/42",
                    target.display()
                );
                ExitCode::SUCCESS
            }
            Err(fails) => fail_lines(&fails),
        };
    }
    if let Err(e) = std::fs::create_dir_all(out_root) {
        return fail_lines(&[format!("missing:{} ({e})", out_root.display())]);
    }
    let tmp = out_root.join(format!(
        ".tmp-snapshot-{}-{}",
        std::process::id(),
        &fingerprint[..32]
    ));
    if tmp.exists() {
        remove_tree_writable(&tmp);
    }
    let build = (|| -> std::io::Result<()> {
        for (rel, data) in &pass1 {
            let dest = tmp.join("files").join(rel);
            if let Some(parent) = dest.parent() {
                std::fs::create_dir_all(parent)?;
            }
            std::fs::write(&dest, data)?;
        }
        std::fs::write(tmp.join("MANIFEST.tsv"), &manifest)?;
        std::fs::write(tmp.join("FINGERPRINT.txt"), format!("{fingerprint}\n"))?;
        Ok(())
    })();
    if let Err(e) = build {
        remove_tree_writable(&tmp);
        return fail_lines(&[format!("missing:{} ({e})", tmp.display())]);
    }
    // Pass 2: live must be unchanged and snapshot bytes identical.
    let pass2 = match read_bound(live_root) {
        Ok(f) => f,
        Err(fails) => {
            remove_tree_writable(&tmp);
            return fail_lines(&fails);
        }
    };
    let mut changed: Vec<String> = Vec::new();
    for rel in BOUND {
        let snap = std::fs::read(tmp.join("files").join(rel)).unwrap_or_default();
        if pass1[rel] != pass2[rel] || pass1[rel] != snap {
            changed.push(format!("live-changed:{rel}"));
        }
    }
    if !changed.is_empty() {
        remove_tree_writable(&tmp);
        return fail_lines(&changed);
    }
    if std::fs::symlink_metadata(&target).is_ok() {
        remove_tree_writable(&tmp);
        return match verify_snapshot(&target, Some(&fingerprint)) {
            Ok(_) => {
                println!(
                    "EXISTING-VERIFIED snapshot={} fingerprint={fingerprint} 42/42",
                    target.display()
                );
                ExitCode::SUCCESS
            }
            Err(fails) => fail_lines(&fails),
        };
    }
    if let Err(e) = set_modes_readonly(&tmp).and_then(|_| std::fs::rename(&tmp, &target)) {
        remove_tree_writable(&tmp);
        return fail_lines(&[format!("missing:{} ({e})", target.display())]);
    }
    match verify_snapshot(&target, Some(&fingerprint)) {
        Ok(_) => {
            println!(
                "CREATED snapshot={} fingerprint={fingerprint} 42/42",
                target.display()
            );
            ExitCode::SUCCESS
        }
        Err(fails) => fail_lines(&fails),
    }
}

fn mode_verify(snapshot: &Path, expect: Option<&str>) -> ExitCode {
    match verify_snapshot(snapshot, expect) {
        Ok(fp) => {
            println!("VERIFIED fingerprint={fp} 42/42");
            ExitCode::SUCCESS
        }
        Err(fails) => fail_lines(&fails),
    }
}

fn mode_integrate(snapshot: &Path, live_root: &Path, expect: Option<&str>) -> ExitCode {
    // Rung16 B2/P4: live root = snapshot/files (or inside the
    // snapshot) is provenance laundering, refused by name.
    let snap_c = canonical_or(snapshot);
    let live_c = canonical_or(live_root);
    if live_c == snap_c.join("files") || is_within(&live_c, &snap_c) {
        return fail_lines(&[format!("provenance-root:{}", live_root.display())]);
    }
    let fp = match verify_snapshot(snapshot, expect) {
        Ok(fp) => fp,
        Err(fails) => return fail_lines(&fails),
    };
    let mut drift: Vec<String> = Vec::new();
    for rel in BOUND {
        let snap = std::fs::read(snapshot.join("files").join(rel)).unwrap_or_default();
        let snap_sha = sha256_hex(&snap);
        let live_path = live_root.join(rel);
        match std::fs::symlink_metadata(&live_path) {
            Err(_) => drift.push(format!("DRIFT {rel} snapshot={snap_sha} live=MISSING")),
            Ok(md) if md.file_type().is_symlink() => {
                drift.push(format!("DRIFT {rel} snapshot={snap_sha} live=SYMLINK"))
            }
            Ok(md) if !md.is_file() => {
                drift.push(format!("DRIFT {rel} snapshot={snap_sha} live=NOT-REGULAR"))
            }
            Ok(_) => {
                let live = std::fs::read(&live_path).unwrap_or_default();
                let live_sha = sha256_hex(&live);
                if live_sha != snap_sha {
                    drift.push(format!("DRIFT {rel} snapshot={snap_sha} live={live_sha}"));
                }
            }
        }
    }
    if drift.is_empty() {
        println!("INTEGRATION-ELIGIBLE 0/42 drift fingerprint={fp}");
        ExitCode::SUCCESS
    } else {
        for d in &drift {
            println!("{d}");
        }
        println!("FAIL integrate-drift:{}/42 fingerprint={fp}", drift.len());
        ExitCode::from(1)
    }
}

// ---------------------------------------------------------------- generation

struct TestFn {
    test_file: String,
    /// Full libtest path (module-qualified when nested).
    test: String,
    body_stripped: String,
}

/// Existing #[test] fns of the snapshot test segments. Scanned on
/// comments/strings-stripped text so #[test] markers inside string
/// fixtures are not phantom tests. #\[ignore\]d tests excluded.
fn snapshot_tests(files: &BoundBytes) -> Vec<TestFn> {
    let mut out = Vec::new();
    let mut test_files: Vec<&str> = TEST_SEG_IDX.iter().map(|&i| BOUND[i]).collect();
    test_files.sort();
    for rel in test_files {
        let text = String::from_utf8_lossy(&files[rel]).into_owned();
        let stripped = strip_rust_comments_strings(&text);
        let lines: Vec<&str> = stripped.lines().collect();
        // Char offset of each line start in stripped text.
        let mut line_char_off = Vec::with_capacity(lines.len());
        let mut off = 0usize;
        for line in &lines {
            line_char_off.push(off);
            off += line.chars().count() + 1;
        }
        // Module nesting by brace depth on stripped code.
        let mut mod_stack: Vec<(String, i64)> = Vec::new();
        let mut depth: i64 = 0;
        let mut pending_attrs: Vec<String> = Vec::new();
        for (i, line) in lines.iter().enumerate() {
            let trim = line.trim();
            let depth_before = depth;
            // Pop mods whose closing brace brought depth below entry.
            while let Some((_, entry_depth)) = mod_stack.last() {
                if depth_before < *entry_depth {
                    mod_stack.pop();
                } else {
                    break;
                }
            }
            if trim.starts_with("#[") {
                pending_attrs.push(trim.to_string());
            } else if let Some((kind, name)) = extract_line(line) {
                if kind == "mod" && line.contains('{') {
                    mod_stack.push((name, depth_before + 1));
                } else if kind == "fn"
                    && pending_attrs
                        .iter()
                        .any(|a| a == "#[test]" || a.starts_with("#[test]"))
                    && !pending_attrs.iter().any(|a| a.contains("ignore"))
                {
                    let body = fn_body_stripped_from(&stripped, line_char_off[i]);
                    if !body.is_empty() {
                        let mut path: Vec<String> =
                            mod_stack.iter().map(|(n, _)| n.clone()).collect();
                        path.push(name);
                        out.push(TestFn {
                            test_file: rel.to_string(),
                            test: path.join("::"),
                            body_stripped: body,
                        });
                    }
                }
                if kind == "fn" {
                    pending_attrs.clear();
                }
            } else if !trim.is_empty() && !trim.starts_with("//") {
                // Attribute block ends at first non-attribute item line
                // that is not a fn/mod declaration handled above, unless
                // it is a visibility/qualifier continuation.
                if !pending_attrs.is_empty()
                    && !matches!(trim, "pub" | "async" | "unsafe" | "const")
                {
                    // Keep attrs only across blank/comment/attribute
                    // lines; any other code line clears them, except a
                    // fn signature split over lines (extract_line above
                    // already saw the fn line itself).
                    pending_attrs.clear();
                }
            }
            depth += line.matches('{').count() as i64 - line.matches('}').count() as i64;
        }
    }
    out.sort_by(|a, b| (&a.test_file, &a.test).cmp(&(&b.test_file, &b.test)));
    out.dedup_by(|a, b| a.test_file == b.test_file && a.test == b.test);
    out
}

/// Call sites in stripped text: identifier tokens immediately
/// followed by `(` (rung15 locked rule: no space, no turbofish,
/// no macro `!`). Returns leaf names; resolution to a unique
/// eligible fn happens in the analysis, never guessed here.
fn call_sites(body: &str) -> BTreeSet<String> {
    let chars: Vec<char> = body.chars().collect();
    let mut out = BTreeSet::new();
    let mut i = 0usize;
    while i < chars.len() {
        if is_ident_start(chars[i]) && (i == 0 || !is_ident(chars[i - 1])) {
            let mut j = i;
            while j < chars.len() && is_ident(chars[j]) {
                j += 1;
            }
            if chars.get(j) == Some(&'(') {
                out.insert(chars[i..j].iter().collect());
            }
            i = j;
        } else {
            i += 1;
        }
    }
    out
}

struct Mutation {
    class: &'static str,
    find: String,
    replace: String,
}

/// Deterministic planted fault inside the fn body whose declaration
/// is at 1-based `decl_line`. Scan order (locked): tokens in body
/// position order on stripped code; classes are decimal integer
/// literal +1, boolean flip, spaced comparison-operator swap,
/// spaced arithmetic-operator swap. The mutation must sit on an
/// interior body line; context is that line, expanded alternately
/// previous/next interior line (max 11 lines) until `find` occurs
/// exactly once in the whole segment file.
/// Precomputed per-segment text views so generation over many
/// targets in one segment strips/collects once (semantics of
/// planted_mutations unchanged).
struct SegText<'a> {
    text: &'a str,
    s_chars: Vec<char>,
    lines: Vec<&'a str>,
    line_char_off: Vec<usize>,
    line_byte_off: Vec<usize>,
    char_to_byte: Vec<usize>,
}

impl<'a> SegText<'a> {
    fn new(text: &'a str) -> Self {
        let stripped = strip_rust_comments_strings(text);
        let s_chars: Vec<char> = stripped.chars().collect();
        let lines: Vec<&str> = text.lines().collect();
        let mut line_char_off = Vec::with_capacity(lines.len());
        let mut line_byte_off = Vec::with_capacity(lines.len());
        let (mut coff, mut boff) = (0usize, 0usize);
        for line in &lines {
            line_char_off.push(coff);
            line_byte_off.push(boff);
            coff += line.chars().count() + 1;
            boff += line.len() + 1;
        }
        let char_to_byte: Vec<usize> = text
            .char_indices()
            .map(|(b, _)| b)
            .chain(std::iter::once(text.len()))
            .collect();
        SegText {
            text,
            s_chars,
            lines,
            line_char_off,
            line_byte_off,
            char_to_byte,
        }
    }
}

#[cfg(test)]
fn planted_mutations(text: &str, decl_line: usize) -> Vec<Mutation> {
    planted_mutations_in(&SegText::new(text), decl_line)
}

fn planted_mutations_in(seg: &SegText, decl_line: usize) -> Vec<Mutation> {
    let text = seg.text;
    let s_chars = &seg.s_chars;
    let lines = &seg.lines;
    if decl_line == 0 || decl_line > lines.len() {
        return Vec::new();
    }
    let line_char_off = &seg.line_char_off;
    let line_byte_off = &seg.line_byte_off;
    // Body span in stripped chars.
    let mut depth_paren = 0i64;
    let mut i = line_char_off[decl_line - 1];
    let open = loop {
        if i >= s_chars.len() {
            return Vec::new();
        }
        match s_chars[i] {
            '(' | '[' => depth_paren += 1,
            ')' | ']' => depth_paren -= 1,
            '{' if depth_paren == 0 => break i,
            ';' if depth_paren == 0 => return Vec::new(),
            _ => {}
        }
        i += 1;
    };
    let mut depth = 0i64;
    let mut close = None;
    for j in open..s_chars.len() {
        match s_chars[j] {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(j);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(close) = close else {
        return Vec::new();
    };
    let line_of_char = |c: usize| -> usize {
        // 0-based line index containing char offset c.
        match line_char_off.binary_search(&c) {
            Ok(idx) => idx,
            Err(idx) => idx - 1,
        }
    };
    let open_line = line_of_char(open);
    let close_line = line_of_char(close);
    if close_line <= open_line + 1 {
        return Vec::new();
    }
    // Token scan in position order.
    let mut tokens: Vec<(usize, usize, String, &'static str)> = Vec::new(); // (char start, char end, replacement, class)
    let mut i = open + 1;
    while i < close {
        let c = s_chars[i];
        let prev = if i > 0 { s_chars[i - 1] } else { ' ' };
        if is_ident_start(c) && !is_ident(prev) {
            let mut j = i;
            while j < close && is_ident(s_chars[j]) {
                j += 1;
            }
            let word: String = s_chars[i..j].iter().collect();
            if word == "true" {
                tokens.push((i, j, "false".to_string(), "boolean"));
            } else if word == "false" {
                tokens.push((i, j, "true".to_string(), "boolean"));
            }
            i = j;
            continue;
        }
        if c.is_ascii_digit() && !is_ident(prev) && prev != '.' {
            // Decimal integer literal with optional suffix; skip
            // radix literals and floats (not this mutation class).
            if c == '0' && matches!(s_chars.get(i + 1), Some('x' | 'b' | 'o')) {
                i += 2;
                while i < close && (is_ident(s_chars[i])) {
                    i += 1;
                }
                continue;
            }
            let mut j = i;
            while j < close && (s_chars[j].is_ascii_digit() || s_chars[j] == '_') {
                j += 1;
            }
            let digits: String = s_chars[i..j].iter().collect();
            let mut k = j;
            while k < close && is_ident(s_chars[k]) {
                k += 1;
            }
            let suffix: String = s_chars[j..k].iter().collect();
            let is_float = (s_chars.get(j) == Some(&'.')
                && s_chars
                    .get(j + 1)
                    .map(|c| c.is_ascii_digit())
                    .unwrap_or(false))
                || suffix.starts_with('e')
                || suffix.starts_with('E');
            if !is_float {
                if let Ok(v) = digits.replace('_', "").parse::<u128>() {
                    if let Some(v1) = v.checked_add(1) {
                        tokens.push((i, k, format!("{v1}{suffix}"), "numeric"));
                    }
                }
            }
            i = k.max(j);
            continue;
        }
        if c == ' ' {
            // Spaced operators only (generics/deref/refs excluded).
            let rest: String = s_chars[i..close.min(i + 4)].iter().collect();
            let ops: [(&str, &str, &str); 11] = [
                (" == ", " != ", "comparison"),
                (" != ", " == ", "comparison"),
                (" <= ", " >= ", "comparison"),
                (" >= ", " <= ", "comparison"),
                (" < ", " > ", "comparison"),
                (" > ", " < ", "comparison"),
                (" + ", " - ", "arithmetic"),
                (" - ", " + ", "arithmetic"),
                (" * ", " / ", "arithmetic"),
                (" / ", " * ", "arithmetic"),
                (" % ", " * ", "arithmetic"),
            ];
            let mut matched = false;
            for (op, rep, class) in ops {
                if rest.starts_with(op) {
                    tokens.push((i, i + op.chars().count(), rep.to_string(), class));
                    i += op.chars().count() - 1;
                    matched = true;
                    break;
                }
            }
            if matched {
                continue;
            }
        }
        i += 1;
    }
    let char_to_byte = &seg.char_to_byte;
    let mut found: Vec<Mutation> = Vec::new();
    for (tok_start, tok_end, replacement, class) in tokens {
        if found.iter().any(|m: &Mutation| m.class == class) {
            continue;
        }
        let tok_line = line_of_char(tok_start);
        if tok_line <= open_line || tok_line >= close_line {
            continue;
        }
        if lines[tok_line].trim_start().starts_with("#[") {
            continue;
        }
        // Byte offsets of the token in the original text. Stripped
        // text preserves char count; map char offset to byte offset
        // via the original text's char indices.
        let tok_byte_start = char_to_byte[tok_start];
        let tok_byte_end = char_to_byte[tok_end];
        let mut lo = tok_line;
        let mut hi = tok_line;
        for step in 0..=10usize {
            let find = lines[lo..=hi].join("\n");
            if text.matches(&find).count() == 1 {
                let ctx_start = line_byte_off[lo];
                let rel_start = tok_byte_start - ctx_start;
                let rel_end = tok_byte_end - ctx_start;
                if rel_end > find.len() {
                    break;
                }
                let mut replace = String::new();
                replace.push_str(&find[..rel_start]);
                replace.push_str(&replacement);
                replace.push_str(&find[rel_end..]);
                if replace != find
                    && !found
                        .iter()
                        .any(|m: &Mutation| m.find == find && m.replace == replace)
                {
                    found.push(Mutation {
                        class,
                        find,
                        replace,
                    });
                }
                break;
            }
            if step == 10 {
                break;
            }
            // Expand alternately previous, next, staying interior.
            let expand_prev = step % 2 == 0;
            if expand_prev && lo > open_line + 1 {
                lo -= 1;
            } else if !expand_prev && hi + 1 < close_line {
                hi += 1;
            } else if lo > open_line + 1 {
                lo -= 1;
            } else if hi + 1 < close_line {
                hi += 1;
            } else {
                break;
            }
        }
    }
    found
}

/// First planted mutation in locked scan order (unit tests);
/// generation uses all classes.
#[cfg(test)]
fn planted_mutation(text: &str, decl_line: usize) -> Option<Mutation> {
    planted_mutations(text, decl_line).into_iter().next()
}

struct Floors {
    f: usize,
    o: usize,
    d: usize,
    floor_obl: usize,
    floor_distinct: usize,
    shortfall_obl: usize,
    shortfall_distinct: usize,
}

fn eligible_segment(idx: usize) -> bool {
    idx < 36 && idx != 17 && idx != 34 && !TEST_SEG_IDX.contains(&idx)
}

struct Analysis {
    fp: String,
    files: BoundBytes,
    texts: BTreeMap<String, String>,
    floors: Floors,
    need: usize,
    targeted: BTreeMap<usize, Vec<String>>,
    tests: Vec<TestFn>,
    /// Unique leaf among eligible segments -> (segment idx, line).
    unique_leaf: BTreeMap<String, (usize, usize)>,
    /// Per test (parallel to `tests`): reachable target leaf ->
    /// (distance, intermediate leaf at distance 2). Precomputed
    /// once; chosen_test is then a map lookup per test.
    test_reach: Vec<BTreeMap<String, (usize, Option<String>)>>,
}

/// Snapshot-only analysis shared by gen-obligations and
/// verify-flips: F/O/D/floors/need, targeted names, call graph.
/// Identical floor arithmetic to rung13/14; never hardcoded,
/// never from registry totals.
fn analyze(snapshot: &Path, expect: Option<&str>) -> Result<Analysis, Vec<String>> {
    let fp = verify_snapshot(snapshot, expect)?;
    let mut files: BoundBytes = BTreeMap::new();
    for rel in BOUND {
        match std::fs::read(snapshot.join("files").join(rel)) {
            Ok(data) => {
                files.insert(rel.to_string(), data);
            }
            Err(_) => return Err(vec![format!("missing:files/{rel}")]),
        }
    }
    let texts: BTreeMap<String, String> = files
        .iter()
        .map(|(k, v)| (k.clone(), String::from_utf8_lossy(v).into_owned()))
        .collect();
    let mut seg_fns: Vec<Vec<(String, usize)>> = Vec::new();
    let mut f_total = 0usize;
    for rel in &BOUND[..36] {
        let fns = extracted_fns(&texts[*rel]);
        f_total += fns.len();
        seg_fns.push(fns);
    }
    let registry = match parse_json(&files[REGISTRY_REL]) {
        Ok(v) => v,
        Err(e) => return Err(vec![format!("registry-denominator:{REGISTRY_REL} {e}")]),
    };
    let mut fails = Vec::new();
    if let Some(bindings) = registry.get("bindings").and_then(|v| v.as_arr()) {
        for (idx, rel) in BOUND[..36].iter().enumerate() {
            match bindings
                .iter()
                .find(|b| b.get("source").and_then(|v| v.as_str()) == Some(rel))
            {
                Some(b) => {
                    let bound_sha = b.get("sha256").and_then(|v| v.as_str()).unwrap_or("");
                    if bound_sha == sha256_hex(&files[*rel]) {
                        let reg_count = b.get("fn_count").and_then(|v| v.as_usize());
                        if reg_count != Some(seg_fns[idx].len()) {
                            fails.push(format!(
                                "extraction-mismatch:{rel} extracted {} != registry fn_count {:?}",
                                seg_fns[idx].len(),
                                reg_count
                            ));
                        }
                    }
                }
                None => fails.push(format!("registry-binding:{rel} no binding entry")),
            }
        }
    } else {
        fails.push(format!("registry-binding:{REGISTRY_REL} no bindings array"));
    }
    if !fails.is_empty() {
        return Err(fails);
    }
    let obligations_doc = match parse_json(&files[OBLIGATIONS_REL]) {
        Ok(v) => v,
        Err(e) => return Err(vec![format!("obligations:{OBLIGATIONS_REL} {e}")]),
    };
    let obligations: Vec<Json> = obligations_doc
        .get("obligations")
        .and_then(|v| v.as_arr())
        .map(|a| a.to_vec())
        .unwrap_or_default();
    let o_total = obligations.len();
    let slug_to_idx: BTreeMap<String, usize> = BOUND[..36]
        .iter()
        .enumerate()
        .map(|(i, rel)| (slug(rel), i))
        .collect();
    let mut targeted: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut distinct: Vec<(usize, String)> = Vec::new();
    let mut test_body_cache: BTreeMap<(String, String), String> = BTreeMap::new();
    for obl in &obligations {
        let seg_slug = obl.get("segment").and_then(|v| v.as_str()).unwrap_or("");
        let Some(&idx) = slug_to_idx.get(seg_slug) else {
            continue;
        };
        let targets: Vec<String> = obl
            .get("target_fns")
            .and_then(|v| v.as_arr())
            .map(|a| {
                a.iter()
                    .filter_map(|v| v.as_str().map(|s| s.to_string()))
                    .collect()
            })
            .unwrap_or_default();
        for t in &targets {
            let leaf = t.rsplit("::").next().unwrap_or(t).to_string();
            let entry = targeted.entry(idx).or_default();
            if !entry.contains(&leaf) {
                entry.push(leaf);
            }
            if !entry.contains(t) {
                entry.push(t.clone());
            }
        }
        if !eligible_segment(idx) || targets.len() > 4 {
            continue;
        }
        let test_file = obl.get("test_file").and_then(|v| v.as_str()).unwrap_or("");
        let test = obl.get("test").and_then(|v| v.as_str()).unwrap_or("");
        let Some(test_text) = texts.get(test_file) else {
            continue;
        };
        if !BOUND.contains(&test_file) {
            continue;
        }
        let body = test_body_cache
            .entry((test_file.to_string(), test.to_string()))
            .or_insert_with(|| test_fn_body_stripped(test_text, test))
            .clone();
        for t in &targets {
            let leaf = t.rsplit("::").next().unwrap_or(t);
            let extracted = seg_fns[idx].iter().any(|(n, _)| n == t);
            if extracted && contains_word(&body, leaf) {
                let pair = (idx, t.clone());
                if !distinct.contains(&pair) {
                    distinct.push(pair);
                }
            }
        }
    }
    let d_total = distinct.len();
    let floor_obl = usize::max(260, (198 * f_total).div_ceil(1000));
    let floor_distinct = usize::max(130, f_total.div_ceil(10));
    let floors = Floors {
        f: f_total,
        o: o_total,
        d: d_total,
        floor_obl,
        floor_distinct,
        shortfall_obl: floor_obl.saturating_sub(o_total),
        shortfall_distinct: floor_distinct.saturating_sub(d_total),
    };
    let need = floors.shortfall_obl.max(floors.shortfall_distinct);
    // Call graph (rung15 locked rule). Nodes: extracted fns in
    // eligible segments; a leaf resolves iff exactly one eligible
    // extracted fn has it. Duplicate leaves resolve to nothing.
    let mut leaf_count: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, fns) in seg_fns.iter().enumerate() {
        if eligible_segment(idx) {
            for (name, _) in fns {
                *leaf_count.entry(name.clone()).or_insert(0) += 1;
            }
        }
    }
    let mut unique_leaf: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for (idx, fns) in seg_fns.iter().enumerate() {
        if eligible_segment(idx) {
            for (name, line) in fns {
                if leaf_count.get(name) == Some(&1) {
                    unique_leaf.insert(name.clone(), (idx, *line));
                }
            }
        }
    }
    let resolve = |body: &str, unique: &BTreeMap<String, (usize, usize)>| -> BTreeSet<String> {
        call_sites(body)
            .into_iter()
            .filter(|leaf| unique.contains_key(leaf))
            .collect()
    };
    let tests = snapshot_tests(&files);
    let test_calls: Vec<BTreeSet<String>> = tests
        .iter()
        .map(|t| resolve(&t.body_stripped, &unique_leaf))
        .collect();
    // fn->fn edges: body of each unique eligible fn, stripped.
    let mut seg_cache: BTreeMap<usize, (Vec<char>, Vec<usize>)> = BTreeMap::new();
    let mut fn_calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (leaf, (idx, line)) in &unique_leaf {
        let (chars, line_offs) = seg_cache.entry(*idx).or_insert_with(|| {
            let stripped = strip_rust_comments_strings(&texts[BOUND[*idx]]);
            let mut offs = Vec::new();
            let mut off = 0usize;
            for l in stripped.lines() {
                offs.push(off);
                off += l.chars().count() + 1;
            }
            (stripped.chars().collect(), offs)
        });
        let line_off = line_offs.get(line - 1).copied().unwrap_or(0);
        let body = fn_body_chars(chars, line_off);
        let mut calls = resolve(&body, &unique_leaf);
        calls.remove(leaf);
        fn_calls.insert(leaf.clone(), calls);
    }
    let test_reach: Vec<BTreeMap<String, (usize, Option<String>)>> = test_calls
        .iter()
        .map(|calls| {
            let mut reach: BTreeMap<String, (usize, Option<String>)> = BTreeMap::new();
            for target in calls {
                reach.insert(target.clone(), (1, None));
            }
            for x in calls {
                if let Some(targets) = fn_calls.get(x) {
                    for target in targets {
                        if target == x || reach.contains_key(target) {
                            continue;
                        }
                        // Intermediate tie-break: smallest
                        // (segment, fn) bytewise.
                        let cand_key = (BOUND[unique_leaf[x.as_str()].0], x.clone());
                        let replace = match reach.get(target) {
                            None => true,
                            Some((2, Some(prev))) => {
                                cand_key < (BOUND[unique_leaf[prev.as_str()].0], prev.clone())
                            }
                            _ => false,
                        };
                        if replace {
                            reach.insert(target.clone(), (2, Some(x.clone())));
                        }
                    }
                }
            }
            reach
        })
        .collect();
    Ok(Analysis {
        fp,
        files,
        texts,
        floors,
        need,
        targeted,
        tests,
        unique_leaf,
        test_reach,
    })
}

/// Locked test choice for a unique-leaf target: eligible tests
/// reach it at distance 1 (direct resolved call) or 2 (test calls
/// X, X calls target, X != target); sorted by (distance, test_file
/// bytewise, test name bytewise), first chosen. That sort is the
/// whole rule. Intermediate tie-break within the chosen test at
/// distance 2: smallest (intermediate segment, fn) bytewise.
fn chosen_test(a: &Analysis, target: &str) -> Option<(usize, usize, Option<String>)> {
    let mut options: Vec<(usize, String, String, usize, Option<String>)> = Vec::new();
    for (ti, test) in a.tests.iter().enumerate() {
        if let Some((distance, intermediate)) = a.test_reach[ti].get(target) {
            options.push((
                *distance,
                test.test_file.clone(),
                test.test.clone(),
                ti,
                intermediate.clone(),
            ));
        }
    }
    options.sort();
    options
        .into_iter()
        .next()
        .map(|(distance, _, _, ti, intermediate)| (ti, distance, intermediate))
}

#[derive(Clone)]
struct Cand {
    id: String,
    segment: String,
    fn_name: String,
    line: usize,
    test_file: String,
    test: String,
    distance: usize,
    intermediate_segment: Option<String>,
    intermediate_fn: Option<String>,
    mutation_class: String,
    find: String,
    replace: String,
}

fn candidate_id(segment: &str, fn_name: &str, find: &str, replace: &str) -> String {
    let src = format!("{segment}\n{fn_name}\n{find}\n{replace}\n");
    format!("gen-{}", &sha256_hex(src.as_bytes())[..16])
}

/// Deterministic candidate generation, locked rule: eligible
/// segment, unique leaf, not already targeted, call-graph chosen
/// test, up to one planted mutation per enumerated class per fn
/// (distinct credit stays 1 per (segment, fn) at counting time).
/// Sorted by (segment, fn, find, replace).
fn generate_candidates(a: &Analysis) -> Vec<Cand> {
    let mut cands: Vec<Cand> = Vec::new();
    let mut seg_cache: BTreeMap<usize, SegText> = BTreeMap::new();
    for (leaf, (idx, line)) in &a.unique_leaf {
        if a.targeted
            .get(idx)
            .map(|v| v.contains(leaf))
            .unwrap_or(false)
        {
            continue;
        }
        let Some((ti, distance, intermediate)) = chosen_test(a, leaf) else {
            continue;
        };
        let rel = BOUND[*idx];
        let seg = seg_cache
            .entry(*idx)
            .or_insert_with(|| SegText::new(&a.texts[rel]));
        for m in planted_mutations_in(seg, *line) {
            cands.push(Cand {
                id: candidate_id(rel, leaf, &m.find, &m.replace),
                segment: rel.to_string(),
                fn_name: leaf.clone(),
                line: *line,
                test_file: a.tests[ti].test_file.clone(),
                test: a.tests[ti].test.clone(),
                distance,
                intermediate_segment: intermediate
                    .as_ref()
                    .map(|x| BOUND[a.unique_leaf[x.as_str()].0].to_string()),
                intermediate_fn: intermediate.clone(),
                mutation_class: m.class.to_string(),
                find: m.find,
                replace: m.replace,
            });
        }
    }
    cands.sort_by(|x, y| {
        (&x.segment, &x.fn_name, &x.find, &x.replace)
            .cmp(&(&y.segment, &y.fn_name, &y.find, &y.replace))
    });
    cands.dedup_by(|x, y| x.id == y.id);
    cands
}

fn pool_stats(cands: &[Cand]) -> (usize, usize, usize) {
    // (distinct targets, cap_max, segments spanned)
    let mut per_segment: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for c in cands {
        per_segment
            .entry(c.segment.as_str())
            .or_default()
            .insert(c.fn_name.as_str());
    }
    let distinct: usize = per_segment.values().map(|s| s.len()).sum();
    let cap_max: usize = per_segment.values().map(|s| usize::min(4, s.len())).sum();
    (distinct, cap_max, per_segment.len())
}

fn mode_gen(snapshot: &Path, expect: Option<&str>, out: &Path) -> ExitCode {
    let a = match analyze(snapshot, expect) {
        Ok(a) => a,
        Err(fails) => return fail_lines(&fails),
    };
    let fp = &a.fp;
    println!(
        "FLOORS F={} O={} D={} floor_obl={} floor_distinct={} shortfall_obl={} shortfall_distinct={} need={} fingerprint={fp}",
        a.floors.f,
        a.floors.o,
        a.floors.d,
        a.floors.floor_obl,
        a.floors.floor_distinct,
        a.floors.shortfall_obl,
        a.floors.shortfall_distinct,
        a.need
    );
    let cands = generate_candidates(&a);
    let mut out_text = String::new();
    for c in &cands {
        let inter_seg = match &c.intermediate_segment {
            Some(s) => format!("\"{}\"", json_escape(s)),
            None => "null".to_string(),
        };
        let inter_fn = match &c.intermediate_fn {
            Some(s) => format!("\"{}\"", json_escape(s)),
            None => "null".to_string(),
        };
        out_text.push_str(&format!(
            "{{\"id\":\"{}\",\"segment\":\"{}\",\"fn\":\"{}\",\"line\":{},\"test_file\":\"{}\",\"test\":\"{}\",\"distance\":{},\"intermediate_segment\":{},\"intermediate_fn\":{},\"mutation_class\":\"{}\",\"find\":\"{}\",\"replace\":\"{}\"}}\n",
            c.id,
            json_escape(&c.segment),
            json_escape(&c.fn_name),
            c.line,
            json_escape(&c.test_file),
            json_escape(&c.test),
            c.distance,
            inter_seg,
            inter_fn,
            json_escape(&c.mutation_class),
            json_escape(&c.find),
            json_escape(&c.replace),
        ));
    }
    if let Some(parent) = out.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }
    if let Err(e) = std::fs::write(out, &out_text) {
        return fail_lines(&[format!("missing:{} ({e})", out.display())]);
    }
    let (distinct, cap_max, segments) = pool_stats(&cands);
    println!(
        "CANDIDATES {} distinct_targets={distinct} cap_max={cap_max} segments={segments} need={} sha256={} fingerprint={fp}",
        cands.len(),
        a.need,
        sha256_hex(out_text.as_bytes())
    );
    // Locked pool bars, applied to the generated pool here; the
    // effective pool after baseline pre-check exclusion can only
    // shrink, so a generated-pool failure is a B3 failure, while a
    // generated-pool pass still needs the pre-check to confirm.
    let mut fails = Vec::new();
    let min_candidates = if a.need == 0 { 36 } else { 3 * a.need };
    if cands.len() < min_candidates {
        fails.push(format!(
            "candidate-shortfall:{}<{} need={} fingerprint={fp}",
            cands.len(),
            min_candidates,
            a.need
        ));
    }
    let cap_need = a.need + usize::max(12, a.need.div_ceil(4));
    if cap_max < cap_need {
        fails.push(format!(
            "cap-max:{cap_max}<{cap_need} need={} fingerprint={fp}",
            a.need
        ));
    }
    if segments < 8 {
        fails.push(format!("pool-segments:{segments}<8 fingerprint={fp}"));
    }
    if fails.is_empty() {
        ExitCode::SUCCESS
    } else {
        fail_lines(&fails)
    }
}

// ---------------------------------------------------------------- verify-flips

fn json_str(v: &Json, key: &str) -> Option<String> {
    v.get(key).and_then(|x| x.as_str()).map(|s| s.to_string())
}

/// Token-value multiset of one mutation class in stripped text,
/// for equivalent-mutant detection: a mutation whose class token
/// values are unchanged (1 -> 01, 1 -> 1_0, true -> true with
/// whitespace change, == -> ==) is equivalent, never a kill.
fn class_token_values(stripped: &str, class: &str) -> Vec<String> {
    let chars: Vec<char> = stripped.chars().collect();
    let mut out: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        let prev = if i > 0 { chars[i - 1] } else { ' ' };
        if is_ident_start(c) && !is_ident(prev) {
            let mut j = i;
            while j < chars.len() && is_ident(chars[j]) {
                j += 1;
            }
            let word: String = chars[i..j].iter().collect();
            if class == "boolean" && (word == "true" || word == "false") {
                out.push(word);
            }
            i = j;
            continue;
        }
        if c.is_ascii_digit() && !is_ident(prev) && prev != '.' {
            if c == '0' && matches!(chars.get(i + 1), Some('x' | 'b' | 'o')) {
                // Radix literal value, normalized.
                let radix = match chars[i + 1] {
                    'x' => 16,
                    'b' => 2,
                    _ => 8,
                };
                let mut j = i + 2;
                while j < chars.len() && (chars[j].is_ascii_alphanumeric() || chars[j] == '_') {
                    j += 1;
                }
                let raw: String = chars[i + 2..j].iter().collect::<String>().replace('_', "");
                if class == "numeric" {
                    match u128::from_str_radix(&raw, radix) {
                        Ok(v) => out.push(format!("n{v}")),
                        Err(_) => out.push(format!("raw{raw}")),
                    }
                }
                i = j;
                continue;
            }
            let mut j = i;
            while j < chars.len() && (chars[j].is_ascii_digit() || chars[j] == '_') {
                j += 1;
            }
            let digits: String = chars[i..j].iter().collect::<String>().replace('_', "");
            let mut k = j;
            while k < chars.len() && is_ident(chars[k]) {
                k += 1;
            }
            if class == "numeric" {
                match digits.parse::<u128>() {
                    Ok(v) => out.push(format!("n{v}")),
                    Err(_) => out.push(format!("raw{digits}")),
                }
            }
            i = k.max(j);
            continue;
        }
        if c == ' ' && (class == "comparison" || class == "arithmetic") {
            let rest: String = chars[i..usize::min(chars.len(), i + 4)].iter().collect();
            let ops: [&str; 11] = [
                " == ", " != ", " <= ", " >= ", " < ", " > ", " + ", " - ", " * ", " / ", " % ",
            ];
            let mut matched = false;
            for op in ops {
                if rest.starts_with(op) {
                    let is_comparison =
                        matches!(op, " == " | " != " | " <= " | " >= " | " < " | " > ");
                    if (class == "comparison") == is_comparison {
                        out.push(op.trim().to_string());
                    }
                    i += op.chars().count() - 1;
                    matched = true;
                    break;
                }
            }
            if matched {
                continue;
            }
        }
        i += 1;
    }
    out.sort();
    out
}

/// True when find->replace changes exactly the declared class's
/// token values and nothing else token-wise; false when the
/// mutation is equivalent (class values unchanged) — the caller
/// names the failure class.
fn mutation_is_equivalent(find: &str, replace: &str, class: &str) -> bool {
    if find == replace {
        return true;
    }
    let f = strip_rust_comments_strings(find);
    let r = strip_rust_comments_strings(replace);
    if f.split_whitespace().collect::<Vec<_>>() == r.split_whitespace().collect::<Vec<_>>() {
        return true;
    }
    class_token_values(&f, class) == class_token_values(&r, class)
}

/// (open_line, close_line) 0-based of the fn body declared at
/// 1-based `decl_line`, on stripped text; None when no body.
fn fn_body_lines(text: &str, decl_line: usize) -> Option<(usize, usize)> {
    let stripped = strip_rust_comments_strings(text);
    let chars: Vec<char> = stripped.chars().collect();
    let mut line_char_off = Vec::new();
    let mut off = 0usize;
    for line in text.lines() {
        line_char_off.push(off);
        off += line.chars().count() + 1;
    }
    if decl_line == 0 || decl_line > line_char_off.len() {
        return None;
    }
    let mut depth_paren = 0i64;
    let mut i = line_char_off[decl_line - 1];
    let open = loop {
        if i >= chars.len() {
            return None;
        }
        match chars[i] {
            '(' | '[' => depth_paren += 1,
            ')' | ']' => depth_paren -= 1,
            '{' if depth_paren == 0 => break i,
            ';' if depth_paren == 0 => return None,
            _ => {}
        }
        i += 1;
    };
    let mut depth = 0i64;
    let mut close = None;
    for j in open..chars.len() {
        match chars[j] {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(j);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close?;
    let line_of = |c: usize| match line_char_off.binary_search(&c) {
        Ok(idx) => idx,
        Err(idx) => idx - 1,
    };
    Some((line_of(open), line_of(close)))
}

fn read_jsonl(path: &Path, what: &str) -> Result<Vec<Json>, Vec<String>> {
    let data =
        std::fs::read(path).map_err(|e| vec![format!("missing:{} ({e})", path.display())])?;
    let text = String::from_utf8_lossy(&data);
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        match parse_json(line.as_bytes()) {
            Ok(v) => out.push(v),
            Err(e) => {
                return Err(vec![format!(
                    "unparseable-{what}:{} line {} {e}",
                    path.display(),
                    n + 1
                )])
            }
        }
    }
    Ok(out)
}

/// Mechanical flip-record verifier (rung15 B5 residual closure):
/// derives the counted set from snapshot + candidates + flip
/// records + per-leg output files; counted numbers are
/// tool-derived, never claim-file-derived. Every forgery class is
/// refused by name with nonzero exit.
fn mode_verify_flips(
    snapshot: &Path,
    expect: Option<&str>,
    candidates_path: &Path,
    flip_path: &Path,
    outputs: &Path,
) -> ExitCode {
    let a = match analyze(snapshot, expect) {
        Ok(a) => a,
        Err(fails) => return fail_lines(&fails),
    };
    let fp = a.fp.clone();
    if let Some(want) = expect {
        if want != fp {
            return fail_lines(&[format!("fingerprint-mismatch:{fp}!={want}")]);
        }
    }
    let cand_json = match read_jsonl(candidates_path, "candidates") {
        Ok(v) => v,
        Err(fails) => return fail_lines(&fails),
    };
    let flip_json = match read_jsonl(flip_path, "flip-results") {
        Ok(v) => v,
        Err(fails) => return fail_lines(&fails),
    };
    let mut fails: Vec<String> = Vec::new();
    // ---- candidates: recompute everything
    let mut cands: Vec<Cand> = Vec::new();
    let mut seen_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_tuples: BTreeSet<(String, String, String, String)> = BTreeSet::new();
    for v in &cand_json {
        let (Some(id), Some(segment), Some(fn_name), Some(find), Some(replace)) = (
            json_str(v, "id"),
            json_str(v, "segment"),
            json_str(v, "fn"),
            json_str(v, "find"),
            json_str(v, "replace"),
        ) else {
            fails.push("forged-id:<missing-fields>".to_string());
            continue;
        };
        if !seen_ids.insert(id.clone()) {
            fails.push(format!("duplicate-record:{id}"));
            continue;
        }
        if !seen_tuples.insert((
            segment.clone(),
            fn_name.clone(),
            find.clone(),
            replace.clone(),
        )) {
            fails.push(format!("renamed-duplicate:{id}"));
            continue;
        }
        if candidate_id(&segment, &fn_name, &find, &replace) != id {
            fails.push(format!("forged-id:{id}"));
            continue;
        }
        let seg_idx = BOUND[..36].iter().position(|r| *r == segment);
        let Some(seg_idx) = seg_idx.filter(|i| eligible_segment(*i)) else {
            fails.push(format!("ineligible-target:{id}"));
            continue;
        };
        let line = v.get("line").and_then(|x| x.as_usize()).unwrap_or(0);
        if a.unique_leaf.get(&fn_name) != Some(&(seg_idx, line)) {
            // Not extracted at that line, or duplicate leaf name.
            fails.push(format!("ineligible-target:{id}"));
            continue;
        }
        if a.targeted
            .get(&seg_idx)
            .map(|t| t.contains(&fn_name))
            .unwrap_or(false)
        {
            fails.push(format!("already-obligated:{id}"));
            continue;
        }
        let mutation_class = json_str(v, "mutation_class").unwrap_or_default();
        if !["numeric", "boolean", "comparison", "arithmetic"].contains(&mutation_class.as_str()) {
            fails.push(format!("mutation-class:{id}"));
            continue;
        }
        if mutation_is_equivalent(&find, &replace, &mutation_class) {
            fails.push(format!("equivalent-mutant:{id}"));
            continue;
        }
        let seg_text = &a.texts[&segment];
        if seg_text.matches(&find).count() != 1 {
            fails.push(format!("non-unique-find:{id}"));
            continue;
        }
        // Mutation placement: find's lines strictly inside fn body.
        let find_pos = seg_text.find(&find).unwrap();
        let find_lo = seg_text[..find_pos].matches('\n').count();
        let find_hi = find_lo + find.matches('\n').count();
        match fn_body_lines(seg_text, line) {
            Some((open_line, close_line)) if find_lo > open_line && find_hi < close_line => {}
            _ => {
                fails.push(format!("mutation-outside-body:{id}"));
                continue;
            }
        }
        // The declared class must actually be the class that
        // changes, and no other class's token values may change.
        let f_stripped = strip_rust_comments_strings(&find);
        let r_stripped = strip_rust_comments_strings(&replace);
        let mut class_ok = true;
        for class in ["numeric", "boolean", "comparison", "arithmetic"] {
            let changed =
                class_token_values(&f_stripped, class) != class_token_values(&r_stripped, class);
            if changed != (class == mutation_class) {
                class_ok = false;
            }
        }
        if !class_ok {
            fails.push(format!("mutation-class:{id}"));
            continue;
        }
        // Test choice recomputed by the locked call-graph rule.
        let Some((ti, distance, intermediate)) = chosen_test(&a, &fn_name) else {
            fails.push(format!("test-not-reaching:{id}"));
            continue;
        };
        let want_test_file = &a.tests[ti].test_file;
        let want_test = &a.tests[ti].test;
        let want_inter_seg = intermediate
            .as_ref()
            .map(|x| BOUND[a.unique_leaf[x.as_str()].0].to_string());
        if json_str(v, "test_file").as_deref() != Some(want_test_file.as_str())
            || json_str(v, "test").as_deref() != Some(want_test.as_str())
            || v.get("distance").and_then(|x| x.as_usize()) != Some(distance)
            || json_str(v, "intermediate_fn") != intermediate
            || json_str(v, "intermediate_segment") != want_inter_seg
        {
            fails.push(format!("test-not-reaching:{id}"));
            continue;
        }
        cands.push(Cand {
            id,
            segment,
            fn_name,
            line,
            test_file: want_test_file.clone(),
            test: want_test.clone(),
            distance,
            intermediate_segment: want_inter_seg,
            intermediate_fn: intermediate,
            mutation_class,
            find,
            replace,
        });
    }
    // Candidates file must be in locked sorted order.
    let mut sorted = cands.clone();
    sorted.sort_by(|x, y| {
        (&x.segment, &x.fn_name, &x.find, &x.replace)
            .cmp(&(&y.segment, &y.fn_name, &y.find, &y.replace))
    });
    if sorted.iter().map(|c| &c.id).collect::<Vec<_>>()
        != cands.iter().map(|c| &c.id).collect::<Vec<_>>()
    {
        fails.push("candidate-order:candidates".to_string());
    }
    let cand_by_id: BTreeMap<&str, &Cand> = cands.iter().map(|c| (c.id.as_str(), c)).collect();

    // ---- flip records
    struct Rec {
        id: String,
        classification: String,
        attempt_order: Option<usize>,
        derived_counted: bool,
    }
    let mut recs: Vec<Rec> = Vec::new();
    let mut seen_rec_ids: BTreeSet<String> = BTreeSet::new();
    let mut excluded: BTreeSet<String> = BTreeSet::new();
    let output_text = |v: &Json,
                       key: &str,
                       hash_key: &str,
                       id: &str,
                       fails: &mut Vec<String>|
     -> Option<String> {
        let name = json_str(v, key)?;
        if name.contains('/') || name.contains('\\') || name.contains("..") {
            fails.push(format!("output-hash-mismatch:{id}"));
            return None;
        }
        let data = match std::fs::read(outputs.join(&name)) {
            Ok(d) => d,
            Err(_) => {
                fails.push(format!("output-hash-mismatch:{id}"));
                return None;
            }
        };
        if json_str(v, hash_key).as_deref() != Some(sha256_hex(&data).as_str()) {
            fails.push(format!("output-hash-mismatch:{id}"));
            return None;
        }
        Some(String::from_utf8_lossy(&data).into_owned())
    };
    for v in &flip_json {
        let Some(id) = json_str(v, "id") else {
            fails.push("unknown-id:<missing>".to_string());
            continue;
        };
        if !seen_rec_ids.insert(id.clone()) {
            let this_class = json_str(v, "classification").unwrap_or_default();
            let prior_class = recs
                .iter()
                .find(|r| r.id == id)
                .map(|r| r.classification.clone())
                .unwrap_or_default();
            if (prior_class == "baseline-excluded" && this_class == "counted")
                || (prior_class == "counted" && this_class == "baseline-excluded")
            {
                fails.push(format!("baseline-excluded-counted:{id}"));
            } else {
                fails.push(format!("duplicate-record:{id}"));
            }
            continue;
        }
        let Some(cand) = cand_by_id.get(id.as_str()) else {
            // A record for a candidate that failed candidate
            // validation, or not in the file at all.
            if seen_ids.contains(&id) {
                fails.push(format!("ineligible-target:{id}"));
            } else {
                fails.push(format!("unknown-id:{id}"));
            }
            continue;
        };
        let classification = json_str(v, "classification").unwrap_or_default();
        let attempt_order = v.get("attempt_order").and_then(|x| x.as_usize());
        // Record identity fields must match the candidate.
        if json_str(v, "segment").as_deref() != Some(cand.segment.as_str())
            || json_str(v, "fn").as_deref() != Some(cand.fn_name.as_str())
            || json_str(v, "test_file").as_deref() != Some(cand.test_file.as_str())
            || json_str(v, "test").as_deref() != Some(cand.test.as_str())
            || v.get("distance").and_then(|x| x.as_usize()) != Some(cand.distance)
        {
            fails.push(format!("renamed-duplicate:{id}"));
            continue;
        }
        let baseline_exit = v.get("baseline_exit").and_then(|x| x.as_i64());
        if classification == "baseline-excluded" {
            // Exclusion valid only with a recorded failing baseline
            // leg whose output hash recomputes.
            let out = output_text(
                v,
                "baseline_output",
                "baseline_output_sha256",
                &id,
                &mut fails,
            );
            if baseline_exit == Some(0) || baseline_exit.is_none() || out.is_none() {
                fails.push(format!("baseline-exclusion-invalid:{id}"));
            } else {
                excluded.insert(id.clone());
            }
            recs.push(Rec {
                id,
                classification,
                attempt_order,
                derived_counted: false,
            });
            continue;
        }
        if classification == "skipped-cap" {
            recs.push(Rec {
                id,
                classification,
                attempt_order,
                derived_counted: false,
            });
            continue;
        }
        if ![
            "counted",
            "survivor",
            "compile-error",
            "baseline-failed",
            "timeout",
        ]
        .contains(&classification.as_str())
        {
            fails.push(format!("unflipped:{id}"));
            continue;
        }
        let claimed_counted = classification == "counted";
        // Hashes recomputed, never trusted.
        let seg_bytes = &a.files[&cand.segment];
        let snapshot_sha = sha256_hex(seg_bytes);
        let faulted_text = a.texts[&cand.segment].replacen(&cand.find, &cand.replace, 1);
        let faulted_sha = sha256_hex(faulted_text.as_bytes());
        if faulted_sha == snapshot_sha {
            fails.push(format!("equivalent-mutant:{id}"));
            continue;
        }
        if json_str(v, "snapshot_sha256").as_deref() != Some(snapshot_sha.as_str())
            || json_str(v, "reverted_sha256").as_deref() != Some(snapshot_sha.as_str())
        {
            fails.push(format!("hash-mismatch:{id}"));
            continue;
        }
        if classification != "baseline-failed"
            && json_str(v, "faulted_sha256").as_deref() != Some(faulted_sha.as_str())
        {
            fails.push(format!("hash-mismatch:{id}"));
            continue;
        }
        let baseline_out = output_text(
            v,
            "baseline_output",
            "baseline_output_sha256",
            &id,
            &mut fails,
        );
        let baseline_ok = baseline_exit == Some(0)
            && baseline_out
                .as_deref()
                .map(|o| o.contains("test result: ok"))
                .unwrap_or(false);
        if classification == "baseline-failed" {
            if baseline_ok {
                fails.push(format!("unflipped:{id}"));
                continue;
            }
            recs.push(Rec {
                id,
                classification,
                attempt_order,
                derived_counted: false,
            });
            continue;
        }
        let fault_exit = v.get("fault_exit").and_then(|x| x.as_i64());
        let repass_exit = v.get("repass_exit").and_then(|x| x.as_i64());
        let fault_out = output_text(v, "fault_output", "fault_output_sha256", &id, &mut fails);
        let repass_out = output_text(v, "repass_output", "repass_output_sha256", &id, &mut fails);
        let repass_ok = repass_exit == Some(0)
            && repass_out
                .as_deref()
                .map(|o| o.contains("test result: ok"))
                .unwrap_or(false);
        let fault_text = fault_out.as_deref().unwrap_or("");
        let compile_marker =
            fault_text.contains("could not compile") || fault_text.contains("error[E");
        let leaf = cand.test.rsplit("::").next().unwrap_or(&cand.test);
        let failure_marker = fault_text.contains("FAILED")
            && (fault_text.contains(&cand.test) || fault_text.contains(leaf));
        let fault_killed =
            fault_exit.map(|e| e != 0).unwrap_or(false) && failure_marker && !compile_marker;
        let derived_counted = baseline_ok && fault_killed && repass_ok;
        if claimed_counted && !derived_counted {
            let leg_missing = baseline_exit.is_none()
                || fault_exit.is_none()
                || repass_exit.is_none()
                || baseline_out.is_none()
                || fault_out.is_none()
                || repass_out.is_none();
            if compile_marker {
                fails.push(format!("compile-error-as-fail:{id}"));
            } else if fault_exit == Some(-1) || fault_text.contains("TIMEOUT after") {
                fails.push(format!("timeout-as-counted:{id}"));
            } else if fault_exit == Some(0) {
                fails.push(format!("survivor-as-counted:{id}"));
            } else if leg_missing || !baseline_ok || !repass_ok {
                fails.push(format!("unflipped:{id}"));
            } else if !failure_marker {
                fails.push(format!("survivor-as-counted:{id}"));
            } else {
                fails.push(format!("unflipped:{id}"));
            }
            continue;
        }
        if !claimed_counted {
            // Non-counted classifications must also be truthful.
            let truthful = match classification.as_str() {
                "survivor" => baseline_ok && fault_exit == Some(0) && repass_ok && !compile_marker,
                "compile-error" => {
                    baseline_ok
                        && fault_exit.map(|e| e != 0).unwrap_or(false)
                        && compile_marker
                        && repass_ok
                }
                // Timeout: fault leg compiled but the named test
                // did not finish within the harness timeout
                // (recorded exit -1 + TIMEOUT marker). Never
                // counted: locked legs require assertion failure.
                "timeout" => {
                    baseline_ok
                        && fault_exit == Some(-1)
                        && fault_text.contains("TIMEOUT after")
                        && !compile_marker
                        && repass_ok
                }
                _ => false,
            };
            if !truthful {
                fails.push(format!("classification-mismatch:{id}"));
                continue;
            }
        }
        recs.push(Rec {
            id,
            classification,
            attempt_order,
            derived_counted,
        });
    }
    // Baseline-excluded candidates must not also be attempted or
    // counted (duplicate-record above already bars a second
    // record; this names the counted form explicitly if the only
    // record claims counted while an exclusion exists — impossible
    // under duplicate barring, kept for the locked class name).
    for rec in &recs {
        if rec.derived_counted && excluded.contains(&rec.id) {
            fails.push(format!("baseline-excluded-counted:{}", rec.id));
        }
    }
    // Cap and distinct credit over derived counted set.
    let counted: Vec<&Rec> = recs.iter().filter(|r| r.derived_counted).collect();
    let mut counted_per_segment: BTreeMap<&str, usize> = BTreeMap::new();
    let mut counted_targets: BTreeSet<(&str, &str)> = BTreeSet::new();
    for rec in &counted {
        let cand = cand_by_id[rec.id.as_str()];
        *counted_per_segment
            .entry(cand.segment.as_str())
            .or_insert(0) += 1;
        if !counted_targets.insert((cand.segment.as_str(), cand.fn_name.as_str())) {
            fails.push(format!("renamed-duplicate:{}", rec.id));
        }
    }
    for (segment, n) in &counted_per_segment {
        if *n > 4 {
            fails.push(format!("cap-exceeded:{segment}"));
        }
    }
    // Attempt order: locked stratified round-robin over the
    // effective pool (candidates minus baseline-excluded), with
    // skipped-cap exactly when segment cap or target already
    // counted at that point. Stopping early is allowed only when
    // the B4 counted minimum is reached or the pool is exhausted.
    let effective: Vec<&Cand> = cands.iter().filter(|c| !excluded.contains(&c.id)).collect();
    let mut queues: BTreeMap<&str, std::collections::VecDeque<&Cand>> = BTreeMap::new();
    for cand in &effective {
        queues
            .entry(cand.segment.as_str())
            .or_default()
            .push_back(cand);
    }
    let segment_order: Vec<&str> = queues.keys().copied().collect();
    let mut expected: Vec<&Cand> = Vec::new();
    loop {
        let mut progressed = false;
        for segment in &segment_order {
            if let Some(cand) = queues.get_mut(segment).and_then(|q| q.pop_front()) {
                expected.push(cand);
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }
    let mut attempt_recs: Vec<&Rec> = recs
        .iter()
        .filter(|r| r.classification != "baseline-excluded")
        .collect();
    attempt_recs.sort_by_key(|r| r.attempt_order.unwrap_or(usize::MAX));
    let orders: Vec<usize> = attempt_recs
        .iter()
        .filter_map(|r| r.attempt_order)
        .collect();
    if orders.len() != attempt_recs.len() || orders != (1..=attempt_recs.len()).collect::<Vec<_>>()
    {
        fails.push("attempt-order:flip-results".to_string());
    }
    let rec_by_id: BTreeMap<&str, &Rec> = recs.iter().map(|r| (r.id.as_str(), r)).collect();
    let mut counted_so_far_per_segment: BTreeMap<&str, usize> = BTreeMap::new();
    let mut counted_so_far_targets: BTreeSet<(&str, &str)> = BTreeSet::new();
    let mut counted_so_far = 0usize;
    for (pos, cand) in expected.iter().enumerate() {
        let Some(rec) = attempt_recs.get(pos) else {
            // Pool not exhausted: allowed only at/after B4 minimum.
            if counted_so_far < usize::max(12, a.need) {
                fails.push(format!(
                    "attempt-order:incomplete counted {counted_so_far} < minimum {}",
                    usize::max(12, a.need)
                ));
            }
            break;
        };
        if rec.id != cand.id {
            fails.push(format!("attempt-order:{}", rec.id));
            break;
        }
        let should_skip = counted_so_far_per_segment
            .get(cand.segment.as_str())
            .copied()
            .unwrap_or(0)
            >= 4
            || counted_so_far_targets.contains(&(cand.segment.as_str(), cand.fn_name.as_str()));
        if should_skip && rec.classification != "skipped-cap" {
            fails.push(format!("attempt-order:{}", rec.id));
            break;
        }
        if !should_skip && rec.classification == "skipped-cap" {
            fails.push(format!("attempt-order:{}", rec.id));
            break;
        }
        if rec.derived_counted {
            counted_so_far += 1;
            *counted_so_far_per_segment
                .entry(cand.segment.as_str())
                .or_insert(0) += 1;
            counted_so_far_targets.insert((cand.segment.as_str(), cand.fn_name.as_str()));
        }
        let _ = rec_by_id;
    }
    if attempt_recs.len() > expected.len() {
        fails.push("attempt-order:flip-results".to_string());
    }
    if !fails.is_empty() {
        fails.sort();
        fails.dedup();
        return fail_lines(&fails);
    }
    let attempted = recs
        .iter()
        .filter(|r| {
            [
                "counted",
                "survivor",
                "compile-error",
                "baseline-failed",
                "timeout",
            ]
            .contains(&r.classification.as_str())
        })
        .count();
    let segments_spanned = counted_per_segment.len();
    let o_plus = a.floors.o + counted.len();
    let d_plus = a.floors.d + counted.len();
    let floors_met = o_plus >= a.floors.floor_obl && d_plus >= a.floors.floor_distinct;
    println!(
        "VERIFIED-FLIPS fingerprint={fp} counted {}/{} segments {} O+counted {}/{} D+counted {}/{} floors {}",
        counted.len(),
        attempted,
        segments_spanned,
        o_plus,
        a.floors.floor_obl,
        d_plus,
        a.floors.floor_distinct,
        if floors_met { "met" } else { "not met" }
    );
    ExitCode::SUCCESS
}

// ------------------------------------------------- verify-flips-exec
// Rung16: counted flip evidence is derived ONLY from legs this
// verifier itself executes in an isolated copy it creates.
// Supplied flip records / outputs / transcripts have no input
// path (refused by name in main). Transcript is output only.

fn gate_predicate(load1: f64, load5: f64, avail_kb: u64, heavy: usize) -> bool {
    load1 <= 2.0 && load5 <= 2.5 && avail_kb >= 2 * 1024 * 1024 && heavy == 0
}

fn ancestor_pids() -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    let mut pid = std::process::id();
    loop {
        out.insert(pid);
        let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else {
            break;
        };
        // comm may contain spaces/parens; ppid is field after ") ".
        let Some(close) = stat.rfind(") ") else { break };
        let fields: Vec<&str> = stat[close + 2..].split_whitespace().collect();
        // fields[0]=state, fields[1]=ppid
        let Some(ppid) = fields.get(1).and_then(|s| s.parse::<u32>().ok()) else {
            break;
        };
        if ppid == 0 || out.contains(&ppid) {
            break;
        }
        pid = ppid;
    }
    out
}

/// Other-track heavy processes (cargo/rustc/lean), excluding this
/// process and its ancestors (own phase). Enumerated "pid:comm".
fn heavy_processes() -> Vec<String> {
    let exclude = ancestor_pids();
    let mut out = Vec::new();
    let Ok(rd) = std::fs::read_dir("/proc") else {
        return vec!["proc-unreadable".to_string()];
    };
    for entry in rd.filter_map(|e| e.ok()) {
        let name = entry.file_name().to_string_lossy().into_owned();
        let Ok(pid) = name.parse::<u32>() else {
            continue;
        };
        if exclude.contains(&pid) {
            continue;
        }
        if let Ok(comm) = std::fs::read_to_string(format!("/proc/{pid}/comm")) {
            let comm = comm.trim();
            if ["cargo", "rustc", "lean"].contains(&comm) {
                out.push(format!("{pid}:{comm}"));
            }
        }
    }
    out.sort();
    out
}

/// One quiet/resource gate sample: (pass, description).
fn gate_sample() -> (bool, String) {
    let loadavg = std::fs::read_to_string("/proc/loadavg").unwrap_or_default();
    let mut it = loadavg.split_whitespace();
    let load1: f64 = it.next().and_then(|s| s.parse().ok()).unwrap_or(999.0);
    let load5: f64 = it.next().and_then(|s| s.parse().ok()).unwrap_or(999.0);
    let mut avail_kb: u64 = 0;
    if let Ok(mem) = std::fs::read_to_string("/proc/meminfo") {
        for line in mem.lines() {
            if let Some(rest) = line.strip_prefix("MemAvailable:") {
                avail_kb = rest
                    .split_whitespace()
                    .next()
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(0);
            }
        }
    }
    let heavy = heavy_processes();
    let pass = gate_predicate(load1, load5, avail_kb, heavy.len());
    (
        pass,
        format!(
            "load1={load1:.2} load5={load5:.2} avail_mib={} heavy=[{}]",
            avail_kb / 1024,
            heavy.join(",")
        ),
    )
}

fn canonical_or(p: &Path) -> PathBuf {
    if let Ok(c) = std::fs::canonicalize(p) {
        return c;
    }
    let abs = if p.is_absolute() {
        p.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("/"))
            .join(p)
    };
    // Lexical normalization of . and .. for non-existent paths.
    let mut out = PathBuf::new();
    for comp in abs.components() {
        match comp {
            std::path::Component::ParentDir => {
                out.pop();
            }
            std::path::Component::CurDir => {}
            c => out.push(c.as_os_str()),
        }
    }
    out
}

fn is_within(child: &Path, parent: &Path) -> bool {
    child != parent && child.starts_with(parent)
}

/// Copy source tree into dst (created), excluding target/, .git,
/// snapshot-* dirs. Symlinks refuse (provenance), never followed.
fn copy_tree(src: &Path, dst: &Path) -> Result<usize, String> {
    fn rec(src: &Path, dst: &Path, rel: &Path, count: &mut usize) -> Result<(), String> {
        std::fs::create_dir_all(dst).map_err(|e| format!("{} ({e})", dst.display()))?;
        let rd = std::fs::read_dir(src).map_err(|e| format!("{} ({e})", src.display()))?;
        let mut entries: Vec<_> = rd.filter_map(|e| e.ok()).collect();
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let name = entry.file_name().to_string_lossy().into_owned();
            let child_rel = rel.join(&name);
            let md = std::fs::symlink_metadata(entry.path())
                .map_err(|e| format!("{} ({e})", entry.path().display()))?;
            if md.file_type().is_symlink() {
                return Err(format!("provenance-root:symlink:{}", child_rel.display()));
            }
            if md.is_dir() {
                if name == "target" || name == ".git" || name.starts_with("snapshot-") {
                    continue;
                }
                rec(&entry.path(), &dst.join(&name), &child_rel, count)?;
            } else if md.is_file() {
                std::fs::copy(entry.path(), dst.join(&name))
                    .map_err(|e| format!("{} ({e})", entry.path().display()))?;
                *count += 1;
            }
        }
        Ok(())
    }
    let mut count = 0usize;
    rec(src, dst, Path::new(""), &mut count)?;
    Ok(count)
}

/// All #[test] bodies in the 36 snapshot segments (test segments
/// plus inline unit tests), comments/strings stripped.
fn all_test_bodies(a: &Analysis) -> Vec<String> {
    let mut out = Vec::new();
    for rel in &BOUND[..36] {
        let stripped = strip_rust_comments_strings(&a.texts[*rel]);
        let chars: Vec<char> = stripped.chars().collect();
        let mut search_from = 0usize;
        while let Some(rel_pos) = stripped[search_from..].find("#[test]") {
            let pos = search_from + rel_pos;
            let window_end = usize::min(stripped.len(), pos + 400);
            let window = &stripped[pos..window_end];
            if let Some(fn_pos) = window.find("fn ") {
                let between = &window[..fn_pos];
                if !between.contains("ignore") {
                    let char_pos = stripped[..pos + fn_pos].chars().count();
                    let body = fn_body_chars(&chars, char_pos);
                    if !body.is_empty() {
                        out.push(body);
                    }
                }
            }
            search_from = pos + 7;
        }
    }
    out
}

/// Classify one executed leg from its own output. `kind` is
/// "baseline"/"repass" (must pass) or "fault" (must fail by
/// assertion). Returns pass / assertion-fail / survivor /
/// compile-error / timeout / invalid. Timeout and compile-error
/// are never a kill.
fn leg_classify(
    kind: &str,
    exit: Option<i32>,
    output: &str,
    test: &str,
    timed_out: bool,
) -> &'static str {
    if timed_out {
        return "timeout";
    }
    if output.contains("could not compile") || output.contains("error[E") {
        return "compile-error";
    }
    let leaf = test.rsplit("::").next().unwrap_or(test);
    let names_test = output.contains(test) || output.contains(leaf);
    if !names_test
        || output.contains("running 0 tests")
        || output.contains("0 passed")
            && !output.contains("1 passed")
            && !output.contains("1 failed")
    {
        return "invalid";
    }
    match kind {
        "fault" => {
            if exit == Some(0) && output.contains("1 passed") {
                "survivor"
            } else if exit.map(|e| e != 0).unwrap_or(false)
                && output.contains("1 failed")
                && output.contains("panicked at")
                && output.contains("assertion")
            {
                "assertion-fail"
            } else {
                "invalid"
            }
        }
        _ => {
            if exit == Some(0) && output.contains("1 passed") {
                "pass"
            } else {
                "invalid"
            }
        }
    }
}

struct LegResult {
    exit: Option<i32>,
    timed_out: bool,
    duration_ms: u128,
    output: String,
}

/// Run the locked leg command in the isolated copy. Env locked;
/// PATH/HOME inherited (recorded by caller in transcript).
fn run_leg(
    copy_root: &Path,
    legs_dir: &Path,
    leg_no: usize,
    test: &str,
    timeout_secs: u64,
) -> LegResult {
    use std::os::unix::process::CommandExt;
    let start = std::time::Instant::now();
    let out_path = legs_dir.join(format!("leg-{leg_no:04}.log"));
    let out_file = std::fs::File::create(&out_path).ok();
    let err_file = out_file.as_ref().and_then(|f| f.try_clone().ok());
    let mut cmd = std::process::Command::new("cargo");
    cmd.args([
        "test",
        "--offline",
        "--locked",
        "-j",
        "2",
        "-p",
        "mizan-atlas-tools",
        "--test",
        "atlas_depth16_targets",
        test,
        "--",
        "--exact",
        "--nocapture",
    ])
    .current_dir(copy_root)
    .env_clear()
    .env("PATH", std::env::var("PATH").unwrap_or_default())
    .env("HOME", std::env::var("HOME").unwrap_or_default())
    .env("CARGO_TERM_COLOR", "never")
    .env("CARGO_INCREMENTAL", "0")
    .env("CARGO_BUILD_JOBS", "2")
    .env("CARGO_NET_OFFLINE", "true")
    .env("CARGO_TARGET_DIR", copy_root.join("target-depth16"))
    .env("RUST_BACKTRACE", "0")
    .env("TZ", "UTC")
    .env("LANG", "C.UTF-8")
    .process_group(0);
    if let Some(f) = out_file {
        cmd.stdout(f);
    }
    if let Some(f) = err_file {
        cmd.stderr(f);
    }
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            return LegResult {
                exit: None,
                timed_out: false,
                duration_ms: start.elapsed().as_millis(),
                output: format!("spawn-error: {e}"),
            };
        }
    };
    let pid = child.id();
    let deadline = start + std::time::Duration::from_secs(timeout_secs);
    let (exit, timed_out) = loop {
        match child.try_wait() {
            Ok(Some(status)) => break (status.code(), false),
            Ok(None) => {
                if std::time::Instant::now() >= deadline {
                    // Kill the whole process group, then the child.
                    let _ = std::process::Command::new("kill")
                        .args(["-KILL", &format!("-{pid}")])
                        .output();
                    let _ = child.kill();
                    let _ = child.wait();
                    break (None, true);
                }
                std::thread::sleep(std::time::Duration::from_millis(200));
            }
            Err(_) => break (None, false),
        }
    };
    let output = std::fs::read_to_string(&out_path).unwrap_or_default();
    LegResult {
        exit,
        timed_out,
        duration_ms: start.elapsed().as_millis(),
        output,
    }
}

struct ExecCand {
    id: String,
    segment: String,
    seg_idx: usize,
    fn_name: String,
    mutation_class: String,
    find: String,
    replace: String,
    test: String,
    path: String,
}

/// Locked attempt order: pool sorted by (segment, fn, find,
/// replace), stratified round-robin by segment (segment order =
/// first appearance in the sorted pool). Returns pool indices.
fn attempt_order(pool: &[ExecCand]) -> Vec<usize> {
    let mut sorted: Vec<usize> = (0..pool.len()).collect();
    sorted.sort_by(|&x, &y| {
        (
            &pool[x].segment,
            &pool[x].fn_name,
            &pool[x].find,
            &pool[x].replace,
        )
            .cmp(&(
                &pool[y].segment,
                &pool[y].fn_name,
                &pool[y].find,
                &pool[y].replace,
            ))
    });
    let mut segment_order: Vec<&str> = Vec::new();
    let mut queues: BTreeMap<&str, std::collections::VecDeque<usize>> = BTreeMap::new();
    for &i in &sorted {
        let seg = pool[i].segment.as_str();
        if !queues.contains_key(seg) {
            segment_order.push(seg);
        }
        queues.entry(seg).or_default().push_back(i);
    }
    let mut out = Vec::new();
    loop {
        let mut progressed = false;
        for seg in &segment_order {
            if let Some(i) = queues.get_mut(seg).and_then(|q| q.pop_front()) {
                out.push(i);
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }
    out
}

fn js(s: &str) -> String {
    format!("\"{}\"", json_escape(s))
}

fn unix_now() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

struct Transcript {
    file: std::fs::File,
}

impl Transcript {
    fn line(&mut self, s: &str) {
        use std::io::Write;
        let _ = writeln!(self.file, "{s}");
        let _ = self.file.flush();
    }
}

fn mode_verify_flips_exec(
    snapshot: &Path,
    expect: Option<&str>,
    candidates_path: &Path,
    source_root: &Path,
    work_root: &Path,
    transcript_path: &Path,
) -> ExitCode {
    // Mandatory fingerprint (closes rung15 P3 as far as null anchor allows).
    let Some(expect) = expect else {
        return fail_lines(&["fingerprint-mismatch:missing---expect-fingerprint".to_string()]);
    };
    let a = match analyze(snapshot, Some(expect)) {
        Ok(a) => a,
        Err(fails) => return fail_lines(&fails),
    };
    let fp = a.fp.clone();
    if expect != fp {
        return fail_lines(&[format!("fingerprint-mismatch:{fp}!={expect}")]);
    }
    // ---- provenance roots, before any copy or leg
    let snap_c = canonical_or(snapshot);
    let source_c = canonical_or(source_root);
    let work_c = canonical_or(work_root);
    let transcript_c = canonical_or(transcript_path);
    let snap_files = snap_c.join("files");
    let mut prov_fails: Vec<String> = Vec::new();
    if source_c == snap_files || is_within(&source_c, &snap_c) {
        prov_fails.push(format!("provenance-root:{}", source_root.display()));
    }
    if is_within(&snap_c, &work_c) || work_c == snap_c {
        prov_fails.push(format!("provenance-root:{}", work_root.display()));
    }
    if is_within(&work_c, &snap_c) || is_within(&work_c, &source_c) || work_c == source_c {
        prov_fails.push(format!("provenance-root:{}", work_root.display()));
    }
    if is_within(&transcript_c, &snap_c) || is_within(&transcript_c, &work_c) {
        prov_fails.push(format!("provenance-root:{}", transcript_path.display()));
    }
    match std::fs::symlink_metadata(work_root) {
        Ok(md) if md.file_type().is_symlink() => {
            prov_fails.push(format!("provenance-root:{}", work_root.display()))
        }
        Ok(md) if md.is_dir() => {
            let non_empty = std::fs::read_dir(work_root)
                .map(|mut rd| rd.next().is_some())
                .unwrap_or(true);
            if non_empty {
                prov_fails.push(format!(
                    "provenance-root:work-root-not-empty:{}",
                    work_root.display()
                ));
            }
        }
        Ok(_) => prov_fails.push(format!("provenance-root:{}", work_root.display())),
        Err(_) => {}
    }
    if !prov_fails.is_empty() {
        prov_fails.sort();
        prov_fails.dedup();
        return fail_lines(&prov_fails);
    }
    // ---- candidates: recompute eligibility/novelty/distinctness
    let cand_json = match read_jsonl(candidates_path, "candidates") {
        Ok(v) => v,
        Err(fails) => return fail_lines(&fails),
    };
    let test_bodies = all_test_bodies(&a);
    let mut fails: Vec<String> = Vec::new();
    let mut pool: Vec<ExecCand> = Vec::new();
    let mut seen_ids: BTreeSet<String> = BTreeSet::new();
    let mut seen_tuples: BTreeSet<(String, String, String, String)> = BTreeSet::new();
    let mut seen_targets: BTreeSet<(String, String)> = BTreeSet::new();
    let mut per_segment: BTreeMap<String, usize> = BTreeMap::new();
    for v in &cand_json {
        let (Some(id), Some(segment), Some(fn_name), Some(find), Some(replace)) = (
            json_str(v, "id"),
            json_str(v, "segment"),
            json_str(v, "fn"),
            json_str(v, "find"),
            json_str(v, "replace"),
        ) else {
            fails.push("forged-id:<missing-fields>".to_string());
            continue;
        };
        if !seen_ids.insert(id.clone()) {
            fails.push(format!("duplicate-record:{id}"));
            continue;
        }
        if !seen_tuples.insert((
            segment.clone(),
            fn_name.clone(),
            find.clone(),
            replace.clone(),
        )) {
            fails.push(format!("renamed-duplicate:{id}"));
            continue;
        }
        if !seen_targets.insert((segment.clone(), fn_name.clone())) {
            fails.push(format!("renamed-duplicate:{id}"));
            continue;
        }
        if candidate_id(&segment, &fn_name, &find, &replace) != id {
            fails.push(format!("forged-id:{id}"));
            continue;
        }
        let Some(seg_idx) = BOUND[..36]
            .iter()
            .position(|r| *r == segment)
            .filter(|i| eligible_segment(*i))
        else {
            fails.push(format!("ineligible-target:{id}"));
            continue;
        };
        let line = v.get("line").and_then(|x| x.as_usize()).unwrap_or(0);
        if a.unique_leaf.get(&fn_name) != Some(&(seg_idx, line)) {
            fails.push(format!("ineligible-target:{id}"));
            continue;
        }
        if a.targeted
            .get(&seg_idx)
            .map(|t| t.contains(&fn_name))
            .unwrap_or(false)
        {
            fails.push(format!("already-obligated:{id}"));
            continue;
        }
        if test_bodies.iter().any(|b| contains_word(b, &fn_name)) {
            fails.push(format!("already-obligated:{id}:leaf-in-existing-test-body"));
            continue;
        }
        let mutation_class = json_str(v, "mutation_class").unwrap_or_default();
        if !["numeric", "boolean", "comparison", "arithmetic"].contains(&mutation_class.as_str()) {
            fails.push(format!("mutation-class:{id}"));
            continue;
        }
        if mutation_is_equivalent(&find, &replace, &mutation_class) {
            fails.push(format!("equivalent-mutant:{id}"));
            continue;
        }
        let seg_text = &a.texts[&segment];
        if seg_text.matches(&find).count() != 1 {
            fails.push(format!("non-unique-find:{id}"));
            continue;
        }
        let find_pos = seg_text.find(&find).unwrap();
        let find_lo = seg_text[..find_pos].matches('\n').count();
        let find_hi = find_lo + find.matches('\n').count();
        match fn_body_lines(seg_text, line) {
            Some((open_line, close_line)) if find_lo > open_line && find_hi < close_line => {}
            _ => {
                fails.push(format!("mutation-outside-body:{id}"));
                continue;
            }
        }
        let f_stripped = strip_rust_comments_strings(&find);
        let r_stripped = strip_rust_comments_strings(&replace);
        let mut class_ok = true;
        for class in ["numeric", "boolean", "comparison", "arithmetic"] {
            let changed =
                class_token_values(&f_stripped, class) != class_token_values(&r_stripped, class);
            if changed != (class == mutation_class) {
                class_ok = false;
            }
        }
        if !class_ok {
            fails.push(format!("mutation-class:{id}"));
            continue;
        }
        let want_test = format!("depth16_s{:02}_{}", seg_idx + 1, fn_name);
        let test = json_str(v, "test").unwrap_or_default();
        if test != want_test {
            fails.push(format!("renamed-duplicate:{id}:test-name"));
            continue;
        }
        let path = json_str(v, "path").unwrap_or_default();
        if !path.ends_with(&format!("::{fn_name}")) {
            fails.push(format!("ineligible-target:{id}:public-path"));
            continue;
        }
        *per_segment.entry(segment.clone()).or_insert(0) += 1;
        pool.push(ExecCand {
            id,
            segment,
            seg_idx,
            fn_name,
            mutation_class,
            find,
            replace,
            test,
            path,
        });
    }
    for (segment, n) in &per_segment {
        if *n > 4 {
            fails.push(format!("cap-exceeded:{segment}"));
        }
    }
    if pool.is_empty() && fails.is_empty() {
        fails.push("ineligible-target:<empty-pool>".to_string());
    }
    if !fails.is_empty() {
        fails.sort();
        fails.dedup();
        return fail_lines(&fails);
    }
    // ---- executed-path hashes bound in snapshot B41 (registrar)
    let anchor = match parse_json(&a.files[ANCHOR_REL]) {
        Ok(v) => v,
        Err(e) => return fail_lines(&[format!("external-anchor:{ANCHOR_REL} {e}")]),
    };
    let test_rel = "crates/mizan-atlas-tools/tests/atlas_depth16_targets.rs";
    let tool_rel = "crates/mizan-gates-a/src/bin/atlas_snapshot_bind.rs";
    let mut hash_fails: Vec<String> = Vec::new();
    let mut executed_path_fp = String::new();
    for (field, rel) in [
        ("depth16_test_file_sha256", test_rel),
        ("atlas_snapshot_bind_sha256", tool_rel),
    ] {
        match anchor.get(field).and_then(|v| v.as_str()) {
            None => hash_fails.push(format!("hash-mismatch:executed-path-unrecorded:{field}")),
            Some(want) => {
                let got = std::fs::read(source_root.join(rel))
                    .map(|b| sha256_hex(&b))
                    .unwrap_or_default();
                if got != want {
                    hash_fails.push(format!("hash-mismatch:{rel}"));
                }
            }
        }
    }
    match anchor
        .get("executed_path_fingerprint")
        .and_then(|v| v.as_str())
    {
        None => hash_fails
            .push("hash-mismatch:executed-path-unrecorded:executed_path_fingerprint".to_string()),
        Some(v) => executed_path_fp = v.to_string(),
    }
    if !hash_fails.is_empty() {
        return fail_lines(&hash_fails);
    }
    // ---- isolated copy created by the verifier itself
    let copy_root = work_root.join("copy");
    let legs_dir = work_root.join("legs");
    if let Err(e) = std::fs::create_dir_all(&legs_dir) {
        return fail_lines(&[format!("missing:{} ({e})", legs_dir.display())]);
    }
    let copied = match copy_tree(source_root, &copy_root) {
        Ok(n) => n,
        Err(e) => return fail_lines(&[e]),
    };
    // Overlay all 42 snapshot files; verify hashes = manifest bytes.
    for rel in BOUND {
        let dest = copy_root.join(rel);
        if let Some(parent) = dest.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        if std::fs::write(&dest, &a.files[rel]).is_err() {
            return fail_lines(&[format!("hash-mismatch:overlay:{rel}")]);
        }
        let got = std::fs::read(&dest)
            .map(|b| sha256_hex(&b))
            .unwrap_or_default();
        if got != sha256_hex(&a.files[rel]) {
            return fail_lines(&[format!("hash-mismatch:overlay:{rel}")]);
        }
    }
    // Re-verify executed-path files inside the copy (tampered test
    // file in the copy must never be counted).
    for (field, rel) in [
        ("depth16_test_file_sha256", test_rel),
        ("atlas_snapshot_bind_sha256", tool_rel),
    ] {
        let want = anchor.get(field).and_then(|v| v.as_str()).unwrap_or("");
        let got = std::fs::read(copy_root.join(rel))
            .map(|b| sha256_hex(&b))
            .unwrap_or_default();
        if got != want {
            return fail_lines(&[format!("hash-mismatch:copy:{rel}")]);
        }
    }
    // ---- transcript (output only, append-only as legs execute)
    if let Some(parent) = transcript_path.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }
    let transcript_file = match std::fs::File::create(transcript_path) {
        Ok(f) => f,
        Err(e) => return fail_lines(&[format!("missing:{} ({e})", transcript_path.display())]),
    };
    let mut tr = Transcript {
        file: transcript_file,
    };
    let wall_start = std::time::Instant::now();
    let wall_cap_secs: u64 = 6 * 3600;
    tr.line(&format!(
        "{{\"kind\":\"start\",\"mode\":\"verify-flips-exec\",\"fingerprint\":{},\"executed_path_fingerprint\":{},\"pool\":{},\"need\":{},\"wall_cap_secs\":{},\"path_env\":{},\"home_env\":{},\"copied_files\":{},\"unix\":{}}}",
        js(&fp),
        js(&executed_path_fp),
        pool.len(),
        a.need,
        wall_cap_secs,
        js(&std::env::var("PATH").unwrap_or_default()),
        js(&std::env::var("HOME").unwrap_or_default()),
        copied,
        unix_now()
    ));
    // ---- quiet/resource gate: 5 consecutive samples 60s apart
    // before the first leg; wait cap 30 min, then resource-gate.
    let mut consecutive = 0usize;
    let gate_wait_start = std::time::Instant::now();
    loop {
        let (pass, desc) = gate_sample();
        consecutive = if pass { consecutive + 1 } else { 0 };
        tr.line(&format!(
            "{{\"kind\":\"gate\",\"phase\":\"pre-first-leg\",\"pass\":{},\"consecutive\":{},\"sample\":{},\"unix\":{}}}",
            pass,
            consecutive,
            js(&desc),
            unix_now()
        ));
        if consecutive >= 5 {
            break;
        }
        if gate_wait_start.elapsed().as_secs() >= 30 * 60 {
            tr.line("{\"kind\":\"abort\",\"class\":\"resource-gate\"}");
            return fail_lines(&["resource-gate:gate-never-opened".to_string()]);
        }
        std::thread::sleep(std::time::Duration::from_secs(60));
    }
    let mut leg_no = 0usize;
    let mut consecutive_timeouts = 0usize;
    let mut pause_total_secs: u64 = 0;
    // Gate re-check before every attempt; breach pauses (60s poll,
    // cumulative cap 30 min) then aborts resource-gate.
    let mut gate_check = |tr: &mut Transcript| -> bool {
        loop {
            let (pass, desc) = gate_sample();
            tr.line(&format!(
                "{{\"kind\":\"gate\",\"phase\":\"pre-attempt\",\"pass\":{},\"sample\":{},\"unix\":{}}}",
                pass,
                js(&desc),
                unix_now()
            ));
            if pass {
                return true;
            }
            if pause_total_secs >= 30 * 60 {
                return false;
            }
            pause_total_secs += 60;
            std::thread::sleep(std::time::Duration::from_secs(60));
        }
    };
    // ---- baseline pre-check: each distinct test once, sorted
    let mut baseline_order: Vec<usize> = (0..pool.len()).collect();
    baseline_order.sort_by(|&x, &y| pool[x].test.cmp(&pool[y].test));
    let mut baseline_excluded: BTreeSet<String> = BTreeSet::new();
    let mut first_leg = true;
    for &i in &baseline_order {
        if wall_start.elapsed().as_secs() > wall_cap_secs {
            tr.line("{\"kind\":\"abort\",\"class\":\"timeout\",\"where\":\"wall-cap\"}");
            return fail_lines(&["timeout:wall-cap".to_string()]);
        }
        if !gate_check(&mut tr) {
            tr.line("{\"kind\":\"abort\",\"class\":\"resource-gate\"}");
            return fail_lines(&["resource-gate:pause-cap".to_string()]);
        }
        leg_no += 1;
        let timeout_secs = if first_leg { 900 } else { 300 };
        first_leg = false;
        let leg = run_leg(&copy_root, &legs_dir, leg_no, &pool[i].test, timeout_secs);
        let class = leg_classify(
            "baseline",
            leg.exit,
            &leg.output,
            &pool[i].test,
            leg.timed_out,
        );
        if leg.timed_out {
            consecutive_timeouts += 1;
        } else {
            consecutive_timeouts = 0;
        }
        tr.line(&format!(
            "{{\"kind\":\"leg\",\"leg\":\"baseline\",\"id\":{},\"segment\":{},\"fn\":{},\"test\":{},\"argv\":[\"cargo\",\"test\",\"--offline\",\"--locked\",\"-j\",\"2\",\"-p\",\"mizan-atlas-tools\",\"--test\",\"atlas_depth16_targets\",{},\"--\",\"--exact\",\"--nocapture\"],\"cwd\":{},\"exit\":{},\"timeout\":{},\"duration_ms\":{},\"output_sha256\":{},\"output_bytes\":{},\"class\":{},\"unix\":{}}}",
            js(&pool[i].id),
            js(&pool[i].segment),
            js(&pool[i].fn_name),
            js(&pool[i].test),
            js(&pool[i].test),
            js(&copy_root.display().to_string()),
            leg.exit.map(|e| e.to_string()).unwrap_or_else(|| "null".to_string()),
            leg.timed_out,
            leg.duration_ms,
            js(&sha256_hex(leg.output.as_bytes())),
            leg.output.len(),
            js(class),
            unix_now()
        ));
        if class != "pass" {
            baseline_excluded.insert(pool[i].id.clone());
            tr.line(&format!(
                "{{\"kind\":\"classification\",\"id\":{},\"class\":\"baseline-excluded\",\"baseline_class\":{}}}",
                js(&pool[i].id),
                js(class)
            ));
        }
        if consecutive_timeouts >= 3 {
            tr.line("{\"kind\":\"abort\",\"class\":\"timeout\",\"where\":\"baseline\"}");
            return fail_lines(&["timeout:three-consecutive-leg-timeouts".to_string()]);
        }
    }
    // ---- fault/revert/repass attempts in locked order
    let effective: Vec<ExecCand> = pool
        .into_iter()
        .filter(|c| !baseline_excluded.contains(&c.id))
        .collect();
    let order = attempt_order(&effective);
    let counted_min = usize::max(12, a.need);
    let mut counted = 0usize;
    let mut attempted = 0usize;
    let mut survivor = 0usize;
    let mut compile_error = 0usize;
    let mut timeout_count = 0usize;
    let mut invalid = 0usize;
    let mut skipped_cap = 0usize;
    let mut counted_per_segment: BTreeMap<String, usize> = BTreeMap::new();
    let mut counted_targets: BTreeSet<(String, String)> = BTreeSet::new();
    let mut processed = 0usize;
    for &i in &order {
        if counted >= counted_min {
            break;
        }
        processed += 1;
        let cand = &effective[i];
        let seg_counted = counted_per_segment.get(&cand.segment).copied().unwrap_or(0);
        if seg_counted >= 4
            || counted_targets.contains(&(cand.segment.clone(), cand.fn_name.clone()))
        {
            skipped_cap += 1;
            tr.line(&format!(
                "{{\"kind\":\"classification\",\"id\":{},\"class\":\"skipped-cap\"}}",
                js(&cand.id)
            ));
            continue;
        }
        if wall_start.elapsed().as_secs() > wall_cap_secs {
            tr.line("{\"kind\":\"abort\",\"class\":\"timeout\",\"where\":\"wall-cap\"}");
            return fail_lines(&["timeout:wall-cap".to_string()]);
        }
        if !gate_check(&mut tr) {
            tr.line("{\"kind\":\"abort\",\"class\":\"resource-gate\"}");
            return fail_lines(&["resource-gate:pause-cap".to_string()]);
        }
        attempted += 1;
        let seg_path = copy_root.join(&cand.segment);
        let snapshot_bytes = &a.files[&cand.segment];
        let before_sha = sha256_hex(snapshot_bytes);
        let current = std::fs::read(&seg_path).unwrap_or_default();
        if sha256_hex(&current) != before_sha {
            return fail_lines(&[format!("hash-mismatch:before-fault:{}", cand.id)]);
        }
        let faulted_text = a.texts[&cand.segment].replacen(&cand.find, &cand.replace, 1);
        let faulted_sha = sha256_hex(faulted_text.as_bytes());
        if std::fs::write(&seg_path, faulted_text.as_bytes()).is_err() {
            return fail_lines(&[format!("hash-mismatch:fault-write:{}", cand.id)]);
        }
        leg_no += 1;
        let fault_leg = run_leg(&copy_root, &legs_dir, leg_no, &cand.test, 300);
        let fault_class = leg_classify(
            "fault",
            fault_leg.exit,
            &fault_leg.output,
            &cand.test,
            fault_leg.timed_out,
        );
        // Revert even on timeout/kill; verify hash before repass.
        let _ = std::fs::write(&seg_path, snapshot_bytes);
        let reverted_sha = std::fs::read(&seg_path)
            .map(|b| sha256_hex(&b))
            .unwrap_or_default();
        tr.line(&format!(
            "{{\"kind\":\"leg\",\"leg\":\"fault\",\"id\":{},\"segment\":{},\"fn\":{},\"test\":{},\"exit\":{},\"timeout\":{},\"duration_ms\":{},\"output_sha256\":{},\"output_bytes\":{},\"segment_before_sha256\":{},\"segment_faulted_sha256\":{},\"segment_reverted_sha256\":{},\"class\":{},\"unix\":{}}}",
            js(&cand.id),
            js(&cand.segment),
            js(&cand.fn_name),
            js(&cand.test),
            fault_leg.exit.map(|e| e.to_string()).unwrap_or_else(|| "null".to_string()),
            fault_leg.timed_out,
            fault_leg.duration_ms,
            js(&sha256_hex(fault_leg.output.as_bytes())),
            fault_leg.output.len(),
            js(&before_sha),
            js(&faulted_sha),
            js(&reverted_sha),
            js(fault_class),
            unix_now()
        ));
        if reverted_sha != before_sha {
            return fail_lines(&[format!("hash-mismatch:revert:{}", cand.id)]);
        }
        if fault_leg.timed_out {
            consecutive_timeouts += 1;
        } else {
            consecutive_timeouts = 0;
        }
        leg_no += 1;
        let repass_leg = run_leg(&copy_root, &legs_dir, leg_no, &cand.test, 300);
        let repass_class = leg_classify(
            "repass",
            repass_leg.exit,
            &repass_leg.output,
            &cand.test,
            repass_leg.timed_out,
        );
        tr.line(&format!(
            "{{\"kind\":\"leg\",\"leg\":\"repass\",\"id\":{},\"test\":{},\"exit\":{},\"timeout\":{},\"duration_ms\":{},\"output_sha256\":{},\"output_bytes\":{},\"class\":{},\"unix\":{}}}",
            js(&cand.id),
            js(&cand.test),
            repass_leg.exit.map(|e| e.to_string()).unwrap_or_else(|| "null".to_string()),
            repass_leg.timed_out,
            repass_leg.duration_ms,
            js(&sha256_hex(repass_leg.output.as_bytes())),
            repass_leg.output.len(),
            js(repass_class),
            unix_now()
        ));
        if repass_leg.timed_out {
            consecutive_timeouts += 1;
        } else if !fault_leg.timed_out {
            consecutive_timeouts = 0;
        }
        let class = if fault_class == "assertion-fail" && repass_class == "pass" {
            counted += 1;
            *counted_per_segment.entry(cand.segment.clone()).or_insert(0) += 1;
            counted_targets.insert((cand.segment.clone(), cand.fn_name.clone()));
            "counted"
        } else if fault_class == "survivor" {
            survivor += 1;
            "survivor"
        } else if fault_class == "compile-error" {
            compile_error += 1;
            "compile-error"
        } else if fault_class == "timeout" || repass_class == "timeout" {
            timeout_count += 1;
            "timeout"
        } else {
            invalid += 1;
            "invalid"
        };
        tr.line(&format!(
            "{{\"kind\":\"classification\",\"id\":{},\"class\":{},\"segment_index\":{},\"mutation_class\":{},\"path\":{}}}",
            js(&cand.id),
            js(class),
            cand.seg_idx + 1,
            js(&cand.mutation_class),
            js(&cand.path)
        ));
        if consecutive_timeouts >= 3 {
            tr.line("{\"kind\":\"abort\",\"class\":\"timeout\",\"where\":\"attempts\"}");
            return fail_lines(&["timeout:three-consecutive-leg-timeouts".to_string()]);
        }
    }
    let not_attempted = order.len() - processed;
    let segments_spanned = counted_per_segment.len();
    let o_plus = a.floors.o + counted;
    let d_plus = a.floors.d + counted;
    let floors_met = o_plus >= a.floors.floor_obl && d_plus >= a.floors.floor_distinct;
    tr.line(&format!(
        "{{\"kind\":\"derivation\",\"counted\":{},\"attempted\":{},\"survivor\":{},\"compile_error\":{},\"timeout\":{},\"invalid\":{},\"baseline_excluded\":{},\"skipped_cap\":{},\"not_attempted\":{},\"segments\":{},\"o_plus_counted\":{},\"floor_obl\":{},\"d_plus_counted\":{},\"floor_distinct\":{},\"floors_met\":{},\"unix\":{}}}",
        counted,
        attempted,
        survivor,
        compile_error,
        timeout_count,
        invalid,
        baseline_excluded.len(),
        skipped_cap,
        not_attempted,
        segments_spanned,
        o_plus,
        a.floors.floor_obl,
        d_plus,
        a.floors.floor_distinct,
        floors_met,
        unix_now()
    ));
    drop(tr);
    let transcript_sha = std::fs::read(transcript_path)
        .map(|b| sha256_hex(&b))
        .unwrap_or_default();
    println!(
        "VERIFIED-FLIPS-EXEC fingerprint={fp} executed_path_fingerprint={executed_path_fp} transcript_sha256={transcript_sha} counted {counted}/{attempted} segments {segments_spanned} O+counted {o_plus}/{} D+counted {d_plus}/{} floors {}",
        a.floors.floor_obl,
        a.floors.floor_distinct,
        if floors_met { "met" } else { "not met" }
    );
    ExitCode::SUCCESS
}

// ---------------------------------------------------------------- main

fn usage() -> ExitCode {
    eprintln!(
        "usage:\n  atlas_snapshot_bind create --live-root <rust> --out-root <dir>\n  atlas_snapshot_bind verify --snapshot <dir> --expect-fingerprint <hex>\n  atlas_snapshot_bind integrate-check --snapshot <dir> --live-root <rust> --expect-fingerprint <hex>\n  atlas_snapshot_bind gen-obligations --snapshot <dir> --expect-fingerprint <hex> --out <candidates.jsonl>\n  atlas_snapshot_bind verify-flips --snapshot <dir> --expect-fingerprint <hex> --candidates <candidates.jsonl> --flip-results <flip-results.jsonl> --outputs <dir>\n  atlas_snapshot_bind verify-flips-exec --snapshot <dir> --expect-fingerprint <hex> --candidates <candidates.jsonl> --source-root <rust> --work-root <fresh-dir> --transcript <out.jsonl>"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(mode) = args.first().cloned() else {
        return usage();
    };
    // Allowed arguments per mode. Anything else — in particular
    // supplied flip records/outputs/transcripts for
    // verify-flips-exec — refuses by name, never silently ignored.
    let allowed: &[&str] = match mode.as_str() {
        "create" => &["--live-root", "--out-root"],
        "verify" => &["--snapshot", "--expect-fingerprint"],
        "integrate-check" => &["--snapshot", "--live-root", "--expect-fingerprint"],
        "gen-obligations" => &["--snapshot", "--expect-fingerprint", "--out"],
        "verify-flips" => &[
            "--snapshot",
            "--expect-fingerprint",
            "--candidates",
            "--flip-results",
            "--outputs",
        ],
        "verify-flips-exec" => &[
            "--snapshot",
            "--expect-fingerprint",
            "--candidates",
            "--source-root",
            "--work-root",
            "--transcript",
        ],
        _ => return usage(),
    };
    let mut opts: BTreeMap<String, String> = BTreeMap::new();
    let mut i = 1;
    while i < args.len() {
        let key = &args[i];
        if !allowed.contains(&key.as_str()) {
            return fail_lines(&[format!("supplied-record-refused:{key}")]);
        }
        if i + 1 >= args.len() || args[i + 1].starts_with("--") {
            return usage();
        }
        if opts.insert(key.clone(), args[i + 1].clone()).is_some() {
            return fail_lines(&[format!("supplied-record-refused:duplicate:{key}")]);
        }
        i += 2;
    }
    let get = |k: &str| opts.get(k).map(PathBuf::from);
    let expect = opts.get("--expect-fingerprint").map(|s| s.as_str());
    // Rung16: --expect-fingerprint mandatory for verify,
    // integrate-check, verify-flips-exec.
    if ["verify", "integrate-check", "verify-flips-exec"].contains(&mode.as_str())
        && expect.is_none()
    {
        return fail_lines(&["fingerprint-mismatch:missing---expect-fingerprint".to_string()]);
    }
    match mode.as_str() {
        "create" => match (get("--live-root"), get("--out-root")) {
            (Some(live), Some(out)) => mode_create(&live, &out),
            _ => usage(),
        },
        "verify" => match get("--snapshot") {
            Some(snap) => mode_verify(&snap, expect),
            _ => usage(),
        },
        "integrate-check" => match (get("--snapshot"), get("--live-root")) {
            (Some(snap), Some(live)) => mode_integrate(&snap, &live, expect),
            _ => usage(),
        },
        "gen-obligations" => match (get("--snapshot"), get("--out")) {
            (Some(snap), Some(out)) => mode_gen(&snap, expect, &out),
            _ => usage(),
        },
        "verify-flips" => match (
            get("--snapshot"),
            get("--candidates"),
            get("--flip-results"),
            get("--outputs"),
        ) {
            (Some(snap), Some(cands), Some(flips), Some(outputs)) => {
                mode_verify_flips(&snap, expect, &cands, &flips, &outputs)
            }
            _ => usage(),
        },
        "verify-flips-exec" => match (
            get("--snapshot"),
            get("--candidates"),
            get("--source-root"),
            get("--work-root"),
            get("--transcript"),
        ) {
            (Some(snap), Some(cands), Some(source), Some(work), Some(transcript)) => {
                mode_verify_flips_exec(&snap, expect, &cands, &source, &work, &transcript)
            }
            _ => usage(),
        },
        _ => usage(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_known_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(&vec![b'a'; 1_000_000]),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }

    #[test]
    fn bound_set_is_42_and_segments_36() {
        assert_eq!(BOUND.len(), 42);
        let mut sorted = BOUND.to_vec();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), 42);
        assert_eq!(slug(BOUND[0]), "src_argparse");
        assert_eq!(slug(BOUND[17]), "src_lib");
        assert_eq!(slug(BOUND[34]), "mizan_small_tools_src_bin_reproduce_atlas");
        assert_eq!(
            slug(BOUND[35]),
            "mizan_gates_a_src_bin_check_atlas_selfbind"
        );
    }

    #[test]
    fn extraction_matches_declared_scope() {
        let text = "pub fn alpha() {}\n    async unsafe fn beta() {}\nconst fn gamma() {}\nconst LIMIT: usize = 3;\nfn delta(\nstatic mut COUNT: usize = 0;\nmacro_rules! make { () => {} }\npub(crate) fn epsilon() {}\n";
        let fns = extracted_fns(text);
        assert_eq!(
            fns,
            vec![
                ("alpha".to_string(), 1),
                ("beta".to_string(), 2),
                ("gamma".to_string(), 3),
                ("delta".to_string(), 5),
                ("epsilon".to_string(), 8),
            ]
        );
    }

    #[test]
    fn mutation_inside_body_unique_and_typed() {
        let text =
            "fn f() -> usize {\n    let x = 41;\n    x + 1\n}\nfn g() -> bool {\n    true\n}\n";
        let m = planted_mutation(text, 1).expect("mutation");
        assert_eq!(text.matches(&m.find).count(), 1);
        assert_ne!(m.find, m.replace);
        // First token in body position order: 41 -> 42.
        assert!(m.replace.contains("42"), "{}", m.replace);
        let m2 = planted_mutation(text, 5).expect("bool mutation");
        assert!(m2.replace.contains("false"), "{}", m2.replace);
        // Declaration-only fn: no mutation.
        assert!(planted_mutation("fn h();\n", 1).is_none());
    }

    #[test]
    fn mutation_not_in_string_or_comment() {
        let text =
            "fn f() -> usize {\n    // 99 true ==\n    let s = \"77\";\n    s.len() + 5\n}\n";
        let m = planted_mutation(text, 1).expect("mutation");
        assert!(
            m.replace.contains("+ 6") || m.replace.contains("- 5"),
            "{}",
            m.replace
        );
        assert!(!m.find.contains("99"));
    }

    #[test]
    fn json_parse_and_anchor_scan() {
        let v = parse_json(br#"{"a":[1,"x\n",null],"external_anchor":null}"#).unwrap();
        assert!(!external_anchor_non_null(&v));
        let v = parse_json(br#"{"entries":[{"external_anchor":{"root":"x"}}]}"#).unwrap();
        assert!(external_anchor_non_null(&v));
        assert_eq!(json_escape("a\"b\nc"), "a\\\"b\\nc");
    }

    #[test]
    fn manifest_canonical_form() {
        let mut files = BTreeMap::new();
        files.insert("b.rs".to_string(), b"xy".to_vec());
        files.insert("a.rs".to_string(), b"z".to_vec());
        let m = String::from_utf8(manifest_bytes(&files)).unwrap();
        let lines: Vec<&str> = m.lines().collect();
        assert!(lines[0].starts_with("a.rs\t"));
        assert!(lines[0].ends_with("\t1"));
        assert!(lines[1].starts_with("b.rs\t"));
        assert!(m.ends_with('\n') && !m.ends_with("\n\n"));
    }

    #[test]
    fn call_sites_immediate_paren_only() {
        let body =
            "{ alpha(1); beta (2); gamma::<u8>(3); delta!(4); obj.epsilon(5); ns::zeta(6); }";
        let calls = call_sites(body);
        assert!(calls.contains("alpha"), "{calls:?}");
        assert!(
            !calls.contains("beta"),
            "space before paren is not a call site: {calls:?}"
        );
        assert!(
            !calls.contains("gamma"),
            "turbofish is not immediate: {calls:?}"
        );
        assert!(
            !calls.contains("delta"),
            "macro is not a call site: {calls:?}"
        );
        assert!(calls.contains("epsilon"), "{calls:?}");
        assert!(calls.contains("zeta"), "{calls:?}");
    }

    #[test]
    fn mutation_one_per_class_in_scan_order() {
        let text = "fn f(x: usize) -> bool {\n    let a = 10;\n    let b = a + 2;\n    if b == 12 {\n        true\n    } else {\n        false\n    }\n}\n";
        let ms = planted_mutations(text, 1);
        let classes: Vec<&str> = ms.iter().map(|m| m.class).collect();
        assert_eq!(
            classes,
            vec!["numeric", "arithmetic", "comparison", "boolean"]
        );
        for m in &ms {
            assert_eq!(text.matches(&m.find).count(), 1, "{}", m.find);
            assert!(!mutation_is_equivalent(&m.find, &m.replace, m.class));
        }
    }

    #[test]
    fn equivalent_mutant_detection() {
        assert!(mutation_is_equivalent(
            "let a = 1;",
            "let a = 01;",
            "numeric"
        ));
        assert!(mutation_is_equivalent(
            "let a = 1000;",
            "let a = 1_000;",
            "numeric"
        ));
        assert!(mutation_is_equivalent(
            "let a = 0x10;",
            "let a = 16;",
            "numeric"
        ));
        assert!(mutation_is_equivalent("    true", "  true  ", "boolean"));
        assert!(mutation_is_equivalent("a == b", "a == b", "comparison"));
        assert!(!mutation_is_equivalent(
            "let a = 1;",
            "let a = 2;",
            "numeric"
        ));
        assert!(!mutation_is_equivalent("    true", "    false", "boolean"));
        assert!(!mutation_is_equivalent("a == b", "a != b", "comparison"));
        assert!(!mutation_is_equivalent("a + b", "a - b", "arithmetic"));
    }

    #[test]
    fn candidate_id_recomputes() {
        let id = candidate_id("src/a.rs", "f", "let a = 1;", "let a = 2;");
        assert!(id.starts_with("gen-") && id.len() == 20, "{id}");
        assert_eq!(
            id,
            candidate_id("src/a.rs", "f", "let a = 1;", "let a = 2;")
        );
        assert_ne!(
            id,
            candidate_id("src/a.rs", "f", "let a = 1;", "let a = 3;")
        );
    }
    #[test]
    fn gate_predicate_thresholds_exact() {
        assert!(gate_predicate(2.0, 2.5, 2 * 1024 * 1024, 0));
        assert!(!gate_predicate(2.01, 2.5, 2 * 1024 * 1024, 0));
        assert!(!gate_predicate(2.0, 2.51, 2 * 1024 * 1024, 0));
        assert!(!gate_predicate(2.0, 2.5, 2 * 1024 * 1024 - 1, 0));
        assert!(!gate_predicate(0.0, 0.0, 8 * 1024 * 1024, 1));
    }

    #[test]
    fn leg_classify_never_counts_timeout_or_compile_error() {
        let pass_out =
            "running 1 test\ntest depth16_s01_f ... ok\ntest result: ok. 1 passed; 0 failed";
        assert_eq!(
            leg_classify("baseline", Some(0), pass_out, "depth16_s01_f", false),
            "pass"
        );
        assert_eq!(
            leg_classify("fault", Some(0), pass_out, "depth16_s01_f", false),
            "survivor"
        );
        let fail_out = "running 1 test\ntest depth16_s01_f ... FAILED\nthread 'depth16_s01_f' panicked at src/x.rs:1:1:\nassertion `left == right` failed\ntest result: FAILED. 0 passed; 1 failed";
        assert_eq!(
            leg_classify("fault", Some(101), fail_out, "depth16_s01_f", false),
            "assertion-fail"
        );
        // Fabricated-looking FAILED output without assertion panic: invalid.
        let fake = "test depth16_s01_f ... FAILED\ntest result: FAILED. 0 passed; 1 failed";
        assert_eq!(
            leg_classify("fault", Some(101), fake, "depth16_s01_f", false),
            "invalid"
        );
        let compile = "error[E0308]: mismatched types\nerror: could not compile `x`";
        assert_eq!(
            leg_classify("fault", Some(101), compile, "depth16_s01_f", false),
            "compile-error"
        );
        assert_eq!(
            leg_classify("fault", None, fail_out, "depth16_s01_f", true),
            "timeout"
        );
        let zero = "running 0 tests\ntest result: ok. 0 passed; 0 failed";
        assert_eq!(
            leg_classify("baseline", Some(0), zero, "depth16_s01_f", false),
            "invalid"
        );
        assert_eq!(
            leg_classify("repass", Some(101), fail_out, "depth16_s01_f", false),
            "invalid"
        );
    }

    #[test]
    fn attempt_order_round_robin_by_segment() {
        let mk = |segment: &str, fn_name: &str| ExecCand {
            id: format!("gen-{fn_name}"),
            segment: segment.to_string(),
            seg_idx: 0,
            fn_name: fn_name.to_string(),
            mutation_class: "numeric".to_string(),
            find: "1".to_string(),
            replace: "2".to_string(),
            test: format!("depth16_s01_{fn_name}"),
            path: format!("m::x::{fn_name}"),
        };
        let pool = vec![
            mk("b.rs", "b1"),
            mk("a.rs", "a2"),
            mk("a.rs", "a1"),
            mk("b.rs", "b2"),
            mk("a.rs", "a3"),
        ];
        let order = attempt_order(&pool);
        let names: Vec<&str> = order.iter().map(|&i| pool[i].fn_name.as_str()).collect();
        assert_eq!(names, vec!["a1", "b1", "a2", "b2", "a3"]);
    }
}
