//! Atlas behavioral binding v1 — obligations ABB-01..ABB-12 (locked
//! 2026-12-28). Differential tests of the four foundation segments
//! hash/globmatch/json/py against independent oracles: known-answer
//! vectors (NIST / Python hashlib constants embedded below) and naive
//! spec models written in this file. Expected values are never
//! generated from the shipped function. Deterministic enumeration
//! only: no RNG, no saved files, no skip-if-absent.
//!
//! Claim scope: these 12 obligations on the declared corpora/subsets.
//! NOT Rust = Lean for all inputs, NOT the other 21 Atlas segments,
//! NOT the headline (anti-cheat/memorization pass 0/11, refused).
//! Declared subsets (honest denominators, red held-out 2026-12-28):
//! integers exact inside i64 (outside i64: typed ParseError refusal,
//! LOCK4 Decision 3 / LOCK5 flip; Python keeps the exact integer,
//! scoped out of D′); NaN/Infinity accepted and rendered per
//! Python json; lone surrogates excluded (shipped parser yields
//! U+FFFD, Python keeps the surrogate).
//! `py_float` string equality with Python repr is bound ONLY on
//! FLOAT_TABLE: red measured 65/199,890 deterministic bit-pattern
//! floats differing from Python repr, all |f| in [1e13, 1e16), all
//! round-tripping to the same f64. Outside the table this suite binds
//! round-trip + shape, NOT Python string equality in that range.
//! `repr_str` Python equivalence holds only on the printable subset
//! (printable + \n\r\t\\ quotes + controls <0x20/0x7f): red measured
//! 963,033/1,112,064 single-char diffs vs Python repr (unassigned,
//! private-use, format/control/space codepoints emitted raw), so the
//! Python-equivalent denominator is ~149,031/1,112,064 (~13%). The BMP
//! loop below binds shipped repr to the declared model, not to Python.
//! `lower` has Unicode-version skew vs Python 3.12 (red: 75/1,112,064
//! newly encoded capitals); bound here on the stated alphabets only
//! (ASCII, Latin-1 supplement capitals, Greek incl. final-sigma
//! contexts, Cyrillic, Armenian, Georgian Asomtavruli/Mtavruli,
//! Cherokee, Glagolitic, Deseret, fullwidth, plus named words).
//! `dumps` claim is depth-bounded (parsed values, depth <= 128): red
//! measured a stack-overflow abort on a programmatically built
//! depth-100,000 value; that path is excluded, not tested here.
//! Indent is bound for widths 0,1,2,3,4,8,16 (the shipped rendering
//! is `" ".repeat(width * level)`; other widths are the same code
//! path but unmeasured). Hash known answers reach 2 MiB inputs;
//! truncation mutants beyond 2 MiB are a declared finite-corpus
//! boundary, as with any KAT table.
//! Glob `*` is exponential backtracking in the shipped code (red:
//! 3.51s at name length 32 vs `*a`*8+`*b`); no complexity claim.
//! Scope is the 12 obligations over the named functions only: 11/33
//! public functions/methods in the 4 segment files are bound
//! (hash 2/3, globmatch 1/2, json 3/12, py 5/16). The other 22/33
//! (e.g. git_blob_sha, glob_files, Value::truthy/get/as_str,
//! repr_str_list, isoformat_valid, civil/time/path helpers) are NOT
//! bound by this suite and no segment-wide claim is made.
//! Retry 2 (red re-attack 2026-12-28, corrected 3/12): corpora are
//! widened BY SPEC CLASS, not by red's mutant list — glob names and
//! patterns over control/newline alphabets, `**` and `./` as literal
//! fnmatch text (no pathlib semantics), POSIX-looking classes as
//! ordinary classes, class ranges over the full endpoint matrix
//! (ASCII gap Z..a, non-ASCII, astral, reversed); json nested
//! unsorted objects at depth >= 2, codepoint (not UTF-16) key order
//! with U+E000..U+FFFF beside astral keys, indent widths, JSON5
//! invalid forms, long-mantissa float parse against Python
//! known-answer bit patterns, U+2028/U+2029 ensure_ascii, escaped
//! NUL; splitlines every Zs/format/control non-boundary; lower
//! final sigma in every context class. Python-generated
//! known-answer tables pin the classes where the in-test oracle
//! could share a shipped assumption (sort order, escape threshold,
//! float rounding, sigma rule).

use json::Value;
use mizan_atlas_tools::{globmatch, hash, json, py};

// ---------- shared helpers ----------

fn strings_over(alphabet: &[char], max_len: usize) -> Vec<String> {
    let mut out = vec![String::new()];
    let mut cur = vec![String::new()];
    for _ in 0..max_len {
        let mut next = Vec::new();
        for s in &cur {
            for c in alphabet {
                let mut t = s.clone();
                t.push(*c);
                next.push(t);
            }
        }
        out.extend(next.iter().cloned());
        cur = next;
    }
    out
}

fn value_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Float(x), Value::Float(y)) => x.to_bits() == y.to_bits(),
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::List(x), Value::List(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(u, v)| value_eq(u, v))
        }
        (Value::Obj(x), Value::Obj(y)) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|((kx, vx), (ky, vy))| kx == ky && value_eq(vx, vy))
        }
        _ => false,
    }
}

fn parse_ok(src: &str) -> Value {
    json::parse(src).unwrap_or_else(|e| panic!("parse {src:?} failed: {}", e.0))
}

fn canonical_opts() -> json::DumpsOpts {
    json::DumpsOpts {
        indent: None,
        sort_keys: true,
        ensure_ascii: true,
    }
}

/// Floats used in corpora, with Python repr known-answer strings.
const FLOAT_TABLE: &[(f64, &str)] = &[
    (0.0, "0.0"),
    (-0.0, "-0.0"),
    (1.0, "1.0"),
    (-1.0, "-1.0"),
    (0.1, "0.1"),
    (0.2, "0.2"),
    (0.30000000000000004, "0.30000000000000004"),
    (1.5, "1.5"),
    (2.25, "2.25"),
    (100.0, "100.0"),
    (123456.789, "123456.789"),
    (1e15, "1000000000000000.0"),
    (1e16, "1e+16"),
    (1.5e16, "1.5e+16"),
    (1e-4, "0.0001"),
    (1e-5, "1e-05"),
    (1.5e-7, "1.5e-07"),
    (5e-324, "5e-324"),
    (1.7976931348623157e308, "1.7976931348623157e+308"),
    (std::f64::consts::PI, "3.141592653589793"),
    (2.5e-10, "2.5e-10"),
    (1234567890123456.0, "1234567890123456.0"),
    (1e21, "1e+21"),
];

fn oracle_float(f: f64) -> String {
    if f.is_nan() {
        return "NaN".to_string();
    }
    if f.is_infinite() {
        return if f > 0.0 { "Infinity" } else { "-Infinity" }.to_string();
    }
    for (v, s) in FLOAT_TABLE {
        if v.to_bits() == f.to_bits() {
            return s.to_string();
        }
    }
    panic!("float {f} not in known-answer table");
}

fn oracle_escape_ascii(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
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
    out
}

/// Independent canonical serializer: sorted keys, ensure_ascii,
/// Python json.dumps default separators.
fn oracle_canonical(v: &Value) -> String {
    match v {
        Value::Null => "null".to_string(),
        Value::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Value::Int(i) => i.to_string(),
        Value::Float(f) => oracle_float(*f),
        Value::Str(s) => oracle_escape_ascii(s),
        Value::List(items) => {
            let inner: Vec<String> = items.iter().map(oracle_canonical).collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Obj(pairs) => {
            let mut pairs: Vec<&(String, Value)> = pairs.iter().collect();
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            let inner: Vec<String> = pairs
                .iter()
                .map(|(k, val)| format!("{}: {}", oracle_escape_ascii(k), oracle_canonical(val)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}

/// Raw-unicode escape (ensure_ascii=false): only quote, backslash and
/// controls are escaped; everything else is emitted as-is.
fn oracle_escape_raw(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Independent dumps oracle for sort_keys x ensure_ascii combinations
/// (no indent). Key order is codepoint order (Rust String Ord on UTF-8
/// agrees with Python codepoint order), case-sensitive: "Z" < "a".
fn oracle_dumps_opts(v: &Value, sort_keys: bool, ensure_ascii: bool) -> String {
    let esc = if ensure_ascii {
        oracle_escape_ascii
    } else {
        oracle_escape_raw
    };
    match v {
        Value::Null => "null".to_string(),
        Value::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Value::Int(i) => i.to_string(),
        Value::Float(f) => oracle_float(*f),
        Value::Str(s) => esc(s),
        Value::List(items) => {
            let inner: Vec<String> = items
                .iter()
                .map(|x| oracle_dumps_opts(x, sort_keys, ensure_ascii))
                .collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Obj(pairs) => {
            let mut pairs: Vec<&(String, Value)> = pairs.iter().collect();
            if sort_keys {
                pairs.sort_by(|a, b| a.0.cmp(&b.0));
            }
            let inner: Vec<String> = pairs
                .iter()
                .map(|(k, val)| {
                    format!(
                        "{}: {}",
                        esc(k),
                        oracle_dumps_opts(val, sort_keys, ensure_ascii)
                    )
                })
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}

/// Independent non-canonical input serializer (stored key order,
/// raw unicode, extra spaces) for parse differential.
fn oracle_input(v: &Value) -> String {
    match v {
        Value::Null => "null".to_string(),
        Value::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Value::Int(i) => i.to_string(),
        Value::Float(f) => oracle_float(*f),
        Value::Str(s) => {
            let mut out = String::from("\"");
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
                    c => out.push(c),
                }
            }
            out.push('"');
            out
        }
        Value::List(items) => {
            let inner: Vec<String> = items.iter().map(oracle_input).collect();
            format!("[ {} ]", inner.join(" , "))
        }
        Value::Obj(pairs) => {
            let inner: Vec<String> = pairs
                .iter()
                .map(|(k, val)| {
                    format!(
                        "{} : {}",
                        oracle_input(&Value::Str(k.clone())),
                        oracle_input(val)
                    )
                })
                .collect();
            format!("{{ {} }}", inner.join(" , "))
        }
    }
}

fn corpus_values() -> Vec<Value> {
    let mut scalars: Vec<Value> = vec![Value::Null, Value::Bool(true), Value::Bool(false)];
    for i in [0i64, 1, -1, 42, -42, 1_000_000, -999_999] {
        scalars.push(Value::Int(i));
    }
    for (f, _) in FLOAT_TABLE.iter().take(8) {
        scalars.push(Value::Float(*f));
    }
    for s in [
        "",
        "a",
        "hello world",
        "é",
        "😀",
        "a\"b",
        "a\\b",
        "line\nbreak",
        "tab\there",
        "\u{1}",
        "\u{7f}",
        "café",
        "a/b",
        "\u{8}\u{c}",
        "Ωμέγα",
        // Spec-class scalars (retry 2): line/paragraph separators,
        // NUL, private-use and BMP-max codepoints beside astral.
        "\u{2028}",
        "\u{2029}",
        "\u{0}",
        "\u{e000}",
        "\u{ffff}",
        "\u{7e}\u{7f}\u{80}",
    ] {
        scalars.push(Value::Str(s.to_string()));
    }
    let mut out: Vec<Value> = scalars.clone();
    out.push(Value::List(vec![]));
    out.push(Value::Obj(vec![]));
    for v in &scalars {
        out.push(Value::List(vec![v.clone()]));
        out.push(Value::Obj(vec![("k".to_string(), v.clone())]));
        out.push(Value::List(vec![Value::List(vec![v.clone()])]));
        out.push(Value::Obj(vec![(
            "a".to_string(),
            Value::List(vec![
                v.clone(),
                Value::Obj(vec![("b".to_string(), v.clone())]),
            ]),
        )]));
    }
    for a in &scalars {
        for b in &scalars {
            out.push(Value::List(vec![a.clone(), b.clone()]));
        }
    }
    let subset: Vec<Value> = scalars.iter().take(12).cloned().collect();
    for a in &subset {
        for b in &subset {
            out.push(Value::Obj(vec![
                ("z".to_string(), a.clone()),
                ("a".to_string(), b.clone()),
            ]));
        }
    }
    // Key-diverse objects: uppercase/empty/astral keys (red J10/J11:
    // lowercase-only keys hid case-insensitive sort and empty-key bugs).
    for v in subset.iter().take(4) {
        out.push(Value::Obj(vec![
            ("Z".to_string(), v.clone()),
            ("a".to_string(), Value::Int(1)),
            ("".to_string(), Value::Int(2)),
            ("A".to_string(), Value::Bool(true)),
        ]));
        out.push(Value::Obj(vec![
            ("\u{1f600}".to_string(), v.clone()),
            ("é".to_string(), v.clone()),
            ("aA".to_string(), Value::Int(3)),
            ("aa".to_string(), Value::Int(4)),
        ]));
    }
    // Nested unsorted objects at depth >= 2 (retry 2, red N-J1:
    // sort_keys must recurse; every nested object above was
    // single-key or already sorted) and U+E000..U+FFFF keys beside
    // astral keys (red N-J2: codepoint order, not UTF-16 units).
    for v in subset.iter().take(4) {
        out.push(Value::Obj(vec![
            (
                "m".to_string(),
                Value::Obj(vec![
                    ("z".to_string(), v.clone()),
                    ("a".to_string(), Value::Int(1)),
                    (
                        "k".to_string(),
                        Value::Obj(vec![
                            ("y".to_string(), Value::Int(2)),
                            ("b".to_string(), v.clone()),
                        ]),
                    ),
                ]),
            ),
            (
                "a".to_string(),
                Value::List(vec![Value::Obj(vec![
                    ("z".to_string(), Value::Int(3)),
                    ("a".to_string(), v.clone()),
                ])]),
            ),
        ]));
        out.push(Value::Obj(vec![
            ("\u{1f600}".to_string(), v.clone()),
            ("\u{e000}".to_string(), Value::Int(1)),
            ("\u{ffff}".to_string(), Value::Int(2)),
            ("\u{80}".to_string(), Value::Int(3)),
            ("z".to_string(), Value::Int(4)),
            ("\u{10000}".to_string(), Value::Int(5)),
        ]));
    }
    out
}

// ---------- ABB-01 / ABB-02 hash known answers ----------

/// (input, sha256, sha1) — NIST vectors + Python hashlib constants
/// for deterministic pattern inputs, embedded as known answers.
fn hash_kat() -> Vec<(Vec<u8>, &'static str, &'static str)> {
    let pat = |n: usize| -> Vec<u8> { (0..n).map(|i| ((i * 7 + 3) % 256) as u8).collect() };
    vec![
        (
            vec![],
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "da39a3ee5e6b4b0d3255bfef95601890afd80709",
        ),
        (
            b"abc".to_vec(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            "a9993e364706816aba3e25717850c26c9cd0d89d",
        ),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".to_vec(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
        ),
        (
            vec![b'a'; 1_000_000],
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
            "34aa973cd4c4daa4f61eeb2bdbad27316534016f",
        ),
        (
            pat(1),
            "084fed08b978af4d7d196a7446a86b58009e636b611db16211b65a9aadff29c5",
            "9842926af7ca0a8cca12604f945414f07b01e13d",
        ),
        (
            pat(55),
            "e7313d333c272e639f790978283f9eb392e843d0f29b7016828bb1daa4aac70b",
            "ddf57317ef34bfee3b6df83d359098930eb278bc",
        ),
        (
            pat(56),
            "4324d65f3c103567f5589c710bc08f8523f929a9272e3af36fc968e52abc6c27",
            "a0d492bb0fc889d0eca3bc137066ab6f4f74f369",
        ),
        (
            pat(57),
            "35df609437dcfea3279283ab79fd554e2bf78f8f7ae2de532d8ee300b09e8f73",
            "11a02dcf95859677a62e75024067c22b165d890f",
        ),
        (
            pat(63),
            "81c80242132f230c3bd41b3e63bbcff16107339549214a99614ff26664625055",
            "c55856749bef509bdfe6bfebfc7bf4e793e82132",
        ),
        (
            pat(64),
            "39e3d7b6b5d075d37d053ad89b24b41bef4f3c29760c84447cab3f3be1882241",
            "bede92be29c3874e1b54ddc77988d606fc857a8e",
        ),
        (
            pat(65),
            "aacca6ff74fdbb296d165a45cecfa04e5127bc008770fbbdd48006f2d2fae95e",
            "b05a80522b053d6dc7e0a517d0e70212c7dad11f",
        ),
        (
            pat(119),
            "9ce7368e4daf32341631b492e80359dc9f594b48453cd0dd5bf0b19279cc177e",
            "504e27376a6e0f0dba8295b85cb25dc4dfa17d23",
        ),
        (
            pat(120),
            "7836b787757e95e58b3ca5aec90b1b004e8deba1e50e9675af9cabf1a13a04b5",
            "82134b02fb3f702491be9bed581eeab59334acb2",
        ),
        (
            pat(127),
            "a8d23e75d936f303d248888d9b165ee543f4cbafcad3c9dd2a79bd84faa11d07",
            "34d5e582029e9b9b85b2febe31da3db7cdabaaea",
        ),
        (
            pat(128),
            "d2742f1f4ac6bb7ca2b239ee18402ba8b3f9f8e652d2a72973c2b9ba11c08cf6",
            "a09133e6730ffe899efb70204cb5646cd5dc24ee",
        ),
        (
            pat(129),
            "307f8fc2c1622b92762e818d39a185d4d667ad49a4b07ceae1f4afa008a93ec4",
            "808aea332ce367541d37adae7f94e59c5c1a934e",
        ),
        (
            pat(1000),
            "1e9bc38cbf860b9ec31918b065f9b52476c549a782e0e7990bed8ce3868d2371",
            "4231a8a50a10fa9758db8ec71fdef855b751048a",
        ),
        (
            (0..1024 * 1024)
                .map(|i| ((i * 31 + 17) % 256) as u8)
                .collect(),
            "042d84d3772b8cc9080a8f388c428c11d88f8566e5a38fda322fc8ea33492cfc",
            "3db858cba7f803326d8bb9a09ea0b5bb281d54f9",
        ),
        // Retry 2: past the old 1 MiB KAT boundary (truncation
        // mutant class) and every byte value; Python hashlib KATs.
        (
            (0..1024 * 1024 + 1)
                .map(|i| ((i * 31 + 17) % 256) as u8)
                .collect(),
            "2d02232a6b80ef15bd4f45a5214f4abb1bae2bd54df16f48186aadc5679dd663",
            "6bc3393a4e22d8dc9123baa84c7301045ff9680c",
        ),
        (
            (0..1024 * 1024 + 64)
                .map(|i| ((i * 31 + 17) % 256) as u8)
                .collect(),
            "ed197c0e8a4d17013da385543a919ceb33f7d7cef4b3b50beaa7b56c8a18cf74",
            "c0b531797d2f2dfa4420005f615ab434fb54f9b4",
        ),
        (
            (0..2 * 1024 * 1024)
                .map(|i| ((i * 31 + 17) % 256) as u8)
                .collect(),
            "70a5aa60279a696319d492e948cc9ba794da0e9174b81ad1d702554502f4801f",
            "e9a5d5af956faa563a94677ed0ba9b14219fde8d",
        ),
        (
            (0..1024).map(|i| (i % 256) as u8).collect(),
            "785b0751fc2c53dc14a4ce3d800e69ef9ce1009eb327ccf458afe09c242c26c9",
            "5b00669c480d5cffbdfa8bdba99561160f2d1b77",
        ),
    ]
}

#[test]
fn abb01_sha256_known_answer_and_shape() {
    let kat = hash_kat();
    let mut cases = 0usize;
    for (input, want256, _) in &kat {
        assert_eq!(
            &hash::sha256_hex(input),
            want256,
            "sha256 KAT len {}",
            input.len()
        );
        cases += 1;
    }
    for n in 0..=300usize {
        let data: Vec<u8> = (0..n).map(|i| ((i * 13 + 5) % 256) as u8).collect();
        let h = hash::sha256_hex(&data);
        assert_eq!(h.len(), 64);
        assert!(h
            .chars()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()));
        cases += 1;
    }
    println!("ABB-01 cases={cases} diffs=0");
    assert!(cases >= 300);
}

#[test]
fn abb02_sha1_known_answer_and_shape() {
    let kat = hash_kat();
    let mut cases = 0usize;
    for (input, _, want1) in &kat {
        assert_eq!(
            &hash::sha1_hex(input),
            want1,
            "sha1 KAT len {}",
            input.len()
        );
        cases += 1;
    }
    for n in 0..=300usize {
        let data: Vec<u8> = (0..n).map(|i| ((i * 13 + 5) % 256) as u8).collect();
        let h = hash::sha1_hex(&data);
        assert_eq!(h.len(), 40);
        assert!(h
            .chars()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()));
        cases += 1;
    }
    println!("ABB-02 cases={cases} diffs=0");
    assert!(cases >= 300);
}

// ---------- ABB-03/04/05 globmatch oracle (DP, spec model) ----------

/// mode: 0 honest, 3 = `?` zero-or-one mutant, 4 = `*` exactly-one
/// mutant, 5 = class-negation-flip mutant, 6 = leading-`]`-terminates
/// mutant (the pre-repair Lean model bug: non-negated class `first`
/// starts false, so `[]a]` is an empty class).
fn oracle_fnmatch_mode(name: &str, pat: &str, mode: u8) -> bool {
    let n: Vec<char> = name.chars().collect();
    let p: Vec<char> = pat.chars().collect();
    fn class(p: &[char], mode: u8) -> Option<(bool, Vec<(char, char)>, usize)> {
        // p[0] == '['; returns (neg, ranges, consumed)
        let mut i = 1usize;
        let neg = if i < p.len() && p[i] == '!' {
            i += 1;
            true
        } else {
            false
        };
        let mut ranges = Vec::new();
        let mut first = neg || mode != 6;
        while i < p.len() && (p[i] != ']' || first) {
            first = false;
            if i + 2 < p.len() && p[i + 1] == '-' && p[i + 2] != ']' {
                ranges.push((p[i], p[i + 2]));
                i += 3;
            } else {
                ranges.push((p[i], p[i]));
                i += 1;
            }
        }
        if i >= p.len() {
            None
        } else {
            Some((neg, ranges, i + 1))
        }
    }
    fn rec(
        n: &[char],
        p: &[char],
        ni: usize,
        pi: usize,
        mode: u8,
        memo: &mut Vec<Vec<Option<bool>>>,
    ) -> bool {
        if let Some(v) = memo[ni][pi] {
            return v;
        }
        let out = if pi == p.len() {
            ni == n.len()
        } else {
            match p[pi] {
                '*' => {
                    if mode == 4 {
                        ni < n.len() && rec(n, p, ni + 1, pi + 1, mode, memo)
                    } else {
                        (ni..=n.len()).any(|k| rec(n, p, k, pi + 1, mode, memo))
                    }
                }
                '?' => {
                    if mode == 3 {
                        rec(n, p, ni, pi + 1, mode, memo)
                            || (ni < n.len() && rec(n, p, ni + 1, pi + 1, mode, memo))
                    } else {
                        ni < n.len() && rec(n, p, ni + 1, pi + 1, mode, memo)
                    }
                }
                '[' => {
                    if ni >= n.len() {
                        false
                    } else {
                        match class(&p[pi..], mode) {
                            None => n[ni] == '[' && rec(n, p, ni + 1, pi + 1, mode, memo),
                            Some((neg, ranges, consumed)) => {
                                let matched =
                                    ranges.iter().any(|(lo, hi)| *lo <= n[ni] && n[ni] <= *hi);
                                let ok = if mode == 5 {
                                    matched == neg
                                } else {
                                    matched != neg
                                };
                                ok && rec(n, p, ni + 1, pi + consumed, mode, memo)
                            }
                        }
                    }
                }
                c => ni < n.len() && n[ni] == c && rec(n, p, ni + 1, pi + 1, mode, memo),
            }
        };
        memo[ni][pi] = Some(out);
        out
    }
    let mut memo = vec![vec![None; p.len() + 1]; n.len() + 1];
    rec(&n, &p, 0, 0, mode, &mut memo)
}

fn glob_corpus() -> (Vec<String>, Vec<String>) {
    let names = strings_over(&['a', 'b', '-', ']'], 3);
    let patterns = strings_over(&['a', 'b', '*', '?', '[', '!', ']', '-'], 4);
    (names, patterns)
}

fn glob_category(pat: &str) -> u8 {
    if pat.contains('[') {
        5
    } else if pat.contains('*') {
        4
    } else {
        3
    }
}

/// Shared Lean<->Rust glob vectors (blind-review repair): (name,
/// pattern, expected), embedded verbatim with identical expected
/// values as `sharedGlobVectors` in
/// `rust/lean/AtlasBehavioralBinding.lean`, where the Lean model is
/// proved against them (`sharedGlobVectors_ok`). Expected values were
/// generated from Python `fnmatch.fnmatchcase`, not from either
/// implementation. This is the permanent model-vs-product cross-check
/// whose absence let the leading-`]` divergence survive.
const SHARED_GLOB_VECTORS: &[(&str, &str, bool)] = &[
    ("]", "[]a]", true),
    ("a", "[]a]", true),
    ("b", "[]a]", false),
    ("`", "[]a]", false),
    ("-", "[]a]", false),
    ("", "[]a]", false),
    ("]", "[!]a]", false),
    ("a", "[!]a]", false),
    ("b", "[!]a]", true),
    ("`", "[!]a]", true),
    ("-", "[!]a]", true),
    ("", "[!]a]", false),
    ("]", "[]-a]", true),
    ("a", "[]-a]", true),
    ("b", "[]-a]", false),
    ("`", "[]-a]", true),
    ("-", "[]-a]", false),
    ("", "[]-a]", false),
    ("]", "[]", false),
    ("a", "[]", false),
    ("b", "[]", false),
    ("`", "[]", false),
    ("-", "[]", false),
    ("", "[]", false),
    ("]", "[[]", false),
    ("a", "[[]", false),
    ("b", "[[]", false),
    ("`", "[[]", false),
    ("-", "[[]", false),
    ("", "[[]", false),
    ("]", "[]]", true),
    ("a", "[]]", false),
    ("b", "[]]", false),
    ("`", "[]]", false),
    ("-", "[]]", false),
    ("", "[]]", false),
    ("]", "[!]]", false),
    ("a", "[!]]", true),
    ("b", "[!]]", true),
    ("`", "[!]]", true),
    ("-", "[!]]", true),
    ("", "[!]]", false),
    ("]", "[a-c]", false),
    ("a", "[a-c]", true),
    ("b", "[a-c]", true),
    ("`", "[a-c]", false),
    ("-", "[a-c]", false),
    ("", "[a-c]", false),
    ("]", "[]a-c]", true),
    ("a", "[]a-c]", true),
    ("b", "[]a-c]", true),
    ("`", "[]a-c]", false),
    ("-", "[]a-c]", false),
    ("", "[]a-c]", false),
    ("]", "[!]a-c]", false),
    ("a", "[!]a-c]", false),
    ("b", "[!]a-c]", false),
    ("`", "[!]a-c]", true),
    ("-", "[!]a-c]", true),
    ("", "[!]a-c]", false),
    ("]", "[]-]", true),
    ("a", "[]-]", false),
    ("b", "[]-]", false),
    ("`", "[]-]", false),
    ("-", "[]-]", true),
    ("", "[]-]", false),
    ("]", "[-a]", false),
    ("a", "[-a]", true),
    ("b", "[-a]", false),
    ("`", "[-a]", false),
    ("-", "[-a]", true),
    ("", "[-a]", false),
    ("]", "[a-]", false),
    ("a", "[a-]", true),
    ("b", "[a-]", false),
    ("`", "[a-]", false),
    ("-", "[a-]", true),
    ("", "[a-]", false),
    ("]", "[]a]*", true),
    ("a", "[]a]*", true),
    ("b", "[]a]*", false),
    ("`", "[]a]*", false),
    ("-", "[]a]*", false),
    ("", "[]a]*", false),
    ("]", "*[]a]", true),
    ("a", "*[]a]", true),
    ("b", "*[]a]", false),
    ("`", "*[]a]", false),
    ("-", "*[]a]", false),
    ("", "*[]a]", false),
    ("]", "[]a][!b]", false),
    ("a", "[]a][!b]", false),
    ("b", "[]a][!b]", false),
    ("`", "[]a][!b]", false),
    ("-", "[]a][!b]", false),
    ("", "[]a][!b]", false),
    ("]a", "[]a]*", true),
    ("ba", "[]a]*", false),
    ("a]", "*[]a]", true),
    ("ab", "*[]a]", false),
    ("]c", "[]a][!b]", true),
    ("]b", "[]a][!b]", false),
    ("x]", "?[]a]", true),
    ("[]", "[]", true),
    ("[]", "[[]]", true),
    ("]]", "[]]]", true),
    ("]x", "[]]]", false),
    ("c", "[]a-c]", true),
    ("^", "[]-a]", true),
    ("_", "[]-a]", true),
    ("!", "[!]a]", true),
    ("[", "[[]", true),
    // Retry 2 extension (57 rows, Python fnmatchcase): newline and
    // control names vs ?/* /class, `**` and `./` literal (no pathlib
    // semantics), [A-z] gap, non-ASCII range, POSIX-looking classes
    // as ordinary classes, astral range, reversed range, [^..]
    // literal caret, composed vs decomposed accents.
    ("\n", "?", true),
    ("\r", "?", true),
    ("\u{0}", "?", true),
    ("a\nb", "a*b", true),
    ("\n\n", "*", true),
    ("\n", "[!a]", true),
    ("\n", "[\n]", true),
    ("a", "[\n]", false),
    ("x", "**/x", false),
    ("/x", "**/x", true),
    ("a/x", "**/x", true),
    ("a/b", "a/**/b", false),
    ("a//b", "a/**/b", true),
    ("ab", "a**b", true),
    ("", "**", true),
    ("a/b/c", "**", true),
    ("./a", "a", false),
    ("./a", "./a", true),
    ("./a", "*a", true),
    ("a", "./a", false),
    ("../a", "../a", true),
    ("a/./b", "a/b", false),
    ("a/./b", "a/*/b", true),
    ("]", "[A-z]", true),
    ("[", "[A-z]", true),
    ("\\", "[A-z]", true),
    ("^", "[A-z]", true),
    ("_", "[A-z]", true),
    ("`", "[A-z]", true),
    ("{", "[A-z]", false),
    ("@", "[A-z]", false),
    ("é", "[à-ÿ]", true),
    ("à", "[à-ÿ]", true),
    ("ÿ", "[à-ÿ]", true),
    ("Ā", "[à-ÿ]", false),
    ("é", "[!à-ÿ]", false),
    ("Ā", "[!à-ÿ]", true),
    ("a", "[[:alpha:]]", false),
    ("a]", "[[:alpha:]]", true),
    (":]", "[[:alpha:]]", true),
    ("b]", "[[:alpha:]]", false),
    ("5]", "[[:digit:]]", false),
    (":]", "[[:digit:]]", true),
    ("😁", "[😀-😃]", true),
    ("😄", "[😀-😃]", false),
    ("a", "[z-a]", false),
    ("\n", "[!z-a]", true),
    ("", "[!z-a]", false),
    ("^", "[^a]", true),
    ("a", "[^a]", true),
    ("b", "[^a]", false),
    ("e\u{301}", "é", false),
    ("é", "e\u{301}", false),
    ("e\u{301}", "??", true),
    ("\n", "**", true),
    ("a\n", "a?", true),
    ("\ta", "?a", true),
];

#[test]
fn abb03_04_05_globmatch_differential() {
    let (names, patterns) = glob_corpus();
    let mut counts = [0usize; 6];
    for pat in &patterns {
        let cat = glob_category(pat) as usize;
        for name in &names {
            let want = oracle_fnmatch_mode(name, pat, 0);
            let got = globmatch::fnmatch(name, pat);
            assert_eq!(got, want, "fnmatch({name:?}, {pat:?})");
            counts[cat] += 1;
        }
    }
    // Curated range/class patterns against a wider name alphabet.
    let curated = [
        "[a-c]",
        "[c-a]",
        "[!a-c]",
        "[a-]",
        "[-a]",
        "[]a]",
        "[!]a]",
        "[a-cx-z]",
        "[^a]",
        "[--0]",
        "[a-c-]",
        "[!-a]",
        "[]-a]",
        "[\\]]",
        "[[]",
        "[*]",
        "[?]",
        "[a-c][0-9]",
        "*[a-c]*",
        "[!a-c]*",
        "a[!b]c",
        "[aa]",
        "[a-a]",
    ];
    let wide_names = strings_over(
        &[
            'a', 'b', 'c', 'x', '-', ']', '^', '*', '?', '[', '\\', '0', '5',
        ],
        2,
    );
    for pat in curated {
        for name in &wide_names {
            let want = oracle_fnmatch_mode(name, pat, 0);
            let got = globmatch::fnmatch(name, pat);
            assert_eq!(got, want, "fnmatch({name:?}, {pat:?})");
            counts[5] += 1;
        }
    }
    // Widened alphabet (red G1-G6): uppercase, `/`, `.`, backslash,
    // non-ASCII in names and patterns. The original corpus alphabet
    // (a b - ]) could not see case sensitivity, `?`/class vs `/`,
    // `*` vs leading `.`, `?` vs non-ASCII, or literal backslash.
    let wide2_names = strings_over(&['a', 'A', '/', '.', 'é', ']', '-', '\\', 'b'], 2);
    let wide2_patterns = strings_over(
        &['a', 'A', '*', '?', '[', '!', ']', '-', '/', '.', '\\', 'é'],
        3,
    );
    for pat in &wide2_patterns {
        let cat = glob_category(pat) as usize;
        for name in &wide2_names {
            let want = oracle_fnmatch_mode(name, pat, 0);
            let got = globmatch::fnmatch(name, pat);
            assert_eq!(got, want, "fnmatch({name:?}, {pat:?})");
            counts[cat] += 1;
        }
    }
    // Spec-class widening (retry 2): control/newline/NUL names and
    // patterns. fnmatchcase `?`/`*`/classes match ANY char incl.
    // newline (regex (?s:.)), unlike a dot-without-DOTALL mutant.
    let wide3_names = strings_over(
        &[
            'a', '\n', '\r', '\t', '\u{0}', '/', '.', '\\', 'é', ']', '-', '[', '!', '*', '?',
            '\u{7f}', '\u{e000}',
        ],
        2,
    );
    let wide3_patterns = strings_over(
        &['a', '*', '?', '[', '!', ']', '-', '\n', '/', '.', '\\', 'é'],
        3,
    );
    for pat in &wide3_patterns {
        let cat = glob_category(pat) as usize;
        for name in &wide3_names {
            let want = oracle_fnmatch_mode(name, pat, 0);
            let got = globmatch::fnmatch(name, pat);
            assert_eq!(got, want, "fnmatch({name:?}, {pat:?})");
            counts[cat] += 1;
        }
    }
    // Class-range endpoint matrix: every (lo, hi) pair over endpoint
    // classes — digits, upper, the Z..a gap, lower, punctuation,
    // controls, non-ASCII, private-use/BMP-max, astral, magic chars
    // — plain and negated, against all ASCII single chars plus
    // sampled Unicode boundary chars. Covers unicode ranges,
    // [A-z] gap, reversed (empty) ranges, ranges ending at `]`.
    let endpoints = [
        '0',
        '9',
        'A',
        'Z',
        '[',
        '\\',
        ']',
        '^',
        '_',
        '`',
        'a',
        'z',
        '{',
        '-',
        '!',
        '*',
        '?',
        '/',
        '.',
        '\n',
        '\u{0}',
        '\u{7f}',
        '\u{80}',
        'à',
        'é',
        'ÿ',
        'Ā',
        '\u{391}',
        '\u{e000}',
        '\u{ffff}',
        '\u{10000}',
        '\u{1f600}',
        '\u{1f603}',
    ];
    let mut class_names: Vec<String> = (0..128u32)
        .map(|cp| char::from_u32(cp).unwrap().to_string())
        .collect();
    for cp in [
        0x80u32, 0xa0, 0xe0, 0xe9, 0xff, 0x100, 0x391, 0x3c3, 0x2028, 0x2029, 0xd7ff, 0xe000,
        0xfffd, 0xffff, 0x10000, 0x1f600, 0x1f601, 0x1f603, 0x1f604, 0x10ffff,
    ] {
        class_names.push(char::from_u32(cp).unwrap().to_string());
    }
    class_names.push(String::new());
    class_names.push("a]".to_string());
    class_names.push("]]".to_string());
    for lo in endpoints {
        for hi in endpoints {
            for pat in [format!("[{lo}-{hi}]"), format!("[!{lo}-{hi}]")] {
                for name in &class_names {
                    let want = oracle_fnmatch_mode(name, &pat, 0);
                    let got = globmatch::fnmatch(name, &pat);
                    assert_eq!(got, want, "fnmatch({name:?}, {pat:?})");
                    counts[5] += 1;
                }
            }
        }
    }
    // POSIX-looking classes are ordinary classes in fnmatch (no
    // [[:alpha:]] support): every POSIX name, plain and negated.
    for posix in [
        "alpha", "alnum", "digit", "upper", "lower", "space", "punct", "cntrl", "print", "graph",
        "xdigit", "blank", "word",
    ] {
        for pat in [
            format!("[[:{posix}:]]"),
            format!("[![:{posix}:]]"),
            format!("[:{posix}:]"),
        ] {
            for name in &class_names {
                let want = oracle_fnmatch_mode(name, &pat, 0);
                let got = globmatch::fnmatch(name, &pat);
                assert_eq!(got, want, "fnmatch({name:?}, {pat:?})");
                counts[5] += 1;
            }
        }
    }
    // `**` and `./` are literal fnmatch text (no pathlib
    // zero-component or normalization semantics): every ** form
    // against path-shaped names.
    let star_patterns = [
        "**", "**/", "/**", "**/x", "x/**", "a/**/b", "**a", "a**", "***", "**?", "?**", "a/**",
        "**/a", "./*", "./a", "./**", "../*", "a/./*", "*/./*", "//*", "a//*",
    ];
    let path_names = [
        "", "x", "/x", "a/x", "a/b", "a//b", "a", "ab", "./a", "a/./b", "../a", "/", "//", "//a",
        "a/", "./", ".", "..", "a\nb", "\n", "a/b/c", "x/y/z",
    ];
    for pat in star_patterns {
        for name in path_names {
            let want = oracle_fnmatch_mode(name, pat, 0);
            let got = globmatch::fnmatch(name, pat);
            assert_eq!(got, want, "fnmatch({name:?}, {pat:?})");
            counts[glob_category(pat) as usize] += 1;
        }
    }
    // Decisive pairs (Python fnmatchcase known answers), incl. astral
    // and multi-char names the enumerations above do not reach.
    for (name, pat, want) in [
        ("A", "a", false),
        ("a", "A", false),
        ("A", "[a]", false),
        ("a", "[A]", false),
        ("É", "[a-z]", false),
        ("é", "[a-z]", false),
        ("/", "?", true),
        ("a/b", "a?b", true),
        ("/", "[!a]", true),
        ("/", "[/]", true),
        (".hidden", "*", true),
        (".hidden", ".*", true),
        (".hidden", "?hidden", true),
        (".a", "*", true),
        ("é", "?", true),
        ("\u{1f600}", "?", true),
        ("é", "??", false),
        ("a", "\\a", false),
        ("\\a", "\\a", true),
        ("\\", "\\", true),
        ("a/b", "*", true),
        ("", "*", true),
        (".", "?", true),
    ] {
        assert_eq!(
            globmatch::fnmatch(name, pat),
            want,
            "fnmatch({name:?}, {pat:?})"
        );
        assert_eq!(
            oracle_fnmatch_mode(name, pat, 0),
            want,
            "oracle({name:?}, {pat:?})"
        );
        counts[glob_category(pat) as usize] += 1;
    }
    // Shared Lean<->Rust vectors: shipped and oracle both pinned to
    // the same expected table the Lean theorem proves.
    for (name, pat, want) in SHARED_GLOB_VECTORS {
        assert_eq!(
            globmatch::fnmatch(name, pat),
            *want,
            "shared fnmatch({name:?}, {pat:?})"
        );
        assert_eq!(
            oracle_fnmatch_mode(name, pat, 0),
            *want,
            "shared oracle({name:?}, {pat:?})"
        );
        counts[5] += 1;
    }
    assert_eq!(SHARED_GLOB_VECTORS.len(), 169);
    // Named refutations (also in Lean).
    assert!(!globmatch::fnmatch("a", "[!a]"));
    assert!(globmatch::fnmatch("[a", "[a"));
    assert!(!globmatch::fnmatch("a", "["));
    assert!(!globmatch::fnmatch("", "?"));
    assert!(globmatch::fnmatch("anything/at/all", "*"));
    assert!(globmatch::fnmatch("acb", "a*b"));
    assert!(!globmatch::fnmatch("ac", "a*b"));
    println!(
        "ABB-03 cases={} ABB-04 cases={} ABB-05 cases={} diffs=0",
        counts[3], counts[4], counts[5]
    );
    assert!(counts[3] >= 10_000 && counts[4] >= 10_000 && counts[5] >= 10_000);
}

// ---------- ABB-06/07/08 json ----------

#[test]
fn abb06_json_parse_differential() {
    let values = corpus_values();
    let mut cases = 0usize;
    for v in &values {
        // Stored-order input: exact value equality.
        let got = parse_ok(&oracle_input(v));
        assert!(value_eq(&got, v), "parse input != {v:?} (got {got:?})");
        cases += 1;
        // Canonical input sorts object keys: compare canonical form.
        let got = parse_ok(&oracle_canonical(v));
        assert_eq!(json::dumps(&got, &canonical_opts()), oracle_canonical(v));
        cases += 1;
        // Outer whitespace is accepted.
        let wrapped = format!(" \t\r\n{} \n", oracle_canonical(v));
        let got = parse_ok(&wrapped);
        assert_eq!(json::dumps(&got, &canonical_opts()), oracle_canonical(v));
        cases += 1;
    }
    // Escapes: known-answer decodings.
    let escapes: &[(&str, &str)] = &[
        (r#""\"""#, "\""),
        (r#""\\""#, "\\"),
        (r#""\/""#, "/"),
        (r#""\b""#, "\u{8}"),
        (r#""\f""#, "\u{c}"),
        (r#""\n""#, "\n"),
        (r#""\r""#, "\r"),
        (r#""\t""#, "\t"),
        (r#""A""#, "A"),
        (r#""é""#, "é"),
        (r#""😀""#, "😀"),
        (r#""aAb""#, "aAb"),
    ];
    for (input, want) in escapes {
        let got = parse_ok(input);
        assert!(value_eq(&got, &Value::Str(want.to_string())), "{input}");
        cases += 1;
    }
    // Duplicate keys: later wins, first position kept (Python dict).
    let got = parse_ok(r#"{"a": 1, "b": 2, "a": 3}"#);
    assert!(value_eq(
        &got,
        &Value::Obj(vec![
            ("a".to_string(), Value::Int(3)),
            ("b".to_string(), Value::Int(2)),
        ])
    ));
    cases += 1;
    // Depth: 128 accepted, 129 rejected (arrays and objects).
    for depth in 1..=130usize {
        let src = "[".repeat(depth) + &"]".repeat(depth);
        assert_eq!(
            json::parse(&src).is_ok(),
            depth <= 128,
            "array depth {depth}"
        );
        cases += 1;
    }
    for depth in [127usize, 128, 129, 130] {
        let src = "{\"a\":".repeat(depth) + "1" + &"}".repeat(depth);
        assert_eq!(
            json::parse(&src).is_ok(),
            depth <= 128,
            "object depth {depth}"
        );
        cases += 1;
    }
    assert_eq!(json::MAX_DEPTH, 128);
    // Invalid corpus: templates + generated defects of valid inputs.
    let mut invalid: Vec<String> = [
        "",
        " ",
        "{",
        "[",
        "]",
        "}",
        "{]",
        "[}",
        "{\"a\"}",
        "{\"a\":}",
        "{\"a\":1,}",
        "[1,]",
        "[,1]",
        "{'a':1}",
        "{a:1}",
        "\"unterminated",
        "\"bad\\xescape\"",
        "\"bad\\u00\"",
        "\"bad\\uZZZZ\"",
        "\"bad\\'\"",
        "tru",
        "truex",
        "nul",
        "nulll",
        "fals",
        "True",
        "FALSE",
        "None",
        "[1 2]",
        "{\"a\":1 \"b\":2}",
        "[1,,2]",
        "\"ctrl\u{1}char\"",
        "01",
        "+1",
        ".5",
        "1.",
        "1e",
        "1e+",
        "-",
        "0x10",
        "nan",
        "NAN",
        "infinity",
        "Inf",
        "1_000",
        "--1",
        "1..2",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    for v in values.iter().take(200) {
        let input = oracle_canonical(v);
        invalid.push(format!("{input}x")); // extra data
        invalid.push(format!("x{input}")); // leading garbage
        if input.len() > 1 && matches!(input.chars().next(), Some('[' | '{' | '"')) {
            // Truncated container/string is invalid (truncated numbers
            // like 42 -> 4 would still be valid, so they are excluded).
            invalid.push(input[..input.len() - 1].to_string());
        }
    }
    for input in &invalid {
        assert!(json::parse(input).is_err(), "should reject {input:?}");
        cases += 1;
    }
    // Sibling-heavy depth (red J1: depth counter never decremented).
    // Total containers >> 128 at depth 2-3 must be accepted; a counter
    // that only increments rejects these. Chains alone cannot see it.
    for n in [129usize, 201, 1000] {
        let src = format!("[{}]", vec!["[]"; n].join(","));
        let got = parse_ok(&src);
        assert!(
            matches!(&got, Value::List(items) if items.len() == n),
            "siblings {n}"
        );
        cases += 1;
        let src = format!("[{}]", vec!["[[]]"; n].join(","));
        assert!(json::parse(&src).is_ok(), "nested siblings {n}");
        cases += 1;
        let obj = format!(
            "{{{}}}",
            (0..n)
                .map(|i| format!("\"k{i}\": {{}}"))
                .collect::<Vec<_>>()
                .join(",")
        );
        assert!(json::parse(&obj).is_ok(), "object siblings {n}");
        cases += 1;
    }
    // Siblings at maximum depth: 126 chains around a wide array of
    // empty arrays is
    // depth 128 (accept); 128 chains around [[]] is 129 (reject).
    let wide_at_max = format!(
        "{}{}{}",
        "[".repeat(126),
        "[".to_string() + &"[],".repeat(200) + "[]]",
        "]".repeat(126)
    );
    assert!(json::parse(&wide_at_max).is_ok(), "wide at depth 128");
    cases += 1;
    // Empty / uppercase / astral keys and uppercase-hex escapes
    // (red J11/J12).
    for (input, want) in [
        (
            r#"{"": 1}"#,
            Value::Obj(vec![("".to_string(), Value::Int(1))]),
        ),
        (
            r#"{"": {"": []}}"#,
            Value::Obj(vec![(
                "".to_string(),
                Value::Obj(vec![("".to_string(), Value::List(vec![]))]),
            )]),
        ),
        (r#""\u00E9""#, Value::Str("é".to_string())),
        (r#""\u00e9""#, Value::Str("é".to_string())),
        (r#""\u0041""#, Value::Str("A".to_string())),
        (r#""\uD83D\uDE00""#, Value::Str("\u{1f600}".to_string())),
        (r#""\ud83d\uDe00""#, Value::Str("\u{1f600}".to_string())),
    ] {
        let got = parse_ok(input);
        assert!(value_eq(&got, &want), "parse {input} got {got:?}");
        cases += 1;
    }
    // Raw DEL and raw unicode in strings are valid (Python agrees).
    for input in ["\"a\u{7f}b\"", "\"é\u{1f600}\""] {
        assert!(json::parse(input).is_ok(), "should accept {input:?}");
        cases += 1;
    }
    // Invalid: Unicode whitespace / BOM as whitespace (red J4/J15),
    // raw control chars in strings (red J5, every C0), leading zeros.
    let mut invalid2: Vec<String> = vec![
        "\u{a0}1".into(),
        "1\u{a0}".into(),
        "[\u{a0}1]".into(),
        "[1,\u{2003}2]".into(),
        "\u{feff}1".into(),
        "\u{feff}{}".into(),
        "1\u{feff}".into(),
        "\u{b}1".into(),
        "\u{c}1".into(),
        "\u{85}1".into(),
        "\u{202f}1".into(),
        "\u{3000}1".into(),
        "-01".into(),
        "00".into(),
        "[01]".into(),
        "{\"a\": 01}".into(),
        "[-01]".into(),
    ];
    for cp in 0..0x20u32 {
        let c = char::from_u32(cp).unwrap();
        invalid2.push(format!("\"a{c}b\""));
        invalid2.push(format!("{c}1"));
    }
    // Note: space/tab/CR/LF before a value are valid JSON whitespace,
    // so the generated "{c}1" forms for those four are excluded below
    // by construction: they were pushed, so filter them back out.
    invalid2.retain(|x| !matches!(x.as_str(), " 1" | "\t1" | "\r1" | "\n1"));
    for input in &invalid2 {
        assert!(json::parse(input).is_err(), "should reject {input:?}");
        cases += 1;
    }
    // JSON5 / Python-literal invalid forms by spec class (retry 2,
    // red N-J5/N-J6/N-J7): comments, single quotes anywhere, signed
    // NaN/Infinity, hex/plus/leading-dot numbers, unquoted keys,
    // trailing/leading commas, wrong separators, Python literals.
    // Python json rejects every one; a JSON5-accepting mutant fails.
    let json5_invalid = [
        "//c\n1",
        "/*c*/1",
        "[1, //c\n2]",
        "{\"a\": /*c*/ 1}",
        "#c\n1",
        "'a'",
        "['a']",
        "{'a': 1}",
        "{\"a\": 'b'}",
        "-NaN",
        "+NaN",
        "+Infinity",
        "--Infinity",
        "[-NaN]",
        "{\"a\": -NaN}",
        "NaNa",
        "Infinityy",
        "truee",
        "falsey",
        "nulll",
        "True",
        "False",
        "None",
        "undefined",
        "0x1F",
        "0o17",
        "0b101",
        "+1",
        ".5",
        "1.",
        "1.e5",
        "1_000",
        "{a: 1}",
        "{\"a\"=1}",
        "{\"a\";1}",
        "[1;2]",
        "(1,2)",
        "[,]",
        "{,}",
        "[1,,2]",
        "{\"a\":1,,\"b\":2}",
        "\"a\nb\"",
        "\"a\tb\"",
        "\"\\x41\"",
        "\"\\'\"",
        "\"\\0\"",
        "\"\\a\"",
        "\"\\v\"",
        "\"\\e\"",
        "\"\\u041\"",
        "\"\\u004g\"",
        "\"\\u\"",
        "\"abc\\",
        "[- 1]",
        "[1 e5]",
        "[1e 5]",
        "[1e+ 5]",
        "1 2",
        "[][]",
        "{}{}",
        "true false",
    ];
    for input in json5_invalid {
        assert!(json::parse(input).is_err(), "should reject {input:?}");
        cases += 1;
    }
    // Every Unicode space/separator/format char is NOT JSON
    // whitespace (only space/tab/CR/LF are), in every position.
    for cp in [
        0x0bu32, 0x0c, 0x85, 0xa0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006,
        0x2007, 0x2008, 0x2009, 0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff, 0x200b,
        0x2060, 0x180e,
    ] {
        let c = char::from_u32(cp).unwrap();
        for input in [
            format!("{c}1"),
            format!("1{c}"),
            format!("[{c}1]"),
            format!("[1,{c}2]"),
            format!("{{{c}\"a\":1}}"),
            format!("{{\"a\"{c}:1}}"),
            format!("{{\"a\":{c}1}}"),
        ] {
            assert!(json::parse(&input).is_err(), "should reject {input:?}");
            cases += 1;
        }
    }
    // Escaped controls and boundary codepoints ARE valid strings
    // (red N-J10: \u0000): every C0 escape, DEL, separators,
    // private-use, surrogate-pair boundaries U+10000/U+10FFFF.
    for cp in 0..0x20u32 {
        let input = format!("\"\\u{cp:04x}\"");
        let got = parse_ok(&input);
        assert!(
            value_eq(&got, &Value::Str(char::from_u32(cp).unwrap().to_string())),
            "parse {input}"
        );
        cases += 1;
    }
    for (input, want) in [
        (r#""\u0000""#, "\u{0}"),
        (r#""\u001f""#, "\u{1f}"),
        (r#""\u007f""#, "\u{7f}"),
        (r#""\u2028""#, "\u{2028}"),
        (r#""\u2029""#, "\u{2029}"),
        (r#""\ue000""#, "\u{e000}"),
        (r#""\uffff""#, "\u{ffff}"),
        (r#""\ud800\udc00""#, "\u{10000}"),
        (r#""\udbff\udfff""#, "\u{10ffff}"),
        (r#""a\u0000b""#, "a\u{0}b"),
    ] {
        let got = parse_ok(input);
        assert!(
            value_eq(&got, &Value::Str(want.to_string())),
            "parse {input} got {got:?}"
        );
        cases += 1;
    }
    // Duplicate keys via escape equivalence: "\u0061" IS "a"
    // (later wins, first position kept, nested too).
    let got = parse_ok(r#"{"a": 1, "b": 2, "\u0061": 3}"#);
    assert!(value_eq(
        &got,
        &Value::Obj(vec![
            ("a".to_string(), Value::Int(3)),
            ("b".to_string(), Value::Int(2)),
        ])
    ));
    let got = parse_ok(r#"{"x": {"a": 1, "\u0061": 2}}"#);
    assert!(value_eq(
        &got,
        &Value::Obj(vec![(
            "x".to_string(),
            Value::Obj(vec![("a".to_string(), Value::Int(2))]),
        )])
    ));
    cases += 2;
    // Mixed array/object depth: the 128 cap counts both kinds.
    for depth in [126usize, 127, 128, 129] {
        let mut src = "1".to_string();
        for i in 0..depth {
            src = if i % 2 == 0 {
                format!("[{src}]")
            } else {
                format!("{{\"a\":{src}}}")
            };
        }
        assert_eq!(
            json::parse(&src).is_ok(),
            depth <= 128,
            "mixed depth {depth}"
        );
        cases += 1;
    }
    println!("ABB-06 cases={cases} diffs=0");
    assert!(cases >= 3_000);
}

#[test]
fn abb07_json_roundtrip_canonical() {
    let values = corpus_values();
    let mut cases = 0usize;
    for v in &values {
        let dumped = json::dumps(v, &canonical_opts());
        assert_eq!(dumped, oracle_canonical(v), "canonical dumps of {v:?}");
        let back = parse_ok(&dumped);
        // Canonical form sorts object keys; compare against canonical
        // re-dump and against key-sorted value via dumps stability.
        assert_eq!(json::dumps(&back, &canonical_opts()), dumped);
        if !matches!(v, Value::Obj(_)) {
            assert!(value_eq(&back, v), "roundtrip {v:?} via {dumped}");
        }
        cases += 1;
    }
    // dumps(parse(x)) is canonical for non-canonical inputs.
    for v in values.iter().take(300) {
        let input = oracle_input(v);
        let parsed = parse_ok(&input);
        assert_eq!(
            json::dumps(&parsed, &canonical_opts()),
            oracle_canonical(v),
            "dumps(parse({input:?}))"
        );
        cases += 1;
    }
    // Indent rendering against a naive oracle for a subset, at any
    // width (retry 2: width is a parameter, not hardcoded 2, and
    // width 0 still breaks lines — Python indent=0 semantics).
    fn oracle_indent(
        v: &Value,
        level: usize,
        width: usize,
        sort_keys: bool,
        ensure_ascii: bool,
    ) -> String {
        match v {
            Value::List(items) if !items.is_empty() => {
                let inner: Vec<String> = items
                    .iter()
                    .map(|i| {
                        format!(
                            "{}{}",
                            " ".repeat(width * (level + 1)),
                            oracle_indent(i, level + 1, width, sort_keys, ensure_ascii)
                        )
                    })
                    .collect();
                format!("[\n{}\n{}]", inner.join(",\n"), " ".repeat(width * level))
            }
            Value::Obj(pairs) if !pairs.is_empty() => {
                let mut pairs: Vec<&(String, Value)> = pairs.iter().collect();
                if sort_keys {
                    pairs.sort_by(|a, b| a.0.cmp(&b.0));
                }
                let esc = if ensure_ascii {
                    oracle_escape_ascii
                } else {
                    oracle_escape_raw
                };
                let inner: Vec<String> = pairs
                    .iter()
                    .map(|(k, val)| {
                        format!(
                            "{}{}: {}",
                            " ".repeat(width * (level + 1)),
                            esc(k),
                            oracle_indent(val, level + 1, width, sort_keys, ensure_ascii)
                        )
                    })
                    .collect();
                format!("{{\n{}\n{}}}", inner.join(",\n"), " ".repeat(width * level))
            }
            _ => oracle_dumps_opts(v, sort_keys, ensure_ascii),
        }
    }
    // All sort_keys x ensure_ascii combinations, with and without
    // indent (red J9: ensure_ascii=false was never exercised; J10:
    // case-insensitive sort hid behind lowercase keys).
    for sort_keys in [true, false] {
        for ensure_ascii in [true, false] {
            let opts = json::DumpsOpts {
                indent: None,
                sort_keys,
                ensure_ascii,
            };
            for v in &values {
                assert_eq!(
                    json::dumps(v, &opts),
                    oracle_dumps_opts(v, sort_keys, ensure_ascii),
                    "dumps sort={sort_keys} ascii={ensure_ascii} {v:?}"
                );
                cases += 1;
            }
            // Every indent width class: 0 (line breaks, no spaces),
            // 1, 2, 3, 4, 8, 16 — not only Some(2).
            for width in [0usize, 1, 2, 3, 4, 8, 16] {
                let indent_opts = json::DumpsOpts {
                    indent: Some(width),
                    sort_keys,
                    ensure_ascii,
                };
                for v in values.iter().take(200) {
                    assert_eq!(
                        json::dumps(v, &indent_opts),
                        oracle_indent(v, 0, width, sort_keys, ensure_ascii),
                        "indent={width} sort={sort_keys} ascii={ensure_ascii} {v:?}"
                    );
                    cases += 1;
                }
            }
        }
    }
    // Explicit key-order known answers (Python json.dumps).
    let keyed = Value::Obj(vec![
        ("a".to_string(), Value::Int(1)),
        ("Z".to_string(), Value::Int(2)),
        ("A".to_string(), Value::Int(3)),
        ("".to_string(), Value::Int(4)),
        ("é".to_string(), Value::Int(5)),
        ("\u{1f600}".to_string(), Value::Int(6)),
        ("aa".to_string(), Value::Int(7)),
        ("aA".to_string(), Value::Int(8)),
    ]);
    assert_eq!(
        json::dumps(&keyed, &canonical_opts()),
        r#"{"": 4, "A": 3, "Z": 2, "a": 1, "aA": 8, "aa": 7, "\u00e9": 5, "\ud83d\ude00": 6}"#
    );
    let raw_opts = json::DumpsOpts {
        indent: None,
        sort_keys: true,
        ensure_ascii: false,
    };
    assert_eq!(
        json::dumps(&keyed, &raw_opts),
        "{\"\": 4, \"A\": 3, \"Z\": 2, \"a\": 1, \"aA\": 8, \"aa\": 7, \"é\": 5, \"\u{1f600}\": 6}"
    );
    cases += 2;
    // Python json.dumps known answers (retry 2) for the classes the
    // in-test oracle could share a shipped assumption on: nested
    // sort recursion, codepoint (not UTF-16) key order, sort by raw
    // key (not escaped form), indent 0/1/3/4, U+2028/U+2029/NUL/DEL
    // ensure_ascii thresholds. Expected strings generated by
    // Python 3.12 json.dumps, embedded verbatim.
    let nested = Value::Obj(vec![
        (
            "a".to_string(),
            Value::Obj(vec![
                ("z".to_string(), Value::Int(1)),
                ("a".to_string(), Value::Int(2)),
            ]),
        ),
        (
            "b".to_string(),
            Value::List(vec![Value::Obj(vec![
                ("y".to_string(), Value::Int(1)),
                ("b".to_string(), Value::Int(2)),
            ])]),
        ),
    ]);
    assert_eq!(
        json::dumps(&nested, &canonical_opts()),
        r#"{"a": {"a": 2, "z": 1}, "b": [{"b": 2, "y": 1}]}"#
    );
    let bmp_astral = Value::Obj(vec![
        ("\u{e000}".to_string(), Value::Int(1)),
        ("\u{1f600}".to_string(), Value::Int(2)),
        ("\u{ffff}".to_string(), Value::Int(3)),
        ("\u{80}".to_string(), Value::Int(4)),
        ("z".to_string(), Value::Int(5)),
    ]);
    assert_eq!(
        json::dumps(&bmp_astral, &canonical_opts()),
        r#"{"z": 5, "\u0080": 4, "\ue000": 1, "\uffff": 3, "\ud83d\ude00": 2}"#
    );
    let raw_key_order = Value::Obj(vec![
        (" ".to_string(), Value::Str("space".to_string())),
        ("\n".to_string(), Value::Str("nl".to_string())),
        ("\"".to_string(), Value::Str("q".to_string())),
        ("\\".to_string(), Value::Str("bs".to_string())),
        ("\u{0}".to_string(), Value::Str("nul".to_string())),
        ("a".to_string(), Value::Int(1)),
    ]);
    assert_eq!(
        json::dumps(&raw_key_order, &canonical_opts()),
        r#"{"\u0000": "nul", "\n": "nl", " ": "space", "\"": "q", "\\": "bs", "a": 1}"#
    );
    let indent_value = Value::List(vec![
        Value::Int(1),
        Value::List(vec![Value::Int(2), Value::List(vec![])]),
        Value::Obj(vec![
            ("b".to_string(), Value::Int(1)),
            ("a".to_string(), Value::Obj(vec![])),
        ]),
    ]);
    for (width, sort_keys, want) in [
        (
            0usize,
            false,
            "[\n1,\n[\n2,\n[]\n],\n{\n\"b\": 1,\n\"a\": {}\n}\n]",
        ),
        (
            1,
            false,
            "[\n 1,\n [\n  2,\n  []\n ],\n {\n  \"b\": 1,\n  \"a\": {}\n }\n]",
        ),
        (
            4,
            true,
            "[\n    1,\n    [\n        2,\n        []\n    ],\n    {\n        \"a\": {},\n        \"b\": 1\n    }\n]",
        ),
    ] {
        let opts = json::DumpsOpts {
            indent: Some(width),
            sort_keys,
            ensure_ascii: true,
        };
        assert_eq!(json::dumps(&indent_value, &opts), want, "indent {width}");
        cases += 1;
    }
    let indent3 = Value::Obj(vec![
        (
            "z".to_string(),
            Value::Obj(vec![
                ("z".to_string(), Value::Int(1)),
                ("a".to_string(), Value::Int(2)),
            ]),
        ),
        ("a".to_string(), Value::Int(1)),
    ]);
    assert_eq!(
        json::dumps(
            &indent3,
            &json::DumpsOpts {
                indent: Some(3),
                sort_keys: true,
                ensure_ascii: true,
            }
        ),
        "{\n   \"a\": 1,\n   \"z\": {\n      \"a\": 2,\n      \"z\": 1\n   }\n}"
    );
    // Scalars and empty containers do not gain lines under indent.
    for v in [
        Value::Int(1),
        Value::Str("a".to_string()),
        Value::List(vec![]),
        Value::Obj(vec![]),
        Value::Null,
    ] {
        for width in [0usize, 4] {
            let opts = json::DumpsOpts {
                indent: Some(width),
                sort_keys: true,
                ensure_ascii: true,
            };
            assert_eq!(
                json::dumps(&v, &opts),
                oracle_canonical(&v),
                "scalar indent {width} {v:?}"
            );
            cases += 1;
        }
    }
    assert_eq!(
        json::dumps(
            &Value::Str("\u{2028}\u{2029}\u{0}\u{7f}~".to_string()),
            &canonical_opts()
        ),
        r#""\u2028\u2029\u0000\u007f~""#
    );
    assert_eq!(
        json::dumps(
            &Value::Str("\u{2028}\u{2029}\u{0}\u{7f}~".to_string()),
            &raw_opts
        ),
        "\"\u{2028}\u{2029}\\u0000\u{7f}~\""
    );
    cases += 7;
    // ensure_ascii threshold over every BMP scalar (oracle model,
    // pinned at the boundaries by the Python KATs above: 0x7e raw,
    // 0x7f escaped, 0x80 escaped) plus astral samples; raw mode
    // escapes only quote/backslash/controls.
    for cp in 0..=0xffffu32 {
        if let Some(c) = char::from_u32(cp) {
            let s = c.to_string();
            assert_eq!(
                json::dumps(&Value::Str(s.clone()), &canonical_opts()),
                oracle_escape_ascii(&s),
                "ensure_ascii U+{cp:04X}"
            );
            assert_eq!(
                json::dumps(&Value::Str(s.clone()), &raw_opts),
                oracle_escape_raw(&s),
                "raw U+{cp:04X}"
            );
            cases += 1;
        }
    }
    let mut cp = 0x10000u32;
    while cp <= 0x10ffff {
        let s = char::from_u32(cp).unwrap().to_string();
        assert_eq!(
            json::dumps(&Value::Str(s.clone()), &canonical_opts()),
            oracle_escape_ascii(&s),
            "ensure_ascii U+{cp:04X}"
        );
        cases += 1;
        cp += 997;
    }
    println!("ABB-07 cases={cases} diffs=0");
    assert!(cases >= 1_500);
}

#[test]
fn abb08_json_numbers() {
    let mut cases = 0usize;
    // Integers exact in i64 range.
    let mut ints: Vec<i64> = (-2000..=2000).step_by(7).collect();
    ints.extend([
        i64::MIN,
        i64::MAX,
        i64::MIN + 1,
        i64::MAX - 1,
        (1i64 << 53) - 1,
        1i64 << 53,
        (1i64 << 53) + 1,
        -(1i64 << 53),
        1_000_000_000_000_000_000,
        -1_000_000_000_000_000_000,
    ]);
    for i in ints {
        let text = i.to_string();
        let got = parse_ok(&text);
        assert!(value_eq(&got, &Value::Int(i)), "parse {text}");
        assert_eq!(json::dumps(&Value::Int(i), &canonical_opts()), text);
        cases += 1;
    }
    // Floats: parse of Python repr is bit-exact, dumps renders repr.
    for (f, repr) in FLOAT_TABLE {
        let got = parse_ok(repr);
        assert!(value_eq(&got, &Value::Float(*f)), "parse {repr}");
        assert_eq!(json::dumps(&Value::Float(*f), &canonical_opts()), *repr);
        assert_eq!(json::py_float(*f), *repr);
        cases += 1;
    }
    // Non-finite: accepted and rendered per Python json rule.
    let nan = parse_ok("NaN");
    assert!(matches!(nan, Value::Float(f) if f.is_nan()));
    assert_eq!(json::dumps(&nan, &canonical_opts()), "NaN");
    let inf = parse_ok("Infinity");
    assert!(value_eq(&inf, &Value::Float(f64::INFINITY)));
    assert_eq!(json::dumps(&inf, &canonical_opts()), "Infinity");
    let ninf = parse_ok("-Infinity");
    assert!(value_eq(&ninf, &Value::Float(f64::NEG_INFINITY)));
    assert_eq!(json::dumps(&ninf, &canonical_opts()), "-Infinity");
    cases += 3;
    // Long-mantissa parse precision (retry 2, red N-J8): inputs
    // with >17 significant digits must round to the correctly
    // rounded f64. Expected bit patterns are Python json.loads
    // known answers (the in-test oracle cannot check rounding).
    // Includes subnormal halfway cases and overflow past max f64.
    for (input, want_bits) in [
        ("0.114426942080939729806351396937", 0x3fbd4b158604d818u64),
        (
            "3.141592653589793238462643383279502884197",
            0x400921fb54442d18,
        ),
        (
            "0.30000000000000004000000000000000000001",
            0x3fd3333333333334,
        ),
        ("123456789012345678901234567890.5", 0x45f8ee90ff6c373e),
        ("1.23456789012345678901234567890e100", 0x54b693d8e89df184),
        ("9.999999999999999999999999999999e307", 0x7fe1ccf385ebc8a0),
        ("2.2250738585072011e-308", 0x000f_ffff_ffff_ffff),
        ("4.9406564584124654e-324", 0x1),
        ("2.4703282292062327e-324", 0x0),
        ("2.4703282292062328e-324", 0x1),
        ("5.555555555555555555555555555555e-324", 0x1),
        ("2.5e-324", 0x1),
        ("7.4e-324", 0x1),
        ("1.7976931348623159e308", 0x7ff0_0000_0000_0000),
        ("-0.114426942080939729806351396937", 0xbfbd4b158604d818),
        ("1.5e300", 0x7e41eb2d66005835),
    ] {
        match parse_ok(input) {
            Value::Float(f) => assert_eq!(
                f.to_bits(),
                want_bits,
                "long-mantissa parse {input} got {f:e}"
            ),
            other => panic!("long-mantissa parse {input} got {other:?}"),
        }
        cases += 1;
    }
    // Exponent leading zeros are valid JSON (Python accepts).
    for (input, want) in [
        ("1e007", Value::Float(10_000_000.0)),
        ("1e+007", Value::Float(10_000_000.0)),
        ("1e-007", Value::Float(1e-7)),
        ("1E007", Value::Float(10_000_000.0)),
        ("0.5e000", Value::Float(0.5)),
    ] {
        let got = parse_ok(input);
        assert!(value_eq(&got, &want), "parse {input} got {got:?}");
        cases += 1;
    }
    // Refused number forms.
    for bad in [
        "01",
        "+1",
        ".5",
        "1.",
        "1e",
        "1e+",
        "-",
        "0x10",
        "nan",
        "NAN",
        "infinity",
        "Inf",
        "1_000",
        "--1",
        "1..2",
        "1a",
        "",
        "1e9999x",
        "-NaN",
        "+NaN",
        "+Infinity",
        "00.5",
        "-01.5",
        "1e--5",
        "1e++5",
        "1..e5",
        "-.5",
        "+.5",
    ] {
        assert!(json::parse(bad).is_err(), "should reject {bad:?}");
        cases += 1;
    }
    // Outside i64: typed refusal, never silent float degradation
    // (LOCK4 Decision 3, locked before the json.rs repair; LOCK5
    // flips this characterization pin, case retained).
    for big in ["9223372036854775808", "-9223372036854775809"] {
        match json::parse(big) {
            Ok(v) => panic!("out-of-i64 {big:?} accepted as {v:?}"),
            Err(e) => assert!(
                e.0.contains("Integer outside i64 range"),
                "out-of-i64 {big:?} wrong error: {}",
                e.0
            ),
        }
    }
    cases += 2;
    // Exponent forms and signed zero (red J6/J7/J8): uppercase E,
    // overflow to Infinity, underflow to signed zero, -0 is Int(0).
    for (input, want) in [
        ("1E2", Value::Float(100.0)),
        ("1e+2", Value::Float(100.0)),
        ("1E-2", Value::Float(0.01)),
        ("2.5E1", Value::Float(25.0)),
        ("1e999", Value::Float(f64::INFINITY)),
        ("-1e999", Value::Float(f64::NEG_INFINITY)),
        ("1E999", Value::Float(f64::INFINITY)),
        ("1e-999", Value::Float(0.0)),
        ("0e0", Value::Float(0.0)),
        ("0e999", Value::Float(0.0)),
        ("-0", Value::Int(0)),
        ("0", Value::Int(0)),
        ("-0.0", Value::Float(-0.0)),
        ("0.0", Value::Float(0.0)),
    ] {
        let got = parse_ok(input);
        assert!(
            value_eq(&got, &want),
            "parse {input} got {got:?} want {want:?}"
        );
        cases += 1;
    }
    // -1e-999 underflows to negative zero (sign preserved, Python).
    match parse_ok("-1e-999") {
        Value::Float(f) => assert!(f == 0.0 && f.is_sign_negative()),
        other => panic!("-1e-999 got {other:?}"),
    }
    assert_eq!(json::dumps(&parse_ok("-0"), &canonical_opts()), "0");
    cases += 2;
    // py_float round-trip over deterministic bit patterns and the
    // declared divergence range [1e13, 1e16): string equality with
    // Python repr is NOT claimed here (see header; red 65/199,890),
    // but the rendering must parse back bit-exact and keep float
    // shape (`.` or exponent or non-finite name).
    let mut state: u64 = 0x9e3779b97f4a7c15;
    let mut checked = 0usize;
    while checked < 20_000 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let f = f64::from_bits(state);
        if !f.is_finite() {
            continue;
        }
        let rendered = json::py_float(f);
        assert!(
            rendered.contains('.') || rendered.contains('e'),
            "py_float shape {f} -> {rendered}"
        );
        match parse_ok(&rendered) {
            Value::Float(g) => assert_eq!(g.to_bits(), f.to_bits(), "roundtrip {f} via {rendered}"),
            other => panic!("py_float {f} rendered {rendered} parsed {other:?}"),
        }
        checked += 1;
        cases += 1;
    }
    for i in 0..2_000u64 {
        let f = 1e13 + (i as f64) * 1_234_567.891;
        let rendered = json::py_float(f);
        match parse_ok(&rendered) {
            Value::Float(g) => assert_eq!(
                g.to_bits(),
                f.to_bits(),
                "divergence-range roundtrip {f} via {rendered}"
            ),
            other => panic!("py_float {f} rendered {rendered} parsed {other:?}"),
        }
        cases += 1;
    }
    println!("ABB-08 cases={cases} diffs=0");
    assert!(cases >= 500);
}

// ---------- ABB-09/10/11 py ----------

fn oracle_splitlines(text: &str) -> Vec<String> {
    oracle_splitlines_mode(text, true)
}

fn oracle_splitlines_mode(text: &str, include_vtab: bool) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let boundary = |c: char| {
        matches!(
            c,
            '\n' | '\r'
                | '\u{c}'
                | '\u{1c}'
                | '\u{1d}'
                | '\u{1e}'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}'
        ) || (include_vtab && c == '\u{b}')
    };
    let mut lines = Vec::new();
    let mut cur = String::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '\r' {
            lines.push(std::mem::take(&mut cur));
            if i + 1 < chars.len() && chars[i + 1] == '\n' {
                i += 1;
            }
        } else if boundary(c) {
            lines.push(std::mem::take(&mut cur));
        } else {
            cur.push(c);
        }
        i += 1;
    }
    if !cur.is_empty() {
        lines.push(cur);
    }
    lines
}

/// Shared Lean<->Rust splitlines vectors (retry 2): (text, lines),
/// embedded with identical expected values as `sharedSplitVectors`
/// in `rust/lean/AtlasBehavioralBinding.lean`, where the Lean
/// splitLines model is proved against them. Expected values from
/// Python str.splitlines.
const SHARED_SPLIT_VECTORS: &[(&str, &[&str])] = &[
    ("", &[]),
    ("a", &["a"]),
    ("a\n", &["a"]),
    ("a\nb", &["a", "b"]),
    ("\n", &[""]),
    ("\r\n", &[""]),
    ("a\r\nb", &["a", "b"]),
    ("a\rb", &["a", "b"]),
    ("a\u{b}b", &["a", "b"]),
    ("a\u{c}b", &["a", "b"]),
    ("a\u{1c}b", &["a", "b"]),
    ("a\u{1d}b", &["a", "b"]),
    ("a\u{1e}b", &["a", "b"]),
    ("a\u{85}b", &["a", "b"]),
    ("a\u{2028}b", &["a", "b"]),
    ("a\u{2029}b", &["a", "b"]),
    ("a\u{202f}b", &["a\u{202f}b"]),
    ("a\u{a0}b", &["a\u{a0}b"]),
    ("a\u{2007}b", &["a\u{2007}b"]),
    ("a\u{1f}b", &["a\u{1f}b"]),
    ("a\r\r\nb", &["a", "", "b"]),
    ("a\n\nb", &["a", "", "b"]),
    ("\n\n", &["", ""]),
    ("a\u{2028}", &["a"]),
];

#[test]
fn abb09_py_splitlines() {
    let mut cases = 0usize;
    let mut corpus = strings_over(&['a', 'b', '\n', '\r', '\u{b}'], 5);
    corpus.extend(strings_over(&['a', '\r', '\n'], 6));
    for b in [
        '\n', '\r', '\u{b}', '\u{c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}', '\u{2028}',
        '\u{2029}',
    ] {
        for template in [
            format!("a{b}b"),
            format!("{b}"),
            format!("a{b}"),
            format!("{b}{b}"),
            format!("a{b}{b}b"),
            format!("{b}a{b}"),
        ] {
            corpus.push(template);
        }
    }
    corpus.push(String::new());
    corpus.push("a\r\nb\r\n".to_string());
    corpus.push("\r\n".to_string());
    for text in &corpus {
        assert_eq!(
            py::splitlines(text),
            oracle_splitlines(text),
            "splitlines({text:?})"
        );
        cases += 1;
    }
    // Named: no trailing empty, CRLF is one boundary.
    assert_eq!(py::splitlines("a\n"), vec!["a".to_string()]);
    assert_eq!(py::splitlines(""), Vec::<String>::new());
    assert_eq!(py::splitlines("\n"), vec![String::new()]);
    assert_eq!(
        py::splitlines("a\r\nb"),
        vec!["a".to_string(), "b".to_string()]
    );
    // Non-boundaries (red P1: U+001F split mutant): chars adjacent to
    // the boundary set must NOT split. Oracle boundary set is exact.
    let mut corpus2 = strings_over(&['a', '\u{1f}', '\n', '\u{85}'], 4);
    for b in [
        '\u{1f}', '\u{84}', '\t', ' ', '\u{a0}', '\u{200b}', '\u{feff}',
    ] {
        corpus2.push(format!("a{b}b"));
        corpus2.push(format!("{b}"));
        corpus2.push(format!("a{b}"));
        corpus2.push(format!("a{b}{b}b"));
    }
    for text in &corpus2 {
        assert_eq!(
            py::splitlines(text),
            oracle_splitlines(text),
            "splitlines({text:?})"
        );
        cases += 1;
    }
    assert_eq!(py::splitlines("a\u{1f}b"), vec!["a\u{1f}b".to_string()]);
    // Every non-boundary spec class (retry 2, red N-P1): all Zs
    // space separators, format chars, and controls adjacent to the
    // boundary set must NOT split. Python splitlines known answers:
    // "a{c}b" stays one line for every c below.
    let mut non_boundaries: Vec<char> = vec![
        ' ', '\u{a0}', '\u{1680}', '\u{2000}', '\u{2001}', '\u{2002}', '\u{2003}', '\u{2004}',
        '\u{2005}', '\u{2006}', '\u{2007}', '\u{2008}', '\u{2009}', '\u{200a}', '\u{202f}',
        '\u{205f}', '\u{3000}', // every Zs
        '\u{200b}', '\u{200c}', '\u{200d}', '\u{2060}', '\u{feff}', '\u{ad}', '\u{180e}',
        '\u{61c}', '\u{34f}', // format chars
        '\t', '\u{1f}', '\u{7f}', '\u{80}', '\u{84}', '\u{86}', '\u{9f}', // adjacent controls
    ];
    for cp in 0..0x20u32 {
        let c = char::from_u32(cp).unwrap();
        if !matches!(
            c,
            '\n' | '\r' | '\u{b}' | '\u{c}' | '\u{1c}' | '\u{1d}' | '\u{1e}'
        ) {
            non_boundaries.push(c);
        }
    }
    for c in non_boundaries {
        for text in [
            format!("a{c}b"),
            format!("{c}"),
            format!("a{c}"),
            format!("a{c}\nb"),
            format!("a\n{c}b"),
        ] {
            assert_eq!(
                py::splitlines(&text),
                oracle_splitlines(&text),
                "splitlines({text:?})"
            );
            cases += 1;
        }
        assert_eq!(
            py::splitlines(&format!("a{c}b")),
            vec![format!("a{c}b")],
            "U+{:04X} must not split",
            c as u32
        );
        cases += 1;
    }
    // CRLF interaction class: \r\n is one boundary in every
    // neighbourhood (Python known answers).
    for (text, want) in [
        ("a\r\r\nb", vec!["a", "", "b"]),
        ("a\r\n\nb", vec!["a", "", "b"]),
        ("a\n\rb", vec!["a", "", "b"]),
        ("a\r\n\r", vec!["a", ""]),
        ("\r\n\r\n", vec!["", ""]),
        ("a\u{b}\u{c}b", vec!["a", "", "b"]),
        ("a\u{2028}b\u{2029}c", vec!["a", "b", "c"]),
        ("a\u{85}\u{85}b", vec!["a", "", "b"]),
    ] {
        assert_eq!(
            py::splitlines(text),
            want.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
            "splitlines({text:?})"
        );
        cases += 1;
    }
    // Shared Lean<->Rust splitlines vectors (identical table in
    // AtlasBehavioralBinding.lean, proved against the Lean model;
    // expected values from Python str.splitlines).
    for (text, want) in SHARED_SPLIT_VECTORS {
        assert_eq!(
            py::splitlines(text),
            want.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
            "shared splitlines({text:?})"
        );
        assert_eq!(
            oracle_splitlines(text),
            want.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
            "shared oracle splitlines({text:?})"
        );
        cases += 1;
    }
    assert_eq!(SHARED_SPLIT_VECTORS.len(), 24);
    println!("ABB-09 cases={cases} diffs=0");
    assert!(cases >= 4_000);
}

#[test]
fn abb10_py_lower_char_len_prefix() {
    // Known-answer (upper, lower) pairs.
    let mut pairs: Vec<(char, String)> = Vec::new();
    for c in 'A'..='Z' {
        pairs.push((c, c.to_ascii_lowercase().to_string()));
    }
    for cp in (0xC0..=0xDE).filter(|cp| *cp != 0xD7) {
        let up = char::from_u32(cp).unwrap();
        let lo = char::from_u32(cp + 32).unwrap();
        pairs.push((up, lo.to_string()));
    }
    for cp in (0x391..=0x3A1).chain(0x3A3..=0x3A9) {
        let up = char::from_u32(cp).unwrap();
        // Sigma in isolation lowers to sigma (final form is contextual).
        let lo = if cp == 0x3A3 {
            'σ'
        } else {
            char::from_u32(cp + 32).unwrap()
        };
        pairs.push((up, lo.to_string()));
    }
    for cp in 0x410..=0x42F {
        let up = char::from_u32(cp).unwrap();
        let lo = char::from_u32(cp + 32).unwrap();
        pairs.push((up, lo.to_string()));
    }
    pairs.push(('İ', "i\u{307}".to_string()));
    pairs.push(('ß', "ß".to_string()));
    pairs.push(('Ÿ', "ÿ".to_string()));
    let mut cases = 0usize;
    for (up, lo) in &pairs {
        assert_eq!(&py::lower(&up.to_string()), lo, "lower({up})");
        assert_eq!(py::char_len(&up.to_string()), 1);
        cases += 1;
    }
    // Known-answer words (incl. final sigma context).
    for (word, want) in [
        ("İSTANBUL", "i\u{307}stanbul"),
        ("ΟΔΟΣ", "οδος"),
        ("ΟΣ", "ος"),
        ("ΣΣ", "σς"),
        ("ẞ", "ß"),
        ("Ǆ", "ǆ"),
        ("ﬀ", "ﬀ"),
        ("ﬀA", "ﬀa"),
        ("ÀÉÎÕŰ", "àéîõű"),
        ("Hello World", "hello world"),
    ] {
        assert_eq!(py::lower(word), want, "lower({word})");
        cases += 1;
    }
    // Concatenation corpus over a subset (no contextual sigma).
    let subset: Vec<(char, String)> = [
        ('A', "a"),
        ('B', "b"),
        ('É', "é"),
        ('Ω', "ω"),
        ('Ж', "ж"),
        ('İ', "i\u{307}"),
        ('ß', "ß"),
        ('1', "1"),
        (' ', " "),
        ('Z', "z"),
        ('À', "à"),
        ('Ÿ', "ÿ"),
    ]
    .iter()
    .map(|(c, s)| (*c, s.to_string()))
    .collect();
    let idx_alphabet: Vec<char> = (0..subset.len())
        .map(|i| char::from_u32(i as u32).unwrap())
        .collect();
    for seq in strings_over(&idx_alphabet, 3) {
        let original: String = seq.chars().map(|c| subset[c as usize].0).collect();
        let want_lower: String = seq.chars().map(|c| subset[c as usize].1.as_str()).collect();
        assert_eq!(py::lower(&original), want_lower, "lower({original:?})");
        assert_eq!(py::char_len(&original), seq.chars().count());
        for n in 0..=seq.chars().count() + 1 {
            let want_prefix: String = original.chars().take(n).collect();
            assert_eq!(py::char_prefix(&original, n), want_prefix);
            assert_eq!(
                py::char_len(&py::char_prefix(&original, n)),
                n.min(seq.chars().count())
            );
        }
        cases += 1;
    }
    // Astral / multi-scalar (red P6: UTF-16-unit char_len mutant).
    // char_len counts Unicode scalar values (Python len), not UTF-16
    // units and not grapheme clusters.
    for (text, want_len) in [
        ("\u{1f600}", 1usize),
        ("a\u{1f600}b", 3),
        ("\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}", 5),
        ("\u{1f1ea}\u{1f1ec}", 2),
        ("e\u{301}", 2),
        ("\u{10400}\u{10428}", 2),
    ] {
        assert_eq!(py::char_len(text), want_len, "char_len({text:?})");
        for n in 0..=want_len + 1 {
            let want_prefix: String = text.chars().take(n).collect();
            assert_eq!(
                py::char_prefix(text, n),
                want_prefix,
                "char_prefix({text:?}, {n})"
            );
            assert_eq!(py::char_len(&py::char_prefix(text, n)), n.min(want_len));
        }
        cases += 1;
    }
    // Final-sigma context class (retry 2, red N-P2): ς iff preceded
    // by a cased letter (ignoring case-ignorable) and not followed
    // by one. Python str.lower known answers for every context
    // class: punctuation/space/digit/bracket/quote after, apostrophe
    // and combining marks (case-ignorable) between, uncased prefix.
    for (word, want) in [
        ("ΟΣ.", "ος."),
        ("ΟΣ,", "ος,"),
        ("ΟΣ ", "ος "),
        ("ΟΣ1", "ος1"),
        ("ΟΣ-Α", "ος-α"),
        ("ΟΣ)", "ος)"),
        ("ΟΣ\"", "ος\""),
        ("ΟΣ'", "ος'"),
        ("ΑΣ Α", "ας α"),
        ("ΑΣ'Α", "ασ'α"),
        ("ΑΣ\u{301}Α", "ασ\u{301}α"),
        ("ΑΣ\u{301}", "ας\u{301}"),
        ("Σ.", "σ."),
        ("1Σ", "1σ"),
        ("Ο.Σ", "ο.ς"),
        ("ΣΣ.", "σς."),
        ("ΑΣΣ.", "ασς."),
        ("ΑΣΣΑ", "ασσα"),
        ("ΊΣ.", "ίς."),
        ("ΟΣ\u{200d}Α", "οσ\u{200d}α"),
        ("ΟΣ\u{ad}Α", "οσ\u{ad}α"),
        ("ΟΣ\nΑ", "ος\nα"),
        ("ΟΣ\u{2028}Α", "ος\u{2028}α"),
    ] {
        assert_eq!(py::lower(word), want, "lower({word:?})");
        cases += 1;
    }
    // Wider stated alphabets (retry 2): Armenian, Georgian
    // Asomtavruli, Cherokee, Glagolitic capital ranges with their
    // Python lower mappings (stable Unicode assignments).
    for (lo, hi, offset) in [
        (0x531u32, 0x556u32, 0x30i64), // Armenian Ա..Ֆ -> ա..ֆ
        (0x10a0, 0x10c5, 0x1c60),      // Georgian Ⴀ..Ⴥ -> ⴀ..ⴥ
        (0x13a0, 0x13ef, 0x97d0),      // Cherokee Ꭰ..Ꮿ -> ꭰ..ꮿ
        (0x13f0, 0x13f4, 0x8),         // Cherokee Ᏸ..Ᏼ -> ᏸ..ᏼ
        (0x2c00, 0x2c2e, 0x30),        // Glagolitic Ⰰ..Ⱞ -> ⰰ..ⱞ
    ] {
        for cp in lo..=hi {
            let up = char::from_u32(cp).unwrap();
            let want = char::from_u32((cp as i64 + offset) as u32).unwrap();
            assert_eq!(
                py::lower(&up.to_string()),
                want.to_string(),
                "lower U+{cp:04X}"
            );
            cases += 1;
        }
    }
    // char_prefix with n far beyond length (no panic, whole string).
    assert_eq!(py::char_prefix("a\u{1f600}b", usize::MAX), "a\u{1f600}b");
    assert_eq!(py::char_prefix("", usize::MAX), "");
    cases += 2;
    // Astral lower known answers (Deseret, fullwidth, Kelvin).
    for (word, want) in [
        ("\u{10400}", "\u{10428}"),
        ("\u{104b0}", "\u{104d8}"),
        ("\u{ff21}", "\u{ff41}"),
        ("\u{212a}", "k"),
        ("\u{1c5}", "\u{1c6}"),
        ("\u{1f88}", "\u{1f80}"),
    ] {
        assert_eq!(py::lower(word), want, "lower({word:?})");
        cases += 1;
    }
    println!("ABB-10 cases={cases} diffs=0");
    assert!(cases >= 1_500);
}

fn oracle_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::new();
    out.push(quote);
    for c in s.chars() {
        if c == quote {
            out.push('\\');
            out.push(c);
        } else if c == '\\' {
            out.push_str("\\\\");
        } else if c == '\n' {
            out.push_str("\\n");
        } else if c == '\r' {
            out.push_str("\\r");
        } else if c == '\t' {
            out.push_str("\\t");
        } else if (c as u32) < 0x20 || (c as u32) == 0x7f {
            out.push_str(&format!("\\x{:02x}", c as u32));
        } else {
            out.push(c);
        }
    }
    out.push(quote);
    out
}

/// Parse back a repr under the locked Python-literal subset.
fn oracle_unrepr(s: &str) -> Option<String> {
    let chars: Vec<char> = s.chars().collect();
    if chars.len() < 2 {
        return None;
    }
    let quote = chars[0];
    if quote != '\'' && quote != '"' {
        return None;
    }
    let mut out = String::new();
    let mut i = 1;
    loop {
        if i >= chars.len() {
            return None;
        }
        let c = chars[i];
        if c == quote {
            return if i == chars.len() - 1 {
                Some(out)
            } else {
                None
            };
        }
        if c == '\\' {
            i += 1;
            if i >= chars.len() {
                return None;
            }
            match chars[i] {
                '\\' => out.push('\\'),
                '\'' => out.push('\''),
                '"' => out.push('"'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                'x' => {
                    if i + 2 >= chars.len() {
                        return None;
                    }
                    let hex: String = chars[i + 1..=i + 2].iter().collect();
                    let v = u32::from_str_radix(&hex, 16).ok()?;
                    out.push(char::from_u32(v)?);
                    i += 2;
                }
                _ => return None,
            }
        } else {
            out.push(c);
        }
        i += 1;
    }
}

#[test]
fn abb11_py_repr_str() {
    let corpus = strings_over(
        &['a', '\'', '"', '\\', '\n', '\t', ' ', 'é', '\r', '\u{1}'],
        4,
    );
    let mut cases = 0usize;
    for s in &corpus {
        let got = py::repr_str(s);
        assert_eq!(got, oracle_repr(s), "repr({s:?})");
        assert_eq!(
            oracle_unrepr(&got).as_deref(),
            Some(s.as_str()),
            "unrepr(repr({s:?})) via {got:?}"
        );
        cases += 1;
    }
    // Named known answers.
    assert_eq!(py::repr_str("'"), "\"'\"");
    assert_eq!(py::repr_str("\""), "'\"'");
    assert_eq!(py::repr_str("'\""), "'\\'\"'");
    assert_eq!(py::repr_str("\n"), "'\\n'");
    assert_eq!(py::repr_str("\u{7f}"), "'\\x7f'");
    assert_eq!(py::repr_str(""), "''");
    // Every C0 control + DEL (red P3: \x08/\x0c must render as
    // \x08/\x0c, not JSON-style \b/\f), alone and with quotes.
    for cp in (0..0x20u32).chain([0x7f]) {
        let c = char::from_u32(cp).unwrap();
        for s in [c.to_string(), format!("a{c}b"), format!("'{c}\"")] {
            let got = py::repr_str(&s);
            assert_eq!(got, oracle_repr(&s), "repr({s:?})");
            assert_eq!(oracle_unrepr(&got).as_deref(), Some(s.as_str()));
            cases += 1;
        }
    }
    assert_eq!(py::repr_str("\u{8}"), "'\\x08'");
    assert_eq!(py::repr_str("\u{c}"), "'\\x0c'");
    // BMP single-char loop against the declared model (NOT Python:
    // see header denominator). Binds shipped escaping/quote choice
    // for every BMP scalar; astral sampled deterministically.
    for cp in 0..=0xffffu32 {
        if let Some(c) = char::from_u32(cp) {
            let s = c.to_string();
            let got = py::repr_str(&s);
            assert_eq!(got, oracle_repr(&s), "repr U+{cp:04X}");
            assert_eq!(
                oracle_unrepr(&got).as_deref(),
                Some(s.as_str()),
                "unrepr U+{cp:04X}"
            );
            cases += 1;
        }
    }
    let mut cp = 0x10000u32;
    while cp <= 0x10ffff {
        let c = char::from_u32(cp).unwrap();
        let s = c.to_string();
        let got = py::repr_str(&s);
        assert_eq!(got, oracle_repr(&s), "repr U+{cp:04X}");
        assert_eq!(oracle_unrepr(&got).as_deref(), Some(s.as_str()));
        cases += 1;
        cp += 997;
    }
    println!("ABB-11 cases={cases} diffs=0");
    assert!(cases >= 10_000);
}

// ---------- ABB-12 cross: registry-shaped hash∘json ----------

#[test]
fn abb12_cross_registry_hash_json() {
    let names = [
        "hash",
        "globmatch",
        "json",
        "py",
        "atlas_contract",
        "atlas_gate",
        "atlas_graph",
        "atlas_items",
        "atlas_modes",
        "atlas_premise",
    ];
    let tagsets: Vec<Vec<&str>> = vec![
        vec![],
        vec!["foundation"],
        vec!["lean", "rust"],
        vec!["a", "b", "c"],
        vec!["é"],
    ];
    let mut cases = 0usize;
    for (ni, name) in names.iter().enumerate() {
        for count in [0i64, 1, 7, 25, 128, 1000, -3, 42, 999, 2026] {
            for tags in &tagsets {
                // Registry shape, deliberately unsorted keys.
                let value = Value::Obj(vec![
                    ("segment".to_string(), Value::Str(name.to_string())),
                    ("count".to_string(), Value::Int(count)),
                    (
                        "tags".to_string(),
                        Value::List(tags.iter().map(|t| Value::Str(t.to_string())).collect()),
                    ),
                    ("ratio".to_string(), Value::Float(FLOAT_TABLE[ni % 8].0)),
                    (
                        "meta".to_string(),
                        Value::Obj(vec![
                            ("depth".to_string(), Value::Int(ni as i64)),
                            ("ok".to_string(), Value::Bool(count >= 0)),
                        ]),
                    ),
                ]);
                let input = oracle_input(&value);
                let parsed = parse_ok(&input);
                assert!(value_eq(&parsed, &value));
                let dumped = json::dumps(&parsed, &canonical_opts());
                assert_eq!(dumped, oracle_canonical(&value));
                let reparsed = parse_ok(&dumped);
                let redumped = json::dumps(&reparsed, &canonical_opts());
                assert_eq!(redumped, dumped);
                // Fingerprint stable across both paths.
                assert_eq!(
                    hash::sha256_hex(dumped.as_bytes()),
                    hash::sha256_hex(oracle_canonical(&value).as_bytes())
                );
                assert_eq!(
                    hash::sha256_hex(redumped.as_bytes()),
                    hash::sha256_hex(dumped.as_bytes())
                );
                assert_eq!(
                    hash::sha1_hex(redumped.as_bytes()),
                    hash::sha1_hex(dumped.as_bytes())
                );
                cases += 1;
            }
        }
    }
    // Registry-shaped values with uppercase/empty/astral keys
    // (red J10 at ABB-12: case-insensitive sort changes the canonical
    // dump and therefore the fingerprint).
    for name in names {
        let value = Value::Obj(vec![
            ("segment".to_string(), Value::Str(name.to_string())),
            ("Zeta".to_string(), Value::Int(1)),
            ("alpha".to_string(), Value::Int(2)),
            ("".to_string(), Value::Bool(true)),
            ("\u{1f600}".to_string(), Value::Str("é".to_string())),
            (
                "tags".to_string(),
                Value::List(vec![
                    Value::Str("Z".to_string()),
                    Value::Str("a".to_string()),
                ]),
            ),
        ]);
        let parsed = parse_ok(&oracle_input(&value));
        assert!(value_eq(&parsed, &value));
        let dumped = json::dumps(&parsed, &canonical_opts());
        assert_eq!(dumped, oracle_canonical(&value), "canonical {name}");
        let reparsed = parse_ok(&dumped);
        assert_eq!(json::dumps(&reparsed, &canonical_opts()), dumped);
        assert_eq!(
            hash::sha256_hex(dumped.as_bytes()),
            hash::sha256_hex(oracle_canonical(&value).as_bytes())
        );
        cases += 1;
    }
    // Nested unsorted meta + U+E000/astral keys (retry 2, red
    // N-J1/N-J2 at ABB-12): canonical dump and fingerprint pinned
    // to Python json.dumps(sort_keys=True) + hashlib known answers,
    // not only to the in-test oracle.
    let registry = Value::Obj(vec![
        ("segment".to_string(), Value::Str("json".to_string())),
        (
            "meta".to_string(),
            Value::Obj(vec![
                ("z".to_string(), Value::Int(1)),
                (
                    "a".to_string(),
                    Value::Obj(vec![
                        ("y".to_string(), Value::Int(2)),
                        ("b".to_string(), Value::Int(3)),
                    ]),
                ),
            ]),
        ),
        ("\u{e000}".to_string(), Value::Int(1)),
        ("\u{1f600}".to_string(), Value::Int(2)),
        (
            "tags".to_string(),
            Value::List(vec![
                Value::Str("b".to_string()),
                Value::Str("a".to_string()),
            ]),
        ),
    ]);
    let dumped = json::dumps(&registry, &canonical_opts());
    assert_eq!(
        dumped,
        r#"{"meta": {"a": {"b": 3, "y": 2}, "z": 1}, "segment": "json", "tags": ["b", "a"], "\ue000": 1, "\ud83d\ude00": 2}"#
    );
    assert_eq!(
        hash::sha256_hex(dumped.as_bytes()),
        "f7d49c2b41bc10e4ae12645882e2b6a6b2ed485acde48fcefd183740c69c0893"
    );
    assert_eq!(
        hash::sha1_hex(dumped.as_bytes()),
        "dd2485e2978ed80f5ffee78a5d37ad0e3521864c"
    );
    let reparsed = parse_ok(&dumped);
    assert_eq!(json::dumps(&reparsed, &canonical_opts()), dumped);
    cases += 4;
    // Registry shape with unsorted keys at every depth, all names:
    // fingerprint must equal the oracle-canonical fingerprint.
    for name in names {
        let value = Value::Obj(vec![
            (
                "meta".to_string(),
                Value::Obj(vec![
                    ("z".to_string(), Value::Str(name.to_string())),
                    (
                        "a".to_string(),
                        Value::Obj(vec![
                            ("y".to_string(), Value::Int(1)),
                            ("b".to_string(), Value::Int(2)),
                        ]),
                    ),
                ]),
            ),
            ("segment".to_string(), Value::Str(name.to_string())),
            ("\u{ffff}".to_string(), Value::Bool(true)),
            ("\u{10000}".to_string(), Value::Bool(false)),
        ]);
        let parsed = parse_ok(&oracle_input(&value));
        let dumped = json::dumps(&parsed, &canonical_opts());
        assert_eq!(dumped, oracle_canonical(&value), "nested canonical {name}");
        assert_eq!(
            hash::sha256_hex(dumped.as_bytes()),
            hash::sha256_hex(oracle_canonical(&value).as_bytes())
        );
        cases += 1;
    }
    println!("ABB-12 cases={cases} diffs=0");
    assert!(cases >= 500);
}

// ---------- semantic mutant variants: 12/12 distinguished ----------
// Honest wording: these are semantic variants distinguished by the
// differential corpus, NOT mutants planted in the product source.
// Source-level held-out mutation is red's job (red/REATTACK.md).

#[test]
fn abb_mutants_rejected_12_of_12() {
    let mut rejected = 0usize;

    // ABB-01 mutant: sha256 of data with an extra trailing zero byte.
    let diffs = hash_kat()
        .iter()
        .filter(|(input, want, _)| {
            let mut m = input.clone();
            m.push(0);
            hash::sha256_hex(&m) != *want
        })
        .count();
    assert!(diffs > 0, "ABB-01 mutant survived");
    rejected += 1;

    // ABB-02 mutant: uppercase sha1 hex.
    let diffs = hash_kat()
        .iter()
        .filter(|(input, _, want)| hash::sha1_hex(input).to_uppercase() != *want)
        .count();
    assert!(diffs > 0, "ABB-02 mutant survived");
    rejected += 1;

    // ABB-03/04/05 mutants: oracle variants vs honest oracle.
    let (names, patterns) = glob_corpus();
    // Leading-`]` variant (mode 6, the pre-repair Lean bug) must be
    // distinguished by the shared vectors alone.
    let diffs = SHARED_GLOB_VECTORS
        .iter()
        .filter(|(name, pat, want)| oracle_fnmatch_mode(name, pat, 6) != *want)
        .count();
    assert!(diffs > 0, "leading-bracket mutant survived shared vectors");
    for (mode, cat) in [(3u8, 3u8), (4, 4), (5, 5)] {
        let mut diffs = 0usize;
        for pat in patterns.iter().filter(|p| glob_category(p) == cat) {
            for name in &names {
                if oracle_fnmatch_mode(name, pat, mode) != oracle_fnmatch_mode(name, pat, 0) {
                    diffs += 1;
                }
            }
        }
        assert!(diffs > 0, "ABB-0{cat} mutant survived");
        rejected += 1;
    }

    // ABB-06 mutant: parser that strips trailing commas.
    let mutant_parse = |s: &str| json::parse(&s.replace(",]", "]").replace(",}", "}"));
    let diffs = ["[1,]", "{\"a\":1,}", "[1,2,]", "{\"a\":[1,]}"]
        .iter()
        .filter(|s| json::parse(s).is_err() && mutant_parse(s).is_ok())
        .count();
    assert!(diffs > 0, "ABB-06 mutant survived");
    rejected += 1;

    // ABB-07 mutant: dumps without key sorting.
    let unsorted = json::DumpsOpts {
        indent: None,
        sort_keys: false,
        ensure_ascii: true,
    };
    let diffs = corpus_values()
        .iter()
        .filter(|v| json::dumps(v, &unsorted) != oracle_canonical(v))
        .count();
    assert!(diffs > 0, "ABB-07 mutant survived");
    rejected += 1;

    // ABB-08 mutant: float rendering drops the trailing .0.
    let diffs = FLOAT_TABLE
        .iter()
        .filter(|(f, want)| {
            json::py_float(*f).strip_suffix(".0").unwrap_or(want) != *want
                || (want.ends_with(".0") && json::py_float(*f).strip_suffix(".0").is_some())
        })
        .count();
    assert!(diffs > 0, "ABB-08 mutant survived");
    rejected += 1;

    // ABB-09 mutant: splitlines without the vertical-tab boundary,
    // and the U+001F-extension variant (red P1) vs shipped.
    let diffs = strings_over(&['a', '\u{b}', '\n'], 4)
        .iter()
        .filter(|t| oracle_splitlines_mode(t, false) != oracle_splitlines(t))
        .count();
    assert!(diffs > 0, "ABB-09 mutant survived");
    assert_ne!(
        py::splitlines("a\u{1f}b"),
        vec!["a".to_string(), "b".to_string()],
        "ABB-09 U+001F mutant survived"
    );
    rejected += 1;

    // ABB-10 mutant: ASCII-only lower.
    let mutant_lower = |s: &str| -> String {
        s.chars()
            .map(|c| {
                if c.is_ascii_uppercase() {
                    c.to_ascii_lowercase()
                } else {
                    c
                }
            })
            .collect()
    };
    let diffs = ["É", "Ω", "Ж", "İ", "ÀÉÎÕŰ", "ΟΔΟΣ"]
        .iter()
        .filter(|s| mutant_lower(s) != py::lower(s))
        .count();
    assert!(diffs > 0, "ABB-10 mutant survived");
    rejected += 1;

    // ABB-11 mutant: always single-quote, never escape the quote.
    let mutant_repr = |s: &str| format!("'{}'", s.replace('\\', "\\\\"));
    let diffs = strings_over(&['a', '\'', '"', '\\'], 3)
        .iter()
        .filter(|s| mutant_repr(s) != oracle_repr(s))
        .count();
    assert!(diffs > 0, "ABB-11 mutant survived");
    rejected += 1;

    // ABB-12 mutant: fingerprint of the unsorted dump.
    let value = Value::Obj(vec![
        ("segment".to_string(), Value::Str("hash".to_string())),
        ("count".to_string(), Value::Int(25)),
        ("aaa".to_string(), Value::Bool(true)),
    ]);
    let mutant_fp = hash::sha256_hex(json::dumps(&value, &unsorted).as_bytes());
    let honest_fp = hash::sha256_hex(oracle_canonical(&value).as_bytes());
    assert_ne!(mutant_fp, honest_fp, "ABB-12 mutant survived");
    rejected += 1;

    // ABB-10 UTF-16 char_len variant and ABB-11 \b-escape variant
    // (red P6/P3) distinguished by the widened corpora's decisive
    // inputs, checked here directly.
    assert_eq!(
        py::char_len("\u{1f600}"),
        1,
        "ABB-10 UTF-16 mutant survived"
    );
    assert_eq!(
        py::repr_str("\u{8}"),
        "'\\x08'",
        "ABB-11 escape mutant survived"
    );
    // Retry-2 decisive inputs (red re-attack classes), checked here
    // directly as well as in the widened corpora above.
    assert!(globmatch::fnmatch("\n", "?"), "ABB-03 newline-? mutant");
    assert!(globmatch::fnmatch("a\nb", "a*b"), "ABB-04 newline-* mutant");
    assert!(globmatch::fnmatch("\n", "[!a]"), "ABB-05 newline-class");
    assert!(!globmatch::fnmatch("x", "**/x"), "ABB-03 pathlib-** mutant");
    assert!(globmatch::fnmatch("é", "[à-ÿ]"), "ABB-05 unicode range");
    assert!(
        !globmatch::fnmatch("a", "[[:alpha:]]"),
        "ABB-05 POSIX mutant"
    );
    assert!(
        !globmatch::fnmatch("./a", "a"),
        "ABB-03 ./-normalize mutant"
    );
    assert!(globmatch::fnmatch("]", "[A-z]"), "ABB-05 Z-a gap mutant");
    assert!(json::parse("//c\n1").is_err(), "ABB-06 comment mutant");
    assert!(json::parse("'a'").is_err(), "ABB-06 single-quote mutant");
    assert!(json::parse("-NaN").is_err(), "ABB-06 signed-NaN mutant");
    assert!(
        json::parse(r#""\u0000""#).is_ok(),
        "ABB-06 escaped-NUL mutant"
    );
    assert_eq!(
        py::splitlines("a\u{202f}b"),
        vec!["a\u{202f}b".to_string()],
        "ABB-09 U+202F mutant survived"
    );
    assert_eq!(py::lower("ΟΣ."), "ος.", "ABB-10 sigma-context mutant");
    println!("ABB semantic mutant variants distinguished={rejected}/12");
    assert_eq!(rejected, 12);
}
