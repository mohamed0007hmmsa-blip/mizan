//! `mizan-tools-shared`: one shared crate unifying the duplicated
//! std-only helper libraries of the Mizan tool crates (gates-b,
//! mizan-atlas-tools, mizan-gates-a, mizan-publish-tools,
//! mizan-seal-incident, mizan-small-tools). See REPORT.md in the
//! team3-dedup delivery for the divergence catalogue and migration
//! map; small-tools joined in next32 with Flavor::SmallTools.
//!
//! Canonical modules: [`hash`], [`json`], [`argparse`], [`pytext`],
//! [`regex`], [`glob`], [`toml`]. Where copies genuinely differed,
//! both semantics survive behind explicit flavor/API names — never
//! silently unified. [`compat`] mirrors each original crate's
//! module layout so migration is a prefix change plus the listed
//! pattern-match renames.

#[allow(clippy::if_same_then_else)]
pub mod argparse;
pub mod glob;
pub mod hash;
pub mod json;
#[allow(clippy::if_same_then_else)]
pub mod pytext;
pub mod regex;
pub mod toml;

/// Drop-in facades mirroring each original crate's layout:
/// `gates_b::json::parse` -> `compat::gates_b::json::parse`, etc.
pub mod compat {
    pub mod gates_b {
        pub mod argparse {
            pub use crate::argparse::gates_b::*;
        }
        pub mod json {
            pub use crate::json::{dedup, ParseError, Value};
            pub fn parse(text: &str) -> Result<Value, ParseError> {
                crate::json::parse_flavor(text, crate::json::Flavor::GatesB)
            }
            pub fn dumps(
                value: &Value,
                indent: Option<usize>,
                sort_keys: bool,
                ensure_ascii: bool,
            ) -> String {
                crate::json::dumps_opts(
                    value,
                    &crate::json::DumpsOpts {
                        indent,
                        sort_keys,
                        ensure_ascii,
                        flavor: crate::json::Flavor::GatesB,
                        compact: false,
                    },
                )
            }
            pub fn py_float_repr(f: f64) -> String {
                crate::json::float_repr_flavor(f, crate::json::Flavor::GatesB)
            }
        }
        pub mod pytext {
            pub use crate::pytext::{
                decode_replace, flat_ws, is_py_digit, is_py_space, is_py_word, os_error_str,
                posix_has_dotdot, posix_is_absolute, py_join, py_name, py_parent, py_path_str,
                py_repr_str, py_suffix, rstrip, split_ws, splitlines, strip, take_chars,
            };
        }
        pub mod regex {
            pub use crate::regex::{Flags, Match, Regex};
        }
        pub mod sha256 {
            pub use crate::hash::sha256_hex;
        }
    }

    pub mod atlas {
        pub mod argparse {
            pub use crate::argparse::atlas::*;
        }
        pub mod globmatch {
            pub use crate::glob::{fnmatch, glob_files};
        }
        pub mod hash {
            pub use crate::hash::{git_blob_sha, sha1_hex, sha256_hex};
        }
        pub mod json {
            pub use crate::json::{cmp_str, ParseError, Value};
            pub struct DumpsOpts {
                pub indent: Option<usize>,
                pub sort_keys: bool,
                pub ensure_ascii: bool,
            }
            pub fn parse(src: &str) -> Result<Value, ParseError> {
                crate::json::parse_flavor(src, crate::json::Flavor::Atlas)
            }
            pub fn dumps(v: &Value, opts: &DumpsOpts) -> String {
                crate::json::dumps_opts(
                    v,
                    &crate::json::DumpsOpts {
                        indent: opts.indent,
                        sort_keys: opts.sort_keys,
                        ensure_ascii: opts.ensure_ascii,
                        flavor: crate::json::Flavor::Atlas,
                        compact: false,
                    },
                )
            }
            pub fn py_float(f: f64) -> String {
                crate::json::float_repr_flavor(f, crate::json::Flavor::Atlas)
            }
            pub fn obj(pairs: Vec<(&str, Value)>) -> Value {
                Value::obj(pairs)
            }
            pub fn s(v: &str) -> Value {
                Value::s(v)
            }
        }
        pub mod py {
            pub use crate::pytext::{
                abspath, char_len, civil_from_unix, expanduser, isoformat_valid, lower, normalize,
                now_isoformat_utc, now_stamp_utc, now_unix, relpath, splitlines,
            };
            pub fn repr_str(s: &str) -> String {
                crate::pytext::py_repr_str_lenient(s)
            }
            pub fn repr_str_list(items: &[String]) -> String {
                crate::pytext::py_repr_str_list_flavor(items, crate::pytext::ReprFlavor::Lenient)
            }
            pub fn os_error(e: &std::io::Error, path: Option<&str>) -> String {
                crate::pytext::os_error_atlas(e, path)
            }
            pub fn char_prefix(s: &str, n: usize) -> String {
                crate::pytext::take_chars(s, n)
            }
        }
        pub mod toml {
            pub use crate::toml::{parse, TomlValue};
        }
    }

    pub mod publish {
        pub mod hash {
            pub use crate::hash::{sha1_hex, sha256_digest, sha256_hex};
        }
        pub mod json {
            pub use crate::json::{cmp_str, dedup, Value};
            pub fn parse(src: &str) -> Result<Value, String> {
                crate::json::parse_flavor(src, crate::json::Flavor::Publish).map_err(|e| e.0)
            }
            pub fn py_repr(v: &Value) -> String {
                v.py_repr_flavor(crate::json::Flavor::Publish)
            }
            pub fn py_repr_str(s: &str) -> String {
                crate::pytext::py_repr_str_lenient(s)
            }
            pub fn py_repr_str_list(items: &[String]) -> String {
                crate::pytext::py_repr_str_list_flavor(items, crate::pytext::ReprFlavor::Lenient)
            }
            pub fn py_float_repr(x: f64) -> String {
                crate::json::float_repr_flavor(x, crate::json::Flavor::Publish)
            }
            pub fn canonical(v: &Value) -> Vec<u8> {
                crate::json::canonical_flavor(v, crate::json::Flavor::Publish)
            }
            pub fn dumps_indent1(v: &Value) -> String {
                crate::json::dumps_opts(
                    v,
                    &crate::json::DumpsOpts {
                        indent: Some(1),
                        sort_keys: false,
                        ensure_ascii: true,
                        flavor: crate::json::Flavor::Publish,
                        compact: false,
                    },
                )
            }
        }
        pub mod re {
            pub use crate::glob::fnmatchcase;
            pub use crate::regex::publish_state_set::{Match, Regex};
        }
    }

    pub mod seal {
        pub mod argparse {
            pub use crate::argparse::seal::*;
        }
        pub mod json {
            pub use crate::json::{cmp_int, cmp_int_text, ParseError, Value};
            pub struct DumpOpts {
                pub indent: Option<usize>,
                pub ensure_ascii: bool,
                pub sort_keys: bool,
            }
            pub fn loads(text: &str) -> Result<Value, ParseError> {
                crate::json::parse_flavor(text, crate::json::Flavor::Seal)
            }
            pub fn dumps(value: &Value, opts: &DumpOpts) -> String {
                crate::json::dumps_opts(
                    value,
                    &crate::json::DumpsOpts {
                        indent: opts.indent,
                        sort_keys: opts.sort_keys,
                        ensure_ascii: opts.ensure_ascii,
                        flavor: crate::json::Flavor::Seal,
                        compact: false,
                    },
                )
            }
            pub fn float_repr(f: f64) -> String {
                crate::json::float_repr_flavor(f, crate::json::Flavor::Seal)
            }
            pub fn canonical(value: &Value) -> Vec<u8> {
                crate::json::canonical_flavor(value, crate::json::Flavor::Seal)
            }
            pub fn dumps_indent1(value: &Value, ensure_ascii: bool) -> String {
                crate::json::dumps_opts(
                    value,
                    &crate::json::DumpsOpts {
                        indent: Some(1),
                        sort_keys: false,
                        ensure_ascii,
                        flavor: crate::json::Flavor::Seal,
                        compact: false,
                    },
                )
            }
            pub fn dumps_default(value: &Value) -> String {
                crate::json::dumps_opts(
                    value,
                    &crate::json::DumpsOpts {
                        indent: None,
                        sort_keys: false,
                        ensure_ascii: false,
                        flavor: crate::json::Flavor::Seal,
                        compact: false,
                    },
                )
            }
            pub fn obj(pairs: Vec<(&str, Value)>) -> Value {
                Value::obj(pairs)
            }
            pub fn s(text: &str) -> Value {
                Value::s(text)
            }
            pub fn int(n: i64) -> Value {
                Value::int(n)
            }
        }
        pub mod pyutil {
            pub use crate::pytext::{decode_utf8, is_file, read_bytes, valid_stamp, write_text};
            pub fn py_repr(value: &crate::json::Value) -> String {
                value.py_repr_flavor(crate::json::Flavor::Seal)
            }
            pub fn py_str(value: &crate::json::Value) -> String {
                value.py_str_flavor(crate::json::Flavor::Seal)
            }
            pub fn py_repr_str(text: &str) -> String {
                crate::pytext::py_repr_str_seal(text)
            }
            pub fn py_strip(text: &str) -> &str {
                crate::pytext::strip(text)
            }
            pub fn py_splitlines(text: &str) -> Vec<String> {
                crate::pytext::splitlines(text)
            }
            pub fn py_splitlines_keepends(text: &str) -> Vec<String> {
                crate::pytext::splitlines_keepends(text)
            }
            pub fn os_error(error: &std::io::Error, path: &str) -> String {
                crate::pytext::os_error_seal(error, path)
            }
            pub fn normalize_path(path: &str) -> String {
                crate::pytext::py_path_str(path)
            }
            pub fn join_path(root: &str, rel: &str) -> String {
                crate::pytext::py_join(root, rel)
            }
            pub fn basename(path: &str) -> String {
                crate::pytext::basename_seal(path)
            }
            pub fn fnmatch_case(name: &str, pattern: &str) -> bool {
                crate::glob::fnmatch_case(name, pattern)
            }
            pub fn glob_files(root: &str, pattern: &str) -> Result<Vec<String>, String> {
                crate::glob::glob_files_str(root, pattern)
            }
            pub fn now_utc_stamp() -> String {
                crate::pytext::now_utc_stamp()
            }
        }
        pub mod sha256 {
            pub use crate::hash::{sha256, sha256_hex};
        }
    }

    /// gates-a helpers were flat in its lib.rs (besides the unique
    /// gate_root/walk_suffix/rel_str, which stay in gates-a).
    pub mod gates_a {
        pub use crate::argparse::gates_a::{parse_args, OptSpec, ParseOutcome};
        pub use crate::hash::sha256_hex;
        pub use crate::json::Value as Json;
        pub use crate::pytext::{read_text_py, slice_len, splitlines_count, universal_newlines};
        pub fn parse_json(text: &str) -> Result<Json, String> {
            crate::json::parse_flavor(text, crate::json::Flavor::GatesA).map_err(|e| e.0)
        }
        pub fn py_repr_str(s: &str) -> String {
            crate::pytext::py_repr_str_lenient(s)
        }
        pub fn py_repr_str_list(items: &[String]) -> String {
            crate::pytext::py_repr_str_list_flavor(items, crate::pytext::ReprFlavor::Lenient)
        }
        /// gates-a `Json::py_str` — NOTE: shared `Value::py_str()`
        /// is gates-b flavor; gates-a call sites must use this or
        /// `py_str_flavor(Flavor::GatesA)`.
        pub fn py_str(v: &Json) -> String {
            v.py_str_flavor(crate::json::Flavor::GatesA)
        }
        pub fn py_int(s: &str) -> Option<i64> {
            crate::pytext::py_int_flavor(s, true)
        }
    }

    /// mizan-small-tools helpers were `json` + `sha256` modules
    /// (next32). Its Value::obj deduped (Python dict semantics),
    /// unlike canonical Value::obj, so obj is a free function here.
    pub mod small_tools {
        pub mod json {
            pub use crate::json::{Flavor, Value};
            pub fn parse(text: &str) -> Result<Value, String> {
                crate::json::parse_flavor(text, crate::json::Flavor::SmallTools).map_err(|e| e.0)
            }
            pub fn obj(pairs: Vec<(&str, Value)>) -> Value {
                let mut o = Value::Obj(Vec::new());
                for (k, v) in pairs {
                    o.set(k, v);
                }
                o
            }
            pub fn py_float_repr(f: f64) -> String {
                crate::json::float_repr_flavor(f, crate::json::Flavor::SmallTools)
            }
            pub fn py_json_float(f: f64) -> String {
                if f.is_nan() {
                    "NaN".into()
                } else if f.is_infinite() {
                    if f > 0.0 { "Infinity" } else { "-Infinity" }.into()
                } else {
                    py_float_repr(f)
                }
            }
            pub fn py_str_cmp(a: &str, b: &str) -> std::cmp::Ordering {
                a.cmp(b)
            }
        }
        pub mod sha256 {
            pub use crate::hash::{sha256, sha256_hex};
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::compat::{atlas, gates_a, publish, seal, small_tools};
    use crate::json::{parse_flavor, Flavor, Value};

    // Ported from the deleted helper copies (next32 migration):
    // seal json.rs tests, gates-a/seal/small sha256 vectors,
    // gates-a splitlines.
    #[test]
    fn seal_canonical_matches_python() {
        let v = seal::json::loads(r#"{"b":1,"a":[true,null,"é",1.0,0.5,1e16,1e-5,-0.0]}"#).unwrap();
        assert_eq!(
            String::from_utf8(seal::json::canonical(&v)).unwrap(),
            "{\"a\":[true,null,\"é\",1.0,0.5,1e+16,1e-05,-0.0],\"b\":1}"
        );
    }

    #[test]
    fn seal_indent1_matches_python() {
        let v = seal::json::loads(r#"{"a":[],"b":{},"c":[1,{"d":"é"}]}"#).unwrap();
        assert_eq!(
            seal::json::dumps_indent1(&v, true),
            "{\n \"a\": [],\n \"b\": {},\n \"c\": [\n  1,\n  {\n   \"d\": \"\\u00e9\"\n  }\n ]\n}"
        );
    }

    #[test]
    fn seal_python_equality() {
        let eq = |a: &str, b: &str| {
            seal::json::loads(a)
                .unwrap()
                .py_eq_flavor(&seal::json::loads(b).unwrap(), Flavor::Seal)
        };
        assert!(eq("1", "1.0"));
        assert!(eq("true", "1"));
        assert!(!eq("1", "2"));
        assert!(eq(r#"{"a":1,"b":2}"#, r#"{"b":2.0,"a":true}"#));
    }

    #[test]
    fn seal_parse_errors_match_python() {
        for (input, msg) in [
            ("", "Expecting value: line 1 column 1 (char 0)"),
            (
                "{",
                "Expecting property name enclosed in double quotes: line 1 column 2 (char 1)",
            ),
            ("[1,]", "Expecting value: line 1 column 4 (char 3)"),
            ("{\"a\":1} x", "Extra data: line 1 column 9 (char 8)"),
            (
                "\"abc",
                "Unterminated string starting at: line 1 column 1 (char 0)",
            ),
        ] {
            assert_eq!(seal::json::loads(input).err().unwrap().0, msg, "{input}");
        }
    }

    #[test]
    fn sha256_vectors() {
        assert_eq!(
            crate::hash::sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            crate::hash::sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            crate::hash::sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        assert_eq!(
            crate::hash::sha256_hex(&vec![b'a'; 1_000_000]),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }

    #[test]
    fn gates_a_splitlines() {
        assert_eq!(gates_a::splitlines_count(""), 0);
        assert_eq!(gates_a::splitlines_count("a"), 1);
        assert_eq!(gates_a::splitlines_count("a\n"), 1);
        assert_eq!(gates_a::splitlines_count("a\n\n"), 2);
        assert_eq!(gates_a::splitlines_count("a\r\nb\rc"), 3);
    }

    // Preserved legacy bugs (next31 D-J9/D-RE2 + next32
    // small-tools): if a flavor flag is dropped or unified, these
    // refutations fail.
    #[test]
    fn seal_dumps_default_matches_python_json_dumps() {
        // D-J7 retired 2026-12-26: dumps_default must equal Python
        // json.dumps(value, ensure_ascii=False) byte-for-byte, since
        // append_sealed_row/write_sealed_rows write rows with it.
        let v = seal::json::loads("[1,2]").unwrap();
        assert_eq!(seal::json::dumps_default(&v), "[1, 2]");
        let v = seal::json::loads(r#"{"a":2,"b":[1,{"x":2}]}"#).unwrap();
        assert_eq!(
            seal::json::dumps_default(&v),
            "{\"a\": 2, \"b\": [1, {\"x\": 2}]}"
        );
    }

    #[test]
    fn gates_a_surrogate_bug_preserved() {
        let v = gates_a::parse_json(r#""\ud800\udc00""#).unwrap();
        assert_eq!(v.as_str(), Some("𐀀0"));
    }

    #[test]
    fn publish_regex_empty_repeat_bug_preserved() {
        let rx = publish::re::Regex::new("a+", false, false);
        let m = rx.search("baaa").unwrap();
        assert_eq!((m.start, m.end), (0, 0));
        // A leading repeat whose min is met by the empty state
        // matches empty at position 0 instead of scanning ahead.
        let rx = publish::re::Regex::new("[A-Za-z0-9]+", false, false);
        let m = rx.search("!abc").unwrap();
        assert_eq!((m.start, m.end), (0, 0));
    }

    #[test]
    fn small_tools_lax_numbers_and_bare_errors() {
        let p = small_tools::json::parse;
        assert_eq!(p("01").unwrap().as_i64(), Some(1));
        assert_eq!(p("1.").unwrap().as_f64(), Some(1.0));
        assert_eq!(p("-.5").unwrap().as_f64(), Some(-0.5));
        assert_eq!(p("1e").err().unwrap(), "invalid float literal");
        assert_eq!(p("-").err().unwrap(), "invalid float literal");
        assert_eq!(p("-Infinitx").err().unwrap(), "invalid float literal");
        assert_eq!(p("tru").err().unwrap(), "Expecting value");
        assert_eq!(p("{1:2}").err().unwrap(), "object key must be a string");
        assert_eq!(p("{\"a\" 1}").err().unwrap(), "Expecting ':' delimiter");
        assert_eq!(p("[1 2]").err().unwrap(), "Expecting ',' delimiter");
        assert_eq!(p("\"abc").err().unwrap(), "Unterminated string");
        assert_eq!(
            p("\n\nx").err().unwrap(),
            "Expecting value: line 1 column 3 (char 2)"
        );
        // Huge ints are exact Int text, never degraded to float
        // (grade6 Decision 4 re-applying LOCK6C Decision 3;
        // declared behaviour change vs the old i64-or-float path).
        assert_eq!(
            p("9223372036854775808").unwrap(),
            Value::Int("9223372036854775808".into())
        );
        // Probe S1 (29 cases, inside this existing test): shared
        // Atlas/SmallTools exact big-int, dumps round-trip exact.
        let big300 = format!("1{}", "0".repeat(299));
        let exact11: Vec<(String, String)> = [
            "9223372036854775807",
            "-9223372036854775808",
            "9223372036854775808",
            "-9223372036854775809",
            "18446744073709551615",
            "1000000000000000000000000000000",
            "-1000000000000000000000000000000",
        ]
        .iter()
        .map(|s| (s.to_string(), s.to_string()))
        .chain([
            (big300.clone(), big300),
            ("-0".into(), "0".into()),
            (
                "[9223372036854775808]".into(),
                "[9223372036854775808]".into(),
            ),
            (
                "{\"a\":9223372036854775808}".into(),
                "{\"a\": 9223372036854775808}".into(),
            ),
        ])
        .collect();
        assert_eq!(exact11.len(), 11);
        let mut s1 = 0u64;
        for flavor in [Flavor::Atlas, Flavor::SmallTools] {
            for (src, want_dumps) in &exact11 {
                let v = parse_flavor(src, flavor).unwrap();
                assert!(
                    !matches!(v, Value::Float(_)),
                    "S1 {flavor:?} {src}: degraded to Float"
                );
                if !src.starts_with(['[', '{']) {
                    assert_eq!(v, Value::Int(want_dumps.clone()), "S1 {flavor:?} {src}");
                }
                let dumped = v.dumps_flavor(None, false, false, flavor);
                assert_eq!(&dumped, want_dumps, "S1 dumps {flavor:?} {src}");
                assert_eq!(
                    parse_flavor(&dumped, flavor).unwrap(),
                    v,
                    "S1 round-trip {flavor:?} {src}"
                );
                s1 += 1;
            }
            // Float-syntax guards stay Float, never routed to Int.
            for src in ["1e400", "9223372036854775808.0"] {
                assert!(
                    matches!(parse_flavor(src, flavor).unwrap(), Value::Float(_)),
                    "S1 float guard {flavor:?} {src}"
                );
                s1 += 1;
            }
        }
        // SmallTools lax `01` normalises; sign-only still errors.
        assert_eq!(p("01").unwrap(), Value::Int("1".into()));
        s1 += 1;
        assert!(p("-").is_err());
        s1 += 1;
        // Atlas strict grammar unchanged: `01` still errors.
        assert!(atlas::json::parse("01").is_err());
        s1 += 1;
        assert_eq!(s1, 29);
        println!("s1/29");
        // Probe S2 (84 assertions, grade6 Decision 2): exact
        // int/float equality, 3 flavors x 14 cases x both orders.
        // Expected values are Python's (verified vs Python 3.12.3).
        let s2_cases: Vec<(Value, Value, bool)> = vec![
            (
                Value::Int("9223372036854775809".into()),
                Value::Float(9223372036854775808.0),
                false,
            ),
            (
                Value::Int("9223372036854775808".into()),
                Value::Float(9223372036854775808.0),
                true,
            ),
            (
                Value::Int("-9223372036854775809".into()),
                Value::Float(-9223372036854775808.0),
                false,
            ),
            (
                Value::Int("9007199254740993".into()),
                Value::Float(9007199254740992.0),
                false,
            ),
            (
                Value::Int("9007199254740992".into()),
                Value::Float(9007199254740992.0),
                true,
            ),
            (Value::Int("0".into()), Value::Float(-0.0), true),
            (
                Value::Int(format!("1{}", "0".repeat(30))),
                Value::Float(1e30),
                false,
            ),
            (Value::Int("5".into()), Value::Float(5.5), false),
            (Value::Int("5".into()), Value::Float(5.0), true),
            (
                Value::Int("18446744073709551617".into()),
                Value::Float(18446744073709551616.0),
                false,
            ),
            (
                Value::Int(format!("1{}", "0".repeat(499))),
                Value::Float(f64::INFINITY),
                false,
            ),
            (
                Value::Arr(vec![Value::Int("9223372036854775809".into())]),
                Value::Arr(vec![Value::Float(9223372036854775808.0)]),
                false,
            ),
            (Value::Bool(true), Value::Float(1.0), true),
            (
                Value::Int("9223372036854775809".into()),
                Value::Float(f64::NAN),
                false,
            ),
        ];
        assert_eq!(s2_cases.len(), 14);
        let mut s2 = 0u64;
        for flavor in [Flavor::GatesB, Flavor::Atlas, Flavor::SmallTools] {
            for (a, b, want) in &s2_cases {
                assert_eq!(
                    a.py_eq_flavor(b, flavor),
                    *want,
                    "S2 {flavor:?} {a:?} {b:?}"
                );
                s2 += 1;
                assert_eq!(
                    b.py_eq_flavor(a, flavor),
                    *want,
                    "S2 rev {flavor:?} {b:?} {a:?}"
                );
                s2 += 1;
            }
        }
        assert_eq!(s2, 84);
        println!("s2/84");
        // Probe S3 (27 assertions, grade6 Decision 3): shared
        // parse depth cap 128 total containers, typed refusal.
        fn alternating(n: usize) -> String {
            let mut src = String::new();
            let mut closers = Vec::new();
            for i in 0..n {
                if i % 2 == 0 {
                    src.push('[');
                    closers.push(']');
                } else {
                    src.push_str("{\"a\":");
                    closers.push('}');
                }
            }
            src.push('1');
            src.extend(closers.iter().rev());
            src
        }
        let subtree127 = format!("{}1{}", "[".repeat(127), "]".repeat(127));
        let s3_accept: Vec<String> = vec![
            format!("{}1{}", "[".repeat(128), "]".repeat(128)),
            format!("{}[]{}", "[".repeat(127), "]".repeat(127)),
            alternating(128),
            format!("[{subtree127},{subtree127}]"),
        ];
        let s3_refuse: Vec<String> = vec![
            format!("{}1{}", "[".repeat(129), "]".repeat(129)),
            format!("{}[]{}", "[".repeat(128), "]".repeat(128)),
            alternating(129),
            format!(
                "{}{}1{}{}",
                "[".repeat(100),
                "{\"a\":".repeat(100),
                "}".repeat(100),
                "]".repeat(100)
            ),
            format!("{}1{}", "[".repeat(10_000), "]".repeat(10_000)),
        ];
        let mut s3 = 0u64;
        for flavor in [Flavor::GatesB, Flavor::Atlas, Flavor::SmallTools] {
            for src in &s3_accept {
                assert!(
                    parse_flavor(src, flavor).is_ok(),
                    "S3 accept {flavor:?} depth128"
                );
                s3 += 1;
            }
            for src in &s3_refuse {
                match parse_flavor(src, flavor) {
                    Err(e) => assert!(
                        e.0.contains("Maximum nesting depth"),
                        "S3 refuse {flavor:?}: {}",
                        e.0
                    ),
                    Ok(_) => panic!("S3 refuse {flavor:?}: accepted beyond 128"),
                }
                s3 += 1;
            }
        }
        assert_eq!(s3, 27);
        println!("s3/27");
    }

    #[test]
    fn small_tools_py_str_and_canonical() {
        let v = small_tools::json::parse(r#"{"b":[1,2],"a":1.5}"#).unwrap();
        // Container py_str is dumps with default separators, not repr.
        assert_eq!(
            v.py_str_flavor(Flavor::SmallTools),
            "{\"b\": [1, 2], \"a\": 1.5}"
        );
        // canonical_bytes is compact+sorted; dumps(sort) is not compact.
        assert_eq!(
            String::from_utf8(v.canonical_bytes_flavor(Flavor::SmallTools)).unwrap(),
            "{\"a\":1.5,\"b\":[1,2]}"
        );
        assert_eq!(
            v.dumps_flavor(None, true, false, Flavor::SmallTools),
            "{\"a\": 1.5, \"b\": [1, 2]}"
        );
        // obj dedups, first position last value.
        let o = small_tools::json::obj(vec![
            ("a", small_tools::json::Value::int(1)),
            ("b", small_tools::json::Value::int(2)),
            ("a", small_tools::json::Value::int(3)),
        ]);
        assert_eq!(
            o.dumps_flavor(None, false, false, Flavor::SmallTools),
            "{\"a\": 3, \"b\": 2}"
        );
        // py_float parses numeric strings only in this flavor.
        let s = small_tools::json::Value::Str(" 2.5 ".into());
        assert_eq!(s.py_float_flavor(Flavor::SmallTools), Some(2.5));
        assert_eq!(s.py_float_flavor(Flavor::GatesB), None);
    }

    #[test]
    #[should_panic]
    fn small_tools_float_repr_infinity_panic_preserved() {
        let _ = small_tools::json::py_float_repr(f64::INFINITY);
    }
}
