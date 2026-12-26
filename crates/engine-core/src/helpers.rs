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
///
/// Known limit (audit 2026-12-20): CPython also escapes every
/// non-printable Unicode character (`'\xa0'`, `'\u2028'`,
/// `'\u200b'`, ...; 712 ranges in CPython 3.12's table). Std has
/// no printable table, so this escapes only C0 controls and DEL
/// and emits other non-printables literally. Evidence strings
/// carrying such characters diverge from Python; they never
/// panic and never affect scoring, which compares tokens, not
/// reprs.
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

/// Deterministic FNV-1a 64-bit hash of a byte stream. Reporting,
/// partitioning, seed derivation and test fingerprints only,
/// never a security boundary. This is the one FNV-1a loop for
/// the owned crates: callers keep their exact byte stream
/// (separators, length prefixes) and differ only in the stream
/// they feed in, so pinned fingerprint values cannot move when
/// a copy is replaced by this call (2026-12-23 dedup, two
/// tranches: this is now the only FNV-1a loop in the workspace;
/// `grep 01b3 crates/` finds the prime only here).
pub fn fnv1a_of(bytes: impl IntoIterator<Item = u8>) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// Deterministic FNV-1a 64-bit hash of a string; see
/// [`fnv1a_of`].
pub fn fnv1a(text: &str) -> u64 {
    fnv1a_of(text.bytes())
}

/// Python `repr()` of a list of strings: `['red', 'blue']`.
pub fn py_repr_str_list(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| py_repr_str(s)).collect();
    format!("[{}]", inner.join(", "))
}

/// Render a float for JSON: finite values keep their exact
/// `Display` form; non-finite values (corrupt fields) become
/// `null`, never a bare `NaN`/`inf` token (2026-12-20 audit).
/// One definition for every crate: this body was copy-pasted
/// into five modules (plus two inline closures) before
/// 2026-12-23.
pub fn json_f64(x: f64) -> String {
    if x.is_finite() {
        format!("{x}")
    } else {
        "null".to_string()
    }
}

/// A measured statistic as `Option`: `Some(v)` iff there is
/// data and `v` is finite, else `None` — empty evidence can
/// never be read as a measured zero. One definition for the
/// `*_opt` accessors (identical bodies repeated across
/// `engine-complexity` diversity before 2026-12-24).
pub fn finite_opt(has_data: bool, v: f64) -> Option<f64> {
    if has_data && v.is_finite() {
        Some(v)
    } else {
        None
    }
}

/// [`json_f64`] of an optional value: `None` renders `null`,
/// exactly like a non-finite `Some` (no data is never a
/// measured zero). One definition: identical copies lived in
/// `engine-complexity` complexity/held_out before 2026-12-24.
pub fn json_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) => json_f64(x),
        None => "null".to_string(),
    }
}

/// JSON number at fixed precision: finite values keep their
/// exact formatted form; non-finite renders `null`, never
/// bare `NaN`/`inf`. One definition: identical copies lived
/// in `engine-complexity` error_patterns and `engine-audit`
/// stereotypy before 2026-12-24.
pub fn json_f64_prec(x: f64, prec: usize) -> String {
    if x.is_finite() {
        format!("{x:.prec$}")
    } else {
        "null".to_string()
    }
}

/// [`json_f64_prec`] of an optional value; `None` is `null`.
pub fn json_opt_f64_prec(v: Option<f64>, prec: usize) -> String {
    match v {
        Some(x) => json_f64_prec(x, prec),
        None => "null".to_string(),
    }
}

/// Summary number at fixed precision: finite values keep
/// their exact formatted form; non-finite (empty/corrupt
/// evidence) renders the explicit `no_data` marker, never
/// bare `NaN`/`inf`. One definition: identical copies lived
/// in `engine-complexity` diversity/shortcut_gate before
/// 2026-12-24. Distinct from [`json_f64_prec`] only in the
/// non-finite marker (`no_data` vs `null`); the two markers
/// are load-bearing in their outputs, do not unify them.
pub fn summary_f64(x: f64, prec: usize) -> String {
    if x.is_finite() {
        format!("{x:.prec$}")
    } else {
        "no_data".to_string()
    }
}

/// [`summary_f64`] with an explicit sign on finite values.
pub fn summary_f64_signed(x: f64, prec: usize) -> String {
    if x.is_finite() {
        format!("{x:+.prec$}")
    } else {
        "no_data".to_string()
    }
}

/// JSON number for an f64, integral values without `.0`.
/// Non-finite renders `null`. Distinct from [`json_f64`]
/// exactly at `-0.0` (here `"0"`, there `"-0"`); both forms
/// are pinned by existing outputs/tests, so both stay.
/// One definition: identical copies lived in `engine-cli`
/// main and `engine-extensions` extension before 2026-12-24.
pub fn fmt_f64(x: f64) -> String {
    if !x.is_finite() {
        "null".to_string()
    } else if x == x.trunc() && x.abs() < 1e15 {
        format!("{}", x as i64)
    } else {
        format!("{x}")
    }
}

/// SHA-256 (FIPS 180-4) of `data`, lowercase hex; std only.
/// One definition: two full copies lived in `engine-text`
/// custom and `engine-cli` battery before 2026-12-24 (task
/// digests / canary + seen-set fingerprints). Streaming:
/// full 64-byte blocks are compressed in place from `data`
/// and only the final partial block (<=128 bytes with
/// padding) is materialised, so extra memory is O(1), not
/// the O(n) whole-message copy both copies made. Bit length
/// wraps (`wrapping_mul`), as the battery copy did; the
/// custom copy's plain `* 8` would panic in debug builds on
/// a >2^61-byte input. Digests are unchanged (differential
/// fuzz vs both old bodies + hashlib vectors, 2026-12-24).
pub fn sha256_hex(data: &[u8]) -> String {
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
    fn compress(h: &mut [u32; 8], chunk: &[u8], k: &[u32; 64]) {
        debug_assert_eq!(chunk.len(), 64);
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
                .wrapping_add(k[i])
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
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let full = data.len() / 64 * 64;
    for chunk in data[..full].as_chunks::<64>().0 {
        compress(&mut h, chunk, &K);
    }
    // Tail: remaining <64 bytes + 0x80 + zeros + 64-bit length,
    // one block if it fits in 56, else two.
    let tail = &data[full..];
    let mut block = [0u8; 128];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] = 0x80;
    let padded = if tail.len() < 56 { 64 } else { 128 };
    let bit_len = (data.len() as u64).wrapping_mul(8);
    block[padded - 8..padded].copy_from_slice(&bit_len.to_be_bytes());
    for chunk in block[..padded].as_chunks::<64>().0 {
        compress(&mut h, chunk, &K);
    }
    h.iter().map(|x| format!("{x:08x}")).collect()
}

/// Python `repr()` of a tuple of strings: `('target', 'value')`,
/// with the one-element trailing comma `('axis',)`.
pub fn py_repr_tuple<T: AsRef<str>>(items: &[T]) -> String {
    let inner: Vec<String> = items.iter().map(|s| py_repr_str(s.as_ref())).collect();
    if inner.len() == 1 {
        format!("({},)", inner[0])
    } else {
        format!("({})", inner.join(", "))
    }
}

/// Integer parameter of a rule, Python `int(rule.get(key))`:
/// panics with Python's message on a non-integer value (rule
/// parameters are validated before checkers run, so this is a
/// corrupt-rule path, never a model-answer path; use
/// [`try_rule_int_param`] to handle it). One
/// definition: identical copies lived in `engine-rules` and
/// `engine-uniqueness` before 2026-12-23.
pub fn rule_int_param(rule: &crate::program::Rule, key: &str) -> i64 {
    try_rule_int_param(rule, key).unwrap_or_else(|e| panic!("{e}"))
}

/// Checked [`rule_int_param`]: a missing parameter or a
/// non-integer value in a hand-built rule is a clean `Err`
/// (same messages), never a panic. This is the one canonical
/// checked form; `engine-rules` keeps a private copy with
/// identical messages for its checker dispatch.
pub fn try_rule_int_param(rule: &crate::program::Rule, key: &str) -> Result<i64, String> {
    let raw = rule.get_opt(key).ok_or_else(|| {
        format!(
            "rule {} has no parameter {}",
            py_repr_str(&rule.kind),
            py_repr_str(key)
        )
    })?;
    raw.parse::<i64>().map_err(|_| {
        format!(
            "invalid literal for int() with base 10: {}",
            py_repr_str(raw)
        )
    })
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

/// Arithmetic mean; empty -> `NaN` (0/0, never a measured zero).
/// Canonical home for the copies that lived in `dif_twin` and the
/// hybrid deviation module.
pub fn mean_f64(xs: &[f64]) -> f64 {
    xs.iter().sum::<f64>() / xs.len() as f64
}

/// Sample variance around a precomputed mean `m` (denominator
/// `len - 1`); fewer than 2 values -> `NaN`.
pub fn sample_var_f64(xs: &[f64], m: f64) -> f64 {
    if xs.len() < 2 {
        return f64::NAN;
    }
    xs.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / (xs.len() - 1) as f64
}

/// True iff `s` contains a bare non-finite JSON token (`NaN`,
/// `inf`, `-inf`) as a whole token. Test-support only: the nine
/// identical `bare_nonfinite_20261220` test copies in engine-audit
/// and engine-complexity now share this one definition through the
/// `test-support` feature; it is never in a production build.
#[cfg(any(test, feature = "test-support"))]
pub fn json_has_bare_nonfinite_token(s: &str) -> bool {
    s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'))
        .any(|t| t == "NaN" || t == "inf" || t == "-inf")
}

/// Softmax of log-weights, max-shifted, one allocation (the three
/// engine-complexity copies allocated twice). Empty -> empty.
pub fn softmax_from_log_weights(log_w: &[f64]) -> Vec<f64> {
    let max = log_w.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    let mut raw: Vec<f64> = log_w.iter().map(|l| (l - max).exp()).collect();
    let sum: f64 = raw.iter().sum();
    for r in &mut raw {
        *r /= sum;
    }
    raw
}

/// Checked [`argmax_f64`]: any `NaN` in `values` is a clean
/// `Err` instead of a panic. Never silently ranks `NaN`
/// (a `total_cmp` ranking would change measurement results
/// without a sound); the caller decides.
pub fn try_argmax_f64(values: &[f64]) -> Result<usize, String> {
    let mut best = 0usize;
    for (i, &v) in values.iter().enumerate() {
        if v.is_nan() {
            return Err("argmax_f64: NaN in values".to_string());
        }
        // `>=`: last wins ties, exactly like `max_by`.
        if i == 0 || v >= values[best] {
            best = i;
        }
    }
    Ok(best)
}

/// Index of the maximum: last wins ties, empty gives 0, NaN panics
/// (use [`try_argmax_f64`] for untrusted values).
pub fn argmax_f64(values: &[f64]) -> usize {
    values
        .iter()
        .enumerate()
        .max_by(|a, b| a.1.partial_cmp(b.1).expect("argmax_f64: NaN in values"))
        .map(|(i, _)| i)
        .unwrap_or(0)
}

/// Shannon entropy in nats of a probability slice.
pub fn entropy_nats(p: &[f64]) -> f64 {
    p.iter().filter(|x| **x > 0.0).map(|x| -x * x.ln()).sum()
}

/// One SplitMix64 step; callers keep their seed derivation.
pub fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// `base` + `x`* until not reserved (hash set; copies scanned a Vec).
pub fn sentinel_token<'a>(base: &str, reserved: impl Iterator<Item = &'a str>) -> String {
    let reserved: std::collections::HashSet<&str> = reserved.collect();
    let mut sentinel = base.to_string();
    while reserved.contains(sentinel.as_str()) {
        sentinel.push('x');
    }
    sentinel
}

/// Spell the part of a non-negative integer below one thousand
/// in English words, given the caller's ones/tens tables.
/// Canonical home (2026-12-24 dedup): this body was verbatim
/// in `engine-text` custom `spell_number` and
/// `engine-complexity` complexity `spell_number`; both crates
/// already depend on `engine-core`. Callers keep their own
/// tables and scale composition, so spelled prompts cannot
/// change. Precondition by construction at call sites:
/// `n < 1000` (larger `n` indexes `ones[n / 100]` out of
/// range, exactly as the copies behaved).
pub fn under_thousand(n: usize, ones: &[&str; 20], tens: &[&str; 10]) -> String {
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

/// Strict JSON number grammar check, canonical home
/// (2026-12-24 dedup): verbatim copies lived in the
/// `engine-cli` binary and its `legacy_dump` example; both
/// import this one now. Grammar: `-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?`
pub fn valid_json_number(text: &str) -> bool {
    let b = text.as_bytes();
    let mut i = 0;
    if i < b.len() && b[i] == b'-' {
        i += 1;
    }
    if i >= b.len() {
        return false;
    }
    if b[i] == b'0' {
        i += 1;
    } else if b[i].is_ascii_digit() {
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
    } else {
        return false;
    }
    if i < b.len() && b[i] == b'.' {
        i += 1;
        if i >= b.len() || !b[i].is_ascii_digit() {
            return false;
        }
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
    }
    if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
        i += 1;
        if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
            i += 1;
        }
        if i >= b.len() || !b[i].is_ascii_digit() {
            return false;
        }
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
    }
    i == b.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repr_and_json_vectors() {
        assert_eq!(py_repr_str("plain"), "'plain'");
        assert_eq!(py_repr_str("a'b"), "\"a'b\"");
        assert_eq!(py_repr_str("a\"b"), "'a\"b'");
        assert_eq!(py_repr_str("a'b\"c"), "'a\\'b\"c'");
        assert_eq!(py_repr_str("back\\slash"), "'back\\\\slash'");
        assert_eq!(py_repr_str("tab\tnl\n"), "'tab\\tnl\\n'");
        assert_eq!(py_repr_str("\u{1}\u{7f}"), "'\\x01\\x7f'");
        assert_eq!(py_repr_str(""), "''");
        assert_eq!(py_repr_str_list(&[]), "[]");
        assert_eq!(
            py_repr_str_list(&["red".into(), "a'b".into()]),
            "['red', \"a'b\"]"
        );
        assert_eq!(json_str("a\"b\\c\nd"), "\"a\\\"b\\\\c\\nd\"");
        assert_eq!(json_str("\u{1}"), "\"\\u0001\"");
        assert_eq!(json_str(""), "\"\"");
    }

    #[test]
    fn fnv1a_vectors() {
        // Standard FNV-1a 64 vectors.
        assert_eq!(fnv1a(""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(fnv1a("a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(fnv1a("foobar"), 0x8594_4171_f739_67e8);
        // Stream form: separators are part of the stream, so
        // dropping or reordering bytes moves the value (the
        // pinned-fingerprint refutations, executable).
        assert_eq!(
            fnv1a_of("foo".bytes().chain([0xff]).chain("bar".bytes())),
            fnv1a_of(b"foo\xffbar".iter().copied())
        );
        assert_ne!(fnv1a_of("a".bytes()), fnv1a_of("a".bytes().chain([0xff])));
        assert_ne!(fnv1a("ab"), fnv1a("ba"));
        assert_eq!(fnv1a_of([]), fnv1a(""));
    }

    #[test]
    fn json_f64_and_tuple_vectors() {
        assert_eq!(json_f64(1.5), "1.5");
        assert_eq!(json_f64(2.0), "2");
        assert_eq!(json_f64(f64::NAN), "null");
        assert_eq!(json_f64(f64::INFINITY), "null");
        assert_eq!(json_f64(f64::NEG_INFINITY), "null");
        assert_eq!(py_repr_tuple(&["axis"]), "('axis',)");
        assert_eq!(py_repr_tuple(&["a", "b"]), "('a', 'b')");
        assert_eq!(py_repr_tuple::<&str>(&[]), "()");
        assert_eq!(
            py_repr_tuple(&["x".to_string(), "y".to_string()]),
            "('x', 'y')"
        );
    }

    #[test]
    fn canonical_renderer_vectors() {
        // Non-finite markers are distinct and load-bearing:
        // json = null, summary = no_data (refutation: unifying
        // them would rewrite pinned outputs).
        assert_eq!(json_opt_f64(None), "null");
        assert_eq!(json_opt_f64(Some(f64::NAN)), "null");
        assert_eq!(json_opt_f64(Some(1.5)), "1.5");
        assert_eq!(json_f64_prec(1.23456, 3), "1.235");
        assert_eq!(json_f64_prec(f64::INFINITY, 3), "null");
        assert_eq!(json_opt_f64_prec(None, 2), "null");
        assert_eq!(json_opt_f64_prec(Some(2.0), 2), "2.00");
        assert_eq!(summary_f64(1.23456, 3), "1.235");
        assert_eq!(summary_f64(f64::NAN, 3), "no_data");
        assert_eq!(summary_f64_signed(1.5, 2), "+1.50");
        assert_eq!(summary_f64_signed(-1.5, 2), "-1.50");
        assert_eq!(summary_f64_signed(f64::NEG_INFINITY, 2), "no_data");
        // fmt_f64 vs json_f64 differ exactly at -0.0.
        assert_eq!(fmt_f64(-0.0), "0");
        assert_eq!(json_f64(-0.0), "-0");
        assert_eq!(fmt_f64(3.0), "3");
        assert_eq!(fmt_f64(0.25), "0.25");
        assert_eq!(fmt_f64(f64::NAN), "null");
        assert_eq!(fmt_f64(1e15), "1000000000000000");
    }

    #[test]
    fn sha256_vectors() {
        // FIPS 180-4 / hashlib vectors, incl. every padding
        // boundary (55/56/63/64/65, 119/120, 127/128/129) for
        // the patterned input byte i -> (37i+11) mod 256.
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        let pat = |n: usize| -> Vec<u8> { (0..n).map(|i| ((i * 37 + 11) % 256) as u8).collect() };
        for (n, want) in [
            (
                1,
                "e7cf46a078fed4fafd0b5e3aff144802b853f8ae459a4f0c14add3314b7cc3a6",
            ),
            (
                55,
                "2900465fcb533e05a158fd2b3be0e5e3b03740d83060aa3580e0d98a96bf2384",
            ),
            (
                56,
                "31454ff48ef36af2f08fd511bdc37d9d5855ac23e992e5ff5445cb6b7674a674",
            ),
            (
                57,
                "bcc0a5d3791b985b7550e04ca660a6c63a589ba1edd2283c8e110e5b515df124",
            ),
            (
                63,
                "5f6401b96532c36de4e65beec0409b69b1d181864c8009b7a04f43e5d56350d1",
            ),
            (
                64,
                "94eb5de4943613fd048dc93393ab06877405faa39c11f53e9386083339833e7e",
            ),
            (
                65,
                "fc518669b6eb4b4dd91827ecacef86689c725bd5bab888fd3b26dbb196eec954",
            ),
            (
                119,
                "b0dc41b1a384e2f1203f0351b38fbeaafceef577ce1191d5bfc25da39f721eae",
            ),
            (
                120,
                "5df24dd802ac26132ce608dcb5f09841eef039ee0f152acf98d26d17fe4e88e6",
            ),
            (
                127,
                "0fe729ff19257bd6fec853acc2ea355f6b34b58e6c0f684c3e188fcdfcd9baae",
            ),
            (
                128,
                "0aedd4856f8eba0963627336ad5144a9a7dbe12498e6066f0165fc97d8ddee4c",
            ),
            (
                129,
                "4f1757ae4bffbae86d775b831765b75af154d52f7deaa46dd378051a2d3ad57f",
            ),
            (
                1000,
                "57799de80e3dd6e2ac4d40c41a150d1662f7f87d0d994776a2fdc37c39b0ea4e",
            ),
        ] {
            assert_eq!(sha256_hex(&pat(n)), want, "len {n}");
        }
        assert_eq!(
            sha256_hex(&vec![b'a'; 1_000_000]),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }

    #[test]
    fn canonical_numeric_vectors() {
        assert_eq!(softmax_from_log_weights(&[]), Vec::<f64>::new());
        let p = softmax_from_log_weights(&[0.0, 0.0, f64::NEG_INFINITY]);
        assert_eq!(p, [0.5, 0.5, 0.0]);
        assert_eq!(argmax_f64(&[]), 0);
        assert_eq!(argmax_f64(&[1.0, 3.0, 3.0, 2.0]), 2);
        // Checked twins: same answers, NaN/corrupt rule = Err.
        assert_eq!(try_argmax_f64(&[]), Ok(0));
        assert_eq!(try_argmax_f64(&[1.0, 3.0, 3.0, 2.0]), Ok(2));
        assert_eq!(
            try_argmax_f64(&[1.0, f64::NAN]),
            Err("argmax_f64: NaN in values".to_string())
        );
        let corrupt = crate::program::Rule {
            kind: "count".to_string(),
            params: vec![("n".to_string(), "x".to_string())],
        };
        assert_eq!(
            try_rule_int_param(&corrupt, "n"),
            Err("invalid literal for int() with base 10: 'x'".to_string())
        );
        assert_eq!(
            try_rule_int_param(&corrupt, "missing"),
            Err("rule 'count' has no parameter 'missing'".to_string())
        );
        assert!((entropy_nats(&[0.5, 0.5]) - std::f64::consts::LN_2).abs() < 1e-15);
        assert_eq!(entropy_nats(&[1.0, 0.0]), 0.0);
        let mut state = 0u64;
        assert_eq!(splitmix64_next(&mut state), 0xe220_a839_7b1d_cdaf);
        assert_eq!(state, 0x9e37_79b9_7f4a_7c15);
        assert_eq!(sentinel_token("tok", ["a", "b"].into_iter()), "tok");
        assert_eq!(sentinel_token("tok", ["tok", "tokx"].into_iter()), "tokxx");
    }

    #[test]
    fn splitlines_vectors() {
        // CPython str.splitlines() vectors.
        assert_eq!(py_splitlines(""), Vec::<String>::new());
        assert_eq!(py_splitlines("a"), ["a"]);
        assert_eq!(py_splitlines("a\n"), ["a"]);
        assert_eq!(py_splitlines("\n"), [""]);
        assert_eq!(py_splitlines("\n\n"), ["", ""]);
        assert_eq!(py_splitlines("a\nb\n"), ["a", "b"]);
        assert_eq!(py_splitlines("a\r\nb\rc"), ["a", "b", "c"]);
        assert_eq!(py_splitlines("a\u{2028}b"), ["a", "b"]);
        assert_eq!(py_splitlines("x\u{b}y\u{85}z"), ["x", "y", "z"]);
        assert_eq!(py_splitlines("a\n\nb"), ["a", "", "b"]);
    }
    #[test]
    fn under_thousand_and_valid_json_number_vectors() {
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
        assert_eq!(under_thousand(0, &ONES, &TENS), "");
        assert_eq!(under_thousand(7, &ONES, &TENS), "seven");
        assert_eq!(under_thousand(21, &ONES, &TENS), "twenty-one");
        assert_eq!(under_thousand(100, &ONES, &TENS), "one hundred");
        assert_eq!(under_thousand(342, &ONES, &TENS), "three hundred forty-two");
        assert_eq!(
            under_thousand(999, &ONES, &TENS),
            "nine hundred ninety-nine"
        );
        for ok in ["0", "-0", "123", "-0.5e+10", "1E-9", "10.25"] {
            assert!(valid_json_number(ok), "{ok}");
        }
        for bad in [
            "", "-", "01", ".5", "1.", "1e", "1e+", "+1", "NaN", "inf", "1a",
        ] {
            assert!(!valid_json_number(bad), "{bad:?}");
        }
    }
}
