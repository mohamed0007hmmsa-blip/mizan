//! Rust conversion of the `code_atlas.py` query/report modes that
//! sit on top of the built graph (next31, team2):
//!
//!   --similar        `similar` + pattern vectors + Bray-Curtis
//!   --patterns       `systematic_patterns` (+ `deviation_report`,
//!                    which the mode prints beside the patterns)
//!   --audit          `build_security_audit` + `_gap_signals`
//!                    (+ comment/string stripping they depend on)
//!   --suggestions    `build_suggestions`
//!   --fuzz-plan      `build_fuzz_plan` + harness discovery/matching
//!                    + `_validate_fuzz_command`
//!   --baseline /
//!   --write-baseline `load_audit_baseline`,
//!                    `audit_baseline_document`, and the main()-level
//!                    recompute/restore-drift wrapper
//!
//! Data model: nodes/edges/deviation/audit/... are passed as
//! `crate::json::Value` in exactly the shape `build()` produces
//! (the `atlas.json` shape), so the graph builder (team1) can feed
//! these functions without a second node/edge type.  Object key
//! order, int/float distinction, Python `round` (half-even),
//! sorting, slicing and error messages of the Python original are
//! replicated; functions return `Err("ValueError: ...")` /
//! `Err("KeyError: ...")` / `Err("TypeError: ...")` strings whose
//! text matches the Python exception `f"{type}: {msg}"` form for
//! the errors the original raises deliberately.  Differential-
//! tested against the Python original; see the round REPORT.md
//! for exact case counts and declared differences.
//!
//! OVERLAP WITH TEAM1 (declared): `--fuzz-plan` ranks targets by
//! reverse impact, so this module contains the impact subset it
//! needs (`_impact_index` / `_exact_match_index` /
//! `_impact_with_index`, exposed as `impact_subset` without the
//! dimension filter).  Team1 owns graph build + `--impact`; when
//! integrating, prefer team1's impact implementation and delete
//! the subset here if theirs is a drop-in for `impact_subset`.
//! `deviation_report` also brings `_sccs` (Tarjan) with it.
//!
//! NOT converted here: graph build/cache/write, `--impact` CLI
//! wrapper, `--run-fuzz` execution, SCIP, SVG/summary.  The mode
//! wrappers at the bottom replicate only the JSON payload main()
//! prints for each mode; CLI argument handling stays with the
//! `code_atlas` binary.

use crate::json::{dumps, obj, parse as json_parse, s, DumpsOpts, Value};
use crate::py;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};

pub type ModeResult<T> = Result<T, String>;

pub const DIMENSION_KEYS: [&str; 6] = [
    "D1_structure",
    "D2_declared",
    "D3_semantic",
    "D4_proof",
    "D5_duplication",
    "D6_impact",
];

// No default layering order is invented (next32): a project that
// does not declare crate_order has no layering deviation.

// ------------------------------------------------------------ errors

fn err_value(msg: impl Into<String>) -> String {
    format!("ValueError: {}", msg.into())
}
fn err_key(key: &str) -> String {
    format!("KeyError: {}", py::repr_str(key))
}
fn err_type(msg: impl Into<String>) -> String {
    format!("TypeError: {}", msg.into())
}

// ------------------------------------------------------- Value access

fn req<'a>(v: &'a Value, key: &str) -> ModeResult<&'a Value> {
    v.get(key).ok_or_else(|| err_key(key))
}

/// `v.get(key, default)` where `v` must be a dict (Python raises
/// AttributeError on `.get` for non-dicts; modelled as such).
fn get_or<'a>(v: &'a Value, key: &str, default: &'a Value) -> ModeResult<&'a Value> {
    match v {
        Value::Obj(_) => Ok(v.get(key).unwrap_or(default)),
        other => Err(format!(
            "AttributeError: '{}' object has no attribute 'get'",
            other.type_name()
        )),
    }
}

fn as_list(v: &Value) -> ModeResult<&[Value]> {
    v.as_list()
        .ok_or_else(|| err_type(format!("'{}' object is not iterable", v.type_name())))
}

/// Python iteration over a JSON value: list items, string chars,
/// dict keys.  Anything else is not iterable.
fn iter_values(v: &Value) -> ModeResult<Vec<Value>> {
    match v {
        Value::List(items) => Ok(items.clone()),
        Value::Str(text) => Ok(text.chars().map(|c| s(&c.to_string())).collect()),
        Value::Obj(pairs) => Ok(pairs.iter().map(|(k, _)| s(k)).collect()),
        other => Err(err_type(format!(
            "'{}' object is not iterable",
            other.type_name()
        ))),
    }
}

fn as_str(v: &Value) -> ModeResult<&str> {
    v.as_str()
        .ok_or_else(|| err_type(format!("expected str, got {}", v.type_name())))
}

/// Numeric value as f64 with Python bool-is-int semantics.
fn num_f64(v: &Value) -> Option<f64> {
    match v {
        Value::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
        Value::Int(i) => Some(*i as f64),
        Value::Float(f) => Some(*f),
        _ => None,
    }
}

fn is_int_not_bool(v: &Value) -> bool {
    matches!(v, Value::Int(_))
}

/// Python `round(x, ndigits)`: half-even on the exact binary value.
/// Rust's fixed-precision formatting rounds the same way, so format
/// then parse back.  Non-finite values pass through (Python
/// `round(inf, 6) == inf`).
pub fn py_round(x: f64, ndigits: usize) -> f64 {
    if !x.is_finite() {
        return x;
    }
    format!("{x:.ndigits$}").parse::<f64>().unwrap_or(x)
}

/// Python `round(x)` (no ndigits): half-even to an integer.
fn py_round_int(x: f64) -> i64 {
    py_round(x, 0) as i64
}

/// `math.log1p` with Python's domain error.
fn log1p_checked(x: f64) -> ModeResult<f64> {
    if x <= -1.0 {
        return Err(err_value("math domain error"));
    }
    Ok(x.ln_1p())
}

/// Python `seq[:cap]` length, including negative caps.
fn slice_cap_len(len: usize, cap: i64) -> usize {
    if cap >= 0 {
        (cap as usize).min(len)
    } else {
        len.saturating_sub((-cap) as usize)
    }
}

fn slice_cap<T: Clone>(items: &[T], cap: i64) -> Vec<T> {
    items[..slice_cap_len(items.len(), cap)].to_vec()
}

/// Python ordering for the value kinds that can appear as sort keys
/// here (str / int / float / bool / None).  Mixed incomparable
/// kinds raise TypeError, as in Python.
fn py_cmp(a: &Value, b: &Value) -> ModeResult<Ordering> {
    match (a, b) {
        (Value::Str(x), Value::Str(y)) => Ok(x.cmp(y)),
        (Value::Null, Value::Null) => Ok(Ordering::Equal),
        _ => match (num_f64(a), num_f64(b)) {
            (Some(x), Some(y)) => Ok(x.partial_cmp(&y).unwrap_or(Ordering::Equal)),
            _ => Err(err_type(format!(
                "'<' not supported between instances of '{}' and '{}'",
                b.type_name(),
                a.type_name()
            ))),
        },
    }
}

/// Stable sort with a fallible Python-style comparator; the first
/// comparison error (if any) is returned.
fn sort_fallible<T, F: FnMut(&T, &T) -> ModeResult<Ordering>>(
    items: &mut [T],
    mut cmp: F,
) -> ModeResult<()> {
    let mut first_err: Option<String> = None;
    items.sort_by(|a, b| match cmp(a, b) {
        Ok(o) => o,
        Err(e) => {
            if first_err.is_none() {
                first_err = Some(e);
            }
            Ordering::Equal
        }
    });
    match first_err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Python `repr` of a JSON-shaped value (for error messages).
fn py_repr(v: &Value) -> String {
    match v {
        Value::Null => "None".into(),
        Value::Bool(b) => if *b { "True" } else { "False" }.into(),
        Value::Int(i) => i.to_string(),
        Value::Float(f) => crate::json::py_float(*f),
        Value::Str(s) => py::repr_str(s),
        Value::List(items) => {
            let inner: Vec<String> = items.iter().map(py_repr).collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Obj(pairs) => {
            let inner: Vec<String> = pairs
                .iter()
                .map(|(k, val)| format!("{}: {}", py::repr_str(k), py_repr(val)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}

/// Normalize a `nodes` argument: Python accepts a dict (id -> node,
/// insertion order) or a list of nodes in audit/suggestions/fuzz;
/// `deviation_report` takes the dict.  Both shapes are accepted
/// everywhere here (a declared superset for deviation).
fn node_list(nodes: &Value) -> ModeResult<Vec<Value>> {
    match nodes {
        Value::List(items) => Ok(items.clone()),
        Value::Obj(pairs) => {
            // Python dict: duplicate keys keep first position,
            // last value.
            let mut out: Vec<Value> = Vec::new();
            let mut pos: HashMap<&str, usize> = HashMap::new();
            // (hash-indexed: a linear scan is quadratic on the
            // real 43k-node graph)
            for (k, v) in pairs {
                match pos.get(k.as_str()) {
                    Some(&i) => out[i] = v.clone(),
                    None => {
                        pos.insert(k.as_str(), out.len());
                        out.push(v.clone());
                    }
                }
            }
            Ok(out)
        }
        other => Err(err_type(format!(
            "'{}' object is not iterable",
            other.type_name()
        ))),
    }
}

// ------------------------------------------- pattern machinery
// The engine's error-pattern algorithm transferred to code: a
// node's relation fingerprint is its degree-by-dimension vector;
// similarity is Bray-Curtis (magnitude-aware).  A pattern is
// systematic under the engine rule: >= 3 and >= 34% of its cell.

fn degree_map<'a>(node: &'a Value, key: &str) -> ModeResult<Option<&'a [(String, Value)]>> {
    match node.get(key) {
        None => Ok(None),
        Some(Value::Obj(pairs)) => Ok(Some(pairs)),
        Some(other) => Err(format!(
            "AttributeError: '{}' object has no attribute 'get'",
            other.type_name()
        )),
    }
}

fn vector_from_map(map: Option<&[(String, Value)]>) -> Vec<Value> {
    DIMENSION_KEYS
        .iter()
        .map(|dim| {
            map.and_then(|pairs| {
                pairs
                    .iter()
                    .rev()
                    .find(|(k, _)| k == dim)
                    .map(|(_, v)| v.clone())
            })
            .unwrap_or(Value::Int(0))
        })
        .collect()
}

/// Relation fingerprint: degree in each dimension, fixed order.
pub fn pattern_vector(node: &Value) -> ModeResult<Vec<Value>> {
    Ok(vector_from_map(degree_map(node, "degree_by_dimension")?))
}

/// In/out fingerprint per dimension (12 values, fixed order).
/// Synthetic nodes carrying only the undirected vector fall back to
/// it plus zeros.
pub fn directed_pattern_vector(node: &Value) -> ModeResult<Vec<Value>> {
    let degree_in = degree_map(node, "degree_in_by_dimension")?;
    let degree_out = degree_map(node, "degree_out_by_dimension")?;
    let empty = |m: Option<&[(String, Value)]>| m.map(|p| p.is_empty()).unwrap_or(true);
    if empty(degree_in) && empty(degree_out) {
        let mut v = pattern_vector(node)?;
        v.extend(std::iter::repeat_n(Value::Int(0), DIMENSION_KEYS.len()));
        return Ok(v);
    }
    let mut v = vector_from_map(degree_in);
    v.extend(vector_from_map(degree_out));
    Ok(v)
}

/// `1 - sum|a-b| / sum(a+b)`; 1 iff equal, 0 iff disjoint support.
/// Domain: equal-length, finite, non-negative, non-bool entries.
pub fn bray_curtis_similarity(a: &[Value], b: &[Value]) -> ModeResult<f64> {
    if a.len() != b.len() {
        return Err(err_value("bray_curtis_similarity: length mismatch"));
    }
    let mut fa = Vec::with_capacity(a.len());
    let mut fb = Vec::with_capacity(b.len());
    for v in a.iter().chain(b.iter()) {
        match v {
            Value::Bool(_) => return Err(err_value("bray_curtis_similarity: negative/non-finite")),
            Value::Int(i) => {
                if *i < 0 {
                    return Err(err_value("bray_curtis_similarity: negative/non-finite"));
                }
            }
            Value::Float(f) => {
                if !f.is_finite() || *f < 0.0 {
                    return Err(err_value("bray_curtis_similarity: negative/non-finite"));
                }
            }
            other => {
                return Err(err_type(format!(
                    "must be real number, not {}",
                    other.type_name()
                )))
            }
        }
    }
    for v in a {
        fa.push(num_f64(v).unwrap_or(0.0));
    }
    for v in b {
        fb.push(num_f64(v).unwrap_or(0.0));
    }
    Ok(bray_curtis_f64(&fa, &fb))
}

fn bray_curtis_f64(a: &[f64], b: &[f64]) -> f64 {
    // Python: denom = sum(a) + sum(b) (left folds from 0);
    // 1.0 - sum(abs(x - y) for ...) / denom; denom 0 -> 1.0.
    let sum_a: f64 = a.iter().fold(0.0, |acc, x| acc + x);
    let sum_b: f64 = b.iter().fold(0.0, |acc, x| acc + x);
    let denom = sum_a + sum_b;
    if denom == 0.0 {
        return 1.0;
    }
    let num: f64 = a
        .iter()
        .zip(b.iter())
        .fold(0.0, |acc, (x, y)| acc + (x - y).abs());
    1.0 - num / denom
}

/// Files whose relation fingerprint most resembles the query file.
/// `top` is a Value so the Python validation (int, not bool, >= 1)
/// is replicated exactly.
pub fn similar(data: &Value, query: &str, top: &Value) -> ModeResult<Value> {
    if !is_int_not_bool(top) || matches!(top, Value::Int(i) if *i < 1) {
        return Err(err_value("similar top must be an integer >= 1"));
    }
    let top_n = match top {
        Value::Int(i) => *i as usize,
        _ => unreachable!(),
    };
    if query.trim().is_empty() {
        // Python: `not query or not query.strip()`; str.strip uses
        // Python whitespace, Rust trim uses Unicode White_Space.
        // The \x1c-\x1f difference is covered by py_strip below.
        if py_strip(query).is_empty() {
            return Err(err_value("similar query must be non-empty"));
        }
    }
    let nodes = as_list(req(data, "nodes")?)?;
    let mut files: Vec<&Value> = Vec::new();
    for n in nodes {
        if req(n, "kind")?.as_str() == Some("file") {
            files.push(n);
        }
    }
    let q_lower = py::lower(query);
    let mut exact: Vec<&Value> = Vec::new();
    for n in &files {
        let path = as_str(req(n, "path")?)?;
        let name = as_str(req(n, "name")?)?;
        if py::lower(path).ends_with(&format!("/{q_lower}")) || py::lower(name) == q_lower {
            exact.push(n);
        }
    }
    let starts: Vec<&Value> = if !exact.is_empty() {
        exact
    } else {
        let mut sub = Vec::new();
        for n in &files {
            let path = as_str(req(n, "path")?)?;
            if py::lower(path).contains(&q_lower) {
                sub.push(*n);
            }
        }
        sub
    };
    if starts.is_empty() {
        return Err(err_value(format!(
            "similar: no file matches query {}",
            py::repr_str(query)
        )));
    }
    let target = starts[0];
    let vector = directed_pattern_vector(target)?;
    // Log1p per dimension keeps magnitude information without
    // letting one dimension erase the others; both scores are
    // reported, never merged silently.
    let mut log_vector = Vec::with_capacity(vector.len());
    for v in &vector {
        let x = num_f64(v)
            .ok_or_else(|| err_type(format!("must be real number, not {}", v.type_name())))?;
        log_vector.push(log1p_checked(x)?);
    }
    let target_id = req(target, "id")?.clone();
    let mut ranked: Vec<Value> = Vec::new();
    for n in &files {
        if req(n, "id")? == &target_id {
            continue;
        }
        let n_vector = directed_pattern_vector(n)?;
        let mut n_log = Vec::with_capacity(n_vector.len());
        for v in &n_vector {
            let x = num_f64(v)
                .ok_or_else(|| err_type(format!("must be real number, not {}", v.type_name())))?;
            n_log.push(log1p_checked(x)?);
        }
        // Python evaluates the log similarity first, then raw
        // (which rejects bool/negative entries).
        let similarity = py_round(bray_curtis_f64(&log_vector, &n_log), 6);
        let raw = py_round(bray_curtis_similarity(&vector, &n_vector)?, 6);
        let empty = s("");
        let crate_name = get_or(n, "crate", &empty)?.clone();
        ranked.push(obj(vec![
            ("path", req(n, "path")?.clone()),
            ("crate", crate_name),
            ("similarity", Value::Float(similarity)),
            ("raw_similarity", Value::Float(raw)),
            ("pattern_vector", Value::List(n_vector)),
        ]));
    }
    // sorted by (-similarity, path), stable.
    sort_fallible(&mut ranked, |a, b| {
        let sa = num_f64(a.get("similarity").unwrap()).unwrap_or(0.0);
        let sb = num_f64(b.get("similarity").unwrap()).unwrap_or(0.0);
        match sb.partial_cmp(&sa).unwrap_or(Ordering::Equal) {
            Ordering::Equal => py_cmp(a.get("path").unwrap(), b.get("path").unwrap()),
            o => Ok(o),
        }
    })?;
    let mut dimensions: Vec<Value> = DIMENSION_KEYS
        .iter()
        .map(|d| s(&format!("{d}:in")))
        .collect();
    dimensions.extend(DIMENSION_KEYS.iter().map(|d| s(&format!("{d}:out"))));
    let mut out = vec![obj(vec![
        ("query", req(target, "path")?.clone()),
        ("pattern_vector", Value::List(vector)),
        ("dimensions", Value::List(dimensions)),
    ])];
    out.extend(ranked.into_iter().take(top_n));
    Ok(Value::List(out))
}

/// Dominant-relation patterns per crate, engine systematic rule:
/// each Rust file's standout dimension is where its degree most
/// exceeds its crate's median (log ratio + magnitude term); a
/// (crate, dimension) pattern is systematic at >= min_count files
/// and >= min_share of the crate.
pub fn systematic_patterns(
    data: &Value,
    min_count: &Value,
    min_share: &Value,
) -> ModeResult<Value> {
    let share_ok = match min_share {
        Value::Bool(_) => false,
        v => num_f64(v)
            .map(|x| (0.0..=1.0).contains(&x))
            .unwrap_or(false),
    };
    if !is_int_not_bool(min_count) || matches!(min_count, Value::Int(i) if *i < 1) || !share_ok {
        return Err(err_value("systematic_patterns thresholds out of range"));
    }
    let min_count_n = match min_count {
        Value::Int(i) => *i,
        _ => unreachable!(),
    };
    let min_share_f = num_f64(min_share).unwrap_or(0.0);
    let nodes = as_list(req(data, "nodes")?)?;
    // by_crate: insertion-ordered groups, then sorted by crate.
    let mut groups: Vec<(Value, Vec<&Value>)> = Vec::new();
    for node in nodes {
        if req(node, "kind")?.as_str() == Some("file")
            && req(node, "lang")?.as_str() == Some("rust")
        {
            let empty = s("");
            let crate_name = get_or(node, "crate", &empty)?.clone();
            match groups.iter_mut().find(|(k, _)| *k == crate_name) {
                Some((_, files)) => files.push(node),
                None => groups.push((crate_name, vec![node])),
            }
        }
    }
    sort_fallible(&mut groups, |a, b| py_cmp(&a.0, &b.0))?;
    let mut patterns: Vec<Value> = Vec::new();
    for (crate_name, files) in &groups {
        let mut vectors: Vec<Vec<Value>> = Vec::new();
        for node in files {
            vectors.push(pattern_vector(node)?);
        }
        let mut medians: Vec<f64> = Vec::new();
        for dim_idx in 0..DIMENSION_KEYS.len() {
            let mut values: Vec<f64> = Vec::new();
            for v in &vectors {
                values.push(num_f64(&v[dim_idx]).ok_or_else(|| {
                    err_type(format!(
                        "'<' not supported between instances of '{}' and 'int'",
                        v[dim_idx].type_name()
                    ))
                })?);
            }
            values.sort_by(|a, b| a.partial_cmp(b).unwrap_or(Ordering::Equal));
            let mid = values.len() / 2;
            let median = if values.len() % 2 == 1 {
                values[mid]
            } else if !values.is_empty() {
                (values[mid - 1] + values[mid]) / 2.0
            } else {
                0.0
            };
            medians.push(median);
        }
        // Counter of standout dimensions (insertion order kept;
        // most_common order only matters before the final sort,
        // whose keys decide all ties — see REPORT).
        let mut dominant: Vec<(&str, i64)> = Vec::new();
        for vector in &vectors {
            if vector.iter().any(|v| v.truthy()) {
                let mut ratios: Vec<f64> = Vec::new();
                for (i, v) in vector.iter().enumerate() {
                    let x = num_f64(v).ok_or_else(|| {
                        err_type(format!("must be real number, not {}", v.type_name()))
                    })?;
                    ratios.push(
                        log1p_checked(x)? - log1p_checked(medians[i])? + 0.1 * log1p_checked(x)?,
                    );
                }
                let mut best = 0usize;
                for i in 1..ratios.len() {
                    if ratios[i] > ratios[best] {
                        best = i;
                    }
                }
                let dim = DIMENSION_KEYS[best];
                match dominant.iter_mut().find(|(d, _)| *d == dim) {
                    Some((_, c)) => *c += 1,
                    None => dominant.push((dim, 1)),
                }
            }
        }
        // Counter.most_common(): count desc, ties insertion order.
        let mut most_common = dominant.clone();
        most_common.sort_by(|a, b| b.1.cmp(&a.1));
        for (dim, count) in most_common {
            let share = if !files.is_empty() {
                count as f64 / files.len() as f64
            } else {
                0.0
            };
            if count >= min_count_n && share >= min_share_f {
                patterns.push(obj(vec![
                    ("crate", crate_name.clone()),
                    ("dominant_dimension", s(dim)),
                    ("files", Value::Int(count)),
                    ("crate_files", Value::Int(files.len() as i64)),
                    ("share", Value::Float(py_round(share, 6))),
                    ("systematic", Value::Bool(true)),
                ]));
            }
        }
    }
    sort_fallible(&mut patterns, |a, b| {
        let sa = num_f64(a.get("share").unwrap()).unwrap_or(0.0);
        let sb = num_f64(b.get("share").unwrap()).unwrap_or(0.0);
        match sb.partial_cmp(&sa).unwrap_or(Ordering::Equal) {
            Ordering::Equal => match py_cmp(a.get("crate").unwrap(), b.get("crate").unwrap())? {
                Ordering::Equal => py_cmp(
                    a.get("dominant_dimension").unwrap(),
                    b.get("dominant_dimension").unwrap(),
                ),
                o => Ok(o),
            },
            o => Ok(o),
        }
    })?;
    Ok(Value::List(patterns))
}

/// `scale/(scale+deviation)`: 1 iff deviation is 0, decreasing.
pub fn relative_score(deviation: &Value, scale: &Value) -> ModeResult<f64> {
    // Python order: bool check first (short-circuit), then
    // math.isfinite(deviation), then math.isfinite(scale) --
    // a string raises TypeError, a bool the ValueError.
    if matches!(deviation, Value::Bool(_)) || matches!(scale, Value::Bool(_)) {
        return Err(err_value("deviation >= 0 and scale > 0 required"));
    }
    let finite = |v: &Value| -> ModeResult<Option<f64>> {
        match num_f64(v) {
            Some(x) => Ok(if x.is_finite() { Some(x) } else { None }),
            None => Err(err_type(format!(
                "must be real number, not {}",
                v.type_name()
            ))),
        }
    };
    match (finite(deviation)?, finite(scale)?) {
        (Some(d), Some(sc)) if d >= 0.0 && sc > 0.0 => Ok(sc / (sc + d)),
        _ => Err(err_value("deviation >= 0 and scale > 0 required")),
    }
}

// ------------------------------------- Python text/regex semantics

/// Python `str.isspace` / regex `\s` for str patterns: Unicode
/// whitespace plus \x1c-\x1f (which Rust's White_Space excludes).
fn py_is_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// Python regex `\w` for str patterns: alphanumeric or underscore.
fn py_is_word(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

fn py_strip(text: &str) -> &str {
    text.trim_matches(py_is_space)
}

fn starts_with_at(chars: &[char], pos: usize, word: &str) -> bool {
    let mut i = pos;
    for wc in word.chars() {
        if i >= chars.len() || chars[i] != wc {
            return false;
        }
        i += 1;
    }
    true
}

fn ends_with_before(chars: &[char], pos: usize, word: &str) -> bool {
    let len = word.chars().count();
    pos >= len && starts_with_at(chars, pos - len, word)
}

/// Blank Rust comments/char/string contents, preserving line
/// breaks (exact port of `_strip_rust_comments_and_strings`,
/// including its raw-string and char-literal quirks).
pub fn strip_rust_comments_and_strings(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut out: Vec<char> = Vec::with_capacity(n);
    let mut i = 0usize;
    let blank = |out: &mut Vec<char>, from: usize, to: usize| {
        for &c in &chars[from..to.min(n)] {
            out.push(if c == '\n' { '\n' } else { ' ' });
        }
    };
    while i < n {
        if starts_with_at(&chars, i, "//") {
            let mut end = i;
            while end < n && chars[end] != '\n' {
                end += 1;
            }
            for _ in i..end {
                out.push(' ');
            }
            i = end;
        } else if starts_with_at(&chars, i, "/*") {
            let mut depth = 1usize;
            let mut j = i + 2;
            while j < n && depth > 0 {
                if starts_with_at(&chars, j, "/*") {
                    depth += 1;
                    j += 2;
                } else if starts_with_at(&chars, j, "*/") {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            blank(&mut out, i, j);
            i = j;
        } else if chars[i] == '"'
            || (chars[i] == 'r' && i + 1 < n && (chars[i + 1] == '"' || chars[i + 1] == '#'))
        {
            // String or raw string: blank through its terminator.
            let mut j = i;
            let mut hashes = 0usize;
            if chars[j] == 'r' {
                j += 1;
                while j < n && chars[j] == '#' {
                    hashes += 1;
                    j += 1;
                }
            }
            if j < n && chars[j] == '"' {
                j += 1;
                if hashes > 0 {
                    // endmark = '"' + '#' * hashes
                    let mut end = None;
                    let mut k = j;
                    while k < n {
                        if chars[k] == '"'
                            && (0..hashes).all(|h| k + 1 + h < n && chars[k + 1 + h] == '#')
                        {
                            end = Some(k + 1 + hashes);
                            break;
                        }
                        k += 1;
                    }
                    j = end.unwrap_or(n);
                } else {
                    while j < n {
                        if chars[j] == '\\' {
                            j += 2;
                        } else if chars[j] == '"' {
                            j += 1;
                            break;
                        } else {
                            j += 1;
                        }
                    }
                }
                blank(&mut out, i, j);
                i = j;
            } else {
                out.push(chars[i]);
                i += 1;
            }
        } else if chars[i] == '\''
            && i + 3 < n
            && chars[i + 1] == '\\'
            && chars[i + 3] == '\''
            && chars[i + 2] != '\n'
        {
            // Escape char literal ('\'', '\\', '\n'): blank all 4.
            out.extend([' ', ' ', ' ', ' ']);
            i += 4;
        } else if chars[i] == '\'' && i + 2 < n && chars[i + 2] == '\'' && chars[i + 1] != '\n' {
            out.extend([' ', ' ', ' ']);
            i += 3;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out.into_iter().collect()
}

/// Blank Lean `--` / nested `/- -/` comments and string contents,
/// preserving line breaks (exact port of
/// `_strip_lean_comments_and_strings`).
pub fn strip_lean_comments_and_strings(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut out: Vec<char> = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        if starts_with_at(&chars, i, "--") {
            let mut end = i;
            while end < n && chars[end] != '\n' {
                end += 1;
            }
            for _ in i..end {
                out.push(' ');
            }
            i = end;
        } else if starts_with_at(&chars, i, "/-") {
            let mut depth = 1usize;
            let mut j = i + 2;
            while j < n && depth > 0 {
                if starts_with_at(&chars, j, "/-") {
                    depth += 1;
                    j += 2;
                } else if starts_with_at(&chars, j, "-/") {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            for &c in &chars[i..j] {
                out.push(if c == '\n' { '\n' } else { ' ' });
            }
            i = j;
        } else if chars[i] == '"' {
            let mut j = i + 1;
            while j < n {
                if chars[j] == '\\' {
                    j += 2;
                } else if chars[j] == '"' {
                    j += 1;
                    break;
                } else if chars[j] == '\n' {
                    break;
                } else {
                    j += 1;
                }
            }
            for &c in &chars[i..j.min(n)] {
                out.push(if c == '\n' { '\n' } else { ' ' });
            }
            i = j;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out.into_iter().collect()
}

// Gap-signal regexes, hand-scanned with Python `re` leftmost,
// non-overlapping finditer semantics:
//   _LEAN_GAP   = (?<!\.)(?<!def )(?<!theorem )\bsorry\b
//                 | (?:(?m:^[ \t]*(?:[·|]\s*)?)|(?<=\bby )
//                    |(?<=; )|(?<=<;> ))admit\b(?!\?)
//   _LEAN_AXIOM = ^\s*axiom\s+([A-Za-z_][\w.]*)   (MULTILINE)
//   _RUST_UNSAFE= \bunsafe\s*(\{|fn\b|impl\b|trait\b)
// Greedy \s* / [ \t]* backtracking cannot change these matches:
// the character that must follow (a letter, '{') is never
// whitespace, so the longest whitespace run is the only split
// that can succeed.

fn word_boundary_before(chars: &[char], pos: usize) -> bool {
    // \b before a word char at pos.
    pos == 0 || !py_is_word(chars[pos - 1])
}

fn word_boundary_after(chars: &[char], pos: usize) -> bool {
    // \b after a word char ending at pos.
    pos >= chars.len() || !py_is_word(chars[pos])
}

fn admit_end_ok(chars: &[char], start: usize) -> bool {
    let end = start + 5;
    word_boundary_after(chars, end) && (end >= chars.len() || chars[end] != '?')
}

fn find_lean_gap(chars: &[char]) -> Vec<(usize, usize)> {
    let n = chars.len();
    let mut hits = Vec::new();
    let mut p = 0usize;
    while p < n {
        // Alternative 1: sorry with lookbehind guards.
        if starts_with_at(chars, p, "sorry")
            && word_boundary_before(chars, p)
            && word_boundary_after(chars, p + 5)
            && (p == 0 || chars[p - 1] != '.')
            && !ends_with_before(chars, p, "def ")
            && !ends_with_before(chars, p, "theorem ")
        {
            hits.push((p, p + 5));
            p += 5;
            continue;
        }
        // Alternative 2a: line-start admit, optional bullet.
        let mut matched: Option<(usize, usize)> = None;
        if p == 0 || chars[p - 1] == '\n' {
            let mut q = p;
            while q < n && (chars[q] == ' ' || chars[q] == '\t') {
                q += 1;
            }
            if q < n && (chars[q] == '·' || chars[q] == '|') {
                let mut r = q + 1;
                while r < n && py_is_space(chars[r]) {
                    r += 1;
                }
                if starts_with_at(chars, r, "admit") && admit_end_ok(chars, r) {
                    matched = Some((p, r + 5));
                }
            }
            if matched.is_none() && starts_with_at(chars, q, "admit") && admit_end_ok(chars, q) {
                matched = Some((p, q + 5));
            }
        }
        // Alternative 2b: admit after `by ` / `; ` / `<;> `.
        if matched.is_none()
            && starts_with_at(chars, p, "admit")
            && admit_end_ok(chars, p)
            && ((ends_with_before(chars, p, "by ") && word_boundary_before(chars, p - 3))
                || ends_with_before(chars, p, "; ")
                || ends_with_before(chars, p, "<;> "))
        {
            matched = Some((p, p + 5));
        }
        match matched {
            Some((start, end)) => {
                hits.push((start, end));
                p = end;
            }
            None => p += 1,
        }
    }
    hits
}

fn find_lean_axiom(chars: &[char]) -> Vec<(usize, usize)> {
    let n = chars.len();
    let mut hits = Vec::new();
    let mut p = 0usize;
    while p < n {
        let mut matched = None;
        if p == 0 || chars[p - 1] == '\n' {
            // ^\s* : \s includes newlines, so a match may start on
            // an earlier blank line than the axiom itself.
            let mut q = p;
            while q < n && py_is_space(chars[q]) {
                q += 1;
            }
            if starts_with_at(chars, q, "axiom") {
                let r = q + 5;
                let mut t = r;
                while t < n && py_is_space(chars[t]) {
                    t += 1;
                }
                if t > r && t < n && (chars[t].is_ascii_alphabetic() || chars[t] == '_') {
                    let mut u = t + 1;
                    while u < n && (py_is_word(chars[u]) || chars[u] == '.') {
                        u += 1;
                    }
                    matched = Some((p, u));
                }
            }
        }
        match matched {
            Some((start, end)) => {
                hits.push((start, end));
                p = end;
            }
            None => p += 1,
        }
    }
    hits
}

fn find_rust_unsafe(chars: &[char]) -> Vec<(usize, usize)> {
    let n = chars.len();
    let mut hits = Vec::new();
    let mut p = 0usize;
    while p < n {
        let mut matched = None;
        if starts_with_at(chars, p, "unsafe") && word_boundary_before(chars, p) {
            let mut q = p + 6;
            while q < n && py_is_space(chars[q]) {
                q += 1;
            }
            if q < n && chars[q] == '{' {
                matched = Some((p, q + 1));
            } else if starts_with_at(chars, q, "fn") && word_boundary_after(chars, q + 2) {
                matched = Some((p, q + 2));
            } else if starts_with_at(chars, q, "impl") && word_boundary_after(chars, q + 4) {
                matched = Some((p, q + 4));
            } else if starts_with_at(chars, q, "trait") && word_boundary_after(chars, q + 5) {
                matched = Some((p, q + 5));
            }
        }
        match matched {
            Some((start, end)) => {
                hits.push((start, end));
                p = end;
            }
            None => p += 1,
        }
    }
    hits
}

/// Textual proof/safety gap signals with paths, capped examples.
/// `file_text` maps relpath -> text (a JSON object).  Precision is
/// textual; counts are exact for the stated patterns over the
/// indexed files.
pub fn gap_signals(file_text: &Value, cap: i64) -> ModeResult<Value> {
    let pairs = match file_text {
        Value::Obj(pairs) => pairs,
        other => {
            return Err(err_type(format!(
                "'{}' object is not iterable",
                other.type_name()
            )))
        }
    };
    // Python dict from JSON: duplicate keys last-wins.
    let mut text_by_rel: Vec<(String, String)> = Vec::new();
    for (rel, text) in pairs {
        let text = as_str(text)?.to_string();
        match text_by_rel.iter_mut().find(|(k, _)| k == rel) {
            Some((_, v)) => *v = text,
            None => text_by_rel.push((rel.clone(), text)),
        }
    }
    let mut sorted_rels: Vec<&str> = text_by_rel.iter().map(|(k, _)| k.as_str()).collect();
    sorted_rels.sort();
    let lookup = |rel: &str| -> &str {
        text_by_rel
            .iter()
            .find(|(k, _)| k == rel)
            .map(|(_, v)| v.as_str())
            .unwrap_or("")
    };
    let mut stripped_cache: HashMap<String, String> = HashMap::new();
    let mut out_pairs: Vec<(String, Value)> = Vec::new();
    for (key, suffix) in [
        ("lean_sorry_admit", ".lean"),
        ("lean_axiom_decl", ".lean"),
        ("rust_unsafe", ".rs"),
    ] {
        let mut hits: Vec<Value> = Vec::new();
        for rel in &sorted_rels {
            if !rel.ends_with(suffix) {
                continue;
            }
            if !stripped_cache.contains_key(*rel) {
                let text = lookup(rel);
                let stripped = if suffix == ".rs" {
                    strip_rust_comments_and_strings(text)
                } else {
                    strip_lean_comments_and_strings(text)
                };
                stripped_cache.insert(rel.to_string(), stripped);
            }
            let text = &stripped_cache[*rel];
            let chars: Vec<char> = text.chars().collect();
            // Prefix newline counts for exact line numbers.
            let mut newline_prefix = vec![0usize; chars.len() + 1];
            for i in 0..chars.len() {
                newline_prefix[i + 1] = newline_prefix[i] + usize::from(chars[i] == '\n');
            }
            let spans = match key {
                "lean_sorry_admit" => find_lean_gap(&chars),
                "lean_axiom_decl" => find_lean_axiom(&chars),
                _ => find_rust_unsafe(&chars),
            };
            for (start, end) in spans {
                let matched_raw: String = chars[start..end].iter().collect();
                let matched = py_strip(&matched_raw);
                let matched_chars = matched.chars().count();
                hits.push(obj(vec![
                    ("path", s(rel)),
                    ("line", Value::Int((newline_prefix[start] + 1) as i64)),
                    ("match", s(&py::char_prefix(matched, 40))),
                    ("match_chars", Value::Int(matched_chars as i64)),
                    ("match_truncated", Value::Bool(matched_chars > 40)),
                ]));
            }
        }
        let files: HashSet<&str> = hits
            .iter()
            .filter_map(|h| h.get("path").and_then(|p| p.as_str()))
            .collect();
        let total = hits.len();
        let examples = slice_cap(&hits, cap);
        out_pairs.push((
            key.to_string(),
            obj(vec![
                ("count", Value::Int(total as i64)),
                ("files", Value::Int(files.len() as i64)),
                ("examples", Value::List(examples)),
                ("examples_shown", Value::Int(cap.min(total as i64))),
                ("examples_total", Value::Int(total as i64)),
                ("examples_cap", Value::Int(cap)),
                ("precision", s("textual-signal")),
            ]),
        ));
    }
    Ok(Value::Obj(out_pairs))
}

// ------------------------------------------------ deviation report

/// Strongly connected components (iterative Tarjan), deterministic
/// order: roots and neighbours in sorted order, components sorted,
/// in discovery order.  Only non-trivial components (size > 1 or a
/// self-loop) are returned, matching `_sccs`.
pub fn sccs(graph: &[(String, Vec<String>)]) -> Vec<Vec<String>> {
    let neighbours_of = |node: &str| -> Vec<String> {
        let mut v: Vec<String> = graph
            .iter()
            .find(|(k, _)| k == node)
            .map(|(_, ns)| ns.clone())
            .unwrap_or_default();
        v.sort();
        v
    };
    let mut roots: Vec<String> = graph.iter().map(|(k, _)| k.clone()).collect();
    roots.sort();
    roots.dedup();
    let mut index: HashMap<String, usize> = HashMap::new();
    let mut low: HashMap<String, usize> = HashMap::new();
    let mut on_stack: HashSet<String> = HashSet::new();
    let mut stack: Vec<String> = Vec::new();
    let mut result: Vec<Vec<String>> = Vec::new();
    let mut counter = 0usize;
    for root in roots {
        if index.contains_key(&root) {
            continue;
        }
        // work: (node, sorted neighbours, next neighbour position)
        let mut work: Vec<(String, Vec<String>, usize)> =
            vec![(root.clone(), neighbours_of(&root), 0)];
        index.insert(root.clone(), counter);
        low.insert(root.clone(), counter);
        counter += 1;
        stack.push(root.clone());
        on_stack.insert(root);
        while let Some((node, neighbours, pos)) = work.last().cloned() {
            let mut descended = false;
            let mut scan = pos;
            while scan < neighbours.len() {
                let nxt = neighbours[scan].clone();
                scan += 1;
                if !index.contains_key(&nxt) {
                    index.insert(nxt.clone(), counter);
                    low.insert(nxt.clone(), counter);
                    counter += 1;
                    stack.push(nxt.clone());
                    on_stack.insert(nxt.clone());
                    if let Some(top) = work.last_mut() {
                        top.2 = scan;
                    }
                    work.push((nxt.clone(), neighbours_of(&nxt), 0));
                    descended = true;
                    break;
                } else if on_stack.contains(&nxt) {
                    let candidate = index[&nxt];
                    let entry = low.get_mut(&node).unwrap();
                    *entry = (*entry).min(candidate);
                }
            }
            if descended {
                continue;
            }
            work.pop();
            if let Some((parent, _, _)) = work.last() {
                let child_low = low[&node];
                let entry = low.get_mut(parent).unwrap();
                *entry = (*entry).min(child_low);
            }
            if low[&node] == index[&node] {
                let mut comp = Vec::new();
                loop {
                    let member = stack.pop().unwrap();
                    on_stack.remove(&member);
                    let done = member == node;
                    comp.push(member);
                    if done {
                        break;
                    }
                }
                let self_loop = neighbours_of(&node).iter().any(|n| n == &node);
                if comp.len() > 1 || self_loop {
                    comp.sort();
                    result.push(comp);
                }
            }
        }
    }
    result
}

/// Distance from the declared architecture: crate layering order,
/// dependency cycles (crate level), Rust files without a proof
/// card.  `cfg` / `gap_signals` may be Null for Python None/{}.
/// Only declared-spec departures count as deviation; missing cards
/// in a project that never declared them and unlinked Lean files
/// are coverage gaps reported beside the score.
pub fn deviation_report(
    nodes: &Value,
    edges: &Value,
    crate_deps: &Value,
    cfg: &Value,
    gap_signals_in: &Value,
) -> ModeResult<Value> {
    let empty_obj = Value::Obj(vec![]);
    let cfg = if cfg.truthy() { cfg } else { &empty_obj };
    let default_order = Value::List(vec![]);
    let declared_order = get_or(cfg, "crate_order", &default_order)?.clone();
    let declared_list = as_list(&declared_order)?;
    // len(set(declared_order)) != len(declared_order)
    {
        let mut seen: Vec<&Value> = Vec::new();
        for item in declared_list {
            if matches!(item, Value::List(_) | Value::Obj(_)) {
                return Err(err_type(format!("unhashable type: '{}'", item.type_name())));
            }
            if !seen.contains(&item) {
                seen.push(item);
            }
        }
        if seen.len() != declared_list.len() {
            return Err(err_value("crate_order entries must be unique"));
        }
    }
    let order: HashMap<String, usize> = declared_list
        .iter()
        .enumerate()
        .filter_map(|(i, v)| v.as_str().map(|name| (name.to_string(), i)))
        .collect();
    // Shipped (normal + build) deps only, deduplicated in order:
    // one (crate, dep) pair is one departure however many shipped
    // kinds declare it.
    let mut shipped: Vec<(String, String)> = Vec::new();
    for item in iter_values(crate_deps)? {
        let parts = iter_values(&item)?;
        if parts.len() < 2 {
            return Err(err_value(format!(
                "not enough values to unpack (expected at least 2, got {})",
                parts.len()
            )));
        }
        let kind_ok = parts.len() == 2
            || matches!(
                parts[2].as_str(),
                Some("normal" | "build" | "target:normal" | "target:build")
            );
        // (c, d, *rest) unpacking: a string item unpacks to its
        // chars and a dict item to its keys, as in Python.
        if kind_ok {
            let pair = (
                as_str(&parts[0])?.to_string(),
                as_str(&parts[1])?.to_string(),
            );
            if !shipped.contains(&pair) {
                shipped.push(pair);
            }
        }
    }
    let mut violations: Vec<Value> = Vec::new();
    for (crate_name, dep) in &shipped {
        if let (Some(&ci), Some(&di)) = (order.get(crate_name), order.get(dep)) {
            if di >= ci {
                violations.push(obj(vec![("crate", s(crate_name)), ("depends_on", s(dep))]));
            }
        }
    }
    let mut graph: Vec<(String, Vec<String>)> = Vec::new();
    for (crate_name, dep) in &shipped {
        for name in [crate_name, dep] {
            if !graph.iter().any(|(k, _)| k == name) {
                graph.push((name.clone(), Vec::new()));
            }
        }
        let entry = graph.iter_mut().find(|(k, _)| k == crate_name).unwrap();
        if !entry.1.contains(dep) {
            entry.1.push(dep.clone());
        }
    }
    let node_items = node_list(nodes)?;
    let edge_items = as_list(edges)?;
    let mut certified: Vec<Value> = Vec::new();
    for e in edge_items {
        if req(e, "type")?.as_str() == Some("certifies_segment") {
            let dst = req(e, "dst")?.clone();
            if !certified.contains(&dst) {
                certified.push(dst);
            }
        }
    }
    let mut uncertified: Vec<String> = Vec::new();
    for n in &node_items {
        if req(n, "kind")?.as_str() == Some("file")
            && req(n, "lang")?.as_str() == Some("rust")
            && !certified.contains(req(n, "id")?)
        {
            uncertified.push(as_str(req(n, "path")?)?.to_string());
        }
    }
    uncertified.sort();
    let mut card_count = 0i64;
    for n in &node_items {
        if req(n, "kind")?.as_str() == Some("proof_card") {
            card_count += 1;
        }
    }
    let null = Value::Null;
    let require_cards_raw = get_or(cfg, "require_proof_cards", &null)?.clone();
    let _ = card_count;
    let require_cards = if require_cards_raw == Value::Null {
        // next32: never invent a proof-card requirement from the
        // mere existence of proof-shaped files.
        Value::Bool(false)
    } else {
        require_cards_raw
    };
    let mut lean_linked: Vec<Value> = Vec::new();
    for e in edge_items {
        if req(e, "dimension")?.as_str() == Some("D4_proof")
            && matches!(
                req(e, "type")?.as_str(),
                Some("proof_card_links" | "declared_proof_link" | "extraction_link_inferred")
            )
        {
            let dst = req(e, "dst")?.clone();
            if !lean_linked.contains(&dst) {
                lean_linked.push(dst);
            }
        }
    }
    let mut lean_unlinked: Vec<String> = Vec::new();
    for n in &node_items {
        if req(n, "kind")?.as_str() == Some("file")
            && req(n, "lang")?.as_str() == Some("lean")
            && !lean_linked.contains(req(n, "id")?)
        {
            lean_unlinked.push(as_str(req(n, "path")?)?.to_string());
        }
    }
    lean_unlinked.sort();
    let cycles = sccs(&graph);
    let deviation_count = violations.len() as i64
        + cycles.len() as i64
        + if require_cards.truthy() {
            uncertified.len() as i64
        } else {
            0
        };
    let gap = if gap_signals_in.truthy() {
        gap_signals_in.clone()
    } else {
        Value::Obj(vec![])
    };
    Ok(obj(vec![
        ("declared_crate_order", declared_order),
        ("proof_cards_required", require_cards),
        (
            "lean_files_without_proof_link",
            Value::List(lean_unlinked.iter().map(|p| s(p)).collect()),
        ),
        ("gap_signals", gap),
        ("layering_violations", Value::List(violations)),
        (
            "crate_dependency_cycles",
            Value::List(
                cycles
                    .iter()
                    .map(|c| Value::List(c.iter().map(|n| s(n)).collect()))
                    .collect(),
            ),
        ),
        (
            "rust_files_without_proof_card",
            Value::List(uncertified.iter().map(|p| s(p)).collect()),
        ),
        ("deviation_count", Value::Int(deviation_count)),
        (
            "relative_score",
            Value::Float(py_round(
                relative_score(&Value::Int(deviation_count), &Value::Float(10.0))?,
                6,
            )),
        ),
    ]))
}

// ------------------------------------------------------- baseline

/// Load `{relpath: sha256}` or `{"files": {relpath: sha256}}`.
/// Returns (path, lowercase hash) pairs in document order.
pub fn load_audit_baseline(path: &str) -> ModeResult<Vec<(String, String)>> {
    let raw = std::fs::read(path).map_err(|e| {
        err_value(format!(
            "audit baseline not readable: {path}: {}",
            py::os_error(&e, Some(path))
        ))
    })?;
    let text = String::from_utf8(raw).map_err(|e| {
        format!(
            "UnicodeDecodeError: 'utf-8' codec can't decode byte \
             in position {}: invalid start byte",
            e.utf8_error().valid_up_to()
        )
    })?;
    let data = json_parse(&text)
        .map_err(|e| err_value(format!("audit baseline is not valid JSON: {path}: {}", e.0)))?;
    if let Value::Obj(_) = data {
        if data.get("files").is_some() {
            let schema = data.get("schema").cloned().unwrap_or(Value::Int(1));
            let schema_is_one = num_f64(&schema) == Some(1.0) && !matches!(schema, Value::Str(_));
            if !schema_is_one {
                return Err(err_value("audit baseline schema must be 1"));
            }
        }
    }
    let files = match &data {
        Value::Obj(_) => data.get("files").cloned().unwrap_or(data.clone()),
        _ => Value::Null,
    };
    let invalid = || err_value("audit baseline must map paths to SHA-256 hashes");
    let pairs = match &files {
        Value::Obj(pairs) => pairs,
        _ => return Err(invalid()),
    };
    // Python dict semantics: duplicate keys last-wins, first
    // position; validation runs on the deduplicated mapping.
    let mut deduped: Vec<(String, Value)> = Vec::new();
    for (k, v) in pairs {
        match deduped.iter_mut().find(|(key, _)| key == k) {
            Some((_, val)) => *val = v.clone(),
            None => deduped.push((k.clone(), v.clone())),
        }
    }
    let mut out = Vec::new();
    for (k, v) in &deduped {
        let hash = match v.as_str() {
            Some(h)
                if h.len() == 64
                    && h.chars().all(|c| c.is_ascii_hexdigit())
                    && !k.is_empty()
                    && !k.starts_with('/')
                    && !k.split('/').any(|part| part == "..") =>
            {
                h.to_lowercase()
            }
            _ => return Err(invalid()),
        };
        out.push((k.clone(), hash));
    }
    Ok(out)
}

/// Current file hashes as a baseline document (explicit write).
pub fn audit_baseline_document(data: &Value) -> ModeResult<Value> {
    let nodes = as_list(req(data, "nodes")?)?;
    let mut files: Vec<(String, Value)> = Vec::new();
    for n in nodes {
        if req(n, "kind")?.as_str() == Some("file") {
            if let Some(sha) = n.get("sha256") {
                if sha.truthy() {
                    let path = as_str(req(n, "path")?)?.to_string();
                    match files.iter_mut().find(|(k, _)| *k == path) {
                        Some((_, v)) => *v = sha.clone(),
                        None => files.push((path, sha.clone())),
                    }
                }
            }
        }
    }
    Ok(obj(vec![
        ("schema", Value::Int(1)),
        ("files", Value::Obj(files)),
    ]))
}

/// The `--write-baseline` payloads main() produces: the file
/// content (`json.dumps(doc, indent=1, sort_keys=True)`, no
/// trailing newline) and the printed line.  Writing the file
/// itself stays with the caller, as in the Python split between
/// document construction and main()'s write.
pub fn baseline_write_payload(data: &Value, path: &str) -> ModeResult<(String, String)> {
    let doc = audit_baseline_document(data)?;
    let files_len = doc
        .get("files")
        .and_then(|f| f.as_obj())
        .map(|o| o.len())
        .unwrap_or(0);
    let content = dumps(
        &doc,
        &DumpsOpts {
            indent: Some(1),
            sort_keys: true,
            ensure_ascii: true,
        },
    );
    let line = dumps(
        &obj(vec![
            ("baseline_written", s(path)),
            ("files", Value::Int(files_len as i64)),
        ]),
        &DumpsOpts {
            indent: None,
            sort_keys: false,
            ensure_ascii: true,
        },
    );
    Ok((content, line))
}

// -------------------------------------------------- security audit

/// (rust_path, lean_path) pairs linked by D4 proof edges, directly
/// or through a proof card.  Returned sorted (Python returns a
/// set; every caller sorts it).  Paths may be None for card edges
/// whose endpoints are missing from the node set, exactly as in
/// Python; sorting such pairs against string pairs is a TypeError
/// there and here.
pub fn linked_rust_lean_pairs(
    nodes: &Value,
    edges: &Value,
) -> ModeResult<Vec<(Option<String>, Option<String>)>> {
    let node_items = node_list(nodes)?;
    // id -> node index.  String ids (the real graph) go through a
    // hash index; a linear scan per node is quadratic on the
    // 43k-node product graph.  Non-string ids keep Python dict
    // equality semantics via the overflow list.
    let mut by_id: HashMap<String, usize> = HashMap::new();
    let mut by_id_other: Vec<(Value, usize)> = Vec::new();
    for (i, n) in node_items.iter().enumerate() {
        match req(n, "id")? {
            Value::Str(id) => {
                by_id.insert(id.clone(), i);
            }
            other => match by_id_other.iter_mut().find(|(k, _)| k == other) {
                Some((_, v)) => *v = i,
                None => by_id_other.push((other.clone(), i)),
            },
        }
    }
    let empty = Value::Obj(vec![]);
    let lookup = |id: &Value| -> &Value {
        let idx = match id {
            Value::Str(s) => by_id.get(s).copied(),
            other => by_id_other
                .iter()
                .find(|(k, _)| k == other)
                .map(|(_, v)| *v),
        };
        idx.map(|i| &node_items[i]).unwrap_or(&empty)
    };
    let opt_path = |node: &Value| -> ModeResult<Option<String>> {
        match node.get("path") {
            None | Some(Value::Null) => Ok(None),
            Some(v) => Ok(Some(as_str(v)?.to_string())),
        }
    };
    let mut pairs: Vec<(Option<String>, Option<String>)> = Vec::new();
    let mut card_segment: Vec<(Option<String>, Option<String>)> = Vec::new();
    let mut card_lean: Vec<(Option<String>, Vec<Option<String>>)> = Vec::new();
    for edge in as_list(edges)? {
        if req(edge, "dimension")?.as_str() != Some("D4_proof") {
            continue;
        }
        let src = lookup(req(edge, "src")?);
        let dst = lookup(req(edge, "dst")?);
        if src.get("lang").and_then(|v| v.as_str()) == Some("rust")
            && dst.get("lang").and_then(|v| v.as_str()) == Some("lean")
        {
            let pair = (
                Some(as_str(req(src, "path")?)?.to_string()),
                Some(as_str(req(dst, "path")?)?.to_string()),
            );
            if !pairs.contains(&pair) {
                pairs.push(pair);
            }
        } else if req(edge, "type")?.as_str() == Some("certifies_segment") {
            let key = opt_path(src)?;
            let val = opt_path(dst)?;
            match card_segment.iter_mut().find(|(k, _)| *k == key) {
                Some((_, v)) => *v = val,
                None => card_segment.push((key, val)),
            }
        } else if req(edge, "type")?.as_str() == Some("proof_card_links") {
            let key = opt_path(src)?;
            let val = opt_path(dst)?;
            match card_lean.iter_mut().find(|(k, _)| *k == key) {
                Some((_, v)) => v.push(val),
                None => card_lean.push((key, vec![val])),
            }
        }
    }
    for (card, segment) in &card_segment {
        if let Some((_, leans)) = card_lean.iter().find(|(k, _)| k == card) {
            for lean_rel in leans {
                let pair = (segment.clone(), lean_rel.clone());
                if !pairs.contains(&pair) {
                    pairs.push(pair);
                }
            }
        }
    }
    sort_pairs(&mut pairs)?;
    Ok(pairs)
}

fn cmp_opt_str(a: &Option<String>, b: &Option<String>) -> ModeResult<Ordering> {
    match (a, b) {
        (Some(x), Some(y)) => Ok(x.cmp(y)),
        (None, None) => Ok(Ordering::Equal),
        (None, Some(_)) => Err(err_type(
            "'<' not supported between instances of 'str' and 'NoneType'",
        )),
        (Some(_), None) => Err(err_type(
            "'<' not supported between instances of 'NoneType' and 'str'",
        )),
    }
}

fn sort_pairs(pairs: &mut [(Option<String>, Option<String>)]) -> ModeResult<()> {
    sort_fallible(pairs, |a, b| match cmp_opt_str(&a.0, &b.0)? {
        Ordering::Equal => cmp_opt_str(&a.1, &b.1),
        o => Ok(o),
    })
}

/// Numeric accumulator with Python int/float promotion, for line
/// denominators that may mix ints and floats in adversarial data.
#[derive(Clone, Copy)]
enum Num {
    Int(i128),
    Float(f64),
}

impl Num {
    fn add(&mut self, v: &Value) -> ModeResult<()> {
        match (*self, v) {
            (Num::Int(acc), Value::Int(i)) => *self = Num::Int(acc + *i as i128),
            (Num::Int(acc), Value::Bool(b)) => *self = Num::Int(acc + i128::from(*b)),
            (_, other) => {
                let x = num_f64(other).ok_or_else(|| {
                    err_type(format!(
                        "unsupported operand type(s) for +: 'int' and '{}'",
                        other.type_name()
                    ))
                })?;
                let acc = match *self {
                    Num::Int(i) => i as f64,
                    Num::Float(f) => f,
                };
                *self = Num::Float(acc + x);
            }
        }
        Ok(())
    }
    fn to_value(self) -> Value {
        match self {
            Num::Int(i) => Value::Int(i as i64),
            Num::Float(f) => Value::Float(f),
        }
    }
    fn truthy(self) -> bool {
        match self {
            Num::Int(i) => i != 0,
            Num::Float(f) => f != 0.0,
        }
    }
    fn as_f64(self) -> f64 {
        match self {
            Num::Int(i) => i as f64,
            Num::Float(f) => f,
        }
    }
}

/// Measured textual signals and hash drift; not a vulnerability
/// audit.  `gap_signals_in` / `baseline` may be None (Null /
/// None) for Python's defaults.
pub fn build_security_audit(
    nodes: &Value,
    edges: &Value,
    gap_signals_in: &Value,
    card_records: &Value,
    baseline: Option<&[(String, String)]>,
) -> ModeResult<Value> {
    let node_items = node_list(nodes)?;
    let mut by_path: Vec<(String, Value)> = Vec::new();
    let mut rust_files: Vec<&Value> = Vec::new();
    let mut lean_files: Vec<&Value> = Vec::new();
    for n in &node_items {
        if req(n, "kind")?.as_str() == Some("file") {
            let path = as_str(req(n, "path")?)?.to_string();
            match by_path.iter_mut().find(|(k, _)| *k == path) {
                Some((_, v)) => *v = n.clone(),
                None => by_path.push((path, n.clone())),
            }
            match req(n, "lang")?.as_str() {
                Some("rust") => rust_files.push(n),
                Some("lean") => lean_files.push(n),
                _ => {}
            }
        }
    }
    let by_path_get =
        |path: &str| -> Option<&Value> { by_path.iter().find(|(k, _)| k == path).map(|(_, v)| v) };
    let records_owned = iter_values(card_records)?;
    let records = &records_owned;
    let mut drifted: Vec<Value> = Vec::new();
    let mut matched_cards = 0i64;
    let mut unchecked_cards: Vec<Value> = Vec::new();
    for record in records.iter() {
        let null = Value::Null;
        let segment = get_or(record, "segment", &null)?.clone();
        let recorded = get_or(record, "recorded_source_sha256", &null)?.clone();
        let segment_path = segment.as_str().map(str::to_string);
        if !segment.truthy()
            || !recorded.truthy()
            || segment_path
                .as_deref()
                .map(|p| by_path_get(p).is_none())
                .unwrap_or(true)
        {
            unchecked_cards.push(req(record, "card")?.clone());
            continue;
        }
        let segment_path = segment_path.unwrap();
        let current = by_path_get(&segment_path)
            .and_then(|n| n.get("sha256"))
            .cloned()
            .unwrap_or(Value::Null);
        if current == recorded {
            matched_cards += 1;
        } else {
            let empty_list = Value::List(vec![]);
            drifted.push(obj(vec![
                ("card", req(record, "card")?.clone()),
                ("segment", s(&segment_path)),
                ("recorded_source_sha256", recorded),
                ("current_source_sha256", current),
                (
                    "lean_files",
                    get_or(record, "lean_files", &empty_list)?.clone(),
                ),
                (
                    "meaning",
                    s("source changed since card classification; \
                       proof correspondence must be re-read, \
                       not assumed stale or valid"),
                ),
            ]));
        }
    }
    let gap_obj;
    let gap = if gap_signals_in.truthy() {
        gap_signals_in
    } else {
        gap_obj = Value::Obj(vec![]);
        &gap_obj
    };
    let signal =
        |key: &str, denominator_files: usize, denominator_lines: Num| -> ModeResult<Value> {
            let empty = Value::Obj(vec![]);
            let raw = get_or(gap, key, &empty)?;
            let zero = Value::Int(0);
            let count = get_or(raw, "count", &zero)?.clone();
            let empty_list = Value::List(vec![]);
            let examples = get_or(raw, "examples", &empty_list)?.clone();
            let example_items = as_list(&examples)?;
            // Python builds a (then unused) Counter over e["path"];
            // the access itself is replicated so malformed examples
            // fail the same way.
            for e in example_items {
                req(e, "path")?;
            }
            let per_1000 = if denominator_lines.truthy() {
                let count_f = num_f64(&count).ok_or_else(|| {
                    err_type(format!(
                        "unsupported operand type(s) for *: 'int' and '{}'",
                        count.type_name()
                    ))
                })?;
                Value::Float(py_round(1000.0 * count_f / denominator_lines.as_f64(), 6))
            } else {
                Value::Null
            };
            let cap_default = Value::Int(25);
            Ok(obj(vec![
                ("count", count.clone()),
                ("files", get_or(raw, "files", &zero)?.clone()),
                ("denominator_files", Value::Int(denominator_files as i64)),
                ("denominator_lines", denominator_lines.to_value()),
                ("per_1000_lines", per_1000),
                ("examples_capped", examples.clone()),
                ("examples_capped_at", Value::Int(example_items.len() as i64)),
                ("examples_shown", Value::Int(example_items.len() as i64)),
                ("examples_total", count),
                (
                    "examples_cap",
                    get_or(raw, "examples_cap", &cap_default)?.clone(),
                ),
                ("precision", s("textual-signal")),
                ("claim", s("review surface only; not a vulnerability")),
            ]))
        };
    let mut rust_lines = Num::Int(0);
    for n in &rust_files {
        let zero = Value::Int(0);
        rust_lines.add(get_or(n, "lines", &zero)?)?;
    }
    let mut lean_lines = Num::Int(0);
    for n in &lean_files {
        let zero = Value::Int(0);
        lean_lines.add(get_or(n, "lines", &zero)?)?;
    }
    let signals = obj(vec![
        (
            "rust_unsafe",
            signal("rust_unsafe", rust_files.len(), rust_lines)?,
        ),
        (
            "lean_sorry_admit",
            signal("lean_sorry_admit", lean_files.len(), lean_lines)?,
        ),
        (
            "lean_axiom_decl",
            signal("lean_axiom_decl", lean_files.len(), lean_lines)?,
        ),
    ]);
    let pairs = linked_rust_lean_pairs(nodes, edges)?;
    let baseline_report = match baseline {
        None => obj(vec![
            ("status", s("not_declared")),
            (
                "meaning",
                s("no hash baseline declared; card-hash drift \
                   above is the only drift measurement"),
            ),
        ]),
        Some(baseline) => {
            let mut current: Vec<(String, Value)> = Vec::new();
            for (path, node) in &by_path {
                if let Some(sha) = node.get("sha256") {
                    if sha.truthy() {
                        current.push((path.clone(), sha.clone()));
                    }
                }
            }
            let baseline_get = |path: &str| -> Option<&str> {
                baseline
                    .iter()
                    .find(|(k, _)| k == path)
                    .map(|(_, v)| v.as_str())
            };
            let mut changed: Vec<String> = Vec::new();
            let mut added: Vec<String> = Vec::new();
            let mut unchanged: Vec<String> = Vec::new();
            for (path, sha) in &current {
                match baseline_get(path) {
                    Some(base) if Value::Str(base.to_string()) == *sha => {
                        unchanged.push(path.clone())
                    }
                    Some(_) => changed.push(path.clone()),
                    None => added.push(path.clone()),
                }
            }
            let mut removed: Vec<String> = baseline
                .iter()
                .map(|(k, _)| k.clone())
                .filter(|k| !current.iter().any(|(p, _)| p == k))
                .collect();
            changed.sort();
            added.sort();
            removed.sort();
            unchanged.sort();
            let pair_rows = |pred: &dyn Fn(&str, &str) -> bool| -> Vec<Value> {
                pairs
                    .iter()
                    .filter(|(r, l)| match (r, l) {
                        (Some(r), Some(l)) => pred(r, l),
                        _ => false,
                    })
                    .map(|(r, l)| {
                        obj(vec![
                            ("rust", s(r.as_deref().unwrap_or(""))),
                            ("lean", s(l.as_deref().unwrap_or(""))),
                        ])
                    })
                    .collect()
            };
            let in_changed = |p: &str| changed.iter().any(|c| c == p);
            let in_unchanged = |p: &str| unchanged.iter().any(|c| c == p);
            obj(vec![
                ("status", s("declared")),
                ("baseline_files", Value::Int(baseline.len() as i64)),
                ("current_files", Value::Int(current.len() as i64)),
                (
                    "changed",
                    Value::List(changed.iter().map(|p| s(p)).collect()),
                ),
                ("added", Value::List(added.iter().map(|p| s(p)).collect())),
                (
                    "removed",
                    Value::List(removed.iter().map(|p| s(p)).collect()),
                ),
                ("unchanged_count", Value::Int(unchanged.len() as i64)),
                ("linked_pairs", Value::Int(pairs.len() as i64)),
                (
                    "code_changed_proof_unchanged",
                    Value::List(pair_rows(&|r, l| in_changed(r) && in_unchanged(l))),
                ),
                (
                    "proof_changed_code_unchanged",
                    Value::List(pair_rows(&|r, l| in_changed(l) && in_unchanged(r))),
                ),
                (
                    "both_changed",
                    Value::List(pair_rows(&|r, l| in_changed(r) && in_changed(l))),
                ),
                (
                    "meaning",
                    s("hash comparison only; a changed file with an \
                       unchanged linked proof is a re-verification \
                       candidate, not proof of invalidity"),
                ),
            ])
        }
    };
    Ok(obj(vec![
        (
            "label",
            s("measured textual signals and hash drift; \
               not a vulnerability audit"),
        ),
        (
            "denominators",
            obj(vec![
                ("rust_files", Value::Int(rust_files.len() as i64)),
                ("rust_lines", rust_lines.to_value()),
                ("lean_files", Value::Int(lean_files.len() as i64)),
                ("lean_lines", lean_lines.to_value()),
                ("proof_cards", Value::Int(records.len() as i64)),
                ("linked_rust_lean_pairs", Value::Int(pairs.len() as i64)),
            ]),
        ),
        ("signals", signals),
        (
            "proof_card_drift",
            obj(vec![
                (
                    "cards_checked",
                    Value::Int(matched_cards + drifted.len() as i64),
                ),
                ("matched", Value::Int(matched_cards)),
                ("drifted_count", Value::Int(drifted.len() as i64)),
                ("drifted", Value::List(drifted)),
                ("unchecked_cards", Value::List(unchecked_cards.clone())),
                ("unchecked_count", Value::Int(unchecked_cards.len() as i64)),
            ]),
        ),
        ("baseline", baseline_report),
    ]))
}

// ------------------------------------------- guarded suggestions
// A suggestion is explicitly unproven.  It lives outside edges,
// deviation, and proof coverage, and may be accepted only through
// the named gates.  Generating a suggestion changes no claim.

const SUGGESTION_GATES: [&str; 5] = [
    "human_or_model_review_of_evidence",
    "lean_build_no_sorryAx_where_lean_claimed",
    "rust_tests_and_equivalence_where_code_claimed",
    "fuzz_or_property_tests_where_edge_cases_claimed",
    "proof_map_and_organization_gates_where_cards_claimed",
];

pub fn build_suggestions(
    nodes: &Value,
    _edges: &Value,
    deviation: &Value,
    security_audit: &Value,
    compression_candidates: &Value,
    cap: i64,
) -> ModeResult<Value> {
    // Python computes node_list and does not use it; the
    // conversion (and its failure on non-iterables) is replicated.
    let _node_items = node_list(nodes)?;
    let mut suggestions: Vec<Value> = Vec::new();
    let mut add = |kind: &str, target: Value, rationale: &str, evidence: Value| {
        suggestions.push(obj(vec![
            ("kind", s(kind)),
            ("target", target),
            ("status", s("unproven_suggestion")),
            ("claimed_as_proven", Value::Bool(false)),
            ("rationale", s(rationale)),
            ("evidence", evidence),
            (
                "acceptance_gates",
                Value::List(SUGGESTION_GATES.iter().map(|g| s(g)).collect()),
            ),
        ]));
    };
    let empty_list = Value::List(vec![]);
    for path in iter_values(get_or(
        deviation,
        "rust_files_without_proof_card",
        &empty_list,
    )?)? {
        add(
            "propose_proof_card",
            path.clone(),
            "Rust file has no certifying proof card in scope; \
             draft one only after reading the segment and naming \
             its correspondence level and gap honestly.",
            obj(vec![("rust_file", path.clone())]),
        );
    }
    for path in iter_values(get_or(
        deviation,
        "lean_files_without_proof_link",
        &empty_list,
    )?)? {
        add(
            "propose_declared_proof_link_review",
            path.clone(),
            "Lean file has no proof link in scope; declare a pair \
             only from extraction/card evidence, never from name \
             resemblance alone.",
            obj(vec![("lean_file", path.clone())]),
        );
    }
    let drift = req(req(security_audit, "proof_card_drift")?, "drifted")?;
    for entry in as_list(drift)? {
        add(
            "reverify_drifted_proof_card",
            req(entry, "segment")?.clone(),
            "Recorded source hash differs from current source; \
             re-read segment and proof before renewing the card.",
            obj(vec![
                ("card", req(entry, "card")?.clone()),
                ("lean_files", req(entry, "lean_files")?.clone()),
            ]),
        );
    }
    let empty_obj = Value::Obj(vec![]);
    let baseline = get_or(security_audit, "baseline", &empty_obj)?;
    for pair in as_list(get_or(
        baseline,
        "code_changed_proof_unchanged",
        &empty_list,
    )?)? {
        add(
            "reverify_changed_code_unchanged_proof",
            req(pair, "rust")?.clone(),
            "Rust hash changed since baseline while linked Lean \
             hash did not; re-run extraction/proof gates.",
            pair.clone(),
        );
    }
    let signal_actions = [
        (
            "rust_unsafe",
            "propose_unsafe_boundary_fuzz_cases",
            "Unsafe review surface: propose boundary/property/fuzz \
             cases for the exact unsafe blocks; count alone does \
             not show a bug.",
        ),
        (
            "lean_sorry_admit",
            "propose_sorry_closure_review",
            "Unfinished-proof signal: propose closing, removing, \
             or explicitly scoping each sorry/admit; context \
             decides whether it is shipped proof or snapshot.",
        ),
        (
            "lean_axiom_decl",
            "propose_axiom_inventory_review",
            "Declared-assumption signal: propose an axiom inventory \
             with scope and justification for each declaration.",
        ),
    ];
    for (key, kind, rationale) in signal_actions {
        let signal = req(req(security_audit, "signals")?, key)?;
        let mut files: Vec<Value> = Vec::new();
        for e in as_list(req(signal, "examples_capped")?)? {
            let path = req(e, "path")?.clone();
            if !files.contains(&path) {
                files.push(path);
            }
        }
        sort_fallible(&mut files, py_cmp)?;
        for path in files {
            add(
                kind,
                path,
                rationale,
                obj(vec![
                    ("signal", s(key)),
                    ("total_count", req(signal, "count")?.clone()),
                    ("total_files", req(signal, "files")?.clone()),
                    (
                        "denominator_files",
                        req(signal, "denominator_files")?.clone(),
                    ),
                ]),
            );
        }
    }
    let candidates = iter_values(compression_candidates)?;
    for candidate in candidates.iter().take(10) {
        let empty_str = s("");
        let null = Value::Null;
        add(
            "propose_gated_compression_review",
            get_or(candidate, "example", &empty_str)?.clone(),
            "Repeated block is a compression candidate only; \
             accept a refactor only through impact, tests, \
             equivalence/fuzz, and Lean spec preservation where a \
             semantic model exists.",
            obj(vec![
                ("count", get_or(candidate, "count", &null)?.clone()),
                (
                    "saved_lines_upper_bound",
                    get_or(candidate, "saved_lines", &null)?.clone(),
                ),
                (
                    "examples",
                    get_or(candidate, "examples", &empty_list)?.clone(),
                ),
            ]),
        );
    }
    // Deterministic priority: drift/reverify first, then cards,
    // links, signals, compression.  Absence beyond the cap is not
    // absence of gaps (deviation/audit stay complete).
    let priority = |kind: &str| -> i64 {
        match kind {
            "reverify_drifted_proof_card" => 0,
            "reverify_changed_code_unchanged_proof" => 1,
            "propose_proof_card" => 2,
            "propose_declared_proof_link_review" => 3,
            _ => 4,
        }
    };
    sort_fallible(&mut suggestions, |a, b| {
        let ka = a.get("kind").and_then(|v| v.as_str()).unwrap_or("");
        let kb = b.get("kind").and_then(|v| v.as_str()).unwrap_or("");
        match priority(ka).cmp(&priority(kb)) {
            Ordering::Equal => match ka.cmp(kb) {
                Ordering::Equal => py_cmp(a.get("target").unwrap(), b.get("target").unwrap()),
                o => Ok(o),
            },
            o => Ok(o),
        }
    })?;
    Ok(Value::List(slice_cap(&suggestions, cap)))
}

// -------------------------------------- impact subset (team1 overlap)
// Reverse reachability needed by build_fuzz_plan: a reached file
// expands to its contained/defined units at the same depth; a
// reached symbol expands to its defining file at the same depth.
// This is `_impact_index` + `_exact_match_index` +
// `_impact_with_index` without the dimension filter.  Team1 owns
// `--impact`; see the module header for the integration note.

struct ImpactIndex {
    nodes: Vec<Value>,
    by_id: HashMap<String, usize>,
    forward_expand: HashMap<String, Vec<String>>,
    defining_file: HashMap<String, Vec<String>>,
    reverse: HashMap<String, Vec<String>>,
    lower: Vec<(String, String, String)>, // id, name.lower, path.lower
    exact: HashMap<String, Vec<String>>,
}

fn impact_index(data_nodes: &[Value], data_edges: &[Value]) -> ModeResult<ImpactIndex> {
    let mut by_id: HashMap<String, usize> = HashMap::new();
    for (i, node) in data_nodes.iter().enumerate() {
        let id = as_str(req(node, "id")?)?.to_string();
        if by_id.contains_key(&id) {
            return Err(err_value(format!(
                "impact: duplicate node id {}; \
                 refusing to guess which node it means",
                py::repr_str(&id)
            )));
        }
        by_id.insert(id, i);
    }
    let mut forward_expand: HashMap<String, Vec<String>> = HashMap::new();
    let mut defining_file: HashMap<String, Vec<String>> = HashMap::new();
    let mut reverse: HashMap<String, Vec<String>> = HashMap::new();
    for edge in data_edges {
        let src = as_str(req(edge, "src")?)?.to_string();
        if !by_id.contains_key(&src) {
            // A dangling edge must not conduct impact through a
            // node that does not exist.  (Python short-circuits:
            // dst is not even read for a dangling src.)
            continue;
        }
        let dst = as_str(req(edge, "dst")?)?.to_string();
        if !by_id.contains_key(&dst) {
            continue;
        }
        reverse.entry(dst.clone()).or_default().push(src.clone());
        let kind = req(edge, "type")?.as_str().unwrap_or("");
        if matches!(kind, "contains" | "defines" | "certifies_segment") {
            forward_expand
                .entry(src.clone())
                .or_default()
                .push(dst.clone());
            if matches!(kind, "contains" | "defines") {
                defining_file.entry(dst).or_default().push(src);
            }
        }
    }
    let mut lower = Vec::new();
    for n in data_nodes {
        let id = as_str(req(n, "id")?)?.to_string();
        req(n, "kind")?;
        let name_lower = py::lower(as_str(req(n, "name")?)?);
        let path_lower = py::lower(as_str(req(n, "path")?)?);
        lower.push((id, name_lower, path_lower));
    }
    let mut exact: HashMap<String, Vec<String>> = HashMap::new();
    for n in data_nodes {
        let id = as_str(req(n, "id")?)?.to_string();
        let name_lower = py::lower(as_str(req(n, "name")?)?);
        exact.entry(name_lower).or_default().push(id.clone());
        if req(n, "kind")?.as_str() == Some("file") {
            let path_lower = py::lower(as_str(req(n, "path")?)?);
            let entry = exact.entry(path_lower.clone()).or_default();
            if !entry.contains(&id) {
                entry.push(id.clone());
            }
            // every "/" suffix, replicating path.endswith("/"+q)
            let parts: Vec<&str> = path_lower.split('/').collect();
            for i in 1..parts.len() {
                let suffix = parts[i..].join("/");
                let entry = exact.entry(suffix).or_default();
                if !entry.contains(&id) {
                    entry.push(id.clone());
                }
            }
        }
    }
    Ok(ImpactIndex {
        nodes: data_nodes.to_vec(),
        by_id,
        forward_expand,
        defining_file,
        reverse,
        lower,
        exact,
    })
}

fn impact_with_index(index: &ImpactIndex, query: &str, depth: i64) -> ModeResult<Vec<Value>> {
    if py_strip(query).is_empty() {
        return Err(err_value("impact query must be non-empty"));
    }
    if depth < 0 {
        return Err(err_value("impact depth must be an integer >= 0"));
    }
    let q = py::lower(query);
    let exact = index.exact.get(&q).cloned().unwrap_or_default();
    let starts: Vec<String> = if !exact.is_empty() {
        exact
    } else {
        index
            .lower
            .iter()
            .filter(|(_, name, path)| format!("{name} {path}").contains(&q))
            .map(|(id, _, _)| id.clone())
            .collect()
    };
    if starts.is_empty() {
        return Err(err_value(format!(
            "impact: no node matches query {}",
            py::repr_str(query)
        )));
    }
    let mut seen: HashMap<String, i64> = HashMap::new();
    fn expand(
        index: &ImpactIndex,
        seen: &mut HashMap<String, i64>,
        unit_ids: &[String],
        dist: i64,
    ) {
        let mut stack: Vec<String> = Vec::new();
        for id in unit_ids {
            if !stack.contains(id) {
                stack.push(id.clone());
            }
        }
        let mut queued: HashSet<String> = stack.iter().cloned().collect();
        while let Some(node) = stack.pop() {
            if let Some(&prev) = seen.get(&node) {
                if prev <= dist {
                    continue;
                }
            }
            seen.insert(node.clone(), dist);
            let kind: Option<String> = index.by_id.get(&node).and_then(|&i| {
                index.nodes[i]
                    .get("kind")
                    .and_then(|v| v.as_str())
                    .map(str::to_string)
            });
            let neighbours: &[String] = if matches!(kind.as_deref(), Some("file" | "proof_card")) {
                index
                    .forward_expand
                    .get(&node)
                    .map(|v| v.as_slice())
                    .unwrap_or(&[])
            } else if kind.is_some() && kind.as_deref() != Some("crate") {
                index
                    .defining_file
                    .get(&node)
                    .map(|v| v.as_slice())
                    .unwrap_or(&[])
            } else {
                &[]
            };
            for nxt in neighbours {
                if !queued.contains(nxt) && !seen.contains_key(nxt) {
                    queued.insert(nxt.clone());
                    stack.push(nxt.clone());
                }
            }
        }
    }
    expand(index, &mut seen, &starts, 0);
    let mut frontier: Vec<String> = seen
        .keys()
        .filter(|n| index.reverse.contains_key(*n))
        .cloned()
        .collect();
    for dist in 1..=depth {
        let mut reached: Vec<String> = Vec::new();
        for node in &frontier {
            if let Some(srcs) = index.reverse.get(node) {
                for nxt in srcs {
                    if !seen.contains_key(nxt) && !reached.contains(nxt) {
                        reached.push(nxt.clone());
                    }
                }
            }
        }
        if reached.is_empty() {
            break;
        }
        let before: HashSet<String> = seen.keys().cloned().collect();
        expand(index, &mut seen, &reached, dist);
        frontier = seen
            .keys()
            .filter(|n| !before.contains(*n) && index.reverse.contains_key(*n))
            .cloned()
            .collect();
    }
    let mut rows: Vec<(i64, String)> = seen.into_iter().map(|(id, dist)| (dist, id)).collect();
    rows.sort();
    let mut out = Vec::new();
    for (dist, id) in rows {
        if let Some(&i) = index.by_id.get(&id) {
            let node = &index.nodes[i];
            let null = Value::Null;
            out.push(obj(vec![
                ("depth", Value::Int(dist)),
                ("id", node.get("id").unwrap_or(&null).clone()),
                ("kind", node.get("kind").unwrap_or(&null).clone()),
                ("name", node.get("name").unwrap_or(&null).clone()),
                ("path", node.get("path").unwrap_or(&null).clone()),
                ("line", node.get("line").unwrap_or(&null).clone()),
            ]));
        }
    }
    Ok(out)
}

/// Reverse-impact rows for `data` (nodes/edges), the subset
/// `build_fuzz_plan` needs.  `depth` is a Value so Python's
/// validation (int, not bool, >= 0) is replicated.
pub fn impact_subset(data: &Value, query: &str, depth: &Value) -> ModeResult<Value> {
    if py_strip(query).is_empty() {
        return Err(err_value("impact query must be non-empty"));
    }
    if !is_int_not_bool(depth) || matches!(depth, Value::Int(i) if *i < 0) {
        return Err(err_value("impact depth must be an integer >= 0"));
    }
    let depth_n = match depth {
        Value::Int(i) => *i,
        _ => unreachable!(),
    };
    let nodes = as_list(req(data, "nodes")?)?;
    let edges = as_list(req(data, "edges")?)?;
    let index = impact_index(nodes, edges)?;
    Ok(Value::List(impact_with_index(&index, query, depth_n)?))
}

// -------------------------------------- guarded fuzz/property layer
// The atlas chooses *where* to attack; existing property/
// adversarial harnesses do the attacking.  A plan is a ranked,
// evidence-carrying proposal (never proof coverage).  Execution
// (--run-fuzz) is not converted here; only the plan and the
// command allowlist check are.

const FUZZ_HARNESS_TOKENS: [&str; 4] = ["proptest", "adversarial", "fuzz", "property"];
const FUZZ_EXCLUDED_TOKENS: [&str; 2] = ["seed_grinding", "k6d"];
const FUZZ_GATES: [&str; 6] = [
    "explicit_run_opt_in",
    "allowlisted_cargo_test_harness_only",
    "no_shell_hard_timeout",
    "result_linked_to_target_and_proof_signals",
    "bounded_pass_is_not_proof",
    "failure_requires_triage_before_any_claim",
];

/// POSIX `Path(path).parts` for the relative paths the atlas uses.
fn path_parts(path: &str) -> Vec<String> {
    let mut parts: Vec<String> = Vec::new();
    let mut rest = path;
    if let Some(stripped) = rest.strip_prefix('/') {
        parts.push("/".to_string());
        rest = stripped.trim_start_matches('/');
    }
    for part in rest.split('/') {
        if !part.is_empty() && part != "." {
            parts.push(part.to_string());
        }
    }
    if parts.is_empty() {
        parts.push(".".to_string());
    }
    parts
}

/// POSIX `Path(path).stem`.
fn path_stem(path: &str) -> String {
    let name = path.rsplit('/').next().unwrap_or(path);
    // Python: stem strips the final suffix; a leading-dot name
    // like ".rs" has no suffix, "..rs" -> ".".
    match name.rfind('.') {
        Some(idx) if idx > 0 => name[..idx].to_string(),
        _ => name.to_string(),
    }
}

/// Discover existing property/adversarial cargo test targets: a
/// `tests/<stem>.rs` whose stem names a property/adversarial/fuzz
/// suite or whose text uses `proptest!`.  Discovery reads text
/// only; nothing is executed.
pub fn fuzz_harnesses(node_list_in: &[Value], file_text: &Value) -> ModeResult<Value> {
    let mut harnesses: Vec<Value> = Vec::new();
    for node in node_list_in {
        if req(node, "kind")?.as_str() != Some("file")
            || req(node, "lang")?.as_str() != Some("rust")
        {
            continue;
        }
        let path = as_str(req(node, "path")?)?.to_string();
        let parts = path_parts(&path);
        if !parts.iter().any(|p| p == "tests") || !path.ends_with(".rs") {
            continue;
        }
        let stem = path_stem(&path);
        if FUZZ_EXCLUDED_TOKENS.iter().any(|tok| stem.contains(tok)) {
            continue;
        }
        let empty = s("");
        let text = if file_text.truthy() {
            get_or(file_text, &path, &empty)?.clone()
        } else {
            empty.clone()
        };
        let text = as_str(&text)?;
        if !(FUZZ_HARNESS_TOKENS.iter().any(|tok| stem.contains(tok)) || text.contains("proptest!"))
        {
            continue;
        }
        let crate_name = get_or(node, "crate", &empty)?.clone();
        if !crate_name.truthy() {
            continue;
        }
        harnesses.push(obj(vec![
            ("path", s(&path)),
            ("crate", crate_name.clone()),
            ("test_target", s(&stem)),
            (
                "command",
                Value::List(vec![
                    s("cargo"),
                    s("test"),
                    s("-p"),
                    crate_name,
                    s("--test"),
                    s(&stem),
                    s("--locked"),
                ]),
            ),
            ("precision", s("discovered-existing-harness")),
        ]));
    }
    sort_fallible(&mut harnesses, |a, b| {
        py_cmp(a.get("path").unwrap(), b.get("path").unwrap())
    })?;
    Ok(Value::List(harnesses))
}

fn stem_tokens(stem: &str) -> HashSet<String> {
    py::lower(stem)
        .split(|c: char| !(c.is_ascii_lowercase() || c.is_ascii_digit()))
        .filter(|t| !t.is_empty())
        .map(str::to_string)
        .collect()
}

fn harness_overlap(path: &str, test_target: &str) -> usize {
    let stem = stem_tokens(&path_stem(path));
    let harness = stem_tokens(test_target);
    stem.intersection(&harness)
        .filter(|t| !FUZZ_HARNESS_TOKENS.contains(&t.as_str()))
        .count()
}

/// Best existing harness for a target, or Null (never invented).
/// A stem-token overlap with the target file is required; generic
/// suite words do not link a target.  Same crate breaks ties.
pub fn harness_for(path: &str, crate_name: &Value, harnesses: &Value) -> ModeResult<Value> {
    let mut best: Option<Value> = None;
    let mut best_key: Option<(bool, usize, String)> = None;
    for harness in as_list(harnesses)? {
        let test_target = as_str(req(harness, "test_target")?)?.to_string();
        let overlap = harness_overlap(path, &test_target);
        if overlap == 0 {
            continue;
        }
        let same_crate = req(harness, "crate")? == crate_name;
        let key = (
            same_crate,
            overlap,
            as_str(req(harness, "path")?)?.to_string(),
        );
        if best_key.as_ref().map(|k| key > *k).unwrap_or(true) {
            best_key = Some(key);
            best = Some(harness.clone());
        }
    }
    Ok(best.unwrap_or(Value::Null))
}

/// Ranked guarded fuzz targets from impact + risk + proof gaps.
/// Score components are shown separately and are a declared triage
/// ordering, not a measured probability of a bug.
pub fn build_fuzz_plan(
    nodes: &Value,
    edges: &Value,
    deviation: &Value,
    security_audit: &Value,
    card_records: &Value,
    file_text: &Value,
    cap: i64,
) -> ModeResult<Value> {
    let node_items = node_list(nodes)?;
    // Python builds by_path (unused later); its path accesses on
    // file nodes are replicated.
    for n in &node_items {
        if req(n, "kind")?.as_str() == Some("file") {
            req(n, "path")?;
        }
    }
    let mut rust_files: Vec<&Value> = Vec::new();
    for n in &node_items {
        if req(n, "kind")?.as_str() == Some("file")
            && req(n, "lang")?.as_str() == Some("rust")
            && !format!("/{}", as_str(req(n, "path")?)?).contains("/tests/")
        {
            rust_files.push(n);
        }
    }
    let harnesses = fuzz_harnesses(&node_items, file_text)?;
    let pairs = linked_rust_lean_pairs(nodes, edges)?;
    let mut lean_by_rust: Vec<(String, Vec<String>)> = Vec::new();
    for (rust_rel, lean_rel) in &pairs {
        if let (Some(r), Some(l)) = (rust_rel, lean_rel) {
            match lean_by_rust.iter_mut().find(|(k, _)| k == r) {
                Some((_, v)) => v.push(l.clone()),
                None => lean_by_rust.push((r.clone(), vec![l.clone()])),
            }
        }
    }
    let mut card_by_segment: Vec<(String, Value)> = Vec::new();
    if card_records.truthy() {
        for record in iter_values(card_records)? {
            let null = Value::Null;
            let segment = get_or(&record, "segment", &null)?;
            if segment.truthy() {
                let key = as_str(segment)?.to_string();
                match card_by_segment.iter_mut().find(|(k, _)| *k == key) {
                    Some((_, v)) => *v = record.clone(),
                    None => card_by_segment.push((key, record.clone())),
                }
            }
        }
    }
    let mut drifted: Vec<(String, Value)> = Vec::new();
    for d in as_list(req(req(security_audit, "proof_card_drift")?, "drifted")?)? {
        let key = as_str(req(d, "segment")?)?.to_string();
        match drifted.iter_mut().find(|(k, _)| *k == key) {
            Some((_, v)) => *v = d.clone(),
            None => drifted.push((key, d.clone())),
        }
    }
    let empty_obj = Value::Obj(vec![]);
    let empty_list = Value::List(vec![]);
    let baseline = get_or(security_audit, "baseline", &empty_obj)?;
    let mut changed_unchanged: Vec<String> = Vec::new();
    for p in as_list(get_or(
        baseline,
        "code_changed_proof_unchanged",
        &empty_list,
    )?)? {
        changed_unchanged.push(as_str(req(p, "rust")?)?.to_string());
    }
    let signals = get_or(security_audit, "signals", &empty_obj)?;
    let signal_paths = |key: &str| -> ModeResult<Vec<(String, i64)>> {
        let empty = Value::Obj(vec![]);
        let signal = get_or(signals, key, &empty)?;
        let examples = get_or(signal, "examples_capped", &empty_list)?;
        let mut counts: Vec<(String, i64)> = Vec::new();
        for e in as_list(examples)? {
            let path = as_str(req(e, "path")?)?.to_string();
            match counts.iter_mut().find(|(k, _)| *k == path) {
                Some((_, c)) => *c += 1,
                None => counts.push((path, 1)),
            }
        }
        Ok(counts)
    };
    let unsafe_by_path = signal_paths("rust_unsafe")?;
    let sorry_by_path = signal_paths("lean_sorry_admit")?;
    let axiom_by_path = signal_paths("lean_axiom_decl")?;
    let count_of = |counts: &[(String, i64)], path: &str| -> i64 {
        counts
            .iter()
            .find(|(k, _)| k == path)
            .map(|(_, c)| *c)
            .unwrap_or(0)
    };
    let mut uncarded: Vec<String> = Vec::new();
    for p in as_list(get_or(
        deviation,
        "rust_files_without_proof_card",
        &empty_list,
    )?)? {
        uncarded.push(as_str(p)?.to_string());
    }
    let edge_items = as_list(edges)?;
    let index = impact_index(&node_items, edge_items)?;
    let mut targets: Vec<Value> = Vec::new();
    for node in &rust_files {
        let path = as_str(req(node, "path")?)?.to_string();
        let rows = impact_with_index(&index, &path, 2)?;
        let mut impact_files: Vec<String> = Vec::new();
        let mut impact_files_depth1: Vec<String> = Vec::new();
        let mut impact_cards: Vec<String> = Vec::new();
        for r in &rows {
            let kind = r.get("kind").and_then(|v| v.as_str()).unwrap_or("");
            let depth = match r.get("depth") {
                Some(Value::Int(i)) => *i,
                _ => 0,
            };
            let row_path = r.get("path").and_then(|v| v.as_str());
            if let Some(row_path) = row_path {
                if kind == "file" && depth > 0 && !impact_files.iter().any(|p| p == row_path) {
                    impact_files.push(row_path.to_string());
                }
                if kind == "file"
                    && depth == 1
                    && !impact_files_depth1.iter().any(|p| p == row_path)
                {
                    impact_files_depth1.push(row_path.to_string());
                }
                if kind == "proof_card" && !impact_cards.iter().any(|p| p == row_path) {
                    impact_cards.push(row_path.to_string());
                }
            }
        }
        impact_files.sort();
        impact_files_depth1.sort();
        impact_cards.sort();
        let linked_lean: Vec<String> = lean_by_rust
            .iter()
            .find(|(k, _)| *k == path)
            .map(|(_, v)| v.clone())
            .unwrap_or_default();
        let record = card_by_segment
            .iter()
            .find(|(k, _)| *k == path)
            .map(|(_, v)| v.clone());
        let mut proof_signals: Vec<Value> = Vec::new();
        if let Some((_, d)) = drifted.iter().find(|(k, _)| *k == path) {
            proof_signals.push(obj(vec![
                ("kind", s("proof_card_hash_drift")),
                ("card", req(d, "card")?.clone()),
                ("lean_files", req(d, "lean_files")?.clone()),
                (
                    "meaning",
                    s("source changed since card classification; \
                       correspondence must be re-read, not assumed \
                       broken or valid"),
                ),
            ]));
        }
        if changed_unchanged.iter().any(|p| p == &path) {
            proof_signals.push(obj(vec![
                ("kind", s("code_changed_proof_unchanged")),
                (
                    "lean_files",
                    Value::List(linked_lean.iter().map(|p| s(p)).collect()),
                ),
                (
                    "meaning",
                    s("re-verification candidate from hash baseline; \
                       not proof of invalidity"),
                ),
            ]));
        }
        for lean_rel in &linked_lean {
            let sorry_count = count_of(&sorry_by_path, lean_rel);
            if sorry_count != 0 {
                proof_signals.push(obj(vec![
                    ("kind", s("linked_lean_sorry_admit_signal")),
                    ("lean_file", s(lean_rel)),
                    ("examples_capped_count", Value::Int(sorry_count)),
                    (
                        "meaning",
                        s("unfinished-proof textual signal in linked \
                           Lean; context decides shipped proof vs \
                           snapshot"),
                    ),
                ]));
            }
            let axiom_count = count_of(&axiom_by_path, lean_rel);
            if axiom_count != 0 {
                proof_signals.push(obj(vec![
                    ("kind", s("linked_lean_axiom_signal")),
                    ("lean_file", s(lean_rel)),
                    ("examples_capped_count", Value::Int(axiom_count)),
                    (
                        "meaning",
                        s("declared-assumption textual signal; scope \
                           must be inventoried, an axiom is not \
                           automatically a flaw"),
                    ),
                ]));
            }
        }
        if uncarded.iter().any(|p| p == &path) {
            proof_signals.push(obj(vec![
                ("kind", s("no_proof_card_in_scope")),
                (
                    "meaning",
                    s("coverage gap: no certifying card names this \
                       segment's correspondence level or gap"),
                ),
            ]));
        } else if let Some(record) = &record {
            let null = Value::Null;
            if !get_or(record, "recorded_source_sha256", &null)?.truthy() {
                proof_signals.push(obj(vec![
                    ("kind", s("proof_card_unchecked_no_source_hash")),
                    ("card", req(record, "card")?.clone()),
                    (
                        "meaning",
                        s("card exists but drift cannot be checked \
                           without a recorded source hash"),
                    ),
                ]));
            }
        }
        if linked_lean.is_empty() {
            proof_signals.push(obj(vec![
                ("kind", s("no_linked_lean_file")),
                (
                    "meaning",
                    s("coverage gap: no declared/stem/inferred Lean \
                       link for this segment"),
                ),
            ]));
        }
        let unsafe_count = count_of(&unsafe_by_path, &path);
        // Input surface: distinct-token presence only; a triage
        // signal, not proof of reachability from untrusted input.
        let empty = s("");
        let text = if file_text.truthy() {
            get_or(file_text, &path, &empty)?.clone()
        } else {
            empty.clone()
        };
        let text_lower = py::lower(as_str(&text)?);
        let input_tokens: Vec<&str> = [
            "parse",
            "decode",
            "from_json",
            "answer",
            "prompt",
            "input",
            "custom",
            "noise",
            "distort",
            "read_",
        ]
        .iter()
        .filter(|tok| text_lower.contains(**tok))
        .copied()
        .collect();
        let crate_name = get_or(node, "crate", &empty)?.clone();
        let harness = harness_for(&path, &crate_name, &harnesses)?;
        let overlap = if harness != Value::Null {
            harness_overlap(&path, as_str(req(&harness, "test_target")?)?)
        } else {
            0
        };
        // Facades/entry points/examples are poor fuzz targets even
        // when their conservative impact closure is huge.
        let stem = path_stem(&path);
        let surface_penalty: i64 = if format!("/{path}").contains("/examples/") {
            -15
        } else if stem == "main" || stem == "lib" {
            -10
        } else {
            0
        };
        let zero = Value::Int(0);
        let lines_value = get_or(node, "lines", &zero)?;
        let lines_f = num_f64(lines_value).ok_or_else(|| {
            err_type(format!(
                "must be real number, not {}",
                lines_value.type_name()
            ))
        })?;
        let lines_term = log1p_checked(lines_f)?;
        if !lines_term.is_finite() {
            return Err(format!(
                "OverflowError: cannot convert float {} to integer",
                if lines_term > 0.0 { "infinity" } else { "NaN" }
            ));
        }
        let impact_component = 24i64.min(py_round_int(
            5.0 * (impact_files_depth1.len() as f64).ln_1p()
                + 2.0 * (impact_files.len() as f64).ln_1p()
                + 2.0 * (impact_cards.len() as f64).ln_1p(),
        ));
        let proof_weakness: i64 = proof_signals
            .iter()
            .map(
                |sig| match sig.get("kind").and_then(|v| v.as_str()).unwrap_or("") {
                    "proof_card_hash_drift" => 35,
                    "code_changed_proof_unchanged" => 30,
                    "linked_lean_sorry_admit_signal" => 30,
                    "linked_lean_axiom_signal" => 15,
                    "no_proof_card_in_scope" => 20,
                    "proof_card_unchecked_no_source_hash" => 10,
                    "no_linked_lean_file" => 5,
                    _ => 0,
                },
            )
            .sum();
        let components = obj(vec![
            ("impact", Value::Int(impact_component)),
            (
                "code_risk",
                Value::Int(30i64.min(15 * unsafe_count) + 10i64.min(lines_term as i64)),
            ),
            (
                "input_surface",
                Value::Int(15i64.min(3 * input_tokens.len() as i64)),
            ),
            (
                "harness_relevance",
                Value::Int(if overlap > 0 { 10 } else { 0 }),
            ),
            ("surface_penalty", Value::Int(surface_penalty)),
            ("proof_weakness", Value::Int(proof_weakness)),
        ]);
        let priority_score: i64 = components
            .as_obj()
            .unwrap()
            .iter()
            .map(|(_, v)| match v {
                Value::Int(i) => *i,
                _ => 0,
            })
            .sum();
        let mut reasons: Vec<Value> = Vec::new();
        if !impact_files.is_empty() || !impact_cards.is_empty() {
            reasons.push(s(&format!(
                "impact depth2 reaches {} files and {} proof cards",
                impact_files.len(),
                impact_cards.len()
            )));
        }
        if unsafe_count != 0 {
            reasons.push(s(&format!(
                "{unsafe_count} unsafe textual signal(s) \
                 (examples capped; review surface, not a bug)"
            )));
        }
        for sig in &proof_signals {
            reasons.push(sig.get("kind").cloned().unwrap_or(Value::Null));
        }
        if harness == Value::Null {
            reasons.push(s("no existing property/adversarial harness \
                 discovered for this target"));
        }
        let proof_card = match &record {
            Some(record) => req(record, "card")?.clone(),
            None => Value::Null,
        };
        targets.push(obj(vec![
            ("target", s(&path)),
            ("crate", crate_name),
            ("status", s("guarded_fuzz_target_unproven")),
            ("claimed_as_proven", Value::Bool(false)),
            ("priority_score", Value::Int(priority_score)),
            ("score_components", components),
            ("reasons", Value::List(reasons)),
            (
                "impact_files_depth1",
                Value::List(impact_files_depth1.iter().map(|p| s(p)).collect()),
            ),
            (
                "impact_files_depth2",
                Value::List(impact_files.iter().map(|p| s(p)).collect()),
            ),
            (
                "input_surface_tokens",
                Value::List(input_tokens.iter().map(|t| s(t)).collect()),
            ),
            (
                "impact_proof_cards",
                Value::List(impact_cards.iter().map(|p| s(p)).collect()),
            ),
            (
                "linked_lean_files",
                Value::List(linked_lean.iter().map(|p| s(p)).collect()),
            ),
            ("proof_card", proof_card),
            ("proof_weakness_signals", Value::List(proof_signals)),
            ("unsafe_signal_examples_capped", Value::Int(unsafe_count)),
            ("harness", harness.clone()),
            ("runnable", Value::Bool(harness != Value::Null)),
            (
                "acceptance_gates",
                Value::List(FUZZ_GATES.iter().map(|g| s(g)).collect()),
            ),
        ]));
    }
    sort_fallible(&mut targets, |a, b| {
        let sa = match a.get("priority_score") {
            Some(Value::Int(i)) => *i,
            _ => 0,
        };
        let sb = match b.get("priority_score") {
            Some(Value::Int(i)) => *i,
            _ => 0,
        };
        match sb.cmp(&sa) {
            Ordering::Equal => py_cmp(a.get("target").unwrap(), b.get("target").unwrap()),
            o => Ok(o),
        }
    })?;
    let targets_total = targets.len();
    Ok(obj(vec![
        (
            "label",
            s("guarded fuzz/property target plan; ranked triage \
               proposal, not proof coverage and not a bug \
               probability"),
        ),
        (
            "denominator_rust_files",
            Value::Int(rust_files.len() as i64),
        ),
        ("harnesses_discovered", harnesses),
        ("targets", Value::List(slice_cap(&targets, cap))),
        ("targets_total", Value::Int(targets_total as i64)),
        ("cap", Value::Int(cap)),
        (
            "execution",
            s("not_run_by_default; --run-fuzz executes only \
               allowlisted discovered cargo-test harnesses"),
        ),
        (
            "limits",
            Value::List(vec![
                s("score is a declared triage ordering, not measured \
                   bug probability"),
                s("unsafe/sorry/axiom are textual signals with capped \
                   examples; context decides meaning"),
                s("drift/coverage signals do not prove a theorem false"),
                s("a bounded passing run finds no counterexample in \
                   that run; it is not a proof"),
                s("targets without a discovered harness are proposals \
                   only and are never executed by invention"),
            ]),
        ),
    ]))
}

/// Allowlist: `cargo test -p <crate> --test <stem> --locked`.
pub fn validate_fuzz_command(command: &Value) -> ModeResult<Value> {
    let valid_name = |v: &Value| -> bool {
        match v.as_str() {
            Some(name) => {
                let mut chars = name.chars();
                match chars.next() {
                    Some(first) => {
                        first.is_ascii_alphanumeric()
                            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
                    }
                    None => false,
                }
            }
            None => false,
        }
    };
    let ok = match command.as_list() {
        Some(items) if items.len() == 7 => {
            items[0].as_str() == Some("cargo")
                && items[1].as_str() == Some("test")
                && items[2].as_str() == Some("-p")
                && items[4].as_str() == Some("--test")
                && items[6].as_str() == Some("--locked")
                && valid_name(&items[3])
                && valid_name(&items[5])
                && !FUZZ_EXCLUDED_TOKENS.iter().any(|tok| {
                    items[5]
                        .as_str()
                        .map(|stem| stem.contains(tok))
                        .unwrap_or(false)
                })
        }
        _ => false,
    };
    if !ok {
        return Err(err_value(format!(
            "fuzz command not allowlisted: {}",
            py_repr(command)
        )));
    }
    Ok(command.clone())
}

// ------------------------------------------------- mode wrappers
// The JSON payloads main() prints for each mode (indent=1,
// ensure_ascii=False at print time; --write-baseline's printed
// line is ensure_ascii=True, see baseline_write_payload).

/// `--patterns`: systematic patterns beside the deviation report.
pub fn patterns_mode(data: &Value) -> ModeResult<Value> {
    Ok(obj(vec![
        (
            "systematic_patterns",
            systematic_patterns(data, &Value::Int(3), &Value::Float(0.34))?,
        ),
        ("deviation", req(data, "deviation")?.clone()),
    ]))
}

/// `--audit`: the security audit as built.
pub fn audit_mode(data: &Value) -> ModeResult<Value> {
    let empty = Value::Obj(vec![]);
    Ok(obj(vec![(
        "security_audit",
        get_or(data, "security_audit", &empty)?.clone(),
    )]))
}

/// `--baseline PATH`: recompute only the baseline section against
/// the supplied file; card drift/signals stay as built (the drift
/// section is restored from the built audit, exactly as main()
/// does).
pub fn audit_baseline_mode(data: &Value, baseline_path: &str) -> ModeResult<Value> {
    let baseline = load_audit_baseline(baseline_path)?;
    let empty = Value::Obj(vec![]);
    let deviation = req(data, "deviation")?;
    let gap = get_or(deviation, "gap_signals", &empty)?.clone();
    let mut audit = build_security_audit(
        req(data, "nodes")?,
        req(data, "edges")?,
        &gap,
        &Value::List(vec![]),
        Some(&baseline),
    )?;
    let built_audit = get_or(data, "security_audit", &empty)?;
    let drift = get_or(built_audit, "proof_card_drift", &empty)?.clone();
    if let Value::Obj(pairs) = &mut audit {
        match pairs.iter_mut().find(|(k, _)| k == "proof_card_drift") {
            Some((_, v)) => *v = drift,
            None => pairs.push(("proof_card_drift".to_string(), drift)),
        }
    }
    Ok(obj(vec![("security_audit", audit)]))
}

/// `--suggestions`: guarded unproven suggestions with the warning.
pub fn suggestions_mode(data: &Value) -> ModeResult<Value> {
    let empty = Value::List(vec![]);
    Ok(obj(vec![
        (
            "warning",
            s("unproven suggestions only; not edges, deviation, \
               or proof coverage"),
        ),
        (
            "suggestions_unproven",
            get_or(data, "suggestions_unproven", &empty)?.clone(),
        ),
    ]))
}

/// `--fuzz-plan`: the guarded plan as built (no execution).
pub fn fuzz_plan_mode(data: &Value) -> ModeResult<Value> {
    let empty = Value::Obj(vec![]);
    Ok(obj(vec![(
        "fuzz_plan",
        get_or(data, "fuzz_plan", &empty)?.clone(),
    )]))
}

// ------------------------------------- write/cache/exec dispatch
// next32 team3: the remaining modes live in atlas_write; these
// wrappers are the modes-dispatch surface the code_atlas binary
// calls (bin wiring itself is the coordinator's, see REPORT).

pub use crate::atlas_write::{
    bare_report, build_cached, cargo_binary, fingerprint, run_scip, summary, svg, write_outputs,
};

/// `--run-fuzz` (with or without `--fuzz-plan`): main() prints
/// {"fuzz_plan": plan, "fuzz_run": run_fuzz_plan(...)}.
pub fn fuzz_run_mode(
    data: &Value,
    root: &std::path::Path,
    limit: &Value,
    timeout: &Value,
) -> ModeResult<Value> {
    let empty = Value::Obj(vec![]);
    let plan = get_or(data, "fuzz_plan", &empty)?.clone();
    let run = crate::atlas_write::run_fuzz_plan(&plan, root, limit, timeout)?;
    Ok(obj(vec![("fuzz_plan", plan), ("fuzz_run", run)]))
}

/// `--write` / bare graph-write: write the views, then the
/// report main() prints.  Returns the report text (no trailing
/// newline; the caller println!s it).
pub fn write_mode(
    data: &Value,
    out: &std::path::Path,
    search: Option<&str>,
    impact_rows: Option<&Value>,
) -> ModeResult<String> {
    crate::atlas_write::write_outputs(data, out)?;
    crate::atlas_write::bare_report(data, search, impact_rows)
}
