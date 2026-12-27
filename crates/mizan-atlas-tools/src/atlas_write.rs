//! Atlas write/cache/execution modes (next32, team3): the part of
//! `tools/code_atlas.py` that was still exit-3 in the Rust binary.
//!
//! Converted here, differential-tested against the Python original
//! (see the round REPORT.md for exact counts):
//!
//!   * `svg`        -- 2d / 3d / impact-risk projections.  Python
//!     has NO HTML graph output; the only markup it
//!     writes is these SVGs (`html.escape` is used
//!     for the `<title>` text).  Nothing HTML is
//!     invented here.
//!   * `summary`    -- the small committed summary dict.
//!   * `write_outputs` -- main()'s write block: atlas.json,
//!     line-index.json, summary.json, atlas-{2d,3d,
//!     impact-risk}.svg, byte-for-byte.
//!   * `bare_report` -- main()'s non-query print block (stats,
//!     deviation counts, top compression
//!     candidates, optional in-lines search and
//!     impact rows as Python dict reprs).
//!   * `fingerprint` + `build_cached` -- the fingerprint-checked
//!     JSON graph cache (atlas-graph-cache.json,
//!     compact separators, edges as arrays, lines
//!     omitted), including corrupt-cache rebuild.
//!   * `run_scip`   -- `rust-analyzer scip` execution.
//!   * `run_fuzz_plan` (+ injectable-runner variant) -- guarded
//!     execution of allowlisted cargo-test
//!     harnesses, with timeout kill and linked
//!     results.  `duration_seconds` is wall-clock
//!     and therefore nondeterministic by design;
//!     everything else is deterministic given the
//!     command output.
//!
//! Declared differences from Python (exact, not hidden):
//!   * `fingerprint` hashes the atlas tool's own source bytes.
//!     Python hashes `Path(__file__)` (code_atlas.py wherever it
//!     lives).  This port hashes `<root>/tools/code_atlas.py` when
//!     that file exists (the product layout, byte-identical
//!     fingerprint), and otherwise hashes this module's own source
//!     (`include_str!`), so a foreign root's cache is
//!     self-consistent and invalidates on algorithm change, but
//!     its fingerprint is NOT interchangeable with Python's.
//!     The premise-checker frame likewise reads
//!     `<root>/tools/check_premise_registry.py`, else empty.
//!   * Error strings carry the Python exception type prefix; the
//!     traceback frames are absent, as in the rest of the port.
//!     Deliberate ValueErrors match exactly; incidental errors on
//!     exotic malformed shapes may differ in wording (never a
//!     panic on JSON-shaped input in the tested space).
//!   * Integers are i64 (the crate `json::Value`); Python bigint
//!     arithmetic beyond that (e.g. a saved_lines sum over 2^63)
//!     is approximated in f64.
//!   * Subprocess text is decoded lossy UTF-8; Python `text=True`
//!     uses the locale encoding and can raise on invalid bytes.
//!   * The glob/exclude/resolve helpers below duplicate the
//!     private ones in `atlas_graph` (that file is another team's
//!     surface this round); semantics are copied, not reinvented.
//!   * Config defaults are the Rust ones (next32 generalization:
//!     crate_order=[], require_proof_cards=false, exclude_allow),
//!     which intentionally diverge from Python's defaults; with
//!     the same effective config the fingerprint/cache bytes are
//!     identical, and the product tree (which declares its spec
//!     in code-atlas.toml) fingerprints identically either way.

use crate::atlas_graph::{self, Config, ATLAS_SCHEMA_VERSION};
use crate::globmatch::{fnmatch, glob_files};
use crate::hash::sha256_hex;
use crate::json::{self, dumps, obj, s, DumpsOpts, Value};
use crate::py;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub type WriteResult<T> = Result<T, String>;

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
fn os_err(e: &std::io::Error, path: Option<&str>) -> String {
    let kind = match e.raw_os_error() {
        Some(2) => "FileNotFoundError",
        Some(13) => "PermissionError",
        Some(21) => "IsADirectoryError",
        Some(20) => "NotADirectoryError",
        _ => "OSError",
    };
    format!("{kind}: {}", py::os_error(e, path))
}

// ------------------------------------------------------- Value access

fn req<'a>(v: &'a Value, key: &str) -> WriteResult<&'a Value> {
    // Python v[key]: dict lookup; list/str with a str key is a
    // TypeError; anything else is not subscriptable.
    match v {
        Value::Obj(_) => v.get(key).ok_or_else(|| err_key(key)),
        Value::List(_) => Err(err_type("list indices must be integers or slices, not str")),
        Value::Str(_) => Err(err_type("string indices must be integers")),
        other => Err(err_type(format!(
            "'{}' object is not subscriptable",
            other.type_name()
        ))),
    }
}

fn get_or<'a>(v: &'a Value, key: &str, default: &'a Value) -> WriteResult<&'a Value> {
    match v {
        Value::Obj(_) => Ok(v.get(key).unwrap_or(default)),
        other => Err(format!(
            "AttributeError: '{}' object has no attribute 'get'",
            other.type_name()
        )),
    }
}

/// Python iteration over a JSON value: list items, string chars,
/// dict keys (first-occurrence order, as json.loads dedups).
fn iter_values(v: &Value) -> WriteResult<Vec<Value>> {
    match v {
        Value::List(items) => Ok(items.clone()),
        Value::Str(text) => Ok(text.chars().map(|c| s(&c.to_string())).collect()),
        Value::Obj(pairs) => {
            let mut seen = HashSet::new();
            let mut out = Vec::new();
            for (k, _) in pairs {
                if seen.insert(k.clone()) {
                    out.push(s(k));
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

/// Python dict with duplicate keys collapsed: first position,
/// last value (what json.loads / dict(...) produce).
fn dedup_obj(pairs: &[(String, Value)]) -> Vec<(String, Value)> {
    let mut out: Vec<(String, Value)> = Vec::new();
    let mut pos: HashMap<&str, usize> = HashMap::new();
    for (k, v) in pairs {
        match pos.get(k.as_str()) {
            Some(&i) => out[i].1 = v.clone(),
            None => {
                pos.insert(k.as_str(), out.len());
                out.push((k.clone(), v.clone()));
            }
        }
    }
    out
}

/// Python `d[key] = value` / `{**d, key: value}`: existing key
/// keeps its position, value is replaced.
fn obj_set(pairs: &mut Vec<(String, Value)>, key: &str, value: Value) {
    match pairs.iter_mut().find(|(k, _)| k == key) {
        Some((_, v)) => *v = value,
        None => pairs.push((key.to_string(), value)),
    }
}

fn num_f64(v: &Value) -> Option<f64> {
    match v {
        Value::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
        Value::Int(i) => Some(*i as f64),
        Value::Float(f) => Some(*f),
        _ => None,
    }
}

fn num_req(v: &Value, what: &str) -> WriteResult<f64> {
    num_f64(v).ok_or_else(|| {
        err_type(format!(
            "unsupported operand type(s) for {what}: '{}'",
            v.type_name()
        ))
    })
}

/// Python `repr` of a JSON-shaped value.
pub fn py_repr(v: &Value) -> String {
    match v {
        Value::Null => "None".into(),
        Value::Bool(b) => if *b { "True" } else { "False" }.into(),
        Value::Int(i) => i.to_string(),
        Value::Float(f) => json::py_float(*f),
        Value::Str(text) => py::repr_str(text),
        Value::List(items) => {
            let inner: Vec<String> = items.iter().map(py_repr).collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Obj(pairs) => {
            let inner: Vec<String> = dedup_obj(pairs)
                .iter()
                .map(|(k, val)| format!("{}: {}", py::repr_str(k), py_repr(val)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}

/// Python `str` of a JSON-shaped value (f-string interpolation).
pub fn py_str(v: &Value) -> String {
    match v {
        Value::Str(text) => text.clone(),
        other => py_repr(other),
    }
}

/// Python `html.escape(text)` with quote=True (the default).
fn html_escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#x27;"),
            c => out.push(c),
        }
    }
    out
}

/// Python f"{x:.1f}": fixed one decimal, half-even on the exact
/// binary value (Rust's fixed formatting rounds the same way).
fn fmt1(x: f64) -> String {
    if x.is_nan() {
        return "nan".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "inf".into() } else { "-inf".into() };
    }
    format!("{x:.1}")
}

fn index_int(v: &Value, idx: usize) -> WriteResult<Value> {
    match v {
        Value::List(items) => items
            .get(idx)
            .cloned()
            .ok_or_else(|| "IndexError: list index out of range".to_string()),
        Value::Str(text) => text
            .chars()
            .nth(idx)
            .map(|c| s(&c.to_string()))
            .ok_or_else(|| "IndexError: string index out of range".to_string()),
        Value::Obj(_) => Err(format!("KeyError: {idx}")),
        other => Err(err_type(format!(
            "'{}' object is not subscriptable",
            other.type_name()
        ))),
    }
}

// ------------------------------------------------------------ svg

/// `svg(data, mode)`: 2D / 3D-projection / impact-risk views of
/// file nodes.  Projections lose information by construction.
pub fn svg(data: &Value, mode: &str) -> WriteResult<String> {
    if !matches!(mode, "2d" | "3d" | "impact-risk") {
        return Err(err_value(format!(
            "unknown svg mode: {}",
            py::repr_str(mode)
        )));
    }
    let nodes = iter_values(req(data, "nodes")?)?;
    let mut points: Vec<Value> = Vec::new();
    for node in nodes {
        if req(&node, "kind")?.as_str() == Some("file") {
            points.push(node);
        }
    }
    let mut out: Vec<String> = vec![
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"1200\" \
         height=\"800\" style=\"background:#0b1020\">"
            .to_string(),
        format!(
            "<text x=\"20\" y=\"30\" fill=\"white\" font-size=\"22\">\
             Mizan Code Atlas — {mode} projection</text>"
        ),
    ];
    let mut pos: HashMap<String, (f64, f64)> = HashMap::new();
    for node in &points {
        let feats = req(node, "features")?;
        let (x, y) = if mode == "2d" {
            let xy = req(node, "xy")?;
            (
                60.0 + num_req(&index_int(xy, 0)?, "*")? * 10.8,
                60.0 + num_req(&index_int(xy, 1)?, "*")? * 6.8,
            )
        } else if mode == "3d" {
            let xy = req(node, "xy")?;
            (
                80.0 + num_req(req(node, "crate_index")?, "*")? * 105.0
                    + num_req(&index_int(xy, 0)?, "*")? * 4.0,
                650.0
                    - num_req(req(feats, "size_log_lines")?, "*")? * 95.0
                    - num_req(req(feats, "layer")?, "*")? * 160.0,
            )
        } else {
            // impact-risk: min(feat, cap) with Python semantics
            // (a NaN feat keeps the cap: min(cap, nan) is cap
            // because nan < cap is False).
            let deg = num_req(req(feats, "impact_degree")?, "*")?;
            let risk = num_req(req(feats, "risk_proxy")?, "*")?;
            (
                80.0 + (if deg < 140.0 { deg } else { 140.0 }) * 7.0,
                650.0 - (if risk < 11.0 { risk } else { 11.0 }) * 55.0,
            )
        };
        let id = req(node, "id")?;
        match id {
            Value::Str(id) => {
                pos.insert(id.clone(), (x, y));
            }
            Value::List(_) => return Err(err_type("unhashable type: 'list'")),
            Value::Obj(_) => return Err(err_type("unhashable type: 'dict'")),
            // Non-string hashable ids can never match an edge
            // endpoint lookup below by string; Python would key
            // pos by them and circles would still find them.
            // Keep them under their repr with a marker prefix so
            // they cannot collide with a real string id.
            other => {
                pos.insert(format!("\u{0}{}", py_repr(other)), (x, y));
            }
        }
    }
    let pos_key = |v: &Value| -> WriteResult<Option<String>> {
        match v {
            Value::Str(id) => Ok(Some(id.clone())),
            Value::List(_) => Err(err_type("unhashable type: 'list'")),
            Value::Obj(_) => Err(err_type("unhashable type: 'dict'")),
            other => Ok(Some(format!("\u{0}{}", py_repr(other)))),
        }
    };
    for edge in iter_values(req(data, "edges")?)? {
        let src = pos_key(req(&edge, "src")?)?;
        let dst = pos_key(req(&edge, "dst")?)?;
        if let (Some(src), Some(dst)) = (src, dst) {
            if let (Some(&(x1, y1)), Some(&(x2, y2))) = (pos.get(&src), pos.get(&dst)) {
                out.push(format!(
                    "<line x1=\"{}\" y1=\"{}\" x2=\"{}\" y2=\"{}\" \
                     stroke=\"#446\" stroke-opacity=\".35\"/>",
                    fmt1(x1),
                    fmt1(y1),
                    fmt1(x2),
                    fmt1(y2)
                ));
            }
        }
    }
    for node in &points {
        let key = pos_key(req(node, "id")?)?.unwrap_or_default();
        let (x, y) = pos[&key];
        let lines = req(node, "lines")?;
        let lines_f = num_req(lines, "sqrt")?;
        if lines_f < 0.0 {
            return Err(err_value("math domain error"));
        }
        let r = lines_f.sqrt() / 2.0;
        // max(3, min(16, r))
        let capped = if r < 16.0 { r } else { 16.0 };
        let radius = if capped > 3.0 { capped } else { 3.0 };
        let color = if req(node, "lang")?.as_str() == Some("rust") {
            "#6cf"
        } else {
            "#fc6"
        };
        out.push(format!(
            "<circle cx=\"{}\" cy=\"{}\" r=\"{}\" fill=\"{}\" \
             fill-opacity=\".8\"><title>{} lines={} degree={}</title></circle>",
            fmt1(x),
            fmt1(y),
            fmt1(radius),
            color,
            html_escape(&py_str(req(node, "path")?)),
            py_str(lines),
            py_str(req(node, "degree")?)
        ));
    }
    out.push("</svg>".to_string());
    Ok(out.join("\n"))
}

// ------------------------------------------------------------ summary

/// Python `len(v)` for the shapes summary() measures.
fn py_len(v: &Value) -> WriteResult<usize> {
    match v {
        Value::List(items) => Ok(items.len()),
        Value::Str(text) => Ok(text.chars().count()),
        Value::Obj(pairs) => Ok(dedup_obj(pairs).len()),
        other => Err(err_type(format!(
            "object of type '{}' has no len()",
            other.type_name()
        ))),
    }
}

/// Python `v[:20]`.
fn slice20(v: &Value) -> WriteResult<Value> {
    match v {
        Value::List(items) => Ok(Value::List(items.iter().take(20).cloned().collect())),
        Value::Str(text) => Ok(s(&text.chars().take(20).collect::<String>())),
        other => Err(err_type(format!(
            "'{}' object is not subscriptable",
            other.type_name()
        ))),
    }
}

/// Python `Path(text).name` (POSIX).
fn path_name(text: &str) -> String {
    let trimmed = text.trim_end_matches('/');
    if trimmed.is_empty() {
        return String::new();
    }
    let name = match trimmed.rfind('/') {
        Some(i) => &trimmed[i + 1..],
        None => trimmed,
    };
    if name == "." || name == ".." {
        String::new()
    } else {
        name.to_string()
    }
}

/// `summary(data)`: small committed summary -- stats, deviation,
/// top candidates, every truncation labelled shown/total/cap.
pub fn summary(data: &Value) -> WriteResult<Value> {
    let stats_raw = req(data, "stats")?;
    let mut stats: Vec<(String, Value)> = match stats_raw {
        Value::Obj(pairs) => dedup_obj(pairs),
        other => {
            return Err(err_type(format!(
                "'{}' object is not a mapping",
                other.type_name()
            )))
        }
    };
    // Committed summaries must not embed a machine-local absolute
    // config path; the config identity is its file name here.
    if let Some((_, source)) = stats.iter_mut().find(|(k, _)| k == "config_source") {
        if source.truthy() {
            match source {
                Value::Str(text) => *source = s(&path_name(text)),
                other => {
                    return Err(err_type(format!(
                        "argument should be a str or an os.PathLike object \
                         where __fspath__ returns a str, not '{}'",
                        other.type_name()
                    )))
                }
            }
        }
    }
    let empty_list = Value::List(vec![]);
    let empty_obj = Value::Obj(vec![]);
    let suggestions = get_or(data, "suggestions_unproven", &empty_list)?.clone();
    let fuzz_plan = get_or(data, "fuzz_plan", &empty_obj)?.clone();
    let targets = get_or(&fuzz_plan, "targets", &empty_list)?.clone();
    let candidates = req(data, "compression_candidates")?.clone();
    // Evaluation order matches Python's dict literal: dimensions
    // and deviation are read, then suggestions[:20] (which raises
    // on a None before len() would), then the lengths.
    let dimensions = req(data, "dimensions")?.clone();
    let deviation = req(data, "deviation")?.clone();
    let security_audit = get_or(data, "security_audit", &empty_obj)?.clone();
    let suggestions_shown = slice20(&suggestions)?;
    let suggestions_len = py_len(&suggestions)?;

    let mut fuzz_out: Vec<(String, Value)> = Vec::new();
    if let Value::Obj(pairs) = &fuzz_plan {
        for (k, v) in dedup_obj(pairs) {
            if k != "targets" {
                fuzz_out.push((k, v));
            }
        }
    }
    obj_set(&mut fuzz_out, "targets", slice20(&targets)?);
    let targets_len = py_len(&targets)?;
    obj_set(
        &mut fuzz_out,
        "targets_shown",
        Value::Int(20.min(targets_len) as i64),
    );
    obj_set(
        &mut fuzz_out,
        "targets_in_graph",
        Value::Int(targets_len as i64),
    );
    obj_set(&mut fuzz_out, "targets_summary_cap", Value::Int(20));

    // candidates[:20] raises on a dict/None before the
    // comprehension runs, as in Python.
    let candidates_slice = slice20(&candidates)?;
    let slice_items = iter_values(&candidates_slice)?;
    let mut top_candidates: Vec<Value> = Vec::new();
    for cand in &slice_items {
        let mut row: Vec<(String, Value)> = Vec::new();
        for key in [
            "count",
            "window_lines",
            "example",
            "examples",
            "saved_lines",
        ] {
            // `if k in c`: dict membership; for a list/str the
            // membership test runs and c[k] then raises.
            let present = match cand {
                Value::Obj(_) => cand.get(key).is_some(),
                Value::List(items) => items.iter().any(|i| i.as_str() == Some(key)),
                Value::Str(text) => text.contains(key),
                other => {
                    return Err(err_type(format!(
                        "argument of type '{}' is not iterable",
                        other.type_name()
                    )))
                }
            };
            if present {
                row.push((key.to_string(), req(cand, key)?.clone()));
            }
        }
        top_candidates.push(Value::Obj(row));
    }
    let candidates_len = py_len(&candidates)?;
    let candidate_items = iter_values(&candidates)?;
    // sum(c["saved_lines"] for c in candidates), int-preserving.
    let mut sum_int: i128 = 0;
    let mut sum_float: Option<f64> = None;
    for cand in &candidate_items {
        let saved = req(cand, "saved_lines")?;
        match saved {
            Value::Bool(b) => match &mut sum_float {
                Some(f) => *f += if *b { 1.0 } else { 0.0 },
                None => sum_int += if *b { 1 } else { 0 },
            },
            Value::Int(i) => match &mut sum_float {
                Some(f) => *f += *i as f64,
                None => sum_int += *i as i128,
            },
            Value::Float(f) => {
                let base = sum_float.unwrap_or(sum_int as f64);
                sum_float = Some(base + f);
            }
            other => {
                return Err(err_type(format!(
                    "unsupported operand type(s) for +: 'int' and '{}'",
                    other.type_name()
                )))
            }
        }
    }
    let saved_total = match sum_float {
        Some(f) => Value::Float(f),
        None => match i64::try_from(sum_int) {
            Ok(i) => Value::Int(i),
            Err(_) => Value::Float(sum_int as f64),
        },
    };

    Ok(obj(vec![
        ("stats", Value::Obj(stats)),
        ("dimensions", dimensions),
        ("deviation", deviation),
        ("security_audit", security_audit),
        ("suggestions_unproven", suggestions_shown),
        (
            "suggestions_unproven_shown",
            Value::Int(20.min(suggestions_len) as i64),
        ),
        (
            "suggestions_unproven_total",
            Value::Int(suggestions_len as i64),
        ),
        ("suggestions_unproven_cap", Value::Int(20)),
        ("fuzz_plan", Value::Obj(fuzz_out)),
        ("top_compression_candidates", Value::List(top_candidates)),
        (
            "top_compression_candidates_shown",
            Value::Int(20.min(candidates_len) as i64),
        ),
        (
            "top_compression_candidates_in_graph",
            Value::Int(candidates_len as i64),
        ),
        ("top_compression_candidates_cap", Value::Int(20)),
        ("compression_candidate_saved_lines_top50", saved_total),
    ]))
}

// ------------------------------------------------- compact JSON dump

/// `json.dumps(v, ensure_ascii=False, separators=(",", ":"))` --
/// the cache file form.  (The shared `json::dumps` has no
/// separators option; this is the same escaping, no spaces.)
pub fn dumps_compact(v: &Value) -> String {
    let mut out = String::new();
    write_compact(v, &mut out);
    out
}

fn escape_compact(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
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
}

fn write_compact(v: &Value, out: &mut String) {
    match v {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Int(i) => out.push_str(&i.to_string()),
        Value::Float(f) => out.push_str(&json::py_float(*f)),
        Value::Str(text) => escape_compact(text, out),
        Value::List(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_compact(item, out);
            }
            out.push(']');
        }
        Value::Obj(pairs) => {
            out.push('{');
            for (i, (k, val)) in pairs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                escape_compact(k, out);
                out.push(':');
                write_compact(val, out);
            }
            out.push('}');
        }
    }
}

fn dumps_indent(v: &Value, indent: usize) -> String {
    dumps(
        v,
        &DumpsOpts {
            indent: Some(indent),
            sort_keys: false,
            ensure_ascii: false,
        },
    )
}

// ------------------------------------------------------- write block

fn write_text(path: &Path, text: &str) -> WriteResult<()> {
    std::fs::write(path, text).map_err(|e| os_err(&e, Some(&path.to_string_lossy())))
}

/// main()'s write block, in Python's order: mkdir, atlas.json
/// (graph minus lines, indent=1), line-index.json (default
/// separators), summary.json (indent=1), the three SVGs.
/// No trailing newline is added to any file (write_text of the
/// dumps/svg string exactly).
pub fn write_outputs(data: &Value, out: &Path) -> WriteResult<()> {
    std::fs::create_dir_all(out).map_err(|e| os_err(&e, Some(&out.to_string_lossy())))?;
    let atlas_pairs: Vec<(String, Value)> = match data {
        Value::Obj(pairs) => dedup_obj(pairs)
            .into_iter()
            .filter(|(k, _)| k != "lines")
            .collect(),
        other => {
            return Err(err_type(format!(
                "'{}' object is not iterable",
                other.type_name()
            )))
        }
    };
    write_text(
        &out.join("atlas.json"),
        &dumps_indent(&Value::Obj(atlas_pairs), 1),
    )?;
    let lines = req(data, "lines")?;
    write_text(
        &out.join("line-index.json"),
        &dumps(
            lines,
            &DumpsOpts {
                indent: None,
                sort_keys: false,
                ensure_ascii: false,
            },
        ),
    )?;
    write_text(&out.join("summary.json"), &dumps_indent(&summary(data)?, 1))?;
    for mode in ["2d", "3d", "impact-risk"] {
        write_text(&out.join(format!("atlas-{mode}.svg")), &svg(data, mode)?)?;
    }
    Ok(())
}

/// main()'s non-query print block (bare run and --write runs):
/// stats JSON (indent=2), deviation counts, top compression
/// candidates, then the optional in-lines search and impact rows
/// (Python dict repr, first 100) exactly as main() prints them.
/// `impact_rows` is the already-computed impact() result when an
/// --impact query accompanies the write; None otherwise.
pub fn bare_report(
    data: &Value,
    search: Option<&str>,
    impact_rows: Option<&Value>,
) -> WriteResult<String> {
    let mut lines_out: Vec<String> = Vec::new();
    // main() prints these two with json.dumps(..., indent=2):
    // ensure_ascii defaults to True there (unlike the files).
    let dumps2_ascii = |v: &Value| {
        dumps(
            v,
            &DumpsOpts {
                indent: Some(2),
                sort_keys: false,
                ensure_ascii: true,
            },
        )
    };
    lines_out.push(dumps2_ascii(req(data, "stats")?));
    let deviation = req(data, "deviation")?;
    let mut deviation_counts: Vec<(String, Value)> = Vec::new();
    if let Value::Obj(pairs) = deviation {
        for (k, v) in dedup_obj(pairs) {
            if k == "declared_crate_order" {
                continue;
            }
            let value = match &v {
                Value::List(items) => Value::Int(items.len() as i64),
                other => other.clone(),
            };
            deviation_counts.push((k, value));
        }
    } else {
        return Err(format!(
            "AttributeError: '{}' object has no attribute 'items'",
            deviation.type_name()
        ));
    }
    lines_out.push(format!(
        "deviation: {}",
        dumps2_ascii(&Value::Obj(deviation_counts))
    ));
    lines_out.push("top compression candidates:".to_string());
    for cand in iter_values(req(data, "compression_candidates")?)?
        .iter()
        .take(10)
    {
        // print(cand["count"], cand["example"], cand["text"][:120])
        // evaluates in that order.
        let count = req(cand, "count")?;
        let example = req(cand, "example")?;
        let text = req(cand, "text")?;
        let text120: String = match text {
            Value::Str(t) => t.chars().take(120).collect(),
            other => {
                return Err(err_type(format!(
                    "'{}' object is not subscriptable",
                    other.type_name()
                )))
            }
        };
        lines_out.push(format!("{} {} {}", py_str(count), py_str(example), text120));
    }
    if let Some(query) = search {
        let query = py::lower(query);
        for entry in iter_values(req(data, "lines")?)? {
            let text = req(&entry, "text")?;
            let text_str = match text {
                Value::Str(t) => t.clone(),
                other => {
                    return Err(format!(
                        "AttributeError: '{}' object has no attribute 'lower'",
                        other.type_name()
                    ))
                }
            };
            if py::lower(&text_str).contains(&query) {
                lines_out.push(format!(
                    "{}:{} {} {}",
                    py_str(req(&entry, "path")?),
                    py_str(req(&entry, "line")?),
                    py_str(req(&entry, "id")?),
                    text_str.chars().take(160).collect::<String>()
                ));
            }
        }
    }
    if let Some(rows) = impact_rows {
        for row in iter_values(rows)?.iter().take(100) {
            lines_out.push(py_repr(row));
        }
    }
    Ok(lines_out.join("\n"))
}

// ------------------------------------------- fingerprint and cache
//
// The glob/exclude/resolve helpers in this section duplicate the
// private equivalents in atlas_graph (copied semantics; that file
// is another team's surface this round, declared in the module
// doc).  _glob_files: sorted unique files matching the globs,
// minus excludes; a glob match escaping the root (symlink) is a
// loud error, checked before exclusion, as in Python.

fn py_path_str(text: &str) -> String {
    let absolute = text.starts_with('/');
    let parts: Vec<&str> = text
        .split('/')
        .filter(|p| !p.is_empty() && *p != ".")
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

fn py_join_str(base: &str, rel: &str) -> String {
    if rel.starts_with('/') {
        return py_path_str(rel);
    }
    py_path_str(&format!("{base}/{rel}"))
}

fn resolve_lexical(path: &Path) -> PathBuf {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("/"))
            .join(path)
    };
    let mut prefix = abs.clone();
    let mut rest: Vec<String> = Vec::new();
    loop {
        if prefix.exists() {
            break;
        }
        match prefix.file_name() {
            Some(name) => {
                rest.push(name.to_string_lossy().into_owned());
                prefix.pop();
            }
            None => break,
        }
    }
    let mut out = std::fs::canonicalize(&prefix).unwrap_or(prefix);
    for comp in rest.iter().rev() {
        if comp == ".." {
            out.pop();
        } else if comp != "." {
            out.push(comp);
        }
    }
    out
}

fn excluded(rel: &str, cfg: &Config) -> bool {
    // Mirrors atlas_graph::excluded, including the next32
    // exclude_allow / `!`-negated re-inclusion (allow wins).
    let allowed = cfg.exclude_allow.iter().any(|pat| fnmatch(rel, pat))
        || cfg
            .exclude
            .iter()
            .filter_map(|pat| pat.strip_prefix('!'))
            .any(|pat| fnmatch(rel, pat));
    if allowed {
        return false;
    }
    if rel
        .split('/')
        .any(|part| matches!(part, ".git" | "target" | ".lake" | "node_modules"))
    {
        return true;
    }
    cfg.exclude
        .iter()
        .filter(|pat| !pat.starts_with('!'))
        .any(|pat| fnmatch(rel, pat))
}

fn glob_files_checked(
    root: &Path,
    patterns: &[String],
    cfg: &Config,
) -> WriteResult<Vec<(String, PathBuf)>> {
    if !root.is_dir() {
        return Err(err_value(format!(
            "code-atlas: root is not an existing directory: {}",
            py_path_str(&root.to_string_lossy())
        )));
    }
    let resolved_root = resolve_lexical(root);
    let found = glob_files(root, patterns);
    let mut out = Vec::new();
    for (rel, path) in found {
        let resolved = if path
            .symlink_metadata()
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false)
        {
            resolve_lexical(&path)
        } else {
            let parent = path.parent().unwrap_or(root);
            resolve_lexical(parent).join(path.file_name().unwrap_or_default())
        };
        if !resolved.starts_with(&resolved_root) {
            return Err(err_value(format!(
                "code-atlas: glob matched a file outside the root (symlink?): {}",
                py_join_str(&root.to_string_lossy(), &rel)
            )));
        }
        if !excluded(&rel, cfg) {
            out.push((rel, path));
        }
    }
    Ok(out)
}

/// The config object Python frames: DEFAULT_CONFIG keys (the
/// `_source` key excluded), json.dumps(..., sort_keys=True) with
/// default separators and ensure_ascii=True.
fn config_value(cfg: &Config) -> Value {
    let strs = |v: &[String]| Value::List(v.iter().map(|x| s(x)).collect());
    let mut pairs: Vec<(&str, Value)> = vec![
        ("name", s(&cfg.name)),
        ("rust", strs(&cfg.rust)),
        ("lean", strs(&cfg.lean)),
        ("proof_cards", strs(&cfg.proof_cards)),
        ("exclude", strs(&cfg.exclude)),
    ];
    // next32 exclude_allow: embedded only when non-empty, exactly
    // as atlas_graph's config object, so the fingerprint frame
    // changes iff the effective config does.  Python rejects the
    // key outright; with it empty the frame is Python-identical.
    if !cfg.exclude_allow.is_empty() {
        pairs.push(("exclude_allow", strs(&cfg.exclude_allow)));
    }
    pairs.extend(vec![
        ("crate_order", strs(&cfg.crate_order)),
        (
            "require_proof_cards",
            cfg.require_proof_cards
                .map(Value::Bool)
                .unwrap_or(Value::Null),
        ),
        ("proof_links", s(&cfg.proof_links)),
        ("proof_card_segment", s(&cfg.proof_card_segment)),
        ("proof_link_pairs", strs(&cfg.proof_link_pairs)),
        ("extraction_links", s(&cfg.extraction_links)),
        ("audit_baseline", s(&cfg.audit_baseline)),
        ("suggestions", Value::Bool(cfg.suggestions)),
        ("fuzz_plan", Value::Bool(cfg.fuzz_plan)),
        ("premise_registry", s(&cfg.premise_registry)),
        ("premise_root", s(&cfg.premise_root)),
    ]);
    obj(pairs)
}

/// Bytes framed as the atlas tool's own source (see module doc
/// for the declared foreign-root difference).
fn tool_source_bytes(root: &Path) -> Vec<u8> {
    let candidate = root.join("tools").join("code_atlas.py");
    if let Ok(bytes) = std::fs::read(&candidate) {
        return bytes;
    }
    include_str!("atlas_write.rs").as_bytes().to_vec()
}

fn premise_checker_bytes(root: &Path) -> Vec<u8> {
    let candidate = root.join("tools").join("check_premise_registry.py");
    std::fs::read(&candidate).unwrap_or_default()
}

/// `_fingerprint(root, scip_path, config)`: content hash of every
/// input build() reads, plus the tool itself.  Every field is
/// length-framed (tag and payload), so the framed stream is
/// injective before hashing.
pub fn fingerprint(
    root: &Path,
    scip_path: Option<&str>,
    config: Option<&Value>,
) -> WriteResult<String> {
    let cfg = atlas_graph::load_config(root, config)?;
    let mut stream: Vec<u8> = Vec::new();
    let frame = |stream: &mut Vec<u8>, tag: &str, payload: &[u8]| {
        stream.extend_from_slice(&(tag.len() as u64).to_be_bytes());
        stream.extend_from_slice(tag.as_bytes());
        stream.extend_from_slice(&(payload.len() as u64).to_be_bytes());
        stream.extend_from_slice(payload);
    };
    frame(
        &mut stream,
        "schema",
        ATLAS_SCHEMA_VERSION.to_string().as_bytes(),
    );
    frame(&mut stream, "tool", &tool_source_bytes(root));
    let config_json = dumps(
        &config_value(&cfg),
        &DumpsOpts {
            indent: None,
            sort_keys: true,
            ensure_ascii: true,
        },
    );
    frame(&mut stream, "config", config_json.as_bytes());
    let mut patterns: Vec<String> = Vec::new();
    patterns.extend(cfg.rust.iter().cloned());
    patterns.extend(cfg.lean.iter().cloned());
    patterns.extend(cfg.proof_cards.iter().cloned());
    for extra in [
        "**/Cargo.toml",
        "code-atlas.toml",
        "**/Charon.toml",
        "**/charon.toml",
        "**/hax.toml",
        "**/.hax.toml",
    ] {
        patterns.push(extra.to_string());
    }
    let mut seen: HashSet<String> = HashSet::new();
    for (rel, path) in glob_files_checked(root, &patterns, &cfg)? {
        if !seen.insert(rel.clone()) {
            continue;
        }
        frame(&mut stream, "file-path", rel.as_bytes());
        let bytes = std::fs::read(&path).map_err(|e| os_err(&e, Some(&path.to_string_lossy())))?;
        frame(&mut stream, "file-content", &bytes);
    }
    // Declared side inputs, by content, wherever they live.
    for (key, declared) in [
        ("audit_baseline", &cfg.audit_baseline),
        ("premise_registry", &cfg.premise_registry),
    ] {
        if declared.is_empty() {
            continue;
        }
        let side = if Path::new(declared).is_absolute() {
            PathBuf::from(declared)
        } else {
            root.join(declared)
        };
        frame(&mut stream, &format!("{key}-path"), declared.as_bytes());
        let bytes = if side.exists() {
            std::fs::read(&side).map_err(|e| os_err(&e, Some(&side.to_string_lossy())))?
        } else {
            b"<missing>".to_vec()
        };
        frame(&mut stream, &format!("{key}-content"), &bytes);
    }
    if !cfg.premise_registry.is_empty() {
        frame(&mut stream, "premise-checker", &premise_checker_bytes(root));
        // Files the registry references: hash every referenced
        // existing file.  An unreadable registry changes the
        // fingerprint (exception type framed), never silently.
        let registry_path = if Path::new(&cfg.premise_registry).is_absolute() {
            PathBuf::from(&cfg.premise_registry)
        } else {
            root.join(&cfg.premise_registry)
        };
        let registry: Option<Value> = match read_registry(&registry_path) {
            Ok(value) => Some(value),
            Err(type_name) => {
                frame(
                    &mut stream,
                    "premise-registry-unreadable",
                    type_name.as_bytes(),
                );
                None
            }
        };
        let mut referenced: HashSet<String> = HashSet::new();
        fn collect(value: &Value, out: &mut HashSet<String>) {
            match value {
                Value::Str(text) => {
                    out.insert(text.clone());
                }
                Value::Obj(pairs) => {
                    for (_, v) in pairs {
                        collect(v, out);
                    }
                }
                Value::List(items) => {
                    for v in items {
                        collect(v, out);
                    }
                }
                _ => {}
            }
        }
        if let Some(registry) = &registry {
            collect(registry, &mut referenced);
        }
        let proot = resolve_lexical(&root.join(&cfg.premise_root));
        let mut refs: Vec<&String> = referenced.iter().collect();
        refs.sort();
        for reference in refs {
            if reference.chars().count() > 240 || reference.contains('\n') {
                continue;
            }
            for base in [&proot, &root.to_path_buf()] {
                let candidate = base.join(reference);
                if candidate.is_file() {
                    frame(&mut stream, "premise-ref-path", reference.as_bytes());
                    let bytes = std::fs::read(&candidate)
                        .map_err(|e| os_err(&e, Some(&candidate.to_string_lossy())))?;
                    frame(&mut stream, "premise-ref-content", &bytes);
                    break;
                }
            }
        }
    }
    if let Some(scip) = scip_path {
        if !scip.is_empty() {
            let bytes = std::fs::read(scip).map_err(|e| os_err(&e, Some(scip)))?;
            frame(&mut stream, "scip", &bytes);
        }
    }
    Ok(sha256_hex(&stream))
}

/// Registry read for the fingerprint: Ok(value) or the Python
/// exception type name Python would frame.
fn read_registry(path: &Path) -> Result<Value, String> {
    let raw = std::fs::read(path).map_err(|e| match e.raw_os_error() {
        Some(2) => "FileNotFoundError".to_string(),
        Some(21) => "IsADirectoryError".to_string(),
        Some(13) => "PermissionError".to_string(),
        _ => "OSError".to_string(),
    })?;
    let text = String::from_utf8(raw).map_err(|_| "UnicodeDecodeError".to_string())?;
    let text = text.replace("\r\n", "\n").replace('\r', "\n");
    json::parse(&text).map_err(|_| "JSONDecodeError".to_string())
}

/// Try to serve the graph from the cache file; None means
/// rebuild (missing/corrupt/tampered/stale cache -- never guess,
/// never serve).  Mirrors the Python try/except exactly: any
/// failure in the load path falls through to a rebuild.
fn load_cache(cache: &Path, fingerprint: &str, need_lines: bool) -> Option<Value> {
    let text = std::fs::read_to_string(cache).ok()?;
    let saved = json::parse(&text).ok()?;
    if saved.get("fingerprint")?.as_str() != Some(fingerprint) {
        return None;
    }
    let data = saved.get("data")?;
    if !matches!(data, Value::Obj(_))
        || !matches!(data.get("nodes"), Some(Value::List(_)))
        || !matches!(data.get("edges"), Some(Value::List(_)))
        || !matches!(data.get("stats"), Some(Value::Obj(_)))
        || !matches!(data.get("deviation"), Some(Value::Obj(_)))
    {
        return None;
    }
    let mut pairs = match data {
        Value::Obj(pairs) => dedup_obj(pairs),
        _ => return None,
    };
    // Expand compact edge arrays back to dict form, in place
    // (the "edges" key keeps its position).
    let edges = data.get("edges")?.as_list()?;
    let mut expanded: Vec<Value> = Vec::with_capacity(edges.len());
    for edge in edges {
        let items = edge.as_list()?;
        if items.len() < 5 {
            return None;
        }
        let mut row: Vec<(String, Value)> = vec![
            ("src".into(), items[0].clone()),
            ("dst".into(), items[1].clone()),
            ("dimension".into(), items[2].clone()),
            ("type".into(), items[3].clone()),
            ("precision".into(), items[4].clone()),
        ];
        if items.len() > 5 {
            match &items[5] {
                Value::Obj(extra) => {
                    for (k, v) in dedup_obj(extra) {
                        obj_set(&mut row, &k, v);
                    }
                }
                // **non-dict raises TypeError in Python, caught
                // by the rebuild fallthrough.
                _ => return None,
            }
        }
        expanded.push(Value::Obj(row));
    }
    obj_set(&mut pairs, "edges", Value::List(expanded));
    // data.setdefault("lines", [])
    if !pairs.iter().any(|(k, _)| k == "lines") {
        pairs.push(("lines".into(), Value::List(vec![])));
    }
    let data = Value::Obj(pairs);
    // A cache whose fingerprint field matches but whose graph is
    // corrupt/tampered must rebuild, never serve.
    atlas_graph::validate_graph(&data).ok()?;
    let lines_truthy = data.get("lines").map(|l| l.truthy()).unwrap_or(false);
    if !need_lines || lines_truthy {
        return Some(data);
    }
    None
}

/// `build_cached(root, scip_path, out, need_lines, config)`:
/// build() with a regenerable JSON cache in the output dir.
/// The cache is JSON, never pickle; edges are stored as compact
/// arrays and the line index omitted; a caller that needs lines
/// rebuilds instead of reading a partial cache as complete.
/// Cache-write OSErrors are swallowed (the graph is returned).
pub fn build_cached(
    root: &Path,
    scip_path: Option<&str>,
    out: &Path,
    need_lines: bool,
    config: Option<&Value>,
) -> WriteResult<Value> {
    let cache = out.join("atlas-graph-cache.json");
    let fingerprint = fingerprint(root, scip_path, config)?;
    if cache.exists() {
        if let Some(data) = load_cache(&cache, &fingerprint, need_lines) {
            return Ok(data);
        }
    }
    let data = atlas_graph::build(root, scip_path, config)?;
    // Store: swallow OSError only, as Python does (a KeyError
    // from a malformed edge would propagate there and here).
    match store_cache(&cache, out, &fingerprint, &data) {
        Ok(()) => {}
        Err(e)
            if e.starts_with("OSError:")
                || e.starts_with("FileNotFoundError:")
                || e.starts_with("PermissionError:")
                || e.starts_with("IsADirectoryError:")
                || e.starts_with("NotADirectoryError:") => {}
        Err(e) => return Err(e),
    }
    Ok(data)
}

fn store_cache(cache: &Path, out: &Path, fingerprint: &str, data: &Value) -> WriteResult<()> {
    std::fs::create_dir_all(out).map_err(|e| os_err(&e, Some(&out.to_string_lossy())))?;
    let mut stored: Vec<(String, Value)> = match data {
        Value::Obj(pairs) => dedup_obj(pairs),
        _ => Vec::new(),
    };
    obj_set(&mut stored, "lines", Value::List(vec![]));
    let edges = data
        .get("edges")
        .and_then(|e| e.as_list())
        .map(|l| l.to_vec())
        .unwrap_or_default();
    let mut compact_edges: Vec<Value> = Vec::with_capacity(edges.len());
    for edge in &edges {
        let mut extra: Vec<(String, Value)> = Vec::new();
        if let Value::Obj(pairs) = edge {
            for (k, v) in dedup_obj(pairs) {
                if !matches!(
                    k.as_str(),
                    "src" | "dst" | "dimension" | "type" | "precision"
                ) {
                    extra.push((k, v));
                }
            }
        }
        compact_edges.push(Value::List(vec![
            req(edge, "src")?.clone(),
            req(edge, "dst")?.clone(),
            req(edge, "dimension")?.clone(),
            req(edge, "type")?.clone(),
            req(edge, "precision")?.clone(),
            Value::Obj(extra),
        ]));
    }
    obj_set(&mut stored, "edges", Value::List(compact_edges));
    let payload = obj(vec![
        ("fingerprint", s(fingerprint)),
        ("data", Value::Obj(stored)),
    ]);
    write_text(cache, &dumps_compact(&payload))
}

// ------------------------------------------------------------ SCIP

/// `run_scip(root, out_path)`: invoke rust-analyzer to emit a
/// compiler-accurate SCIP index; returns its stderr.  A missing
/// rust-analyzer is Python's uncaught FileNotFoundError; a
/// nonzero exit (or no output file) is the RuntimeError with the
/// last 2000 chars of stderr.
pub fn run_scip(root: &Path, out_path: &Path) -> WriteResult<String> {
    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)
                .map_err(|e| os_err(&e, Some(&parent.to_string_lossy())))?;
        }
    }
    let output = Command::new("rust-analyzer")
        .arg("scip")
        .arg(root)
        .arg("--output")
        .arg(out_path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| {
            if e.kind() == std::io::ErrorKind::NotFound {
                "FileNotFoundError: [Errno 2] No such file or directory: \
                 'rust-analyzer'"
                    .to_string()
            } else {
                os_err(&e, Some("rust-analyzer"))
            }
        })?;
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let code = exit_code(&output.status);
    if code != 0 || !out_path.exists() {
        let tail: String = stderr
            .chars()
            .skip(stderr.chars().count().saturating_sub(2000))
            .collect();
        return Err(format!(
            "RuntimeError: rust-analyzer scip failed (exit {code}): {tail}"
        ));
    }
    Ok(stderr)
}

fn exit_code(status: &std::process::ExitStatus) -> i64 {
    if let Some(code) = status.code() {
        return code as i64;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return -(signal as i64);
        }
    }
    -1
}

// ------------------------------------------------------- fuzz execution

/// `_cargo_binary(root)`: PATH first, then the two declared
/// fallbacks (root's parent .cargo, ~/workspace/.cargo).
pub fn cargo_binary(root: &Path) -> Option<String> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("cargo");
            if is_executable(&candidate) {
                return Some(candidate.to_string_lossy().into_owned());
            }
        }
    }
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Some(parent) = root.parent() {
        candidates.push(parent.join(".cargo").join("bin").join("cargo"));
    }
    if let Some(home) = std::env::var_os("HOME") {
        candidates.push(
            PathBuf::from(home)
                .join("workspace")
                .join(".cargo")
                .join("bin")
                .join("cargo"),
        );
    }
    for candidate in candidates {
        if candidate.exists() {
            return Some(candidate.to_string_lossy().into_owned());
        }
    }
    None
}

fn is_executable(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::metadata(path)
            .map(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        path.is_file()
    }
}

/// One executed (or injected) harness outcome, Python runner
/// dict shape: status / exit_code / output_tail.
pub struct FuzzOutcome {
    pub status: String,
    pub exit_code: Value,
    pub output_tail: String,
}

/// Injectable runner: (argv, cwd, timeout_seconds) -> outcome.
/// Python's `runner` parameter; tests inject a fake, production
/// passes None and the allowlisted cargo command really runs.
pub type FuzzRunner<'a> = dyn FnMut(&[String], &str, &Value) -> WriteResult<FuzzOutcome> + 'a;

fn tail_chars(text: &str, cap: usize) -> String {
    let count = text.chars().count();
    if count <= cap {
        text.to_string()
    } else {
        text.chars().skip(count - cap).collect()
    }
}

/// Default runner: no shell, captured stdout+stderr, hard
/// timeout kill.  Partial output on timeout is kept, as
/// subprocess.TimeoutExpired carries it.
fn run_cargo(argv: &[String], root: &Path, timeout: &Value) -> FuzzOutcome {
    let cargo = match cargo_binary(root) {
        Some(cargo) => cargo,
        None => {
            return FuzzOutcome {
                status: "unavailable".into(),
                exit_code: Value::Null,
                output_tail: "cargo binary not found; nothing executed".into(),
            }
        }
    };
    let timeout_secs = num_f64(timeout).unwrap_or(600.0);
    let mut child = match Command::new(&cargo)
        .args(&argv[1..])
        .current_dir(root)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(e) => {
            // Python subprocess.run would raise here (e.g. cwd
            // missing); surface it as a failed outcome with the
            // OS error named rather than panicking.  Declared.
            return FuzzOutcome {
                status: "failed".into(),
                exit_code: Value::Null,
                output_tail: os_err(&e, Some(&cargo)),
            };
        }
    };
    // Drain both pipes on threads so a chatty harness cannot
    // deadlock against a full pipe buffer.
    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();
    let stdout_thread = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(pipe) = stdout_pipe.as_mut() {
            let _ = pipe.read_to_end(&mut buf);
        }
        buf
    });
    let stderr_thread = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(pipe) = stderr_pipe.as_mut() {
            let _ = pipe.read_to_end(&mut buf);
        }
        buf
    });
    let deadline = Instant::now() + Duration::from_secs_f64(timeout_secs.max(0.0));
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    let _ = child.kill();
                    break child.wait().ok();
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(_) => break None,
        }
    };
    let stdout = stdout_thread.join().unwrap_or_default();
    let stderr = stderr_thread.join().unwrap_or_default();
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&stdout),
        String::from_utf8_lossy(&stderr)
    );
    if timed_out {
        return FuzzOutcome {
            status: "timeout".into(),
            exit_code: Value::Null,
            output_tail: combined,
        };
    }
    let code = status.map(|st| exit_code(&st)).unwrap_or(-1);
    FuzzOutcome {
        status: if code == 0 { "passed" } else { "failed" }.into(),
        exit_code: Value::Int(code),
        output_tail: combined,
    }
}

/// `run_fuzz_plan(plan, root, limit, timeout, runner)` with the
/// Python validation surface: limit must be an int (not bool),
/// timeout an int/float (not bool), limit >= 1,
/// 1 <= timeout <= 3600.  Commands are deduplicated by harness;
/// every covered target is named.  Nothing outside the
/// allowlist can execute, whatever the plan contains.
/// `duration_seconds` is wall-clock (nondeterministic, declared).
pub fn run_fuzz_plan_with_runner(
    plan: &Value,
    root: &Path,
    limit: &Value,
    timeout: &Value,
    runner: Option<&mut FuzzRunner>,
) -> WriteResult<Value> {
    let limit_ok = matches!(limit, Value::Int(i) if *i >= 1);
    let timeout_num = match timeout {
        Value::Int(i) => Some(*i as f64),
        Value::Float(f) => Some(*f),
        _ => None,
    };
    let timeout_ok = timeout_num
        .map(|t| (1.0..=3600.0).contains(&t))
        .unwrap_or(false);
    if !limit_ok || !timeout_ok {
        return Err(err_value("fuzz limit >= 1 and 1 <= timeout <= 3600"));
    }
    let limit_n = match limit {
        Value::Int(i) => *i as usize,
        _ => unreachable!(),
    };
    let empty_list = Value::List(vec![]);
    let targets = get_or(plan, "targets", &empty_list)?.clone();
    // Insertion-ordered dedup by command tuple.
    let mut order: Vec<Vec<String>> = Vec::new();
    let mut by_command: BTreeMap<Vec<String>, (Value, Vec<Value>)> = BTreeMap::new();
    for target in iter_values(&targets)? {
        let harness = get_or(&target, "harness", &Value::Null)?.clone();
        if !harness.truthy() {
            continue;
        }
        // list(harness["command"]): a string becomes its chars,
        // a dict its keys; validation then rejects both.
        let command_value = req(&harness, "command")?;
        let command_list = Value::List(iter_values(command_value)?);
        let validated = crate::atlas_modes::validate_fuzz_command(&command_list)?;
        let command: Vec<String> = validated
            .as_list()
            .map(|items| {
                items
                    .iter()
                    .filter_map(|i| i.as_str().map(|x| x.to_string()))
                    .collect()
            })
            .unwrap_or_default();
        if !by_command.contains_key(&command) {
            order.push(command.clone());
            by_command.insert(command.clone(), (harness.clone(), Vec::new()));
        }
        let entry = by_command.get_mut(&command).unwrap();
        entry.1.push(obj(vec![
            ("target", req(&target, "target")?.clone()),
            ("priority_score", req(&target, "priority_score")?.clone()),
            (
                "proof_weakness_signals",
                req(&target, "proof_weakness_signals")?.clone(),
            ),
            (
                "impact_proof_cards",
                req(&target, "impact_proof_cards")?.clone(),
            ),
            (
                "linked_lean_files",
                req(&target, "linked_lean_files")?.clone(),
            ),
        ]));
    }
    let commands_available = order.len();
    let mut runner = runner;
    let mut results: Vec<Value> = Vec::new();
    for command in order.iter().take(limit_n) {
        let (harness, covered) = by_command.get(command).unwrap().clone();
        let started = Instant::now();
        let outcome = match runner.as_deref_mut() {
            Some(run) => run(command, &root.to_string_lossy(), timeout)?,
            None => run_cargo(command, root, timeout),
        };
        let duration = crate::atlas_modes::py_round(started.elapsed().as_secs_f64(), 3);
        let interpretation = match outcome.status.as_str() {
            "passed" => "no counterexample found in this bounded run; not a proof",
            "failed" => {
                "counterexample or regression signal; triage required \
                 before any claim"
            }
            "timeout" => {
                "no verdict within the bound; not a pass and not a \
                 counterexample"
            }
            "unavailable" => "nothing executed; no verdict",
            _ => "unrecognized status; no verdict",
        };
        results.push(obj(vec![
            (
                "command",
                Value::List(command.iter().map(|c| s(c)).collect()),
            ),
            ("harness", harness),
            ("targets", Value::List(covered)),
            ("status", s(&outcome.status)),
            ("exit_code", outcome.exit_code),
            ("duration_seconds", Value::Float(duration)),
            ("timeout_seconds", timeout.clone()),
            ("output_tail", s(&tail_chars(&outcome.output_tail, 4000))),
            ("claimed_as_proven", Value::Bool(false)),
            ("interpretation", s(interpretation)),
        ]));
    }
    let limits = get_or(plan, "limits", &empty_list)?.clone();
    Ok(obj(vec![
        (
            "label",
            s("guarded fuzz/property run results linked to atlas \
               targets and proof-weakness signals"),
        ),
        ("commands_run", Value::Int(results.len() as i64)),
        ("commands_available", Value::Int(commands_available as i64)),
        ("limit", limit.clone()),
        ("results", Value::List(results)),
        ("limits", limits),
    ]))
}

/// `run_fuzz_plan` with the real (default) runner.
pub fn run_fuzz_plan(
    plan: &Value,
    root: &Path,
    limit: &Value,
    timeout: &Value,
) -> WriteResult<Value> {
    run_fuzz_plan_with_runner(plan, root, limit, timeout, None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn data() -> Value {
        json::parse(
            r#"{"nodes":[{"id":"file:0000000000000001","kind":"file",
            "name":"a.rs","path":"src/<a>.rs","lang":"rust","lines":100,
            "degree":3,"crate_index":0,"xy":[10.0,20.0],
            "features":{"size_log_lines":2.0,"layer":1,
            "impact_degree":5,"risk_proxy":1.5}}],
            "edges":[],"stats":{"nodes":1,"edges":0,
            "config_source":"/x/code-atlas.toml"},
            "dimensions":{},"deviation":{"deviation_count":0},
            "compression_candidates":[],"lines":[]}"#,
        )
        .unwrap_or(Value::Null)
    }

    #[test]
    fn svg_escapes_and_rejects_unknown_mode() {
        let view = svg(&data(), "2d").unwrap_or_default();
        assert!(view.contains("&lt;a&gt;"));
        assert!(!view.contains("<a>"));
        assert!(svg(&data(), "4d").is_err());
    }

    #[test]
    fn summary_strips_config_path_to_name() {
        let summary = summary(&data()).unwrap_or(Value::Null);
        assert_eq!(
            summary
                .get("stats")
                .and_then(|s| s.get("config_source"))
                .and_then(|v| v.as_str()),
            Some("code-atlas.toml")
        );
    }

    #[test]
    fn compact_dumps_has_no_spaces() {
        assert_eq!(
            dumps_compact(&obj(vec![("a", Value::List(vec![Value::Int(1)]))])),
            "{\"a\":[1]}"
        );
    }

    #[test]
    fn fuzz_validation_rejects_bool_limit_and_tampered_command() {
        let plan = obj(vec![("targets", Value::List(vec![]))]);
        assert!(run_fuzz_plan(&plan, Path::new("."), &Value::Bool(true), &Value::Int(60)).is_err());
        let evil = json::parse(
            r#"{"targets":[{"target":"t","priority_score":1,
            "proof_weakness_signals":[],"impact_proof_cards":0,
            "linked_lean_files":[],"harness":{"command":
            ["sh","-c","x","y","z","w","v"]}}]}"#,
        )
        .unwrap_or(Value::Null);
        assert!(run_fuzz_plan(&evil, Path::new("."), &Value::Int(1), &Value::Int(60)).is_err());
    }
}
