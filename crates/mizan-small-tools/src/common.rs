//! Shared helpers: root discovery, JSONL loading, Python-style errors.

use crate::json::{parse, Value};
use std::path::{Path, PathBuf};

/// The Python tools derive ROOT (the rust/ tree) from their own file
/// location. A Rust binary cannot; the integrator passes --root or
/// sets MIZAN_RUST_ROOT. Fallback: walk up from cwd looking for a
/// directory that contains runs/sol-all-branches-20261220.jsonl and
/// tools/, then ~/workspace/symbol-intelligence-2/rust if it exists.
/// Declared divergence: default-path discovery only; every computed
/// value is identical given the same root/input.
pub fn discover_root(explicit: Option<&str>) -> PathBuf {
    if let Some(r) = explicit {
        return PathBuf::from(r);
    }
    if let Ok(r) = std::env::var("MIZAN_RUST_ROOT") {
        if !r.is_empty() {
            return PathBuf::from(r);
        }
    }
    let mut dir = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    loop {
        if dir.join("runs/sol-all-branches-20261220.jsonl").is_file() && dir.join("tools").is_dir()
        {
            return dir;
        }
        if !dir.pop() {
            break;
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let cand = PathBuf::from(home).join("workspace/symbol-intelligence-2/rust");
        if cand.is_dir() {
            return cand;
        }
    }
    PathBuf::from(".")
}

pub fn read_text(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path.display(), e))
}

/// Python: [json.loads(line) for line in text.splitlines() if line.strip()]
pub fn load_jsonl_strict(path: &Path) -> Result<Vec<Value>, String> {
    let text = read_text(path)?;
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.trim().is_empty() {
            continue;
        }
        rows.push(parse(line).map_err(|e| format!("{}: {}", path.display(), e))?);
    }
    Ok(rows)
}

pub fn load_json_file(path: &Path) -> Result<Value, String> {
    parse(&read_text(path)?)
}

/// Outcome mapping shared by bayes/infer calibration checks.
/// row must carry verdict/content_error_rate/form_error_rate.
pub fn outcome(row: &Value) -> usize {
    let verdict = row
        .get("verdict")
        .and_then(|v| v.as_f64())
        .unwrap_or(f64::NAN);
    if verdict == 1.0 {
        return 0;
    }
    let cer = row
        .get("content_error_rate")
        .and_then(|v| v.as_f64())
        .unwrap_or(f64::NAN);
    let fer = row
        .get("form_error_rate")
        .and_then(|v| v.as_f64())
        .unwrap_or(f64::NAN);
    if cer <= 0.0 && fer > 0.0 {
        return 1;
    }
    if cer > 0.0 && cer <= 0.25 {
        return 2;
    }
    if cer > 0.25 {
        return 3;
    }
    5
}

pub const TEMPLATES: [[f64; 6]; 5] = [
    [700.0, 100.0, 100.0, 30.0, 20.0, 50.0],
    [250.0, 450.0, 150.0, 30.0, 20.0, 100.0],
    [150.0, 50.0, 300.0, 350.0, 50.0, 100.0],
    [600.0, 100.0, 120.0, 50.0, 30.0, 100.0],
    [200.0, 150.0, 200.0, 200.0, 100.0, 150.0],
];

/// Split scored rows: first half per branch (sorted branches) train,
/// rest test. Branch order and in-branch order preserved as Python.
pub fn split_train_test(scored: &[Value]) -> (Vec<Value>, Vec<Value>, Vec<String>) {
    let mut branches: Vec<String> = Vec::new();
    for r in scored {
        let b = r
            .get("branch")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        if !branches.contains(&b) {
            branches.push(b);
        }
    }
    branches.sort();
    let mut train = Vec::new();
    let mut test = Vec::new();
    for b in &branches {
        let rows: Vec<&Value> = scored
            .iter()
            .filter(|r| r.get("branch").and_then(|v| v.as_str()) == Some(b.as_str()))
            .collect();
        let half = rows.len() / 2;
        train.extend(rows[..half].iter().map(|r| (*r).clone()));
        test.extend(rows[half..].iter().map(|r| (*r).clone()));
    }
    (train, test, branches)
}

pub fn f64s(v: &[f64]) -> Value {
    Value::Arr(v.iter().map(|x| Value::Float(*x)).collect())
}

/// CPython 3.12+ built-in sum() over floats uses Neumaier
/// compensated summation; naive left-to-right summation differs in
/// the last ulps and breaks byte-identical differential output.
/// This mirrors bltinmodule.c float_sum exactly.
pub fn py_sum<I: Iterator<Item = f64>>(iter: I) -> f64 {
    let mut sum = 0.0f64;
    let mut c = 0.0f64;
    for x in iter {
        let t = sum + x;
        if sum.abs() >= x.abs() {
            c += (sum - t) + x;
        } else {
            c += (x - t) + sum;
        }
        sum = t;
    }
    sum + c
}
