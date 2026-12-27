//! Conversion of tools/bayes_calibration_check.py (253 lines).
//! Arithmetic order mirrors the Python exactly (same summation
//! order) so floats agree to the last bit in practice; the
//! differential harness checks parsed values with max |diff|.

use crate::common::{f64s, load_jsonl_strict, outcome, py_sum, split_train_test, TEMPLATES};
use crate::json::Value;
use std::collections::BTreeMap;
use std::path::Path;

pub const OUTCOME_NAMES: [&str; 6] = [
    "Strict",
    "FormOnly",
    "ContentLow",
    "ContentHigh",
    "PatternMatch",
    "Other",
];

pub fn load(path: &Path) -> Result<(Vec<Value>, Vec<Value>, Vec<Value>), String> {
    let rows = load_jsonl_strict(path)?;
    let scored: Vec<Value> = rows
        .iter()
        .filter(|r| r.has("content_error_rate"))
        .cloned()
        .collect();
    let provider: Vec<Value> = rows
        .iter()
        .filter(|r| r.get("error").map(|e| e.truthy()).unwrap_or(false))
        .cloned()
        .collect();
    Ok((rows, scored, provider))
}

pub fn prequential(rows: &[Value]) -> (f64, f64, Vec<f64>) {
    let mut p = vec![1.0 / TEMPLATES.len() as f64; TEMPLATES.len()];
    let mut log_loss = 0.0;
    let mut brier = 0.0;
    for r in rows {
        let o = outcome(r);
        let pred: Vec<f64> = (0..6)
            .map(|k| py_sum((0..p.len()).map(|h| p[h] * TEMPLATES[h][k] / 1000.0)))
            .collect();
        log_loss += -pred[o].ln();
        brier += py_sum((0..6).map(|k| (pred[k] - if k == o { 1.0 } else { 0.0 }).powi(2)));
        p = (0..p.len())
            .map(|h| p[h] * TEMPLATES[h][o] / 1000.0)
            .collect();
        let s: f64 = py_sum(p.iter().copied());
        p = p.iter().map(|x| x / s).collect();
    }
    let n = rows.len() as f64;
    (log_loss / n, brier / n, p)
}

pub fn base_rate_log_loss(train: &[Value], test: &[Value], alpha: f64) -> f64 {
    let mut counts = [0usize; 6];
    for r in train {
        counts[outcome(r)] += 1;
    }
    let denom = train.len() as f64 + alpha * 6.0;
    py_sum(
        test.iter()
            .map(|r| -((counts[outcome(r)] as f64 + alpha) / denom).ln()),
    ) / test.len() as f64
}

fn freq(rows: &[Value], alpha: f64) -> Vec<f64> {
    let mut counts = [0usize; 6];
    for r in rows {
        counts[outcome(r)] += 1;
    }
    (0..6)
        .map(|k| (counts[k] as f64 + alpha) / (rows.len() as f64 + 6.0 * alpha))
        .collect()
}

fn branch_freq(train: &[Value], branches: &[String], alpha: f64) -> BTreeMap<String, Vec<f64>> {
    branches
        .iter()
        .map(|b| {
            let rows: Vec<Value> = train
                .iter()
                .filter(|r| r.get("branch").and_then(|v| v.as_str()) == Some(b.as_str()))
                .cloned()
                .collect();
            (b.clone(), freq(&rows, alpha))
        })
        .collect()
}

pub fn preq_variant(
    rows: &[Value],
    prior: &[f64],
    templates: &[[f64; 6]],
    branch_freq: Option<&BTreeMap<String, Vec<f64>>>,
    blend: f64,
    gamma: f64,
) -> (f64, Vec<f64>) {
    let mut p = prior.to_vec();
    let mut log_loss = 0.0;
    for r in rows {
        let o = outcome(r);
        let mut pred: Vec<f64> = (0..6)
            .map(|k| py_sum((0..p.len()).map(|h| p[h] * templates[h][k] / 1000.0)))
            .collect();
        if let (Some(bf), true) = (branch_freq, blend > 0.0) {
            let b = r.get("branch").and_then(|v| v.as_str()).unwrap_or("");
            let f = &bf[b];
            pred = (0..6)
                .map(|k| (1.0 - blend) * pred[k] + blend * f[k])
                .collect();
        }
        log_loss += -pred[o].max(1e-300).ln();
        p = (0..p.len())
            .map(|h| p[h] * templates[h][o] / 1000.0)
            .collect();
        let s: f64 = py_sum(p.iter().copied());
        p = p.iter().map(|x| x / s).collect();
        if gamma < 1.0 {
            p = p.iter().map(|x| x.powf(gamma)).collect();
            let s: f64 = py_sum(p.iter().copied());
            p = p.iter().map(|x| x / s).collect();
        }
    }
    (log_loss / rows.len() as f64, p)
}

fn merge_pattern_mass(templates: &[[f64; 6]; 5]) -> Vec<[f64; 6]> {
    templates
        .iter()
        .map(|row| {
            let mut r = *row;
            r[3] += r[4];
            r[4] = 0.0;
            r
        })
        .collect()
}

fn curve_obj(pairs: Vec<(String, f64)>) -> Value {
    Value::Obj(
        pairs
            .into_iter()
            .map(|(k, v)| (k, Value::Float(v)))
            .collect(),
    )
}

/// Python str(float) keys: "0.0","0.25","0.5","0.75","1.0","0.98",...
fn py_key(x: f64) -> String {
    crate::json::py_float_repr(x)
}

pub fn calibration_variants(train: &[Value], test: &[Value], branches: &[String]) -> Value {
    let uniform = vec![1.0 / TEMPLATES.len() as f64; TEMPLATES.len()];
    let bf = branch_freq(train, branches, 1.0);
    let branch_base_ll = py_sum(test.iter().map(|r| {
        let b = r.get("branch").and_then(|v| v.as_str()).unwrap_or("");
        -bf[b][outcome(r)].ln()
    })) / test.len() as f64;
    let (_, warm) = preq_variant(train, &uniform, &TEMPLATES, None, 0.0, 1.0);
    let merged = merge_pattern_mass(&TEMPLATES);
    let (_, warm_merged) = preq_variant(train, &uniform, &merged, None, 0.0, 1.0);

    let blend_curve: Vec<(String, f64)> = [0.0, 0.25, 0.5, 0.75, 1.0]
        .iter()
        .map(|w| {
            (
                py_key(*w),
                preq_variant(test, &warm, &TEMPLATES, Some(&bf), *w, 1.0).0,
            )
        })
        .collect();
    let gamma_curve: Vec<(String, f64)> = [1.0, 0.98, 0.95, 0.9]
        .iter()
        .map(|g| {
            (
                py_key(*g),
                preq_variant(test, &warm, &TEMPLATES, None, 0.0, *g).0,
            )
        })
        .collect();

    // Nested split inside train.
    let mut sub_train: Vec<Value> = Vec::new();
    let mut sub_test: Vec<Value> = Vec::new();
    for b in branches {
        let rows: Vec<&Value> = train
            .iter()
            .filter(|r| r.get("branch").and_then(|v| v.as_str()) == Some(b.as_str()))
            .collect();
        let q = rows.len() / 2;
        sub_train.extend(rows[..q].iter().map(|r| (*r).clone()));
        sub_test.extend(rows[q..].iter().map(|r| (*r).clone()));
    }
    let sub_bf = branch_freq(&sub_train, branches, 1.0);
    let (_, sub_warm) = preq_variant(&sub_train, &uniform, &TEMPLATES, None, 0.0, 1.0);
    let nested: Vec<(String, f64)> = [0.0, 0.25, 0.5, 0.75, 1.0]
        .iter()
        .map(|w| {
            (
                py_key(*w),
                preq_variant(&sub_test, &sub_warm, &TEMPLATES, Some(&sub_bf), *w, 1.0).0,
            )
        })
        .collect();
    // Python min(nested, key=nested.get): first minimal in insertion order.
    let mut best_key = nested[0].0.clone();
    let mut best_val = nested[0].1;
    for (k, v) in &nested[1..] {
        if *v < best_val {
            best_val = *v;
            best_key = k.clone();
        }
    }

    let rev_bf = branch_freq(test, branches, 1.0);
    let (_, rev_warm) = preq_variant(test, &uniform, &TEMPLATES, None, 0.0, 1.0);
    let reverse = crate::json::obj(vec![
        (
            "global_base_rate",
            Value::Float(base_rate_log_loss(test, train, 1.0)),
        ),
        (
            "branch_base_rate",
            Value::Float(
                py_sum(train.iter().map(|r| {
                    let b = r.get("branch").and_then(|v| v.as_str()).unwrap_or("");
                    -rev_bf[b][outcome(r)].ln()
                })) / train.len() as f64,
            ),
        ),
        (
            "selector_uniform",
            Value::Float(preq_variant(train, &uniform, &TEMPLATES, None, 0.0, 1.0).0),
        ),
        (
            "selector_warm_branch_blend_0.5",
            Value::Float(preq_variant(train, &rev_warm, &TEMPLATES, Some(&rev_bf), 0.5, 1.0).0),
        ),
    ]);

    crate::json::obj(vec![
        (
            "branch_base_rate_test_log_loss",
            Value::Float(branch_base_ll),
        ),
        (
            "warm_start_test_log_loss",
            Value::Float(preq_variant(test, &warm, &TEMPLATES, None, 0.0, 1.0).0),
        ),
        (
            "pattern_mass_merged_uniform_test_log_loss",
            Value::Float(preq_variant(test, &uniform, &merged, None, 0.0, 1.0).0),
        ),
        (
            "pattern_mass_merged_warm_test_log_loss",
            Value::Float(preq_variant(test, &warm_merged, &merged, None, 0.0, 1.0).0),
        ),
        ("warm_branch_blend_curve", curve_obj(blend_curve)),
        ("warm_gamma_curve", curve_obj(gamma_curve)),
        ("nested_blend_curve", curve_obj(nested)),
        ("nested_best_blend", Value::Str(best_key)),
        ("reverse_split", reverse),
    ])
}

pub fn report(path: &Path) -> Result<Value, String> {
    let (rows, scored, provider) = load(path)?;
    let (train, test, branches) = split_train_test(&scored);
    let branch_counts: Vec<(String, Value)> = branches
        .iter()
        .map(|b| {
            (
                b.clone(),
                Value::int(
                    scored
                        .iter()
                        .filter(|r| r.get("branch").and_then(|v| v.as_str()) == Some(b.as_str()))
                        .count() as i64,
                ),
            )
        })
        .collect();
    let mut oc = [0i64; 6];
    for r in &scored {
        oc[outcome(r)] += 1;
    }
    // Python: sorted(Counter(...).items()) -> only observed outcomes.
    let outcome_counts: Vec<(String, Value)> = (0..6)
        .filter(|k| oc[*k] > 0)
        .map(|k| (OUTCOME_NAMES[k].to_string(), Value::int(oc[k])))
        .collect();
    let (sel_ll, sel_brier, final_p) = prequential(&test);
    let base_ll = base_rate_log_loss(&train, &test, 1.0);
    let (all_ll, all_brier, all_p) = prequential(&scored);
    Ok(crate::json::obj(vec![
        ("file", Value::Str(path.display().to_string())),
        ("rows_total", Value::int(rows.len() as i64)),
        ("scored_valid", Value::int(scored.len() as i64)),
        (
            "provider_errors_excluded",
            Value::int(provider.len() as i64),
        ),
        ("branches", Value::Obj(branch_counts)),
        ("outcome_counts", Value::Obj(outcome_counts)),
        ("train_n", Value::int(train.len() as i64)),
        ("test_n", Value::int(test.len() as i64)),
        ("selector_test_log_loss", Value::Float(sel_ll)),
        ("selector_test_brier", Value::Float(sel_brier)),
        ("base_rate_test_log_loss", Value::Float(base_ll)),
        ("heldout_logloss_gain", Value::Float(base_ll - sel_ll)),
        ("kill_clause_2_pass", Value::Bool(sel_ll < base_ll)),
        ("selector_all_log_loss", Value::Float(all_ll)),
        ("selector_all_brier", Value::Float(all_brier)),
        ("final_posterior_test", f64s(&final_p)),
        ("final_posterior_all", f64s(&all_p)),
        (
            "pattern_match_observed",
            Value::int(scored.iter().filter(|r| outcome(r) == 4).count() as i64),
        ),
        (
            "calibration_variants",
            calibration_variants(&train, &test, &branches),
        ),
    ]))
}
