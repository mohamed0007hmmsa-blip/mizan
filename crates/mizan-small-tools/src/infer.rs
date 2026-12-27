//! Conversion of tools/infer_calibration_check.py (140 lines).

use crate::bayes::load;
use crate::common::{outcome, py_sum, split_train_test, TEMPLATES};
use crate::json::Value;
use std::collections::BTreeMap;
use std::path::Path;

pub fn evaluate(
    rows: &[Value],
    base: &[f64],
    temperature: f64,
    mixture: f64,
    epsilon: f64,
    gamma: f64,
    per_branch: bool,
) -> f64 {
    let mut posts: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    let mut log_loss = 0.0;
    for r in rows {
        let key = if per_branch {
            r.get("branch")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string()
        } else {
            "all".to_string()
        };
        let p = posts
            .entry(key.clone())
            .or_insert_with(|| vec![0.2; TEMPLATES.len()])
            .clone();
        let o = outcome(r);
        let mut pred: Vec<f64> = (0..6)
            .map(|k| {
                py_sum((0..p.len()).map(|h| {
                    p[h] * ((1.0 - epsilon) * TEMPLATES[h][k] / 1000.0 + epsilon * base[k])
                }))
            })
            .collect();
        if temperature != 1.0 {
            pred = pred.iter().map(|x| x.powf(1.0 / temperature)).collect();
            let s: f64 = py_sum(pred.iter().copied());
            pred = pred.iter().map(|x| x / s).collect();
        }
        if mixture != 0.0 {
            pred = (0..6)
                .map(|k| (1.0 - mixture) * pred[k] + mixture * base[k])
                .collect();
        }
        log_loss += -pred[o].max(1e-12).ln();
        let lik: Vec<f64> = (0..p.len())
            .map(|h| (1.0 - epsilon) * TEMPLATES[h][o] / 1000.0 + epsilon * base[o])
            .collect();
        let p2: Vec<f64> = (0..p.len()).map(|h| p[h].powf(gamma) * lik[h]).collect();
        let s: f64 = py_sum(p2.iter().copied());
        posts.insert(key, p2.iter().map(|x| x / s).collect());
    }
    log_loss / rows.len() as f64
}

pub fn report(path: &Path) -> Result<Value, String> {
    let (rows, scored, provider) = load(path)?;
    let (train, test, _branches) = split_train_test(&scored);
    let mut counts = [0usize; 6];
    for r in &train {
        counts[outcome(r)] += 1;
    }
    let base: Vec<f64> = (0..6)
        .map(|k| (counts[k] as f64 + 1.0) / (train.len() as f64 + 6.0))
        .collect();
    let base_ll = py_sum(test.iter().map(|r| -base[outcome(r)].ln())) / test.len() as f64;
    let v1_ll = evaluate(&test, &base, 1.0, 0.0, 0.0, 1.0, false);
    let mut best: Option<(f64, (f64, f64, f64, f64))> = None;
    for temperature in [0.5, 0.75, 1.0, 1.5, 2.0, 3.0] {
        for mixture in [0.0, 0.2, 0.4, 0.6, 0.8] {
            for epsilon in [0.0, 0.05, 0.1] {
                for gamma in [1.0, 0.9, 0.7] {
                    let train_ll =
                        evaluate(&train, &base, temperature, mixture, epsilon, gamma, true);
                    if best.map(|(b, _)| train_ll < b).unwrap_or(true) {
                        best = Some((train_ll, (temperature, mixture, epsilon, gamma)));
                    }
                }
            }
        }
    }
    let (train_ll, (temperature, mixture, epsilon, gamma)) = best.unwrap();
    let v2_ll = evaluate(&test, &base, temperature, mixture, epsilon, gamma, true);
    let v2_global_ll = evaluate(&test, &base, temperature, mixture, epsilon, gamma, false);
    Ok(crate::json::obj(vec![
        ("file", Value::Str(path.display().to_string())),
        ("rows_total", Value::int(rows.len() as i64)),
        ("scored_valid", Value::int(scored.len() as i64)),
        (
            "provider_errors_excluded",
            Value::int(provider.len() as i64),
        ),
        ("train_n", Value::int(train.len() as i64)),
        ("test_n", Value::int(test.len() as i64)),
        ("base_rate_test_log_loss", Value::Float(base_ll)),
        ("v1_test_log_loss", Value::Float(v1_ll)),
        (
            "v2_fitted_params",
            crate::json::obj(vec![
                ("temperature", Value::Float(temperature)),
                ("mixture", Value::Float(mixture)),
                ("epsilon", Value::Float(epsilon)),
                ("gamma", Value::Float(gamma)),
            ]),
        ),
        ("v2_train_log_loss", Value::Float(train_ll)),
        ("v2_per_branch_test_log_loss", Value::Float(v2_ll)),
        ("v2_global_test_log_loss", Value::Float(v2_global_ll)),
        ("v2_gain_vs_base", Value::Float(base_ll - v2_ll)),
        ("clean_heldout", Value::Bool(false)),
        ("selector_enabled", Value::Bool(false)),
    ]))
}
