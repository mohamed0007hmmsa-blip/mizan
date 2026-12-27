//! Conversion of tools/difficulty_calibration.py (341 lines).
//! Saved-data analysis + fresh-generation proxies via the engine
//! binary. Dict insertion order and float/int distinction mirror
//! the Python (level keys are floats in level_table, ints in
//! per_level string keys, etc.).

use crate::common::{load_jsonl_strict, py_sum};
use crate::json::{parse, Value};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn ranks(xs: &[f64]) -> Vec<f64> {
    let mut order: Vec<usize> = (0..xs.len()).collect();
    order.sort_by(|a, b| xs[*a].partial_cmp(&xs[*b]).unwrap());
    let mut out = vec![0.0; xs.len()];
    let mut i = 0;
    while i < order.len() {
        let mut j = i;
        while j + 1 < order.len() && xs[order[j + 1]] == xs[order[i]] {
            j += 1;
        }
        let avg = (i + j) as f64 / 2.0 + 1.0;
        for k in i..=j {
            out[order[k]] = avg;
        }
        i = j + 1;
    }
    out
}

pub fn spearman(xs: &[f64], ys: &[f64]) -> Option<f64> {
    let distinct = |v: &[f64]| {
        let mut s: Vec<u64> = v.iter().map(|x| x.to_bits()).collect();
        s.sort();
        s.dedup();
        s.len()
    };
    if xs.len() < 3 || distinct(xs) < 2 || distinct(ys) < 2 {
        return None;
    }
    let (rx, ry) = (ranks(xs), ranks(ys));
    let mx = py_sum(rx.iter().copied()) / rx.len() as f64;
    let my = py_sum(ry.iter().copied()) / ry.len() as f64;
    let num: f64 = py_sum(rx.iter().zip(&ry).map(|(a, b)| (a - mx) * (b - my)));
    let den = (py_sum(rx.iter().map(|a| (a - mx).powi(2)))
        * py_sum(ry.iter().map(|b| (b - my).powi(2))))
    .sqrt();
    if den != 0.0 {
        Some(num / den)
    } else {
        None
    }
}

fn opt_float(x: Option<f64>) -> Value {
    match x {
        Some(v) => Value::Float(v),
        None => Value::Null,
    }
}

/// rows: (level, verdict, content_error)
pub fn level_table(rows: &[(f64, f64, f64)]) -> Value {
    let mut by: BTreeMap<u64, (f64, Vec<(f64, f64)>)> = BTreeMap::new();
    for (lv, v, ce) in rows {
        by.entry(lv.to_bits())
            .or_insert_with(|| (*lv, Vec::new()))
            .1
            .push((*v, *ce));
    }
    let mut levels: Vec<(f64, Vec<(f64, f64)>)> = by.into_values().collect();
    levels.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    let mut table: Vec<Value> = Vec::new();
    for (lv, rs) in &levels {
        let strict = rs.iter().filter(|(v, _)| *v == 1.0).count();
        table.push(crate::json::obj(vec![
            ("level", Value::Float(*lv)),
            ("n", Value::int(rs.len() as i64)),
            ("strict", Value::int(strict as i64)),
            ("strict_rate", Value::Float(strict as f64 / rs.len() as f64)),
            (
                "mean_content_error",
                Value::Float(py_sum(rs.iter().map(|(_, ce)| *ce)) / rs.len() as f64),
            ),
        ]));
    }
    let (mut inv_s, mut inv_e, mut pairs) = (0i64, 0i64, 0i64);
    let mut inv_named: Vec<Value> = Vec::new();
    let fmt_level = |v: &Value| -> String {
        // Python f"L{a['level']}" where level is float: str(float).
        crate::json::py_float_repr(v.as_f64().unwrap())
    };
    for i in 0..table.len() {
        for j in i + 1..table.len() {
            pairs += 1;
            let (a, b) = (&table[i], &table[j]);
            let (a_sr, b_sr) = (
                a.get("strict_rate").unwrap().as_f64().unwrap(),
                b.get("strict_rate").unwrap().as_f64().unwrap(),
            );
            let (a_ce, b_ce) = (
                a.get("mean_content_error").unwrap().as_f64().unwrap(),
                b.get("mean_content_error").unwrap().as_f64().unwrap(),
            );
            if b_sr > a_sr {
                inv_s += 1;
                inv_named.push(Value::Str(format!(
                    "strict L{}({}/{})<L{}({}/{})",
                    fmt_level(a.get("level").unwrap()),
                    a.get("strict")
                        .unwrap()
                        .py_str_flavor(crate::json::Flavor::SmallTools),
                    a.get("n")
                        .unwrap()
                        .py_str_flavor(crate::json::Flavor::SmallTools),
                    fmt_level(b.get("level").unwrap()),
                    b.get("strict")
                        .unwrap()
                        .py_str_flavor(crate::json::Flavor::SmallTools),
                    b.get("n")
                        .unwrap()
                        .py_str_flavor(crate::json::Flavor::SmallTools)
                )));
            }
            if b_ce < a_ce {
                inv_e += 1;
                inv_named.push(Value::Str(format!(
                    "cerr L{}({:.3})>L{}({:.3})",
                    fmt_level(a.get("level").unwrap()),
                    a_ce,
                    fmt_level(b.get("level").unwrap()),
                    b_ce
                )));
            }
        }
    }
    crate::json::obj(vec![
        ("n", Value::int(rows.len() as i64)),
        ("levels", Value::Arr(table)),
        ("level_pairs", Value::int(pairs)),
        ("strict_inversions", Value::int(inv_s)),
        ("cerr_inversions", Value::int(inv_e)),
        ("inversions_named", Value::Arr(inv_named)),
        (
            "spearman_level_verdict",
            opt_float(spearman(
                &rows.iter().map(|r| r.0).collect::<Vec<_>>(),
                &rows.iter().map(|r| r.1).collect::<Vec<_>>(),
            )),
        ),
        (
            "spearman_level_cerr",
            opt_float(spearman(
                &rows.iter().map(|r| r.0).collect::<Vec<_>>(),
                &rows.iter().map(|r| r.2).collect::<Vec<_>>(),
            )),
        ),
    ])
}

/// (deduped scored (row, verdict, content_error), counts)
pub fn load_scored(path: &Path) -> Result<(Vec<(Value, f64, f64)>, Value), String> {
    let raw = load_jsonl_strict(path)?;
    let mut scored = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    let (mut dup, mut provider_err) = (0i64, 0i64);
    for r in &raw {
        if r.get("error").map(|e| e.truthy()).unwrap_or(false) {
            provider_err += 1;
            continue;
        }
        let mut v = r.get("verdict").cloned().unwrap_or(Value::Null);
        let mut ce = r.get("content_error_rate").cloned().unwrap_or(Value::Null);
        if v == Value::Null {
            if let Some(score) = r.get("score") {
                if score.as_obj().is_some() {
                    v = score.get("verdict").cloned().unwrap_or(Value::Null);
                    ce = score
                        .get("content_error_rate")
                        .cloned()
                        .unwrap_or(Value::Null);
                }
            }
        }
        if v == Value::Null {
            continue;
        }
        // tid = r.get("id") or r.get("task_id"); Python set of raw
        // values (str/int/None). Key by canonical spelling + type tag.
        let tid_val = match r.get("id") {
            Some(x) if x.truthy() => x.clone(),
            _ => r.get("task_id").cloned().unwrap_or(Value::Null),
        };
        let tid = format!("{:?}", tid_val);
        if seen.contains(&tid) {
            dup += 1;
            continue;
        }
        seen.insert(tid);
        scored.push((
            r.clone(),
            v.as_f64().unwrap_or(0.0),
            ce.as_f64().unwrap_or(0.0), // float(ce or 0.0)
        ));
    }
    let counts = crate::json::obj(vec![
        ("raw_rows", Value::int(raw.len() as i64)),
        ("scored_deduped", Value::int(scored.len() as i64)),
        ("duplicate_scored_rows", Value::int(dup)),
        ("provider_error_rows", Value::int(provider_err)),
    ]);
    Ok((scored, counts))
}

fn merge_counts(counts: Value, extra: Vec<(&str, Value)>, table: Value) -> Value {
    // Python {"counts": counts, **extra, **level_table}
    let mut out = crate::json::obj(vec![("counts", counts)]);
    for (k, v) in extra {
        out.set(k, v);
    }
    if let Value::Obj(m) = table {
        for (k, v) in m {
            out.set(&k, v);
        }
    }
    out
}

pub fn saved_analysis(root: &Path) -> Result<Value, String> {
    let parent = root
        .parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("."));
    let mut out = Value::Obj(Vec::new());

    let (scored, counts) = load_scored(&root.join("runs/sol-all-branches-20261220.jsonl"))?;
    let mut branches: BTreeMap<String, Vec<(Value, f64, f64)>> = BTreeMap::new();
    for (r, v, ce) in &scored {
        let b = r
            .get("branch")
            .and_then(|x| x.as_str())
            .unwrap_or("")
            .to_string();
        branches.entry(b).or_default().push((r.clone(), *v, *ce));
    }
    let mut sol_branches = Value::Obj(Vec::new());
    for (branch, rs) in &branches {
        let entry = if rs
            .iter()
            .all(|(r, _, _)| r.get("level").map(|l| *l != Value::Null).unwrap_or(false))
        {
            let rows: Vec<(f64, f64, f64)> = rs
                .iter()
                .map(|(r, v, ce)| {
                    (
                        r.get("level")
                            .unwrap()
                            .py_float_flavor(crate::json::Flavor::SmallTools)
                            .unwrap(),
                        *v,
                        *ce,
                    )
                })
                .collect();
            let mut t = level_table(&rows);
            t.set("axis", Value::Str("level".into()));
            t
        } else if branch == "noise-channel" {
            let rows: Vec<(f64, f64, f64)> = rs
                .iter()
                .map(|(r, v, ce)| {
                    (
                        r.get("params")
                            .and_then(|p| p.get("density"))
                            .and_then(|d| d.py_float_flavor(crate::json::Flavor::SmallTools))
                            .unwrap(),
                        *v,
                        *ce,
                    )
                })
                .collect();
            let mut t = level_table(&rows);
            t.set("axis", Value::Str("density".into()));
            t
        } else if branch == "noise-distort-letter" {
            let order = |m: &str| match m {
                "insert" => 1.0,
                "substitute" => 2.0,
                "chain-insert" => 3.0,
                other => panic!("unknown distort mode {}", other),
            };
            let rows: Vec<(f64, f64, f64)> = rs
                .iter()
                .map(|(r, v, ce)| {
                    let m = r
                        .get("params")
                        .and_then(|p| p.get("mode"))
                        .and_then(|d| d.as_str())
                        .unwrap();
                    (order(m), *v, *ce)
                })
                .collect();
            let mut t = level_table(&rows);
            t.set(
                "axis",
                Value::Str("mode_order(insert<substitute<chain-insert)".into()),
            );
            t
        } else {
            crate::json::obj(vec![
                ("axis", Value::Null),
                ("n", Value::int(rs.len() as i64)),
                (
                    "strict",
                    Value::int(rs.iter().filter(|(_, v, _)| *v == 1.0).count() as i64),
                ),
                (
                    "note",
                    Value::Str(
                        "no declared difficulty axis in saved rows; ordering untestable".into(),
                    ),
                ),
            ])
        };
        sol_branches.set(branch, entry);
    }
    out.set(
        "sol_wave1",
        crate::json::obj(vec![("counts", counts), ("branches", sol_branches)]),
    );

    for (name, rel) in [
        ("noise_muse", "runs/noise-ladder-muse-20261218.jsonl"),
        (
            "noise_deepseek",
            "runs/noise-ladder-deepseek1214-20261218.jsonl",
        ),
        ("noise_sol", "runs/noise-ladder-sol-20261218.jsonl"),
        ("distort_muse", "runs/distort-ladder-muse-20261218.jsonl"),
        (
            "distort_deepseek",
            "runs/distort-ladder-deepseek1214-20261218.jsonl",
        ),
    ] {
        let (scored, counts) = load_scored(&root.join(rel))?;
        let rows: Vec<(f64, f64, f64)> = scored
            .iter()
            .map(|(r, v, ce)| {
                (
                    r.get("level")
                        .unwrap()
                        .py_float_flavor(crate::json::Flavor::SmallTools)
                        .unwrap(),
                    *v,
                    *ce,
                )
            })
            .collect();
        out.set(name, merge_counts(counts, vec![], level_table(&rows)));
    }

    for (name, rel) in [
        (
            "relational_compare_deepseek",
            "runs/relational-compare-deepseek1214-20261218.jsonl",
        ),
        (
            "relational_compare_muse",
            "runs/relational-compare-muse-20261218.jsonl",
        ),
    ] {
        let (scored, counts) = load_scored(&parent.join(rel))?;
        let rows: Vec<(f64, f64, f64)> = scored
            .iter()
            .map(|(r, v, ce)| {
                (
                    r.get("params")
                        .and_then(|p| p.get("level"))
                        .and_then(|d| d.py_float_flavor(crate::json::Flavor::SmallTools))
                        .unwrap(),
                    *v,
                    *ce,
                )
            })
            .collect();
        let mut modes: Vec<String> = scored
            .iter()
            .map(|(r, _, _)| {
                r.get("params")
                    .and_then(|p| p.get("mode"))
                    .map(|m| m.py_str_flavor(crate::json::Flavor::SmallTools))
                    .unwrap_or_else(|| "None".into())
            })
            .collect();
        modes.sort();
        modes.dedup();
        out.set(
            name,
            merge_counts(
                counts,
                vec![(
                    "modes",
                    Value::Arr(modes.into_iter().map(Value::Str).collect()),
                )],
                level_table(&rows),
            ),
        );
    }

    for (name, rel) in [
        ("spatial_sol_final", "runs/final-rust-sol-20261218.jsonl"),
        (
            "spatial_deepseek_final",
            "runs/final-rust-deepseek1214-20261218.jsonl",
        ),
        ("spatial_muse", "runs/muse-results-20261218.jsonl"),
        (
            "spatial_sol_retest",
            "runs/current-retest-sol-20261220.jsonl",
        ),
    ] {
        let (scored, counts) = load_scored(&root.join(rel))?;
        let kept: Vec<&(Value, f64, f64)> = scored
            .iter()
            .filter(|(r, _, _)| {
                !r.get("family")
                    .map(|f| f.py_str_flavor(crate::json::Flavor::SmallTools))
                    .unwrap_or_else(|| "None".into())
                    .contains("permuted")
            })
            .collect();
        let rows: Vec<(f64, f64, f64)> = kept
            .iter()
            .map(|(r, v, ce)| {
                (
                    r.get("size")
                        .unwrap()
                        .py_float_flavor(crate::json::Flavor::SmallTools)
                        .unwrap(),
                    *v,
                    *ce,
                )
            })
            .collect();
        let mut fam: BTreeMap<String, Vec<(f64, f64, f64)>> = BTreeMap::new();
        for (r, v, ce) in &kept {
            let f = r
                .get("family")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            fam.entry(f).or_default().push((
                r.get("size")
                    .unwrap()
                    .py_float_flavor(crate::json::Flavor::SmallTools)
                    .unwrap(),
                *v,
                *ce,
            ));
        }
        let per_family = Value::Obj(
            fam.iter()
                .map(|(f, rs)| (f.clone(), level_table(rs)))
                .collect(),
        );
        let mut entry = merge_counts(
            counts,
            vec![
                (
                    "excluded_permuted",
                    Value::int((scored.len() - kept.len()) as i64),
                ),
                ("axis", Value::Str("size".into())),
            ],
            level_table(&rows),
        );
        entry.set("per_family", per_family);
        out.set(name, entry);
    }
    Ok(out)
}

// ---------- fresh generation proxies ----------

pub fn gen_extension(bin: &Path, name: &str, seed: i64, params: &[(String, String)]) -> Value {
    let mut cmd = Command::new(bin);
    cmd.args([
        "extension",
        "gen",
        "--name",
        name,
        "--seed",
        &seed.to_string(),
    ]);
    for (k, v) in params {
        cmd.args(["--param", &format!("{}={}", k, v)]);
    }
    match cmd.output() {
        Ok(out) if out.status.success() => {
            parse(&String::from_utf8_lossy(&out.stdout)).unwrap_or(Value::Null)
        }
        Ok(out) => crate::json::obj(vec![(
            "error",
            Value::Str(
                String::from_utf8_lossy(&out.stderr)
                    .trim()
                    .chars()
                    .take(200)
                    .collect(),
            ),
        )]),
        Err(e) => crate::json::obj(vec![("error", Value::Str(e.to_string()))]),
    }
}

pub fn proxies(name: &str, task: &Value) -> Value {
    let md = task
        .get("metadata")
        .cloned()
        .unwrap_or(Value::Obj(Vec::new()));
    let ideal = task
        .get("ideal")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let tokens: Vec<&str> = ideal.split_whitespace().collect();
    // Python: ideal.replace("\n"," ").split() == split_whitespace here
    // (other whitespace chars would differ; ideals are space/newline).
    let mut out = crate::json::obj(vec![
        (
            "prompt_chars",
            Value::int(
                task.get("prompt")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .chars()
                    .count() as i64,
            ),
        ),
        ("ideal_chars", Value::int(ideal.chars().count() as i64)),
        ("ideal_tokens", Value::int(tokens.len() as i64)),
        (
            "certificate_chars",
            Value::int(
                md.get("certificate")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .chars()
                    .count() as i64,
            ),
        ),
        ("unique", task.get("unique").cloned().unwrap_or(Value::Null)),
    ]);
    for k in [
        "size",
        "symbols",
        "rules",
        "rule_kinds",
        "interaction_edges",
        "interaction_cycles",
        "classes",
        "depth",
        "layers",
    ] {
        if let Some(v) = md.get(k) {
            // float(md[k]) with ValueError swallowed; TypeError (dict/
            // list) would crash Python -- mirrored as absent here only
            // for str/non-numeric, declared.
            let f = match v {
                Value::Str(s) => s.trim().parse::<f64>().ok(),
                other => other.as_f64(),
            };
            if let Some(f) = f {
                out.set(k, Value::Float(f));
            }
        }
    }
    if name == "relational-rules" && out.has("size") && out.has("symbols") {
        let size = out.get("size").unwrap().as_f64().unwrap();
        let symbols = out.get("symbols").unwrap().as_f64().unwrap();
        let cells = size.powi(2);
        out.set("cells", Value::Float(cells));
        out.set("occupied_fraction", Value::Float(symbols / cells));
        out.set("cheap_empty_content", Value::Float(1.0 - symbols / cells));
    }
    if name == "mosaic" && !tokens.is_empty() {
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for t in &tokens {
            *counts.entry(t).or_default() += 1;
        }
        let most = *counts.values().max().unwrap();
        out.set(
            "cheap_majority_content",
            Value::Float(most as f64 / tokens.len() as f64),
        );
        out.set("distinct_tokens", Value::int(counts.len() as i64));
    }
    out
}

pub fn sweep(
    bin: &Path,
    name: &str,
    levels: &[i64],
    seeds: &[i64],
    extra: &[(String, String)],
) -> Value {
    let mut per_level = Value::Obj(Vec::new());
    let mut all_rows: Vec<(i64, Value)> = Vec::new();
    for lv in levels {
        let mut ps: Vec<Value> = Vec::new();
        for s in seeds {
            let mut params: Vec<(String, String)> = vec![("level".into(), lv.to_string())];
            params.extend(extra.iter().cloned());
            let t = gen_extension(bin, name, *s, &params);
            if t.has("error") {
                ps.push(crate::json::obj(vec![(
                    "error",
                    t.get("error").unwrap().clone(),
                )]));
            } else {
                let p = proxies(name, &t);
                ps.push(p.clone());
                all_rows.push((*lv, p));
            }
        }
        let ok: Vec<&Value> = ps.iter().filter(|p| !p.has("error")).collect();
        let mut agg = crate::json::obj(vec![
            ("n_ok", Value::int(ok.len() as i64)),
            ("n_err", Value::int((ps.len() - ok.len()) as i64)),
        ]);
        if let Some(first) = ok.first() {
            if let Value::Obj(m) = first {
                for (k, v) in m {
                    if v.is_number() {
                        // Python sum(p[k] for p in ok)/len(ok): KeyError
                        // if a later ok lacks k -- mirrored by unwrap.
                        let mean = py_sum(ok.iter().map(|p| p.get(k).unwrap().as_f64().unwrap()))
                            / ok.len() as f64;
                        agg.set(&format!("mean_{}", k), Value::Float(mean));
                    }
                }
            }
        }
        per_level.set(&lv.to_string(), agg);
    }
    let mut mono = Value::Obj(Vec::new());
    if let Some((_, first)) = all_rows.first() {
        if let Value::Obj(m) = first.clone() {
            for (k, v) in &m {
                if v.is_number() {
                    let pairs: Vec<(f64, f64)> = all_rows
                        .iter()
                        .filter(|(_, p)| p.has(k))
                        .map(|(lv, p)| (*lv as f64, p.get(k).unwrap().as_f64().unwrap()))
                        .collect();
                    mono.set(
                        k,
                        opt_float(spearman(
                            &pairs.iter().map(|p| p.0).collect::<Vec<_>>(),
                            &pairs.iter().map(|p| p.1).collect::<Vec<_>>(),
                        )),
                    );
                }
            }
        }
    }
    crate::json::obj(vec![
        ("per_level", per_level),
        ("spearman_level_vs_proxy", mono),
        ("n_tasks", Value::int(all_rows.len() as i64)),
    ])
}

pub fn fresh_analysis(bin: &Path) -> Value {
    let seeds = [
        2026122101i64,
        2026122102,
        2026122103,
        2026122104,
        2026122105,
    ];
    let mut out = Value::Obj(Vec::new());
    out.set(
        "relational",
        sweep(
            bin,
            "relational-rules",
            &[0, 8, 14, 24, 40, 56, 80],
            &seeds,
            &[],
        ),
    );
    out.set(
        "mosaic",
        sweep(bin, "mosaic", &[0, 8, 12, 16, 24, 32, 40], &seeds, &[]),
    );
    out.set(
        "nested_depth3",
        sweep(
            bin,
            "nested-attack",
            &[8, 14, 24, 40, 56, 80],
            &seeds,
            &[("depth".into(), "3".into())],
        ),
    );
    out.set(
        "relational_fixed_size13",
        sweep(
            bin,
            "relational-rules",
            &[0, 8, 14, 24, 40, 56, 80],
            &seeds,
            &[("size".into(), "13".into())],
        ),
    );
    out.set(
        "relational_fixed_all",
        sweep(
            bin,
            "relational-rules",
            &[0, 8, 24, 56, 80],
            &seeds,
            &[
                ("size".into(), "13".into()),
                ("symbols".into(), "16".into()),
                ("rules".into(), "54".into()),
            ],
        ),
    );
    let mut spatial = Value::Obj(Vec::new());
    for fam in ["symmetry", "tiling", "irregular", "pyramid"] {
        let mut rows: Vec<(i64, Value)> = Vec::new();
        let mut per = Value::Obj(Vec::new());
        for size in [5i64, 9, 13, 17, 21, 25] {
            let mut ps: Vec<Value> = Vec::new();
            for s in &seeds[..3] {
                let outp = Command::new(bin)
                    .args([
                        "gen",
                        "--seed",
                        &s.to_string(),
                        "--family",
                        fam,
                        "--size",
                        &format!("{}x{}", size, size),
                    ])
                    .output();
                let d = match outp {
                    Ok(o) if o.status.success() => {
                        parse(&String::from_utf8_lossy(&o.stdout)).unwrap_or(Value::Null)
                    }
                    _ => continue,
                };
                let cells: Vec<String> = d
                    .get("ideal_rows")
                    .and_then(|v| v.as_arr())
                    .map(|rows| {
                        rows.iter()
                            .flat_map(|row| {
                                row.as_str()
                                    .unwrap_or("")
                                    .split(',')
                                    .map(|c| c.to_string())
                                    .collect::<Vec<_>>()
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let filled = cells.iter().filter(|c| !c.starts_with("empty")).count();
                let pr = crate::json::obj(vec![
                    ("cells", Value::Float((size * size) as f64)),
                    (
                        "rules",
                        Value::Float(
                            d.get("rules")
                                .and_then(|v| v.as_arr())
                                .map(|a| a.len())
                                .unwrap_or(0) as f64,
                        ),
                    ),
                    (
                        "prompt_chars",
                        Value::Float(
                            d.get("prompt")
                                .and_then(|v| v.as_str())
                                .unwrap_or("")
                                .chars()
                                .count() as f64,
                        ),
                    ),
                    (
                        "filled_fraction",
                        Value::Float(if cells.is_empty() {
                            0.0
                        } else {
                            filled as f64 / cells.len() as f64
                        }),
                    ),
                ]);
                ps.push(pr.clone());
                rows.push((size, pr));
            }
            if !ps.is_empty() {
                let mut entry = crate::json::obj(vec![("n_ok", Value::int(ps.len() as i64))]);
                if let Value::Obj(m) = &ps[0] {
                    for (k, _) in m {
                        let mean = py_sum(ps.iter().map(|p| p.get(k).unwrap().as_f64().unwrap()))
                            / ps.len() as f64;
                        entry.set(&format!("mean_{}", k), Value::Float(mean));
                    }
                }
                per.set(&size.to_string(), entry);
            }
        }
        let mono = if rows.is_empty() {
            Value::Obj(Vec::new())
        } else {
            let mut m = Value::Obj(Vec::new());
            for k in ["rules", "prompt_chars", "filled_fraction"] {
                m.set(
                    k,
                    opt_float(spearman(
                        &rows.iter().map(|r| r.0 as f64).collect::<Vec<_>>(),
                        &rows
                            .iter()
                            .map(|r| r.1.get(k).unwrap().as_f64().unwrap())
                            .collect::<Vec<_>>(),
                    )),
                );
            }
            m
        };
        spatial.set(
            fam,
            crate::json::obj(vec![
                ("per_size", per),
                ("spearman_size_vs_proxy", mono),
                ("n_tasks", Value::int(rows.len() as i64)),
            ]),
        );
    }
    out.set("spatial", spatial);
    out
}
