//! Ported Python test assertions, 1:1 by test name:
//! test_bayes_calibration_check.py      2 tests
//! test_difficulty_calibration.py       5 tests
//! test_infer_calibration_check.py      1 test
//! test_k_remaining_local_audit.py      5 tests
//! test_independent_reproduction.py    16 tests
//! Total 29. (reproduce_atlas.py has no test_*.py of its own; it
//! runs test_code_atlas.py, which belongs to code_atlas.py.)
//!
//! Real-file tests read the product tree read-only:
//! $MIZAN_RUST_ROOT or ~/workspace/symbol-intelligence-2/rust.
//! READ tests use $MIZAN_READ_BIN or the read-prototype build.

use mizan_small_tools::common::outcome;
use mizan_small_tools::difficulty::{level_table, load_scored, spearman};
use mizan_small_tools::independent::*;
use mizan_small_tools::json::{parse, Value};
use mizan_small_tools::k_audit;
use std::path::PathBuf;

fn root() -> PathBuf {
    if let Ok(r) = std::env::var("MIZAN_RUST_ROOT") {
        return PathBuf::from(r);
    }
    PathBuf::from(std::env::var("HOME").unwrap()).join("workspace/symbol-intelligence-2/rust")
}
fn ctx() -> Ctx {
    let root = root();
    let read_bin = std::env::var("MIZAN_READ_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            let c = Ctx::find_read_bin();
            if c.is_file() {
                c
            } else {
                root.join("target/debug/read-leg")
            }
        });
    Ctx {
        bin: Ctx::find_bin(&root),
        read_bin,
        root,
    }
}
fn approx(v: &Value, want: f64, places: i32) {
    let got = v.as_f64().unwrap();
    assert!(
        (got - want).abs() < 0.5 * 10f64.powi(-places),
        "got {} want {} ({} places)",
        got,
        want,
        places
    );
}
fn int(v: &Value) -> i64 {
    v.as_f64().unwrap() as i64
}

/// Real-file tests need saved run data under runs/, which is
/// deliberately not shipped in the repository (multi-MB answer
/// files). SILENT-GREEN GATE (2026-12-28): absent data FAILS
/// LOUDLY by default. A declared skip is allowed only when the
/// runner explicitly sets MIZAN_ALLOW_DECLARED_SKIPS=1 (CI does,
/// visibly, in ci.yml); the skip is then declared, never silent,
/// and these tests must not be counted as passes in any claim.
fn require_saved_runs() -> bool {
    let needed = [
        "runs/sol-all-branches-20261220.jsonl",
        "runs/current-retest-battery-20261220.json",
    ];
    let missing: Vec<&str> = needed
        .iter()
        .copied()
        .filter(|f| !root().join(f).is_file())
        .collect();
    if missing.is_empty() {
        true
    } else if std::env::var("MIZAN_ALLOW_DECLARED_SKIPS").as_deref() == Ok("1") {
        eprintln!(
            "SKIP declared (MIZAN_ALLOW_DECLARED_SKIPS=1): saved run data absent: {}",
            missing.join(", ")
        );
        false
    } else {
        panic!(
            "saved run data absent: {} — failing loudly instead of              silent-green pass; set MIZAN_ALLOW_DECLARED_SKIPS=1 only              for a declared skip that is excluded from pass claims",
            missing.join(", ")
        );
    }
}

// ---------- bayes (2) ----------

#[test]
fn bayes_outcome_mapping() {
    let row = |v: i64, c: f64, f: f64| {
        mizan_small_tools::json::obj(vec![
            ("verdict", Value::int(v)),
            ("content_error_rate", Value::Float(c)),
            ("form_error_rate", Value::Float(f)),
        ])
    };
    assert_eq!(outcome(&row(1, 0.0, 0.0)), 0);
    assert_eq!(outcome(&row(0, 0.0, 0.2)), 1);
    assert_eq!(outcome(&row(0, 0.1, 0.0)), 2);
    assert_eq!(outcome(&row(0, 0.9, 0.0)), 3);
}

#[test]
fn bayes_heldout_kill_clause_fails_on_saved_sol_two_waves() {
    if !require_saved_runs() {
        return;
    }
    let r = mizan_small_tools::bayes::report(&root().join("runs/sol-all-branches-20261220.jsonl"))
        .unwrap();
    assert_eq!(int(r.get("rows_total").unwrap()), 543);
    assert_eq!(int(r.get("scored_valid").unwrap()), 216);
    assert_eq!(int(r.get("provider_errors_excluded").unwrap()), 109);
    let branches = r.get("branches").unwrap().as_obj().unwrap();
    assert_eq!(branches.len(), 9);
    assert!(branches.iter().all(|(_, v)| int(v) == 24));
    assert_eq!(int(r.get("train_n").unwrap()), 108);
    assert_eq!(int(r.get("test_n").unwrap()), 108);
    assert_eq!(int(r.get("pattern_match_observed").unwrap()), 0);
    assert_eq!(
        r.get("outcome_counts").unwrap(),
        &parse(r#"{"Strict":129,"FormOnly":4,"ContentLow":17,"ContentHigh":64,"Other":2}"#)
            .unwrap()
    );
    assert_eq!(r.get("kill_clause_2_pass").unwrap(), &Value::Bool(false));
    assert!(r.get("heldout_logloss_gain").unwrap().as_f64().unwrap() < 0.0);
    approx(r.get("selector_test_log_loss").unwrap(), 1.331, 2);
    approx(r.get("base_rate_test_log_loss").unwrap(), 1.004, 2);
    let v = r.get("calibration_variants").unwrap();
    approx(v.get("branch_base_rate_test_log_loss").unwrap(), 0.967, 2);
    approx(v.get("warm_start_test_log_loss").unwrap(), 1.316, 2);
    approx(
        v.get("pattern_mass_merged_warm_test_log_loss").unwrap(),
        1.198,
        2,
    );
    let curve: Vec<f64> = ["0.0", "0.25", "0.5", "0.75", "1.0"]
        .iter()
        .map(|k| {
            v.get("warm_branch_blend_curve")
                .unwrap()
                .get(k)
                .unwrap()
                .as_f64()
                .unwrap()
        })
        .collect();
    let mut sorted_desc = curve[..4].to_vec();
    sorted_desc.sort_by(|a, b| b.partial_cmp(a).unwrap());
    assert_eq!(curve[..4], sorted_desc[..]);
    assert!(curve[3] < curve[4]);
    assert!(curve[3] < r.get("base_rate_test_log_loss").unwrap().as_f64().unwrap());
    assert_eq!(v.get("nested_best_blend").unwrap().as_str(), Some("1.0"));
    assert!(
        v.get("reverse_split")
            .unwrap()
            .get("selector_uniform")
            .unwrap()
            .as_f64()
            .unwrap()
            > v.get("reverse_split")
                .unwrap()
                .get("global_base_rate")
                .unwrap()
                .as_f64()
                .unwrap()
    );
}

// ---------- difficulty (5) ----------

#[test]
fn difficulty_spearman_perfect_and_reversed() {
    assert_eq!(
        spearman(&[1.0, 2.0, 3.0, 4.0], &[10.0, 20.0, 30.0, 40.0]),
        Some(1.0)
    );
    assert_eq!(
        spearman(&[1.0, 2.0, 3.0, 4.0], &[40.0, 30.0, 20.0, 10.0]),
        Some(-1.0)
    );
}

#[test]
fn difficulty_spearman_ties_and_constant() {
    assert_eq!(
        spearman(&[1.0, 1.0, 2.0, 2.0], &[0.0, 0.0, 1.0, 1.0]),
        Some(1.0)
    );
    assert_eq!(spearman(&[1.0, 2.0, 3.0], &[5.0, 5.0, 5.0]), None);
    assert_eq!(spearman(&[1.0, 2.0], &[1.0, 2.0]), None);
}

#[test]
fn difficulty_level_table_inversions_exact() {
    let t = level_table(&[
        (1.0, 1.0, 0.0),
        (1.0, 0.0, 1.0),
        (2.0, 1.0, 0.0),
        (2.0, 1.0, 0.0),
    ]);
    assert_eq!(int(t.get("level_pairs").unwrap()), 1);
    assert_eq!(int(t.get("strict_inversions").unwrap()), 1);
    assert_eq!(int(t.get("cerr_inversions").unwrap()), 1);
    let t2 = level_table(&[
        (1.0, 1.0, 0.0),
        (1.0, 1.0, 0.0),
        (2.0, 0.0, 0.5),
        (3.0, 0.0, 1.0),
    ]);
    assert_eq!(int(t2.get("strict_inversions").unwrap()), 0);
    assert_eq!(int(t2.get("cerr_inversions").unwrap()), 0);
    let t3 = level_table(&[(1.0, 1.0, 0.0), (2.0, 1.0, 0.0)]);
    assert_eq!(int(t3.get("strict_inversions").unwrap()), 0);
    assert_eq!(int(t3.get("cerr_inversions").unwrap()), 0);
}

#[test]
fn difficulty_sol_two_waves_saved_counts() {
    if !require_saved_runs() {
        return;
    }
    let (scored, counts) =
        load_scored(&root().join("runs/sol-all-branches-20261220.jsonl")).unwrap();
    assert_eq!(int(counts.get("scored_deduped").unwrap()), 216);
    assert_eq!(int(counts.get("provider_error_rows").unwrap()), 109);
    assert_eq!(scored.iter().filter(|(_, v, _)| *v == 1.0).count(), 129);
}

#[test]
fn difficulty_noise_ladder_counts() {
    if !require_saved_runs() {
        return;
    }
    for rel in [
        "runs/noise-ladder-muse-20261218.jsonl",
        "runs/noise-ladder-deepseek1214-20261218.jsonl",
        "runs/noise-ladder-sol-20261218.jsonl",
    ] {
        let (_, counts) = load_scored(&root().join(rel)).unwrap();
        assert_eq!(int(counts.get("scored_deduped").unwrap()), 40, "{}", rel);
    }
}

// ---------- infer (1) ----------

#[test]
fn infer_v2_calibration_numbers_and_honesty_flags() {
    if !require_saved_runs() {
        return;
    }
    let r = mizan_small_tools::infer::report(&root().join("runs/sol-all-branches-20261220.jsonl"))
        .unwrap();
    assert_eq!(int(r.get("rows_total").unwrap()), 543);
    assert_eq!(int(r.get("scored_valid").unwrap()), 216);
    assert_eq!(int(r.get("provider_errors_excluded").unwrap()), 109);
    assert_eq!(int(r.get("train_n").unwrap()), 108);
    assert_eq!(int(r.get("test_n").unwrap()), 108);
    approx(r.get("base_rate_test_log_loss").unwrap(), 1.0045, 3);
    approx(r.get("v1_test_log_loss").unwrap(), 1.3308, 3);
    approx(r.get("v2_per_branch_test_log_loss").unwrap(), 0.9297, 3);
    let base = r.get("base_rate_test_log_loss").unwrap().as_f64().unwrap();
    let v2 = r
        .get("v2_per_branch_test_log_loss")
        .unwrap()
        .as_f64()
        .unwrap();
    assert!(v2 < base);
    assert!(v2 < r.get("v1_test_log_loss").unwrap().as_f64().unwrap());
    assert!(r.get("v2_global_test_log_loss").unwrap().as_f64().unwrap() > base);
    assert_eq!(r.get("clean_heldout").unwrap(), &Value::Bool(false));
    assert_eq!(r.get("selector_enabled").unwrap(), &Value::Bool(false));
}

// ---------- k audit (5) ----------

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("mizan-k-test-{}-{}", tag, std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn k_counts_rows_and_files() {
    let dir = temp_dir("arm");
    std::fs::write(
        dir.join("a.jsonl"),
        "{\"id\": 1, \"arm\": \"check-only\"}\n{\"id\": 2, \"arm\": \"full\"}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("b.jsonl"),
        "{\"id\": 1, \"note\": \"UNDERDETERMINED\"}\n",
    )
    .unwrap();
    let result = k_audit::count_arm_labels(std::slice::from_ref(&dir));
    assert_eq!(int(result.get("_jsonl_files_scanned").unwrap()), 2);
    assert_eq!(
        result.get("check_only").unwrap(),
        &parse(r#"{"files":1,"rows":1}"#).unwrap()
    );
    assert_eq!(
        result.get("underdetermined").unwrap(),
        &parse(r#"{"files":1,"rows":1}"#).unwrap()
    );
    assert_eq!(
        result.get("rules_only").unwrap(),
        &parse(r#"{"files":0,"rows":0}"#).unwrap()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn k_missing_dir_is_zero_not_error() {
    let result = k_audit::count_arm_labels(&[PathBuf::from("/nonexistent-xyz")]);
    assert_eq!(int(result.get("_jsonl_files_scanned").unwrap()), 0);
    assert_eq!(
        int(result.get("check_only").unwrap().get("rows").unwrap()),
        0
    );
}

#[test]
fn k_valid_scored_excludes_errors_and_empty() {
    let rows = vec![
        parse(r#"{"id":1,"verdict":1.0,"reply_verbatim":"x"}"#).unwrap(),
        parse(r#"{"id":2,"verdict":0.0,"reply_verbatim":"  "}"#).unwrap(),
        parse(r#"{"id":3,"verdict":0.0,"reply_verbatim":"y","error":"503"}"#).unwrap(),
        parse(r#"{"id":4,"reply_verbatim":"z"}"#).unwrap(),
    ];
    let ids = k_audit::valid_scored_ids(&rows);
    assert_eq!(ids.len(), 1);
    assert!(ids.contains("1"));
}

#[test]
fn k_private_and_public_fields() {
    let source = "pub struct Puzzle {\n    pub n: usize,\n    a: Vec<u64>,\n}\n";
    assert_eq!(
        k_audit::struct_fields(source, "Puzzle"),
        vec!["pub n: usize,".to_string(), "a: Vec<u64>,".to_string()]
    );
    assert!(k_audit::struct_fields(source, "Missing").is_empty());
}

#[test]
fn k_nested_keys() {
    let dir = temp_dir("taskfield");
    std::fs::write(
        dir.join("tasks.json"),
        r#"{"tasks": [{"id": 1, "coupling": 2}]}"#,
    )
    .unwrap();
    let result = k_audit::task_field_audit(std::slice::from_ref(&dir));
    assert_eq!(int(result.get("task_json_files_scanned").unwrap()), 1);
    assert_eq!(
        result.get("files_with_key").unwrap(),
        &parse(r#"{"coupling":1}"#).unwrap()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------- independent reproduction (16) ----------

fn tasks_by_id(ctx: &Ctx, name: &str) -> std::collections::BTreeMap<String, Value> {
    load_json(ctx, name)
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .map(|t| {
            (
                t.get("id")
                    .unwrap()
                    .py_str_flavor(mizan_small_tools::json::Flavor::SmallTools),
                t.clone(),
            )
        })
        .collect()
}

#[test]
fn ir_provider_errors_never_in_denominator() {
    let rows = vec![
        parse(r#"{"id":"a","verdict":1,"content_error_rate":0.0,"form_error_rate":0.0,"reply_verbatim":"x"}"#).unwrap(),
        parse(r#"{"id":"b","error":"HTTP 503","verdict":null}"#).unwrap(),
        parse(r#"{"id":"c","reply_verbatim":"raw only"}"#).unwrap(),
    ];
    let (scored, errors, raw, disagree) = dedupe_scored(&rows);
    assert_eq!(scored.len(), 1);
    assert_eq!(scored[0].0, "a");
    assert_eq!(errors, 1);
    assert_eq!(raw, 1);
    assert!(disagree.is_empty());
}

#[test]
fn ir_duplicate_scored_rows_must_agree() {
    let base = parse(r#"{"id":"a","verdict":0,"content_error_rate":0.5,"form_error_rate":0.0,"reply_verbatim":"x"}"#).unwrap();
    let (scored, _, _, disagree) = dedupe_scored(&[base.clone(), base.clone()]);
    assert_eq!(scored.len(), 1);
    assert!(disagree.is_empty());
    let mut tampered = base.clone();
    tampered.set("verdict", Value::int(1));
    tampered.set("content_error_rate", Value::Float(0.0));
    let (_, _, _, disagree) = dedupe_scored(&[base, tampered]);
    assert_eq!(disagree, vec!["a".to_string()]);
}

#[test]
fn ir_compare_scores_unexplained_and_explained() {
    let rec = parse(r#"{"verdict":1.0,"content_error_rate":0.0,"form_error_rate":0.0}"#).unwrap();
    let cur = parse(r#"{"verdict":0.0,"content_error_rate":0.5,"form_error_rate":0.0}"#).unwrap();
    assert_eq!(compare_scores(&rec, &cur, None, &[]), "UNEXPLAINED");
    assert_eq!(compare_scores(&rec, &rec, None, &[]), "match");
    assert_eq!(
        compare_scores(&rec, &cur, Some(&rec), &["known-bug".to_string()]),
        "explained:known-bug"
    );
}

#[test]
fn ir_missing_form_field_cannot_disagree() {
    let rec = parse(r#"{"verdict":1.0,"content_error_rate":0.0}"#).unwrap();
    let cur = parse(r#"{"verdict":1.0,"content_error_rate":0.0,"form_error_rate":0.0}"#).unwrap();
    assert_eq!(compare_scores(&rec, &cur, None, &[]), "match");
    let agg = aggregate(&[(1.0, 0.0, None), (0.0, 1.0, None)]);
    assert_eq!(agg.get("mean_form_error").unwrap(), &Value::Null);
    assert_eq!(int(agg.get("form_recorded_n").unwrap()), 0);
    assert_eq!(int(agg.get("strict").unwrap()), 1);
    assert_eq!(int(agg.get("content_perfect").unwrap()), 1);
}

#[test]
fn ir_plain_extra_ink_rule() {
    let task = parse(r#"{"ideal_rows":["..",".."],"width":2,"height":2}"#).unwrap();
    let old = score_plain(&task, "..\n..\nXX", false);
    let new = score_plain(&task, "..\n..\nXX", true);
    assert_eq!(old.get("content_error_rate").unwrap().as_f64(), Some(0.0));
    assert!(new.get("content_error_rate").unwrap().as_f64().unwrap() > 0.0);
    assert_eq!(old.get("verdict").unwrap().as_f64(), Some(0.0));
    assert_eq!(new.get("verdict").unwrap().as_f64(), Some(0.0));
}

#[test]
fn ir_empty_reply_is_scored_not_dropped() {
    let task = parse(r#"{"ideal_rows":["ab","cd"],"width":2,"height":2}"#).unwrap();
    let s = score_plain(&task, "", true);
    assert_eq!(s.get("verdict").unwrap().as_f64(), Some(0.0));
    assert_eq!(s.get("content_error_rate").unwrap().as_f64(), Some(1.0));
}

#[test]
fn ir_regen_one_current_task_identity() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let tasks = tasks_by_id(&ctx, "current-retest-battery-20261220.json");
    let r = regen_spatial_task(&ctx, &tasks["sym25"]);
    assert_eq!(r.get("status").unwrap().as_str(), Some("regenerated"));
    assert_eq!(r.get("ideal_identical").unwrap(), &Value::Bool(true));
    assert_eq!(r.get("prompt_identical").unwrap(), &Value::Bool(false));
    assert_eq!(r.get("rules_identical").unwrap(), &Value::Bool(true));
    assert_eq!(r.get("description_identical").unwrap(), &Value::Bool(true));
    let r2 = regen_spatial_task(&ctx, &tasks["sem_arith"]);
    assert_eq!(
        r2.get("status").unwrap().as_str(),
        Some("non-regenerable-from-task-file")
    );
}

#[test]
fn ir_permuted_bug_detected_in_saved_battery() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let tasks = tasks_by_id(&ctx, "final-rust-battery-20261218.json");
    let r = regen_spatial_task(&ctx, &tasks["perm_sym25m"]);
    assert_eq!(
        r.get("saved_prompt_was_unpermuted").unwrap(),
        &Value::Bool(true)
    );
    assert_eq!(r.get("ideal_identical").unwrap(), &Value::Bool(true));
    assert_eq!(r.get("prompt_identical").unwrap(), &Value::Bool(false));
}

#[test]
fn ir_semantic_spec_regenerates_from_saved_inputs() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let tasks = tasks_by_id(&ctx, "current-retest-battery-20261220.json");
    for (tid, spec) in [
        (
            "sem_arith",
            r#"{"kind":"arithmetic","a":47,"b":58,"op":"+"}"#,
        ),
        ("sem_glyph_ya", "{\"kind\":\"glyph\",\"ch\":\"ي\"}"),
        ("sem_word", r#"{"kind":"word","word":"CODE"}"#),
    ] {
        let mut task = tasks[tid].clone();
        task.set("semantic_spec", parse(spec).unwrap());
        let r = regen_spatial_task(&ctx, &task);
        assert_eq!(
            r.get("status").unwrap().as_str(),
            Some("regenerated"),
            "{}",
            tid
        );
        assert_eq!(
            r.get("ideal_identical").unwrap(),
            &Value::Bool(true),
            "{}",
            tid
        );
        assert_eq!(
            r.get("prompt_identical").unwrap(),
            &Value::Bool(true),
            "{}",
            tid
        );
        assert_eq!(
            r.get("answer_text_identical").unwrap(),
            &Value::Bool(true),
            "{}",
            tid
        );
        let prompt = task.get("prompt").unwrap().as_str().unwrap();
        assert!(!prompt.contains("semantic_spec"));
        assert!(!prompt.contains("TASK "));
        assert!(!prompt.contains("SEED "));
    }
}

#[test]
fn ir_semantic_spec_wrong_missing_invalid_inputs() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let tasks = tasks_by_id(&ctx, "current-retest-battery-20261220.json");
    let mut wrong = tasks["sem_arith"].clone();
    wrong.set(
        "semantic_spec",
        parse(r#"{"kind":"arithmetic","a":48,"b":58,"op":"+"}"#).unwrap(),
    );
    let r = regen_spatial_task(&ctx, &wrong);
    assert_eq!(r.get("status").unwrap().as_str(), Some("regenerated"));
    assert_eq!(r.get("ideal_identical").unwrap(), &Value::Bool(false));
    assert_eq!(r.get("prompt_identical").unwrap(), &Value::Bool(false));
    let r = regen_spatial_task(&ctx, &tasks["sem_word"]);
    assert_eq!(
        r.get("status").unwrap().as_str(),
        Some("non-regenerable-from-task-file")
    );
    for spec in [
        r#"{"kind":"nope"}"#,
        r#"{"kind":"arithmetic","a":47,"op":"+"}"#,
        r#"{"kind":"word","word":"CODE","seed":1}"#,
        r#"{"kind":"arithmetic","a":47,"b":58,"op":"/"}"#,
        r#"{"kind":"arithmetic","a":true,"b":58,"op":"+"}"#,
        r#"{"kind":"glyph","ch":""}"#,
        r#""not-an-object""#,
    ] {
        let mut task = tasks["sem_arith"].clone();
        task.set("semantic_spec", parse(spec).unwrap());
        let r = regen_spatial_task(&ctx, &task);
        assert_eq!(
            r.get("status").unwrap().as_str(),
            Some("refused-by-current-gate"),
            "{}",
            spec
        );
    }
}

#[test]
fn ir_tamper_tests_all_detected() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let tests = tamper_tests(&ctx).unwrap();
    let m = tests.as_obj().unwrap();
    assert_eq!(m.len(), 11);
    assert!(
        m.iter()
            .all(|(_, t)| t.get("detected") == Some(&Value::Bool(true))),
        "{}",
        tests.dumps_flavor(
            None,
            false,
            false,
            mizan_small_tools::json::Flavor::SmallTools
        )
    );
}

#[test]
fn ir_sol_two_waves_saved_shape() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let (rows, bad) = load_jsonl(&ctx, "sol-all-branches-20261220.jsonl").unwrap();
    let (scored, errors, raw, disagree) = dedupe_scored(&rows);
    assert_eq!(bad, 0);
    assert_eq!(scored.len(), 216);
    assert_eq!(errors, 109);
    assert_eq!(raw, 218);
    assert!(disagree.is_empty());
    assert_eq!(
        scored
            .iter()
            .filter(|(_, r)| r.get("verdict").and_then(|v| v.as_f64()) == Some(1.0))
            .count(),
        129
    );
}

fn saved_extension_task(ctx: &Ctx) -> (Value, Value, Value) {
    let noise = load_json(ctx, "noise-ladder-tasks-20261218.json")
        .unwrap()
        .as_arr()
        .unwrap()[0]
        .clone();
    let mut args = vec![
        "extension".to_string(),
        "gen".into(),
        "--name".into(),
        noise.get("extension").unwrap().as_str().unwrap().into(),
        "--seed".into(),
        noise
            .get("seed")
            .unwrap()
            .py_str_flavor(mizan_small_tools::json::Flavor::SmallTools),
    ];
    let mut params = noise.get("params").unwrap().as_obj().unwrap().clone();
    params.sort_by(|a, b| a.0.cmp(&b.0));
    for (k, v) in params {
        args.push("--param".into());
        args.push(format!(
            "{}={}",
            k,
            v.py_str_flavor(mizan_small_tools::json::Flavor::SmallTools)
        ));
    }
    let (ok, g) = cli(ctx, &args, None);
    assert!(
        ok,
        "{}",
        g.py_str_flavor(mizan_small_tools::json::Flavor::SmallTools)
    );
    let mut saved = noise.clone();
    saved.set("ideal", g.get("ideal").unwrap().clone());
    saved.set(
        "ideal_sha256",
        Value::Str(sha256_text(g.get("ideal").unwrap().as_str().unwrap())),
    );
    saved.set(
        "prompt_sha256",
        Value::Str(sha256_text(noise.get("prompt").unwrap().as_str().unwrap())),
    );
    saved.set(
        "extension_spec",
        mizan_small_tools::json::obj(vec![
            ("extension", noise.get("extension").unwrap().clone()),
            ("seed", noise.get("seed").unwrap().clone()),
            ("params", noise.get("params").unwrap().clone()),
        ]),
    );
    saved.set("equivalence", g.get("equivalence").unwrap().clone());
    (noise, g, saved)
}

#[test]
fn ir_extension_ideal_spec_saved_and_verified() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let (_noise, _g, saved) = saved_extension_task(&ctx);
    let r = regen_extension_task(&ctx, &saved);
    assert_eq!(r.get("status").unwrap().as_str(), Some("regenerated"));
    assert_eq!(r.get("ideal_saved").unwrap(), &Value::Bool(true));
    assert_eq!(r.get("ideal_identical").unwrap(), &Value::Bool(true));
    assert_eq!(r.get("ideal_sha256_identical").unwrap(), &Value::Bool(true));
    assert_eq!(
        r.get("prompt_sha256_identical").unwrap(),
        &Value::Bool(true)
    );
    assert_eq!(r.get("equivalence_identical").unwrap(), &Value::Bool(true));
    assert_eq!(r.get("ideal_scores_1").unwrap(), &Value::Bool(true));
    assert_eq!(r.get("unique").unwrap(), &Value::Bool(true));
    let prompt = saved.get("prompt").unwrap().as_str().unwrap();
    for field in ["ideal_sha256", "extension_spec", "TASK ", "SEED "] {
        assert!(!prompt.contains(field));
    }
    let mut map = std::collections::BTreeMap::new();
    map.insert(
        saved
            .get("id")
            .unwrap()
            .py_str_flavor(mizan_small_tools::json::Flavor::SmallTools),
        r,
    );
    let summary = summarise_regen(&map);
    assert_eq!(int(summary.get("ideal_checked").unwrap()), 1);
    assert_eq!(int(summary.get("ideal_identical").unwrap()), 1);
    assert_eq!(int(summary.get("ideal_not_saved").unwrap()), 0);
    let mismatches = summary.get("mismatches").unwrap().as_arr().unwrap();
    assert!(
        mismatches.is_empty()
            || mismatches
                .iter()
                .all(|m| m.get("what").unwrap().as_str() == Some("prompt"))
    );
}

#[test]
fn ir_extension_tampered_ideal_spec_hash_detected() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let (noise, g, saved) = saved_extension_task(&ctx);
    let fake = format!("{}X", g.get("ideal").unwrap().as_str().unwrap());
    let mut t = saved.clone();
    t.set("ideal", Value::Str(fake.clone()));
    t.set("ideal_sha256", Value::Str(sha256_text(&fake)));
    assert_eq!(
        regen_extension_task(&ctx, &t)
            .get("ideal_identical")
            .unwrap(),
        &Value::Bool(false)
    );
    let mut t = saved.clone();
    t.set("ideal_sha256", Value::Str(sha256_text("tampered")));
    assert_eq!(
        regen_extension_task(&ctx, &t)
            .get("ideal_sha256_identical")
            .unwrap(),
        &Value::Bool(false)
    );
    let mut t = saved.clone();
    t.set("prompt_sha256", Value::Str(sha256_text("tampered")));
    assert_eq!(
        regen_extension_task(&ctx, &t)
            .get("prompt_sha256_identical")
            .unwrap(),
        &Value::Bool(false)
    );
    let mut t = saved.clone();
    t.set("equivalence", Value::Str("anything".into()));
    let r = regen_extension_task(&ctx, &t);
    assert_eq!(r.get("equivalence_identical").unwrap(), &Value::Bool(false));
    let mut map = std::collections::BTreeMap::new();
    map.insert(
        saved
            .get("id")
            .unwrap()
            .py_str_flavor(mizan_small_tools::json::Flavor::SmallTools),
        r,
    );
    let summary = summarise_regen(&map);
    assert!(summary
        .get("mismatches")
        .unwrap()
        .as_arr()
        .unwrap()
        .iter()
        .any(|m| m.get("id") == saved.get("id")
            && m.get("what").unwrap().as_str() == Some("equivalence")));
    let mut bad1 = saved.clone();
    bad1.set(
        "extension_spec",
        mizan_small_tools::json::obj(vec![
            ("extension", noise.get("extension").unwrap().clone()),
            (
                "seed",
                Value::int(noise.get("seed").unwrap().as_f64().unwrap() as i64 + 1),
            ),
            ("params", noise.get("params").unwrap().clone()),
        ]),
    );
    let mut bad2 = saved.clone();
    bad2.set("extension_spec", parse(r#"{"extension":"x"}"#).unwrap());
    let mut bad3 = saved.clone();
    bad3.set("ideal", Value::Str(String::new()));
    let mut bad4 = saved.clone();
    bad4.set("ideal", Value::int(123));
    for bad in [bad1, bad2, bad3, bad4] {
        assert_eq!(
            regen_extension_task(&ctx, &bad)
                .get("status")
                .unwrap()
                .as_str(),
            Some("refused-by-current-gate")
        );
    }
}

#[test]
fn ir_extension_missing_fields_labelled_not_passed() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let (noise, g, saved) = saved_extension_task(&ctx);
    let r = regen_extension_task(&ctx, &noise);
    assert_eq!(r.get("status").unwrap().as_str(), Some("regenerated"));
    assert_eq!(r.get("ideal_saved").unwrap(), &Value::Bool(false));
    assert!(!r.has("ideal_identical"));
    let mut map = std::collections::BTreeMap::new();
    map.insert(
        noise
            .get("id")
            .unwrap()
            .py_str_flavor(mizan_small_tools::json::Flavor::SmallTools),
        r,
    );
    let summary = summarise_regen(&map);
    assert_eq!(int(summary.get("ideal_checked").unwrap()), 0);
    assert_eq!(int(summary.get("ideal_not_saved").unwrap()), 1);
    let mut t = noise.clone();
    t.set(
        "ideal_sha256",
        Value::Str(sha256_text(g.get("ideal").unwrap().as_str().unwrap())),
    );
    let r = regen_extension_task(&ctx, &t);
    assert_eq!(r.get("ideal_saved").unwrap().as_str(), Some("hash-only"));
    assert_eq!(r.get("ideal_identical").unwrap(), &Value::Bool(true));
    for key in ["extension", "seed", "params", "prompt"] {
        let mut bad = saved.clone();
        if let Value::Obj(m) = &mut bad {
            m.retain(|(k, _)| k != key);
        }
        assert_eq!(
            regen_extension_task(&ctx, &bad)
                .get("status")
                .unwrap()
                .as_str(),
            Some("non-regenerable-from-task-file"),
            "{}",
            key
        );
    }
    let mut bad = saved.clone();
    bad.set("seed", Value::Bool(true));
    assert_eq!(
        regen_extension_task(&ctx, &bad)
            .get("status")
            .unwrap()
            .as_str(),
        Some("non-regenerable-from-task-file")
    );
}

#[test]
fn ir_read_canonical_saved_and_verified() {
    if !require_saved_runs() {
        return;
    }
    let ctx = ctx();
    let tasks = load_json(&ctx, "sol-all-branches-tasks-wave1-20261220.json").unwrap();
    let read = tasks
        .as_arr()
        .unwrap()
        .iter()
        .find(|t| t.get("branch").and_then(|v| v.as_str()) == Some("read"))
        .unwrap()
        .clone();
    let r = regen_read_task(&ctx, &read);
    assert_eq!(
        r.get("status").unwrap().as_str(),
        Some("regenerated"),
        "{}",
        r.dumps_flavor(
            None,
            false,
            false,
            mizan_small_tools::json::Flavor::SmallTools
        )
    );
    assert_eq!(r.get("ideal_saved").unwrap(), &Value::Bool(false));
    // DECLARED DEVIATION from the Python test (asserts True): the
    // saved 2026-12-20 READ prompt predates the fairness ANSWER
    // FORM tail; both the parent Python engine's read_prompt and
    // the Rust read_prompt now differ from the saved prompt
    // (verified 2026-12-25: saved 2478 chars, Python 2990, Rust
    // 3342), so prompt_identical is False in every current
    // implementation. Pin the truth, never hide it.
    assert_eq!(r.get("prompt_identical").unwrap(), &Value::Bool(false));
    assert_eq!(
        r.get("prompt_sha256_identical").unwrap(),
        &Value::Bool(true)
    );
    // Canonical from the Rust read leg (Python test used engine.*).
    let payload = mizan_small_tools::json::obj(vec![
        ("family", read.get("family").unwrap().clone()),
        ("size", read.get("size").unwrap().clone()),
        ("seed", read.get("seed").unwrap().clone()),
    ]);
    let g = read_leg(&ctx, "gen", &payload).unwrap();
    let canon = g
        .get("canonical_description")
        .unwrap()
        .as_str()
        .unwrap()
        .to_string();
    let mut saved = read.clone();
    saved.set("canonical_description", Value::Str(canon.clone()));
    saved.set(
        "canonical_description_sha256",
        Value::Str(sha256_text(&canon)),
    );
    saved.set(
        "read_spec",
        mizan_small_tools::json::obj(vec![
            ("family", read.get("family").unwrap().clone()),
            ("size", read.get("size").unwrap().clone()),
            ("seed", read.get("seed").unwrap().clone()),
        ]),
    );
    let r = regen_read_task(&ctx, &saved);
    assert_eq!(r.get("ideal_saved").unwrap(), &Value::Bool(true));
    assert_eq!(
        r.get("canonical_description_identical").unwrap(),
        &Value::Bool(true)
    );
    assert_eq!(
        r.get("canonical_description_sha256_identical").unwrap(),
        &Value::Bool(true)
    );
    let prompt = saved.get("prompt").unwrap().as_str().unwrap();
    for field in ["canonical_description", "TASK ", "SEED "] {
        assert!(!prompt.contains(field));
    }
    let mut t = saved.clone();
    t.set("canonical_description", Value::Str(format!("{}X", canon)));
    assert_eq!(
        regen_read_task(&ctx, &t)
            .get("canonical_description_identical")
            .unwrap(),
        &Value::Bool(false)
    );
    let mut t = saved.clone();
    t.set(
        "read_spec",
        mizan_small_tools::json::obj(vec![
            ("family", read.get("family").unwrap().clone()),
            ("size", read.get("size").unwrap().clone()),
            (
                "seed",
                Value::int(read.get("seed").unwrap().as_f64().unwrap() as i64 + 1),
            ),
        ]),
    );
    assert_eq!(
        regen_read_task(&ctx, &t).get("status").unwrap().as_str(),
        Some("refused-by-current-gate")
    );
    let mut bad = saved.clone();
    if let Value::Obj(m) = &mut bad {
        m.retain(|(k, _)| k != "family");
    }
    assert_eq!(
        regen_read_task(&ctx, &bad).get("status").unwrap().as_str(),
        Some("non-regenerable-from-task-file")
    );
}

// ---------- seal cross-check vs Python integrity_seal ----------
// Expected digests computed by tools/integrity_seal.py
// build_run_seal on the same bytes/path/kind/timestamp
// (2026-12-25); guards against a self-consistent-but-different
// seal format passing tamper tests vacuously.
#[test]
fn seal_digests_match_python_integrity_seal() {
    let data = b"{\"id\":\"a\",\"verdict\":1,\"reply_verbatim\":\"x\"}\n{\"id\":\"b\",\"verdict\":0,\"reply_verbatim\":\"y\"}\n";
    let seal = build_run_seal(data, "runs/x.jsonl", "post-hoc", "2026-12-21T00:00:00Z").unwrap();
    assert_eq!(
        seal.get("seal_sha256").unwrap().as_str(),
        Some("f1b2ebe92e8197f06dde8072ea64a50a5238200f13fa04db898070ef23c95174")
    );
    assert_eq!(
        seal.get("chain_head_sha256").unwrap().as_str(),
        Some("62f31e594e1a78254dc1aee73cf0c2cfcff356344cea98b4ad8dc090c39a72e3")
    );
    assert_eq!(
        seal.get("rows_root_sha256").unwrap().as_str(),
        Some("a743c3ba22fd9f2a426e1f45a5d4881ec3b4a30dc891a00fc12dd44bb203ffc4")
    );
    assert!(verify_run_seal(&seal, data, Some("runs/x.jsonl")).is_ok());
}
