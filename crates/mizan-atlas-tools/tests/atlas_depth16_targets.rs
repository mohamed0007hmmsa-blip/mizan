//! Co-authored targeted tests, rung atlasdepth16 (2026-12-29).
//! One test per selected uncovered target, direct call plus a
//! concrete expected literal, no helpers, no macros beyond the
//! assert macros. Selection: blue/SELECTION.md in the rung dir;
//! the eligible pool supplied 3 targets against T=68 required, so
//! B3 fails honestly and nothing here is counted progress.
//! Bad headline beside every claim: pass 0/11, fail 11/11,
//! headline refused.

use mizan_atlas_tools::json::Value;

#[test]
fn depth16_s07_patterns_mode() {
    let data = mizan_atlas_tools::json::parse(
        "{\"nodes\":[\
         {\"kind\":\"file\",\"lang\":\"rust\",\"crate\":\"c1\",\"degree_by_dimension\":{\"D1_structure\":10}},\
         {\"kind\":\"file\",\"lang\":\"rust\",\"crate\":\"c1\",\"degree_by_dimension\":{\"D1_structure\":10}},\
         {\"kind\":\"file\",\"lang\":\"rust\",\"crate\":\"c1\",\"degree_by_dimension\":{\"D1_structure\":10}}],\
         \"deviation\":7}",
    )
    .ok()
    .expect("fixture parses");
    let result = mizan_atlas_tools::atlas_modes::patterns_mode(&data).expect("mode succeeds");
    assert_eq!(result.get("deviation"), Some(&Value::Int(7)));
    assert_eq!(
        result
            .get("systematic_patterns")
            .and_then(|v| v.as_list())
            .map(|list| list.len()),
        Some(1)
    );
}

#[test]
fn depth16_s24_passed_except_test_denominator() {
    let mut dir_name = String::from("depth16-empty-");
    dir_name.push_str(&std::process::id().to_string());
    let dir = std::env::temp_dir().join(dir_name);
    std::fs::create_dir_all(&dir).expect("temp dir");
    let config = mizan_atlas_tools::atlas_general_gate::GateConfig::default();
    let mut report = mizan_atlas_tools::atlas_general_gate::scan_tree(&dir, &config);
    report.files_scanned = 1;
    report.findings.clear();
    report.skipped_symlinks = 0;
    report.unscanned_test_like_files.clear();
    report.config_suppressed_files.clear();
    report.non_regular_files.clear();
    report.config_errors.clear();
    report.oversized_files.clear();
    report.errors.clear();
    report.resolution_errors.clear();
    report.in_root_cargo_configs.clear();
    report.macro_unexpanded.clear();
    report.parse_errors.clear();
    report.truncated = false;
    assert_eq!(report.passed_except_test_denominator(), true);
}

#[test]
fn depth16_s07_audit_baseline_mode() {
    let mut file_name = String::from("depth16-audit-baseline-");
    file_name.push_str(&std::process::id().to_string());
    file_name.push_str(".json");
    let baseline_path = std::env::temp_dir().join(file_name);
    std::fs::write(&baseline_path, "{}").expect("baseline fixture");
    let data = mizan_atlas_tools::json::parse(
        "{\"nodes\":[],\"edges\":[],\"deviation\":{},\
         \"security_audit\":{\"proof_card_drift\":\"built-drift\"}}",
    )
    .ok()
    .expect("fixture parses");
    let result = mizan_atlas_tools::atlas_modes::audit_baseline_mode(
        &data,
        &baseline_path.to_string_lossy(),
    )
    .expect("mode succeeds");
    assert_eq!(
        result
            .get("security_audit")
            .and_then(|audit| audit.get("proof_card_drift")),
        Some(&Value::Str(String::from("built-drift")))
    );
}
