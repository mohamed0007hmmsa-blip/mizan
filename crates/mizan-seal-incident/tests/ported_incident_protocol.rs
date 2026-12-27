//! Port of tools/test_incident_protocol.py (12 tests) against the
//! pub lib API of mizan-seal-incident::incident, using the real
//! docs/INCIDENT_REGISTRY.json from the product tree
//! (CARGO_MANIFEST_DIR/../../docs/INCIDENT_REGISTRY.json), exactly
//! as the Python test loaded the real registry.
use mizan_seal_incident::incident::{
    registry_sha256, relevant_incidents, validate_incident_review, validate_registry, REGISTRY_REL,
};
use mizan_seal_incident::json::{loads, Value};
use std::collections::HashMap;
use std::path::PathBuf;

fn product_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

fn load_real() -> (Value, Vec<u8>, HashMap<String, Vec<u8>>) {
    let root = product_root();
    let raw = std::fs::read(root.join(REGISTRY_REL)).unwrap();
    let registry = loads(std::str::from_utf8(&raw).unwrap()).unwrap();
    let mut contents = HashMap::new();
    contents.insert(REGISTRY_REL.to_string(), raw.clone());
    for incident in registry.get("incidents").and_then(Value::as_array).unwrap() {
        for control in incident.get("controls").and_then(Value::as_array).unwrap() {
            for path in control
                .get("evidence_paths")
                .and_then(Value::as_array)
                .unwrap()
            {
                let rel = path.as_str().unwrap();
                contents.insert(rel.to_string(), std::fs::read(root.join(rel)).unwrap());
            }
        }
    }
    (registry, raw, contents)
}

fn s(v: &str) -> Value {
    Value::str(v)
}
fn arr(items: Vec<Value>) -> Value {
    Value::Arr(items)
}
fn strs(items: &[&str]) -> Value {
    arr(items.iter().map(|x| s(x)).collect())
}

fn full_review(
    registry: &Value,
    raw: &[u8],
    file_patterns: &[&str],
    claim_types: &[&str],
) -> Value {
    let fp: Vec<String> = file_patterns.iter().map(|x| x.to_string()).collect();
    let ct: Vec<String> = claim_types.iter().map(|x| x.to_string()).collect();
    let relevant = relevant_incidents(registry, &fp, &ct);
    let mut checks = Vec::new();
    for incident in &relevant {
        for control in incident.get("controls").and_then(Value::as_array).unwrap() {
            checks.push(Value::obj(vec![
                ("incident_id", incident.get("id").unwrap().clone()),
                ("control_id", control.get("id").unwrap().clone()),
                ("result", s("pass")),
                (
                    "evidence_path",
                    control
                        .get("evidence_paths")
                        .and_then(Value::as_array)
                        .unwrap()[0]
                        .clone(),
                ),
                ("detail", s("checked against frozen manifest")),
            ]));
        }
    }
    Value::obj(vec![
        ("registry_path", s(REGISTRY_REL)),
        ("registry_sha256", s(&registry_sha256(raw))),
        ("owner", s("worker-a")),
        ("independent_verifier", s("verifier-b")),
        ("claim_types", strs(claim_types)),
        ("file_patterns", strs(file_patterns)),
        (
            "reviewed_incident_ids",
            arr(relevant
                .iter()
                .map(|i| i.get("id").unwrap().clone())
                .collect()),
        ),
        ("checks", arr(checks)),
        (
            "completion_claim",
            Value::obj(vec![
                (
                    "text",
                    s("Checked subset complete for the declared patterns."),
                ),
                ("scope", s("checked_subset")),
                ("checked_files", Value::int(3)),
                ("total_files", Value::int(520)),
                ("denominator", s("30 tasks, 30 valid, 0 provider errors")),
                ("settings", s("same seeds, max thinking, no tools")),
                ("provider_errors_separate", Value::Bool(true)),
                ("failures", Value::int(0)),
                (
                    "limits",
                    s("Checked subset only; residual risks in registry."),
                ),
                (
                    "activity",
                    Value::obj(vec![
                        ("state", s("finished")),
                        ("last_activity", s("gate output re-read")),
                    ]),
                ),
                (
                    "kill_criteria",
                    Value::obj(vec![
                        ("tested", strs(&["subset"])),
                        ("killed", arr(vec![])),
                        ("untested", strs(&["whole project"])),
                    ]),
                ),
                ("settings_verified", Value::Bool(true)),
                ("same_tasks_and_seeds", Value::Bool(true)),
                ("stratified_order", Value::Bool(true)),
                ("contamination_status", s("provider rows; no in-agent rows")),
            ]),
        ),
    ])
}

fn claim_mut(review: &mut Value) -> &mut Value {
    review.get_mut("completion_claim").unwrap()
}

#[test]
fn real_registry_valid_and_machine_controlled() {
    let (registry, _raw, contents) = load_real();
    let summary = validate_registry(&registry, Some(&contents)).unwrap();
    let incidents = summary.get("incidents").and_then(Value::py_int).unwrap();
    let controls = summary.get("controls").and_then(Value::py_int).unwrap();
    assert!(incidents >= 20, "incidents={incidents}");
    assert!(
        controls > incidents,
        "controls={controls} incidents={incidents}"
    );
}

#[test]
fn checklist_only_incident_rejected() {
    let (mut registry, _raw, contents) = load_real();
    if let Some(Value::Arr(incidents)) = registry.get_mut("incidents") {
        if let Some(Value::Arr(controls)) = incidents[0].get_mut("controls") {
            for control in controls.iter_mut() {
                control.set("kind", s("checklist"));
            }
        }
    }
    assert!(validate_registry(&registry, Some(&contents)).is_err());
}

#[test]
fn missing_evidence_path_rejected() {
    let (mut registry, _raw, contents) = load_real();
    if let Some(Value::Arr(incidents)) = registry.get_mut("incidents") {
        if let Some(Value::Arr(controls)) = incidents[0].get_mut("controls") {
            controls[0].set("evidence_paths", strs(&["tools/does_not_exist.py"]));
        }
    }
    assert!(validate_registry(&registry, Some(&contents)).is_err());
}

#[test]
fn full_review_passes() {
    let (registry, raw, contents) = load_real();
    let review = full_review(&registry, &raw, &["README.md"], &["docs", "claim"]);
    let summary = validate_incident_review(&review, &registry, &raw, &contents).unwrap();
    let ids: Vec<&str> = summary
        .get("relevant_incident_ids")
        .and_then(Value::as_array)
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert!(
        ids.contains(&"stale-wording-survived-correction"),
        "{ids:?}"
    );
    assert!(ids.contains(&"diff-match-completeness-fallacy"), "{ids:?}");
}

#[test]
fn forgotten_relevant_incident_rejected() {
    let (registry, raw, contents) = load_real();
    let mut review = full_review(&registry, &raw, &["README.md"], &["docs"]);
    if let Some(Value::Arr(ids)) = review.get_mut("reviewed_incident_ids") {
        ids.retain(|v| v.as_str() != Some("stale-wording-survived-correction"));
    }
    assert!(validate_incident_review(&review, &registry, &raw, &contents).is_err());
}

#[test]
fn unchecked_control_rejected() {
    let (registry, raw, contents) = load_real();
    let mut review = full_review(&registry, &raw, &["README.md"], &["docs"]);
    if let Some(Value::Arr(checks)) = review.get_mut("checks") {
        checks.pop();
    }
    assert!(validate_incident_review(&review, &registry, &raw, &contents).is_err());
}

#[test]
fn self_verification_rejected() {
    let (registry, raw, contents) = load_real();
    let mut review = full_review(&registry, &raw, &["README.md"], &["docs"]);
    review.set("independent_verifier", s("worker-a"));
    assert!(validate_incident_review(&review, &registry, &raw, &contents).is_err());
}

#[test]
fn stale_registry_hash_rejected() {
    let (registry, raw, contents) = load_real();
    let mut review = full_review(&registry, &raw, &["README.md"], &["docs"]);
    review.set("registry_sha256", s(&"0".repeat(64)));
    assert!(validate_incident_review(&review, &registry, &raw, &contents).is_err());
}

#[test]
fn subset_cannot_claim_whole_project() {
    let (registry, raw, contents) = load_real();
    let mut review = full_review(&registry, &raw, &["README.md"], &["docs"]);
    claim_mut(&mut review).set("scope", s("whole_project"));
    assert!(validate_incident_review(&review, &registry, &raw, &contents).is_err());
}

#[test]
fn published_scope_needs_readback_and_ci() {
    let (registry, raw, contents) = load_real();
    let mut review = full_review(&registry, &raw, &["README.md"], &["docs", "publish"]);
    claim_mut(&mut review).set("scope", s("published"));
    claim_mut(&mut review).set("checked_files", Value::int(520));
    claim_mut(&mut review).set("total_files", Value::int(520));
    assert!(validate_incident_review(&review, &registry, &raw, &contents).is_err());
    claim_mut(&mut review).set("readback_commit", s("abc123"));
    claim_mut(&mut review).set("ci_conclusion", s("success"));
    validate_incident_review(&review, &registry, &raw, &contents).unwrap();
}

#[test]
fn measurement_needs_denominator_and_provider_separation() {
    let (registry, raw, contents) = load_real();
    let mut review = full_review(&registry, &raw, &["runs/example.jsonl"], &["measurement"]);
    claim_mut(&mut review).remove("denominator");
    assert!(validate_incident_review(&review, &registry, &raw, &contents).is_err());
    let mut review = full_review(&registry, &raw, &["runs/example.jsonl"], &["measurement"]);
    claim_mut(&mut review).set("provider_errors_separate", Value::Bool(false));
    assert!(validate_incident_review(&review, &registry, &raw, &contents).is_err());
}

#[test]
fn prompt_change_triggers_leak_and_contradiction() {
    let (registry, _raw, _contents) = load_real();
    let relevant: Vec<String> = relevant_incidents(
        &registry,
        &["crates/engine-text/src/textgen.rs".to_string()],
        &["prompt".to_string(), "code".to_string()],
    )
    .iter()
    .filter_map(|i| i.get("id").and_then(Value::as_str).map(str::to_string))
    .collect();
    assert!(
        relevant
            .iter()
            .any(|id| id == "private-bookkeeping-leak-recurrence"),
        "{relevant:?}"
    );
    assert!(
        relevant.iter().any(|id| id == "prompt-rules-contradiction"),
        "{relevant:?}"
    );
}
