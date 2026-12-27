//! Port of tools/incident_protocol.py: registry validation,
//! relevance inference, and incident-review packet validation.
//! Error strings are copied from the Python source.

use crate::json::{loads, Value};
use crate::pyutil::*;
use crate::sha256::sha256_hex;
use std::collections::HashMap;

pub const REGISTRY_REL: &str = "docs/INCIDENT_REGISTRY.json";
pub const CONTROL_KINDS: [&str; 4] = [
    "automated_gate",
    "regression_test",
    "checklist",
    "independent_review",
];
pub const MACHINE_KINDS: [&str; 2] = ["automated_gate", "regression_test"];
pub const CLAIM_TYPES: [&str; 8] = [
    "measurement",
    "prompt",
    "scoring",
    "docs",
    "publish",
    "claim",
    "proof",
    "code",
];

pub type ProtocolResult<T> = Result<T, String>;

fn require(condition: bool, message: impl Into<String>) -> ProtocolResult<()> {
    if condition {
        Ok(())
    } else {
        Err(message.into())
    }
}

fn text(value: Option<&Value>, what: &str) -> ProtocolResult<String> {
    match value {
        Some(Value::Str(s)) if !py_strip(s).is_empty() => Ok(py_strip(s).to_string()),
        _ => Err(format!("{what} must be a non-empty string")),
    }
}

fn list<'a>(value: Option<&'a Value>, what: &str) -> ProtocolResult<&'a Vec<Value>> {
    match value.and_then(Value::as_array) {
        Some(items) => Ok(items),
        None => Err(format!("{what} must be a list")),
    }
}

pub fn registry_sha256(registry_bytes: &[u8]) -> String {
    sha256_hex(registry_bytes)
}

pub fn validate_registry(
    registry: &Value,
    contents: Option<&HashMap<String, Vec<u8>>>,
) -> ProtocolResult<Value> {
    require(registry.is_object(), "incident registry must be an object")?;
    require(
        registry
            .get("schema_version")
            .map(|v| v.py_eq_flavor(&Value::int(1), mizan_tools_shared::json::Flavor::Seal))
            .unwrap_or(false),
        "incident registry schema_version must be 1",
    )?;
    text(registry.get("purpose"), "registry purpose")?;
    let incidents = list(registry.get("incidents"), "registry incidents")?.clone();
    require(!incidents.is_empty(), "incident registry must not be empty")?;
    let mut seen: Vec<String> = Vec::new();
    let mut control_total = 0usize;
    for (index, incident) in incidents.iter().enumerate() {
        let where_ = format!("incidents[{index}]");
        require(incident.is_object(), format!("{where_} must be an object"))?;
        let incident_id = text(incident.get("id"), &format!("{where_}.id"))?;
        require(
            !seen.contains(&incident_id),
            format!("duplicate incident id {}", py_repr_str(&incident_id)),
        )?;
        seen.push(incident_id.clone());
        for field in [
            "date",
            "title",
            "source",
            "what_happened",
            "root_cause",
            "residual_risk",
            "completion_rule",
        ] {
            text(
                incident.get(field),
                &format!("incident {incident_id}.{field}"),
            )?;
        }
        let triggers = list(
            incident.get("triggers"),
            &format!("incident {incident_id}.triggers"),
        )?;
        require(
            !triggers.is_empty(),
            format!("incident {incident_id} needs at least one trigger"),
        )?;
        for trigger in triggers {
            text(Some(trigger), &format!("incident {incident_id} trigger"))?;
        }
        let controls = list(
            incident.get("controls"),
            &format!("incident {incident_id}.controls"),
        )?
        .clone();
        require(
            !controls.is_empty(),
            format!("incident {incident_id} needs at least one control"),
        )?;
        let mut control_ids: Vec<String> = Vec::new();
        let mut machine = 0usize;
        for control in &controls {
            require(
                control.is_object(),
                format!("incident {incident_id} control must be an object"),
            )?;
            let control_id = text(
                control.get("id"),
                &format!("incident {incident_id} control id"),
            )?;
            require(
                !control_ids.contains(&control_id),
                format!(
                    "incident {incident_id} duplicate control {}",
                    py_repr_str(&control_id)
                ),
            )?;
            control_ids.push(control_id.clone());
            let kind = control.get("kind").and_then(Value::as_str);
            require(
                matches!(kind, Some(k) if CONTROL_KINDS.contains(&k)),
                format!(
                    "incident {incident_id} control {control_id}: kind must be one of ['automated_gate', 'checklist', 'independent_review', 'regression_test']"
                ),
            )?;
            if MACHINE_KINDS.contains(&kind.unwrap()) {
                machine += 1;
            }
            text(
                control.get("description"),
                &format!("incident {incident_id} control {control_id} description"),
            )?;
            let paths = list(
                control.get("evidence_paths"),
                &format!("incident {incident_id} control {control_id} evidence_paths"),
            )?;
            require(
                !paths.is_empty(),
                format!(
                    "incident {incident_id} control {control_id} needs evidence_paths; an unevidenced control is a wish"
                ),
            )?;
            for path in paths {
                let path = text(Some(path), &format!("incident {incident_id} evidence path"))?;
                if let Some(contents) = contents {
                    require(
                        contents.contains_key(&path),
                        format!(
                            "incident {incident_id} control {control_id}: evidence path {} is not in the manifest",
                            py_repr_str(&path)
                        ),
                    )?;
                }
            }
            control_total += 1;
        }
        require(
            machine > 0,
            format!(
                "incident {incident_id} has no machine-checkable control (automated_gate or regression_test); checklist-only prevention is exactly how the error repeats"
            ),
        )?;
    }
    seen.sort();
    Ok(Value::obj(vec![
        ("incidents", Value::int(incidents.len() as i64)),
        ("controls", Value::int(control_total as i64)),
        (
            "incident_ids",
            Value::Arr(seen.into_iter().map(|id| Value::s(&id)).collect()),
        ),
    ]))
}

fn literal_prefix(pattern: &str) -> &str {
    let cut = pattern
        .char_indices()
        .find(|(_, c)| matches!(c, '*' | '?' | '['))
        .map(|(i, _)| i)
        .unwrap_or(pattern.len());
    &pattern[..cut]
}

fn patterns_overlap(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    let pa = literal_prefix(a);
    let pb = literal_prefix(b);
    if !pa.is_empty() && fnmatch_case(pa, b) {
        return true;
    }
    if !pb.is_empty() && fnmatch_case(pb, a) {
        return true;
    }
    if !pa.is_empty() && !pb.is_empty() && (pa.starts_with(pb) || pb.starts_with(pa)) {
        return true;
    }
    let top_a = a.split('/').next().unwrap();
    let top_b = b.split('/').next().unwrap();
    top_a == top_b && (a.contains('*') || b.contains('*')) && a.contains('/') && b.contains('/')
}

pub fn relevant_incidents(
    registry: &Value,
    file_patterns: &[String],
    claim_types: &[String],
) -> Vec<Value> {
    let mut relevant = Vec::new();
    let Some(incidents) = registry.get("incidents").and_then(Value::as_array) else {
        return relevant;
    };
    for incident in incidents {
        let mut hit = false;
        if let Some(triggers) = incident.get("triggers").and_then(Value::as_array) {
            for trigger in triggers {
                let Some(trigger) = trigger.as_str() else {
                    continue;
                };
                if claim_types.iter().any(|t| t == trigger) {
                    hit = true;
                    break;
                }
                if file_patterns.iter().any(|p| patterns_overlap(trigger, p)) {
                    hit = true;
                    break;
                }
            }
        }
        if hit {
            relevant.push(incident.clone());
        }
    }
    relevant
}

pub fn validate_incident_review(
    review: &Value,
    registry: &Value,
    registry_bytes: &[u8],
    contents: &HashMap<String, Vec<u8>>,
) -> ProtocolResult<Value> {
    require(
        review.is_object(),
        "incident_review is required: name the incidents reviewed, the controls checked and the independent verifier; 'reviewed' without them is not a result",
    )?;
    let registry_path = review
        .get("registry_path")
        .cloned()
        .unwrap_or_else(|| Value::s(REGISTRY_REL));
    require(
        registry_path.py_eq_flavor(
            &Value::s(REGISTRY_REL),
            mizan_tools_shared::json::Flavor::Seal,
        ),
        format!("incident_review.registry_path must be {REGISTRY_REL}"),
    )?;
    require(
        review.get("registry_sha256")
            .map(|v| v.py_eq_flavor(&Value::s(&registry_sha256(registry_bytes)), mizan_tools_shared::json::Flavor::Seal)).unwrap_or(false),
        "incident_review.registry_sha256 does not match the frozen registry; the review was done against a different incident memory and must be redone",
    )?;
    let owner = text(review.get("owner"), "incident_review.owner")?;
    let verifier = text(
        review.get("independent_verifier"),
        "incident_review.independent_verifier",
    )?;
    require(
        owner != verifier,
        "independent_verifier must differ from owner; a worker's own claim is not evidence",
    )?;
    let claim_types: Vec<String> = list(review.get("claim_types"), "incident_review.claim_types")?
        .iter()
        .map(|t| text(Some(t), "incident_review.claim_types entry"))
        .collect::<ProtocolResult<_>>()?;
    require(
        !claim_types.is_empty(),
        "incident_review.claim_types must not be empty",
    )?;
    let unknown: Vec<&String> = claim_types
        .iter()
        .filter(|t| !CLAIM_TYPES.contains(&t.as_str()))
        .collect();
    require(
        unknown.is_empty(),
        format!(
            "unknown claim_types [{}]; use ['claim', 'code', 'docs', 'measurement', 'proof', 'prompt', 'publish', 'scoring']",
            unknown.iter().map(|t| py_repr_str(t)).collect::<Vec<_>>().join(", ")
        ),
    )?;
    let file_patterns: Vec<String> =
        list(review.get("file_patterns"), "incident_review.file_patterns")?
            .iter()
            .map(|p| text(Some(p), "incident_review.file_patterns entry"))
            .collect::<ProtocolResult<_>>()?;
    require(
        !file_patterns.is_empty(),
        "incident_review.file_patterns must not be empty",
    )?;
    for pattern in &file_patterns {
        require(
            !matches!(pattern.as_str(), "*" | "**" | "**/*"),
            "incident_review.file_patterns must name files",
        )?;
    }

    let relevant = relevant_incidents(registry, &file_patterns, &claim_types);
    let relevant_ids: Vec<String> = relevant
        .iter()
        .map(|i| i.get("id").unwrap().as_str().unwrap().to_string())
        .collect();
    let reviewed: Vec<String> = list(
        review.get("reviewed_incident_ids"),
        "incident_review.reviewed_incident_ids",
    )?
    .iter()
    .map(|i| text(Some(i), "incident_review.reviewed_incident_ids entry"))
    .collect::<ProtocolResult<_>>()?;
    let missing: Vec<&String> = relevant_ids
        .iter()
        .filter(|id| !reviewed.contains(id))
        .collect();
    require(
        missing.is_empty(),
        format!(
            "relevant incidents not reviewed: {}; relevance is inferred from file patterns and claim types, not self-selected",
            missing.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")
        ),
    )?;

    let checks = list(review.get("checks"), "incident_review.checks")?.clone();
    let mut by_key: Vec<(String, String)> = Vec::new();
    for check in &checks {
        require(check.is_object(), "incident check must be an object")?;
        let key = (
            text(check.get("incident_id"), "check.incident_id")?,
            text(check.get("control_id"), "check.control_id")?,
        );
        let key_repr = format!("({}, {})", py_repr_str(&key.0), py_repr_str(&key.1));
        require(
            !by_key.contains(&key),
            format!("duplicate incident check {key_repr}"),
        )?;
        require(
            check.get("result").and_then(Value::as_str) == Some("pass"),
            format!(
                "incident check {key_repr} result must be 'pass'; a failed or unrun control blocks completion, it is not waived"
            ),
        )?;
        let evidence = text(
            check.get("evidence_path"),
            &format!("incident check {key_repr} evidence_path"),
        )?;
        require(
            contents.contains_key(&evidence),
            format!(
                "incident check {key_repr}: evidence_path {} is not in the frozen manifest",
                py_repr_str(&evidence)
            ),
        )?;
        text(
            check.get("detail"),
            &format!("incident check {key_repr} detail"),
        )?;
        by_key.push(key);
    }
    let mut unchecked: Vec<String> = Vec::new();
    for incident in &relevant {
        let incident_id = incident.get("id").unwrap().as_str().unwrap();
        for control in incident.get("controls").unwrap().as_array().unwrap() {
            let control_id = control.get("id").unwrap().as_str().unwrap();
            if !by_key.contains(&(incident_id.to_string(), control_id.to_string())) {
                unchecked.push(format!("{incident_id}/{control_id}"));
            }
        }
    }
    require(
        unchecked.is_empty(),
        format!(
            "relevant incident controls without a passing evidenced check: {}",
            unchecked.join(", ")
        ),
    )?;

    let completion = review.get("completion_claim");
    require(
        matches!(completion, Some(v) if v.is_object()),
        "incident_review.completion_claim is required: state the scope actually checked, with denominators",
    )?;
    let completion = completion.unwrap();
    text(completion.get("text"), "completion_claim.text")?;
    let scope = completion.get("scope").and_then(Value::as_str);
    require(
        matches!(
            scope,
            Some("checked_subset" | "whole_project" | "published")
        ),
        "completion_claim.scope must be checked_subset, whole_project or published",
    )?;
    let scope = scope.unwrap();
    let checked = completion.get("checked_files");
    let total = completion.get("total_files");
    let counts_ok = matches!((checked, total), (Some(c), Some(t))
        if c.is_int() && t.is_int()
            && c.as_i128().map(|c| c > 0).unwrap_or(false)
            && crate::json::cmp_int(c, t).map(|o| o != std::cmp::Ordering::Greater).unwrap_or(false));
    require(
        counts_ok,
        "completion_claim needs 0 < checked_files <= total_files",
    )?;
    if scope != "checked_subset" {
        require(
            checked.unwrap().py_eq_flavor(total.unwrap(), mizan_tools_shared::json::Flavor::Seal),
            format!(
                "scope {scope} requires checked_files == total_files ({} != {}); subset review must be claimed as checked_subset with its denominator",
                py_str(checked.unwrap()),
                py_str(total.unwrap())
            ),
        )?;
    }
    if scope == "published" {
        text(
            completion.get("readback_commit"),
            "completion_claim.readback_commit",
        )?;
        require(
            completion.get("ci_conclusion").and_then(Value::as_str) == Some("success"),
            "published scope requires ci_conclusion success on the readback commit",
        )?;
    }
    require(
        matches!(completion.get("failures"), Some(f) if f.is_int()
            && f.as_i128().map(|n| n >= 0).unwrap_or(false)),
        "completion_claim.failures must be a non-negative int; succeeded/failed/total is the required form",
    )?;
    text(completion.get("limits"), "completion_claim.limits")?;
    let activity = completion.get("activity");
    require(
        matches!(activity, Some(v) if v.is_object()),
        "completion_claim.activity is required: dispatched, running, waiting, finished and blocked are different states and silence is not progress",
    )?;
    let activity = activity.unwrap();
    let state = activity.get("state").and_then(Value::as_str);
    require(
        matches!(state, Some("running" | "waiting" | "finished" | "blocked")),
        "completion_claim.activity.state must be running, waiting, finished or blocked",
    )?;
    text(
        activity.get("last_activity"),
        "completion_claim.activity.last_activity",
    )?;
    if state == Some("blocked") {
        text(
            activity.get("blocked_reason"),
            "completion_claim.activity.blocked_reason",
        )?;
    }
    if claim_types.iter().any(|t| t == "claim") {
        let kill = completion.get("kill_criteria");
        require(
            matches!(kill, Some(v) if v.is_object()),
            "claim completion requires kill_criteria with tested, killed and untested clauses",
        )?;
        for field in ["tested", "killed", "untested"] {
            list(kill.unwrap().get(field), &format!("kill_criteria.{field}"))?;
        }
    }
    if claim_types.iter().any(|t| t == "measurement") {
        text(
            completion.get("denominator"),
            "completion_claim.denominator (measurement)",
        )?;
        text(
            completion.get("settings"),
            "completion_claim.settings (measurement)",
        )?;
        require(
            completion.get("provider_errors_separate") == Some(&Value::Bool(true)),
            "measurement completion requires provider_errors_separate: true",
        )?;
        require(
            completion.get("settings_verified") == Some(&Value::Bool(true)),
            "measurement completion requires settings_verified: model, effort, temperature, limits and relay conditions checked before scored calls",
        )?;
        require(
            completion.get("same_tasks_and_seeds") == Some(&Value::Bool(true)),
            "measurement completion requires same_tasks_and_seeds: true",
        )?;
        require(
            completion.get("stratified_order") == Some(&Value::Bool(true)),
            "measurement completion requires stratified_order: true so a quota stop stays comparable",
        )?;
        text(
            completion.get("contamination_status"),
            "completion_claim.contamination_status (measurement); in-agent rows must carry their label",
        )?;
    }
    Ok(Value::obj(vec![
        (
            "relevant_incident_ids",
            Value::Arr(relevant_ids.into_iter().map(|id| Value::s(&id)).collect()),
        ),
        ("checks", Value::int(by_key.len() as i64)),
        ("owner", Value::s(&owner)),
        ("independent_verifier", Value::s(&verifier)),
        (
            "claim_types",
            Value::Arr(claim_types.into_iter().map(|t| Value::s(&t)).collect()),
        ),
        (
            "file_patterns",
            Value::Arr(file_patterns.into_iter().map(|p| Value::s(&p)).collect()),
        ),
        ("completion_scope", Value::s(scope)),
    ]))
}

pub fn load_registry(contents: &HashMap<String, Vec<u8>>) -> ProtocolResult<(Value, Vec<u8>)> {
    let Some(raw) = contents.get(REGISTRY_REL) else {
        return Err(format!(
            "{REGISTRY_REL} is not in the frozen manifest; incident memory must publish with the work it governs"
        ));
    };
    let registry = decode_utf8(raw)
        .and_then(|t| loads(&t).map_err(|e| e.0))
        .map_err(|error| format!("incident registry is not valid JSON: {error}"))?;
    validate_registry(&registry, Some(contents))?;
    Ok((registry, raw.clone()))
}
