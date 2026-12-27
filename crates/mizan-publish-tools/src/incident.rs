//! Port of the incident_protocol.py paths publish_evidence uses:
//! load_registry / validate_registry / validate_incident_review.

use crate::hash::sha256_hex;
use crate::json::{self, Value};
use crate::re::fnmatchcase;
use crate::{list_value, require, text_value, Contents};
use std::collections::BTreeSet;

pub const REGISTRY_REL: &str = "docs/INCIDENT_REGISTRY.json";
const CONTROL_KINDS: [&str; 4] = [
    "automated_gate",
    "checklist",
    "independent_review",
    "regression_test",
];
const MACHINE_KINDS: [&str; 2] = ["automated_gate", "regression_test"];
const CLAIM_TYPES: [&str; 8] = [
    "claim",
    "code",
    "docs",
    "measurement",
    "prompt",
    "proof",
    "publish",
    "scoring",
];

pub struct RegistrySummary {
    pub incidents: usize,
    pub controls: usize,
}

pub fn validate_registry(
    registry: &Value,
    contents: Option<&Contents>,
) -> Result<RegistrySummary, String> {
    require(
        registry.as_obj().is_some(),
        "incident registry must be an object".into(),
    )?;
    require(
        registry
            .get_last("schema_version")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::RawNum("1".into(), true),
                    mizan_tools_shared::json::Flavor::Publish,
                )
            })
            .unwrap_or(false),
        "incident registry schema_version must be 1".into(),
    )?;
    text_value(registry.get_last("purpose"), "registry purpose")?;
    let incidents = list_value(registry.get_last("incidents"), "registry incidents")?.clone();
    require(
        !incidents.is_empty(),
        "incident registry must not be empty".into(),
    )?;
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut control_total = 0usize;
    for (index, incident) in incidents.iter().enumerate() {
        let where_ = format!("incidents[{index}]");
        require(
            incident.as_obj().is_some(),
            format!("{where_} must be an object"),
        )?;
        let incident_id = text_value(incident.get_last("id"), &format!("{where_}.id"))?;
        require(
            !seen.contains(&incident_id),
            format!("duplicate incident id {}", json::py_repr_str(&incident_id)),
        )?;
        seen.insert(incident_id.clone());
        for field in [
            "date",
            "title",
            "source",
            "what_happened",
            "root_cause",
            "residual_risk",
            "completion_rule",
        ] {
            text_value(
                incident.get_last(field),
                &format!("incident {incident_id}.{field}"),
            )?;
        }
        let triggers = list_value(
            incident.get_last("triggers"),
            &format!("incident {incident_id}.triggers"),
        )?
        .clone();
        require(
            !triggers.is_empty(),
            format!("incident {incident_id} needs at least one trigger"),
        )?;
        for trigger in &triggers {
            text_value(Some(trigger), &format!("incident {incident_id} trigger"))?;
        }
        let controls = list_value(
            incident.get_last("controls"),
            &format!("incident {incident_id}.controls"),
        )?
        .clone();
        require(
            !controls.is_empty(),
            format!("incident {incident_id} needs at least one control"),
        )?;
        let mut control_ids: BTreeSet<String> = BTreeSet::new();
        let mut machine = 0usize;
        for control in &controls {
            require(
                control.as_obj().is_some(),
                format!("incident {incident_id} control must be an object"),
            )?;
            let control_id = text_value(
                control.get_last("id"),
                &format!("incident {incident_id} control id"),
            )?;
            require(
                !control_ids.contains(&control_id),
                format!(
                    "incident {incident_id} duplicate control {}",
                    json::py_repr_str(&control_id)
                ),
            )?;
            control_ids.insert(control_id.clone());
            let kind = control
                .get_last("kind")
                .and_then(|v| v.as_str())
                .unwrap_or("");
            require(
                CONTROL_KINDS.contains(&kind),
                format!(
                    "incident {incident_id} control {control_id}: kind must be one of {}",
                    json::py_repr_str_list(
                        &CONTROL_KINDS
                            .iter()
                            .map(|s| s.to_string())
                            .collect::<Vec<_>>()
                    )
                ),
            )?;
            if MACHINE_KINDS.contains(&kind) {
                machine += 1;
            }
            text_value(
                control.get_last("description"),
                &format!("incident {incident_id} control {control_id} description"),
            )?;
            let paths = list_value(
                control.get_last("evidence_paths"),
                &format!("incident {incident_id} control {control_id} evidence_paths"),
            )?
            .clone();
            require(
                !paths.is_empty(),
                format!(
                    "incident {incident_id} control {control_id} needs evidence_paths; an unevidenced control is a wish"
                ),
            )?;
            for path in &paths {
                let path =
                    text_value(Some(path), &format!("incident {incident_id} evidence path"))?;
                if let Some(contents) = contents {
                    require(
                        contents.contains_key(&path),
                        format!(
                            "incident {incident_id} control {control_id}: evidence path {} is not in the manifest",
                            json::py_repr_str(&path)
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
    Ok(RegistrySummary {
        incidents: incidents.len(),
        controls: control_total,
    })
}

fn literal_prefix(pattern: &str) -> &str {
    let mut cut = pattern.len();
    for ch in ['*', '?', '['] {
        if let Some(pos) = pattern.find(ch) {
            cut = cut.min(pos);
        }
    }
    &pattern[..cut]
}

fn patterns_overlap(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    let pa = literal_prefix(a);
    let pb = literal_prefix(b);
    if !pa.is_empty() && fnmatchcase(pa, b) {
        return true;
    }
    if !pb.is_empty() && fnmatchcase(pb, a) {
        return true;
    }
    if !pa.is_empty() && !pb.is_empty() && (pa.starts_with(pb) || pb.starts_with(pa)) {
        return true;
    }
    let top_a = a.split('/').next().unwrap_or("");
    let top_b = b.split('/').next().unwrap_or("");
    top_a == top_b && (a.contains('*') || b.contains('*')) && a.contains('/') && b.contains('/')
}

pub fn relevant_incidents<'a>(
    registry: &'a Value,
    file_patterns: &[String],
    claim_types: &[String],
) -> Vec<&'a Value> {
    let mut relevant = Vec::new();
    if let Some(incidents) = registry.get_last("incidents").and_then(|v| v.as_arr()) {
        for incident in incidents {
            let mut hit = false;
            if let Some(triggers) = incident.get_last("triggers").and_then(|v| v.as_arr()) {
                for trigger in triggers {
                    let Some(trigger) = trigger.as_str() else {
                        continue;
                    };
                    if claim_types.iter().any(|t| t == trigger) {
                        hit = true;
                        break;
                    }
                    for pattern in file_patterns {
                        if patterns_overlap(trigger, pattern) {
                            hit = true;
                            break;
                        }
                    }
                    if hit {
                        break;
                    }
                }
            }
            if hit {
                relevant.push(incident);
            }
        }
    }
    relevant
}

pub struct ReviewSummary {
    pub file_patterns: Vec<String>,
}

pub fn validate_incident_review(
    review: Option<&Value>,
    registry: &Value,
    registry_bytes: &[u8],
    contents: &Contents,
) -> Result<ReviewSummary, String> {
    let review = match review {
        Some(v) if v.as_obj().is_some() => v,
        _ => {
            return Err(
                "incident_review is required: name the incidents reviewed, the controls checked and the independent verifier; 'reviewed' without them is not a result"
                    .into(),
            )
        }
    };
    let registry_path_ok = match review.get_last("registry_path") {
        None => true,
        Some(Value::Str(s)) => s == REGISTRY_REL,
        _ => false,
    };
    require(
        registry_path_ok,
        format!("incident_review.registry_path must be {REGISTRY_REL}"),
    )?;
    require(
        review.get_last("registry_sha256").and_then(|v| v.as_str())
            == Some(sha256_hex(registry_bytes).as_str()),
        "incident_review.registry_sha256 does not match the frozen registry; the review was done against a different incident memory and must be redone"
            .into(),
    )?;
    let owner = text_value(review.get_last("owner"), "incident_review.owner")?;
    let verifier = text_value(
        review.get_last("independent_verifier"),
        "incident_review.independent_verifier",
    )?;
    require(
        owner != verifier,
        "independent_verifier must differ from owner; a worker's own claim is not evidence".into(),
    )?;
    let claim_types: Vec<String> = list_value(
        review.get_last("claim_types"),
        "incident_review.claim_types",
    )?
    .iter()
    .map(|t| text_value(Some(t), "incident_review.claim_types entry"))
    .collect::<Result<_, _>>()?;
    require(
        !claim_types.is_empty(),
        "incident_review.claim_types must not be empty".into(),
    )?;
    let unknown: Vec<String> = claim_types
        .iter()
        .filter(|t| !CLAIM_TYPES.contains(&t.as_str()))
        .cloned()
        .collect();
    require(
        unknown.is_empty(),
        format!(
            "unknown claim_types {}; use {}",
            json::py_repr_str_list(&unknown),
            json::py_repr_str_list(
                &CLAIM_TYPES
                    .iter()
                    .map(|s| s.to_string())
                    .collect::<Vec<_>>()
            )
        ),
    )?;
    let file_patterns: Vec<String> = list_value(
        review.get_last("file_patterns"),
        "incident_review.file_patterns",
    )?
    .iter()
    .map(|p| text_value(Some(p), "incident_review.file_patterns entry"))
    .collect::<Result<_, _>>()?;
    require(
        !file_patterns.is_empty(),
        "incident_review.file_patterns must not be empty".into(),
    )?;
    for pattern in &file_patterns {
        require(
            !["*", "**", "**/*"].contains(&pattern.as_str()),
            "incident_review.file_patterns must name files".into(),
        )?;
    }

    let relevant = relevant_incidents(registry, &file_patterns, &claim_types);
    let relevant_ids: Vec<String> = relevant
        .iter()
        .filter_map(|i| {
            i.get_last("id")
                .and_then(|v| v.as_str())
                .map(|s| s.to_string())
        })
        .collect();
    let reviewed: Vec<String> = list_value(
        review.get_last("reviewed_incident_ids"),
        "incident_review.reviewed_incident_ids",
    )?
    .iter()
    .map(|i| text_value(Some(i), "incident_review.reviewed_incident_ids entry"))
    .collect::<Result<_, _>>()?;
    let missing: Vec<&String> = relevant_ids
        .iter()
        .filter(|i| !reviewed.contains(i))
        .collect();
    require(
        missing.is_empty(),
        format!(
            "relevant incidents not reviewed: {}; relevance is inferred from file patterns and claim types, not self-selected",
            missing.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")
        ),
    )?;

    let checks = list_value(review.get_last("checks"), "incident_review.checks")?.clone();
    let mut by_key: BTreeSet<(String, String)> = BTreeSet::new();
    for check in &checks {
        require(
            check.as_obj().is_some(),
            "incident check must be an object".into(),
        )?;
        let key = (
            text_value(check.get_last("incident_id"), "check.incident_id")?,
            text_value(check.get_last("control_id"), "check.control_id")?,
        );
        let key_repr = format!(
            "({}, {})",
            json::py_repr_str(&key.0),
            json::py_repr_str(&key.1)
        );
        require(
            !by_key.contains(&key),
            format!("duplicate incident check {key_repr}"),
        )?;
        require(
            check.get_last("result").and_then(|v| v.as_str()) == Some("pass"),
            format!(
                "incident check {key_repr} result must be 'pass'; a failed or unrun control blocks completion, it is not waived"
            ),
        )?;
        let evidence = text_value(
            check.get_last("evidence_path"),
            &format!("incident check {key_repr} evidence_path"),
        )?;
        require(
            contents.contains_key(&evidence),
            format!(
                "incident check {key_repr}: evidence_path {} is not in the frozen manifest",
                json::py_repr_str(&evidence)
            ),
        )?;
        text_value(
            check.get_last("detail"),
            &format!("incident check {key_repr} detail"),
        )?;
        by_key.insert(key);
    }
    let mut unchecked: Vec<String> = Vec::new();
    for incident in &relevant {
        let iid = incident
            .get_last("id")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        if let Some(controls) = incident.get_last("controls").and_then(|v| v.as_arr()) {
            for control in controls {
                let cid = control
                    .get_last("id")
                    .and_then(|v| v.as_str())
                    .unwrap_or("");
                if !by_key.contains(&(iid.to_string(), cid.to_string())) {
                    unchecked.push(format!("{iid}/{cid}"));
                }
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

    let completion = match review.get_last("completion_claim") {
        Some(v) if v.as_obj().is_some() => v,
        _ => {
            return Err(
                "incident_review.completion_claim is required: state the scope actually checked, with denominators"
                    .into(),
            )
        }
    };
    text_value(completion.get_last("text"), "completion_claim.text")?;
    let scope = completion
        .get_last("scope")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    require(
        ["checked_subset", "whole_project", "published"].contains(&scope),
        "completion_claim.scope must be checked_subset, whole_project or published".into(),
    )?;
    let checked = completion.get_last("checked_files");
    let total = completion.get_last("total_files");
    let checked_i = checked.and_then(|v| if v.is_py_int() { v.py_int() } else { None });
    let total_i = total.and_then(|v| if v.is_py_int() { v.py_int() } else { None });
    require(
        matches!((checked_i, total_i), (Some(c), Some(t)) if 0 < c && c <= t),
        "completion_claim needs 0 < checked_files <= total_files".into(),
    )?;
    if scope == "whole_project" || scope == "published" {
        require(
            checked_i == total_i,
            format!(
                "scope {scope} requires checked_files == total_files ({} != {}); subset review must be claimed as checked_subset with its denominator",
                checked_i.unwrap_or(0),
                total_i.unwrap_or(0)
            ),
        )?;
    }
    if scope == "published" {
        text_value(
            completion.get_last("readback_commit"),
            "completion_claim.readback_commit",
        )?;
        require(
            completion
                .get_last("ci_conclusion")
                .and_then(|v| v.as_str())
                == Some("success"),
            "published scope requires ci_conclusion success on the readback commit".into(),
        )?;
    }
    let failures_ok = completion
        .get_last("failures")
        .map(|v| v.is_py_int() && v.py_int().map(|n| n >= 0).unwrap_or(false))
        .unwrap_or(false);
    require(
        failures_ok,
        "completion_claim.failures must be a non-negative int; succeeded/failed/total is the required form"
            .into(),
    )?;
    text_value(completion.get_last("limits"), "completion_claim.limits")?;
    let activity = match completion.get_last("activity") {
        Some(v) if v.as_obj().is_some() => v,
        _ => {
            return Err(
                "completion_claim.activity is required: dispatched, running, waiting, finished and blocked are different states and silence is not progress"
                    .into(),
            )
        }
    };
    let state = activity
        .get_last("state")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    require(
        ["running", "waiting", "finished", "blocked"].contains(&state),
        "completion_claim.activity.state must be running, waiting, finished or blocked".into(),
    )?;
    text_value(
        activity.get_last("last_activity"),
        "completion_claim.activity.last_activity",
    )?;
    if state == "blocked" {
        text_value(
            activity.get_last("blocked_reason"),
            "completion_claim.activity.blocked_reason",
        )?;
    }
    if claim_types.iter().any(|t| t == "claim") {
        let kill = match completion.get_last("kill_criteria") {
            Some(v) if v.as_obj().is_some() => v,
            _ => return Err(
                "claim completion requires kill_criteria with tested, killed and untested clauses"
                    .into(),
            ),
        };
        for field in ["tested", "killed", "untested"] {
            list_value(kill.get_last(field), &format!("kill_criteria.{field}"))?;
        }
    }
    if claim_types.iter().any(|t| t == "measurement") {
        text_value(
            completion.get_last("denominator"),
            "completion_claim.denominator (measurement)",
        )?;
        text_value(
            completion.get_last("settings"),
            "completion_claim.settings (measurement)",
        )?;
        let is_true = |v: Option<&Value>| matches!(v, Some(Value::Bool(true)));
        require(
            is_true(completion.get_last("provider_errors_separate")),
            "measurement completion requires provider_errors_separate: true".into(),
        )?;
        require(
            is_true(completion.get_last("settings_verified")),
            "measurement completion requires settings_verified: model, effort, temperature, limits and relay conditions checked before scored calls"
                .into(),
        )?;
        require(
            is_true(completion.get_last("same_tasks_and_seeds")),
            "measurement completion requires same_tasks_and_seeds: true".into(),
        )?;
        require(
            is_true(completion.get_last("stratified_order")),
            "measurement completion requires stratified_order: true so a quota stop stays comparable"
                .into(),
        )?;
        text_value(
            completion.get_last("contamination_status"),
            "completion_claim.contamination_status (measurement); in-agent rows must carry their label",
        )?;
    }
    Ok(ReviewSummary { file_patterns })
}

pub fn load_registry(contents: &Contents) -> Result<(Value, Vec<u8>), String> {
    let raw = match contents.get(REGISTRY_REL) {
        Some(r) => r.clone(),
        None => {
            return Err(format!(
                "{REGISTRY_REL} is not in the frozen manifest; incident memory must publish with the work it governs"
            ))
        }
    };
    let text = String::from_utf8(raw.clone())
        .map_err(|e| format!("incident registry is not valid JSON: {e}"))?;
    let registry =
        json::parse(&text).map_err(|e| format!("incident registry is not valid JSON: {e}"))?;
    validate_registry(&registry, Some(contents))?;
    Ok((registry, raw))
}
