//! Port of tools/publish_evidence.py: validate_evidence,
//! validate_changed_coverage, load_evidence.

use crate::incident;
use crate::json::{self, Value};
use crate::re::{fnmatchcase, Regex};
use crate::seal;
use crate::{list_value, manifest_text, require, text_value, Contents};
use std::collections::BTreeSet;

const ELIGIBLE: [&str; 4] = ["measured", "proven", "refuted", "tested"]; // sorted, as Python sorted()
const UNPROVEN: [&str; 2] = ["assumption", "hypothesis"];
const ALL_SORTED: [&str; 6] = [
    "assumption",
    "hypothesis",
    "measured",
    "proven",
    "refuted",
    "tested",
];

pub struct Summary {
    pub claims: usize,
    pub basis_claim_ids: Vec<String>,
    pub assumptions: usize,
    pub file_patterns: Vec<String>,
    pub verified_patterns: Vec<String>,
    pub incident_patterns: Vec<String>,
}

fn validate_lean_ref(reference: &Value, contents: &Contents, claim_id: &str) -> Result<(), String> {
    require(
        reference.as_obj().is_some(),
        format!("claim {claim_id}: lean_refs entries must be objects"),
    )?;
    let rel = text_value(
        reference.get_last("file"),
        &format!("claim {claim_id}: lean_ref file"),
    )?;
    let theorem = text_value(
        reference.get_last("theorem"),
        &format!("claim {claim_id}: lean_ref theorem"),
    )?;
    require(
        rel.ends_with(".lean"),
        format!(
            "claim {claim_id}: lean_ref file {} is not a Lean file",
            json::py_repr_str(&rel)
        ),
    )?;
    let text = manifest_text(contents, &rel, &format!("claim {claim_id}: lean_ref"))?;
    let declaration = Regex::new(
        &format!(
            r"^\s*(?:theorem|lemma)\s+{}(?=[\s({{[:])",
            regex_escape(&theorem)
        ),
        false,
        true,
    );
    // Lookahead is not in the mini engine; emulate: match prefix then
    // check the following char. The pattern above cannot compile the
    // lookahead, so build the real check manually below.
    let _ = declaration;
    require(
        lean_declaration_present(&text, &theorem),
        format!(
            "claim {claim_id}: theorem {} not declared in {rel}",
            json::py_repr_str(&theorem)
        ),
    )?;
    let axioms = Regex::new(
        &format!(r"^\s*#print\s+axioms\s+{}\s*$", regex_escape(&theorem)),
        false,
        true,
    );
    require(
        axioms.is_match(&text),
        format!(
            "claim {claim_id}: {} in {rel} has no #print axioms line; the Lean sorryAx gate would not cover it",
            json::py_repr_str(&theorem)
        ),
    )?;
    Ok(())
}

fn regex_escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        if "\\.^$|?*+()[]{}".contains(c) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

/// `^\s*(?:theorem|lemma)\s+NAME(?=[\s({\[:])` multiline.
fn lean_declaration_present(text: &str, theorem: &str) -> bool {
    for line in text.lines() {
        let t = line.trim_start();
        for kw in ["theorem", "lemma"] {
            if let Some(rest) = t.strip_prefix(kw) {
                if rest.starts_with(|c: char| c.is_whitespace()) {
                    let rest = rest.trim_start();
                    if let Some(after) = rest.strip_prefix(theorem) {
                        if after.starts_with(|c: char| {
                            c.is_whitespace() || c == '(' || c == '{' || c == '[' || c == ':'
                        }) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn validate_evidence_ref(
    reference: &Value,
    contents: &Contents,
    claim_id: &str,
) -> Result<(), String> {
    require(
        reference.as_obj().is_some(),
        format!("claim {claim_id}: evidence_refs entries must be objects"),
    )?;
    let path = reference.get_last("path");
    require(
        path.map(|p| p.truthy()).unwrap_or(false),
        format!(
            "claim {claim_id}: each evidence_ref must cite a path in the frozen manifest; a bare command string is a self-report, not evidence the gate can inspect"
        ),
    )?;
    let path = text_value(path, &format!("claim {claim_id}: evidence path"))?;
    manifest_text(contents, &path, &format!("claim {claim_id}: evidence_ref"))?;
    text_value(
        reference.get_last("result"),
        &format!("claim {claim_id}: evidence result"),
    )?;
    Ok(())
}

fn validate_labelled(item: &Value, contents: &Contents, what: &str) -> Result<(), String> {
    let label = text_value(item.get_last("label"), &format!("{what}: label"))?;
    let labelled_in = list_value(
        item.get_last("labelled_in"),
        &format!("{what}: labelled_in"),
    )?
    .clone();
    require(
        !labelled_in.is_empty(),
        format!("{what}: labelled_in must not be empty"),
    )?;
    for rel in &labelled_in {
        let rel = text_value(Some(rel), &format!("{what}: labelled_in path"))?;
        let text = manifest_text(contents, &rel, what)?;
        require(
            text.contains(&label),
            format!(
                "{what}: label {} not present in {rel}; an assumption must be labelled where readers will see it",
                json::py_repr_str(&label)
            ),
        )?;
    }
    Ok(())
}

pub fn validate_evidence(packet: &Value, contents: &Contents) -> Result<Summary, String> {
    require(
        packet.as_obj().is_some(),
        "evidence packet must be a JSON object".into(),
    )?;
    require(
        packet
            .get_last("schema_version")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::RawNum("1".into(), true),
                    mizan_tools_shared::json::Flavor::Publish,
                )
            })
            .unwrap_or(false),
        "evidence packet schema_version must be 1".into(),
    )?;
    text_value(packet.get_last("improvement"), "improvement")?;

    let assumptions = match packet.get_last("assumptions") {
        None => Vec::new(),
        Some(v) => list_value(Some(v), "assumptions")?.clone(),
    };
    let mut assumption_texts: BTreeSet<String> = BTreeSet::new();
    for (index, assumption) in assumptions.iter().enumerate() {
        require(
            assumption.as_obj().is_some(),
            format!("assumptions[{index}] must be an object"),
        )?;
        let text = text_value(
            assumption.get_last("text"),
            &format!("assumptions[{index}]: text"),
        )?;
        require(
            !matches!(
                assumption.get_last("claimed_as_proven"),
                Some(Value::Bool(true))
            ),
            format!(
                "assumption {} is marked claimed_as_proven",
                json::py_repr_str(&text)
            ),
        )?;
        validate_labelled(
            assumption,
            contents,
            &format!("assumption {}", json::py_repr_str(&text)),
        )?;
        assumption_texts.insert(text);
    }

    let claims = list_value(packet.get_last("claims"), "claims")?.clone();
    require(!claims.is_empty(), "claims must not be empty".into())?;
    let mut by_id: Vec<(String, String)> = Vec::new(); // id -> status
    for (index, claim) in claims.iter().enumerate() {
        require(
            claim.as_obj().is_some(),
            format!("claims[{index}] must be an object"),
        )?;
        let claim_id = text_value(claim.get_last("id"), &format!("claims[{index}]: id"))?;
        require(
            !by_id.iter().any(|(id, _)| *id == claim_id),
            format!("duplicate claim id {}", json::py_repr_str(&claim_id)),
        )?;
        text_value(claim.get_last("text"), &format!("claim {claim_id}: text"))?;
        let status = claim
            .get_last("status")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        require(
            ALL_SORTED.contains(&status),
            format!(
                "claim {claim_id}: status must be one of {}",
                json::py_repr_str_list(
                    &ALL_SORTED.iter().map(|s| s.to_string()).collect::<Vec<_>>()
                )
            ),
        )?;
        if UNPROVEN.contains(&status) {
            require(
                !matches!(claim.get_last("claimed_as_proven"), Some(Value::Bool(true))),
                format!("claim {claim_id}: {status} must not be claimed as proven"),
            )?;
            validate_labelled(claim, contents, &format!("claim {claim_id}"))?;
        } else if status == "proven" {
            let lean_refs = list_value(
                claim.get_last("lean_refs"),
                &format!("claim {claim_id}: lean_refs"),
            )?
            .clone();
            require(
                !lean_refs.is_empty(),
                format!("claim {claim_id}: proven claims must cite Lean theorems"),
            )?;
            for reference in &lean_refs {
                validate_lean_ref(reference, contents, &claim_id)?;
            }
            let premises = match claim.get_last("premises") {
                None => Vec::new(),
                Some(v) => list_value(Some(v), &format!("claim {claim_id}: premises"))?.clone(),
            };
            for premise in &premises {
                let premise = text_value(Some(premise), &format!("claim {claim_id}: premise"))?;
                require(
                    assumption_texts.contains(&premise),
                    format!(
                        "claim {claim_id}: premise {} is not listed as a labelled assumption",
                        json::py_repr_str(&premise)
                    ),
                )?;
            }
        } else {
            let refs = list_value(
                claim.get_last("evidence_refs"),
                &format!("claim {claim_id}: evidence_refs"),
            )?
            .clone();
            require(
                !refs.is_empty(),
                format!("claim {claim_id}: {status} claims must cite evidence"),
            )?;
            for reference in &refs {
                validate_evidence_ref(reference, contents, &claim_id)?;
            }
            if status == "measured" {
                text_value(
                    claim.get_last("denominator"),
                    &format!("claim {claim_id}: denominator"),
                )?;
                text_value(
                    claim.get_last("settings"),
                    &format!("claim {claim_id}: settings"),
                )?;
            }
        }
        by_id.push((claim_id, status.to_string()));
    }

    let basis_raw = list_value(packet.get_last("basis_claim_ids"), "basis_claim_ids")?.clone();
    require(
        !basis_raw.is_empty(),
        "basis_claim_ids must not be empty: an automatic upload needs a proven/tested basis, not an assumption"
            .into(),
    )?;
    let mut basis: Vec<String> = Vec::new();
    for entry in &basis_raw {
        let claim_id = text_value(Some(entry), "basis_claim_ids entry")?;
        let status = by_id
            .iter()
            .find(|(id, _)| *id == claim_id)
            .map(|(_, s)| s.clone());
        require(
            status.is_some(),
            format!(
                "basis claim {} is not in claims",
                json::py_repr_str(&claim_id)
            ),
        )?;
        let status = status.unwrap();
        require(
            ELIGIBLE.contains(&status.as_str()),
            format!(
                "basis claim {} has status {}; assumptions and hypotheses cannot be the basis of an automatic upload",
                json::py_repr_str(&claim_id),
                json::py_repr_str(&status)
            ),
        )?;
        basis.push(claim_id);
    }

    let refutations = list_value(
        packet.get_last("refutations_attempted"),
        "refutations_attempted",
    )?
    .clone();
    require(
        !refutations.is_empty(),
        "refutations_attempted must record at least one attempt".into(),
    )?;
    for attempt in &refutations {
        text_value(Some(attempt), "refutations_attempted entry")?;
    }

    let verification = match packet.get_last("content_verification") {
        Some(v) if v.as_obj().is_some() => v,
        _ => {
            return Err(
                "content_verification is required: record the semantic/content audit; diff-match alone is not completeness"
                    .into(),
            )
        }
    };
    text_value(
        verification.get_last("method"),
        "content_verification.method",
    )?;
    require(
        verification
            .get_last("blocking_contradictions")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::RawNum("0".into(), true),
                    mizan_tools_shared::json::Flavor::Publish,
                )
            })
            .unwrap_or(false),
        "content_verification.blocking_contradictions must be 0".into(),
    )?;
    for field in ["files_scanned", "lines_scanned"] {
        let ok = verification
            .get_last(field)
            .map(|v| v.is_py_int() && v.py_int().map(|n| n > 0).unwrap_or(false))
            .unwrap_or(false);
        require(
            ok,
            format!("content_verification.{field} must be a positive int"),
        )?;
    }
    let verified_raw = list_value(
        verification.get_last("file_patterns"),
        "content_verification.file_patterns",
    )?
    .clone();
    require(
        !verified_raw.is_empty(),
        "content_verification.file_patterns must not be empty".into(),
    )?;
    let mut verified_patterns: Vec<String> = Vec::new();
    for pattern in &verified_raw {
        let pattern = text_value(Some(pattern), "content_verification.file_patterns entry")?;
        require(
            !["*", "**", "**/*"].contains(&pattern.as_str()),
            "content_verification.file_patterns must name files".into(),
        )?;
        verified_patterns.push(pattern);
    }

    let patterns_raw = list_value(packet.get_last("file_patterns"), "file_patterns")?.clone();
    require(
        !patterns_raw.is_empty(),
        "file_patterns must cover the uploaded files".into(),
    )?;
    let mut clean_patterns: Vec<String> = Vec::new();
    for pattern in &patterns_raw {
        let pattern = text_value(Some(pattern), "file_patterns entry")?;
        require(
            !["*", "**", "**/*"].contains(&pattern.as_str()),
            "file_patterns must name the improvement's files, not everything".into(),
        )?;
        clean_patterns.push(pattern);
    }

    let seal_ref = packet.get_last("integrity_seal");
    let has_measured = claims
        .iter()
        .any(|c| c.get_last("status").and_then(|v| v.as_str()) == Some("measured"));
    require(
        seal_ref.is_some() || !has_measured,
        "measured claims require an integrity_seal binding the battery/seeds, Lean ruler, raw records, and published results by SHA-256"
            .into(),
    )?;
    if let Some(seal_ref) = seal_ref {
        require(
            seal_ref.as_obj().is_some(),
            "integrity_seal must be an object".into(),
        )?;
        let seal_path = text_value(seal_ref.get_last("path"), "integrity_seal.path")?;
        let seal_text = manifest_text(contents, &seal_path, "integrity_seal")?;
        let seal_value = json::parse(&seal_text)
            .map_err(|e| format!("integrity seal {seal_path} is not valid JSON: {e}"))?;
        let mut previous: Option<Value> = None;
        if let Some(previous_path) = seal_ref.get_last("previous_path") {
            if !matches!(previous_path, Value::Null) {
                let previous_path =
                    text_value(Some(previous_path), "integrity_seal.previous_path")?;
                let previous_text =
                    manifest_text(contents, &previous_path, "integrity_seal previous")?;
                // Python: json.loads without try -> traceback on bad JSON;
                // surfaced here as an evidence error (documented delta).
                previous = Some(json::parse(&previous_text).map_err(|e| {
                    format!("integrity seal {previous_path} is not valid JSON: {e}")
                })?);
            }
        }
        let seal_summary = seal::verify_seal(&seal_value, contents, previous.as_ref())
            .map_err(|e| format!("integrity seal gate: {e}"))?;
        require(
            seal_ref.get_last("seal_sha256").and_then(|v| v.as_str())
                == Some(seal_summary.seal_sha256.as_str()),
            "integrity_seal.seal_sha256 in the packet does not match the seal file; resealing tampered records cannot publish under the original packet"
                .into(),
        )?;
    }

    let (registry, registry_raw) =
        incident::load_registry(contents).map_err(|e| format!("incident protocol gate: {e}"))?;
    let incident_summary = incident::validate_incident_review(
        packet.get_last("incident_review"),
        &registry,
        &registry_raw,
        contents,
    )
    .map_err(|e| format!("incident protocol gate: {e}"))?;

    Ok(Summary {
        claims: claims.len(),
        basis_claim_ids: basis,
        assumptions: assumptions.len(),
        file_patterns: clean_patterns,
        verified_patterns,
        incident_patterns: incident_summary.file_patterns,
    })
}

pub fn validate_changed_coverage(
    summary: &Summary,
    changed: &[String],
    evidence_rel: &str,
) -> Result<(), String> {
    let uncovered: Vec<&String> = changed
        .iter()
        .filter(|rel| {
            rel.as_str() != evidence_rel
                && !(summary.file_patterns.iter().any(|p| fnmatchcase(rel, p))
                    && summary
                        .verified_patterns
                        .iter()
                        .any(|p| fnmatchcase(rel, p))
                    && summary
                        .incident_patterns
                        .iter()
                        .any(|p| fnmatchcase(rel, p)))
        })
        .collect();
    require(
        uncovered.is_empty(),
        format!(
            "evidence/content-verification does not cover changed files: {}{}",
            uncovered
                .iter()
                .take(20)
                .map(|s| s.as_str())
                .collect::<Vec<_>>()
                .join(", "),
            if uncovered.len() > 20 { " ..." } else { "" }
        ),
    )
}

pub fn load_evidence(rel: &str, contents: &Contents) -> Result<Summary, String> {
    let text = manifest_text(contents, rel, "evidence packet")?;
    let packet =
        json::parse(&text).map_err(|e| format!("evidence packet {rel} is not valid JSON: {e}"))?;
    validate_evidence(&packet, contents)
}
