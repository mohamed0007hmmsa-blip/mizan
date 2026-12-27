//! Planted-fault regression tests for Atlas repair closures:
//! gate intersection, re-derivation, auto tiers, semantic identity,
//! freshness. Honest records pass; consistent fabrications whose
//! numbers were not derived from evidence are rejected.
use mizan_atlas_tools::atlas_repair::*;
use mizan_atlas_tools::json::{parse, Value};

fn honest_evidence() -> Evidence {
    Evidence {
        segment_id: "seg-001".into(),
        code_fingerprint: "a".repeat(64),
        domain_width: 1024,
        points: (0..64).map(|i| i * 16).collect(),
        mutation_killed: 19,
        mutation_total: 20,
        mutation_equivalent_excluded: 3,
        grade: "proven".into(),
        decisive_theorem: true,
        theorem_name: "Mizan.Seg001.decisive".into(),
        theorem_hash: "b".repeat(64),
        labels: vec!["proven".into(), "bounded".into()],
    }
}

fn record(ev: &Evidence, trust: f64, tier: u8) -> Value {
    let points: Vec<String> = ev.points.iter().map(|p| p.to_string()).collect();
    let labels: Vec<String> = ev.labels.iter().map(|l| format!("\"{l}\"")).collect();
    parse(&format!(
        "{{\"segment_id\":\"{}\",\"code_fingerprint\":\"{}\",\"domain_width\":{},\
          \"points\":[{}],\"mutation_killed\":{},\"mutation_total\":{},\
          \"mutation_equivalent_excluded\":{},\"grade\":\"{}\",\"decisive_theorem\":{},\
          \"theorem_name\":\"{}\",\"theorem_hash\":\"{}\",\
          \"labels\":[{}],\"claimed_trust\":{},\"claimed_tier\":{}}}",
        ev.segment_id,
        ev.code_fingerprint,
        ev.domain_width,
        points.join(","),
        ev.mutation_killed,
        ev.mutation_total,
        ev.mutation_equivalent_excluded,
        ev.grade,
        ev.decisive_theorem,
        ev.theorem_name,
        ev.theorem_hash,
        labels.join(","),
        trust,
        tier
    ))
    .unwrap_or_else(|e| panic!("parse: {}", e.0))
}

fn honest_record() -> (Evidence, Calibration, Value) {
    let ev = honest_evidence();
    let cal = derive(&ev);
    let rec = record(&ev, cal.trust, cal.tier);
    (ev, cal, rec)
}

#[test]
fn honest_segment_passes_and_renders_calibration() {
    let (ev, cal, rec) = honest_record();
    let (pass, reasons, _) = verify_segment(&rec, None);
    assert!(pass, "{reasons:?}");
    assert_eq!(cal.tier, 2);
    let rendered = render(&ev, &cal, 2);
    assert!(rendered.contains("kill=19/20"), "{rendered}");
    assert!(rendered.contains("excluded=3"), "{rendered}");
    assert!(rendered.contains("semantic_id="), "{rendered}");
}

#[test]
fn planted_consistent_fabrication_rejected_by_rederivation() {
    // Claims agree with each other (trust 100, tier 2) but not with
    // the evidence: gate intersection alone would pass this.
    let (ev, _cal, _rec) = honest_record();
    let fake = record(&ev, 100.0, 2);
    let (pass, reasons, _) = verify_segment(&fake, None);
    assert!(!pass);
    assert!(
        reasons.iter().any(|r| r.contains("rederived_trust")),
        "{reasons:?}"
    );
}

#[test]
fn planted_tier_over_and_under_claim_rejected() {
    let (ev, cal, _rec) = honest_record();
    for tier in [0u8, 1] {
        let rec = record(&ev, cal.trust, tier);
        let (pass, reasons, _) = verify_segment(&rec, None);
        assert!(!pass, "under-claim L{tier} must reject");
        assert!(
            reasons.iter().any(|r| r.contains("auto_tier")),
            "{reasons:?}"
        );
    }
    // weak evidence claiming L2
    let mut weak = honest_evidence();
    weak.grade = "unchecked".into();
    weak.decisive_theorem = false;
    weak.theorem_name = String::new();
    weak.theorem_hash = String::new();
    weak.mutation_killed = 1;
    let wcal = derive(&weak);
    assert_eq!(wcal.tier, 0);
    let rec = record(&weak, wcal.trust, 2);
    assert!(!verify_segment(&rec, None).0);
}

#[test]
fn planted_grade_without_theorem_rejected() {
    let mut ev = honest_evidence();
    ev.decisive_theorem = false;
    ev.theorem_name = String::new();
    ev.theorem_hash = String::new();
    let cal = derive(&ev);
    let rec = record(&ev, cal.trust, cal.tier);
    let (pass, reasons, _) = verify_segment(&rec, None);
    assert!(!pass);
    assert!(
        reasons.iter().any(|r| r.contains("grade_legality")),
        "{reasons:?}"
    );
    // unchecked carrying a decisive theorem also rejected
    let mut ev2 = honest_evidence();
    ev2.grade = "unchecked".into();
    let cal2 = derive(&ev2);
    let rec2 = record(&ev2, cal2.trust, cal2.tier);
    assert!(!verify_segment(&rec2, None).0);
}

#[test]
fn planted_labels_and_ids_rejected() {
    for label in ["fully_verified", "network_call", "معصوم", "anything_else"] {
        let mut ev = honest_evidence();
        ev.labels = vec![label.into()];
        let cal = derive(&ev);
        let rec = record(&ev, cal.trust, cal.tier);
        assert!(!verify_segment(&rec, None).0, "label {label} must reject");
    }
    for id in ["", "pass", "seg\u{202e}evil", "seg id", "seg/id"] {
        assert!(!valid_segment_id(id), "id {id:?} must reject");
    }
    assert!(valid_segment_id("مقطع-١٢٣"));
    assert!(valid_segment_id("seg-001_A"));
}

#[test]
fn planted_duplicate_json_key_rejected() {
    let (_ev, _cal, rec) = honest_record();
    let raw = "{\"segment_id\":\"seg-001\",\"segment_id\":\"seg-002\"}";
    assert_eq!(duplicate_json_key(raw).as_deref(), Some("segment_id"));
    assert_eq!(
        duplicate_json_key("{\"a\":{\"b\":1,\"b\":2}}").as_deref(),
        Some("b")
    );
    assert_eq!(duplicate_json_key("{\"a\":\"x,y:z\",\"b\":[1,2]}"), None);
    let (pass, reasons, _) = verify_segment(&rec, Some(raw));
    assert!(!pass);
    assert!(
        reasons.iter().any(|r| r.contains("strict_schema")),
        "{reasons:?}"
    );
}

#[test]
fn calibration_caps_saturated_and_clustered() {
    // Saturated domain: points cover every value -> trust capped, no L2.
    let mut ev = honest_evidence();
    ev.domain_width = 64;
    ev.points = (0..64).collect();
    let cal = derive(&ev);
    assert!(cal.trust <= 75.0, "trust {}", cal.trust);
    assert!(cal.tier < 2);
    // Clustered points in a wide domain: coverage low, no L2.
    let mut ev2 = honest_evidence();
    ev2.points = (0..64).collect();
    let cal2 = derive(&ev2);
    assert!(
        cal2.coverage_factor < 0.6,
        "coverage {}",
        cal2.coverage_factor
    );
    assert!(cal2.trust < derive(&honest_evidence()).trust);
    // Empty points: trust at most proof half.
    let mut ev3 = honest_evidence();
    ev3.points = Vec::new();
    assert!(derive(&ev3).trust <= 50.0);
    // Small denominator cannot reach L2 even at kill 5/5... (5 meets
    // denominator>=5; 4 does not)
    let mut ev4 = honest_evidence();
    ev4.mutation_killed = 4;
    ev4.mutation_total = 4;
    assert!(derive(&ev4).tier < 2);
}

#[test]
fn semantic_identity_and_registry_duplicates() {
    let (ev, cal, rec) = honest_record();
    let sid = semantic_id(&ev, &cal);
    // Same meaning, different segment id/witness: same semantic id.
    let mut ev2 = ev.clone();
    ev2.segment_id = "seg-999".into();
    assert_eq!(semantic_id(&ev2, &cal), sid);
    let rec2 = record(&ev2, cal.trust, cal.tier);
    let errors = verify_registry(&[rec.clone(), rec2]);
    assert!(
        errors
            .iter()
            .any(|e| e.contains("duplicate semantic") || e.contains("fingerprint")),
        "{errors:?}"
    );
    assert!(verify_registry(&[rec]).is_empty());
}

#[test]
fn freshness_only_after_full_verify_and_bounded() {
    let (_ev, cal, rec) = honest_record();
    let mut ledger = FreshnessLedger::new();
    // Rejected query does not poison / record.
    let mut ev = honest_evidence();
    ev.segment_id = "seg-bad".into();
    let bad = record(&ev, 100.0, 2);
    assert!(!ledger.verify_and_record(&bad, None));
    assert_eq!(ledger.len(), 0);
    // Honest records; original still fresh after the rejected query.
    assert!(ledger.verify_and_record(&rec, None));
    let sid = semantic_id(&honest_evidence(), &cal);
    assert!(ledger.is_fresh("seg-001", &sid));
    // Bounded at 32.
    for i in 0..40 {
        let mut e = honest_evidence();
        e.segment_id = format!("seg-{i:03}");
        e.code_fingerprint = format!("{:064x}", i + 1);
        let c = derive(&e);
        assert!(ledger.verify_and_record(&record(&e, c.trust, c.tier), None));
    }
    assert_eq!(ledger.len(), FRESHNESS_CAP);
}

#[test]
fn gate_intersection_fail_closed() {
    let gates = vec![
        ("a".to_string(), GateOutcome::Pass),
        ("b".to_string(), GateOutcome::Unknown),
        ("c".to_string(), GateOutcome::Crash),
    ];
    assert_eq!(intersect(&gates), vec!["b", "c"]);
    assert!(intersect(&[("a".to_string(), GateOutcome::Pass)]).is_empty());
    assert!(intersect(&[]).is_empty());
}

#[test]
fn planted_decisive_bool_without_theorem_binding_rejected() {
    // Red re-attack G1: fully fabricated evidence, decisive bool
    // true, consistent trust/tier -- but no theorem name+hash.
    let mut ev = honest_evidence();
    ev.theorem_name = String::new();
    ev.theorem_hash = String::new();
    ev.mutation_killed = 100;
    ev.mutation_total = 100;
    // Bool alone earns zero proof score in re-derivation.
    let cal = derive(&ev);
    assert!(cal.trust <= 50.0, "trust {}", cal.trust);
    assert!(cal.tier < 2);
    let rec = record(&ev, cal.trust, cal.tier);
    let (pass, reasons, _) = verify_segment(&rec, None);
    assert!(!pass);
    assert!(
        reasons.iter().any(|r| r.contains("theorem_name")),
        "{reasons:?}"
    );
    // Malformed bindings reject too: unqualified name, short hash,
    // name without hash.
    for (name, hash) in [
        ("decisive", "b".repeat(64)),
        ("Mizan.Seg001.decisive", "bbb".to_string()),
        ("Mizan..decisive", "b".repeat(64)),
        ("Mizan.Seg001.decisive", String::new()),
    ] {
        assert!(!valid_theorem_binding(name, &hash), "{name} {hash}");
        let mut e = honest_evidence();
        e.theorem_name = name.into();
        e.theorem_hash = hash;
        let c = derive(&e);
        assert!(!verify_segment(&record(&e, c.trust, c.tier), None).0);
    }
    assert!(valid_theorem_binding(
        "Mizan.Seg001.decisive",
        &"b".repeat(64)
    ));
    // Binding is part of semantic identity: swapping the theorem
    // changes the id.
    let (ev0, cal0, _) = honest_record();
    let mut ev1 = ev0.clone();
    ev1.theorem_name = "Mizan.Other.decisive".into();
    assert_ne!(semantic_id(&ev0, &cal0), semantic_id(&ev1, &cal0));
}

#[test]
fn planted_duplicate_points_do_not_mint_coverage() {
    // Red re-attack G2: 63 copies of 0 plus 1023 = 2 distinct
    // points; was coverage=1.0 trust=100 tier L2.
    let mut ev = honest_evidence();
    let mut pts = vec![0i64; 63];
    pts.push(1023);
    ev.points = pts;
    ev.mutation_killed = 100;
    ev.mutation_total = 100;
    let cal = derive(&ev);
    assert_eq!(cal.distinct_points, 2);
    assert!(
        cal.coverage_factor < 0.6,
        "coverage {}",
        cal.coverage_factor
    );
    assert!(cal.trust < 100.0, "trust {}", cal.trust);
    assert!(cal.tier < 2, "tier {}", cal.tier);
    // Honest distinct coverage still reaches L2.
    let (_, honest_cal, _) = honest_record();
    assert_eq!(honest_cal.distinct_points, 64);
    assert_eq!(honest_cal.tier, 2);
}
