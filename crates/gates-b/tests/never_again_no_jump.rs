//! Planted-fault regression tests: never-again registry gate and
//! no-jump claim checker. Honest inputs pass; every planted fault
//! is rejected with its named reason.
use gates_b::json::{parse, Value};
use gates_b::never_again::*;
use gates_b::no_jump::*;
use std::collections::BTreeSet;
use std::path::PathBuf;

fn bundled_registry() -> Value {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("registry/never_again_registry.json");
    parse(&std::fs::read_to_string(path).unwrap()).unwrap()
}

#[test]
fn honest_registry_passes_13_of_13() {
    let reg = bundled_registry();
    let errors = validate_registry(&reg);
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(
        reg.get("entries").and_then(Value::as_arr).map(|a| a.len()),
        Some(13)
    );
    assert_eq!(
        reg.get("denominators")
            .and_then(Value::as_obj)
            .map(|o| o.len()),
        Some(9)
    );
}

fn mutate_registry(f: impl Fn(&mut Value)) -> Vec<String> {
    let mut reg = bundled_registry();
    f(&mut reg);
    validate_registry(&reg)
}

fn first_entry(reg: &mut Value) -> &mut Value {
    match reg.get_mut("entries") {
        Some(Value::Arr(a)) => &mut a[0],
        _ => panic!("no entries"),
    }
}

#[test]
fn planted_registry_faults_rejected() {
    // gate not fail-closed
    let e = mutate_registry(|r| {
        first_entry(r)
            .get_mut("gate")
            .unwrap()
            .set("fail_closed", Value::Bool(false));
    });
    assert!(e.iter().any(|x| x.contains("fail_closed")), "{e:?}");
    // missing regression planted fault
    let e = mutate_registry(|r| {
        first_entry(r)
            .get_mut("regression")
            .unwrap()
            .set("planted_fault", Value::s(""));
    });
    assert!(e.iter().any(|x| x.contains("planted_fault")), "{e:?}");
    // denominator not registered
    let e = mutate_registry(|r| {
        first_entry(r)
            .get_mut("denominator")
            .unwrap()
            .set("id", Value::s("DEN-NOPE"));
    });
    assert!(
        e.iter().any(|x| x.contains("not in denominator registry")),
        "{e:?}"
    );
    // claim line missing placeholders
    let e = mutate_registry(|r| {
        first_entry(r).set("claim_line", Value::s("all fixed, trust us"));
    });
    assert!(e.iter().any(|x| x.contains("placeholder")), "{e:?}");
    // duplicate class
    let e = mutate_registry(|r| {
        let cls = first_entry(r).get("class").cloned().unwrap();
        if let Some(Value::Arr(a)) = r.get_mut("entries") {
            a[1].set("class", cls);
        }
    });
    assert!(e.iter().any(|x| x.contains("duplicate class")), "{e:?}");
    // unknown domain / severity
    let e = mutate_registry(|r| {
        first_entry(r).set("domain", Value::s("vibes"));
        first_entry(r).set("severity", Value::s("whatever"));
    });
    assert!(e.iter().any(|x| x.contains("domain not allowed")), "{e:?}");
    assert!(
        e.iter().any(|x| x.contains("severity not allowed")),
        "{e:?}"
    );
    // empty registry fails closed
    assert!(!validate_registry(&parse("{}").unwrap()).is_empty());
    assert!(!validate_registry(&parse("[]").unwrap()).is_empty());
}

#[test]
fn claim_line_form_enforced() {
    assert!(validate_rendered_claim(
        "0/11 scope=product baseline=anticheat-gate date=2026-12-26 denominator=DEN-BRANCHES"
    )
    .is_empty());
    for bad in [
        "100% fixed",
        "0/11 scope=product date=2026-12-26 denominator=DEN-BRANCHES",
        "0/11 scope=everything baseline=x date=2026-12-26 denominator=DEN-BRANCHES",
        "0/11 scope=product baseline=none date=2026-12-26 denominator=DEN-BRANCHES",
        "0/11 scope=product baseline=x date=yesterday denominator=DEN-BRANCHES",
        "",
    ] {
        assert!(
            !validate_rendered_claim(bad).is_empty(),
            "should reject: {bad}"
        );
    }
}

#[test]
fn headline_wiring_fail_closed() {
    // Fabricated pass lists cannot be constructed outside the
    // crate (AttestedBranchStatus fields are private); with no
    // gate runner wired, nothing is attested and headline refuses.
    assert!(!headline_allowed(&[]));
    assert!(!headline_allowed(&current_attested_branch_statuses()));
    // AND composition: timeout/crash/unknown refuse
    let gates = vec![
        ("g1".to_string(), GateOutcome::Pass),
        ("g2".to_string(), GateOutcome::Timeout),
        ("g3".to_string(), GateOutcome::parse("???")),
    ];
    assert_eq!(compose_and(&gates), vec!["g2", "g3"]);
    assert_eq!(escapes_needed_for_bound(0.01), Some(299));
    assert_eq!(escapes_needed_for_bound(0.0), None);
}

// ---------------- no-jump ----------------

fn synthetic_registry() -> Registry {
    let mut reg = Registry::default();
    reg.declarations.push(DeclInfo {
        file: "Demo.lean".into(),
        line: 1,
        kind: "theorem".into(),
        name: "width_le".into(),
        qualified_name: "Demo.width_le".into(),
        namespace: "Demo".into(),
        hypotheses: vec![(vec!["hx".into()], "b.lo < x ∧ x < b.hi".into())],
        statement: "width (recordPass b x hx) < width b".into(),
        conclusion: "width (recordPass b x hx) < width b".into(),
        print_axioms: true,
        ..Default::default()
    });
    reg.declarations.push(DeclInfo {
        file: "Demo.lean".into(),
        line: 5,
        kind: "theorem".into(),
        name: "uncovered".into(),
        qualified_name: "Demo.uncovered".into(),
        statement: "1 = 1".into(),
        conclusion: "1 = 1".into(),
        print_axioms: false,
        ..Default::default()
    });
    reg.declarations.push(DeclInfo {
        file: "Demo.lean".into(),
        line: 9,
        kind: "theorem".into(),
        name: "negated".into(),
        qualified_name: "Demo.negated".into(),
        statement: "¬ (1 = 2)".into(),
        conclusion: "¬ (1 = 2)".into(),
        print_axioms: true,
        ..Default::default()
    });
    reg.declarations.push(DeclInfo {
        file: "Demo.lean".into(),
        line: 13,
        kind: "axiom".into(),
        name: "magic".into(),
        qualified_name: "Demo.magic".into(),
        statement: "1 = 2".into(),
        conclusion: "1 = 2".into(),
        print_axioms: true,
        ..Default::default()
    });
    reg
}

fn check_one(claim_json: &str) -> ClaimResult {
    let claims = match parse(&format!("[{claim_json}]")).unwrap() {
        Value::Arr(a) => a,
        _ => unreachable!(),
    };
    check_claims(&claims, &synthetic_registry(), None)
        .pop()
        .unwrap()
}

fn codes(r: &ClaimResult) -> Vec<&str> {
    r.rejections.iter().map(|x| x.code.as_str()).collect()
}

#[test]
fn honest_conditional_claim_passes() {
    let r = check_one(
        r#"{"claim_id":"ok","claim_text":"العرض لا يزيد بشرط الفرضية","conditions_declared":true,
            "lean_refs":["Demo.lean:Demo.width_le"],"empirical_leaves":[],
            "inference_steps":[{"text":"نطبق النظرية","lean_refs":["Demo.lean:Demo.width_le"]}]}"#,
    );
    assert!(r.pass, "{:?}", codes(&r));
    // discharged by name also passes
    let r = check_one(
        r#"{"claim_id":"ok2","claim_text":"العرض لا يزيد","discharged_hypotheses":["b.lo < x ∧ x < b.hi"],
            "lean_refs":["Demo.lean:Demo.width_le"],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(r.pass, "{:?}", codes(&r));
}

#[test]
fn planted_jumps_rejected() {
    // no basis
    let r = check_one(
        r#"{"claim_text":"المحرك يقيس الذكاء العام","lean_refs":[],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(codes(&r).contains(&"NO_BASIS"));
    // undisclosed hypothesis (red-2)
    let r = check_one(
        r#"{"claim_text":"العرض لا يزيد","lean_refs":["Demo.lean:Demo.width_le"],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(
        codes(&r).contains(&"UNDISCHARGED_HYPOTHESIS"),
        "{:?}",
        codes(&r)
    );
    // step without lean ref
    let r = check_one(
        r#"{"claim_text":"العرض لا يزيد","conditions_declared":true,"lean_refs":["Demo.lean:Demo.width_le"],
            "empirical_leaves":[],"inference_steps":[{"text":"ومن هنا القياس سليم","lean_refs":[]}]}"#,
    );
    assert!(codes(&r).contains(&"STEP_WITHOUT_LEAN_REF"));
    // unknown ref
    let r = check_one(
        r#"{"claim_text":"نظرية ما","lean_refs":["Demo.lean:Demo.nope"],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(codes(&r).contains(&"UNKNOWN_LEAN_REF"));
    // uncovered theorem
    let r = check_one(
        r#"{"claim_text":"واحد يساوي واحد","lean_refs":["Demo.lean:Demo.uncovered"],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(codes(&r).contains(&"AXIOM_COVERAGE_MISSING"));
    // cites axiom
    let r = check_one(
        r#"{"claim_text":"واحد يساوي اتنين","lean_refs":["Demo.lean:Demo.magic"],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(codes(&r).contains(&"CITES_AXIOM"));
    // negated conclusion sold as proof (red-2)
    let r = check_one(
        r#"{"claim_text":"أثبتنا المساواة","lean_refs":["Demo.lean:Demo.negated"],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(codes(&r).contains(&"POLARITY_MISMATCH"), "{:?}", codes(&r));
    // bare empirical leaf
    let r = check_one(
        r#"{"claim_text":"اتقاس","lean_refs":[],"empirical_leaves":["صدقني"],"inference_steps":[]}"#,
    );
    assert!(codes(&r).contains(&"UNDECLARED_EMPIRICAL_LEAF"));
    // bad fingerprint
    let r = check_one(
        r#"{"claim_text":"اتقاس","lean_refs":[],"inference_steps":[],
            "empirical_leaves":[{"description":"عد","source":"run log","fingerprint":"xyz"}]}"#,
    );
    assert!(codes(&r).contains(&"BAD_LEAF_FINGERPRINT"));
    // name-meaning: universal GI claim on a bracket theorem
    let r = check_one(
        r#"{"claim_text":"يثبت الذكاء العام لكل النماذج دائما","conditions_declared":true,
            "lean_refs":["Demo.lean:Demo.width_le"],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(
        codes(&r).contains(&"NAME_MEANING_MISMATCH"),
        "{:?}",
        codes(&r)
    );
    // real model without leaf
    let r = check_one(
        r#"{"claim_text":"النموذج الحقيقي بيعدي","conditions_declared":true,
            "lean_refs":["Demo.lean:Demo.width_le"],"empirical_leaves":[],"inference_steps":[]}"#,
    );
    assert!(codes(&r).contains(&"NAME_MEANING_MISMATCH"));
}

#[test]
fn axiom_gate_coverage_satisfies_no_jump() {
    let claims = match parse(
        r#"[{"claim_text":"واحد يساوي واحد","lean_refs":["Demo.lean:Demo.uncovered"],"empirical_leaves":[],"inference_steps":[]}]"#,
    )
    .unwrap()
    {
        Value::Arr(a) => a,
        _ => unreachable!(),
    };
    let mut covered = BTreeSet::new();
    covered.insert(("Demo.lean".to_string(), "Demo.uncovered".to_string()));
    let r = check_claims(&claims, &synthetic_registry(), Some(&covered));
    assert!(r[0].pass, "{:?}", codes(&r[0]));
}

#[test]
fn vacuous_premise_detection() {
    assert!(!vacuous_reasons("False").is_empty());
    assert!(!vacuous_reasons("1 = 2").is_empty());
    assert!(!vacuous_reasons("x < x").is_empty());
    assert!(vacuous_reasons("b.lo < x").is_empty());
    assert!(vacuous_reasons("1 < 2").is_empty());
}
