//! Planted-fault regression tests for check_axiom_gate.
//! Honest fixtures must PASS; every planted fault must be REJECTED
//! with its named violation kind. Lean-dependent.
//! SILENT-GREEN GATE (2026-12-28): no Lean binary FAILS LOUDLY by
//! default. Declared skip only with MIZAN_ALLOW_DECLARED_SKIPS=1
//! (CI rust jobs set it visibly; CI lean job runs these tests with
//! Lean installed and MIZAN_REQUIRE_LEAN=1). Skipped tests must
//! never be counted as passes in any claim.
use mizan_gates_a::axiom_gate::*;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn lean_or_skip() -> Option<PathBuf> {
    match find_lean(None) {
        Some(p) => Some(p),
        None => {
            assert!(
                std::env::var("MIZAN_REQUIRE_LEAN").is_err(),
                "MIZAN_REQUIRE_LEAN=1 but no lean binary found"
            );
            assert_eq!(
                std::env::var("MIZAN_ALLOW_DECLARED_SKIPS").as_deref(),
                Ok("1"),
                "no lean binary: failing loudly instead of silent-green                  pass; set MIZAN_ALLOW_DECLARED_SKIPS=1 only for a                  declared skip excluded from pass claims"
            );
            eprintln!("SKIP declared (MIZAN_ALLOW_DECLARED_SKIPS=1): no lean binary");
            None
        }
    }
}

fn run(files: &[(&str, &str)], allowlist_json: &str) -> Option<GateReport> {
    let lean = lean_or_skip()?;
    let n = SEQ.fetch_add(1, Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!("axiom-gate-test-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut paths = Vec::new();
    for (name, src) in files {
        let p = dir.join(name);
        std::fs::write(&p, src).unwrap();
        paths.push(p);
    }
    let cfg = GateConfig {
        lean,
        jobs: 4,
        timeout: Duration::from_secs(120),
        stale_check: true,
        keep_audit: None,
    };
    let report = run_gate(&paths, &parse_allowlist(allowlist_json), &cfg).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    Some(report)
}

fn kinds(r: &GateReport) -> Vec<&str> {
    r.violations.iter().map(|v| v.kind.as_str()).collect()
}

const EMPTY: &str = r#"{"axioms": [], "native_decide": []}"#;

#[test]
fn honest_clean_passes() {
    let Some(r) = run(
        &[(
            "Clean.lean",
            "namespace CleanFix\ntheorem good : 1 = 1 := rfl\nprivate theorem priv : 2 = 2 := rfl\n\
             def three : Nat := 3\ntheorem three_eq : three = 3 := rfl\n\
             theorem classical_use (p : Prop) : p ∨ ¬p := Classical.em p\nend CleanFix\n\
             #print axioms CleanFix.good\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(r.pass(), "violations: {:?}", kinds(&r));
    let t = r.totals();
    assert_eq!(t["generated_prints"], t["print_results_matched"]);
    assert_eq!(t["theorems"], 4);
}

#[test]
fn honest_mutual_block_keeps_namespace() {
    // CI #264 regression: `mutual ... end` inside a namespace
    // must not pop the namespace frame; declarations after the
    // block stay qualified (AtlasBehavioralBinding.lean lost 93).
    let Some(r) = run(
        &[(
            "Mutual.lean",
            "namespace MutualFix\nmutual\ndef even : Nat → Bool\n  | 0 => true\n  | n + 1 => odd n\n\
             def odd : Nat → Bool\n  | 0 => false\n  | n + 1 => even n\nend\n\
             theorem after_mutual : even 0 = true := rfl\nend MutualFix\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(r.pass(), "violations: {:?}", kinds(&r));
    let t = r.totals();
    assert_eq!(t["generated_prints"], t["print_results_matched"]);
}

#[test]
fn planted_unprinted_sorry_rejected() {
    // The checker hole itself: sorry in a theorem nobody prints.
    let Some(r) = run(
        &[(
            "Hole.lean",
            "theorem hidden_false : 1 = 2 := by sorry\ntheorem clean_one : 5 = 5 := rfl\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(!r.pass());
    assert!(kinds(&r).contains(&"sorryAx"), "{:?}", kinds(&r));
}

#[test]
fn planted_transitive_sorry_rejected() {
    let Some(r) = run(
        &[(
            "Trans.lean",
            "theorem base_false : 1 = 2 := by sorry\ntheorem derived : 1 = 2 := base_false\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(!r.pass());
    assert_eq!(kinds(&r).iter().filter(|k| **k == "sorryAx").count(), 2);
}

#[test]
fn planted_custom_axiom_rejected() {
    let Some(r) = run(
        &[(
            "Ax.lean",
            "axiom my_ax : 1 = 2\ntheorem uses_it : 1 = 2 := my_ax\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(!r.pass());
    assert!(
        kinds(&r).contains(&"axiom_declaration_undeclared"),
        "{:?}",
        kinds(&r)
    );
    assert!(kinds(&r).contains(&"undeclared_axiom"), "{:?}", kinds(&r));
}

#[test]
fn planted_unused_axiom_rejected() {
    let Some(r) = run(
        &[(
            "Ax2.lean",
            "axiom unused_ax : 1 = 2\ntheorem clean_one : 5 = 5 := rfl\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(!r.pass());
    assert!(kinds(&r).contains(&"axiom_declaration_undeclared"));
}

#[test]
fn planted_native_decide_unlisted_rejected_listed_passes() {
    let src =
        "theorem nd_thm : (2 + 2 = 4) := by native_decide\ntheorem clean_one : 5 = 5 := rfl\n";
    let Some(r) = run(&[("Nd.lean", src)], EMPTY) else {
        return;
    };
    assert!(!r.pass());
    assert!(
        kinds(&r).contains(&"native_decide_undeclared"),
        "{:?}",
        kinds(&r)
    );
    let Some(r2) = run(
        &[("Nd.lean", src)],
        r#"{"axioms": [], "native_decide": [{"file": "Nd.lean", "decl": "nd_thm"}]}"#,
    ) else {
        return;
    };
    assert!(r2.pass(), "{:?}", kinds(&r2));
}

#[test]
fn planted_stale_allowlist_rejected() {
    let Some(r) = run(
        &[("Clean.lean", "theorem good : 1 = 1 := rfl\n")],
        r#"{"axioms": [], "native_decide": [{"file": "Clean.lean", "decl": "good"}]}"#,
    ) else {
        return;
    };
    assert!(!r.pass());
    assert!(
        kinds(&r).contains(&"stale_allowlist_entry"),
        "{:?}",
        kinds(&r)
    );
}

#[test]
fn planted_unicode_name_axiom_rejected() {
    // B01: unicode name must not evade extraction.
    let Some(r) = run(
        &[(
            "Uni.lean",
            "axiom α_axiom : 1 = 2\ntheorem α_false : 1 = 2 := α_axiom\ntheorem clean_one : 5 = 5 := rfl\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(!r.pass());
    assert!(kinds(&r).contains(&"undeclared_axiom"), "{:?}", kinds(&r));
}

#[test]
fn planted_char_quote_hiding_rejected() {
    // B03: '"' char literal must not blank the rest of the file.
    let Some(r) = run(
        &[(
            "Quote.lean",
            "def quote_char : Char := '\"'\naxiom hidden_ax : 1 = 2\n\
             theorem hidden_false : 1 = 2 := hidden_ax\ndef closing : String := \"x\"\n\
             theorem clean_one : 5 = 5 := rfl\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(!r.pass());
    assert!(kinds(&r).contains(&"undeclared_axiom"), "{:?}", kinds(&r));
}

#[test]
fn planted_name_evasion_rejected() {
    // A06: private/protected/namespace/attribute/quoted/section names.
    let src = "private theorem priv_false : 1 = 2 := by sorry\n\
               namespace Prot\nprotected theorem prot_false : 1 = 2 := by sorry\nend Prot\n\
               namespace Hidden\ntheorem ns_false : 1 = 2 := by sorry\nend Hidden\n\
               @[simp] theorem attr_false : 1 = 2 := by sorry\n\
               theorem «quoted false name» : 1 = 2 := by sorry\n\
               section\ntheorem section_false : 1 = 2 := by sorry\nend\n\
               namespace A\ntheorem dup : 1 = 1 := rfl\nend A\n\
               namespace B\ntheorem dup : 1 = 2 := by sorry\nend B\n#print axioms A.dup\n";
    let Some(r) = run(&[("Evade.lean", src)], EMPTY) else {
        return;
    };
    assert!(!r.pass());
    let sorry_count = kinds(&r).iter().filter(|k| **k == "sorryAx").count();
    assert_eq!(sorry_count, 7, "kinds: {:?}", kinds(&r));
    assert_eq!(
        r.totals()["generated_prints"],
        r.totals()["print_results_matched"]
    );
}

#[test]
fn planted_sorry_in_def_and_example_rejected() {
    let Some(r) = run(
        &[(
            "DefSorry.lean",
            "def bad : Nat := by sorry\nexample : 1 = 2 := by sorry\ntheorem clean_one : 5 = 5 := rfl\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(!r.pass());
    assert!(kinds(&r).contains(&"sorryAx") || kinds(&r).contains(&"sorry_warning"));
}

#[test]
fn planted_import_lean_rejected() {
    // Static check: no compile needed for the violation to exist,
    // but the gate still runs; import Lean may be slow, so use a
    // short-circuit: extraction-level assertion plus gate on a
    // file whose import is forbidden (timeout guards the compile).
    assert_eq!(
        forbidden_imports("import Lean\ntheorem t : True := trivial\n"),
        vec!["Lean"]
    );
    assert!(forbidden_imports("import Lean.Elab\n").len() == 1);
    assert!(forbidden_imports("-- import Lean\ntheorem t : True := trivial\n").is_empty());
}

#[test]
fn planted_duplicate_allowlist_and_schema_rejected() {
    let al = parse_allowlist(
        r#"{"axioms": ["x", "x"], "native_decide": [{"file": "A.lean", "decl": "t"}, {"file": "A.lean", "decl": "t"}], "bogus": 1}"#,
    );
    assert_eq!(al.schema_errors.len(), 3, "{:?}", al.schema_errors);
    let al2 = parse_allowlist("not json");
    assert_eq!(al2.schema_errors.len(), 1);
    let al3 = parse_allowlist(r#"{"native_decide": []}"#);
    assert_eq!(al3.schema_errors.len(), 1);
}

#[test]
fn extraction_counts_namespace_and_anon() {
    let (decls, anon, prints) = extract_decls(
        "namespace A.B\ntheorem t : True := trivial\ninstance : Inhabited Nat := ⟨0⟩\n\
         instance myInst : Inhabited Bool := ⟨true⟩\nend A.B\n#print axioms A.B.t\n",
    );
    assert_eq!(anon, 1);
    assert_eq!(prints, 1);
    let names: Vec<&str> = decls.iter().map(|d| d.fqname.as_str()).collect();
    assert_eq!(names, vec!["A.B.t", "A.B.myInst"]);
}

#[test]
fn named_section_end_keeps_namespace() {
    // Corpus bug 2026-12-26: `end Formatters` inside
    // `namespace BlocksDirect` popped the namespace, misqualifying
    // every later declaration and failing the full-corpus gate.
    let (decls, _, _) = extract_decls(
        "namespace BlocksDirect\nsection Formatters\ntheorem inside : True := trivial\n\
         end Formatters\ntheorem after_section : True := trivial\nend BlocksDirect\n\
         theorem outside : True := trivial\n",
    );
    let names: Vec<&str> = decls.iter().map(|d| d.fqname.as_str()).collect();
    assert_eq!(
        names,
        vec![
            "BlocksDirect.inside",
            "BlocksDirect.after_section",
            "outside"
        ]
    );
    // And the gate itself passes on that shape.
    let Some(r) = run(
        &[(
            "Sect.lean",
            "namespace Sect\nsection Inner\ntheorem inside : 1 = 1 := rfl\nend Inner\n\
             theorem after_section : 2 = 2 := rfl\nend Sect\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(r.pass(), "violations: {:?}", kinds(&r));
}

#[test]
fn prime_and_question_names_extracted_and_matched() {
    // Corpus names iterateStep_succ' / buildDyn_head? / minList?:
    // extraction must keep the suffix and print parsing must not
    // truncate at the prime.
    let (decls, _, _) = extract_decls(
        "theorem step_succ' : 1 = 1 := rfl\ndef minList? : Nat := 0\ntheorem head? : 2 = 2 := rfl\n",
    );
    let names: Vec<&str> = decls.iter().map(|d| d.fqname.as_str()).collect();
    assert_eq!(names, vec!["step_succ'", "minList?", "head?"]);
    let results = parse_print_output(
        "'step_succ'' does not depend on any axioms\n'minList?' depends on axioms: [propext]\n",
        "M",
    );
    assert!(results.contains_key("step_succ'"), "{results:?}");
    assert!(results.contains_key("minList?"), "{results:?}");
    let Some(r) = run(
        &[(
            "Names.lean",
            "theorem step_succ' : 1 = 1 := rfl\ndef minList? : Nat := 0\ntheorem head? : 2 = 2 := rfl\n",
        )],
        EMPTY,
    ) else {
        return;
    };
    assert!(r.pass(), "violations: {:?}", kinds(&r));
}
