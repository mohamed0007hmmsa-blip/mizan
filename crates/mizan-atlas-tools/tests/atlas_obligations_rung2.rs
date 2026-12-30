//! Behavioral obligations rung 2 (lock v2, 2026-12-28): expansion
//! beyond the rung-1 two per segment, registered in
//! `crates/mizan-gates-a/atlas-obligations.json` with target fn
//! names and a named planted fault per obligation. Concrete
//! expected values only; sampled checks, not completeness over
//! the extracted-fn denominator. Rung10 expansion (denominator
//! lock v2, obligations lock v3) appends segments 24-33 cases
//! at the end of this file.

use mizan_atlas_tools::json::{parse, Value};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "../src/atlas_items.rs"]
#[allow(dead_code, clippy::explicit_counter_loop, clippy::needless_range_loop)]
mod atlas_items_segment;

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_root(name: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::SeqCst);
    let root = std::env::temp_dir().join(format!(
        "atlas-obligations-rung2-{name}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    root
}

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    std::fs::create_dir_all(p.parent().unwrap()).unwrap();
    std::fs::write(p, text).unwrap();
}

fn run_bin(bin: &str, args: &[&str]) -> Output {
    Command::new(bin).args(args).output().unwrap()
}
fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}
fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}
fn pj(text: &str) -> Value {
    parse(text).unwrap_or(Value::Null)
}
fn argv(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

// ---- 1 src_argparse ----

#[test]
fn obl2_argparse_exact_match_wins_over_prefix() {
    use mizan_atlas_tools::argparse::{parse, Kind, Spec};
    let spec = Spec {
        prog: "demo",
        usage: "usage: demo",
        help: "help",
        opts: &[("verbose", Kind::Flag), ("ver", Kind::Flag)],
    };
    let args = parse(&spec, &argv(&["--ver"]));
    assert!(args.flag("ver"));
    assert!(!args.flag("verbose"));
    let args = parse(&spec, &argv(&["--verb"]));
    assert!(args.flag("verbose"));
    assert!(!args.flag("ver"));
}

#[test]
fn obl2_argparse_missing_option_defaults() {
    use mizan_atlas_tools::argparse::{parse, Kind, Spec};
    let spec = Spec {
        prog: "demo",
        usage: "usage: demo",
        help: "help",
        opts: &[
            ("verbose", Kind::Flag),
            ("count", Kind::Int),
            ("name", Kind::Str),
        ],
    };
    let args = parse(&spec, &argv(&[]));
    assert!(!args.flag("verbose"));
    assert_eq!(args.get("name"), None);
    assert_eq!(args.get_int("count", 41), 41);
}

// ---- 2 src_atlas_contract (big segment) ----

fn clamp_record2() -> mizan_atlas_tools::atlas_contract::SegmentRecord {
    use mizan_atlas_tools::atlas_contract::*;
    let contract = Contract {
        requires: vec![Clause::new(Term::Input(0), CmpOp::Ge, Term::Const(-8))],
        ensures: vec![
            Clause::new(Term::Result, CmpOp::Le, Term::Const(5)),
            Clause::new(Term::Result, CmpOp::Ge, Term::Const(-5)),
        ],
        effects: Effects::Pure,
        panics: PanicMode::Never,
        overflow: OverflowMode::ProvenAbsent,
        domain: vec![(-8, 8)],
    };
    let ir = IrProgram {
        params: 1,
        instrs: vec![
            Instr {
                dst: 0,
                op: IrOp::Max,
                a: Operand::Param(0),
                b: Operand::Const(-5),
            },
            Instr {
                dst: 1,
                op: IrOp::Min,
                a: Operand::Var(0),
                b: Operand::Const(5),
            },
        ],
        ret: Operand::Var(1),
    };
    build_record(
        "fn clamp5(x: i64) -> i64 { x.clamp(-5, 5) }",
        contract,
        ir,
        "Clamp5.lean:clamp5_ensures",
        "x86_64-unknown-linux-gnu opt=2 panic=abort",
    )
    .expect("honest record builds")
}

#[test]
fn obl2_contract_binding_changes_with_code() {
    use mizan_atlas_tools::atlas_contract::compute_binding;
    let rec = clamp_record2();
    assert_eq!(compute_binding(&rec), rec.binding);
    assert_eq!(rec.binding.len(), 64);
    let mut other = rec.clone();
    other.code = "fn clamp5(x: i64) -> i64 { x.clamp(-5, 6) }".to_string();
    assert_ne!(compute_binding(&other), rec.binding);
}

#[test]
fn obl2_contract_required_facts_exact_entries() {
    let rec = clamp_record2();
    let facts = mizan_atlas_tools::atlas_contract::required_facts(&rec);
    for want in [
        "effects=pure",
        "panics=never",
        "overflow=proven-absent",
        "ensures: result <= 5",
        "ensures: result >= -5",
        "requires: x0 >= -8",
        "domain x0 in [-8,8]",
        "obligation_status=kernel-checked",
    ] {
        assert!(facts.iter().any(|f| f == want), "missing {want}: {facts:?}");
    }
    assert_eq!(facts.len(), 17, "{facts:?}");
}

#[test]
fn obl2_contract_encode_header_and_instr_cap() {
    use mizan_atlas_tools::atlas_contract::*;
    let rec = clamp_record2();
    let bytes = encode_bytes(&rec.contract, &rec.ir).unwrap();
    assert_eq!(&bytes[..4], b"ATB\x01");
    assert_eq!(bytes, rec.bytes);
    let mut big = rec.ir.clone();
    big.instrs = (0..=MAX_INSTRS)
        .map(|i| Instr {
            dst: 0,
            op: IrOp::Max,
            a: Operand::Param(0),
            b: Operand::Const(i as i64),
        })
        .collect();
    let err = encode_bytes(&rec.contract, &big).unwrap_err();
    assert!(err.contains("above MAX_INSTRS"), "{err}");
}

#[test]
fn obl2_contract_obligations_on_change_directional() {
    use mizan_atlas_tools::atlas_contract::{obligations_on_change, Obligation};
    let rec = clamp_record2();
    assert!(obligations_on_change(&rec, &rec.clone()).is_empty());
    let mut changed = rec.clone();
    changed.code = "fn other() {}".to_string();
    let obs = obligations_on_change(&rec, &changed);
    assert!(obs.contains(&Obligation::ReproveEnsures), "{obs:?}");
    assert!(obs.contains(&Obligation::RecheckBytesEqIr), "{obs:?}");
    let mut proof_only = rec.clone();
    proof_only.proof = "Other.lean:other".to_string();
    assert_eq!(
        obligations_on_change(&rec, &proof_only),
        vec![Obligation::ReverifyProofAxioms, Obligation::Rebind]
    );
}

#[test]
fn obl2_contract_canonical_text_exact() {
    let rec = clamp_record2();
    assert_eq!(
        rec.contract.canonical_text(),
        "requires(x0 >= -8);ensures(result <= 5,result >= -5);\
         effects=pure;panics=never;overflow=proven-absent;domain([-8,8])"
    );
    assert_eq!(rec.contract.ensures[0].text(), "result <= 5");
}

#[test]
fn obl2_contract_tampered_binding_rejected() {
    let mut rec = clamp_record2();
    rec.binding = "0".repeat(64);
    let errs =
        mizan_atlas_tools::atlas_contract::verify(&rec).expect_err("tampered binding must refuse");
    assert!(errs.iter().any(|e| e.contains("binding")), "{errs:?}");
}

#[test]
fn obl2_contract_version_refused() {
    let mut rec = clamp_record2();
    rec.version = 99;
    mizan_atlas_tools::atlas_contract::rebind(&mut rec);
    let errs = mizan_atlas_tools::atlas_contract::verify(&rec)
        .expect_err("unknown record version must refuse");
    assert!(errs.iter().any(|e| e.contains("version")), "{errs:?}");
}

#[test]
fn obl2_contract_rebind_restores_after_fact_tamper() {
    let mut rec = clamp_record2();
    rec.explanation_facts.pop();
    assert!(mizan_atlas_tools::atlas_contract::verify(&rec).is_err());
    mizan_atlas_tools::atlas_contract::rebind(&mut rec);
    let report =
        mizan_atlas_tools::atlas_contract::verify(&rec).expect("honest rebind verifies again");
    assert_eq!(report.checked_inputs, 17);
}

// ---- 3 src_atlas_gate ----

fn honest_gate_evidence() -> mizan_atlas_tools::atlas_gate::GateEvidence {
    use mizan_atlas_tools::atlas_gate::{GateEvidence, SandboxState};
    // CONST line: hex("t") = 74, kind theorem; TOTAL 1.
    GateEvidence {
        sandbox: SandboxState::Sandboxed,
        compile_exit: Some(0),
        sorry_warning: false,
        checker_exit: Some(0),
        checker_output: "CONST 74 theorem\nTOTAL 1\n".to_string(),
        leanchecker_exit: Some(0),
        textual_defaults: vec![],
        sorry_atoms: vec![],
    }
}

#[test]
fn obl2_atlas_gate_evaluate_accepts_honest_refuses_sorry() {
    let ok = mizan_atlas_tools::atlas_gate::evaluate_gate(&honest_gate_evidence());
    assert!(ok.accepted, "{:?}", ok.reasons);
    assert!(ok.reasons.is_empty());
    let mut bad = honest_gate_evidence();
    bad.sorry_atoms = vec!["sorry".to_string()];
    let verdict = mizan_atlas_tools::atlas_gate::evaluate_gate(&bad);
    assert!(!verdict.accepted);
    assert_eq!(verdict.reasons, vec!["sorry_atom:sorry".to_string()]);
    let mut bad2 = honest_gate_evidence();
    bad2.checker_output = "CONST 74 theorem\nTOTAL 2\n".to_string();
    let verdict = mizan_atlas_tools::atlas_gate::evaluate_gate(&bad2);
    assert!(!verdict.accepted);
    assert!(
        verdict
            .reasons
            .iter()
            .any(|r| r.contains("checker_total_mismatch")),
        "{:?}",
        verdict.reasons
    );
}

#[test]
fn obl2_atlas_gate_registry_verify_and_root() {
    use mizan_atlas_tools::atlas_gate::{
        make_binding_record, registry_root_hash, verify_registry, SegmentContent,
    };
    let content = SegmentContent {
        segment_id: "seg-1".to_string(),
        code: b"fn a() {}".to_vec(),
        lean: b"theorem a : True := trivial".to_vec(),
        explanation: b"segment seg-1".to_vec(),
        gate_verdict: "accept".to_string(),
        checker_sha256: "c".repeat(64),
        toolchain: "leanprover/lean4:v4.36.0".to_string(),
    };
    let rec = make_binding_record(&content);
    assert_eq!(rec.code_sha256.len(), 64);
    assert_eq!(rec.binding_sha256.len(), 64);
    let root = registry_root_hash(std::slice::from_ref(&rec));
    assert_eq!(root.len(), 64);
    let report = verify_registry(
        std::slice::from_ref(&rec),
        std::slice::from_ref(&content),
        &["seg-1".to_string()],
        Some(&root),
    );
    assert!(report.is_clean(), "{:?}", report.bad);
    assert!(report.is_anchored_clean());
    let mut tampered = content.clone();
    tampered.code = b"fn a() { panic!() }".to_vec();
    let report = verify_registry(
        std::slice::from_ref(&rec),
        std::slice::from_ref(&tampered),
        &["seg-1".to_string()],
        Some(&root),
    );
    assert!(!report.is_clean());
    assert_eq!(report.bad.len(), 1, "{:?}", report.bad);
}

// ---- 4 src_atlas_graph (big segment) ----

#[test]
fn obl2_graph_load_config_dict_values() {
    let root = temp_root("graph-config");
    let cfg = pj(r#"{"name":"demo","rust":["src/**/*.rs"],"suggestions":true}"#);
    let config = mizan_atlas_tools::atlas_graph::load_config(&root, Some(&cfg)).unwrap();
    assert_eq!(config.name, "demo");
    assert_eq!(config.rust, vec!["src/**/*.rs".to_string()]);
    assert!(config.suggestions);
    assert_eq!(config.source, "dict");
}

#[test]
fn obl2_graph_load_config_unknown_key_refused() {
    let root = temp_root("graph-config-unknown");
    let cfg = pj(r#"{"bogus_key":1}"#);
    let err = mizan_atlas_tools::atlas_graph::load_config(&root, Some(&cfg))
        .expect_err("unknown config key must refuse");
    assert!(err.contains("unknown keys"), "{err}");
    assert!(err.contains("bogus_key"), "{err}");
}

#[test]
fn obl2_graph_load_config_wrong_type_refused() {
    let root = temp_root("graph-config-type");
    let cfg = pj(r#"{"name":42}"#);
    let err = mizan_atlas_tools::atlas_graph::load_config(&root, Some(&cfg))
        .expect_err("wrong-typed config value must refuse");
    assert!(err.contains("name has wrong type"), "{err}");
}

#[test]
fn obl2_graph_audit_baseline_document_exact() {
    let data = pj(r#"{"nodes":[
             {"kind":"file","path":"src/a.rs","sha256":"aaa"},
             {"kind":"fn","path":"src/a.rs","sha256":"bbb"},
             {"kind":"file","path":"src/b.rs"}]}"#);
    let doc = mizan_atlas_tools::atlas_graph::audit_baseline_document(&data);
    assert_eq!(doc.get("schema"), Some(&Value::Int(1)));
    let files = doc.get("files").unwrap();
    assert_eq!(files.get("src/a.rs"), Some(&Value::Str("aaa".to_string())));
    assert_eq!(files.get("src/b.rs"), None);
    assert_eq!(files.as_obj().map(|o| o.len()), Some(1));
}

#[test]
fn obl2_graph_load_audit_baseline_roundtrip_and_bad() {
    let root = temp_root("graph-baseline");
    let path = root.join("baseline.json");
    std::fs::write(&path, r#"{"schema":1,"files":{"src/a.rs":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","src/b.rs":"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"}}"#).unwrap();
    let map = mizan_atlas_tools::atlas_graph::load_audit_baseline(&path).unwrap();
    assert_eq!(map.len(), 2);
    assert_eq!(
        map.get("src/a.rs").map(|s| s.as_str()),
        Some("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
    );
    std::fs::write(&path, "not json").unwrap();
    let err = mizan_atlas_tools::atlas_graph::load_audit_baseline(&path)
        .expect_err("malformed baseline must refuse");
    assert!(err.contains("not valid JSON"), "{err}");
}

#[test]
fn obl2_graph_validate_duplicate_node_and_stats() {
    let data = pj(r#"{"nodes":[
             {"id":"file:0123456789abcdef","kind":"file","name":"a.rs","path":"src/a.rs"},
             {"id":"file:0123456789abcdef","kind":"file","name":"a.rs","path":"src/a.rs"}],
            "edges":[],"stats":{"nodes":5,"edges":0}}"#);
    let err = mizan_atlas_tools::atlas_graph::validate_graph(&data)
        .expect_err("duplicate node id must refuse");
    assert!(err.contains("duplicate node id"), "{err}");
    assert!(err.contains("stats.nodes"), "{err}");
}

#[test]
fn obl2_graph_build_missing_root_refused() {
    let missing = temp_root("graph-build").join("no-such-dir");
    let err = mizan_atlas_tools::atlas_graph::build(&missing, None, None)
        .expect_err("missing root must refuse");
    assert!(err.contains("not an existing directory"), "{err}");
    let existing = temp_root("graph-build-ok");
    mizan_atlas_tools::atlas_graph::build(&existing, None, None).expect("existing root must build");
}

#[test]
fn obl2_graph_nid_kind_separates_identity() {
    let a = mizan_atlas_tools::atlas_graph::nid("file", "abc").unwrap();
    let b = mizan_atlas_tools::atlas_graph::nid("symbol", "abc").unwrap();
    assert_eq!(a, "file:ba7816bf8f01cfea");
    assert_eq!(b, "symbol:ba7816bf8f01cfea");
    assert_ne!(a, b);
    assert_eq!(mizan_atlas_tools::atlas_graph::ATLAS_SCHEMA_VERSION, 9);
}

// ---- 5 src_atlas_impact ----

fn impact_fixture2() -> Value {
    pj(r#"{"nodes":[
             {"id":"a","kind":"fn","name":"alpha","path":"src/a.rs","line":1},
             {"id":"b","kind":"fn","name":"beta","path":"src/b.rs","line":2},
             {"id":"c","kind":"fn","name":"gamma","path":"src/c.rs","line":3}],
            "edges":[
             {"src":"a","dst":"b","dimension":"D3_semantic","type":"references"},
             {"src":"b","dst":"c","dimension":"D3_semantic","type":"references"}]}"#)
}

#[test]
fn obl2_impact_index_prefix_query() {
    let index = mizan_atlas_tools::atlas_impact::impact_index(&impact_fixture2(), None).unwrap();
    let rows = mizan_atlas_tools::atlas_impact::impact_with_index(&index, "gam", 1).unwrap();
    let ids: Vec<&str> = rows
        .as_list()
        .unwrap()
        .iter()
        .filter_map(|r| r.get("id").and_then(Value::as_str))
        .collect();
    assert_eq!(ids, vec!["c", "b"]);
}

#[test]
fn obl2_impact_negative_depth_and_empty_query_refused() {
    let err = mizan_atlas_tools::atlas_impact::impact(&impact_fixture2(), "gamma", -1, None)
        .expect_err("negative depth must refuse");
    assert!(err.contains("depth"), "{err}");
    let err = mizan_atlas_tools::atlas_impact::impact(&impact_fixture2(), "  ", 1, None)
        .expect_err("empty query must refuse");
    assert!(err.contains("query"), "{err}");
}

// ---- 6 src_atlas_items ----

#[test]
fn obl2_items_strip_lean_blanks_comments_and_strings() {
    let text = "theorem alpha : True := trivial -- theorem beta\n\
                def s := \"theorem gamma\"\n\
                /- theorem delta -/ theorem epsilon : True := trivial\n";
    let clean = atlas_items_segment::strip_lean(text);
    assert!(clean.contains("theorem alpha"), "{clean:?}");
    assert!(clean.contains("theorem epsilon"), "{clean:?}");
    assert!(!clean.contains("beta"), "{clean:?}");
    assert!(!clean.contains("gamma"), "{clean:?}");
    assert!(!clean.contains("delta"), "{clean:?}");
}

#[test]
fn obl2_items_match_lean_and_macro() {
    assert_eq!(
        atlas_items_segment::items_match("lean", "theorem alpha : True := trivial"),
        vec![("theorem".to_string(), "alpha".to_string())]
    );
    assert_eq!(
        atlas_items_segment::items_match("rust", "macro_rules! make { () => {} }"),
        vec![("macro_rules".to_string(), "make".to_string())]
    );
    assert!(atlas_items_segment::items_match("lean", "let alpha := 1").is_empty());
}

// ---- 7 src_atlas_modes (big segment) ----

#[test]
fn obl2_modes_py_round_bankers() {
    use mizan_atlas_tools::atlas_modes::py_round;
    assert_eq!(py_round(2.5, 0), 2.0);
    assert_eq!(py_round(3.5, 0), 4.0);
    assert_eq!(py_round(1.2345, 2), 1.23);
    assert_eq!(py_round(-2.5, 0), -2.0);
}

#[test]
fn obl2_modes_pattern_vector_dimension_order() {
    let node = pj(r#"{"degree_by_dimension":{"D3_semantic":7,"D1_structure":2}}"#);
    let v = mizan_atlas_tools::atlas_modes::pattern_vector(&node).unwrap();
    assert_eq!(
        v,
        vec![
            Value::Int(2),
            Value::Int(0),
            Value::Int(7),
            Value::Int(0),
            Value::Int(0),
            Value::Int(0)
        ]
    );
}

#[test]
fn obl2_modes_directed_pattern_vector_in_out() {
    let node = pj(r#"{"degree_in_by_dimension":{"D1_structure":1},
            "degree_out_by_dimension":{"D1_structure":4,"D6_impact":9}}"#);
    let v = mizan_atlas_tools::atlas_modes::directed_pattern_vector(&node).unwrap();
    assert_eq!(v.len(), 12);
    assert_eq!(v[0], Value::Int(1));
    assert_eq!(v[6], Value::Int(4));
    assert_eq!(v[11], Value::Int(9));
}

#[test]
fn obl2_modes_relative_score_exact_and_refusals() {
    use mizan_atlas_tools::atlas_modes::relative_score;
    assert_eq!(relative_score(&Value::Int(0), &Value::Int(3)).unwrap(), 1.0);
    assert_eq!(
        relative_score(&Value::Int(1), &Value::Int(3)).unwrap(),
        0.75
    );
    assert!(relative_score(&Value::Bool(true), &Value::Int(3)).is_err());
    assert!(relative_score(&Value::Int(1), &Value::Int(0)).is_err());
    assert!(relative_score(&Value::Str("x".into()), &Value::Int(3)).is_err());
}

#[test]
fn obl2_modes_strip_rust_and_lean() {
    let clean = mizan_atlas_tools::atlas_modes::strip_rust_comments_and_strings(
        "fn alpha() {} // fn beta\nlet s = \"fn gamma\";\n",
    );
    assert!(clean.contains("fn alpha"), "{clean:?}");
    assert!(!clean.contains("beta"), "{clean:?}");
    assert!(!clean.contains("gamma"), "{clean:?}");
    let clean = mizan_atlas_tools::atlas_modes::strip_lean_comments_and_strings(
        "theorem alpha : True := trivial -- sorry\n",
    );
    assert!(clean.contains("theorem alpha"), "{clean:?}");
    assert!(!clean.contains("sorry"), "{clean:?}");
}

#[test]
fn obl2_modes_gap_signals_counts() {
    let files = pj(
        r#"{"a.lean":"theorem t : True := by sorry\ntheorem u : True := trivial\n",
            "b.rs":"unsafe fn f() {}\nfn g() {}\n"}"#,
    );
    let report = mizan_atlas_tools::atlas_modes::gap_signals(&files, 5).unwrap();
    let sorry = report.get("lean_sorry_admit").unwrap();
    assert_eq!(sorry.get("count"), Some(&Value::Int(1)));
    assert_eq!(sorry.get("files"), Some(&Value::Int(1)));
    let unsafe_ = report.get("rust_unsafe").unwrap();
    assert_eq!(unsafe_.get("count"), Some(&Value::Int(1)));
}

#[test]
fn obl2_modes_similar_top_refused() {
    let data = pj(r#"{"nodes":[]}"#);
    let err = mizan_atlas_tools::atlas_modes::similar(&data, "x", &Value::Int(0))
        .expect_err("top 0 must refuse");
    assert!(err.contains("top"), "{err}");
    let err = mizan_atlas_tools::atlas_modes::similar(&data, "x", &Value::Bool(true))
        .expect_err("bool top must refuse");
    assert!(err.contains("top"), "{err}");
}

#[test]
fn obl2_modes_impact_subset_refusals() {
    let data = pj(r#"{"nodes":[],"edges":[]}"#);
    let err = mizan_atlas_tools::atlas_modes::impact_subset(&data, " ", &Value::Int(1))
        .expect_err("empty query must refuse");
    assert!(err.contains("non-empty"), "{err}");
    let err = mizan_atlas_tools::atlas_modes::impact_subset(&data, "x", &Value::Int(-1))
        .expect_err("negative depth must refuse");
    assert!(
        err.contains("impact depth must be an integer >= 0"),
        "{err}"
    );
    let err = mizan_atlas_tools::atlas_modes::impact_subset(&data, "x", &Value::Bool(true))
        .expect_err("bool depth must refuse");
    assert!(
        err.contains("impact depth must be an integer >= 0"),
        "{err}"
    );
}

// ---- 8 src_atlas_premise ----

#[test]
fn obl2_premise_wrong_schema_is_error() {
    let root = temp_root("premise-schema");
    // Declared Python-quirk: wrong schema returns the empty
    // summary (leaves dropped), never a partial count.
    let data = pj(r#"{"schema_version":99,"leaves":[
             {"id":"L1","statement":"a claim","status":"unlinked","note":"open"}]}"#);
    let summary = mizan_atlas_tools::atlas_premise::check_registry_summary(&data, &root);
    assert_eq!(summary.get("premise_leaves"), Some(&Value::Int(0)));
    assert_eq!(summary.get("premise_errors"), Some(&Value::Int(0)));
}

#[test]
fn obl2_premise_proven_without_theorem_link_is_error() {
    let root = temp_root("premise-proven");
    let data = pj(r#"{"schema_version":1,"leaves":[
             {"id":"L1","statement":"a claim","status":"proven"}]}"#);
    let summary = mizan_atlas_tools::atlas_premise::check_registry_summary(&data, &root);
    assert_eq!(summary.get("premise_leaves"), Some(&Value::Int(1)));
    assert_eq!(summary.get("premise_ok"), Some(&Value::Bool(false)));
    assert!(matches!(summary.get("premise_errors"), Some(Value::Int(n)) if *n >= 1));
}

// ---- 9 src_atlas_repair ----

#[test]
fn obl2_repair_validators() {
    use mizan_atlas_tools::atlas_repair::{valid_label, valid_segment_id, valid_theorem_binding};
    assert!(valid_segment_id("seg-001"));
    assert!(!valid_segment_id(""));
    assert!(!valid_segment_id("has space"));
    assert!(valid_label("proven"));
    assert!(!valid_label("definitely-proven-trust-me"));
    assert!(valid_theorem_binding(
        "Mizan.Seg001.decisive",
        &"b".repeat(64)
    ));
    assert!(!valid_theorem_binding("nodots", &"b".repeat(64)));
    assert!(!valid_theorem_binding("Mizan.Seg001.decisive", "short"));
}

#[test]
fn obl2_repair_semantic_id_and_render() {
    use mizan_atlas_tools::atlas_repair::{derive, render, semantic_id, Evidence};
    let ev = Evidence {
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
        labels: vec!["proven".into()],
    };
    let cal = derive(&ev);
    let sid = semantic_id(&ev, &cal);
    assert_eq!(sid.len(), 64);
    let mut ev2 = ev.clone();
    ev2.points.push(2000);
    assert_ne!(semantic_id(&ev2, &derive(&ev2)), sid);
    let text = render(&ev, &cal, 2);
    assert!(text.contains("seg-001"), "{text}");
    assert!(text.contains("tier=L2"), "{text}");
    assert!(text.contains("kill=19/20"), "{text}");
}

// ---- 10 src_atlas_toml ----

#[test]
fn obl2_atlas_toml_inline_table_and_array() {
    use mizan_atlas_tools::toml::TomlValue;
    let doc =
        mizan_atlas_tools::atlas_toml::parse("point = {x = 1, y = 2}\nports = [8000, 8001]\n")
            .unwrap();
    let point = doc
        .iter()
        .find(|(k, _)| k == "point")
        .map(|(_, v)| v)
        .unwrap();
    let TomlValue::Table(point) = point else {
        panic!("point not a table: {point:?}")
    };
    assert!(point
        .iter()
        .any(|(k, v)| k == "x" && matches!(v, TomlValue::Int(1))));
    assert!(point
        .iter()
        .any(|(k, v)| k == "y" && matches!(v, TomlValue::Int(2))));
    let ports = doc
        .iter()
        .find(|(k, _)| k == "ports")
        .map(|(_, v)| v)
        .unwrap();
    let TomlValue::List(ports) = ports else {
        panic!("ports not a list: {ports:?}")
    };
    assert_eq!(ports.len(), 2);
    assert!(matches!(ports[1], TomlValue::Int(8001)));
}

#[test]
fn obl2_atlas_toml_string_escapes_and_literal() {
    use mizan_atlas_tools::toml::TomlValue;
    let doc =
        mizan_atlas_tools::atlas_toml::parse("a = \"line\\nbreak\"\nb = 'raw\\ntext'\n").unwrap();
    let get = |k: &str| doc.iter().find(|(n, _)| n == k).map(|(_, v)| v);
    assert!(matches!(get("a"), Some(TomlValue::Str(s)) if s == "line\nbreak"));
    assert!(matches!(get("b"), Some(TomlValue::Str(s)) if s == "raw\\ntext"));
}

// ---- 11 src_atlas_write (big segment) ----

#[test]
fn obl2_write_py_str_vs_py_repr() {
    use mizan_atlas_tools::atlas_write::{py_repr, py_str};
    assert_eq!(py_str(&Value::Str("plain".into())), "plain");
    assert_eq!(py_repr(&Value::Str("plain".into())), "'plain'");
    assert_eq!(py_str(&Value::Bool(true)), "True");
    assert_eq!(py_str(&Value::Null), "None");
    assert_eq!(py_str(&Value::Int(7)), "7");
}

#[test]
fn obl2_write_summary_strips_config_path_and_caps() {
    let data = pj(
        r#"{"stats":{"config_source":"/home/someone/project/code-atlas.toml","nodes":3},
            "dimensions":[],"deviation":{},
            "compression_candidates":[{"count":2,"saved_lines":10},{"count":1,"saved_lines":5}],
            "suggestions_unproven":[1,2,3]}"#,
    );
    let summary = mizan_atlas_tools::atlas_write::summary(&data).unwrap();
    let stats = summary.get("stats").unwrap();
    assert_eq!(
        stats.get("config_source"),
        Some(&Value::Str("code-atlas.toml".to_string()))
    );
    assert_eq!(
        summary.get("compression_candidate_saved_lines_top50"),
        Some(&Value::Int(15))
    );
    assert_eq!(
        summary.get("suggestions_unproven_total"),
        Some(&Value::Int(3))
    );
    assert_eq!(
        summary.get("top_compression_candidates_cap"),
        Some(&Value::Int(20))
    );
}

#[test]
fn obl2_write_bare_report_counts_and_search() {
    let data = pj(r#"{"stats":{"nodes":2},
            "deviation":{"layering":[1,2],"declared_crate_order":["a"]},
            "compression_candidates":[{"count":3,"example":"x.rs","text":"dup"}],
            "lines":[{"path":"src/a.rs","line":4,"id":"fn:1","text":"pub fn Score() {}"}]}"#);
    let report = mizan_atlas_tools::atlas_write::bare_report(&data, Some("score"), None).unwrap();
    assert!(report.contains("\"layering\": 2"), "{report}");
    assert!(!report.contains("declared_crate_order"), "{report}");
    assert!(report.contains("3 x.rs dup"), "{report}");
    assert!(
        report.contains("src/a.rs:4 fn:1 pub fn Score() {}"),
        "{report}"
    );
}

#[test]
fn obl2_write_outputs_writes_atlas_json_without_lines() {
    let root = temp_root("write-outputs");
    let out = root.join("out");
    let data = pj(r#"{"stats":{"nodes":1},"dimensions":[],"deviation":{},
            "compression_candidates":[],"lines":[{"text":"secret"}],
            "nodes":[],"edges":[]}"#);
    mizan_atlas_tools::atlas_write::write_outputs(&data, &out).unwrap();
    let atlas = std::fs::read_to_string(out.join("atlas.json")).unwrap();
    assert!(atlas.contains("\"nodes\""), "{atlas}");
    assert!(!atlas.contains("secret"), "{atlas}");
    let line_index = std::fs::read_to_string(out.join("line-index.json")).unwrap();
    assert!(line_index.contains("secret"), "{line_index}");
    assert!(out.join("summary.json").exists());
    assert!(out.join("atlas-2d.svg").exists());
}

#[test]
fn obl2_write_compact_escapes() {
    let v = Value::Str("a\"b\\c\nd".into());
    assert_eq!(
        mizan_atlas_tools::atlas_write::dumps_compact(&v),
        "\"a\\\"b\\\\c\\nd\""
    );
    assert_eq!(
        mizan_atlas_tools::atlas_write::dumps_compact(&Value::Float(2.5)),
        "2.5"
    );
}

#[test]
fn obl2_write_svg_3d_mode_accepted() {
    let data = pj(
        r#"{"nodes":[{"id":"file:0000000000000001","kind":"file","name":"a.rs",
           "path":"src/a.rs","lang":"rust","lines":10,"degree":1,"crate_index":0,
           "xy":[1.0,2.0],"xyz":[1.0,2.0,3.0],
           "features":{"size_log_lines":1.0,"layer":0,
           "impact_degree":1,"risk_proxy":0.5}}],"edges":[]}"#,
    );
    let view = mizan_atlas_tools::atlas_write::svg(&data, "3d").unwrap();
    assert!(view.contains("<svg"), "{view}");
    assert!(view.contains("a.rs"), "{view}");
}

#[test]
fn obl2_write_fuzz_plan_limit_refused() {
    let plan = pj(r#"{"targets":[]}"#);
    let root = temp_root("write-fuzz");
    let err =
        mizan_atlas_tools::atlas_write::run_fuzz_plan(&plan, &root, &Value::Int(0), &Value::Int(5))
            .expect_err("fuzz limit 0 must refuse");
    assert!(err.contains("limit"), "{err}");
}

#[test]
fn obl2_write_outputs_non_object_refused() {
    let root = temp_root("write-non-object");
    let err =
        mizan_atlas_tools::atlas_write::write_outputs(&Value::List(vec![]), &root.join("out"))
            .expect_err("non-object atlas data must refuse");
    assert!(err.contains("not iterable"), "{err}");
}

// ---- 12 src_bin_atlas_remote_diff ----

#[test]
fn obl2_remote_diff_help_exit_zero() {
    let o = run_bin(env!("CARGO_BIN_EXE_atlas_remote_diff"), &["--help"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stdout(&o).contains("usage: atlas_remote_diff"),
        "{}",
        stdout(&o)
    );
}

#[test]
fn obl2_remote_diff_unknown_arg_exit_two() {
    let o = run_bin(env!("CARGO_BIN_EXE_atlas_remote_diff"), &["--no-such-flag"]);
    assert_eq!(o.status.code(), Some(2), "{}", stdout(&o));
    assert!(stderr(&o).contains("unrecognized"), "{}", stderr(&o));
}

// ---- 13 src_bin_code_atlas ----

fn code_atlas_fixture2(name: &str) -> PathBuf {
    let root = temp_root(name);
    write(
        &root,
        "Cargo.toml",
        "[workspace]\nmembers=[\"crates/engine-core\",\"crates/engine-verify\"]\n",
    );
    write(
        &root,
        "crates/engine-core/Cargo.toml",
        "[package]\nname=\"engine-core\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
    );
    write(
        &root,
        "crates/engine-verify/Cargo.toml",
        "[package]\nname=\"engine-verify\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
    );
    write(
        &root,
        "crates/engine-core/src/lib.rs",
        "pub fn score_answer(x: i64) -> i64 { x + 1 }\n",
    );
    write(
        &root,
        "crates/engine-verify/src/lib.rs",
        "pub mod scoring;\n",
    );
    write(
        &root,
        "crates/engine-verify/src/scoring.rs",
        "pub fn verdict(x: i64) -> i64 { x + 2 }\n",
    );
    write(
        &root,
        "code-atlas.toml",
        "name=\"fixture\"\nrust=[\"crates/**/*.rs\"]\nlean=[\"lean/*.lean\"]\n\
         proof_cards=[\"crates/**/proof/**/*.md\"]\n\
         crate_order=[\"engine-core\",\"engine-verify\"]\n\
         require_proof_cards=false\nproof_links=\"cards\"\n\
         proof_card_segment=\"path\"\n",
    );
    root
}

#[test]
fn obl2_code_atlas_definitions_missing_is_empty_success() {
    let root = code_atlas_fixture2("code-atlas-defs-missing");
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--definitions",
            "no_such_item_xyz",
        ],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(stdout(&o).trim(), "", "{}", stdout(&o));
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--definitions",
            "score_answer",
        ],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(stdout(&o).contains("fn score_answer"), "{}", stdout(&o));
}

#[test]
fn obl2_code_atlas_help_and_unknown_arg() {
    let o = run_bin(env!("CARGO_BIN_EXE_code_atlas"), &["--help"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).contains("usage: code_atlas"), "{}", stdout(&o));
    let o = run_bin(env!("CARGO_BIN_EXE_code_atlas"), &["--no-such-flag"]);
    assert_eq!(o.status.code(), Some(2), "{}", stdout(&o));
}

// ---- 14 src_bin_gen_code_map ----

fn gen_code_map_run(root: &Path) -> Output {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let home = std::env::var("HOME").unwrap_or_default();
    Command::new(env!("CARGO_BIN_EXE_gen_code_map"))
        .env("MIZAN_GEN_CODE_MAP_ROOT", root)
        .env("CARGO", &cargo)
        .env("CARGO_HOME", format!("{home}/.cargo"))
        .env("RUSTUP_HOME", format!("{home}/.rustup"))
        .output()
        .unwrap()
}

fn gen_fixture2(name: &str) -> PathBuf {
    let root = temp_root(name);
    write(
        &root,
        "Cargo.toml",
        "[workspace]\nmembers=[\"crates/demo\",\"crates/util\"]\nresolver=\"2\"\n",
    );
    write(
        &root,
        "crates/demo/Cargo.toml",
        "[package]\nname=\"demo\"\nversion=\"0.1.0\"\nedition=\"2021\"\n\
         [dependencies]\nutil={path=\"../util\"}\n",
    );
    write(
        &root,
        "crates/util/Cargo.toml",
        "[package]\nname=\"util\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
    );
    write(&root, "crates/demo/src/lib.rs", "pub fn one() {}\n");
    write(
        &root,
        "crates/util/src/lib.rs",
        "pub fn two() {}\npub fn three() {}\n",
    );
    root
}

#[test]
fn obl2_gen_code_map_module_tree_lists_both_crates() {
    let root = gen_fixture2("gen-tree");
    let o = gen_code_map_run(&root);
    assert!(o.status.success(), "{}", stderr(&o));
    let tree = std::fs::read_to_string(root.join("docs/module-tree.txt")).unwrap();
    assert!(tree.contains("demo"), "{tree}");
    assert!(tree.contains("util"), "{tree}");
}

#[test]
fn obl2_gen_code_map_depgraph_has_dependency_edge() {
    let root = gen_fixture2("gen-depgraph");
    let o = gen_code_map_run(&root);
    assert!(o.status.success(), "{}", stderr(&o));
    let dot = std::fs::read_to_string(root.join("docs/depgraph.dot")).unwrap();
    assert!(dot.contains("\"demo\" -> \"util\""), "{dot}");
}

// ---- 15 src_globmatch ----

#[test]
fn obl2_globmatch_unterminated_class_is_literal() {
    use mizan_atlas_tools::globmatch::fnmatch;
    assert!(fnmatch("[abc", "[abc"));
    assert!(!fnmatch("a", "[abc"));
    assert!(!fnmatch("xabc", "[abc"));
    assert!(fnmatch("anything/at/all", "**"));
    assert!(fnmatch("", "*"));
    assert!(!fnmatch("", "?"));
}

#[test]
fn obl2_globmatch_glob_files_nonrecursive_and_magic() {
    let root = temp_root("glob-nonrecursive");
    write(&root, "src/lib.rs", "x");
    write(&root, "src/deep/mod.rs", "x");
    write(&root, "src/main.rs", "x");
    let found = mizan_atlas_tools::globmatch::glob_files(&root, &["src/*.rs".to_string()]);
    let keys: Vec<&String> = found.keys().collect();
    assert_eq!(
        keys,
        vec![&"src/lib.rs".to_string(), &"src/main.rs".to_string()]
    );
    let found = mizan_atlas_tools::globmatch::glob_files(&root, &["src/m?in.rs".to_string()]);
    assert_eq!(found.len(), 1);
    assert!(found.contains_key("src/main.rs"));
}

// ---- 16 src_hash ----

#[test]
fn obl2_hash_sha256_multiblock_vector() {
    // NIST 448-bit message vector.
    assert_eq!(
        mizan_atlas_tools::hash::sha256_hex(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
        ),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
}

#[test]
fn obl2_hash_sha1_empty_and_git_blob_empty() {
    assert_eq!(
        mizan_atlas_tools::hash::sha1_hex(b""),
        "da39a3ee5e6b4b0d3255bfef95601890afd80709"
    );
    assert_eq!(
        mizan_atlas_tools::hash::git_blob_sha(b""),
        "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
    );
}

// ---- 17 src_json ----

#[test]
fn obl2_json_depth_cap_is_typed_error() {
    let deep = "[".repeat(200) + &"]".repeat(200);
    let err = parse(&deep).expect_err("deep nesting must refuse, not abort");
    assert!(err.0.contains("Maximum nesting depth"), "{}", err.0);
    let ok = "[".repeat(10) + "1" + &"]".repeat(10);
    assert!(parse(&ok).is_ok());
}

#[test]
fn obl2_json_value_semantics_and_ascii_dumps() {
    use mizan_atlas_tools::json::{dumps, DumpsOpts};
    let v = pj(r#"{"a":1,"a":2,"b":[true,null]}"#);
    assert_eq!(v.get("a"), Some(&Value::Int(2)), "last key wins");
    let dup = Value::Obj(vec![
        ("a".to_string(), Value::Int(1)),
        ("a".to_string(), Value::Int(2)),
    ]);
    assert_eq!(dup.get("a"), Some(&Value::Int(2)), "get returns last");
    assert!(!Value::Int(0).truthy());
    assert!(Value::Str("x".into()).truthy());
    assert_eq!(Value::List(vec![]).type_name(), "list");
    assert_eq!(Value::Null.type_name(), "NoneType");
    let text = dumps(
        &Value::Str("caf\u{e9}".into()),
        &DumpsOpts {
            indent: None,
            sort_keys: false,
            ensure_ascii: true,
        },
    );
    assert_eq!(text, "\"caf\\u00e9\"");
}

// ---- 18 src_lib (surface; contributes 0 distinct fn) ----

#[test]
fn obl2_py_char_prefix_len_unicode() {
    use mizan_atlas_tools::py::{char_len, char_prefix, repr_str_list};
    assert_eq!(char_len("a\u{e9}\u{1f600}"), 3);
    assert_eq!(char_prefix("a\u{e9}\u{1f600}b", 2), "a\u{e9}");
    assert_eq!(char_prefix("ab", 9), "ab");
    assert_eq!(
        repr_str_list(&["a".to_string(), "b'c".to_string()]),
        "['a', \"b'c\"]"
    );
}

#[test]
fn obl2_py_normalize_relpath_expanduser() {
    use mizan_atlas_tools::py::{expanduser, normalize, relpath};
    assert_eq!(
        normalize(Path::new("/a/b/../c/./d")),
        PathBuf::from("/a/c/d")
    );
    assert_eq!(relpath(Path::new("/a/b/c"), Path::new("/a")), "b/c");
    let home = std::env::var("HOME").unwrap_or_default();
    if !home.is_empty() {
        assert_eq!(expanduser("~/x"), format!("{home}/x"));
    }
    assert_eq!(expanduser("/abs/path"), "/abs/path");
}

// ---- 20 src_toml ----

#[test]
fn obl2_toml_inline_table_and_array() {
    use mizan_atlas_tools::toml::{parse as toml_parse, TomlValue};
    let doc = toml_parse("point = {x = 1, y = 2}\nports = [8000, 8001]\n").unwrap();
    let point = doc
        .iter()
        .find(|(k, _)| k == "point")
        .map(|(_, v)| v)
        .unwrap();
    let TomlValue::Table(point) = point else {
        panic!("point not a table: {point:?}")
    };
    assert_eq!(point.len(), 2);
    let ports = doc
        .iter()
        .find(|(k, _)| k == "ports")
        .map(|(_, v)| v)
        .unwrap();
    let TomlValue::List(ports) = ports else {
        panic!("ports not a list: {ports:?}")
    };
    assert!(matches!(ports[0], TomlValue::Int(8000)));
}

#[test]
fn obl2_toml_string_escapes_and_literal() {
    use mizan_atlas_tools::toml::{parse as toml_parse, TomlValue};
    let doc = toml_parse("a = \"line\\nbreak\"\nb = 'raw\\ntext'\n").unwrap();
    let get = |k: &str| doc.iter().find(|(n, _)| n == k).map(|(_, v)| v);
    assert!(matches!(get("a"), Some(TomlValue::Str(s)) if s == "line\nbreak"));
    assert!(matches!(get("b"), Some(TomlValue::Str(s)) if s == "raw\\ntext"));
    assert!(toml_parse("a = \"unterminated\n").is_err());
}

// ---- 21 tests_atlas_cli (code under test: code_atlas CLI) ----

#[test]
fn obl2_cli_bare_no_write_prints_without_writing() {
    let root = code_atlas_fixture2("cli-bare");
    let out = root.join("out");
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--no-cache",
            "--no-write",
        ],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(stdout(&o).contains("deviation:"), "{}", stdout(&o));
    assert!(!out.join("atlas.json").exists());
}

#[test]
fn obl2_cli_fuzz_limit_zero_rejected() {
    let root = code_atlas_fixture2("cli-fuzz-limit");
    let out = root.join("out");
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--no-cache",
            "--run-fuzz",
            "--fuzz-limit",
            "0",
        ],
    );
    assert!(!o.status.success(), "{}", stdout(&o));
    assert!(
        stderr(&o).contains("limit") || stdout(&o).contains("limit"),
        "{} / {}",
        stdout(&o),
        stderr(&o)
    );
}

// ---- 22 tests_atlas_repair (code under test: atlas_repair) ----

fn repair_record2() -> Value {
    let points: Vec<String> = (0..64).map(|i| (i * 16).to_string()).collect();
    pj(&format!(
        "{{\"segment_id\":\"seg-001\",\"code_fingerprint\":\"{}\",\"domain_width\":1024,\
          \"points\":[{}],\"mutation_killed\":19,\"mutation_total\":20,\
          \"mutation_equivalent_excluded\":3,\"grade\":\"proven\",\"decisive_theorem\":true,\
          \"theorem_name\":\"Mizan.Seg001.decisive\",\"theorem_hash\":\"{}\",\
          \"labels\":[\"proven\"],\"claimed_trust\":97.15,\"claimed_tier\":2}}",
        "a".repeat(64),
        points.join(","),
        "b".repeat(64)
    ))
}

#[test]
fn obl2_repair_test_registry_duplicate_rejected() {
    let rec = repair_record2();
    let single = mizan_atlas_tools::atlas_repair::verify_registry(std::slice::from_ref(&rec));
    assert!(single.is_empty(), "single record must verify: {single:?}");
    let errors = mizan_atlas_tools::atlas_repair::verify_registry(&[rec.clone(), rec]);
    assert!(
        errors
            .iter()
            .any(|e| e.contains("duplicate semantic identity")),
        "duplicate registry record must refuse: {errors:?}"
    );
}

#[test]
fn obl2_repair_test_freshness_only_after_verify() {
    use mizan_atlas_tools::atlas_repair::FreshnessLedger;
    let mut ledger = FreshnessLedger::new();
    assert!(ledger.is_empty());
    assert!(ledger.verify_and_record(&repair_record2(), None));
    assert_eq!(ledger.len(), 1);
    let mut bad = repair_record2();
    if let Value::Obj(pairs) = &mut bad {
        for (k, v) in pairs.iter_mut() {
            if k == "claimed_trust" {
                *v = Value::Float(100.0);
            }
        }
    }
    assert!(!ledger.verify_and_record(&bad, None));
    assert_eq!(ledger.len(), 1, "failed verify must not record freshness");
}

// ---- 23 tests_ported_atlas_remote_diff (code under test: bin) ----

fn remote_fixture2(name: &str) -> (PathBuf, PathBuf) {
    let base = temp_root(name);
    let root = base.join("root");
    write(&root, "README.md", "same\n");
    (base, root)
}

#[test]
fn obl2_remote_test_structural_defect_manifest_refused() {
    let (base, root) = remote_fixture2("remote-structural");
    let manifest = base.join("remote.json");
    std::fs::write(
        &manifest,
        r#"{"files":{"README.md":{"git_blob_sha":"not-a-sha"}}}"#,
    )
    .unwrap();
    let o = run_bin(
        env!("CARGO_BIN_EXE_atlas_remote_diff"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-impact",
            "--remote-manifest",
            manifest.to_str().unwrap(),
        ],
    );
    assert_ne!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(
        !stdout(&o).contains("\"matches_remote\": true"),
        "{}",
        stdout(&o)
    );
    assert!(
        stdout(&o).contains("git_blob_sha must be 40")
            || stderr(&o).contains("git_blob_sha must be 40"),
        "{} / {}",
        stdout(&o),
        stderr(&o)
    );
}

#[test]
fn obl2_remote_test_missing_manifest_file_refused() {
    let (base, root) = remote_fixture2("remote-missing");
    let o = run_bin(
        env!("CARGO_BIN_EXE_atlas_remote_diff"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-impact",
            "--remote-manifest",
            base.join("no-such.json").to_str().unwrap(),
        ],
    );
    assert_ne!(o.status.code(), Some(0), "{}", stdout(&o));
}

// ---- repair round (red held-out survivors R03a/R04a/R06b/R07a/
// R10b/R11a/R14a/R22a/R23b, 2026-12-28): one new obligation per
// named behavioral survivor, registered obl-03e/04k/06e/07k/10e/
// 11k/14e/22e/23e. ----

#[test]
fn obl2_atlas_gate_each_allowed_axiom_accepted() {
    // evaluate_gate must accept honest evidence citing each allowed
    // axiom by its exact name (propext, Classical.choice,
    // Quot.sound); a typo in ALLOWED_AXIOMS rejects that axiom.
    assert_eq!(
        mizan_atlas_tools::atlas_gate::ALLOWED_AXIOMS,
        ["propext", "Classical.choice", "Quot.sound"]
    );
    for ax_hex in [
        "70726f70657874",                   // propext
        "436c6173736963616c2e63686f696365", // Classical.choice
        "51756f742e736f756e64",             // Quot.sound
    ] {
        let mut ev = honest_gate_evidence();
        ev.checker_output = format!("CONST 74 theorem {ax_hex}\nTOTAL 1\n");
        let verdict = mizan_atlas_tools::atlas_gate::evaluate_gate(&ev);
        assert!(verdict.accepted, "{ax_hex}: {:?}", verdict.reasons);
        assert!(
            verdict.reasons.is_empty(),
            "{ax_hex}: {:?}",
            verdict.reasons
        );
    }
    // A non-allowed axiom is still refused by name.
    let mut ev = honest_gate_evidence();
    ev.checker_output = "CONST 74 theorem 736f7272794178\nTOTAL 1\n".to_string();
    let verdict = mizan_atlas_tools::atlas_gate::evaluate_gate(&ev);
    assert!(!verdict.accepted);
    assert_eq!(verdict.reasons, vec!["bad_axiom:t:sorryAx".to_string()]);
}

#[test]
fn obl2_graph_stem_str_module_resolution() {
    // stem_str("src/alpha.rs") must be "alpha": the module declared
    // in alpha.rs resolves to src/alpha/beta.rs, producing exactly
    // one contains_module edge. A stem that drops its last char
    // looks under src/alph/ and the edge vanishes.
    let root = temp_root("graph-stem");
    write(&root, "src/alpha.rs", "pub mod beta;\n");
    write(&root, "src/alpha/beta.rs", "pub fn beta() {}\n");
    let data =
        mizan_atlas_tools::atlas_graph::build(&root, None, None).expect("stem fixture must build");
    let edges = data.get("edges").and_then(Value::as_list).unwrap();
    let contains: Vec<&Value> = edges
        .iter()
        .filter(|e| e.get("type").and_then(Value::as_str) == Some("contains_module"))
        .collect();
    assert_eq!(contains.len(), 1, "edges: {edges:?}");
}

#[test]
fn obl2_items_match_inline_and_anchored_multi_decl() {
    // items_match on a multi-decl line returns the anchored decl
    // once plus each new inline decl, in order, without duplicates.
    let found = atlas_items_segment::items_match("rust", "pub fn alpha() {}; pub fn beta() {}");
    assert_eq!(
        found,
        vec![
            ("fn".to_string(), "alpha".to_string()),
            ("fn".to_string(), "beta".to_string()),
        ]
    );
    let found =
        atlas_items_segment::items_match("rust", "pub struct Widget; pub enum Gadget { A }");
    assert_eq!(
        found,
        vec![
            ("struct".to_string(), "Widget".to_string()),
            ("enum".to_string(), "Gadget".to_string()),
        ]
    );
}

#[test]
fn obl2_modes_gap_signals_negative_cap_slice() {
    // slice_cap_len with a negative cap drops exactly that many
    // examples from the end (Python-style cap): 3 hits, cap -1
    // shows the first 2, cap -2 shows the first 1.
    let files = pj(
        r#"{"a.lean":"theorem t : True := by sorry\ntheorem u : True := by sorry\ntheorem v : True := by sorry\n"}"#,
    );
    let report = mizan_atlas_tools::atlas_modes::gap_signals(&files, -1).unwrap();
    let sorry = report.get("lean_sorry_admit").unwrap();
    assert_eq!(sorry.get("count"), Some(&Value::Int(3)));
    let examples = sorry.get("examples").and_then(Value::as_list).unwrap();
    assert_eq!(examples.len(), 2, "cap -1 of 3: {examples:?}");
    assert_eq!(examples[0].get("line"), Some(&Value::Int(1)));
    assert_eq!(examples[1].get("line"), Some(&Value::Int(2)));
    let report = mizan_atlas_tools::atlas_modes::gap_signals(&files, -2).unwrap();
    let examples = report
        .get("lean_sorry_admit")
        .unwrap()
        .get("examples")
        .and_then(Value::as_list)
        .unwrap();
    assert_eq!(examples.len(), 1, "cap -2 of 3: {examples:?}");
    assert_eq!(examples[0].get("line"), Some(&Value::Int(1)));
}

#[test]
fn obl2_atlas_toml_radix_integer_literals() {
    // bare_value parses 0x/0o/0b integer literals in their radix.
    use mizan_atlas_tools::toml::TomlValue;
    let doc =
        mizan_atlas_tools::atlas_toml::parse("hex = 0xff\noct = 0o17\nbin = 0b101\ndec = 255\n")
            .unwrap();
    let get = |k: &str| doc.iter().find(|(n, _)| n == k).map(|(_, v)| v);
    assert!(matches!(get("hex"), Some(TomlValue::Int(255))), "{doc:?}");
    assert!(matches!(get("oct"), Some(TomlValue::Int(15))), "{doc:?}");
    assert!(matches!(get("bin"), Some(TomlValue::Int(5))), "{doc:?}");
    assert!(matches!(get("dec"), Some(TomlValue::Int(255))), "{doc:?}");
}

#[test]
fn obl2_write_svg_quote_and_ampersand_escaped() {
    // html_escape emits &quot; (with semicolon) for a quote and
    // &amp; for an ampersand in the node path title.
    let data = pj(
        r#"{"nodes":[{"id":"file:0000000000000001","kind":"file","name":"a.rs",
           "path":"src/a\"b&c.rs","lang":"rust","lines":10,"degree":1,"crate_index":0,
           "xy":[1.0,2.0],"features":{"size_log_lines":1.0,"layer":0,
           "impact_degree":1,"risk_proxy":0.5}}],"edges":[]}"#,
    );
    let view = mizan_atlas_tools::atlas_write::svg(&data, "2d").unwrap();
    assert!(view.contains("a&quot;b&amp;c.rs"), "{view}");
    assert!(!view.contains("&quotb"), "{view}");
    assert!(!view.contains("a\"b&c"), "{view}");
}

#[test]
fn obl2_gen_code_map_module_lines_in_json() {
    // The code-map JSON module nodes carry each module's exact line
    // count: demo lib.rs is 1 line, util lib.rs is 2 lines, beside
    // the crate nodes with the same totals (2 occurrences each).
    let root = gen_fixture2("gen-module-lines");
    let o = gen_code_map_run(&root);
    assert!(o.status.success(), "{}", stderr(&o));
    let html = std::fs::read_to_string(root.join("docs/code-map-3d.html")).unwrap();
    assert_eq!(html.matches("\"lines\": 1").count(), 2, "{html}");
    assert_eq!(html.matches("\"lines\": 2").count(), 2, "{html}");
    assert_eq!(html.matches("\"lines\": 3").count(), 0, "{html}");
}

#[test]
fn obl2_repair_test_unchecked_decisive_grade_refused() {
    // verify_segment grade legality: an unchecked grade carrying a
    // decisive theorem is refused for grade_legality alone, with
    // claimed trust/tier matching the re-derived calibration.
    use mizan_atlas_tools::atlas_repair::{derive, verify_segment, Evidence};
    let ev = Evidence {
        segment_id: "seg-001".into(),
        code_fingerprint: "a".repeat(64),
        domain_width: 1024,
        points: (0..64).map(|i| i * 16).collect(),
        mutation_killed: 19,
        mutation_total: 20,
        mutation_equivalent_excluded: 3,
        grade: "unchecked".into(),
        decisive_theorem: true,
        theorem_name: "Mizan.Seg001.decisive".into(),
        theorem_hash: "b".repeat(64),
        labels: vec!["unchecked".into()],
    };
    let cal = derive(&ev);
    let points: Vec<String> = ev.points.iter().map(|p| p.to_string()).collect();
    let rec = pj(&format!(
        "{{\"segment_id\":\"seg-001\",\"code_fingerprint\":\"{}\",\"domain_width\":1024,\
          \"points\":[{}],\"mutation_killed\":19,\"mutation_total\":20,\
          \"mutation_equivalent_excluded\":3,\"grade\":\"unchecked\",\"decisive_theorem\":true,\
          \"theorem_name\":\"Mizan.Seg001.decisive\",\"theorem_hash\":\"{}\",\
          \"labels\":[\"unchecked\"],\"claimed_trust\":{},\"claimed_tier\":{}}}",
        "a".repeat(64),
        points.join(","),
        "b".repeat(64),
        cal.trust,
        cal.tier
    ));
    let (pass, reasons, _) = verify_segment(&rec, None);
    assert!(!pass, "unchecked+decisive must refuse");
    assert_eq!(reasons.len(), 1, "{reasons:?}");
    assert!(reasons[0].contains("grade_legality"), "{reasons:?}");
}

#[test]
fn obl2_remote_test_consistent_blob_and_sha_accepted() {
    // compare_manifests: a remote entry carrying both git_blob_sha
    // and sha256 that agree with the local file is consistent
    // evidence and matches (exit 0), never refused as inconsistent.
    use mizan_atlas_tools::hash::{git_blob_sha, sha256_hex};
    let (base, root) = remote_fixture2("remote-consistent");
    let manifest = base.join("remote.json");
    std::fs::write(
        &manifest,
        format!(
            r#"{{"schema":"mizan-atlas-remote-manifest/v1","source":"github-connector-tree-read","owner":"o","repo":"r","branch":"main","commit_sha":"{}","read_at":"2026-12-20T22:00:00+00:00","readback":{{"complete_tree":true,"head_rechecked":true,"method":"test"}},"files":{{"README.md":{{"git_blob_sha":"{}","sha256":"{}","bytes":5}}}}}}"#,
            "a".repeat(40),
            git_blob_sha(b"same\n"),
            sha256_hex(b"same\n")
        ),
    )
    .unwrap();
    let o = run_bin(
        env!("CARGO_BIN_EXE_atlas_remote_diff"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-impact",
            "--remote-manifest",
            manifest.to_str().unwrap(),
        ],
    );
    assert_eq!(o.status.code(), Some(0), "{} / {}", stdout(&o), stderr(&o));
    let report = parse(&stdout(&o)).unwrap_or(Value::Null);
    assert_eq!(
        report.get("matches_remote"),
        Some(&Value::Bool(true)),
        "{report:?}"
    );
    let counts = report.get("counts").unwrap();
    assert_eq!(counts.get("identical"), Some(&Value::Int(1)), "{report:?}");
}

// ---- redo2 (red re-attack survivors S01b..S23b, 2026-12-28):
// one new obligation per named behavioral survivor class
// (boundary / validation / unobligated fn), registered in
// atlas-obligations.json with the red mutant as planted fault. ----

#[test]
fn obl2r_argparse_ambiguous_exactly_two_options() {
    // parse: a prefix matching exactly two options (--no-write,
    // --no-cache) is an ambiguous-option error, not unrecognized.
    let o = run_bin(env!("CARGO_BIN_EXE_code_atlas"), &["--no-"]);
    assert_eq!(o.status.code(), Some(2), "{}", stdout(&o));
    assert!(
        stderr(&o).contains("ambiguous option: --no- could match --no-write, --no-cache"),
        "{}",
        stderr(&o)
    );
    assert!(!stderr(&o).contains("unrecognized"), "{}", stderr(&o));
}

#[test]
fn obl2r_atlas_gate_duplicate_const_refused() {
    // evaluate_gate: the same CONST twice is duplicate_const,
    // even when TOTAL counts both lines.
    let mut ev = honest_gate_evidence();
    ev.checker_output = "CONST 74 theorem\nCONST 74 theorem\nTOTAL 2\n".to_string();
    let verdict = mizan_atlas_tools::atlas_gate::evaluate_gate(&ev);
    assert!(!verdict.accepted);
    assert_eq!(
        verdict.reasons,
        vec![
            "checker_total_mismatch:2!=1".to_string(),
            "duplicate_const:t".to_string()
        ]
    );
}

#[test]
fn obl2r_graph_py_round_half_even_tie_in_signal() {
    // atlas_graph py_round: per_1000_lines for count 1 over 1024
    // lean lines is 0.9765625, a half-even tie at 6 digits with
    // even floor, so it rounds down to 0.976562, never up.
    let root = temp_root("graph-py-round-tie");
    let mut text = String::from("theorem t : True := by sorry\n");
    for _ in 0..1023 {
        text.push_str("-- filler\n");
    }
    write(&root, "lean/a.lean", &text);
    let data = mizan_atlas_tools::atlas_graph::build(&root, None, None).unwrap();
    let signal = data
        .get("security_audit")
        .and_then(|a| a.get("signals"))
        .and_then(|s| s.get("lean_sorry_admit"))
        .unwrap();
    assert_eq!(signal.get("count"), Some(&Value::Int(1)), "{signal:?}");
    assert_eq!(
        signal.get("denominator_lines"),
        Some(&Value::Int(1024)),
        "{signal:?}"
    );
    assert_eq!(
        signal.get("per_1000_lines"),
        Some(&Value::Float(0.976562)),
        "{signal:?}"
    );
}

#[test]
fn obl2r_impact_index_duplicate_node_id_refused() {
    // impact_index refuses duplicate node ids instead of guessing.
    let data = pj(r#"{"nodes":[
             {"id":"a","kind":"fn","name":"alpha","path":"src/a.rs"},
             {"id":"a","kind":"fn","name":"again","path":"src/b.rs"}],
            "edges":[]}"#);
    let err = mizan_atlas_tools::atlas_impact::impact_index(&data, None)
        .err()
        .expect("duplicate node id must refuse");
    assert!(err.contains("duplicate node id"), "{err}");
}

#[test]
fn obl2r_impact_exact_first_suffix_match() {
    // impact_with_index exact-match index: query dir/file.rs
    // exact-matches src/dir/file.rs only; the substring fallback
    // would also match xdir/file.rs, so exactness is observable.
    let data = pj(r#"{"nodes":[
             {"id":"a","kind":"file","name":"file.rs","path":"src/dir/file.rs"},
             {"id":"b","kind":"file","name":"file.rs","path":"xdir/file.rs"}],
            "edges":[]}"#);
    let index = mizan_atlas_tools::atlas_impact::impact_index(&data, None).unwrap();
    let rows =
        mizan_atlas_tools::atlas_impact::impact_with_index(&index, "dir/file.rs", 0).unwrap();
    let ids: Vec<&str> = rows
        .as_list()
        .unwrap()
        .iter()
        .filter_map(|r| r.get("id").and_then(Value::as_str))
        .collect();
    assert_eq!(ids, vec!["a"]);
}

#[test]
fn obl2r_items_lean_abbrev_extracted() {
    // items_match extracts Lean abbrev declarations as items.
    assert_eq!(
        atlas_items_segment::items_match("lean", "abbrev MyNat := Nat"),
        vec![("abbrev".to_string(), "MyNat".to_string())]
    );
}

#[test]
fn obl2r_items_rust_union_extracted() {
    // items_match extracts Rust union declarations as items.
    assert_eq!(
        atlas_items_segment::items_match("rust", "pub union Bits { a: u32, b: f32 }"),
        vec![("union".to_string(), "Bits".to_string())]
    );
}

#[test]
fn obl2r_modes_systematic_patterns_share_boundary() {
    // systematic_patterns: a pattern exactly at min_share (2 of 4
    // files, share 0.5) and exactly at min_count is included.
    let data = pj(r#"{"nodes":[
             {"kind":"file","lang":"rust","crate":"c","degree_by_dimension":{"D1_structure":5}},
             {"kind":"file","lang":"rust","crate":"c","degree_by_dimension":{"D1_structure":5}},
             {"kind":"file","lang":"rust","crate":"c"},
             {"kind":"file","lang":"rust","crate":"c"}]}"#);
    let patterns = mizan_atlas_tools::atlas_modes::systematic_patterns(
        &data,
        &Value::Int(2),
        &Value::Float(0.5),
    )
    .unwrap();
    let rows = patterns.as_list().unwrap();
    assert_eq!(rows.len(), 1, "{patterns:?}");
    assert_eq!(rows[0].get("files"), Some(&Value::Int(2)));
    assert_eq!(rows[0].get("crate_files"), Some(&Value::Int(4)));
    assert_eq!(rows[0].get("share"), Some(&Value::Float(0.5)));
    assert_eq!(
        rows[0].get("dominant_dimension").and_then(Value::as_str),
        Some("D1_structure")
    );
}

#[test]
fn obl2r_modes_bray_curtis_zero_vectors() {
    // bray_curtis_similarity of two zero vectors is 1.0 (identical),
    // disjoint nonzero vectors are 0.0.
    use mizan_atlas_tools::atlas_modes::bray_curtis_similarity;
    let zero = vec![Value::Int(0), Value::Int(0)];
    assert_eq!(bray_curtis_similarity(&zero, &zero).unwrap(), 1.0);
    let a = vec![Value::Int(3), Value::Int(0)];
    let b = vec![Value::Int(0), Value::Int(4)];
    assert_eq!(bray_curtis_similarity(&a, &b).unwrap(), 0.0);
    assert_eq!(bray_curtis_similarity(&a, &a).unwrap(), 1.0);
}

#[test]
fn obl2r_premise_tested_without_test_link_is_error() {
    // check_registry_summary / status_rules: a tested leaf needs
    // code AND test links; code alone (here an empty code list,
    // itself one error) plus the missing test link is 2 errors.
    let root = temp_root("premise-tested-no-test");
    let data = pj(r#"{"schema_version":1,"leaves":[
             {"id":"L1","statement":"a claim","status":"tested","code":[]}]}"#);
    let summary = mizan_atlas_tools::atlas_premise::check_registry_summary(&data, &root);
    assert_eq!(summary.get("premise_ok"), Some(&Value::Bool(false)));
    assert_eq!(
        summary.get("premise_errors"),
        Some(&Value::Int(2)),
        "{summary:?}"
    );
}

#[test]
fn obl2r_premise_empirical_with_theorem_link_is_error() {
    // check_registry_summary / status_rules: an empirical leaf
    // forbids a theorem link; with note + test link present the
    // forbidden theorem (empty list, itself one error) makes the
    // leaf erroneous where a theorem-tolerant rule would not.
    let root = temp_root("premise-empirical-theorem");
    let data = pj(r#"{"schema_version":1,"leaves":[
             {"id":"L1","statement":"a claim","status":"empirical",
              "note":"measured, not proven","test":"x","theorem":[]}]}"#);
    let summary = mizan_atlas_tools::atlas_premise::check_registry_summary(&data, &root);
    assert_eq!(summary.get("premise_ok"), Some(&Value::Bool(false)));
    assert_eq!(
        summary.get("premise_errors"),
        Some(&Value::Int(3)),
        "{summary:?}"
    );
}

#[test]
fn obl2r_repair_derive_saturation_penalty() {
    // derive: a fully saturated domain (points cover every value)
    // carries the 0.25 saturation penalty: kill 20/20, coverage
    // and domain factor 1, no proof, trust is exactly 37.5.
    use mizan_atlas_tools::atlas_repair::{derive, Evidence};
    let ev = Evidence {
        segment_id: "seg-001".into(),
        code_fingerprint: "a".repeat(64),
        domain_width: 1024,
        points: (0..1024).collect(),
        mutation_killed: 20,
        mutation_total: 20,
        mutation_equivalent_excluded: 0,
        grade: "unchecked".into(),
        decisive_theorem: false,
        theorem_name: String::new(),
        theorem_hash: String::new(),
        labels: vec!["unchecked".into()],
    };
    let cal = derive(&ev);
    assert_eq!(cal.saturation, 1.0);
    assert_eq!(cal.trust, 37.5, "{cal:?}");
    let bad = pj(r#"{"segment_id":"seg-001","mutation_killed":21,"mutation_total":20}"#);
    let errs = mizan_atlas_tools::atlas_repair::parse_evidence(&bad)
        .expect_err("killed > total evidence must refuse");
    assert!(
        errs.iter()
            .any(|e| e.contains("mutation_killed exceeds mutation_total")),
        "{errs:?}"
    );
}

#[test]
fn obl2r_repair_reserved_id_case_insensitive() {
    // valid_segment_id rejects reserved ids in any case.
    use mizan_atlas_tools::atlas_repair::valid_segment_id;
    assert!(!valid_segment_id("PASS"));
    assert!(!valid_segment_id("Trust"));
    assert!(!valid_segment_id("pass"));
    assert!(valid_segment_id("seg-001"));
}

#[test]
fn obl2r_atlas_toml_negative_infinity() {
    // atlas_toml parse: -inf is negative infinity, +inf positive.
    use mizan_atlas_tools::toml::TomlValue;
    let doc = mizan_atlas_tools::atlas_toml::parse("neg = -inf\npos = inf\n").unwrap();
    let get = |k: &str| doc.iter().find(|(n, _)| n == k).map(|(_, v)| v);
    assert!(
        matches!(get("neg"), Some(TomlValue::Float(f)) if *f == f64::NEG_INFINITY),
        "{doc:?}"
    );
    assert!(
        matches!(get("pos"), Some(TomlValue::Float(f)) if *f == f64::INFINITY),
        "{doc:?}"
    );
}

#[test]
fn obl2r_write_py_repr_duplicate_key_last_wins() {
    // py_repr / dedup_obj: duplicate object keys keep the last
    // value at the first position.
    let v = Value::Obj(vec![
        ("a".to_string(), Value::Int(1)),
        ("b".to_string(), Value::Int(2)),
        ("a".to_string(), Value::Int(3)),
    ]);
    assert_eq!(
        mizan_atlas_tools::atlas_write::py_repr(&v),
        "{'a': 3, 'b': 2}"
    );
}

#[test]
fn obl2r_write_svg_single_quote_escaped() {
    // svg html_escape emits &#x27; (with semicolon) for a single
    // quote in the node path title.
    let data = pj(
        r#"{"nodes":[{"id":"file:0000000000000001","kind":"file","name":"a.rs",
           "path":"src/a'b.rs","lang":"rust","lines":10,"degree":1,"crate_index":0,
           "xy":[1.0,2.0],"features":{"size_log_lines":1.0,"layer":0,
           "impact_degree":1,"risk_proxy":0.5}}],"edges":[]}"#,
    );
    let view = mizan_atlas_tools::atlas_write::svg(&data, "2d").unwrap();
    assert!(view.contains("a&#x27;b.rs"), "{view}");
    assert!(!view.contains("a'b.rs"), "{view}");
}

fn remote_manifest2(complete_tree: bool, head_rechecked: bool, files_json: &str) -> String {
    format!(
        r#"{{"schema":"mizan-atlas-remote-manifest/v1","source":"github-connector-tree-read","owner":"o","repo":"r","branch":"main","commit_sha":"{}","read_at":"2026-12-20T22:00:00+00:00","readback":{{"complete_tree":{complete_tree},"head_rechecked":{head_rechecked},"method":"test"}},"files":{files_json}}}"#,
        "a".repeat(40)
    )
}

#[test]
fn obl2r_remote_diff_empty_file_bytes_zero_accepted() {
    // atlas_remote_diff validate_remote_manifest: a manifest entry
    // for an empty file (bytes=0) is valid evidence and matches.
    use mizan_atlas_tools::hash::{git_blob_sha, sha256_hex};
    let base = temp_root("remote-empty-file");
    let root = base.join("root");
    write(&root, "EMPTY.md", "");
    let manifest = base.join("remote.json");
    std::fs::write(
        &manifest,
        remote_manifest2(
            true,
            true,
            &format!(
                r#"{{"EMPTY.md":{{"git_blob_sha":"{}","sha256":"{}","bytes":0}}}}"#,
                git_blob_sha(b""),
                sha256_hex(b"")
            ),
        ),
    )
    .unwrap();
    let o = run_bin(
        env!("CARGO_BIN_EXE_atlas_remote_diff"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-impact",
            "--remote-manifest",
            manifest.to_str().unwrap(),
        ],
    );
    assert_eq!(o.status.code(), Some(0), "{} / {}", stdout(&o), stderr(&o));
    let report = parse(&stdout(&o)).unwrap_or(Value::Null);
    assert_eq!(
        report.get("matches_remote"),
        Some(&Value::Bool(true)),
        "{report:?}"
    );
    assert_eq!(
        report.get("claim_level").and_then(Value::as_str),
        Some("remote-readback"),
        "{report:?}"
    );
}

#[test]
fn obl2r_remote_diff_head_not_rechecked_downgrades() {
    // atlas_remote_diff: readback without head re-check downgrades
    // the claim level with exactly that one evidence reason.
    use mizan_atlas_tools::hash::{git_blob_sha, sha256_hex};
    let (base, root) = remote_fixture2("remote-head-not-rechecked");
    let manifest = base.join("remote.json");
    std::fs::write(
        &manifest,
        remote_manifest2(
            true,
            false,
            &format!(
                r#"{{"README.md":{{"git_blob_sha":"{}","sha256":"{}","bytes":5}}}}"#,
                git_blob_sha(b"same\n"),
                sha256_hex(b"same\n")
            ),
        ),
    )
    .unwrap();
    let o = run_bin(
        env!("CARGO_BIN_EXE_atlas_remote_diff"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-impact",
            "--remote-manifest",
            manifest.to_str().unwrap(),
        ],
    );
    let report = parse(&stdout(&o)).unwrap_or(Value::Null);
    assert_eq!(
        report.get("claim_level").and_then(Value::as_str),
        Some("unverified-remote-manifest"),
        "{report:?}"
    );
    let reasons = report
        .get("evidence_reasons")
        .and_then(Value::as_list)
        .unwrap();
    assert_eq!(reasons.len(), 1, "{report:?}");
    assert_eq!(
        reasons[0].as_str(),
        Some("branch head was not re-checked after traversal")
    );
}

#[test]
fn obl2r_code_atlas_search_covers_lean_files() {
    // code_atlas fast_search searches Lean files too, not only Rust.
    let root = code_atlas_fixture2("code-atlas-search-lean");
    write(
        &root,
        "lean/theory.lean",
        "theorem lean_only_token_xyz : True := trivial\n",
    );
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--search",
            "lean_only_token_xyz",
        ],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(stdout(&o).contains("lean/theory.lean:1"), "{}", stdout(&o));
}

#[test]
fn obl2r_code_atlas_impact_rows_not_truncated_to_one() {
    // code_atlas --impact prints up to 100 rows: every impact node
    // of this small fixture appears as a row, more than one.
    let root = code_atlas_fixture2("code-atlas-impact-rows");
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-cache",
            "--impact",
            "score_answer",
        ],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    let report = parse(&stdout(&o)).unwrap_or(Value::Null);
    let rows = report.get("rows").and_then(Value::as_list).unwrap();
    assert!(rows.len() >= 2, "{report:?}");
    assert_eq!(
        report.get("impact_nodes"),
        Some(&Value::Int(rows.len() as i64)),
        "{report:?}"
    );
}

#[test]
fn obl2r_gen_code_map_module_lines_stdout() {
    // gen_code_map main: stdout module_lines is the module total
    // (demo 1 + util 2 = 3) for the fixture workspace.
    let root = gen_fixture2("gen-module-lines-stdout");
    let o = gen_code_map_run(&root);
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(stdout(&o).contains("module_lines=3"), "{}", stdout(&o));
    assert!(stdout(&o).contains("crates=2"), "{}", stdout(&o));
}

#[test]
fn obl2r_gen_code_map_depgraph_rankdir_bt() {
    // gen_code_map main: depgraph.dot rank direction is BT.
    let root = gen_fixture2("gen-rankdir");
    let o = gen_code_map_run(&root);
    assert!(o.status.success(), "{}", stderr(&o));
    let dot = std::fs::read_to_string(root.join("docs/depgraph.dot")).unwrap();
    assert!(dot.contains("rankdir=BT;"), "{dot}");
    assert!(!dot.contains("rankdir=LR"), "{dot}");
}

#[test]
fn obl2r_globmatch_class_range_upper_inclusive() {
    // fnmatch character class range includes its upper bound.
    use mizan_atlas_tools::globmatch::fnmatch;
    assert!(fnmatch("a", "[a-c]"));
    assert!(fnmatch("c", "[a-c]"));
    assert!(!fnmatch("d", "[a-c]"));
}

#[test]
fn obl2r_globmatch_glob_does_not_descend_symlink() {
    // glob_files ** does not descend into symlinked directories.
    let root = temp_root("glob-symlink");
    write(&root, "real/secret.rs", "x");
    write(&root, "top.rs", "x");
    #[cfg(unix)]
    std::os::unix::fs::symlink(root.join("real"), root.join("link")).unwrap();
    let found = mizan_atlas_tools::globmatch::glob_files(&root, &["**/*.rs".to_string()]);
    assert!(found.contains_key("real/secret.rs"), "{found:?}");
    assert!(found.contains_key("top.rs"), "{found:?}");
    assert!(!found.contains_key("link/secret.rs"), "{found:?}");
}

#[test]
fn obl2r_json_surrogate_pair_decodes() {
    // json parse decodes a surrogate-pair escape to its code point.
    let v = pj(r#""\ud83d\ude00""#);
    assert_eq!(v, Value::Str("\u{1f600}".to_string()));
    let v = pj(r#""\ud800\udc00""#);
    assert_eq!(v, Value::Str("\u{10000}".to_string()));
}

#[test]
fn obl2r_json_truthy_negative_float() {
    // Value::truthy: a negative float is truthy, 0.0 is not.
    assert!(Value::Float(-1.5).truthy());
    assert!(!Value::Float(0.0).truthy());
    assert!(Value::Float(0.5).truthy());
    assert_eq!(Value::Str("x".into()).as_str(), Some("x"));
    assert_eq!(Value::Int(1).as_str(), None);
    assert_eq!(
        Value::List(vec![Value::Int(1)]).as_list().map(|l| l.len()),
        Some(1)
    );
    assert_eq!(
        Value::Obj(vec![("a".to_string(), Value::Int(1))])
            .as_obj()
            .map(|o| o.len()),
        Some(1)
    );
}

#[test]
fn obl2r_py_isoformat_leap_century() {
    // isoformat_valid accepts 2000-02-29 (400-year leap day) and
    // rejects 1900-02-29 (century non-leap).
    use mizan_atlas_tools::py::isoformat_valid;
    assert!(isoformat_valid("2000-02-29"));
    assert!(!isoformat_valid("1900-02-29"));
    assert!(isoformat_valid("2024-02-29"));
    assert!(!isoformat_valid("2023-02-29"));
}

#[test]
fn obl2r_py_splitlines_nel() {
    // splitlines splits on U+0085 NEL as Python does.
    use mizan_atlas_tools::py::splitlines;
    assert_eq!(
        splitlines("a\u{85}b"),
        vec!["a".to_string(), "b".to_string()]
    );
    assert_eq!(
        splitlines("a\nb\u{2028}c"),
        vec!["a".to_string(), "b".to_string(), "c".to_string()]
    );
    assert_eq!(mizan_atlas_tools::py::lower("AbC"), "abc");
    assert!(mizan_atlas_tools::py::abspath(Path::new("relative/x")).is_absolute());
}

#[test]
fn obl2r_toml_hex_integer_literal() {
    // toml parse: 0xff is hexadecimal 255, not decimal.
    use mizan_atlas_tools::toml::{parse as toml_parse, TomlValue};
    let doc = toml_parse("hex = 0xff\ndec = 255\n").unwrap();
    let get = |k: &str| doc.iter().find(|(n, _)| n == k).map(|(_, v)| v);
    assert!(matches!(get("hex"), Some(TomlValue::Int(255))), "{doc:?}");
    assert!(matches!(get("dec"), Some(TomlValue::Int(255))), "{doc:?}");
}

#[test]
fn obl2r_toml_basic_string_tab_escape() {
    // toml parse: the \t escape in a basic string is a tab.
    use mizan_atlas_tools::toml::{parse as toml_parse, TomlValue};
    let doc = toml_parse("a = \"x\\ty\"\n").unwrap();
    let get = |k: &str| doc.iter().find(|(n, _)| n == k).map(|(_, v)| v);
    assert!(
        matches!(get("a"), Some(TomlValue::Str(s)) if s == "x\ty"),
        "{doc:?}"
    );
}

#[test]
fn obl2r_cli_patterns_prints_systematic_patterns() {
    // code_atlas --patterns prints the systematic-patterns JSON.
    let root = code_atlas_fixture2("cli-patterns");
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &["--root", root.to_str().unwrap(), "--no-cache", "--patterns"],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    let report = parse(&stdout(&o)).unwrap_or(Value::Null);
    assert!(
        report.get("systematic_patterns").is_some(),
        "{}",
        stdout(&o)
    );
    assert!(report.get("deviation").is_some(), "{}", stdout(&o));
}

#[test]
fn obl2r_cli_suggestions_prints_suggestions() {
    // code_atlas --suggestions prints the guarded suggestions JSON.
    let root = code_atlas_fixture2("cli-suggestions");
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-cache",
            "--suggestions",
        ],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    let report = parse(&stdout(&o)).unwrap_or(Value::Null);
    assert!(
        report.get("suggestions_unproven").is_some(),
        "{}",
        stdout(&o)
    );
    assert!(
        report
            .get("warning")
            .and_then(Value::as_str)
            .is_some_and(|w| w.contains("unproven suggestions")),
        "{}",
        stdout(&o)
    );
}

#[test]
fn obl2r_repair_test_killed_exceeds_total_refused() {
    // verify_segment refuses mutation_killed > mutation_total
    // evidence even when claimed trust/tier match the capped
    // re-derivation.
    let mut rec = repair_record2();
    if let Value::Obj(pairs) = &mut rec {
        for (k, v) in pairs.iter_mut() {
            if k == "mutation_killed" {
                *v = Value::Int(21);
            }
        }
    }
    let (pass, reasons, _) = mizan_atlas_tools::atlas_repair::verify_segment(&rec, None);
    assert!(!pass, "killed > total must refuse");
    assert!(
        reasons
            .iter()
            .any(|r| r.contains("mutation_killed exceeds mutation_total")),
        "{reasons:?}"
    );
}

#[test]
fn obl2r_repair_test_same_fingerprint_two_segments_refused() {
    // verify_registry refuses the same code fingerprint claimed by
    // two segments, even with distinct semantic identities.
    let rec = repair_record2();
    let mut rec2 = rec.clone();
    if let Value::Obj(pairs) = &mut rec2 {
        for (k, v) in pairs.iter_mut() {
            if k == "segment_id" {
                *v = Value::Str("seg-002".to_string());
            }
            if k == "theorem_name" {
                *v = Value::Str("Mizan.Seg002.decisive".to_string());
            }
        }
    }
    assert!(
        mizan_atlas_tools::atlas_repair::verify_registry(std::slice::from_ref(&rec2)).is_empty(),
        "second record alone must verify"
    );
    let errors = mizan_atlas_tools::atlas_repair::verify_registry(&[rec, rec2]);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("code fingerprint already claimed"),
        "{errors:?}"
    );
}

#[test]
fn obl2r_remote_test_one_defect_never_claims_readback() {
    // compare_manifests claim: a manifest with exactly one
    // evidence defect (incomplete tree attestation) still claims
    // only unverified-remote-manifest, never remote-readback.
    use mizan_atlas_tools::hash::{git_blob_sha, sha256_hex};
    let (base, root) = remote_fixture2("remote-one-defect");
    let manifest = base.join("remote.json");
    std::fs::write(
        &manifest,
        remote_manifest2(
            false,
            true,
            &format!(
                r#"{{"README.md":{{"git_blob_sha":"{}","sha256":"{}","bytes":5}}}}"#,
                git_blob_sha(b"same\n"),
                sha256_hex(b"same\n")
            ),
        ),
    )
    .unwrap();
    let o = run_bin(
        env!("CARGO_BIN_EXE_atlas_remote_diff"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-impact",
            "--remote-manifest",
            manifest.to_str().unwrap(),
        ],
    );
    let report = parse(&stdout(&o)).unwrap_or(Value::Null);
    assert_eq!(
        report.get("claim_level").and_then(Value::as_str),
        Some("unverified-remote-manifest"),
        "{report:?}"
    );
    let reasons = report
        .get("evidence_reasons")
        .and_then(Value::as_list)
        .unwrap();
    assert_eq!(reasons.len(), 1, "{report:?}");
}

// ---- rung10 expansion (denominator lock v2, obligations lock v3,
// 2026-12-28): segments 24-33 added to the self-binding
// denominator; obligations below are registered in
// crates/mizan-gates-a/atlas-obligations.json (obl-24..obl-33).
// Fixture sources are assembled so this file stays clean under
// the general gate scan of its own crate.

fn obl10_honest_src() -> String {
    format!(
        "#[{}]\nfn honest() {{\n    assert_eq!(1 + 1, 2);\n}}\n",
        "test"
    )
}
fn obl10_empty_src() -> String {
    format!("#[{}]\nfn empty() {{}}\n", "test")
}
fn obl10_general_bin() -> &'static str {
    env!("CARGO_BIN_EXE_atlas_general_gate")
}

// ---- 24 src_atlas_general_gate ----

#[test]
fn obl10_general_scan_empty_and_print_kinds() {
    use mizan_atlas_tools::atlas_general_gate::{scan_source, FindingKind, GateConfig};
    let cfg = GateConfig::default();
    let empty = scan_source("a.rs", &obl10_empty_src(), &cfg);
    assert_eq!(empty.len(), 1, "{empty:?}");
    assert_eq!(empty[0].kind, FindingKind::EmptyTest);
    assert_eq!(empty[0].kind.as_str(), "empty-test");
    let print_src = format!("#[{}]\nfn p() {{ println!(\"hi\"); }}\n", "test");
    let print = scan_source("a.rs", &print_src, &cfg);
    assert_eq!(print.len(), 1, "{print:?}");
    assert_eq!(print[0].kind.as_str(), "print-only-test");
    assert!(scan_source("a.rs", &obl10_honest_src(), &cfg).is_empty());
}

#[test]
fn obl10_general_scan_ignore_reason_gate() {
    use mizan_atlas_tools::atlas_general_gate::{scan_source, GateConfig};
    let cfg = GateConfig::default();
    let bare = format!(
        "#[{}]\n#[{}]\nfn t() {{ assert!(true); }}\n",
        "test",
        concat!("ig", "nore")
    );
    let got = scan_source("a.rs", &bare, &cfg);
    assert_eq!(got.len(), 1, "{got:?}");
    assert_eq!(got[0].kind.as_str(), "ignore-without-reason");
    let trivial = format!(
        "#[{}]\n#[{} = \"todo\"]\nfn t() {{ assert!(true); }}\n",
        "test",
        concat!("ig", "nore")
    );
    assert_eq!(scan_source("a.rs", &trivial, &cfg).len(), 1);
    let reasoned = format!(
        "#[{}]\n#[{} = \"needs network sandbox, ticket 42\"]\nfn t() {{ assert!(true); }}\n",
        "test",
        concat!("ig", "nore")
    );
    assert!(scan_source("a.rs", &reasoned, &cfg).is_empty());
}

#[test]
fn obl10_general_count_tests_languages() {
    use mizan_atlas_tools::atlas_general_gate::count_tests_in_source;
    let rust = format!("{}\n{}", obl10_honest_src(), obl10_empty_src());
    assert_eq!(count_tests_in_source("a.rs", &rust), 2);
    assert_eq!(
        count_tests_in_source("a.py", "def test_a():\n    assert True\ndef test_b():\n    assert True\ndef helper():\n    pass\n"),
        2
    );
    assert_eq!(
        count_tests_in_source(
            "a.js",
            "it('a', () => { expect(1).toBe(1); });\ntest('b', () => { expect(2).toBe(2); });\n"
        ),
        2
    );
    assert_eq!(
        count_tests_in_source(
            "a.go",
            "package p\nfunc TestA(t *testing.T) {}\nfunc TestMain(m *testing.M) {}\nfunc Testx(t *testing.T) {}\n"
        ),
        1
    );
}

#[test]
fn obl10_general_config_validate_and_fingerprint() {
    use mizan_atlas_tools::atlas_general_gate::GateConfig;
    let cfg = GateConfig::default();
    assert!(cfg.validate().is_empty(), "{:?}", cfg.validate());
    let mut custom = GateConfig::default();
    custom.extensions = ["RS".to_string(), ".py".to_string()].into_iter().collect();
    let normalized: Vec<String> = custom.normalized_extensions().into_iter().collect();
    assert_eq!(normalized, vec!["py".to_string(), "rs".to_string()]);
    let fp = cfg.fingerprint();
    assert_eq!(fp.len(), 64);
    assert_eq!(fp, GateConfig::default().fingerprint());
    let mut other = GateConfig::default();
    other.max_files += 1;
    assert_ne!(fp, other.fingerprint());
    let mut bad = GateConfig::default();
    bad.extensions.clear();
    bad.max_files = 0;
    let errors = bad.validate();
    assert!(
        errors.iter().any(|e| e.contains("extensions is empty")),
        "{errors:?}"
    );
    assert!(
        errors.iter().any(|e| e.contains("max_files is 0")),
        "{errors:?}"
    );
}

#[test]
fn obl10_general_manifest_anchor_and_canonical() {
    use mizan_atlas_tools::atlas_general_gate::{Manifest, ManifestEntry};
    let entry = ManifestEntry {
        id: "a\tb.rs".to_string(),
        sha256: "a".repeat(64),
        size: 3,
    };
    let manifest = Manifest::try_new(vec![entry.clone(), entry.clone()], "fp".to_string()).unwrap();
    assert_eq!(manifest.entries.len(), 1, "exact duplicates collapse");
    assert!(manifest.verify_internal());
    assert_eq!(
        manifest.anchor,
        Manifest::compute_anchor(&manifest.entries, "fp")
    );
    let canonical = manifest.to_canonical_string();
    assert!(canonical.contains("config_fingerprint=fp\n"), "{canonical}");
    assert!(canonical.contains("files=1\n"), "{canonical}");
    assert!(canonical.contains("a\\tb.rs\t3\t"), "{canonical}");
    let conflict = Manifest::try_new(
        vec![
            entry.clone(),
            ManifestEntry {
                size: 4,
                ..entry.clone()
            },
        ],
        "fp".to_string(),
    );
    assert!(
        conflict
            .unwrap_err()
            .contains("conflicting manifest entries"),
        "conflicting duplicate must refuse"
    );
    let mut tampered = manifest.clone();
    tampered.anchor = "b".repeat(64);
    assert!(!tampered.verify_internal());
}

#[test]
fn obl10_general_scan_tree_honest_and_silent() {
    use mizan_atlas_tools::atlas_general_gate::{scan_tree, FindingKind, GateConfig};
    let root = temp_root("obl10-scan-honest");
    write(&root, "lib.rs", &obl10_honest_src());
    let report = scan_tree(&root, &GateConfig::default());
    assert!(report.passed(), "{report:?}");
    assert_eq!(report.tests_seen, 1);
    assert_eq!(report.files_scanned, 1);
    assert_eq!(report.count_kind(FindingKind::EmptyTest), 0);
    assert_eq!(report.manifest.entries.len(), 1);
    let root = temp_root("obl10-scan-silent");
    write(&root, "lib.rs", &obl10_empty_src());
    let report = scan_tree(&root, &GateConfig::default());
    assert!(!report.passed());
    assert_eq!(report.findings.len(), 1);
    assert_eq!(report.count_kind(FindingKind::EmptyTest), 1);
}

#[test]
fn obl10_general_verify_tree_drift() {
    use mizan_atlas_tools::atlas_general_gate::{scan_tree, verify_tree, GateConfig};
    let root = temp_root("obl10-verify");
    write(&root, "lib.rs", &obl10_honest_src());
    let cfg = GateConfig::default();
    let manifest = scan_tree(&root, &cfg).manifest;
    let ok = verify_tree(&root, &cfg, &manifest, Some(&manifest.anchor));
    assert!(ok.passed(), "{ok:?}");
    assert!(ok.anchor_matches);
    assert_eq!(ok.external_anchor_matches, Some(true));
    write(
        &root,
        "lib.rs",
        &format!("{}// changed\n", obl10_honest_src()),
    );
    let drift = verify_tree(&root, &cfg, &manifest, Some("0".repeat(64).as_str()));
    assert!(!drift.passed());
    assert_eq!(drift.modified, vec!["lib.rs".to_string()]);
    assert_eq!(drift.external_anchor_matches, Some(false));
}

#[test]
fn obl10_general_scan_rust_source_counts() {
    use mizan_atlas_tools::atlas_general_gate::{scan_rust_source, GateConfig};
    let src = format!(
        "{}\n#[{}]\n#[{} = \"needs gpu runner, ticket 7\"]\nfn skipped() {{ assert!(true); }}\n",
        obl10_honest_src(),
        "test",
        concat!("ig", "nore")
    );
    let scan = scan_rust_source("lib.rs", &src, &GateConfig::default());
    assert_eq!(scan.tests_seen, 1, "{scan:?}");
    assert_eq!(scan.ignored_with_reason, 1);
    assert!(scan.findings.is_empty(), "{:?}", scan.findings);
    assert!(scan.test_fn_names.iter().any(|n| n == "honest"));
    assert!(scan.test_fn_names.iter().any(|n| n == "skipped"));
}

// ---- 25 src_bin_atlas_general_gate ----

#[test]
fn obl10_general_bin_help_and_bad_arg() {
    let help = run_bin(obl10_general_bin(), &["--help"]);
    assert_eq!(help.status.code(), Some(0), "{}", stderr(&help));
    assert!(
        stdout(&help).contains("usage: atlas_general_gate"),
        "{}",
        stdout(&help)
    );
    assert!(stdout(&help).contains("--macro-pin"), "{}", stdout(&help));
    let bad = run_bin(obl10_general_bin(), &["--no-such-flag"]);
    assert_eq!(bad.status.code(), Some(2));
    assert!(stderr(&bad).contains("error:"), "{}", stderr(&bad));
}

#[test]
fn obl10_general_bin_honest_tree_counts() {
    let root = temp_root("obl10-bin-honest");
    write(&root, "lib.rs", &obl10_honest_src());
    let o = run_bin(obl10_general_bin(), &["--root", root.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{} / {}", stdout(&o), stderr(&o));
    let s = stdout(&o);
    assert!(s.contains("pattern_version=21\n"), "{s}");
    assert!(s.contains("tests_seen=1\n"), "{s}");
    assert!(s.contains("findings=0\n"), "{s}");
    assert!(s.contains("scan_structural_passed=true\n"), "{s}");
    assert!(s.contains("quality_passed=false\n"), "{s}");
    assert!(s.contains("passed=false\n"), "{s}");
}

#[test]
fn obl10_general_bin_silent_tree_fails_named() {
    let root = temp_root("obl10-bin-silent");
    write(&root, "lib.rs", &obl10_empty_src());
    let o = run_bin(obl10_general_bin(), &["--root", root.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let s = stdout(&o);
    assert!(s.contains("passed=false\n"), "{s}");
    assert!(s.contains("findings.empty-test=1\n"), "{s}");
    assert!(s.contains("kind=empty-test"), "{s}");
}

#[test]
fn obl10_general_bin_missing_root_usage() {
    let root = temp_root("obl10-bin-missing");
    let missing = root.join("no-such-dir");
    let o = run_bin(obl10_general_bin(), &["--root", missing.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(2));
    assert!(stderr(&o).contains("does not exist"), "{}", stderr(&o));
    assert!(
        stderr(&o).contains("usage: atlas_general_gate"),
        "{}",
        stderr(&o)
    );
}

// ---- 26 tests_atlas_behavioral_binding ----

#[test]
fn obl10_behavioral_hash_known_answers() {
    use mizan_atlas_tools::hash::{git_blob_sha, sha1_hex, sha256_hex};
    assert_eq!(
        sha256_hex(b"atlas"),
        "7c82602500857aa6ed0cf38c4c3e4ec645bdcaa82c00b9155eb08be100c778a9"
    );
    assert_eq!(
        sha1_hex(b"atlas"),
        "ece8f46bf734ca267a2b6e0f7c3b471a5c964428"
    );
    assert_eq!(
        git_blob_sha(b"atlas"),
        "98c8f47051d4be25ec4b7c2d99d6befa25cf05f0"
    );
}

#[test]
fn obl10_behavioral_globmatch_classes() {
    use mizan_atlas_tools::globmatch::fnmatch;
    assert!(fnmatch("src/lib.rs", "src/*.rs"));
    assert!(fnmatch("a/b/c", "a/*"));
    assert!(fnmatch("abc", "a?c"));
    assert!(!fnmatch("ac", "a?c"));
    assert!(fnmatch("b", "[a-c]"));
    assert!(!fnmatch("d", "[a-c]"));
    assert!(fnmatch("d", "[!a-c]"));
    assert!(!fnmatch("b", "[!a-c]"));
}

#[test]
fn obl10_behavioral_json_canonical() {
    use mizan_atlas_tools::json::{dumps, DumpsOpts, Value};
    let v = pj(r#"{"b":1,"a":[true,null,"x\ny"]}"#);
    let opts = DumpsOpts {
        indent: None,
        sort_keys: true,
        ensure_ascii: true,
    };
    assert_eq!(dumps(&v, &opts), r#"{"a": [true, null, "x\ny"], "b": 1}"#);
    assert_eq!(pj("-42"), Value::Int(-42));
    assert_eq!(pj(r#""é""#), Value::Str("é".to_string()));
    let ascii = dumps(&Value::Str("é".to_string()), &opts);
    assert_eq!(ascii, r#""\u00e9""#);
}

#[test]
fn obl10_behavioral_py_helpers() {
    use mizan_atlas_tools::py::{lower, repr_str, splitlines};
    assert_eq!(lower("AbC XYz"), "abc xyz");
    assert_eq!(splitlines("a\r\nb\nc"), vec!["a", "b", "c"]);
    assert_eq!(splitlines(""), Vec::<String>::new());
    assert_eq!(repr_str("it's"), "\"it's\"");
    assert_eq!(repr_str("a\nb"), "'a\\nb'");
}

// ---- 27 tests_atlas_general_gate_cli ----

#[test]
fn obl10_cli_zero_test_tree_fails() {
    let root = temp_root("obl10-cli-zero");
    write(&root, "lib.rs", "pub fn f() -> i32 { 1 }\n");
    let o = run_bin(obl10_general_bin(), &["--root", root.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(stdout(&o).contains("tests_seen=0\n"), "{}", stdout(&o));
    assert!(stdout(&o).contains("passed=false\n"), "{}", stdout(&o));
}

#[test]
fn obl10_cli_anchor_case_insensitive() {
    let root = temp_root("obl10-cli-anchor");
    write(&root, "lib.rs", &obl10_honest_src());
    let first = run_bin(obl10_general_bin(), &["--root", root.to_str().unwrap()]);
    let s = stdout(&first);
    let anchor = s
        .lines()
        .find_map(|l| l.strip_prefix("anchor="))
        .expect("anchor line")
        .to_string();
    let upper = anchor.to_uppercase();
    let ok = run_bin(
        obl10_general_bin(),
        &["--root", root.to_str().unwrap(), "--anchor", &upper],
    );
    assert_eq!(ok.status.code(), Some(0), "{}", stdout(&ok));
    assert!(
        stdout(&ok).contains("anchor_match=true\n"),
        "{}",
        stdout(&ok)
    );
    let wrong = "0".repeat(64);
    let bad = run_bin(
        obl10_general_bin(),
        &["--root", root.to_str().unwrap(), "--anchor", &wrong],
    );
    assert_eq!(bad.status.code(), Some(1));
    assert!(
        stdout(&bad).contains("anchor_match=false\n"),
        "{}",
        stdout(&bad)
    );
}

#[test]
fn obl10_cli_fingerprint_mismatch_fails() {
    let root = temp_root("obl10-cli-fingerprint");
    write(&root, "lib.rs", &obl10_honest_src());
    let first = run_bin(obl10_general_bin(), &["--root", root.to_str().unwrap()]);
    let s = stdout(&first);
    let fp = s
        .lines()
        .find_map(|l| l.strip_prefix("config_fingerprint="))
        .expect("fingerprint line")
        .to_string();
    let padded = format!("  {fp}  ");
    let ok = run_bin(
        obl10_general_bin(),
        &["--root", root.to_str().unwrap(), "--fingerprint", &padded],
    );
    assert_eq!(ok.status.code(), Some(0), "{}", stdout(&ok));
    assert!(
        stdout(&ok).contains("fingerprint_match=true\n"),
        "{}",
        stdout(&ok)
    );
    let wrong = "f".repeat(64);
    let bad = run_bin(
        obl10_general_bin(),
        &["--root", root.to_str().unwrap(), "--fingerprint", &wrong],
    );
    assert_eq!(bad.status.code(), Some(1));
    assert!(
        stdout(&bad).contains("fingerprint_match=false\n"),
        "{}",
        stdout(&bad)
    );
}

#[test]
fn obl10_cli_macro_pin_exact_required() {
    let root = temp_root("obl10-cli-macropin");
    write(&root, "lib.rs", &obl10_honest_src());
    let ok = run_bin(obl10_general_bin(), &["--root", root.to_str().unwrap()]);
    assert_eq!(ok.status.code(), Some(0), "{}", stdout(&ok));
    assert!(
        stdout(&ok).contains("macro_pin_match=true\n"),
        "{}",
        stdout(&ok)
    );
    let bad = run_bin(
        obl10_general_bin(),
        &["--root", root.to_str().unwrap(), "--macro-pin", "bogus-id"],
    );
    assert_eq!(bad.status.code(), Some(1), "{}", stdout(&bad));
    assert!(
        stdout(&bad).contains("macro_pin_match=false\n"),
        "{}",
        stdout(&bad)
    );
    assert!(
        stdout(&bad).contains("macro_pin_extra=bogus-id\n"),
        "{}",
        stdout(&bad)
    );
}

// ---- 28 tests_atlas_general_gate_oracle ----

#[test]
fn obl10_oracle_compare_snapshot_multiset() {
    use mizan_atlas_tools::atlas_general_gate::oracle_compare_snapshot;
    let ids = vec!["a".to_string(), "a".to_string(), "b".to_string()];
    let snapshot = vec!["a".to_string(), "c".to_string()];
    let (missing, extra) = oracle_compare_snapshot(&ids, &snapshot);
    assert_eq!(missing, vec!["c".to_string()]);
    assert_eq!(extra, vec!["a".to_string(), "b".to_string()]);
    let (missing, extra) = oracle_compare_snapshot(&ids, &ids);
    assert!(missing.is_empty() && extra.is_empty());
}

#[test]
fn obl10_oracle_snapshot_read_trims_and_hashes() {
    use mizan_atlas_tools::atlas_general_gate::oracle_snapshot_read;
    use mizan_atlas_tools::hash::sha256_hex;
    let root = temp_root("obl10-oracle-snapshot");
    let body = "  lib:demo::a  \n\nlib:demo::b\n";
    write(&root, "snapshot.txt", body);
    let (ids, hash) = oracle_snapshot_read(&root.join("snapshot.txt")).unwrap();
    assert_eq!(
        ids,
        vec!["lib:demo::a".to_string(), "lib:demo::b".to_string()]
    );
    assert_eq!(hash, sha256_hex(body.as_bytes()));
    assert!(oracle_snapshot_read(&root.join("missing.txt")).is_err());
}

#[test]
fn obl10_oracle_scan_source_python_js_go_kinds() {
    use mizan_atlas_tools::atlas_general_gate::{scan_source, GateConfig};
    let cfg = GateConfig::default();
    let py = scan_source(
        "a.py",
        "import pytest\n@pytest.mark.skip\ndef test_x():\n    assert True\n",
        &cfg,
    );
    assert_eq!(py.len(), 1, "{py:?}");
    assert_eq!(py[0].kind.as_str(), "skip-without-reason");
    let js = scan_source("a.js", "test('x', () => {});\n", &cfg);
    assert_eq!(js.len(), 1, "{js:?}");
    assert_eq!(js[0].kind.as_str(), "empty-test");
    let go = scan_source(
        "a.go",
        "package p\nfunc TestX(t *testing.T) { t.Skip() }\n",
        &cfg,
    );
    assert_eq!(go.len(), 1, "{go:?}");
    assert_eq!(go[0].kind.as_str(), "skip-without-reason");
    let honest = scan_source(
        "a.go",
        "package p\nfunc TestX(t *testing.T) { if 1+1 != 2 { t.Fatal() } }\n",
        &cfg,
    );
    assert!(honest.is_empty(), "{honest:?}");
}

#[test]
fn obl10_oracle_count_tests_bom_and_other() {
    use mizan_atlas_tools::atlas_general_gate::count_tests_in_source;
    let bom = format!("\u{feff}{}", obl10_honest_src());
    assert_eq!(count_tests_in_source("a.rs", &bom), 1);
    assert_eq!(
        count_tests_in_source("a.java", "class T { void testX() {} }"),
        0
    );
    let ignored = format!(
        "#[{}]\n#[{} = \"needs gpu runner, ticket 7\"]\nfn t() {{ assert!(true); }}\n",
        "test",
        concat!("ig", "nore")
    );
    assert_eq!(count_tests_in_source("a.rs", &ignored), 0);
}

// ---- 29 tests_atlas_obligations (rung-1 behaviors, new cases) ----

#[test]
fn obl10_obligations_argparse_int() {
    use mizan_atlas_tools::argparse::parse_py_int;
    assert_eq!(parse_py_int("2_500"), Some(2500));
    assert_eq!(parse_py_int("-7"), Some(-7));
    assert_eq!(parse_py_int(" 12 "), Some(12));
    assert_eq!(parse_py_int("1.5"), None);
    assert_eq!(parse_py_int("abc"), None);
}

#[test]
fn obl10_obligations_gate_sorry_atoms() {
    use mizan_atlas_tools::atlas_gate::sorry_atoms;
    let atoms =
        sorry_atoms("theorem t : True := by sorry\n-- admit in comment\ntheorem u := sorryAx\n");
    assert_eq!(atoms, vec!["sorry".to_string(), "sorryAx".to_string()]);
    assert!(sorry_atoms("theorem t : True := trivial\n").is_empty());
}

#[test]
fn obl10_obligations_graph_nid() {
    use mizan_atlas_tools::atlas_graph::nid;
    let id = nid("segment", "atlas").unwrap();
    assert!(id.starts_with("segment:"), "{id}");
    assert_eq!(id.len(), "segment:".len() + 16);
    assert_eq!(id, nid("segment", "atlas").unwrap());
    assert_ne!(id, nid("segment", "mizan").unwrap());
    assert!(nid("", "atlas").is_err());
    assert!(nid("a:b", "atlas").is_err());
}

#[test]
fn obl10_obligations_modes_py_round() {
    use mizan_atlas_tools::atlas_modes::py_round;
    assert_eq!(py_round(2.5, 0), 2.0);
    assert_eq!(py_round(3.5, 0), 4.0);
    assert_eq!(py_round(1.234, 2), 1.23);
    assert_eq!(py_round(f64::INFINITY, 2), f64::INFINITY);
}

#[test]
fn obl10_obligations_repair_valid_segment_id() {
    use mizan_atlas_tools::atlas_repair::valid_segment_id;
    assert!(valid_segment_id("src_atlas-gate2"));
    assert!(!valid_segment_id(""));
    assert!(!valid_segment_id("has space"));
    assert!(!valid_segment_id("a/b"));
}

#[test]
fn obl10_obligations_toml_parse() {
    use mizan_atlas_tools::atlas_toml::parse as toml_parse;
    use mizan_atlas_tools::toml::TomlValue;
    let doc =
        toml_parse("[package]\nname = \"demo\"\nversion = 3\n[dependencies]\nserde = \"1\"\n")
            .unwrap();
    let package = doc
        .iter()
        .find(|(k, _)| k == "package")
        .map(|(_, v)| v)
        .unwrap();
    match package {
        TomlValue::Table(items) => {
            assert!(items
                .iter()
                .any(|(k, v)| k == "name" && matches!(v, TomlValue::Str(x) if x == "demo")));
            assert!(items
                .iter()
                .any(|(k, v)| k == "version" && matches!(v, TomlValue::Int(3))));
        }
        other => panic!("package table expected, got {other:?}"),
    }
    assert!(toml_parse("[package\nname = ").is_err());
}

#[test]
fn obl10_obligations_json_numbers() {
    use mizan_atlas_tools::json::{dumps, parse, DumpsOpts, Value};
    assert_eq!(pj("0"), Value::Int(0));
    assert_eq!(pj("true"), Value::Bool(true));
    assert_eq!(pj("null"), Value::Null);
    match pj("1.5") {
        Value::Float(f) => assert_eq!(f, 1.5),
        other => panic!("float expected, got {other:?}"),
    }
    let opts = DumpsOpts {
        indent: None,
        sort_keys: false,
        ensure_ascii: false,
    };
    assert_eq!(
        dumps(&Value::List(vec![Value::Int(1), Value::Int(2)]), &opts),
        "[1, 2]"
    );
    assert!(parse("{bad json").is_err());
}

#[test]
fn obl10_obligations_hash_glob_surface() {
    use mizan_atlas_tools::globmatch::fnmatch;
    use mizan_atlas_tools::hash::sha256_hex;
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"mizan"),
        "887607b2aecc2c22414e0fc5f333c0a7bf733f14eec7904d278ed63b9b38468c"
    );
    assert!(fnmatch("atlas.rs", "*.rs"));
    assert!(!fnmatch("atlas.py", "*.rs"));
}

// ---- 32 tests_atlas_partition_binding ----

#[test]
fn obl10_partition_hash_length_residues() {
    use mizan_atlas_tools::hash::sha256_hex;
    let cases: [(usize, &str); 4] = [
        (
            55,
            "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
        ),
        (
            56,
            "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
        ),
        (
            64,
            "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
        ),
        (
            65,
            "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0",
        ),
    ];
    for (n, want) in cases {
        assert_eq!(sha256_hex(&vec![b'a'; n]), want, "length {n}");
    }
}

#[test]
fn obl10_partition_glob_exhaustive_small() {
    use mizan_atlas_tools::globmatch::fnmatch;
    let mut names: Vec<String> = vec![String::new()];
    for len in 1..=3usize {
        for mask in 0..(1usize << len) {
            names.push(
                (0..len)
                    .map(|i| if mask & (1 << i) != 0 { 'b' } else { 'a' })
                    .collect(),
            );
        }
    }
    assert_eq!(names.len(), 15);
    assert_eq!(names.iter().filter(|n| fnmatch(n, "a*")).count(), 7);
    assert_eq!(names.iter().filter(|n| fnmatch(n, "?b")).count(), 2);
    assert_eq!(names.iter().filter(|n| fnmatch(n, "[ab][ab]")).count(), 4);
    assert_eq!(names.iter().filter(|n| fnmatch(n, "*")).count(), 15);
}

#[test]
fn obl10_partition_json_depth_and_i64() {
    use mizan_atlas_tools::json::{parse, Value};
    assert_eq!(pj("9223372036854775807"), Value::Int(i64::MAX));
    assert_eq!(pj("-9223372036854775808"), Value::Int(i64::MIN));
    let nested = format!("{}1{}", "[".repeat(50), "]".repeat(50));
    assert!(parse(&nested).is_ok());
    let mut depth = 0usize;
    let mut cur = pj(&nested);
    while let Value::List(items) = cur {
        depth += 1;
        cur = items.into_iter().next().unwrap();
    }
    assert_eq!(depth, 50);
    assert_eq!(cur, Value::Int(1));
}

#[test]
fn obl10_partition_py_float_splitlines() {
    use mizan_atlas_tools::json::{dumps, DumpsOpts, Value};
    use mizan_atlas_tools::py::splitlines;
    let opts = DumpsOpts {
        indent: None,
        sort_keys: false,
        ensure_ascii: false,
    };
    assert_eq!(dumps(&Value::Float(1.5), &opts), "1.5");
    assert_eq!(dumps(&Value::Float(2.0), &opts), "2.0");
    assert_eq!(splitlines("a\u{b}b\u{c}c\u{85}d"), vec!["a", "b", "c", "d"]);
    assert_eq!(splitlines("a\n"), vec!["a"]);
    assert_eq!(splitlines("\n"), vec![""]);
}

// ---- 33 tests_atlas_scoped_binding ----

#[test]
fn obl10_scoped_json_i64_boundary_refusal() {
    use mizan_atlas_tools::json::parse;
    assert!(parse("9223372036854775807").is_ok());
    assert!(parse("9223372036854775808").is_err());
    assert!(parse("-9223372036854775809").is_err());
}

#[test]
fn obl10_scoped_json_depth_cap() {
    use mizan_atlas_tools::json::parse;
    let ok = format!("{}1{}", "[".repeat(100), "]".repeat(100));
    assert!(parse(&ok).is_ok());
    let too_deep = format!("{}1{}", "[".repeat(200), "]".repeat(200));
    assert!(parse(&too_deep).is_err());
}

#[test]
fn obl10_scoped_py_lower_repr_subset() {
    use mizan_atlas_tools::py::{lower, repr_str};
    assert_eq!(lower("ΑΒΓ"), "αβγ");
    assert_eq!(lower("АБВ"), "абв");
    assert_eq!(repr_str("a\tb"), "'a\\tb'");
    assert_eq!(repr_str("say \"hi\""), "'say \"hi\"'");
}

#[test]
fn obl10_scoped_glob_class_negation() {
    use mizan_atlas_tools::globmatch::fnmatch;
    assert!(fnmatch("x", "[!a-c]"));
    assert!(!fnmatch("b", "[!a-c]"));
    assert!(fnmatch("-", "[a-]"));
    assert!(fnmatch("a", "[a-]"));
    assert!(!fnmatch("b", "[a-]"));
    assert!(fnmatch("file1.txt", "file?.txt"));
    assert!(!fnmatch("file12.txt", "file?.txt"));
}

// ---- rung11 floor obligations (260 total / 130 distinct) ----

#[test]
fn obl11_json_obj_s_float_repr_cmp() {
    use mizan_atlas_tools::json::{cmp_str, obj, py_float_repr, s, Value};
    let v = obj(vec![("name", s("atlas")), ("n", Value::Int(3))]);
    assert_eq!(v.get("name").and_then(|x| x.as_str()), Some("atlas"));
    assert_eq!(v.get("n"), Some(&Value::Int(3)));
    assert_eq!(s("x"), Value::Str("x".to_string()));
    assert_eq!(py_float_repr(f64::INFINITY), "inf");
    assert_eq!(py_float_repr(f64::NEG_INFINITY), "-inf");
    assert_eq!(py_float_repr(f64::NAN), "nan");
    assert_eq!(py_float_repr(2.0), "2.0");
    assert_eq!(cmp_str("apple", "banana"), std::cmp::Ordering::Less);
    assert_eq!(cmp_str("same", "same"), std::cmp::Ordering::Equal);
    assert_eq!(cmp_str("zebra", "yak"), std::cmp::Ordering::Greater);
}

#[test]
fn obl11_py_os_error_and_now_stamps() {
    use mizan_atlas_tools::py::{now_isoformat_utc, now_stamp_utc, now_unix, os_error};
    let err = std::io::Error::from_raw_os_error(2);
    assert_eq!(
        os_error(&err, Some("missing.txt")),
        "[Errno 2] No such file or directory: 'missing.txt'"
    );
    assert_eq!(os_error(&err, None), "[Errno 2] No such file or directory");
    let (secs, micros) = now_unix();
    assert!(secs > 1_700_000_000, "now_unix secs {secs}");
    assert!(micros < 1_000_000);
    let iso = now_isoformat_utc();
    assert!(iso.ends_with("+00:00") && iso.contains('T'), "{iso}");
    assert!(iso.len() >= 25, "{iso}");
    let stamp = now_stamp_utc();
    assert!(stamp.ends_with(" UTC") && stamp.len() == 20, "{stamp}");
    assert_eq!(&stamp[..4], &iso[..4]);
}

#[test]
fn obl11_modes_audit_baseline_roundtrip() {
    use mizan_atlas_tools::atlas_modes::{
        audit_baseline_document, audit_mode, baseline_write_payload, load_audit_baseline,
    };
    let root = temp_root("obl11-baseline");
    let hash_a = "a".repeat(64);
    let hash_b = "b".repeat(64);
    let data = pj(&format!(
        "{{\"nodes\":[{{\"kind\":\"file\",\"path\":\"src/a.rs\",\"sha256\":\"{hash_a}\"}},\
          {{\"kind\":\"file\",\"path\":\"src/b.rs\",\"sha256\":\"{hash_b}\"}},\
          {{\"kind\":\"dir\",\"path\":\"src\",\"sha256\":\"{hash_a}\"}}],\
          \"security_audit\":{{\"verdict\":\"clean\"}}}}"
    ));
    let doc = audit_baseline_document(&data).unwrap();
    assert_eq!(doc.get("schema"), Some(&Value::Int(1)));
    let files = doc.get("files").and_then(|f| f.as_obj()).unwrap();
    assert_eq!(files.len(), 2, "dir node must not enter baseline: {doc:?}");
    let path = root.join("baseline.json");
    let (content, line) = baseline_write_payload(&data, &path.to_string_lossy()).unwrap();
    assert!(content.contains("\"schema\": 1"), "{content}");
    assert!(line.contains("\"files\": 2"), "{line}");
    std::fs::write(&path, &content).unwrap();
    let loaded = load_audit_baseline(&path.to_string_lossy()).unwrap();
    assert_eq!(
        loaded,
        vec![
            ("src/a.rs".to_string(), hash_a.clone()),
            ("src/b.rs".to_string(), hash_b.clone())
        ]
    );
    let bad = root.join("bad.json");
    std::fs::write(&bad, "{\"schema\":2,\"files\":{}}").unwrap();
    assert!(load_audit_baseline(&bad.to_string_lossy()).is_err());
    let mode = audit_mode(&data).unwrap();
    assert_eq!(
        mode.get("security_audit")
            .and_then(|a| a.get("verdict"))
            .and_then(|v| v.as_str()),
        Some("clean")
    );
}

#[test]
fn obl11_modes_fuzz_harness_discovery_and_wrappers() {
    use mizan_atlas_tools::atlas_modes::{
        fuzz_harnesses, fuzz_plan_mode, harness_for, suggestions_mode, validate_fuzz_command,
    };
    let nodes = vec![
        pj("{\"kind\":\"file\",\"lang\":\"rust\",\"path\":\"crates/demo/tests/parser_fuzz.rs\",\"crate\":\"demo\"}"),
        pj("{\"kind\":\"file\",\"lang\":\"rust\",\"path\":\"crates/demo/src/parser.rs\",\"crate\":\"demo\"}"),
        pj("{\"kind\":\"file\",\"lang\":\"rust\",\"path\":\"crates/demo/tests/plain.rs\",\"crate\":\"demo\"}"),
    ];
    let harnesses = fuzz_harnesses(&nodes, &Value::Null).unwrap();
    let list = harnesses.as_list().unwrap();
    assert_eq!(list.len(), 1, "only fuzz harness discovered: {harnesses:?}");
    assert_eq!(
        list[0].get("test_target").and_then(|v| v.as_str()),
        Some("parser_fuzz")
    );
    let found = harness_for(
        "crates/demo/src/parser.rs",
        &Value::Str("demo".to_string()),
        &harnesses,
    )
    .unwrap();
    assert_eq!(
        found.get("test_target").and_then(|v| v.as_str()),
        Some("parser_fuzz")
    );
    let none = harness_for(
        "crates/demo/src/unrelated.rs",
        &Value::Str("demo".to_string()),
        &harnesses,
    )
    .unwrap();
    assert_eq!(none, Value::Null);
    let cmd = pj("[\"cargo\",\"test\",\"-p\",\"demo\",\"--test\",\"parser_fuzz\",\"--locked\"]");
    assert_eq!(validate_fuzz_command(&cmd).unwrap(), cmd);
    let evil = pj("[\"cargo\",\"test\",\"-p\",\"demo\",\"--test\",\"parser_fuzz\",\"--release\"]");
    assert!(validate_fuzz_command(&evil).is_err());
    let sugg = suggestions_mode(&pj("{\"suggestions_unproven\":[1]}")).unwrap();
    assert!(
        sugg.get("warning")
            .and_then(|v| v.as_str())
            .map(|w| w.contains("unproven"))
            .unwrap_or(false),
        "{sugg:?}"
    );
    let plan = fuzz_plan_mode(&pj("{\"fuzz_plan\":{\"targets\":[]}}")).unwrap();
    assert!(plan.get("fuzz_plan").is_some(), "{plan:?}");
}

#[test]
fn obl11_repair_ledger_and_registry_segment_credit() {
    use mizan_atlas_tools::atlas_repair::{verify_registry, verify_segment, FreshnessLedger};
    let rec = repair_record2();
    let (pass, reasons, cal) = verify_segment(&rec, None);
    assert!(pass && reasons.is_empty() && cal.is_some(), "{reasons:?}");
    assert!(verify_registry(std::slice::from_ref(&rec)).is_empty());
    let dup = verify_registry(&[rec.clone(), rec.clone()]);
    assert!(dup.iter().any(|e| e.contains("duplicate")), "{dup:?}");
    let mut ledger = FreshnessLedger::new();
    assert!(ledger.is_empty());
    assert_eq!(ledger.len(), 0);
    assert!(ledger.verify_and_record(&rec, None));
    assert_eq!(ledger.len(), 1);
    assert!(!ledger.is_empty());
    let sid = {
        let (ev, _, _) = mizan_atlas_tools::atlas_repair::parse_evidence(&rec).unwrap();
        let cal = mizan_atlas_tools::atlas_repair::derive(&ev);
        mizan_atlas_tools::atlas_repair::semantic_id(&ev, &cal)
    };
    assert!(ledger.is_fresh("seg-001", &sid));
    assert!(!ledger.is_fresh("seg-001", "wrong-semantic-id"));
    assert!(!ledger.is_fresh("seg-999", &sid));
}

#[test]
fn obl11_gate_registry_report_clean_anchored() {
    use mizan_atlas_tools::atlas_gate::{
        make_binding_record, registry_root_hash, verify_registry, RegistryReport, SegmentContent,
    };
    let content = SegmentContent {
        segment_id: "seg-a".to_string(),
        code: b"fn a() {}".to_vec(),
        lean: b"theorem a : True := trivial".to_vec(),
        explanation: b"segment seg-a".to_vec(),
        gate_verdict: "accept".to_string(),
        checker_sha256: "c".repeat(64),
        toolchain: "leanprover/lean4:v4.36.0".to_string(),
    };
    let record = make_binding_record(&content);
    assert_eq!(record.gate_verdict, "accept");
    assert_eq!(record.segment_id, "seg-a");
    let root_hash = registry_root_hash(std::slice::from_ref(&record));
    assert_ne!(
        root_hash,
        mizan_atlas_tools::hash::sha256_hex(b""),
        "root hash must bind the record set, not the empty buffer"
    );
    let anchored = verify_registry(
        std::slice::from_ref(&record),
        std::slice::from_ref(&content),
        &["seg-a".to_string()],
        Some(&root_hash),
    );
    assert!(anchored.is_clean(), "{anchored:?}");
    assert!(anchored.is_anchored_clean(), "{anchored:?}");
    let unanchored = verify_registry(&[record], &[content], &["seg-a".to_string()], None);
    assert!(unanchored.is_clean());
    assert!(!unanchored.is_anchored_clean());
    let dirty = RegistryReport {
        ok_ids: vec![],
        bad: vec![("seg-a".to_string(), "drift".to_string())],
        anchor_present: true,
    };
    assert!(!dirty.is_clean());
    assert!(!dirty.is_anchored_clean());
}

#[test]
fn obl11_write_fingerprint_cache_scip_cargo() {
    use mizan_atlas_tools::atlas_write::{build_cached, cargo_binary, fingerprint, run_scip};
    let root = temp_root("obl11-write");
    write(&root, "src/lib.rs", "pub fn demo() {}\n");
    write(
        &root,
        "Cargo.toml",
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    let fp1 = fingerprint(&root, None, None).unwrap();
    assert_eq!(fp1.len(), 64, "{fp1}");
    assert!(fp1.chars().all(|c| c.is_ascii_hexdigit()), "{fp1}");
    write(&root, "src/lib.rs", "pub fn demo() { }\n");
    let fp2 = fingerprint(&root, None, None).unwrap();
    assert_ne!(fp1, fp2, "source change must change fingerprint");
    let out = root.join("out");
    let data = build_cached(&root, None, &out, false, None).unwrap();
    assert!(data.get("nodes").is_some(), "{data:?}");
    assert!(out.join("atlas-graph-cache.json").exists());
    let cached = build_cached(&root, None, &out, false, None).unwrap();
    assert_eq!(
        cached.get("nodes").map(|n| format!("{n:?}").len()),
        data.get("nodes").map(|n| format!("{n:?}").len())
    );
    let cargo = cargo_binary(&root).expect("cargo on PATH in test env");
    assert!(cargo.ends_with("cargo"), "{cargo}");
    let path_var = std::env::var_os("PATH").unwrap_or_default();
    assert!(
        std::env::split_paths(&path_var).any(|dir| dir.join("cargo").to_string_lossy() == cargo),
        "cargo_binary must return the PATH cargo first: {cargo}"
    );
    let scip_err = run_scip(&root, &root.join("nested/scip.out"));
    assert!(
        root.join("nested").is_dir(),
        "run_scip creates output parent"
    );
    if let Err(e) = &scip_err {
        assert!(
            e.contains("rust-analyzer") || e.contains("scip"),
            "run_scip error must name the tool: {e}"
        );
    }
}

#[test]
fn obl11_contract_build_record_unbound_links() {
    use mizan_atlas_tools::atlas_contract::{
        build_record, verify, Clause, CmpOp, Contract, Effects, Instr, IrOp, IrProgram, LinkStatus,
        Operand, OverflowMode, PanicMode, Term,
    };
    let contract = Contract {
        requires: vec![Clause {
            lhs: Term::Input(0),
            op: CmpOp::Ge,
            rhs: Term::Const(0),
        }],
        ensures: vec![Clause {
            lhs: Term::Result,
            op: CmpOp::Ge,
            rhs: Term::Input(0),
        }],
        effects: Effects::Pure,
        panics: PanicMode::Never,
        overflow: OverflowMode::ProvenAbsent,
        domain: vec![(0, 8)],
    };
    let ir = IrProgram {
        params: 1,
        instrs: vec![Instr {
            dst: 0,
            op: IrOp::Add,
            a: Operand::Param(0),
            b: Operand::Const(1),
        }],
        ret: Operand::Var(0),
    };
    let record = build_record(
        "fn f(x: i64) -> i64 { x + 1 }",
        contract,
        ir,
        "theorem f",
        "rustc",
    )
    .unwrap();
    assert_eq!(record.code_ir_link, LinkStatus::Unbound);
    assert_eq!(record.proof_contract_link, LinkStatus::Unbound);
    assert_eq!(record.target_bytes_link, LinkStatus::Unbound);
    assert_eq!(record.binding.len(), 64);
    assert!(!record.explanation_facts.is_empty());
    assert!(!record.bytes.is_empty());
    let report = verify(&record).expect("honest built record verifies");
    assert_eq!(report.code_ir_link, LinkStatus::Unbound);
}
