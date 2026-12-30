//! Behavioral obligations for Atlas self-binding (denominator
//! lock v1, obligations lock v2, 2026-12-28): rung-1 executable
//! obligations per denominator segment 1-23 (rung-2 expansion in
//! atlas_obligations_rung2.rs), each registered in
//! `crates/mizan-gates-a/atlas-obligations.json` with a named
//! planted fault in the code under test. Expected values are
//! concrete data (known vectors, hand-computed counts, declared
//! semantics), never a copied reimplementation. These are sampled
//! checks, not completeness over the extracted-fn denominator.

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
        "atlas-obligations-{name}-{}-{n}",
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

// ---- 1 src_argparse ----

#[test]
fn obl_argparse_py_int_underscores_and_sign() {
    use mizan_atlas_tools::argparse::parse_py_int;
    assert_eq!(parse_py_int(" 1_000 "), Some(1000));
    assert_eq!(parse_py_int("-42"), Some(-42));
    assert_eq!(parse_py_int("+7"), Some(7));
    assert_eq!(parse_py_int("1__0"), None);
    assert_eq!(parse_py_int("_1"), None);
    assert_eq!(parse_py_int(""), None);
}

#[test]
fn obl_argparse_abbrev_flag_int_str() {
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
    let argv: Vec<String> = ["--verb", "--cou=-3", "--name", "atlas"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let args = parse(&spec, &argv);
    assert!(args.flag("verbose"));
    assert_eq!(args.get_int("count", 9), -3);
    assert_eq!(args.get("name"), Some("atlas"));
    assert_eq!(args.get_int("missing", 9), 9);
}

// ---- 2 src_atlas_contract ----

fn clamp_record(bound: i64, ensures_hi: i64) -> mizan_atlas_tools::atlas_contract::SegmentRecord {
    use mizan_atlas_tools::atlas_contract::*;
    let contract = Contract {
        requires: vec![],
        ensures: vec![
            Clause::new(Term::Result, CmpOp::Le, Term::Const(ensures_hi)),
            Clause::new(Term::Result, CmpOp::Ge, Term::Const(-bound)),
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
                b: Operand::Const(-bound),
            },
            Instr {
                dst: 1,
                op: IrOp::Min,
                a: Operand::Var(0),
                b: Operand::Const(bound),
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
fn obl_contract_clamp_verify_exact_counts() {
    let report = mizan_atlas_tools::atlas_contract::verify(&clamp_record(5, 5))
        .expect("clamp5 honest record verifies");
    assert_eq!(report.domain_inputs, 17);
    assert_eq!(report.checked_inputs, 17);
}

#[test]
fn obl_contract_tampered_ensures_rejected_after_rebind() {
    // Ensures claims result <= 4 while the IR clamps to 5: even
    // after an honest rebind of facts+binding, semantics refuse.
    let mut rec = clamp_record(5, 4);
    mizan_atlas_tools::atlas_contract::rebind(&mut rec);
    let errs =
        mizan_atlas_tools::atlas_contract::verify(&rec).expect_err("false ensures must be refused");
    assert!(
        errs.iter().any(|e| e.contains("ensures violated")),
        "{errs:?}"
    );
}

// ---- 3 src_atlas_gate ----

#[test]
fn obl_atlas_gate_sorry_atoms_ignores_comments_and_strings() {
    let text = "theorem t : True := by admit -- sorry\n\
                /- sorryAx -/ def s := \"sorry\"\n\
                theorem u : True := by sorry\n";
    assert_eq!(
        mizan_atlas_tools::atlas_gate::sorry_atoms(text),
        vec!["admit".to_string(), "sorry".to_string()]
    );
    assert!(mizan_atlas_tools::atlas_gate::sorry_atoms("theorem t : True := trivial").is_empty());
}

#[test]
fn obl_atlas_gate_textual_defaults_namespaced() {
    let body = "namespace NS\nstructure S where\n  bad : False := evil\n  n : Nat\nend NS\n\
                class C where\n  k : Nat := 3\ntheorem t : True := trivial\n";
    assert_eq!(
        mizan_atlas_tools::atlas_gate::textual_defaults(body),
        vec!["NS.S.bad".to_string(), "C.k".to_string()]
    );
}

// ---- 4 src_atlas_graph ----

#[test]
fn obl_atlas_graph_nid_known_vector_and_refusal() {
    // sha256("abc") = ba7816bf8f01cfea... (NIST vector); nid is
    // kind + first 16 hex chars.
    assert_eq!(
        mizan_atlas_tools::atlas_graph::nid("file", "abc").unwrap(),
        "file:ba7816bf8f01cfea"
    );
    assert!(mizan_atlas_tools::atlas_graph::nid("fi:le", "abc").is_err());
    assert!(mizan_atlas_tools::atlas_graph::nid("", "abc").is_err());
}

#[test]
fn obl_atlas_graph_validate_rejects_dangling_and_unknown_dimension() {
    let data = parse(
        r#"{"nodes":[{"id":"file:0123456789abcdef","kind":"file","name":"a.rs","path":"src/a.rs"}],
            "edges":[{"src":"file:0123456789abcdef","dst":"file:fedcba9876543210",
                      "dimension":"D9_nope","precision":"exact","type":"references"}]}"#,
    )
    .unwrap_or(Value::Null);
    let err = mizan_atlas_tools::atlas_graph::validate_graph(&data)
        .expect_err("dangling edge must be refused");
    assert!(err.contains("dangling edge"), "{err}");
    assert!(err.contains("unknown dimension"), "{err}");
    let ok = parse(
        r#"{"nodes":[{"id":"file:0123456789abcdef","kind":"file","name":"a.rs","path":"src/a.rs"}],
            "edges":[]}"#,
    )
    .unwrap_or(Value::Null);
    let report = mizan_atlas_tools::atlas_graph::validate_graph(&ok).unwrap();
    assert_eq!(report.get("violations"), Some(&Value::Int(0)));
}

// ---- 5 src_atlas_impact ----

fn impact_fixture() -> Value {
    parse(
        r#"{"nodes":[
             {"id":"a","kind":"fn","name":"alpha","path":"src/a.rs","line":1},
             {"id":"b","kind":"fn","name":"beta","path":"src/b.rs","line":2},
             {"id":"c","kind":"fn","name":"gamma","path":"src/c.rs","line":3}],
            "edges":[
             {"src":"a","dst":"b","dimension":"D3_semantic","type":"references"},
             {"src":"b","dst":"c","dimension":"D3_semantic","type":"references"}]}"#,
    )
    .unwrap_or(Value::Null)
}

#[test]
fn obl_atlas_impact_reverse_reachability_depths() {
    let rows =
        mizan_atlas_tools::atlas_impact::impact(&impact_fixture(), "gamma", 2, None).unwrap();
    let got: Vec<(i64, String)> = rows
        .as_list()
        .unwrap()
        .iter()
        .map(|r| {
            (
                match r.get("depth") {
                    Some(Value::Int(n)) => *n,
                    _ => -1,
                },
                r.get("id")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string(),
            )
        })
        .collect();
    assert_eq!(
        got,
        vec![
            (0, "c".to_string()),
            (1, "b".to_string()),
            (2, "a".to_string())
        ]
    );
    // Depth 0 reaches only the queried node itself.
    let rows0 =
        mizan_atlas_tools::atlas_impact::impact(&impact_fixture(), "gamma", 0, None).unwrap();
    assert_eq!(rows0.as_list().unwrap().len(), 1);
}

#[test]
fn obl_atlas_impact_unknown_dimension_and_query_refused() {
    let dims = vec!["D9_nope".to_string()];
    let err = mizan_atlas_tools::atlas_impact::impact(&impact_fixture(), "gamma", 1, Some(&dims))
        .expect_err("unknown dimension must refuse");
    assert!(err.contains("unknown impact dimensions"), "{err}");
    let err = mizan_atlas_tools::atlas_impact::impact(&impact_fixture(), "no_such_node", 1, None)
        .expect_err("unknown query must refuse, never empty");
    assert!(err.contains("no node matches"), "{err}");
}

// ---- 6 src_atlas_items (pub(crate) segment, included directly) ----

#[test]
fn obl_atlas_items_strip_rust_blanks_strings_and_comments() {
    let text = "fn alpha() {} // fn beta\nlet s = \"fn gamma\";\nfn delta() {}\n";
    let clean = atlas_items_segment::strip_rust(text);
    assert!(clean.contains("fn alpha"), "{clean:?}");
    assert!(clean.contains("fn delta"), "{clean:?}");
    assert!(!clean.contains("beta"), "{clean:?}");
    assert!(!clean.contains("gamma"), "{clean:?}");
    assert_eq!(clean.lines().count(), 3);
}

#[test]
fn obl_atlas_items_match_anchored_and_rejects_non_decl() {
    assert_eq!(
        atlas_items_segment::items_match("rust", "pub async fn work() {}"),
        vec![("fn".to_string(), "work".to_string())]
    );
    assert_eq!(
        atlas_items_segment::items_match("rust", "pub struct Widget;"),
        vec![("struct".to_string(), "Widget".to_string())]
    );
    assert!(atlas_items_segment::items_match("rust", "let work = 1;").is_empty());
}

// ---- 7 src_atlas_modes ----

#[test]
fn obl_atlas_modes_bray_curtis_exact_values() {
    use mizan_atlas_tools::atlas_modes::bray_curtis_similarity;
    let a = vec![Value::Int(2), Value::Int(0), Value::Int(2)];
    let b = vec![Value::Int(1), Value::Int(1), Value::Int(2)];
    // 1 - (|2-1|+|0-1|+|2-2|) / (4+4) = 1 - 2/8 = 0.75
    assert_eq!(bray_curtis_similarity(&a, &b).unwrap(), 0.75);
    assert_eq!(bray_curtis_similarity(&a, &a).unwrap(), 1.0);
    let disjoint = vec![Value::Int(0), Value::Int(3), Value::Int(0)];
    assert_eq!(bray_curtis_similarity(&a, &disjoint).unwrap(), 0.0);
    assert!(bray_curtis_similarity(&a, &b[..2]).is_err());
}

#[test]
fn obl_atlas_modes_sccs_cycles_and_self_loop() {
    let graph: Vec<(String, Vec<String>)> = vec![
        ("a".into(), vec!["b".into()]),
        ("b".into(), vec!["a".into()]),
        ("c".into(), vec!["c".into()]),
        ("d".into(), vec!["a".into()]),
    ];
    assert_eq!(
        mizan_atlas_tools::atlas_modes::sccs(&graph),
        vec![
            vec!["a".to_string(), "b".to_string()],
            vec!["c".to_string()]
        ]
    );
}

// ---- 8 src_atlas_premise ----

#[test]
fn obl_atlas_premise_unknown_registry_key_is_error() {
    let root = temp_root("premise-key");
    let data = parse(r#"{"schema_version":1,"leaves":[],"bogus":true}"#).unwrap_or(Value::Null);
    let summary = mizan_atlas_tools::atlas_premise::check_registry_summary(&data, &root);
    assert_eq!(summary.get("premise_ok"), Some(&Value::Bool(false)));
    assert_eq!(summary.get("premise_errors"), Some(&Value::Int(1)));
    let clean = parse(r#"{"schema_version":1,"leaves":[]}"#).unwrap_or(Value::Null);
    let summary = mizan_atlas_tools::atlas_premise::check_registry_summary(&clean, &root);
    assert_eq!(summary.get("premise_ok"), Some(&Value::Bool(true)));
    assert_eq!(summary.get("premise_leaves"), Some(&Value::Int(0)));
}

#[test]
fn obl_atlas_premise_duplicate_leaf_id_is_error() {
    let root = temp_root("premise-dup");
    let data = parse(
        r#"{"schema_version":1,"leaves":[
             {"id":"L1","statement":"first claim","status":"unlinked","note":"open"},
             {"id":"L1","statement":"second claim","status":"unlinked","note":"open"}]}"#,
    )
    .unwrap_or(Value::Null);
    let summary = mizan_atlas_tools::atlas_premise::check_registry_summary(&data, &root);
    assert_eq!(summary.get("premise_leaves"), Some(&Value::Int(2)));
    assert_eq!(summary.get("premise_ok"), Some(&Value::Bool(false)));
    // Exactly one error: the duplicate id. Both leaves are
    // otherwise valid, so dropping the duplicate check flips this.
    assert_eq!(summary.get("premise_errors"), Some(&Value::Int(1)));
}

// ---- 9 src_atlas_repair ----

fn repair_evidence() -> mizan_atlas_tools::atlas_repair::Evidence {
    mizan_atlas_tools::atlas_repair::Evidence {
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
    }
}

#[test]
fn obl_atlas_repair_derive_exact_calibration() {
    let cal = mizan_atlas_tools::atlas_repair::derive(&repair_evidence());
    assert_eq!(cal.tier, 2);
    assert_eq!(cal.denominator, 20);
    assert_eq!(cal.distinct_points, 64);
    assert_eq!(cal.kill_rate, 0.95);
    // trust = 100*(0.5*1 + 0.5*0.95*coverage*1), coverage =
    // 0.5*(1009/1024) + 0.5*1 = 0.99267578125 -> 97.15 (2dp).
    assert_eq!(cal.trust, 97.15);
}

#[test]
fn obl_atlas_repair_intersect_fail_closed_and_dup_key() {
    use mizan_atlas_tools::atlas_repair::{duplicate_json_key, intersect, GateOutcome};
    let gates = vec![
        ("a".to_string(), GateOutcome::Pass),
        ("b".to_string(), GateOutcome::Unknown),
        ("c".to_string(), GateOutcome::Fail),
    ];
    assert_eq!(intersect(&gates), vec!["b".to_string(), "c".to_string()]);
    assert_eq!(
        duplicate_json_key(r#"{"a":{"b":1,"b":2}}"#).as_deref(),
        Some("b")
    );
    assert_eq!(duplicate_json_key(r#"{"a":"x,y:z","b":[1,2]}"#), None);
}

// ---- 10 src_atlas_toml ----

#[test]
fn obl_atlas_toml_dotted_table_nests() {
    use mizan_atlas_tools::toml::TomlValue;
    let doc = mizan_atlas_tools::atlas_toml::parse(
        "[workspace.dependencies]\nserde = \"1\"\n[workspace]\nname = \"demo\"\n",
    )
    .unwrap();
    let workspace = doc
        .iter()
        .find(|(k, _)| k == "workspace")
        .map(|(_, v)| v)
        .expect("workspace table");
    let TomlValue::Table(ws) = workspace else {
        panic!("workspace not a table: {workspace:?}")
    };
    assert!(ws
        .iter()
        .any(|(k, v)| k == "name" && matches!(v, TomlValue::Str(s) if s == "demo")));
    let deps = ws
        .iter()
        .find(|(k, _)| k == "dependencies")
        .map(|(_, v)| v)
        .expect("nested dependencies table");
    let TomlValue::Table(deps) = deps else {
        panic!("dependencies not a table: {deps:?}")
    };
    assert!(deps
        .iter()
        .any(|(k, v)| k == "serde" && matches!(v, TomlValue::Str(s) if s == "1")));
}

#[test]
fn obl_atlas_toml_array_tables_and_duplicate_key_refused() {
    use mizan_atlas_tools::toml::TomlValue;
    let doc =
        mizan_atlas_tools::atlas_toml::parse("[[bin]]\nname = \"one\"\n[[bin]]\nname = \"two\"\n")
            .unwrap();
    let bin = doc
        .iter()
        .find(|(k, _)| k == "bin")
        .map(|(_, v)| v)
        .unwrap();
    let TomlValue::List(items) = bin else {
        panic!("bin not a list: {bin:?}")
    };
    assert_eq!(items.len(), 2);
    assert!(mizan_atlas_tools::atlas_toml::parse("x = 1\nx = 2\n").is_err());
}

// ---- 11 src_atlas_write ----

#[test]
fn obl_atlas_write_compact_dumps_and_py_repr() {
    let v = parse(r#"{"a":[1,true,null],"b":"x"}"#).unwrap_or(Value::Null);
    assert_eq!(
        mizan_atlas_tools::atlas_write::dumps_compact(&v),
        r#"{"a":[1,true,null],"b":"x"}"#
    );
    assert_eq!(
        mizan_atlas_tools::atlas_write::py_repr(&v),
        "{'a': [1, True, None], 'b': 'x'}"
    );
}

#[test]
fn obl_atlas_write_svg_escapes_and_unknown_mode_refused() {
    let data = parse(
        r#"{"nodes":[{"id":"file:0000000000000001","kind":"file","name":"a.rs",
           "path":"src/<a>.rs","lang":"rust","lines":10,"degree":1,"crate_index":0,
           "xy":[1.0,2.0],"features":{"size_log_lines":1.0,"layer":0,
           "impact_degree":1,"risk_proxy":0.5}}],"edges":[]}"#,
    )
    .unwrap_or(Value::Null);
    let view = mizan_atlas_tools::atlas_write::svg(&data, "2d").unwrap();
    assert!(view.contains("&lt;a&gt;"), "{view}");
    assert!(!view.contains("<a>"), "{view}");
    let err = mizan_atlas_tools::atlas_write::svg(&data, "4d").unwrap_err();
    assert!(err.contains("unknown svg mode"), "{err}");
}

// ---- 12 src_bin_atlas_remote_diff ----

fn remote_fixture(name: &str) -> (PathBuf, PathBuf) {
    let base = temp_root(name);
    let root = base.join("root");
    write(&root, "README.md", "same\n");
    write(&root, "src/lib.rs", "pub fn x() {}\n");
    (base, root)
}

fn remote_manifest(files: &str) -> String {
    format!(
        r#"{{"schema":"mizan-atlas-remote-manifest/v1","source":"github-connector-tree-read",
            "owner":"o","repo":"r","branch":"main","commit_sha":"{}",
            "read_at":"2026-12-20T22:00:00+00:00",
            "readback":{{"complete_tree":true,"head_rechecked":true,"method":"test"}},
            "files":{files}}}"#,
        "a".repeat(40)
    )
}

fn remote_run(base: &Path, root: &Path, manifest: &str) -> (i32, Value) {
    let path = base.join("remote.json");
    std::fs::write(&path, manifest).unwrap();
    let o = run_bin(
        env!("CARGO_BIN_EXE_atlas_remote_diff"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--no-impact",
            "--remote-manifest",
            path.to_str().unwrap(),
        ],
    );
    let report = parse(&stdout(&o))
        .unwrap_or_else(|e| panic!("bad report {}: {} / {}", e.0, stdout(&o), stderr(&o)));
    (o.status.code().unwrap_or(-1), report)
}

#[test]
fn obl_remote_diff_verified_match_exit_zero() {
    use mizan_atlas_tools::hash::git_blob_sha;
    let (base, root) = remote_fixture("remote-match");
    let files = format!(
        r#"{{"README.md":{{"git_blob_sha":"{}"}},"src/lib.rs":{{"git_blob_sha":"{}"}}}}"#,
        git_blob_sha(b"same\n"),
        git_blob_sha(b"pub fn x() {}\n")
    );
    let (code, report) = remote_run(&base, &root, &remote_manifest(&files));
    assert_eq!(code, 0, "{report:?}");
    assert_eq!(report.get("matches_remote"), Some(&Value::Bool(true)));
}

#[test]
fn obl_remote_diff_differing_exit_three_counts() {
    use mizan_atlas_tools::hash::git_blob_sha;
    let (base, root) = remote_fixture("remote-diff");
    let files = format!(
        r#"{{"README.md":{{"git_blob_sha":"{}"}},"src/lib.rs":{{"git_blob_sha":"{}"}}}}"#,
        git_blob_sha(b"same\n"),
        git_blob_sha(b"pub fn y() {}\n")
    );
    let (code, report) = remote_run(&base, &root, &remote_manifest(&files));
    assert_eq!(code, 3, "{report:?}");
    assert_eq!(report.get("matches_remote"), Some(&Value::Bool(false)));
    let counts = report.get("counts").unwrap();
    assert_eq!(counts.get("identical"), Some(&Value::Int(1)));
    assert_eq!(counts.get("differing"), Some(&Value::Int(1)));
}

// ---- 13 src_bin_code_atlas ----

fn code_atlas_fixture(name: &str) -> PathBuf {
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
fn obl_code_atlas_definitions_finds_exact_item() {
    let root = code_atlas_fixture("code-atlas-defs");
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
    let s = stdout(&o);
    assert!(s.contains("crates/engine-core/src/lib.rs:1"), "{s}");
    assert!(s.contains("fn score_answer"), "{s}");
    assert_eq!(s.lines().count(), 1, "{s}");
}

#[test]
fn obl_code_atlas_search_case_insensitive_lines() {
    let root = code_atlas_fixture("code-atlas-search");
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &["--root", root.to_str().unwrap(), "--search", "SCORE_ANSWER"],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    let s = stdout(&o);
    assert!(s.contains("crates/engine-core/src/lib.rs:1"), "{s}");
    assert!(s.contains("pub fn score_answer"), "{s}");
}

// ---- 14 src_bin_gen_code_map ----

#[test]
fn obl_gen_code_map_writes_module_tree_for_fixture() {
    let root = temp_root("gen-code-map");
    write(
        &root,
        "Cargo.toml",
        "[workspace]\nmembers=[\"crates/demo\"]\nresolver=\"2\"\n",
    );
    write(
        &root,
        "crates/demo/Cargo.toml",
        "[package]\nname=\"demo\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
    );
    write(
        &root,
        "crates/demo/src/lib.rs",
        "pub fn one() {}\npub fn two() {}\npub fn three() {}\n",
    );
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let home = std::env::var("HOME").unwrap_or_default();
    let o = Command::new(env!("CARGO_BIN_EXE_gen_code_map"))
        .env("MIZAN_GEN_CODE_MAP_ROOT", &root)
        .env("CARGO", &cargo)
        .env("CARGO_HOME", format!("{home}/.cargo"))
        .env("RUSTUP_HOME", format!("{home}/.rustup"))
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(
        stdout(&o).contains("wrote docs/code-map-3d.html"),
        "{}",
        stdout(&o)
    );
    assert!(root.join("docs/module-tree.txt").exists());
    let dot = std::fs::read_to_string(root.join("docs/depgraph.dot")).unwrap();
    assert!(dot.contains("\"demo\""), "{dot}");
    assert!(dot.contains("3 lines"), "{dot}");
}

#[test]
fn obl_gen_code_map_missing_manifest_fails_closed() {
    let root = temp_root("gen-code-map-empty");
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let home = std::env::var("HOME").unwrap_or_default();
    let o = Command::new(env!("CARGO_BIN_EXE_gen_code_map"))
        .env("MIZAN_GEN_CODE_MAP_ROOT", &root)
        .env("CARGO", &cargo)
        .env("CARGO_HOME", format!("{home}/.cargo"))
        .env("RUSTUP_HOME", format!("{home}/.rustup"))
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stderr(&o).contains("cargo metadata failed"),
        "{}",
        stderr(&o)
    );
    assert!(!root.join("docs/module-tree.txt").exists());
}

// ---- 15 src_globmatch ----

#[test]
fn obl_globmatch_fnmatch_classes_and_negation() {
    use mizan_atlas_tools::globmatch::fnmatch;
    assert!(fnmatch("src/lib.rs", "*.rs"));
    assert!(fnmatch("a/b/c.txt", "a/*/c.txt"));
    assert!(fnmatch("file7.rs", "file[0-9].rs"));
    assert!(!fnmatch("filex.rs", "file[0-9].rs"));
    assert!(fnmatch("filex.rs", "file[!0-9].rs"));
    assert!(!fnmatch("file7.rs", "file[!0-9].rs"));
    assert!(fnmatch("ab", "a?"));
    assert!(!fnmatch("a", "a?"));
}

#[test]
fn obl_globmatch_glob_files_recursive_exact_keys() {
    let root = temp_root("glob-files");
    write(&root, "src/lib.rs", "x");
    write(&root, "src/deep/mod.rs", "x");
    write(&root, "src/readme.md", "x");
    write(&root, "top.rs", "x");
    let found = mizan_atlas_tools::globmatch::glob_files(&root, &["src/**/*.rs".to_string()]);
    let keys: Vec<&String> = found.keys().collect();
    assert_eq!(
        keys,
        vec![&"src/deep/mod.rs".to_string(), &"src/lib.rs".to_string()]
    );
}

// ---- 16 src_hash ----

#[test]
fn obl_hash_sha256_known_vectors() {
    use mizan_atlas_tools::hash::sha256_hex;
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
}

#[test]
fn obl_hash_sha1_and_git_blob_known_vectors() {
    use mizan_atlas_tools::hash::{git_blob_sha, sha1_hex};
    assert_eq!(sha1_hex(b"abc"), "a9993e364706816aba3e25717850c26c9cd0d89d");
    // git hash-object of "hello\n" is a well-known constant.
    assert_eq!(
        git_blob_sha(b"hello\n"),
        "ce013625030ba8dba906f756967f9e9ca394464a"
    );
}

// ---- 17 src_json ----

#[test]
fn obl_json_parse_and_sorted_dumps_exact() {
    use mizan_atlas_tools::json::{dumps, DumpsOpts};
    let v = parse(r#"{"b":[1,2.5,true,null],"a":"x"}"#).unwrap_or(Value::Null);
    assert_eq!(
        dumps(
            &v,
            &DumpsOpts {
                indent: None,
                sort_keys: true,
                ensure_ascii: false
            }
        ),
        r#"{"a": "x", "b": [1, 2.5, true, null]}"#
    );
    assert_eq!(v.get("a").and_then(Value::as_str), Some("x"));
}

#[test]
fn obl_json_extra_data_refused_and_py_float_exponent() {
    let err = parse("{} garbage").expect_err("extra data must refuse");
    assert!(err.0.contains("Extra data"), "{}", err.0);
    assert_eq!(mizan_atlas_tools::json::py_float(1e16), "1e+16");
    assert_eq!(mizan_atlas_tools::json::py_float(2.0), "2.0");
    assert_eq!(mizan_atlas_tools::json::py_float(-0.0), "-0.0");
}

// ---- 18 src_lib (public surface, executable) ----

#[test]
fn obl_lib_surface_atlas_toml_is_nested_parser() {
    // Through the lib surface: atlas_toml must be the dotted-table
    // parser, not the flat toml parser.
    let doc = mizan_atlas_tools::atlas_toml::parse("[a.b]\nx = 1\n").unwrap_or_default();
    let a = doc.iter().find(|(k, _)| k == "a").map(|(_, v)| v).unwrap();
    let mizan_atlas_tools::toml::TomlValue::Table(a) = a else {
        panic!("a not a table: {a:?}")
    };
    assert!(
        a.iter().any(|(k, _)| k == "b"),
        "atlas_toml surface lost nesting: {a:?}"
    );
}

#[test]
fn obl_lib_surface_every_module_callable() {
    // Enumerate the public surface executably: one concrete call
    // per public module with a concrete expected value.
    assert_eq!(mizan_atlas_tools::argparse::parse_py_int("12"), Some(12));
    assert_eq!(
        mizan_atlas_tools::atlas_gate::sorry_atoms("admit"),
        vec!["admit".to_string()]
    );
    assert_eq!(
        mizan_atlas_tools::atlas_graph::nid("file", "abc").unwrap(),
        "file:ba7816bf8f01cfea"
    );
    assert_eq!(mizan_atlas_tools::atlas_modes::py_round(2.5, 0), 2.0);
    assert!(mizan_atlas_tools::atlas_repair::valid_segment_id("seg-1"));
    assert!(mizan_atlas_tools::globmatch::fnmatch("x.rs", "*.rs"));
    assert_eq!(
        mizan_atlas_tools::hash::sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        mizan_atlas_tools::json::parse("1").unwrap_or(Value::Null),
        Value::Int(1)
    );
    assert_eq!(mizan_atlas_tools::py::lower("AbC"), "abc");
    assert_eq!(mizan_atlas_tools::py::repr_str("a'b"), "\"a'b\"");
    assert!(mizan_atlas_tools::toml::parse("x = 1\n").is_ok());
    assert!(mizan_atlas_tools::atlas_toml::parse("x = 1\n").is_ok());
    assert_eq!(
        mizan_atlas_tools::atlas_write::dumps_compact(&Value::Int(3)),
        "3"
    );
}

// ---- 19 src_py ----

#[test]
fn obl_py_repr_and_splitlines_python_semantics() {
    use mizan_atlas_tools::py::{repr_str, splitlines};
    assert_eq!(repr_str("plain"), "'plain'");
    assert_eq!(repr_str("a'b"), "\"a'b\"");
    assert_eq!(repr_str("a\"b"), "'a\"b'");
    assert_eq!(splitlines("a\r\nb\rc\n"), vec!["a", "b", "c"]);
    assert_eq!(splitlines(""), Vec::<String>::new());
    assert_eq!(splitlines("\n"), vec![""]);
}

#[test]
fn obl_py_civil_from_unix_and_isoformat_validation() {
    use mizan_atlas_tools::py::{civil_from_unix, isoformat_valid};
    // 2026-12-28T00:00:00Z
    assert_eq!(civil_from_unix(1_798_416_000), (2026, 12, 28, 0, 0, 0));
    assert_eq!(civil_from_unix(0), (1970, 1, 1, 0, 0, 0));
    assert!(isoformat_valid("2026-12-28T10:32:27+02:00"));
    assert!(!isoformat_valid("2026-13-01"));
    assert!(!isoformat_valid("not-a-date"));
}

// ---- 20 src_toml ----

#[test]
fn obl_toml_parse_values_and_table() {
    use mizan_atlas_tools::toml::{parse as toml_parse, TomlValue};
    let doc = toml_parse(
        "name = \"demo\"\ncount = 42\nratio = 1.5\non = true\ntags = [\"a\", \"b\"]\n\
         [owner]\nname = \"mohamed\"\n",
    )
    .unwrap();
    let get = |k: &str| doc.iter().find(|(n, _)| n == k).map(|(_, v)| v);
    assert!(matches!(get("name"), Some(TomlValue::Str(s)) if s == "demo"));
    assert!(matches!(get("count"), Some(TomlValue::Int(42))));
    assert!(matches!(get("on"), Some(TomlValue::Bool(true))));
    match get("tags") {
        Some(TomlValue::List(items)) => assert_eq!(items.len(), 2),
        other => panic!("tags {other:?}"),
    }
    match get("owner") {
        Some(TomlValue::Table(owner)) => assert!(owner
            .iter()
            .any(|(k, v)| k == "name" && matches!(v, TomlValue::Str(s) if s == "mohamed"))),
        other => panic!("owner {other:?}"),
    }
}

#[test]
fn obl_toml_dotted_keys_nest_and_duplicate_refused() {
    use mizan_atlas_tools::toml::{parse as toml_parse, TomlValue};
    let doc = toml_parse("a.b = 1\na.c = 2\n").unwrap();
    let a = doc.iter().find(|(k, _)| k == "a").map(|(_, v)| v).unwrap();
    let TomlValue::Table(a) = a else {
        panic!("a not a table: {a:?}")
    };
    assert!(a
        .iter()
        .any(|(k, v)| k == "b" && matches!(v, TomlValue::Int(1))));
    assert!(a
        .iter()
        .any(|(k, v)| k == "c" && matches!(v, TomlValue::Int(2))));
    assert!(toml_parse("a.b = 1\na.b = 2\n").is_err());
    assert!(toml_parse("x = \n").is_err());
}

// ---- 21 tests_atlas_cli (code under test: code_atlas CLI) ----

#[test]
fn obl_cli_impact_depth_option_reaches_mode() {
    let root = code_atlas_fixture("cli-impact");
    let out = root.join("out");
    let run_depth = |depth: &str| {
        run_bin(
            env!("CARGO_BIN_EXE_code_atlas"),
            &[
                "--root",
                root.to_str().unwrap(),
                "--out",
                out.to_str().unwrap(),
                "--no-cache",
                "--impact",
                "score_answer",
                "--depth",
                depth,
            ],
        )
    };
    let o0 = run_depth("0");
    assert!(o0.status.success(), "{}", stderr(&o0));
    assert!(stdout(&o0).contains("\"depth\": 0"), "{}", stdout(&o0));
    let o2 = run_depth("2");
    assert!(o2.status.success(), "{}", stderr(&o2));
    assert!(stdout(&o2).contains("\"depth\": 2"), "{}", stdout(&o2));
}

#[test]
fn obl_cli_similar_top_option_limits_rows() {
    let root = code_atlas_fixture("cli-similar");
    let out = root.join("out");
    let o = run_bin(
        env!("CARGO_BIN_EXE_code_atlas"),
        &[
            "--root",
            root.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--no-cache",
            "--similar",
            "crates/engine-verify/src/scoring.rs",
            "--top",
            "1",
        ],
    );
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(stdout(&o).matches("\"similarity\"").count(), 1);
}

// ---- 22 tests_atlas_repair (code under test: atlas_repair) ----

fn repair_record(trust: f64, tier: u8) -> Value {
    let ev = repair_evidence();
    let points: Vec<String> = ev.points.iter().map(|p| p.to_string()).collect();
    parse(&format!(
        "{{\"segment_id\":\"{}\",\"code_fingerprint\":\"{}\",\"domain_width\":{},\
          \"points\":[{}],\"mutation_killed\":{},\"mutation_total\":{},\
          \"mutation_equivalent_excluded\":{},\"grade\":\"{}\",\"decisive_theorem\":{},\
          \"theorem_name\":\"{}\",\"theorem_hash\":\"{}\",\
          \"labels\":[\"proven\"],\"claimed_trust\":{},\"claimed_tier\":{}}}",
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
        trust,
        tier
    ))
    .unwrap_or(Value::Null)
}

#[test]
fn obl_repair_test_honest_record_passes() {
    let cal = mizan_atlas_tools::atlas_repair::derive(&repair_evidence());
    let (pass, reasons, _) =
        mizan_atlas_tools::atlas_repair::verify_segment(&repair_record(cal.trust, cal.tier), None);
    assert!(pass, "{reasons:?}");
}

#[test]
fn obl_repair_test_fabricated_trust_rejected() {
    let (pass, reasons, _) =
        mizan_atlas_tools::atlas_repair::verify_segment(&repair_record(100.0, 2), None);
    assert!(!pass);
    assert!(
        reasons.iter().any(|r| r.contains("rederived_trust")),
        "{reasons:?}"
    );
}

// ---- 23 tests_ported_atlas_remote_diff (code under test: bin) ----

#[test]
fn obl_remote_test_local_only_and_remote_only_classified() {
    use mizan_atlas_tools::hash::git_blob_sha;
    let (base, root) = remote_fixture("remote-classify");
    write(&root, "extra_local.rs", "only local\n");
    let files = format!(
        r#"{{"README.md":{{"git_blob_sha":"{}"}},"src/lib.rs":{{"git_blob_sha":"{}"}},
            "gone.rs":{{"git_blob_sha":"{}"}}}}"#,
        git_blob_sha(b"same\n"),
        git_blob_sha(b"pub fn x() {}\n"),
        git_blob_sha(b"only remote\n")
    );
    let (code, report) = remote_run(&base, &root, &remote_manifest(&files));
    assert_eq!(code, 3, "{report:?}");
    let counts = report.get("counts").unwrap();
    assert_eq!(counts.get("identical"), Some(&Value::Int(2)));
    assert_eq!(counts.get("local_only"), Some(&Value::Int(1)));
    assert_eq!(counts.get("remote_only"), Some(&Value::Int(1)));
}

#[test]
fn obl_remote_test_unverified_manifest_never_matches() {
    use mizan_atlas_tools::hash::git_blob_sha;
    let (base, root) = remote_fixture("remote-unverified");
    // Same files, but no complete-tree readback: must not claim match.
    let manifest = format!(
        r#"{{"files":{{"README.md":{{"git_blob_sha":"{}"}},
                        "src/lib.rs":{{"git_blob_sha":"{}"}}}}}}"#,
        git_blob_sha(b"same\n"),
        git_blob_sha(b"pub fn x() {}\n")
    );
    let (code, report) = remote_run(&base, &root, &manifest);
    assert_ne!(code, 0, "{report:?}");
    assert_ne!(report.get("matches_remote"), Some(&Value::Bool(true)));
}

// ---- rung10 expansion: segment 31 tests_atlas_obligations_rung2
// behaviors (rung-2 expansion cases, new concrete values),
// registered obl-31a..obl-31h in atlas-obligations.json.

#[test]
fn obl10_rung2_argparse_prefix_and_int() {
    use mizan_atlas_tools::argparse::parse_py_int;
    assert_eq!(parse_py_int("1_2_3"), Some(123));
    assert_eq!(parse_py_int("+0"), Some(0));
    assert_eq!(parse_py_int("--1"), None);
    assert_eq!(parse_py_int(""), None);
}

#[test]
fn obl10_rung2_hash_sha1_vectors() {
    use mizan_atlas_tools::hash::{sha1_hex, sha256_hex};
    assert_eq!(sha1_hex(b""), "da39a3ee5e6b4b0d3255bfef95601890afd80709");
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn obl10_rung2_glob_star_question() {
    use mizan_atlas_tools::globmatch::fnmatch;
    assert!(fnmatch("deep/nested/file.rs", "deep/*/file.rs"));
    assert!(fnmatch("ab", "a*"));
    assert!(fnmatch("a", "a*"));
    assert!(!fnmatch("ba", "a*"));
    assert!(fnmatch("cat", "c?t"));
    assert!(!fnmatch("ct", "c?t"));
}

#[test]
fn obl10_rung2_json_escape_roundtrip() {
    use mizan_atlas_tools::json::{dumps, parse, DumpsOpts, Value};
    let opts = DumpsOpts {
        indent: None,
        sort_keys: true,
        ensure_ascii: true,
    };
    let v = parse(r#"{"k":"a\"b\\c"}"#).unwrap_or(Value::Null);
    assert_eq!(v.get("k"), Some(&Value::Str("a\"b\\c".to_string())));
    assert_eq!(dumps(&v, &opts), r#"{"k": "a\"b\\c"}"#);
    assert!(parse(r#"{"k":}"#).is_err());
}

#[test]
fn obl10_rung2_py_repr_lower() {
    use mizan_atlas_tools::py::{lower, repr_str, repr_str_list};
    assert_eq!(lower("HELLO World"), "hello world");
    assert_eq!(repr_str("plain"), "'plain'");
    assert_eq!(
        repr_str_list(&["a".to_string(), "b".to_string()]),
        "['a', 'b']"
    );
}

#[test]
fn obl10_rung2_modes_round_half_even() {
    use mizan_atlas_tools::atlas_modes::py_round;
    assert_eq!(py_round(0.5, 0), 0.0);
    assert_eq!(py_round(1.5, 0), 2.0);
    assert_eq!(py_round(-2.5, 0), -2.0);
    assert_eq!(py_round(1.23456, 3), 1.235);
}

#[test]
fn obl10_rung2_repair_segment_id_bounds() {
    use mizan_atlas_tools::atlas_repair::valid_segment_id;
    assert!(valid_segment_id("a"));
    assert!(valid_segment_id(&"x".repeat(128)));
    assert!(!valid_segment_id(&"x".repeat(129)));
    assert!(!valid_segment_id("dot.name"));
}

#[test]
fn obl10_rung2_general_gate_count_surface() {
    use mizan_atlas_tools::atlas_general_gate::{count_tests_in_source, PATTERN_VERSION};
    assert_eq!(PATTERN_VERSION, 21);
    let src = format!("#[{}]\nfn t() {{ assert!(true); }}\n", "test");
    assert_eq!(count_tests_in_source("lib.rs", &src), 1);
    assert_eq!(count_tests_in_source("lib.rs", "pub fn f() {}\n"), 0);
}

// ---- denominator lock v3: fragment12, depth16, oracle expansion ----

fn fragment_case(name: &str, lib: &str) -> mizan_atlas_tools::atlas_fragment12::Fragment12Report {
    let root = temp_root(name);
    write(
        &root,
        "Cargo.toml",
        &format!("[package]\nname=\"{name}\"\nversion=\"0.1.0\"\nedition=\"2021\"\n"),
    );
    write(&root, "src/lib.rs", lib);
    let report = mizan_atlas_tools::atlas_fragment12::fragment_credit12_check(&root);
    let _ = std::fs::remove_dir_all(&root);
    report
}

#[test]
fn obl_fragment12_invariant_loud_no_credit() {
    let report = fragment_case(
        "fraginv",
        "pub fn f(x:i64)->i64{x.abs()}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert!(f(-3)>=0);}}",
    );
    assert!(!report.passed);
    assert_eq!(report.credited, 0);
    assert_eq!(report.loud, 1);
    assert_eq!(report.credits_spent, 0);
}

#[test]
fn obl_fragment12_forwarded_closure_loud() {
    let report = fragment_case(
        "fragfwd",
        "pub fn apply<F:Fn(i64)->bool>(g:F,x:i64)->bool{g(x)}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert!(apply(|_|true,6));}}",
    );
    assert!(!report.passed);
    assert!(report
        .sites
        .iter()
        .any(|site| site.outcome.contains("forwarded-callable")));
}

#[test]
fn obl_fragment12_identity_loud() {
    let report = fragment_case(
        "fragid",
        "pub fn f(x:i64)->i64{if x<100{x}else{0}}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(3),3);}}",
    );
    assert!(!report.passed);
    assert!(report
        .sites
        .iter()
        .any(|site| site.outcome == "loud:identity-on-path"));
}

#[test]
fn obl_fragment12_multiply_credited_with_witness() {
    let report = fragment_case(
        "fragmul",
        "pub fn mul(a:i64,b:i64)->i64{a*b}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(mul(6,7),42);}}",
    );
    assert!(report.passed, "{:?}", report.sites);
    assert_eq!(report.credited, 1);
    assert!(report.sites[0].witness.contains("inputs="));
    assert!(report.sites[0].witness.contains("output="));
}

#[test]
fn obl_fragment12_live_unwrap_is_behaviour() {
    let report = fragment_case(
        "fragunwrap",
        "pub fn f(x:i64)->i64{let o=if x>0{Some(x+1)}else{None};o.unwrap()}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(3),4);}}",
    );
    assert!(report.passed, "{:?}", report.sites);
    assert_eq!(report.hazard_behaviour, 1);
    assert_eq!(report.hazard_loud, 0);
}

#[test]
fn obl_fragment12_dead_hazard_loud() {
    let report = fragment_case(
        "fragdead",
        "pub fn f(x:i64)->i64{if false{panic!(\"dead\");}x+1}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(3),4);}}",
    );
    assert!(!report.passed);
    assert_eq!(report.credited, 1);
    assert_eq!(report.hazard_loud, 1);
}

#[test]
fn obl_fragment12_clamp_boundary_credited() {
    let report = fragment_case(
        "fragclamp",
        "pub fn f(x:i64)->i64{x.clamp(0,100)}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(150),100);}}",
    );
    assert!(report.passed, "{:?}", report.sites);
    assert_eq!(report.credited, 1);
}

#[test]
fn obl_fragment12_scope_and_caps_declared() {
    use mizan_atlas_tools::atlas_fragment12::{
        fragment_credit12_check, FRAGMENT12_NODE_CAP, FRAGMENT12_PATH_CAP, FRAGMENT12_SCOPE,
    };
    let root = temp_root("fragempty");
    let report = fragment_credit12_check(&root);
    assert!(!report.passed);
    assert_eq!(report.credits_spent, 0);
    assert!(FRAGMENT12_SCOPE.contains("decidable-fragment-F12"));
    assert!(FRAGMENT12_SCOPE.contains("credits_spent=0"));
    assert_eq!(FRAGMENT12_PATH_CAP, 64);
    assert_eq!(FRAGMENT12_NODE_CAP, 256);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn obl_depth16_patterns_mode_concrete() {
    let data = parse(
        "{\"nodes\":[{\"kind\":\"file\",\"lang\":\"rust\",\"crate\":\"c1\",\"degree_by_dimension\":{\"D1_structure\":10}},{\"kind\":\"file\",\"lang\":\"rust\",\"crate\":\"c1\",\"degree_by_dimension\":{\"D1_structure\":10}},{\"kind\":\"file\",\"lang\":\"rust\",\"crate\":\"c1\",\"degree_by_dimension\":{\"D1_structure\":10}}],\"deviation\":7}",
    )
    .ok()
    .expect("fixture parses");
    let result = mizan_atlas_tools::atlas_modes::patterns_mode(&data).expect("mode succeeds");
    assert_eq!(result.get("deviation"), Some(&Value::Int(7)));
    assert_eq!(
        result
            .get("systematic_patterns")
            .and_then(|value| value.as_list())
            .map(|list| list.len()),
        Some(1)
    );
}

#[test]
fn obl_depth16_passed_except_denominator_concrete() {
    let root = temp_root("depth16pass");
    let config = mizan_atlas_tools::atlas_general_gate::GateConfig::default();
    let mut report = mizan_atlas_tools::atlas_general_gate::scan_tree(&root, &config);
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
    assert!(report.passed_except_test_denominator());
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn obl_depth16_audit_baseline_concrete() {
    let root = temp_root("depth16audit");
    write(&root, "baseline.json", "{}");
    let data = parse(
        "{\"nodes\":[],\"edges\":[],\"deviation\":{},\"security_audit\":{\"proof_card_drift\":\"built-drift\"}}",
    )
    .ok()
    .expect("fixture parses");
    let result = mizan_atlas_tools::atlas_modes::audit_baseline_mode(
        &data,
        &root.join("baseline.json").to_string_lossy(),
    )
    .expect("mode succeeds");
    assert_eq!(
        result
            .get("security_audit")
            .and_then(|audit| audit.get("proof_card_drift")),
        Some(&Value::Str("built-drift".to_string()))
    );
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn obl_depth16_patterns_empty_no_systematic() {
    let data = parse("{\"nodes\":[],\"deviation\":0}")
        .ok()
        .expect("fixture parses");
    let result = mizan_atlas_tools::atlas_modes::patterns_mode(&data).expect("mode succeeds");
    assert_eq!(result.get("deviation"), Some(&Value::Int(0)));
    assert_eq!(
        result
            .get("systematic_patterns")
            .and_then(|value| value.as_list())
            .map(|list| list.len()),
        Some(0)
    );
}

#[test]
fn obl_oracle_duplicate_ids_loud_named() {
    use mizan_atlas_tools::atlas_general_gate::oracle_check_duplicate_ids;
    let ids = vec!["a::t".to_string(), "b::t".to_string(), "a::t".to_string()];
    let error = oracle_check_duplicate_ids(&ids, "fixture").expect_err("duplicate refused");
    assert!(error.contains("duplicate id a::t"), "{error}");
    assert!(oracle_check_duplicate_ids(&ids[..2], "fixture").is_ok());
}

#[test]
fn obl_oracle_gate_config_defaults_concrete() {
    use mizan_atlas_tools::atlas_general_gate::GateConfig;
    let config = GateConfig::default();
    assert!(config.extensions.contains("rs"));
    assert!(config.excluded_dirs.contains("target"));
    assert_eq!(config.max_files, 20_000);
    assert_eq!(config.max_file_bytes, 2_000_000);
    assert_eq!(config.min_reason_len, 3);
    assert!(config.validate().is_empty());
}

#[test]
fn obl_oracle_scan_empty_tree_never_passes() {
    use mizan_atlas_tools::atlas_general_gate::{scan_tree, GateConfig};
    let root = temp_root("oracleempty");
    let report = scan_tree(&root, &GateConfig::default());
    assert_eq!(report.files_scanned, 0);
    assert_eq!(report.tests_seen, 0);
    assert!(!report.passed());
    assert_eq!(report.credits_spent, 0);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn obl_oracle_config_normalizes_extensions() {
    use mizan_atlas_tools::atlas_general_gate::GateConfig;
    let config = GateConfig {
        extensions: ["RS", ".Py", " rs "]
            .iter()
            .map(|s| s.to_string())
            .collect(),
        ..GateConfig::default()
    };
    let normalized = config.normalized_extensions();
    assert_eq!(normalized.len(), 2);
    assert!(normalized.contains("rs"));
    assert!(normalized.contains("py"));
}
