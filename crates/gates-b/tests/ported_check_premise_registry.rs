//! Port of tools/test_check_premise_registry.py (15 tests).
//! check_premise_registry is bin-only in gates-b, so black-box CLI
//! tests: temp workspace + registry JSON, `--write-hashes` plays the
//! role of Python setUp's refresh_hashes(), checks run with --json
//! (summary keys identical to Python) and FAIL/WARNING lines are the
//! errors/warnings lists. One adaptation: Python's
//! test_default_registry_path_is_product_layout inspected main()'s
//! source; the Rust equivalent behaviour is tested directly
//! (--root with no positional resolves proof-map/premise-registry.json).
use gates_b::json::{dumps, parse, Value};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

const LEAN: &str = "-- theorem fake_comment : True := trivial\nnamespace Demo\ntheorem verdict_exact (x : Nat) : x + 0 = x := by simp\ntheorem other_bound : True := trivial\nend Demo\n";
const RUST: &str = "// pub fn verdict(x: i64) -> i64 { 0 }\npub fn verdict(x: i64) -> i64 {\n    let s = \"fn verdict() { }\";\n    x + 1\n}\npub fn helper() -> i64 { 42 }\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn verdict_adds_one() { assert_eq!(super::verdict(1), 2); }\n}\n";
const PYTEST: &str =
    "def helper():\n    return 1\n\ndef test_verdict_py():\n    assert helper() == 1\n";

const REGISTRY: &str = r#"{"schema_version": 1, "leaves": [
 {"id": "L-proven", "statement": "verdict arithmetic exact", "status": "proven",
  "theorem": {"file": "lean/Demo.lean", "name": "Demo.verdict_exact"}, "code": null, "test": null},
 {"id": "L-mirrored", "statement": "model mirrors verdict", "status": "mirrored",
  "theorem": {"file": "lean/Demo.lean", "name": "verdict_exact"},
  "code": {"file": "crates/engine-verify/src/scoring.rs", "name": "verdict"},
  "test": {"file": "crates/engine-verify/src/scoring.rs", "name": "verdict_adds_one"}},
 {"id": "L-tested", "statement": "helper behaviour pinned", "status": "tested", "theorem": null,
  "code": {"file": "crates/engine-verify/src/scoring.rs", "name": "helper"},
  "test": {"file": "tools/test_scoring.py", "name": "test_verdict_py"}},
 {"id": "L-empirical", "statement": "measured on real replies", "status": "empirical",
  "theorem": null, "code": null,
  "test": {"file": "tools/test_scoring.py", "name": "test_verdict_py"},
  "note": "needs >=2 model families; not discharged"},
 {"id": "L-unlinked", "statement": "coverage completeness", "status": "unlinked",
  "theorem": null, "code": null, "test": null,
  "note": "irreducible until families exist"}
]}"#;

struct Ws {
    root: PathBuf,
}

impl Ws {
    fn new() -> Ws {
        let n = SEQ.fetch_add(1, Ordering::SeqCst);
        let root =
            std::env::temp_dir().join(format!("mizan-premise-test-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (rel, data) in [
            ("lean/Demo.lean", LEAN),
            ("crates/engine-verify/src/scoring.rs", RUST),
            ("tools/test_scoring.py", PYTEST),
        ] {
            let p = root.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, data).unwrap();
        }
        let ws = Ws { root };
        ws.write_registry(&parse(REGISTRY).unwrap());
        // setUp: refresh_hashes must succeed with no errors.
        let (code, _out, err) = ws.run(&["--write-hashes"]);
        assert_eq!(code, 0, "write-hashes stderr={err}");
        ws
    }
    fn registry_path(&self) -> PathBuf {
        self.root.join("proof-map/premise-registry.json")
    }
    fn write_registry(&self, data: &Value) {
        let p = self.registry_path();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(&p, dumps(data, Some(1), false, false)).unwrap();
    }
    fn registry(&self) -> Value {
        parse(&std::fs::read_to_string(self.registry_path()).unwrap()).unwrap()
    }
    fn run(&self, flags: &[&str]) -> (i32, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_check_premise_registry"))
            .arg(self.registry_path())
            .args(flags)
            .output()
            .unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
    /// (exit, errors, warnings, summary) like Python check_registry.
    fn check(&self, flags: &[&str]) -> (i32, Vec<String>, Vec<String>, Value) {
        let mut args = vec!["--json"];
        args.extend_from_slice(flags);
        let (code, stdout, stderr) = self.run(&args);
        let json_text = stdout.split("\nWARNING").next().unwrap();
        let summary = parse(json_text)
            .unwrap_or_else(|e| panic!("bad summary JSON {e:?}: {stdout} / {stderr}"));
        let errors = stderr
            .lines()
            .filter_map(|l| l.strip_prefix("FAIL ").map(str::to_string))
            .collect();
        let warnings = stdout
            .lines()
            .filter_map(|l| l.strip_prefix("WARNING ").map(str::to_string))
            .collect();
        (code, errors, warnings, summary)
    }
}

impl Drop for Ws {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.root);
    }
}

fn leaf_mut(data: &mut Value, idx: usize) -> &mut Value {
    match data.get_mut("leaves") {
        Some(Value::Arr(leaves)) => &mut leaves[idx],
        _ => panic!("leaves not an array"),
    }
}
fn num(summary: &Value, key: &str) -> Option<i128> {
    summary.get(key).and_then(Value::py_int)
}

#[test]
fn all_statuses_and_summary_counts() {
    let ws = Ws::new();
    let (code, errors, warnings, summary) = ws.check(&["--allow-unlinked"]);
    assert_eq!(code, 0);
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(warnings, Vec::<String>::new());
    assert_eq!(num(&summary, "premise_leaves"), Some(5));
    assert_eq!(num(&summary, "premise_discharged"), Some(3));
    assert_eq!(num(&summary, "premise_empirical"), Some(1));
    assert_eq!(num(&summary, "premise_unlinked"), Some(1));
    let ids: Vec<&str> = summary
        .get("premise_unlinked_ids")
        .and_then(Value::as_array)
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(ids, ["L-unlinked"]);
    assert_eq!(num(&summary, "premise_links"), Some(7));
    assert_eq!(num(&summary, "premise_links_fresh"), Some(7));
    assert_eq!(summary.get("premise_ok"), Some(&Value::Bool(true)));
}

#[test]
fn unlinked_fails_by_default() {
    let ws = Ws::new();
    let (_code, errors, _w, summary) = ws.check(&[]);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains("L-unlinked: unlinked"), "{errors:?}");
    assert_eq!(summary.get("premise_ok"), Some(&Value::Bool(false)));
}

#[test]
fn empirical_passes_default_fails_strict() {
    let ws = Ws::new();
    let mut data = ws.registry();
    if let Some(Value::Arr(leaves)) = data.get_mut("leaves") {
        leaves.retain(|l| l.get("status").and_then(Value::as_str) == Some("empirical"));
    }
    ws.write_registry(&data);
    assert_eq!(ws.check(&[]).1, Vec::<String>::new());
    let (_c, errors, _w, _s) = ws.check(&["--strict"]);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("empirical leaf under --strict"),
        "{errors:?}"
    );
}

#[test]
fn decl_drift_fails_file_drift_warns() {
    let ws = Ws::new();
    let path = ws.root.join("crates/engine-verify/src/scoring.rs");
    std::fs::write(&path, format!("{RUST}\npub fn unrelated() {{}}\n")).unwrap();
    let (_c, errors, warnings, summary) = ws.check(&["--allow-unlinked"]);
    assert_eq!(errors, Vec::<String>::new());
    assert!(!warnings.is_empty());
    assert_eq!(num(&summary, "premise_links_stale"), Some(0));
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked", "--strict-file-hash"]);
    assert!(
        errors.iter().any(|e| e.contains("strict file hash")),
        "{errors:?}"
    );
    std::fs::write(&path, RUST.replace("x + 1", "x + 2")).unwrap();
    let (_c, errors, _w, summary) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors.iter().any(|e| e.contains("decl hash drift")),
        "{errors:?}"
    );
    let stale: Vec<&str> = summary
        .get("premise_stale_ids")
        .and_then(Value::as_array)
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert!(stale.contains(&"L-mirrored"), "{stale:?}");
    // Python allow_stale=True == CLI --allow-stale-hash.
    let (_c, errors, warnings, _s) = ws.check(&["--allow-unlinked", "--allow-stale-hash"]);
    assert_eq!(errors, Vec::<String>::new());
    assert!(warnings.iter().any(|w| w.contains("drift")), "{warnings:?}");
}

#[test]
fn missing_symbol_and_file() {
    let ws = Ws::new();
    let mut data = ws.registry();
    leaf_mut(&mut data, 0)
        .get_mut("theorem")
        .unwrap()
        .set("name", Value::str("no_such_theorem"));
    leaf_mut(&mut data, 1)
        .get_mut("code")
        .unwrap()
        .set("file", Value::str("crates/nope.rs"));
    ws.write_registry(&data);
    let (_c, errors, _w, summary) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors.iter().any(|e| e.contains("no theorem/lemma")),
        "{errors:?}"
    );
    assert!(
        errors.iter().any(|e| e.contains("missing file")),
        "{errors:?}"
    );
    assert_eq!(num(&summary, "premise_links_missing"), Some(2));
}

#[test]
fn comment_and_string_are_not_declarations() {
    let ws = Ws::new();
    let mut data = ws.registry();
    leaf_mut(&mut data, 0)
        .get_mut("theorem")
        .unwrap()
        .set("name", Value::str("fake_comment"));
    ws.write_registry(&data);
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors
            .iter()
            .any(|e| e.contains("no theorem/lemma fake_comment")),
        "{errors:?}"
    );
}

#[test]
fn sorry_theorem_rejected() {
    let ws = Ws::new();
    std::fs::write(
        ws.root.join("lean/Demo.lean"),
        LEAN.replace("by simp", "by sorry"),
    )
    .unwrap();
    let (code, _o, _e) = ws.run(&["--write-hashes"]); // hashes now match sorry
    assert_eq!(code, 0);
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors.iter().any(|e| e.contains("sorry/admit")),
        "{errors:?}"
    );
}

#[test]
fn status_link_consistency() {
    let ws = Ws::new();
    let mut data = ws.registry();
    let theorem0 = leaf_mut(&mut data, 0).get("theorem").unwrap().clone();
    let code2 = leaf_mut(&mut data, 2).get("code").unwrap().clone();
    leaf_mut(&mut data, 1).set("test", Value::Null);
    leaf_mut(&mut data, 2).set("theorem", theorem0);
    leaf_mut(&mut data, 3).set("note", Value::str(""));
    leaf_mut(&mut data, 4).set("code", code2);
    ws.write_registry(&data);
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    let joined = errors.join("\n");
    assert!(joined.contains("mirrored requires a test link"), "{joined}");
    assert!(joined.contains("tested forbids a theorem link"), "{joined}");
    assert!(joined.contains("empirical requires a note"), "{joined}");
    assert!(!joined.contains("unlinked forbids"), "{joined}");
    let (_c, errors2, _w, _s) = ws.check(&[]);
    assert!(errors2.join("\n").contains("unlinked leaf"), "{errors2:?}");
}

#[test]
fn non_test_function_rejected_as_test() {
    let ws = Ws::new();
    let mut data = ws.registry();
    leaf_mut(&mut data, 2).set(
        "test",
        parse(
            r#"{"file": "tools/test_scoring.py", "name": "helper",
                "sha256": "0000000000000000000000000000000000000000000000000000000000000000",
                "decl_sha256": "0000000000000000000000000000000000000000000000000000000000000000"}"#,
        )
        .unwrap(),
    );
    ws.write_registry(&data);
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors.iter().any(|e| e.contains("is not a test")),
        "{errors:?}"
    );
}

#[test]
fn duplicate_names_resolved_by_decl_hash() {
    let ws = Ws::new();
    let path = ws.root.join("crates/engine-verify/src/scoring.rs");
    std::fs::write(
        &path,
        format!("{RUST}\nimpl Foo {{ pub fn verdict() {{}} }}\n"),
    )
    .unwrap();
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    assert!(
        !errors.iter().any(|e| e.contains("decl hash drift")),
        "{errors:?}"
    );
}

#[test]
fn path_escape_and_bad_schema_and_duplicates() {
    let ws = Ws::new();
    let mut data = ws.registry();
    leaf_mut(&mut data, 0)
        .get_mut("theorem")
        .unwrap()
        .set("file", Value::str("../outside.lean"));
    let first = leaf_mut(&mut data, 0).clone();
    if let Some(Value::Arr(leaves)) = data.get_mut("leaves") {
        leaves.push(first);
    }
    ws.write_registry(&data);
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors.iter().any(|e| e.contains("stay under root")),
        "{errors:?}"
    );
    assert!(
        errors.iter().any(|e| e.contains("duplicate leaf id")),
        "{errors:?}"
    );
    ws.write_registry(&parse(r#"{"schema_version": 99, "leaves": []}"#).unwrap());
    let (_c, errors, _w, _s) = ws.check(&[]);
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn forbidden_claim_in_note() {
    let ws = Ws::new();
    let mut data = ws.registry();
    leaf_mut(&mut data, 3).set("note", Value::str("executable-proven by measurement"));
    ws.write_registry(&data);
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors.iter().any(|e| e.contains("forbidden claim")),
        "{errors:?}"
    );
}

#[test]
fn unknown_keys_and_source_provenance() {
    let ws = Ws::new();
    let mut data = ws.registry();
    let theorem = leaf_mut(&mut data, 0).get("theorem").unwrap().clone();
    leaf_mut(&mut data, 0).remove("theorem");
    leaf_mut(&mut data, 0).set("theorm", theorem);
    ws.write_registry(&data);
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors.iter().any(|e| e.contains("unknown keys")),
        "{errors:?}"
    );

    let src = ws.root.join("sculpting.md");
    std::fs::write(&src, "67 leaves\n").unwrap();
    // Rebuild from the pristine fixture (hashes refreshed) + source.
    ws.write_registry(&parse(REGISTRY).unwrap());
    assert_eq!(ws.run(&["--write-hashes"]).0, 0);
    let mut data = ws.registry();
    data.set(
        "source",
        Value::obj(vec![
            ("file", Value::str("sculpting.md")),
            (
                "sha256",
                Value::str(gates_b::sha256::sha256_hex(b"67 leaves\n")),
            ),
        ]),
    );
    ws.write_registry(&data);
    assert_eq!(ws.check(&["--allow-unlinked"]).1, Vec::<String>::new());
    std::fs::write(&src, "68 leaves\n").unwrap();
    let (_c, errors, _w, _s) = ws.check(&["--allow-unlinked"]);
    assert!(
        errors.iter().any(|e| e.contains("source document changed")),
        "{errors:?}"
    );
}

#[test]
fn write_hashes_cli_roundtrip_and_refusal() {
    let ws = Ws::new();
    ws.write_registry(&parse(REGISTRY).unwrap()); // bare, no hashes
    assert_eq!(ws.run(&["--write-hashes"]).0, 0);
    assert_eq!(ws.run(&["--allow-unlinked", "--json"]).0, 0);
    assert_eq!(ws.run(&[]).0, 1); // unlinked leaf: gate fails
    let mut bare = parse(REGISTRY).unwrap();
    leaf_mut(&mut bare, 0)
        .get_mut("theorem")
        .unwrap()
        .set("name", Value::str("ghost"));
    ws.write_registry(&bare);
    assert_eq!(ws.run(&["--write-hashes"]).0, 1); // refuses dangling link
}

#[test]
fn default_registry_path_is_product_layout() {
    // Behavioural equivalent of the Python source-inspection test:
    // no positional + --root resolves <root>/proof-map/premise-registry.json.
    let ws = Ws::new();
    let out = Command::new(env!("CARGO_BIN_EXE_check_premise_registry"))
        .args([
            "--root",
            ws.root.to_str().unwrap(),
            "--allow-unlinked",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let summary = parse(
        String::from_utf8_lossy(&out.stdout)
            .split("\nWARNING")
            .next()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(num(&summary, "premise_leaves"), Some(5));
}
