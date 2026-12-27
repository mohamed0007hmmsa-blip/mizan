//! Port of tools/test_audit_claims.py (7 tests).
//! audit_claims is bin-only in gates-b, so black-box CLI tests:
//! temp tree = Python BASE fixture + one planted file, run
//! `audit_claims --source <root> --json`, assert on the JSON report
//! (facts / blocking / historical_notes, same keys as Python).
use gates_b::json::{parse, Value};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

const BASE: &[(&str, &str)] = &[
    ("LICENSE", "Apache License\nVersion 2.0\n"),
    ("crates/a/src/lib.rs", "pub fn f() {}\n#[test]\nfn t() {}\n"),
    (
        "crates/a/Cargo.toml",
        "[package]\nname='a'\n[dev-dependencies]\nproptest = \"1\"\n",
    ),
    ("crates/a/proof/src/lib.md", "# card\n"),
    (
        "lean/X.lean",
        "theorem x : True := trivial\n#print axioms x\n",
    ),
    (
        "Cargo.lock",
        "[[package]]\nname = \"a\"\n\n[[package]]\nname = \"proptest\"\n",
    ),
];

fn audit(extra: &[(&str, &str)]) -> (i32, Value) {
    let n = SEQ.fetch_add(1, Ordering::SeqCst);
    let root: PathBuf =
        std::env::temp_dir().join(format!("mizan-audit-test-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for (rel, data) in BASE.iter().chain(extra.iter()) {
        let p = root.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(&p, data).unwrap();
    }
    let out = Command::new(env!("CARGO_BIN_EXE_audit_claims"))
        .args(["--source", root.to_str().unwrap(), "--json"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let _ = std::fs::remove_dir_all(&root);
    let report = parse(&stdout).unwrap_or_else(|e| {
        panic!(
            "bad JSON {e:?}: {stdout} stderr={}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.code().unwrap_or(-1), report)
}

fn strings(v: Option<&Value>) -> Vec<String> {
    v.and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .filter_map(|x| x.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}

fn blocking(report: &Value) -> Vec<String> {
    strings(report.get("blocking"))
}

#[test]
fn facts_computed_from_code() {
    let (_code, report) = audit(&[]);
    let facts = report.get("facts").unwrap();
    assert_eq!(facts.get("rust_files").and_then(Value::py_int), Some(1));
    assert_eq!(facts.get("lean_theorems").and_then(Value::py_int), Some(1));
    assert_eq!(facts.get("proof_cards").and_then(Value::py_int), Some(1));
    let deps = facts.get("direct_external_dependencies").unwrap();
    let mut names: Vec<&str> = deps
        .as_obj()
        .unwrap()
        .iter()
        .map(|(k, _)| k.as_str())
        .collect();
    names.sort();
    assert_eq!(names, ["proptest"]);
    assert_eq!(facts.get("licence_apache_2_only"), Some(&Value::Bool(true)));
}

#[test]
fn clean_tree_passes() {
    let (code, report) = audit(&[(
        "README.md",
        "1 Rust files, 1 Lean files, Apache-2.0 only.\n",
    )]);
    assert_eq!(blocking(&report), Vec::<String>::new());
    assert_eq!(code, 0);
}

#[test]
fn stale_wording_blocks_anywhere() {
    let (_code, report) = audit(&[(
        "crates/a/README.md",
        "the sole external\ncrate is proptest\n",
    )]);
    let hits = blocking(&report);
    assert!(hits.iter().any(|h| h.contains("stale-claim")), "{hits:?}");
}

#[test]
fn stat_contradiction_blocks_current_facing() {
    let (_code, report) = audit(&[("README.md", "Corpus: 52 Lean files, 2,637 theorems.\n")]);
    let hits = blocking(&report);
    assert!(
        hits.iter().any(|h| h.contains("lean_files claims 52")),
        "{hits:?}"
    );
    assert!(
        hits.iter().any(|h| h.contains("theorems claims 2637")),
        "{hits:?}"
    );
}

#[test]
fn historical_stat_reported_not_blocked() {
    let (_code, report) = audit(&[(
        "research/old-20261218.md",
        "2026-12-18 snapshot: 52 Lean files, 2,637 theorems.\n",
    )]);
    assert_eq!(blocking(&report), Vec::<String>::new());
    assert!(!strings(report.get("historical_notes")).is_empty());
}

#[test]
fn absolute_claim_blocks_unqualified() {
    let (_code, report) = audit(&[("README.md", "Mizan proves general intelligence.\n")]);
    let hits = blocking(&report);
    assert!(
        hits.iter().any(|h| h.contains("absolute-claim")),
        "{hits:?}"
    );
}

#[test]
fn facts_file_mismatch_blocks() {
    let (_code, report) = audit(&[("docs/FACTS.json", "{\"rust_files\": 77}\n")]);
    let hits = blocking(&report);
    assert!(hits.iter().any(|h| h.contains("FACTS.json")), "{hits:?}");
}
