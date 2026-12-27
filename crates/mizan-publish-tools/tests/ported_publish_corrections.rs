//! Port of tools/test_publish_corrections.py (17 tests: 11
//! publish_corrections + 6 publish_evidence) against the pub lib
//! API of mizan-publish-tools, which mirrors the Python functions.
//! Adaptations, both forced by the Python originals' deletion:
//! - test_non_utf8_rejected: Python raised SystemExit via fail();
//!   Rust read_manifest returns Err (the bin maps it to exit 2).
//! - test_actual_98_file_changed_set_splits_under_cap: the Python
//!   test read sizes from the live tree via
//!   research/publish-evidence-20261221.json; 12 of its 103 paths
//!   (the deleted Python tools) no longer exist, so that form can
//!   never pass again. Ported as a synthetic 98-file set with the
//!   same total size (6,672,684 bytes) — same chunker regression.
use mizan_publish_tools::evidence::{validate_changed_coverage, validate_evidence};
use mizan_publish_tools::hash::sha256_hex;
use mizan_publish_tools::json::{parse, Value};
use mizan_publish_tools::publish::{
    chunk_push_paths, compare, git_blob_sha, manifest_paths, read_manifest, secret_scan,
    stale_claim_scan, MAX_PUSH_BYTES, MAX_PUSH_FILES,
};
use mizan_publish_tools::Contents;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn contents(pairs: &[(&str, &[u8])]) -> Contents {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_vec()))
        .collect()
}

fn temp_root(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::SeqCst);
    let root = std::env::temp_dir().join(format!(
        "mizan-publish-test-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    root
}

#[test]
fn manifest_exclusions() {
    let root = temp_root("manifest");
    for rel in [
        "README.md",
        "LICENSE",
        "crates/a/src/lib.rs",
        "target/debug/junk",
        "tools/code-atlas/out/atlas.json",
        ".github/workflows/release.yml",
        ".github/workflows/ci.yml",
        "x.muse-github-snapshot-sync.json",
        "__pycache__/m.pyc",
    ] {
        let p = root.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(&p, "x").unwrap();
    }
    assert_eq!(
        manifest_paths(&root),
        [
            ".github/workflows/ci.yml",
            "LICENSE",
            "README.md",
            "crates/a/src/lib.rs"
        ]
    );
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn blob_sha_matches_git() {
    assert_eq!(
        git_blob_sha(b"hello\n"),
        "ce013625030ba8dba906f756967f9e9ca394464a"
    );
}

#[test]
fn compare_classifies() {
    let local = contents(&[
        ("a.txt", b"hello\n"),
        ("b.txt", b"new"),
        ("c.txt", b"changed"),
    ]);
    let remote: BTreeMap<String, String> = [
        ("a.txt".to_string(), git_blob_sha(b"hello\n")),
        ("c.txt".to_string(), git_blob_sha(b"old")),
        ("z.txt".to_string(), git_blob_sha(b"extra")),
    ]
    .into_iter()
    .collect();
    let (differing, missing, extra) = compare(&local, &remote);
    assert_eq!(differing, ["c.txt"]);
    assert_eq!(missing, ["b.txt"]);
    assert_eq!(extra, ["z.txt"]);
}

#[test]
fn secret_scan_test() {
    assert_eq!(
        secret_scan(&contents(&[("a.md", b"plain text")])),
        Vec::<String>::new()
    );
    let planted = format!("key sk-{}", "a".repeat(24));
    assert_eq!(
        secret_scan(&contents(&[("a.md", planted.as_bytes())])),
        ["a.md"]
    );
}

#[test]
fn stale_claim_scan_catches_refuted_wordings() {
    let planted = contents(&[
        (
            "crates/x/README.md",
            b"the workspace's sole external\ncrate is proptest",
        ),
        (
            "crates/y/README.md",
            "الاعتماد الخارجي الوحيد proptest".as_bytes(),
        ),
        (
            "crates/z/README.md",
            b"with proptest 1.12.0 (MIT OR Apache-2.0, dev only)",
        ),
        (
            "crates/w/Cargo.toml",
            b"# exact version\n# pinned in the workspace Cargo.lock",
        ),
        (
            "crates/v/src/lib.rs",
            b"//! dual-licensed MIT OR Apache-2.0",
        ),
    ]);
    let hits = stale_claim_scan(&planted);
    assert_eq!(hits.len(), 5, "{hits:?}");
    let corrected = contents(&[
        (
            "README.md",
            b"proptest is the sole direct external dependency; its authors offer it under either MIT or Apache-2.0; that choice applies to proptest only, and Mizan itself is Apache-2.0 only. Cargo.toml requires proptest = \"1\"; the local lockfile resolved 1.12.0 and Cargo.lock is git-ignored.",
        ),
        (
            "crates/mizan-publish-tools/tests/ported_publish_corrections.rs",
            b"sole external crate",
        ),
    ]);
    assert_eq!(stale_claim_scan(&corrected), Vec::<String>::new());
}

#[test]
fn push_chunk_cap_is_512_kib() {
    assert_eq!(MAX_PUSH_BYTES, 512 * 1024);
}

#[test]
fn push_chunks_respect_byte_cap_except_single_oversize() {
    let local = contents(&[
        ("a", &vec![b'x'; 300]),
        ("b", &vec![b'x'; 300]),
        ("big", &vec![b'x'; 5000]),
        ("c", &[b'x'; 100]),
        ("d", &[b'x'; 100]),
    ]);
    let changed: Vec<String> = ["a", "b", "big", "c", "d"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let chunks = chunk_push_paths(&changed, &local, 512, 400);
    for chunk in &chunks {
        let total: usize = chunk.iter().map(|rel| local[rel].len()).sum();
        assert!(total <= 512 || chunk.len() == 1, "{chunk:?} {total}");
    }
    assert!(chunks.contains(&vec!["big".to_string()]), "{chunks:?}");
}

#[test]
fn push_chunks_respect_file_count_cap() {
    let local: Contents = (0..10).map(|i| (format!("f{i}"), b"x".to_vec())).collect();
    let changed: Vec<String> = (0..10).map(|i| format!("f{i}")).collect();
    let chunks = chunk_push_paths(&changed, &local, 1_000_000_000, 3);
    let sizes: Vec<usize> = chunks.iter().map(Vec::len).collect();
    assert_eq!(sizes, [3, 3, 3, 1]);
}

#[test]
fn push_chunks_preserve_every_path_exactly_once_in_order() {
    let local: Contents = (0..50)
        .map(|i| (format!("f{i}"), vec![b'x'; i * 37 % 211]))
        .collect();
    let changed: Vec<String> = (0..50).map(|i| format!("f{i}")).collect();
    let chunks = chunk_push_paths(&changed, &local, 256, 7);
    let flat: Vec<String> = chunks.into_iter().flatten().collect();
    assert_eq!(flat, changed);
}

#[test]
fn actual_98_file_changed_set_splits_under_cap() {
    // Synthetic form of the 2026-12-21 HTTP 413 regression (see
    // file header): 98 files, 6,672,684 raw bytes in total.
    let total = 6_672_684usize;
    let base = total / 98;
    let mut local = Contents::new();
    let mut changed = Vec::new();
    for i in 0..98 {
        let size = if i == 97 { total - base * 97 } else { base };
        let rel = format!("changed/f{i:02}.rs");
        local.insert(rel.clone(), vec![b'x'; size]);
        changed.push(rel);
    }
    assert_eq!(changed.len(), 98);
    let chunks = chunk_push_paths(&changed, &local, MAX_PUSH_BYTES, MAX_PUSH_FILES);
    assert!(chunks.len() > 1);
    for chunk in &chunks {
        let bytes: usize = chunk.iter().map(|rel| local[rel].len()).sum();
        assert!(bytes <= MAX_PUSH_BYTES || chunk.len() == 1, "{bytes}");
        assert!(chunk.len() <= MAX_PUSH_FILES);
    }
    let flat: Vec<String> = chunks.into_iter().flatten().collect();
    assert_eq!(flat, changed);
}

#[test]
fn non_utf8_rejected() {
    let root = temp_root("nonutf8");
    std::fs::write(root.join("bin.dat"), [0xff, 0xfe]).unwrap();
    assert!(read_manifest(&root, &["bin.dat".to_string()]).is_err());
    let _ = std::fs::remove_dir_all(&root);
}

// ---- publish_evidence (6) ----

fn registry_bytes() -> Vec<u8> {
    br#"{"schema_version": 1, "purpose": "test registry", "incidents": [{"id": "test-incident", "date": "2026-12-20", "title": "Subset review claimed as whole", "source": "test", "what_happened": "subset claimed whole", "root_cause": "no denominator", "triggers": ["docs", "README.md"], "controls": [{"id": "denominator", "kind": "automated_gate", "description": "checked denominator required", "evidence_paths": ["tools/test_example.py"]}], "residual_risk": "judgement in text fields", "completion_rule": "subset is claimed as subset"}]}
"#
    .to_vec()
}

fn evidence_contents() -> Contents {
    contents(&[
        ("docs/INCIDENT_REGISTRY.json", &registry_bytes()),
        ("README.md", b"Assumption: hH remains unproven.\n"),
        (
            "lean/Example.lean",
            b"theorem example_holds : True := trivial\n#print axioms example_holds\n",
        ),
        ("tools/test_example.py", b"# regression test\n"),
    ])
}

fn packet() -> Value {
    let sha = sha256_hex(&registry_bytes());
    parse(&format!(
        r#"{{
  "schema_version": 1,
  "improvement": "Example proven/tested improvement",
  "basis_claim_ids": ["proved", "tested"],
  "claims": [
    {{"id": "proved", "text": "The example property holds under hH.",
      "status": "proven",
      "lean_refs": [{{"file": "lean/Example.lean", "theorem": "example_holds"}}],
      "premises": ["hH remains unproven."]}},
    {{"id": "tested", "text": "The executable regression passes.",
      "status": "tested",
      "evidence_refs": [{{"path": "tools/test_example.py",
                          "result": "passed in the full gate"}}]}},
    {{"id": "bridge", "text": "hH remains unproven.",
      "status": "assumption", "claimed_as_proven": false,
      "label": "Assumption: hH remains unproven.",
      "labelled_in": ["README.md"]}}
  ],
  "assumptions": [
    {{"text": "hH remains unproven.", "claimed_as_proven": false,
      "label": "Assumption: hH remains unproven.",
      "labelled_in": ["README.md"]}}
  ],
  "refutations_attempted": ["Searched for a counterexample."],
  "file_patterns": ["README.md", "lean/*.lean", "tools/test_*.py"],
  "incident_review": {{
    "registry_path": "docs/INCIDENT_REGISTRY.json",
    "registry_sha256": "{sha}",
    "owner": "worker-a", "independent_verifier": "verifier-b",
    "claim_types": ["docs", "code", "proof"],
    "file_patterns": ["README.md", "lean/*.lean", "tools/test_*.py"],
    "reviewed_incident_ids": ["test-incident"],
    "checks": [{{"incident_id": "test-incident", "control_id": "denominator",
                 "result": "pass", "evidence_path": "tools/test_example.py",
                 "detail": "denominator checked"}}],
    "completion_claim": {{
      "text": "Checked subset complete.", "scope": "checked_subset",
      "checked_files": 3, "total_files": 520, "failures": 0,
      "limits": "subset only",
      "activity": {{"state": "finished", "last_activity": "gate re-read"}}
    }}
  }},
  "content_verification": {{
    "method": "audit_claims.py line-by-line claim audit",
    "blocking_contradictions": 0, "files_scanned": 3, "lines_scanned": 5,
    "file_patterns": ["README.md", "lean/*.lean", "tools/test_*.py"]
  }}
}}"#
    ))
    .unwrap()
}

fn claim_mut(packet: &mut Value, idx: usize) -> &mut Value {
    match packet.get_mut("claims") {
        Some(Value::Arr(claims)) => &mut claims[idx],
        _ => panic!("claims not an array"),
    }
}

#[test]
fn valid_packet_and_coverage() {
    let summary = validate_evidence(&packet(), &evidence_contents()).unwrap();
    assert_eq!(summary.basis_claim_ids, ["proved", "tested"]);
    validate_changed_coverage(
        &summary,
        &[
            "README.md".to_string(),
            "research/evidence.json".to_string(),
        ],
        "research/evidence.json",
    )
    .unwrap();
    assert!(validate_changed_coverage(
        &summary,
        &["crates/a/src/lib.rs".to_string()],
        "research/evidence.json",
    )
    .is_err());
}

#[test]
fn assumption_cannot_be_basis_or_claimed_proven() {
    let mut p = packet();
    p.set("basis_claim_ids", Value::Arr(vec![Value::str("bridge")]));
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
    let mut p = packet();
    claim_mut(&mut p, 2).set("claimed_as_proven", Value::Bool(true));
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
}

#[test]
fn proven_claim_needs_checked_lean_theorem_and_labelled_premise() {
    let mut p = packet();
    if let Some(Value::Arr(refs)) = claim_mut(&mut p, 0).get_mut("lean_refs") {
        refs[0].set("theorem", Value::str("missing_theorem"));
    }
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
    let mut p = packet();
    claim_mut(&mut p, 0).set(
        "premises",
        Value::Arr(vec![Value::str("An unlisted premise.")]),
    );
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
    let mut local = evidence_contents();
    local.insert(
        "lean/Example.lean".to_string(),
        b"theorem example_holds : True := trivial\n".to_vec(),
    );
    assert!(validate_evidence(&packet(), &local).is_err());
}

#[test]
fn diff_match_alone_is_not_completeness() {
    let mut p = packet();
    p.remove("content_verification");
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
    let mut p = packet();
    p.get_mut("content_verification")
        .unwrap()
        .set("blocking_contradictions", Value::int(1));
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
}

#[test]
fn missing_incident_review_rejected() {
    let mut p = packet();
    p.remove("incident_review");
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
    let mut p = packet();
    p.get_mut("incident_review")
        .unwrap()
        .set("independent_verifier", Value::str("worker-a"));
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
}

#[test]
fn unlabelled_assumption_and_missing_refutation_rejected() {
    let mut p = packet();
    if let Some(Value::Arr(assumptions)) = p.get_mut("assumptions") {
        assumptions[0].set("label", Value::str("Not in the README"));
    }
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
    let mut p = packet();
    p.set("refutations_attempted", Value::Arr(vec![]));
    assert!(validate_evidence(&p, &evidence_contents()).is_err());
}
