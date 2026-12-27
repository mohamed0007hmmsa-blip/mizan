//! Port of tools/test_atlas_remote_diff.py (9 tests).
//! atlas_remote_diff is bin-only, so black-box CLI tests: temp root
//! (same fixture as Python setUp), remote manifest JSON written
//! outside the root, report parsed from stdout JSON. The fetch
//! test's fake connector reader becomes a fake connector CLI
//! script via MIZAN_GITHUB_CLI (the bin's own env override);
//! impact uses the bin's --atlas-json extension with the Python
//! atlas_fixture() graph.
use mizan_atlas_tools::hash::{git_blob_sha, sha256_hex};
use mizan_atlas_tools::json::{parse, Value};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

struct Fixture {
    base: PathBuf,
    root: PathBuf,
}

impl Fixture {
    fn new() -> Fixture {
        let n = SEQ.fetch_add(1, Ordering::SeqCst);
        let base =
            std::env::temp_dir().join(format!("mizan-atlas-diff-test-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let root = base.join("root");
        for (rel, data) in [
            ("crates/v/src/scoring.rs", "score v2\n"),
            ("README.md", "same\n"),
            ("new_local.rs", "only local\n"),
            (".github/workflows/release.yml", "x"),
            ("target/junk", "junk"),
        ] {
            let p = root.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, data).unwrap();
        }
        Fixture { base, root }
    }
    fn run(&self, args: &[&str]) -> (i32, String, String) {
        self.run_env(args, &[])
    }
    fn run_env(&self, args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_atlas_remote_diff"));
        cmd.arg("--root").arg(&self.root).args(args);
        for (k, v) in env {
            cmd.env(k, v);
        }
        let out = cmd.output().unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
    /// Write remote doc outside root, run --no-impact, parse report.
    fn report(&self, remote_doc: &str) -> (i32, Value, String) {
        let path = self.base.join("remote.json");
        std::fs::write(&path, remote_doc).unwrap();
        let (code, stdout, stderr) =
            self.run(&["--no-impact", "--remote-manifest", path.to_str().unwrap()]);
        let report = parse(&stdout)
            .unwrap_or_else(|e| panic!("bad report JSON {}: {stdout} / {stderr}", e.0));
        (code, report, stderr)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.base);
    }
}

fn readback_manifest(files_json: &str) -> String {
    format!(
        r#"{{"schema": "mizan-atlas-remote-manifest/v1",
            "source": "github-connector-tree-read",
            "owner": "o", "repo": "r", "branch": "main",
            "commit_sha": "{}",
            "read_at": "2026-12-20T22:00:00+00:00",
            "readback": {{"complete_tree": true, "head_rechecked": true,
                          "method": "test"}},
            "files": {files_json}}}"#,
        "a".repeat(40)
    )
}

fn remote_doc() -> String {
    readback_manifest(&format!(
        r#"{{"crates/v/src/scoring.rs": {{"git_blob_sha": "{}",
                                          "sha256": "{}", "bytes": 9}},
            "README.md": {{"git_blob_sha": "{}"}},
            "gone_remote.rs": {{"git_blob_sha": "{}"}}}}"#,
        git_blob_sha(b"score v1\n"),
        sha256_hex(b"score v1\n"),
        git_blob_sha(b"same\n"),
        git_blob_sha(b"only remote\n"),
    ))
}

fn local_files_json() -> String {
    format!(
        r#"{{"crates/v/src/scoring.rs": {{"git_blob_sha": "{}"}},
            "README.md": {{"git_blob_sha": "{}"}},
            "new_local.rs": {{"git_blob_sha": "{}"}}}}"#,
        git_blob_sha(b"score v2\n"),
        git_blob_sha(b"same\n"),
        git_blob_sha(b"only local\n"),
    )
}

fn str_list(v: Option<&Value>) -> Vec<String> {
    v.and_then(Value::as_list)
        .map(|a| {
            a.iter()
                .filter_map(|x| x.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}
fn paths_of(v: Option<&Value>) -> Vec<String> {
    v.and_then(Value::as_list)
        .map(|a| {
            a.iter()
                .filter_map(|x| x.get("path").and_then(Value::as_str).map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}
fn count(report: &Value, key: &str) -> Option<i64> {
    match report.get("counts").and_then(|c| c.get(key)) {
        Some(Value::Int(n)) => Some(*n),
        _ => None,
    }
}

#[test]
fn classification_and_counts() {
    let fx = Fixture::new();
    let (_code, report, _err) = fx.report(&remote_doc());
    assert_eq!(
        report.get("verdict").and_then(Value::as_str),
        Some("differs-from-remote-readback")
    );
    assert_eq!(report.get("matches_remote"), Some(&Value::Bool(false)));
    assert_eq!(count(&report, "local_files"), Some(3));
    assert_eq!(count(&report, "remote_files"), Some(3));
    assert_eq!(count(&report, "identical"), Some(1));
    assert_eq!(count(&report, "differing"), Some(1));
    assert_eq!(count(&report, "local_only"), Some(1));
    assert_eq!(count(&report, "remote_only"), Some(1));
    assert_eq!(count(&report, "excluded_local"), Some(2));
    assert_eq!(
        paths_of(report.get("differing")),
        ["crates/v/src/scoring.rs"]
    );
    assert_eq!(paths_of(report.get("local_only")), ["new_local.rs"]);
    assert_eq!(str_list(report.get("remote_only")), ["gone_remote.rs"]);
    let excluded = paths_of(report.get("excluded_local"));
    assert!(
        excluded
            .iter()
            .any(|p| p == ".github/workflows/release.yml"),
        "{excluded:?}"
    );
    assert!(excluded.iter().any(|p| p == "target/"), "{excluded:?}");
}

const ATLAS_FIXTURE: &str = r#"{"nodes": [
  {"id": "f1", "kind": "file", "name": "scoring.rs", "path": "crates/v/src/scoring.rs"},
  {"id": "f2", "kind": "file", "name": "lib.rs", "path": "crates/v/src/lib.rs"},
  {"id": "f3", "kind": "file", "name": "Scoring.lean", "path": "lean/Scoring.lean"},
  {"id": "f4", "kind": "file", "name": "scoring.rs", "path": "crates/other/src/scoring.rs"},
  {"id": "c1", "kind": "proof_card", "name": "scoring.md", "path": "crates/v/proof/src/scoring.md"},
  {"id": "i1", "kind": "fn", "name": "score", "path": "crates/v/src/scoring.rs"}],
 "edges": [
  {"src": "f1", "dst": "i1", "dimension": "D1_structure", "type": "contains"},
  {"src": "f2", "dst": "i1", "dimension": "D3_semantic", "type": "references"},
  {"src": "c1", "dst": "f1", "dimension": "D4_proof", "type": "certifies_segment"},
  {"src": "c1", "dst": "f3", "dimension": "D4_proof", "type": "proof_card_links"}]}"#;

#[test]
fn differing_impact_and_proof_cards() {
    let fx = Fixture::new();
    let remote = fx.base.join("remote.json");
    std::fs::write(&remote, remote_doc()).unwrap();
    let atlas = fx.base.join("atlas.json");
    std::fs::write(&atlas, ATLAS_FIXTURE).unwrap();
    let (_code, stdout, stderr) = fx.run(&[
        "--depth",
        "2",
        "--atlas-json",
        atlas.to_str().unwrap(),
        "--remote-manifest",
        remote.to_str().unwrap(),
    ]);
    let report =
        parse(&stdout).unwrap_or_else(|e| panic!("bad report JSON {}: {stdout} / {stderr}", e.0));
    let differing = report.get("differing").and_then(Value::as_list).unwrap();
    let impact = differing[0].get("impact").unwrap();
    assert_eq!(impact.get("in_atlas"), Some(&Value::Bool(true)));
    assert_eq!(
        str_list(impact.get("impact_files")),
        ["crates/v/src/lib.rs"]
    );
    assert_eq!(
        str_list(impact.get("impact_proof_cards")),
        ["crates/v/proof/src/scoring.md"]
    );
    assert!(!str_list(impact.get("impact_files"))
        .iter()
        .any(|p| p == "crates/other/src/scoring.rs"));
    assert_eq!(
        report
            .get("impact_union")
            .and_then(|u| u.get("proof_card_count")),
        Some(&Value::Int(1))
    );
    let local_only = report.get("local_only").and_then(Value::as_list).unwrap();
    let local_impact = local_only[0].get("impact").unwrap();
    assert_eq!(local_impact.get("in_atlas"), Some(&Value::Bool(false)));
    assert!(
        local_impact
            .get("note")
            .and_then(Value::as_str)
            .unwrap_or("")
            .contains("not zero"),
        "{local_impact:?}"
    );
}

#[test]
fn verified_match() {
    let fx = Fixture::new();
    let (code, report, _err) = fx.report(&readback_manifest(&local_files_json()));
    assert_eq!(code, 0);
    assert_eq!(
        report.get("verdict").and_then(Value::as_str),
        Some("matches-remote-readback")
    );
    assert_eq!(report.get("matches_remote"), Some(&Value::Bool(true)));
    assert_eq!(count(&report, "identical"), Some(3));
}

#[test]
fn unverified_manifest_never_matches() {
    let fx = Fixture::new();
    let files = format!(
        r#"{{"crates/v/src/scoring.rs": "{}", "README.md": "{}",
            "new_local.rs": "{}"}}"#,
        git_blob_sha(b"score v2\n"),
        git_blob_sha(b"same\n"),
        git_blob_sha(b"only local\n"),
    );
    let (_code, report, _err) = fx.report(&format!(r#"{{"files": {files}}}"#));
    assert_eq!(
        report.get("claim_level").and_then(Value::as_str),
        Some("unverified-remote-manifest")
    );
    assert_eq!(
        report.get("verdict").and_then(Value::as_str),
        Some("unknown-unverified-remote-manifest")
    );
    assert_eq!(report.get("matches_remote"), Some(&Value::Null));
    assert!(!str_list(report.get("evidence_reasons")).is_empty());
    // Partial readback attestation also downgrades.
    let doc2 =
        readback_manifest(&files).replace("\"head_rechecked\": true", "\"head_rechecked\": false");
    let (_code, report2, _err) = fx.report(&doc2);
    assert_eq!(report2.get("matches_remote"), Some(&Value::Null));
    assert!(
        str_list(report2.get("evidence_reasons"))
            .iter()
            .any(|r| r.contains("head")),
        "{report2:?}"
    );
}

#[test]
fn structural_defects_raise() {
    let fx = Fixture::new();
    for bad in [
        format!(r#"{{"files": {{"../escape": "{}"}}}}"#, "a".repeat(40)),
        format!(r#"{{"files": {{"/abs": "{}"}}}}"#, "a".repeat(40)),
        r#"{"files": {"a.rs": "not-a-hash"}}"#.to_string(),
        format!(
            r#"{{"files": {{"a.rs": {{"git_blob_sha": "{}"}}}}}}"#,
            "A".repeat(40)
        ),
        r#"{"files": []}"#.to_string(),
        r#""not an object""#.to_string(),
    ] {
        let path = fx.base.join("remote.json");
        std::fs::write(&path, &bad).unwrap();
        let (code, _stdout, stderr) =
            fx.run(&["--no-impact", "--remote-manifest", path.to_str().unwrap()]);
        assert_eq!(code, 2, "bad={bad} stderr={stderr}");
        assert!(stderr.contains("STOP"), "bad={bad} stderr={stderr}");
    }
}

#[test]
fn inconsistent_hash_evidence_raises() {
    let fx = Fixture::new();
    let doc = readback_manifest(&format!(
        r#"{{"README.md": {{"git_blob_sha": "{}", "sha256": "{}"}}}}"#,
        git_blob_sha(b"same\n"),
        sha256_hex(b"different\n"),
    ));
    let path = fx.base.join("remote.json");
    std::fs::write(&path, doc).unwrap();
    let (code, _stdout, stderr) =
        fx.run(&["--no-impact", "--remote-manifest", path.to_str().unwrap()]);
    assert_eq!(code, 2, "stderr={stderr}");
}

#[test]
fn symlink_refused() {
    let fx = Fixture::new();
    #[cfg(unix)]
    std::os::unix::fs::symlink(
        fx.root.join("crates/v/src/scoring.rs"),
        fx.root.join("link.rs"),
    )
    .unwrap();
    let path = fx.base.join("remote.json");
    std::fs::write(&path, readback_manifest(&local_files_json())).unwrap();
    let (code, _stdout, stderr) =
        fx.run(&["--no-impact", "--remote-manifest", path.to_str().unwrap()]);
    assert_eq!(code, 2, "stderr={stderr}");
}

#[test]
fn fetch_traversal_and_moved_head() {
    let fx = Fixture::new();
    // Fake connector CLI: heads sequence from a counter file.
    let make_cli = |name: &str, heads: &[&str]| -> PathBuf {
        let counter = fx.base.join(format!("{name}.count"));
        let script = fx.base.join(name);
        let heads_py = heads
            .iter()
            .map(|h| format!("{h:?}"))
            .collect::<Vec<_>>()
            .join(", ");
        std::fs::write(
            &script,
            format!(
                r#"#!/usr/bin/env python3
import json, sys
args = sys.argv[1:]
tool = args[args.index("--name") + 1]
arguments = json.loads(args[args.index("--arguments-json") + 1])
heads = [{heads_py}]
tree = {{
    "": [{{"type": "dir", "path": "crates"}},
         {{"type": "file", "path": "README.md", "sha": "{readme}"}}],
    "crates": [{{"type": "file", "path": "crates/a.rs", "sha": "{a}"}}],
}}
if tool == "list_commits":
    try:
        n = int(open({counter:?}).read())
    except Exception:
        n = 0
    open({counter:?}, "w").write(str(n + 1))
    result = [{{"sha": heads[n]}}]
else:
    assert arguments["ref"] == heads[0], arguments
    result = tree[arguments["path"]]
print(json.dumps({{"ok": True, "result": {{"content": [
    {{"type": "text", "text": json.dumps(result)}}]}}}}))
"#,
                readme = git_blob_sha(b"same\n"),
                a = git_blob_sha(b"a\n"),
                counter = counter.to_str().unwrap(),
            ),
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        script
    };

    // Steady head: traversal succeeds; written manifest is a
    // verified remote-readback with exactly the two files.
    let cli = make_cli("fake_github_ok", &[&"b".repeat(40), &"b".repeat(40)]);
    let written = fx.base.join("fetched.json");
    let (_code, _stdout, stderr) = fx.run_env(
        &[
            "--no-impact",
            "--fetch-remote",
            "--owner",
            "o",
            "--repo",
            "r",
            "--branch",
            "main",
            "--write-remote-manifest",
            written.to_str().unwrap(),
        ],
        &[("MIZAN_GITHUB_CLI", cli.to_str().unwrap())],
    );
    let doc = parse(&std::fs::read_to_string(&written).unwrap())
        .unwrap_or_else(|e| panic!("no fetched manifest {}: {stderr}", e.0));
    let mut files: Vec<&str> = doc
        .get("files")
        .and_then(Value::as_obj)
        .unwrap()
        .iter()
        .map(|(k, _)| k.as_str())
        .collect();
    files.sort();
    assert_eq!(files, ["README.md", "crates/a.rs"]);
    // Feeding it back classifies as remote-readback (not unknown).
    let (_code, report, _err) = fx.report(&std::fs::read_to_string(&written).unwrap());
    assert_eq!(
        report.get("claim_level").and_then(Value::as_str),
        Some("remote-readback")
    );

    // Moved head: traversal refuses.
    let cli = make_cli("fake_github_moved", &[&"b".repeat(40), &"c".repeat(40)]);
    let (code, _stdout, stderr) = fx.run_env(
        &[
            "--no-impact",
            "--fetch-remote",
            "--owner",
            "o",
            "--repo",
            "r",
            "--branch",
            "main",
        ],
        &[("MIZAN_GITHUB_CLI", cli.to_str().unwrap())],
    );
    assert_eq!(code, 2, "stderr={stderr}");
    assert!(stderr.contains("moved"), "stderr={stderr}");
}

#[test]
fn cli_exit_codes() {
    let fx = Fixture::new();
    // Manifest file inside root is itself a local-only file, so a
    // verified difference (3), and --require-match fails (1).
    let files = format!(
        r#"{{"crates/v/src/scoring.rs": "{}", "README.md": "{}",
            "new_local.rs": "{}"}}"#,
        git_blob_sha(b"score v2\n"),
        git_blob_sha(b"same\n"),
        git_blob_sha(b"only local\n"),
    );
    let path = fx.root.join("remote.json");
    std::fs::write(&path, readback_manifest(&files)).unwrap();
    let (code, _o, _e) = fx.run(&["--no-impact", "--remote-manifest", path.to_str().unwrap()]);
    assert_eq!(code, 3);
    let (code, _o, _e) = fx.run(&[
        "--no-impact",
        "--remote-manifest",
        path.to_str().unwrap(),
        "--require-match",
    ]);
    assert_eq!(code, 1);
    let (code, _o, _e) = fx.run(&["--no-impact"]);
    assert_eq!(code, 2);
}
