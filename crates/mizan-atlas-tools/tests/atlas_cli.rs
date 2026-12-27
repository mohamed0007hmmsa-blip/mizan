//! CLI regression tests for the code_atlas binary wiring
//! (worker-a all-Rust finish, 2026-12-26). These pin the exact
//! Python `main()` semantics the differential harness found
//! broken: integer options must reach the modes, `--fuzz-limit`
//! defaults to 1, query+`--write` prints the bare report (not
//! query JSON), bare `--no-write` still prints the report, and
//! `--write-baseline` reports the real file count.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("atlas-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let write = |rel: &str, text: &str| {
        let p = root.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    };
    write(
        "Cargo.toml",
        "[workspace]\nmembers=[\"crates/engine-core\",\"crates/engine-verify\"]\n\
         [workspace.dependencies]\nengine-core={path=\"crates/engine-core\"}\n",
    );
    write(
        "crates/engine-core/Cargo.toml",
        "[package]\nname=\"engine-core\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
    );
    write(
        "crates/engine-verify/Cargo.toml",
        "[package]\nname=\"engine-verify\"\nversion=\"0.1.0\"\nedition=\"2021\"\n\
         [dependencies]\nengine-core={workspace=true}\n",
    );
    write(
        "crates/engine-core/src/lib.rs",
        "pub fn score_answer(x: i64) -> i64 { x + 1 }\n",
    );
    write("crates/engine-verify/src/lib.rs", "pub mod scoring;\n");
    write(
        "crates/engine-verify/src/scoring.rs",
        "use engine_core::score_answer;\n\
         pub fn verdict(x: i64) -> i64 { score_answer(x) }\n",
    );
    write(
        "crates/engine-verify/proof/src/scoring.md",
        "# scoring card\nLean: `Scoring.lean`\n",
    );
    write(
        "lean/Scoring.lean",
        "theorem verdict_exact : True := trivial\n",
    );
    write(
        "code-atlas.toml",
        "name=\"fixture\"\nrust=[\"crates/**/*.rs\"]\nlean=[\"lean/*.lean\"]\n\
         proof_cards=[\"crates/**/proof/**/*.md\"]\n\
         crate_order=[\"engine-core\",\"engine-verify\"]\n\
         require_proof_cards=true\nproof_links=\"cards\"\n\
         proof_card_segment=\"path\"\n",
    );
    root
}

fn run(root: &Path, extra: &[&str]) -> Output {
    let out = root.join("out");
    Command::new(env!("CARGO_BIN_EXE_code_atlas"))
        .args([
            "--root",
            root.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
        ])
        .args(extra)
        .output()
        .unwrap()
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

#[test]
fn depth_option_reaches_impact() {
    let root = fixture("depth");
    let o = run(
        &root,
        &["--no-cache", "--impact", "score_answer", "--depth", "0"],
    );
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let s = stdout(&o);
    assert!(s.contains("\"depth\": 0"), "{s}");
    let o = run(
        &root,
        &["--no-cache", "--impact", "score_answer", "--depth", "1"],
    );
    assert!(stdout(&o).contains("\"depth\": 1"));
}

#[test]
fn top_option_reaches_similar() {
    let root = fixture("top");
    let o = run(
        &root,
        &[
            "--no-cache",
            "--similar",
            "crates/engine-verify/src/scoring.rs",
            "--top",
            "1",
        ],
    );
    assert!(o.status.success());
    assert_eq!(stdout(&o).matches("\"similarity\"").count(), 1);
}

#[test]
fn fuzz_limit_zero_is_rejected() {
    let root = fixture("fuzzlimit");
    let o = run(&root, &["--no-cache", "--run-fuzz", "--fuzz-limit", "0"]);
    assert!(!o.status.success());
    assert!(
        String::from_utf8_lossy(&o.stderr).contains("fuzz limit >= 1"),
        "{}",
        String::from_utf8_lossy(&o.stderr)
    );
}

#[test]
fn bare_no_write_prints_report_without_writing() {
    let root = fixture("nowrite");
    let o = run(&root, &["--no-cache", "--no-write"]);
    assert!(o.status.success());
    let s = stdout(&o);
    assert!(s.contains("\"schema_version\": 9"), "{s}");
    assert!(s.contains("deviation:"), "{s}");
    assert!(!root.join("out/atlas.json").exists());
}

#[test]
fn query_plus_write_prints_bare_report_and_writes() {
    let root = fixture("querywrite");
    let o = run(&root, &["--no-cache", "--audit", "--write"]);
    assert!(o.status.success());
    let s = stdout(&o);
    assert!(s.contains("\"schema_version\": 9"), "{s}");
    assert!(!s.contains("\"security_audit\":"), "{s}");
    assert!(root.join("out/atlas.json").exists());
    assert!(root.join("out/summary.json").exists());
}

#[test]
fn write_baseline_reports_real_file_count() {
    let root = fixture("baseline");
    let base = root.join("base.json");
    let o = run(
        &root,
        &["--no-cache", "--write-baseline", base.to_str().unwrap()],
    );
    assert!(o.status.success());
    let s = stdout(&o);
    // 3 rust + 1 lean = 4 hashed files (cards are not hashed).
    assert!(s.contains("\"files\": 4"), "{s}");
    assert!(base.exists());
}
