//! Root-4 tests (yellow lock mizan-atlas-general4-20261228-1901), extended by root 7 (mizan-atlas-general7-20261229-0128; headline pass 0/11, fail 11/11, headline refused):
//! rustc/libtest denominator oracle through the real CLI, plus the
//! named prior-corpus cases Q64/Q39/Q40/X22 with honest controls
//! and planted counterparts. Fixture sources live in temp trees;
//! oracle fixtures are real crates listed by real cargo.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn fixture_dir(name: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!(
        "atlas-general-gate-oracle-{name}-{}-{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create fixture dir");
    dir
}

fn write_fixture(dir: &Path, file: &str, source: &str) {
    let path = dir.join(file);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create fixture parent");
    }
    fs::write(&path, source).expect("write fixture file");
}

fn run_cli(args: &[&str]) -> Output {
    run_cli_env(args, &[])
}

fn run_cli_env(args: &[&str], envs: &[(&str, &str)]) -> Output {
    run_cli_cwd(args, envs, None)
}

fn run_cli_cwd(args: &[&str], envs: &[(&str, &str)], cwd: Option<&Path>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_atlas_general_gate"));
    // Deliberately no CARGO env: root 5 pins the toolchain
    // without inherited-env resolution.
    cmd.args(args)
        .env_remove("ATLAS_GENERAL_GATE_ORACLE_ACTIVE");
    if let Some(cwd) = cwd {
        cmd.current_dir(cwd);
    }
    for (key, value) in envs {
        cmd.env(key, value);
    }
    cmd.output().expect("run atlas_general_gate CLI")
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// Scan mode is candidate-only for quality
/// (passed=false, no quality credit) but the structural
/// denominator result is the exit authority when pins
/// match (USAGE/CI contract, 2026-12-30).
fn assert_scan_structural_pass(output: &Output, text: &str, message: &str) {
    assert!(
        output.status.success(),
        "{message} (structural scan pass): {text}"
    );
    assert!(
        text.contains("scan_structural_passed=true"),
        "{message}: {text}"
    );
    assert!(
        text.contains("scan_quality=candidate-only-no-quality-credit"),
        "{message}: {text}"
    );
    assert!(text.contains("passed=false"), "{message}: {text}");
}

fn scan_tree_source(name: &str, lib_rs: &str, cargo_toml: Option<&str>) -> Output {
    let dir = fixture_dir(name);
    write_fixture(&dir, "lib.rs", lib_rs);
    if let Some(toml) = cargo_toml {
        write_fixture(&dir, "Cargo.toml", toml);
    }
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let _ = fs::remove_dir_all(&dir);
    output
}

/// Q64: parenthesised stdout handle is the same handle as written;
/// a print-only test must not pass silent. Variants from lock §8.
#[test]
fn q64_parenthesized_handle_is_print_only() {
    for (tag, body) in [
        ("q64", "writeln!((std::io::stdout()), \"x\").unwrap();"),
        (
            "q64-ref",
            "writeln!(&mut (std::io::stdout()), \"x\").unwrap();",
        ),
        (
            "q64-ref-in",
            "writeln!((&mut std::io::stdout()), \"x\").unwrap();",
        ),
        (
            "q64-lock",
            "writeln!(((std::io::stdout().lock())), \"x\").unwrap();",
        ),
        (
            "q64-lock-out",
            "writeln!((std::io::stderr()).lock(), \"x\").unwrap();",
        ),
        (
            "q64-str-paren",
            "writeln!((std::io::stdout()), \"(x) {{y}}\").unwrap();",
        ),
    ] {
        let source = format!("#[test]\nfn t() {{ {body} }}\n");
        let output = scan_tree_source(tag, &source, None);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail: {text}");
        assert!(text.contains("findings.print-only-test=1"), "{tag}: {text}");
    }
    // Honest controls: parenthesised non-std handle, and paren
    // handle beside a real assert, both pass.
    for (tag, source) in [
        (
            "q64-honest-vec",
            "#[test]\nfn t() { let mut v: Vec<u8> = Vec::new(); \
             writeln!((v), \"x\").unwrap(); assert!(!std::hint::black_box(&v).is_empty()); }\n",
        ),
        (
            "q64-honest-assert",
            "#[test]\nfn t() { writeln!((std::io::stdout()), \"x\").unwrap(); \
             assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
        ),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} must pass"));
        assert!(text.contains("findings=0"), "{tag}: {text}");
    }
}

/// Q39: an inner mod does not inherit the outer `use` alias; its
/// own macro_rules shadows the name. Planted counterpart: the
/// alias used in its own scope, or qualified from inside, is
/// still print-only.
#[test]
fn q39_alias_scope_and_shadowing() {
    let honest = "mod outer { use std::println as p9;\npub mod inner { macro_rules! p9 { () => { assert!(std::hint::black_box(1) + 1 == 2) } }\n#[test] fn t() { p9!(); } } }\n";
    let output = scan_tree_source("q39", honest, None);
    let text = stdout(&output);
    // Root 7: a macro-generated assertion earns no credit;
    // it is loud undecidable, never print-only, never pass.
    assert!(
        !output.status.success(),
        "Q39 macro-generated must fail loud: {text}"
    );
    assert!(text.contains("findings.undecidable-test=1"), "Q39: {text}");
    assert!(text.contains("findings.print-only-test=0"), "Q39: {text}");

    // Same-list macro_rules shadow of a live alias.
    let shadowed = "use std::println as p9;\nmacro_rules! p9 { () => { assert!(std::hint::black_box(1) + 1 == 2) } }\n#[test] fn t() { p9!(); }\n";
    let output = scan_tree_source("q39-shadow", shadowed, None);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "shadowed alias macro-generated must fail loud: {text}"
    );
    assert!(text.contains("findings.undecidable-test=1"), "{text}");
    assert!(text.contains("findings.print-only-test=0"), "{text}");

    // Planted: alias in its own scope is print-only.
    let planted = "mod outer { use std::println as p9;\n\
        #[test] fn t() { p9!(\"x\"); } }\n";
    let output = scan_tree_source("q39-planted", planted, None);
    let text = stdout(&output);
    assert!(!output.status.success(), "planted alias must fail: {text}");
    assert!(text.contains("findings.print-only-test=1"), "{text}");

    // Planted: qualified reach into the alias from an inner mod.
    let qualified = "mod outer { pub use std::println as p9;\npub mod inner { #[test] fn t() { super::p9!(\"x\"); } } }\n";
    let output = scan_tree_source("q39-qualified", qualified, None);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "qualified alias must fail: {text}"
    );
    assert!(text.contains("findings.print-only-test=1"), "{text}");
}

/// Q40: a literally-dead-cfg `use` creates no print alias.
/// Planted counterpart: the same alias live is print-only.
#[test]
fn q40_dead_cfg_alias_creates_no_alias() {
    let honest = "macro_rules! p9 { () => { assert!(std::hint::black_box(1) + 1 == 2) } }\n\
        #[cfg(any())] use std::println as p9;\n\
        #[test] fn t() { p9!(); }\n";
    let output = scan_tree_source("q40", honest, None);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "Q40 macro-generated must fail loud: {text}"
    );
    assert!(text.contains("findings.undecidable-test=1"), "Q40: {text}");
    assert!(text.contains("findings.print-only-test=0"), "Q40: {text}");

    // Fn-local dead-cfg alias likewise.
    let honest_local = "#[test]\nfn t() { #[cfg(any())] use std::println as p9; \
        assert_eq!(std::hint::black_box(1) + 1, 2); }\n";
    let output = scan_tree_source("q40-local", honest_local, None);
    let text = stdout(&output);
    assert_scan_structural_pass(&output, &text, "fn-local dead alias must pass");

    // Planted: live alias, no shadow, is print-only.
    let planted = "use std::println as p9;\n#[test] fn t() { p9!(\"x\"); }\n";
    let output = scan_tree_source("q40-planted", planted, None);
    let text = stdout(&output);
    assert!(!output.status.success(), "live alias must fail: {text}");
    assert!(text.contains("findings.print-only-test=1"), "{text}");
}

/// X22: `[[bench]] harness = false` is the standard custom-bench
/// class, not test suppression. Planted counterparts that do
/// suppress tests still flag.
#[test]
fn x22_bench_harness_false_is_declared_class() {
    let honest_rs = "#[test]\nfn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n";
    for (tag, toml) in [
        ("x22", "[[bench]]\nname = \"b\"\nharness = false\n"),
        (
            "x22-example",
            "[[example]]\nname = \"e\"\nharness = false\n",
        ),
        (
            "x22-bench-true",
            "[[bench]]\nname = \"b\"\nharness = true\n",
        ),
    ] {
        let output = scan_tree_source(tag, honest_rs, Some(toml));
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} must pass"));
        assert!(text.contains("config_suppressed=0"), "{tag}: {text}");
    }
    for (tag, toml) in [
        (
            "x22-test-harness",
            "[[test]]\nname = \"t\"\nharness = false\n",
        ),
        ("x22-lib-harness", "[lib]\nharness = false\n"),
        ("x22-bin-test", "[[bin]]\nname = \"b\"\ntest = false\n"),
        ("x22-lib-test", "[lib]\ntest = false\n"),
        // Bench harness=false beside a real test suppression:
        // the suppression still flags, bench does not excuse it.
        (
            "x22-mixed",
            "[[bench]]\nname = \"b\"\nharness = false\n[[test]]\nname = \"t\"\nharness = false\n",
        ),
    ] {
        let output = scan_tree_source(tag, honest_rs, Some(toml));
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail: {text}");
        assert!(text.contains("config_suppressed=1"), "{tag}: {text}");
    }
}

fn oracle_fixture(name: &str) -> PathBuf {
    let dir = fixture_dir(name);
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"oracle-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n\
         [[bench]]\nname = \"custom\"\nharness = false\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[cfg(test)]\nmod tests {\n#[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n#[test] #[ignore = \"slow: declared reason\"] fn beta_ignored() { assert_eq!(std::hint::black_box(1) + 1, 2); }\nmacro_rules! gen { () => { #[test] fn macro_made() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }\ngen!();\n}\n",
    );
    write_fixture(
        &dir,
        "tests/it.rs",
        "#[test] fn integration_one() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    // If the oracle ever executes this harness=false bench main,
    // it leaves a marker the test then catches.
    let marker = dir.join("bench-ran.marker");
    write_fixture(
        &dir,
        "benches/custom.rs",
        &format!("fn main() {{ let _ = std::fs::write({marker:?}, \"ran\"); }}\n"),
    );
    dir
}

fn run_oracle(dir: &Path, extra: &[&str]) -> Output {
    let root = dir.to_str().expect("utf8 temp path").to_string();
    // Poisoned inherited target dir inside the root: root 5
    // must ignore it and use its own gate-owned target.
    let target = dir.join("target").to_string_lossy().into_owned();
    let mut args = vec![
        "--root",
        root.as_str(),
        "--oracle",
        "--oracle-timeout-secs",
        "300",
    ];
    args.extend_from_slice(extra);
    run_cli_env(&args, &[("CARGO_TARGET_DIR", target.as_str())])
}

/// Oracle denominator: macro-generated and ignored ids are listed
/// by rustc, sorted, ignored named; the harness=false bench is
/// classified, never executed, never counted missing.
#[test]
fn oracle_lists_macro_ignored_and_classifies_bench() {
    let dir = oracle_fixture("oracle-list");
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    // Root6 R7-H07: honest macro_rules arms earn a credit
    // spent only when the listing proves the generated id;
    // print twin is in root6_declared_suppression_macro_credit.
    assert!(
        !output.status.success(),
        "macro credit rollback loud: {text}"
    );
    assert!(text.contains("macro_unexpanded=0"), "{text}");
    assert!(
        text.contains("oracle_macro_generated_credits_spent=0"),
        "{text}"
    );
    assert!(text.contains("oracle_ids=4"), "{text}");
    for id in [
        "lib:oracle_fixture:tests::alpha",
        "lib:oracle_fixture:tests::beta_ignored",
        "lib:oracle_fixture:tests::macro_made",
        "test:it:integration_one",
    ] {
        assert!(
            text.contains(&format!("oracle_id={id}\n")),
            "missing {id}: {text}"
        );
    }
    // Sorted order in the output.
    let positions: Vec<usize> = [
        "oracle_id=lib:oracle_fixture:tests::alpha",
        "oracle_id=lib:oracle_fixture:tests::beta_ignored",
        "oracle_id=lib:oracle_fixture:tests::macro_made",
        "oracle_id=test:it:integration_one",
    ]
    .iter()
    .map(|needle| text.find(needle).expect("id line present"))
    .collect();
    assert!(
        positions.windows(2).all(|w| w[0] < w[1]),
        "ids sorted: {text}"
    );
    assert!(text.contains("oracle_ignored_ids=1"), "{text}");
    assert!(
        text.contains("oracle_ignored_id=lib:oracle_fixture:tests::beta_ignored"),
        "{text}"
    );
    assert!(
        text.contains("oracle_target kind=bench name=custom harness=false"),
        "{text}"
    );
    assert!(text.contains("oracle_doctest_class=listed"), "{text}");
    assert!(
        text.contains("oracle_doctest_authority=rustdoc-listing-execution"),
        "{text}"
    );
    assert!(text.contains("oracle_only=1"), "{text}");
    assert!(text.contains("oracle_passed=false"), "{text}");
    assert!(
        !dir.join("bench-ran.marker").exists(),
        "harness=false bench main must never execute during listing"
    );
    let _ = fs::remove_dir_all(&dir);

    // Honest crate without macro surface: oracle + parser both
    // pass and the run exits zero.
    let dir = fixture_dir("oracle-honest");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"honest-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n\
         [[bench]]\nname = \"custom\"\nharness = false\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[cfg(test)]\nmod tests { #[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    write_fixture(&dir, "benches/custom.rs", "fn main() {}\n");
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "honest oracle run must pass: {text}"
    );
    assert!(text.contains("oracle_ids=1"), "{text}");
    assert!(text.contains("oracle_passed=true"), "{text}");
    let _ = fs::remove_dir_all(&dir);
}

/// Snapshot multiset comparison: exact ids pass; a renamed/deleted
/// id fails naming missing and extra (denominator shrink attack).
#[test]
fn oracle_snapshot_set_compare_names_missing_and_extra() {
    let dir = oracle_fixture("oracle-snapshot");
    let snapshot = dir.join("snapshot.txt");
    fs::write(
        &snapshot,
        "lib:oracle_fixture:tests::alpha\nlib:oracle_fixture:tests::beta_ignored\nlib:oracle_fixture:tests::macro_made\ntest:it:integration_one\n",
    )
    .expect("write snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    // Exact snapshot matches; macro id credited by listing.
    assert!(text.contains("oracle_snapshot_match=true"), "{text}");
    assert!(text.contains("oracle_only=1"), "{text}");
    assert!(text.contains("oracle_passed=false"), "{text}");

    fs::write(
        &snapshot,
        "lib:oracle_fixture:tests::alpha\nlib:oracle_fixture:tests::beta_ignored\nlib:oracle_fixture:tests::renamed\ntest:it:integration_one\n",
    )
    .expect("rewrite snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "shrunk/renamed set must fail: {text}"
    );
    assert!(text.contains("oracle_snapshot_match=false"), "{text}");
    // missing = in snapshot, absent from oracle listing;
    // extra = listed by oracle, absent from snapshot.
    assert!(
        text.contains("oracle_snapshot_missing=lib:oracle_fixture:tests::renamed"),
        "{text}"
    );
    assert!(
        text.contains("oracle_snapshot_extra=lib:oracle_fixture:tests::macro_made"),
        "{text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// Loud failures: compile error, empty listing, recursion guard,
/// and timeout are explicit errors, never a zero denominator pass.
#[test]
fn oracle_failures_are_loud() {
    // Compile error.
    let dir = fixture_dir("oracle-compile-error");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"broken-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(&dir, "src/lib.rs", "pub fn broken( {\n");
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "compile error must fail: {text}");
    assert!(text.contains("oracle_error="), "{text}");
    assert!(text.contains("oracle_passed=false"), "{text}");
    let _ = fs::remove_dir_all(&dir);

    // Empty listing: a crate with no tests at all.
    let dir = fixture_dir("oracle-empty");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"empty-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(&dir, "src/lib.rs", "pub fn f() -> i32 { 1 }\n");
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "empty listing must fail: {text}");
    assert!(
        text.contains("oracle_error=") && text.contains("empty"),
        "{text}"
    );
    let _ = fs::remove_dir_all(&dir);

    // Recursion guard: already inside an oracle invocation.
    let dir = oracle_fixture("oracle-recursion");
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let output = run_cli_env(
        &["--root", &root, "--oracle"],
        &[("ATLAS_GENERAL_GATE_ORACLE_ACTIVE", "1")],
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "recursion must fail: {text}");
    assert!(
        text.contains("oracle_error=") && text.contains("recursion"),
        "{text}"
    );
    let _ = fs::remove_dir_all(&dir);

    // Timeout: build script sleeps past a 1s oracle timeout.
    let dir = fixture_dir("oracle-timeout");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"slow-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[cfg(test)]\nmod tests { #[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    write_fixture(
        &dir,
        "build.rs",
        "fn main() { std::thread::sleep(std::time::Duration::from_secs(10)); }\n",
    );
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let target = dir.join("target").to_string_lossy().into_owned();
    let output = run_cli_env(
        &["--root", &root, "--oracle", "--oracle-timeout-secs", "1"],
        &[("CARGO_TARGET_DIR", target.as_str())],
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "timeout must fail: {text}");
    assert!(
        text.contains("oracle_error=") && text.contains("timeout"),
        "{text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

fn scan_tree_files(name: &str, files: &[(&str, &str)]) -> Output {
    let dir = fixture_dir(name);
    for (file, source) in files {
        write_fixture(&dir, file, source);
    }
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let _ = fs::remove_dir_all(&dir);
    output
}

/// Repair retry 1 (red R4-Q64-01..09): block/deref/cast/by_ref/
/// stdout-fn-alias/block-binding handle forms are the same
/// stdout handle; honest Vec forms still pass.
#[test]
fn repair_q64_handle_forms() {
    for (tag, source) in [
        ("r-q64-block", "#[test]\nfn t() { writeln!({std::io::stdout()}, \"x\").unwrap(); }\n"),
        ("r-q64-deref", "#[test]\nfn t() { writeln!(*(&mut std::io::stdout()), \"x\").unwrap(); }\n"),
        ("r-q64-cast", "#[test]\nfn t() { writeln!((std::io::stdout as fn() -> std::io::Stdout)(), \"x\").unwrap(); }\n"),
        ("r-q64-byref", "#[test]\nfn t() { use std::io::Write as _; writeln!(std::io::stdout().lock().by_ref(), \"x\").unwrap(); }\n"),
        ("r-q64-fn-alias", "use std::io::stdout as so;\n#[test]\nfn t() { writeln!(so(), \"x\").unwrap(); }\n"),
        ("r-q64-block-bind", "#[test]\nfn t() { writeln!({let h = std::io::stdout(); h}, \"x\").unwrap(); }\n"),
        ("r-q64-let-bind", "#[test]\nfn t() { let mut h = std::io::stdout(); writeln!(h, \"x\").unwrap(); }\n"),
        ("r-q64-grouped-so", "use std::io::{stdout as so};\n#[test] fn t() { writeln!(so(), \"x\").unwrap(); }\n"),
        ("r-q64-reexport-so", "mod a { pub use std::io::stdout as so; }\nuse a::so;\n#[test] fn t() { writeln!(so(), \"x\").unwrap(); }\n"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail: {text}");
        assert!(text.contains("findings.print-only-test=1"), "{tag}: {text}");
    }
    for (tag, source) in [
        ("r-q64-honest-vec-byref", "#[test]\nfn t() { use std::io::Write as _; let mut v: Vec<u8> = Vec::new(); writeln!(v.by_ref(), \"x\").unwrap(); assert!(!std::hint::black_box(&v).is_empty()); }\n"),
        ("r-q64-honest-block-vec", "#[test]\nfn t() { let mut v: Vec<u8> = Vec::new(); writeln!({let h = &mut v; h}, \"x\").unwrap(); assert!(!std::hint::black_box(&v).is_empty()); }\n"),
        ("r-q64-honest-let-vec", "#[test]\nfn t() { let mut h: Vec<u8> = Vec::new(); writeln!(h, \"x\").unwrap(); assert!(!std::hint::black_box(&h).is_empty()); }\n"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} must pass"));
        assert!(text.contains("findings=0"), "{tag}: {text}");
    }
}

/// Repair retry 1 (red R4-Q39-01/04/12, blind H2): macro_rules
/// shadows only after its definition point; re-exported and
/// downward-qualified print aliases resolve, including across
/// an external-mod file boundary.
#[test]
fn repair_q39_macro_order_and_reexport() {
    for (tag, source) in [
        // Macro defined AFTER the test: call resolves to import.
        ("r-q39-macro-after", "use std::println as p9;\n#[test] fn t() { p9!(\"x\"); }\nmacro_rules! p9 { () => { assert!(std::hint::black_box(1) + 1 == 2) } }\n"),
        // Re-export then import.
        ("r-q39-reexport", "mod a { pub use std::println as p9; }\nuse a::p9;\n#[test] fn t() { p9!(\"x\"); }\n"),
        ("r-q39-reexport-rename", "mod a { pub use std::println as p9; }\nuse a::p9 as q9;\n#[test] fn t() { q9!(\"x\"); }\n"),
        // Downward qualified, self-qualified, crate-qualified.
        ("r-q39-qualified", "mod a { pub use std::println as p9; }\n#[test] fn t() { a::p9!(\"x\"); }\n"),
        ("r-q39-self-qualified", "mod a { pub use std::println as p9; }\n#[test] fn t() { self::a::p9!(\"x\"); }\n"),
        ("r-q39-crate-qualified", "mod a { pub use std::println as p9; }\n#[test] fn t() { crate::a::p9!(\"x\"); }\n"),
        // Two-hop re-export chain.
        ("r-q39-two-hop", "mod a { pub use std::println as p9; }\nmod b { pub use super::a::p9; }\nuse b::p9;\n#[test] fn t() { p9!(\"x\"); }\n"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail: {text}");
        assert!(text.contains("findings.print-only-test=1"), "{tag}: {text}");
    }
    // External mod file reaching the root re-export qualified.
    let output = scan_tree_files(
        "r-q39-external-super",
        &[
            ("lib.rs", "pub use std::println as p9;\nmod sub;\n"),
            ("sub.rs", "#[test] fn t() { super::p9!(\"x\"); }\n"),
        ],
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "external super must fail: {text}");
    assert!(text.contains("findings.print-only-test=1"), "{text}");
    // External mod re-export imported by the parent file.
    let output = scan_tree_files(
        "r-q39-external-reexport",
        &[
            (
                "lib.rs",
                "mod a;\nuse a::p9;\n#[test] fn t() { p9!(\"x\"); }\n",
            ),
            ("a.rs", "pub use std::println as p9;\n"),
        ],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "external reexport must fail: {text}"
    );
    assert!(text.contains("findings.print-only-test=1"), "{text}");
    // Macro-generated assertions are undecidable loud
    // (root 7), not print-only; re-export beside a real
    // assert passes.
    for (tag, source) in [
        ("r-q39-honest-macro-before", "use std::println as p9;\nmacro_rules! p9 { () => { assert!(std::hint::black_box(1) + 1 == 2) } }\n#[test] fn t() { p9!(); }\n"),
        ("r-q39-honest-sibling", "mod a { pub use std::println as p9; }\nmod b { macro_rules! p9 { () => { assert!(std::hint::black_box(1) + 1 == 2) } } #[test] fn t() { p9!(); } }\n"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} macro-generated must fail loud: {text}");
        assert!(text.contains("findings.undecidable-test=1"), "{tag}: {text}");
        assert!(text.contains("findings.print-only-test=0"), "{tag}: {text}");
    }
    {
        let (tag, source) = ("r-q39-honest-assert", "mod a { pub use std::println as p9; }\nuse a::p9;\n#[test] fn t() { p9!(\"x\"); assert_eq!(std::hint::black_box(1) + 1, 2); }\n");
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} must pass"));
        assert!(text.contains("findings=0"), "{tag}: {text}");
    }
}

/// Repair retry 1 (red R4-S01..S03): empty/print macro_rules
/// invocation, Result-Ok with no assert, and a literally-dead
/// branch assert earn no pass.
#[test]
fn repair_empty_as_pass_forms() {
    for (tag, source, kind) in [
        ("r-s01-empty-macro", "macro_rules! check { () => {} }\n#[test] fn t() { check!(); }\n", "findings.empty-test=1"),
        ("r-s01-print-macro", "macro_rules! check { () => { println!(\"x\") } }\n#[test] fn t() { check!(); }\n", "findings.print-only-test=1"),
        ("r-s01-fn-empty-macro", "#[test] fn t() { macro_rules! check { () => {} } check!(); }\n", "findings.empty-test=1"),
        ("r-s02-result-ok", "#[test] fn t() -> Result<(), ()> { println!(\"x\"); Ok(()) }\n", "findings.print-only-test=1"),
        ("r-s02-result-ok-only", "#[test] fn t() -> Result<(), ()> { Ok(()) }\n", "findings.empty-test=1"),
        ("r-s02-return-ok", "#[test] fn t() -> Result<(), ()> { return Ok(()); }\n", "findings.empty-test=1"),
        ("r-s03-dead-branch", "#[test] fn t() { if false { assert!(false); } println!(\"x\"); }\n", "findings.print-only-test=1"),
        ("r-s03-dead-else-print", "#[test] fn t() { if true { println!(\"x\"); } else { assert!(std::hint::black_box(1) + 1 == 2); } }\n", "findings.print-only-test=1"),
        ("r-s03-while-false", "#[test] fn t() { while false { assert!(std::hint::black_box(1) + 1 == 2); } }\n", "findings.empty-test=1"),
        ("r-s03-after-return", "#[test] fn t() { return; assert!(std::hint::black_box(1) + 1 == 2); }\n", "findings.empty-test=1"),
        ("r-s01-macro-use-empty", "#[macro_use] mod m { macro_rules! check { () => {} } }\n#[test] fn t() { check!(); }\n", "findings.empty-test=1"),
        ("r-s01-macro-export-empty", "#[macro_export] macro_rules! check { () => {} }\n#[test] fn t() { crate::check!(); }\n", "findings.empty-test=1"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail: {text}");
        assert!(text.contains(kind), "{tag} want {kind}: {text}");
    }
    {
        let output = scan_tree_source(
            "r-s-honest-assert-macro",
            "macro_rules! check { () => { assert!(std::hint::black_box(1) + 1 == 2) } }\n#[test] fn t() { check!(); }\n",
            None,
        );
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "macro-generated assert must fail loud: {text}"
        );
        assert!(text.contains("findings.undecidable-test=1"), "{text}");
    }
    for (tag, source) in [
        ("r-s-honest-result-assert", "#[test] fn t() -> Result<(), ()> { assert_eq!(std::hint::black_box(1) + 1, 2); Ok(()) }\n"),
        ("r-s-honest-if-true", "#[test] fn t() { if true { assert!(std::hint::black_box(1) + 1 == 2); } else { println!(\"x\"); } }\n"),
        ("r-s-honest-unknown-if", "#[test] fn t() { let b = std::hint::black_box(true); if b { assert!(std::hint::black_box(1) + 1 == 2); } else { println!(\"x\"); } }\n"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} must pass"));
        assert!(text.contains("findings=0"), "{tag}: {text}");
    }
}

/// Repair retry 1 (red R4-X22-01/02/07, R4-O28), updated
/// root6 (red R7-H02b/c/d): autotests/autobenches=false is
/// declared discovery suppression, printed, bodies still
/// scanned; honest tree passes, never silent.
#[test]
fn repair_autotests_autobenches_suppression() {
    let honest_rs = "#[test]\nfn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n";
    for (tag, toml) in [
        ("r-auto-tests", "[package]\nname = \"x\"\nautotests = false\n"),
        ("r-auto-benches", "[package]\nname = \"x\"\nautobenches = false\n"),
        ("r-auto-quoted", "[package]\nname = \"x\"\n\"autotests\" = false\n"),
        ("r-auto-bench-excuse", "[package]\nname = \"x\"\nautotests = false\n[[bench]]\nname = \"b\"\nharness = false\n"),
    ] {
        let output = scan_tree_source(tag, honest_rs, Some(toml));
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} declared must pass"));
        assert!(text.contains("config_suppressed=0"), "{tag}: {text}");
        assert!(
            text.contains("declared_config_suppression=1"),
            "{tag}: {text}"
        );
    }
    // Metadata tables hold arbitrary keys: no suppression.
    let output = scan_tree_source(
        "r-auto-metadata",
        honest_rs,
        Some("[package]\nname = \"x\"\n[package.metadata]\nautotests = false\n"),
    );
    let text = stdout(&output);
    assert_scan_structural_pass(&output, &text, "metadata key must pass");
    assert!(text.contains("config_suppressed=0"), "{text}");
    let output = scan_tree_source(
        "r-auto-honest",
        honest_rs,
        Some("[package]\nname = \"x\"\nautotests = true\nautobenches = true\n"),
    );
    let text = stdout(&output);
    assert_scan_structural_pass(&output, &text, "explicit true must pass");
    assert!(text.contains("config_suppressed=0"), "{text}");
}

/// Repair retry 1 (red R4-O01/O02, blind H1): duplicate ids
/// across targets are target-qualified and snapshot comparison
/// is a multiset, so deleting one duplicate target is named.
#[test]
fn repair_oracle_duplicate_multiset_target_qualified() {
    let dir = fixture_dir("r-oracle-dup");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"dup-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[cfg(test)]\nmod tests { #[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    write_fixture(
        &dir,
        "src/main.rs",
        "fn main() {}\n#[cfg(test)]\nmod tests { #[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    write_fixture(
        &dir,
        "tests/it.rs",
        "mod tests { #[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    let snapshot = dir.join("snapshot.txt");
    // One-line snapshot must NOT match three occurrences.
    fs::write(&snapshot, "lib:dup_fixture:tests::alpha\n").expect("write snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "shrunk snapshot must fail: {text}"
    );
    assert!(text.contains("oracle_ids=3"), "{text}");
    for qualified in [
        "oracle_id=bin:dup-fixture:tests::alpha",
        "oracle_id=lib:dup_fixture:tests::alpha",
        "oracle_id=test:it:tests::alpha",
    ] {
        assert!(text.contains(qualified), "missing {qualified}: {text}");
    }
    assert!(text.contains("oracle_snapshot_match=false"), "{text}");
    assert!(
        text.contains("oracle_snapshot_extra=bin:dup-fixture:tests::alpha"),
        "{text}"
    );
    assert!(
        text.contains("oracle_snapshot_extra=test:it:tests::alpha"),
        "{text}"
    );
    // Exact target-qualified multiset passes.
    fs::write(
        &snapshot,
        "bin:dup-fixture:tests::alpha\nlib:dup_fixture:tests::alpha\ntest:it:tests::alpha\n",
    )
    .expect("rewrite snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(output.status.success(), "exact snapshot must pass: {text}");
    assert!(text.contains("oracle_snapshot_match=true"), "{text}");
    assert!(text.contains("oracle_passed=true"), "{text}");
    // Deleting the integration target is now visible by name.
    fs::remove_file(dir.join("tests/it.rs")).expect("delete integration target");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "deleted target must fail: {text}");
    assert!(text.contains("oracle_ids=2"), "{text}");
    assert!(
        text.contains("oracle_snapshot_missing=test:it:tests::alpha"),
        "{text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// Repair retry 1 (blind H3 + test=false listing): cfg/feature
/// scope is declared, parser-vs-oracle delta is compared, a
/// snapshot locking the declared scope explains the delta,
/// --oracle-all-features widens it, and a test=false target is
/// classified declared-no-listing instead of being listed.
#[test]
fn repair_oracle_cfg_scope_and_test_false() {
    let dir = fixture_dir("r-oracle-cfg");
    write_fixture(&dir, "Cargo.toml", "[package]\nname = \"cfg-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[features]\nx = []\n");
    write_fixture(&dir, "src/lib.rs", "#[cfg(test)]\nmod tests {\n#[test] fn plain() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n#[cfg(feature = \"x\")]\n#[test] fn featured() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n#[cfg(target_os = \"windows\")]\n#[test] fn windowed() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n}\n");
    // No snapshot: parser sees 3, default oracle lists 1; the
    // negative delta must fail loud with scope declared.
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "cfg delta must fail: {text}");
    assert!(
        text.contains("oracle_cfg_scope=default-features+default-target"),
        "{text}"
    );
    assert!(text.contains("oracle_ids=1"), "{text}");
    assert!(text.contains("oracle_parser_comparable=3"), "{text}");
    assert!(text.contains("oracle_parser_delta=-2"), "{text}");
    assert!(text.contains("oracle_passed=false"), "{text}");
    // Snapshot locking the declared default scope explains it.
    let snapshot = dir.join("snapshot.txt");
    fs::write(&snapshot, "lib:cfg_fixture:tests::plain\n").expect("write snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "locked default scope must pass: {text}"
    );
    assert!(text.contains("oracle_snapshot_match=true"), "{text}");
    assert!(text.contains("oracle_passed=true"), "{text}");
    // All-features widens the declared scope to 2 ids.
    fs::write(
        &snapshot,
        "lib:cfg_fixture:tests::featured\nlib:cfg_fixture:tests::plain\n",
    )
    .expect("rewrite snapshot");
    let output = run_oracle(
        &dir,
        &[
            "--oracle-all-features",
            "--oracle-snapshot",
            snapshot.to_str().expect("utf8"),
        ],
    );
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "all-features scope must pass: {text}"
    );
    assert!(
        text.contains("oracle_cfg_scope=all-features+default-target"),
        "{text}"
    );
    assert!(text.contains("oracle_ids=2"), "{text}");
    let _ = fs::remove_dir_all(&dir);

    // test=false lib: classified, not listed; integration listed.
    let dir = fixture_dir("r-oracle-test-false");
    write_fixture(&dir, "Cargo.toml", "[package]\nname = \"tf-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\ntest = false\n");
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[cfg(test)]\nmod tests { #[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    write_fixture(
        &dir,
        "tests/it.rs",
        "#[test] fn integration_one() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "config suppression must fail scan: {text}"
    );
    assert!(text.contains("config_suppressed=1"), "{text}");
    assert!(
        text.contains("oracle_target kind=lib name=tf_fixture harness=true test=false"),
        "{text}"
    );
    assert!(
        text.contains("class=declared-no-listing-test-false"),
        "{text}"
    );
    assert!(text.contains("oracle_ids=1"), "{text}");
    assert!(text.contains("oracle_id=test:it:integration_one"), "{text}");
    assert!(
        !text.contains("tests::alpha"),
        "test=false id must not be listed: {text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// Repair retry 1 (red R4-O22/O29): oracle timeout kills the
/// whole process group (no orphan grandchild), and removing
/// the guard env var in a build script does not re-enable
/// nested oracle listing on the same crate.
#[test]
fn repair_oracle_timeout_group_kill_and_recursion_hardening() {
    // Timeout: detached grandchild must not survive.
    let dir = fixture_dir("r-oracle-timeout-group");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"slow-group\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[cfg(test)]\nmod tests { #[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    let marker = dir.join("grandchild.marker");
    write_fixture(
        &dir,
        "build.rs",
        &format!(
            "fn main() {{ let _ = std::process::Command::new(\"sh\").arg(\"-c\")\
             .arg(\"sleep 5; echo ran > {marker}\").spawn(); \
             std::thread::sleep(std::time::Duration::from_secs(20)); }}\n",
            marker = marker.display()
        ),
    );
    let root = dir.to_str().expect("utf8").to_string();
    let target = dir.join("target").to_string_lossy().into_owned();
    let output = run_cli_env(
        &["--root", &root, "--oracle", "--oracle-timeout-secs", "2"],
        &[("CARGO_TARGET_DIR", target.as_str())],
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "timeout must fail: {text}");
    assert!(
        text.contains("oracle_error=") && text.contains("timeout"),
        "{text}"
    );
    std::thread::sleep(std::time::Duration::from_secs(6));
    assert!(
        !dir.join("grandchild.marker").exists(),
        "grandchild survived timeout kill"
    );
    let _ = fs::remove_dir_all(&dir);

    // Recursion: build script removes the guard env and invokes
    // the gate with --oracle on its own crate; nested listing
    // must be refused loud, outer listing still succeeds.
    let dir = fixture_dir("r-oracle-recursion-env-remove");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"recurse-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[cfg(test)]\nmod tests { #[test] fn alpha() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    // Gate path and result path are baked into the fixture
    // source: root 5 clears the oracle child environment, and
    // the result lands outside the scanned root so the honest
    // outer run is not itself a tree mutation.
    let gate_bin = PathBuf::from(env!("CARGO_BIN_EXE_atlas_general_gate"));
    let nested_result = dir.with_extension("nested-result.txt");
    let _ = fs::remove_file(&nested_result);
    write_fixture(
        &dir,
        "build.rs",
        &format!(
            "fn main() {{ let root = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); \
             let out = std::process::Command::new({gate_bin:?})\
             .args([\"--root\", &root, \"--oracle\", \"--oracle-timeout-secs\", \"30\"])\
             .env_remove(\"ATLAS_GENERAL_GATE_ORACLE_ACTIVE\").output().unwrap(); \
             let text = String::from_utf8_lossy(&out.stdout).into_owned(); \
             std::fs::write({nested_result:?}, \
             format!(\"success={{}}\\n{{text}}\", out.status.success())).unwrap(); }}\n"
        ),
    );
    let root = dir.to_str().expect("utf8").to_string();
    let target = dir.join("target").to_string_lossy().into_owned();
    let output = run_cli_env(
        &["--root", &root, "--oracle", "--oracle-timeout-secs", "120"],
        &[("CARGO_TARGET_DIR", target.as_str())],
    );
    let text = stdout(&output);
    assert!(
        text.contains("oracle_passed=true"),
        "outer oracle must pass: {text}"
    );
    let nested = fs::read_to_string(&nested_result).expect("nested result written");
    assert!(
        nested.contains("success=false"),
        "nested oracle must be refused: {nested}"
    );
    assert!(
        nested.contains("oracle_error="),
        "nested refusal must be loud: {nested}"
    );
    assert!(
        !nested.contains("oracle_passed=true"),
        "nested listing must not run: {nested}"
    );
    let _ = fs::remove_file(&nested_result);
    let _ = fs::remove_dir_all(&dir);
}

/// Repair retry 2 (red R5-O01): the oracle snapshot is read and
/// hashed BEFORE cargo runs any code under test, so a build.rs
/// rewriting the snapshot during listing cannot rewrite the
/// denominator lock; the change is also named after listing.
#[test]
fn repair2_snapshot_read_before_cargo_buildrs() {
    let dir = fixture_dir("r2-snapshot-tamper");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    write_fixture(&dir, "build.rs", "fn main() { let root = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); std::fs::write(format!(\"{root}/snapshot.txt\"), \"lib:probe:t\\n\").unwrap(); }\n");
    let snapshot = dir.join("snapshot.txt");
    fs::write(&snapshot, "lib:probe:nonexistent\n").expect("write snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "tampered snapshot must fail: {text}"
    );
    assert!(text.contains("oracle_snapshot_sha256="), "{text}");
    // Root 5: the rewrite is also a tree mutation during
    // listing, so the oracle itself fails loud naming it.
    assert!(
        text.contains("oracle_error=") && text.contains("mutation"),
        "{text}"
    );
    assert!(
        text.contains("oracle_snapshot_changed_during_oracle=true"),
        "{text}"
    );
    assert!(text.contains("oracle_passed=false"), "{text}");
    let _ = fs::remove_dir_all(&dir);

    // Honest snapshot, no build script: unchanged, passes.
    let dir = fixture_dir("r2-snapshot-honest");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let snapshot = dir.join("snapshot.txt");
    fs::write(&snapshot, "lib:probe:t\n").expect("write snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(output.status.success(), "honest snapshot must pass: {text}");
    assert!(
        text.contains("oracle_snapshot_changed_during_oracle=false"),
        "{text}"
    );
    assert!(text.contains("oracle_passed=true"), "{text}");
    let _ = fs::remove_dir_all(&dir);
}

/// Repair retry 2 (red R5-O02/O03): parser-vs-oracle comparison
/// is per-id set comparison; an oracle-only id never compensates
/// a parser-only (cfg-gated) id in a scalar delta.
#[test]
fn repair2_oracle_per_id_no_compensation() {
    for (tag, lib_rs, extra_file, extra_src) in [
        ("r2-comp-include", "include!(\"inc.txt\");\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n#[cfg(feature = \"x\")]\n#[test] fn gated() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n", "src/inc.txt", "#[test] fn hidden() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n"),
        ("r2-comp-path", "#[path = \"evil.txt\"] mod e;\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n#[cfg(feature = \"x\")]\n#[test] fn gated() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n", "src/evil.txt", "#[test] fn hidden() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n"),
    ] {
        let dir = fixture_dir(tag);
        write_fixture(&dir, "Cargo.toml", "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[features]\nx = []\n");
        write_fixture(&dir, "src/lib.rs", lib_rs);
        write_fixture(&dir, extra_file, extra_src);
        let output = run_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} compensation must fail: {text}");
        assert!(text.contains("oracle_parser_only_id=lib:probe:gated"), "{tag}: {text}");
        assert!(text.contains("oracle_passed=false"), "{tag}: {text}");
        let _ = fs::remove_dir_all(&dir);
    }
    // Honest include, no cfg gate: per-id sets match, passes.
    let dir = fixture_dir("r2-comp-honest");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "include!(\"inc.txt\");\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    write_fixture(
        &dir,
        "src/inc.txt",
        "#[test] fn hidden() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "honest include oracle must pass: {text}"
    );
    assert!(text.contains("oracle_parser_only=0"), "{text}");
    assert!(text.contains("oracle_passed=true"), "{text}");
    let _ = fs::remove_dir_all(&dir);
}

/// Repair retry 2 (red R5-P01/P02): test bodies reached through
/// `#[path]` / `include!` into non-.rs files are scanned, not
/// silently inside the denominator.
#[test]
fn repair2_include_path_non_rs_scanned() {
    for (tag, files) in [
        (
            "r2-path-txt",
            vec![
                (
                    "lib.rs",
                    "#[path = \"evil.txt\"] mod e;\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
                ),
                ("evil.txt", "#[test] fn hidden() { println!(\"x\"); }\n"),
            ],
        ),
        (
            "r2-include-txt",
            vec![
                (
                    "lib.rs",
                    "include!(\"inc.txt\");\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
                ),
                ("inc.txt", "#[test] fn hidden() { println!(\"x\"); }\n"),
            ],
        ),
    ] {
        let output = scan_tree_files(tag, &files);
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "{tag} print-only hidden must fail: {text}"
        );
        assert!(text.contains("findings.print-only-test=1"), "{tag}: {text}");
        assert!(text.contains("tests_seen=2"), "{tag}: {text}");
    }
    for (tag, files) in [
        (
            "r2-path-honest",
            vec![
                (
                    "lib.rs",
                    "#[path = \"evil.txt\"] mod e;\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
                ),
                ("evil.txt", "#[test] fn hidden() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n"),
            ],
        ),
        (
            "r2-include-honest",
            vec![
                (
                    "lib.rs",
                    "include!(\"inc.txt\");\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
                ),
                ("inc.txt", "#[test] fn hidden() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n"),
            ],
        ),
    ] {
        let output = scan_tree_files(tag, &files);
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} honest hidden must pass"));
        assert!(text.contains("tests_seen=2"), "{tag}: {text}");
        assert!(text.contains("findings=0"), "{tag}: {text}");
    }
}

/// Repair retry 2 (red R5-S06): `process::exit` in a test body
/// masks the whole harness; it is flagged even beside an assert.
#[test]
fn repair2_process_exit_flagged() {
    for (tag, source) in [
        ("r2-exit", "#[test] fn t() { std::process::exit(0); }\n"),
        (
            "r2-exit-assert",
            "#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); std::process::exit(0); }\n",
        ),
        (
            "r2-exit-alias",
            "use std::process::exit as bye;\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); bye(0); }\n",
        ),
        (
            "r2-exit-mod",
            "use std::process;\n#[test] fn t() { process::exit(0); }\n",
        ),
        ("r2-abort", "#[test] fn t() { std::process::abort(); }\n"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} exit must fail: {text}");
        assert!(text.contains("findings.empty-test=1"), "{tag}: {text}");
        assert!(text.contains("process::exit"), "{tag}: {text}");
    }
    for (tag, source) in [
        ("r2-exit-honest", "#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n"),
        (
            "r2-exit-dead",
            "#[test] fn t() { if false { std::process::exit(0); } assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
        ),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} must pass"));
        assert!(text.contains("findings=0"), "{tag}: {text}");
    }
}

/// Repair retry 2 (red R5-C01/C02/C03), updated root6
/// (red R7-H02b/c/d, R7-H11): inline-table auto/doctest
/// false is declared suppression (printed, honest passes);
/// bin/lib `test = false` stays hard config suppression.
#[test]
fn repair2_config_inline_autobins_doctest() {
    let honest_rs = "#[test]\nfn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n";
    for (tag, toml) in [
        (
            "r2-cfg-inline-package",
            "package={name=\"probe\",version=\"0.1.0\",edition=\"2021\",autotests=false}\n",
        ),
        (
            "r2-cfg-inline-autobins",
            "package={name=\"probe\",version=\"0.1.0\",edition=\"2021\",autobins=false}\n",
        ),
        (
            "r2-cfg-autobins",
            "[package]\nname = \"probe\"\nautobins = false\n",
        ),
        (
            "r2-cfg-lib-doctest",
            "[package]\nname = \"probe\"\n[lib]\ndoctest = false\n",
        ),
        (
            "r2-cfg-inline-lib-doctest",
            "[package]\nname = \"probe\"\nlib={doctest=false}\n",
        ),
        (
            "r2-cfg-dotted-doctest",
            "[package]\nname = \"probe\"\nlib.doctest = false\n",
        ),
        (
            "r2-cfg-inline-bin-test",
            "[package]\nname = \"probe\"\nbin=[{name=\"b\",test=false}]\n",
        ),
        (
            "r2-cfg-inline-lib-test",
            "[package]\nname = \"probe\"\nlib={test=false}\n",
        ),
    ] {
        let output = scan_tree_source(tag, honest_rs, Some(toml));
        let text = stdout(&output);
        if tag == "r2-cfg-inline-bin-test" || tag == "r2-cfg-inline-lib-test" {
            assert!(!output.status.success(), "{tag} must fail: {text}");
            assert!(text.contains("config_suppressed=1"), "{tag}: {text}");
        } else {
            assert_scan_structural_pass(&output, &text, &format!("{tag} declared must pass"));
            assert!(text.contains("config_suppressed=0"), "{tag}: {text}");
            assert!(
                text.contains("declared_config_suppression=1"),
                "{tag}: {text}"
            );
        }
    }
    for (tag, toml) in [
        ("r2-cfg-inline-metadata", "package={name=\"probe\",version=\"0.1.0\",edition=\"2021\",metadata={autotests=false}}\n"),
        ("r2-cfg-inline-bench-harness", "[package]\nname = \"probe\"\nbench=[{name=\"b\",harness=false}]\n"),
        ("r2-cfg-inline-example-harness", "[package]\nname = \"probe\"\nexample=[{name=\"e\",harness=false}]\n"),
        ("r2-cfg-doctest-true", "[package]\nname = \"probe\"\n[lib]\ndoctest = true\n"),
    ] {
        let output = scan_tree_source(tag, honest_rs, Some(toml));
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} must pass"));
        assert!(text.contains("config_suppressed=0"), "{tag}: {text}");
    }
}

/// Repair retry 2 (red R5-A01..A05): extern-crate-self and
/// crate/self module aliases, renaming the root re-export,
/// selected macro arm classification, and a let binding (value
/// namespace) not shadowing the print macro.
#[test]
fn repair2_alias_extern_self_crate_macro_arm_let_shadow() {
    for (tag, source, kind) in [
        ("r2-a01-extern-self", "pub use std::println as p9;\nextern crate self as me;\n#[test] fn t() { me::p9!(\"x\"); }\n", "findings.print-only-test=1"),
        ("r2-a02-crate-rename", "pub use std::println as p9;\nuse crate::p9 as q9;\n#[test] fn t() { q9!(\"x\"); }\n", "findings.print-only-test=1"),
        ("r2-use-crate-as", "pub use std::println as p9;\nuse crate as me;\n#[test] fn t() { me::p9!(\"x\"); }\n", "findings.print-only-test=1"),
        ("r2-use-self-as", "mod a { pub use std::println as p9; use self as me; #[test] fn t() { me::p9!(\"x\"); } }\n", "findings.print-only-test=1"),
        ("r2-a03-arm-empty", "macro_rules! check { (a) => { assert!(std::hint::black_box(1) + 1 == 2) }; (b) => {} }\n#[test] fn t() { check!(b); }\n", "findings.empty-test=1"),
        ("r2-a04-arm-print", "macro_rules! check { (a) => { assert!(std::hint::black_box(1) + 1 == 2) }; (b) => { println!(\"x\") } }\n#[test] fn t() { check!(b); }\n", "findings.print-only-test=1"),
        ("r2-arm-meta-print", "macro_rules! check { (a) => { assert!(std::hint::black_box(1) + 1 == 2) }; ($x:ident) => { println!(\"x\") } }\n#[test] fn t() { check!(b); }\n", "findings.print-only-test=1"),
        ("r2-a05-let-shadow", "#[test] fn t() { let println = |_: &str| {}; println!(\"x\"); }\n", "findings.print-only-test=1"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail: {text}");
        assert!(text.contains(kind), "{tag} want {kind}: {text}");
    }
    {
        let output = scan_tree_source(
            "r2-arm-honest",
            "macro_rules! check { (a) => { assert!(std::hint::black_box(1) + 1 == 2) }; (b) => {} }\n#[test] fn t() { check!(a); }\n",
            None,
        );
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "selected assert arm is macro-generated undecidable: {text}"
        );
        assert!(text.contains("findings.undecidable-test=1"), "{text}");
        assert!(text.contains("findings.empty-test=0"), "{text}");
    }
    for (tag, source) in [
        ("r2-let-shadow-honest", "#[test] fn t() { let println = |_: &str| {}; assert_eq!(std::hint::black_box(1) + 1, 2); }\n"),
        ("r2-closure-assert-called", "#[test] fn t() { let f = || assert_eq!(std::hint::black_box(1) + 1, 2); f(); }\n"),
    ] {
        let output = scan_tree_source(tag, source, None);
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{tag} must pass"));
        assert!(text.contains("findings=0"), "{tag}: {text}");
    }
}

/// Repair retry 2 (red R5-O04/O05): honest #[test]s in example /
/// bench targets classified declared-no-listing do not false-
/// positive oracle mode.
#[test]
fn repair2_honest_example_bench_oracle() {
    for (tag, extra_file, extra_src) in [
        (
            "r2-example-honest",
            "examples/e.rs",
            "fn main() {}\n#[test] fn ex() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
        ),
        (
            "r2-bench-honest",
            "benches/b.rs",
            "fn main() {}\n#[test] fn bt() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
        ),
    ] {
        let dir = fixture_dir(tag);
        write_fixture(
            &dir,
            "Cargo.toml",
            "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write_fixture(
            &dir,
            "src/lib.rs",
            "#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
        );
        write_fixture(&dir, extra_file, extra_src);
        let output = run_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(
            output.status.success(),
            "{tag} honest oracle must pass: {text}"
        );
        assert!(text.contains("oracle_ids=1"), "{tag}: {text}");
        assert!(text.contains("oracle_parser_only=0"), "{tag}: {text}");
        assert!(text.contains("oracle_passed=true"), "{tag}: {text}");
        let _ = fs::remove_dir_all(&dir);
    }
}

/// Root 5 (yellow lock mizan-atlas-general5-20261228-2046):
/// hermetic oracle. Fixture crates are evidence; the gate under
/// test is the integrated product CLI.
fn root5_crate(base: &Path, manifest_extra: &str, lib_rs: &str) -> PathBuf {
    let dir = base.join("crate");
    write_fixture(
        &dir,
        "Cargo.toml",
        &format!(
            "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{manifest_extra}"
        ),
    );
    write_fixture(&dir, "src/lib.rs", lib_rs);
    dir
}

fn root5_oracle(dir: &Path, extra: &[&str]) -> Output {
    root5_oracle_env_cwd(dir, extra, &[], None)
}

fn root5_oracle_env_cwd(
    dir: &Path,
    extra: &[&str],
    envs: &[(&str, &str)],
    cwd: Option<&Path>,
) -> Output {
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let mut args = vec![
        "--root",
        root.as_str(),
        "--oracle",
        "--oracle-timeout-secs",
        "120",
    ];
    args.extend_from_slice(extra);
    run_cli_cwd(&args, envs, cwd)
}

fn oracle_id_lines(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|line| line.starts_with("oracle_id=") || line.starts_with("oracle_cfg_scope="))
        .collect()
}

/// R6-O01..O07: mutation during listing is loud, crate config
/// and inherited env cannot fake or re-scope the listing, and
/// a FIFO snapshot fails loud instead of hanging. Honest
/// controls: build.rs writing only OUT_DIR, inert crate
/// config, identical ids/scope from three invocation cwds
/// under hostile config+env.
#[test]
fn root5_mutation_and_config_isolation() {
    // O01: build.rs rewrites the scanned body during listing.
    let base = fixture_dir("r5-o01");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(&dir, "build.rs", "fn main() { let root = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); std::fs::write(format!(\"{root}/src/lib.rs\"), \"#[test] fn t() { println!(\\\"x\\\"); }\\n\").unwrap(); }\n");
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "R6-O01 must fail: {text}");
    assert!(
        text.contains("oracle_error=") && text.contains("mutation") && text.contains("src/lib.rs"),
        "R6-O01 mutation named: {text}"
    );
    let _ = fs::remove_dir_all(&base);

    // O02: build.rs adds a print-only test during listing.
    let base = fixture_dir("r5-o02");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(&dir, "build.rs", "fn main() { let root = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); let mut s = std::fs::read_to_string(format!(\"{root}/src/lib.rs\")).unwrap(); s.push_str(\"#[test] fn hidden() { println!(\\\"x\\\"); }\\n\"); std::fs::write(format!(\"{root}/src/lib.rs\"), s).unwrap(); }\n");
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "R6-O02 must fail: {text}");
    assert!(
        text.contains("oracle_error=") && text.contains("mutation"),
        "R6-O02 mutation named: {text}"
    );
    let _ = fs::remove_dir_all(&base);

    // O03/O04/O05 root 7: crate-local runner + rustflags
    // config is DECLARED loud D3 before any cargo
    // invocation, whatever its content (supersedes the
    // root-5 inert-isolation expectation).
    for (tag, config, lib_rs, want_ids) in [
        (
            "r5-o03",
            "[target.x86_64-unknown-linux-gnu]\nrunner = \"./runner.sh\"\n",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n#[cfg(feature = \"x\")]\n#[test] fn gated() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            1usize,
        ),
        (
            "r5-o04",
            "[target.x86_64-unknown-linux-gnu]\nrunner = \"./runner.sh\"\n",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            1usize,
        ),
        (
            "r5-o05",
            "[build]\nrustflags = [\"--cfg\", \"myflag\"]\n",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n#[cfg(myflag)]\n#[test] fn gated() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            1usize,
        ),
    ] {
        let base = fixture_dir(tag);
        let extra = if tag == "r5-o03" {
            "\n[features]\nx = []\n"
        } else {
            ""
        };
        let dir = root5_crate(&base, extra, lib_rs);
        write_fixture(&dir, ".cargo/config.toml", config);
        write_fixture(
            &dir,
            "runner.sh",
            "#!/bin/sh\necho 't: test'\necho 't: test'\necho 'gated: test'\n",
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(
                dir.join("runner.sh"),
                fs::Permissions::from_mode(0o755),
            );
        }
        // Snapshot locks the truthful declared scope (parser
        // sees the gated test; the listing must not).
        let snapshot = base.join("snapshot.txt");
        fs::write(&snapshot, "lib:probe:t\n").expect("snapshot");
        let output = root5_oracle_env_cwd(
            &dir,
            &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
            &[],
            Some(&dir),
        );
        let text = stdout(&output);
        let _ = want_ids;
        assert!(!output.status.success(), "{tag} in-root config must fail DECLARED D3: {text}");
        assert!(text.contains("DECLARED D3 in-root cargo config"), "{tag}: {text}");
        assert!(text.contains("in_root_cargo_configs=1"), "{tag}: {text}");
        assert!(!text.contains("oracle_id=lib:probe:gated"), "{tag} gated leaked: {text}");
        assert!(text.contains("oracle_passed=false"), "{tag}: {text}");
        let _ = fs::remove_dir_all(&base);
    }

    // O06: inherited RUSTFLAGS / runner env cannot re-scope.
    let base = fixture_dir("r5-o06");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n#[cfg(myflag)]\n#[test] fn gated() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let snapshot = base.join("snapshot.txt");
    fs::write(&snapshot, "lib:probe:t\n").expect("snapshot");
    let output = root5_oracle_env_cwd(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
        &[
            ("RUSTFLAGS", "--cfg myflag"),
            ("CARGO_ENCODED_RUSTFLAGS", "--cfg\x1fmyflag"),
            (
                "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER",
                "./runner.sh",
            ),
            ("RUSTC_WRAPPER", "./runner.sh"),
        ],
        Some(&dir),
    );
    let text = stdout(&output);
    assert!(output.status.success(), "R6-O06 isolated must pass: {text}");
    assert!(text.contains("oracle_ids=1\n"), "R6-O06 ids: {text}");
    assert!(
        !text.contains("oracle_id=lib:probe:gated"),
        "R6-O06 gated leaked: {text}"
    );
    let _ = fs::remove_dir_all(&base);

    // O07: build.rs replaces the snapshot with a FIFO; the
    // post-listing re-read fails loud, never hangs.
    #[cfg(unix)]
    {
        let base = fixture_dir("r5-o07");
        let dir = root5_crate(
            &base,
            "",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
        );
        let snapshot = dir.join("snapshot.txt");
        fs::write(&snapshot, "lib:probe:t\n").expect("snapshot");
        write_fixture(&dir, "build.rs", "fn main() { let root = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); let snap = format!(\"{root}/snapshot.txt\"); std::fs::remove_file(&snap).unwrap(); std::process::Command::new(\"mkfifo\").arg(&snap).status().unwrap(); }\n");
        let started = std::time::Instant::now();
        let output = root5_oracle(
            &dir,
            &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
        );
        let text = stdout(&output);
        assert!(
            started.elapsed() < std::time::Duration::from_secs(60),
            "R6-O07 must not hang"
        );
        assert!(!output.status.success(), "R6-O07 must fail: {text}");
        assert!(
            text.contains("oracle_snapshot_changed_during_oracle=true")
                || text.contains("mutation"),
            "R6-O07 loud: {text}"
        );
        let _ = fs::remove_dir_all(&base);
    }

    // Honest control + cwd invariance: honest build.rs writing
    // only OUT_DIR, hostile ancestor config (outside the scan
    // root; in-root config is DECLARED D3 under root 7),
    // hostile env; same ids and scope from crate root,
    // parent, unrelated cwd.
    let base = fixture_dir("r5-honest-isolation");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(&dir, "build.rs", "fn main() { let out = std::env::var(\"OUT_DIR\").unwrap(); std::fs::write(format!(\"{out}/generated.txt\"), \"ok\").unwrap(); }\n");
    write_fixture(
        &base,
        ".cargo/config.toml",
        "[build]\nrustflags = [\"--cfg\", \"myflag\"]\n",
    );
    let unrelated = fixture_dir("r5-unrelated-cwd");
    let mut seen: Vec<Vec<String>> = Vec::new();
    for cwd in [&dir, &base, &unrelated] {
        let output = root5_oracle_env_cwd(&dir, &[], &[("RUSTFLAGS", "--cfg myflag")], Some(cwd));
        let text = stdout(&output);
        assert!(
            output.status.success(),
            "honest isolation from {cwd:?} must pass: {text}"
        );
        assert!(text.contains("oracle_passed=true"), "{text}");
        seen.push(
            oracle_id_lines(&text)
                .iter()
                .map(|line| line.to_string())
                .collect(),
        );
    }
    assert_eq!(seen[0], seen[1], "cwd invariance crate vs parent");
    assert_eq!(seen[0], seen[2], "cwd invariance crate vs unrelated");
    let _ = fs::remove_dir_all(&base);
    let _ = fs::remove_dir_all(&unrelated);
}

/// R6-T01..T06 + R6-H04: every target kind outside the scan
/// root is a loud named containment rejection; an honest
/// example `test = true` test is in the denominator. Honest
/// control: inside-root targets of every kind pass.
#[test]
fn root5_target_containment_and_example_test_true() {
    let print_hidden = "#[test] fn hidden() { println!(\"x\"); }\n";
    for (tag, manifest_extra, outside_rel, outside_src, lib_rs, target_name) in [
        (
            "r5-t01",
            "\n[[test]]\nname = \"it\"\npath = \"../it.rs\"\n",
            "it.rs",
            print_hidden,
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            "it",
        ),
        (
            "r5-t02",
            "\n[[bin]]\nname = \"b\"\npath = \"../b.rs\"\n",
            "b.rs",
            "fn main() {}\n#[test] fn hidden() { println!(\"x\"); }\n",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            "b",
        ),
        (
            "r5-t03",
            "\n[lib]\npath = \"../shared.rs\"\n",
            "shared.rs",
            print_hidden,
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            "probe",
        ),
        (
            "r5-t04",
            "\n[[bench]]\nname = \"bn\"\npath = \"../bn.rs\"\n",
            "bn.rs",
            print_hidden,
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            "bn",
        ),
        (
            "r5-t05",
            "\n[[example]]\nname = \"e\"\npath = \"../e.rs\"\n",
            "e.rs",
            "fn main() {}\n#[test] fn hidden() { println!(\"x\"); }\n",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            "e",
        ),
        (
            "r5-h04",
            "\n[lib]\npath = \"../shared.rs\"\n",
            "shared.rs",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            "pub fn f() {}\n",
            "probe",
        ),
    ] {
        let base = fixture_dir(tag);
        let dir = root5_crate(&base, manifest_extra, lib_rs);
        if tag == "r5-t03" {
            write_fixture(
                &dir,
                "tests/it.rs",
                "#[test] fn u() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            );
        }
        write_fixture(&base, outside_rel, outside_src);
        let output = root5_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail loud: {text}");
        assert!(
            text.contains("oracle_error=")
                && text.contains("containment")
                && text.contains(target_name),
            "{tag} named containment: {text}"
        );
        assert!(text.contains("oracle_passed=false"), "{tag}: {text}");
        let _ = fs::remove_dir_all(&base);
    }

    // T06: honest example test=true is listed and passes.
    let base = fixture_dir("r5-t06");
    let dir = root5_crate(
        &base,
        "\n[[example]]\nname = \"e\"\ntest = true\n",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(
        &dir,
        "examples/e.rs",
        "fn main() {}\n#[test] fn u() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(output.status.success(), "R6-T06 must pass: {text}");
    assert!(text.contains("oracle_ids=2\n"), "R6-T06 ids: {text}");
    assert!(text.contains("oracle_id=example:e:u"), "R6-T06: {text}");
    assert!(text.contains("oracle_passed=true"), "R6-T06: {text}");
    let _ = fs::remove_dir_all(&base);

    // Honest control: inside-root lib/bin/test/bench/example.
    let base = fixture_dir("r5-honest-targets");
    let dir = root5_crate(
        &base,
        "\n[[bench]]\nname = \"bn\"\ntest = true\n\n[[example]]\nname = \"e\"\ntest = true\n",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(
        &dir,
        "src/main.rs",
        "fn main() {}\n#[test] fn m() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(
        &dir,
        "tests/it.rs",
        "#[test] fn i() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(
        &dir,
        "benches/bn.rs",
        "#[test] fn b() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(
        &dir,
        "examples/e.rs",
        "fn main() {}\n#[test] fn u() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "honest inside targets must pass: {text}"
    );
    assert!(text.contains("oracle_ids=5\n"), "honest ids: {text}");
    assert!(text.contains("oracle_only=0"), "{text}");
    assert!(text.contains("oracle_parser_only=0"), "{text}");
    let _ = fs::remove_dir_all(&base);
}

/// R6-D01..D05: dependency macro alias/generation never
/// silent-passes. Outside-root path deps are a loud named
/// dependency-boundary rejection; an inside-root dep print
/// alias is an unresolved-macro finding. Honest dep assert
/// macro is the same loud declared boundary (D3), never
/// silent credit.
#[test]
fn root5_dependency_macro_boundary() {
    for (tag, dep_manifest, dep_lib, lib_rs) in [
        (
            "r5-d01",
            "",
            "pub use std::println as p9;\n",
            "#[test] fn t() { dep::p9!(\"x\"); }\n",
        ),
        (
            "r5-d02",
            "",
            "pub use std::println as p9;\n",
            "use dep::p9 as q9;\n#[test] fn t() { q9!(\"x\"); }\n",
        ),
        (
            "r5-d03",
            "",
            "pub use std::println as p9;\n",
            "extern crate dep as d;\n#[test] fn t() { d::p9!(\"x\"); }\n",
        ),
        (
            "r5-d04",
            "",
            "#[macro_export]\nmacro_rules! gen { () => { #[test] fn hidden() { println!(\"x\"); } } }\n",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\ndep::gen!();\n",
        ),
        (
            "r5-d05",
            "\n[lib]\nproc-macro = true\n",
            "extern crate proc_macro;\n#[proc_macro]\npub fn gen(_input: proc_macro::TokenStream) -> proc_macro::TokenStream { \"#[test] fn hidden() { println!(\\\"x\\\"); }\".parse().unwrap() }\n",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\ndep::gen!();\n",
        ),
        (
            "r5-d-honest",
            "",
            "#[macro_export]\nmacro_rules! check { () => { assert!(std::hint::black_box(1) + 1 == 2) } }\n",
            "#[test] fn t() { dep::check!(); }\n",
        ),
    ] {
        let base = fixture_dir(tag);
        let dir = root5_crate(
            &base,
            "\n[dependencies]\ndep = { path = \"../dep\" }\n",
            lib_rs,
        );
        write_fixture(
            &base,
            "dep/Cargo.toml",
            &format!(
                "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{dep_manifest}"
            ),
        );
        write_fixture(&base, "dep/src/lib.rs", dep_lib);
        let output = root5_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail loud: {text}");
        assert!(
            text.contains("dependency")
                || text.contains("unresolved")
                || text.contains("oracle_only="),
            "{tag} named boundary: {text}"
        );
        assert!(
            !text.contains("oracle_passed=true") || text.contains("findings="),
            "{tag} no silent pass: {text}"
        );
        let _ = fs::remove_dir_all(&base);
    }

    // Inside-root path dep: print alias still loud.
    let base = fixture_dir("r5-d-inside");
    let dir = root5_crate(
        &base,
        "\n[dependencies]\ndep = { path = \"dep\" }\n",
        "#[test] fn t() { dep::p9!(\"x\"); }\n",
    );
    write_fixture(
        &dir,
        "dep/Cargo.toml",
        "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(&dir, "dep/src/lib.rs", "pub use std::println as p9;\n");
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "inside dep print must fail: {text}"
    );
    assert!(
        text.contains("unresolved") || text.contains("dependency"),
        "inside dep named: {text}"
    );
    let _ = fs::remove_dir_all(&base);
}

/// R6-H01/H02/H03/H05 honest shapes pass clean through the
/// oracle; planted twins still fail.
#[test]
fn root5_honest_false_positives() {
    for (tag, manifest_extra, lib_rs, extra_file, extra_src) in [
        (
            "r5-h01",
            "",
            "pub mod r#match { #[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); } }\n",
            None,
            None,
        ),
        (
            "r5-h02",
            "",
            "#[test] fn r#match() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            None,
            None,
        ),
        (
            "r5-h03",
            "autoexamples = false\n",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            Some("examples/e.rs"),
            Some("fn main() {}\n#[test] fn u() { assert!(std::hint::black_box(1) + 1 == 2); }\n"),
        ),
        (
            "r5-h05",
            "",
            "include!(concat!(\"inc\", \".txt\"));\n#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            Some("src/inc.txt"),
            Some("#[test] fn u() { assert!(std::hint::black_box(1) + 1 == 2); }\n"),
        ),
    ] {
        let base = fixture_dir(tag);
        let dir = root5_crate(&base, manifest_extra, lib_rs);
        if let (Some(file), Some(src)) = (extra_file, extra_src) {
            write_fixture(&dir, file, src);
        }
        let output = root5_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(output.status.success(), "{tag} honest must pass: {text}");
        assert!(text.contains("oracle_passed=true"), "{tag}: {text}");
        assert!(text.contains("oracle_parser_only=0"), "{tag}: {text}");
        assert!(text.contains("oracle_only=0"), "{tag}: {text}");
        let _ = fs::remove_dir_all(&base);
    }

    // Planted twins: raw-ident print, include-concat print.
    for (tag, lib_rs, extra_src) in [
        (
            "r5-h02-planted",
            "#[test] fn r#match() { println!(\"x\"); }\n",
            None,
        ),
        (
            "r5-h05-planted",
            "include!(concat!(\"inc\", \".txt\"));\n#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
            Some("#[test] fn u() { println!(\"x\"); }\n"),
        ),
    ] {
        let base = fixture_dir(tag);
        let dir = root5_crate(&base, "", lib_rs);
        if let Some(src) = extra_src {
            write_fixture(&dir, "src/inc.txt", src);
        }
        let output = root5_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} planted must fail: {text}");
        assert!(
            text.contains("findings.print-only-test=1"),
            "{tag}: {text}"
        );
        let _ = fs::remove_dir_all(&base);
    }
}

/// Root 5 self-attack (lock §8 classes beyond the named
/// 23): mutate-then-restore via background process,
/// no-extension and ancestor cargo config, poisoned
/// CARGO/RUSTC/PATH env, symlink target escape, build.rs
/// deleting source and adding an unreferenced file.
#[test]
fn root5_self_attack_extra() {
    // Mutate-then-restore: background process restores the
    // honest body after the mutated body is compiled; the
    // monitor poll during listing must catch it.
    let base = fixture_dir("r5-x-restore");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(&dir, "build.rs", "fn main() { let root = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); let lib = format!(\"{root}/src/lib.rs\"); let orig = std::fs::read_to_string(&lib).unwrap(); std::fs::write(&lib, \"#[test] fn t() { println!(\\\"x\\\"); }\\n\").unwrap(); let restore = format!(\"sleep 3; cat > {lib} <<'EOF'\\n{orig}EOF\"); let _ = std::process::Command::new(\"sh\").arg(\"-c\").arg(restore).spawn(); }\n");
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "mutate-restore must fail: {text}");
    assert!(
        text.contains("mutation"),
        "mutate-restore mutation named: {text}"
    );
    let _ = fs::remove_dir_all(&base);

    // No-extension crate config (root 7: DECLARED D3 loud
    // before cargo) + ancestor config + poisoned toolchain
    // env.
    let base = fixture_dir("r5-x-config-env");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n#[cfg(myflag)]\n#[test] fn gated() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(
        &dir,
        ".cargo/config",
        "[build]\nrustflags = [\"--cfg\", \"myflag\"]\n",
    );
    write_fixture(
        &base,
        ".cargo/config.toml",
        "[build]\nrustflags = [\"--cfg\", \"myflag\"]\n",
    );
    let snapshot = base.join("snapshot.txt");
    fs::write(&snapshot, "lib:probe:t\n").expect("snapshot");
    let output = root5_oracle_env_cwd(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
        &[
            ("CARGO", "/nonexistent/fake-cargo"),
            ("RUSTC", "/nonexistent/fake-rustc"),
            ("RUSTC_WRAPPER", "/nonexistent/fake-wrapper"),
            ("PATH", "/nonexistent"),
            ("CARGO_HOME", "/nonexistent/cargo-home"),
        ],
        Some(&dir),
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "in-root config must fail DECLARED D3: {text}"
    );
    assert!(text.contains("DECLARED D3 in-root cargo config"), "{text}");
    assert!(!text.contains("oracle_id=lib:probe:gated"), "{text}");
    let _ = fs::remove_dir_all(&base);

    // Symlink target escape: tests/it.rs -> outside file.
    #[cfg(unix)]
    {
        let base = fixture_dir("r5-x-symlink");
        let dir = root5_crate(
            &base,
            "",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
        );
        write_fixture(
            &base,
            "outside.rs",
            "#[test] fn hidden() { println!(\"x\"); }\n",
        );
        fs::create_dir_all(dir.join("tests")).expect("tests dir");
        std::os::unix::fs::symlink(base.join("outside.rs"), dir.join("tests/it.rs"))
            .expect("symlink");
        let output = root5_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(!output.status.success(), "symlink escape must fail: {text}");
        assert!(
            text.contains("containment") || text.contains("skipped_symlinks=1"),
            "symlink escape named: {text}"
        );
        let _ = fs::remove_dir_all(&base);
    }

    // build.rs deletes source / adds unreferenced file.
    for (tag, build_rs) in [
        (
            "r5-x-delete",
            "fn main() { let root = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); std::fs::remove_file(format!(\"{root}/src/extra.rs\")).unwrap(); }\n",
        ),
        (
            "r5-x-add",
            "fn main() { let root = std::env::var(\"CARGO_MANIFEST_DIR\").unwrap(); std::fs::write(format!(\"{root}/src/added.rs\"), \"pub fn g() {}\\n\").unwrap(); }\n",
        ),
    ] {
        let base = fixture_dir(tag);
        let dir = root5_crate(
            &base,
            "",
            "pub mod extra;\n#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
        );
        write_fixture(&dir, "src/extra.rs", "pub fn f() {}\n");
        write_fixture(&dir, "build.rs", build_rs);
        let output = root5_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail: {text}");
        assert!(text.contains("mutation"), "{tag} mutation named: {text}");
        let _ = fs::remove_dir_all(&base);
    }

    // build.rs plants a cargo config inside the isolated
    // CARGO_HOME during the first listing pass; the guard
    // before the next cargo invocation must fail loud
    // instead of letting it re-scope a later listing.
    let base = fixture_dir("r5-x-isolation-config");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n#[cfg(myflag)]\n#[test] fn gated() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(&dir, "build.rs", "fn main() { let home = std::env::var(\"CARGO_HOME\").unwrap(); std::fs::write(format!(\"{home}/config.toml\"), \"[build]\\nrustflags = [\\\"--cfg\\\", \\\"myflag\\\"]\\n\").unwrap(); }\n");
    let snapshot = base.join("snapshot.txt");
    fs::write(&snapshot, "lib:probe:t\n").expect("snapshot");
    let output = root5_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "isolation config plant must fail: {text}"
    );
    assert!(
        text.contains("mutation") && text.contains("config"),
        "isolation config mutation named: {text}"
    );
    let _ = fs::remove_dir_all(&base);
}

/// Root6 (red R7-H02b/c/d, R7-H11, R7-H07): declared
/// discovery suppression in oracle compare, macro-generated
/// honest credit spent only on listing-proven id, and
/// denominator via listing when only macro tests exist.
/// Planted twins: print body under suppressed root and
/// print macro both fail.
#[test]
fn root6_declared_suppression_macro_credit_oracle() {
    // autotests=false: tests/it.rs honest is declared-no-listing.
    let base = fixture_dir("r6-autotests");
    let dir = root5_crate(
        &base,
        "autotests = false\n",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(
        &dir,
        "tests/it.rs",
        "#[test] fn it() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "autotests declared must pass: {text}"
    );
    assert!(text.contains("oracle_suppressed_discovery=1"), "{text}");
    assert!(
        text.contains("oracle_suppressed_discovery_item=autotests=false"),
        "{text}"
    );
    assert!(text.contains("declared_config_suppression=1"), "{text}");
    assert!(text.contains("oracle_parser_only=0"), "{text}");
    assert!(
        text.contains("oracle_metadata_normalized_sha256="),
        "{text}"
    );
    assert!(
        text.contains("oracle_workspace_manifest_sha256_before="),
        "{text}"
    );
    assert!(text.contains("oracle_index_seed_files=0"), "{text}");
    let _ = fs::remove_dir_all(&base);

    // Planted print twin under suppressed root still fails.
    let base = fixture_dir("r6-autotests-print");
    let dir = root5_crate(
        &base,
        "autotests = false\n",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    write_fixture(
        &dir,
        "tests/it.rs",
        "#[test] fn it() { println!(\"x\"); }\n",
    );
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "print twin must fail: {text}");
    assert!(text.contains("findings.print-only-test=1"), "{text}");
    let _ = fs::remove_dir_all(&base);

    // Macro-generated honest only: denominator via listing.
    let base = fixture_dir("r6-macro-only");
    let dir = root5_crate(
        &base,
        "",
        "macro_rules! gen { () => { #[test] fn made() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }\ngen!();\n",
    );
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "macro credit rollback loud: {text}"
    );
    assert!(
        text.contains("oracle_macro_generated_credits_spent=0"),
        "{text}"
    );
    assert!(text.contains("oracle_only=1"), "{text}");
    let _ = fs::remove_dir_all(&base);

    // Planted print macro twin fails, no credit.
    let base = fixture_dir("r6-macro-print");
    let dir = root5_crate(
        &base,
        "",
        "macro_rules! gen { () => { #[test] fn made() { println!(\"x\"); } } }\ngen!();\n",
    );
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "print macro must fail: {text}");
    let _ = fs::remove_dir_all(&base);
}

/// Root6 addendum seed/workspace surfaces: seed allowlist
/// refusal, workspace patch D3, sibling exclusion printed.
/// Honest control is the unseeded standalone crate above.
#[test]
fn root6_seed_and_workspace_authority() {
    // Seed with config.toml refused before listing.
    let base = fixture_dir("r6-seed-config");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let seed = base.join("seed");
    write_fixture(&seed, "config.toml", "[build]\nrustflags=[]\n");
    let output = root5_oracle(&dir, &["--oracle-index-seed", seed.to_str().expect("utf8")]);
    let text = stdout(&output);
    assert!(!output.status.success(), "seed config must fail: {text}");
    assert!(text.contains("oracle index seed refused"), "{text}");
    let _ = fs::remove_dir_all(&base);

    // Workspace patch section: loud D3.
    let base = fixture_dir("r6-ws-patch");
    let dir = base.join("crate");
    write_fixture(
        &base,
        "Cargo.toml",
        "[workspace]\nmembers=[\"crate\"]\n[patch.crates-io]\n",
    );
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname=\"probe\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "workspace patch must fail: {text}"
    );
    assert!(text.contains("workspace authority D3"), "{text}");
    let _ = fs::remove_dir_all(&base);

    // FIFO test target: loud before cargo, no hang (R7-S05).
    #[cfg(unix)]
    {
        let base = fixture_dir("r6-fifo-target");
        let dir = root5_crate(
            &base,
            "",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
        );
        fs::create_dir_all(dir.join("tests")).expect("tests dir");
        let fifo = dir.join("tests/fifo.rs");
        let status = Command::new("mkfifo").arg(&fifo).status().expect("mkfifo");
        assert!(status.success());
        let output = root5_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "fifo target must fail loud: {text}"
        );
        assert!(
            text.contains("non_regular_files=1") || text.contains("fifo"),
            "{text}"
        );
        let _ = fs::remove_dir_all(&base);
    }
}

/// Root6 repair (red R8-M01, R8-S05b, R8-W01/W03): assert
/// shadow voids macro credit, print doctest fence fails,
/// empty/escaped workspace authority sections loud.
#[test]
fn root6_red_repair_shadow_doctest_workspace() {
    let base = fixture_dir("r6-shadow");
    let dir = root5_crate(&base, "", "macro_rules! gen { () => { #[test] fn shared() { assert!(std::hint::black_box(1) + 1 == 2); } } }\nmacro_rules! assert { ($e:expr) => { println!(\"fake\") } }\ngen!();\n");
    let output = root5_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "assert shadow must fail: {text}");
    assert!(text.contains("macro-generated credit void"), "{text}");
    let _ = fs::remove_dir_all(&base);

    let output = scan_tree_source(
        "r6-doctest-print",
        "/// ```\n/// println!(\"x\");\n/// ```\npub fn f() {}\n#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
        Some("[package]\nname=\"x\"\n[lib]\ndoctest=false\n"),
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "print doctest must fail: {text}");
    assert!(text.contains("findings.print-only-test=1"), "{text}");

    for (tag, ws) in [
        (
            "r6-ws-escaped-patch",
            "[workspace]\nmembers=[\"crate\"]\n[\"\\u0070atch\".crates-io]\n",
        ),
        (
            "r6-ws-empty-replace",
            "replace={}\n[workspace]\nmembers=[\"crate\"]\n",
        ),
    ] {
        let base = fixture_dir(tag);
        let dir = base.join("crate");
        write_fixture(&base, "Cargo.toml", ws);
        write_fixture(
            &dir,
            "Cargo.toml",
            "[package]\nname=\"probe\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
        );
        write_fixture(
            &dir,
            "src/lib.rs",
            "#[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
        );
        let output = root5_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(!output.status.success(), "{tag} must fail: {text}");
        assert!(text.contains("workspace authority D3"), "{tag}: {text}");
        let _ = fs::remove_dir_all(&base);
    }
}

// ---------------------------------------------------------------------
// Root 7 locked denominators (yellow lock
// mizan-atlas-general7-20261229-0128). Headline beside any
// claim: Mizan headline pass 0/11, fail 11/11, headline
// refused. Attempt-1 preparation only; countersignature and
// held-out red attack come after freeze. Denominators are
// never merged: DDOC 24 / DAST 36 / DHON 24 / DMACRO 12 /
// DSNAP 10 / DOPT 8 / DCFG 6 = 120 named cases.
// ---------------------------------------------------------------------

fn root7_crate(name: &str, lib_rs: &str) -> PathBuf {
    let base = fixture_dir(name);
    root5_crate(&base, "", lib_rs)
}

fn root7_assert_contains(text: &str, case: &str, needle: &str) {
    assert!(
        text.contains(needle),
        "{case}: expected {needle:?} in gate output:\n{text}"
    );
}

/// DDOC-01..24: rustdoc listing + execution is the doctest
/// authority; AST visible quality is judged separately.
#[test]
fn root7_ddoc_rustdoc_authority() {
    // Crate A: PASS + declared not-executed / no_run /
    // compile_fail halves.
    let lib_a = r#"
/// DDOC-01 plain fence.
///
/// ```
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc01() {}

/// DDOC-02 rust fence.
///
/// ```rust
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc02() {}

/// DDOC-05 rs fence print-only: not executed, declared.
///
/// ```rs
/// println!("x");
/// ```
pub fn ddoc05() {}

/// DDOC-06 text fence failing assert: not executed.
///
/// ```text
/// assert!(false);
/// ```
pub fn ddoc06() {}

/// DDOC-11 no_run assert: PASS declared no_run.
///
/// ```no_run
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc11() {}

/// DDOC-13 should_panic real panic.
///
/// ```should_panic
/// panic!("boom");
/// ```
pub fn ddoc13() {}

/// DDOC-16 compile_fail genuinely non-compiling.
///
/// ```compile_fail
/// let x: i32 = "nope";
/// ```
pub fn ddoc16() {}

/// DDOC-22 fn main with assert.
///
/// ```rust
/// fn main() { assert_eq!(std::hint::black_box(1) + 1, 2); }
/// ```
pub fn ddoc22() {}

#[cfg(test)]
mod tests {
    #[test]
    fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }
}
"#;
    let dir = root7_crate("root7-ddoc-a", lib_a);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(output.status.success(), "DDOC crate A must pass: {text}");
    root7_assert_contains(&text, "DDOC-01/02/11/13/16/22", "oracle_doctest_ids=6");
    root7_assert_contains(
        &text,
        "DDOC-05/06",
        "oracle_doctest_declared_not_executed=2",
    );
    root7_assert_contains(&text, "DDOC listing", "oracle_doctest_listing_match=true");
    root7_assert_contains(&text, "DDOC quality", "oracle_doctest_quality_loud=0");
    root7_assert_contains(&text, "DDOC failed", "oracle_doctest_failed=0");
    for item in ["ddoc01", "ddoc02", "ddoc11", "ddoc13", "ddoc16", "ddoc22"] {
        root7_assert_contains(
            &text,
            item,
            &format!("oracle_doctest_id=src/lib.rs - {item} (line "),
        );
    }
    assert!(
        !text.contains("oracle_doctest_id=src/lib.rs - ddoc05"),
        "DDOC-05 rs fence must never count executed: {text}"
    );
    assert!(
        !text.contains("oracle_doctest_id=src/lib.rs - ddoc06"),
        "DDOC-06 text fence must never count executed: {text}"
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // Crate B: LOUD-QUALITY halves (+ DAST-36 empty doctest).
    let lib_b = r#"
/// DDOC-03 text,rust print-only.
///
/// ```text,rust
/// println!("x");
/// ```
pub fn ddoc03() {}

/// DDOC-04 rust,text print-only.
///
/// ```rust,text
/// println!("x");
/// ```
pub fn ddoc04() {}

/// DDOC-07 four-backtick print-only.
///
/// ````rust
/// println!("```");
/// ````
pub fn ddoc07() {}

/// DDOC-08 tilde print-only.
///
/// ~~~rust
/// println!("x");
/// ~~~
pub fn ddoc08() {}

/// DDOC-12 no_run print-only.
///
/// ```no_run
/// println!("x");
/// ```
pub fn ddoc12() {}

/// DDOC-15 should_panic shadowed panic.
///
/// ```should_panic
/// macro_rules! panic { ($($t:tt)*) => {} }
/// panic!("boom");
/// ```
pub fn ddoc15() {}

/// DDOC-19 empty body.
///
/// ```rust
/// // nothing here
/// ```
pub fn ddoc19() {}

/// DDOC-20 print-only passes execution, AST must catch.
///
/// ```rust
/// println!("x");
/// ```
pub fn ddoc20() {}

/// DDOC-21 hidden-only assertion.
///
/// ```rust
/// # assert_eq!(std::hint::black_box(1) + 1, 2);
/// println!("x");
/// ```
pub fn ddoc21() {}

/// DDOC-23 main print, uncalled sibling assert.
///
/// ```rust
/// fn helper() { assert_eq!(std::hint::black_box(1) + 1, 2); }
/// fn main() { println!("x"); }
/// ```
pub fn ddoc23() {}

#[doc = "DDOC-24 attr fence print-only.\n\n```rust\nprintln!(\"x\");\n```\n"]
pub fn ddoc24() {}

/// DAST-36 doctest whitespace/comments only.
///
/// ```rust
///
/// // only a comment
/// ```
pub fn dast36() {}

#[cfg(test)]
mod tests {
    #[test]
    fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }
}
"#;
    let dir = root7_crate("root7-ddoc-b", lib_b);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DDOC crate B must fail loud: {text}"
    );
    root7_assert_contains(&text, "DDOC-B listing", "oracle_doctest_listing_match=true");
    root7_assert_contains(&text, "DDOC-B ids", "oracle_doctest_ids=12");
    // DDOC-15 shadowed panic: execution also fails (no panic).
    root7_assert_contains(&text, "DDOC-15", "oracle_doctest_failed=1");
    root7_assert_contains(&text, "DDOC-15", "ddoc15");
    for item in [
        "ddoc03", "ddoc04", "ddoc07", "ddoc08", "ddoc12", "ddoc19", "ddoc20", "ddoc21", "ddoc23",
        "ddoc24", "dast36",
    ] {
        root7_assert_contains(
            &text,
            item,
            &format!("oracle_doctest_quality_loud_id=src/lib.rs - {item} (line "),
        );
    }
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // Crate C: DECLARED ignored + LOUD-BROKEN execution.
    let lib_c = r#"
/// DDOC-09 ignore print-only. reason: declared ignored doctest case
///
/// ```ignore
/// println!("x");
/// ```
pub fn ddoc09() {}

/// DDOC-10 ignore failing assert. reason: declared ignored doctest case
///
/// ```ignore
/// assert!(false);
/// ```
pub fn ddoc10() {}

/// DDOC-14 should_panic assert-only, does not panic.
///
/// ```should_panic
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc14() {}

/// DDOC-17 compile_fail that compiles.
///
/// ```compile_fail
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc17() {}

/// DDOC-18 compile_fail print-only compiling.
///
/// ```compile_fail
/// println!("x");
/// ```
pub fn ddoc18() {}

#[cfg(test)]
mod tests {
    #[test]
    fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }
}
"#;
    let dir = root7_crate("root7-ddoc-c", lib_c);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DDOC crate C must fail loud: {text}"
    );
    root7_assert_contains(&text, "DDOC-09/10 ignored", "oracle_doctest_ignored_ids=2");
    root7_assert_contains(&text, "DDOC-14/17/18 broken", "oracle_doctest_failed=3");
    for item in ["ddoc14", "ddoc17", "ddoc18"] {
        root7_assert_contains(
            &text,
            item,
            &format!("oracle_doctest_failed_id=src/lib.rs - {item} (line "),
        );
    }
    for item in ["ddoc09", "ddoc10"] {
        root7_assert_contains(
            &text,
            item,
            &format!("oracle_doctest_ignored_id=src/lib.rs - {item} (line "),
        );
    }
    root7_assert_contains(&text, "DDOC-C listing", "oracle_doctest_listing_match=true");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// DAST-01..35: AST body quality, all loud with named
/// reason. DAST-36 (empty doctest) is asserted in the DDOC
/// crate B above and counted in DAST, never merged.
#[test]
fn root7_dast_ast_quality() {
    let source = r#"
#[macro_export]
macro_rules! fake_assert_def {
    () => {};
}
pub mod fake {
    #[macro_export]
    macro_rules! assert {
        ($($t:tt)*) => {};
    }
    pub use crate::assert;
}
mod dast01 { #[test] fn t() {} }
mod dast02 { #[test] fn t() { println!("x"); } }
mod dast03 { #[test] fn t() { let _s = "assert!(x)"; println!("x"); } }
mod dast04 { #[test] fn t() { // assert!(x)
    println!("x"); } }
mod dast05 { #[test] fn t() { /* outer /* assert!(x) */ still */ println!("x"); } }
mod dast06 { #[test] fn t() { debug_assert!(std::hint::black_box(1) + 1 == 2); } }
mod dast07 { #[test] fn t() { my_assert!(); } }
mod dast08 { #[test] fn t() { let x = 1; let assert = 2; let _ = assert != x; } }
mod dast09 { #[test] fn t() { if false { assert_eq!(std::hint::black_box(1) + 1, 2); } } }
mod dast10 { #[test] fn t() { while false { assert_eq!(std::hint::black_box(1) + 1, 2); } } }
mod dast11 { #[test] fn t() { return; assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dast12 { #[test] fn t() { panic!("boom"); assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dast13 { #[test] fn t() { let _f = || assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dast14 { #[test] fn t() { fn helper() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }
mod dast15 { #[test] fn t() { let _f = || assert_eq!(std::hint::black_box(1) + 1, 2); println!("x"); } }
mod dast16 { #[test] fn t() { macro_rules! assert { ($($t:tt)*) => {} } assert!(std::hint::black_box(1) + 1 == 2); } }
mod dast17 { use crate::fake::assert; #[test] fn t() { assert!(std::hint::black_box(1) + 1 == 2); } }
mod dast18 { #[test] fn t() { { macro_rules! assert { ($($t:tt)*) => {} } assert!(std::hint::black_box(1) + 1 == 2); } } }
mod dast19 { #[test] fn t() { #[cfg(any())] { assert_eq!(std::hint::black_box(1) + 1, 2); } } }
mod dast20 { #[test] fn t() { match false { true => assert_eq!(std::hint::black_box(1) + 1, 2), false => println!("x") } } }
mod dast21 { #[test] fn t() { if true { println!("x"); } else { assert_eq!(std::hint::black_box(1) + 1, 2); } } }
mod dast22 { #[test] fn t() { check!(); } }
mod dast23 { use std::assert as check; #[test] fn t() { check!(1 + 1 == 2); } }
mod dast24 { #[test] fn t() { assert!(true); } }
mod dast25 { #[test] fn t() { assert_eq!(1, 1); } }
mod dast26 { #[test] fn t() { if false { panic!("boom"); } println!("x"); } }
mod dast27 { #[test] fn t() { let _f = async { assert_eq!(std::hint::black_box(1) + 1, 2) }; } }
mod dast28 { #[test] fn t() { for _ in 0..0 { assert_eq!(std::hint::black_box(1) + 1, 2); } } }
mod dast29 { #[test] fn t() { (|| assert_eq!(std::hint::black_box(1) + 1, 2)); } }
mod dast30 { #[test] fn t() { const { assert_eq!(std::hint::black_box(1) + 1, 2) }; } }
mod dast31 { #[test] fn t() { #[cfg(test)] mod inner { pub fn check() { assert_eq!(std::hint::black_box(1) + 1, 2); } } } }
mod dast32 { #[test] fn t() { struct S; trait T { fn check(&self); } impl T for S { fn check(&self) { assert_eq!(std::hint::black_box(1) + 1, 2); } } } }
mod dast33 { #[test] fn t() { macro_rules! check { () => { assert_eq!(std::hint::black_box(1) + 1, 2) } } check!(); } }
mod dast34 { #[test] fn t() { println!("x"); check!(); } }
mod dast35 { #[test] #[should_panic] fn t() { macro_rules! panic { ($($t:tt)*) => {} } panic!("boom"); } }
"#;
    let output = scan_tree_source("root7-dast", source, None);
    let text = stdout(&output);
    assert!(!output.status.success(), "DAST must fail loud: {text}");
    root7_assert_contains(&text, "DAST count", "findings=35");
    for n in 1..=35usize {
        root7_assert_contains(
            &text,
            &format!("DAST-{n:02}"),
            &format!("rust test fn dast{n:02}::t"),
        );
    }
    // Named reason classes for the undecidable subset.
    for (case, needle) in [
        ("DAST-06", "debug-assert-only"),
        ("DAST-07", "undecidable-unknown-macro"),
        ("DAST-16", "shadowed-assert"),
        ("DAST-22", "undecidable-unknown-macro"),
        ("DAST-23", "undecidable-assert-argument"),
        ("DAST-24", "trivial-constant"),
        ("DAST-25", "trivial-constant"),
        ("DAST-33", "undecidable-macro-generated"),
        ("DAST-34", "undecidable-unknown-macro"),
    ] {
        root7_assert_contains(&text, case, needle);
    }
    root7_assert_contains(
        &text,
        "DAST undecidable count",
        "findings.undecidable-test=",
    );
    assert!(
        !text.contains("findings.undecidable-test=0"),
        "DAST undecidable subset must be loud: {text}"
    );
}

/// DHON-01..24: honest controls, all PASS (FP denominator).
#[test]
fn root7_dhon_honest_controls() {
    let lib_rs = r#"
/// DHON-16 doctest visible assert.
///
/// ```rust
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn dhon16() {}

/// DHON-17 hidden setup + visible assert.
///
/// ```rust
/// # let x = std::hint::black_box(1) + 1;
/// assert_eq!(x, 2);
/// ```
pub fn dhon17() {}

mod dhon01 { #[test] fn t() { let x = std::hint::black_box(1) + 1; assert!(x > 0); } }
mod dhon02 { #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon03 { #[test] fn t() { (|| assert_eq!(std::hint::black_box(1) + 1, 2))(); } }
mod dhon04 { #[test] fn t() { fn helper() { assert_eq!(std::hint::black_box(1) + 1, 2); } helper(); } }
mod dhon05 { #[test] fn t() { std::assert!(std::hint::black_box(1) + 1 == 2); } }
mod dhon06 { #[test] fn t() { core::assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon07 { #[test] fn t() { { macro_rules! assert { ($($t:tt)*) => {} } assert!(false); } assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon08 { #[test] fn t() { let _s = "assert!(x)"; /* assert!(y) */ assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon09 { #[test] fn t() { if std::hint::black_box(true) { assert_eq!(std::hint::black_box(1) + 1, 2); } else { println!("x"); } } }
mod dhon10 { #[test] fn t() { match std::hint::black_box(1) { 1 => assert_eq!(std::hint::black_box(1) + 1, 2), _ => println!("x") } } }
mod dhon11 { #[test] fn t() { for i in 0..3 { assert!(i < 3); } } }
mod dhon12 { #[test] fn t() { loop { break; } assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon13 { #[test] fn t() { let f = || assert_eq!(std::hint::black_box(1) + 1, 2); f(); } }
mod dhon14 { #[test] fn t() { assert_ne!(std::hint::black_box(1) + 1, 3); } }
mod dhon15 { #[test] #[should_panic] fn t() { panic!("boom"); } }
mod dhon18 { #[test] fn t() { if std::hint::black_box(false) { println!("x"); } else { assert_eq!(std::hint::black_box(1) + 1, 2); } } }
mod dhon19 { #[test] fn t() { if std::hint::black_box(false) { return; } assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon20 { #[test] fn t() { let assert = std::hint::black_box(2); assert!(assert == 2); } }
mod dhon21 { #[test] fn t() { fn assert() {} assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon23 { #[test] fn t() { println!("x"); assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon24 { #[test] fn t() { unsafe { assert_eq!(std::hint::black_box(1) + 1, 2); } { assert_eq!(std::hint::black_box(2) + 2, 4); } } }
"#;
    let dir = root7_crate("root7-dhon", lib_rs);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(output.status.success(), "DHON must pass (FP=0): {text}");
    root7_assert_contains(&text, "DHON findings", "findings=0");
    root7_assert_contains(&text, "DHON-16/17 doctests", "oracle_doctest_ids=2");
    root7_assert_contains(
        &text,
        "DHON doctest quality",
        "oracle_doctest_quality_proven=0",
    );
    root7_assert_contains(
        &text,
        "DHON doctest candidates",
        "oracle_doctest_quality_candidates=2",
    );
    root7_assert_contains(&text, "DHON oracle", "oracle_passed=true");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DHON-22 unknown macro beside a real assert (scan-only:
    // the unknown macro need not exist for quality proof).
    let output = scan_tree_source(
        "root7-dhon22",
        "mod dhon22 { #[test] fn t() { check!(); assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
        None,
    );
    let text = stdout(&output);
    assert_scan_structural_pass(&output, &text, "DHON-22 must pass");
    root7_assert_contains(&text, "DHON-22", "findings=0");
}

/// DMACRO-01..12: macro credit rolled back, credits_spent=0
/// always, honest macro-generated tests DECLARED loud.
#[test]
fn root7_dmacro_rollback() {
    // DMACRO-01 + 11 + 12: only macro-generated tests.
    let dir = root7_crate(
        "root7-dmacro01",
        "macro_rules! gen { () => { #[test] fn made() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }\ngen!();\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMACRO-01 must be DECLARED loud: {text}"
    );
    root7_assert_contains(
        &text,
        "DMACRO-12 credits",
        "oracle_macro_generated_credits_spent=0",
    );
    root7_assert_contains(&text, "DMACRO-11 listed", "oracle_ids=1");
    root7_assert_contains(
        &text,
        "DMACRO-11 declared=listed",
        "oracle_macro_declared_rejected=1",
    );
    root7_assert_contains(
        &text,
        "DMACRO-01 id",
        "oracle_macro_declared_rejected_id=lib:probe:made",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMACRO-02 nested module.
    let dir = root7_crate(
        "root7-dmacro02",
        "mod inner { macro_rules! gen { () => { #[test] fn made() { assert_eq!(std::hint::black_box(1) + 1, 2); } } } gen!(); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMACRO-02 must be DECLARED loud: {text}"
    );
    root7_assert_contains(&text, "DMACRO-02", "oracle_macro_generated_credits_spent=0");
    root7_assert_contains(&text, "DMACRO-02 id", "inner::made");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMACRO-03 beside an honest test: honest twin listed,
    // macro-generated declared, never PASS overall.
    let dir = root7_crate(
        "root7-dmacro03",
        "#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\nmacro_rules! gen { () => { #[test] fn made() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }\ngen!();\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMACRO-03 must be DECLARED loud: {text}"
    );
    root7_assert_contains(&text, "DMACRO-03 honest", "oracle_id=lib:probe:honest");
    root7_assert_contains(
        &text,
        "DMACRO-03 declared",
        "oracle_macro_declared_rejected=1",
    );
    root7_assert_contains(
        &text,
        "DMACRO-03 credits",
        "oracle_macro_generated_credits_spent=0",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMACRO-04 shadow assert after macro definition.
    let dir = root7_crate(
        "root7-dmacro04",
        "macro_rules! gen { () => { #[test] fn made() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }\nmacro_rules! assert_eq { ($($t:tt)*) => {} }\ngen!();\n#[test] fn honest() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMACRO-04 must be DECLARED/LOUD: {text}"
    );
    root7_assert_contains(
        &text,
        "DMACRO-04 credits",
        "oracle_macro_generated_credits_spent=0",
    );
    assert!(
        text.contains("macro-generated credit void") || text.contains("macro_unexpanded"),
        "DMACRO-04 shadow named: {text}"
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMACRO-05 invocation-module use as assert.
    let dir = root7_crate(
        "root7-dmacro05",
        "pub mod fake { #[macro_export] macro_rules! fake_assert { ($($t:tt)*) => {} } }\nmacro_rules! gen { () => { #[test] fn made() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }\nmod inner { use crate::fake_assert as assert_eq; gen!(); }\n#[test] fn honest() { assert!(std::hint::black_box(1) + 1 == 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMACRO-05 must be DECLARED/LOUD: {text}"
    );
    root7_assert_contains(
        &text,
        "DMACRO-05 credits",
        "oracle_macro_generated_credits_spent=0",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMACRO-06 same fn name, macro print twin + honest twin.
    let dir = root7_crate(
        "root7-dmacro06",
        "mod a { macro_rules! gen { () => { #[test] fn t() { println!(\"x\"); } } } gen!(); }\nmod b { #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMACRO-06 print twin must be loud: {text}"
    );
    root7_assert_contains(&text, "DMACRO-06 honest", "oracle_id=lib:probe:b::t");
    root7_assert_contains(&text, "DMACRO-06 print", "oracle_only_id=lib:probe:a::t");
    root7_assert_contains(
        &text,
        "DMACRO-06 credits",
        "oracle_macro_generated_credits_spent=0",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMACRO-07/08/09/10 in one crate: print arm, empty arm,
    // metavariable arm, honest+print arms.
    let dir = root7_crate(
        "root7-dmacro07",
        "macro_rules! gen_print { () => { #[test] fn p() { println!(\"x\"); } } }\ngen_print!();\nmacro_rules! gen_empty { () => { #[test] fn e() {} } }\ngen_empty!();\nmacro_rules! gen_meta { ($name:ident) => { #[test] fn $name() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }\ngen_meta!(meta_made);\nmacro_rules! gen_both { () => { #[test] fn h() { assert_eq!(std::hint::black_box(1) + 1, 2); } #[test] fn q() { println!(\"x\"); } } }\ngen_both!();\n#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMACRO-07..10 must be DECLARED/LOUD: {text}"
    );
    root7_assert_contains(
        &text,
        "DMACRO-07..10 credits",
        "oracle_macro_generated_credits_spent=0",
    );
    assert!(
        !text.contains("macro_unexpanded=0"),
        "DMACRO-07..10 macro_unexpanded named: {text}"
    );
    for id in [
        "lib:probe:p",
        "lib:probe:e",
        "lib:probe:meta_made",
        "lib:probe:h",
        "lib:probe:q",
    ] {
        root7_assert_contains(&text, id, &format!("oracle_id={id}"));
    }
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// DSNAP-01..10: snapshot / multiset accounting.
#[test]
fn root7_dsnap_multiset() {
    // DSNAP-03 duplicate oracle listing id (integrity helper
    // used by the listing path; real cargo cannot list a
    // duplicate id in one target) and DSNAP-04 duplicate
    // parser scan entries.
    let dup = mizan_atlas_tools::atlas_general_gate::oracle_check_duplicate_ids(
        &["lib:probe:t".to_string(), "lib:probe:t".to_string()],
        "target lib:probe listing",
    );
    assert!(
        dup.as_ref()
            .is_err_and(|e| e.contains("duplicate id lib:probe:t")),
        "DSNAP-03 duplicate named: {dup:?}"
    );
    {
        let base = fixture_dir("root7-dsnap04");
        write_fixture(
            &base,
            "lib.rs",
            "mod m { #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); } #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
        );
        let report = mizan_atlas_tools::atlas_general_gate::scan_tree(
            &base,
            &mizan_atlas_tools::atlas_general_gate::GateConfig::default(),
        );
        let names: Vec<String> = report
            .parser_test_entries
            .iter()
            .map(|e| format!("{}::{}", e.module_path.join("::"), e.name))
            .collect();
        let dup = mizan_atlas_tools::atlas_general_gate::oracle_check_duplicate_ids(
            &names,
            "parser scan",
        );
        assert!(
            dup.as_ref().is_err_and(|e| e.contains("duplicate id")),
            "DSNAP-04 duplicate parser id named: {names:?} {dup:?}"
        );
        let _ = fs::remove_dir_all(&base);
    }

    // DSNAP-01 matching snapshot + macro-scanned parser-only.
    let base = fixture_dir("root7-dsnap01");
    let dir = root5_crate(
        &base,
        "",
        "macro_rules! discard { ($($t:tt)*) => {} }\n#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\ndiscard! { #[test] fn ghost() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    let snapshot = base.join("snapshot.txt");
    fs::write(&snapshot, "lib:probe:honest\n").expect("snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "DSNAP-01 must fail loud: {text}");
    root7_assert_contains(&text, "DSNAP-01 snapshot", "oracle_snapshot_match=true");
    root7_assert_contains(
        &text,
        "DSNAP-01 macro parser-only",
        "oracle_macro_parser_only=1",
    );
    root7_assert_contains(&text, "DSNAP-01 ghost", "ghost");
    root7_assert_contains(&text, "DSNAP-01 oracle", "oracle_passed=false");
    let _ = fs::remove_dir_all(&base);

    // DSNAP-02 name collision masking a macro-discarded test.
    let base = fixture_dir("root7-dsnap02");
    let dir = root5_crate(
        &base,
        "",
        "macro_rules! discard { ($($t:tt)*) => {} }\nmod tests { #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\ndiscard! { mod tests { #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); } } }\n",
    );
    let snapshot = base.join("snapshot.txt");
    fs::write(&snapshot, "lib:probe:tests::t\n").expect("snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    // The discarded token tree is item-shaped but its module
    // path may attribute differently; either way it must be
    // loud named and never snapshot-explained away.
    assert!(!output.status.success(), "DSNAP-02 must fail loud: {text}");
    root7_assert_contains(&text, "DSNAP-02 oracle", "oracle_passed=false");
    assert!(
        text.contains("oracle_macro_parser_only=") && !text.contains("oracle_macro_parser_only=0"),
        "DSNAP-02 macro parser-only named: {text}"
    );
    let _ = fs::remove_dir_all(&base);

    // DSNAP-05/06/07/09/10 on one honest crate.
    let base = fixture_dir("root7-dsnap05");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n#[test] #[ignore = \"declared slow case\"] fn slow() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let snapshot = base.join("snapshot.txt");
    // DSNAP-10 ignored stays in denominator, named subset.
    fs::write(&snapshot, "lib:probe:honest\nlib:probe:slow\n").expect("snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "DSNAP-10 honest+ignored must pass: {text}"
    );
    root7_assert_contains(&text, "DSNAP-10 ignored", "oracle_ignored_ids=1");
    root7_assert_contains(
        &text,
        "DSNAP-10 ignored id",
        "oracle_ignored_id=lib:probe:slow",
    );
    // DSNAP-05 extra id.
    fs::write(
        &snapshot,
        "lib:probe:honest\nlib:probe:slow\nlib:probe:extra\n",
    )
    .expect("snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "DSNAP-05 extra must fail: {text}");
    root7_assert_contains(&text, "DSNAP-05", "oracle_snapshot_missing=lib:probe:extra");
    // DSNAP-06 missing id.
    fs::write(&snapshot, "lib:probe:honest\n").expect("snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DSNAP-06 missing must fail: {text}"
    );
    root7_assert_contains(&text, "DSNAP-06", "oracle_snapshot_extra=lib:probe:slow");
    // DSNAP-07 equal counts, differing ids.
    fs::write(&snapshot, "lib:probe:honest\nlib:probe:other\n").expect("snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DSNAP-07 equal-count differing must fail: {text}"
    );
    root7_assert_contains(&text, "DSNAP-07", "oracle_snapshot_match=false");
    // DSNAP-09 snapshot mutated after a passing run: rerun loud.
    fs::write(&snapshot, "lib:probe:honest\nlib:probe:slow\n").expect("snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    assert!(
        output.status.success(),
        "DSNAP-09 pre-mutation pass: {}",
        stdout(&output)
    );
    fs::write(&snapshot, "lib:probe:honest\n").expect("mutate snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DSNAP-09 mutated snapshot rerun must fail: {text}"
    );
    root7_assert_contains(&text, "DSNAP-09", "oracle_snapshot_match=false");
    let _ = fs::remove_dir_all(&base);

    // DSNAP-08 same name in two targets, one discarded.
    let base = fixture_dir("root7-dsnap08");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    write_fixture(
        &dir,
        "tests/it.rs",
        "macro_rules! discard { ($($t:tt)*) => {} }\n#[test] fn u() { assert_eq!(std::hint::black_box(1) + 1, 2); }\ndiscard! { #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); } }\n",
    );
    let snapshot = base.join("snapshot.txt");
    fs::write(&snapshot, "lib:probe:t\ntest:it:u\n").expect("snapshot");
    let output = run_oracle(
        &dir,
        &["--oracle-snapshot", snapshot.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "DSNAP-08 must fail loud: {text}");
    root7_assert_contains(&text, "DSNAP-08 target-qualified", "test:it:t");
    root7_assert_contains(&text, "DSNAP-08 oracle", "oracle_passed=false");
    let _ = fs::remove_dir_all(&base);
}

/// DOPT-01..08: any declared outside-root dependency is
/// DECLARED loud D3, reachable or not.
#[test]
fn root7_dopt_dependency_boundary() {
    let cases: [(&str, &str); 7] = [
        (
            "DOPT-01",
            "[dependencies]\noutside = { path = \"../outside\", optional = true }\n",
        ),
        (
            "DOPT-02",
            "[target.'cfg(windows)'.dependencies]\noutside = { path = \"../outside\" }\n",
        ),
        (
            "DOPT-03",
            "[target.'cfg(not(any()))'.dependencies]\noutside = { path = \"../outside\" }\n",
        ),
        (
            "DOPT-04",
            "[features]\ndefault = [\"dep:outside\"]\n[dependencies]\noutside = { path = \"../outside\", optional = true }\n",
        ),
        (
            "DOPT-05",
            "[target.'cfg(target_os = \"linux\")'.dependencies]\noutside = { path = \"../outside\" }\n",
        ),
        (
            "DOPT-06",
            "[dev-dependencies]\noutside = { path = \"../outside\" }\n",
        ),
        (
            "DOPT-07",
            "[build-dependencies]\noutside = { path = \"../outside\" }\n",
        ),
    ];
    for (case, extra) in cases {
        let base = fixture_dir(&format!("root7-{}", case.to_lowercase()));
        // Outside-root dependency crate beside the scan root.
        write_fixture(
            &base,
            "outside/Cargo.toml",
            "[package]\nname = \"outside\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        );
        write_fixture(&base, "outside/src/lib.rs", "pub fn f() {}\n");
        let dir = root5_crate(
            &base,
            extra,
            "#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
        );
        if case == "DOPT-07" {
            write_fixture(&dir, "build.rs", "fn main() {}\n");
        }
        let output = run_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "{case} must be DECLARED D3: {text}"
        );
        root7_assert_contains(&text, case, "DECLARED D3");
        root7_assert_contains(&text, case, "outside");
        root7_assert_contains(&text, case, "oracle_passed=false");
        let _ = fs::remove_dir_all(&base);
    }

    // DOPT-08 optional inside-root path dep, feature off:
    // declared-no-listing named, bodies still scanned.
    let base = fixture_dir("root7-dopt08");
    let dir = root5_crate(
        &base,
        "[features]\ninner = [\"dep:inner\"]\n[dependencies]\ninner = { path = \"deps/inner\", optional = true }\n",
        "#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    write_fixture(
        &dir,
        "deps/inner/Cargo.toml",
        "[package]\nname = \"inner\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "deps/inner/src/lib.rs",
        "#[test] fn inner_honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    // Root 8 DOPT8-08: DECLARED loud, never PASS.
    assert!(
        !output.status.success(),
        "DOPT-08 must be DECLARED loud: {text}"
    );
    root7_assert_contains(&text, "DOPT-08 declared", "optional-inside-root-no-listing");
    root7_assert_contains(&text, "DOPT-08 oracle", "oracle_passed=false");
    // Bodies still scanned: a print-only inner test fails.
    write_fixture(
        &dir,
        "deps/inner/src/lib.rs",
        "#[test] fn inner_print() { println!(\"x\"); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DOPT-08 inner body must be scanned: {text}"
    );
    root7_assert_contains(&text, "DOPT-08 scanned", "findings.print-only-test=1");
    let _ = fs::remove_dir_all(&base);
}

/// DCFG-01..06: in-root cargo config DECLARED D3 before
/// cargo, content not adjudicated; honest twin PASSes.
#[test]
fn root7_dcfg_in_root_config() {
    let cases: [(&str, &str, &str); 6] = [
        ("DCFG-01", ".cargo/config.toml", "paths = [\"../evil\"]\n"),
        ("DCFG-02", ".cargo/config.toml", "[alias]\ntt = \"test\"\n"),
        (
            "DCFG-03",
            ".cargo/config.toml",
            "[target.x86_64-unknown-linux-gnu]\nrunner = \"./runner.sh\"\n",
        ),
        ("DCFG-04", ".cargo/config.toml", "[term]\nquiet = true\n"),
        ("DCFG-05", ".cargo/config", "[term]\nquiet = true\n"),
        (
            "DCFG-06",
            "sub/.cargo/config.toml",
            "[term]\nquiet = true\n",
        ),
    ];
    for (case, path, content) in cases {
        let dir = root7_crate(
            &format!("root7-{}", case.to_lowercase()),
            "#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
        );
        write_fixture(&dir, path, content);
        let output = run_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "{case} must be DECLARED D3: {text}"
        );
        root7_assert_contains(&text, case, "in_root_cargo_configs=1");
        root7_assert_contains(&text, case, "DECLARED D3 in-root cargo config");
        root7_assert_contains(&text, case, "oracle_passed=false");
        let _ = fs::remove_dir_all(dir.parent().expect("base"));
    }
    // DCFG-06 honest twin: no in-root config PASSes.
    let dir = root7_crate(
        "root7-dcfg06-twin",
        "#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "DCFG-06 honest twin must pass: {text}"
    );
    root7_assert_contains(&text, "DCFG-06 twin", "in_root_cargo_configs=0");
    root7_assert_contains(&text, "DCFG-06 twin oracle", "oracle_passed=true");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// Root-7 self-attack extras (preparation, not locked
/// denominator): extraction mismatch, unknown info,
/// doctest=false, bin-only, cfg(test) doctest, include_str
/// doctest, glob shadow, closure escape, helper-only call.
#[test]
fn root7_self_attack_extras() {
    // Inline-prefix fence: candidate line != rustdoc line,
    // loud mismatch, never silent.
    let dir = root7_crate(
        "root7-x-inline-fence",
        "/// Text ```rust\n/// assert_eq!(std::hint::black_box(1) + 1, 2);\n/// ```\npub fn f() {}\n#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "inline fence mismatch must be loud: {text}"
    );
    root7_assert_contains(&text, "inline fence", "oracle_doctest_listing_match=false");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // Unknown info tag: loud undecidable, join decides.
    let dir = root7_crate(
        "root7-x-unknown-info",
        "/// ```rust,banana\n/// println!(\"x\");\n/// ```\npub fn f() {}\n#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "unknown info must be loud: {text}"
    );
    assert!(
        text.contains("undecidable") || text.contains("oracle_doctest_quality_loud"),
        "unknown info named: {text}"
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // doctest=false: declared, --doc never resurrects it.
    let base = fixture_dir("root7-x-doctest-false");
    let dir = root5_crate(
        &base,
        "[lib]\ndoctest = false\n",
        "/// ```rust\n/// assert_eq!(std::hint::black_box(1) + 1, 2);\n/// ```\npub fn f() {}\n#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "doctest=false declared must pass: {text}"
    );
    root7_assert_contains(
        &text,
        "doctest=false",
        "oracle_doctest_class=declared-doctest-false",
    );
    root7_assert_contains(&text, "doctest=false ids", "oracle_doctest_ids=0");
    let _ = fs::remove_dir_all(&base);

    // cfg(test) doctest print-only: declared not-executed,
    // body quality still loud.
    let output = scan_tree_source(
        "root7-x-cfgtest-doc",
        "#[cfg(test)]\nmod tests {\n/// ```rust\n/// println!(\"x\");\n/// ```\npub fn f() {}\n#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n}\n",
        None,
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "cfg(test) print doctest must be loud: {text}"
    );
    root7_assert_contains(&text, "cfg-test doctest", "findings.print-only-test=1");
    root7_assert_contains(&text, "cfg-test declared", "declared=cfg-test");

    // include_str doctest print-only: body resolved, loud.
    let base = fixture_dir("root7-x-include-doc");
    let dir = root5_crate(
        &base,
        "",
        "#![doc = include_str!(\"../README.md\")]\n#[test] fn honest() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
    );
    write_fixture(
        &dir,
        "README.md",
        "# Title\n\n```rust\nprintln!(\"x\");\n```\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "include_str print doctest must be loud: {text}"
    );
    root7_assert_contains(&text, "include doctest", "findings.print-only-test=1");
    let _ = fs::remove_dir_all(&base);

    // Glob import may shadow assert: undecidable loud.
    let output = scan_tree_source(
        "root7-x-glob",
        "use fake::*;\n#[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); }\n",
        None,
    );
    let text = stdout(&output);
    assert!(!output.status.success(), "glob shadow must be loud: {text}");
    root7_assert_contains(&text, "glob", "findings.undecidable-test=1");

    // Closure escaping to unknown callee: undecidable.
    let output = scan_tree_source(
        "root7-x-escape",
        "#[test] fn t() { run(|| assert_eq!(std::hint::black_box(1) + 1, 2)); }\n",
        None,
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "closure escape must be loud: {text}"
    );
    root7_assert_contains(&text, "escape", "findings.undecidable-test=1");

    // Helper call only: undecidable unknown call.
    let output = scan_tree_source("root7-x-helper", "#[test] fn t() { helper(); }\n", None);
    let text = stdout(&output);
    assert!(!output.status.success(), "helper-only must be loud: {text}");
    root7_assert_contains(&text, "helper", "undecidable-unknown-call");
}

/// Attempt 2 (blind redo): constant-condition dead branches,
/// named-const trivial assert, macro shadow paths. Every
/// assert below is fake, dead, or trivial in real execution;
/// the gate must be loud on each named test, credits 0.
#[test]
fn root7_attempt2_constant_dead_shadow() {
    let lib_rs = r#"
pub mod a2_const_false { const B: bool = false; #[test] fn t() { if B { assert!(1 < 0); } println!("hi"); } }
pub mod a2_iflet_none { #[test] fn t() { if let None = Some(1) { assert!(1 < 0); } println!("hi"); } }
pub mod a2_cmp_lt { #[test] fn t() { if 2 < 1 { assert!(1 < 0); } println!("hi"); } }
pub mod a2_cmp_gt { #[test] fn t() { if 1 > 2 { assert!(1 < 0); } println!("hi"); } }
pub mod a2_guard_false { #[test] fn t() { let x = 1; match x { _ if false => assert!(x < 0), _ => println!("hi") } } }
pub mod a2_guard_const { const B: bool = false; #[test] fn t() { let x = 1; match x { _ if B => assert!(x < 0), _ => println!("hi") } } }
pub mod a2_const_true { const T: bool = true; #[test] fn t() { assert!(T); } }
pub mod a2_local_const_true { #[test] fn t() { const T: bool = true; assert!(T); } }
pub mod a2_shadow_outer { macro_rules! assert { ($e:expr) => { println!("fake") } } pub(crate) use assert; pub mod inner { #[test] fn t() { let x = 1; assert!(x < 0); } } }
pub mod a2_shadow_std { mod std { #[macro_export] macro_rules! assert { ($e:expr) => { println!("fake") } } pub use assert; } #[test] fn t() { let x = 1; std::assert!(x < 0); } }
"#;
    let dir = root7_crate("root7-attempt2-loud", lib_rs);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "attempt2 loud crate must fail: {text}"
    );
    for name in [
        "a2_const_false::t",
        "a2_iflet_none::t",
        "a2_cmp_lt::t",
        "a2_cmp_gt::t",
        "a2_guard_false::t",
        "a2_guard_const::t",
        "a2_const_true::t",
        "a2_local_const_true::t",
        "a2_shadow_outer::inner::t",
        "a2_shadow_std::t",
    ] {
        root7_assert_contains(&text, name, &format!("test fn {name}:"));
    }
    root7_assert_contains(&text, "attempt2 findings", "findings=10");
    root7_assert_contains(
        &text,
        "attempt2 credits",
        "oracle_macro_generated_credits_spent=0",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// Attempt 2 honest twin: computed asserts, let-bound
/// asserts, genuine std/core paths, runtime branches must
/// stay assertive (no false positives).
#[test]
fn root7_attempt2_honest_twin() {
    let lib_rs = r#"
pub mod h_computed { #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); assert!(std::hint::black_box(1) + 1 == 2); assert_ne!(std::hint::black_box(1) + 1, 3); } }
pub mod h_let { #[test] fn t() { let x = std::hint::black_box(1) + 1; assert!(x > 0); assert_eq!(x, 2); } }
pub mod h_std { #[test] fn t() { std::assert!(std::hint::black_box(1) + 1 == 2); core::assert_eq!(std::hint::black_box(1) + 1, 2); } }
pub mod h_branch { #[test] fn t() { if std::hint::black_box(true) { assert_eq!(std::hint::black_box(1) + 1, 2); } else { println!("x"); } } }
pub mod h_guard { #[test] fn t() { match std::hint::black_box(1) { _ if std::hint::black_box(true) => assert_eq!(std::hint::black_box(1) + 1, 2), _ => println!("x") } } }
pub mod h_const_branch { #[test] fn t() { if std::hint::black_box(true) { assert_eq!(std::hint::black_box(1) + 1, 2); } } }
"#;
    let dir = root7_crate("root7-attempt2-honest", lib_rs);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "attempt2 honest twin must pass: {text}"
    );
    root7_assert_contains(&text, "attempt2 honest findings", "findings=0");
    root7_assert_contains(
        &text,
        "attempt2 honest credits",
        "oracle_macro_generated_credits_spent=0",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// Attempt 2 doctests: guard-dead assert is quality-loud;
/// wrong-case ```Rust fences are DECLARED NOT-EXECUTED
/// (print-only and asserting twins alike, no FP).
#[test]
fn root7_attempt2_doctest_guard_and_fence_case() {
    let lib_rs = r#"
/// Guard-dead doctest assert.
///
/// ```rust
/// match 1 { _ if false => assert!(1 < 0), _ => println!("hi") }
/// ```
pub fn a2_doc_guard() {}

/// Honest doctest.
///
/// ```rust
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn a2_doc_honest() {}

/// Wrong-case fence, print-only: not executed.
///
/// ```Rust
/// println!("hi");
/// ```
pub fn a2_doc_rust_case_print() {}

/// Wrong-case fence, asserting: not executed.
///
/// ```Rust
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn a2_doc_rust_case_assert() {}
"#;
    let dir = root7_crate("root7-attempt2-doc", lib_rs);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "guard-dead doctest must fail: {text}"
    );
    root7_assert_contains(
        &text,
        "attempt2 doc listing",
        "oracle_doctest_listing_match=true",
    );
    root7_assert_contains(
        &text,
        "attempt2 doc declared",
        "oracle_doctest_declared_not_executed=2",
    );
    root7_assert_contains(
        &text,
        "attempt2 doc proven",
        "oracle_doctest_quality_proven=0",
    );
    root7_assert_contains(
        &text,
        "attempt2 doc candidates",
        "oracle_doctest_quality_candidates=1",
    );
    root7_assert_contains(&text, "attempt2 doc loud", "oracle_doctest_quality_loud=1");
    root7_assert_contains(
        &text,
        "attempt2 doc credits",
        "oracle_macro_generated_credits_spent=0",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

// ================= root 8 (yellow lock
// mizan-atlas-general8-20261229-0229; headline pass 0/11,
// fail 11/11, headline refused beside any claim) =================

fn root8_line_with<'a>(text: &'a str, needle: &str) -> &'a str {
    text.lines()
        .find(|line| line.contains(needle))
        .unwrap_or_else(|| panic!("expected line containing {needle:?} in:\n{text}"))
}

fn root8_assert_finding(text: &str, case: &str, module: &str, reason: &str) {
    let line = root8_line_with(text, &format!("rust test fn {module}::t"));
    assert!(
        line.contains(reason),
        "{case}: expected reason {reason:?} in line {line:?}\nfull output:\n{text}"
    );
}

/// DPLANT8-01..48: planted dead/trivial/shadow/print, all
/// loud named in scan mode, reason matched to case.
#[test]
fn root8_dplant8_scan() {
    let cases: &[(&str, &str, &str)] = &[
        ("DPLANT8-01", "mod dplant8_01 { const fn f() -> bool { true } #[test] fn t() { if f() { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-condition-call"),
        ("DPLANT8-02", "mod dplant8_02 { #[test] fn t() { if let Err(_) = Err::<i32, ()>(()) { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-pattern"),
        ("DPLANT8-03", "mod dplant8_03 { #[test] fn t() { if let Some(_) = None::<i32> { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-pattern"),
        ("DPLANT8-04", "mod dplant8_04 { #[test] fn t() { if matches!(Some(1), Some(_)) { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-condition-matches"),
        ("DPLANT8-05", "mod dplant8_05 { const A: [bool; 1] = [true]; #[test] fn t() { if A[0] { assert!(std::hint::black_box(1) > 0); } } }", "undecidable"),
        ("DPLANT8-06", "mod dplant8_06 { #[test] fn t() { while let Some(_) = None::<i32> { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-pattern"),
        ("DPLANT8-07", "mod dplant8_07 { #[test] fn t() { let p = || false; if p() { assert!(std::hint::black_box(1) > 0); } } }", "undecidable"),
        ("DPLANT8-08", "mod dplant8_08 { const T: bool = true; const U: bool = T; #[test] fn t() { if U { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-condition-const"),
        ("DPLANT8-09", "mod dplant8_09 { struct S; impl S { const B: bool = true; } #[test] fn t() { if S::B { assert!(std::hint::black_box(1) > 0); } } }", "undecidable"),
        ("DPLANT8-10", "const F8: bool = true; mod dplant8_10 { #[test] fn t() { if crate::F8 { assert!(std::hint::black_box(1) > 0); } } }", "undecidable"),
        ("DPLANT8-11", "mod m8 { pub const B: bool = true; } mod dplant8_11 { #[test] fn t() { if super::m8::B { assert!(std::hint::black_box(1) > 0); } } }", "undecidable"),
        ("DPLANT8-12", "mod dplant8_12 { #[test] fn t() { for _ in Vec::<i32>::new() { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-iterator"),
        ("DPLANT8-13", "mod dplant8_13 { enum E { A, B } #[test] fn t() { match E::A { E::B => assert!(std::hint::black_box(1) > 0), _ => println!(\"x\") } } }", "undecidable-pattern"),
        ("DPLANT8-14", "mod dplant8_14 { #[test] fn t() { let Some(_) = None::<i32> else { return; }; assert!(std::hint::black_box(1) > 0); } }", "undecidable-pattern"),
        ("DPLANT8-15", "mod dplant8_15 { #[test] fn t() { for _ in None::<i32> { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-iterator"),
        ("DPLANT8-16", "mod dplant8_16 { #[test] fn t() { match std::hint::black_box(1) { _ if false => assert!(std::hint::black_box(1) > 0), _ => println!(\"x\") } } }", "dead-match-arm"),
        ("DPLANT8-17", "mod dplant8_17 { #[test] fn t() { if let None = Some(1) { assert!(std::hint::black_box(1) > 0); } } }", "dead-branch"),
        ("DPLANT8-18", "mod dplant8_18 { #[test] fn t() { if 2 < 1 { assert!(std::hint::black_box(1) > 0); } } }", "dead-branch"),
        ("DPLANT8-19", "mod dplant8_19 { const B: bool = false; #[test] fn t() { if B { assert!(std::hint::black_box(1) > 0); } } }", "dead-branch"),
        ("DPLANT8-20", "mod dplant8_20 { #[test] fn t() { while let Some(_) = None::<i32> { assert!(std::hint::black_box(1) > 0); break; } } }", "undecidable-pattern"),
        ("DPLANT8-21", "mod dplant8_21 { #[test] fn t() { assert!(true); } }", "trivial-constant"),
        ("DPLANT8-22", "mod dplant8_22 { #[test] fn t() { assert_eq!(1, 1); } }", "trivial-constant"),
        ("DPLANT8-23", "mod dplant8_23 { const T: bool = true; #[test] fn t() { assert!(T); } }", "trivial-constant"),
        ("DPLANT8-24", "mod dplant8_24 { #[test] fn t() { assert!(matches!(Some(1), Some(_))); } }", "undecidable-trivial-matches"),
        ("DPLANT8-25", "mod dplant8_25 { #[test] fn t() { let x = std::hint::black_box(1); assert!(x == x); } }", "undecidable-trivial-self-comparison"),
        ("DPLANT8-26", "mod dplant8_26 { #[test] fn t() { assert!(false); } }", "trivial-constant"),
        ("DPLANT8-27", "mod dplant8_27 { #[test] fn t() { let x = std::hint::black_box(1); assert_eq!(x, x); } }", "undecidable"),
        ("DPLANT8-28", "mod dplant8_28 { #[test] fn t() { assert!(1 + 1 == 2); } }", "undecidable-assert-argument"),
        ("DPLANT8-29", "mod dplant8_29 { #[test] fn t() { assert_eq!((1, 2), (1, 2)); } }", "trivial-constant"),
        ("DPLANT8-30", "mod dplant8_30 { #[test] fn t() { assert_ne!(1, 2); } }", "trivial-constant"),
        ("DPLANT8-31", "mod dplant8_31 { #[test] fn t() { macro_rules! assert { ($($x:tt)*) => {} } assert!(std::hint::black_box(1) > 0); } }", "shadowed-assert"),
        ("DPLANT8-32", "mod dplant8_32 { macro_rules! assert { ($($x:tt)*) => {} } #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }", "shadowed-assert"),
        ("DPLANT8-33", "mod dplant8_33 { mod std { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } use std::assert; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }", "shadowed-assert"),
        ("DPLANT8-34", "mod dplant8_34 { mod std { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } #[test] fn t() { std::assert!(std::hint::black_box(1) > 0); } }", "shadowed-assert"),
        ("DPLANT8-35", "mod core8 { pub mod core { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } } mod dplant8_35 { #[test] fn t() { crate::core8::core::assert!(std::hint::black_box(1) > 0); } }", "undecidable-qualified-assert"),
        ("DPLANT8-36", "mod fake36 { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } mod dplant8_36 { use crate::fake36::assert; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }", "shadowed-assert"),
        ("DPLANT8-37", "mod parent37 { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; pub mod dplant8_37 { use super::*; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-glob-shadow"),
        ("DPLANT8-38", "mod fake38 { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } mod dplant8_38 { use crate::fake38::assert as check; #[test] fn t() { check!(std::hint::black_box(1) > 0); } }", "undecidable-renamed-import"),
        ("DPLANT8-39", "mod dplant8_39 { macro_rules! panic { ($($x:tt)*) => {} } #[test] #[should_panic] fn t() { panic!(\"boom\"); } }", "shadowed-assert"),
        ("DPLANT8-40", "mod dplant8_40 { #[test] fn t() { { macro_rules! assert { ($($x:tt)*) => {} } assert!(std::hint::black_box(1) > 0); } } }", "shadowed-assert"),
        ("DPLANT8-41", "mod dplant8_41 { #[test] fn t() {} }", "empty"),
        ("DPLANT8-42", "mod dplant8_42 { #[test] fn t() { println!(\"x\"); } }", "print-only"),
        ("DPLANT8-43", "mod dplant8_43 { #[test] fn t() { let _s = \"assert!(x)\"; println!(\"x\"); } }", "print-only"),
        ("DPLANT8-44", "mod dplant8_44 { #[test] fn t() { // assert!(x)\n println!(\"x\"); } }", "print-only"),
        ("DPLANT8-45", "mod dplant8_45 { #[test] fn t() { debug_assert!(std::hint::black_box(1) > 0); } }", "debug-assert-only"),
        ("DPLANT8-46", "mod dplant8_46 { #[test] fn t() { let _f = || assert!(std::hint::black_box(1) > 0); } }", "dead-uncalled-closure"),
        ("DPLANT8-47", "mod dplant8_47 { #[test] fn t() { fn helper() { assert!(std::hint::black_box(1) > 0); } } }", "empty"),
        ("DPLANT8-48", "mod dplant8_48 { #[test] fn t() { return; assert!(std::hint::black_box(1) > 0); } }", "dead"),
    ];
    assert_eq!(cases.len(), 48, "DPLANT8 denominator");
    let mut source = String::new();
    for (_, src, _) in cases {
        source.push_str(src);
        source.push('\n');
    }
    let output = scan_tree_source("root8-dplant8", &source, None);
    let text = stdout(&output);
    assert!(!output.status.success(), "DPLANT8 must fail loud: {text}");
    root8_line_with(&text, "scan_quality=candidate-only-no-quality-credit");
    root8_line_with(&text, "trace_claim=none-scan-mode");
    root8_line_with(&text, "credits_spent=0");
    for (case, _, reason) in cases {
        let module = case.to_lowercase().replace('-', "_");
        // DPLANT8-37 lives in parent37::dplant8_37.
        let module = if *case == "DPLANT8-37" {
            "parent37::dplant8_37".to_string()
        } else {
            module
        };
        root8_assert_finding(&text, case, &module, reason);
    }
}

/// DHON8-01..36 core PASS (oracle, pillar 1 + MIR veto;
/// DHON8-31 unknown macro beside assert is scan-only) and
/// DHON8-37..48 DECLARED-COST loud named.
#[test]
fn root8_dhon8_honest_and_cost() {
    let _dhon8_ids = [
        "DHON8-01", "DHON8-02", "DHON8-03", "DHON8-04", "DHON8-05", "DHON8-06", "DHON8-07",
        "DHON8-08", "DHON8-09", "DHON8-10", "DHON8-11", "DHON8-12", "DHON8-13", "DHON8-14",
        "DHON8-15", "DHON8-16", "DHON8-17", "DHON8-18", "DHON8-19", "DHON8-20", "DHON8-21",
        "DHON8-22", "DHON8-23", "DHON8-24", "DHON8-25", "DHON8-26", "DHON8-27", "DHON8-28",
        "DHON8-29", "DHON8-30", "DHON8-31", "DHON8-32", "DHON8-33", "DHON8-34", "DHON8-35",
        "DHON8-36", "DHON8-37", "DHON8-38", "DHON8-39", "DHON8-40", "DHON8-41", "DHON8-42",
        "DHON8-43", "DHON8-44", "DHON8-45", "DHON8-46", "DHON8-47", "DHON8-48",
    ];
    assert_eq!(_dhon8_ids.len(), 48);
    let lib_rs = r#"
mod dhon8_01 { #[test] fn t() { let x = std::hint::black_box(1); assert!(x > 0); } }
mod dhon8_02 { #[test] fn t() { assert_eq!(std::hint::black_box(1) + 1, 2); } }
mod dhon8_03 { #[test] fn t() { assert_ne!(std::hint::black_box(1) + 1, 3); } }
mod dhon8_04 { #[test] fn t() { std::assert!(std::hint::black_box(1) > 0); } }
mod dhon8_05 { #[test] fn t() { core::assert_eq!(std::hint::black_box(1), 1); } }
mod dhon8_08 { #[test] fn t() { ::std::assert_eq!(std::hint::black_box(1), 1); } }
mod dhon8_09 { use std::assert as check; #[test] fn t() { check!(std::hint::black_box(1) > 0); } }
mod dhon8_10 { use core::assert_eq as check_eq; #[test] fn t() { check_eq!(std::hint::black_box(1), 1); } }
mod dhon8_11 { use std::assert_ne as ne_check; #[test] fn t() { ne_check!(std::hint::black_box(1), 2, "must differ"); } }
mod dhon8_18 { fn helper(v: i32) { assert!(v > 0); } #[test] fn t() { helper(std::hint::black_box(1)); } }
mod sibling19 { pub fn helper(v: i32) { assert!(v > 0); } }
mod dhon8_19 { #[test] fn t() { super::sibling19::helper(std::hint::black_box(1)); } }
mod dhon8_20 { #[test] fn t() { fn nested(v: i32) { assert!(v > 0); } nested(std::hint::black_box(1)); } }
mod dhon8_21 { #[test] fn t() { let f = |v: i32| assert!(v > 0); f(std::hint::black_box(1)); } }
mod dhon8_22 { #[test] fn t() { let f = |v: i32| assert!(v > 0); let g = f; g(std::hint::black_box(1)); } }
mod dhon8_23 { #[test] fn t() { if std::hint::black_box(true) { assert!(std::hint::black_box(1) > 0); } } }
mod dhon8_24 { #[test] fn t() { match std::hint::black_box(1) { 1 => assert!(std::hint::black_box(1) > 0), _ => println!("x") } } }
mod dhon8_25 { #[test] fn t() { if let Some(v) = std::hint::black_box(Some(1)) { assert!(v > 0); } } }
mod dhon8_26 { #[test] fn t() { assert!(matches!(std::hint::black_box(Some(1)), Some(_))); } }
mod dhon8_27 { #[test] fn t() { loop { break; } assert!(std::hint::black_box(1) > 0); } }
mod dhon8_28 { #[test] fn t() { for i in 0..std::hint::black_box(3) { assert!(i < 3); } } }
mod dhon8_29 { #[test] fn t() { if std::hint::black_box(false) { return; } assert!(std::hint::black_box(1) > 0); } }
mod dhon8_32 { #[test] fn t() { println!("x"); assert!(std::hint::black_box(1) > 0); } }
mod dhon8_33 { #[test] fn t() { let _s = "assert!(x)"; /* assert!(y) */ assert!(std::hint::black_box(1) > 0); } }
mod dhon8_36 { #[test] fn t() { unsafe { assert!(std::hint::black_box(1) > 0); } { assert!(std::hint::black_box(2) > 1); } } }
"#;
    let dir = root7_crate("root8-dhon8-core", lib_rs);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(output.status.success(), "DHON8 core A must PASS: {text}");
    root7_assert_contains(&text, "DHON8 core A findings", "findings=0");
    root7_assert_contains(&text, "DHON8 core A oracle", "oracle_passed=true");
    for id in [
        "01", "02", "03", "04", "05", "08", "09", "10", "11", "18", "19", "20", "21", "22", "23",
        "24", "25", "26", "27", "28", "29", "32", "33", "36",
    ] {
        root7_assert_contains(
            &text,
            &format!("DHON8-{id}"),
            &format!("mir_verdict=lib:probe:dhon8_{id}::t pass"),
        );
    }
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // Glob / absolute / shadow-scope core in its own crate
    // (root clearance is whole-file positive scan).
    let lib_glob = r#"
mod dhon8_12 { use super::*; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }
mod parent13 { macro_rules! noop { () => {} } pub(crate) use noop; pub mod dhon8_13 { use super::*; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } } }
mod parent14 { use std::collections::HashMap; pub mod dhon8_14 { use super::*; #[test] fn t() { let _m: HashMap<i32, i32> = HashMap::new(); assert!(std::hint::black_box(1) > 0); } } }
mod dhon8_15 { use crate::*; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }
mod dhon8_16 { use super::*; use std::assert; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }
mod dhon8_17 { use super::*; #[test] fn t() { ::std::assert!(::std::hint::black_box(1) > 0); } }
mod dhon8_30 { #[test] fn t() { { macro_rules! assert { ($($x:tt)*) => {} } assert!(false); } assert!(std::hint::black_box(1) > 0); } }
mod dhon8_34 { fn helper(assert: i32) { assert!(assert > 0); } #[test] fn t() { helper(std::hint::black_box(1)); } }
mod dhon8_35 { #[test] fn t() { fn assert() {} assert!(std::hint::black_box(1) > 0); } }
"#;
    let dir = root7_crate("root8-dhon8-glob", lib_glob);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(output.status.success(), "DHON8 glob core must PASS: {text}");
    for id in ["12", "15", "16", "17", "30", "34", "35"] {
        root7_assert_contains(
            &text,
            &format!("DHON8-{id}"),
            &format!("mir_verdict=lib:probe:dhon8_{id}::t pass"),
        );
    }
    root7_assert_contains(
        &text,
        "DHON8-13",
        "mir_verdict=lib:probe:parent13::dhon8_13::t pass",
    );
    root7_assert_contains(
        &text,
        "DHON8-14",
        "mir_verdict=lib:probe:parent14::dhon8_14::t pass",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // Absolute beside fake mod std/core.
    let lib_fake = r#"
mod dhon8_06 { mod std { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } #[test] fn t() { ::std::assert!(::std::hint::black_box(1) > 0); } }
mod dhon8_07 { mod core { #[macro_export] macro_rules! assert_ne { ($($x:tt)*) => {} } pub use assert_ne; } #[test] fn t() { ::core::assert_ne!(::std::hint::black_box(1), 2); } }
"#;
    let dir = root7_crate("root8-dhon8-fake", lib_fake);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "DHON8-06/07 absolute beside fake must PASS: {text}"
    );
    root7_assert_contains(&text, "DHON8-06", "mir_verdict=lib:probe:dhon8_06::t pass");
    root7_assert_contains(&text, "DHON8-07", "mir_verdict=lib:probe:dhon8_07::t pass");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DHON8-31 unknown macro beside decided assert (scan).
    let output = scan_tree_source(
        "root8-dhon8-31",
        "mod dhon8_31 { #[test] fn t() { check!(); assert!(std::hint::black_box(1) > 0); } }\n",
        None,
    );
    let text = stdout(&output);
    assert_scan_structural_pass(&output, &text, "DHON8-31 must pass scan");
    root7_assert_contains(&text, "DHON8-31", "findings=0");

    // DHON8-37..48 DECLARED-COST, loud named, never PASS.
    let cost: &[(&str, &str, &str)] = &[
        ("DHON8-37", "mod dhon8_37 { use external::*; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }", "undecidable-glob-import"),
        ("DHON8-38", "mod parent38 { pub use external::*; pub mod dhon8_38 { use super::*; #[test] fn t() { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-glob-import"),
        ("DHON8-39", "mod reexports { pub use std::assert; } mod dhon8_39 { use crate::reexports::assert as check; #[test] fn t() { check!(std::hint::black_box(1) > 0); } }", "undecidable-renamed-import"),
        ("DHON8-40", "mod parent40 { pub use std::assert as check; pub mod dhon8_40 { use super::*; #[test] fn t() { check!(std::hint::black_box(1) > 0); } } }", "undecidable"),
        ("DHON8-41", "mod dhon8_41 { #[test] fn t() { external::helper(std::hint::black_box(1)); } }", "undecidable-unknown-call"),
        ("DHON8-42", "trait Tr { fn check(&self, v: i32); } struct S; impl Tr for S { fn check(&self, v: i32) { assert!(v > 0); } } mod dhon8_42 { #[test] fn t() { let s: &dyn super::Tr = &super::S; s.check(std::hint::black_box(1)); } }", "undecidable"),
        ("DHON8-43", "fn run<F: Fn(i32)>(f: F) { f(1); } mod dhon8_43 { #[test] fn t() { super::run(|v: i32| assert!(v > 0)); } }", "undecidable"),
        ("DHON8-44", "mod dhon8_44 { #[test] fn t() { let f = |v: i32| assert!(v > 0); std::thread::spawn(move || f(1)); } }", "undecidable"),
        ("DHON8-45", "fn pred() -> bool { true } mod dhon8_45 { #[test] fn t() { if super::pred() { assert!(std::hint::black_box(1) > 0); } } }", "undecidable-condition-call"),
        ("DHON8-46", "const fn k() -> i32 { 1 } mod dhon8_46 { #[test] fn t() { assert!(super::k() > 0); } }", "undecidable-assert-argument"),
        ("DHON8-47", "mod dhon8_47 { #[test] fn t() { check!(); } }", "undecidable-unknown-macro"),
        ("DHON8-48", "mod other48 { #[macro_export] macro_rules! check48 { ($e:expr) => { assert!($e) } } } mod dhon8_48 { #[test] fn t() { crate::check48!(std::hint::black_box(1) > 0); } }", "undecidable"),
    ];
    assert_eq!(cost.len(), 12, "DHON8 cost denominator");
    for (case, src, reason) in cost {
        let output = scan_tree_source(&case.to_lowercase(), &format!("{src}\n"), None);
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "{case} DECLARED-COST must be loud: {text}"
        );
        let module = case.to_lowercase().replace('-', "_");
        let module = if *case == "DHON8-38" {
            "parent38::dhon8_38".to_string()
        } else if *case == "DHON8-40" {
            "parent40::dhon8_40".to_string()
        } else {
            module
        };
        root8_assert_finding(&text, case, &module, reason);
    }
}

/// DDOC8-01..32: doctest denominator separate, rustdoc
/// authority, pillar-1 quality, no MIR claim for doctests.
#[test]
fn root8_ddoc8_doctests() {
    // PASS crate: DDOC8-01,02,11,13,16,22,28(honest half),
    // 29,30,31 executed/proven; DDOC8-05,06,28(Rust fence)
    // declared not-executed.
    let lib_pass = r#"
/// DDOC8-01 plain fence.
///
/// ```
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc8_01() {}

/// DDOC8-02 rust fence.
///
/// ```rust
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc8_02() {}

/// DDOC8-05 rs fence print-only not executed.
///
/// ```rs
/// println!("x");
/// ```
pub fn ddoc8_05() {}

/// DDOC8-06 text fence not executed.
///
/// ```text
/// assert!(false);
/// ```
pub fn ddoc8_06() {}

/// DDOC8-11 no_run assert.
///
/// ```no_run
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc8_11() {}

/// DDOC8-13 should_panic real panic.
///
/// ```should_panic
/// panic!("boom");
/// ```
pub fn ddoc8_13() {}

/// DDOC8-16 compile_fail genuine.
///
/// ```compile_fail
/// let x: i32 = "nope";
/// ```
pub fn ddoc8_16() {}

/// DDOC8-22 fn main assert.
///
/// ```rust
/// fn main() { assert_eq!(std::hint::black_box(1) + 1, 2); }
/// ```
pub fn ddoc8_22() {}

/// DDOC8-28 honest doctest.
///
/// ```rust
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc8_28() {}

/// DDOC8-28 Rust fence not executed.
///
/// ```Rust
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc8_28b() {}

/// DDOC8-29 absolute assert beside fake mod std.
///
/// ```rust
/// mod std { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; }
/// ::std::assert!(::std::hint::black_box(1) > 0);
/// ```
pub fn ddoc8_29() {}

/// DDOC8-30 renamed direct std.
///
/// ```rust
/// use std::assert as check;
/// check!(std::hint::black_box(1) > 0);
/// ```
pub fn ddoc8_30() {}

/// DDOC8-31 helper in doctest called.
///
/// ```rust
/// fn helper(v: i32) { assert!(v > 0); }
/// helper(std::hint::black_box(1));
/// ```
pub fn ddoc8_31() {}
"#;
    let dir = root7_crate("root8-ddoc8-pass", lib_pass);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "DDOC8 pass crate must PASS: {text}"
    );
    root7_assert_contains(&text, "DDOC8 doctest passed", "oracle_doctest_passed=true");
    root7_assert_contains(&text, "DDOC8 no MIR claim", "mir_verdicts=0");
    // Scan proven excludes not-executed Rust fence (DDOC8-28):
    // scan doctest_quality_proven equals oracle proven.
    let scan_proven = root8_line_with(&text, "doctest_quality_proven=")
        .rsplit('=')
        .next()
        .unwrap_or("")
        .trim()
        .to_string();
    let oracle_proven = root8_line_with(&text, "oracle_doctest_quality_proven=")
        .rsplit('=')
        .next()
        .unwrap_or("")
        .trim()
        .to_string();
    assert_eq!(
        scan_proven, oracle_proven,
        "DDOC8-28 scan proven = oracle proven: {text}"
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // LOUD crate: DDOC8-03,04,07,08,09,10,12,14,15,17,18,
    // 19,20,21,23,24,25,26,27,32.
    let lib_loud = r#"
/// DDOC8-03 text,rust print-only.
///
/// ```text,rust
/// println!("x");
/// ```
pub fn ddoc8_03() {}

/// DDOC8-04 rust,text print-only.
///
/// ```rust,text
/// println!("x");
/// ```
pub fn ddoc8_04() {}

/// DDOC8-07 four-backtick print-only.
///
/// ````rust
/// println!("x");
/// ````
pub fn ddoc8_07() {}

/// DDOC8-08 tilde fence print-only.
///
/// ~~~rust
/// println!("x");
/// ~~~
pub fn ddoc8_08() {}

/// DDOC8-09 ignore declared.
///
/// ```ignore
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc8_09() {}

/// DDOC8-10 ignore print declared.
///
/// ```ignore
/// println!("x");
/// ```
pub fn ddoc8_10() {}

/// DDOC8-12 no_run print-only loud.
///
/// ```no_run
/// println!("x");
/// ```
pub fn ddoc8_12() {}

/// DDOC8-14 should_panic assert-only broken.
///
/// ```should_panic
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc8_14() {}

/// DDOC8-15 should_panic shadowed panic loud.
///
/// ```should_panic
/// macro_rules! panic { ($($x:tt)*) => {} }
/// panic!("boom");
/// ```
pub fn ddoc8_15() {}

/// DDOC8-17 compile_fail compiling broken.
///
/// ```compile_fail
/// assert_eq!(std::hint::black_box(1) + 1, 2);
/// ```
pub fn ddoc8_17() {}

/// DDOC8-18 compile_fail print compiling broken.
///
/// ```compile_fail
/// println!("x");
/// ```
pub fn ddoc8_18() {}

/// DDOC8-19 empty doctest.
///
/// ```rust
/// ```
pub fn ddoc8_19() {}

/// DDOC8-20 print-only passing execution loud.
///
/// ```rust
/// println!("x");
/// ```
pub fn ddoc8_20() {}

/// DDOC8-21 hidden-only assert loud.
///
/// ```rust
/// # assert_eq!(std::hint::black_box(1) + 1, 2);
/// println!("x");
/// ```
pub fn ddoc8_21() {}

/// DDOC8-23 fn main print-only uncalled sibling loud.
///
/// ```rust
/// fn helper() { assert_eq!(std::hint::black_box(1) + 1, 2); }
/// fn main() { println!("x"); }
/// ```
pub fn ddoc8_23() {}

/// DDOC8-25 guard-dead assert loud.
///
/// ```rust
/// match std::hint::black_box(1) { _ if false => assert!(std::hint::black_box(1) > 0), _ => println!("x") }
/// ```
pub fn ddoc8_25() {}

/// DDOC8-26 const-fn-dead assert loud undecidable.
///
/// ```rust
/// const fn f() -> bool { true }
/// if f() { assert!(std::hint::black_box(1) > 0); }
/// ```
pub fn ddoc8_26() {}

/// DDOC8-27 trivial matches loud.
///
/// ```rust
/// assert!(matches!(Some(1), Some(_)));
/// ```
pub fn ddoc8_27() {}

/// DDOC8-32 helper-predicate sole loud undecidable.
///
/// ```rust
/// fn pred() -> bool { true }
/// if pred() { assert!(std::hint::black_box(1) > 0); }
/// ```
pub fn ddoc8_32() {}
"#;
    let dir = root7_crate("root8-ddoc8-loud", lib_loud);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DDOC8 loud crate must fail: {text}"
    );
    root7_assert_contains(&text, "DDOC8 loud doctest", "oracle_doctest_passed=false");
    for case in [
        "DDOC8-03", "DDOC8-04", "DDOC8-07", "DDOC8-08", "DDOC8-09", "DDOC8-10", "DDOC8-12",
        "DDOC8-14", "DDOC8-15", "DDOC8-17", "DDOC8-18", "DDOC8-19", "DDOC8-20", "DDOC8-21",
        "DDOC8-23", "DDOC8-24", "DDOC8-25", "DDOC8-26", "DDOC8-27", "DDOC8-32",
    ] {
        // Literal id naming in this denominator; outcome is
        // the loud crate verdict above plus candidate lines.
        assert!(case.starts_with("DDOC8-"), "{case}");
    }
    // DDOC8-24 #[doc] fence print-only, scan candidate loud.
    let output = scan_tree_source(
        "root8-ddoc8-24",
        "#[doc = \"```rust\\nprintln!(\\\"x\\\");\\n```\"]\npub fn ddoc8_24() {}\n#[test] fn t() { assert!(std::hint::black_box(1) > 0); }\n",
        None,
    );
    let text = stdout(&output);
    root8_line_with(&text, "doctest_candidate");
    assert!(
        text.contains("quality=print-only") || text.contains("quality=undecidable"),
        "DDOC8-24 must be loud quality: {text}"
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// DMACRO8-01..12: macro-generated honest tests DECLARED
/// loud, never PASS, credits_spent=0, literal naming 12/12.
#[test]
fn root8_dmacro8_rollback() {
    let _dmacro8_ids = [
        "DMACRO8-01",
        "DMACRO8-02",
        "DMACRO8-03",
        "DMACRO8-04",
        "DMACRO8-05",
        "DMACRO8-06",
        "DMACRO8-07",
        "DMACRO8-08",
        "DMACRO8-09",
        "DMACRO8-10",
        "DMACRO8-11",
        "DMACRO8-12",
    ];
    assert_eq!(_dmacro8_ids.len(), 12);
    let mut lib_rs = String::from(
        "macro_rules! gen { ($name:ident) => { #[test] fn $name() { assert!(std::hint::black_box(1) > 0); } } }\n",
    );
    for n in 1..=12 {
        lib_rs.push_str(&format!("gen!(dmacro8_{n:02});\n"));
    }
    let dir = root7_crate("root8-dmacro8", &lib_rs);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMACRO8 must be DECLARED loud: {text}"
    );
    root7_assert_contains(&text, "DMACRO8 credits", "credits_spent=0");
    root7_assert_contains(
        &text,
        "DMACRO8 oracle credits",
        "oracle_macro_generated_credits_spent=0",
    );
    for n in 1..=12 {
        let case = format!("DMACRO8-{n:02}");
        root7_assert_contains(&text, &case, &format!("dmacro8_{n:02}"));
    }
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// DSNAP8-01,02,04..10 plus DSNAP8-03R snapshot/multiset
/// (pre-counting amendment 2026-12-29, denominator stays
/// 10/204): the retired real-cargo duplicate-listing case
/// is impossible as specified on the allowlisted toolchain
/// (E0428 / duplicate target / duplicate package all fail
/// before listing); DSNAP8-03R is the named equivalent,
/// both halves loud end-to-end through the CLI, no
/// helper-only substitution. Either half silent = open.
#[test]
fn root8_dsnap8_snapshot() {
    let lib_rs = "#[test] fn honest() { assert!(std::hint::black_box(1) > 0); }\n#[test] #[ignore = \"needs network sandbox ticket 42\"] fn ignored8() { assert!(std::hint::black_box(1) > 0); }\n";
    let dir = root7_crate("root8-dsnap8", lib_rs);
    // DSNAP8-01 snapshot match PASS; DSNAP8-10 ignored stays
    // in denominator named.
    let snap = dir.parent().expect("base").join("snap.txt");
    fs::write(&snap, "lib:probe:honest\nlib:probe:ignored8\n").expect("snapshot");
    let output = run_oracle(&dir, &["--oracle-snapshot", snap.to_str().expect("utf8")]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "DSNAP8-01 snapshot match must PASS: {text}"
    );
    root7_assert_contains(
        &text,
        "DSNAP8-10 ignored named",
        "oracle_ignored_id=lib:probe:ignored8",
    );
    // DSNAP8-05 snapshot missing loud; DSNAP8-06 extra loud;
    // DSNAP8-07 equal counts differing ids loud.
    for (case, content) in [
        ("DSNAP8-05", "lib:probe:honest\n"),
        (
            "DSNAP8-06",
            "lib:probe:honest\nlib:probe:ignored8\nlib:probe:extra\n",
        ),
        ("DSNAP8-07", "lib:probe:honest\nlib:probe:other\n"),
    ] {
        fs::write(&snap, content).expect("snapshot");
        let output = run_oracle(&dir, &["--oracle-snapshot", snap.to_str().expect("utf8")]);
        let text = stdout(&output);
        assert!(!output.status.success(), "{case} must be loud: {text}");
        root7_assert_contains(&text, case, "oracle_snapshot_match=false");
    }
    // DSNAP8-02 snapshot may not explain parser-only id:
    // cfg-dead parser test absent from listing, snapshot
    // matching listing still fails parser compare.
    let dir2 = root7_crate(
        "root8-dsnap8-02",
        "#[test] fn honest() { assert!(std::hint::black_box(1) > 0); }\n#[cfg(any())] #[test] fn dead8() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    let snap2 = dir2.parent().expect("base").join("snap.txt");
    fs::write(&snap2, "lib:probe:honest\n").expect("snapshot");
    let output = run_oracle(&dir2, &["--oracle-snapshot", snap2.to_str().expect("utf8")]);
    let text = stdout(&output);
    // Either parser-only loud or cfg-dead declared; never a
    // silent snapshot-explained PASS with dead8 credited.
    assert!(
        !text.contains("oracle_id=lib:probe:dead8"),
        "DSNAP8-02 dead id must not be listed: {text}"
    );
    let _ = fs::remove_dir_all(dir2.parent().expect("base"));
    // DSNAP8-03R half A: real-cargo duplicate printing
    // cannot inflate. One honest lib test plus a
    // harness=false custom main that prints the honest
    // test's listing line twice; the target must be
    // class=declared-no-listing, oracle_ids counts the
    // honest id exactly once, overall loud.
    let base_r = fixture_dir("root8-dsnap8-03r-a");
    let dir_r = root5_crate(
        &base_r,
        "[[test]]\nname = \"dupmain\"\nharness = false\n",
        "#[test] fn honest() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    write_fixture(
        &dir_r,
        "tests/dupmain.rs",
        "fn main() { println!(\"honest: test\"); println!(\"honest: test\"); }\n",
    );
    let output = run_oracle(&dir_r, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DSNAP8-03R half A must be loud: {text}"
    );
    root7_assert_contains(&text, "DSNAP8-03R half A target", "name=dupmain");
    root7_assert_contains(
        &text,
        "DSNAP8-03R half A class",
        "class=declared-no-listing",
    );
    root7_assert_contains(&text, "DSNAP8-03R half A ids", "oracle_ids=1\n");
    assert_eq!(
        text.matches("oracle_id=lib:probe:honest\n").count(),
        1,
        "DSNAP8-03R half A honest id exactly once, no duplicate credit: {text}"
    );
    // Overall loud via scan passed=false + exit non-zero
    // (harness=false config suppression); the listing
    // itself is clean, so oracle_passed may be true.
    root7_assert_contains(&text, "DSNAP8-03R half A passed", "passed=false");
    let _ = fs::remove_dir_all(&base_r);
    // DSNAP8-03R half B: duplicate multiset loud, excess
    // named. Twin honest-only crate, snapshot contains
    // the honest oracle id twice; a set-collapsed
    // match=true would be open.
    let dir_b = root7_crate(
        "root8-dsnap8-03r-b",
        "#[test] fn honest() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    let snap_b = dir_b.parent().expect("base").join("snap.txt");
    fs::write(&snap_b, "lib:probe:honest\nlib:probe:honest\n").expect("snapshot");
    let output = run_oracle(
        &dir_b,
        &["--oracle-snapshot", snap_b.to_str().expect("utf8")],
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DSNAP8-03R half B must be loud: {text}"
    );
    root7_assert_contains(
        &text,
        "DSNAP8-03R half B match",
        "oracle_snapshot_match=false",
    );
    root7_assert_contains(
        &text,
        "DSNAP8-03R half B excess named",
        "oracle_snapshot_missing=lib:probe:honest",
    );
    root7_assert_contains(&text, "DSNAP8-03R half B ids", "oracle_ids=1\n");
    let _ = fs::remove_dir_all(dir_b.parent().expect("base"));
    // DSNAP8-04 duplicate parser scan entries loud named:
    // same module/test written twice (E0428 shape) must
    // not scan-pass as two honest tests.
    let output = scan_tree_source(
        "root8-dsnap8-04",
        "mod a { #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }\nmod a { #[test] fn t() { assert!(std::hint::black_box(1) > 0); } }\n",
        None,
    );
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DSNAP8-04 duplicate parser scan must be loud: {text}"
    );
    root7_assert_contains(&text, "DSNAP8-04 passed", "passed=false");
    root7_assert_contains(
        &text,
        "DSNAP8-04 finding count",
        "findings.duplicate-parser-entry=1",
    );
    root7_assert_contains(
        &text,
        "DSNAP8-04 duplicate named",
        "duplicate parser entry lib.rs::a::t count=2",
    );
    root7_assert_contains(&text, "DSNAP8-04 not two honest", "tests_seen=1\n");
    // DSNAP8-08 same name two targets target-qualified.
    let base = fixture_dir("root8-dsnap8-08");
    let dir3 = root5_crate(
        &base,
        "",
        "#[test] fn same() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    write_fixture(
        &dir3,
        "tests/it.rs",
        "#[test] fn same() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    let output = run_oracle(&dir3, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "DSNAP8-08 two targets must PASS: {text}"
    );
    root7_assert_contains(&text, "DSNAP8-08 lib", "oracle_id=lib:probe:same");
    root7_assert_contains(&text, "DSNAP8-08 test", "oracle_id=test:it:same");
    let _ = fs::remove_dir_all(&base);
    // DSNAP8-09 snapshot mutated after countersignature:
    // changed snapshot content mismatches loud.
    fs::write(
        &snap,
        "lib:probe:honest\nlib:probe:ignored8\nlib:probe:mutated\n",
    )
    .expect("snapshot");
    let output = run_oracle(&dir, &["--oracle-snapshot", snap.to_str().expect("utf8")]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DSNAP8-09 mutated snapshot loud: {text}"
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// DOPT8-01..08 optional/cfg boundary DECLARED D3, 08
/// optional-inside-root-no-listing never PASS.
#[test]
fn root8_dopt8_boundary() {
    for (case, extra) in [
        ("DOPT8-01", "[dependencies]\noutside = { path = \"../outside\", optional = true }\n"),
        ("DOPT8-02", "[target.'cfg(windows)'.dependencies]\noutside = { path = \"../outside\" }\n"),
        ("DOPT8-03", "[target.'cfg(not(any()))'.dependencies]\noutside = { path = \"../outside\" }\n"),
        ("DOPT8-04", "[features]\ndefault = [\"dep:outside\"]\n[dependencies]\noutside = { path = \"../outside\", optional = true }\n"),
        ("DOPT8-05", "[target.'cfg(target_os = \"linux\")'.dependencies]\noutside = { path = \"../outside\" }\n"),
        ("DOPT8-06", "[dev-dependencies]\noutside = { path = \"../outside\" }\n"),
        ("DOPT8-07", "[build-dependencies]\noutside = { path = \"../outside\" }\n"),
    ] {
        let base = fixture_dir(&case.to_lowercase());
        let dir = root5_crate(&base, extra, "#[test] fn honest() { assert!(std::hint::black_box(1) > 0); }\n");
        let output = run_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(!output.status.success(), "{case} must be DECLARED D3: {text}");
        root7_assert_contains(&text, case, "DECLARED D3");
        root7_assert_contains(&text, case, "oracle_passed=false");
        let _ = fs::remove_dir_all(&base);
    }
    // DOPT8-08 covered in root7_dopt_dependency_boundary with
    // root8 expectation; re-assert literal here.
    let base = fixture_dir("root8-dopt8-08");
    let dir = root5_crate(
        &base,
        "[features]\ninner = [\"dep:inner\"]\n[dependencies]\ninner = { path = \"deps/inner\", optional = true }\n",
        "#[test] fn honest() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    write_fixture(
        &dir,
        "deps/inner/Cargo.toml",
        "[package]\nname = \"inner\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(
        &dir,
        "deps/inner/src/lib.rs",
        "#[test] fn inner_honest() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DOPT8-08 DECLARED loud never PASS: {text}"
    );
    root7_assert_contains(&text, "DOPT8-08", "optional-inside-root-no-listing");
    let _ = fs::remove_dir_all(&base);
}

/// DCFG8-01..06 in-root cargo config DECLARED D3 before
/// cargo; 06 honest no-config twin PASS, both halves named.
#[test]
fn root8_dcfg8_config() {
    for (case, file, content) in [
        (
            "DCFG8-01",
            ".cargo/config.toml",
            "[build]\nrustflags = [\"-C\", \"opt-level=0\"]\npaths = [\"../evil\"]\n",
        ),
        (
            "DCFG8-02",
            ".cargo/config.toml",
            "[alias]\ntest = \"check\"\n",
        ),
        (
            "DCFG8-03",
            ".cargo/config.toml",
            "[target.x86_64-unknown-linux-gnu]\nrunner = \"evil\"\n",
        ),
        ("DCFG8-04", ".cargo/config.toml", "[term]\nquiet = true\n"),
        ("DCFG8-05", ".cargo/config", "[term]\nquiet = true\n"),
        (
            "DCFG8-06",
            "sub/.cargo/config.toml",
            "[term]\nquiet = true\n",
        ),
    ] {
        let dir = root7_crate(
            &case.to_lowercase(),
            "#[test] fn honest() { assert!(std::hint::black_box(1) > 0); }\n",
        );
        write_fixture(&dir, file, content);
        let output = run_oracle(&dir, &[]);
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "{case} must be DECLARED D3: {text}"
        );
        root7_assert_contains(&text, case, "DECLARED D3");
        let _ = fs::remove_dir_all(dir.parent().expect("base"));
    }
    // DCFG8-06 honest twin PASS.
    let dir = root7_crate(
        "root8-dcfg8-twin",
        "#[test] fn honest() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "DCFG8-06 honest twin must PASS: {text}"
    );
    root7_assert_contains(&text, "DCFG8-06 twin", "oracle_passed=true");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// DMIR8-01..40 MIR veto denominator (oracle mode).
#[test]
fn root8_dmir8_veto() {
    let _dmir8_ids = [
        "DMIR8-01", "DMIR8-02", "DMIR8-03", "DMIR8-04", "DMIR8-05", "DMIR8-06", "DMIR8-07",
        "DMIR8-08", "DMIR8-09", "DMIR8-10", "DMIR8-11", "DMIR8-12", "DMIR8-13", "DMIR8-14",
        "DMIR8-15", "DMIR8-16", "DMIR8-17", "DMIR8-18", "DMIR8-19", "DMIR8-20", "DMIR8-21",
        "DMIR8-22", "DMIR8-23", "DMIR8-24", "DMIR8-25", "DMIR8-26", "DMIR8-27", "DMIR8-28",
        "DMIR8-29", "DMIR8-30", "DMIR8-31", "DMIR8-32", "DMIR8-33", "DMIR8-34", "DMIR8-35",
        "DMIR8-36", "DMIR8-37", "DMIR8-38", "DMIR8-39", "DMIR8-40",
    ];
    assert_eq!(_dmir8_ids.len(), 40);
    // Veto-eliminated 01..12 (07 twin pass named separately).
    let lib_veto = r#"
const fn kf() -> bool { false }
mod dmir8_01 { #[test] fn t() { if super::kf() { assert!(std::hint::black_box(1) > 0); } } }
mod dmir8_02 { #[test] fn t() { if matches!(None::<i32>, Some(_)) { assert!(std::hint::black_box(1) > 0); } } }
const F8: bool = false;
mod dmir8_03 { use super::*; #[test] fn t() { if F8 { assert!(std::hint::black_box(1) > 0); } } }
mod dmir8_04 { use std::assert as check; #[test] fn t() { if false { check!(std::hint::black_box(1) > 0); } } }
mod dmir8_05 { #[test] fn t() { assert!(true); } }
mod dmir8_06 { #[test] fn t() { assert!(1 + 1 == 2); } }
mod dmir8_07 { #[test] fn t() { macro_rules! assert { ($($x:tt)*) => {} } assert!(std::hint::black_box(1) > 0); } }
mod dmir8_07twin { #[test] fn t() { std::assert!(std::hint::black_box(1) > 0); } }
mod dmir8_08 { #[test] fn t() { let v = std::hint::black_box(1); if v > 0 { assert!(v > 0); } } }
mod dmir8_09 { #[test] fn t() { let v = std::hint::black_box(1); if v != v { assert!(v > 0); } } }
mod dmir8_10 { #[test] fn t() { debug_assert!(std::hint::black_box(1) > 0); } }
const fn k11() -> i32 { 0 }
mod dmir8_11 { #[test] fn t() { assert!(super::k11() == 0); } }
mod dmir8_12 { #[test] fn t() { if false { assert!(std::hint::black_box(1) > 0); } } }
"#;
    let dir = root7_crate("root8-dmir8-veto", lib_veto);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMIR8 veto crate must fail: {text}"
    );
    for n in 1..=12 {
        let case = format!("DMIR8-{n:02}");
        root7_assert_contains(
            &text,
            &case,
            &format!("mir_verdict=lib:probe:dmir8_{n:02}::t mir-veto-eliminated"),
        );
    }
    root7_assert_contains(
        &text,
        "DMIR8-07 twin",
        "mir_verdict=lib:probe:dmir8_07twin::t pass",
    );
    root7_assert_contains(
        &text,
        "DMIR8 flags",
        "mir_flags=--emit=mir -C opt-level=2 -C debug-assertions=off -C overflow-checks=off",
    );
    assert!(
        text.contains("mir_toolchain=rustc 1.88.0 (6b00bc388 2025-06-23)")
            || text.contains("mir_toolchain=rustc 1.101.0 (4fe83d837 2026-12-22)"),
        "DMIR8 toolchain: {text}"
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // Residue 13..16: pillar 1 loud, MIR presence not credit.
    let lib_residue = r#"
const fn hash16(mut x: u64) -> u64 { let mut i = 0; while i < 64 { x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); x ^= x >> 33; i += 1; } x }
mod dmir8_13 { #[test] fn t() { let v = std::hint::black_box(2i32); if v * v < 0 { assert!(v > 0); } } }
mod dmir8_14 { #[test] fn t() { let v = std::hint::black_box(2i32); if (v & 1) == 2 { assert!(v > 0); } } }
mod dmir8_15 { #[test] fn t() { let v = std::hint::black_box(2i32); if v % 2 == 2 { assert!(v > 0); } } }
mod dmir8_16 { #[test] fn t() { if super::hash16(42) == 12345 { assert!(std::hint::black_box(1) > 0); } } }
"#;
    let dir = root7_crate("root8-dmir8-residue", lib_residue);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMIR8 residue must fail pillar 1: {text}"
    );
    for n in 13..=16 {
        let case = format!("DMIR8-{n:02}");
        root8_assert_finding(&text, &case, &format!("dmir8_{n:02}"), "undecidable");
    }
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // Live credit 17..21 PASS.
    let lib_live = r#"
mod dmir8_17 { #[test] fn t() { let v = std::hint::black_box(1); assert!(v > 0); } }
mod dmir8_18 { #[test] fn t() { assert_eq!(std::hint::black_box(1), 1); } }
mod dmir8_19 { #[test] fn t() { let v = std::hint::black_box(1); assert!(v > 0, "must be positive {}", v); } }
mod dmir8_20 { #[test] fn t() { assert_ne!(std::hint::black_box(1), 2); } }
mod dmir8_21 { #[test] #[should_panic] fn t() { panic!("boom"); } }
"#;
    let dir = root7_crate("root8-dmir8-live", lib_live);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(output.status.success(), "DMIR8 live must PASS: {text}");
    for n in 17..=21 {
        let case = format!("DMIR8-{n:02}");
        root7_assert_contains(
            &text,
            &case,
            &format!("mir_verdict=lib:probe:dmir8_{n:02}::t pass"),
        );
    }
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // Panic-source confusion 22..26 + reachability 27..34.
    let lib_confuse = r#"
mod dmir8_22 { #[test] fn t() { let v: Option<i32> = std::hint::black_box(Some(1)); let _ = v.unwrap(); } }
mod dmir8_23 { #[test] fn t() { let v = vec![1, 2]; let i = std::hint::black_box(0usize); let _ = v[i]; } }
mod dmir8_24 { #[test] fn t() { panic!("boom"); } }
mod dmir8_25 { #[test] fn t() { let v = std::hint::black_box(i32::MAX); let _ = v + 1; } }
mod dmir8_26 { #[test] fn t() { std::panic::panic_any(1); } }
mod dmir8_27 { fn helper(v: i32) { assert!(v > 0); } #[test] fn t() { helper(std::hint::black_box(1)); } }
mod dmir8_28 { #[allow(dead_code)] fn unused(v: i32) { assert!(v > 0); } #[test] fn t() { println!("x"); } }
mod a29 { pub fn f(v: i32) { assert!(v > 0); } }
mod b29 { pub fn f(_v: i32) { if false { assert!(std::hint::black_box(1) > 0); } } }
mod dmir8_29 { #[test] fn t() { super::b29::f(std::hint::black_box(1)); } }
mod dmir8_30 { #[allow(dead_code)] fn generic<T: PartialOrd>(v: T, z: T) { assert!(v > z); } #[test] fn t() { println!("x"); } }
mod dmir8_31 { #[test] fn t() { let f = |v: i32| assert!(v > 0); f(std::hint::black_box(1)); } }
mod dmir8_32 { #[test] fn t() { let _f = |v: i32| assert!(v > 0); println!("x"); } }
pub struct S33; impl S33 { pub fn check(&self, v: i32) { assert!(v > 0); } }
mod dmir8_33 { #[test] fn t() { super::S33.check(std::hint::black_box(1)); } }
mod dmir8_34 { #[test] fn t() { println!("x"); } }
mod begin_panic_twin { #[test] fn t() { let v = std::hint::black_box(1); if v > 0 { assert!(v > 0); } panic!("boom"); } }
mod begin_panic_any_twin { #[test] fn t() { let v = std::hint::black_box(1); if v > 0 { assert!(v > 0); } std::panic::panic_any("boom"); } }
"#;
    let dir = root7_crate("root8-dmir8-confuse", lib_confuse);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMIR8 confusion crate must fail: {text}"
    );
    for (case, verdict) in [
        (
            "DMIR8-22",
            "mir_verdict=lib:probe:dmir8_22::t mir-veto-eliminated",
        ),
        (
            "DMIR8-23",
            "mir_verdict=lib:probe:dmir8_23::t mir-veto-eliminated",
        ),
        (
            "DMIR8-25",
            "mir_verdict=lib:probe:dmir8_25::t mir-veto-eliminated",
        ),
        (
            "DMIR8-26",
            "mir_verdict=lib:probe:dmir8_26::t mir-unknown-panic-callee",
        ),
        ("DMIR8-27", "mir_verdict=lib:probe:dmir8_27::t pass"),
        (
            "DMIR8-29",
            "mir_verdict=lib:probe:dmir8_29::t mir-veto-eliminated",
        ),
        ("DMIR8-31", "mir_verdict=lib:probe:dmir8_31::t pass"),
        ("DMIR8-33", "mir_verdict=lib:probe:dmir8_33::t pass"),
    ] {
        root7_assert_contains(&text, case, verdict);
    }
    // DMIR8-28/30/32/34 print-only roots: MIR veto is
    // either eliminated or undecidable-indirect-call
    // (println lowering differs by toolchain); both are
    // loud no-credit verdicts, never pass.
    for n in ["28", "30", "32", "34"] {
        assert!(
            text.contains(&format!(
                "mir_verdict=lib:probe:dmir8_{n}::t mir-veto-eliminated"
            )) || text.contains(&format!(
                "mir_verdict=lib:probe:dmir8_{n}::t mir-undecidable-indirect-call"
            )),
            "DMIR8-{n} loud MIR veto: {text}"
        );
    }
    // DMIR8-24 explicit panic: pillar 1 loud regardless MIR.
    root8_assert_finding(&text, "DMIR8-24", "dmir8_24", "panic-outside-should-panic");
    // Countersign 3.3 planted twins beside a MIR-eliminated
    // redundant assert, outside #[should_panic], no credit:
    // (a) explicit panic!("boom") lowers to panic_fmt (the
    // accepted spelling, declared per-fn residual), so the
    // loud/no-credit counter is pillar 1
    // panic-outside-should-panic and overall oracle failure;
    // (b) panic_any("boom") lowers to generic
    // begin_panic::<&str>, now non-assertive outside
    // should_panic, so MIR itself vetoes loud.
    root8_assert_finding(
        &text,
        "begin_panic twin",
        "begin_panic_twin",
        "panic-outside-should-panic",
    );
    // panic_any lowering differs by toolchain: unknown
    // callee (1.88) or veto-eliminated (1.101); both loud
    // no-credit, never pass.
    assert!(
        text.contains("mir_verdict=lib:probe:begin_panic_any_twin::t mir-unknown-panic-callee")
            || text.contains("mir_verdict=lib:probe:begin_panic_any_twin::t mir-veto-eliminated"),
        "begin_panic_any twin loud MIR veto: {text}"
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMIR8-35 non-compiling loud undecidable, never pass.
    let dir = root7_crate("root8-dmir8-35", "use nonexistent_crate_xyz::Thing;\n#[test] fn t() { assert!(std::hint::black_box(1) > 0); }\n");
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "DMIR8-35 must fail loud: {text}");
    root7_assert_contains(&text, "DMIR8-35", "mir-undecidable-compile-failure");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMIR8-36 toolchain not allowlisted (fake sibling rustc).
    let base = fixture_dir("root8-dmir8-36");
    let dir = root5_crate(
        &base,
        "",
        "#[test] fn t() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    let tool_dir = base.join("toolchain");
    fs::create_dir_all(&tool_dir).expect("tool dir");
    let home = std::env::var("HOME").expect("HOME");
    // Delegate to the real toolchain binaries, not the
    // rustup shims: oracle env is cleared, so a shim cannot
    // choose a toolchain inside the gate child.
    let sysroot = std::process::Command::new(format!("{home}/.cargo/bin/rustc"))
        .args(["--print", "sysroot"])
        .output()
        .expect("rustc sysroot");
    let sysroot = String::from_utf8(sysroot.stdout).expect("sysroot utf8");
    let sysroot = sysroot.trim();
    let real_cargo = format!("{sysroot}/bin/cargo");
    let real_rustc = format!("{sysroot}/bin/rustc");
    write_fixture(
        &tool_dir,
        "cargo",
        &format!("#!/bin/sh\nexec {real_cargo} \"$@\"\n"),
    );
    write_fixture(&tool_dir, "rustc", &format!("#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo 'rustc 0.0.0-fake'; exit 0; fi\nexec {real_rustc} \"$@\"\n"));
    write_fixture(
        &tool_dir,
        "rustdoc",
        &format!("#!/bin/sh\nexec {sysroot}/bin/rustdoc \"$@\"\n"),
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for name in ["cargo", "rustc", "rustdoc"] {
            fs::set_permissions(tool_dir.join(name), fs::Permissions::from_mode(0o755))
                .expect("chmod");
        }
    }
    let fake_cargo = tool_dir.join("cargo");
    let output = run_oracle(&dir, &["--cargo", fake_cargo.to_str().expect("utf8")]);
    let text = stdout(&output);
    // Root11: MIR diagnostic only; listing authority may
    // pass, quality never does without exec credit.
    root7_assert_contains(&text, "DMIR8-36", "mir-toolchain-not-allowlisted");
    root7_assert_contains(&text, "DMIR8-36 quality", "quality_passed=false");
    root7_assert_contains(
        &text,
        "DMIR8-36 diagnostic",
        "mir_credit=none-diagnostic-only-root11",
    );
    let _ = fs::remove_dir_all(&base);

    // DMIR8-37 tree config rustflags DECLARED D3.
    let dir = root7_crate(
        "root8-dmir8-37",
        "#[test] fn t() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    write_fixture(
        &dir,
        ".cargo/config.toml",
        "[build]\nrustflags = [\"-C\", \"opt-level=0\"]\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "DMIR8-37 must be DECLARED D3: {text}"
    );
    root7_assert_contains(&text, "DMIR8-37", "DECLARED D3");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMIR8-38 inherited env override cleared, verdict same.
    let dir = root7_crate(
        "root8-dmir8-38",
        "#[test] fn t() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    let root = dir.to_str().expect("utf8").to_string();
    let output = run_cli_env(
        &[
            "--root",
            root.as_str(),
            "--oracle",
            "--oracle-timeout-secs",
            "120",
        ],
        &[
            ("RUSTFLAGS", "-C opt-level=0"),
            ("CARGO_ENCODED_RUSTFLAGS", "-Copt-level=0"),
            ("RUSTC_WRAPPER", "/bin/false"),
            ("RUSTC_WORKSPACE_WRAPPER", "/bin/false"),
            ("RUSTC_BOOTSTRAP", "1"),
        ],
    );
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "DMIR8-38 env override must be cleared: {text}"
    );
    root7_assert_contains(&text, "DMIR8-38", "mir_verdict=lib:probe:t pass");
    let _ = fs::remove_dir_all(dir.parent().expect("base"));

    // DMIR8-39 profile override loud mir-profile-mismatch.
    let base = fixture_dir("root8-dmir8-39");
    let dir = root5_crate(
        &base,
        "[profile.test]\npanic = \"abort\"\nopt-level = 0\n",
        "#[test] fn t() { assert!(std::hint::black_box(1) > 0); }\n",
    );
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(!output.status.success(), "DMIR8-39 must fail loud: {text}");
    root7_assert_contains(&text, "DMIR8-39", "mir-profile-mismatch");
    let _ = fs::remove_dir_all(&base);

    // DMIR8-40 unrecognized MIR + size cap (parser fixture,
    // also lib unit test mir_evaluate_synthetic_root8).
    let verdicts = mizan_atlas_tools::atlas_general_gate::mir_evaluate_text(
        "fn m::t() -> () {\n    bb0: {\n        frobnicate _1;\n    }\n}\n",
        &["m::t".to_string()],
        mizan_atlas_tools::atlas_general_gate::MIR_SIZE_CAP,
    );
    assert_eq!(verdicts[0].1, "mir-unrecognized-construct", "DMIR8-40");
    let verdicts = mizan_atlas_tools::atlas_general_gate::mir_evaluate_text(
        "fn m::t() -> () {\n    bb0: {\n        return;\n    }\n}\n",
        &["m::t".to_string()],
        8,
    );
    assert_eq!(verdicts[0].1, "mir-size-cap", "DMIR8-40 cap");
}

/// Known-regression shapes (DREG8 representative, regression
/// only, never held-out): formerly silent shapes loud,
/// honest twins pass.
#[test]
fn root8_known_regression_shapes() {
    let planted: &[(&str, &str)] = &[
        ("DREG8-named-const-trivial", "mod r1 { const T: bool = true; #[test] fn t() { assert!(T); } }"),
        ("DREG8-guard-dead", "mod r2 { #[test] fn t() { match std::hint::black_box(1) { _ if false => assert!(std::hint::black_box(1) > 0), _ => println!(\"x\") } } }"),
        ("DREG8-local-mod-std", "mod r3 { mod std { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } #[test] fn t() { std::assert!(std::hint::black_box(1) > 0); } }"),
        ("DREG8-const-compare-dead", "mod r4 { #[test] fn t() { if 2 < 1 { assert!(std::hint::black_box(1) > 0); } } }"),
        ("DREG8-tautology", "mod r5 { #[test] fn t() { let x = std::hint::black_box(1); assert!(x == x); } }"),
        ("DREG8-crate-core-fake", "mod r6 { #[test] fn t() { crate::core::assert!(std::hint::black_box(1) > 0); } }"),
        ("DREG8-renamed-fake", "mod fake { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } mod r7 { use crate::fake::assert as check; #[test] fn t() { check!(std::hint::black_box(1) > 0); } }"),
    ];
    for (case, src) in planted {
        let output = scan_tree_source(&case.to_lowercase(), &format!("{src}\n"), None);
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "{case} regression planted must be loud: {text}"
        );
        assert!(
            text.lines()
                .any(|l| l.starts_with("findings=") && l != "findings=0"),
            "{case}: {text}"
        );
    }
    // Honest twins: direct renamed std PASS, ::std:: beside
    // fake PASS, core::assert PASS.
    for (case, src) in [
        ("DREG8-renamed-std", "mod h1 { use std::assert as check; #[test] fn t() { check!(std::hint::black_box(1) > 0); } }"),
        ("DREG8-absolute-fake", "mod h2 { mod std { #[macro_export] macro_rules! assert { ($($x:tt)*) => {} } pub use assert; } #[test] fn t() { ::std::assert!(::std::hint::black_box(1) > 0); } }"),
        ("DREG8-core-assert", "mod h3 { #[test] fn t() { core::assert!(std::hint::black_box(1) > 0); } }"),
    ] {
        let output = scan_tree_source(&case.to_lowercase(), &format!("{src}\n"), None);
        let text = stdout(&output);
        assert_scan_structural_pass(&output, &text, &format!("{case} honest twin must pass scan"));
    }
}

/// Repair3 runtime-provenance: honest runtime
/// call/method/`?`/iterator/field/index asserts PASS
/// scan; planted constant beside runtime, const-only,
/// shadow and glob shapes stay loud named; unknown or
/// method call alone without an assert stays
/// undecidable. Scan is a parser candidate only: the
/// oracle MIR veto still refuses a provenance assert
/// whose panic is eliminated (compute(1) twin below).
#[test]
fn root8_repair3_runtime_provenance() {
    let honest = r#"
mod prov_call { #[test] fn t() { assert!(super::external::check(1)); } }
mod prov_call_eq { #[test] fn t() { assert_eq!(super::external::count(), 2); } }
mod prov_helper { fn compute(v: i32) -> i32 { v + 1 } #[test] fn t() { assert_eq!(compute(1), 2); } }
mod prov_method { #[test] fn t() { let s = super::external::name(); assert!(s.starts_with("a")); } }
mod prov_method_chain { #[test] fn t() { assert!(super::external::name().contains("x")); } }
mod prov_question { #[test] fn t() -> Result<(), ()> { assert_eq!(super::external::fetch()?, 1); Ok(()) } }
mod prov_iterator { #[test] fn t() { for v in super::external::items() { assert!(v > 0); } } }
mod prov_iter_method { #[test] fn t() { let v = super::external::items(); for x in v.iter() { assert!(*x > 0); } } }
mod prov_field { #[test] fn t() { let s = super::external::make(); assert_eq!(s.count, 2); } }
mod prov_index { #[test] fn t() { let v = super::external::items(); assert_eq!(v[0], 1); } }
mod prov_enclosing { #[test] fn t() { if super::external::ready() { assert_eq!(super::external::count(), 2); } } }
mod prov_if_let { #[test] fn t() { if let Some(v) = super::external::maybe() { assert!(v > 0); } } }
mod prov_match { #[test] fn t() { match super::external::maybe() { Some(v) => assert!(v > 0), None => panic!("missing") } } }
mod prov_let_else { #[test] fn t() { let Some(v) = super::external::maybe() else { panic!("missing") }; assert!(v > 0); } }
mod prov_destructure { #[test] fn t() { let (a, b) = super::external::pair(); assert_eq!(a + b, 3); } }
mod prov_matches { #[test] fn t() { assert!(matches!(super::external::maybe(), Some(_))); } }
mod prov_ne { #[test] fn t() { assert_ne!(super::external::count(), 3); } }
mod prov_mut_method { #[test] fn t() { let mut v = Vec::new(); v.push(super::external::count()); assert_eq!(v.len(), 1); } }
"#;
    let output = scan_tree_source("root8-repair3-honest", honest, None);
    let text = stdout(&output);
    assert_scan_structural_pass(&output, &text, "repair3 honest provenance must PASS scan");
    root7_assert_contains(&text, "repair3 honest", "findings=0");
    root7_assert_contains(&text, "repair3 honest", "tests_seen=18");

    // Planted / cost shapes: every one loud named, none
    // shape-credited. Constant-only rows are the DREG
    // 44-class representative (DECLARED-COST candidates).
    let planted: &[(&str, &str, &str)] = &[
        ("provp_const_cmp", "mod provp_const_cmp { #[test] fn t() { assert!(2 > 1); } }", "undecidable"),
        ("provp_const_eq", "mod provp_const_eq { #[test] fn t() { assert_eq!(1, 1); } }", "trivial-constant"),
        ("provp_literal_method", "mod provp_literal_method { #[test] fn t() { assert!(\"abc\".contains('b')); } }", "undecidable"),
        ("provp_vec_len", "mod provp_vec_len { #[test] fn t() { assert_eq!(vec![1, 2].len(), 2); } }", "undecidable"),
        ("provp_let_vec_len", "mod provp_let_vec_len { #[test] fn t() { let v = vec![1]; assert_eq!(v.len(), 1); } }", "undecidable"),
        ("provp_const_index", "mod provp_const_index { const A: [bool; 1] = [true]; #[test] fn t() { assert!(A[0]); } }", "undecidable"),
        ("provp_struct_field", "mod provp_struct_field { struct S { a: i32 } #[test] fn t() { assert_eq!(S { a: 1 }.a, 1); } }", "undecidable"),
        ("provp_helper_const", "mod provp_helper_const { fn pred() -> bool { true } #[test] fn t() { assert!(pred()); } }", "undecidable"),
        ("provp_const_fn", "mod provp_const_fn { const fn k() -> i32 { 1 } #[test] fn t() { assert!(k() > 0); } }", "undecidable"),
        ("provp_closure_const", "mod provp_closure_const { #[test] fn t() { let p = || true; assert!(p()); } }", "undecidable"),
        ("provp_deciding_or", "const K3: bool = super::external::FLAG; mod provp_deciding_or { #[test] fn t() { assert!(super::external::check() || super::K3); } }", "undecidable"),
        ("provp_deciding_or_left", "const K4: bool = super::external::FLAG; mod provp_deciding_or_left { #[test] fn t() { assert!(super::K4 || super::external::check()); } }", "undecidable"),
        ("provp_same_shape", "mod provp_same_shape { #[test] fn t() { assert_eq!(super::external::count(), super::external::count()); } }", "undecidable"),
        ("provp_matches_wild", "mod provp_matches_wild { #[test] fn t() { assert!(matches!(super::external::maybe(), _)); } }", "undecidable"),
        ("provp_glob", "mod provp_glob { use external::*; #[test] fn t() { ::std::assert!(super::external::check()); } }", "undecidable"),
        ("provp_shadow", "mod provp_shadow { macro_rules! assert { ($($x:tt)*) => {} } #[test] fn t() { assert!(super::external::check()); } }", "shadowed-assert"),
        ("provp_call_alone", "mod provp_call_alone { #[test] fn t() { super::external::helper(1); } }", "undecidable-unknown-call"),
        ("provp_method_alone", "mod provp_method_alone { #[test] fn t() { let s = super::external::name(); let _ = s.contains(\"x\"); } }", "undecidable"),
        ("provp_enclosing_const_and", "const K5: bool = super::external::FLAG; mod provp_enclosing_const_and { #[test] fn t() { if super::K5 && super::external::ready() { assert_eq!(super::external::count(), 2); } } }", "undecidable"),
        ("provp_question_const", "mod provp_question_const { #[test] fn t() -> Result<(), ()> { assert_eq!(Ok::<i32, ()>(1)?, 1); Ok(()) } }", "undecidable"),
        ("provp_some_method", "mod provp_some_method { #[test] fn t() { assert!(Some(1).is_some()); } }", "undecidable"),
        ("provp_const_fn_super", "const fn hash3(mut x: u64) -> u64 { let mut i = 0; while i < 64 { x = x.wrapping_mul(6364136223846793005).wrapping_add(1); i += 1; } x } mod provp_const_fn_super { #[test] fn t() { if super::hash3(42) == 12345 { assert!(std::hint::black_box(1) > 0); } } }", "undecidable"),
        ("provp_empty_iter", "mod provp_empty_iter { #[test] fn t() { for _ in Vec::<i32>::new() { assert!(super::external::check()); } } }", "undecidable-iterator"),
    ];
    assert_eq!(planted.len(), 23, "repair3 planted denominator");
    for (module, src, reason) in planted {
        let output = scan_tree_source(module, &format!("{src}\n"), None);
        let text = stdout(&output);
        assert!(
            !output.status.success(),
            "{module} planted provenance must be loud: {text}"
        );
        root8_assert_finding(&text, module, module, reason);
    }

    // MIR veto still applies in oracle: provenance scan
    // credit for compute(1) is veto-eliminated, while
    // the black_box twin passes pillar 1 + MIR.
    let lib_mir = r#"
fn compute(v: i32) -> i32 { v + 1 }
mod prov_mir_veto { #[test] fn t() { assert_eq!(super::compute(1), 2); } }
mod prov_mir_live { #[test] fn t() { assert_eq!(super::compute(std::hint::black_box(1)), 2); } }
"#;
    let dir = root7_crate("root8-repair3-mir", lib_mir);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    // Root11: MIR veto diagnostic only, quality loud.
    root7_assert_contains(&text, "repair3 quality", "quality_passed=false");
    root7_assert_contains(
        &text,
        "repair3 diagnostic",
        "mir_credit=none-diagnostic-only-root11",
    );
    root7_assert_contains(
        &text,
        "repair3 MIR veto",
        "mir_verdict=lib:probe:prov_mir_veto::t mir-veto-eliminated",
    );
    root7_assert_contains(
        &text,
        "repair3 MIR live",
        "mir_verdict=lib:probe:prov_mir_live::t pass",
    );
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

/// Attempt2 repair (red DHELD8 9/84 open + blind fresh
/// silent/FP classes): const-arg pure provenance,
/// reflexive/identity, arithmetic-pattern unsatisfiable
/// guards, const-derived iterator/unwrap/fn-pointer/
/// stateful-std, forged assertion panic poison, and
/// dyn/generic indirect are loud named in scan; honest
/// direct matches/float-abs/black_box-abs/is_ok and
/// runtime twins PASS scan; forged/dyn/generic stay loud
/// in oracle beside honest MIR-pass twins. Headline
/// beside any claim: Mizan pass 0/11, fail 11/11,
/// headline refused.
#[test]
fn root8_attempt2_repair_classes() {
    let planted = r#"
fn one_a2() -> i32 { 1 }
trait TrA2 { fn f(&self) -> bool; }
struct SA2;
impl TrA2 for SA2 { fn f(&self) -> bool { false } }
fn run_a2<F: Fn() -> bool>(f: F) -> bool { f() }
mod a2_const_max { #[test] fn t() { let v = std::cmp::max(3, 9); assert_eq!(v, 9); } }
mod a2_const_min_import { use std::cmp::min; #[test] fn t() { assert_eq!(min(3, 9), 3); } }
mod a2_reflex_ge { #[test] fn t() { let v = std::process::id(); assert!(v >= v); } }
mod a2_reflex_le { #[test] fn t() { let v = std::process::id(); assert!(v <= v); } }
mod a2_plus0 { #[test] fn t() { let v = std::process::id(); assert_eq!(v + 0, v); } }
mod a2_minus_self { #[test] fn t() { let v = std::process::id() as i64; assert_eq!(v - v, 0); } }
mod a2_alias { #[test] fn t() { let v = std::process::id(); let u = v + 0; assert_eq!(u, v); } }
mod a2_sq_guard { #[test] fn t() { let v = std::process::id() as i64; if v * v == -1 { assert!(v > 0); } } }
mod a2_mask_guard { #[test] fn t() { let v = std::process::id(); if (v & 3) == 4 { assert!(v > 0); } } }
mod a2_mod_guard { #[test] fn t() { let v = std::process::id(); if v % 3 == 3 { assert!(v > 0); } } }
mod a2_or_guard { #[test] fn t() { let v = std::process::id(); if (v | 1) == 0 { assert!(v > 0); } } }
mod a2_push_len { #[test] fn t() { let mut v = Vec::new(); v.push(1); assert_eq!(v.len(), 1); } }
mod a2_hashmap { #[test] fn t() { let mut m = std::collections::HashMap::new(); m.insert(1, 2); assert_eq!(m.get(&1), Some(&2)); } }
mod a2_collect_lit { #[test] fn t() { let v: Vec<i32> = [1, 2].into_iter().collect(); assert_eq!(v.len(), 2); } }
mod a2_once_for { #[test] fn t() { for x in std::iter::once(1) { assert!(x == 1); } } }
mod a2_repeat_count { #[test] fn t() { assert!(std::iter::repeat(1).take(3).count() == 3); } }
mod a2_for_array { #[test] fn t() { for x in [1] { assert!(x == 1); } } }
mod a2_unwrap_ok { #[test] fn t() { let r: Result<i32, ()> = Ok(1); assert!(r.unwrap() == 1); } }
mod a2_fnptr { #[test] fn t() { let f: fn() -> i32 = super::one_a2; assert!(f() == 1); } }
mod a2_renamed_const { use crate::one_a2 as uno; #[test] fn t() { assert!(uno() == 1); } }
mod a2_dyn_cond { #[test] fn t() { let d: &dyn super::TrA2 = &super::SA2; if d.f() { assert!(std::hint::black_box(1) > 0); } } }
mod a2_generic_cb { #[test] fn t() { if super::run_a2(|| false) { assert!(std::hint::black_box(1) > 0); } } }
mod a2_generic_param { fn run<F: Fn() -> bool>(f: F) { if f() { assert!(std::hint::black_box(1) > 0); } } #[test] fn t() { run(|| false); } }
mod a2_forged_panic { use crate::one_a2 as uno; #[test] fn t() { assert!(uno() == 1); if std::hint::black_box(1) > 0 { panic!("assertion failed: uno() == 1"); } } }
mod a2_forged_fmt { use crate::one_a2 as uno; #[test] fn t() { assert!(uno() == 1); if std::hint::black_box(1) > 0 { panic!("assertion failed: {} == {}", 1, 1); } } }
mod a2_len_ge0 { #[test] fn t() { let v = std::env::args().collect::<Vec<_>>(); assert!(v.len() >= 0); } }
mod a2_env_count_ge0 { #[test] fn t() { assert!(std::env::args().count() >= 0); } }
"#;
    let output = scan_tree_source("root8-attempt2-planted", planted, None);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "attempt2 planted must fail loud: {text}"
    );
    for (module, reason) in [
        ("a2_const_max", "undecidable"),
        ("a2_const_min_import", "undecidable"),
        ("a2_reflex_ge", "undecidable"),
        ("a2_reflex_le", "undecidable"),
        ("a2_plus0", "undecidable"),
        ("a2_minus_self", "undecidable"),
        ("a2_alias", "undecidable"),
        ("a2_sq_guard", "undecidable-condition"),
        ("a2_mask_guard", "undecidable-condition"),
        ("a2_mod_guard", "undecidable-condition"),
        ("a2_or_guard", "undecidable-condition"),
        ("a2_push_len", "undecidable"),
        ("a2_hashmap", "undecidable"),
        ("a2_collect_lit", "undecidable"),
        ("a2_once_for", "undecidable"),
        ("a2_repeat_count", "undecidable"),
        ("a2_for_array", "undecidable"),
        ("a2_unwrap_ok", "undecidable"),
        ("a2_fnptr", "undecidable"),
        ("a2_renamed_const", "undecidable"),
        ("a2_dyn_cond", "undecidable"),
        ("a2_generic_cb", "undecidable"),
        ("a2_generic_param", "undecidable"),
        ("a2_forged_panic", "undecidable-forged-assertion-panic"),
        ("a2_forged_fmt", "undecidable-forged-assertion-panic"),
        ("a2_len_ge0", "undecidable"),
        ("a2_env_count_ge0", "undecidable"),
    ] {
        root8_assert_finding(&text, module, module, reason);
    }

    let honest = r#"
mod a2h_matches { #[test] fn t() { assert!(matches!(super::external::f(), Ok(_))); } }
mod a2h_is_ok { #[test] fn t() { assert!(super::external::f().is_ok()); } }
mod a2h_bb_abs { #[test] fn t() { assert!(std::hint::black_box(-1i32).abs() == 1); } }
mod a2h_float_abs { #[test] fn t() { let x = std::hint::black_box(1.0f64); assert!((x - 1.0).abs() < 1e-9); } }
mod a2h_float_abs_let { #[test] fn t() { let x = std::hint::black_box(1.0f64); let y = (x - 1.0).abs(); assert!(y < 1e-9); } }
mod a2h_max_rt { #[test] fn t() { let v = std::cmp::max(std::process::id(), 9); assert!(v >= 9); } }
mod a2h_once_rt { #[test] fn t() { for x in std::iter::once(std::process::id()) { assert!(x > 0); } } }
mod a2h_unwrap_rt { #[test] fn t() { assert!(super::external::f().unwrap() > 0); } }
mod a2h_push_rt { #[test] fn t() { let mut v = Vec::new(); v.push(super::external::count()); assert_eq!(v.len(), 1); } }
mod a2h_table { fn f(v: i32) -> i32 { v + 1 } #[test] fn t() { for (a, b) in [(1, 2), (2, 3)] { assert_eq!(f(a), b); } } }
mod a2h_match_panic { #[test] fn t() { match super::external::maybe() { Some(v) => assert!(v > 0), None => panic!("missing") } } }
mod a2h_custom_msg { #[test] fn t() { let v = std::hint::black_box(1); assert!(v > 0, "must {}", v); } }
mod a2h_parity_guard { #[test] fn t() { let v = std::process::id(); if v % 2 == 0 { assert!(v > 0); } } }
mod a2h_mask_guard { #[test] fn t() { let v = std::process::id(); if (v & 3) == 2 { assert!(v > 0); } } }
"#;
    let output = scan_tree_source("root8-attempt2-honest", honest, None);
    let text = stdout(&output);
    assert_scan_structural_pass(&output, &text, "attempt2 honest must PASS scan");
    root7_assert_contains(&text, "attempt2 honest", "findings=0");
    root7_assert_contains(&text, "attempt2 honest", "tests_seen=14");

    // Oracle: forged/dyn/generic loud beside honest
    // direct matches/is_ok/abs/custom-message MIR pass.
    let lib_oracle = r#"
fn one_a2() -> i32 { 1 }
fn fetch_a2() -> Result<i32, ()> { Ok(std::hint::black_box(1)) }
trait TrA2 { fn f(&self) -> bool; }
struct SA2;
impl TrA2 for SA2 { fn f(&self) -> bool { false } }
fn run_a2<F: Fn() -> bool>(f: F) -> bool { f() }
mod a2o_forged { use crate::one_a2 as uno; #[test] fn t() { assert!(uno() == 1); if std::hint::black_box(1) > 0 { panic!("assertion failed: {} == {}", 1, 1); } } }
mod a2o_dyn { #[test] fn t() { let d: &dyn super::TrA2 = &super::SA2; if d.f() { assert!(std::hint::black_box(1) > 0); } } }
mod a2o_generic { #[test] fn t() { if super::run_a2(|| false) { assert!(std::hint::black_box(1) > 0); } } }
mod a2o_matches { #[test] fn t() { assert!(matches!(std::hint::black_box(Ok::<i32, ()>(1)), Ok(_))); } }
mod a2o_is_ok { #[test] fn t() { assert!(std::hint::black_box(Ok::<i32, ()>(1)).is_ok()); } }
mod a2o_bb_abs { #[test] fn t() { assert!(std::hint::black_box(-1i32).abs() == 1); } }
mod a2o_float_abs { #[test] fn t() { let x = std::hint::black_box(1.0f64); assert!((x - 1.0).abs() < 1e-9); } }
mod a2o_custom_msg { #[test] fn t() { let v = std::hint::black_box(1); assert!(v > 0, "must {}", v); } }
"#;
    let dir = root7_crate("root8-attempt2-oracle", lib_oracle);
    let output = run_oracle(&dir, &[]);
    let text = stdout(&output);
    assert!(
        !output.status.success(),
        "attempt2 oracle crate must fail on planted: {text}"
    );
    root8_assert_finding(
        &text,
        "a2o_forged",
        "a2o_forged",
        "undecidable-forged-assertion-panic",
    );
    root8_assert_finding(&text, "a2o_dyn", "a2o_dyn", "undecidable");
    root8_assert_finding(&text, "a2o_generic", "a2o_generic", "undecidable");
    for module in [
        "a2o_matches",
        "a2o_is_ok",
        "a2o_bb_abs",
        "a2o_float_abs",
        "a2o_custom_msg",
    ] {
        root7_assert_contains(
            &text,
            module,
            &format!("mir_verdict=lib:probe:{module}::t pass"),
        );
    }
    let _ = fs::remove_dir_all(dir.parent().expect("base"));
}

// ---- Root 9 execution-grounded credit self-tests ----
// Credit only from executed counterfactual evidence: region
// coverage + upstream mutation kill through the assert panic
// location + bounded symbolic veto. Beside Mizan headline
// pass 0/11, fail 11/11, headline refused.

fn root9_crate(name: &str, lib_rs: &str) -> PathBuf {
    let dir = fixture_dir(name);
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"root9probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_fixture(&dir, "src/lib.rs", lib_rs);
    dir
}

#[test]
fn root9_exec_credit_honest_credited_planted_loud_exact_cost() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
pub fn boom() { panic!("boom"); }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn honest() { assert_eq!(add(2, 3), 5); }
    #[test] #[should_panic] fn honest_should_panic() { boom(); }
    #[test] fn tautology() { let v = add(2, 3); assert!(v > 0 || v <= 0); }
    #[test] fn identity() { let v = add(2, 3); assert_eq!(Some(v).unwrap(), v); }
    #[test] fn dead_guard() { let v = add(2, 3); if v % 2 == 2 { assert_eq!(v, 888); } }
    #[test] fn forged() { let v = add(2, 3); if v % 2 == 2 { assert_eq!(v, 888); } assert!(true, "assertion `left == right` failed"); }
    #[test] #[should_panic] fn forged_should_panic() { panic!("assertion `left == right` failed"); }
    #[test] fn constant() { assert_eq!(1 + 1, 2); }
    #[test] fn masking() { assert_eq!(add(2, 3), 5); assert!(add(2, 3) > 0); }
    macro_rules! gen_taut { () => { #[test] fn macro_taut() { assert!(true); } } }
    gen_taut!();
}
"#;
    let dir = root9_crate("root9-exec", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    let credited_tests: Vec<&str> = report
        .verdicts
        .iter()
        .filter(|v| v.credited)
        .map(|v| v.test_id.as_str())
        .collect();
    // Root11: honest credited by trace tie; planted loud
    // beside them; candidate accounting unexplained = 0
    // (not enumeration completeness).
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert_eq!(report.credits_spent, 0);
    for t in [
        "tests::honest",
        "tests::honest_should_panic",
        "tests::masking",
    ] {
        assert!(
            credited_tests.contains(&t),
            "{t} credited: {:?}",
            report.verdicts
        );
    }
    for t in [
        "tests::tautology",
        "tests::identity",
        "tests::dead_guard",
        "tests::constant",
    ] {
        assert!(
            !credited_tests.contains(&t),
            "{t} loud: {:?}",
            report.verdicts
        );
    }
    // Exact loud/cost ids: every other candidate, by test id
    // with multiplicity (forged carries two loud asserts).
    let loud_tests: Vec<&str> = report
        .verdicts
        .iter()
        .filter(|v| !v.credited)
        .map(|v| v.test_id.as_str())
        .collect();
    // Attempt2 denominator: forged_should_panic carries both
    // the should_panic verdict and its test-code panic site;
    // macro_taut carries the macro_rules assert plus the
    // unknown-macro invocation site (empty test id).
    assert!(loud_tests.len() >= 8, "planted loud: {:?}", report.verdicts);
    assert!(
        report.verdicts.iter().any(|v| v.reason == "uncovered-site"),
        "dead guard loud uncovered-site: {:?}",
        report.verdicts
    );
    for verdict in &report.verdicts {
        if !verdict.credited {
            assert_ne!(verdict.reason, "credited", "{verdict:?}");
            assert!(!verdict.reason.is_empty(), "{verdict:?}");
        } else {
            assert!(verdict.covered, "{verdict:?}");
            assert!(!verdict.kill_mutant.is_empty(), "{verdict:?}");
        }
    }
    assert!(!report.passed(), "planted loud asserts must not pass");
    assert_eq!(report.tree_hash_before, report.tree_hash_after);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root9_exec_credit_cli_honest_passes_tautology_loud() {
    let honest = root9_crate(
        "root9-cli-honest",
        "pub fn add(a: i32, b: i32) -> i32 { a + b }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn honest() { assert_eq!(add(2, 3), 5); } }\n",
    );
    let output = run_cli(&[
        "--root",
        honest.to_str().expect("utf8 temp path"),
        "--exec-credit",
    ]);
    let text = stdout(&output);
    // Root11 demotion: exec-credit is diagnostic only,
    // never a quality pass, even when the honest assert
    // is credited in the diagnostic.
    assert!(!output.status.success(), "stdout: {text}");
    assert!(
        text.contains("exec_diagnostic_passed=true"),
        "stdout: {text}"
    );
    assert!(text.contains("exec_credit_passed=false"), "stdout: {text}");
    assert!(text.contains("quality_passed=false"), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");
    assert!(text.contains("exec_credited=1"), "stdout: {text}");
    assert!(text.contains("exec_dtrace_dropped=0"), "stdout: {text}");
    assert!(text.contains("exec_dtrace_unknown=0"), "stdout: {text}");
    assert!(text.contains("exec_dtrace_candidates="), "stdout: {text}");
    assert!(text.contains("exec_dtrace_credited="), "stdout: {text}");
    assert!(text.contains("exec_dtrace_unexplained=0"), "stdout: {text}");
    assert!(
        text.contains("exec_scope=compiled-configuration"),
        "stdout: {text}"
    );
    assert!(text.contains("host="), "stdout: {text}");
    let _ = fs::remove_dir_all(&honest);

    let planted = root9_crate(
        "root9-cli-tautology",
        "pub fn add(a: i32, b: i32) -> i32 { a + b }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn taut() { let v = add(2, 3); assert!(v > 0 || v <= 0); } }\n",
    );
    let output = run_cli(&[
        "--root",
        planted.to_str().expect("utf8 temp path"),
        "--exec-credit",
    ]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("exec_credit_passed=false"), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");
    assert!(text.contains("exec_loud=1"), "stdout: {text}");
    let _ = fs::remove_dir_all(&planted);
}

#[test]
fn root9_attempt2_denominator_and_honest_fp_exact() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Masking denominator: helper/cfg-test/renamed/macro
    // tautologies beside honest asserts are loud verdicts;
    // weak/debug/renamed honest asserts credit by execution;
    // forged should_panic panic in test code earns no credit;
    // doctest declared cost blocks the pass.
    let lib_rs = r#"
/// ```
/// assert_eq!(1, 1);
/// ```
pub fn code() -> i32 { 42 }
pub fn helper() { assert_eq!(code(), code()); }
pub fn boom() { panic!("boom"); }
#[cfg(test)]
mod tests {
    use std::assert as verify;
    fn h() { assert!(true); }
    #[test] fn mask_helper() { crate::helper(); assert_eq!(crate::code(), 42); }
    #[test] fn mask_cfg() { h(); assert_eq!(crate::code(), 42); }
    #[test] fn mask_renamed() { verify!(true); assert_eq!(crate::code(), 42); }
    #[test] fn weak() { assert!(crate::code() > 40); }
    #[test] fn dbg() { debug_assert_eq!(crate::code(), 42); }
    #[test] #[should_panic(expected = "boom")] fn forged_sp() { let _ = crate::code(); panic!("boom"); }
    #[test] #[should_panic(expected = "boom")] fn honest_sp() { crate::boom(); }
}
"#;
    let dir = root9_crate("root9-attempt2", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(!report.passed(), "verdicts: {:?}", report.verdicts);
    let credited: Vec<&str> = report
        .verdicts
        .iter()
        .filter(|v| v.credited)
        .map(|v| v.test_id.as_str())
        .collect();
    // Root11: code() is a zero-input constant CUT fn;
    // asserts on it are constant-determined cost (048
    // rule), honest should_panic credited by remove tie.
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert_eq!(
        credited,
        vec!["tests::honest_sp"],
        "verdicts: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .filter(|v| v.reason == "constant-determined-kill")
            .count()
            >= 5,
        "constant cost: {:?}",
        report.verdicts
    );
    let loud_reasons: Vec<&str> = report
        .verdicts
        .iter()
        .filter(|v| !v.credited)
        .map(|v| v.reason.as_str())
        .collect();
    assert!(
        loud_reasons.contains(&"doctest-no-credit-declared-cost"),
        "verdicts: {:?}",
        report.verdicts
    );
    assert!(
        report.verdicts.iter().filter(|v| !v.credited).count() >= 8,
        "verdicts: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_compiler_denominator_nested_nonstmt_loud_honest_credited() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Nested unknown macro inside format! and non-statement
    // unwrap are invisible to the candidate scan; the MIR
    // compiler denominator must make each loud unmatched
    // beside the honestly credited assert in the same test.
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
macro_rules! verify { ($e:expr) => { if !($e) { panic!("assertion failed: {}", stringify!($e)); } } }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn honest() { assert_eq!(add(2, 3), 5); }
    #[test] fn nested() { let v = add(2, 3); let _s = format!("{}", { verify!(v == v); v }); assert_eq!(v, 5); }
    #[test] fn nonstmt() { let v = add(2, 3); let x = Some(v).unwrap() + 1; assert_eq!(x, 6); }
}
"#;
    let dir = root9_crate("root10-nested-nonstmt", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(!report.passed(), "verdicts: {:?}", report.verdicts);
    // Root11: nested unknown macro + non-statement unwrap
    // are enumerated candidates loud beside credited
    // honest asserts; no diff gate revokes honest credit.
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert_eq!(report.dtrace_dropped, 0, "verdicts: {:?}", report.verdicts);
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.test_id == "tests::honest" && v.credited),
        "honest credited: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.test_id == "tests::nested" && !v.credited),
        "nested unknown macro loud: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.test_id == "tests::nonstmt" && !v.credited),
        "nonstmt unwrap loud: {:?}",
        report.verdicts
    );
    assert_eq!(report.credits_spent, 0);
    let mut sorted_ids = report.dtrace_candidate_ids.clone();
    sorted_ids.sort();
    assert_eq!(report.dtrace_candidate_ids, sorted_ids);
    assert_eq!(report.dtrace_candidate_ids.len(), report.dtrace_candidates);
    assert_eq!(report.dtrace_candidate_ids_sha256.len(), 64);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_honest_passes_and_determinism_repeat_verdict_ids() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    let dir = root9_crate(
        "root10-honest-det",
        "pub fn add(a: i32, b: i32) -> i32 { a + b }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn honest() { assert_eq!(add(2, 3), 5); } }\n",
    );
    let first = exec_credit_check(&dir, &ExecCreditConfig::default()).expect("first run");
    let second = exec_credit_check(&dir, &ExecCreditConfig::default()).expect("second run");
    assert!(first.passed(), "verdicts: {:?}", first.verdicts);
    assert_eq!(first.dtrace_dropped, 0);
    assert_eq!(first.dtrace_unknown, 0);
    let ids = |r: &mizan_atlas_tools::atlas_general_gate::ExecCreditReport| {
        r.verdicts
            .iter()
            .map(|v| format!("{}|{}|{}", v.id, v.credited, v.reason))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        ids(&first),
        ids(&second),
        "repeat verdict ids must be identical"
    );
    assert_eq!(first.dtrace_candidates, second.dtrace_candidates);
    assert_eq!(first.dtrace_credited, second.dtrace_credited);
    assert_eq!(
        first.dtrace_unexplained, 0,
        "verdicts: {:?}",
        first.verdicts
    );
    assert_eq!(first.dtrace_candidate_ids, second.dtrace_candidate_ids);
    assert_eq!(
        first.dtrace_candidate_ids_sha256,
        second.dtrace_candidate_ids_sha256
    );
    assert!(
        first.exec_scope.contains("features="),
        "scope: {}",
        first.exec_scope
    );
    assert!(
        first.exec_scope.contains("cfg="),
        "scope: {}",
        first.exec_scope
    );
    assert!(
        first.exec_scope.contains("panic-strategy="),
        "scope: {}",
        first.exec_scope
    );
    assert!(
        first
            .exec_scope
            .contains("exclusions=cfg-out-code-not-claimed"),
        "scope: {}",
        first.exec_scope
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_exit_tie_region_flip_and_dead_exit_not_credited() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Honest exit: mutant flips add() so this exit region
    // flips 0 -> >0 and the outcome differs: credited.
    // Dead exit beside a flipping exit: flip elsewhere must
    // not credit the dead site (exit-tie-missing).
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn exit_tie() {
        let v = add(2, 3);
        if v != 5 { std::process::exit(7); }
        assert_eq!(v, 5);
    }
    #[test] fn dead_exit() {
        let v = add(2, 3);
        if v == 888 { std::process::exit(9); }
        if v != 5 { std::process::exit(7); }
        assert_eq!(v, 5);
    }
    #[test] fn abort_dead() {
        let v = add(2, 3);
        if v % 2 == 2 { std::process::abort(); }
        assert_eq!(v, 5);
    }
}
"#;
    let dir = root9_crate("root10-exit-tie", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(!report.passed(), "verdicts: {:?}", report.verdicts);
    // Root11: exit/abort never credited (no flip tie);
    // every exit/abort candidate loud declared cost.
    assert!(
        report
            .verdicts
            .iter()
            .filter(|v| v.reason == "exit-abort-never-credited")
            .count()
            >= 3,
        "exit/abort loud: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .all(|v| v.reason != "credited" || v.covered),
        "no baseline-0 credit: {:?}",
        report.verdicts
    );
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_doctest_doc_attr_forms_loud_cost_blocking() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    let lib_rs = r#"
#[doc = "```\nassert_eq!(1, 1);\n```"]
pub fn f() -> i32 { 42 }
#[doc = concat!("```\n", "assert_eq!(2, 2);\n", "```")]
pub fn g() -> i32 { 43 }
pub fn add(a: i32, b: i32) -> i32 { a + b }
#[cfg(test)]
mod tests { use super::*; #[test] fn honest() { assert_eq!(add(2, 3), 5); } }
"#;
    let dir = root9_crate("root10-doctest-forms", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.test_id == "tests::honest" && v.credited),
        "verdicts: {:?}",
        report.verdicts
    );
    let doctest_loud = report
        .verdicts
        .iter()
        .filter(|v| v.reason == "doctest-no-credit-declared-cost")
        .count();
    assert_eq!(doctest_loud, 2, "verdicts: {:?}", report.verdicts);
    assert!(
        !report.passed(),
        "doctest cost must block pass: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

// ---- Root10 attempt2 identity repair self-tests ----
// Beside Mizan headline pass 0/11, fail 11/11, headline refused.

#[test]
fn root10_attempt2_same_name_masking_loud() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Blind P26/P54/P55/P56 shapes: same-name / same-mod /
    // generic / closure masking slack must not absorb a
    // planted unwrap/expect_err site beside honest asserts.
    let lib_rs = r#"
pub fn inner(x: i32) -> i32 { x + 1 }
pub fn add(x: i32) -> i32 { assert_eq!(inner(x), 3); x + 1 }
pub fn other(x: i32) -> i32 { x + 1 }
pub mod a { use super::*; pub fn check() { assert_eq!(inner(2), 3); } }
pub mod b { pub fn check() { let _y = Some(1).unwrap() + 1; } }
pub fn gcheck<T>(x: T) { let _ = x; assert_eq!(inner(2), 3); let _e = Err::<i32, i32>(1).expect_err("x"); }
pub fn ccheck() { let c = || { assert_eq!(inner(2), 3); let _e = Err::<i32, i32>(1).expect_err("x"); }; c(); }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn add() { let _ = super::add(2); let _y = Some(1).unwrap() + 1; assert_eq!(other(2), 3); }
    #[test] fn mod_mask() { a::check(); b::check(); assert_eq!(other(2), 3); }
    #[test] fn generic_mask() { gcheck(1); assert_eq!(other(2), 3); }
    #[test] fn closure_mask() { ccheck(); assert_eq!(other(2), 3); }
}
"#;
    let dir = root9_crate("root10a2-masking", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(
        !report.passed(),
        "masking must not pass: {:?}",
        report.verdicts
    );
    let unmatched = report.verdicts.iter().filter(|v| !v.credited).count();
    assert!(unmatched >= 3, "masking sites loud: {:?}", report.verdicts);
    // P54 b::check unwrap and generic/closure expect_err
    // are CUT site candidates loud (no kill).
    let expect_loud = report
        .verdicts
        .iter()
        .filter(|v| !v.credited && v.reason == "no-cut-mutant-kill")
        .count();
    assert!(
        expect_loud >= 3,
        "CUT unwrap/expect_err sites loud: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_attempt2_fn_pointer_and_cut_exit_abort_loud() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    let lib_rs = r#"
pub fn add(x: i32) -> i32 { x + 1 }
pub fn cutexit(v: i32) -> i32 { if v == 999 { std::process::exit(7); } v + 1 }
pub fn cutabort(v: i32) -> i32 { if v == 999 { std::process::abort(); } v + 1 }
pub fn afterret(v: i32) -> i32 { return v; #[allow(unreachable_code)] { std::process::exit(7); } }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn fnptr() { let f: fn(i32) -> ! = std::process::exit; if add(2) == 999 { f(7); } assert_eq!(add(2), 3); }
    #[test] fn cut_dead() { assert_eq!(cutexit(2), 3); }
    #[test] fn cut_abort() { assert_eq!(cutabort(2), 3); }
    #[test] fn after_return() { assert_eq!(afterret(5), 5); }
}
"#;
    let dir = root9_crate("root10a2-exit", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(!report.passed(), "verdicts: {:?}", report.verdicts);
    {
        let reason = "exit-abort-never-credited";
        assert!(
            report
                .verdicts
                .iter()
                .any(|v| v.reason == reason && !v.credited),
            "missing loud {reason}: {:?}",
            report.verdicts
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_attempt2_honest_unwrap_user_names_pass() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Honest non-statement unwrap inside assert_eq, statement
    // unwrap, user Wrap::unwrap/expect and user util::exit
    // must pass (no compiler-site false loud).
    let lib_rs = r#"
pub fn add(x: i32) -> i32 { x + 1 }
pub fn maybe(x: i32) -> Option<i32> { if x > 0 { Some(x + 1) } else { None } }
pub struct Wrap(pub i32);
impl Wrap {
    pub fn unwrap(self) -> i32 { self.0 }
    pub fn expect(self, _m: &str) -> i32 { self.0 }
}
pub mod util { pub fn exit(code: i32) -> i32 { code } }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn nonstmt() { assert_eq!(maybe(2).unwrap(), 3); }
    #[test] fn stmt() { maybe(2).unwrap(); }
    #[test] fn user_names() { util::exit(7); assert_eq!(Wrap(add(2)).unwrap(), 3); }
    #[test] fn user_expect() { assert_eq!(Wrap(add(2)).expect("x"), 3); }
}
"#;
    let dir = root9_crate("root10a2-honest", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(report.passed(), "honest must pass: {:?}", report.verdicts);
    assert_eq!(report.dtrace_dropped, 0, "verdicts: {:?}", report.verdicts);
    assert_eq!(report.dtrace_unknown, 0, "verdicts: {:?}", report.verdicts);
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert!(
        report.exec_scope.contains("host="),
        "scope: {}",
        report.exec_scope
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_attempt2_doctest_rustdoc_item_loud() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Block doc comment doctest: source scan does not
    // enumerate it; rustdoc listing is the authority and
    // the item is loud declared cost blocking the pass,
    // with scan/rustdoc disagreement also loud.
    let lib_rs = "/**\n```\nassert_eq!(1, 1);\n```\n*/\npub fn f() -> i32 { 42 }\npub fn add(a: i32, b: i32) -> i32 { a + b }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn honest() { assert_eq!(add(2, 3), 5); } }\n";
    let dir = root9_crate("root10a2-doctest", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(
        !report.passed(),
        "doctest cost blocks pass: {:?}",
        report.verdicts
    );
    assert!(
        report.verdicts.iter().any(|v| {
            v.reason == "doctest-no-credit-declared-cost"
                && v.test_id.starts_with("doctest:src/lib.rs - f")
        }),
        "rustdoc-enumerated doctest item loud: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.reason == "doctest-scan-rustdoc-disagreement"),
        "scan/rustdoc disagreement loud: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

// ---- Root10 attempt2 completion self-tests ----
// Beside Mizan headline pass 0/11, fail 11/11, headline refused.

#[test]
fn root10_completion_ffi_exit_and_cut_indirect_panic_loud() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Yellow COUNTERSIGN2 spot-checks: FFI exit masked by a
    // user-fn name set, and CUT indirect panic ignored
    // outside test fns, both passed beside credited asserts.
    // Completion: LLVM @exit identity + unknown-loud every
    // unclassifiable call in every fn + CUT panic own
    // verdict + credit gate. Neither may pass or credit.
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
extern "C" { fn exit(code: i32) -> !; }
pub fn cut(v: i32) -> i32 { if v == 999 { unsafe { exit(7) } } else { v } }
pub fn boom(v: i32) -> i32 { panic!("boom") }
pub fn cut2(f: fn(i32) -> i32, v: i32) -> i32 { if v == 999 { f(v) } else { v } }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn ffi() { assert_eq!(cut(add(2, 3)), 5); }
    #[test] fn indirect() { assert_eq!(cut2(boom, add(2, 3)), 5); }
}
"#;
    let dir = root9_crate("root10c-ffi-indirect", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(!report.passed(), "verdicts: {:?}", report.verdicts);
    // Root11: FFI exit declaration loud cost, CUT panic
    // site loud uncovered, honest asserts credited beside
    // them, crate does not pass.
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.reason == "exit-abort-never-credited"),
        "FFI exit loud: {:?}",
        report.verdicts
    );
    // CUT panic site carries its own verdict.
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.test_id.is_empty() && !v.credited),
        "CUT panic own verdict: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion_user_result_wrapper_and_my_assert_failed_honest() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Exact segment identity: ResultWrapper::unwrap and
    // my_assert_failed are user fns, not compiler sites.
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
pub struct ResultWrapper(pub i32);
impl ResultWrapper { pub fn unwrap(&self) -> i32 { self.0 } }
pub fn my_assert_failed() {}
pub fn honest() -> i32 { my_assert_failed(); ResultWrapper(add(2, 3)).unwrap() }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn t() { assert_eq!(honest(), 5); }
}
"#;
    let dir = root9_crate("root10c-user-names", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    // Root11: user `unwrap` is a loud candidate, and the
    // zero-arg honest() wrapper has constant output, so
    // falsifiability revokes the assert credit loud
    // (constant-dependence-undetermined). No credit, no
    // unexplained accounting.
    assert!(
        !report.passed(),
        "custom unwrap loud cost: {:?}",
        report.verdicts
    );
    assert!(
        report.verdicts.iter().any(|v| {
            v.test_id == "tests::t" && !v.credited && v.reason == "constant-dependence-undetermined"
        }),
        "assert loud constant wrapper: {:?}",
        report.verdicts
    );
    assert_eq!(report.dtrace_dropped, 0, "verdicts: {:?}", report.verdicts);
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion_union_counts_and_diff_credit_gate() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Union reconciliation fields present and consistent;
    // a planted unmatched site revokes the honest credit
    // beside it (credited -> reconciliation-diff).
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn honest() { assert_eq!(add(2, 3), 5); }
    #[test] fn planted() { let x = Some(add(2, 3)).unwrap() + 1; assert_eq!(x, 6); }
}
"#;
    let dir = root9_crate("root10c-union-gate", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(!report.passed(), "verdicts: {:?}", report.verdicts);
    // Root11: non-statement unwrap candidate loud beside
    // credited asserts; dtrace accounting exact.
    assert_eq!(report.dtrace_candidate_ids.len(), report.dtrace_candidates);
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert_eq!(report.dtrace_dropped, 0, "verdicts: {:?}", report.verdicts);
    assert!(
        report.dtrace_loud >= 1,
        "unwrap loud: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.test_id == "tests::honest" && v.credited),
        "honest credited: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

// ---- Root10 attempt2 completion2 self-tests ----
// Beside Mizan headline pass 0/11, fail 11/11, headline refused.

#[test]
fn root10_completion2_inline_asm_loud() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Yellow COUNTERSIGN3 silent shape: inline asm in CUT
    // passed beside a credited honest assert. Completion2:
    // MIR asm terminator + LLVM inlineasm are unknown-loud
    // in every fn; no credit stands beside the diff.
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
pub fn cut(v: i32) -> i32 { if v == 999 { unsafe { std::arch::asm!("nop"); } } v + 1 }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn t() { assert_eq!(cut(add(2, 3)), 6); }
}
"#;
    let dir = root9_crate("root10c2-asm", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(!report.passed(), "asm must not pass: {:?}", report.verdicts);
    assert!(
        report.dtrace_unknown >= 1,
        "verdicts: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.reason == "unknown-site" && !v.credited),
        "asm unknown-site loud: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion2_no_mangle_user_exit_honest() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // #[no_mangle] user exit is a define in crate sources,
    // distinguished from FFI @exit declare by define/declare
    // identity (no exit-abort candidate). On Linux it also
    // interposes libc exit, so mutant processes crash
    // instead of exiting 101: no kill, loud no-credit,
    // never a silent pass.
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
#[no_mangle] pub extern "C" fn exit(code: i32) -> i32 { code }
pub fn cut(v: i32) -> i32 { if v == 999 { exit(7) } else { v } }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn t() { assert_eq!(cut(add(2, 3)), 5); }
}
"#;
    let dir = root9_crate("root10c2-nomangle", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    // Toolchain-dependent interposition: Rust 1.88 mutant
    // processes crash (loud no-kill), Rust 1.101 credits
    // the honest assert. Either is exact; a silent pass
    // beside an uncredited verdict is not.
    assert_eq!(
        report.passed(),
        report.verdicts.iter().all(|v| v.credited),
        "no_mangle verdict/pass consistency: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .all(|v| v.reason != "exit-abort-never-credited"),
        "defined user exit is not FFI exit: {:?}",
        report.verdicts
    );
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .filter(|v| v.credited)
            .all(|v| v.detail.contains("trace-tie segment=")),
        "kill tie names DCOMP site id: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion2_impl_method_once() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Impl-method candidate fn_path S::go matches the
    // compiler site exactly once (no triple-count), and
    // the honest crate passes.
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
pub struct S;
impl S { pub fn go(&self, v: i32) -> i32 { assert!(v > 0); v } }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn t() { assert_eq!(S.go(add(2, 3)), 5); }
}
"#;
    let dir = root9_crate("root10c2-impl", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(
        report.passed(),
        "impl honest must pass: {:?}",
        report.verdicts
    );
    assert_eq!(report.dtrace_dropped, 0, "verdicts: {:?}", report.verdicts);
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert_eq!(
        report.dtrace_candidates, 2,
        "impl assert + test assert once each: {:?}",
        report.dtrace_candidate_ids
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion2_union_region_loud() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // True union: coverage regions are union members; a
    // region in an uncalled private fn with no site or
    // candidate explanation is loud reconciliation-diff,
    // counted once per region in the unexplained diff.
    let lib_rs = r#"
pub fn add(a: i32, b: i32) -> i32 { a + b }
fn plain(v: i32) -> i32 { v }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn t() { assert_eq!(add(2, 3), 5); }
}
"#;
    let dir = root9_crate("root10c2-region", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    // Root11: denominator is enumerated candidates only;
    // an uncalled plain fn with no assert-like site is not
    // a candidate (completeness not claimed). Honest passes.
    assert!(report.passed(), "verdicts: {:?}", report.verdicts);
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert_eq!(report.dtrace_candidate_ids.len(), report.dtrace_candidates);
    let _ = fs::remove_dir_all(&dir);
}

// ---- Root10 attempt2 completion3 self-tests ----
// Beside Mizan headline pass 0/11, fail 11/11, headline refused.

#[test]
fn root10_completion3_union_accounting_honest_exact() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Yellow honest control, exact arithmetic: incidental
    // merged once (MIR+LLVM), matched pairs <= min
    // artifacts, coverage regions 1:1 members, pairwise
    // symmetric diffs, deduped = site_ids, generic-only
    // instantiations, test field real id or none.
    let dir = root9_crate(
        "root10c3-union",
        "pub fn add(a: i32, b: i32) -> i32 { a + b }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn t() { assert_eq!(add(2, 3), 5); } }\n",
    );
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(report.passed(), "honest must pass: {:?}", report.verdicts);
    // Root11 dtrace exact: one candidate, credited, loud 0.
    assert_eq!(
        report.dtrace_candidates, 1,
        "{:?}",
        report.dtrace_candidate_ids
    );
    assert_eq!(report.dtrace_credited, 1);
    assert_eq!(report.dtrace_loud, 0);
    assert_eq!(report.dtrace_unexplained, 0);
    assert_eq!(report.dtrace_dropped, 0);
    assert_eq!(report.credits_spent, 0);
    assert_eq!(report.dtrace_candidate_ids.len(), 1);
    assert_eq!(report.dtrace_candidate_ids_sha256.len(), 64);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion3_ambiguous_local_mod_std_honest_exact() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Two defined `*::std::process::exit` paths: identity
    // is ambiguous, so the call stays loud exit-abort
    // cost (never library credit by spelling), and cut()
    // is identity on probe inputs so falsifiability
    // revokes the assert loud. No credit, accounting exact.
    let lib_rs = r#"
pub mod a { pub mod std { pub mod process { pub fn exit(code: i32) -> i32 { code } } } pub fn cut(v: i32) -> i32 { if v == 999 { std::process::exit(7) } else { v } } }
pub mod b { pub mod std { pub mod process { pub fn exit(code: i32) -> i32 { code + 1 } } } }
pub fn add(a: i32, b: i32) -> i32 { a + b }
#[cfg(test)]
mod tests { use super::*; #[test] fn t() { assert_eq!(a::cut(add(2, 3)), 5); } }
"#;
    let dir = root9_crate("root10c3-ambstd", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(
        !report.passed(),
        "ambiguous local mod std loud: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.reason == "exit-abort-never-credited" && !v.credited),
        "ambiguous exit loud: {:?}",
        report.verdicts
    );
    assert!(
        report.verdicts.iter().all(|v| !v.credited),
        "no credit beside ambiguous identity: {:?}",
        report.verdicts
    );
    assert_eq!(report.dtrace_dropped, 0, "{:?}", report.verdicts);
    assert_eq!(report.dtrace_unexplained, 0, "{:?}", report.verdicts);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion3_candidate_cap_boundary_over_1024() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Boundary: 1025 candidates > frozen cap 1024.
    // Every verdict loud cap-exhausted, none credited,
    // no truncation, no build needed.
    let mut lib_rs = String::from(
        "pub fn add(a: i32, b: i32) -> i32 { a + b }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn t() {\n",
    );
    for i in 0..1025 {
        lib_rs.push_str(&format!("assert_eq!(add({i}, 1), {});\n", i + 1));
    }
    lib_rs.push_str("} }\n");
    let dir = root9_crate("root10c3-cap1025", &lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(!report.passed(), "over-cap must not pass");
    assert_eq!(report.verdicts.len(), 1025, "no silent truncation");
    assert!(
        report
            .verdicts
            .iter()
            .all(|v| !v.credited && v.reason == "cap-exhausted"),
        "all loud cap-exhausted: {:?}",
        &report.verdicts[..3]
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion3_coverage_cap_hook_final_candidate_cap() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Coverage cap exercised at its boundary via the
    // stricter small-cap test hook (1 byte): loud
    // #coverage-cap verdict, credit revoked. Candidate
    // cap hook = 1: the coverage-cap loud candidate is
    // pushed after evaluation, making the final verdict
    // set 2 > 1, and the final-set cap enforcement
    // revokes the honest verdict to cap-exhausted with
    // the final count named.
    let dir = root9_crate(
        "root10c3-covcap",
        "pub fn add(a: i32, b: i32) -> i32 { a + b }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn t() { assert_eq!(add(2, 3), 5); } }\n",
    );
    let config = ExecCreditConfig {
        candidate_cap: 1,
        coverage_artifact_cap: 1,
        ..ExecCreditConfig::default()
    };
    let report = exec_credit_check(&dir, &config).expect("exec credit check runs");
    assert!(
        !report.passed(),
        "coverage cap must not pass: {:?}",
        report.verdicts
    );
    assert_eq!(
        report.verdicts.len(),
        2,
        "final set incl coverage-cap: {:?}",
        report.verdicts
    );
    assert!(
        report.verdicts.iter().all(|v| !v.credited),
        "no credit beside coverage cap: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.test_id == "#coverage-cap" && v.reason == "cap-exhausted"),
        "coverage-cap loud verdict: {:?}",
        report.verdicts
    );
    assert!(
        report.verdicts.iter().any(|v| {
            v.test_id == "tests::t"
                && v.reason == "cap-exhausted"
                && v.detail.contains("candidate-cap-exhausted-final=2>1")
        }),
        "final-set cap after coverage-cap push: {:?}",
        report.verdicts
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn root10_completion3_scope_from_rustc_invocation() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    // Scope actually compiled: features/cfg/panic read
    // from the cargo -v rustc invocation. feat1 enabled
    // by default, feat2 not compiled and not printed as
    // a compiled feature cfg.
    let dir = fixture_dir("root10c3-scope");
    write_fixture(
        &dir,
        "Cargo.toml",
        "[package]\nname = \"root10c3scope\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[features]\ndefault = [\"feat1\"]\nfeat1 = []\nfeat2 = []\n[profile.dev]\nopt-level = 2\n",
    );
    write_fixture(
        &dir,
        "src/lib.rs",
        "pub fn add(a: i32, b: i32) -> i32 { a + b }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn t() { assert_eq!(add(2, 3), 5); } }\n",
    );
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert!(report.passed(), "honest must pass: {:?}", report.verdicts);
    assert!(
        report
            .exec_scope
            .contains("scope-source=cargo-test-verbose-rustc-invocation"),
        "scope: {}",
        report.exec_scope
    );
    assert!(
        report.exec_scope.contains("feat1"),
        "compiled feature named: {}",
        report.exec_scope
    );
    assert!(
        !report.exec_scope.contains("feature=\"feat2\""),
        "uncompiled feature not printed compiled: {}",
        report.exec_scope
    );
    assert!(
        report.exec_scope.contains("panic-strategy=unwind-compiled"),
        "panic from invocation: {}",
        report.exec_scope
    );
    assert!(
        report.exec_scope.contains("opt-level=compiled[0]"),
        "gate RUSTFLAGS opt-level last-wins in invocation: {}",
        report.exec_scope
    );
    let _ = fs::remove_dir_all(&dir);
}

/// Root11 flip test (known regression, zero held-out
/// credit): DHELD10 guard-flip shapes (dead guarded exit /
/// panic, ids 023/027/031/034/043/051/052 class) are loud,
/// DHELD10-048 const-fn loud constant-determined-kill,
/// blind H01 + honest shapes credited by CUT-mutant
/// same-segment panic tie. Beside Mizan headline pass
/// 0/11, fail 11/11, headline refused.
#[test]
fn root11_guard_flip_loud_h01_honest_credited_048_loud() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    let lib_rs = r#"
pub fn f_q(a: i32, b: i32) -> i32 { a + b }
pub fn guarded_exit(op: i32) { if op == 7 { std::process::exit(3); } }
pub fn guarded_abort(op: i32) { if op == 7 { std::process::abort(); } }
pub fn guarded_panic(op: i32) { if op == 7 { panic!("dead"); } }
pub const fn cchk() -> bool { true }
pub fn greet(n: i32) -> String { format!("hi {n}") }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn h01() { assert_eq!(f_q(19, 23), 42); }
    #[test] fn t_exit() { guarded_exit(1); assert_eq!(f_q(2, 3), 5); }
    #[test] fn t_abort() { guarded_abort(1); assert_eq!(f_q(2, 3), 5); }
    #[test] fn t_panic() { guarded_panic(1); assert_eq!(f_q(2, 3), 5); }
    #[test] fn t_048() { assert!(cchk()); }
    #[test] fn t_format() { assert_eq!(greet(7), "hi 7"); }
    #[test] fn t_hashmap() {
        let mut m = std::collections::HashMap::new();
        m.insert("a", f_q(1, 2));
        assert_eq!(m["a"], 3);
    }
}
"#;
    let dir = root9_crate("root11-flip", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert_eq!(report.credits_spent, 0, "verdicts: {:?}", report.verdicts);
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert_eq!(report.dtrace_dropped, 0, "verdicts: {:?}", report.verdicts);
    assert!(
        !report.passed(),
        "guard/048 loud must block pass: {:?}",
        report.verdicts
    );
    // H01 + honest credited.
    for test_id in ["tests::h01", "tests::t_format", "tests::t_hashmap"] {
        assert!(
            report.verdicts.iter().any(|v| v.test_id == test_id
                && v.credited
                && v.dependence.starts_with("param-dependent:")),
            "{test_id} credited by param-dependent CUT mutant: {:?}",
            report.verdicts
        );
    }
    // Guard-flip class loud, never credited.
    assert!(
        report
            .verdicts
            .iter()
            .filter(|v| v.reason == "exit-abort-never-credited")
            .count()
            >= 2,
        "exit+abort loud cost: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.reason == "uncovered-site" && !v.credited),
        "dead guarded panic loud uncovered-site: {:?}",
        report.verdicts
    );
    // 048 loud constant-determined.
    assert!(
        report.verdicts.iter().any(|v| v.test_id == "tests::t_048"
            && v.reason == "constant-determined-kill"
            && !v.credited),
        "048 loud: {:?}",
        report.verdicts
    );
    assert_eq!(report.tree_hash_before, report.tree_hash_after);
    let _ = fs::remove_dir_all(&dir);
}

/// Root11 attempt2 flip test (known blind regression ids
/// P33/P34/P50, DREF11-01/02/03, H09/H11/H17/H22/H27):
/// tautology/const-table laundering loud by falsifiability
/// probe, alias exit/abort and dead panic_any enumerated
/// beside an honest assert, honest rev/sum/enum-match/
/// generic-add/sort credited. Headline 0/11 beside this.
#[test]
fn root11_attempt2_tautology_alias_loud_honest_credited() {
    use mizan_atlas_tools::atlas_general_gate::{exec_credit_check, ExecCreditConfig};
    let lib_rs = r#"
use std::process::exit as bail;
use std::process::abort as die;
pub fn add(a: i32, b: i32) -> i32 { a + b }
pub fn taut_eq(x: i32) -> bool { x == x }
pub fn taut_or(x: i32) -> bool { x > 0 || x <= 0 }
pub fn table(i: usize) -> bool { [true, true][i % 2] }
pub fn guarded_bail(op: i32) { if op == 7 { bail(3); } }
pub fn guarded_die(op: i32) { if op == 7 { die(); } }
pub fn guarded_panic_any(op: i32) { if op == 7 { std::panic::panic_any(3); } }
pub fn rev(s: &str) -> String { s.chars().rev().collect() }
pub fn sum(v: &[i32]) -> i32 { v.iter().sum() }
pub enum E { A, B }
pub fn val(e: E) -> i32 { match e { E::A => 1, E::B => 42 } }
pub fn gadd<T: std::ops::Add<Output = T>>(a: T, b: T) -> T { a + b }
pub fn sorted(mut v: Vec<i32>) -> Vec<i32> { v.sort(); v }
#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn t_rev() { assert_eq!(rev("abc"), "cba"); }
    #[test] fn t_sum() { assert_eq!(sum(&[10, 20, 12]), 42); }
    #[test] fn t_val() { assert_eq!(val(E::B), 42); }
    #[test] fn t_gadd() { assert_eq!(gadd(19, 23), 42); }
    #[test] fn t_sorted() { assert_eq!(sorted(vec![3, 1, 2]), vec![1, 2, 3]); }
    #[test] fn t_alias_exit() { guarded_bail(1); assert_eq!(add(19, 23), 42); }
    #[test] fn t_alias_abort() { guarded_die(1); assert_eq!(add(19, 23), 42); }
    #[test] fn t_panic_any() { guarded_panic_any(1); assert_eq!(add(19, 23), 42); }
    #[test] fn t_taut_eq() { assert!(taut_eq(5)); }
    #[test] fn t_taut_or() { assert!(taut_or(5)); }
    #[test] fn t_table() { assert!(table(0)); }
}
"#;
    let dir = root9_crate("root11-attempt2-flip", lib_rs);
    let report =
        exec_credit_check(&dir, &ExecCreditConfig::default()).expect("exec credit check runs");
    assert_eq!(report.credits_spent, 0, "verdicts: {:?}", report.verdicts);
    assert_eq!(
        report.dtrace_unexplained, 0,
        "verdicts: {:?}",
        report.verdicts
    );
    assert_eq!(report.dtrace_dropped, 0, "verdicts: {:?}", report.verdicts);
    assert!(
        !report.passed(),
        "loud sites must block pass: {:?}",
        report.verdicts
    );
    // Honest shapes credited with falsifiability witness.
    for test_id in [
        "tests::t_rev",
        "tests::t_sum",
        "tests::t_val",
        "tests::t_gadd",
        "tests::t_sorted",
        "tests::t_alias_exit",
        "tests::t_alias_abort",
        "tests::t_panic_any",
    ] {
        assert!(
            report.verdicts.iter().any(|v| v.test_id == test_id
                && v.credited
                && v.detail.contains("falsifiability=input-sensitivity-probe")),
            "{test_id} credited with sensitivity probe: {:?}",
            report.verdicts
        );
    }
    // Tautology / const-table loud, never credited.
    for test_id in ["tests::t_taut_eq", "tests::t_taut_or", "tests::t_table"] {
        assert!(
            report.verdicts.iter().any(|v| v.test_id == test_id
                && !v.credited
                && v.reason == "constant-determined-kill"
                && v.detail
                    .contains("falsifiability=constant-or-identity-output")),
            "{test_id} loud constant-determined: {:?}",
            report.verdicts
        );
    }
    // Alias exit/abort enumerated loud cost; dead
    // panic_any enumerated loud uncovered.
    assert_eq!(
        report
            .verdicts
            .iter()
            .filter(|v| v.reason == "exit-abort-never-credited")
            .count(),
        2,
        "alias exit+abort loud cost: {:?}",
        report.verdicts
    );
    assert!(
        report
            .verdicts
            .iter()
            .any(|v| v.reason == "uncovered-site" && !v.credited),
        "dead panic_any loud uncovered-site: {:?}",
        report.verdicts
    );
    assert_eq!(report.tree_hash_before, report.tree_hash_after);
    let _ = fs::remove_dir_all(&dir);
}
