//! CLI wiring tests for the `atlas_general_gate` binary: argument
//! and exit-code behavior on fixture trees built in a temp dir.
//! Fixture sources are assembled from fragments so this file itself
//! stays clean when the gate scans the crate that contains it.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn fixture_dir(name: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!(
        "atlas-general-gate-cli-{name}-{}-{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create fixture dir");
    dir
}

fn write_fixture(dir: &Path, file: &str, source: &str) {
    fs::write(dir.join(file), source).expect("write fixture file");
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_atlas_general_gate"))
        .args(args)
        .output()
        .expect("run atlas_general_gate CLI")
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn honest_source() -> String {
    format!(
        "#[{}]\nfn honest() {{\n    assert_eq!(1 + 1, 2);\n}}\n",
        "test"
    )
}

fn silent_source() -> String {
    // An ignore marker with no stated reason, assembled in pieces.
    format!(
        "#[{}]\n#[{}]\nfn silent() {{\n    assert_eq!(1 + 1, 2);\n}}\n",
        "test",
        concat!("ig", "nore")
    )
}

#[test]
fn honest_tree_scan_candidate_only_no_quality_credit() {
    let dir = fixture_dir("honest");
    write_fixture(&dir, "lib.rs", &honest_source());
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let text = stdout(&output);
    // Scan is candidate-only for quality (quality_passed=false,
    // passed=false) but the structural denominator result is
    // the exit authority when pins match (USAGE/CI contract,
    // 2026-12-30).
    assert!(output.status.success(), "stdout: {text}");
    assert!(text.contains("pattern_version=21"), "stdout: {text}");
    assert!(
        text.contains("scan_quality=candidate-only-no-quality-credit"),
        "stdout: {text}"
    );
    assert!(
        text.contains("quality_credit=none-scan-mode"),
        "stdout: {text}"
    );
    assert!(text.contains("doctest_quality_proven=0"), "stdout: {text}");
    assert!(
        text.contains("scan_structural_passed=true"),
        "stdout: {text}"
    );
    assert!(text.contains("quality_passed=false"), "stdout: {text}");
    assert!(text.contains("files_scanned=1"), "stdout: {text}");
    assert!(text.contains("tests_seen=1"), "stdout: {text}");
    assert!(text.contains("findings=0"), "stdout: {text}");
    assert!(text.contains("config_fingerprint="), "stdout: {text}");
    assert!(text.contains("anchor="), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn silent_tree_exits_nonzero_naming_the_finding() {
    let dir = fixture_dir("silent");
    write_fixture(&dir, "lib.rs", &silent_source());
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("findings=1"), "stdout: {text}");
    assert!(
        text.contains("finding file=lib.rs") && text.contains("kind=ignore-without-reason"),
        "stdout: {text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn zero_test_tree_exits_nonzero() {
    let dir = fixture_dir("zero-test");
    write_fixture(&dir, "lib.rs", "pub fn f() -> i32 {\n    1\n}\n");
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("tests_seen=0"), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn missing_root_exits_nonzero_with_usage_on_stderr() {
    let dir = fixture_dir("missing");
    let missing = dir.join("does-not-exist");
    let output = run_cli(&["--root", missing.to_str().expect("utf8 temp path")]);
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(
        stderr.contains("usage: atlas_general_gate"),
        "stderr: {stderr}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn anchor_match_is_case_insensitive_and_wrong_anchor_fails() {
    let dir = fixture_dir("anchor");
    write_fixture(&dir, "lib.rs", &honest_source());
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let first = run_cli(&["--root", &root]);
    assert!(
        first.status.success(),
        "scan candidate-only: {}",
        stdout(&first)
    );
    assert!(stdout(&first).contains("scan_structural_passed=true"));
    let text = stdout(&first);
    let anchor = text
        .lines()
        .find_map(|line| line.strip_prefix("anchor="))
        .expect("anchor line in CLI output")
        .to_string();
    assert_eq!(anchor.len(), 64, "anchor: {anchor}");

    let upper = anchor.to_uppercase();
    let matched = run_cli(&["--root", &root, "--anchor", &upper]);
    assert!(
        matched.status.success(),
        "scan candidate-only: {}",
        stdout(&matched)
    );
    assert!(stdout(&matched).contains("anchor_match=true"));

    let wrong = "0".repeat(64);
    assert_ne!(wrong, anchor);
    let mismatched = run_cli(&["--root", &root, "--anchor", &wrong]);
    assert!(!mismatched.status.success());
    assert!(stdout(&mismatched).contains("anchor_match=false"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn anchor_and_fingerprint_trim_surrounding_whitespace() {
    let dir = fixture_dir("anchor-trim");
    write_fixture(&dir, "lib.rs", &honest_source());
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let first = run_cli(&["--root", &root]);
    assert!(
        first.status.success(),
        "scan candidate-only: {}",
        stdout(&first)
    );
    assert!(stdout(&first).contains("scan_structural_passed=true"));
    let text = stdout(&first);
    let anchor = text
        .lines()
        .find_map(|line| line.strip_prefix("anchor="))
        .expect("anchor line in CLI output")
        .to_string();
    let fingerprint = text
        .lines()
        .find_map(|line| line.strip_prefix("config_fingerprint="))
        .expect("fingerprint line in CLI output")
        .to_string();
    // A pin pasted from a file carries surrounding whitespace;
    // the library trims it, so the CLI must too.
    let padded_anchor = format!("  {anchor}\n");
    let padded_fingerprint = format!("\t{fingerprint} ");
    let matched = run_cli(&[
        "--root",
        &root,
        "--anchor",
        &padded_anchor,
        "--fingerprint",
        &padded_fingerprint,
    ]);
    assert!(
        matched.status.success(),
        "scan candidate-only: {}",
        stdout(&matched)
    );
    assert!(stdout(&matched).contains("anchor_match=true"));
    assert!(stdout(&matched).contains("fingerprint_match=true"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn never_compiled_only_tree_exits_nonzero_with_zero_tests() {
    let dir = fixture_dir("cfg-only");
    let source = format!(
        "#[cfg({})]\n#[{}]\nfn t() {{\n    assert_eq!(1, 1);\n}}\n",
        "any()", "test"
    );
    write_fixture(&dir, "lib.rs", &source);
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("tests_seen=0"), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn dead_external_mod_only_tree_exits_nonzero_and_live_mod_structural() {
    // `#[cfg(any())] mod tests;`: the external file is never
    // compiled, so it cannot satisfy the denominator.
    let dir = fixture_dir("cfg-ext-mod");
    let lib = format!("#[cfg({})]\nmod tests;\n", "any()");
    write_fixture(&dir, "lib.rs", &lib);
    write_fixture(&dir, "tests.rs", &honest_source());
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("tests_seen=0"), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);

    let dir = fixture_dir("live-ext-mod");
    write_fixture(&dir, "lib.rs", "mod tests;\n");
    write_fixture(&dir, "tests.rs", &honest_source());
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let text = stdout(&output);
    assert!(
        output.status.success(),
        "structural scan pass, quality still false: {text}"
    );
    assert!(text.contains("tests_seen=1"), "stdout: {text}");
    assert!(
        text.contains("scan_structural_passed=true"),
        "stdout: {text}"
    );
    assert!(text.contains("passed=false"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn block_doc_comment_doctest_only_tree_scan_only_loud_unproven() {
    // Root 8 replacement for the superseded pre-root7 test
    // (lock section 7): a doctest in a block doc comment is a
    // separate denominator from tests and is never merged into
    // tests_seen. Scan-only mode has no rustdoc listing or
    // execution authority, so a doctest-only tree does not pass
    // scan-only: it exits nonzero, passed=false, and prints the
    // unproven parser-candidate authority by name. The oracle
    // path (rustdoc listing + execution + body quality) is the
    // passing route for doctests; scan alone never proves one.
    let dir = fixture_dir("block-doctest");
    let source = "/**\n```\nassert_eq!(1 + 1, 2);\n```\n*/\npub fn f() {}\n";
    write_fixture(&dir, "lib.rs", source);
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("tests_seen=0"), "stdout: {text}");
    assert!(text.contains("doctests_seen=1"), "stdout: {text}");
    assert!(text.contains("doctest_candidates=1"), "stdout: {text}");
    assert!(
        text.contains("doctest_authority=parser-candidates-unproven"),
        "stdout: {text}"
    );
    assert!(
        text.contains("doctest_candidate file=lib.rs"),
        "stdout: {text}"
    );
    assert!(text.contains("passed=false"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn escape_in_filename_is_escaped_in_output() {
    let dir = fixture_dir("esc-name");
    write_fixture(&dir, "honest.rs", &honest_source());
    write_fixture(&dir, "evil\u{1b}[2K.rs", &silent_source());
    let output = run_cli(&["--root", dir.to_str().expect("utf8 temp path")]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(
        !text.contains('\u{1b}'),
        "raw ESC must not reach stdout: {text:?}"
    );
    assert!(
        text.contains("evil\\u{1b}[2K.rs"),
        "escaped filename expected: {text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn bad_arguments_exit_nonzero_with_usage_on_stderr() {
    let output = run_cli(&["--no-such-flag"]);
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(
        stderr.contains("usage: atlas_general_gate"),
        "stderr: {stderr}"
    );
}

#[test]
fn help_exits_zero() {
    let output = run_cli(&["--help"]);
    assert!(output.status.success());
    assert!(stdout(&output).contains("usage: atlas_general_gate"));
}

/// Macro identifier pin discipline plus trivial-constant
/// macro rollback (root 8 replacement for the superseded
/// pre-root7 test, lock sections 5.4 and 7): the pin is still
/// an exact multiset (missing/wrong/stale pin fails naming the
/// differing identifiers), but a macro-scanned trivial-constant
/// assert is DECLARED/LOUD named, macro credits stay zero
/// (credits_spent=0; scan print macro_generated_credits=0),
/// and even an exact pin never turns it into an honest pass.
/// Sources assembled from fragments so this file itself stays
/// clean when the gate scans the crate containing it.
#[test]
fn macro_pin_trivial_constant_declared_loud_credits_zero() {
    let macro_source = format!(
        "whatever! {{ #[{}] fn t() {{ assert_eq!(1, 1); }} }}\n",
        "test"
    );
    let dir = fixture_dir("macro-pin");
    write_fixture(
        &dir,
        "lib.rs",
        &format!("{}{macro_source}", honest_source()),
    );
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let base = dir
        .file_name()
        .expect("fixture dir name")
        .to_string_lossy()
        .into_owned();
    let identifier = format!("{base}/lib.rs::whatever![t]");

    // No pin: scanned invocation exists, scan does not pass;
    // the trivial-constant macro assert is already loud named
    // and spends no macro credit.
    let output = run_cli(&["--root", &root]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(
        text.contains("macro_scanned_invocations=1"),
        "stdout: {text}"
    );
    assert!(text.contains("macro_test_fns=1"), "stdout: {text}");
    assert!(text.contains("tests_seen=1"), "stdout: {text}");
    assert!(text.contains("macro_pin_required=true"), "stdout: {text}");
    assert!(
        text.contains(&format!("macro_pin_missing={identifier}")),
        "stdout: {text}"
    );
    assert!(text.contains("findings=1"), "stdout: {text}");
    assert!(
        text.contains("kind=empty-test") && text.contains("trivial-constant"),
        "stdout: {text}"
    );
    assert!(text.contains("macro_generated_credits=0"), "stdout: {text}");
    assert!(!text.contains("macro_generated_credit="), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");

    // Exact pin: the pin matches, but the trivial-constant
    // macro assert stays DECLARED/LOUD with credits zero, so
    // the tree still does not pass and the macro test is not
    // merged into tests_seen (only the honest test counts).
    let output = run_cli(&["--root", &root, "--macro-pin", &identifier]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("macro_pin_match=true"), "stdout: {text}");
    assert!(text.contains("tests_seen=1"), "stdout: {text}");
    assert!(text.contains("findings=1"), "stdout: {text}");
    assert!(
        text.contains("kind=empty-test") && text.contains("trivial-constant"),
        "stdout: {text}"
    );
    assert!(text.contains("macro_generated_credits=0"), "stdout: {text}");
    assert!(!text.contains("macro_generated_credit="), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");

    // Wrong pin (renamed fn): fails naming missing and extra.
    let wrong = format!("{base}/lib.rs::whatever![renamed]");
    let output = run_cli(&["--root", &root, "--macro-pin", &wrong]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(
        text.contains(&format!("macro_pin_missing={identifier}")),
        "stdout: {text}"
    );
    assert!(
        text.contains(&format!("macro_pin_extra={wrong}")),
        "stdout: {text}"
    );
    assert!(text.contains("macro_generated_credits=0"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);

    // Duplicates count: two identical invocations need a
    // two-entry pin; one entry fails the pin, and even the
    // exact two-entry pin does not pass, because both macro
    // asserts are trivial-constant loud with credits zero.
    let dir = fixture_dir("macro-pin-dup");
    write_fixture(
        &dir,
        "lib.rs",
        &format!("{}{macro_source}{macro_source}", honest_source()),
    );
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let base = dir
        .file_name()
        .expect("fixture dir name")
        .to_string_lossy()
        .into_owned();
    let identifier = format!("{base}/lib.rs::whatever![t]");
    let output = run_cli(&["--root", &root, "--macro-pin", &identifier]);
    assert!(!output.status.success(), "stdout: {}", stdout(&output));
    assert!(
        stdout(&output).contains(&format!("macro_pin_missing={identifier}")),
        "stdout: {}",
        stdout(&output)
    );
    let output = run_cli(&[
        "--root",
        &root,
        "--macro-pin",
        &identifier,
        "--macro-pin",
        &identifier,
    ]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("macro_pin_match=true"), "stdout: {text}");
    assert!(text.contains("macro_test_fns=2"), "stdout: {text}");
    assert!(text.contains("tests_seen=1"), "stdout: {text}");
    assert!(text.contains("trivial-constant"), "stdout: {text}");
    assert!(text.contains("macro_generated_credits=0"), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);

    // Stale pin with no scanned invocation fails; macro test
    // alone with exact pin fails the zero-test denominator and
    // stays trivial-constant loud with credits zero.
    let dir = fixture_dir("macro-pin-stale");
    write_fixture(&dir, "lib.rs", &honest_source());
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let output = run_cli(&["--root", &root, "--macro-pin", "x/lib.rs::whatever![t]"]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("macro_pin_extra="), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);

    let dir = fixture_dir("macro-pin-alone");
    write_fixture(&dir, "lib.rs", &macro_source);
    let root = dir.to_str().expect("utf8 temp path").to_string();
    let base = dir
        .file_name()
        .expect("fixture dir name")
        .to_string_lossy()
        .into_owned();
    let identifier = format!("{base}/lib.rs::whatever![t]");
    let output = run_cli(&["--root", &root, "--macro-pin", &identifier]);
    let text = stdout(&output);
    assert!(!output.status.success(), "stdout: {text}");
    assert!(text.contains("tests_seen=0"), "stdout: {text}");
    assert!(text.contains("macro_pin_match=true"), "stdout: {text}");
    assert!(text.contains("trivial-constant"), "stdout: {text}");
    assert!(text.contains("macro_generated_credits=0"), "stdout: {text}");
    assert!(text.contains("passed=false"), "stdout: {text}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn exec_mutant_cap_below_locked_floor_rejected() {
    // Root10 attempt2 completion: mutant cap frozen at
    // exactly 64 and timeout at exactly 300 for counting;
    // CLI rejects lower and higher values alike.
    let dir = fixture_dir("cap-floor");
    write_fixture(&dir, "lib.rs", &honest_source());
    let output = run_cli(&[
        "--root",
        dir.to_str().expect("utf8 temp path"),
        "--exec-credit",
        "--exec-mutant-cap",
        "63",
    ]);
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let text = stdout(&output);
    assert!(
        stderr.contains("exactly 64") || text.contains("exactly 64"),
        "stdout: {text} stderr: {stderr}"
    );
    for (flag, value, needle) in [
        ("--exec-mutant-cap", "65", "exactly 64"),
        ("--exec-timeout-secs", "299", "exactly 300"),
        ("--exec-timeout-secs", "301", "exactly 300"),
    ] {
        let output = run_cli(&[
            "--root",
            dir.to_str().expect("utf8 temp path"),
            "--exec-credit",
            flag,
            value,
        ]);
        assert!(!output.status.success(), "{flag} {value} must reject");
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let text = stdout(&output);
        assert!(
            stderr.contains(needle) || text.contains(needle),
            "{flag} {value}: stdout: {text} stderr: {stderr}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}
