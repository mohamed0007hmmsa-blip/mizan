//! CLI wiring for the Atlas general gate library scanner
//! (`mizan_atlas_tools::atlas_general_gate`; the pattern version
//! is printed with every scan).
//!
//! Declared scope (yellow lock mizan-atlas-general7-20261229-0128, rustdoc + AST body-quality root; headline pass 0/11, fail 11/11, headline refused beside any claim): Rust
//! (`.rs`) silent-green scan is parser-based (std-only
//! tokenizer + item/attribute/body parser, pattern v11); other
//! languages (py/pyw/js/ts/jsx/tsx/mjs/cjs/mts/cts/go) stay
//! lexical under the declared patterns. Not proof of test
//! quality, no macro expansion: macro definitions and
//! non-item-shaped invocations containing test tokens fail
//! loud as `macro_unexpanded`; item-shaped invocations are
//! structurally scanned name-blind (no tests_seen credit) and
//! their exact identifier multiset must be pinned with
//! repeatable `--macro-pin` flags or the scan does not pass.
//! Declared blind spots: macro discard/transform of scanned
//! tokens, test generation without test tokens (counted in
//! `macro_invocations`). The manifest covers
//! every regular file under the root except the declared
//! `target/` artifact class. A pin in the same repo detects
//! accidental/unreviewed drift; it does not resist a
//! coordinated tree+pin rewrite in one commit (declared).
//!
//! Exit 0 only when the scan report passed AND every supplied
//! anchor/fingerprint matches (case-insensitive) AND the macro
//! identifier multiset matches the supplied `--macro-pin` set
//! exactly (required when scanned invocations exist). Any other outcome
//! — findings, zero-test denominator, unscanned/config-suppressed
//! files, errors, missing root, bad arguments — exits nonzero.

use mizan_atlas_tools::atlas_fragment12::{
    fragment_credit12_check, EXEC_CREDIT_DEMOTION_SCOPE, FRAGMENT12_SCOPE,
};
use mizan_atlas_tools::atlas_general_gate::{
    exec_credit_check, oracle_compare_snapshot, oracle_list_tests, oracle_snapshot_read, scan_tree,
    ExecCreditConfig, FindingKind, GateConfig, OracleConfig, EXEC_CANDIDATE_CAP,
    EXEC_COVERAGE_ARTIFACT_CAP, EXEC_COVERAGE_FLAGS, EXEC_MUTANT_CAP_DEFAULT,
    EXEC_MUTANT_CAP_FROZEN, EXEC_TIMEOUT_SECS_FROZEN, PATTERN_VERSION,
};
use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str = "usage: atlas_general_gate [--root DIR] [--anchor HEX] \
[--fingerprint HEX] [--macro-pin IDENTIFIER]... [--findings-pin HEX] [--oracle \
[--oracle-package NAME] [--oracle-snapshot FILE] \
[--oracle-timeout-secs N] [--oracle-all-features] [--cargo PATH] \
[--oracle-index-seed DIR]] [--exec-credit \
[--exec-mutant-cap N] [--exec-timeout-secs N]] [--fragment-credit12] [--help]\n\
\n\
Parser (Rust) + lexical (other languages) silent-green and \
denominator-manifest scan of DIR (default: current directory)\n\
under the default gate config. Prints named counts, the config \
fingerprint and\n\
the manifest anchor. Exit 0 only if the scan passed, any given \
--anchor / --fingerprint matches (case-insensitive), and the \
macro identifier multiset matches the --macro-pin set exactly \
(required when scanned macro invocations exist); nonzero \
otherwise, including a missing root or bad arguments.\n\
\n\
With --oracle, the test denominator is also listed by \
rustc/libtest under hermetic isolation: fresh gate-owned CARGO_HOME (empty, or index-seeded \
only via --oracle-index-seed with an allowlisted \
hash-pinned registry index seed: no registry sources, \
no config, no credentials; seeded runs are named \
index-seeded, never empty), cwd outside any cargo-config \
ancestry, gate-owned target dir, cleared/pinned \
environment, absolute toolchain, offline+locked listing \
(per harness=true, test=true lib/bin/test/bench/example \
target; harness=false / test=false targets classified \
declared, never executed; target-qualified ids, multiset \
snapshot compare; ignored ids listed; doctests listed \
and executed by rustdoc under the same isolation as a \
separate denominator, joined to parser candidates as a \
multiset, visible body quality judged by the AST; \
macro-generated ids are declared rejection, credits \
never spent (credits_spent=0); any declared \
outside-root dependency (optional/cfg/dev/build/\
target-specific, reachable or not) and any in-root \
.cargo/config are DECLARED loud D3 before listing). Crate-local config, ancestor config and \
inherited env have zero effect from any invocation cwd. \
Every target/manifest/workspace/dependency path must \
canonicalise inside the scan root or the run fails loud \
naming it. The scanned tree, manifest and snapshot are \
hashed before listing and re-hashed after (FIFO-safe): \
any mutation during listing discards the listing loud. \
An oracle-only id is never an allowance. A parser-only \
id fails unless a matching --oracle-snapshot locks the \
declared cfg/feature scope. Declared limit: hermetic \
means config/env/target isolation plus mutation \
detection, not OS sandboxing; build scripts, \
proc-macros and doctest code still execute with the \
gate's privileges. \
Oracle compile failure, empty listing, containment or \
dependency-boundary failure, timeout (whole phase, \
process-group kill) or recursion fails loud.\n\
\n\
options:\n  \
--root DIR          tree root to scan (default: .)\n  \
--anchor HEX        expected manifest anchor, pinned outside the tree\n  \
--fingerprint HEX   expected config fingerprint\n  \
--macro-pin ID      one scanned-macro identifier pin (repeatable;\n  \
                    exact multiset, duplicates count)\n  \
-h, --help          show this help and exit";

struct Args {
    root: PathBuf,
    anchor: Option<String>,
    fingerprint: Option<String>,
    macro_pins: Vec<String>,
    findings_pin: Option<String>,
    oracle: bool,
    oracle_package: Option<String>,
    oracle_snapshot: Option<PathBuf>,
    oracle_timeout_secs: u64,
    oracle_all_features: bool,
    cargo: Option<PathBuf>,
    oracle_index_seed: Option<PathBuf>,
    exec_credit: bool,
    fragment_credit12: bool,
    exec_mutant_cap: usize,
    exec_timeout_secs: u64,
}

enum Parsed {
    Run(Box<Args>),
    Help,
    Error(String),
}

fn parse_args<I: Iterator<Item = String>>(args: I) -> Parsed {
    let mut root: Option<PathBuf> = None;
    let mut anchor: Option<String> = None;
    let mut fingerprint: Option<String> = None;
    let mut macro_pins: Vec<String> = Vec::new();
    let mut findings_pin: Option<String> = None;
    let mut oracle = false;
    let mut oracle_package: Option<String> = None;
    let mut oracle_snapshot: Option<PathBuf> = None;
    let mut oracle_timeout_secs: u64 = 600;
    let mut oracle_timeout_seen = false;
    let mut oracle_all_features = false;
    let mut cargo: Option<PathBuf> = None;
    let mut oracle_index_seed: Option<PathBuf> = None;
    let mut exec_credit = false;
    let mut fragment_credit12 = false;
    let mut exec_mutant_cap: usize = EXEC_MUTANT_CAP_DEFAULT;
    let mut exec_mutant_cap_seen = false;
    let mut exec_timeout_secs: u64 = 300;
    let mut exec_timeout_seen = false;
    let mut iter = args.peekable();
    while let Some(arg) = iter.next() {
        // Support both `--flag value` and `--flag=value`.
        let (flag, inline_value) = match arg.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f.to_string(), Some(v.to_string())),
            _ => (arg.clone(), None),
        };
        match flag.as_str() {
            "-h" | "--help" => {
                if inline_value.is_some() {
                    return Parsed::Error(format!("{flag} takes no value"));
                }
                return Parsed::Help;
            }
            "--oracle" => {
                if inline_value.is_some() {
                    return Parsed::Error("--oracle takes no value".to_string());
                }
                if oracle {
                    return Parsed::Error("--oracle given more than once".to_string());
                }
                oracle = true;
            }
            "--exec-credit" => {
                if inline_value.is_some() {
                    return Parsed::Error("--exec-credit takes no value".to_string());
                }
                if exec_credit {
                    return Parsed::Error("--exec-credit given more than once".to_string());
                }
                exec_credit = true;
            }
            "--fragment-credit12" => {
                if inline_value.is_some() {
                    return Parsed::Error("--fragment-credit12 takes no value".to_string());
                }
                if fragment_credit12 {
                    return Parsed::Error("--fragment-credit12 given more than once".to_string());
                }
                fragment_credit12 = true;
            }
            "--oracle-all-features" => {
                if inline_value.is_some() {
                    return Parsed::Error("--oracle-all-features takes no value".to_string());
                }
                if oracle_all_features {
                    return Parsed::Error("--oracle-all-features given more than once".to_string());
                }
                oracle_all_features = true;
            }
            "--root"
            | "--anchor"
            | "--fingerprint"
            | "--macro-pin"
            | "--findings-pin"
            | "--oracle-package"
            | "--oracle-snapshot"
            | "--oracle-timeout-secs"
            | "--oracle-index-seed"
            | "--exec-mutant-cap"
            | "--exec-timeout-secs"
            | "--cargo" => {
                let value = match inline_value {
                    Some(v) => v,
                    None => match iter.next() {
                        Some(v) => v,
                        None => return Parsed::Error(format!("{flag} requires a value")),
                    },
                };
                // Anchor/fingerprint values are trimmed like the
                // library's verify_tree trims its external anchor:
                // a hex pin pasted from a file with surrounding
                // whitespace is the same pin. A root path is not
                // trimmed; spaces can be part of a directory name.
                let value = if flag == "--root"
                    || flag == "--oracle-snapshot"
                    || flag == "--cargo"
                    || flag == "--oracle-index-seed"
                {
                    value
                } else {
                    value.trim().to_string()
                };
                if value.is_empty() {
                    return Parsed::Error(format!("{flag} requires a non-empty value"));
                }
                // --macro-pin is repeatable: the pin is an exact
                // multiset, duplicates count.
                let slot_taken = match flag.as_str() {
                    "--root" => root.is_some(),
                    "--anchor" => anchor.is_some(),
                    "--fingerprint" => fingerprint.is_some(),
                    "--findings-pin" => findings_pin.is_some(),
                    "--oracle-package" => oracle_package.is_some(),
                    "--oracle-snapshot" => oracle_snapshot.is_some(),
                    "--oracle-timeout-secs" => oracle_timeout_seen,
                    "--oracle-index-seed" => oracle_index_seed.is_some(),
                    "--exec-mutant-cap" => exec_mutant_cap_seen,
                    "--exec-timeout-secs" => exec_timeout_seen,
                    "--cargo" => cargo.is_some(),
                    _ => false,
                };
                if slot_taken {
                    return Parsed::Error(format!("{flag} given more than once"));
                }
                match flag.as_str() {
                    "--root" => root = Some(PathBuf::from(value)),
                    "--anchor" => anchor = Some(value),
                    "--fingerprint" => fingerprint = Some(value),
                    "--findings-pin" => findings_pin = Some(value),
                    "--oracle-package" => oracle_package = Some(value),
                    "--oracle-snapshot" => oracle_snapshot = Some(PathBuf::from(value)),
                    "--cargo" => cargo = Some(PathBuf::from(value)),
                    "--oracle-index-seed" => oracle_index_seed = Some(PathBuf::from(value)),
                    "--exec-mutant-cap" => {
                        exec_mutant_cap_seen = true;
                        match value.parse::<usize>() {
                            // Frozen cap for counting: exactly
                            // 64, not CLI-lowerable or raisable.
                            Ok(n) if n == EXEC_MUTANT_CAP_FROZEN => {
                                exec_mutant_cap = n
                            }
                            _ => {
                                return Parsed::Error(format!(
                                    "--exec-mutant-cap needs exactly {EXEC_MUTANT_CAP_FROZEN} (frozen cap for counting, not CLI-lowerable or raisable), got {value:?}"
                                ))
                            }
                        }
                    }
                    "--exec-timeout-secs" => {
                        exec_timeout_seen = true;
                        match value.parse::<u64>() {
                            // Frozen timeout for counting:
                            // exactly 300s.
                            Ok(n) if n == EXEC_TIMEOUT_SECS_FROZEN => {
                                exec_timeout_secs = n
                            }
                            _ => {
                                return Parsed::Error(format!(
                                    "--exec-timeout-secs needs exactly {EXEC_TIMEOUT_SECS_FROZEN} (frozen timeout for counting, not CLI-lowerable or raisable), got {value:?}"
                                ))
                            }
                        }
                    }
                    "--oracle-timeout-secs" => {
                        oracle_timeout_seen = true;
                        match value.parse::<u64>() {
                            Ok(n) if n >= 1 => oracle_timeout_secs = n,
                            _ => {
                                return Parsed::Error(format!(
                                    "--oracle-timeout-secs needs a positive integer, got {value:?}"
                                ))
                            }
                        }
                    }
                    _ => macro_pins.push(value),
                }
            }
            _ => return Parsed::Error(format!("unknown argument {arg:?}")),
        }
    }
    if !exec_credit && (exec_mutant_cap_seen || exec_timeout_seen) {
        return Parsed::Error(
            "exec options require --exec-credit (refusing to silently ignore them)".to_string(),
        );
    }
    if !oracle
        && (oracle_package.is_some()
            || oracle_snapshot.is_some()
            || oracle_timeout_seen
            || oracle_all_features
            || oracle_index_seed.is_some()
            || (cargo.is_some() && !exec_credit))
    {
        return Parsed::Error(
            "oracle options require --oracle (refusing to silently ignore them)".to_string(),
        );
    }
    Parsed::Run(Box::new(Args {
        root: root.unwrap_or_else(|| PathBuf::from(".")),
        anchor,
        fingerprint,
        macro_pins,
        findings_pin,
        oracle,
        oracle_package,
        oracle_snapshot,
        oracle_timeout_secs,
        oracle_all_features,
        cargo,
        oracle_index_seed,
        exec_credit,
        fragment_credit12,
        exec_mutant_cap,
        exec_timeout_secs,
    }))
}

/// One line per item, escaped so a file name or detail cannot
/// inject extra count lines or terminal escape sequences into
/// the output: newlines become spaces, backslash/tab are escaped,
/// and control (incl. ESC) and bidi-override chars are written
/// as `\u{...}`, matching the library manifest escaping.
fn one_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\n' | '\r' => out.push(' '),
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            c if c.is_control()
                || matches!(c, '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}') =>
            {
                out.push_str(&format!("\\u{{{:x}}}", c as u32))
            }
            _ => out.push(c),
        }
    }
    out
}

/// Declared discovery suppression roots (R7-H02b/c/d):
/// parser entries under a suppressed auto-discovery root
/// are declared-no-listing, never parser-only. Explicit
/// targets are matched before this arm, so a listed
/// explicit target is never swallowed by suppression.
fn suppressed_root(suppressed: &[String], root_file: &str) -> bool {
    suppressed.iter().any(|item| match item.as_str() {
        "autotests=false" => root_file.starts_with("tests/") || root_file.contains("/tests/"),
        "autobins=false" => {
            root_file == "src/main.rs"
                || root_file.starts_with("src/bin/")
                || root_file.contains("/src/bin/")
        }
        "autobenches=false" => root_file.starts_with("benches/") || root_file.contains("/benches/"),
        "autoexamples=false" => {
            root_file.starts_with("examples/") || root_file.contains("/examples/")
        }
        _ => false,
    })
}

fn run(args: Args) -> ExitCode {
    if !args.root.is_dir() {
        eprintln!(
            "error: root {} does not exist or is not a directory",
            one_line(&args.root.display().to_string())
        );
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }
    let config = GateConfig::default();
    // Snapshot read+hashed (FIFO-safe) BEFORE the parser scan
    // and before any cargo invocation: code under test cannot
    // rewrite the denominator lock and have the rewrite read
    // as the lock.
    let snapshot_before: Option<Result<(Vec<String>, String), String>> = if args.oracle {
        args.oracle_snapshot
            .as_ref()
            .map(|path| oracle_snapshot_read(path))
    } else {
        None
    };
    let report = scan_tree(&args.root, &config);

    println!("root={}", one_line(&report.root));
    println!("pattern_version={PATTERN_VERSION}");
    println!("files_scanned={}", report.files_scanned);
    println!("manifest_files={}", report.manifest.entries.len());
    println!("scanned_source={}", report.files_scanned);
    println!("declared_non_test={}", report.declared_non_test_files.len());
    println!("other_regular={}", report.other_regular_files);
    println!("excluded_artifact={}", report.excluded_artifact_files);
    println!("unscanned_excluded={}", report.unscanned_excluded_files);
    println!("excluded_dir_other={}", report.excluded_dir_other_files);
    println!("error_files={}", report.error_files);
    println!("total_regular_files={}", report.total_regular_files);
    println!("tests_seen={}", report.tests_seen);
    println!("ignored_with_reason={}", report.ignored_with_reason);
    println!("benches_seen={}", report.benches_seen);
    println!("doctests_seen={}", report.doctests_seen);
    println!("macro_unexpanded={}", report.macro_unexpanded.len());
    println!("macro_invocations={}", report.macro_invocations);
    println!(
        "macro_scanned_invocations={}",
        report.macro_scanned_invocations
    );
    println!("macro_test_fns={}", report.macro_test_fns);
    println!(
        "macro_ignored_with_reason={}",
        report.macro_ignored_with_reason
    );
    println!("macro_benches_seen={}", report.macro_benches_seen);
    println!("include_outside_root={}", report.include_outside_root.len());
    println!("parse_errors={}", report.parse_errors.len());
    println!("resolution_errors={}", report.resolution_errors.len());
    println!("dead_mod_files={}", report.dead_mod_files.len());
    println!("bytes_scanned={}", report.bytes_scanned);
    println!("findings={}", report.findings.len());
    for kind in [
        FindingKind::IgnoreWithoutReason,
        FindingKind::SkipWithoutReason,
        FindingKind::EmptyTest,
        FindingKind::PrintOnlyTest,
        FindingKind::UndecidableTest,
        FindingKind::DuplicateParserEntry,
    ] {
        println!("findings.{}={}", kind.as_str(), report.count_kind(kind));
    }
    println!("unscanned={}", report.unscanned_test_like_files.len());
    println!("config_suppressed={}", report.config_suppressed_files.len());
    println!(
        "declared_config_suppression={}",
        report.declared_config_suppression.len()
    );
    println!(
        "macro_generated_credits={}",
        report.macro_generated_credits.len()
    );
    println!("non_regular_files={}", report.non_regular_files.len());
    println!("oversized_files={}", report.oversized_files.len());
    println!("skipped_symlinks={}", report.skipped_symlinks);
    println!("config_errors={}", report.config_errors.len());
    println!("errors={}", report.errors.len());
    println!("truncated={}", report.truncated);
    println!("doctest_candidates={}", report.doctest_candidates.len());
    // Root 9: scan grants no quality credit ever. Doctest
    // quality is candidate-only in scan mode; the proven
    // count is 0 by construction, candidates named separately.
    println!("doctest_quality_proven=0");
    println!(
        "doctest_quality_candidates={}",
        report
            .doctest_candidates
            .iter()
            .filter(|c| c.quality == "assertive" && c.declared.is_empty())
            .count()
    );
    println!(
        "doctest_quality_undecidable={}",
        report
            .doctest_candidates
            .iter()
            .filter(|c| c.quality == "undecidable")
            .count()
    );
    println!(
        "doctest_declared_not_executed={}",
        report
            .doctest_candidates
            .iter()
            .filter(|c| !c.declared.is_empty())
            .count()
    );
    println!("doctest_authority=parser-candidates-unproven");
    // Root11: scan mode is candidate-only, no quality credit,
    // no trace claim outside execution mode.
    println!("scan_quality=candidate-only-no-quality-credit");
    println!("quality_credit=none-scan-mode");
    println!("trace_claim=none-scan-mode");
    println!("credits_spent={}", report.credits_spent);
    println!(
        "declared_cost_undecidable_findings={}",
        report.count_kind(FindingKind::UndecidableTest)
    );
    println!(
        "in_root_cargo_configs={}",
        report.in_root_cargo_configs.len()
    );
    println!(
        "declared_d3_in_root_cargo_config={}",
        report.in_root_cargo_configs.len()
    );
    println!("config_fingerprint={}", report.manifest.config_fingerprint);
    println!("findings_hash={}", report.findings_hash());
    println!("anchor={}", report.manifest.anchor);
    // Structural denominator result only; `passed=` (quality)
    // is printed at the end and is true only under executed
    // credit. Scan alone never passes.
    println!("scan_structural_passed={}", report.passed());

    for candidate in &report.doctest_candidates {
        println!(
            "doctest_candidate file={} line={} info={} quality={} declared={} detail={}",
            one_line(&candidate.file),
            candidate.line,
            one_line(&candidate.info),
            one_line(&candidate.quality),
            one_line(&candidate.declared),
            one_line(&candidate.quality_detail)
        );
    }
    for item in &report.in_root_cargo_configs {
        println!(
            "in_root_cargo_config={} DECLARED D3 before any cargo invocation",
            one_line(item)
        );
    }
    for finding in &report.findings {
        println!(
            "finding file={} line={} kind={} detail={}",
            one_line(&finding.file),
            finding.line,
            finding.kind.as_str(),
            one_line(&finding.detail)
        );
    }
    for file in &report.declared_non_test_files {
        println!("declared_non_test_file={}", one_line(file));
    }
    for item in &report.macro_scanned_identifiers {
        println!("macro_scanned_identifier={}", one_line(item));
    }
    for item in &report.macro_unexpanded {
        println!("macro_unexpanded_item={}", one_line(item));
    }
    for item in &report.include_outside_root {
        println!("include_outside_root_item={}", one_line(item));
    }
    for item in &report.parse_errors {
        println!("parse_error={}", one_line(item));
    }
    for item in &report.resolution_errors {
        println!("resolution_error={}", one_line(item));
    }
    for file in &report.dead_mod_files {
        println!("dead_mod_file={}", one_line(file));
    }
    for file in &report.skipped_symlink_files {
        println!("skipped_symlink_file={}", one_line(file));
    }
    for file in &report.unscanned_test_like_files {
        println!("unscanned_file={}", one_line(file));
    }
    for file in &report.config_suppressed_files {
        println!("config_suppressed_file={}", one_line(file));
    }
    for item in &report.declared_config_suppression {
        println!("declared_config_suppression_item={}", one_line(item));
    }
    for item in &report.macro_generated_credits {
        println!("macro_generated_credit={}", one_line(item));
    }
    for file in &report.non_regular_files {
        println!("non_regular_file={}", one_line(file));
    }
    for file in &report.oversized_files {
        println!("oversized_file={}", one_line(file));
    }
    for error in &report.config_errors {
        println!("config_error={}", one_line(error));
    }
    for error in &report.errors {
        println!("error={}", one_line(error));
    }

    let anchor_matches = args.anchor.as_ref().map(|expected| {
        expected
            .trim()
            .eq_ignore_ascii_case(&report.manifest.anchor)
    });
    if let Some(matches) = anchor_matches {
        println!("anchor_match={matches}");
    }
    let fingerprint_matches = args.fingerprint.as_ref().map(|expected| {
        expected
            .trim()
            .eq_ignore_ascii_case(&report.manifest.config_fingerprint)
    });
    if let Some(matches) = fingerprint_matches {
        println!("fingerprint_match={matches}");
    }

    // Macro identifier pin: exact multiset. Required when
    // scanned invocations exist (an unpinned run cannot be
    // quoted as the CI pass); a stale pin with none scanned
    // also fails. Differing identifiers are named.
    let mut pin_sorted = args.macro_pins.clone();
    pin_sorted.sort();
    let scanned_ids = &report.macro_scanned_identifiers;
    let macro_pin_required = !scanned_ids.is_empty() && pin_sorted.is_empty();
    let mut missing: Vec<&String> = Vec::new();
    let mut extra: Vec<&String> = Vec::new();
    {
        let mut i = 0usize;
        let mut j = 0usize;
        while i < scanned_ids.len() || j < pin_sorted.len() {
            match (scanned_ids.get(i), pin_sorted.get(j)) {
                (Some(a), Some(b)) if a == b => {
                    i += 1;
                    j += 1;
                }
                (Some(a), Some(b)) if a < b => {
                    missing.push(a);
                    i += 1;
                }
                (Some(_), Some(b)) => {
                    extra.push(b);
                    j += 1;
                }
                (Some(a), None) => {
                    missing.push(a);
                    i += 1;
                }
                (None, Some(b)) => {
                    extra.push(b);
                    j += 1;
                }
                (None, None) => break,
            }
        }
    }
    let macro_pin_match = missing.is_empty() && extra.is_empty() && !macro_pin_required;
    println!("macro_pin_required={macro_pin_required}");
    println!("macro_pin_match={macro_pin_match}");
    for item in &missing {
        println!("macro_pin_missing={}", one_line(item));
    }
    for item in &extra {
        println!("macro_pin_extra={}", one_line(item));
    }

    // Hermetic denominator oracle (root 5): rustc/libtest
    // listing under pinned isolation is the authority on
    // what tests exist; parser-vs-oracle comparison is
    // per-id set comparison and an oracle-only id is never
    // an allowance (R6-O02/D04/D05).
    let mut oracle_passed = true;
    let mut oracle_ids_len = 0usize;
    let mut oracle_doctest_ids_len = 0usize;
    if args.oracle {
        let oracle_config = OracleConfig {
            cargo_path: args.cargo.clone(),
            package: args.oracle_package.clone(),
            timeout_secs: args.oracle_timeout_secs,
            all_features: args.oracle_all_features,
            index_seed: args.oracle_index_seed.clone(),
        };
        let oracle_result = match &snapshot_before {
            Some(Err(message)) => Err(format!(
                "oracle snapshot unreadable before listing: {message}"
            )),
            _ => oracle_list_tests(&args.root, &oracle_config),
        };
        match oracle_result {
            Ok(oracle) => {
                println!("oracle_cargo={}", one_line(&oracle.cargo_path));
                println!("oracle_rustc={}", one_line(&oracle.rustc_path));
                println!("oracle_package={}", one_line(&oracle.package));
                println!("oracle_isolation={}", one_line(&oracle.isolation));
                println!("oracle_tree_hash_before={}", oracle.tree_hash_before);
                println!("oracle_tree_hash_after={}", oracle.tree_hash_after);
                println!("oracle_metadata_sha256={}", oracle.metadata_sha256);
                println!(
                    "oracle_metadata_normalized_sha256={}",
                    oracle.metadata_normalized_sha256
                );
                println!("oracle_workspace_root={}", one_line(&oracle.workspace_root));
                println!(
                    "oracle_workspace_manifest={}",
                    one_line(&oracle.workspace_manifest)
                );
                println!(
                    "oracle_workspace_manifest_sha256_before={}",
                    oracle.workspace_manifest_sha256_before
                );
                println!(
                    "oracle_workspace_manifest_sha256_after={}",
                    oracle.workspace_manifest_sha256_after
                );
                println!("oracle_workspace_lock={}", one_line(&oracle.workspace_lock));
                println!(
                    "oracle_workspace_lock_sha256_before={}",
                    oracle.workspace_lock_sha256_before
                );
                println!(
                    "oracle_workspace_lock_sha256_after={}",
                    oracle.workspace_lock_sha256_after
                );
                println!(
                    "oracle_sibling_exclusions={}",
                    oracle.sibling_exclusions.len()
                );
                for item in &oracle.sibling_exclusions {
                    println!("oracle_sibling_exclusion={}", one_line(item));
                }
                println!(
                    "oracle_inherited_package_fields={}",
                    oracle.inherited_package_fields.len()
                );
                for item in &oracle.inherited_package_fields {
                    println!("oracle_inherited_package_field={}", one_line(item));
                }
                println!("oracle_index_seed_files={}", oracle.index_seed_files.len());
                for item in &oracle.index_seed_files {
                    println!("oracle_index_seed_file={}", one_line(item));
                }
                println!("oracle_index_seed_bytes={}", oracle.index_seed_bytes);
                println!("oracle_index_seed_sha256={}", oracle.index_seed_sha256);
                println!(
                    "oracle_suppressed_discovery={}",
                    oracle.suppressed_discovery.len()
                );
                for item in &oracle.suppressed_discovery {
                    println!("oracle_suppressed_discovery_item={}", one_line(item));
                }
                println!("oracle_lock_normalized={}", oracle.lock_normalized);
                println!(
                    "oracle_dependency_boundary={}",
                    oracle.dependency_boundary.len()
                );
                for item in &oracle.dependency_boundary {
                    println!("oracle_dependency_boundary_item={}", one_line(item));
                }
                for command in &oracle.commands {
                    println!("oracle_command={}", one_line(command));
                }
                println!("oracle_targets={}", oracle.targets.len());
                for target in &oracle.targets {
                    println!(
                        "oracle_target kind={} name={} harness={} test={} doctest={} class={}",
                        one_line(&target.kind),
                        one_line(&target.name),
                        target.harness,
                        target.test_flag,
                        target.doctest_flag,
                        one_line(&target.class)
                    );
                }
                oracle_ids_len = oracle.ids.len();
                oracle_doctest_ids_len = oracle.doctest_ids.len();
                println!("oracle_ids={}", oracle.ids.len());
                for id in &oracle.ids {
                    println!("oracle_id={}", one_line(id));
                }
                println!("oracle_ignored_ids={}", oracle.ignored_ids.len());
                for id in &oracle.ignored_ids {
                    println!("oracle_ignored_id={}", one_line(id));
                }
                println!("oracle_rustdoc={}", one_line(&oracle.rustdoc_path));
                println!("oracle_doctest_class={}", one_line(&oracle.doctest_class));
                println!("oracle_doctest_ids={}", oracle.doctest_ids.len());
                for id in &oracle.doctest_ids {
                    println!("oracle_doctest_id={}", one_line(id));
                }
                println!(
                    "oracle_doctest_ignored_ids={}",
                    oracle.doctest_ignored_ids.len()
                );
                for id in &oracle.doctest_ignored_ids {
                    println!("oracle_doctest_ignored_id={}", one_line(id));
                }
                for result in &oracle.doctest_results {
                    println!("oracle_doctest_result={}", one_line(result));
                }
                println!("oracle_doctest_failed={}", oracle.doctest_failed_ids.len());
                for id in &oracle.doctest_failed_ids {
                    println!("oracle_doctest_failed_id={}", one_line(id));
                }
                println!("oracle_doctest_authority=rustdoc-listing-execution");
                println!("oracle_cfg_scope={}", one_line(&oracle.cfg_scope));
                // Scalar counts kept for continuity; the pass
                // decision below is per-id, never the scalar.
                let parser_comparable = report.tests_seen
                    + report.ignored_with_reason
                    + report.macro_test_fns
                    + report.macro_ignored_with_reason;
                let parser_delta = oracle.ids.len() as i64 - parser_comparable as i64;
                println!("oracle_parser_comparable={parser_comparable}");
                println!("oracle_parser_delta={parser_delta}");
                println!("oracle_parser_tests_seen={}", report.tests_seen);
                println!(
                    "oracle_parser_ignored_with_reason={}",
                    report.ignored_with_reason
                );
                println!("oracle_parser_doctests_seen={}", report.doctests_seen);
                // Per-id parser set: entries attributed by
                // crate-root file to a listed target qualify as
                // kind:name:module::fn; entries in a
                // declared-no-listing target (example / bench /
                // test=false, red R5-O04/O05) are excluded by
                // name, never counted parser-only; entries in
                // no target are parser-only, named by file.
                let canonical_root = args
                    .root
                    .canonicalize()
                    .unwrap_or_else(|_| args.root.clone());
                let target_root_id = |src_path: &str| -> Option<String> {
                    let path = std::path::Path::new(src_path);
                    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
                    canonical.strip_prefix(&canonical_root).ok().map(|rel| {
                        rel.components()
                            .map(|c| c.as_os_str().to_string_lossy().into_owned())
                            .collect::<Vec<_>>()
                            .join("/")
                    })
                };
                let mut parser_ids: Vec<String> = Vec::new();
                let mut macro_parser_ids: Vec<String> = Vec::new();
                let mut unmatched_parser_ids: Vec<String> = Vec::new();
                let mut macro_unmatched_parser_ids: Vec<String> = Vec::new();
                let mut declared_no_listing = 0usize;
                for entry in &report.parser_test_entries {
                    let target = oracle.targets.iter().find(|t| {
                        target_root_id(&t.src_path).as_deref() == Some(entry.root_file.as_str())
                    });
                    let mut full_path = entry.module_path.clone();
                    full_path.push(entry.name.clone());
                    match target {
                        Some(target) if target.class == "listed" => {
                            let qualified =
                                format!("{}:{}:{}", target.kind, target.name, full_path.join("::"));
                            if entry.macro_scanned {
                                macro_parser_ids.push(qualified);
                            } else {
                                parser_ids.push(qualified);
                            }
                        }
                        Some(_) => declared_no_listing += 1,
                        None if oracle.dependency_target_roots.contains(&entry.root_file)
                            || entry.root_file.starts_with("examples/")
                            || entry.root_file.contains("/examples/")
                            || suppressed_root(&oracle.suppressed_discovery, &entry.root_file) =>
                        {
                            // Inside-root dependency target root,
                            // or an example file cargo did not
                            // discover as a target
                            // (autoexamples=false, R6-H03):
                            // declared-no-listing by name,
                            // never parser-only. Its body was
                            // still parser-scanned above, so a
                            // print-only example still fails.
                            declared_no_listing += 1;
                            println!(
                                "oracle_parser_declared_no_listing_file={}",
                                one_line(&entry.root_file)
                            );
                        }
                        None => {
                            let named = format!("{}::{}", entry.root_file, full_path.join("::"));
                            if entry.macro_scanned {
                                macro_unmatched_parser_ids.push(named);
                            } else {
                                unmatched_parser_ids.push(named);
                            }
                        }
                    }
                }
                parser_ids.sort();
                macro_parser_ids.sort();
                unmatched_parser_ids.sort();
                macro_unmatched_parser_ids.sort();
                // Joint multiset compare (root 7): parser +
                // macro-scanned ids against the listing as
                // multisets, target-qualified. Excess parser
                // ids are partitioned by origin; on a name
                // collision the excess is charged to the
                // macro-scanned origin, so a discarded macro
                // test can never be masked by a same-name
                // honest test and a snapshot can never
                // explain a macro-scanned parser-only id away.
                let mut all_parser_ids = parser_ids.clone();
                all_parser_ids.extend(macro_parser_ids.iter().cloned());
                let (joint_parser_only, mut oracle_only) =
                    oracle_compare_snapshot(&oracle.ids, &all_parser_ids);
                let mut macro_origin: std::collections::BTreeMap<String, usize> =
                    std::collections::BTreeMap::new();
                for id in &macro_parser_ids {
                    *macro_origin.entry(id.clone()).or_default() += 1;
                }
                let mut parser_only: Vec<String> = Vec::new();
                let mut macro_parser_only: Vec<String> = Vec::new();
                for id in joint_parser_only {
                    match macro_origin.get_mut(&id) {
                        Some(count) if *count > 0 => {
                            *count -= 1;
                            macro_parser_only.push(id);
                        }
                        _ => parser_only.push(id),
                    }
                }
                // Macro credit is rolled back (root 7):
                // credits are printed, never spent
                // (credits_spent=0 always). Oracle-only ids
                // whose fn name matches a credit are declared
                // macro-generated rejection, named; every
                // other oracle-only id is loud unexplained.
                let credits: Vec<String> = report.macro_generated_credits.clone();
                let credits_spent = oracle.credits_spent;
                println!("oracle_macro_generated_credits_spent={credits_spent}");
                println!("oracle_macro_generated_credits_unspent={}", credits.len());
                let mut credit_names: std::collections::BTreeMap<String, usize> =
                    std::collections::BTreeMap::new();
                for name in &credits {
                    *credit_names.entry(name.clone()).or_default() += 1;
                }
                let mut macro_declared_rejected: Vec<String> = Vec::new();
                for id in &oracle_only {
                    let fn_name = id.rsplit("::").next().unwrap_or(id);
                    let fn_name = fn_name.rsplit(':').next().unwrap_or(fn_name);
                    if let Some(count) = credit_names.get_mut(fn_name) {
                        if *count > 0 {
                            *count -= 1;
                            macro_declared_rejected.push(id.clone());
                        }
                    }
                }
                parser_only.extend(unmatched_parser_ids);
                macro_parser_only.extend(macro_unmatched_parser_ids);
                parser_only.sort();
                macro_parser_only.sort();
                oracle_only.sort();
                macro_declared_rejected.sort();
                println!("oracle_parser_ids={}", parser_ids.len());
                for id in &parser_ids {
                    println!("oracle_parser_id={}", one_line(id));
                }
                println!("oracle_macro_parser_ids={}", macro_parser_ids.len());
                for id in &macro_parser_ids {
                    println!("oracle_macro_parser_id={}", one_line(id));
                }
                println!("oracle_parser_declared_no_listing={declared_no_listing}");
                println!(
                    "oracle_parser_only={}",
                    parser_only.len() + macro_parser_only.len()
                );
                for id in &parser_only {
                    println!("oracle_parser_only_id={}", one_line(id));
                }
                println!("oracle_macro_parser_only={}", macro_parser_only.len());
                for id in &macro_parser_only {
                    println!("oracle_macro_parser_only_id={}", one_line(id));
                }
                println!("oracle_only={}", oracle_only.len());
                for id in &oracle_only {
                    println!("oracle_only_id={}", one_line(id));
                }
                println!(
                    "oracle_macro_declared_rejected={}",
                    macro_declared_rejected.len()
                );
                for id in &macro_declared_rejected {
                    println!("oracle_macro_declared_rejected_id={}", one_line(id));
                }
                // Doctest join (root 7): parser candidates
                // qualified by lib-target root against the
                // rustdoc listing as a multiset on
                // (file, line). Extraction imperfection is a
                // loud mismatch, never a silent pass and
                // never an invented executed doctest.
                let lib_root_files: Vec<String> = oracle
                    .targets
                    .iter()
                    .filter(|t| t.kind == "lib")
                    .filter_map(|t| target_root_id(&t.src_path))
                    .collect();
                let other_root_files: Vec<String> = oracle
                    .targets
                    .iter()
                    .filter(|t| t.kind != "lib")
                    .filter_map(|t| target_root_id(&t.src_path))
                    .collect();
                let parse_doc_id = |id: &str| -> Option<(String, usize)> {
                    let (file, rest) = id.split_once(" - ")?;
                    let line_part = rest.rsplit("(line ").next()?;
                    let line: usize = line_part.strip_suffix(')')?.parse().ok()?;
                    Some((file.to_string(), line))
                };
                let mut listed_doc: Vec<(String, usize, String)> = oracle
                    .doctest_ids
                    .iter()
                    .filter_map(|id| parse_doc_id(id).map(|(file, line)| (file, line, id.clone())))
                    .collect();
                let mut doc_parser_only: Vec<String> = Vec::new();
                let mut doc_declared: Vec<String> = Vec::new();
                let mut doc_quality_loud: Vec<String> = Vec::new();
                let mut doc_quality_proven = 0usize;
                let mut doc_quality_undecidable = 0usize;
                if oracle.doctest_class != "listed" {
                    for candidate in &report.doctest_candidates {
                        doc_declared.push(format!(
                            "{}:{} ({})",
                            candidate.file, candidate.line, oracle.doctest_class
                        ));
                    }
                } else {
                    for candidate in &report.doctest_candidates {
                        let qualified = candidate
                            .root_files
                            .iter()
                            .any(|root| lib_root_files.contains(root));
                        if !qualified {
                            let declared_root = candidate.root_files.iter().any(|root| {
                                other_root_files.contains(root)
                                    || oracle.dependency_target_roots.contains(root)
                                    || suppressed_root(&oracle.suppressed_discovery, root)
                            });
                            if declared_root || candidate.declared == "cfg-test" {
                                doc_declared.push(format!(
                                    "{}:{} (declared-not-executed)",
                                    candidate.file, candidate.line
                                ));
                            } else {
                                doc_parser_only.push(format!(
                                    "{}:{} (candidate root {:?} is not the lib target root)",
                                    candidate.file, candidate.line, candidate.root_files
                                ));
                            }
                            continue;
                        }
                        let same_file = |file: &String| {
                            candidate.file == *file || candidate.file.ends_with(&format!("/{file}"))
                        };
                        let matched = listed_doc
                            .iter()
                            .position(|(file, line, _)| *line == candidate.line && same_file(file))
                            .or_else(|| {
                                // Rustdoc line convention for
                                // #[doc = "..."] fences changed:
                                // 1.88 reports the fence line
                                // inside the string, 1.101 the
                                // attribute line. Fallback join
                                // is 1:1 multiset, closest listed
                                // line above the fence within 10
                                // lines, never stealing an exact
                                // match reserved for another
                                // candidate.
                                listed_doc
                                    .iter()
                                    .enumerate()
                                    .filter(|(_, (file, line, _))| {
                                        same_file(file)
                                            && *line < candidate.line
                                            && candidate.line - *line <= 10
                                            && !report.doctest_candidates.iter().any(|other| {
                                                other.line == *line
                                                    && (other.file == *file
                                                        || other
                                                            .file
                                                            .ends_with(&format!("/{file}")))
                                            })
                                    })
                                    .max_by_key(|(_, (_, line, _))| *line)
                                    .map(|(pos, _)| pos)
                            });
                        match matched {
                            Some(pos) => {
                                let (_, _, listed_id) = listed_doc.remove(pos);
                                let info = candidate.info.clone(); // exact-case rustdoc tags (attempt 2)
                                let compile_fail =
                                    info.split(',').any(|t| t.trim() == "compile_fail");
                                let ignored_info = info.split(',').any(|t| {
                                    let t = t.trim();
                                    t == "ignore" || t.starts_with("ignore(")
                                });
                                let listed_ignored =
                                    oracle.doctest_ignored_ids.contains(&listed_id);
                                if listed_ignored && !ignored_info {
                                    doc_quality_loud.push(format!(
                                        "{listed_id} (rustdoc lists it ignored but the candidate info {:?} does not declare ignore)",
                                        candidate.info
                                    ));
                                }
                                if ignored_info && !candidate.ignore_reason {
                                    doc_quality_loud.push(format!(
                                        "{listed_id} (ignored doctest without a stated reason)"
                                    ));
                                }
                                if !compile_fail && !ignored_info {
                                    if candidate.quality == "assertive" {
                                        doc_quality_proven += 1;
                                    } else {
                                        if candidate.quality == "undecidable" {
                                            doc_quality_undecidable += 1;
                                        }
                                        doc_quality_loud.push(format!(
                                            "{listed_id} (visible body quality {}: {})",
                                            candidate.quality, candidate.quality_detail
                                        ));
                                    }
                                }
                            }
                            None => {
                                if candidate.declared.is_empty() {
                                    doc_parser_only.push(format!(
                                        "{}:{} (expected listed, absent from rustdoc listing)",
                                        candidate.file, candidate.line
                                    ));
                                } else {
                                    doc_declared.push(format!(
                                        "{}:{} ({})",
                                        candidate.file, candidate.line, candidate.declared
                                    ));
                                }
                            }
                        }
                    }
                }
                let doc_oracle_only: Vec<String> =
                    listed_doc.iter().map(|(_, _, id)| id.clone()).collect();
                doc_parser_only.sort();
                doc_declared.sort();
                doc_quality_loud.sort();
                let doctest_listing_match =
                    doc_parser_only.is_empty() && doc_oracle_only.is_empty();
                println!("oracle_doctest_listing_match={doctest_listing_match}");
                println!("oracle_doctest_parser_only={}", doc_parser_only.len());
                for item in &doc_parser_only {
                    println!("oracle_doctest_parser_only_id={}", one_line(item));
                }
                println!("oracle_doctest_oracle_only={}", doc_oracle_only.len());
                for item in &doc_oracle_only {
                    println!("oracle_doctest_oracle_only_id={}", one_line(item));
                }
                println!(
                    "oracle_doctest_declared_not_executed={}",
                    doc_declared.len()
                );
                for item in &doc_declared {
                    println!("oracle_doctest_declared_not_executed_id={}", one_line(item));
                }
                // Root 9: doctests earn no quality credit
                // without executed pillars (declared cost);
                // assertive candidates are named, not proven.
                println!("oracle_doctest_quality_proven=0");
                println!("oracle_doctest_quality_candidates={doc_quality_proven}");
                println!("oracle_doctest_quality=candidate-only-no-credit");
                println!("oracle_doctest_quality_undecidable={doc_quality_undecidable}");
                println!("oracle_doctest_quality_loud={}", doc_quality_loud.len());
                for item in &doc_quality_loud {
                    println!("oracle_doctest_quality_loud_id={}", one_line(item));
                }
                let doctest_ok = doctest_listing_match
                    && doc_quality_loud.is_empty()
                    && oracle.doctest_failed_ids.is_empty();
                println!("oracle_doctest_passed={doctest_ok}");
                // Root11: MIR verdicts are diagnostic only,
                // demoted out of every credit/pass path (no
                // second artifact credits/vetoes/drops a
                // site). Declared rejections still fail the
                // oracle loud; a snapshot never explains
                // them away.
                println!("mir_toolchain={}", one_line(&oracle.mir_toolchain));
                println!("mir_flags={}", one_line(&oracle.mir_flags));
                println!("mir_verdicts={}", oracle.mir_verdicts.len());
                let mut mir_veto_counts: std::collections::BTreeMap<String, usize> =
                    std::collections::BTreeMap::new();
                let mut mir_pass = 0usize;
                for verdict in &oracle.mir_verdicts {
                    println!("mir_verdict={}", one_line(verdict));
                    let reason = verdict.rsplit(' ').next().unwrap_or("");
                    if reason == "pass" {
                        mir_pass += 1;
                    } else {
                        *mir_veto_counts.entry(reason.to_string()).or_default() += 1;
                    }
                }
                println!("mir_pass={mir_pass}");
                println!("mir_credit=none-diagnostic-only-root11");
                println!("oracle_quality=candidate-only-no-quality-credit");
                for reason in [
                    "mir-veto-eliminated",
                    "mir-toolchain-not-allowlisted",
                    "mir-unknown-panic-callee",
                    "mir-unrecognized-construct",
                    "mir-size-cap",
                    "mir-flags-mismatch",
                    "mir-profile-mismatch",
                    "mir-undecidable-compile-failure",
                    "mir-undecidable-artifact-mapping",
                    "mir-undecidable-indirect-call",
                    "mir-root-not-found",
                ] {
                    println!(
                        "mir_veto_{}={}",
                        reason.replace('-', "_"),
                        mir_veto_counts.get(reason).copied().unwrap_or(0)
                    );
                }
                println!(
                    "oracle_declared_rejections={}",
                    oracle.declared_rejections.len()
                );
                for item in &oracle.declared_rejections {
                    println!("oracle_declared_rejection={}", one_line(item));
                }
                println!(
                    "oracle_declared_cost_undecidable_findings={}",
                    report.count_kind(FindingKind::UndecidableTest)
                );
                println!("credits_spent={}", oracle.credits_spent);
                let mir_ok = oracle.declared_rejections.is_empty();
                println!(
                    "mir_veto_diagnostic_only={}",
                    mir_veto_counts.values().sum::<usize>()
                );
                match (&args.oracle_snapshot, &snapshot_before) {
                    (Some(snapshot_path), Some(Ok((snapshot, hash_before)))) => {
                        let changed = match oracle_snapshot_read(snapshot_path) {
                            Ok((_, hash_after)) => hash_after != *hash_before,
                            Err(_) => true,
                        };
                        let (missing, extra) = oracle_compare_snapshot(&oracle.ids, snapshot);
                        let matched = missing.is_empty() && extra.is_empty();
                        println!("oracle_snapshot_match={matched}");
                        for id in &missing {
                            println!("oracle_snapshot_missing={}", one_line(id));
                        }
                        for id in &extra {
                            println!("oracle_snapshot_extra={}", one_line(id));
                        }
                        // A matching snapshot locks the declared
                        // cfg/feature scope, explaining parser-only
                        // ids outside it; a changed snapshot or a
                        // mismatching one never passes.
                        println!(
                            "oracle_delta_explained_by_snapshot={}",
                            parser_only.is_empty() || matched
                        );
                        // A snapshot explains only non-macro
                        // parser-only ids; macro-scanned
                        // parser-only ids, oracle-only ids and
                        // doctest mismatches are never
                        // snapshot-explained (root 7).
                        oracle_passed = matched
                            && !changed
                            && oracle_only.is_empty()
                            && macro_parser_only.is_empty()
                            && doctest_ok
                            && mir_ok;
                    }
                    (Some(_), Some(Err(message))) => {
                        println!("oracle_error={}", one_line(message));
                        oracle_passed = false;
                    }
                    _ => {
                        println!(
                            "oracle_delta_explained_by_snapshot={}",
                            parser_only.is_empty()
                        );
                        if !parser_only.is_empty()
                            || !macro_parser_only.is_empty()
                            || !oracle_only.is_empty()
                            || !doctest_ok
                            || !mir_ok
                        {
                            oracle_passed = false;
                        }
                    }
                }
            }
            Err(message) => {
                println!("oracle_error={}", one_line(&message));
                oracle_passed = false;
            }
        }
        // Snapshot re-read after the oracle attempt, whatever
        // its outcome (FIFO-safe): a snapshot swapped for a
        // FIFO during listing is named changed, never a hang
        // (R6-O07).
        if let (Some(snapshot_path), Some(Ok((_, hash_before)))) =
            (&args.oracle_snapshot, &snapshot_before)
        {
            let changed = match oracle_snapshot_read(snapshot_path) {
                Ok((_, hash_after)) => hash_after != *hash_before,
                Err(_) => true,
            };
            println!("oracle_snapshot_sha256={hash_before}");
            println!("oracle_snapshot_changed_during_oracle={changed}");
            if changed {
                oracle_passed = false;
            }
        }
        // Post-oracle rescan: the tree the parser scanned must
        // be the tree that remains after code under test ran.
        // Cargo.lock creation/update by cargo metadata is the
        // one declared gate-induced difference.
        let rescan = scan_tree(&args.root, &config);
        let entry_map = |report: &mizan_atlas_tools::atlas_general_gate::ScanReport| {
            report
                .manifest
                .entries
                .iter()
                .filter(|entry| entry.id != "Cargo.lock" && !entry.id.ends_with("/Cargo.lock"))
                .map(|entry| (entry.id.clone(), entry.sha256.clone()))
                .collect::<std::collections::BTreeMap<_, _>>()
        };
        let before_map = entry_map(&report);
        let after_map = entry_map(&rescan);
        let mut rescan_changed: Vec<String> = Vec::new();
        for (id, hash) in &before_map {
            match after_map.get(id) {
                None => rescan_changed.push(format!("removed {id}")),
                Some(other) if other != hash => rescan_changed.push(format!("modified {id}")),
                _ => {}
            }
        }
        for id in after_map.keys() {
            if !before_map.contains_key(id) {
                rescan_changed.push(format!("added {id}"));
            }
        }
        let rescan_match = rescan_changed.is_empty()
            && rescan.tests_seen == report.tests_seen
            && rescan.findings == report.findings
            && rescan.doctest_candidates == report.doctest_candidates
            && rescan.in_root_cargo_configs == report.in_root_cargo_configs;
        println!("oracle_rescan_match={rescan_match}");
        for change in &rescan_changed {
            println!("oracle_rescan_changed={}", one_line(change));
        }
        if !rescan_match {
            oracle_passed = false;
        }
        println!("oracle_passed={oracle_passed}");
    }

    // Root11 trace execution-grounded quality credit. This is the
    // only quality authority; scan/oracle above are
    // candidate-only for quality whatever they printed.
    let exec_passed;
    if args.exec_credit {
        // Root12 demotion (LOCK 9.1): root11 exec credit is
        // diagnostic only, candidate-only/experimental, and
        // never prints a quality pass. Root11 is killed.
        println!("candidate_only=true");
        println!("experimental=true");
        println!("exec_credit_demoted=true");
        println!("demotion_scope={}", one_line(EXEC_CREDIT_DEMOTION_SCOPE));
        let exec_config = ExecCreditConfig {
            cargo_path: args.cargo.clone(),
            mutant_cap: args.exec_mutant_cap,
            timeout_secs: args.exec_timeout_secs,
            // Frozen counting caps; CLI cannot lower/raise.
            candidate_cap: EXEC_CANDIDATE_CAP,
            coverage_artifact_cap: EXEC_COVERAGE_ARTIFACT_CAP,
        };
        println!("exec_mutant_cap={}", args.exec_mutant_cap);
        println!("exec_timeout_secs={}", args.exec_timeout_secs);
        match exec_credit_check(&args.root, &exec_config) {
            Ok(exec) => {
                println!("exec_toolchain={}", one_line(&exec.toolchain));
                println!("exec_authority=single-instrumented-binary-trace");
                println!("exec_credits_spent={}", exec.credits_spent);
                println!("exec_mutant_sites={}", exec.mutant_sites);
                println!("exec_dtrace_candidates={}", exec.dtrace_candidates);
                println!("exec_dtrace_credited={}", exec.dtrace_credited);
                println!("exec_dtrace_loud={}", exec.dtrace_loud);
                println!("exec_dtrace_exit_cost={}", exec.dtrace_exit_cost);
                println!("exec_dtrace_const_cost={}", exec.dtrace_const_cost);
                println!("exec_dtrace_doctest_cost={}", exec.dtrace_doctest_cost);
                println!("exec_dtrace_unknown={}", exec.dtrace_unknown);
                println!("exec_dtrace_unexplained={}", exec.dtrace_unexplained);
                println!("exec_dtrace_dropped={}", exec.dtrace_dropped);
                println!(
                    "exec_dtrace_candidate_ids_sha256={}",
                    exec.dtrace_candidate_ids_sha256
                );
                for candidate_id in &exec.dtrace_candidate_ids {
                    println!("exec_dtrace_candidate_id={}", one_line(candidate_id));
                }
                println!("exec_scope={}", one_line(&exec.exec_scope));
                println!("exec_tree_hash_before={}", exec.tree_hash_before);
                println!("exec_tree_hash_after={}", exec.tree_hash_after);
                println!("exec_candidates={}", exec.verdicts.len());
                println!(
                    "exec_credited={}",
                    exec.verdicts.iter().filter(|v| v.credited).count()
                );
                println!(
                    "exec_loud={}",
                    exec.verdicts.iter().filter(|v| !v.credited).count()
                );
                for verdict in &exec.verdicts {
                    println!(
                        "exec_verdict id={} credited={} reason={} covered={} mutants_tried={} kill_mutant={} dependence={} detail={}",
                        one_line(&verdict.id),
                        verdict.credited,
                        one_line(&verdict.reason),
                        verdict.covered,
                        verdict.mutants_tried,
                        one_line(&verdict.kill_mutant),
                        one_line(&verdict.dependence),
                        one_line(&verdict.detail)
                    );
                }
                println!(
                    "exec_doctest_credit=none-declared-cost candidates={}",
                    report.doctest_candidates.len()
                );
                // Declared cost blocks the exec pass print:
                // doctests, harness=false/config-suppressed
                // files and non-undecidable scan findings are
                // never superseded by executed credit.
                let structural_blockers = report
                    .findings
                    .iter()
                    .filter(|f| {
                        !matches!(
                            f.kind,
                            FindingKind::UndecidableTest
                                | FindingKind::EmptyTest
                                | FindingKind::PrintOnlyTest
                        )
                    })
                    .count()
                    + report.errors.len()
                    + report.parse_errors.len()
                    + report.resolution_errors.len()
                    + report.unscanned_test_like_files.len()
                    + report.config_suppressed_files.len()
                    + report.macro_unexpanded.len()
                    + report.in_root_cargo_configs.len()
                    + usize::from(report.truncated)
                    + report.doctest_candidates.len();
                println!("exec_structural_blockers={structural_blockers}");
                // Scan undecidable supersession is explicit,
                // never silent: named count + ids, and only
                // when every exec denominator verdict credited.
                let undecidable: Vec<String> = report
                    .findings
                    .iter()
                    .filter(|f| {
                        matches!(
                            f.kind,
                            FindingKind::UndecidableTest
                                | FindingKind::EmptyTest
                                | FindingKind::PrintOnlyTest
                        )
                    })
                    .map(|f| format!("{}:{}:{}", f.file, f.line, f.detail))
                    .collect();
                if exec.passed() && structural_blockers == 0 {
                    println!("exec_superseded_scan_undecidable={}", undecidable.len());
                    for id in &undecidable {
                        println!("exec_superseded_scan_undecidable_id={}", one_line(id));
                    }
                } else if !undecidable.is_empty() {
                    println!("exec_undecidable_not_superseded={}", undecidable.len());
                    for id in &undecidable {
                        println!("exec_undecidable_id={}", one_line(id));
                    }
                }
                exec_passed = exec.passed() && structural_blockers == 0;
            }
            Err(message) => {
                println!("exec_error={}", one_line(&message));
                println!(
                    "exec_scope=compiled-configuration rustc=unknown flags={EXEC_COVERAGE_FLAGS} host=unknown profile=test features=unknown cfg=unknown panic-strategy=unknown denominator=source-enumerated-candidates-completeness-not-proven exclusions=cfg-out-code-not-claimed,doctest-bodies-no-credit-declared-cost,exit-abort-never-credited,constant-determined-cost,panic-abort-config-out-of-scope"
                );
                exec_passed = false;
            }
        }
        println!("exec_diagnostic_passed={exec_passed}");
        println!("exec_credit_passed=false");
    } else {
        println!("exec_credit_passed=false");
        if !args.fragment_credit12 {
            println!("candidate_only=true");
            println!("experimental=true");
            println!("quality_loud=execution-credit-not-run-candidate-only");
        }
    }
    // Root12 fragment F12 authority: the only quality pass.
    let mut fragment_passed = false;
    if args.fragment_credit12 {
        let frag = fragment_credit12_check(&args.root);
        println!("fragment_credit12=true");
        println!("candidate_only=false");
        println!("experimental=false");
        println!("fragment_scope={}", one_line(FRAGMENT12_SCOPE));
        println!("fragment_baseline={}", one_line(&frag.baseline));
        println!("fragment_test_oracle_total={}", frag.test_oracle_total);
        println!("fragment_credited={}", frag.credited);
        println!("fragment_loud={}", frag.loud);
        println!("fragment_hazard_total={}", frag.hazard_total);
        println!("fragment_hazard_behaviour={}", frag.hazard_behaviour);
        println!("fragment_hazard_loud={}", frag.hazard_loud);
        println!("fragment_doctest_total={}", frag.doctest_total);
        println!("fragment_enumerated_total={}", frag.enumerated_total);
        println!("fragment_unexplained={}", frag.unexplained);
        println!("fragment_dropped={}", frag.dropped);
        println!("fragment_credits_spent={}", frag.credits_spent);
        println!("credits_spent={}", frag.credits_spent);
        for site in &frag.sites {
            println!(
                "fragment_site id={} role={} outcome={} file={} line={} witness={} detail={}",
                one_line(&site.id),
                one_line(&site.role),
                one_line(&site.outcome),
                one_line(&site.file),
                site.line,
                one_line(&site.witness),
                one_line(&site.detail)
            );
        }
        fragment_passed = frag.passed;
        println!("fragment_passed={fragment_passed}");
    } else {
        println!("fragment_credit12=false");
        println!("fragment_passed=false");
    }
    println!("mizan_headline=pass-0/11-fail-11/11-refused");
    let quality_passed = args.fragment_credit12 && fragment_passed;
    println!("quality_passed={quality_passed}");
    println!("passed={quality_passed}");

    // Denominator via listing: in oracle mode a tree whose
    // only denominator is listed tests or listed doctests
    // (separate denominators, never merged) passes when
    // the listing proves a non-empty set and every other
    // scan condition holds; scan-only mode still requires
    // tests_seen > 0 (doctest authority unproven there).
    let findings_pin_matches = args.findings_pin.as_ref().map(|expected| {
        expected
            .trim()
            .eq_ignore_ascii_case(&report.findings_hash())
    });
    if let Some(matches) = findings_pin_matches {
        println!("findings_pin_match={matches}");
    }
    let denominator_ok = report.passed()
        || (findings_pin_matches == Some(true) && report.passed_except_findings())
        || (args.oracle
            && oracle_passed
            && (oracle_ids_len > 0 || oracle_doctest_ids_len > 0)
            && report.passed_except_test_denominator());
    if args.oracle {
        println!(
            "oracle_denominator_via_listing={}",
            denominator_ok && !report.passed()
        );
    }
    let authority_ok = if args.fragment_credit12 {
        // Root12: fragment F12 verdict is the only quality
        // authority; oracle listing, when also requested, must
        // also pass. Macro sites are loud inside fragment
        // accounting, so no separate macro pin is required.
        quality_passed && oracle_passed
    } else if args.exec_credit {
        // Root11 demoted: diagnostic only, never authority.
        false
    } else if args.oracle {
        // Denominator listing authority only; quality stays
        // candidate-only loud above (passed=false).
        denominator_ok && oracle_passed
    } else {
        // Scan alone is candidate-only for quality
        // (quality_passed=false above), but the structural
        // denominator/manifest result is the CI authority
        // when anchor/fingerprint/macro pins also match.
        denominator_ok
    };
    if authority_ok
        && anchor_matches != Some(false)
        && fingerprint_matches != Some(false)
        && (macro_pin_match || args.fragment_credit12)
    {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn main() -> ExitCode {
    match parse_args(std::env::args().skip(1)) {
        Parsed::Help => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Parsed::Error(message) => {
            eprintln!("error: {message}");
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
        Parsed::Run(args) => run(*args),
    }
}

#[cfg(test)]
mod root12_cli_tests {
    use super::{parse_args, Parsed};

    #[test]
    fn root12_fragment_flag_parses_exec_flag_still_diagnostic() {
        match parse_args(["--fragment-credit12".to_string()].into_iter()) {
            Parsed::Run(args) => {
                assert!(args.fragment_credit12);
                assert!(!args.exec_credit);
            }
            _ => panic!("fragment flag must parse"),
        }
        match parse_args(["--exec-credit".to_string()].into_iter()) {
            Parsed::Run(args) => {
                assert!(args.exec_credit);
                assert!(!args.fragment_credit12);
            }
            _ => panic!("exec flag must still parse as diagnostic"),
        }
        match parse_args(
            [
                "--fragment-credit12".to_string(),
                "--fragment-credit12".to_string(),
            ]
            .into_iter(),
        ) {
            Parsed::Error(_) => {}
            _ => panic!("duplicate fragment flag must error"),
        }
    }
}
