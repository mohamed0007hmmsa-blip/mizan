//! Denominator lock by identifiers (2026-12-28, silent-green
//! rung4, yellow LOCK.md; rung2 quiet-5 origin). A bare test
//! count can stay green while one test is deleted and another
//! added, or a test is renamed away. This gate locks the exact
//! set of test identifiers for all 18/18 workspace members,
//! all-targets (lib/bin/test/example/bench; doctests excluded
//! by name), and fails loudly, naming the difference, on any
//! missing (removed/renamed-away) or extra (added/renamed-to)
//! identifier. No floor, no count-only check. The source scan
//! is retained only for the quiet-5 subset (152 identifiers,
//! byte-identical to rung 3) and must equal that subset of the
//! lock; no workspace source-scan claim is made. Updating the
//! lock requires a named identifier diff and non-executor
//! (yellow/coordinator) approval in the same reviewed change;
//! executor-only regeneration to make this gate green voids
//! the rung. A red gate between reviewed re-locks is an honest
//! signal that the tree moved, not a defect to silence.
//!
//! Canonical identifier, as locked in
//! proof-map/test-denominator-lock.txt:
//! `<package>|<target>|<test-path>`, where target is `lib`,
//! `bin:main`, `bin:<stem>`, `test:<stem>`, `example:<stem>`, or
//! `bench:<stem>` (path-derived, not cargo target names) and
//! test-path is exactly as libtest `--list` prints it. The
//! locked list was generated from the harness (`cargo test
//! --locked -p <package> --all-targets -- --list` per package,
//! union sorted bytewise), including declared-ignored tests;
//! benchmark entries (`: bench` lines) get no identifier,
//! `#[test]`s inside a bench target do. Doctests, non-default
//! features, and non-linux cfg-gated tests are excluded by
//! name (named residuals, yellow LOCK.md section 2).
//!
//! Repair (2026-12-28, red+blind refuted the scan-only gate):
//! locking the scan set does not lock the harness. A
//! `#[cfg(any())]` test, a comment/raw-string spoof line, a
//! same-line attribute+fn, or a macro-generated test can move
//! the harness set while the scan set stays put (or the
//! reverse). This gate therefore enumerates the harness
//! itself: it spawns cargo (env `CARGO`, else
//! `~/.cargo/bin/cargo`, else `cargo` on PATH) exactly once
//! for all 18 workspace members, `cargo test --locked
//! --offline --workspace --all-targets --no-run
//! --message-format=json` (rung8 bar3 profile option 3: one
//! resolve/fingerprint/feature-unification pass and one
//! snapshot instant instead of 18 sequential `-p`
//! invocations), attributes every `profile.test=true`
//! compiler-artifact with an executable to a package and a
//! path-derived lock target form, runs each attributed
//! executable with `--list`, parses each list section with
//! the same summary validation as before, and compares the
//! harness identifier set exactly with the lock (missing
//! and extra identifiers named in the failure). Artifact
//! attribution is exact and fail-loud: a test artifact for a
//! non-workspace package, an unrecognised target kind or
//! source layout, a duplicate package|target attribution, a
//! duplicate executable, an executable outside the separate
//! target dir, a malformed or unrecognised JSON line, or a
//! workspace package with no attributed artifact is a loud
//! gate failure, never a silent skip. The source scan is
//! kept as a secondary check for the quiet-5 subset only and
//! must equal that subset of the lock exactly, so quiet
//! scan/harness divergence in either direction turns this
//! gate red naming the missing and extra identifiers. Cargo unavailable or failing is a
//! loud gate failure, never a skip (CI has cargo; there is
//! no declared-skip opt-in for this gate).
//!
//! The inner cargo uses a separate CARGO_TARGET_DIR
//! (`<workspace>/target/mizan-denom-lock`, overridable with
//! env `MIZAN_DENOM_LOCK_TARGET_DIR`) so it never contends
//! for the outer cargo lock and never recurses into this
//! gate: listing does not run tests, so enumerating
//! mizan-gates-a itself (a locked package; this file's own
//! tests are identifiers in the lock) does not recurse. It is not
//! under the system temp dir because this machine's /tmp is
//! a 512M tmpfs and a cold locked-crate build exceeded it
//! (measured 2026-12-28, rustc IO failure); `target/` is
//! gitignored and the subdir keeps the cache warm between
//! runs. Inner profile: debuginfo off, incremental off.
//!
//! Scan rules: a line whose trimmed content is exactly the
//! test attribute, followed (after blank/comment/attribute
//! lines) by a fn declaration allowing
//! pub/pub(...)/async/const/unsafe prefixes; module path
//! from the file's declared module plus inline `mod` nesting
//! (brace-tracked on string/comment-stripped code).
//!
//! Declared residuals: the enumerated forms below fail
//! loud rather than silent; forms not enumerated here are
//! not claimed fail-loud. A macro-generated test with no
//! test-attribute line, a cfg-gated test/module, a
//! `#[path]` module, a nested subdirectory module, or a
//! new bin/bench/example target in a quiet crate makes
//! quiet scan, harness, and lock disagree (or trips the
//! unexpected-file check below) and turns this gate red,
//! forcing a reviewed re-lock. Updating the lock
//! requires a named identifier diff and yellow re-approval
//! in the same change; silent regeneration voids the rung.
//! Rung8 residuals of the single-invocation enumeration,
//! declared not claimed closed: feature unification across
//! the workspace in one invocation can in principle change
//! a cfg(feature)-gated test set versus the old per-package
//! invocations -- any such change is named by the exact
//! missing/extra diff against the lock, not hidden; target
//! source layouts outside the canonical forms (nested
//! `src/bin/<stem>/main.rs`, custom lib/test/example/bench
//! paths, multi-kind targets) fail loud as unrecognised
//! attribution and force a reviewed re-lock; a test binary
//! printing to stderr on `--list` fails loud; the JSON
//! parser is a minimal exact parser for cargo's artifact
//! lines (duplicate keys, malformed strings/numbers, and
//! unknown `reason` values rejected), not a general JSON
//! library, and a future cargo artifact shape change fails
//! loud rather than being guessed at.

//!
//! Config authority (2026-12-28, silent-green rung4, yellow
//! LOCK.md section 3; rung3 origin): change-detection by
//! content pinning, not TOML parsing. The lock header carries
//! a config-pin v2 block: sha256 over raw bytes for the
//! workspace Cargo.toml, Cargo.lock, and all 18 member
//! Cargo.toml files (20/20), pinned-absent .cargo/config and
//! .cargo/config.toml candidates at workspace root, repo
//! parent, crates/, and each of the 18 crate dirs (42/42),
//! pinned-absent build.rs in each member (18/18), and
//! pinned-absent rust-toolchain/rust-toolchain.toml at
//! workspace root and repo parent (4/4). Pins are verified
//! before any harness spawn and fail loudly naming the file on
//! a missing/malformed/duplicate/extra pin line, a missing,
//! non-regular (symlink included), or hash-mismatched pinned
//! manifest, any pinned-absent path present in any form
//! (existence by symlink_metadata of the final component
//! only, broken symlink included), any extra entry inside
//! a searched .cargo/ directory, or any IO error other
//! than NotFound while observing a pin or a searched
//! .cargo/ directory (loud violation naming the path,
//! never treated as absent/empty; repair 2026-12-28,
//! blind refutation).
//! The only claim is "pinned bytes unchanged and pinned-absent
//! paths still absent"; no claim that config is parsed
//! correctly or that no target override exists as a parsed
//! fact. The rung-2 textual config assert is removed: it could
//! reject bytes approved by pin, so it is not the authority.
//! Named residuals, not claimed closed: intermediate
//! directory components of a pinned path are followed, not
//! pinned -- only the final component is checked by
//! symlink_metadata, so a symlinked intermediate directory
//! (e.g. crates/ or a quiet crate dir redirected elsewhere
//! with identical pinned bytes and absent candidates) is
//! not detected by the pin; file identity of a pinned
//! manifest is not pinned -- a pinned manifest hardlinked
//! to an outside file with identical bytes passes the pin
//! (hard-link count and device/inode identity unchecked,
//! unlike a final-component symlink, which flips as
//! non-regular), so the claim is pinned bytes unchanged
//! at check time only, and a later outside write through
//! that link changes the bytes and flips the next check
//! (repair5 2026-12-28, red re-attack 4 P2); environment
//! (RUSTFLAGS, CARGO_HOME and its config, CARGO_TARGET_DIR,
//! PATH identity of cargo/rustc); .cargo/config above the
//! repo parent; a write race between pin check and cargo
//! spawn; quiet test bodies (assertion strength is the
//! registry gate's separate concern); #[path] non-.rs modules
//! in quiet crates backstopped only by the harness/scan diff.
//! Re-pinning requires a named content diff, yellow
//! re-approval, and identifier re-verification in the same
//! reviewed change; executor-only re-pin voids the rung.
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use mizan_gates_a::sha256_hex;

/// Quiet-5 scope locked in rung2/rung3: the only scope the
/// source scan still covers (yellow LOCK.md section 2). Its
/// subset of the whole-workspace lock must stay byte-identical
/// to rung 3's 152 identifiers.
const LOCKED_CRATES: &[&str] = &[
    "engine-core",
    "engine-generation",
    "engine-rules",
    "engine-uniqueness",
    "engine-verify",
];

/// All 18 workspace members, in workspace-members order as
/// listed in Cargo.toml at rung-4 lock time (yellow LOCK.md
/// section 2). A member added/removed/renamed is a config-pin
/// flip and a re-lock, never a silent scope change.
const WORKSPACE_PACKAGES: &[&str] = &[
    "engine-core",
    "engine-rules",
    "engine-verify",
    "engine-uniqueness",
    "engine-text",
    "engine-generation",
    "engine-audit",
    "engine-complexity",
    "engine-extensions",
    "engine-cli",
    "mizan-publish-tools",
    "mizan-atlas-tools",
    "mizan-seal-incident",
    "gates-b",
    "mizan-gates-a",
    "mizan-tools-shared",
    "mizan-small-tools",
    "mizan-runner-core",
];

const LOCK_REL: &str = "proof-map/test-denominator-lock.txt";

fn workspace_root() -> PathBuf {
    // crates/mizan-gates-a -> workspace root is two levels up.
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("workspace root")
}

/// Parse a fn name from a declaration line, allowing
/// pub / pub(...) / async / const / unsafe prefixes.
fn fn_name(line: &str) -> Option<String> {
    let mut s = line.trim();
    if let Some(rest) = s.strip_prefix("pub") {
        if rest.starts_with('(') {
            let end = rest.find(')')?;
            s = rest[end + 1..].trim_start();
        } else if rest.starts_with(char::is_whitespace) {
            s = rest.trim_start();
        }
    }
    loop {
        let mut stripped = false;
        for kw in ["async", "const", "unsafe"] {
            if let Some(rest) = s.strip_prefix(kw) {
                if rest.starts_with(char::is_whitespace) {
                    s = rest.trim_start();
                    stripped = true;
                }
            }
        }
        if !stripped {
            break;
        }
    }
    let rest = s.strip_prefix("fn")?;
    if !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let name: String = rest
        .trim_start()
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() {
        None
    } else {
        Some(name)
    }
}

/// Blank out comments, strings, raw strings and char literals,
/// preserving newlines and byte positions of everything else, so
/// brace counting and `mod` detection see code only.
fn strip_non_code(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = src.as_bytes().to_vec();
    let blank = |out: &mut Vec<u8>, from: usize, to: usize| {
        for i in from..to.min(out.len()) {
            if out[i] != b'\n' {
                out[i] = b' ';
            }
        }
    };
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'/' && b.get(i + 1) == Some(&b'/') {
            let mut j = i;
            while j < b.len() && b[j] != b'\n' {
                j += 1;
            }
            blank(&mut out, i, j);
            i = j;
        } else if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
            let mut depth = 1usize;
            let mut j = i + 2;
            while j < b.len() && depth > 0 {
                if b[j] == b'/' && b.get(j + 1) == Some(&b'*') {
                    depth += 1;
                    j += 2;
                } else if b[j] == b'*' && b.get(j + 1) == Some(&b'/') {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            blank(&mut out, i, j);
            i = j;
        } else if b[i] == b'r' && (b.get(i + 1) == Some(&b'"') || b.get(i + 1) == Some(&b'#')) {
            // Possible raw string r"..." or r#"..."#; only treat
            // as one if the opening pattern matches exactly and
            // the previous byte is not identifier-like (so a
            // variable named r followed by # is untouched).
            let prev_ok = i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
            let mut hashes = 0usize;
            while b.get(i + 1 + hashes) == Some(&b'#') {
                hashes += 1;
            }
            if prev_ok && b.get(i + 1 + hashes) == Some(&b'"') {
                let mut j = i + 2 + hashes;
                let mut closed = false;
                while j < b.len() {
                    if b[j] == b'"' && (0..hashes).all(|k| b.get(j + 1 + k) == Some(&b'#')) {
                        j += 1 + hashes;
                        closed = true;
                        break;
                    }
                    j += 1;
                }
                if closed {
                    blank(&mut out, i, j);
                    i = j;
                    continue;
                }
            }
            i += 1;
        } else if b[i] == b'"' {
            let mut j = i + 1;
            while j < b.len() {
                if b[j] == b'\\' {
                    j += 2;
                    continue;
                }
                if b[j] == b'"' {
                    j += 1;
                    break;
                }
                j += 1;
            }
            blank(&mut out, i, j);
            i = j;
        } else if b[i] == b'\'' {
            // Char literal 'x' or '\n' etc, not a lifetime 'a.
            let is_char = match (b.get(i + 1), b.get(i + 2), b.get(i + 3)) {
                (Some(b'\\'), _, Some(b'\'')) => true,
                (Some(c), Some(b'\''), _) if *c != b'\'' => true,
                _ => false,
            };
            if is_char {
                let j = if b.get(i + 1) == Some(&b'\\') {
                    i + 4
                } else {
                    i + 3
                };
                blank(&mut out, i, j);
                i = j;
            } else {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    String::from_utf8(out).expect("stripping preserves utf8 boundaries of code")
}

/// Inline module opened by this (stripped) line, if any:
/// `mod name {` with optional pub/pub(...) prefix.
fn inline_mod_name(stripped_line: &str) -> Option<String> {
    let mut s = stripped_line.trim();
    if let Some(rest) = s.strip_prefix("pub") {
        if rest.starts_with('(') {
            let end = rest.find(')')?;
            s = rest[end + 1..].trim_start();
        } else if rest.starts_with(char::is_whitespace) {
            s = rest.trim_start();
        }
    }
    let rest = s.strip_prefix("mod")?;
    if !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let rest = rest.trim_start();
    let name: String = rest
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() || !rest[name.len()..].trim_start().starts_with('{') {
        return None;
    }
    Some(name)
}

/// Extract harness-format identifiers from one source file.
/// `prefix` is the file's module path ("" for lib.rs and
/// integration tests, the module name for src/<mod>.rs).
fn extract_ids(package: &str, target: &str, prefix: &str, src: &str) -> Vec<String> {
    let lines: Vec<&str> = src.lines().collect();
    let stripped = strip_non_code(src);
    let code_lines: Vec<&str> = stripped.lines().collect();
    let mut ids = Vec::new();
    // (module name, brace depth inside that module)
    let mut stack: Vec<(String, i64)> = Vec::new();
    let mut depth: i64 = 0;
    for (i, line) in lines.iter().enumerate() {
        while stack.last().is_some_and(|(_, d)| *d > depth) {
            stack.pop();
        }
        if line.trim() == "#[test]" {
            let mut found = None;
            for next in &lines[i + 1..] {
                let t = next.trim();
                if t.is_empty() || t.starts_with("//") || t.starts_with("#[") {
                    continue;
                }
                found = fn_name(next);
                break;
            }
            let name = found.unwrap_or_else(|| format!("<unnamed@{}>", i + 1));
            let mut parts: Vec<&str> = Vec::new();
            if !prefix.is_empty() {
                parts.push(prefix);
            }
            parts.extend(stack.iter().map(|(n, _)| n.as_str()));
            parts.push(&name);
            ids.push(format!("{package}|{target}|{}", parts.join("::")));
        }
        let code = code_lines.get(i).copied().unwrap_or("");
        let opened = inline_mod_name(code);
        depth += code.matches('{').count() as i64 - code.matches('}').count() as i64;
        if let Some(name) = opened {
            stack.push((name, depth));
        }
    }
    ids
}

/// Modules declared with `mod name;` in lib.rs source.
fn declared_modules(lib_src: &str) -> Vec<String> {
    let stripped = strip_non_code(lib_src);
    let mut mods = Vec::new();
    for line in stripped.lines() {
        let mut s = line.trim();
        if let Some(rest) = s.strip_prefix("pub") {
            if rest.starts_with('(') {
                if let Some(end) = rest.find(')') {
                    s = rest[end + 1..].trim_start();
                }
            } else if rest.starts_with(char::is_whitespace) {
                s = rest.trim_start();
            }
        }
        if let Some(rest) = s.strip_prefix("mod") {
            if rest.starts_with(char::is_whitespace) {
                let rest = rest.trim_start();
                let name: String = rest
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                if !name.is_empty() && rest[name.len()..].trim_start().starts_with(';') {
                    mods.push(name);
                }
            }
        }
    }
    mods
}

fn read_or_panic(path: &Path) -> String {
    std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("denominator lock: cannot read {}: {e}", path.display()))
}

/// One config pin from the lock header (rung3 section 2):
/// either a sha256 over raw manifest bytes or pinned absence.
#[derive(Clone, Debug, PartialEq, Eq)]
enum PinKind {
    Sha256(String),
    Absent,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ConfigPin {
    label: String,
    kind: PinKind,
}

/// The exact pin labels in exact header order, with whether
/// each is hash-pinned (true) or pinned absent (false):
/// 20 hash pins (workspace Cargo.toml, Cargo.lock, then the
/// 18 member manifests in workspace order), 42 .cargo
/// candidates (21 dirs x 2), 18 build.rs, 4 rust-toolchain.
fn expected_config_pins() -> Vec<(String, bool)> {
    let mut out = vec![
        ("Cargo.toml".to_string(), true),
        ("Cargo.lock".to_string(), true),
    ];
    for package in WORKSPACE_PACKAGES {
        out.push((format!("crates/{package}/Cargo.toml"), true));
    }
    let mut dirs = vec![
        ".cargo".to_string(),
        "../.cargo".to_string(),
        "crates/.cargo".to_string(),
    ];
    for package in WORKSPACE_PACKAGES {
        dirs.push(format!("crates/{package}/.cargo"));
    }
    for dir in dirs {
        for name in ["config", "config.toml"] {
            out.push((format!("{dir}/{name}"), false));
        }
    }
    for package in WORKSPACE_PACKAGES {
        out.push((format!("crates/{package}/build.rs"), false));
    }
    for label in [
        "rust-toolchain",
        "rust-toolchain.toml",
        "../rust-toolchain",
        "../rust-toolchain.toml",
    ] {
        out.push((label.to_string(), false));
    }
    out
}

/// Pure parse of the config-pin header block: exactly one
/// `# config-pin v2` line immediately followed by the 84 pin
/// lines in expected order, no duplicates, extras, or
/// omissions. Returns (pins, violations); every violation
/// names the offending label or line.
fn parse_config_pins(text: &str) -> (Vec<ConfigPin>, Vec<String>) {
    let expected = expected_config_pins();
    let lines: Vec<&str> = text.lines().collect();
    let mut violations = Vec::new();
    let starts: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| **l == "# config-pin v2")
        .map(|(i, _)| i)
        .collect();
    if starts.len() != 1 {
        violations.push(format!(
            "config-pin block: expected exactly one '# config-pin v2' line, found {}",
            starts.len()
        ));
        return (Vec::new(), violations);
    }
    let start = starts[0];
    let mut pins = Vec::new();
    for (offset, (label, is_manifest)) in expected.iter().enumerate() {
        let line = lines.get(start + 1 + offset).copied().unwrap_or("");
        let prefix = format!("# config-pin: {label} ");
        let Some(rest) = line.strip_prefix(&prefix) else {
            violations.push(format!(
                "config-pin block: line {} must pin {label} exactly, found {line:?}",
                start + 2 + offset
            ));
            continue;
        };
        if *is_manifest {
            let hash = rest.strip_prefix("sha256:").unwrap_or("");
            let well_formed = hash.len() == 64
                && hash
                    .chars()
                    .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c));
            if !well_formed {
                violations.push(format!(
                    "config-pin block: {label} pin hash malformed: {line:?}"
                ));
                continue;
            }
            pins.push(ConfigPin {
                label: label.clone(),
                kind: PinKind::Sha256(hash.to_string()),
            });
        } else if rest == "absent" {
            pins.push(ConfigPin {
                label: label.clone(),
                kind: PinKind::Absent,
            });
        } else {
            violations.push(format!(
                "config-pin block: {label} must be pinned absent, found {line:?}"
            ));
        }
    }
    // No pin line anywhere outside the contiguous block:
    // duplicates and extra labels flip here.
    for (i, line) in lines.iter().enumerate() {
        if line.starts_with("# config-pin") && !(start..=start + expected.len()).contains(&i) {
            violations.push(format!(
                "config-pin block: extra pin line {} outside the block: {line:?}",
                i + 1
            ));
        }
    }
    (pins, violations)
}

/// What the filesystem shows for one pinned label. Synthetic
/// in unit tests, gathered from disk in the gate.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Observed {
    Absent,
    /// Regular file with this sha256 over its raw bytes.
    Regular(String),
    /// Present but not a regular file: symlink (broken
    /// included), directory, or other.
    NonRegularPresent,
    /// Observation failed with an IO error other than
    /// NotFound (permission, IO, unreadable regular file):
    /// a loud violation for every pin kind, never absent
    /// (repair 2026-12-28, blind refutation).
    IoError(String),
}

/// Pure classification of a metadata error: only NotFound
/// is absence; every other error is a loud IoError.
fn metadata_error_observed(kind: std::io::ErrorKind, message: String) -> Observed {
    if kind == std::io::ErrorKind::NotFound {
        Observed::Absent
    } else {
        Observed::IoError(message)
    }
}

/// Pure classification of searched .cargo/ directory entry
/// outcomes: (extra entries, IO violations). A read_dir or
/// per-entry error arrives as an Err outcome and is a loud
/// violation naming the directory, never dropped.
fn cargo_entry_outcomes(
    dir_label: &str,
    outcomes: impl Iterator<Item = Result<String, String>>,
) -> (Vec<String>, Vec<String>) {
    let mut extras = Vec::new();
    let mut violations = Vec::new();
    for outcome in outcomes {
        match outcome {
            Ok(name) => {
                if name != "config" && name != "config.toml" {
                    extras.push(format!("{dir_label}/{name}"));
                }
            }
            Err(e) => violations.push(format!(
                "{dir_label}: cannot observe searched .cargo directory ({e}); IO error is loud, never treated as absent/empty"
            )),
        }
    }
    (extras, violations)
}

/// Pure pin verification: pins must be the expected set in
/// expected order, every manifest observation must be a
/// regular file whose raw-byte hash equals the pin, every
/// pinned-absent label must be absent, and no extra entry may
/// sit inside a searched .cargo/ directory. Any byte change
/// to a pinned manifest flips here regardless of spelling:
/// this detects change, it does not parse TOML.
fn verify_config_pins(
    pins: &[ConfigPin],
    observed: &[(String, Observed)],
    extra_cargo_entries: &[String],
) -> Vec<String> {
    let mut violations = Vec::new();
    let expected = expected_config_pins();
    if pins.len() != expected.len() {
        violations.push(format!(
            "config-pin block: {} pins, expected {} (20 manifests+lock, 42 .cargo candidates, 18 build.rs, 4 rust-toolchain)",
            pins.len(),
            expected.len()
        ));
    }
    for (pin, (label, is_manifest)) in pins.iter().zip(expected.iter()) {
        if pin.label != *label || matches!(pin.kind, PinKind::Sha256(_)) != *is_manifest {
            violations.push(format!(
                "config-pin block: pin {:?} out of expected order/kind, expected {label}",
                pin.label
            ));
            continue;
        }
        let Some((_, state)) = observed.iter().find(|(l, _)| l == label) else {
            violations.push(format!("{label}: config pin not verified (no observation)"));
            continue;
        };
        match (&pin.kind, state) {
            (_, Observed::IoError(e)) => {
                violations.push(format!(
                    "{label}: cannot observe pinned path: {e}; IO error is loud, never treated as absent"
                ));
            }
            (PinKind::Sha256(want), Observed::Regular(got)) => {
                if want != got {
                    violations.push(format!(
                        "{label}: pinned manifest bytes changed (sha256 {got} != pinned {want}); re-pin only by named diff + yellow re-approval"
                    ));
                }
            }
            (PinKind::Sha256(_), Observed::Absent) => {
                violations.push(format!("{label}: pinned manifest missing"));
            }
            (PinKind::Sha256(_), Observed::NonRegularPresent) => {
                violations.push(format!(
                    "{label}: pinned manifest is not a regular file (symlink/directory flips even with identical bytes)"
                ));
            }
            (PinKind::Absent, Observed::Absent) => {}
            (PinKind::Absent, _) => {
                violations.push(format!(
                    "{label}: pinned-absent path present; re-pin only by named diff + yellow re-approval"
                ));
            }
        }
    }
    for extra in extra_cargo_entries {
        violations.push(format!(
            "{extra}: extra entry inside searched .cargo directory; re-pin only by named diff + yellow re-approval"
        ));
    }
    violations
}

/// Gather pin observations from disk. Existence is by
/// symlink_metadata of the final component only, so a
/// broken symlink at the final component counts as
/// present; intermediate directory components are
/// followed, not pinned -- a symlinked intermediate
/// directory is not detected by the pin (named residual
/// in the header, repair2 2026-12-28, red re-attack 2
/// R5). A regular pinned manifest hardlinked to an
/// outside file with identical bytes is likewise
/// observed by its bytes only: hard-link count and
/// device/inode identity are not checked, so file
/// identity is not pinned and that form passes (named
/// residual in the header, repair5, red re-attack 4 P2).
fn observe_config_pins(
    root: &Path,
    pins: &[ConfigPin],
) -> (Vec<(String, Observed)>, Vec<String>, Vec<String>) {
    let label_path = |label: &str| -> PathBuf {
        match label.strip_prefix("../") {
            Some(rest) => root
                .parent()
                .map(|parent| parent.join(rest))
                .unwrap_or_else(|| root.join(label)),
            None => root.join(label),
        }
    };
    let mut observed = Vec::new();
    for pin in pins {
        let path = label_path(&pin.label);
        let state = match std::fs::symlink_metadata(&path) {
            Err(e) => metadata_error_observed(e.kind(), e.to_string()),
            Ok(md) if md.file_type().is_symlink() || !md.is_file() => Observed::NonRegularPresent,
            Ok(_) => match std::fs::read(&path) {
                Ok(bytes) => Observed::Regular(sha256_hex(&bytes)),
                Err(e) => Observed::IoError(e.to_string()),
            },
        };
        observed.push((pin.label.clone(), state));
    }
    // Extra entries inside each searched .cargo/ directory,
    // beyond the pinned candidate names (all pinned absent,
    // so any other name flips even if cargo would ignore it).
    let mut extras = Vec::new();
    let mut io_violations = Vec::new();
    let mut cargo_dirs = vec![
        ".cargo".to_string(),
        "../.cargo".to_string(),
        "crates/.cargo".to_string(),
    ];
    for package in WORKSPACE_PACKAGES {
        cargo_dirs.push(format!("crates/{package}/.cargo"));
    }
    for dir_label in cargo_dirs {
        let dir = label_path(&dir_label);
        match std::fs::symlink_metadata(&dir) {
            Err(e) => {
                if let Observed::IoError(message) = metadata_error_observed(e.kind(), e.to_string())
                {
                    io_violations.push(format!(
                        "{dir_label}: cannot observe searched .cargo directory: {message}; IO error is loud, never treated as absent/empty"
                    ));
                }
            }
            Ok(md) if md.file_type().is_symlink() || !md.is_dir() => {
                extras.push(dir_label.clone());
            }
            Ok(_) => {
                let outcomes: Vec<Result<String, String>> = match std::fs::read_dir(&dir) {
                    Err(e) => vec![Err(format!("read_dir: {e}"))],
                    Ok(entries) => entries
                        .map(|entry| match entry {
                            Ok(entry) => Ok(entry.file_name().to_string_lossy().into_owned()),
                            Err(e) => Err(format!("entry: {e}")),
                        })
                        .collect(),
                };
                let (dir_extras, dir_violations) =
                    cargo_entry_outcomes(&dir_label, outcomes.into_iter());
                extras.extend(dir_extras);
                io_violations.extend(dir_violations);
            }
        }
    }
    extras.sort();
    (observed, extras, io_violations)
}

/// Verify the config pins before any harness spawn; fail
/// loudly naming the file. The pin is the authority: no
/// textual config check may override its verdict.
fn assert_config_pins(root: &Path, lock_text: &str) {
    let (pins, mut violations) = parse_config_pins(lock_text);
    if violations.is_empty() {
        let (observed, extras, io_violations) = observe_config_pins(root, &pins);
        violations.extend(io_violations);
        violations.extend(verify_config_pins(&pins, &observed, &extras));
    }
    assert!(
        violations.is_empty(),
        "denominator lock: config pin violation:\\n{}",
        violations.join("\\n")
    );
    eprintln!(
        "denominator lock: config pins unchanged 20/20 manifests+lock, \
         42/42 .cargo candidates absent, 18/18 build.rs absent, \
         4/4 rust-toolchain absent \
         (change-detection only, no TOML parsing claim)"
    );
}

fn extract_locked_ids(root: &Path) -> BTreeSet<String> {
    let mut ids = BTreeSet::new();
    let mut insert_all = |new: Vec<String>| {
        for id in new {
            assert!(
                ids.insert(id.clone()),
                "denominator lock: duplicate test identifier {id}"
            );
        }
    };
    for package in LOCKED_CRATES {
        let crate_dir = root.join("crates").join(package);
        assert!(
            crate_dir.is_dir(),
            "denominator lock: locked crate dir missing: {}",
            crate_dir.display()
        );
        // Excluded-by-name targets must not appear silently: a
        // new bin/bench/example target voids the lock (yellow
        // LOCK.md section 1), so fail loudly if one exists.
        for excluded in ["src/bin", "benches", "examples"] {
            assert!(
                !crate_dir.join(excluded).exists(),
                "denominator lock: {package} gained excluded target dir \
                 {excluded}; lock void, re-lock required"
            );
        }
        assert!(
            !crate_dir.join("src/main.rs").exists(),
            "denominator lock: {package} gained src/main.rs (bin target); \
             lock void, re-lock required"
        );
        let lib_rs = crate_dir.join("src/lib.rs");
        let lib_src = read_or_panic(&lib_rs);
        insert_all(extract_ids(package, "lib", "", &lib_src));
        for module in declared_modules(&lib_src) {
            let file = crate_dir.join(format!("src/{module}.rs"));
            assert!(
                file.exists(),
                "denominator lock: {package} declares mod {module} but {} \
                 is missing (nested #[path]/subdir module needs re-lock)",
                file.display()
            );
            let src = read_or_panic(&file);
            insert_all(extract_ids(package, "lib", &module, &src));
        }
        // Any other top-level src/*.rs not declared in lib.rs is
        // not compiled; if it carries tests the scan/harness
        // mapping is ambiguous, so fail loudly.
        let declared: BTreeSet<String> = declared_modules(&lib_src).into_iter().collect();
        // IO errors here are loud, never a skipped check
        // (repair 2026-12-28, same class as observe pins).
        let src_entries = std::fs::read_dir(crate_dir.join("src")).unwrap_or_else(|e| {
            panic!(
                "denominator lock: cannot read {package} src dir: {e}; unreadable directory is loud, never scanned as empty"
            )
        });
        for entry in src_entries {
            let entry = entry.unwrap_or_else(|e| {
                panic!(
                    "denominator lock: cannot read {package} src dir entry: {e}; unreadable entry is loud, never dropped silently"
                )
            });
            {
                let p = entry.path();
                if p.is_dir() {
                    panic!(
                        "denominator lock: unexpected subdirectory {} in \
                         locked crate {package}; re-lock required",
                        p.display()
                    );
                }
                if p.extension().is_some_and(|x| x == "rs") {
                    let stem = p.file_stem().unwrap().to_string_lossy().into_owned();
                    assert!(
                        stem == "lib" || declared.contains(&stem),
                        "denominator lock: {package} src/{stem}.rs is not \
                         declared in lib.rs; re-lock required"
                    );
                }
            }
        }
        let tests_dir = crate_dir.join("tests");
        if tests_dir.is_dir() {
            let mut files: Vec<PathBuf> = std::fs::read_dir(&tests_dir)
                .expect("read tests dir")
                .map(|e| {
                    e.unwrap_or_else(|e| {
                        panic!(
                            "denominator lock: cannot read {package} tests dir entry: {e}; unreadable entry is loud, never dropped silently"
                        )
                    })
                    .path()
                })
                .filter(|p| p.extension().is_some_and(|x| x == "rs"))
                .collect();
            files.sort();
            for f in files {
                let stem = f.file_stem().unwrap().to_string_lossy().into_owned();
                let src = read_or_panic(&f);
                insert_all(extract_ids(package, &format!("test:{stem}"), "", &src));
            }
        }
    }
    ids
}

struct LockFile {
    header_count: Option<usize>,
    header_sha256: Option<String>,
    quiet_count: Option<usize>,
    quiet_sha256: Option<String>,
    package_counts: Vec<(String, usize)>,
    ids: Vec<String>,
    violations: Vec<String>,
}

fn parse_lock(text: &str) -> LockFile {
    let mut header_count = None;
    let mut header_sha256 = None;
    let mut quiet_count = None;
    let mut quiet_sha256 = None;
    let mut package_counts: Vec<(String, usize)> = Vec::new();
    let mut ids = Vec::new();
    let mut violations = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("# count:") {
            if header_count.is_some() {
                violations.push(format!("duplicate # count: header at line {}", n + 1));
            }
            match rest.trim().parse::<usize>() {
                Ok(c) => header_count = Some(c),
                Err(_) => violations.push(format!(
                    "unparseable # count: header at line {}: {line:?}",
                    n + 1
                )),
            }
        } else if let Some(rest) = t.strip_prefix("# sha256:") {
            if header_sha256.is_some() {
                violations.push(format!("duplicate # sha256: header at line {}", n + 1));
            }
            header_sha256 = Some(rest.trim().to_string());
        } else if let Some(rest) = t.strip_prefix("# quiet-count:") {
            if quiet_count.is_some() {
                violations.push(format!("duplicate # quiet-count: header at line {}", n + 1));
            }
            match rest.trim().parse::<usize>() {
                Ok(c) => quiet_count = Some(c),
                Err(_) => violations.push(format!(
                    "unparseable # quiet-count: header at line {}: {line:?}",
                    n + 1
                )),
            }
        } else if let Some(rest) = t.strip_prefix("# quiet-sha256:") {
            if quiet_sha256.is_some() {
                violations.push(format!(
                    "duplicate # quiet-sha256: header at line {}",
                    n + 1
                ));
            }
            quiet_sha256 = Some(rest.trim().to_string());
        } else if let Some(rest) = t.strip_prefix("# package-count:") {
            let mut fields = rest.split_whitespace();
            match (fields.next(), fields.next(), fields.next()) {
                (Some(package), Some(count), None) => match count.parse::<usize>() {
                    Ok(c) => package_counts.push((package.to_string(), c)),
                    Err(_) => violations.push(format!(
                        "unparseable # package-count: header at line {}: {line:?}",
                        n + 1
                    )),
                },
                _ => violations.push(format!(
                    "malformed # package-count: header at line {}: {line:?}",
                    n + 1
                )),
            }
        } else if !t.is_empty() && !t.starts_with('#') {
            if line != t {
                violations.push(format!(
                    "whitespace-padded identifier line {}: {line:?}",
                    n + 1
                ));
            }
            ids.push(t.to_string());
        }
    }
    LockFile {
        header_count,
        header_sha256,
        quiet_count,
        quiet_sha256,
        package_counts,
        ids,
        violations,
    }
}

/// Validate locked identifier lines: non-empty, sorted bytewise,
/// no duplicates, each `<package>|<target>|<test-path>` with a
/// workspace package (18/18), a lib/bin/test/example/bench
/// target, non-empty test-path, no whitespace. Returns
/// violation strings naming the identifier.
fn validate_lock_ids(ids: &[String]) -> Vec<String> {
    let mut v = Vec::new();
    if ids.is_empty() {
        v.push("lock contains no identifiers".to_string());
    }
    let mut sorted = ids.to_vec();
    sorted.sort();
    if sorted != ids {
        v.push("lock identifiers are not sorted bytewise".to_string());
    }
    let set: BTreeSet<&String> = ids.iter().collect();
    if set.len() != ids.len() {
        v.push("lock contains duplicate identifiers".to_string());
    }
    for id in ids {
        let parts: Vec<&str> = id.split('|').collect();
        let target_ok = parts.len() == 3
            && (parts[1] == "lib"
                || ["bin:", "test:", "example:", "bench:"]
                    .iter()
                    .any(|prefix| {
                        parts[1].strip_prefix(prefix).is_some_and(|stem| {
                            !stem.is_empty() && !stem.contains('/') && !stem.contains(':')
                        })
                    }));
        let well_formed = parts.len() == 3
            && WORKSPACE_PACKAGES.contains(&parts[0])
            && target_ok
            && !parts[2].is_empty()
            && !id.chars().any(char::is_whitespace);
        if !well_formed {
            v.push(format!("malformed lock identifier: {id:?}"));
        }
    }
    v
}

/// The quiet-5 subset of a lock identifier set.
fn quiet_subset(ids: &BTreeSet<String>) -> BTreeSet<String> {
    ids.iter()
        .filter(|id| {
            id.split('|')
                .next()
                .is_some_and(|package| LOCKED_CRATES.contains(&package))
        })
        .cloned()
        .collect()
}

/// Header consistency for the quiet subset and the 18
/// per-package counts: the header values must equal the
/// identifier list they describe, so removing one quiet
/// identifier (or any package identifier) without updating
/// the header flips here naming the subset/package, and
/// updating the header without a reviewed diff is exactly
/// what the update rule forbids.
fn validate_lock_header(lock: &LockFile) -> Vec<String> {
    let mut v = Vec::new();
    let set: BTreeSet<String> = lock.ids.iter().cloned().collect();
    let quiet = quiet_subset(&set);
    if lock.quiet_count != Some(quiet.len()) {
        v.push(format!(
            "quiet-count header {:?} != {} quiet-5 identifiers in lock",
            lock.quiet_count,
            quiet.len()
        ));
    }
    if lock.quiet_sha256.as_deref() != Some(ids_sha256(&quiet).as_str()) {
        v.push(format!(
            "quiet-sha256 header {:?} != sha256 of {} quiet-5 identifiers in lock",
            lock.quiet_sha256,
            quiet.len()
        ));
    }
    let expected: Vec<(String, usize)> = WORKSPACE_PACKAGES
        .iter()
        .map(|package| {
            (
                package.to_string(),
                set.iter()
                    .filter(|id| id.split('|').next() == Some(package))
                    .count(),
            )
        })
        .collect();
    if lock.package_counts != expected {
        v.push(format!(
            "package-count headers {:?} != per-package counts of lock identifiers {expected:?}",
            lock.package_counts
        ));
    }
    v
}

/// sha256 of the sorted identifier list, one per line with a
/// trailing newline. This is the exact byte definition recorded
/// in the lock header.
fn ids_sha256(ids: &BTreeSet<String>) -> String {
    let mut joined = ids.iter().cloned().collect::<Vec<_>>().join("\n");
    joined.push('\n');
    sha256_hex(joined.as_bytes())
}

/// (missing, extra): in lock but not in source (removed or
/// renamed away), in source but not in lock (added or renamed to).
fn diff(lock: &BTreeSet<String>, actual: &BTreeSet<String>) -> (Vec<String>, Vec<String>) {
    (
        lock.difference(actual).cloned().collect(),
        actual.difference(lock).cloned().collect(),
    )
}

/// Parse libtest `--list` stdout into sections, each
/// terminated by libtest's `N test(s), M benchmark(s)`
/// summary (singular included). The declared test and
/// benchmark counts must equal the lines actually present
/// (singular/plural included); benchmark lines are counted
/// and validated but produce no identifiers. Any other
/// line shape is an error, never a silent skip. This is
/// the exact summary validation the pre-rung8 per-package
/// parser applied, reused unchanged for the direct
/// per-executable `--list` runs.
fn parse_list_sections(package: &str, stdout: &str) -> Result<Vec<Vec<String>>, String> {
    let mut sections: Vec<Vec<String>> = Vec::new();
    let mut current: Vec<String> = Vec::new();
    let mut benches = 0usize;
    for line in stdout.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        if let Some(name) = t.strip_suffix(": test") {
            if name.is_empty() || name.chars().any(char::is_whitespace) {
                return Err(format!("{package}: malformed harness list line {line:?}"));
            }
            current.push(name.to_string());
        } else if t.strip_suffix(": bench").is_some() {
            benches += 1;
        } else if (t.ends_with(" benchmarks") || t.ends_with(" benchmark"))
            && (t.contains(" tests, ") || t.contains(" test, "))
        {
            let declared: usize = t
                .split(" test")
                .next()
                .and_then(|n| n.trim().parse().ok())
                .ok_or_else(|| format!("{package}: malformed list summary {line:?}"))?;
            if (declared == 1) != t.contains(" test, ") {
                return Err(format!(
                    "{package}: list summary singular/plural mismatch {line:?}"
                ));
            }
            if declared != current.len() {
                return Err(format!(
                    "{package}: list summary declares {declared} tests \
                     but section has {}",
                    current.len()
                ));
            }
            let declared_bench: usize = t
                .strip_suffix(" benchmarks")
                .or_else(|| t.strip_suffix(" benchmark"))
                .and_then(|s| s.rsplit(", ").next())
                .and_then(|n| n.trim().parse().ok())
                .ok_or_else(|| format!("{package}: malformed list summary {line:?}"))?;
            if (declared_bench == 1) != t.ends_with(" benchmark") {
                return Err(format!(
                    "{package}: list summary singular/plural mismatch {line:?}"
                ));
            }
            if declared_bench != benches {
                return Err(format!(
                    "{package}: list summary declares {declared_bench} \
                     benchmarks but section has {benches}"
                ));
            }
            sections.push(std::mem::take(&mut current));
            benches = 0;
        } else {
            return Err(format!(
                "{package}: unrecognised harness list line {line:?}"
            ));
        }
    }
    if !current.is_empty() || benches != 0 {
        return Err(format!(
            "{package}: trailing harness list section without summary"
        ));
    }
    Ok(sections)
}

/// Parse one attributed executable's `--list` stdout into
/// lock-format identifiers for `package|target`. Exactly
/// one summary-terminated section is required (a target
/// with zero tests prints one `0 tests, 0 benchmarks`
/// section and yields zero identifiers; its presence is
/// proven by the artifact attribution, not by identifiers).
/// Duplicate names inside the section are an error.
fn parse_executable_list(
    package: &str,
    target: &str,
    stdout: &str,
) -> Result<BTreeSet<String>, String> {
    let sections = parse_list_sections(package, stdout)?;
    if sections.len() != 1 {
        return Err(format!(
            "{package}|{target}: executable --list printed {} sections, expected exactly 1",
            sections.len()
        ));
    }
    let mut ids = BTreeSet::new();
    for name in &sections[0] {
        let id = format!("{package}|{target}|{name}");
        if !ids.insert(id.clone()) {
            return Err(format!("{package}: duplicate harness identifier {id}"));
        }
    }
    Ok(ids)
}

/// Parse one package's `cargo test --all-targets -- --list`
/// output into lock-format identifiers. Target attribution:
/// stderr `Running ...` lines in order match the stdout list
/// sections (each terminated by libtest's
/// `N test(s), M benchmark(s)` summary, singular included).
/// Any shape this parser
/// does not recognise is an error, never a silent skip.
/// Retained as the planted equivalence oracle for the
/// pre-rung8 multi-section shape; the gate itself now
/// attributes artifacts and lists each executable directly
/// (`parse_cargo_artifacts` + `parse_executable_list`).
fn parse_harness_list(
    package: &str,
    stdout: &str,
    stderr: &str,
) -> Result<BTreeSet<String>, String> {
    let mut targets: Vec<String> = Vec::new();
    for line in stderr.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("Running ") {
            let desc = rest.split(" (").next().unwrap_or(rest).trim();
            // Path-derived target naming (yellow LOCK.md
            // section 2). Any other Running description is a
            // loud error naming package and form.
            let stem_of = |prefix: &str| -> Option<&str> {
                desc.strip_prefix(prefix)
                    .and_then(|d| d.strip_suffix(".rs"))
                    .filter(|stem| !stem.is_empty() && !stem.contains('/') && !stem.contains(':'))
            };
            let target = if desc == "unittests src/lib.rs" {
                "lib".to_string()
            } else if desc == "unittests src/main.rs" {
                "bin:main".to_string()
            } else if let Some(stem) = stem_of("unittests src/bin/") {
                format!("bin:{stem}")
            } else if let Some(stem) = stem_of("tests/") {
                format!("test:{stem}")
            } else if let Some(stem) =
                stem_of("unittests examples/").or_else(|| stem_of("examples/"))
            {
                // `unittests examples/<stem>.rs` is the form
                // cargo actually prints (recorded 2026-12-28,
                // engine-complexity, rung4 snapshot attempt 1);
                // it maps to the predeclared example naming
                // (yellow LOCK.md section 2).
                format!("example:{stem}")
            } else if let Some(stem) = stem_of("unittests benches/").or_else(|| stem_of("benches/"))
            {
                format!("bench:{stem}")
            } else {
                return Err(format!(
                    "{package}: unrecognised Running target {desc:?}; \
                     new target kind voids the lock, re-lock required"
                ));
            };
            targets.push(target);
        }
    }
    {
        let unique: BTreeSet<&String> = targets.iter().collect();
        if unique.len() != targets.len() {
            return Err(format!(
                "{package}: duplicate Running target in cargo stderr {targets:?}"
            ));
        }
    }
    if targets.is_empty() {
        return Err(format!(
            "{package}: no Running sections in cargo stderr; \
             harness enumeration failed"
        ));
    }
    let sections = parse_list_sections(package, stdout)?;
    if sections.len() != targets.len() {
        return Err(format!(
            "{package}: {} Running sections but {} stdout list sections",
            targets.len(),
            sections.len()
        ));
    }
    let mut ids = BTreeSet::new();
    for (target, names) in targets.iter().zip(sections.iter()) {
        for name in names {
            let id = format!("{package}|{target}|{name}");
            if !ids.insert(id.clone()) {
                return Err(format!("{package}: duplicate harness identifier {id}"));
            }
        }
    }
    Ok(ids)
}

/// Minimal exact JSON value for cargo `--message-format=json`
/// lines. This crate has no serde_json dependency and the
/// denominator gate must not gain one silently (a manifest
/// change is a config-pin flip and a re-lock), so the gate
/// parses cargo's lines itself: objects (duplicate keys
/// rejected at every nesting level), arrays, strings with
/// escapes including `\uXXXX` surrogate pairs, numbers
/// (grammar-validated, kept raw), booleans, and null.
/// Anything else -- trailing content, unescaped control
/// characters, lone surrogates, malformed numbers, nesting
/// deeper than 64 -- is an error naming the line, never a
/// guessed or skipped artifact.
#[derive(Debug, Clone, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(pairs) => pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    fn as_str(&self) -> Option<&str> {
        match self {
            Json::String(s) => Some(s),
            _ => None,
        }
    }
    fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }
    fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(items) => Some(items),
            _ => None,
        }
    }
    fn is_object(&self) -> bool {
        matches!(self, Json::Object(_))
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn parse(text: &'a str) -> Result<Json, String> {
        let mut parser = JsonParser {
            bytes: text.as_bytes(),
            pos: 0,
        };
        let value = parser.parse_value(0)?;
        parser.skip_ws();
        if parser.pos != parser.bytes.len() {
            return Err(format!(
                "trailing content after JSON value at byte {}",
                parser.pos
            ));
        }
        Ok(value)
    }

    fn skip_ws(&mut self) {
        while self
            .bytes
            .get(self.pos)
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\r'))
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect(&mut self, byte: u8) -> Result<(), String> {
        self.skip_ws();
        if self.peek() == Some(byte) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!(
                "expected {:?} at byte {}, found {:?}",
                byte as char,
                self.pos,
                self.peek().map(|b| b as char)
            ))
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<Json, String> {
        if depth > 64 {
            return Err("JSON nesting deeper than 64".to_string());
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => {
                self.pos += 1;
                let mut pairs: Vec<(String, Json)> = Vec::new();
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(Json::Object(pairs));
                }
                loop {
                    self.skip_ws();
                    let key = match self.parse_value(depth + 1)? {
                        Json::String(s) => s,
                        _ => {
                            return Err(format!("object key is not a string at byte {}", self.pos))
                        }
                    };
                    if pairs.iter().any(|(k, _)| *k == key) {
                        return Err(format!("duplicate JSON object key {key:?}"));
                    }
                    self.expect(b':')?;
                    let value = self.parse_value(depth + 1)?;
                    pairs.push((key, value));
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(Json::Object(pairs));
                        }
                        other => {
                            return Err(format!(
                                "expected ',' or '}}' in object at byte {}, found {:?}",
                                self.pos,
                                other.map(|b| b as char)
                            ))
                        }
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                let mut items = Vec::new();
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                loop {
                    items.push(self.parse_value(depth + 1)?);
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(Json::Array(items));
                        }
                        other => {
                            return Err(format!(
                                "expected ',' or ']' in array at byte {}, found {:?}",
                                self.pos,
                                other.map(|b| b as char)
                            ))
                        }
                    }
                }
            }
            Some(b'"') => Ok(Json::String(self.parse_string()?)),
            Some(b't') => self.parse_literal("true", Json::Bool(true)),
            Some(b'f') => self.parse_literal("false", Json::Bool(false)),
            Some(b'n') => self.parse_literal("null", Json::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            other => Err(format!(
                "unrecognised JSON value at byte {}, found {:?}",
                self.pos,
                other.map(|b| b as char)
            )),
        }
    }

    fn parse_literal(&mut self, literal: &str, value: Json) -> Result<Json, String> {
        if self.bytes[self.pos..].starts_with(literal.as_bytes()) {
            self.pos += literal.len();
            Ok(value)
        } else {
            Err(format!("malformed JSON literal at byte {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("malformed JSON number at byte {start}")),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err(format!("malformed JSON number fraction at byte {start}"));
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err(format!("malformed JSON number exponent at byte {start}"));
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        Ok(Json::Number(
            String::from_utf8_lossy(&self.bytes[start..self.pos]).into_owned(),
        ))
    }

    fn parse_hex4(&mut self) -> Result<u32, String> {
        let mut value: u32 = 0;
        for _ in 0..4 {
            let digit = match self.peek() {
                Some(b @ b'0'..=b'9') => u32::from(b - b'0'),
                Some(b @ b'a'..=b'f') => u32::from(b - b'a') + 10,
                Some(b @ b'A'..=b'F') => u32::from(b - b'A') + 10,
                _ => return Err(format!("malformed \\u escape at byte {}", self.pos)),
            };
            value = value * 16 + digit;
            self.pos += 1;
        }
        Ok(value)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        // Caller has peeked the opening quote.
        self.pos += 1;
        let mut out: Vec<u8> = Vec::new();
        loop {
            let byte = self
                .peek()
                .ok_or_else(|| "unterminated JSON string".to_string())?;
            match byte {
                b'"' => {
                    self.pos += 1;
                    return String::from_utf8(out)
                        .map_err(|_| "JSON string is not valid UTF-8".to_string());
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self
                        .peek()
                        .ok_or_else(|| "unterminated JSON escape".to_string())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push(b'"'),
                        b'\\' => out.push(b'\\'),
                        b'/' => out.push(b'/'),
                        b'b' => out.push(0x08),
                        b'f' => out.push(0x0c),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'u' => {
                            let first = self.parse_hex4()?;
                            let code = if (0xd800..0xdc00).contains(&first) {
                                if self.peek() == Some(b'\\')
                                    && self.bytes.get(self.pos + 1) == Some(&b'u')
                                {
                                    self.pos += 2;
                                    let second = self.parse_hex4()?;
                                    if !(0xdc00..0xe000).contains(&second) {
                                        return Err(
                                            "JSON \\u high surrogate not followed by low surrogate"
                                                .to_string(),
                                        );
                                    }
                                    0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00)
                                } else {
                                    return Err("lone JSON \\u high surrogate".to_string());
                                }
                            } else if (0xdc00..0xe000).contains(&first) {
                                return Err("lone JSON \\u low surrogate".to_string());
                            } else {
                                first
                            };
                            let ch = char::from_u32(code)
                                .ok_or_else(|| format!("invalid JSON \\u code {code:#x}"))?;
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        }
                        other => {
                            return Err(format!(
                                "unrecognised JSON escape {:?} at byte {}",
                                other as char,
                                self.pos - 1
                            ))
                        }
                    }
                }
                0x00..=0x1f => {
                    return Err(format!(
                        "unescaped control character in JSON string at byte {}",
                        self.pos
                    ))
                }
                _ => {
                    out.push(byte);
                    self.pos += 1;
                }
            }
        }
    }
}

fn json_req<'a>(obj: &'a Json, key: &str, ctx: &str) -> Result<&'a Json, String> {
    if !obj.is_object() {
        return Err(format!("{ctx}: expected JSON object"));
    }
    obj.get(key)
        .ok_or_else(|| format!("{ctx}: missing required field {key:?}"))
}

fn json_req_str<'a>(obj: &'a Json, key: &str, ctx: &str) -> Result<&'a str, String> {
    json_req(obj, key, ctx)?
        .as_str()
        .ok_or_else(|| format!("{ctx}: field {key:?} is not a string"))
}

fn json_req_bool(obj: &Json, key: &str, ctx: &str) -> Result<bool, String> {
    json_req(obj, key, ctx)?
        .as_bool()
        .ok_or_else(|| format!("{ctx}: field {key:?} is not a boolean"))
}

/// One attributed test executable: exactly one workspace
/// package, one path-derived lock target form, and the
/// executable cargo built for it in the separate target dir.
#[derive(Debug, Clone, PartialEq, Eq)]
struct CargoArtifact {
    package: String,
    target: String,
    target_name: String,
    src_path: String,
    executable: PathBuf,
}

/// Map a target kind plus its package-relative source path
/// components to the lock target form. Path-derived, exactly
/// as the pre-rung8 `Running`-line parser derived it:
/// `lib`, `bin:main` for `src/main.rs`, else `bin:<stem>`
/// for `src/bin/<stem>.rs`, `test:<stem>`, `example:<stem>`,
/// `bench:<stem>`. Any other kind or layout (nested
/// `src/bin/<stem>/main.rs`, custom paths) is unrecognised
/// and fails loud, forcing a reviewed re-lock.
fn artifact_target_form(
    package: &str,
    kind: &str,
    rel: &[String],
    src_path: &str,
) -> Result<String, String> {
    let stem: fn(&str) -> Option<&str> = |file| {
        file.strip_suffix(".rs").filter(|stem| {
            !stem.is_empty()
                && !stem.contains('/')
                && !stem.contains(':')
                && !stem.contains('|')
                && !stem.chars().any(char::is_whitespace)
        })
    };
    let rel_refs: Vec<&str> = rel.iter().map(String::as_str).collect();
    let form = match (kind, rel_refs.as_slice()) {
        ("lib", ["src", "lib.rs"]) => Some("lib".to_string()),
        ("bin", ["src", "main.rs"]) => Some("bin:main".to_string()),
        ("bin", ["src", "bin", file]) => stem(file).map(|stem| format!("bin:{stem}")),
        ("test", ["tests", file]) => stem(file).map(|stem| format!("test:{stem}")),
        ("example", ["examples", file]) => stem(file).map(|stem| format!("example:{stem}")),
        ("bench", ["benches", file]) => stem(file).map(|stem| format!("bench:{stem}")),
        _ => None,
    };
    form.ok_or_else(|| {
        format!(
            "{package}: unrecognised compiler-artifact target kind {kind:?} \
             src_path {src_path:?}; new target kind/layout voids the lock, \
             re-lock required"
        )
    })
}

/// Parse the stdout of the single
/// `cargo test --locked --offline --workspace --all-targets
/// --no-run --message-format=json` invocation into attributed
/// test executables. Only `compiler-artifact` lines with
/// `profile.test=true` and a non-null executable are
/// attributed; normal bins, rlibs, build scripts, and
/// dependency artifacts (`profile.test=false`) are the only
/// artifacts skipped, and only after their required fields
/// type-check. `target.test` is cargo's tested-by-default
/// flag, not harness proof: examples default to
/// `target.test=false` (all 11 workspace examples) and a
/// bench may too, yet `--all-targets` forces their
/// test-profile build, so a `profile.test=true` example/bench
/// artifact with an executable is attributed to
/// `example:<stem>`/`bench:<stem>` exactly as the pre-rung8
/// per-package `--all-targets -- --list` enumeration listed
/// it (the lock carries 23 `example:` identifiers, 0
/// `bench:`). For lib/bin/test, which default to
/// `target.test=true`, `target.test=false` is a manifest
/// opt-out inconsistent with the locked denominator and
/// fails loud. A `profile.test=true` artifact without an
/// executable (dropped), for a non-workspace package
/// (invented), with an unrecognised kind/layout, a duplicate
/// package|target attribution, a duplicate executable, or
/// an executable outside `target_dir` is an error. All
/// 18/18 workspace packages must be present among the
/// attributed artifacts. `compiler-message`,
/// `build-script-executed`, and a successful `build-finished`
/// are the only non-artifact reasons recognised.
fn parse_cargo_artifacts(
    stdout: &str,
    root: &Path,
    target_dir: &Path,
) -> Result<Vec<CargoArtifact>, String> {
    let mut artifacts: Vec<CargoArtifact> = Vec::new();
    let mut attributions: BTreeSet<(String, String)> = BTreeSet::new();
    let mut executables: BTreeSet<PathBuf> = BTreeSet::new();
    for (index, line) in stdout.lines().enumerate() {
        let line_no = index + 1;
        if line.trim().is_empty() {
            continue;
        }
        let value =
            JsonParser::parse(line).map_err(|e| format!("cargo JSON line {line_no}: {e}"))?;
        let ctx = format!("cargo JSON line {line_no}");
        let reason = json_req_str(&value, "reason", &ctx)?;
        match reason {
            "compiler-message" => {
                json_req(&value, "message", &ctx)?;
                continue;
            }
            "build-script-executed" => {
                json_req_str(&value, "package_id", &ctx)?;
                continue;
            }
            "build-finished" => {
                if !json_req_bool(&value, "success", &ctx)? {
                    return Err(format!("{ctx}: build-finished success=false"));
                }
                continue;
            }
            "compiler-artifact" => {}
            other => {
                return Err(format!(
                    "{ctx}: unrecognised cargo JSON reason {other:?}; \
                     refusing to guess at a new cargo message shape"
                ))
            }
        }
        let package_id = json_req_str(&value, "package_id", &ctx)?;
        let manifest_path = json_req_str(&value, "manifest_path", &ctx)?;
        let target = json_req(&value, "target", &ctx)?;
        let kind_items = json_req(target, "kind", &ctx)?
            .as_array()
            .ok_or_else(|| format!("{ctx}: target.kind is not an array"))?;
        if kind_items.len() != 1 {
            return Err(format!(
                "{ctx}: target.kind has {} entries, expected exactly 1 \
                 (package_id {package_id:?})",
                kind_items.len()
            ));
        }
        let kind = kind_items[0]
            .as_str()
            .filter(|kind| !kind.is_empty())
            .ok_or_else(|| format!("{ctx}: target.kind[0] is not a non-empty string"))?;
        let target_name = json_req_str(target, "name", &ctx)?;
        if target_name.is_empty()
            || target_name.contains('|')
            || target_name.chars().any(char::is_whitespace)
        {
            return Err(format!("{ctx}: malformed target.name {target_name:?}"));
        }
        let src_path = json_req_str(target, "src_path", &ctx)?;
        let target_test = json_req_bool(target, "test", &ctx)?;
        let profile = json_req(&value, "profile", &ctx)?;
        let profile_test = json_req_bool(profile, "test", &ctx)?;
        let executable = match json_req(&value, "executable", &ctx)? {
            Json::Null => None,
            Json::String(path) if !path.is_empty() => Some(path.as_str()),
            _ => {
                return Err(format!(
                    "{ctx}: executable is neither null nor a non-empty string \
                     (package_id {package_id:?}, target {target_name:?})"
                ))
            }
        };
        if !profile_test {
            // Normal bin / rlib / build-script / dependency
            // artifact: not a test harness, never attributed.
            continue;
        }
        let executable = executable.ok_or_else(|| {
            format!(
                "{ctx}: dropped attribution: profile.test=true artifact \
                 without executable (package_id {package_id:?}, \
                 target {target_name:?}, src_path {src_path:?})"
            )
        })?;
        // `target.test` is cargo's tested-by-default flag,
        // not proof of a harness: examples default to false
        // (all 11 workspace examples, e.g. engine-complexity
        // shortcut_gate_measure, whose 5 locked identifiers
        // the pre-rung8 `--all-targets -- --list` enumeration
        // listed under `example:shortcut_gate_measure`) and a
        // bench may be false too, while `--all-targets`
        // forces their test-profile build. For those kinds
        // `profile.test=true` plus the executable checked
        // above is the harness, attributed below to
        // `example:<stem>`/`bench:<stem>`. Lib/bin/test
        // default to `target.test=true`; false there is a
        // manifest opt-out inconsistent with the locked
        // denominator, so it stays fail-loud (reviewed
        // re-lock), never a silent skip or attribution.
        if !target_test && !matches!(kind, "example" | "bench") {
            return Err(format!(
                "{ctx}: profile.test=true but target.test=false \
                 for kind {kind:?} (package_id {package_id:?}, \
                 target {target_name:?}, src_path {src_path:?}); \
                 only example/bench targets may carry \
                 target.test=false under --all-targets"
            ));
        }
        // Package attribution is exact: the manifest must be
        // `<root>/crates/<package>/Cargo.toml` for a locked
        // workspace package. Anything else is an invented
        // attribution, not a dependency to skip (dependencies
        // are profile.test=false and were skipped above).
        let manifest_rel: Vec<String> = Path::new(manifest_path)
            .strip_prefix(root)
            .ok()
            .and_then(|rel| {
                rel.components()
                    .map(|c| c.as_os_str().to_str().map(str::to_string))
                    .collect::<Option<Vec<String>>>()
            })
            .unwrap_or_default();
        let package = match manifest_rel.as_slice() {
            [crates, package, manifest]
                if crates == "crates"
                    && manifest == "Cargo.toml"
                    && WORKSPACE_PACKAGES.contains(&package.as_str()) =>
            {
                package.clone()
            }
            _ => {
                return Err(format!(
                    "{ctx}: invented attribution: profile.test=true artifact \
                     for non-workspace package (package_id {package_id:?}, \
                     manifest_path {manifest_path:?}, target {target_name:?})"
                ))
            }
        };
        // Cross-check package_id against the attributed
        // package: cargo emits either
        // `path+file://<root>/crates/<package>#<version>` or
        // `...#<package>@<version>`. Any other shape is
        // unrecognised, never guessed.
        let (id_path, id_fragment) = package_id
            .rsplit_once('#')
            .ok_or_else(|| format!("{ctx}: malformed package_id {package_id:?}"))?;
        let id_ok = if let Some((id_name, id_version)) = id_fragment.split_once('@') {
            id_name == package && !id_version.is_empty()
        } else {
            !id_fragment.is_empty() && id_path.ends_with(&format!("/crates/{package}"))
        };
        if !id_ok {
            return Err(format!(
                "{ctx}: package_id {package_id:?} does not name attributed \
                 package {package:?} (manifest_path {manifest_path:?})"
            ));
        }
        let package_dir = root.join("crates").join(&package);
        let src_rel: Vec<String> = Path::new(src_path)
            .strip_prefix(&package_dir)
            .ok()
            .and_then(|rel| {
                rel.components()
                    .map(|c| c.as_os_str().to_str().map(str::to_string))
                    .collect::<Option<Vec<String>>>()
            })
            .ok_or_else(|| {
                format!(
                    "{ctx}: {package}: src_path {src_path:?} is outside the \
                     package directory {}; refusing attribution",
                    package_dir.display()
                )
            })?;
        let form = artifact_target_form(&package, kind, &src_rel, src_path)?;
        let executable_path = PathBuf::from(executable);
        if !executable_path.is_absolute()
            || executable_path
                .components()
                .any(|c| c == std::path::Component::ParentDir)
            || executable_path
                .strip_prefix(target_dir)
                .map(|rel| rel.components().count())
                .unwrap_or(0)
                == 0
        {
            return Err(format!(
                "{ctx}: {package}|{form}: executable {executable:?} is not \
                 inside the separate target dir {}; refusing attribution",
                target_dir.display()
            ));
        }
        if !attributions.insert((package.clone(), form.clone())) {
            return Err(format!(
                "{ctx}: duplicate attribution {package}|{form} \
                 (target {target_name:?}, src_path {src_path:?}, \
                 executable {executable:?}); refusing to deduplicate silently"
            ));
        }
        if !executables.insert(executable_path.clone()) {
            return Err(format!(
                "{ctx}: duplicate executable {executable:?} attributed to \
                 {package}|{form}; refusing attribution"
            ));
        }
        artifacts.push(CargoArtifact {
            package,
            target: form,
            target_name: target_name.to_string(),
            src_path: src_path.to_string(),
            executable: executable_path,
        });
    }
    let present: BTreeSet<&str> = artifacts.iter().map(|a| a.package.as_str()).collect();
    let missing: Vec<&str> = WORKSPACE_PACKAGES
        .iter()
        .filter(|package| !present.contains(*package))
        .copied()
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "dropped attribution: {}/{} workspace packages present in cargo \
             artifacts; missing {missing:?}",
            present.len(),
            WORKSPACE_PACKAGES.len()
        ));
    }
    // Deterministic listing order: workspace package order,
    // then target form. Cargo's emission order is not part
    // of the identifier set and must not leak into it.
    artifacts.sort_by(|a, b| {
        let index = |package: &str| {
            WORKSPACE_PACKAGES
                .iter()
                .position(|p| *p == package)
                .unwrap_or(usize::MAX)
        };
        index(&a.package)
            .cmp(&index(&b.package))
            .then_with(|| a.target.cmp(&b.target))
    });
    Ok(artifacts)
}

fn cargo_program() -> PathBuf {
    if let Ok(c) = std::env::var("CARGO") {
        if !c.trim().is_empty() {
            return PathBuf::from(c);
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let candidate = PathBuf::from(home).join(".cargo/bin/cargo");
        if candidate.exists() {
            return candidate;
        }
    }
    PathBuf::from("cargo")
}

/// Enumerate the harness itself for every locked package in
/// one cargo invocation (rung8 bar3 profile option 3).
/// Fails loudly (panic) if cargo is unavailable or errors,
/// if artifact attribution drops/invents/duplicates a
/// target, or if an attributed executable cannot be listed:
/// a denominator gate that cannot see the harness must
/// never pass on the scan alone. Progress is printed per
/// package/target with elapsed times so an external timeout
/// names the phase it died in instead of silence after the
/// config pins.
fn harness_ids(root: &Path) -> BTreeSet<String> {
    let cargo = cargo_program();
    let target_dir = std::env::var_os("MIZAN_DENOM_LOCK_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/mizan-denom-lock"));
    let target_dir = if target_dir.is_absolute() {
        target_dir
    } else {
        root.join(target_dir)
    };
    eprintln!(
        "denominator lock: single cargo enumeration: cargo test --locked \
         --offline --workspace --all-targets --no-run \
         --message-format=json (target dir {})",
        target_dir.display()
    );
    let build_started = std::time::Instant::now();
    let output = std::process::Command::new(&cargo)
        .current_dir(root)
        .args([
            "test",
            "--locked",
            "--offline",
            "--workspace",
            "--all-targets",
            "--no-run",
            "--message-format=json",
        ])
        .env("CARGO_TARGET_DIR", &target_dir)
        .env("CARGO_INCREMENTAL", "0")
        .env("CARGO_PROFILE_DEV_DEBUG", "0")
        .output()
        .unwrap_or_else(|e| {
            panic!(
                "denominator lock: cannot spawn cargo at {} ({e}); \
                 refusing to pass without harness enumeration",
                cargo.display()
            )
        });
    let build_secs = build_started.elapsed().as_secs_f64();
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let tail = |text: &str, lines: usize| {
        text.lines()
            .rev()
            .take(lines)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert!(
        output.status.success(),
        "denominator lock: single cargo enumeration failed \
         (status {}, {build_secs:.1}s); refusing to pass without \
         harness enumeration.\nstderr tail:\n{}\nstdout tail:\n{}",
        output.status,
        tail(&stderr, 40),
        tail(&stdout, 5).chars().take(4000).collect::<String>()
    );
    let artifacts = parse_cargo_artifacts(&stdout, root, &target_dir)
        .unwrap_or_else(|e| panic!("denominator lock: {e}"));
    let packages_present: BTreeSet<&str> = artifacts.iter().map(|a| a.package.as_str()).collect();
    eprintln!(
        "denominator lock: cargo build {build_secs:.1}s, {} attributed \
         test executables, {}/{} workspace packages present; listing \
         each executable",
        artifacts.len(),
        packages_present.len(),
        WORKSPACE_PACKAGES.len()
    );
    let list_started = std::time::Instant::now();
    let mut all = BTreeSet::new();
    let mut current_package: Option<&str> = None;
    let mut package_ids = 0usize;
    let mut package_started = std::time::Instant::now();
    for (index, artifact) in artifacts.iter().enumerate() {
        if current_package != Some(artifact.package.as_str()) {
            if let Some(package) = current_package {
                eprintln!(
                    "denominator lock: package {package} done: \
                     {package_ids} identifiers, {:.1}s listing",
                    package_started.elapsed().as_secs_f64()
                );
            }
            current_package = Some(artifact.package.as_str());
            package_ids = 0;
            package_started = std::time::Instant::now();
            eprintln!(
                "denominator lock: package {} ({}/{}) listing",
                artifact.package,
                packages_present
                    .iter()
                    .position(|p| *p == artifact.package.as_str())
                    .map(|i| i + 1)
                    .unwrap_or(0),
                WORKSPACE_PACKAGES.len()
            );
        }
        eprintln!(
            "denominator lock: [{}/{}] {}|{} ({}) --list",
            index + 1,
            artifacts.len(),
            artifact.package,
            artifact.target,
            artifact.target_name
        );
        let target_started = std::time::Instant::now();
        let listed = std::process::Command::new(&artifact.executable)
            .current_dir(root)
            .arg("--list")
            .output()
            .unwrap_or_else(|e| {
                panic!(
                    "denominator lock: cannot run attributed executable \
                     {} for {}|{} ({e}); refusing to pass without \
                     harness enumeration",
                    artifact.executable.display(),
                    artifact.package,
                    artifact.target
                )
            });
        let target_secs = target_started.elapsed().as_secs_f64();
        let listed_stdout = String::from_utf8_lossy(&listed.stdout).into_owned();
        let listed_stderr = String::from_utf8_lossy(&listed.stderr).into_owned();
        assert!(
            listed.status.success(),
            "denominator lock: {}|{} executable --list failed \
             (status {}, {target_secs:.1}s).\nstderr tail:\n{}",
            artifact.package,
            artifact.target,
            listed.status,
            tail(&listed_stderr, 40)
        );
        assert!(
            listed_stderr.trim().is_empty(),
            "denominator lock: {}|{} executable --list printed to \
             stderr, which libtest listing never does; refusing \
             attribution.\nstderr tail:\n{}",
            artifact.package,
            artifact.target,
            tail(&listed_stderr, 40)
        );
        let ids = parse_executable_list(&artifact.package, &artifact.target, &listed_stdout)
            .unwrap_or_else(|e| panic!("denominator lock: {e}"));
        eprintln!(
            "denominator lock: [{}/{}] {}|{} done: {} identifiers, \
             {target_secs:.2}s",
            index + 1,
            artifacts.len(),
            artifact.package,
            artifact.target,
            ids.len()
        );
        package_ids += ids.len();
        for id in ids {
            assert!(
                all.insert(id.clone()),
                "denominator lock: duplicate harness identifier {id}"
            );
        }
    }
    if let Some(package) = current_package {
        eprintln!(
            "denominator lock: package {package} done: {package_ids} \
             identifiers, {:.1}s listing",
            package_started.elapsed().as_secs_f64()
        );
    }
    eprintln!(
        "denominator lock: listing {} executables took {:.1}s, {} \
         harness identifiers, harness sha256 {}",
        artifacts.len(),
        list_started.elapsed().as_secs_f64(),
        all.len(),
        ids_sha256(&all)
    );
    all
}

#[test]
fn denominator_lock_gate() {
    let root = workspace_root();
    let lock_path = root.join(LOCK_REL);
    let text = std::fs::read_to_string(&lock_path).unwrap_or_else(|e| {
        panic!(
            "denominator lock: lock file missing/unreadable at {} ({e}); \
             refusing to pass without a locked denominator",
            lock_path.display()
        )
    });
    let lock = parse_lock(&text);
    let mut violations = lock.violations.clone();
    violations.extend(validate_lock_ids(&lock.ids));
    violations.extend(validate_lock_header(&lock));
    assert!(
        violations.is_empty(),
        "denominator lock: invalid {LOCK_REL}:\n{}",
        violations.join("\n")
    );
    let lock_set: BTreeSet<String> = lock.ids.iter().cloned().collect();
    assert_eq!(
        lock.header_count,
        Some(lock.ids.len()),
        "denominator lock: header count {:?} != {} identifiers in {LOCK_REL}",
        lock.header_count,
        lock.ids.len()
    );
    assert_eq!(
        lock.header_sha256.as_deref(),
        Some(ids_sha256(&lock_set).as_str()),
        "denominator lock: header sha256 does not match identifier list in {LOCK_REL}"
    );
    assert_config_pins(&root, &text);
    let scan = extract_locked_ids(&root);
    assert!(
        !scan.is_empty(),
        "denominator lock: extracted zero test identifiers from locked crates"
    );
    let started = std::time::Instant::now();
    let harness = harness_ids(&root);
    let harness_secs = started.elapsed().as_secs_f64();
    assert!(
        !harness.is_empty(),
        "denominator lock: harness enumerated zero test identifiers"
    );
    let (h_missing, h_extra) = diff(&lock_set, &harness);
    // Source scan is quiet-5 only: it must equal the quiet
    // subset of the lock, never the whole-workspace set.
    let quiet = quiet_subset(&lock_set);
    let (s_missing, s_extra) = diff(&quiet, &scan);
    eprintln!(
        "denominator lock: {} locked identifiers, {} harness, {} quiet scan, \
         {} quiet subset, {}/{} workspace packages, all-targets, \
         doctests excluded, harness enumeration {harness_secs:.1}s, \
         harness sha256 {}, lock sha256 {}",
        lock_set.len(),
        harness.len(),
        scan.len(),
        quiet.len(),
        WORKSPACE_PACKAGES.len(),
        WORKSPACE_PACKAGES.len(),
        ids_sha256(&harness),
        ids_sha256(&lock_set)
    );
    assert!(
        h_missing.is_empty() && h_extra.is_empty() && s_missing.is_empty() && s_extra.is_empty(),
        "denominator lock mismatch (update {LOCK_REL} only with a named \
         identifier diff (added/removed/renamed) and non-executor \
         yellow/coordinator approval in the same reviewed change; \
         executor-only regeneration voids the rung; a red gate \
         between reviewed re-locks is an honest signal, not a \
         defect to silence):\n\
         harness missing (in lock, not in harness; removed/renamed \
         away or cfg/macro spoof): {h_missing:?}\n\
         harness extra (in harness, not in lock; added/renamed to, \
         same-line or macro-generated): {h_extra:?}\n\
         quiet scan missing (in quiet subset of lock, not in \
         quiet source scan): {s_missing:?}\n\
         quiet scan extra (in quiet source scan, not in quiet \
         subset of lock; comment/string spoof or cfg(any()) \
         marker): {s_extra:?}"
    );
}

#[test]
fn planted_renamed_removed_added_ids_are_detected() {
    let lock: BTreeSet<String> = [
        "engine-core|lib|blocks::tests::kept".to_string(),
        "engine-core|lib|blocks::tests::old_name".to_string(),
        "engine-core|lib|blocks::tests::removed".to_string(),
    ]
    .into_iter()
    .collect();
    // Rename keeps the total count unchanged; a count/floor gate
    // passes this, the identifier gate must not.
    let actual: BTreeSet<String> = [
        "engine-core|lib|blocks::tests::kept".to_string(),
        "engine-core|lib|blocks::tests::new_name".to_string(),
        "engine-core|lib|blocks::tests::added".to_string(),
    ]
    .into_iter()
    .collect();
    assert_eq!(lock.len(), actual.len());
    let (missing, extra) = diff(&lock, &actual);
    assert_eq!(
        missing,
        vec![
            "engine-core|lib|blocks::tests::old_name".to_string(),
            "engine-core|lib|blocks::tests::removed".to_string(),
        ]
    );
    assert_eq!(
        extra,
        vec![
            "engine-core|lib|blocks::tests::added".to_string(),
            "engine-core|lib|blocks::tests::new_name".to_string(),
        ]
    );
    assert_eq!(
        diff(&lock, &lock),
        (Vec::<String>::new(), Vec::<String>::new())
    );
}

#[test]
fn planted_string_and_comment_mentions_are_not_extracted() {
    // Attribute mentions in a string and a comment must not be
    // extracted; real tests, with ignore/should_panic attributes
    // and pub/async prefixes between attribute and fn, must be,
    // with inline module nesting in the test path. Braces inside
    // strings/comments must not corrupt the module stack.
    let synthetic = "let s = \"#[test] in a string }\";\n// #[test] in a comment {\nmod tests {\n    #[test]\n    #[ignore = \"declared reason\"]\n    pub async fn real_one() { assert_eq!(\"}\", \"}\"); }\n    mod inner {\n        #[test]\n        #[should_panic]\n        fn real_two() {}\n    }\n    #[test]\n    fn real_three() {}\n}\n";
    let ids = extract_ids("engine-core", "lib", "blocks", synthetic);
    assert_eq!(
        ids,
        vec![
            "engine-core|lib|blocks::tests::real_one".to_string(),
            "engine-core|lib|blocks::tests::inner::real_two".to_string(),
            "engine-core|lib|blocks::tests::real_three".to_string(),
        ]
    );
    assert!(extract_ids("engine-core", "lib", "", "").is_empty());
}

#[test]
fn planted_malformed_lock_lines_are_detected() {
    // Empty lock.
    assert!(!validate_lock_ids(&[]).is_empty());
    // Duplicate line.
    let dup = vec![
        "engine-core|lib|blocks::tests::kept".to_string(),
        "engine-core|lib|blocks::tests::kept".to_string(),
    ];
    assert!(!validate_lock_ids(&dup).is_empty());
    // Malformed lines: wrong package, bad target, empty path,
    // whitespace, missing fields.
    for bad in [
        "no-such-package|lib|tests::kept",
        "engine-core|bin|tests::kept",
        "engine-core|bin:|tests::kept",
        "engine-core|example:a/b|tests::kept",
        "engine-core|bench:|tests::kept",
        "engine-core|lib|",
        "engine-core|lib|tests::kept name",
        "engine-core|lib",
        "not-an-identifier",
    ] {
        assert!(
            !validate_lock_ids(&[bad.to_string()]).is_empty(),
            "{bad} must be rejected"
        );
    }
    // Honest sorted set passes, all target kinds included.
    let honest = vec![
        "engine-cli|bin:main|tests::kept".to_string(),
        "engine-cli|example:axes_dump|tests::kept".to_string(),
        "engine-core|lib|blocks::tests::kept".to_string(),
        "engine-verify|test:proptest_scoring|prop_x".to_string(),
        "gates-b|bench:bench_target|tests::kept".to_string(),
        "gates-b|bin:audit_claims|tests::kept".to_string(),
    ];
    assert!(validate_lock_ids(&honest).is_empty());
}

#[test]
fn planted_lock_header_mismatch_is_detected() {
    let lock = parse_lock("# count: 99\n# sha256: deadbeef\nengine-core|lib|blocks::tests::kept\n");
    assert_eq!(lock.ids.len(), 1);
    assert_ne!(lock.header_count, Some(lock.ids.len()));
    let set: BTreeSet<String> = lock.ids.iter().cloned().collect();
    assert_ne!(
        lock.header_sha256.as_deref(),
        Some(ids_sha256(&set).as_str())
    );
    assert!(!ids_sha256(&set).is_empty());
}

/// Synthetic cargo JSON artifact line for the rung8 bar3
/// attribution plants. Root is `/ws`, target dir
/// `/ws/target/mizan-denom-lock`; no product file or real
/// cargo output is mutated by any plant below. `target_test`
/// is cargo's tested-by-default flag (examples default to
/// false), `profile_test` whether this artifact is the
/// test-profile build.
fn planted_artifact_line(
    package: &str,
    kind: &str,
    name: &str,
    src_rel: &str,
    target_test: bool,
    profile_test: bool,
    executable: Option<&str>,
) -> String {
    let executable_json = match executable {
        Some(path) => format!("\"{path}\""),
        None => "null".to_string(),
    };
    format!(
        "{{\"reason\":\"compiler-artifact\",\
         \"package_id\":\"path+file:///ws/crates/{package}#0.1.0\",\
         \"manifest_path\":\"/ws/crates/{package}/Cargo.toml\",\
         \"target\":{{\"kind\":[\"{kind}\"],\"crate_types\":[\"{kind}\"],\
         \"name\":\"{name}\",\"src_path\":\"/ws/crates/{package}/{src_rel}\",\
         \"edition\":\"2021\",\"doc\":true,\"doctest\":true,\"test\":{target_test}}},\
         \"profile\":{{\"opt_level\":\"0\",\"debuginfo\":0,\
         \"debug_assertions\":true,\"overflow_checks\":true,\
         \"test\":{profile_test}}},\"features\":[],\"filenames\":[],\
         \"executable\":{executable_json},\"fresh\":true}}"
    )
}

fn planted_artifact_executable(name: &str) -> String {
    format!("/ws/target/mizan-denom-lock/debug/deps/{name}-0123456789abcdef")
}

/// Honest synthetic single-invocation output: one lib test
/// harness per workspace package (18/18), every target form
/// for engine-cli, plus the artifact shapes that must be
/// skipped (normal bin and rlib with profile.test=false, a
/// dependency artifact) and the recognised non-artifact
/// reasons.
fn planted_honest_artifact_lines() -> Vec<String> {
    let mut lines = vec![
        "{\"reason\":\"compiler-message\",\"message\":{\"rendered\":\"warning\"}}".to_string(),
        "{\"reason\":\"build-script-executed\",\"package_id\":\"registry+https://example.invalid#dep@1.0.0\"}"
            .to_string(),
    ];
    for package in WORKSPACE_PACKAGES {
        let name = package.replace('-', "_");
        lines.push(planted_artifact_line(
            package,
            "lib",
            &name,
            "src/lib.rs",
            true,
            true,
            Some(&planted_artifact_executable(&name)),
        ));
    }
    // Example/bench carry target.test=false, the real cargo
    // shape under `--all-targets` (examples default to
    // tested-by-default=false); profile.test=true with an
    // executable is their harness and must attribute to
    // `example:<stem>`/`bench:<stem>`, not fail or skip.
    for (kind, name, src_rel, target_test) in [
        ("bin", "symbol-engine", "src/main.rs", true),
        ("bin", "tool", "src/bin/tool.rs", true),
        ("test", "it", "tests/it.rs", true),
        ("example", "demo", "examples/demo.rs", false),
        ("bench", "bench_target", "benches/bench_target.rs", false),
    ] {
        lines.push(planted_artifact_line(
            "engine-cli",
            kind,
            name,
            src_rel,
            target_test,
            true,
            Some(&planted_artifact_executable(name)),
        ));
    }
    // Skipped shapes: normal bin and lib rlib of a workspace
    // package (profile.test=false), and a dependency lib.
    lines.push(planted_artifact_line(
        "engine-cli",
        "bin",
        "symbol-engine",
        "src/main.rs",
        true,
        false,
        Some("/ws/target/mizan-denom-lock/debug/symbol-engine"),
    ));
    lines.push(planted_artifact_line(
        "engine-core",
        "lib",
        "engine_core",
        "src/lib.rs",
        true,
        false,
        None,
    ));
    lines.push(
        "{\"reason\":\"compiler-artifact\",\
         \"package_id\":\"registry+https://example.invalid#proptest@1.0.0\",\
         \"manifest_path\":\"/home/x/.cargo/registry/src/proptest/Cargo.toml\",\
         \"target\":{\"kind\":[\"lib\"],\"name\":\"proptest\",\
         \"src_path\":\"/home/x/.cargo/registry/src/proptest/src/lib.rs\",\
         \"test\":true},\"profile\":{\"test\":false},\
         \"executable\":null,\"fresh\":true}"
            .to_string(),
    );
    lines.push("{\"reason\":\"build-finished\",\"success\":true}".to_string());
    lines
}

/// Rung8 bar3 plants for the artifact attribution parser:
/// dropped, invented, and duplicate attribution must each
/// fail naming the package/target, and the honest shape
/// must attribute exactly the expected forms. Called from
/// the existing planted harness test so the locked
/// denominator identifier set itself does not drift.
fn assert_planted_artifact_attribution() {
    let root = Path::new("/ws");
    let target_dir = Path::new("/ws/target/mizan-denom-lock");
    let honest = planted_honest_artifact_lines();
    let artifacts = parse_cargo_artifacts(&honest.join("\n"), root, target_dir)
        .expect("honest synthetic cargo artifacts attribute");
    assert_eq!(artifacts.len(), WORKSPACE_PACKAGES.len() + 5);
    let forms: BTreeSet<String> = artifacts
        .iter()
        .map(|a| format!("{}|{}", a.package, a.target))
        .collect();
    for package in WORKSPACE_PACKAGES {
        assert!(forms.contains(&format!("{package}|lib")), "{forms:?}");
    }
    for form in [
        "engine-cli|bin:main",
        "engine-cli|bin:tool",
        "engine-cli|test:it",
        "engine-cli|example:demo",
        "engine-cli|bench:bench_target",
    ] {
        assert!(forms.contains(form), "{forms:?}");
    }
    let expect_err = |lines: &[String], needle: &str| {
        let result = parse_cargo_artifacts(&lines.join("\n"), root, target_dir);
        assert!(
            result.as_ref().is_err_and(|e| e.contains(needle)),
            "plant must fail naming {needle:?}: {result:?}"
        );
    };
    // Exact coordinator-rerun shape (2026-12-28, cargo JSON
    // line 230): example artifact with profile.test=true,
    // target.test=false, executable present must attribute
    // to `example:<stem>` as the old enumeration listed it,
    // and a bench of the same shape to `bench:<stem>`;
    // neither may fail loud nor be silently skipped.
    let mut exact_shape = honest.clone();
    exact_shape.push(planted_artifact_line(
        "engine-complexity",
        "example",
        "shortcut_gate_measure",
        "examples/shortcut_gate_measure.rs",
        false,
        true,
        Some(&planted_artifact_executable("shortcut_gate_measure")),
    ));
    // Its normal-profile twin (profile.test=false) is the
    // only example shape skipped, and must not collide with
    // the harness attribution above.
    exact_shape.push(planted_artifact_line(
        "engine-complexity",
        "example",
        "shortcut_gate_measure",
        "examples/shortcut_gate_measure.rs",
        false,
        false,
        Some("/ws/target/mizan-denom-lock/debug/examples/shortcut_gate_measure"),
    ));
    exact_shape.push(planted_artifact_line(
        "engine-core",
        "bench",
        "measure_bench",
        "benches/measure_bench.rs",
        false,
        true,
        Some(&planted_artifact_executable("measure_bench")),
    ));
    let exact_artifacts = parse_cargo_artifacts(&exact_shape.join("\n"), root, target_dir)
        .expect("example/bench target.test=false artifacts attribute");
    assert_eq!(exact_artifacts.len(), artifacts.len() + 2);
    let exact_forms: BTreeSet<String> = exact_artifacts
        .iter()
        .map(|a| format!("{}|{}", a.package, a.target))
        .collect();
    for form in [
        "engine-complexity|example:shortcut_gate_measure",
        "engine-core|bench:measure_bench",
    ] {
        assert!(exact_forms.contains(form), "{exact_forms:?}");
    }
    // Inconsistent lib/bin/test: target.test=false there is a
    // manifest opt-out against the locked denominator and
    // stays fail-loud, naming the kind, never attributed or
    // skipped.
    for (kind, name, src_rel) in [
        ("lib", "engine_core", "src/lib.rs"),
        ("bin", "opted_out", "src/bin/opted_out.rs"),
        ("test", "opted_out", "tests/opted_out.rs"),
    ] {
        let mut inconsistent = honest.clone();
        inconsistent.push(planted_artifact_line(
            "engine-core",
            kind,
            name,
            src_rel,
            false,
            true,
            Some(&planted_artifact_executable(&format!("{name}_opted_out"))),
        ));
        expect_err(
            &inconsistent,
            &format!("target.test=false for kind {kind:?}"),
        );
    }
    // The example/bench exception needs the executable:
    // profile.test=true + target.test=false without one is
    // still dropped attribution, never a silent skip.
    let mut example_no_executable = honest.clone();
    example_no_executable.push(planted_artifact_line(
        "engine-complexity",
        "example",
        "ghost_measure",
        "examples/ghost_measure.rs",
        false,
        true,
        None,
    ));
    expect_err(&example_no_executable, "without executable");
    // Dropped: one workspace package's only artifact removed.
    let dropped: Vec<String> = honest
        .iter()
        .filter(|line| !line.contains("crates/mizan-runner-core/"))
        .cloned()
        .collect();
    expect_err(&dropped, "mizan-runner-core");
    // Dropped: profile.test=true artifact without executable.
    let mut no_executable = honest.clone();
    no_executable.push(planted_artifact_line(
        "engine-core",
        "test",
        "ghost",
        "tests/ghost.rs",
        true,
        true,
        None,
    ));
    expect_err(&no_executable, "without executable");
    // Invented: test artifact for a non-workspace package.
    let mut invented_package = honest.clone();
    invented_package.push(planted_artifact_line(
        "evil-crate",
        "lib",
        "evil_crate",
        "src/lib.rs",
        true,
        true,
        Some(&planted_artifact_executable("evil_crate")),
    ));
    expect_err(&invented_package, "evil-crate");
    // Invented: unrecognised target kind in a workspace package.
    let mut invented_kind = honest.clone();
    invented_kind.push(planted_artifact_line(
        "engine-core",
        "fuzz",
        "fuzz_target",
        "tests/fuzz_target.rs",
        true,
        true,
        Some(&planted_artifact_executable("fuzz_target")),
    ));
    expect_err(&invented_kind, "fuzz");
    // Invented layout: nested src/bin/<stem>/main.rs.
    let mut nested_bin = honest.clone();
    nested_bin.push(planted_artifact_line(
        "engine-cli",
        "bin",
        "nested",
        "src/bin/nested/main.rs",
        true,
        true,
        Some(&planted_artifact_executable("nested")),
    ));
    expect_err(&nested_bin, "nested/main.rs");
    // Duplicate attribution: same package|target, second
    // executable; must fail, never silently deduplicate.
    let mut duplicate_attribution = honest.clone();
    duplicate_attribution.push(planted_artifact_line(
        "engine-core",
        "lib",
        "engine_core",
        "src/lib.rs",
        true,
        true,
        Some("/ws/target/mizan-denom-lock/debug/deps/engine_core-fedcba9876543210"),
    ));
    expect_err(
        &duplicate_attribution,
        "duplicate attribution engine-core|lib",
    );
    // Duplicate executable under a different attribution.
    let mut duplicate_executable = honest.clone();
    duplicate_executable.push(planted_artifact_line(
        "engine-core",
        "test",
        "extra",
        "tests/extra.rs",
        true,
        true,
        Some(&planted_artifact_executable("engine_core")),
    ));
    expect_err(&duplicate_executable, "duplicate executable");
    // Executable outside the separate target dir.
    let mut outside = honest.clone();
    outside.push(planted_artifact_line(
        "engine-core",
        "test",
        "extra",
        "tests/extra.rs",
        true,
        true,
        Some("/tmp/evil"),
    ));
    expect_err(&outside, "is not inside the separate target dir");
    // Path traversal out of the target dir is not inside it.
    let mut traversal = honest.clone();
    traversal.push(planted_artifact_line(
        "engine-core",
        "test",
        "extra",
        "tests/extra.rs",
        true,
        true,
        Some("/ws/target/mizan-denom-lock/../evil"),
    ));
    expect_err(&traversal, "is not inside the separate target dir");
    // package_id naming a different package than the manifest.
    let mut id_mismatch = honest.clone();
    id_mismatch.push(
        planted_artifact_line(
            "engine-core",
            "test",
            "extra",
            "tests/extra.rs",
            true,
            true,
            Some(&planted_artifact_executable("extra")),
        )
        .replace("crates/engine-core#0.1.0", "crates/engine-core#other@0.1.0"),
    );
    expect_err(&id_mismatch, "package_id");
    // Malformed JSON, unknown reason, duplicate JSON key,
    // and a failed build-finished each fail loud.
    for (line, needle) in [
        ("{".to_string(), "cargo JSON line"),
        (
            "{\"reason\":\"surprise\"}".to_string(),
            "unrecognised cargo JSON reason",
        ),
        (
            "{\"reason\":\"build-finished\",\"reason\":\"build-finished\",\"success\":true}"
                .to_string(),
            "duplicate JSON object key",
        ),
        (
            "{\"reason\":\"build-finished\",\"success\":false}".to_string(),
            "success=false",
        ),
        (
            "{\"reason\":\"compiler-artifact\",\"package_id\":1}".to_string(),
            "package_id",
        ),
    ] {
        let mut lines = honest.clone();
        lines.push(line);
        expect_err(&lines, needle);
    }
    // Per-executable --list: bench lines validated, no
    // identifier; zero-test target yields zero identifiers;
    // summary mismatch and a second section fail loud.
    let bench_ids = parse_executable_list(
        "engine-cli",
        "bench:bench_target",
        "bench_test: test\nbench_entry: bench\n\n1 test, 1 benchmark\n",
    )
    .expect("honest bench executable list parses");
    assert_eq!(
        bench_ids,
        ["engine-cli|bench:bench_target|bench_test".to_string()]
            .into_iter()
            .collect::<BTreeSet<_>>()
    );
    assert!(
        parse_executable_list("engine-cli", "bin:tool", "\n0 tests, 0 benchmarks\n")
            .expect("zero-test executable list parses")
            .is_empty()
    );
    for stdout in [
        "a: test\n\n2 tests, 0 benchmarks\n",
        "a: test\n\n1 test, 0 benchmarks\nb: test\n\n1 test, 0 benchmarks\n",
        "a: test\n",
        "",
    ] {
        assert!(
            parse_executable_list("engine-cli", "lib", stdout).is_err(),
            "must reject executable list: {stdout:?}"
        );
    }
}

#[test]
fn planted_harness_list_sections_are_parsed_and_spoofs_named() {
    let stdout = "blocks::tests::kept: test\nblocks::tests::gone: test\n\n2 tests, 0 benchmarks\n\nprop_x: test\n\n1 test, 0 benchmarks\n";
    let stderr = "   Compiling engine-core v0.1.0\n     Running unittests src/lib.rs (target/debug/deps/engine_core-abc)\n     Running tests/prop.rs (target/debug/deps/prop-def)\n";
    let ids =
        parse_harness_list("engine-core", stdout, stderr).expect("honest harness output parses");
    assert_eq!(
        ids,
        [
            "engine-core|lib|blocks::tests::gone".to_string(),
            "engine-core|lib|blocks::tests::kept".to_string(),
            "engine-core|test:prop|prop_x".to_string(),
        ]
        .into_iter()
        .collect::<BTreeSet<_>>()
    );
    // cfg(any())/spoof shape: lock carries an identifier the
    // harness never lists; diff names it missing. Same-line /
    // macro shape: harness lists one the lock lacks; named
    // extra. Count-preserving swap is caught the same way.
    let lock: BTreeSet<String> = [
        "engine-core|lib|blocks::tests::kept".to_string(),
        "engine-core|lib|blocks::tests::spoofed".to_string(),
    ]
    .into_iter()
    .collect();
    let (missing, extra) = diff(&lock, &ids);
    assert_eq!(
        missing,
        vec!["engine-core|lib|blocks::tests::spoofed".to_string()]
    );
    assert_eq!(
        extra,
        vec![
            "engine-core|lib|blocks::tests::gone".to_string(),
            "engine-core|test:prop|prop_x".to_string(),
        ]
    );
    // Malformed harness output fails, never silently passes:
    // section/Running count mismatch, summary count mismatch,
    // unknown target kind, no Running sections, duplicate id.
    for (out, err) in [
        ("a: test\n\n1 test, 0 benchmarks\n", ""),
        (
            "a: test\n\n2 tests, 0 benchmarks\n",
            "     Running unittests src/lib.rs (x)\n",
        ),
        (
            "a: test\n\n1 test, 0 benchmarks\n",
            "     Running fuzz/f.rs (x)\n",
        ),
        (
            "a: test\na: test\n\n2 tests, 0 benchmarks\n",
            "     Running unittests src/lib.rs (x)\n",
        ),
        (
            "a: test\n\n1 test, 0 benchmarks\nb: test\n\n1 test, 0 benchmarks\n",
            "     Running unittests src/lib.rs (x)\n",
        ),
        // Singular/plural mismatch (red2 H11 inverse).
        (
            "a: test\n\n1 tests, 0 benchmarks\n",
            "     Running unittests src/lib.rs (x)\n",
        ),
        // Duplicate Running target sections.
        (
            "a: test\n\n1 test, 0 benchmarks\nb: test\n\n1 test, 0 benchmarks\n",
            "     Running unittests src/lib.rs (x)\n     Running unittests src/lib.rs (y)\n",
        ),
    ] {
        assert!(
            parse_harness_list("engine-core", out, err).is_err(),
            "must reject: {out:?} / {err:?}"
        );
    }
    assert_planted_artifact_attribution();
}

#[test]
fn planted_padded_ids_and_duplicate_headers_are_rejected() {
    let padded = parse_lock("# count: 1\n# sha256: abc\n  engine-core|lib|blocks::tests::kept\n");
    assert!(
        padded.violations.iter().any(|v| v.contains("padded")),
        "{:?}",
        padded.violations
    );
    let trailing = parse_lock("# count: 1\nengine-core|lib|blocks::tests::kept \n");
    assert!(!trailing.violations.is_empty());
    let dup_count = parse_lock("# count: 1\n# count: 1\nengine-core|lib|blocks::tests::kept\n");
    assert!(
        dup_count
            .violations
            .iter()
            .any(|v| v.contains("duplicate # count:")),
        "{:?}",
        dup_count.violations
    );
    let dup_sha = parse_lock("# sha256: a\n# sha256: b\nengine-core|lib|blocks::tests::kept\n");
    assert!(!dup_sha.violations.is_empty());
    let honest = parse_lock("# count: 1\n# sha256: abc\nengine-core|lib|blocks::tests::kept\n");
    assert!(honest.violations.is_empty(), "{:?}", honest.violations);
}

/// Synthetic honest pin header + observations for the
/// section-5 config plants: dummy manifest bytes hash-pinned,
/// every pinned-absent label absent. No product file is
/// mutated by any plant below.
fn synthetic_pins() -> (String, Vec<ConfigPin>, Vec<(String, Observed)>) {
    let dummy_hash = sha256_hex(b"[package]\nname = \"quiet\"\n");
    let mut header = String::from("# config-pin v2\n");
    for (label, is_manifest) in expected_config_pins() {
        if is_manifest {
            header.push_str(&format!("# config-pin: {label} sha256:{dummy_hash}\n"));
        } else {
            header.push_str(&format!("# config-pin: {label} absent\n"));
        }
    }
    let (pins, violations) = parse_config_pins(&header);
    assert!(violations.is_empty(), "{violations:?}");
    assert_eq!(pins.len(), 84);
    let observed = pins
        .iter()
        .map(|pin| {
            let state = match pin.kind {
                PinKind::Sha256(_) => Observed::Regular(dummy_hash.clone()),
                PinKind::Absent => Observed::Absent,
            };
            (pin.label.clone(), state)
        })
        .collect();
    (header, pins, observed)
}

#[test]
fn planted_config_pin_changes_are_rejected() {
    let (header, pins, observed) = synthetic_pins();
    // Honest pinned tree passes.
    assert!(verify_config_pins(&pins, &observed, &[]).is_empty());
    let with_state = |label: &str, state: Observed| {
        let mut obs = observed.clone();
        for entry in obs.iter_mut() {
            if entry.0 == label {
                entry.1 = state.clone();
            }
        }
        verify_config_pins(&pins, &obs, &[])
    };
    let base = "[package]\nname = \"quiet\"\n";
    // (a) comment-only append, (b) A9 members + workspace
    // dependency path redirect, (c) A8 escaped harness key,
    // (d) A13 escaped build key, (e) A2-A7 dotted/quoted
    // target forms: every one edits pinned manifest bytes, so
    // the raw-byte hash flips regardless of spelling, even
    // where harness == scan == lock would still hold.
    for (label, mutated) in [
        ("Cargo.toml", format!("{base}# comment only\n")),
        // Comment-only change to a non-quiet manifest and a
        // one-byte Cargo.lock change flip by pin even where
        // the identifier set is unchanged (rung4 section 8.3).
        (
            "crates/engine-complexity/Cargo.toml",
            format!("{base}# comment only\n"),
        ),
        ("Cargo.lock", format!("{base} ")),
        (
            "Cargo.toml",
            format!(
                "{base}[workspace]\nmembers = [\"crates/fake\"]\n[workspace.dependencies]\nengine-core = {{ path = \"crates/fake\" }}\n"
            ),
        ),
        (
            "crates/engine-core/Cargo.toml",
            format!("{base}[[test]]\nname = \"x\"\n\"\\u0068arness\" = false\n"),
        ),
        (
            "crates/engine-core/Cargo.toml",
            format!("{base}[package]\n\"\\u0062uild\" = \"gen.rs\"\n"),
        ),
        (
            "crates/engine-core/Cargo.toml",
            format!("{base}bin.harness = false\n"),
        ),
        (
            "crates/engine-core/Cargo.toml",
            format!("{base}\"bench\".harness = false\n"),
        ),
        (
            "crates/engine-core/Cargo.toml",
            format!("{base}example.harness = false\n"),
        ),
        (
            "crates/engine-core/Cargo.toml",
            format!("{base}'test'.harness = false\n"),
        ),
        (
            "crates/engine-core/Cargo.toml",
            format!("{base}lib.harness = false\n"),
        ),
        (
            "crates/engine-core/Cargo.toml",
            format!("{base}[lib]\nharness = false\n"),
        ),
    ] {
        let v = with_state(
            label,
            Observed::Regular(sha256_hex(mutated.as_bytes())),
        );
        assert!(
            v.iter().any(|m| m.contains(label)),
            "plant must flip naming {label}: {mutated:?} -> {v:?}"
        );
    }
    // (f) quiet manifest deleted; (j) manifest replaced by a
    // symlink to identical bytes.
    for label in ["Cargo.toml", "crates/engine-verify/Cargo.toml"] {
        for state in [
            Observed::Absent,
            Observed::NonRegularPresent,
            // IO error is loud for a manifest pin too, never
            // absent (repair 2026-12-28, blind refutation).
            Observed::IoError("permission denied".to_string()),
        ] {
            assert!(with_state(label, state).iter().any(|m| m.contains(label)));
        }
    }
    // (g) .cargo/config.toml added at workspace root and in a
    // non-quiet crate, then the full 42-candidate set, every
    // build.rs (18), and every rust-toolchain candidate (4),
    // one at a time: 64 pinned-absent labels in total.
    let absent_labels: Vec<String> = expected_config_pins()
        .into_iter()
        .filter(|(_, is_manifest)| !is_manifest)
        .map(|(label, _)| label)
        .collect();
    assert_eq!(absent_labels.len(), 64);
    for label in &absent_labels {
        for state in [
            Observed::Regular(sha256_hex(b"[build]\n")),
            Observed::NonRegularPresent,
            // IO error on a pinned-absent path is loud,
            // never observed absent (blind refutation).
            Observed::IoError("permission denied".to_string()),
        ] {
            let v = with_state(label, state);
            assert!(
                v.iter().any(|m| m.contains(label.as_str())),
                "present pinned-absent {label} must flip: {v:?}"
            );
        }
    }
    // (h) extra non-config-named file inside a searched
    // .cargo/ directory.
    let v = verify_config_pins(&pins, &observed, &[".cargo/extra.txt".to_string()]);
    assert!(v.iter().any(|m| m.contains(".cargo/extra.txt")), "{v:?}");
    // (i) pin line missing, duplicated, extra-labelled, or
    // hash corrupted: parse flips naming the label/line.
    let missing = header.replacen("# config-pin: .cargo/config absent\n", "", 1);
    assert!(!parse_config_pins(&missing).1.is_empty());
    let duplicated = format!("{header}# config-pin: .cargo/config absent\n");
    assert!(!parse_config_pins(&duplicated).1.is_empty());
    let extra = format!("{header}# config-pin: crates/evil/Cargo.toml absent\n");
    assert!(!parse_config_pins(&extra).1.is_empty());
    let corrupted = header.replacen("sha256:", "sha256:zz", 1);
    let v = parse_config_pins(&corrupted).1;
    assert!(v.iter().any(|m| m.contains("Cargo.toml")), "{v:?}");
    let no_block = "# count: 152\nengine-core|lib|blocks::tests::kept\n";
    assert!(!parse_config_pins(no_block).1.is_empty());
    // IO classification (repair 2026-12-28, blind): only
    // NotFound is absence; read_dir/entry errors in a
    // searched .cargo/ directory are loud violations.
    assert_eq!(
        metadata_error_observed(std::io::ErrorKind::NotFound, "gone".to_string()),
        Observed::Absent
    );
    assert_ne!(
        metadata_error_observed(std::io::ErrorKind::PermissionDenied, "denied".to_string()),
        Observed::Absent
    );
    let (extras, v) = cargo_entry_outcomes(
        ".cargo",
        [
            Ok("config".to_string()),
            Ok("extra.txt".to_string()),
            Err("entry: denied".to_string()),
        ]
        .into_iter(),
    );
    assert_eq!(extras, vec![".cargo/extra.txt".to_string()]);
    assert_eq!(v.len(), 1);
    let (extras, v) =
        cargo_entry_outcomes(".cargo", [Err("read_dir: denied".to_string())].into_iter());
    assert!(extras.is_empty());
    assert_eq!(v.len(), 1);
}

/// Double-capture consistency (yellow LOCK.md section 4): a
/// snapshot is usable only when two back-to-back captures
/// agree on the identifier set and the source fingerprint.
/// A torn snapshot is discarded and recaptured, never
/// averaged, merged, or partially used.
fn snapshot_consistent(
    first_ids: &BTreeSet<String>,
    second_ids: &BTreeSet<String>,
    first_f_src: &str,
    second_f_src: &str,
) -> bool {
    first_ids == second_ids && first_f_src == second_f_src
}

#[test]
fn planted_all_targets_sections_are_parsed_with_path_naming() {
    // Lib + main-bin + src/bin + integration-test + example +
    // bench sections in one package list (rung4 section 8.2).
    // Bench `: bench` lines produce no identifiers, but the
    // summary bench count is verified; a `#[test]` inside the
    // bench target does get an identifier.
    let stdout = "\
lib_test: test\n\n1 test, 0 benchmarks\n\
main_test: test\n\n1 test, 0 benchmarks\n\
bin_test: test\n\n1 test, 0 benchmarks\n\
it_test: test\n\n1 test, 0 benchmarks\n\
example_test: test\n\n1 test, 0 benchmarks\n\
bench_test: test\nbench_entry: bench\n\n1 test, 1 benchmark\n";
    let stderr = "\
     Running unittests src/lib.rs (x)\n\
     Running unittests src/main.rs (x)\n\
     Running unittests src/bin/tool.rs (x)\n\
     Running tests/it.rs (x)\n\
     Running examples/demo.rs (x)\n\
     Running benches/bench_target.rs (x)\n";
    let ids = parse_harness_list("engine-cli", stdout, stderr)
        .expect("honest all-targets harness output parses");
    assert_eq!(
        ids,
        [
            "engine-cli|bench:bench_target|bench_test".to_string(),
            "engine-cli|bin:main|main_test".to_string(),
            "engine-cli|bin:tool|bin_test".to_string(),
            "engine-cli|example:demo|example_test".to_string(),
            "engine-cli|lib|lib_test".to_string(),
            "engine-cli|test:it|it_test".to_string(),
        ]
        .into_iter()
        .collect::<BTreeSet<_>>()
    );
    // Unknown Running form, duplicate target, summary bench
    // count mismatch, and a trailing section without summary
    // each fail loudly naming the package/form.
    for (out, err) in [
        (
            "a: test\n\n1 test, 0 benchmarks\n",
            "     Running fuzz/f.rs (x)\n",
        ),
        (
            "a: test\n\n1 test, 0 benchmarks\nb: test\n\n1 test, 0 benchmarks\n",
            "     Running unittests examples/demo.rs (x)\n     Running unittests examples/demo.rs (y)\n",
        ),
        (
            "a: test\nb: bench\n\n1 test, 0 benchmarks\n",
            "     Running benches/bench_target.rs (x)\n",
        ),
        ("a: test\n", "     Running unittests src/main.rs (x)\n"),
        (
            "a: test\n\n1 test, 0 benchmarks\n",
            "     Running unittests src/bin/nested/tool.rs (x)\n",
        ),
    ] {
        let result = parse_harness_list("engine-cli", out, err);
        assert!(
            result.is_err(),
            "must reject: {out:?} / {err:?} -> {result:?}"
        );
    }
}

#[test]
fn planted_quiet_removal_and_torn_snapshot_are_detected() {
    // Removing one quiet identifier from the lock flips the
    // quiet-subset header check even when the remaining lock
    // is otherwise internally consistent (rung4 section 8.1):
    // the header still describes the pre-removal subset.
    let quiet_id = "engine-core|lib|blocks::tests::kept".to_string();
    let other_id = "engine-cli|bin:main|tests::kept".to_string();
    let full: BTreeSet<String> = [quiet_id.clone(), other_id.clone()].into_iter().collect();
    let quiet = quiet_subset(&full);
    assert_eq!(quiet.len(), 1);
    let mut package_counts: Vec<(String, usize)> = WORKSPACE_PACKAGES
        .iter()
        .map(|package| (package.to_string(), 0))
        .collect();
    for entry in package_counts.iter_mut() {
        if entry.0 == "engine-cli" {
            entry.1 = 1;
        }
    }
    let torn_lock = LockFile {
        header_count: Some(1),
        header_sha256: None,
        quiet_count: Some(quiet.len()),
        quiet_sha256: Some(ids_sha256(&quiet)),
        package_counts,
        ids: vec![other_id.clone()],
        violations: Vec::new(),
    };
    let violations = validate_lock_header(&torn_lock);
    assert!(
        violations.iter().any(|v| v.contains("quiet")),
        "quiet removal must flip naming the quiet subset: {violations:?}"
    );
    // Honest header for the same remaining lock passes the
    // header check (the diff against harness/scan is what
    // then names the removed identifier itself).
    let (missing, extra) = diff(&full, &torn_lock.ids.iter().cloned().collect());
    assert_eq!(missing, vec![quiet_id]);
    assert!(extra.is_empty());
    // Torn snapshot: differing identifier sets or differing
    // source fingerprints between the two captures discard
    // the snapshot; only identical captures are usable.
    let a: BTreeSet<String> = ["engine-core|lib|a".to_string()].into_iter().collect();
    let b: BTreeSet<String> = ["engine-core|lib|b".to_string()].into_iter().collect();
    assert!(snapshot_consistent(&a, &a, "f-src", "f-src"));
    assert!(!snapshot_consistent(&a, &b, "f-src", "f-src"));
    assert!(!snapshot_consistent(&a, &a, "f-src", "f-src-moved"));
    assert!(!snapshot_consistent(&a, &b, "f-src", "f-src-moved"));
}
