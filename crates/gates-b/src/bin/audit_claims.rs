//! Rust conversion of tools/audit_claims.py (398 lines), including
//! the manifest walk it imports from publish_corrections.py
//! (`manifest_paths` / `read_manifest`).  Same CLI, exit codes and
//! output text; see REPORT.md for differential evidence and limits.
//! Std-only.

use gates_b::argparse::{parse, OptSpec, ParseOutcome, Spec};
use gates_b::decls::strip_lean_comments_audit;
use gates_b::json::{dumps, parse as json_parse, Value};
use gates_b::pytext::{
    flat_ws, os_error_str, py_join, py_parent, py_suffix, splitlines, strip, take_chars,
};
use gates_b::regex::{Flags, Regex};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

/// Declared `#[test]` marker lines (silent-green rung3,
/// 2026-12-28, yellow LOCK.md section 3): exactly the number
/// of lines where trim(line) == "#[test]". This is explicitly
/// NOT a test count and not an upper or lower bound on one in
/// either direction; phantom-error-versus-real-tests is
/// withdrawn as a claim, not asserted as 0. The attribute/
/// cfg/string-strip parsing of rung2 was the killed textual
/// root and is removed from the counting path.
///
/// Named residuals, not claimed exhaustive. Counted marker
/// lines that may not be real tests: same-line attributes
/// (a cfg(any()) attribute sharing a line with another
/// attribute or with the fn, above or below the marker,
/// C1-C4); marker nested in a fn body (C5); inner
/// #![cfg(any())] crate (C6); cfg(any()) on an enclosing
/// fn/module/impl (C7 and module form); exact marker line
/// inside a block comment or raw string; marker inside a
/// macro_rules! definition body. Real tests this count may
/// miss: marker and fn on one line; same-line attribute
/// forms where the marker itself shares the line;
/// cfg_attr-generated tests; macro-generated tests (e.g.
/// proptest!); path/argument attributes (e.g. tokio::test);
/// a marker split across lines. Unicode/line-ending
/// residuals (repair 2026-12-28, red): trim is Rust Unicode
/// whitespace, so a marker line wrapped in NBSP (U+00A0),
/// ideographic space (U+3000), ogham space mark (U+1680),
/// or narrow NBSP (U+202F) is counted although rustc does
/// not accept those characters as whitespace around an
/// attribute (counted, not a real test). Conversely a real
/// marker prefixed with BOM (U+FEFF), LRM (U+200E), or RLM
/// (U+200F), all rustc-valid before an attribute, is missed
/// because trim does not strip them, and a marker separated
/// by CR-only line endings is missed because lines() splits
/// on LF/CRLF only.
fn count_declared_test_marker_lines(text: &str) -> usize {
    text.lines().filter(|line| line.trim() == "#[test]").count()
}

// ------------------------------------------------------------- patterns
fn current_facing() -> Vec<Regex> {
    [
        r"^README\.md$",
        r"^ARCHITECTURE\.md$",
        r"^ROADMAP\.md$",
        r"^CONTRIBUTING\.md$",
        r"^SECURITY\.md$",
        r"^Cargo\.toml$",
        r"^crates/[^/]+/(README\.md|Cargo\.toml)$",
        r"^crates/[^/]+/src/(lib|main)\.rs$",
        r"^docs/[^/]+\.md$",
        r"^proof-map/README\.md$",
        r"^lean/INDEX\.md$",
        r"^tools/code_atlas\.py$",
    ]
    .iter()
    .map(|p| Regex::new(p))
    .collect()
}

const HISTORICAL_PREFIXES: [&str; 2] = ["research/", "runs/"];

fn stale_patterns() -> Vec<(&'static str, Regex)> {
    vec![
        (
            "sole-external-crate",
            Regex::with_flags(r"sole external crate", Flags::I),
        ),
        (
            "sole-external-dependency",
            Regex::with_flags(r"sole external dependency", Flags::I),
        ),
        (
            "only-external-crate-without-direct",
            Regex::with_flags(r"only external (crate|dependency)", Flags::I),
        ),
        (
            "sole-external-dependency-ar",
            Regex::new("الاعتماد الخارجي الوحيد"),
        ),
        (
            "proptest-version-as-requirement",
            Regex::with_flags(r"proptest 1\.12\.0 \(MIT OR Apache-2\.0", Flags::I),
        ),
        (
            "cargo-lock-pinned-claim",
            Regex::with_flags(
                r"(?:exact|resolved) version (?:# |//! )?pinned in (?:the )?(?:workspace )?`?Cargo\.lock",
                Flags::I,
            ),
        ),
        (
            "dual-licensed-mizan",
            Regex::with_flags(r"dual-licensed MIT OR Apache-2\.0", Flags::I),
        ),
        (
            "mizan-mit-or-apache",
            Regex::with_flags(r"Mizan[^.\n]{0,60}\bMIT OR Apache-2\.0\b", Flags::I),
        ),
    ]
}

const STALE_EXEMPT: [&str; 4] = [
    "crates/mizan-publish-tools/tests/ported_publish_corrections.rs",
    "crates/gates-b/src/bin/audit_claims.rs",
    "crates/mizan-publish-tools/src/audit.rs",
    "crates/mizan-publish-tools/src/publish.rs",
];

fn absolute_patterns() -> Vec<(&'static str, Regex, Regex)> {
    vec![
        (
            "proves-general-intelligence",
            Regex::with_flags(r"prov(e|es|en)[^.\n]{0,40}general intelligence", Flags::I),
            Regex::with_flags(
                r"not|never|no |unproven|does not|cannot|refuted|goal",
                Flags::I,
            ),
        ),
        (
            "measures-general-intelligence-unqualified",
            Regex::with_flags(r"measures general intelligence", Flags::I),
            Regex::with_flags(
                r"not|never|goal|whether|earned|unproven|capabilit|would require|no superiority",
                Flags::I,
            ),
        ),
        (
            "ready-downloads",
            Regex::with_flags(
                r"(download|ready)[^.\n]{0,40}(binar|archive|package)s?[^.\n]{0,20}(available|published|ready)",
                Flags::I,
            ),
            Regex::with_flags(r"not|no |never|until|goal|when", Flags::I),
        ),
        (
            "implemented-3d-blender",
            Regex::with_flags(
                r"(3D|Blender|image)[^.\n]{0,40}(implemented|supported|track is|measurement track)",
                Flags::I,
            ),
            Regex::with_flags(
                r"not|future|goal|design|kernel|adapter|unimplemented|no ",
                Flags::I,
            ),
        ),
        (
            "validated-thinking-similarity",
            Regex::with_flags(
                r"thinking[- ]similarity[^.\n]{0,40}(validated|proven|measures internal)",
                Flags::I,
            ),
            Regex::with_flags(r"not|never|unvalidated|untested|observable", Flags::I),
        ),
        (
            "contamination-proof",
            Regex::with_flags(
                r"contamination[- ]proof|first and only|only benchmark",
                Flags::I,
            ),
            Regex::with_flags(r"not|never|no claim|avoid", Flags::I),
        ),
    ]
}

fn line_count(text: &str) -> usize {
    if text.is_empty() {
        0
    } else {
        text.matches('\n').count() + usize::from(!text.ends_with('\n'))
    }
}

// ---------------------------------------------------------------- facts
struct Facts {
    value: Value,
    crates: usize,
    rust_files: usize,
    rust_lines: usize,
    rust_functions: usize,
    rust_declared_test_marker_lines: usize,
    lean_files: usize,
    lean_lines: usize,
    lean_theorems: usize,
    lean_print_axioms: usize,
    proof_cards: usize,
    direct_external: Vec<(String, String)>,
    lockfile_packages: usize,
    licence_apache_2_only: bool,
}

fn compute_facts(contents: &[(String, String)]) -> Facts {
    let texts: HashMap<&str, &str> = contents
        .iter()
        .map(|(rel, text)| (rel.as_str(), text.as_str()))
        .collect();
    let mut rust: Vec<&str> = texts
        .keys()
        .copied()
        .filter(|r| r.starts_with("crates/") && r.ends_with(".rs"))
        .collect();
    rust.sort();
    let mut lean: Vec<&str> = texts
        .keys()
        .copied()
        .filter(|r| {
            r.starts_with("lean/") && r.ends_with(".lean") && !r["lean/".len()..].contains('/')
        })
        .collect();
    lean.sort();
    let mut cards: Vec<&str> = texts
        .keys()
        .copied()
        .filter(|r| r.starts_with("crates/") && r.contains("/proof/") && r.ends_with(".md"))
        .collect();
    cards.sort();
    let crate_names: Vec<String> = {
        let set: BTreeSet<String> = texts
            .keys()
            .filter(|r| r.starts_with("crates/") && r.split('/').count() > 2)
            .map(|r| r.split('/').nth(1).unwrap_or("").to_string())
            .collect();
        set.into_iter().collect()
    };
    let theorem_re = Regex::with_flags(r"^theorem\b", Flags::M);
    let print_re = Regex::new(r"#print axioms");
    let (mut theorems, mut prints) = (0usize, 0usize);
    for rel in &lean {
        let code = strip_lean_comments_audit(texts[rel]);
        theorems += theorem_re.find_count(&code);
        prints += print_re.find_count(&code);
    }
    let fn_re = Regex::with_flags(
        r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+\w+",
        Flags::M,
    );
    let functions: usize = rust.iter().map(|r| fn_re.find_count(texts[r])).sum();
    let declared_test_marker_lines: usize = rust
        .iter()
        .map(|r| count_declared_test_marker_lines(texts[r]))
        .sum();
    // Direct external dependencies from crate manifests.
    let cargo_re = Regex::new(r"crates/[^/]+/Cargo\.toml");
    let head_re = Regex::new(r"\[(.+)\]");
    let entry_re = Regex::new(r"([\w-]+)\s*=\s*(.+)");
    let mut direct_external: Vec<(String, String)> = Vec::new();
    let mut sorted_rels: Vec<&str> = texts.keys().copied().collect();
    sorted_rels.sort();
    for rel in sorted_rels {
        if cargo_re.fullmatch(rel).is_none() {
            continue;
        }
        let mut section = String::new();
        for line in splitlines(texts[rel]) {
            let stripped = strip(&line);
            if let Some(head) = head_re.match_at_start(stripped) {
                section = head.group(1).unwrap_or_default();
                continue;
            }
            if !section.contains("dependencies") {
                continue;
            }
            if let Some(entry) = entry_re.match_at_start(stripped) {
                let name = entry.group(1).unwrap_or_default();
                let value = entry.group(2).unwrap_or_default();
                if !value.contains("path")
                    && !value.contains("workspace")
                    && !crate_names.contains(&name)
                {
                    // dict assignment: first position, last value.
                    if let Some(slot) = direct_external.iter_mut().find(|(k, _)| *k == name) {
                        slot.1 = strip(&value).to_string();
                    } else {
                        direct_external.push((name, strip(&value).to_string()));
                    }
                }
            }
        }
    }
    let lock_re = Regex::with_flags("^\\[\\[package\\]\\]\nname = \"([^\"]+)\"", Flags::M);
    let lock_packages = texts
        .get("Cargo.lock")
        .map(|t| lock_re.find_count(t))
        .unwrap_or(0);
    let licence = texts.get("LICENSE").copied().unwrap_or("");
    let licence_ok = licence.contains("Apache License") && licence.contains("Version 2.0");
    let rust_lines: usize = rust.iter().map(|r| line_count(texts[r])).sum();
    let lean_lines: usize = lean.iter().map(|r| texts[r].matches('\n').count()).sum();
    let value = Value::Obj(vec![
        ("schema".into(), Value::str("mizan-facts/1")),
        (
            "definitions".into(),
            Value::Obj(vec![
                ("rust_files".into(), Value::str("crates/**/*.rs")),
                ("lean_files".into(), Value::str("lean/*.lean (top level)")),
                ("proof_cards".into(), Value::str("crates/**/proof/**/*.md")),
                (
                    "theorems".into(),
                    Value::str("theorem declarations, comments stripped"),
                ),
                (
                    "functions".into(),
                    Value::str("fn declarations in crates/**/*.rs"),
                ),
                (
                    "declared_test_marker_lines".into(),
                    Value::str("declared #[test] marker lines (trim(line) == #[test]) in crates/**/*.rs; not a test count, not a bound; residuals named at the counter claim site"),
                ),
            ]),
        ),
        ("manifest_files".into(), Value::usize(texts.len())),
        (
            "manifest_lines".into(),
            Value::usize(texts.values().map(|t| line_count(t)).sum()),
        ),
        ("crates".into(), Value::usize(crate_names.len())),
        (
            "crate_names".into(),
            Value::Arr(crate_names.iter().cloned().map(Value::str).collect()),
        ),
        ("rust_files".into(), Value::usize(rust.len())),
        ("rust_lines".into(), Value::usize(rust_lines)),
        ("rust_functions".into(), Value::usize(functions)),
        ("rust_declared_test_marker_lines".into(), Value::usize(declared_test_marker_lines)),
        ("lean_files".into(), Value::usize(lean.len())),
        ("lean_lines".into(), Value::usize(lean_lines)),
        ("lean_theorems".into(), Value::usize(theorems)),
        ("lean_print_axioms".into(), Value::usize(prints)),
        ("proof_cards".into(), Value::usize(cards.len())),
        (
            "direct_external_dependencies".into(),
            Value::Obj(
                direct_external
                    .iter()
                    .map(|(k, v)| (k.clone(), Value::str(v.clone())))
                    .collect(),
            ),
        ),
        ("lockfile_packages".into(), Value::usize(lock_packages)),
        (
            "lockfile_external_packages".into(),
            Value::int(lock_packages as i64 - crate_names.len() as i64),
        ),
        ("licence_apache_2_only".into(), Value::Bool(licence_ok)),
    ]);
    Facts {
        value,
        crates: crate_names.len(),
        rust_files: rust.len(),
        rust_lines,
        rust_functions: functions,
        rust_declared_test_marker_lines: declared_test_marker_lines,
        lean_files: lean.len(),
        lean_lines,
        lean_theorems: theorems,
        lean_print_axioms: prints,
        proof_cards: cards.len(),
        direct_external,
        lockfile_packages: lock_packages,
        licence_apache_2_only: licence_ok,
    }
}

// ---------------------------------------------------------------- audit
struct Report {
    value: Value,
    facts: Facts,
    files_scanned: usize,
    lines_scanned: usize,
    blocking: Vec<String>,
    historical_notes: Vec<String>,
}

fn is_historical(rel: &str) -> bool {
    rel == "CHANGELOG.md"
        || rel == "docs/RELEASE-v0.1.0.md"
        || HISTORICAL_PREFIXES.iter().any(|p| rel.starts_with(p))
}

/// Normalised decimal text of a claimed number (commas removed,
/// leading zeros dropped), as Python `int(...)` would print it.
fn claimed_normalised(raw: &str) -> String {
    let digits: String = raw.chars().filter(|c| *c != ',').collect();
    let trimmed = digits.trim_start_matches('0');
    if trimmed.is_empty() {
        "0".to_string()
    } else {
        trimmed.to_string()
    }
}

fn audit(contents: &[(String, String)]) -> Report {
    let facts = compute_facts(contents);
    let mut blocking: Vec<String> = Vec::new();
    let mut historical_notes: Vec<String> = Vec::new();
    let mut lines_scanned = 0usize;
    let mut by_ext: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_dir: BTreeMap<String, usize> = BTreeMap::new();
    let current_patterns = current_facing();
    let stale = stale_patterns();
    let absolute = absolute_patterns();
    let historical_markers = Regex::with_flags(
        r"historical|previously|at that time|snapshot|earlier|was then|2026-12-(0\d|1\d)|then-current|pre-fix|before the fix|superseded",
        Flags::I,
    );
    // (label, pattern, fact value or None for rust_lines context rule)
    let stat_claims: Vec<(&str, Regex, Option<usize>)> = vec![
        (
            "rust_files",
            Regex::new(r"(\d[\d,]*)\s+Rust files?\b"),
            Some(facts.rust_files),
        ),
        (
            "lean_files",
            Regex::new(r"(\d[\d,]*)\s+Lean files?\b"),
            Some(facts.lean_files),
        ),
        (
            "proof_cards",
            Regex::new(r"(\d[\d,]*)\s+proof cards?\b"),
            Some(facts.proof_cards),
        ),
        (
            "theorems",
            Regex::new(r"(\d[\d,]*)\s+theorems\b"),
            Some(facts.lean_theorems),
        ),
        (
            "crates",
            Regex::new(r"(\d[\d,]*)\s+crates\b"),
            Some(facts.crates),
        ),
        (
            "rust_lines",
            Regex::new(r"(\d[\d,]{4,})\s+(?:Rust\s+)?(?:physical\s+|indexed\s+)?lines\b"),
            None,
        ),
    ];
    let stat_context_re = Regex::with_flags(
        r"corpus|total|files[,/]|files and|files\b.*\blines\b|theorems,|crates,|cards,|snapshot|tree|workspace",
        Flags::I,
    );
    let lines_context_re = Regex::with_flags(
        r"Rust files|Lean files|corpus|total|indexed lines|physical lines|line tree|lines,|lines\)|lines\.",
        Flags::I,
    );

    let mut sorted: Vec<&(String, String)> = contents.iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    for (rel, text) in &sorted {
        let suffix = py_suffix(rel);
        *by_ext
            .entry(if suffix.is_empty() {
                "(none)".to_string()
            } else {
                suffix
            })
            .or_insert(0) += 1;
        *by_dir
            .entry(rel.split('/').next().unwrap_or(rel).to_string())
            .or_insert(0) += 1;
        let lines = splitlines(text);
        lines_scanned += lines.len();
        let current = current_patterns.iter().any(|p| p.is_match(rel));
        let historical = is_historical(rel);
        if !STALE_EXEMPT.contains(&rel.as_str()) {
            let flat: std::rc::Rc<Vec<char>> = std::rc::Rc::new(flat_ws(text).chars().collect());
            for (name, pattern) in &stale {
                if pattern.is_match_chars(&flat) {
                    blocking.push(format!("{rel}: stale-claim {name}"));
                }
            }
        }
        // Dated-window optimisation: the marker pattern's
        // alternatives contain no newline-crossing construct, so
        // searching the joined 15-line window equals "any line in
        // the window matches".  Same for the absolute-claim
        // qualifier context below, which is built exactly.
        let line_chars: Vec<std::rc::Rc<Vec<char>>> = lines
            .iter()
            .map(|l| std::rc::Rc::new(l.chars().collect()))
            .collect();
        let marker_lines: Vec<bool> = line_chars
            .iter()
            .map(|l| historical_markers.is_match_chars(l))
            .collect();
        for (index, line) in lines.iter().enumerate() {
            let number = index + 1; // 1-based, as Python enumerate(lines, 1)
            let dated = {
                let lo = number.saturating_sub(13);
                let hi = (number + 2).min(lines.len());
                marker_lines[lo..hi].iter().any(|b| *b)
            };
            // Every stat pattern starts with \d; no digit, no match.
            let has_digit = line_chars[index]
                .iter()
                .any(|c| gates_b::pytext::is_py_digit(*c));
            for (label, pattern, fact_value) in &stat_claims {
                if !has_digit {
                    break;
                }
                let mut matches = Vec::new();
                pattern.for_each_match_chars(&line_chars[index], |m| matches.push(m));
                for m in matches {
                    let claimed = claimed_normalised(&m.group(1).unwrap_or_default());
                    let claimed_lt = |limit: usize| {
                        claimed.len() < limit.to_string().len()
                            || (claimed.len() == limit.to_string().len()
                                && claimed.as_str() < limit.to_string().as_str())
                    };
                    if [
                        "theorems",
                        "lean_files",
                        "rust_files",
                        "proof_cards",
                        "crates",
                    ]
                    .contains(label)
                        && !stat_context_re.is_match(line)
                        && claimed_lt(1000)
                    {
                        continue;
                    }
                    // "file pairs" in line or "file\npairs" in the
                    // 2-before/2-after context.
                    let context_lo = number.saturating_sub(3);
                    let context_hi = (number + 2).min(lines.len());
                    let file_pairs_context = (context_lo..context_hi.saturating_sub(1))
                        .any(|k| lines[k].ends_with("file") && lines[k + 1].starts_with("pairs"));
                    if line.contains("file pairs") || file_pairs_context {
                        continue;
                    }
                    let expected = match fact_value {
                        None => {
                            if line.contains(".lean`") || !lines_context_re.is_match(line) {
                                continue;
                            }
                            let mut accepted = vec![
                                facts.rust_lines,
                                facts.lean_lines,
                                facts.rust_lines + facts.lean_lines,
                            ];
                            accepted.sort();
                            accepted.dedup();
                            if accepted.iter().any(|a| claimed == a.to_string())
                                || claimed_lt(10_000)
                            {
                                continue;
                            }
                            format!(
                                "one of {}",
                                Value::Arr(accepted.iter().map(|a| Value::usize(*a)).collect())
                                    .py_repr()
                            )
                        }
                        Some(fact) => {
                            if *label == "theorems" && (line.contains(".lean") || claimed_lt(1000))
                            {
                                continue;
                            }
                            if claimed == fact.to_string() {
                                continue;
                            }
                            fact.to_string()
                        }
                    };
                    let note = format!(
                        "{rel}:{number}: {label} claims {claimed}, computed {expected}: {}",
                        take_chars(strip(line), 120)
                    );
                    if historical || dated || !current {
                        historical_notes.push(note);
                    } else {
                        blocking.push(note);
                    }
                }
            }
            if current && !dated {
                let context_lo = number.saturating_sub(3);
                let context_hi = (number + 2).min(lines.len());
                let context = lines[context_lo..context_hi].join("\n");
                for (name, pattern, qualifier) in &absolute {
                    if pattern.is_match_chars(&line_chars[index]) && !qualifier.is_match(&context) {
                        blocking.push(format!(
                            "{rel}:{number}: absolute-claim {name}: {}",
                            take_chars(strip(line), 120)
                        ));
                    }
                }
            }
        }
    }
    if let Some((_, facts_text)) = contents.iter().find(|(rel, _)| rel == "docs/FACTS.json") {
        let stored = match json_parse(facts_text) {
            Ok(v) => v,
            Err(_) => {
                blocking.push("docs/FACTS.json is not valid JSON".to_string());
                Value::Obj(Vec::new())
            }
        };
        if let Value::Obj(pairs) = &stored {
            for (key, value) in pairs {
                if let Some(computed) = facts.value.get(key) {
                    if !computed.py_eq(value) {
                        blocking.push(format!(
                            "docs/FACTS.json: {key}={} but computed {}; regenerate with audit_claims.py --write-facts docs/FACTS.json",
                            value.py_repr(),
                            computed.py_repr()
                        ));
                    }
                }
            }
        }
    }
    let dep_names: BTreeSet<&str> = facts
        .direct_external
        .iter()
        .map(|(k, _)| k.as_str())
        .collect();
    if dep_names != BTreeSet::from(["proptest"]) {
        let sorted_names: Vec<Value> = dep_names.iter().map(|n| Value::str(*n)).collect();
        blocking.push(format!(
            "direct external dependencies are {}, docs claim proptest only; update docs or this audit deliberately",
            Value::Arr(sorted_names).py_repr()
        ));
    }
    if !facts.licence_apache_2_only {
        blocking.push("LICENSE does not state Apache License Version 2.0".to_string());
    }
    let value = Value::Obj(vec![
        ("facts".into(), facts.value.clone()),
        ("files_scanned".into(), Value::usize(contents.len())),
        ("lines_scanned".into(), Value::usize(lines_scanned)),
        (
            "by_extension".into(),
            Value::Obj(
                by_ext
                    .into_iter()
                    .map(|(k, v)| (k, Value::usize(v)))
                    .collect(),
            ),
        ),
        (
            "by_top_directory".into(),
            Value::Obj(
                by_dir
                    .into_iter()
                    .map(|(k, v)| (k, Value::usize(v)))
                    .collect(),
            ),
        ),
        (
            "blocking".into(),
            Value::Arr(blocking.iter().cloned().map(Value::str).collect()),
        ),
        (
            "historical_notes".into(),
            Value::Arr(historical_notes.iter().cloned().map(Value::str).collect()),
        ),
    ]);
    Report {
        value,
        facts,
        files_scanned: contents.len(),
        lines_scanned,
        blocking,
        historical_notes,
    }
}

// ------------------------------------------------------------- manifest
const EXCLUDED_DIRS: [&str; 5] = ["target", "target-tmp", "__pycache__", ".olean-out", ".git"];

fn manifest_paths(source: &str) -> Vec<String> {
    fn walk(dir: &Path, rel_prefix: &str, out: &mut Vec<String>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return; // os.walk ignores scandir errors by default
        };
        let mut names: Vec<(String, std::path::PathBuf)> = entries
            .filter_map(|e| e.ok())
            .map(|e| (e.file_name().to_string_lossy().into_owned(), e.path()))
            .collect();
        names.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, path) in names {
            let rel = if rel_prefix.is_empty() {
                name.clone()
            } else {
                format!("{rel_prefix}/{name}")
            };
            let is_dir_no_follow = std::fs::symlink_metadata(&path)
                .map(|m| m.file_type().is_dir())
                .unwrap_or(false);
            if is_dir_no_follow {
                if !EXCLUDED_DIRS.contains(&name.as_str()) {
                    walk(&path, &rel, out);
                }
                continue;
            }
            // A symlink to a directory is a dirname for os.walk
            // (not descended, not a file); anything else is a file.
            let symlink_to_dir = std::fs::symlink_metadata(&path)
                .map(|m| m.file_type().is_symlink())
                .unwrap_or(false)
                && path.is_dir();
            if symlink_to_dir {
                continue;
            }
            if rel == ".github/workflows/release.yml" {
                continue;
            }
            if rel.starts_with("tools/code-atlas/out/") {
                continue;
            }
            if name.ends_with(".muse-github-snapshot-sync.json") {
                continue;
            }
            if name.contains(".muse-github-snapshot-sync.json.tmp-") {
                continue;
            }
            if name.ends_with(".pyc") || name.ends_with(".rs.bk") {
                continue;
            }
            out.push(rel);
        }
    }
    let mut paths = Vec::new();
    walk(Path::new(source), "", &mut paths);
    paths.sort();
    paths
}

/// Returns Err(exit_code) after printing the Python failure line.
fn read_manifest(source: &str, paths: &[String]) -> Result<Vec<(String, String)>, i32> {
    let mut contents = Vec::new();
    for rel in paths {
        let path = py_join(source, rel);
        let data = match std::fs::read(&path) {
            Ok(d) => d,
            Err(e) => {
                // Python raises an OSError traceback here.
                eprintln!("{}", os_error_str(&e, &path));
                return Err(1);
            }
        };
        match String::from_utf8(data) {
            Ok(text) => contents.push((rel.clone(), text)),
            Err(_) => {
                eprintln!("publish_corrections: STOP: non-UTF-8 file in manifest: {rel}");
                return Err(2);
            }
        }
    }
    Ok(contents)
}

// ------------------------------------------------------------------ CLI
const DESCRIPTION: &str = "Comprehensive claim audit: single source of truth + blocking scan.\n\nIncident 2026-12-20 (Mohamed's protocol): local/remote file match proved\nonly that the copy was transferred, not that the correction was complete\n-- the refuted \"sole external crate\" wording survived in files the docs\naudit never opened.  This tool is the permanent answer:\n\n1. It inventories EVERY publishable file (the publish manifest) line by\n   line and classifies it (directory, extension).\n2. It computes ground-truth facts FROM THE CODE (Rust/Lean file, line,\n   theorem and function counts and declared #[test] marker-line counts (not a test count, not a bound; residuals named at the counter claim site); crate count; direct\n   external dependencies from Cargo manifests; lockfile package count;\n   licence) and emits them as the single source of truth\n   (``--write-facts`` -> ``docs/FACTS.json``).  Documentation numbers are\n   checked against these computed facts, never trusted as written.\n3. It scans every line of every manifest file for:\n   * refuted/stale wordings (dependency, licence, version claims);\n   * numeric statistic claims that contradict the computed facts\n     (current-facing files block; dated/historical records are reported\n     separately, never silently passed and never rewritten);\n   * unqualified absolute claims in current-facing files (proven\n     general intelligence, ready downloads, implemented 3D/Blender,\n     validated thinking similarity, ...).\n4. Exit 0 only when there are zero blocking contradictions.  A publish\n   may not be declared complete on a local/remote diff alone: the\n   publish gate runs this audit on the frozen manifest before any\n   write, and success additionally requires exact readback and CI.\n\nHonest limit: this is a programmatic line-by-line scan of every file,\nnot a human semantic reading of every line.  It proves the checked\nclaim classes match the code; it does not prove every sentence in\n211 Markdown files is true.  Coverage denominator is always printed.";

const OPTIONS: &[OptSpec] = &[
    OptSpec {
        long: "source",
        metavar: Some("SOURCE"),
        help: "",
    },
    OptSpec {
        long: "write-facts",
        metavar: Some("PATH"),
        help: "write computed facts JSON (single source of truth)",
    },
    OptSpec {
        long: "json",
        metavar: None,
        help: "machine-readable report",
    },
];

fn main() {
    std::process::exit(run());
}

fn run() -> i32 {
    let spec = Spec {
        prog: "audit_claims.py",
        description: DESCRIPTION,
        positional: None,
        options: OPTIONS,
    };
    let argv: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let args = match parse(&spec, &argv) {
        ParseOutcome::Ok(p) => p,
        ParseOutcome::Help => return 0,
        ParseOutcome::Error => return 2,
    };
    let source = match args.value("source") {
        Some(s) => s.to_string(),
        None => {
            // Python default: the script's grandparent directory.
            // The Rust binary resolves its own executable the same
            // way, so placing it in tools/ gives the same default.
            let exe = std::env::current_exe()
                .and_then(std::fs::canonicalize)
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_default();
            py_parent(&py_parent(&exe))
        }
    };
    let contents = match read_manifest(&source, &manifest_paths(&source)) {
        Ok(c) => c,
        Err(code) => return code,
    };
    let report = audit(&contents);
    if let Some(write_facts) = args.value("write-facts") {
        let target = py_join(&source, write_facts);
        let parent = py_parent(&target);
        let stable = match &report.facts.value {
            Value::Obj(pairs) => Value::Obj(
                pairs
                    .iter()
                    .filter(|(k, _)| !k.starts_with("manifest_"))
                    .cloned()
                    .collect(),
            ),
            other => other.clone(),
        };
        let write_result = std::fs::create_dir_all(&parent)
            .and_then(|()| std::fs::write(&target, dumps(&stable, Some(1), false, true) + "\n"));
        if let Err(e) = write_result {
            eprintln!("{}", os_error_str(&e, &target));
            return 1;
        }
        println!("facts written: {write_facts}");
    }
    if args.flag("json") {
        println!("{}", dumps(&report.value, Some(1), false, true));
    } else {
        let facts = &report.facts;
        let mut dep_names: Vec<&str> = facts
            .direct_external
            .iter()
            .map(|(k, _)| k.as_str())
            .collect();
        dep_names.sort();
        println!(
            "audit: {} files, {} lines scanned line by line",
            report.files_scanned, report.lines_scanned
        );
        println!(
            "facts: {} crates, {} Rust files/{} lines/{} functions/{} declared #[test] marker lines (not a test count); {} Lean files/{} lines/{} theorems/{} print-axioms; {} proof cards; direct external {}; lockfile {} packages ({} external)",
            facts.crates,
            facts.rust_files,
            facts.rust_lines,
            facts.rust_functions,
            facts.rust_declared_test_marker_lines,
            facts.lean_files,
            facts.lean_lines,
            facts.lean_theorems,
            facts.lean_print_axioms,
            facts.proof_cards,
            Value::Arr(dep_names.into_iter().map(Value::str).collect()).py_repr(),
            facts.lockfile_packages,
            facts.lockfile_packages as i64 - facts.crates as i64,
        );
        println!(
            "historical/dated statistic notes (reported, not blocked): {}",
            report.historical_notes.len()
        );
        for note in report.historical_notes.iter().take(40) {
            println!("  historical: {note}");
        }
        if !report.blocking.is_empty() {
            println!("BLOCKING contradictions: {}", report.blocking.len());
            for hit in &report.blocking {
                println!("  BLOCK: {hit}");
            }
            return 2;
        }
        println!("blocking contradictions: 0");
    }
    if report.blocking.is_empty() {
        0
    } else {
        2
    }
}

#[cfg(test)]
mod tests {
    use super::count_declared_test_marker_lines;

    /// Lock section-5 fixture table: expected declared-marker
    /// count fixed before the run. Counted lines are marked in
    /// the comment; total 9.
    #[test]
    fn declared_marker_fixture_table_matches_lock_section5() {
        let fixture = [
            "#[test]",                // counted: honest own line
            "    #[test]",            // counted: indented own line
            "// #[test]",             // not counted
            "let s = \"#[test]\";",   // not counted
            "#[test] // trailing",    // not counted
            "x.matches(\"#[test]\")", // not counted
            "#[test] fn x() {}",      // not counted
            "/*",
            "#[test]", // counted: block-comment residual
            "*/",
            "#[cfg(any())] #[allow(dead_code)]", // same-line pair above (C1-C4)
            "#[test]",                           // counted: C1-C4 residual
            "fn a() {}",
            "#[test]", // counted: pair below (C1-C4)
            "#[cfg(any())] fn b() {}",
            "fn outer() {",
            "#[test]", // counted: nested fn (C5)
            "fn inner() {}",
            "}",
            "#![cfg(any())]",
            "#[test]", // counted: inner-cfg crate (C6)
            "fn c() {}",
            "#[cfg(any())]",
            "fn enclosing() {",
            "#[test]", // counted: enclosing cfg fn (C7)
            "fn d() {}",
            "}",
            "let s = r#\"",
            "#[test]", // counted: raw-string residual
            "\"#;",
        ]
        .join("\n");
        assert_eq!(count_declared_test_marker_lines(&fixture), 9);
        assert_eq!(count_declared_test_marker_lines(""), 0);
        // Own-line cfg above or below no longer excludes: the
        // marker line is counted, per the narrowed claim.
        assert_eq!(
            count_declared_test_marker_lines("#[cfg(any())]\n#[test]\nfn a() {}\n"),
            1
        );
        assert_eq!(
            count_declared_test_marker_lines("#[test]\n#[cfg(any())]\nfn a() {}\n"),
            1
        );
        // Macro-definition body marker line is counted too.
        assert_eq!(
            count_declared_test_marker_lines(
                "macro_rules! gen {\n    () => {\n        #[test]\n        fn a() {}\n    }\n}\n"
            ),
            1
        );
    }
}
