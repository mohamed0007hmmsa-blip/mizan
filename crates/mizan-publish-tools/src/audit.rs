//! Port of tools/audit_claims.py `audit()` / `compute_facts()` (the
//! path publish_corrections calls before any write).

use crate::json::{self, Value};
use crate::re::Regex;
use crate::Contents;
use std::collections::{BTreeMap, BTreeSet};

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

pub struct AuditReport {
    pub files_scanned: usize,
    pub lines_scanned: usize,
    pub historical_notes: Vec<String>,
    pub blocking: Vec<String>,
}

fn rx(pattern: &str) -> Regex {
    Regex::new(pattern, false, false)
}
fn rxi(pattern: &str) -> Regex {
    Regex::new(pattern, true, false)
}

fn current_facing(rel: &str) -> bool {
    let patterns = [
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
    ];
    patterns.iter().any(|p| rx(p).is_match(rel))
}

fn is_historical(rel: &str) -> bool {
    rel == "CHANGELOG.md"
        || rel == "docs/RELEASE-v0.1.0.md"
        || rel.starts_with("research/")
        || rel.starts_with("runs/")
}

fn strip_lean_comments(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    let mut depth = 0usize;
    while i < chars.len() {
        if depth > 0 {
            if chars[i] == '/' && chars.get(i + 1) == Some(&'-') {
                depth += 1;
                i += 2;
            } else if chars[i] == '-' && chars.get(i + 1) == Some(&'/') {
                depth -= 1;
                i += 2;
            } else {
                out.push(if chars[i] == '\n' { '\n' } else { ' ' });
                i += 1;
            }
        } else if chars[i] == '/' && chars.get(i + 1) == Some(&'-') {
            depth = 1;
            i += 2;
        } else if chars[i] == '-' && chars.get(i + 1) == Some(&'-') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

fn line_count(text: &str) -> usize {
    if text.is_empty() {
        0
    } else {
        text.matches('\n').count() + if text.ends_with('\n') { 0 } else { 1 }
    }
}

pub struct Facts {
    pub manifest_files: usize,
    pub manifest_lines: usize,
    pub crates: usize,
    pub crate_names: Vec<String>,
    pub rust_files: usize,
    pub rust_lines: usize,
    pub rust_functions: usize,
    pub rust_declared_test_marker_lines: usize,
    pub lean_files: usize,
    pub lean_lines: usize,
    pub lean_theorems: usize,
    pub lean_print_axioms: usize,
    pub proof_cards: usize,
    pub direct_external: BTreeMap<String, String>,
    pub lockfile_packages: usize,
    pub lockfile_external_packages: i64,
    pub licence_apache_2_only: bool,
}

impl Facts {
    pub fn get(&self, key: &str) -> Option<Value> {
        let num = |n: usize| Value::RawNum(n.to_string(), true);
        Some(match key {
            "schema" => Value::Str("mizan-facts/1".into()),
            "manifest_files" => num(self.manifest_files),
            "manifest_lines" => num(self.manifest_lines),
            "crates" => num(self.crates),
            "crate_names" => Value::Arr(
                self.crate_names
                    .iter()
                    .map(|s| Value::Str(s.clone()))
                    .collect(),
            ),
            "rust_files" => num(self.rust_files),
            "rust_lines" => num(self.rust_lines),
            "rust_functions" => num(self.rust_functions),
            "rust_declared_test_marker_lines" => num(self.rust_declared_test_marker_lines),
            "lean_files" => num(self.lean_files),
            "lean_lines" => num(self.lean_lines),
            "lean_theorems" => num(self.lean_theorems),
            "lean_print_axioms" => num(self.lean_print_axioms),
            "proof_cards" => num(self.proof_cards),
            "direct_external_dependencies" => Value::Obj(
                self.direct_external
                    .iter()
                    .map(|(k, v)| (k.clone(), Value::Str(v.clone())))
                    .collect(),
            ),
            "lockfile_packages" => num(self.lockfile_packages),
            "lockfile_external_packages" => {
                Value::RawNum(self.lockfile_external_packages.to_string(), true)
            }
            "licence_apache_2_only" => Value::Bool(self.licence_apache_2_only),
            "definitions" => Value::Obj(vec![
                ("rust_files".into(), Value::Str("crates/**/*.rs".into())),
                (
                    "lean_files".into(),
                    Value::Str("lean/*.lean (top level)".into()),
                ),
                (
                    "proof_cards".into(),
                    Value::Str("crates/**/proof/**/*.md".into()),
                ),
                (
                    "theorems".into(),
                    Value::Str("theorem declarations, comments stripped".into()),
                ),
                (
                    "functions".into(),
                    Value::Str("fn declarations in crates/**/*.rs".into()),
                ),
                (
                    "declared_test_marker_lines".into(),
                    Value::Str("declared #[test] marker lines (trim(line) == #[test]) in crates/**/*.rs; not a test count, not a bound; residuals named at the counter claim site".into()),
                ),
            ]),
            _ => return None,
        })
    }
}

pub fn compute_facts(contents: &Contents) -> Facts {
    let texts: BTreeMap<&String, String> = contents
        .iter()
        .map(|(rel, data)| (rel, String::from_utf8_lossy(data).into_owned()))
        .collect();
    let rust: Vec<&String> = texts
        .keys()
        .filter(|r| r.starts_with("crates/") && r.ends_with(".rs"))
        .copied()
        .collect();
    let lean: Vec<&String> = texts
        .keys()
        .filter(|r| r.starts_with("lean/") && r.ends_with(".lean") && !r[5..].contains('/'))
        .copied()
        .collect();
    let cards: Vec<&String> = texts
        .keys()
        .filter(|r| r.starts_with("crates/") && r.contains("/proof/") && r.ends_with(".md"))
        .copied()
        .collect();
    let crates: BTreeSet<String> = texts
        .keys()
        .filter(|r| r.starts_with("crates/") && r.split('/').count() > 2)
        .map(|r| r.split('/').nth(1).unwrap_or("").to_string())
        .collect();
    let theorem_rx = Regex::new(r"^theorem\b", false, true);
    let print_rx = rx(r"#print axioms");
    let mut theorems = 0;
    let mut prints = 0;
    for rel in &lean {
        let code = strip_lean_comments(&texts[*rel]);
        theorems += theorem_rx.count_matches(&code);
        prints += print_rx.count_matches(&code);
    }
    let fn_rx = Regex::new(
        r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+\w+",
        false,
        true,
    );
    let functions: usize = rust.iter().map(|r| fn_rx.count_matches(&texts[*r])).sum();
    let declared_test_marker_lines: usize = rust
        .iter()
        .map(|r| count_declared_test_marker_lines(&texts[*r]))
        .sum();

    let mut direct_external: BTreeMap<String, String> = BTreeMap::new();
    let manifest_rx = rx(r"^crates/[^/]+/Cargo\.toml$");
    let head_rx = rx(r"^\[(.+)\]$");
    let entry_rx = rx(r"^([\w-]+)\s*=\s*(.+)$");
    for rel in texts.keys() {
        if !manifest_rx.is_match(rel) {
            continue;
        }
        let mut section = String::new();
        for line in texts[rel].lines() {
            let stripped = line.trim();
            if let Some(m) = head_rx.search(stripped) {
                section = m.groups.get(1).cloned().flatten().unwrap_or_default();
                continue;
            }
            if !section.contains("dependencies") {
                continue;
            }
            if let Some(m) = entry_rx.search(stripped) {
                let name = m.groups.get(1).cloned().flatten().unwrap_or_default();
                let value = m.groups.get(2).cloned().flatten().unwrap_or_default();
                if !value.contains("path")
                    && !value.contains("workspace")
                    && !crates.contains(&name)
                {
                    direct_external.insert(name, value.trim().to_string());
                }
            }
        }
    }
    let lock_packages: Vec<String> = match texts
        .iter()
        .find(|(k, _)| k.as_str() == "Cargo.lock")
        .map(|(_, v)| v)
    {
        Some(lock) => Regex::new("^\\[\\[package\\]\\]\nname = \"([^\"]+)\"", false, true)
            .finditer(lock)
            .iter()
            .filter_map(|m| m.groups.get(1).cloned().flatten())
            .collect(),
        None => Vec::new(),
    };
    let licence = texts
        .iter()
        .find(|(k, _)| k.as_str() == "LICENSE")
        .map(|(_, v)| v.clone())
        .unwrap_or_default();
    Facts {
        manifest_files: texts.len(),
        manifest_lines: texts.values().map(|t| line_count(t)).sum(),
        crates: crates.len(),
        crate_names: crates.into_iter().collect(),
        rust_files: rust.len(),
        rust_lines: rust.iter().map(|r| line_count(&texts[*r])).sum(),
        rust_functions: functions,
        rust_declared_test_marker_lines: declared_test_marker_lines,
        lean_files: lean.len(),
        lean_lines: lean.iter().map(|r| texts[*r].matches('\n').count()).sum(),
        lean_theorems: theorems,
        lean_print_axioms: prints,
        proof_cards: cards.len(),
        direct_external,
        lockfile_packages: lock_packages.len(),
        lockfile_external_packages: lock_packages.len() as i64 - {
            let c: BTreeSet<String> = texts
                .keys()
                .filter(|r| r.starts_with("crates/") && r.split('/').count() > 2)
                .map(|r| r.split('/').nth(1).unwrap_or("").to_string())
                .collect();
            c.len() as i64
        },
        licence_apache_2_only: licence.contains("Apache License")
            && licence.contains("Version 2.0"),
    }
}

fn stale_patterns() -> Vec<(&'static str, Regex)> {
    vec![
        ("sole-external-crate", rxi(r"sole external crate")),
        ("sole-external-dependency", rxi(r"sole external dependency")),
        (
            "only-external-crate-without-direct",
            rxi(r"only external (crate|dependency)"),
        ),
        ("sole-external-dependency-ar", rx("الاعتماد الخارجي الوحيد")),
        (
            "proptest-version-as-requirement",
            rxi(r"proptest 1\.12\.0 \(MIT OR Apache-2\.0"),
        ),
        (
            "cargo-lock-pinned-claim",
            rxi(
                r"(?:exact|resolved) version (?:# |//! )?pinned in (?:the )?(?:workspace )?`?Cargo\.lock",
            ),
        ),
        (
            "dual-licensed-mizan",
            rxi(r"dual-licensed MIT OR Apache-2\.0"),
        ),
        (
            "mizan-mit-or-apache",
            rxi(r"Mizan[^.\n]{0,60}\bMIT OR Apache-2\.0\b"),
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
            rxi(r"prov(e|es|en)[^.\n]{0,40}general intelligence"),
            rxi(r"not|never|no |unproven|does not|cannot|refuted|goal"),
        ),
        (
            "measures-general-intelligence-unqualified",
            rxi(r"measures general intelligence"),
            rxi(r"not|never|goal|whether|earned|unproven|capabilit|would require|no superiority"),
        ),
        (
            "ready-downloads",
            rxi(
                r"(download|ready)[^.\n]{0,40}(binar|archive|package)s?[^.\n]{0,20}(available|published|ready)",
            ),
            rxi(r"not|no |never|until|goal|when"),
        ),
        (
            "implemented-3d-blender",
            rxi(
                r"(3D|Blender|image)[^.\n]{0,40}(implemented|supported|track is|measurement track)",
            ),
            rxi(r"not|future|goal|design|kernel|adapter|unimplemented|no "),
        ),
        (
            "validated-thinking-similarity",
            rxi(r"thinking[- ]similarity[^.\n]{0,40}(validated|proven|measures internal)"),
            rxi(r"not|never|unvalidated|untested|observable"),
        ),
        (
            "contamination-proof",
            rxi(r"contamination[- ]proof|first and only|only benchmark"),
            rxi(r"not|never|no claim|avoid"),
        ),
    ]
}

pub fn audit(contents: &Contents) -> AuditReport {
    let facts = compute_facts(contents);
    let mut blocking: Vec<String> = Vec::new();
    let mut historical_notes: Vec<String> = Vec::new();
    let mut lines_scanned = 0usize;
    let stale = stale_patterns();
    let absolute = absolute_patterns();
    let historical_markers = rxi(
        r"historical|previously|at that time|snapshot|earlier|was then|2026-12-(0\d|1\d)|then-current|pre-fix|before the fix|superseded",
    );
    // (label, pattern, fact key or None for rust_lines context rule)
    let stat_claims: Vec<(&str, Regex, Option<&str>)> = vec![
        (
            "rust_files",
            rx(r"(\d[\d,]*)\s+Rust files?\b"),
            Some("rust_files"),
        ),
        (
            "lean_files",
            rx(r"(\d[\d,]*)\s+Lean files?\b"),
            Some("lean_files"),
        ),
        (
            "proof_cards",
            rx(r"(\d[\d,]*)\s+proof cards?\b"),
            Some("proof_cards"),
        ),
        (
            "theorems",
            rx(r"(\d[\d,]*)\s+theorems\b"),
            Some("lean_theorems"),
        ),
        ("crates", rx(r"(\d[\d,]*)\s+crates\b"), Some("crates")),
        (
            "rust_lines",
            rx(r"(\d[\d,]{4,})\s+(?:Rust\s+)?(?:physical\s+|indexed\s+)?lines\b"),
            None,
        ),
    ];
    let context_rx = rxi(
        r"corpus|total|files[,/]|files and|files\b.*\blines\b|theorems,|crates,|cards,|snapshot|tree|workspace",
    );
    let lines_context_rx = rxi(
        r"Rust files|Lean files|corpus|total|indexed lines|physical lines|line tree|lines,|lines\)|lines\.",
    );

    for (rel, data) in contents {
        let text = String::from_utf8_lossy(data).into_owned();
        let lines: Vec<&str> = text.lines().collect();
        lines_scanned += lines.len();
        let current = current_facing(rel);
        let historical = is_historical(rel);
        if !STALE_EXEMPT.contains(&rel.as_str()) {
            let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
            for (name, pattern) in &stale {
                if pattern.is_match(&flat) {
                    blocking.push(format!("{rel}: stale-claim {name}"));
                }
            }
        }
        for (idx, line) in lines.iter().enumerate() {
            let number = idx + 1;
            let ctx_start = idx.saturating_sub(2);
            let ctx_end = (idx + 3).min(lines.len());
            let context = lines[ctx_start..ctx_end].join("\n");
            let dated_start = idx.saturating_sub(12);
            let dated = historical_markers.is_match(&lines[dated_start..ctx_end].join("\n"));
            for (label, pattern, fact_key) in &stat_claims {
                for m in pattern.finditer(line) {
                    let Some(claimed_str) = m.groups.get(1).cloned().flatten() else {
                        continue;
                    };
                    let claimed: i64 = claimed_str.replace(',', "").parse().unwrap_or(0);
                    if [
                        "theorems",
                        "lean_files",
                        "rust_files",
                        "proof_cards",
                        "crates",
                    ]
                    .contains(label)
                        && !context_rx.is_match(line)
                        && claimed < 1000
                    {
                        continue;
                    }
                    if line.contains("file pairs") || context.contains("file\npairs") {
                        continue;
                    }

                    let expected: String = match fact_key {
                        None => {
                            if line.contains(".lean`") || !lines_context_rx.is_match(line) {
                                continue;
                            }
                            let accepted: BTreeSet<i64> = [
                                facts.rust_lines as i64,
                                facts.lean_lines as i64,
                                (facts.rust_lines + facts.lean_lines) as i64,
                            ]
                            .into_iter()
                            .collect();
                            if accepted.contains(&claimed) || claimed < 10_000 {
                                continue;
                            }
                            format!(
                                "one of [{}]",
                                accepted
                                    .iter()
                                    .map(|n| n.to_string())
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            )
                        }
                        Some(key) => {
                            if *label == "theorems" && (line.contains(".lean") || claimed < 1000) {
                                continue;
                            }
                            let fact_value = facts.get(key).unwrap();
                            if fact_value.py_eq_flavor(
                                &Value::RawNum(claimed.to_string(), true),
                                mizan_tools_shared::json::Flavor::Publish,
                            ) {
                                continue;
                            }
                            match &fact_value {
                                Value::RawNum(raw, _) => raw.clone(),
                                other => json::py_repr(other),
                            }
                        }
                    };
                    let note = format!(
                        "{rel}:{number}: {label} claims {claimed}, computed {expected}: {}",
                        line.trim().chars().take(120).collect::<String>()
                    );
                    if historical || dated || !current {
                        historical_notes.push(note);
                    } else {
                        blocking.push(note);
                    }
                }
            }
            if current && !dated {
                for (name, pattern, qualifier) in &absolute {
                    if pattern.is_match(line) && !qualifier.is_match(&context) {
                        blocking.push(format!(
                            "{rel}:{number}: absolute-claim {name}: {}",
                            line.trim().chars().take(120).collect::<String>()
                        ));
                    }
                }
            }
        }
    }
    if let Some(facts_json) = contents.get("docs/FACTS.json") {
        let stored = json::parse(&String::from_utf8_lossy(facts_json));
        match stored {
            Ok(Value::Obj(pairs)) => {
                for (key, value) in json::dedup(&pairs) {
                    if let Some(computed) = facts.get(&key) {
                        if !computed.py_eq_flavor(&value, mizan_tools_shared::json::Flavor::Publish)
                        {
                            blocking.push(format!(
                                "docs/FACTS.json: {key}={} but computed {}; regenerate with audit_claims.py --write-facts docs/FACTS.json",
                                json::py_repr(&value),
                                json::py_repr(&computed)
                            ));
                        }
                    }
                }
            }
            Ok(_) => {}
            Err(_) => blocking.push("docs/FACTS.json is not valid JSON".into()),
        }
    }
    let direct_names: Vec<String> = facts.direct_external.keys().cloned().collect();
    if direct_names != vec!["proptest".to_string()] {
        blocking.push(format!(
            "direct external dependencies are {}, docs claim proptest only; update docs or this audit deliberately",
            json::py_repr_str_list(&direct_names)
        ));
    }
    if !facts.licence_apache_2_only {
        blocking.push("LICENSE does not state Apache License Version 2.0".into());
    }
    AuditReport {
        files_scanned: contents.len(),
        lines_scanned,
        historical_notes,
        blocking,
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
