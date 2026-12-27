//! Std-only Rust conversion of tools/check_proof_map.py.
//! Same CLI, exit codes, and stdout/stderr text.  Malformed-manifest
//! crashes (Python tracebacks) become a one-line stderr message with
//! the same exit code 1; see REPORT.md.

use mizan_gates_a::*;
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const ALLOWED: [&str; 5] = [
    "direct-model",
    "partial-model",
    "bounded-formal",
    "empirical-only",
    "interface-only",
];
const FORBIDDEN_CLAIMS: [&str; 3] = ["executable-proven", "binary-proven", "fully-proven-rust"];

fn card_text(entry: &Json, levels: &Json) -> Result<String, String> {
    let get_s = |k: &str| -> Result<String, String> {
        entry
            .get_last(k)
            .map(|v| v.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA))
            .ok_or_else(|| format!("KeyError: {}", py_repr_str(k)))
    };
    let lean = entry
        .get_last("lean")
        .and_then(|v| v.as_arr())
        .ok_or("KeyError: 'lean'")?;
    let links = if !lean.is_empty() {
        lean.iter()
            .map(|n| {
                format!(
                    "- [`lean/{}`](../../../../lean/{})",
                    n.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA),
                    n.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA)
                )
            })
            .collect::<Vec<_>>()
            .join("\n")
    } else {
        "- None. This segment makes no Lean theorem claim.".to_string()
    };
    let verify_arr = entry
        .get_last("verify")
        .and_then(|v| v.as_arr())
        .ok_or("KeyError: 'verify'")?;
    let verify = verify_arr
        .iter()
        .map(|c| {
            format!(
                "  {}",
                c.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA)
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let level = get_s("level")?;
    let level_desc = levels
        .get_last(&level)
        .map(|v| v.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA))
        .unwrap_or_else(|| "FORBIDDEN/UNKNOWN LEVEL".to_string());
    let opt = |k: &str| {
        entry
            .get_last(k)
            .map(|v| v.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA))
            .unwrap_or_else(|| "?".to_string())
    };
    Ok(format!(
        "# Proof certificate card — `{source}`\n\
         \n\
         > Adjacent index card, generated from `proof-map/proof-map.json`.\n\
         > Canonical proofs live once in `lean/`; do not copy theorem bodies here.\n\
         \n\
         - **Segment:** `{source}` ({lines} lines, {functions} functions, {tests} inline tests at snapshot)\n\
         - **Crate:** `{krate}`\n\
         - **Correspondence level:** `{level}` — {level_desc}\n\
         - **Source SHA-256 at classification:** `{sha}`\n\
         \n\
         ## Canonical Lean file(s)\n\
         \n\
         {links}\n\
         \n\
         ## Capability covered\n\
         \n\
         {capability}.\n\
         \n\
         ## Explicit gap / refutation boundary\n\
         \n\
         {gap}.\n\
         \n\
         This card does **not** prove that the compiled Rust binary equals the Lean\n\
         model. Correspondence evidence is the named model plus executable tests,\n\
         equivalence/fuzz checks, and re-verification at admission boundaries.\n\
         \n\
         ## Re-verify\n\
         \n\
         ```sh\n\
         {verify}\n\
         ```\n\
         \n\
         If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,\n\
         reclassify it honestly, update the manifest hash/lines, then regenerate:\n\
         \n\
         ```sh\n\
         cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards\n\
         ```\n",
        source = get_s("source")?,
        lines = get_s("lines")?,
        functions = opt("functions"),
        tests = opt("tests"),
        krate = get_s("crate")?,
        level = level,
        level_desc = level_desc,
        sha = get_s("sha256")?,
        links = links,
        capability = get_s("capability")?,
        gap = get_s("gap")?,
        verify = verify,
    ))
}

/// Count matches of the audit_claims fn definition:
/// `^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+\w+`
/// with re.M.  `\s` crosses newlines, so a match may start on an
/// earlier blank line; scanning line starts in order and jumping past
/// each match end reproduces finditer.
fn count_functions(text: &str) -> usize {
    let c: Vec<char> = text.chars().collect();
    let is_ws = |ch: char| ch.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&ch);
    let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
    // Try to match at line-start position `start`; return match end.
    fn try_match(
        c: &[char],
        start: usize,
        is_ws: &dyn Fn(char) -> bool,
        is_word: &dyn Fn(char) -> bool,
    ) -> Option<usize> {
        // \s* greedy with backtracking: try longest first.
        let mut ws_end = start;
        while ws_end < c.len() && is_ws(c[ws_end]) {
            ws_end += 1;
        }
        let mut p = ws_end;
        loop {
            if let Some(end) = match_tail(c, p, is_ws, is_word) {
                return Some(end);
            }
            if p == start {
                return None;
            }
            p -= 1;
        }
    }
    fn match_tail(
        c: &[char],
        mut p: usize,
        is_ws: &dyn Fn(char) -> bool,
        is_word: &dyn Fn(char) -> bool,
    ) -> Option<usize> {
        // Optional pub group, then optional async, optional unsafe,
        // each with backtracking (present first, then absent).
        fn kw(c: &[char], p: usize, word: &str) -> bool {
            let w: Vec<char> = word.chars().collect();
            p + w.len() <= c.len() && c[p..p + w.len()] == w[..]
        }
        fn ws_plus(c: &[char], mut p: usize, is_ws: &dyn Fn(char) -> bool) -> Option<usize> {
            if p >= c.len() || !is_ws(c[p]) {
                return None;
            }
            while p < c.len() && is_ws(c[p]) {
                p += 1;
            }
            Some(p)
        }
        // Positions after each optional stage, in regex preference
        // order, explored depth-first.
        fn stages(
            c: &[char],
            p: usize,
            stage: usize,
            is_ws: &dyn Fn(char) -> bool,
            is_word: &dyn Fn(char) -> bool,
        ) -> Option<usize> {
            if stage == 3 {
                // fn\s+\w+
                if !kw(c, p, "fn") {
                    return None;
                }
                let q = ws_plus(c, p + 2, is_ws)?;
                if q >= c.len() || !is_word(c[q]) {
                    return None;
                }
                let mut e = q;
                while e < c.len() && is_word(c[e]) {
                    e += 1;
                }
                return Some(e);
            }
            let word = ["pub", "async", "unsafe"][stage];
            if kw(c, p, word) {
                let mut after = p + word.len();
                if stage == 0 && after < c.len() && c[after] == '(' {
                    // (?:\([^)]*\))? greedy: consume to first ')'
                    let mut j = after + 1;
                    while j < c.len() && c[j] != ')' {
                        j += 1;
                    }
                    if j < c.len() {
                        if let Some(q) = ws_plus(c, j + 1, is_ws) {
                            if let Some(e) = stages(c, q, stage + 1, is_ws, is_word) {
                                return Some(e);
                            }
                        }
                    }
                    // fall through: parenthesised part absent
                }
                if let Some(q) = ws_plus(c, after, is_ws) {
                    after = q;
                    if let Some(e) = stages(c, after, stage + 1, is_ws, is_word) {
                        return Some(e);
                    }
                }
            }
            // Optional group absent.
            stages(c, p, stage + 1, is_ws, is_word)
        }
        let _ = &mut p;
        stages(c, p, 0, is_ws, is_word)
    }

    let mut count = 0usize;
    let mut i = 0usize;
    while i <= c.len() {
        let line_start = i == 0 || c[i - 1] == '\n';
        if line_start && i < c.len() {
            if let Some(end) = try_match(&c, i, &is_ws, &is_word) {
                count += 1;
                i = end.max(i + 1);
                continue;
            }
        }
        i += 1;
    }
    count
}

/// `re.findall(r"\]\(([^)]+)\)", text)`
fn card_links(text: &str) -> Vec<String> {
    let c: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i + 1 < c.len() {
        if c[i] == ']' && c[i + 1] == '(' {
            let mut j = i + 2;
            while j < c.len() && c[j] != ')' {
                j += 1;
            }
            if j < c.len() && j > i + 2 {
                out.push(c[i + 2..j].iter().collect());
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn run(write_cards: bool, allow_stale_hash: bool) -> Result<i32, String> {
    let root = gate_root();
    let map_path = root.join("proof-map/proof-map.json");
    let map_text = read_text_py(&map_path).map_err(|e| format!("{}: {}", map_path.display(), e))?;
    let data = parse_json(&map_text).map_err(|e| format!("proof-map.json: {}", e))?;
    let levels = data
        .get_last("levels")
        .cloned()
        .ok_or("KeyError: 'levels'")?;
    let entries = data
        .get_last("entries")
        .and_then(|v| v.as_arr())
        .cloned()
        .ok_or("KeyError: 'entries'")?;

    let mut errors: Vec<String> = Vec::new();
    let mut warnings: Vec<String> = Vec::new();

    // sources = sorted(str(p.relative_to(ROOT)) for p in ROOT.glob("crates/**/*.rs"))
    let mut rs_files = Vec::new();
    walk_suffix(&root.join("crates"), ".rs", &mut rs_files);
    let mut sources: Vec<String> = rs_files.iter().map(|p| rel_str(&root, p)).collect();
    sources.sort();

    let entry_str = |e: &Json, k: &str| -> Result<String, String> {
        e.get_last(k)
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
            .ok_or_else(|| format!("KeyError: {}", py_repr_str(k)))
    };
    let mapped: Vec<String> = entries
        .iter()
        .map(|e| entry_str(e, "source"))
        .collect::<Result<_, _>>()?;
    let mut mapped_sorted = mapped.clone();
    mapped_sorted.sort();
    if mapped_sorted != sources {
        let src_set: HashSet<&String> = sources.iter().collect();
        let map_set: HashSet<&String> = mapped.iter().collect();
        let mut unmapped: Vec<String> =
            src_set.difference(&map_set).map(|s| (*s).clone()).collect();
        let mut orphan: Vec<String> = map_set.difference(&src_set).map(|s| (*s).clone()).collect();
        unmapped.sort();
        orphan.sort();
        errors.push(format!(
            "coverage mismatch: mapped={} actual={} unmapped={} orphan={}",
            mapped.len(),
            sources.len(),
            py_repr_str_list(&unmapped),
            py_repr_str_list(&orphan)
        ));
    }
    if mapped.len() != mapped.iter().collect::<HashSet<_>>().len() {
        errors.push("duplicate source entries".to_string());
    }
    let cards: Vec<String> = entries
        .iter()
        .map(|e| entry_str(e, "card"))
        .collect::<Result<_, _>>()?;
    if cards.len() != cards.iter().collect::<HashSet<_>>().len() {
        errors.push("duplicate card paths".to_string());
    }

    for e in &entries {
        let source = entry_str(e, "source")?;
        let level = entry_str(e, "level")?;
        if !ALLOWED.contains(&level.as_str()) {
            errors.push(format!("{}: forbidden/unknown level {}", source, level));
        }
        for claim in FORBIDDEN_CLAIMS {
            if e.contains_lower(claim) {
                errors.push(format!("{}: forbidden claim {}", source, claim));
            }
        }
        let src = root.join(&source);
        if src.exists() {
            let raw = std::fs::read(&src).map_err(|err| format!("{}: {}", src.display(), err))?;
            let digest = sha256_hex(&raw);
            if digest != entry_str(e, "sha256")? {
                let msg = format!("{}: source changed since classification", source);
                if allow_stale_hash {
                    warnings.push(msg);
                } else {
                    errors.push(msg);
                }
            }
            let text =
                String::from_utf8(raw).map_err(|_| format!("{}: invalid utf-8", src.display()))?;
            let actual: [(&str, i64); 3] = [
                ("lines", splitlines_count(&text) as i64),
                ("functions", count_functions(&text) as i64),
                ("tests", text.matches("#[test]").count() as i64),
            ];
            for (key, value) in actual {
                let claimed = e.get_last(key);
                let matches = claimed.and_then(|v| v.as_i64()) == Some(value);
                if !matches {
                    errors.push(format!(
                        "{}: card {}={} but source has {}",
                        source,
                        key,
                        claimed
                            .map(|v| v.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA))
                            .unwrap_or_else(|| "None".into()),
                        value
                    ));
                }
            }
        }
        let lean = e
            .get_last("lean")
            .and_then(|v| v.as_arr())
            .cloned()
            .ok_or("KeyError: 'lean'")?;
        for name in &lean {
            let name = name.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA);
            if !root.join("lean").join(&name).exists() {
                errors.push(format!("{}: missing lean/{}", source, name));
            }
        }
        if ["direct-model", "partial-model", "bounded-formal"].contains(&level.as_str())
            && lean.is_empty()
        {
            errors.push(format!("{}: model level without Lean file", source));
        }
        let card_rel = entry_str(e, "card")?;
        let card = root.join(&card_rel);
        let expected = card_text(e, &levels)?;
        if write_cards {
            if let Some(parent) = card.parent() {
                std::fs::create_dir_all(parent)
                    .map_err(|err| format!("{}: {}", parent.display(), err))?;
            }
            std::fs::write(&card, &expected)
                .map_err(|err| format!("{}: {}", card.display(), err))?;
        } else if !card.exists() {
            errors.push(format!("missing card {}", card_rel));
        } else {
            let actual_card =
                read_text_py(&card).map_err(|err| format!("{}: {}", card.display(), err))?;
            if actual_card != expected {
                errors.push(format!(
                    "stale card {} (run --write-cards after review)",
                    card_rel
                ));
            }
        }
        if card.exists() {
            let card_text_now =
                read_text_py(&card).map_err(|err| format!("{}: {}", card.display(), err))?;
            let parent: PathBuf = card.parent().map(|p| p.to_path_buf()).unwrap_or_default();
            for link in card_links(&card_text_now) {
                // (card.parent / link).resolve().exists()
                if !parent.join(&link).exists() {
                    errors.push(format!("{}: broken link {}", card_rel, link));
                }
            }
        }
    }

    if let Some(theory) = data.get_last("theory_lean_files").and_then(|v| v.as_arr()) {
        for name in theory {
            let name = name.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA);
            if !root.join("lean").join(&name).exists() {
                errors.push(format!("theory layer: missing lean/{}", name));
            }
        }
    }

    // actual_cards = sorted(crates/*/proof/**/*.md)
    let mut actual_cards: Vec<String> = Vec::new();
    if let Ok(rd) = std::fs::read_dir(root.join("crates")) {
        for entry in rd.filter_map(|e| e.ok()) {
            let proof_dir = entry.path().join("proof");
            if proof_dir.is_dir() {
                let mut mds = Vec::new();
                walk_suffix(&proof_dir, ".md", &mut mds);
                for p in mds {
                    actual_cards.push(rel_str(&root, &p));
                }
            }
        }
    }
    actual_cards.sort();
    let mut cards_sorted = cards.clone();
    cards_sorted.sort();
    if !write_cards && actual_cards != cards_sorted {
        let actual_set: HashSet<&String> = actual_cards.iter().collect();
        let card_set: HashSet<&String> = cards.iter().collect();
        let mut orphan: Vec<String> = actual_set
            .difference(&card_set)
            .map(|s| (*s).clone())
            .collect();
        orphan.sort();
        errors.push(format!(
            "card coverage mismatch: actual={} mapped={} orphan={}",
            actual_cards.len(),
            cards.len(),
            py_repr_str_list(&orphan)
        ));
    }

    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for e in &entries {
        *counts.entry(entry_str(e, "level")?).or_insert(0) += 1;
    }
    let lines_of = |e: &Json| e.get_last("lines").and_then(|v| v.as_i64()).unwrap_or(0);
    let mut large: Vec<(i64, String)> = entries
        .iter()
        .filter(|e| lines_of(e) >= 1500)
        .map(|e| Ok((lines_of(e), entry_str(e, "source")?)))
        .collect::<Result<_, String>>()?;
    println!("segments: {}", entries.len());
    println!(
        "levels: {}",
        counts
            .iter()
            .map(|(k, v)| format!("{}={}", k, v))
            .collect::<Vec<_>>()
            .join(", ")
    );
    println!(
        "rust lines mapped: {}",
        entries.iter().map(lines_of).sum::<i64>()
    );
    let sum_key = |k: &str| {
        entries
            .iter()
            .map(|e| e.get_last(k).and_then(|v| v.as_i64()).unwrap_or(0))
            .sum::<i64>()
    };
    println!(
        "functions mapped: {}; inline tests: {}",
        sum_key("functions"),
        sum_key("tests")
    );
    println!(
        "large segments >=1500 lines (split candidates): {}",
        large.len()
    );
    large.sort_by(|a, b| b.cmp(a)); // sorted(large, reverse=True)
    for (lines, source) in &large {
        println!("  {:5} {}", lines, source);
    }
    for w in &warnings {
        println!("WARNING {}", w);
    }
    if !errors.is_empty() {
        for err in &errors {
            eprintln!("FAIL {}", err);
        }
        return Ok(1);
    }
    println!("PROOF MAP OK: every Rust segment has one adjacent card; no executable-proof claim");
    Ok(0)
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let specs = [
        OptSpec {
            long: "write-cards",
            takes_value: false,
        },
        OptSpec {
            long: "allow-stale-hash",
            takes_value: false,
        },
    ];
    match parse_args(
        "check_proof_map.py",
        "[-h] [--write-cards] [--allow-stale-hash]",
        &specs,
        &argv,
    ) {
        ParseOutcome::Help => {
            print!(
                "usage: check_proof_map.py [-h] [--write-cards] [--allow-stale-hash]\n\
                 \n\
                 options:\n\
                 \x20 -h, --help          show this help message and exit\n\
                 \x20 --write-cards       regenerate adjacent cards\n\
                 \x20 --allow-stale-hash  report stale hashes without failing (audit only)\n"
            );
            ExitCode::from(0)
        }
        ParseOutcome::Error(text) => {
            eprint!("{}", text);
            ExitCode::from(2)
        }
        ParseOutcome::Ok(found) => {
            let write_cards = found.iter().any(|(n, _)| n == "write-cards");
            let allow_stale = found.iter().any(|(n, _)| n == "allow-stale-hash");
            match run(write_cards, allow_stale) {
                Ok(code) => ExitCode::from(code as u8),
                Err(msg) => {
                    eprintln!("{}", msg);
                    ExitCode::from(1)
                }
            }
        }
    }
}

// Keep Path referenced for the parent-join documentation above.
#[allow(dead_code)]
fn _path_marker(_: &Path) {}
