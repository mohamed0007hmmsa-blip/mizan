//! Conversion of tools/k_remaining_local_audit.py (306 lines).
//! Regexes are hand-implemented scanners with the same match
//! semantics on the pattern shapes used (declared per pattern);
//! differential tests include adversarial synthetic trees.

use crate::json::{parse, Value};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};

pub const DOC_FILES: [&str; 4] = ["README.md", "ARCHITECTURE.md", "CHANGELOG.md", "ROADMAP.md"];

fn lower(s: &str) -> String {
    s.to_lowercase()
}

/// Does `hay` (already lowercased) contain `needle` (lowercase)?
fn contains(hay: &str, needle: &str) -> bool {
    hay.contains(needle)
}

/// Pattern `a[-_ ]b` style: prefix, one of -_ or space, suffix.
fn sep_contains(hay: &str, prefix: &str, suffix: &str) -> bool {
    for sep in ['-', '_', ' '] {
        if hay.contains(&format!("{}{}{}", prefix, sep, suffix)) {
            return true;
        }
    }
    false
}

pub fn arm_matches(name: &str, line_lower: &str) -> bool {
    match name {
        // check[s]?[-_ ]only
        "check_only" => {
            sep_contains(line_lower, "check", "only") || sep_contains(line_lower, "checks", "only")
        }
        "rules_only" => sep_contains(line_lower, "rules", "only"),
        // no[-_ ]rules|without[-_ ]rules|rules[-_ ]removed
        "no_rules" => {
            sep_contains(line_lower, "no", "rules")
                || sep_contains(line_lower, "without", "rules")
                || sep_contains(line_lower, "rules", "removed")
        }
        "underdetermined" => contains(line_lower, "underdetermined"),
        // punctured|puncture  ("puncture" is a prefix of "punctured")
        "punctured" => contains(line_lower, "puncture"),
        "confirmation_arm" => ["arm", "seed", "task", "run"]
            .iter()
            .any(|s| sep_contains(line_lower, "confirmation", s)),
        "discovery_arm" => ["arm", "seed", "task", "run"]
            .iter()
            .any(|s| sep_contains(line_lower, "discovery", s)),
        _ => false,
    }
}

pub const ARM_NAMES: [&str; 7] = [
    "check_only",
    "rules_only",
    "no_rules",
    "underdetermined",
    "punctured",
    "confirmation_arm",
    "discovery_arm",
];

fn glob_sorted(dir: &Path, ext: &str) -> Vec<PathBuf> {
    let mut files = Vec::new();
    if let Ok(rd) = std::fs::read_dir(dir) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_file() && p.extension().map(|x| x == ext).unwrap_or(false) {
                files.push(p);
            }
        }
    }
    files.sort();
    files
}

fn read_replace(path: &Path) -> String {
    // Python read_text(errors="replace")
    match std::fs::read(path) {
        Ok(bytes) => String::from_utf8_lossy(&bytes).into_owned(),
        Err(_) => String::new(),
    }
}

pub fn load_jsonl(path: &Path) -> Vec<Value> {
    if !path.exists() {
        return Vec::new();
    }
    let mut rows = Vec::new();
    for line in read_replace(path).lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if let Ok(v) = parse(line) {
            if v.as_obj().is_some() {
                rows.push(v);
            }
        }
    }
    rows
}

pub fn count_arm_labels(run_dirs: &[PathBuf]) -> Value {
    let mut files: Vec<PathBuf> = Vec::new();
    for d in run_dirs {
        if d.exists() {
            files.extend(glob_sorted(d, "jsonl"));
        }
    }
    files.sort();
    files.dedup();
    let texts: Vec<String> = files.iter().map(|p| read_replace(p)).collect();
    let mut result = Value::Obj(Vec::new());
    for name in ARM_NAMES {
        let (mut hit_files, mut hit_lines) = (0i64, 0i64);
        for text in &texts {
            let n = text
                .lines()
                .filter(|ln| arm_matches(name, &lower(ln)))
                .count() as i64;
            if n > 0 {
                hit_files += 1;
                hit_lines += n;
            }
        }
        result.set(
            name,
            crate::json::obj(vec![
                ("files", Value::int(hit_files)),
                ("rows", Value::int(hit_lines)),
            ]),
        );
    }
    result.set("_jsonl_files_scanned", Value::int(files.len() as i64));
    result
}

pub fn valid_scored_ids(rows: &[Value]) -> HashSet<String> {
    let mut ids = HashSet::new();
    for row in rows {
        if !row.has("verdict") || row.get("error").map(|e| e.truthy()).unwrap_or(false) {
            continue;
        }
        let reply = row
            .get("reply_verbatim")
            .or_else(|| row.get("answer"))
            .cloned()
            .unwrap_or(Value::Str(String::new()));
        if reply == Value::Null
            || reply
                .py_str_flavor(crate::json::Flavor::SmallTools)
                .trim()
                .is_empty()
        {
            continue;
        }
        if let Some(id) = row.get("id") {
            ids.insert(id.py_str_flavor(crate::json::Flavor::SmallTools));
        }
    }
    ids
}

pub fn overlap_report(run_dir: &Path, names: &[(&str, &str)]) -> Value {
    let mut per_model: Vec<(String, HashSet<String>)> = Vec::new();
    for (label, filename) in names {
        per_model.push((
            label.to_string(),
            valid_scored_ids(&load_jsonl(&run_dir.join(filename))),
        ));
    }
    let common = if per_model.is_empty() {
        0
    } else {
        per_model[0]
            .1
            .iter()
            .filter(|id| per_model[1..].iter().all(|(_, s)| s.contains(*id)))
            .count()
    };
    let mut sorted = per_model.clone();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    crate::json::obj(vec![
        (
            "valid_scored_per_model",
            Value::Obj(
                sorted
                    .iter()
                    .map(|(k, v)| (k.clone(), Value::int(v.len() as i64)))
                    .collect(),
            ),
        ),
        ("common_valid_scored_ids", Value::int(common as i64)),
    ])
}

pub fn struct_fields(source: &str, struct_name: &str) -> Vec<String> {
    // re.search(rf"pub struct {name} \{{(.*?)\n\}}", source, re.S)
    let needle = format!("pub struct {} {{", struct_name);
    let start = match source.find(&needle) {
        Some(i) => i + needle.len(),
        None => return Vec::new(),
    };
    let rest = &source[start..];
    let end = match rest.find("\n}") {
        Some(i) => i,
        None => return Vec::new(),
    };
    let mut fields = Vec::new();
    for line in rest[..end].lines() {
        let line = line.trim();
        // re.match(r"(pub\s+)?[a-z_]+\s*:", line)
        let mut s = line;
        if let Some(stripped) = s.strip_prefix("pub") {
            if stripped.starts_with(char::is_whitespace) {
                s = stripped.trim_start();
            }
        }
        let name_len = s
            .chars()
            .take_while(|c| c.is_ascii_lowercase() || *c == '_')
            .count();
        if name_len > 0 {
            let after = s[name_len..].trim_start();
            if after.starts_with(':') {
                fields.push(line.to_string());
            }
        }
    }
    fields
}

fn count_substr(hay: &str, needle: &str) -> usize {
    if needle.is_empty() {
        return 0;
    }
    let mut n = 0;
    let mut pos = 0;
    while let Some(i) = hay[pos..].find(needle) {
        n += 1;
        pos += i + needle.len();
    }
    n
}

/// re.findall(r"lock_hypothesis|confirm_bound|LockedHypothesis", text)
fn count_pcas(text: &str) -> usize {
    // Alternatives share no prefix overlap that changes leftmost
    // counting except none contain another; sum is exact.
    count_substr(text, "lock_hypothesis")
        + count_substr(text, "confirm_bound")
        + count_substr(text, "LockedHypothesis")
}

fn rglob_rs(dir: &Path, out: &mut Vec<PathBuf>) {
    if let Ok(rd) = std::fs::read_dir(dir) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                rglob_rs(&p, out);
            } else if p.extension().map(|x| x == "rs").unwrap_or(false) {
                out.push(p);
            }
        }
    }
}

fn rel(rust_root: &Path, p: &Path) -> String {
    p.strip_prefix(rust_root)
        .unwrap_or(p)
        .to_string_lossy()
        .replace('\\', "/")
}

pub fn code_audit(rust_root: &Path) -> Value {
    let crates = rust_root.join("crates");
    let mut rs_files = Vec::new();
    if crates.exists() {
        rglob_rs(&crates, &mut rs_files);
    }
    rs_files.sort();
    let syndrome_files: Vec<Value> = rs_files
        .iter()
        .filter(|p| lower(&read_replace(p)).contains("syndrome"))
        .map(|p| Value::Str(rel(rust_root, p)))
        .collect();
    let witness_path = crates.join("engine-complexity/src/syndrome_witness.rs");
    let witness = if witness_path.exists() {
        read_replace(&witness_path)
    } else {
        String::new()
    };
    let mut pcas_refs: Vec<Value> = Vec::new();
    for path in &rs_files {
        if path.file_name().map(|n| n == "pcas_lc.rs").unwrap_or(false) {
            continue;
        }
        let hits = count_pcas(&read_replace(path));
        if hits > 0 {
            pcas_refs.push(crate::json::obj(vec![
                ("file", Value::Str(rel(rust_root, path))),
                ("hits", Value::int(hits as i64)),
            ]));
        }
    }
    let underdetermined_hits: usize = rs_files
        .iter()
        .map(|p| count_substr(&lower(&read_replace(p)), "underdetermined"))
        .sum();
    crate::json::obj(vec![
        ("rust_files_scanned", Value::int(rs_files.len() as i64)),
        ("files_mentioning_syndrome", Value::Arr(syndrome_files)),
        (
            "puzzle_fields",
            Value::Arr(
                struct_fields(&witness, "Puzzle")
                    .into_iter()
                    .map(Value::Str)
                    .collect(),
            ),
        ),
        (
            "presented_puzzle_fields",
            Value::Arr(
                struct_fields(&witness, "PresentedPuzzle")
                    .into_iter()
                    .map(Value::Str)
                    .collect(),
            ),
        ),
        (
            "puzzle_serialize_derive",
            Value::Bool(serialize_derive(&witness)),
        ),
        (
            "puncture_pub_fn",
            Value::Bool(witness.contains("pub fn puncture")),
        ),
        (
            "underdetermined_hits_in_crates",
            Value::int(underdetermined_hits as i64),
        ),
        ("pcas_lc_refs_outside_module", Value::Arr(pcas_refs)),
    ])
}

/// #\[derive\([^\]]*Serialize[^\]]*\)\]\s*\npub struct Puzzle
fn serialize_derive(src: &str) -> bool {
    let mut pos = 0;
    while let Some(i) = src[pos..].find("#[derive(") {
        let start = pos + i + "#[derive(".len();
        if let Some(close) = src[start..].find(']') {
            let inside = &src[start..start + close];
            if inside.contains("Serialize") && inside.ends_with(')') {
                let after = &src[start + close + 1..];
                // \s*\n then literal
                let trimmed = after.trim_start();
                let ws = &after[..after.len() - trimmed.len()];
                if ws.contains('\n') && trimmed.starts_with("pub struct Puzzle") {
                    return true;
                }
            }
            pos = start + close + 1;
        } else {
            return false;
        }
    }
    false
}

fn qualifier(window_lower: &str) -> bool {
    // \b(no|not|never|untested|killed|demoted|unvalidated)\b
    for word in [
        "no",
        "not",
        "never",
        "untested",
        "killed",
        "demoted",
        "unvalidated",
    ] {
        let mut pos = 0;
        while let Some(i) = window_lower[pos..].find(word) {
            let s = pos + i;
            let e = s + word.len();
            let before_ok = s == 0
                || !window_lower[..s].chars().last().unwrap().is_alphanumeric()
                    && !window_lower[..s].ends_with('_');
            let after_ok = e >= window_lower.len()
                || (!window_lower[e..].chars().next().unwrap().is_alphanumeric()
                    && !window_lower[e..].starts_with('_'));
            if before_ok && after_ok {
                return true;
            }
            pos = s + 1;
        }
    }
    false
}

pub fn overclaim_matches(label: &str, line_lower: &str) -> bool {
    match label {
        "locked_confirmation_proves" => contains(line_lower, "locked confirmation proves"),
        // distance\s*=\s*difficulty|distance-equals-difficulty
        "distance_equals_difficulty" => {
            if contains(line_lower, "distance-equals-difficulty") {
                return true;
            }
            let mut pos = 0;
            while let Some(i) = line_lower[pos..].find("distance") {
                let rest = line_lower[pos + i + 8..].trim_start();
                if let Some(r2) = rest.strip_prefix('=') {
                    if r2.trim_start().starts_with("difficulty") {
                        return true;
                    }
                }
                pos += i + 8;
            }
            false
        }
        // similarity (is|was) validated|validated similarity
        "similarity_validated" => {
            contains(line_lower, "similarity is validated")
                || contains(line_lower, "similarity was validated")
                || contains(line_lower, "validated similarity")
        }
        "ambiguity_probe_measures" => {
            contains(line_lower, "ambiguity probe measures")
                || contains(line_lower, "probe measures ambiguity")
        }
        // syndrome (decode )?(diagnoses|identifies the cause)
        "syndrome_diagnoses" => {
            contains(line_lower, "syndrome diagnoses")
                || contains(line_lower, "syndrome decode diagnoses")
                || contains(line_lower, "syndrome identifies the cause")
                || contains(line_lower, "syndrome decode identifies the cause")
        }
        _ => false,
    }
}

pub const OVERCLAIM_LABELS: [&str; 5] = [
    "locked_confirmation_proves",
    "distance_equals_difficulty",
    "similarity_validated",
    "ambiguity_probe_measures",
    "syndrome_diagnoses",
];

pub fn doc_audit(rust_root: &Path) -> Value {
    let mut overclaims: Vec<(String, Vec<Value>)> = Vec::new();
    let mut untested_lines = 0i64;
    for name in DOC_FILES {
        let path = rust_root.join(name);
        if !path.exists() {
            continue;
        }
        let text = read_replace(&path);
        let lines: Vec<&str> = text.lines().collect();
        for (i, line) in lines.iter().enumerate() {
            if lower(line).contains("untested") {
                untested_lines += 1;
            }
            let lo = i.saturating_sub(1);
            let hi = (i + 2).min(lines.len());
            let window = lines[lo..hi].join(" ");
            for label in OVERCLAIM_LABELS {
                if overclaim_matches(label, &lower(line)) && !qualifier(&lower(&window)) {
                    let entry = format!("{}: {}", name, line.trim());
                    if let Some(slot) = overclaims.iter_mut().find(|(k, _)| k == label) {
                        slot.1.push(Value::Str(entry));
                    } else {
                        overclaims.push((label.to_string(), vec![Value::Str(entry)]));
                    }
                }
            }
        }
    }
    crate::json::obj(vec![
        (
            "doc_files",
            Value::Arr(
                DOC_FILES
                    .iter()
                    .map(|s| Value::Str(s.to_string()))
                    .collect(),
            ),
        ),
        ("lines_mentioning_untested", Value::int(untested_lines)),
        (
            "unqualified_overclaim_lines",
            Value::Obj(
                overclaims
                    .into_iter()
                    .map(|(k, v)| (k, Value::Arr(v)))
                    .collect(),
            ),
        ),
    ])
}

pub fn task_field_audit(run_dirs: &[PathBuf]) -> Value {
    let wanted: HashSet<&str> = [
        "r",
        "d",
        "redundancy",
        "minimum_distance",
        "min_distance",
        "chain_length",
        "coupling",
        "distance",
    ]
    .into_iter()
    .collect();
    let mut found: BTreeMap<String, i64> = BTreeMap::new();
    let mut files: Vec<PathBuf> = Vec::new();
    for d in run_dirs {
        if d.exists() {
            files.extend(glob_sorted(d, "json"));
        }
    }
    files.sort();
    files.dedup();
    for path in &files {
        let data = match parse(&read_replace(path)) {
            Ok(v) => v,
            Err(_) => continue,
        };
        let mut stack = vec![data];
        let mut keys: HashSet<String> = HashSet::new();
        while let Some(item) = stack.pop() {
            match item {
                Value::Obj(m) => {
                    for (k, v) in m {
                        keys.insert(k);
                        stack.push(v);
                    }
                }
                Value::Arr(a) => stack.extend(a),
                _ => {}
            }
        }
        for key in wanted.iter().filter(|k| keys.contains(**k)) {
            *found.entry(key.to_string()).or_default() += 1;
        }
    }
    let task_like = files
        .iter()
        .filter(|p| {
            let n = p.file_name().unwrap_or_default().to_string_lossy();
            n.contains("task") || n.contains("battery") || n.contains("prompts")
        })
        .count();
    crate::json::obj(vec![
        ("task_json_files_scanned", Value::int(files.len() as i64)),
        ("task_like_files", Value::int(task_like as i64)),
        (
            "files_with_key",
            Value::Obj(found.into_iter().map(|(k, v)| (k, Value::int(v))).collect()),
        ),
    ])
}

fn counter_sorted(values: Vec<String>) -> Value {
    let mut counts: BTreeMap<String, i64> = BTreeMap::new();
    for v in values {
        *counts.entry(v).or_default() += 1;
    }
    Value::Obj(
        counts
            .into_iter()
            .map(|(k, v)| (k, Value::int(v)))
            .collect(),
    )
}

pub fn sol_inventory(run_dir: &Path) -> Value {
    let rows = load_jsonl(&run_dir.join("sol-all-branches-20261220.jsonl"));
    let scored: Vec<&Value> = rows
        .iter()
        .filter(|r| r.get("verdict").map(|v| *v != Value::Null).unwrap_or(false))
        .collect();
    let relational: Vec<&&Value> = scored
        .iter()
        .filter(|r| r.get("branch").and_then(|b| b.as_str()) == Some("relational-rules"))
        .collect();
    crate::json::obj(vec![
        ("rows_total", Value::int(rows.len() as i64)),
        ("rows_scored", Value::int(scored.len() as i64)),
        (
            "verdicts",
            counter_sorted(
                scored
                    .iter()
                    .map(|r| {
                        r.get("verdict")
                            .unwrap()
                            .py_str_flavor(crate::json::Flavor::SmallTools)
                    })
                    .collect(),
            ),
        ),
        ("relational_scored", Value::int(relational.len() as i64)),
        (
            "relational_verdicts",
            counter_sorted(
                relational
                    .iter()
                    .map(|r| {
                        r.get("verdict")
                            .unwrap()
                            .py_str_flavor(crate::json::Flavor::SmallTools)
                    })
                    .collect(),
            ),
        ),
        (
            "branches",
            counter_sorted(
                scored
                    .iter()
                    .map(|r| {
                        r.get("branch")
                            .map(|b| b.py_str_flavor(crate::json::Flavor::SmallTools))
                            .unwrap_or_else(|| "None".into())
                    })
                    .collect(),
            ),
        ),
    ])
}

pub fn report(rust_root: &Path, parent_runs: Option<&Path>) -> Value {
    let mut run_dirs = vec![rust_root.join("runs")];
    if let Some(p) = parent_runs {
        run_dirs.push(p.to_path_buf());
    }
    crate::json::obj(vec![
        ("code", code_audit(rust_root)),
        ("docs", doc_audit(rust_root)),
        ("arm_labels_in_saved_rows", count_arm_labels(&run_dirs)),
        ("task_fields", task_field_audit(&run_dirs)),
        ("sol_all_branches", sol_inventory(&rust_root.join("runs"))),
        (
            "final_rust_overlap",
            overlap_report(
                &rust_root.join("runs"),
                &[
                    ("sol", "final-rust-sol-20261218.jsonl"),
                    ("deepseek", "final-rust-deepseek1214-20261218.jsonl"),
                    ("astra", "final-rust-astra-20261218.jsonl"),
                    ("gemini", "gemini-spatial-20261218.jsonl"),
                ],
            ),
        ),
        (
            "noise_ladder_overlap",
            overlap_report(
                &rust_root.join("runs"),
                &[
                    ("sol", "noise-ladder-sol-20261218.jsonl"),
                    ("deepseek", "noise-ladder-deepseek1214-20261218.jsonl"),
                    ("muse_in_agent", "noise-ladder-muse-20261218.jsonl"),
                ],
            ),
        ),
    ])
}
