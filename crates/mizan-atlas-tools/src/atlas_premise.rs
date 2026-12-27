//! Premise-registry summary for the Atlas graph builder
//! (next31 port of the `check_registry` / `premise_summary`
//! path of tools/check_premise_registry.py, as used by
//! `premise_stats` with allow_unlinked=true).
//!
//! Binding integrity only: named symbols exist, recorded
//! hashes still match, declared status is earned by the links
//! present. This never proves a theorem or that Rust equals
//! Lean. Only the summary dict enters the graph `stats`, but
//! error/warning counts are part of it, so the full check
//! logic is ported, not just the counters.
//!
//! Declared difference: Python declaration spans come from
//! `ast` (exact end lines; syntax error = no declarations).
//! Here `.py` spans are indentation-based and a syntactically
//! invalid Python file may still yield declarations. The
//! product registry links only .lean/.rs files (measured:
//! 121 theorem .lean, 32 code .rs, 19 test .rs, 0 .py), so
//! this does not affect the product tree; it is named for
//! foreign registries.

use crate::atlas_graph::{lean_gap_search, py_strip};
use crate::hash::sha256_hex;
use crate::json::{self, Value};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

const SCHEMA_VERSION: i64 = 1;
const STATUSES: &[&str] = &[
    "proven",
    "mirrored",
    "tested",
    "partial",
    "empirical",
    "unlinked",
];
const DISCHARGED: &[&str] = &["proven", "mirrored", "tested"];
const LINK_KINDS: &[&str] = &["theorem", "code", "test"];
const FORBIDDEN_CLAIMS: &[&str] = &[
    "executable-proven",
    "binary-proven",
    "fully-proven-rust",
    "proven-general-intelligence",
];

fn is_hex64(s: &str) -> bool {
    s.len() == 64
        && s.chars()
            .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
}

// ---- checker-local stripping (differs from atlas stripping:
// char literals are the 3-char form only) ----

fn blank(text: &str, spans: &[(usize, usize)]) -> String {
    let mut out: Vec<char> = text.chars().collect();
    for &(a, b) in spans {
        for i in a..b.min(out.len()) {
            if out[i] != '\n' {
                out[i] = ' ';
            }
        }
    }
    out.into_iter().collect()
}

fn strip_rust_checker(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let starts = |i: usize, pat: &str| -> bool {
        let mut j = i;
        for c in pat.chars() {
            if j >= n || chars[j] != c {
                return false;
            }
            j += 1;
        }
        true
    };
    let mut spans = Vec::new();
    let mut i = 0;
    while i < n {
        if starts(i, "//") {
            let mut j = i;
            while j < n && chars[j] != '\n' {
                j += 1;
            }
            spans.push((i, j));
            i = j;
        } else if starts(i, "/*") {
            let (mut depth, mut j) = (1usize, i + 2);
            while j < n && depth > 0 {
                if starts(j, "/*") {
                    depth += 1;
                    j += 2;
                } else if starts(j, "*/") {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            spans.push((i, j));
            i = j;
        } else if chars[i] == '"'
            || (chars[i] == 'r' && i + 1 < n && (chars[i + 1] == '"' || chars[i + 1] == '#'))
        {
            let mut j = i;
            let mut hashes = 0usize;
            if chars[j] == 'r' {
                j += 1;
                while j < n && chars[j] == '#' {
                    hashes += 1;
                    j += 1;
                }
            }
            if j < n && chars[j] == '"' {
                j += 1;
                if hashes > 0 {
                    let endmark: Vec<char> = std::iter::once('"')
                        .chain(std::iter::repeat_n('#', hashes))
                        .collect();
                    let mut end = None;
                    let mut k = j;
                    while k + endmark.len() <= n {
                        if chars[k..k + endmark.len()] == endmark[..] {
                            end = Some(k);
                            break;
                        }
                        k += 1;
                    }
                    j = end.map(|e| e + endmark.len()).unwrap_or(n);
                } else {
                    while j < n {
                        if chars[j] == '\\' {
                            j += 2;
                        } else if chars[j] == '"' {
                            j += 1;
                            break;
                        } else {
                            j += 1;
                        }
                    }
                    if j > n {
                        j = n;
                    }
                }
                spans.push((i, j));
                i = j;
            } else {
                i += 1;
            }
        } else if chars[i] == '\'' && i + 2 < n && chars[i + 2] == '\'' {
            spans.push((i, i + 3));
            i += 3;
        } else {
            i += 1;
        }
    }
    blank(text, &spans)
}

fn strip_lean_checker(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let starts = |i: usize, pat: &str| -> bool {
        let mut j = i;
        for c in pat.chars() {
            if j >= n || chars[j] != c {
                return false;
            }
            j += 1;
        }
        true
    };
    let mut spans = Vec::new();
    let mut i = 0;
    while i < n {
        if starts(i, "--") {
            let mut j = i;
            while j < n && chars[j] != '\n' {
                j += 1;
            }
            spans.push((i, j));
            i = j;
        } else if starts(i, "/-") {
            let (mut depth, mut j) = (1usize, i + 2);
            while j < n && depth > 0 {
                if starts(j, "/-") {
                    depth += 1;
                    j += 2;
                } else if starts(j, "-/") {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            spans.push((i, j));
            i = j;
        } else if chars[i] == '"' {
            let mut j = i + 1;
            while j < n {
                if chars[j] == '\\' {
                    j += 2;
                } else if chars[j] == '"' {
                    j += 1;
                    break;
                } else if chars[j] == '\n' {
                    break;
                } else {
                    j += 1;
                }
            }
            if j > n {
                j = n;
            }
            spans.push((i, j));
            i = j;
        } else {
            i += 1;
        }
    }
    blank(text, &spans)
}

fn span_hash(lines: &[String], start: usize, end: usize) -> String {
    let body = lines[start..end]
        .iter()
        .map(|l| py_strip_end(l))
        .collect::<Vec<_>>()
        .join("\n");
    sha256_hex(body.as_bytes())
}

pub(crate) fn py_strip_end(s: &str) -> &str {
    // Python str.rstrip() with no args (unicode whitespace).
    let mut end = s.len();
    for (i, c) in s.char_indices().rev() {
        if crate::atlas_graph::py_is_space(c) {
            end = i;
        } else {
            break;
        }
    }
    &s[..end]
}

fn attr_start(lines: &[String], idx: usize) -> usize {
    let mut start = idx;
    while start > 0 {
        let prev = py_strip(&lines[start - 1]);
        if prev.starts_with("#[")
            || prev.starts_with("///")
            || prev.starts_with("//!")
            || prev.starts_with("@[")
            || prev.starts_with("/--")
        {
            start -= 1;
        } else {
            break;
        }
    }
    start
}

/// (kind, name, start_line, end_line, is_test), 0-based, end excl.
type Decl = (String, String, usize, usize, bool);

fn word_at(chars: &[char], i: usize, word: &str) -> Option<usize> {
    let mut j = i;
    for c in word.chars() {
        if j >= chars.len() || chars[j] != c {
            return None;
        }
        j += 1;
    }
    Some(j)
}

fn skip_ws(chars: &[char], mut i: usize) -> usize {
    while i < chars.len() && crate::atlas_graph::py_is_space(chars[i]) {
        i += 1;
    }
    i
}

fn rust_decls(text: &str) -> Vec<Decl> {
    // ^\s*(pub(\([^)]*\))?\s+)?(async\s+)?(unsafe\s+)?
    // (fn|struct|enum|trait|impl|mod|const|static|type)\s+(ident)
    let clean = strip_rust_checker(text);
    let lines = crate::py::splitlines(text);
    let clean_lines = crate::py::splitlines(&clean);
    let mut decls = Vec::new();
    for (idx, line) in clean_lines.iter().enumerate() {
        let chars: Vec<char> = line.chars().collect();
        let mut positions = vec![skip_ws(&chars, 0)];
        // Optional qualifiers in order, each present-or-absent,
        // regex backtracking: try present first.
        for qual in ["pub", "async", "unsafe"] {
            let mut next = Vec::new();
            for &pos in &positions {
                if let Some(mut after) = word_at(&chars, pos, qual) {
                    if qual == "pub" && chars.get(after) == Some(&'(') {
                        // \([^)]*\)
                        let mut j = after + 1;
                        while j < chars.len() && chars[j] != ')' {
                            j += 1;
                        }
                        if j < chars.len() {
                            after = j + 1;
                        }
                    }
                    if after < chars.len() && crate::atlas_graph::py_is_space(chars[after]) {
                        next.push(skip_ws(&chars, after));
                    }
                }
                next.push(pos);
            }
            positions = next;
        }
        let mut found = None;
        'outer: for &pos in &positions {
            for kind in [
                "fn", "struct", "enum", "trait", "impl", "mod", "const", "static", "type",
            ] {
                if let Some(after) = word_at(&chars, pos, kind) {
                    if after < chars.len() && crate::atlas_graph::py_is_space(chars[after]) {
                        let p = skip_ws(&chars, after);
                        if p < chars.len() && (chars[p].is_ascii_alphabetic() || chars[p] == '_') {
                            let mut j = p + 1;
                            while j < chars.len()
                                && (chars[j].is_ascii_alphanumeric() || chars[j] == '_')
                            {
                                j += 1;
                            }
                            found =
                                Some((kind.to_string(), chars[p..j].iter().collect::<String>()));
                            break 'outer;
                        }
                    }
                }
            }
        }
        let Some((kind, name)) = found else { continue };
        let (mut depth, mut seen_brace, mut end) = (0i64, false, clean_lines.len());
        'scan: for j in idx..clean_lines.len() {
            for ch in clean_lines[j].chars() {
                match ch {
                    '{' => {
                        depth += 1;
                        seen_brace = true;
                    }
                    '}' => depth -= 1,
                    ';' if depth == 0 && !seen_brace => {
                        end = j + 1;
                        break 'scan;
                    }
                    _ => {}
                }
            }
            if seen_brace && depth <= 0 {
                end = j + 1;
                break;
            }
        }
        let start = attr_start(&lines, idx);
        let attrs = lines[start..idx].join("\n");
        let is_test = test_attr_search(&attrs);
        decls.push((kind, name, start, end, is_test));
    }
    decls
}

/// re.search(r"#\[\s*(?:\w+::)*test\b", attrs)
fn test_attr_search(attrs: &str) -> bool {
    let chars: Vec<char> = attrs.chars().collect();
    let is_word = |c: char| c.is_alphabetic() || c.is_ascii_digit() || c == '_';
    for i in 0..chars.len() {
        if chars[i] != '#' || chars.get(i + 1) != Some(&'[') {
            continue;
        }
        let mut p = skip_ws(&chars, i + 2);
        loop {
            // (?:\w+::)*test\b with backtracking: try test here.
            if let Some(after) = word_at(&chars, p, "test") {
                if after >= chars.len() || !is_word(chars[after]) {
                    return true;
                }
            }
            // consume \w+::
            let start = p;
            while p < chars.len() && is_word(chars[p]) {
                p += 1;
            }
            if p > start && chars.get(p) == Some(&':') && chars.get(p + 1) == Some(&':') {
                p += 2;
                continue;
            }
            break;
        }
    }
    false
}

fn lean_decls(text: &str) -> Vec<Decl> {
    // ^\s*(private|protected|noncomputable|partial|unsafe\s+)*
    // (theorem|lemma|def|structure|inductive|instance|abbrev)
    // \s+([A-Za-z_][\w.']*)
    let clean = strip_lean_checker(text);
    let lines = crate::py::splitlines(text);
    let clean_lines = crate::py::splitlines(&clean);
    let mut starts: Vec<(usize, String, String)> = Vec::new();
    for (idx, line) in clean_lines.iter().enumerate() {
        let chars: Vec<char> = line.chars().collect();
        let mut positions = vec![skip_ws(&chars, 0)];
        let mut cur = positions[0];
        loop {
            let mut next = None;
            for m in ["private", "protected", "noncomputable", "partial", "unsafe"] {
                if let Some(after) = word_at(&chars, cur, m) {
                    if after < chars.len() && crate::atlas_graph::py_is_space(chars[after]) {
                        next = Some(skip_ws(&chars, after));
                        break;
                    }
                }
            }
            match next {
                Some(e) => {
                    positions.push(e);
                    cur = e;
                }
                None => break,
            }
        }
        let mut found = None;
        'outer: for &pos in positions.iter().rev() {
            for kind in [
                "theorem",
                "lemma",
                "def",
                "structure",
                "inductive",
                "instance",
                "abbrev",
            ] {
                if let Some(after) = word_at(&chars, pos, kind) {
                    if after < chars.len() && crate::atlas_graph::py_is_space(chars[after]) {
                        let p = skip_ws(&chars, after);
                        if p < chars.len() && (chars[p].is_ascii_alphabetic() || chars[p] == '_') {
                            let mut j = p + 1;
                            while j < chars.len()
                                && (chars[j].is_alphabetic()
                                    || crate::atlas_graph::py_is_decimal_digit(chars[j])
                                    || matches!(chars[j], '_' | '.' | '\''))
                            {
                                j += 1;
                            }
                            found =
                                Some((kind.to_string(), chars[p..j].iter().collect::<String>()));
                            break 'outer;
                        }
                    }
                }
            }
        }
        if let Some((kind, name)) = found {
            starts.push((idx, kind, name));
        }
    }
    let mut decls = Vec::new();
    for (idx, kind, name) in &starts {
        let mut end = clean_lines.len();
        for j in (idx + 1)..clean_lines.len() {
            if lean_top_match(&clean_lines[j]) {
                end = j;
                break;
            }
        }
        decls.push((
            kind.clone(),
            name.clone(),
            attr_start(&lines, *idx),
            end,
            false,
        ));
    }
    decls
}

/// _LEAN_TOP: ^(theorem|...|namespace|end|section|variable|
/// open|import|axiom|@\[|/--|/-!)\b  (no leading \s*)
fn lean_top_match(line: &str) -> bool {
    let chars: Vec<char> = line.chars().collect();
    for kw in [
        "theorem",
        "lemma",
        "def",
        "structure",
        "inductive",
        "instance",
        "abbrev",
        "namespace",
        "end",
        "section",
        "variable",
        "open",
        "import",
        "axiom",
        "@[",
        "/--",
        "/-!",
    ] {
        if let Some(after) = word_at(&chars, 0, kw) {
            let prev_word = chars[after - 1].is_alphanumeric() || chars[after - 1] == '_';
            let next_word =
                after < chars.len() && (chars[after].is_alphanumeric() || chars[after] == '_');
            if prev_word != next_word {
                return true;
            }
        }
    }
    false
}

fn python_decls(text: &str) -> Vec<Decl> {
    // Indentation-based approximation of ast spans (declared).
    let lines = crate::py::splitlines(text);
    let mut decls = Vec::new();
    for (idx, line) in lines.iter().enumerate() {
        let stripped = line.trim_start_matches([' ', '\t']);
        let indent = line.len() - stripped.len();
        let rest = stripped
            .strip_prefix("async ")
            .map(|r| r.trim_start_matches([' ', '\t']))
            .unwrap_or(stripped);
        let name = ["def ", "class "].iter().find_map(|kw| {
            rest.strip_prefix(kw).and_then(|r| {
                let r = r.trim_start_matches([' ', '\t']);
                let end = r
                    .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .unwrap_or(r.len());
                if end > 0 && (r.chars().next().unwrap().is_alphabetic() || r.starts_with('_')) {
                    Some(r[..end].to_string())
                } else {
                    None
                }
            })
        });
        let Some(name) = name else { continue };
        let mut start = idx;
        while start > 0 && py_strip(&lines[start - 1]).starts_with('@') {
            start -= 1;
        }
        let mut end = idx + 1;
        for j in (idx + 1)..lines.len() {
            let l = &lines[j];
            if py_strip(l).is_empty() {
                continue;
            }
            let ind = l.len() - l.trim_start_matches([' ', '\t']).len();
            if ind > indent {
                end = j + 1;
            } else {
                break;
            }
        }
        let is_test = name.starts_with("test");
        decls.push(("def".into(), name, start, end, is_test));
    }
    decls
}

fn declarations(path: &str, text: &str) -> Vec<Decl> {
    if path.ends_with(".rs") {
        rust_decls(text)
    } else if path.ends_with(".lean") {
        lean_decls(text)
    } else if path.ends_with(".py") {
        python_decls(text)
    } else {
        Vec::new()
    }
}

fn name_matches(decl_name: &str, wanted: &str) -> bool {
    decl_name == wanted
        || decl_name.ends_with(&format!(".{wanted}"))
        || wanted.ends_with(&format!(".{decl_name}"))
}

struct Checker {
    errors: Vec<String>,
    warnings: Vec<String>,
    decl_cache: HashMap<PathBuf, Vec<Decl>>,
}

impl Checker {
    /// _resolve_link with allow_stale=false, strict_file_hash=false
    /// (the premise_stats call). Returns fresh|stale|missing|invalid.
    fn resolve_link(
        &mut self,
        root: &Path,
        leaf_id: &str,
        kind: &str,
        link: &Value,
    ) -> &'static str {
        let tag = format!("{leaf_id}.{kind}");
        let Some(obj) = link.as_obj() else {
            self.errors.push(format!(
                "{tag}: link must be an object with only file/name/sha256/decl_sha256"
            ));
            return "invalid";
        };
        if obj
            .iter()
            .any(|(k, _)| !matches!(k.as_str(), "file" | "name" | "sha256" | "decl_sha256"))
        {
            self.errors.push(format!(
                "{tag}: link must be an object with only file/name/sha256/decl_sha256"
            ));
            return "invalid";
        }
        let rel = link.get("file").and_then(|v| v.as_str());
        let name = link.get("name").and_then(|v| v.as_str());
        let (Some(rel), Some(name)) = (rel, name) else {
            self.errors
                .push(format!("{tag}: file and name are required strings"));
            return "invalid";
        };
        if rel.is_empty() || name.is_empty() {
            self.errors
                .push(format!("{tag}: file and name are required strings"));
            return "invalid";
        }
        if rel.starts_with('/') || rel.split('/').any(|p| p == "..") {
            self.errors
                .push(format!("{tag}: path must stay under root: {rel}"));
            return "invalid";
        }
        for key in ["sha256", "decl_sha256"] {
            let v = link.get(key).and_then(|v| v.as_str()).unwrap_or("");
            // Python: _HEX64.match(str(link.get(key, ""))) -- a
            // non-string str()s to something non-hex, same result.
            if !is_hex64(v) {
                self.errors.push(format!(
                    "{tag}: {key} missing/not sha256 hex (run --write-hashes after review)"
                ));
                return "invalid";
            }
        }
        let path = root.join(rel);
        if !path.is_file() {
            self.errors.push(format!("{tag}: missing file {rel}"));
            return "missing";
        }
        let raw = match std::fs::read(&path) {
            Ok(r) => r,
            Err(_) => {
                self.errors.push(format!("{tag}: missing file {rel}"));
                return "missing";
            }
        };
        let text = String::from_utf8_lossy(&raw).into_owned();
        let lines = crate::py::splitlines(&text);
        let wanted = name.rsplit("::").next().unwrap_or(name);
        let decls = self
            .decl_cache
            .entry(path.clone())
            .or_insert_with(|| declarations(rel, &text))
            .clone();
        let mut matches: Vec<Decl> = decls
            .into_iter()
            .filter(|d| name_matches(&d.1, wanted))
            .collect();
        if kind == "theorem" {
            matches.retain(|d| d.0 == "theorem" || d.0 == "lemma");
            if matches.is_empty() {
                self.errors
                    .push(format!("{tag}: no theorem/lemma {name} in {rel}"));
                return "missing";
            }
        } else if kind == "test" {
            if matches.is_empty() {
                self.errors.push(format!("{tag}: no test {name} in {rel}"));
                return "missing";
            }
            if !matches.iter().any(|d| d.4) {
                self.errors.push(format!(
                    "{tag}: {name} in {rel} is not a test (no #[test] / test_ prefix)"
                ));
                return "missing";
            }
            matches.retain(|d| d.4);
        } else if matches.is_empty() {
            self.errors
                .push(format!("{tag}: no symbol {name} in {rel}"));
            return "missing";
        }
        if kind == "theorem" {
            for (_, _, s, e, _) in &matches {
                let span = strip_lean_checker(&lines[*s..*e].join("\n"));
                if !lean_gap_search(&span).is_empty() {
                    self.errors.push(format!(
                        "{tag}: {name} span contains sorry/admit; cannot bind as proven"
                    ));
                    return "invalid";
                }
            }
        }
        let decl_hashes: HashSet<String> = matches
            .iter()
            .map(|(_, _, s, e, _)| span_hash(&lines, *s, *e))
            .collect();
        let mut stale = false;
        let want_decl = link
            .get("decl_sha256")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        if !decl_hashes.contains(want_decl) {
            self.errors.push(format!(
                "{tag}: declaration {name} in {rel} changed since binding (decl hash drift); re-read and re-bind"
            ));
            stale = true;
        }
        let want_file = link.get("sha256").and_then(|v| v.as_str()).unwrap_or("");
        if sha256_hex(&raw) != want_file {
            if stale {
                // already failing on the declaration itself
            } else {
                self.warnings.push(format!(
                    "{tag}: file {rel} changed since binding; declaration unchanged, re-read context then --write-hashes"
                ));
            }
        }
        if stale {
            "stale"
        } else {
            "fresh"
        }
    }
}

fn status_rules(status: &str) -> (&'static [&'static str], &'static [&'static str], bool) {
    match status {
        "proven" => (&["theorem"], &[], false),
        "mirrored" => (&["theorem", "code", "test"], &[], false),
        "tested" => (&["code", "test"], &["theorem"], false),
        "partial" => (&["theorem"], &[], true),
        "empirical" => (&[], &["theorem"], true),
        _ => (&[], &["theorem", "test"], true), // unlinked
    }
}

struct LeafResult {
    id: String,
    status: Value,
    /// (kind, state, count) in LINK_KINDS order, present kinds only.
    links: Vec<(String, String, i64)>,
}

fn premise_summary(results: &[LeafResult], errors: &[String], warnings: &[String]) -> Value {
    let by_status = |s: &str| {
        results
            .iter()
            .filter(|r| r.status.as_str() == Some(s))
            .count() as i64
    };
    let mut link_states: HashMap<&str, i64> = HashMap::new();
    let mut total_links: i64 = 0;
    for r in results {
        for (_, state, count) in &r.links {
            *link_states.entry(state.as_str()).or_default() += count;
            total_links += count;
        }
    }
    let mut unlinked_ids: Vec<String> = results
        .iter()
        .filter(|r| r.status.as_str() == Some("unlinked"))
        .map(|r| r.id.clone())
        .collect();
    unlinked_ids.sort();
    let mut stale_ids: Vec<String> = results
        .iter()
        .filter(|r| r.links.iter().any(|(_, s, _)| s == "stale"))
        .map(|r| r.id.clone())
        .collect();
    stale_ids.sort();
    let strs = |v: Vec<String>| Value::List(v.into_iter().map(Value::Str).collect());
    Value::Obj(vec![
        ("premise_leaves".into(), Value::Int(results.len() as i64)),
        (
            "premise_by_status".into(),
            Value::Obj(
                STATUSES
                    .iter()
                    .map(|s| (s.to_string(), Value::Int(by_status(s))))
                    .collect(),
            ),
        ),
        (
            "premise_discharged".into(),
            Value::Int(DISCHARGED.iter().map(|s| by_status(s)).sum()),
        ),
        (
            "premise_empirical".into(),
            Value::Int(by_status("empirical")),
        ),
        ("premise_unlinked".into(), Value::Int(by_status("unlinked"))),
        ("premise_links".into(), Value::Int(total_links)),
        (
            "premise_links_fresh".into(),
            Value::Int(*link_states.get("fresh").unwrap_or(&0)),
        ),
        (
            "premise_links_stale".into(),
            Value::Int(*link_states.get("stale").unwrap_or(&0)),
        ),
        (
            "premise_links_missing".into(),
            Value::Int(
                link_states.get("missing").unwrap_or(&0) + link_states.get("invalid").unwrap_or(&0),
            ),
        ),
        ("premise_errors".into(), Value::Int(errors.len() as i64)),
        ("premise_warnings".into(), Value::Int(warnings.len() as i64)),
        ("premise_ok".into(), Value::Bool(errors.is_empty())),
        ("premise_unlinked_ids".into(), strs(unlinked_ids)),
        ("premise_stale_ids".into(), strs(stale_ids)),
    ])
}

/// check_registry(data, root, allow_unlinked=true) summary.
/// (strict/allow_stale/strict_file_hash are false on the
/// premise_stats path; the standalone checker CLI is a
/// different conversion.)
pub fn check_registry_summary(data: &Value, root: &Path) -> Value {
    let mut checker = Checker {
        errors: Vec::new(),
        warnings: Vec::new(),
        decl_cache: HashMap::new(),
    };
    let schema_ok =
        data.as_obj().is_some() && data.get("schema_version") == Some(&Value::Int(SCHEMA_VERSION));
    if !schema_ok {
        // Python: ([f"registry schema_version must be 1"], [],
        // premise_summary([], [], [])) -- note summary counts
        // are computed from empty errors, so premise_errors=0.
        return premise_summary(&[], &[], &[]);
    }
    let mut unknown: Vec<String> = data
        .as_obj()
        .unwrap()
        .iter()
        .map(|(k, _)| k.clone())
        .filter(|k| !matches!(k.as_str(), "schema_version" | "source" | "leaves"))
        .collect();
    if !unknown.is_empty() {
        unknown.sort();
        checker
            .errors
            .push(format!("registry unknown keys {unknown:?}"));
    }
    if let Some(source) = data.get("source") {
        if !matches!(source, Value::Null) {
            let ok_shape =
                source.as_obj().is_some_and(|o| {
                    o.iter()
                        .all(|(k, _)| matches!(k.as_str(), "file" | "sha256"))
                }) && is_hex64(source.get("sha256").and_then(|v| v.as_str()).unwrap_or(""));
            if !ok_shape {
                checker.errors.push("source must be {file, sha256}".into());
            } else {
                let file = source.get("file").and_then(|v| v.as_str()).unwrap_or("");
                let spath = root.join(file);
                if !spath.is_file() {
                    checker.errors.push(format!("source missing file {file}"));
                } else if sha256_hex(&std::fs::read(&spath).unwrap_or_default())
                    != source.get("sha256").and_then(|v| v.as_str()).unwrap_or("")
                {
                    checker.errors.push(
                        "source document changed since transcription; re-derive leaf list".into(),
                    );
                }
            }
        }
    }
    let Some(leaves) = data.get("leaves").and_then(|v| v.as_list()) else {
        return premise_summary(&[], &[], &[]);
    };
    let mut seen: HashSet<String> = HashSet::new();
    let mut results: Vec<LeafResult> = Vec::new();
    for leaf in leaves {
        if leaf.as_obj().is_none() {
            checker.errors.push("leaf must be an object".into());
            continue;
        }
        let Some(leaf_id) = leaf.get("id").and_then(|v| v.as_str()) else {
            checker.errors.push("leaf without string id".into());
            continue;
        };
        if leaf_id.is_empty() {
            checker.errors.push("leaf without string id".into());
            continue;
        }
        let leaf_id = leaf_id.to_string();
        if seen.contains(&leaf_id) {
            checker.errors.push(format!("{leaf_id}: duplicate leaf id"));
        }
        seen.insert(leaf_id.clone());
        let mut unknown: Vec<String> = leaf
            .as_obj()
            .unwrap()
            .iter()
            .map(|(k, _)| k.clone())
            .filter(|k| {
                !matches!(
                    k.as_str(),
                    "id" | "statement" | "status" | "theorem" | "code" | "test" | "note" | "branch"
                )
            })
            .collect();
        if !unknown.is_empty() {
            unknown.sort();
            checker.errors.push(format!(
                "{leaf_id}: unknown keys {unknown:?} (a typo here would silently unbind)"
            ));
        }
        let statement_ok = leaf
            .get("statement")
            .and_then(|v| v.as_str())
            .is_some_and(|s| !py_strip(s).is_empty());
        if !statement_ok {
            checker
                .errors
                .push(format!("{leaf_id}: statement is required"));
        }
        let blob = crate::py::lower(&json::dumps(
            leaf,
            &json::DumpsOpts {
                indent: None,
                sort_keys: false,
                ensure_ascii: true,
            },
        ));
        for claim in FORBIDDEN_CLAIMS {
            if blob.contains(claim) {
                checker
                    .errors
                    .push(format!("{leaf_id}: forbidden claim {claim}"));
            }
        }
        let status = leaf.get("status").cloned().unwrap_or(Value::Null);
        let Some(status_str) = status.as_str().filter(|s| STATUSES.contains(s)) else {
            checker
                .errors
                .push(format!("{leaf_id}: unknown status {status:?}"));
            results.push(LeafResult {
                id: leaf_id,
                status,
                links: Vec::new(),
            });
            continue;
        };
        let status_str = status_str.to_string();
        let (required, forbidden, note_needed) = status_rules(&status_str);
        if note_needed {
            let note = leaf.get("note").and_then(|v| v.as_str()).unwrap_or("");
            // Python: str(leaf.get("note", "")).strip() -- a
            // non-string note str()s non-empty; mirror that.
            let note_ok = match leaf.get("note") {
                Some(Value::Str(s)) => !py_strip(s).is_empty(),
                Some(Value::Null) | None => false,
                Some(_) => true,
            };
            let _ = note;
            if !note_ok {
                checker.errors.push(format!(
                    "{leaf_id}: status {status_str} requires a note saying why / what would discharge it"
                ));
            }
        }
        let mut links: Vec<(String, String, i64)> = Vec::new();
        for kind in LINK_KINDS {
            let link = leaf.get(kind);
            let present = matches!(link, Some(v) if !matches!(v, Value::Null));
            if required.contains(kind) && !present {
                checker.errors.push(format!(
                    "{leaf_id}: status {status_str} requires a {kind} link"
                ));
            }
            if forbidden.contains(kind) && present {
                checker.errors.push(format!(
                    "{leaf_id}: status {status_str} forbids a {kind} link (reclassify the leaf)"
                ));
            }
            if present {
                let link = link.unwrap();
                let items: Vec<Value> = match link.as_list() {
                    Some(l) => l.to_vec(),
                    None => vec![link.clone()],
                };
                if items.is_empty() {
                    checker
                        .errors
                        .push(format!("{leaf_id}: {kind} link list empty"));
                }
                let states: Vec<&'static str> = items
                    .iter()
                    .map(|one| checker.resolve_link(root, &leaf_id, kind, one))
                    .collect();
                let state = if !states.is_empty() && states.iter().all(|s| *s == "fresh") {
                    "fresh"
                } else if states.contains(&"stale") {
                    "stale"
                } else {
                    states.first().copied().unwrap_or("invalid")
                };
                links.push((kind.to_string(), state.to_string(), items.len() as i64));
            }
        }
        if status_str == "empirical" && !matches!(leaf.get("test"), Some(v) if v.truthy()) {
            checker.errors.push(format!(
                "{leaf_id}: empirical requires a test link as its evidence (code alone is not measurement; else it is unlinked)"
            ));
        }
        // allow_unlinked=true, strict=false on this path.
        results.push(LeafResult {
            id: leaf_id,
            status,
            links,
        });
    }
    premise_summary(&results, &checker.errors, &checker.warnings)
}
