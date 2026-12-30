//! Std-only Rust conversion of tools/check_organization.py.
//! Same CLI, exit codes, and stdout/stderr text.  The Python regexes
//! are hand-implemented scanners with the same matching semantics
//! (see REPORT.md for the declared limits).

use mizan_gates_a::*;
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::process::ExitCode;

// Reviewed recalibration 2026-12-30 CI repair: the shipped
// corpus had grown to 163 Lean files / 6113 declarations while
// baselines remained at the 2026-12-25 snapshot, so CI failed on
// already-shipped versioned-root and standalone-refutation
// duplicates, not on a new rise in this repair. Exact measured
// values are 200 statement extra copies, 60 proof extra copies,
// and 32 full re-proof groups over 92 duplicate groups. Every
// group is named verbatim in docs/CODE_ORGANIZATION.md
// ("Reviewed organization recalibration 2026-12-30"); this is
// declared debt with zero headroom, not a claim duplication is
// good. Any further rise fails; dedup must lower these numbers.
const BASELINE_STATEMENT_EXTRA: i64 = 200;
const BASELINE_PROOF_EXTRA: i64 = 60;
const BASELINE_FULL_REPROOF_GROUPS: i64 = 32;
const LARGE: usize = 1500;

const KEYWORDS: [&str; 26] = [
    "theorem",
    "lemma",
    "def",
    "structure",
    "inductive",
    "abbrev",
    "instance",
    "namespace",
    "end",
    "section",
    "open",
    "variable",
    "forall",
    "exists",
    "fun",
    "let",
    "in",
    "if",
    "then",
    "else",
    "match",
    "with",
    "by",
    "where",
    "Prop",
    "Type", // + "Sort" below
];
const KEYWORD_SORT: &str = "Sort";

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s) || s == KEYWORD_SORT
}

/// Python `\w` (unicode word character), approximated.
fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}
/// Python `\s`, approximated (adds \x1c-\x1f).
fn is_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}
fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}
/// IDENT = \[A-Za-z_]\[\w']* ; returns end index if matched at `i`.
fn ident_end(c: &[char], i: usize) -> Option<usize> {
    if i >= c.len() || !is_ident_start(c[i]) {
        return None;
    }
    let mut j = i + 1;
    while j < c.len() && (is_word(c[j]) || c[j] == '\'') {
        j += 1;
    }
    Some(j)
}
fn slice_str(c: &[char], a: usize, b: usize) -> String {
    c[a..b].iter().collect()
}
fn starts_with(c: &[char], i: usize, pat: &str) -> bool {
    let p: Vec<char> = pat.chars().collect();
    i + p.len() <= c.len() && c[i..i + p.len()] == p[..]
}

/// Char literal regex `'(?:\\.|[^'\\])'` (DOTALL): end index at `i`.
fn char_literal_end(c: &[char], i: usize) -> Option<usize> {
    if c.get(i) != Some(&'\'') {
        return None;
    }
    match c.get(i + 1) {
        Some('\\') => {
            if i + 3 < c.len() && c[i + 3] == '\'' {
                Some(i + 4)
            } else {
                None
            }
        }
        Some(ch) if *ch != '\'' && *ch != '\\' => {
            if c.get(i + 2) == Some(&'\'') {
                Some(i + 3)
            } else {
                None
            }
        }
        _ => None,
    }
}

// ------------------------------------------------------------ strip_lean

fn strip_lean(s: &str) -> Vec<char> {
    let c: Vec<char> = s.chars().collect();
    let mut out: Vec<char> = Vec::with_capacity(c.len());
    let mut i = 0usize;
    let mut depth = 0i64;
    while i < c.len() {
        if depth > 0 {
            if starts_with(&c, i, "/-") {
                depth += 1;
                i += 2;
            } else if starts_with(&c, i, "-/") {
                depth -= 1;
                i += 2;
            } else {
                out.push(if c[i] == '\n' { '\n' } else { ' ' });
                i += 1;
            }
        } else if starts_with(&c, i, "/-") {
            depth = 1;
            i += 2;
        } else if starts_with(&c, i, "--") {
            match c[i..].iter().position(|&ch| ch == '\n') {
                Some(off) => i += off,
                None => i = c.len(),
            }
        } else if c[i] == '"' {
            let mut j = i + 1;
            while j < c.len() && c[j] != '"' {
                j += if c[j] == '\\' { 2 } else { 1 };
            }
            let j = (j + 1).min(c.len());
            out.extend_from_slice(&c[i..j]);
            i = j;
        } else if c[i] == 'r' && raw_string_open(&c, i).is_some() {
            let (hashes, open_end) = raw_string_open(&c, i).unwrap();
            // close = '"' + '#'*hashes
            let mut j = open_end;
            let mut found = None;
            while j < c.len() {
                if c[j] == '"'
                    && j + hashes < c.len()
                    && c[j + 1..=j + hashes].iter().all(|&ch| ch == '#')
                {
                    found = Some(j + hashes + 1);
                    break;
                }
                j += 1;
            }
            let j = found.unwrap_or(c.len());
            out.extend_from_slice(&c[i..j]);
            i = j;
        } else if c[i] == '\''
            && !(out
                .last()
                .map(|&ch| ch.is_alphanumeric() || ch == '_' || ch == '\'')
                .unwrap_or(false))
            && char_literal_end(&c, i).is_some()
        {
            let e = char_literal_end(&c, i).unwrap();
            out.extend_from_slice(&c[i..e]);
            i = e;
        } else {
            out.push(c[i]);
            i += 1;
        }
    }
    out
}

/// `r(#+)"` at `i`: (hash count, index just past the opening quote).
fn raw_string_open(c: &[char], i: usize) -> Option<(usize, usize)> {
    if c.get(i) != Some(&'r') {
        return None;
    }
    let mut j = i + 1;
    while j < c.len() && c[j] == '#' {
        j += 1;
    }
    if j > i + 1 && c.get(j) == Some(&'"') {
        Some((j - i - 1, j + 1))
    } else {
        None
    }
}

// --------------------------------------------------------- split_statement

fn split_statement(chunk: &[char]) -> (Vec<char>, Vec<char>) {
    let mut depth: i64 = 0;
    let mut i = 0usize;
    let mut saw_match = false;
    while i < chunk.len() {
        let ch = chunk[i];
        if ch == '"' {
            i += 1;
            while i < chunk.len() && chunk[i] != '"' {
                i += if chunk[i] == '\\' { 2 } else { 1 };
            }
        } else if ch == '\''
            && !(i > 0
                && (chunk[i - 1].is_alphanumeric() || chunk[i - 1] == '_' || chunk[i - 1] == '\''))
            && char_literal_end(chunk, i).is_some()
        {
            i += char_literal_end(chunk, i).unwrap() - i - 1;
        } else if "([{⟨".contains(ch) {
            depth += 1;
        } else if ")]}⟩".contains(ch) {
            depth -= 1;
        } else if depth == 0 && starts_with(chunk, i, ":=") {
            return (chunk[..i].to_vec(), chunk[i + 2..].to_vec());
        } else if depth == 0
            && !saw_match
            && ch == '|'
            && line_prefix_blank(chunk, i)
            && arm_ahead(chunk, i)
        {
            return (chunk[..i].to_vec(), chunk[i..].to_vec());
        } else if depth == 0
            && starts_with(chunk, i, "match")
            && (i == 0 || !(chunk[i - 1].is_alphanumeric() || chunk[i - 1] == '_'))
            && !(i + 5 < chunk.len() && (chunk[i + 5].is_alphanumeric() || chunk[i + 5] == '_'))
        {
            saw_match = true;
        }
        i += 1;
    }
    (chunk.to_vec(), Vec::new())
}

fn line_prefix_blank(c: &[char], i: usize) -> bool {
    let mut j = i;
    while j > 0 && c[j - 1] != '\n' {
        j -= 1;
    }
    c[j..i].iter().all(|&ch| is_space(ch))
}

/// Regex `\|[^|\n]*=>` at `i`.
fn arm_ahead(c: &[char], i: usize) -> bool {
    let mut j = i + 1;
    while j < c.len() && c[j] != '|' && c[j] != '\n' {
        if c[j] == '=' && c.get(j + 1) == Some(&'>') {
            return true;
        }
        j += 1;
    }
    false
}

// -------------------------------------------------------------- bound_vars

fn bound_vars(stmt: &[char]) -> HashSet<String> {
    let mut bound: HashSet<String> = HashSet::new();
    // Typed binder groups: [\(\{\[]\s*(IDENT(?:\s+IDENT)*)\s*:
    let mut i = 0usize;
    while i < stmt.len() {
        if "({[".contains(stmt[i]) {
            if let Some((idents, end)) = binder_group(stmt, i) {
                bound.extend(idents);
                i = end;
                continue;
            }
        }
        i += 1;
    }
    // (?:∀|∃|fun|λ|let)\s+(IDENT(?:\s+IDENT)*?)(?=\s*(?:,|:|∈|=>|→|:=|\())
    let mut i = 0usize;
    while i < stmt.len() {
        if let Some((idents, end)) = quantifier_binders(stmt, i) {
            bound.extend(idents);
            i = end.max(i + 1);
            continue;
        }
        i += 1;
    }
    // \|([^|]*?)=>  then findall IDENT in the group
    let mut i = 0usize;
    while i < stmt.len() {
        if stmt[i] == '|' {
            let mut j = i + 1;
            let mut found = None;
            while j < stmt.len() && stmt[j] != '|' {
                if stmt[j] == '=' && stmt.get(j + 1) == Some(&'>') {
                    found = Some(j);
                    break;
                }
                j += 1;
            }
            if let Some(arrow) = found {
                let group = &stmt[i + 1..arrow];
                let mut k = 0usize;
                while k < group.len() {
                    if let Some(e) = ident_end(group, k) {
                        bound.insert(slice_str(group, k, e));
                        k = e;
                    } else {
                        k += 1;
                    }
                }
                i = arrow + 2;
                continue;
            }
        }
        i += 1;
    }
    bound.retain(|b| !is_keyword(b));
    bound
}

/// Parse `IDENT(\s+IDENT)*` starting at `i`; returns the list of
/// (name, end_index) in greedy order.
fn ident_list(c: &[char], i: usize) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    let mut pos = i;
    while let Some(e) = ident_end(c, pos) {
        out.push((slice_str(c, pos, e), e));
        // \s+IDENT extension
        let mut j = e;
        let mut saw_space = false;
        while j < c.len() && is_space(c[j]) {
            saw_space = true;
            j += 1;
        }
        if saw_space && ident_end(c, j).is_some() {
            pos = j;
        } else {
            break;
        }
    }
    out
}

fn binder_group(c: &[char], i: usize) -> Option<(Vec<String>, usize)> {
    // c[i] is one of ([{
    let mut p = i + 1;
    while p < c.len() && is_space(c[p]) {
        p += 1;
    }
    let idents = ident_list(c, p);
    if idents.is_empty() {
        return None;
    }
    // Greedy list first, backtrack to shorter.
    for take in (1..=idents.len()).rev() {
        let mut q = idents[take - 1].1;
        while q < c.len() && is_space(c[q]) {
            q += 1;
        }
        if c.get(q) == Some(&':') {
            return Some((
                idents[..take].iter().map(|(n, _)| n.clone()).collect(),
                q + 1,
            ));
        }
    }
    None
}

fn quantifier_binders(c: &[char], i: usize) -> Option<(Vec<String>, usize)> {
    let kw_len = if starts_with(c, i, "∀") || starts_with(c, i, "∃") || starts_with(c, i, "λ")
    {
        1
    } else if starts_with(c, i, "fun") || starts_with(c, i, "let") {
        3
    } else {
        return None;
    };
    let mut p = i + kw_len;
    if p >= c.len() || !is_space(c[p]) {
        return None;
    }
    while p < c.len() && is_space(c[p]) {
        p += 1;
    }
    let idents = ident_list(c, p);
    if idents.is_empty() {
        return None;
    }
    // Non-greedy: shortest list whose lookahead matches.
    for take in 1..=idents.len() {
        let end = idents[take - 1].1;
        let mut q = end;
        while q < c.len() && is_space(c[q]) {
            q += 1;
        }
        let lookahead = matches!(
            c.get(q),
            Some(',') | Some(':') | Some('∈') | Some('→') | Some('(')
        ) || starts_with(c, q, "=>")
            || starts_with(c, q, ":=");
        if lookahead {
            return Some((idents[..take].iter().map(|(n, _)| n.clone()).collect(), end));
        }
    }
    None
}

// ----------------------------------------------------------------- qualify

fn qualify(
    stmt: &[char],
    namespace: &[String],
    registry: &HashSet<String>,
    aliases: &HashMap<(String, String), String>,
    opens: &[String],
    bound: &HashSet<String>,
) -> String {
    let mut prefixes: Vec<String> = (0..=namespace.len())
        .rev()
        .map(|i| namespace[..i].join("."))
        .collect();
    prefixes.extend(opens.iter().cloned());

    // Split on string literals ("(?:\\.|[^"\\])*") — note: no DOTALL,
    // so a backslash-newline breaks the literal match.
    let mut out = String::new();
    let mut i = 0usize;
    let mut part_start = 0usize;
    while i < stmt.len() {
        if stmt[i] == '"' {
            if let Some(end) = string_literal_end(stmt, i) {
                out.push_str(&repl_part(
                    &stmt[part_start..i],
                    &prefixes,
                    registry,
                    aliases,
                    bound,
                ));
                out.extend(&stmt[i..end]);
                i = end;
                part_start = end;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(&repl_part(
        &stmt[part_start..],
        &prefixes,
        registry,
        aliases,
        bound,
    ));
    out
}

fn string_literal_end(c: &[char], i: usize) -> Option<usize> {
    // c[i] == '"'; pattern "(?:\\.|[^"\\])*" without DOTALL.
    let mut j = i + 1;
    loop {
        match c.get(j) {
            None => return None,
            Some('"') => return Some(j + 1),
            Some('\\') => match c.get(j + 1) {
                Some(ch) if *ch != '\n' => j += 2,
                _ => return None,
            },
            Some(_) => j += 1,
        }
    }
}

fn repl_part(
    part: &[char],
    prefixes: &[String],
    registry: &HashSet<String>,
    aliases: &HashMap<(String, String), String>,
    bound: &HashSet<String>,
) -> String {
    let mut out = String::new();
    let mut i = 0usize;
    while i < part.len() {
        let prev_ok =
            i == 0 || !(is_word(part[i - 1]) || part[i - 1] == '.' || part[i - 1] == '\'');
        if prev_ok {
            if let Some(mut end) = ident_end(part, i) {
                // (?:\.IDENT)*
                loop {
                    if part.get(end) == Some(&'.') {
                        if let Some(e2) = ident_end(part, end + 1) {
                            end = e2;
                            continue;
                        }
                    }
                    break;
                }
                let tok = slice_str(part, i, end);
                out.push_str(&repl_token(
                    &tok, part, end, prefixes, registry, aliases, bound,
                ));
                i = end;
                continue;
            }
        }
        out.push(part[i]);
        i += 1;
    }
    out
}

fn repl_token(
    tok: &str,
    part: &[char],
    end: usize,
    prefixes: &[String],
    registry: &HashSet<String>,
    aliases: &HashMap<(String, String), String>,
    bound: &HashSet<String>,
) -> String {
    if bound.contains(tok) || is_keyword(tok) {
        return tok.to_string();
    }
    // Named argument / field name: part[end:].lstrip().startswith(":=")
    let mut q = end;
    while q < part.len() && is_space(part[q]) {
        q += 1;
    }
    if starts_with(part, q, ":=") {
        return tok.to_string();
    }
    for prefix in prefixes {
        let cand = if prefix.is_empty() {
            tok.to_string()
        } else {
            format!("{prefix}.{tok}")
        };
        if registry.contains(&cand) {
            return cand;
        }
        if let Some(target) = aliases.get(&(prefix.clone(), tok.to_string())) {
            return target.clone();
        }
    }
    tok.to_string()
}

// -------------------------------------------------------------- lean_decls

const MODIFIERS: [&str; 5] = ["private", "protected", "noncomputable", "partial", "unsafe"];

/// Declaration prefix `(?:@\[[^\]]*\][ \t]*)*(?:(?:private|...)[ \t]+)*`
/// followed by one of `keywords` and a word boundary, at line start
/// `pos`.  Returns (keyword, index just past keyword).  Backtracking
/// order follows the regex: more attributes/modifiers first.
fn decl_at(c: &[char], pos: usize, keywords: &[&str]) -> Option<(String, usize)> {
    // All attribute-sequence ends, longest first.
    let mut attr_ends = vec![pos];
    let mut p = pos;
    while let Some(e) = attribute_end(c, p) {
        attr_ends.push(e);
        p = e;
    }
    for &ae in attr_ends.iter().rev() {
        // All modifier-sequence ends from ae, longest first.
        let mut mod_ends = vec![ae];
        let mut q = ae;
        while let Some(e) = modifier_end(c, q) {
            mod_ends.push(e);
            q = e;
        }
        for &me in mod_ends.iter().rev() {
            for kw in keywords {
                if starts_with(c, me, kw) {
                    let end = me + kw.chars().count();
                    let boundary = end >= c.len() || !is_word(c[end]);
                    if boundary {
                        return Some((kw.to_string(), end));
                    }
                }
            }
        }
    }
    None
}

/// `@\[[^\]]*\][ \t]*` at `p`.
fn attribute_end(c: &[char], p: usize) -> Option<usize> {
    if c.get(p) != Some(&'@') || c.get(p + 1) != Some(&'[') {
        return None;
    }
    let mut j = p + 2;
    while j < c.len() && c[j] != ']' {
        j += 1;
    }
    if j >= c.len() {
        return None;
    }
    j += 1;
    while j < c.len() && (c[j] == ' ' || c[j] == '\t') {
        j += 1;
    }
    Some(j)
}

/// `(?:private|protected|noncomputable|partial|unsafe)[ \t]+` at `p`.
fn modifier_end(c: &[char], p: usize) -> Option<usize> {
    for m in MODIFIERS {
        if starts_with(c, p, m) {
            let mut j = p + m.len();
            if j < c.len() && (c[j] == ' ' || c[j] == '\t') {
                while j < c.len() && (c[j] == ' ' || c[j] == '\t') {
                    j += 1;
                }
                return Some(j);
            }
        }
    }
    None
}

fn line_starts(c: &[char]) -> Vec<usize> {
    let mut out = vec![0usize];
    for (i, &ch) in c.iter().enumerate() {
        if ch == '\n' && i + 1 < c.len() {
            out.push(i + 1);
        }
    }
    out
}

fn py_strip(c: &[char]) -> &[char] {
    let mut a = 0;
    let mut b = c.len();
    while a < b && is_space(c[a]) {
        a += 1;
    }
    while b > a && is_space(c[b - 1]) {
        b -= 1;
    }
    &c[a..b]
}

fn py_split(s: &str) -> Vec<String> {
    s.split(|ch: char| is_space(ch))
        .filter(|t| !t.is_empty())
        .map(|t| t.to_string())
        .collect()
}

#[derive(Clone)]
struct Decl {
    file: String,
    name: String,
    stmt: String,
    alias: bool,
    #[allow(dead_code)]
    proof_len: usize,
}

fn lean_decls(root: &Path) -> Result<Vec<Decl>, String> {
    let mut decls = Vec::new();
    let lean_dir = root.join("lean");
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    if let Ok(rd) = std::fs::read_dir(&lean_dir) {
        for e in rd.filter_map(|e| e.ok()) {
            let p = e.path();
            if p.file_name()
                .map(|n| n.to_string_lossy().ends_with(".lean"))
                .unwrap_or(false)
            {
                files.push(p);
            }
        }
    }
    files.sort();
    for f in &files {
        let fname = f
            .file_name()
            .map(|n| n.to_string_lossy().to_string())
            .unwrap_or_default();
        let text = read_text_py(f).map_err(|e| format!("{}: {}", f.display(), e))?;
        let code = strip_lean(&text);
        let starts_kw = [
            "theorem",
            "lemma",
            "def",
            "structure",
            "inductive",
            "abbrev",
            "instance",
        ];
        let mut starts: Vec<usize> = Vec::new();
        for pos in line_starts(&code) {
            if decl_at(&code, pos, &starts_kw).is_some() {
                starts.push(pos);
            }
        }
        starts.push(code.len());
        let next_start: HashMap<usize, usize> = starts.windows(2).map(|w| (w[0], w[1])).collect();

        // events: (pos, kind, rest) — group 1 first, then group 2,
        // stable-sorted by pos, as in the Python.
        let mut events: Vec<(usize, String, String)> = Vec::new();
        for pos in line_starts(&code) {
            if let Some((kind, end)) = decl_at(
                &code,
                pos,
                &[
                    "namespace",
                    "section",
                    "end",
                    "open",
                    "variable",
                    "theorem",
                    "lemma",
                ],
            ) {
                let mut p = end;
                while p < code.len() && (code[p] == ' ' || code[p] == '\t') {
                    p += 1;
                }
                let mut q = p;
                while q < code.len() && code[q] != '\n' {
                    q += 1;
                }
                let rest: String = py_strip(&code[p..q]).iter().collect();
                events.push((pos, kind, rest));
            }
        }
        for pos in line_starts(&code) {
            if let Some((kind, end)) = decl_at(
                &code,
                pos,
                &["def", "structure", "inductive", "abbrev", "instance"],
            ) {
                // \s+([^\s\(\{\[:]+)
                let mut p = end;
                if p < code.len() && is_space(code[p]) {
                    while p < code.len() && is_space(code[p]) {
                        p += 1;
                    }
                    let mut q = p;
                    while q < code.len() && !is_space(code[q]) && !"({[:".contains(code[q]) {
                        q += 1;
                    }
                    if q > p {
                        events.push((pos, kind, slice_str(&code, p, q)));
                    }
                }
            }
        }
        events.sort_by_key(|e| e.0); // stable

        let mut stack: Vec<(String, String)> = Vec::new();
        let mut registry: HashSet<String> = HashSet::new();
        let mut aliases: HashMap<(String, String), String> = HashMap::new();
        let mut opens: Vec<String> = Vec::new();
        let mut variables: HashSet<String> = HashSet::new();

        for (pos, kind, rest) in &events {
            let pos = *pos;
            match kind.as_str() {
                "namespace" | "section" => {
                    let name = py_split(rest).into_iter().next().unwrap_or_default();
                    stack.push((kind.clone(), name));
                }
                "end" => {
                    let name = py_split(rest).into_iter().next().unwrap_or_default();
                    if name.is_empty() {
                        stack.pop();
                    } else if stack.iter().any(|(_, n)| *n == name) {
                        while stack.last().map(|(_, n)| n != &name).unwrap_or(false) {
                            stack.pop();
                        }
                        stack.pop();
                    }
                }
                "open" => {
                    for t in py_split(rest) {
                        if is_dotted_ident(&t) {
                            opens.push(t);
                        }
                    }
                }
                "variable" => {
                    let rest_chars: Vec<char> = rest.chars().collect();
                    variables.extend(bound_vars(&rest_chars));
                }
                "def" | "structure" | "inductive" | "abbrev" | "instance" => {
                    let namespace: Vec<String> = stack
                        .iter()
                        .filter(|(k, _)| k == "namespace")
                        .map(|(_, n)| n.clone())
                        .collect();
                    let mut parts = namespace.clone();
                    parts.push(rest.clone());
                    let qualified = parts.join(".");
                    registry.insert(qualified.clone());
                    if kind == "inductive" {
                        // chunk = code[pos:starts[bisect_right(starts, pos)]]
                        let idx = starts.partition_point(|&s| s <= pos);
                        let chunk_end = starts.get(idx).copied().unwrap_or(code.len());
                        let chunk = &code[pos..chunk_end];
                        let mut i = 0usize;
                        while i < chunk.len() {
                            if chunk[i] == '|' {
                                let mut j = i + 1;
                                while j < chunk.len() && is_space(chunk[j]) {
                                    j += 1;
                                }
                                if let Some(e) = ident_end(chunk, j) {
                                    let ctor_name = slice_str(chunk, j, e);
                                    let ctor = format!("{qualified}.{ctor_name}");
                                    registry.insert(ctor.clone());
                                    aliases.insert((namespace.join("."), ctor_name), ctor);
                                    i = e;
                                    continue;
                                }
                            }
                            i += 1;
                        }
                    }
                }
                "theorem" | "lemma" => {
                    // m = re.match(r'[^\s\(\{\[:]+', rest)
                    let rest_chars: Vec<char> = rest.chars().collect();
                    let mut q = 0usize;
                    while q < rest_chars.len()
                        && !is_space(rest_chars[q])
                        && !"({[:".contains(rest_chars[q])
                    {
                        q += 1;
                    }
                    if q == 0 {
                        continue;
                    }
                    let name = slice_str(&rest_chars, 0, q);
                    let chunk_end = next_start.get(&pos).copied().unwrap_or(code.len());
                    let chunk: Vec<char> = py_strip(&code[pos..chunk_end]).to_vec();
                    let (stmt_raw, proof_raw) = split_statement(&chunk);
                    // stmt = re.sub(r'\s+', ' ', stmt_raw).strip()
                    let mut stmt_chars: Vec<char> = Vec::new();
                    let mut in_ws = false;
                    for &ch in &stmt_raw {
                        if is_space(ch) {
                            if !in_ws {
                                stmt_chars.push(' ');
                            }
                            in_ws = true;
                        } else {
                            stmt_chars.push(ch);
                            in_ws = false;
                        }
                    }
                    let stmt_chars: Vec<char> = py_strip(&stmt_chars).to_vec();
                    let stmt_chars = replace_header(&stmt_chars);
                    // proof = re.sub(r'#print axioms.*', '', proof, DOTALL).strip()
                    let proof_str: String = proof_raw.iter().collect();
                    let proof_cut = match proof_str.find("#print axioms") {
                        Some(idx) => &proof_str[..idx],
                        None => &proof_str[..],
                    };
                    let proof_chars: Vec<char> = proof_cut.chars().collect();
                    let proof: Vec<char> = py_strip(&proof_chars).to_vec();
                    let proof_len = proof.len();
                    let alias = proof_len < 180
                        && !starts_with(&proof, 0, "by")
                        && proof.first() != Some(&'|');
                    let namespace: Vec<String> = stack
                        .iter()
                        .filter(|(k, _)| k == "namespace")
                        .map(|(_, n)| n.clone())
                        .collect();
                    let mut bound = variables.clone();
                    bound.extend(bound_vars(&stmt_chars));
                    let stmt =
                        qualify(&stmt_chars, &namespace, &registry, &aliases, &opens, &bound);
                    decls.push(Decl {
                        file: fname.clone(),
                        name,
                        stmt,
                        alias,
                        proof_len,
                    });
                }
                _ => {}
            }
        }
    }
    Ok(decls)
}

fn is_dotted_ident(s: &str) -> bool {
    // re.fullmatch(IDENT + r'(?:\.' + IDENT + r')*', s)
    let c: Vec<char> = s.chars().collect();
    let mut i = match ident_end(&c, 0) {
        Some(e) => e,
        None => return false,
    };
    while i < c.len() {
        if c[i] != '.' {
            return false;
        }
        match ident_end(&c, i + 1) {
            Some(e) => i = e,
            None => return false,
        }
    }
    true
}

/// `re.sub(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|...)\s+)*(?:theorem|lemma)\s+[^\s\(\{\[:]+',
///         'theorem _', stmt)` on the whitespace-collapsed statement.
fn replace_header(stmt: &[char]) -> Vec<char> {
    // Attribute ends with \s* after ']' (collapsed stmt: spaces).
    let attr_end = |c: &[char], p: usize| -> Option<usize> {
        if c.get(p) != Some(&'@') || c.get(p + 1) != Some(&'[') {
            return None;
        }
        let mut j = p + 2;
        while j < c.len() && c[j] != ']' {
            j += 1;
        }
        if j >= c.len() {
            return None;
        }
        j += 1;
        while j < c.len() && is_space(c[j]) {
            j += 1;
        }
        Some(j)
    };
    let mod_end = |c: &[char], p: usize| -> Option<usize> {
        for m in MODIFIERS {
            if starts_with(c, p, m) {
                let mut j = p + m.len();
                if j < c.len() && is_space(c[j]) {
                    while j < c.len() && is_space(c[j]) {
                        j += 1;
                    }
                    return Some(j);
                }
            }
        }
        None
    };
    let mut attr_ends = vec![0usize];
    let mut p = 0usize;
    while let Some(e) = attr_end(stmt, p) {
        attr_ends.push(e);
        p = e;
    }
    for &ae in attr_ends.iter().rev() {
        let mut mod_ends = vec![ae];
        let mut q = ae;
        while let Some(e) = mod_end(stmt, q) {
            mod_ends.push(e);
            q = e;
        }
        for &me in mod_ends.iter().rev() {
            for kw in ["theorem", "lemma"] {
                if starts_with(stmt, me, kw) {
                    let mut j = me + kw.len();
                    if j < stmt.len() && is_space(stmt[j]) {
                        while j < stmt.len() && is_space(stmt[j]) {
                            j += 1;
                        }
                        let mut k = j;
                        while k < stmt.len() && !is_space(stmt[k]) && !"({[:".contains(stmt[k]) {
                            k += 1;
                        }
                        if k > j {
                            let mut out: Vec<char> = "theorem _".chars().collect();
                            out.extend_from_slice(&stmt[k..]);
                            return out;
                        }
                    }
                }
            }
        }
    }
    stmt.to_vec()
}

// ---------------------------------------------------------- duplicate_counts

struct Counts {
    groups: usize,
    statement_extra: usize,
    proof_extra: usize,
    full_reproof_groups: usize,
    aliases: usize,
    dup: Vec<Vec<Decl>>,
}

fn duplicate_counts(decls: &[Decl]) -> Counts {
    // Insertion-ordered groups by statement text.
    let mut order: Vec<String> = Vec::new();
    let mut groups: HashMap<String, Vec<Decl>> = HashMap::new();
    for d in decls {
        if !groups.contains_key(&d.stmt) {
            order.push(d.stmt.clone());
        }
        groups.entry(d.stmt.clone()).or_default().push(d.clone());
    }
    let dup: Vec<Vec<Decl>> = order
        .iter()
        .filter_map(|k| groups.get(k))
        .filter(|v| v.len() > 1)
        .cloned()
        .collect();
    Counts {
        groups: dup.len(),
        statement_extra: dup.iter().map(|v| v.len() - 1).sum(),
        proof_extra: dup
            .iter()
            .map(|v| v.iter().filter(|d| !d.alias).count().saturating_sub(1))
            .sum(),
        full_reproof_groups: dup
            .iter()
            .filter(|v| v.iter().filter(|d| !d.alias).count() >= 2)
            .count(),
        aliases: dup
            .iter()
            .flat_map(|v| v.iter())
            .filter(|d| d.alias)
            .count(),
        dup,
    }
}

fn run(report: bool, top: i64) -> Result<i32, String> {
    let root = gate_root();
    let decls = lean_decls(&root)?;
    let counts = duplicate_counts(&decls);
    let extra = counts.statement_extra;
    let full_groups = counts.full_reproof_groups;
    let aliases = counts.aliases;

    // rust = sorted((ROOT/'crates').glob('**/*.rs'))  — Path ordering
    // compares component tuples, not the joined string.
    let mut rust_files = Vec::new();
    walk_suffix(&root.join("crates"), ".rs", &mut rust_files);
    rust_files.sort_by(|a, b| {
        let ac: Vec<String> = a
            .components()
            .map(|c| c.as_os_str().to_string_lossy().to_string())
            .collect();
        let bc: Vec<String> = b
            .components()
            .map(|c| c.as_os_str().to_string_lossy().to_string())
            .collect();
        ac.cmp(&bc)
    });
    let mut sizes: Vec<(String, usize)> = Vec::new();
    for p in &rust_files {
        let raw = std::fs::read(p).unwrap_or_default();
        // read_text(errors='ignore'): invalid utf-8 dropped; lossy
        // replacement preserves every newline byte, so the
        // splitlines count is the same.
        let text = String::from_utf8_lossy(&raw);
        let text = universal_newlines(&text);
        sizes.push((rel_str(&root, p), splitlines_count(&text)));
    }
    let large: Vec<&(String, usize)> = sizes.iter().filter(|(_, v)| *v >= LARGE).collect();

    let lean_count = {
        let mut n = 0usize;
        if let Ok(rd) = std::fs::read_dir(root.join("lean")) {
            for e in rd.filter_map(|e| e.ok()) {
                if e.path()
                    .file_name()
                    .map(|nm| nm.to_string_lossy().ends_with(".lean"))
                    .unwrap_or(false)
                {
                    n += 1;
                }
            }
        }
        n
    };
    println!("lean files: {lean_count}");
    println!("lean theorems: {}", decls.len());
    println!("exact duplicate statement groups: {}", counts.groups);
    println!(
        "statement extra copies (restated semantic names): {extra} (baseline {BASELINE_STATEMENT_EXTRA})"
    );
    println!(
        "proof extra copies (extra full proofs, debt): {} (baseline {})",
        counts.proof_extra, BASELINE_PROOF_EXTRA
    );
    println!("duplicate declarations that are short aliases: {aliases}");
    println!(
        "groups with >=2 full re-proofs: {full_groups} (baseline {BASELINE_FULL_REPROOF_GROUPS})"
    );
    println!(
        "rust files: {}; lines: {}; large >={}: {}",
        rust_files.len(),
        sizes.iter().map(|(_, v)| v).sum::<usize>(),
        LARGE,
        large.len()
    );
    // sorted(large.items(), key=lambda kv: -kv[1])[:top] — stable.
    let mut large_sorted: Vec<&(String, usize)> = large.clone();
    large_sorted.sort_by_key(|a| std::cmp::Reverse(a.1));
    for (k, v) in large_sorted.iter().take(slice_len(large_sorted.len(), top)) {
        println!("  {v:5} {k}");
    }
    if report {
        println!("top duplicate statement groups:");
        let mut dup_sorted: Vec<&Vec<Decl>> = counts.dup.iter().collect();
        dup_sorted.sort_by_key(|a| std::cmp::Reverse(a.len())); // stable
        for v in dup_sorted.iter().take(slice_len(dup_sorted.len(), top)) {
            let tuples: Vec<String> = v
                .iter()
                .map(|d| {
                    format!(
                        "({}, {}, {})",
                        py_repr_str(&d.file),
                        py_repr_str(&d.name),
                        py_repr_str(if d.alias { "alias" } else { "full" })
                    )
                })
                .collect();
            println!("  [{}]", tuples.join(", "));
        }
    }
    let mut errors: Vec<&str> = Vec::new();
    if extra as i64 > BASELINE_STATEMENT_EXTRA {
        errors.push(
            "Lean statement extra copies rose above baseline (reviewed bump must name groups)",
        );
    }
    if counts.proof_extra as i64 > BASELINE_PROOF_EXTRA {
        errors.push("Lean proof extra copies rose above baseline");
    }
    if full_groups as i64 > BASELINE_FULL_REPROOF_GROUPS {
        errors.push("Lean full re-proof groups rose above baseline");
    }
    for e in &errors {
        eprintln!("FAIL {e}");
    }
    if errors.is_empty() {
        println!("ORGANIZATION RATCHET OK: duplication did not rise; lower baseline after dedup");
    }
    Ok(if errors.is_empty() { 0 } else { 1 })
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let specs = [
        OptSpec {
            long: "report",
            takes_value: false,
        },
        OptSpec {
            long: "top",
            takes_value: true,
        },
    ];
    match parse_args(
        "check_organization.py",
        "[-h] [--report] [--top TOP]",
        &specs,
        &argv,
    ) {
        ParseOutcome::Help => {
            print!(
                "usage: check_organization.py [-h] [--report] [--top TOP]\n\
                 \n\
                 options:\n\
                 \x20 -h, --help  show this help message and exit\n\
                 \x20 --report\n\
                 \x20 --top TOP\n"
            );
            ExitCode::from(0)
        }
        ParseOutcome::Error(text) => {
            eprint!("{text}");
            ExitCode::from(2)
        }
        ParseOutcome::Ok(found) => {
            let report = found.iter().any(|(n, _)| n == "report");
            let mut top: i64 = 20;
            for (n, v) in &found {
                if n == "top" {
                    match v.as_deref().and_then(py_int) {
                        Some(parsed) => top = parsed,
                        None => {
                            eprint!(
                                "usage: check_organization.py [-h] [--report] [--top TOP]\n\
                                 check_organization.py: error: argument --top: invalid int value: {}\n",
                                py_repr_str(v.as_deref().unwrap_or(""))
                            );
                            return ExitCode::from(2);
                        }
                    }
                }
            }
            match run(report, top) {
                Ok(code) => ExitCode::from(code as u8),
                Err(msg) => {
                    eprintln!("{msg}");
                    ExitCode::from(1)
                }
            }
        }
    }
}
