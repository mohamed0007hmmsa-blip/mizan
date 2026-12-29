//! Declaration-span extraction, mirroring check_premise_registry.py:
//! Rust items by brace balance over comment/string-stripped text,
//! Lean declarations to the next top-level declaration, and Python
//! def/class spans.
//!
//! Python spans: CPython uses `ast` (exact).  Here they are derived
//! by indentation with bracket/string/comment awareness, which
//! agrees with `ast` on conventionally formatted code (the test
//! fixtures and any linked test file); exotic layouts (a def whose
//! body is only a multiline string dedented past the def, semicolon
//! suites on the def line, decorators separated by blank lines)
//! are a declared limit in REPORT.md.  No real registry link points
//! at a .py file today (172 links: 121 .lean, 51 .rs).

use crate::pytext::{rstrip, splitlines, strip};
use crate::regex::Regex;
use crate::sha256::sha256_hex;

#[derive(Debug, Clone)]
pub struct Decl {
    pub kind: String,
    pub name: String,
    pub start: usize, // 0-based line, inclusive
    pub end: usize,   // 0-based line, exclusive
    pub is_test: bool,
}

fn blank(text: &str, spans: &[(usize, usize)]) -> String {
    let mut chars: Vec<char> = text.chars().collect();
    for &(a, b) in spans {
        let end = b.min(chars.len());
        for slot in chars.iter_mut().take(end).skip(a) {
            if *slot != '\n' {
                *slot = ' ';
            }
        }
    }
    chars.into_iter().collect()
}

fn starts_with(chars: &[char], i: usize, pat: &str) -> bool {
    let pat: Vec<char> = pat.chars().collect();
    i + pat.len() <= chars.len() && chars[i..i + pat.len()] == pat[..]
}

fn find_from(chars: &[char], from: usize, pat: &str) -> Option<usize> {
    let pat: Vec<char> = pat.chars().collect();
    if pat.is_empty() || from + pat.len() > chars.len() {
        return None;
    }
    (from..=chars.len() - pat.len()).find(|&i| chars[i..i + pat.len()] == pat[..])
}

/// Blank //, /* */, strings, raw strings, char literals.
pub fn strip_rust(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut spans = Vec::new();
    let mut i = 0;
    while i < n {
        if starts_with(&chars, i, "//") {
            let j = find_from(&chars, i, "\n").unwrap_or(n);
            spans.push((i, j));
            i = j;
        } else if starts_with(&chars, i, "/*") {
            let (mut depth, mut j) = (1usize, i + 2);
            while j < n && depth > 0 {
                if starts_with(&chars, j, "/*") {
                    depth += 1;
                    j += 2;
                } else if starts_with(&chars, j, "*/") {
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
            let (mut j, mut hashes) = (i, 0usize);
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
                    let end_pat = format!("\"{}", "#".repeat(hashes));
                    j = match find_from(&chars, j, &end_pat) {
                        Some(end) => end + 1 + hashes,
                        None => n,
                    };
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

/// Blank --, nested /- -/, and string contents (premise gate form).
pub fn strip_lean(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut spans = Vec::new();
    let mut i = 0;
    while i < n {
        if starts_with(&chars, i, "--") {
            let j = find_from(&chars, i, "\n").unwrap_or(n);
            spans.push((i, j));
            i = j;
        } else if starts_with(&chars, i, "/-") {
            let (mut depth, mut j) = (1usize, i + 2);
            while j < n && depth > 0 {
                if starts_with(&chars, j, "/-") {
                    depth += 1;
                    j += 2;
                } else if starts_with(&chars, j, "-/") {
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
            spans.push((i, j));
            i = j;
        } else {
            i += 1;
        }
    }
    blank(text, &spans)
}

/// Strip Lean comments AND string literals (2026-12-29 red H1:
/// a `/-` inside a string must not open a fake comment hiding
/// native_decide, and theorem-shaped text inside strings must
/// not inflate counts).
pub fn strip_lean_comments_audit(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut out: Vec<char> = Vec::with_capacity(n);
    let (mut i, mut depth, mut in_str) = (0usize, 0usize, false);
    while i < n {
        if in_str {
            out.push(if chars[i] == '\n' { '\n' } else { ' ' });
            if chars[i] == '\\' && i + 1 < n {
                out.push(' ');
                i += 2;
                continue;
            }
            if chars[i] == '"' {
                in_str = false;
            }
            i += 1;
        } else if depth > 0 {
            if starts_with(&chars, i, "/-") {
                depth += 1;
                i += 2;
            } else if starts_with(&chars, i, "-/") {
                depth -= 1;
                i += 2;
            } else {
                out.push(if chars[i] == '\n' { '\n' } else { ' ' });
                i += 1;
            }
        } else if starts_with(&chars, i, "/-") {
            depth = 1;
            i += 2;
        } else if starts_with(&chars, i, "--") {
            i = find_from(&chars, i, "\n").unwrap_or(n);
        } else if chars[i] == '"' {
            in_str = true;
            out.push(' ');
            i += 1;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out.into_iter().collect()
}

/// `Hash of original lines[start:end], each rstripped, joined by \n.`
pub fn span_hash(lines: &[String], start: usize, end: usize) -> String {
    let body: Vec<&str> = lines[start..end].iter().map(|l| rstrip(l)).collect();
    sha256_hex(body.join("\n").as_bytes())
}

fn attr_start(lines: &[String], idx: usize) -> usize {
    let mut start = idx;
    while start > 0 {
        let prev = strip(&lines[start - 1]);
        if ["#[", "///", "//!", "@[", "/--"]
            .iter()
            .any(|p| prev.starts_with(p))
        {
            start -= 1;
        } else {
            break;
        }
    }
    start
}

pub fn rust_decls(text: &str) -> Vec<Decl> {
    let item = Regex::new(
        r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?(fn|struct|enum|trait|impl|mod|const|static|type)\s+([A-Za-z_][A-Za-z0-9_]*)",
    );
    let test_attr = Regex::new(r"#\[\s*(?:\w+::)*test\b");
    let clean = strip_rust(text);
    let lines = splitlines(text);
    let clean_lines = splitlines(&clean);
    let mut decls = Vec::new();
    for (idx, line) in clean_lines.iter().enumerate() {
        let Some(m) = item.match_at_start(line) else {
            continue;
        };
        let kind = m.group(1).unwrap_or_default();
        let name = m.group(2).unwrap_or_default();
        let (mut depth, mut seen_brace, mut end) = (0i64, false, clean_lines.len());
        'outer: for (j, clean_line) in clean_lines.iter().enumerate().skip(idx) {
            for ch in clean_line.chars() {
                match ch {
                    '{' => {
                        depth += 1;
                        seen_brace = true;
                    }
                    '}' => depth -= 1,
                    ';' if depth == 0 && !seen_brace => {
                        end = j + 1;
                        break 'outer;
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
        let is_test = test_attr.is_match(&attrs);
        decls.push(Decl {
            kind,
            name,
            start,
            end,
            is_test,
        });
    }
    decls
}

pub fn lean_decls(text: &str) -> Vec<Decl> {
    let decl_re = Regex::new(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*(theorem|lemma|def|structure|inductive|instance|abbrev)\s+([A-Za-z_][A-Za-z0-9_.']*)",
    );
    let top_re = Regex::new(
        r"^(?:theorem|lemma|def|structure|inductive|instance|abbrev|namespace|end|section|variable|open|import|axiom|@\[|/--|/-!)\b",
    );
    let clean = strip_lean(text);
    let lines = splitlines(text);
    let clean_lines = splitlines(&clean);
    let mut starts = Vec::new();
    for (idx, line) in clean_lines.iter().enumerate() {
        if let Some(m) = decl_re.match_at_start(line) {
            starts.push((
                idx,
                m.group(1).unwrap_or_default(),
                m.group(2).unwrap_or_default(),
            ));
        }
    }
    starts
        .into_iter()
        .map(|(idx, kind, name)| {
            let mut end = clean_lines.len();
            for (j, clean_line) in clean_lines.iter().enumerate().skip(idx + 1) {
                if top_re.match_at_start(clean_line).is_some() {
                    end = j;
                    break;
                }
            }
            Decl {
                kind,
                name,
                start: attr_start(&lines, idx),
                end,
                is_test: false,
            }
        })
        .collect()
}

/// Python def/class spans by indentation (see module note).
pub fn python_decls(text: &str) -> Vec<Decl> {
    let lines = splitlines(text);
    // Per line: is it inside a multiline string / bracket
    // continuation at its start, and its bracket delta outside
    // strings/comments.  A small scanner over the whole text.
    let (continuation, code_lines) = python_line_info(&lines);
    let def_re = Regex::new(r"^(\s*)(?:async\s+)?(def|class)\s+([A-Za-z_][A-Za-z0-9_]*)");
    struct Found {
        name: String,
        indent: usize,
        def_line: usize,
        start: usize,
        end: usize,
        depth: usize,
    }
    let mut found: Vec<Found> = Vec::new();
    for idx in 0..lines.len() {
        if continuation[idx] {
            continue;
        }
        let Some(m) = def_re.match_at_start(&code_lines[idx]) else {
            continue;
        };
        let indent = m.group(1).map(|s| s.chars().count()).unwrap_or(0);
        let name = m.group(3).unwrap_or_default();
        // Decorators: contiguous @ lines directly above at the
        // same indent (ast start = first decorator line).
        let mut start = idx;
        while start > 0 {
            let prev = &code_lines[start - 1];
            let prev_indent = prev.chars().take_while(|c| *c == ' ' || *c == '\t').count();
            if !continuation[start - 1] && prev_indent == indent && strip(prev).starts_with('@') {
                start -= 1;
            } else {
                break;
            }
        }
        // End: last content line before the first non-blank,
        // non-comment, non-continuation line at indent <= def
        // indent.  A one-line suite (`def f(): return 1`) ends on
        // the def line unless brackets continue it.
        let mut end = idx + 1;
        let mut j = idx + 1;
        // Skip continuation lines of the def header itself.
        while j < lines.len() && continuation[j] {
            end = j + 1;
            j += 1;
        }
        while j < lines.len() {
            if continuation[j] {
                end = j + 1;
                j += 1;
                continue;
            }
            let code = strip(&code_lines[j]);
            if code.is_empty() {
                // Blank or comment-only: not part of the span
                // unless later body lines follow (handled by only
                // advancing `end` on content lines).
                j += 1;
                continue;
            }
            let line_indent = code_lines[j]
                .chars()
                .take_while(|c| *c == ' ' || *c == '\t')
                .count();
            if line_indent <= indent {
                break;
            }
            end = j + 1;
            j += 1;
        }
        // Nesting depth for ast.walk (breadth-first) ordering:
        // count enclosing defs by indent stack approximation.
        let depth = found
            .iter()
            .filter(|f: &&Found| f.indent < indent && f.def_line < idx && idx < f.end)
            .count();
        found.push(Found {
            name,
            indent,
            def_line: idx,
            start,
            end,
            depth,
        });
    }
    // ast.walk is breadth-first: shallower nodes first, source
    // order within a depth (approximation, see module note).
    let mut ordered: Vec<&Found> = found.iter().collect();
    ordered.sort_by_key(|f| (f.depth, f.def_line));
    ordered
        .into_iter()
        .map(|f| Decl {
            kind: "def".to_string(),
            is_test: f.name.starts_with("test"),
            name: f.name.clone(),
            start: f.start,
            end: f.end,
        })
        .collect()
}

/// For each line: (starts inside a multiline string or bracket
/// continuation, code with strings/comments blanked).
fn python_line_info(lines: &[String]) -> (Vec<bool>, Vec<String>) {
    let mut continuation = Vec::with_capacity(lines.len());
    let mut code_lines = Vec::with_capacity(lines.len());
    let mut bracket_depth: i64 = 0;
    let mut triple: Option<&'static str> = None;
    let mut backslash_cont = false;
    for line in lines {
        continuation.push(bracket_depth > 0 || triple.is_some() || backslash_cont);
        let chars: Vec<char> = line.chars().collect();
        let mut code: Vec<char> = Vec::with_capacity(chars.len());
        let mut i = 0;
        backslash_cont = false;
        while i < chars.len() {
            if let Some(q) = triple {
                if starts_with(&chars, i, q) {
                    code.extend([' ', ' ', ' ']);
                    i += 3;
                    triple = None;
                } else {
                    code.push(' ');
                    i += 1;
                }
                continue;
            }
            let c = chars[i];
            if c == '#' {
                break;
            }
            if starts_with(&chars, i, "\"\"\"") || starts_with(&chars, i, "'''") {
                triple = Some(if chars[i] == '"' { "\"\"\"" } else { "'''" });
                code.extend([' ', ' ', ' ']);
                i += 3;
                continue;
            }
            if c == '"' || c == '\'' {
                // Single-line string (prefixes already emitted).
                code.push(' ');
                i += 1;
                while i < chars.len() {
                    let s = chars[i];
                    code.push(' ');
                    i += 1;
                    if s == '\\' && i < chars.len() {
                        code.push(' ');
                        i += 1;
                    } else if s == c {
                        break;
                    }
                }
                continue;
            }
            if c == '\\' && i + 1 == chars.len() {
                backslash_cont = true;
            }
            match c {
                '(' | '[' | '{' => bracket_depth += 1,
                ')' | ']' | '}' => bracket_depth -= 1,
                _ => {}
            }
            code.push(c);
            i += 1;
        }
        code_lines.push(code.into_iter().collect());
    }
    (continuation, code_lines)
}

pub fn declarations(path: &str, text: &str) -> Vec<Decl> {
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

pub fn name_matches(decl_name: &str, wanted: &str) -> bool {
    decl_name == wanted
        || decl_name.ends_with(&format!(".{wanted}"))
        || wanted.ends_with(&format!(".{decl_name}"))
}
