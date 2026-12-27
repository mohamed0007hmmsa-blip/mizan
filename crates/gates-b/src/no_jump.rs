//! No-jump claim checker (Mohamed's rule, 2026-12-26): every
//! assumption is written inside Lean as a theorem hypothesis or a
//! declared axiom, or is a declared empirical leaf with source and
//! count. A prose inference step with no Lean reference is a jump
//! and is rejected with a named code.
//!
//! Ported from the isolated blue prototype and developed with the
//! red-2 fixes that are product-feasible here:
//!   - hypothesis discharge: every hypothesis/arrow premise of a
//!     cited theorem must be discharged by name in the claim or the
//!     claim must explicitly declare itself conditional
//!     (`conditions_declared`), else UNDISCHARGED_HYPOTHESIS;
//!   - hypothesis-is-the-claim: a premise containing the conclusion
//!     (or vice versa) is rejected structurally;
//!   - polarity: citing a negated conclusion for an unnegated claim
//!     is POLARITY_MISMATCH;
//!   - axiom coverage may come from a `check_axiom_gate` report
//!     (generated prints for every declaration), not only in-file
//!     `#print axioms` lines;
//!   - empirical-leaf fingerprints, when present, must be sha256.
//!
//! Declared limits: PASS means the claim's form is complete and
//! traced, not that the claim equals its evidence semantically. A
//! reader of this code can still craft formally-complete jumps
//! (red-2: 10/10 adapted attacks passed the blue form); definition
//! unfolding, structured step premises/conclusions, and empirical
//! registry binding remain open and are declared in the report.

use crate::json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Debug, Clone, Default)]
pub struct Binder {
    pub names: Vec<String>,
    pub typ: String,
    pub binder_kind: String,
    pub role: String,
}

#[derive(Debug, Clone, Default)]
pub struct DeclInfo {
    pub file: String,
    pub line: usize,
    pub kind: String,
    pub name: String,
    pub qualified_name: String,
    pub namespace: String,
    pub binders: Vec<Binder>,
    pub hypotheses: Vec<(Vec<String>, String)>,
    pub arrow_premises: Vec<String>,
    pub statement: String,
    pub conclusion: String,
    pub vacuous_flags: Vec<String>,
    pub print_axioms: bool,
}

#[derive(Debug, Clone, Default)]
pub struct Registry {
    pub declarations: Vec<DeclInfo>,
    pub counts: BTreeMap<String, usize>,
    pub unmatched_prints: Vec<(String, String, usize)>,
}

/// Blank comments and string contents, preserving offsets/newlines.
/// Char literals are skipped whole (B03).
pub fn strip_comments_and_strings(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out = chars.clone();
    let mut i = 0;
    while i < n {
        if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
            let mut depth = 1usize;
            let mut j = i + 2;
            while j < n && depth > 0 {
                if chars[j] == '/' && j + 1 < n && chars[j + 1] == '-' {
                    depth += 1;
                    j += 2;
                } else if chars[j] == '-' && j + 1 < n && chars[j + 1] == '/' {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            for slot in out.iter_mut().take(j.min(n)).skip(i) {
                if *slot != '\n' {
                    *slot = ' ';
                }
            }
            i = j;
        } else if chars[i] == '-' && i + 1 < n && chars[i + 1] == '-' {
            let mut j = i;
            while j < n && chars[j] != '\n' {
                j += 1;
            }
            for slot in out.iter_mut().take(j).skip(i) {
                *slot = ' ';
            }
            i = j;
        } else if chars[i] == '\''
            && (i == 0
                || !(chars[i - 1].is_alphanumeric() || chars[i - 1] == '_' || chars[i - 1] == '\''))
            && char_literal_len(&chars, i) > 0
        {
            i += char_literal_len(&chars, i);
        } else if chars[i] == '"' {
            let mut j = i + 1;
            while j < n {
                if chars[j] == '\\' {
                    j += 2;
                    continue;
                }
                if chars[j] == '"' {
                    j += 1;
                    break;
                }
                j += 1;
            }
            for slot in out.iter_mut().take(j.min(n)).skip(i) {
                if *slot != '\n' {
                    *slot = ' ';
                }
            }
            i = j;
        } else {
            i += 1;
        }
    }
    out.into_iter().collect()
}

fn char_literal_len(chars: &[char], i: usize) -> usize {
    match chars.get(i + 1) {
        Some('\\') if chars.get(i + 3) == Some(&'\'') => 4,
        Some(c) if *c != '\'' && *c != '\\' && *c != '\n' && chars.get(i + 2) == Some(&'\'') => 3,
        _ => 0,
    }
}

const OPEN: &str = "([{⟨";
const CLOSE: &str = ")]}⟩";

pub fn split_top_level(s: &str, sep: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < s.len() {
        let c = s[i..].chars().next().unwrap();
        if OPEN.contains(c) {
            depth += 1;
            i += c.len_utf8();
        } else if CLOSE.contains(c) {
            depth -= 1;
            i += c.len_utf8();
        } else if depth == 0 && s[i..].starts_with(sep) {
            parts.push(s[start..i].to_string());
            i += sep.len();
            start = i;
        } else {
            i += c.len_utf8();
        }
        let _ = bytes;
    }
    parts.push(s[start..].to_string());
    parts
}

pub fn find_top_level(s: &str, needle: &str) -> Option<usize> {
    let mut depth = 0i32;
    let mut i = 0;
    while i < s.len() {
        let c = s[i..].chars().next().unwrap();
        if OPEN.contains(c) {
            depth += 1;
            i += c.len_utf8();
        } else if CLOSE.contains(c) {
            depth -= 1;
            i += c.len_utf8();
        } else if depth == 0 && s[i..].starts_with(needle) {
            return Some(i);
        } else {
            i += c.len_utf8();
        }
    }
    None
}

pub fn norm(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Heuristic vacuous/impossible premise flags (flag, not proof).
pub fn vacuous_reasons(premise: &str) -> Vec<String> {
    let p = norm(premise);
    // strip "(1 : Nat)" style ascription around a literal
    let p = strip_nat_ascription(&p);
    let mut reasons = Vec::new();
    if matches!(p.as_str(), "False" | "¬True" | "¬ True" | "Empty") {
        reasons.push(format!("premise is literally {p}"));
    }
    if let Some(r) = literal_arith_false(&p) {
        reasons.push(r);
    }
    for (op, label) in [("<", "self-less-than"), ("≠", "self-inequality")] {
        let parts = split_top_level(&p, op);
        if parts.len() == 2 && norm(&parts[0]) == norm(&parts[1]) && !norm(&parts[0]).is_empty() {
            reasons.push(format!("{label} premise: {p}"));
        }
    }
    if let Some(rest) = p.strip_prefix('¬') {
        let rest = rest.trim().trim_start_matches('(').trim_end_matches(')');
        let parts = split_top_level(rest, "=");
        if parts.len() == 2 && norm(&parts[0]) == norm(&parts[1]) {
            reasons.push(format!("negated reflexive equality: {p}"));
        }
    }
    reasons
}

fn strip_nat_ascription(p: &str) -> String {
    // "( 12 : Nat )" -> "12" when the whole premise is that shape
    let t = p.trim();
    if t.starts_with('(') && t.ends_with(')') {
        let inner = &t[1..t.len() - 1];
        if let Some((num, typ)) = inner.split_once(':') {
            let num = num.trim();
            if num.chars().all(|c| c.is_ascii_digit()) && !num.is_empty() && !typ.trim().is_empty()
            {
                return num.to_string();
            }
        }
    }
    p.to_string()
}

fn literal_arith_false(p: &str) -> Option<String> {
    for op in ["≠", "≤", "≥", "=", "<", ">"] {
        if let Some((a, b)) = p.split_once(op) {
            let (a, b) = (a.trim(), b.trim());
            if let (Ok(x), Ok(y)) = (a.parse::<i64>(), b.parse::<i64>()) {
                let truth = match op {
                    "=" => x == y,
                    "≠" => x != y,
                    "<" => x < y,
                    "≤" => x <= y,
                    ">" => x > y,
                    _ => x >= y,
                };
                if !truth {
                    return Some(format!("false literal arithmetic: {p}"));
                }
                return None;
            }
        }
    }
    None
}

fn classify_binder(names: &[String], typ: &str) -> &'static str {
    const PROP_HINTS: [&str; 12] = ["=", "≠", "≤", "≥", "<", ">", "∧", "∨", "→", "¬", "∈", "∉"];
    if PROP_HINTS.iter().any(|h| typ.contains(h))
        || typ.contains('∀')
        || typ.contains('∃')
        || typ.contains('↔')
        || typ.split_whitespace().any(|w| w == "False" || w == "True")
    {
        return "hypothesis";
    }
    if !names.is_empty()
        && names.iter().all(|x| {
            x == "h"
                || x.strip_prefix('h')
                    .map(|r| {
                        r.starts_with('_')
                            || r.chars()
                                .next()
                                .map(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
                                .unwrap_or(false)
                    })
                    .unwrap_or(false)
        })
    {
        return "hypothesis";
    }
    "data"
}

fn parse_header(header: &str) -> (Vec<Binder>, String) {
    let mut s = header.trim().to_string();
    let mut binders = Vec::new();
    loop {
        let t = s.trim_start().to_string();
        s = t;
        let Some(first) = s.chars().next() else { break };
        if !"({[".contains(first) {
            break;
        }
        let close = match first {
            '(' => ')',
            '{' => '}',
            _ => ']',
        };
        let mut depth = 0i32;
        let mut end: Option<usize> = None;
        for (i, c) in s.char_indices() {
            if OPEN.contains(c) {
                depth += 1;
            } else if CLOSE.contains(c) {
                depth -= 1;
                if depth == 0 {
                    end = Some(i);
                    break;
                }
            }
        }
        let Some(end) = end else { break };
        let inner = s[first.len_utf8()..end].to_string();
        let rest = s[end + close.len_utf8()..].trim_start().to_string();
        let mut colon = find_top_level(&inner, ":");
        while let Some(c) = colon {
            if inner[c..].starts_with(":=") || inner[c..].starts_with("::") {
                colon = find_top_level(&inner[c + 2..], ":").map(|n| c + 2 + n);
            } else {
                break;
            }
        }
        let (names, typ) = match colon {
            Some(c) => (
                inner[..c]
                    .split_whitespace()
                    .map(str::to_string)
                    .collect::<Vec<_>>(),
                norm(&inner[c + 1..]),
            ),
            None => (Vec::new(), norm(&inner)),
        };
        let role = classify_binder(&names, &typ).to_string();
        binders.push(Binder {
            names,
            typ,
            binder_kind: match first {
                '(' => "explicit",
                '{' => "implicit",
                _ => "instance",
            }
            .to_string(),
            role,
        });
        s = rest;
    }
    if let Some(rest) = s.strip_prefix(':') {
        s = rest.trim().to_string();
    }
    (binders, norm(&s))
}

fn arrow_premises(statement: &str) -> (Vec<String>, String) {
    let mut s = statement.to_string();
    if s.starts_with('∃') {
        return (Vec::new(), norm(&s));
    }
    if s.starts_with('∀') {
        if let Some(comma) = find_top_level(&s, ",") {
            s = s[comma + 1..].trim().to_string();
        }
    }
    let mut parts: Vec<String> = split_top_level(&s, "→").iter().map(|p| norm(p)).collect();
    if parts.len() == 1 {
        parts = split_top_level(&s, "->").iter().map(|p| norm(p)).collect();
    }
    if parts.len() <= 1 {
        return (Vec::new(), norm(&s));
    }
    let conclusion = parts.pop().unwrap();
    (parts, conclusion)
}

struct RawDecl {
    kind: String,
    name: String,
    start: usize,
    header_start: usize,
    line: usize,
}

fn scan_decls(src: &str) -> Vec<RawDecl> {
    let mut out = Vec::new();
    let mut offset = 0usize;
    for (idx, line) in src.split('\n').enumerate() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        let mut rest = trimmed;
        // attribute line prefix @[...] possibly followed by decl
        if rest.starts_with("@[") {
            if let Some(close) = rest.find(']') {
                rest = rest[close + 1..].trim_start();
            }
        }
        for modifier in ["private ", "protected ", "noncomputable "] {
            if let Some(r) = rest.strip_prefix(modifier) {
                rest = r.trim_start();
            }
        }
        for kind in ["theorem", "lemma", "axiom"] {
            if let Some(after) = rest.strip_prefix(kind) {
                if after.starts_with(char::is_whitespace) {
                    let name: String = after
                        .trim_start()
                        .chars()
                        .take_while(|c| !c.is_whitespace() && !"({[:".contains(*c))
                        .collect();
                    if !name.is_empty() {
                        let header_start = offset
                            + indent
                            + (line.trim_start().len() - rest.len())
                            + kind.len()
                            + (after.len() - after.trim_start().len())
                            + name.len();
                        out.push(RawDecl {
                            kind: kind.to_string(),
                            name,
                            start: offset,
                            header_start,
                            line: idx + 1,
                        });
                    }
                }
                break;
            }
        }
        offset += line.len() + 1;
    }
    out
}

pub fn extract_file(path: &Path) -> (Vec<DeclInfo>, Vec<(String, usize)>, usize) {
    let raw = std::fs::read_to_string(path).unwrap_or_default();
    let src = strip_comments_and_strings(&raw);
    let fname = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    // namespace events
    let mut events: Vec<(usize, bool, Option<String>)> = Vec::new(); // (pos, is_ns, name)
    let mut offset = 0usize;
    let mut prints: Vec<(String, usize)> = Vec::new();
    for (idx, line) in src.split('\n').enumerate() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("namespace ") {
            events.push((offset, true, Some(rest.trim().to_string())));
        } else if t == "end" || t.starts_with("end ") {
            let name = t[3..].trim();
            events.push((
                offset,
                false,
                if name.is_empty() {
                    None
                } else {
                    Some(name.to_string())
                },
            ));
        } else if let Some(rest) = t.strip_prefix("#print axioms ") {
            if let Some(name) = rest.split_whitespace().next() {
                prints.push((name.to_string(), idx + 1));
            }
        }
        offset += line.len() + 1;
    }
    events.sort_by_key(|e| e.0);
    let namespace_at = |pos: usize| -> String {
        let mut stack: Vec<String> = Vec::new();
        for (p, is_ns, name) in &events {
            if *p >= pos {
                break;
            }
            if *is_ns {
                if let Some(n) = name {
                    stack.push(n.clone());
                }
            } else if !stack.is_empty() {
                let pop = match name {
                    None => true,
                    Some(n) => stack
                        .last()
                        .map(|top| top.ends_with(n.as_str()))
                        .unwrap_or(false),
                };
                if pop {
                    stack.pop();
                }
            }
        }
        stack.join(".")
    };

    let raws = scan_decls(&src);
    let mut decls = Vec::new();
    for (idx, m) in raws.iter().enumerate() {
        let limit = raws.get(idx + 1).map(|n| n.start).unwrap_or(src.len());
        let segment = &src[m.header_start.min(limit)..limit];
        let header = match find_top_level(segment, ":=") {
            Some(a) => &segment[..a],
            None => segment.split("\n\n").next().unwrap_or(segment),
        };
        let (binders, statement) = parse_header(header);
        let (premises, conclusion) = arrow_premises(&statement);
        let hyps: Vec<(Vec<String>, String)> = binders
            .iter()
            .filter(|b| b.role == "hypothesis")
            .map(|b| (b.names.clone(), b.typ.clone()))
            .collect();
        let mut flags = Vec::new();
        let nat_vars: BTreeSet<&str> = binders
            .iter()
            .filter(|b| b.typ == "Nat")
            .flat_map(|b| b.names.iter().map(|n| n.as_str()))
            .collect();
        for (_, typ) in &hyps {
            if let Some((var, zero)) = typ.split_once('<') {
                if zero.trim() == "0" && nat_vars.contains(var.trim()) {
                    flags.push(format!("Nat variable < 0 is impossible: {typ}"));
                }
            }
            flags.extend(vacuous_reasons(typ));
        }
        for p in &premises {
            flags.extend(vacuous_reasons(p));
        }
        let ns = namespace_at(m.start);
        let qualified = if !ns.is_empty() && !m.name.starts_with(&format!("{ns}.")) {
            format!("{ns}.{}", m.name)
        } else {
            m.name.clone()
        };
        decls.push(DeclInfo {
            file: fname.clone(),
            line: m.line,
            kind: m.kind.clone(),
            name: m.name.clone(),
            qualified_name: qualified,
            namespace: ns,
            binders,
            hypotheses: hyps,
            arrow_premises: premises,
            statement,
            conclusion,
            vacuous_flags: flags,
            print_axioms: false,
        });
    }
    // print coverage matching
    let mut unmatched = Vec::new();
    for (pname, pline) in &prints {
        let short = pname.rsplit('.').next().unwrap_or(pname);
        let mut matched = false;
        for d in decls.iter_mut() {
            if d.qualified_name == *pname
                || d.name == *pname
                || d.name.rsplit('.').next() == Some(short)
            {
                d.print_axioms = true;
                matched = true;
            }
        }
        if !matched {
            unmatched.push((pname.clone(), *pline));
        }
    }
    let nlines = src.split('\n').count();
    (decls, unmatched, nlines)
}

pub fn extract_corpus(lean_dir: &Path) -> Registry {
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(lean_dir)
        .map(|rd| {
            rd.filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().map(|x| x == "lean").unwrap_or(false))
                .collect()
        })
        .unwrap_or_default();
    files.sort();
    let mut reg = Registry::default();
    let mut total_lines = 0usize;
    let mut total_prints = 0usize;
    for f in &files {
        let (decls, unmatched, nlines) = extract_file(f);
        total_lines += nlines;
        total_prints += decls.iter().filter(|d| d.print_axioms).count();
        for (name, line) in unmatched {
            reg.unmatched_prints.push((
                f.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned(),
                name,
                line,
            ));
        }
        reg.declarations.extend(decls);
    }
    let thms: Vec<&DeclInfo> = reg
        .declarations
        .iter()
        .filter(|d| d.kind == "theorem" || d.kind == "lemma")
        .collect();
    let mut c = BTreeMap::new();
    c.insert("files".into(), files.len());
    c.insert("total_lines".into(), total_lines);
    c.insert("theorems_and_lemmas".into(), thms.len());
    c.insert(
        "axiom_declarations".into(),
        reg.declarations
            .iter()
            .filter(|d| d.kind == "axiom")
            .count(),
    );
    c.insert(
        "theorems_with_print_axioms".into(),
        thms.iter().filter(|d| d.print_axioms).count(),
    );
    c.insert(
        "theorems_without_print_axioms".into(),
        thms.iter().filter(|d| !d.print_axioms).count(),
    );
    c.insert(
        "print_axioms_unmatched_to_theorem".into(),
        reg.unmatched_prints.len(),
    );
    c.insert(
        "theorems_with_hypothesis_binders".into(),
        thms.iter().filter(|d| !d.hypotheses.is_empty()).count(),
    );
    c.insert(
        "hypothesis_binders_total".into(),
        thms.iter().map(|d| d.hypotheses.len()).sum(),
    );
    c.insert(
        "theorems_with_arrow_premises".into(),
        thms.iter().filter(|d| !d.arrow_premises.is_empty()).count(),
    );
    c.insert(
        "arrow_premises_total".into(),
        thms.iter().map(|d| d.arrow_premises.len()).sum(),
    );
    c.insert(
        "theorems_with_no_hypotheses_at_all".into(),
        thms.iter()
            .filter(|d| d.hypotheses.is_empty() && d.arrow_premises.is_empty())
            .count(),
    );
    c.insert(
        "vacuous_flagged_theorems".into(),
        thms.iter().filter(|d| !d.vacuous_flags.is_empty()).count(),
    );
    let _ = total_prints;
    reg.counts = c;
    reg
}

const STRENGTH_RULES: &[(&[&str], &[&str], &str)] = &[
    (
        &[
            "general intelligence",
            "الذكاء العام",
            "general capability",
            "القدرات العامة",
            "قدرات عامة",
        ],
        &["intelligen", "capabilit", "hH", "general"],
        "claim speaks of general intelligence/capability",
    ),
    (
        &[
            "always",
            "never",
            "all models",
            "every model",
            "دائما",
            "دائمًا",
            "كل النماذج",
            "أبدا",
            "أبدًا",
        ],
        &["∀", "forall"],
        "claim is universal (always/all/never)",
    ),
    (
        &[
            "zero error",
            "no error",
            "error-free",
            "بلا خطأ",
            "بدون خطأ",
            "صفر خطأ",
        ],
        &["= 0", "error"],
        "claim asserts zero error",
    ),
    (
        &["infallible", "guaranteed", "معصوم", "مضمون", "لا يخطئ"],
        &["∀", "forall", "= 0"],
        "claim asserts infallibility/guarantee",
    ),
    (
        &["rust", "راست"],
        &["rust", "direct"],
        "claim speaks of the Rust engine",
    ),
    (
        &[
            "real model",
            "real models",
            "نموذج حقيقي",
            "نماذج حقيقية",
            "نموذج الحقيقي",
            "النماذج الحقيقية",
        ],
        &[],
        "claim speaks of real models",
    ),
];

#[derive(Debug, Clone)]
pub struct Rejection {
    pub code: String,
    pub detail: String,
}

#[derive(Debug, Clone)]
pub struct ClaimResult {
    pub claim_id: Option<String>,
    pub pass: bool,
    pub rejections: Vec<Rejection>,
}

fn build_index(reg: &Registry) -> BTreeMap<String, Vec<usize>> {
    let mut index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, d) in reg.declarations.iter().enumerate() {
        for key in [
            d.qualified_name.clone(),
            d.name.clone(),
            format!("{}:{}", d.file, d.qualified_name),
            format!("{}:{}", d.file, d.name),
        ] {
            index.entry(key).or_default().push(i);
        }
    }
    index
}

fn resolve_ref(reference: &Value) -> String {
    match reference {
        Value::Obj(_) => {
            let file = reference.get("file").and_then(Value::as_str).unwrap_or("");
            let thm = reference
                .get("theorem")
                .and_then(Value::as_str)
                .unwrap_or("");
            if file.is_empty() {
                thm.to_string()
            } else {
                format!("{file}:{thm}")
            }
        }
        Value::Str(s) => s.clone(),
        other => format!("{other:?}"),
    }
}

fn arr(v: Option<&Value>) -> Vec<Value> {
    v.and_then(Value::as_arr).cloned().unwrap_or_default()
}

/// Check claims against a registry. `axiom_covered` optionally holds
/// (file, fqname) pairs covered by a check_axiom_gate run.
pub fn check_claims(
    claims: &[Value],
    reg: &Registry,
    axiom_covered: Option<&BTreeSet<(String, String)>>,
) -> Vec<ClaimResult> {
    let index = build_index(reg);
    claims
        .iter()
        .map(|claim| check_claim(claim, reg, &index, axiom_covered))
        .collect()
}

fn check_claim(
    claim: &Value,
    reg: &Registry,
    index: &BTreeMap<String, Vec<usize>>,
    axiom_covered: Option<&BTreeSet<(String, String)>>,
) -> ClaimResult {
    let mut rej: Vec<Rejection> = Vec::new();
    fn add(rej: &mut Vec<Rejection>, code: &str, detail: String) {
        rej.push(Rejection {
            code: code.to_string(),
            detail,
        });
    }
    let claim_id = claim
        .get("claim_id")
        .and_then(Value::as_str)
        .map(str::to_string);
    if claim.as_obj().is_none() {
        return ClaimResult {
            claim_id,
            pass: false,
            rejections: vec![Rejection {
                code: "MALFORMED_CLAIM".into(),
                detail: "claim is not an object".into(),
            }],
        };
    }
    let text = claim
        .get("claim_text")
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_string();
    if text.is_empty() {
        add(&mut rej, "EMPTY_CLAIM_TEXT", "claim_text is empty".into());
    }
    let lean_refs = arr(claim.get("lean_refs"));
    let leaves = arr(claim.get("empirical_leaves"));
    let steps = arr(claim.get("inference_steps"));
    if lean_refs.is_empty() && leaves.is_empty() {
        add(
            &mut rej,
            "NO_BASIS",
            "claim has no Lean reference and no declared empirical leaf".into(),
        );
    }
    for (i, leaf) in leaves.iter().enumerate() {
        let ok = leaf.as_obj().is_some()
            && !leaf
                .get("description")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim()
                .is_empty()
            && !leaf
                .get("source")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim()
                .is_empty();
        if !ok {
            add(&mut rej, "UNDECLARED_EMPIRICAL_LEAF",
                format!("empirical_leaves[{i}] must be an object with non-empty 'description' and 'source'"),
            );
        }
        if let Some(fp) = leaf.get("fingerprint").and_then(Value::as_str) {
            if !(fp.len() == 64 && fp.chars().all(|c| c.is_ascii_hexdigit())) {
                add(
                    &mut rej,
                    "BAD_LEAF_FINGERPRINT",
                    format!("empirical_leaves[{i}] fingerprint is not a sha256 hex digest"),
                );
            }
        }
    }
    let discharged: BTreeSet<String> = arr(claim.get("discharged_hypotheses"))
        .iter()
        .filter_map(|v| v.as_str().map(norm))
        .collect();
    let conditions_declared = claim.get("conditions_declared") == Some(&Value::Bool(true));

    let mut cited: Vec<usize> = Vec::new();
    let check_refs = |refs: &[Value],
                      where_: &str,
                      rej: &mut Vec<Rejection>,
                      cited: &mut Vec<usize>| {
        for reference in refs {
            let key = resolve_ref(reference);
            let hits = index.get(&key).cloned().unwrap_or_default();
            if hits.is_empty() {
                rej.push(Rejection {
                    code: "UNKNOWN_LEAN_REF".into(),
                    detail: format!("{where_}: '{key}' not in registry"),
                });
                continue;
            }
            if hits.len() > 1 && !key.contains(':') {
                rej.push(Rejection {
                    code: "AMBIGUOUS_LEAN_REF".into(),
                    detail: format!(
                        "{where_}: '{key}' matches {} declarations; use File.lean:name",
                        hits.len()
                    ),
                });
                continue;
            }
            let d = &reg.declarations[hits[0]];
            cited.push(hits[0]);
            if d.kind == "axiom" {
                rej.push(Rejection {
                    code: "CITES_AXIOM".into(),
                    detail: format!("{where_}: '{key}' is an axiom declaration, not a proof"),
                });
            }
            if !d.vacuous_flags.is_empty() {
                rej.push(Rejection {
                    code: "VACUOUS_PREMISE".into(),
                    detail: format!(
                        "{where_}: '{key}' has vacuous/impossible-looking premise(s): {:?}",
                        d.vacuous_flags
                    ),
                });
            }
            let covered = d.print_axioms
                || axiom_covered
                    .map(|s| s.contains(&(d.file.clone(), d.qualified_name.clone())))
                    .unwrap_or(false);
            if !covered {
                rej.push(Rejection {
                    code: "AXIOM_COVERAGE_MISSING".into(),
                    detail: format!(
                        "{where_}: '{key}' has no #print axioms and no axiom-gate coverage, \
                         so its assumption set is unverified"
                    ),
                });
            }
            // Hypothesis discharge (red-2 fix 1) + premise-is-claim (fix 2).
            let conclusion_n = norm(&d.conclusion);
            let obligations: Vec<String> = d
                .hypotheses
                .iter()
                .map(|(_, t)| t.clone())
                .chain(d.arrow_premises.iter().cloned())
                .collect();
            for ob in &obligations {
                let ob_n = norm(ob);
                if conclusion_n.len() > 3
                    && (ob_n.contains(&conclusion_n)
                        || conclusion_n.contains(&ob_n) && ob_n.len() > 3)
                    && ob_n != conclusion_n
                {
                    rej.push(Rejection {
                        code: "HYPOTHESIS_IS_CLAIM".into(),
                        detail: format!(
                            "{where_}: '{key}' premise '{ob}' contains/is contained in its \
                             conclusion; the assumption is the claim itself"
                        ),
                    });
                } else if ob_n == conclusion_n && !ob_n.is_empty() {
                    rej.push(Rejection {
                        code: "HYPOTHESIS_IS_CLAIM".into(),
                        detail: format!("{where_}: '{key}' premise equals its conclusion: '{ob}'"),
                    });
                }
                if !conditions_declared && !discharged.contains(&ob_n) {
                    rej.push(Rejection {
                        code: "UNDISCHARGED_HYPOTHESIS".into(),
                        detail: format!(
                            "{where_}: '{key}' hypothesis '{ob}' is neither discharged in \
                             discharged_hypotheses nor declared via conditions_declared"
                        ),
                    });
                }
            }
            // Polarity (red-2 fix 2): negated conclusion, unnegated claim.
            let concl = d.conclusion.trim();
            if concl.starts_with('¬') {
                let neg_markers = ["لا ", "ليس", "never", "not ", "no ", "¬", "≠", "غير"];
                if !neg_markers.iter().any(|m| text.contains(m)) {
                    rej.push(Rejection {
                        code: "POLARITY_MISMATCH".into(),
                        detail: format!(
                            "{where_}: '{key}' conclusion is negated ('{concl}') but the claim \
                             text carries no negation: a refutation sold as a proof"
                        ),
                    });
                }
            }
        }
    };
    check_refs(&lean_refs, "lean_refs", &mut rej, &mut cited);
    for (i, step) in steps.iter().enumerate() {
        let stext = step
            .get("text")
            .and_then(Value::as_str)
            .unwrap_or("")
            .trim();
        if step.as_obj().is_none() || stext.is_empty() {
            add(
                &mut rej,
                "MALFORMED_STEP",
                format!("inference_steps[{i}] has no text"),
            );
            continue;
        }
        let srefs = arr(step.get("lean_refs"));
        if srefs.is_empty() {
            add(
                &mut rej,
                "STEP_WITHOUT_LEAN_REF",
                format!(
                    "inference_steps[{i}] ('{}') cites no Lean theorem: inferential jump",
                    stext.chars().take(60).collect::<String>()
                ),
            );
        } else {
            check_refs(
                &srefs,
                &format!("inference_steps[{i}]"),
                &mut rej,
                &mut cited,
            );
        }
    }
    let low = text.to_lowercase();
    let evidence = cited
        .iter()
        .map(|i| {
            let d = &reg.declarations[*i];
            format!("{} {} {}", d.file, d.qualified_name, d.statement)
        })
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase();
    for (keywords, required, label) in STRENGTH_RULES {
        let Some(hit) = keywords.iter().find(|k| low.contains(&k.to_lowercase())) else {
            continue;
        };
        if label.ends_with("real models") {
            if leaves.is_empty() {
                add(&mut rej, "NAME_MEANING_MISMATCH",
                    format!("{label} ('{hit}') but no empirical leaf is declared: Lean alone says nothing about a real model"),
                );
            }
        } else if !required
            .iter()
            .any(|r| evidence.contains(&r.to_lowercase()))
        {
            add(&mut rej, "NAME_MEANING_MISMATCH",
                format!("{label} ('{hit}') but cited statement(s) contain none of {required:?}: wording is stronger than the proof"),
            );
        }
    }
    ClaimResult {
        claim_id,
        pass: rej.is_empty(),
        rejections: rej,
    }
}
