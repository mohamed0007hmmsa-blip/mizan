//! Axiom gate for a Lean 4 corpus: closes the unprinted-theorem
//! `sorryAx` hole (checker hole 688/5,142, red/blue repair proofs
//! 2026-12-26; ported from the isolated `axiom_gate.py` prototype,
//! developed further, not copy-pasted: duplicate-decl and
//! duplicate-allowlist rejection, unattributed-`sorryAx` rejection,
//! multiline print parsing, per-file timeout, Lean version pin).
//!
//! The old gate (`lean/build.sh`, outside this crate) compiles each
//! file and fails iff the log contains `sorryAx`. That string only
//! appears via `#print axioms` of a declaration that transitively
//! uses `sorry`; an unprinted `sorry` compiles with exit 0 and a
//! warning and passes. This gate instead, per file:
//!   1. statically extracts every named declaration
//!      (theorem/lemma/def/instance/abbrev/opaque/axiom), tracking
//!      `namespace`/`section` nesting, Unicode and `«quoted»` names;
//!   2. builds an audit copy: original source with its own
//!      `#print axioms` lines blanked, plus one generated
//!      `#print axioms <fqname>` for EVERY extracted non-axiom
//!      declaration, printed or not;
//!   3. compiles the audit copy with the pinned Lean in topological
//!      import order, fresh `.olean` outputs only (no warm/stale
//!      olean of a corpus module is trusted);
//!   4. fails closed on: compile error or timeout; sorry warning;
//!      `sorryAx` in any declaration's axiom list or unattributed in
//!      the log; any axiom outside the allowlist (standard axioms
//!      plus explicitly allowlisted ones); a native_decide axiom on
//!      a declaration not in `allowlist.native_decide`; an `axiom`
//!      declaration not in `allowlist.axioms` (even if unused);
//!      stale or duplicate allowlist entries; duplicate extracted
//!      declaration names; a generated print with no matching output
//!      (coverage unproven); `import Lean` (elaborator sorryAx
//!      construction, attack A05).
//!
//! Declared limits (explicit assumptions): extraction is syntactic,
//! not elaborator-based. Anonymous `instance`/`example` get no
//! generated print (a sorry there is still caught by the
//! sorry-warning rule; an axiom dependency there would be missed).
//! Macro/elaborator-generated declarations with no source
//! theorem/def line are not extracted (same warning backstop for
//! sorry). Names resolve by namespace tracking only; an unresolved
//! name fails compilation, failing the gate loudly. The allowlist
//! is data requiring human review: this gate enforces it exactly,
//! it does not judge whether an allowlisted native_decide is wise.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
pub const NATIVE_AXIOM_MARK: &str = "._native.native_decide.";
pub const DEFAULT_LEAN_VERSION: &str = "4.36.0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decl {
    pub kind: String,
    pub name: String,
    pub fqname: String,
    pub line: usize,
    pub private: bool,
}

#[derive(Debug, Clone, Default)]
pub struct Allowlist {
    pub axioms: BTreeSet<String>,
    /// (file basename, fqname)
    pub native_decide: BTreeSet<(String, String)>,
    pub schema_errors: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct Violation {
    pub kind: String,
    pub file: String,
    pub decl: Option<String>,
    pub detail: String,
}

impl Violation {
    fn new(kind: &str, file: &str, decl: Option<&str>, detail: impl Into<String>) -> Self {
        Violation {
            kind: kind.into(),
            file: file.into(),
            decl: decl.map(str::to_string),
            detail: detail.into(),
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct FileReport {
    pub file: String,
    pub module: String,
    pub sha256: String,
    pub theorems: usize,
    pub defs: usize,
    pub other_decls: usize,
    pub axiom_decls: usize,
    pub anon_instances: usize,
    pub original_print_lines: usize,
    pub generated_prints: usize,
    pub print_results_matched: usize,
    pub native_decide_decls: Vec<String>,
    pub compile_exit: Option<i32>,
    pub violations: Vec<Violation>,
    /// fqname -> axioms (None for axiom declarations / missing print)
    pub decl_axioms: Vec<(String, Option<Vec<String>>)>,
}

#[derive(Debug, Clone)]
pub struct GateReport {
    pub lean: String,
    pub lean_version: String,
    pub stale_check: bool,
    pub files: Vec<FileReport>,
    pub violations: Vec<Violation>,
}

impl GateReport {
    pub fn pass(&self) -> bool {
        self.violations.is_empty()
    }
    pub fn totals(&self) -> BTreeMap<&'static str, usize> {
        let mut t = BTreeMap::new();
        let sum = |f: fn(&FileReport) -> usize| self.files.iter().map(f).sum::<usize>();
        t.insert("files", self.files.len());
        t.insert("theorems", sum(|f| f.theorems));
        t.insert("defs", sum(|f| f.defs));
        t.insert("other_decls", sum(|f| f.other_decls));
        t.insert("axiom_decls", sum(|f| f.axiom_decls));
        t.insert("anon_instances", sum(|f| f.anon_instances));
        t.insert(
            "original_print_axioms_lines",
            sum(|f| f.original_print_lines),
        );
        t.insert("generated_prints", sum(|f| f.generated_prints));
        t.insert("print_results_matched", sum(|f| f.print_results_matched));
        t.insert("native_decide_decls", sum(|f| f.native_decide_decls.len()));
        t.insert("violations", self.violations.len());
        t
    }
    pub fn to_json(&self) -> String {
        let t = self.totals();
        let mut hist: BTreeMap<String, usize> = BTreeMap::new();
        for f in &self.files {
            for (_, axs) in &f.decl_axioms {
                for ax in axs.iter().flatten() {
                    let key = if ax.contains(NATIVE_AXIOM_MARK) {
                        "<native_decide>".to_string()
                    } else {
                        ax.clone()
                    };
                    *hist.entry(key).or_default() += 1;
                }
            }
        }
        let mut s = String::new();
        s.push_str("{\n \"gate\": \"check_axiom_gate\",\n");
        s.push_str(&format!(" \"lean\": {},\n", json_str(&self.lean)));
        s.push_str(&format!(
            " \"lean_version\": {},\n",
            json_str(&self.lean_version)
        ));
        s.push_str(&format!(
            " \"stale_allowlist_check\": {},\n",
            self.stale_check
        ));
        s.push_str(" \"totals\": {");
        s.push_str(
            &t.iter()
                .map(|(k, v)| format!("{}: {v}", json_str(k)))
                .collect::<Vec<_>>()
                .join(", "),
        );
        s.push_str("},\n \"axiom_histogram_decl_uses\": {");
        s.push_str(
            &hist
                .iter()
                .map(|(k, v)| format!("{}: {v}", json_str(k)))
                .collect::<Vec<_>>()
                .join(", "),
        );
        s.push_str("},\n \"violations\": [");
        s.push_str(
            &self
                .violations
                .iter()
                .map(|v| {
                    format!(
                        "{{\"kind\": {}, \"file\": {}, \"decl\": {}, \"detail\": {}}}",
                        json_str(&v.kind),
                        json_str(&v.file),
                        v.decl
                            .as_deref()
                            .map(json_str)
                            .unwrap_or_else(|| "null".into()),
                        json_str(&v.detail)
                    )
                })
                .collect::<Vec<_>>()
                .join(", "),
        );
        s.push_str("],\n \"files\": [");
        s.push_str(
            &self
                .files
                .iter()
                .map(|f| {
                    format!(
                        "{{\"file\": {}, \"module\": {}, \"sha256\": {}, \"theorems\": {}, \
                         \"defs\": {}, \"other_decls\": {}, \"axiom_decls\": {}, \
                         \"anon_instances\": {}, \"original_print_axioms_lines\": {}, \
                         \"generated_prints\": {}, \"print_results_matched\": {}, \
                         \"native_decide_decls\": [{}], \"compile_exit\": {}}}",
                        json_str(&f.file),
                        json_str(&f.module),
                        json_str(&f.sha256),
                        f.theorems,
                        f.defs,
                        f.other_decls,
                        f.axiom_decls,
                        f.anon_instances,
                        f.original_print_lines,
                        f.generated_prints,
                        f.print_results_matched,
                        f.native_decide_decls
                            .iter()
                            .map(|d| json_str(d))
                            .collect::<Vec<_>>()
                            .join(", "),
                        f.compile_exit
                            .map(|c| c.to_string())
                            .unwrap_or_else(|| "null".into())
                    )
                })
                .collect::<Vec<_>>()
                .join(", "),
        );
        s.push_str(&format!("],\n \"pass\": {}\n}}\n", self.pass()));
        s
    }
}

pub fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Blank comments and string/char literals, preserving newlines.
/// Char literals (`'"'`, `'\''`) are blanked whole so their quote is
/// never mistaken for a string start (attack B03).
pub fn strip_comments_strings(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out: Vec<char> = Vec::with_capacity(n);
    let mut i = 0;
    let mut depth = 0usize;
    while i < n {
        if depth > 0 {
            if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
                depth += 1;
                out.extend([' ', ' ']);
                i += 2;
            } else if chars[i] == '-' && i + 1 < n && chars[i + 1] == '/' {
                depth -= 1;
                out.extend([' ', ' ']);
                i += 2;
            } else {
                out.push(if chars[i] == '\n' { '\n' } else { ' ' });
                i += 1;
            }
        } else if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
            depth = 1;
            out.extend([' ', ' ']);
            i += 2;
        } else if chars[i] == '-' && i + 1 < n && chars[i + 1] == '-' {
            while i < n && chars[i] != '\n' {
                out.push(' ');
                i += 1;
            }
        } else if chars[i] == '\''
            && (i == 0
                || !(chars[i - 1].is_alphanumeric() || chars[i - 1] == '_' || chars[i - 1] == '\''))
            && is_char_literal(&chars, i)
        {
            let len = char_literal_len(&chars, i);
            out.extend(std::iter::repeat_n(' ', len));
            i += len;
        } else if chars[i] == '"' {
            out.push(' ');
            i += 1;
            while i < n {
                if chars[i] == '\\' && i + 1 < n {
                    out.extend([' ', if chars[i + 1] == '\n' { '\n' } else { ' ' }]);
                    i += 2;
                    continue;
                }
                let c = chars[i];
                out.push(if c == '\n' { '\n' } else { ' ' });
                i += 1;
                if c == '"' {
                    break;
                }
            }
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out.into_iter().collect()
}

fn is_char_literal(chars: &[char], i: usize) -> bool {
    char_literal_len(chars, i) > 0
}

/// Length of `'<char>'` / `'\x'` starting at i, or 0.
fn char_literal_len(chars: &[char], i: usize) -> usize {
    if chars.get(i) != Some(&'\'') {
        return 0;
    }
    match chars.get(i + 1) {
        Some('\\') => {
            if chars.get(i + 3) == Some(&'\'') {
                4
            } else {
                0
            }
        }
        Some(c) if *c != '\'' && *c != '\\' && *c != '\n' && chars.get(i + 2) == Some(&'\'') => 3,
        _ => 0,
    }
}

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}
fn is_ident_cont(c: char) -> bool {
    // Lean identifiers may end in ' ? ! (e.g. iterateStep_succ',
    // buildDyn_head?, minList? in the corpus).
    c.is_alphanumeric() || c == '_' || c == '\'' || c == '?' || c == '!'
}

/// Parse one identifier component at `pos` (chars); returns end pos.
fn parse_ident(chars: &[char], mut pos: usize) -> Option<usize> {
    if chars.get(pos) == Some(&'«') {
        let mut j = pos + 1;
        while j < chars.len() && chars[j] != '»' {
            j += 1;
        }
        if j < chars.len() && j > pos + 1 {
            return Some(j + 1);
        }
        return None;
    }
    match chars.get(pos) {
        Some(c) if is_ident_start(*c) && *c != '_' => {
            pos += 1;
            while pos < chars.len() && is_ident_cont(chars[pos]) {
                pos += 1;
            }
            Some(pos)
        }
        _ => None,
    }
}

/// Parse dotted identifier `A.B.«c d»` at pos; returns (text, end).
fn parse_dotted(chars: &[char], pos: usize) -> Option<(String, usize)> {
    let mut end = parse_ident(chars, pos)?;
    loop {
        if chars.get(end) == Some(&'.') {
            if let Some(e2) = parse_ident(chars, end + 1) {
                end = e2;
                continue;
            }
        }
        break;
    }
    Some((chars[pos..end].iter().collect(), end))
}

fn skip_ws(chars: &[char], mut pos: usize) -> usize {
    while pos < chars.len() && (chars[pos] == ' ' || chars[pos] == '\t') {
        pos += 1;
    }
    pos
}

fn word_at(chars: &[char], pos: usize, word: &str) -> bool {
    let w: Vec<char> = word.chars().collect();
    chars.len() >= pos + w.len()
        && chars[pos..pos + w.len()] == w[..]
        && chars
            .get(pos + w.len())
            .map(|c| !is_ident_cont(*c))
            .unwrap_or(true)
}

const MODIFIERS: [&str; 6] = [
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "scoped",
];
const KINDS: [&str; 7] = [
    "theorem", "lemma", "def", "instance", "abbrev", "opaque", "axiom",
];

enum Frame {
    Ns {
        own: String,
        prefix: String,
    },
    Section {
        name: Option<String>,
    },
    /// `mutual ... end` block: the bare `end` closes the mutual
    /// block, NOT the enclosing namespace (CI #264: the first
    /// mutual block in AtlasBehavioralBinding.lean popped the
    /// namespace frame, so the remaining 93 declarations were
    /// extracted unqualified and their generated prints missed).
    Mutual,
}

/// Extract declarations. Returns (decls, anon_instances, print_lines).
pub fn extract_decls(src: &str) -> (Vec<Decl>, usize, usize) {
    let code = strip_comments_strings(src);
    let mut decls = Vec::new();
    let mut anon = 0usize;
    let mut prints = 0usize;
    let mut frames: Vec<Frame> = Vec::new();
    for (idx, line) in code.split('\n').enumerate() {
        let lineno = idx + 1;
        let chars: Vec<char> = line.chars().collect();
        let mut pos = skip_ws(&chars, 0);
        if word_at(&chars, pos, "#print") {
            let p2 = skip_ws(&chars, pos + 6);
            if word_at(&chars, p2, "axioms") {
                prints += 1;
                continue;
            }
        }
        if word_at(&chars, pos, "namespace") {
            let p2 = skip_ws(&chars, pos + 9);
            if let Some((name, end)) = parse_dotted(&chars, p2) {
                if skip_ws(&chars, end) == chars.len() {
                    let prefix = frames
                        .iter()
                        .filter_map(|f| match f {
                            Frame::Ns { own, .. } => Some(own.clone()),
                            _ => None,
                        })
                        .chain([name.clone()])
                        .collect::<Vec<_>>()
                        .join(".");
                    frames.push(Frame::Ns { own: name, prefix });
                    continue;
                }
            }
        }
        if word_at(&chars, pos, "section") {
            let p2 = skip_ws(&chars, pos + 7);
            let sec_name = if p2 == chars.len() {
                Some(None)
            } else {
                parse_ident(&chars, p2).and_then(|e| {
                    if skip_ws(&chars, e) == chars.len() {
                        Some(Some(chars[p2..e].iter().collect::<String>()))
                    } else {
                        None
                    }
                })
            };
            if let Some(name) = sec_name {
                frames.push(Frame::Section { name });
                continue;
            }
        }
        if word_at(&chars, pos, "mutual") && skip_ws(&chars, pos + 6) == chars.len() {
            frames.push(Frame::Mutual);
            continue;
        }
        if word_at(&chars, pos, "end") {
            let p2 = skip_ws(&chars, pos + 3);
            if p2 == chars.len() {
                frames.pop();
                continue;
            }
            if let Some((target, end)) = parse_dotted(&chars, p2) {
                if skip_ws(&chars, end) == chars.len() {
                    // `end X` closes the namespace/section named X and
                    // anything opened inside it. A named section end
                    // must NOT pop the enclosing namespace (corpus
                    // bug found 2026-12-26: BlocksDirect lost its
                    // namespace at `end Formatters`). No match: pop
                    // nothing; wrong names then fail loudly at print
                    // time instead of silently misqualifying decls.
                    if let Some(idx) = frames.iter().rposition(|f| match f {
                        Frame::Ns { own, prefix } => {
                            own == &target
                                || prefix == &target
                                || prefix.ends_with(&format!(".{target}"))
                        }
                        Frame::Section { name } => name.as_deref() == Some(target.as_str()),
                        Frame::Mutual => false,
                    }) {
                        frames.truncate(idx);
                    }
                    continue;
                }
            }
        }
        // optional attribute @[...] on the same line
        if chars.get(pos) == Some(&'@') && chars.get(pos + 1) == Some(&'[') {
            let mut depth = 0i32;
            let mut j = pos + 1;
            while j < chars.len() {
                match chars[j] {
                    '[' => depth += 1,
                    ']' => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            if j < chars.len() {
                pos = skip_ws(&chars, j + 1);
            }
        }
        let mut private = false;
        loop {
            let mut matched = false;
            for m in MODIFIERS {
                if word_at(&chars, pos, m) {
                    if m == "private" {
                        private = true;
                    }
                    pos = skip_ws(&chars, pos + m.len());
                    matched = true;
                    break;
                }
            }
            if !matched {
                break;
            }
        }
        let kind = KINDS.iter().find(|k| word_at(&chars, pos, k)).copied();
        if let Some(kind) = kind {
            let p2 = skip_ws(&chars, pos + kind.len());
            // A name must be separated by whitespace (kind checked word boundary).
            let name = if p2 > pos + kind.len() {
                parse_dotted(&chars, p2).map(|(n, _)| n)
            } else {
                None
            };
            match name {
                None => {
                    if kind == "instance" {
                        anon += 1;
                    }
                }
                Some(name) => {
                    let prefix = frames
                        .iter()
                        .filter_map(|f| match f {
                            Frame::Ns { own, .. } => Some(own.clone()),
                            _ => None,
                        })
                        .collect::<Vec<_>>()
                        .join(".");
                    let fqname = if prefix.is_empty() {
                        name.clone()
                    } else {
                        format!("{prefix}.{name}")
                    };
                    decls.push(Decl {
                        kind: kind.into(),
                        name,
                        fqname,
                        line: lineno,
                        private,
                    });
                }
            }
        }
    }
    (decls, anon, prints)
}

/// Blank `#print axioms ...` lines (code region only).
pub fn blank_original_prints(src: &str) -> String {
    let code = strip_comments_strings(src);
    let mut src_lines: Vec<&str> = src.split('\n').collect();
    for (i, cl) in code.split('\n').enumerate() {
        let chars: Vec<char> = cl.chars().collect();
        let pos = skip_ws(&chars, 0);
        if word_at(&chars, pos, "#print")
            && word_at(&chars, skip_ws(&chars, pos + 6), "axioms")
            && i < src_lines.len()
        {
            src_lines[i] = "";
        }
    }
    src_lines.join("\n")
}

pub fn forbidden_imports(src: &str) -> Vec<String> {
    let code = strip_comments_strings(src);
    let mut out = Vec::new();
    for line in code.split('\n') {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("import") {
            if rest.starts_with(char::is_whitespace) {
                let name = rest.split_whitespace().next().unwrap_or("");
                if name == "Lean" || name.starts_with("Lean.") {
                    out.push(name.to_string());
                }
            }
        }
    }
    out
}

pub fn imports_of(src: &str) -> Vec<String> {
    let code = strip_comments_strings(src);
    let mut out = Vec::new();
    for line in code.split('\n') {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("import") {
            if rest.starts_with(char::is_whitespace) {
                if let Some(name) = rest.split_whitespace().next() {
                    out.push(name.to_string());
                }
            }
        }
    }
    out
}

/// Parse allowlist JSON strictly (fail-closed schema).
pub fn parse_allowlist(text: &str) -> Allowlist {
    let mut al = Allowlist::default();
    let v = match crate::parse_json(text) {
        Ok(v) => v,
        Err(e) => {
            al.schema_errors
                .push(format!("allowlist is not valid JSON: {e}"));
            return al;
        }
    };
    let Some(obj) = v.as_obj() else {
        al.schema_errors
            .push("allowlist is not a JSON object".into());
        return al;
    };
    for (k, _) in obj {
        if !matches!(k.as_str(), "axioms" | "native_decide" | "_provenance") {
            al.schema_errors.push(format!("allowlist unknown key: {k}"));
        }
    }
    match v.get_last("axioms") {
        Some(crate::Json::Arr(items)) => {
            for it in items {
                match it.as_str() {
                    Some(s) if !s.trim().is_empty() => {
                        if !al.axioms.insert(s.to_string()) {
                            al.schema_errors
                                .push(format!("duplicate allowlisted axiom: {s}"));
                        }
                    }
                    _ => al
                        .schema_errors
                        .push("allowlist.axioms entry not a non-empty string".into()),
                }
            }
        }
        _ => al
            .schema_errors
            .push("allowlist.axioms missing or not a list".into()),
    }
    match v.get_last("native_decide") {
        Some(crate::Json::Arr(items)) => {
            for it in items {
                let file = it.get_last("file").and_then(|x| x.as_str());
                let decl = it.get_last("decl").and_then(|x| x.as_str());
                match (file, decl) {
                    (Some(f), Some(d)) if !f.is_empty() && !d.is_empty() => {
                        if !al.native_decide.insert((f.to_string(), d.to_string())) {
                            al.schema_errors
                                .push(format!("duplicate native_decide allowlist entry: {f} {d}"));
                        }
                    }
                    _ => al
                        .schema_errors
                        .push("allowlist.native_decide entry missing file/decl".into()),
                }
            }
        }
        _ => al
            .schema_errors
            .push("allowlist.native_decide missing or not a list".into()),
    }
    al
}

fn normalize_printed_name(name: &str, module: &str) -> String {
    let prefix = format!("_private.{module}.0.");
    if let Some(rest) = name.strip_prefix(&prefix) {
        return rest.to_string();
    }
    if name.starts_with("_private.") {
        if let Some(idx) = name.find(".0.") {
            return name[idx + 3..].to_string();
        }
    }
    name.to_string()
}

/// Parse `#print axioms` output lines (joining wrapped axiom lists).
pub fn parse_print_output(log: &str, module: &str) -> BTreeMap<String, Vec<Vec<String>>> {
    let mut results: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
    let lines: Vec<&str> = log.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let mut line = lines[i].trim().to_string();
        i += 1;
        if !line.starts_with('\'') {
            continue;
        }
        while line.contains("depends on axioms: [") && !line.contains(']') && i < lines.len() {
            line.push(' ');
            line.push_str(lines[i].trim());
            i += 1;
        }
        // Name may itself contain ' (iterateStep_succ'), so anchor on
        // the fixed suffix phrases instead of the first quote.
        let (name, rest) = if let Some(idx) = line.find("' does not depend on any axioms") {
            (&line[1..idx], "does not depend on any axioms")
        } else if let Some(idx) = line.find("' depends on axioms: [") {
            (&line[1..idx], &line[idx + 2..])
        } else {
            continue;
        };
        let axs: Option<Vec<String>> = if rest == "does not depend on any axioms" {
            Some(Vec::new())
        } else {
            rest.strip_prefix("depends on axioms: [")
                .and_then(|r| r.strip_suffix(']'))
                .map(|inner| {
                    inner
                        .split(',')
                        .map(|a| a.trim().to_string())
                        .filter(|a| !a.is_empty())
                        .collect()
                })
        };
        if let Some(axs) = axs {
            results
                .entry(normalize_printed_name(name, module))
                .or_default()
                .push(axs);
        }
    }
    results
}

pub struct GateConfig {
    pub lean: PathBuf,
    pub jobs: usize,
    pub timeout: Duration,
    pub stale_check: bool,
    pub keep_audit: Option<PathBuf>,
}

/// Locate Lean: explicit path, $LEAN, PATH, then elan toolchains
/// (prefer the pinned version). Returns None if not found.
pub fn find_lean(explicit: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = explicit {
        return Some(p.to_path_buf());
    }
    if let Ok(v) = std::env::var("LEAN") {
        if !v.is_empty() {
            return Some(PathBuf::from(v));
        }
    }
    if let Ok(path) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path) {
            let cand = dir.join("lean");
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let pinned = PathBuf::from(&home).join(format!(
            ".elan/toolchains/leanprover--lean4---v{DEFAULT_LEAN_VERSION}/bin/lean"
        ));
        if pinned.is_file() {
            return Some(pinned);
        }
        let tc = PathBuf::from(home).join(".elan/toolchains");
        if let Ok(rd) = std::fs::read_dir(tc) {
            let mut cands: Vec<PathBuf> = rd
                .filter_map(|e| e.ok())
                .map(|e| e.path().join("bin/lean"))
                .filter(|p| p.is_file())
                .collect();
            cands.sort();
            if let Some(c) = cands.pop() {
                return Some(c);
            }
        }
    }
    None
}

pub fn lean_version(lean: &Path) -> String {
    match Command::new(lean).arg("--version").output() {
        Ok(o) => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        Err(e) => format!("<cannot run lean: {e}>"),
    }
}

fn topo_order(deps: &BTreeMap<String, BTreeSet<String>>) -> Result<Vec<String>, String> {
    let mut done: BTreeSet<String> = BTreeSet::new();
    let mut order = Vec::new();
    let mut remaining: BTreeMap<String, BTreeSet<String>> = deps.clone();
    while !remaining.is_empty() {
        let ready: Vec<String> = remaining
            .iter()
            .filter(|(_, d)| d.is_subset(&done))
            .map(|(m, _)| m.clone())
            .collect();
        if ready.is_empty() {
            return Err(format!(
                "import cycle among: {}",
                remaining.keys().cloned().collect::<Vec<_>>().join(" ")
            ));
        }
        for m in ready {
            done.insert(m.clone());
            order.push(m.clone());
            remaining.remove(&m);
        }
    }
    Ok(order)
}

struct AuditCtx<'a> {
    lean: &'a Path,
    allowlist: &'a Allowlist,
    allowed_axioms: BTreeSet<String>,
    timeout: Duration,
}

fn audit_file(
    ctx: &AuditCtx,
    path: &Path,
    module: &str,
    olean_dir: &Path,
    audit_dir: &Path,
) -> FileReport {
    let fname = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut fr = FileReport {
        file: fname.clone(),
        module: module.to_string(),
        ..Default::default()
    };
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            fr.violations.push(Violation::new(
                "read_error",
                &fname,
                None,
                format!("cannot read file: {e}"),
            ));
            return fr;
        }
    };
    fr.sha256 = crate::sha256_hex(src.as_bytes());
    let (decls, anon, orig_prints) = extract_decls(&src);
    fr.anon_instances = anon;
    fr.original_print_lines = orig_prints;
    fr.theorems = decls
        .iter()
        .filter(|d| d.kind == "theorem" || d.kind == "lemma")
        .count();
    fr.defs = decls.iter().filter(|d| d.kind == "def").count();
    fr.axiom_decls = decls.iter().filter(|d| d.kind == "axiom").count();
    fr.other_decls = decls.len() - fr.theorems - fr.defs - fr.axiom_decls;

    // Duplicate extracted names: coverage of one would mask the other.
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    for d in &decls {
        *seen.entry(d.fqname.as_str()).or_default() += 1;
    }
    for (name, n) in &seen {
        if *n > 1 {
            fr.violations.push(Violation::new(
                "duplicate_decl_name",
                &fname,
                Some(name),
                format!("{n} extracted declarations share this name; print coverage ambiguous"),
            ));
        }
    }
    for imp in forbidden_imports(&src) {
        fr.violations.push(Violation::new(
            "forbidden_import_lean",
            &fname,
            None,
            format!("import {imp} enables elaborator sorryAx construction (A05)"),
        ));
    }

    let printable: Vec<&Decl> = decls.iter().filter(|d| d.kind != "axiom").collect();
    fr.generated_prints = printable.len();
    let mut audit_src = blank_original_prints(&src);
    if !audit_src.ends_with('\n') {
        audit_src.push('\n');
    }
    audit_src.push_str("\n-- generated by check_axiom_gate: print axioms for ALL declarations\n");
    for d in &printable {
        audit_src.push_str(&format!("#print axioms {}\n", d.fqname));
    }
    let audit_path = audit_dir.join(&fname);
    if let Err(e) = std::fs::write(&audit_path, &audit_src) {
        fr.violations.push(Violation::new(
            "internal_error",
            &fname,
            None,
            format!("cannot write audit copy: {e}"),
        ));
        return fr;
    }

    let mut lean_path = olean_dir.to_string_lossy().into_owned();
    if let Ok(extra) = std::env::var("LEAN_PATH") {
        if !extra.is_empty() {
            lean_path = format!("{lean_path}:{extra}");
        }
    }
    let olean_out = olean_dir.join(format!("{module}.olean"));
    let mut cmd = Command::new(ctx.lean);
    cmd.arg("-R")
        .arg(audit_dir)
        .arg("-o")
        .arg(&olean_out)
        .arg(&audit_path)
        .env("LEAN_PATH", &lean_path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let (exit, log) = run_with_timeout(&mut cmd, ctx.timeout);
    fr.compile_exit = exit;
    if exit != Some(0) {
        let tail: String = log
            .chars()
            .rev()
            .take(4000)
            .collect::<String>()
            .chars()
            .rev()
            .collect();
        fr.violations.push(Violation::new(
            if exit.is_none() {
                "compile_timeout"
            } else {
                "compile_error"
            },
            &fname,
            None,
            tail,
        ));
    }
    let mut sorry_warned = false;
    for line in log.lines() {
        if line.contains("warning: declaration uses 'sorry'")
            || line.contains("warning: declaration uses `sorry`")
        {
            sorry_warned = true;
            fr.violations.push(Violation::new(
                "sorry_warning",
                &fname,
                None,
                line.trim().to_string(),
            ));
        }
    }

    let results = parse_print_output(&log, module);
    let mut native_seen: BTreeSet<String> = BTreeSet::new();
    let mut sorry_ax_attributed = false;
    for d in &printable {
        let fq = &d.fqname;
        match results.get(fq) {
            None => {
                fr.violations.push(Violation::new(
                    "missing_print",
                    &fname,
                    Some(fq),
                    "no #print axioms output; coverage unproven",
                ));
                fr.decl_axioms.push((fq.clone(), None));
            }
            Some(outs) => {
                fr.print_results_matched += 1;
                if outs.len() > 1 {
                    fr.violations.push(Violation::new(
                        "duplicate_print",
                        &fname,
                        Some(fq),
                        format!("{} outputs for one generated print", outs.len()),
                    ));
                }
                let axs = outs[0].clone();
                for ax in &axs {
                    if ax == "sorryAx" {
                        sorry_ax_attributed = true;
                        fr.violations
                            .push(Violation::new("sorryAx", &fname, Some(fq), ""));
                    } else if ax.contains(NATIVE_AXIOM_MARK) {
                        native_seen.insert(fq.clone());
                        if !ctx
                            .allowlist
                            .native_decide
                            .contains(&(fname.clone(), fq.clone()))
                        {
                            fr.violations.push(Violation::new(
                                "native_decide_undeclared",
                                &fname,
                                Some(fq),
                                format!("axiom {ax}"),
                            ));
                        }
                    } else if !ctx.allowed_axioms.contains(ax) {
                        fr.violations.push(Violation::new(
                            "undeclared_axiom",
                            &fname,
                            Some(fq),
                            format!("axiom {ax}"),
                        ));
                    }
                }
                fr.decl_axioms.push((fq.clone(), Some(axs)));
            }
        }
    }
    if log.contains("sorryAx") && !sorry_ax_attributed && !sorry_warned {
        fr.violations.push(Violation::new(
            "sorryAx_unattributed",
            &fname,
            None,
            "sorryAx appears in compile log outside any parsed print output",
        ));
    }
    for d in decls.iter().filter(|d| d.kind == "axiom") {
        if !ctx.allowed_axioms.contains(&d.fqname) {
            fr.violations.push(Violation::new(
                "axiom_declaration_undeclared",
                &fname,
                Some(&d.fqname),
                "axiom declaration not in allowlist.axioms",
            ));
        }
        fr.decl_axioms.push((d.fqname.clone(), None));
    }
    fr.native_decide_decls = native_seen.into_iter().collect();
    fr
}

fn run_with_timeout(cmd: &mut Command, timeout: Duration) -> (Option<i32>, String) {
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => return (None, format!("cannot spawn lean: {e}")),
    };
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if start.elapsed() > timeout {
                    let _ = child.kill();
                    let out = child.wait_with_output();
                    let mut log = String::new();
                    if let Ok(o) = out {
                        log.push_str(&String::from_utf8_lossy(&o.stdout));
                        log.push_str(&String::from_utf8_lossy(&o.stderr));
                    }
                    log.push_str(&format!("\n<killed after {}s timeout>", timeout.as_secs()));
                    return (None, log);
                }
                std::thread::sleep(Duration::from_millis(50));
            }
            Err(e) => return (None, format!("wait failed: {e}")),
        }
    }
    match child.wait_with_output() {
        Ok(o) => {
            let mut log = String::from_utf8_lossy(&o.stdout).into_owned();
            log.push_str(&String::from_utf8_lossy(&o.stderr));
            (o.status.code(), log)
        }
        Err(e) => (None, format!("collect output failed: {e}")),
    }
}

/// Run the gate over `files` (flat corpus or single file).
/// Err = usage/internal error (exit 2 at the CLI), never a pass.
pub fn run_gate(
    files: &[PathBuf],
    allowlist: &Allowlist,
    cfg: &GateConfig,
) -> Result<GateReport, String> {
    if files.is_empty() {
        return Err("no .lean files".into());
    }
    let mut modules: BTreeMap<String, PathBuf> = BTreeMap::new();
    for p in files {
        let stem = p
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .ok_or_else(|| format!("bad file name: {}", p.display()))?;
        if modules.insert(stem.clone(), p.clone()).is_some() {
            return Err(format!("duplicate module name in corpus: {stem}"));
        }
    }
    let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (module, p) in &modules {
        let src =
            std::fs::read_to_string(p).map_err(|e| format!("cannot read {}: {e}", p.display()))?;
        let mut ds = BTreeSet::new();
        for imp in imports_of(&src) {
            let top = imp.split('.').next().unwrap_or("");
            if modules.contains_key(top) && top != module {
                ds.insert(top.to_string());
            }
        }
        deps.insert(module.clone(), ds);
    }
    let order = topo_order(&deps)?;

    let tmp = std::env::temp_dir().join(format!(
        "axiom-gate-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    let audit_dir = cfg
        .keep_audit
        .clone()
        .unwrap_or_else(|| tmp.join("audit-src"));
    let olean_dir = tmp.join("oleans");
    std::fs::create_dir_all(&audit_dir).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&olean_dir).map_err(|e| e.to_string())?;

    let ctx = AuditCtx {
        lean: &cfg.lean,
        allowlist,
        allowed_axioms: allowlist
            .axioms
            .iter()
            .cloned()
            .chain(STANDARD_AXIOMS.iter().map(|s| s.to_string()))
            .collect(),
        timeout: cfg.timeout,
    };
    let jobs = cfg.jobs.max(1);
    let mut reports: BTreeMap<String, FileReport> = BTreeMap::new();
    let mut done: BTreeSet<String> = BTreeSet::new();
    let mut pending: Vec<String> = order.clone();
    while !pending.is_empty() {
        let ready: Vec<String> = pending
            .iter()
            .filter(|m| deps[*m].is_subset(&done))
            .cloned()
            .collect();
        if ready.is_empty() {
            return Err("scheduler stuck (import cycle?)".into());
        }
        for chunk in ready.chunks(jobs) {
            let chunk_reports: Vec<(String, FileReport)> = std::thread::scope(|scope| {
                let handles: Vec<_> = chunk
                    .iter()
                    .map(|m| {
                        let ctx = &ctx;
                        let path = &modules[m];
                        let olean_dir = &olean_dir;
                        let audit_dir = &audit_dir;
                        scope.spawn(move || {
                            (m.clone(), audit_file(ctx, path, m, olean_dir, audit_dir))
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|h| {
                        h.join().unwrap_or_else(|_| {
                            (
                                String::new(),
                                FileReport {
                                    violations: vec![Violation::new(
                                        "internal_error",
                                        "",
                                        None,
                                        "audit thread panicked",
                                    )],
                                    ..Default::default()
                                },
                            )
                        })
                    })
                    .collect()
            });
            for (m, fr) in chunk_reports {
                if !m.is_empty() {
                    done.insert(m.clone());
                    reports.insert(m, fr);
                }
            }
        }
        pending.retain(|m| !done.contains(m));
    }
    let file_reports: Vec<FileReport> = order
        .iter()
        .map(|m| reports.remove(m).unwrap_or_default())
        .collect();

    let mut violations: Vec<Violation> = Vec::new();
    for e in &allowlist.schema_errors {
        violations.push(Violation::new("allowlist_schema", "", None, e.clone()));
    }
    for fr in &file_reports {
        violations.extend(fr.violations.iter().cloned());
    }
    if cfg.stale_check {
        let seen_native: BTreeSet<(String, String)> = file_reports
            .iter()
            .flat_map(|fr| {
                fr.native_decide_decls
                    .iter()
                    .map(|d| (fr.file.clone(), d.clone()))
                    .collect::<Vec<_>>()
            })
            .collect();
        for entry in &allowlist.native_decide {
            if !seen_native.contains(entry) {
                violations.push(Violation::new(
                    "stale_allowlist_entry",
                    &entry.0,
                    Some(&entry.1),
                    "allowlisted for native_decide but no native_decide axiom found \
                     (missing decl or no longer uses native_decide)",
                ));
            }
        }
        let declared_axioms: BTreeSet<String> = file_reports
            .iter()
            .flat_map(|fr| fr.decl_axioms.iter().map(|(n, _)| n.clone()))
            .collect();
        for ax in &allowlist.axioms {
            if !declared_axioms.contains(ax) && !STANDARD_AXIOMS.contains(&ax.as_str()) {
                violations.push(Violation::new(
                    "stale_allowlist_entry",
                    "",
                    Some(ax),
                    "allowlisted axiom not declared in the audited corpus",
                ));
            }
        }
    }
    if cfg.keep_audit.is_none() {
        let _ = std::fs::remove_dir_all(&tmp);
    } else {
        let _ = std::fs::remove_dir_all(&olean_dir);
    }
    Ok(GateReport {
        lean: cfg.lean.to_string_lossy().into_owned(),
        lean_version: lean_version(&cfg.lean),
        stale_check: cfg.stale_check,
        files: file_reports,
        violations,
    })
}
