//! Atlas-general root12: decidable-fragment F12 credit authority
//! (yellow LOCK mizan-atlas-general12-20261229-1558, PATTERN_VERSION 21).
//! Beside every claim: Mizan headline pass 0/11, fail 11/11, headline refused.
//!
//! Credit (only via `--fragment-credit12`) requires, conjunctively:
//! enumerated test-oracle site, clean P0 oracle provenance, CUT and
//! assert both in fragment F12, baseline test passes with the assert
//! segment executed, symbolic falsifiability proven by a verified
//! witness (concrete valuation evaluated under the F12 interpreter
//! below, no panic/overflow, predicate false, recorded in export),
//! proven non-identity on the concrete taken path, and no loud
//! hazard site in the crate. Invariant, unknown, out-of-fragment,
//! forwarded-oracle and ambiguous sites are loud, never credited.
//! Mutant/probe/sampling evidence is diagnostic only and is not
//! consulted here. `credits_spent` is always 0. Soundness over
//! completeness: unknown => loud.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const FRAGMENT12_SOLVER_TIMEOUT_MS: u64 = 1000;
pub const FRAGMENT12_PATH_CAP: usize = 64;
pub const FRAGMENT12_STMT_CAP: usize = 64;
pub const FRAGMENT12_NODE_CAP: usize = 256;
pub const FRAGMENT12_BRANCH_DEPTH_CAP: usize = 6;
pub const FRAGMENT12_BASELINE_TIMEOUT_SECS: u64 = 180;
pub const FRAGMENT12_SCOPE: &str = "scope=source-enumerated-candidates-in-compiled-configuration(host=x86_64-unknown-linux-gnu,profile=test,panic=unwind,enumeration-completeness-not-proven-beyond-enumerated-candidates)-restricted-to-decidable-fragment-F12:credit-only-for-test-oracle-assert-over-one-CUT-call-with-integer/bool-parameters-and-result,straight-line+if/else(+bool/integer-literal-match),linear-arithmetic-plus-degree<=2-monomials,abs/min/max/clamp,comparisons-and-boolean-combinations,where-symbolic-falsifiability-is-proven-by-a-verified-witness,oracle-provenance-is-clean-P0,the-assert-is-not-identity/projection-on-the-taken-path,and-the-site-executed-in-the-baseline-run;invariant,unknown,out-of-fragment,forwarded-oracle,and-ambiguous-sites-are-loud-never-credited;CUT-hazard-sites-are-a-separate-denominator,live-CUT-unwrap/expect-is-behaviour,exit/abort-is-never-credited;credits_spent=0;beside-Mizan-headline-pass-0/11,fail-11/11,headline-refused";
pub const EXEC_CREDIT_DEMOTION_SCOPE: &str =
    "root11-killed-attempt2/2-counted-progress-0;--exec-credit-is-diagnostic-only-candidate-only-experimental-never-a-quality-pass;beside-Mizan-headline-pass-0/11,fail-11/11,headline-refused";

#[derive(Clone, Debug)]
pub struct FragmentSite {
    pub id: String,
    pub role: String,    // test-oracle | cut-hazard | doctest
    pub outcome: String, // credited | loud:<reason> | hazard-behaviour | hazard-loud:<reason>
    pub file: String,
    pub line: usize,
    pub detail: String,
    pub witness: String, // empty when none
}

#[derive(Clone, Debug, Default)]
pub struct Fragment12Report {
    pub sites: Vec<FragmentSite>,
    pub test_oracle_total: usize,
    pub credited: usize,
    pub loud: usize,
    pub hazard_total: usize,
    pub hazard_behaviour: usize,
    pub hazard_loud: usize,
    pub doctest_total: usize,
    pub enumerated_total: usize,
    pub unexplained: usize,
    pub dropped: usize,
    pub credits_spent: usize,
    pub baseline: String,
    pub passed: bool,
}

// ---------- tokenizer ----------

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Ident(String),
    Int(i128),
    Float,
    Str,
    Char,
    Punct(String),
}

#[derive(Clone, Debug)]
struct Token {
    tok: Tok,
    line: usize,
}

impl Token {
    fn ident(&self) -> Option<&str> {
        match &self.tok {
            Tok::Ident(s) => Some(s),
            _ => None,
        }
    }
    fn is_punct(&self, p: &str) -> bool {
        matches!(&self.tok, Tok::Punct(s) if s == p)
    }
}

fn tokenize(src: &str) -> (Vec<Token>, Vec<(usize, String)>) {
    // Returns tokens and doc-comment lines (line, text) for doctests.
    let bytes = src.as_bytes();
    let mut toks = Vec::new();
    let mut docs = Vec::new();
    let mut i = 0usize;
    let mut line = 1usize;
    let n = bytes.len();
    while i < n {
        let c = bytes[i] as char;
        if c == '\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if src[i..].starts_with("//") {
            let end = src[i..].find('\n').map(|e| i + e).unwrap_or(n);
            let text = &src[i..end];
            if text.starts_with("///") && !text.starts_with("////") {
                docs.push((line, text[3..].to_string()));
            } else if text.starts_with("//!") {
                docs.push((line, text[3..].to_string()));
            }
            i = end;
            continue;
        }
        if src[i..].starts_with("/*") {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if src[i..].starts_with("/*") {
                    depth += 1;
                    i += 2;
                } else if src[i..].starts_with("*/") {
                    depth -= 1;
                    i += 2;
                } else {
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
            }
            continue;
        }
        // raw string r#"..."# / r"..." / br#""#
        let raw_start = if src[i..].starts_with("br#") || src[i..].starts_with("br\"") {
            Some(i + 2)
        } else if src[i..].starts_with("r#") || src[i..].starts_with("r\"") {
            Some(i + 1)
        } else {
            None
        };
        if let Some(mut j) = raw_start {
            let mut hashes = 0usize;
            while j < n && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < n && bytes[j] == b'"' {
                let close = format!("\"{}", "#".repeat(hashes));
                let start_line = line;
                match src[j + 1..].find(&close) {
                    Some(e) => {
                        line += src[j..j + 1 + e].matches('\n').count();
                        i = j + 1 + e + close.len();
                    }
                    None => {
                        i = n;
                    }
                }
                toks.push(Token {
                    tok: Tok::Str,
                    line: start_line,
                });
                continue;
            }
        }
        if c == '"' || (c == 'b' && i + 1 < n && bytes[i + 1] == b'"') {
            let start_line = line;
            if c == 'b' {
                i += 1;
            }
            i += 1;
            while i < n {
                match bytes[i] {
                    b'\\' => i += 2,
                    b'"' => {
                        i += 1;
                        break;
                    }
                    b'\n' => {
                        line += 1;
                        i += 1;
                    }
                    _ => i += 1,
                }
            }
            toks.push(Token {
                tok: Tok::Str,
                line: start_line,
            });
            continue;
        }
        if c == '\'' {
            // char literal vs lifetime
            let rest = &src[i..];
            let is_char = rest.starts_with("'\\")
                || (rest.chars().nth(2) == Some('\'') && rest.chars().nth(1).is_some());
            if is_char {
                let mut j = i + 1;
                while j < n {
                    if bytes[j] == b'\\' {
                        j += 2;
                    } else if bytes[j] == b'\'' {
                        j += 1;
                        break;
                    } else {
                        j += 1;
                    }
                }
                toks.push(Token {
                    tok: Tok::Char,
                    line,
                });
                i = j;
                continue;
            }
            toks.push(Token {
                tok: Tok::Punct("'".into()),
                line,
            });
            i += 1;
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            let mut is_float = false;
            if src[i..].starts_with("0x") || src[i..].starts_with("0X") {
                i += 2;
                while i < n && (bytes[i] as char).is_ascii_hexdigit() || i < n && bytes[i] == b'_' {
                    i += 1;
                }
                let text: String = src[start + 2..i].chars().filter(|&ch| ch != '_').collect();
                let v = i128::from_str_radix(&text, 16).unwrap_or(i128::MAX);
                // suffix
                while i < n && (bytes[i] as char).is_ascii_alphanumeric() {
                    i += 1;
                }
                toks.push(Token {
                    tok: Tok::Int(v),
                    line,
                });
                continue;
            }
            if src[i..].starts_with("0b") || src[i..].starts_with("0o") {
                let radix = if bytes[i + 1] == b'b' { 2 } else { 8 };
                i += 2;
                while i < n && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let text: String = src[start + 2..i]
                    .chars()
                    .filter(|&ch| ch != '_')
                    .take_while(|ch| ch.is_digit(radix))
                    .collect();
                let v = i128::from_str_radix(&text, radix).unwrap_or(i128::MAX);
                toks.push(Token {
                    tok: Tok::Int(v),
                    line,
                });
                continue;
            }
            while i < n && ((bytes[i] as char).is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            if i < n && bytes[i] == b'.' && i + 1 < n && (bytes[i + 1] as char).is_ascii_digit() {
                is_float = true;
                i += 1;
                while i < n && ((bytes[i] as char).is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            if i < n && (bytes[i] == b'e' || bytes[i] == b'E') {
                let mut j = i + 1;
                if j < n && (bytes[j] == b'+' || bytes[j] == b'-') {
                    j += 1;
                }
                if j < n && (bytes[j] as char).is_ascii_digit() {
                    is_float = true;
                    i = j;
                    while i < n && (bytes[i] as char).is_ascii_digit() {
                        i += 1;
                    }
                }
            }
            let num_end = i;
            while i < n && (bytes[i] as char).is_ascii_alphanumeric() {
                i += 1;
            }
            if is_float {
                toks.push(Token {
                    tok: Tok::Float,
                    line,
                });
            } else {
                let text: String = src[start..num_end]
                    .chars()
                    .filter(|&ch| ch != '_')
                    .collect();
                let v: i128 = text.parse().unwrap_or(i128::MAX);
                toks.push(Token {
                    tok: Tok::Int(v),
                    line,
                });
            }
            continue;
        }
        if c.is_alphabetic() || c == '_' {
            let start = i;
            while i < n {
                let ch = src[i..].chars().next().unwrap();
                if ch.is_alphanumeric() || ch == '_' {
                    i += ch.len_utf8();
                } else {
                    break;
                }
            }
            let mut word = src[start..i].to_string();
            if word == "r" && i < n && bytes[i] == b'#' {
                // raw identifier r#fn
                let s2 = i + 1;
                let mut j = s2;
                while j < n && ((bytes[j] as char).is_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                word = src[s2..j].to_string();
                i = j;
            }
            toks.push(Token {
                tok: Tok::Ident(word),
                line,
            });
            continue;
        }
        // punctuation, longest first
        let mut matched = None;
        for p in [
            "<<=", ">>=", "..=", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=",
            "*=", "/=", "%=", "<<", ">>", "..", "&=", "|=", "^=",
        ] {
            if src[i..].starts_with(p) {
                matched = Some(p);
                break;
            }
        }
        if let Some(p) = matched {
            toks.push(Token {
                tok: Tok::Punct(p.into()),
                line,
            });
            i += p.len();
        } else {
            let ch = src[i..].chars().next().unwrap();
            toks.push(Token {
                tok: Tok::Punct(ch.to_string()),
                line,
            });
            i += ch.len_utf8();
        }
    }
    (toks, docs)
}

// ---------- item model ----------

#[derive(Clone, Debug, Default)]
#[allow(dead_code)] // retained parsed-model metadata
struct FnDef {
    name: String,
    file: String,
    line: usize,
    params: Vec<(String, String)>, // name, type text
    ret: String,
    body: Vec<Token>,
    body_start: usize, // token index in file
    body_end: usize,
    file_idx: usize,
    in_test_ctx: bool,
    is_test: bool,
    ignore: bool,
    should_panic: bool,
    bench: bool,
    cfg_ambiguous: bool,
    generics: bool,
    is_async: bool,
    is_unsafe: bool,
    is_const_fn: bool,
    trait_impl: bool,
    impl_type: Option<String>,
    module: Vec<String>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)] // retained parsed-model metadata
struct ConstDef {
    name: String,
    expr: Vec<Token>,
    in_test_ctx: bool,
    ty: String,
}

#[derive(Clone, Debug, Default)]
struct FileModel {
    rel: String,
    toks: Vec<Token>,
    docs: Vec<(usize, String)>,
    in_tests_dir: bool,
    aliases: BTreeMap<String, String>, // alias -> full path
    glob_prefixes: Vec<String>,
    macro_def_ranges: Vec<(usize, usize)>,
    attr_ranges: Vec<(usize, usize)>,
    use_ranges: Vec<(usize, usize)>,
}

struct CrateModel {
    files: Vec<FileModel>,
    fns: Vec<FnDef>,
    consts: Vec<ConstDef>,
    item_macros: Vec<(usize, usize, String, bool)>, // file_idx, line, name, in_test_ctx
    macro_def_names: BTreeSet<String>,
}

fn tok_text(t: &Token) -> String {
    match &t.tok {
        Tok::Ident(s) => s.clone(),
        Tok::Int(v) => v.to_string(),
        Tok::Float => "0.0".into(),
        Tok::Str => "\"\"".into(),
        Tok::Char => "'x'".into(),
        Tok::Punct(p) => p.clone(),
    }
}

fn join_toks(toks: &[Token]) -> String {
    toks.iter().map(tok_text).collect::<Vec<_>>().join("")
}

/// Find matching close for toks[open] which is one of ( [ { .
fn match_delim(toks: &[Token], open: usize) -> Option<usize> {
    let (o, c) = match toks.get(open).map(tok_text).as_deref() {
        Some("(") => ("(", ")"),
        Some("[") => ("[", "]"),
        Some("{") => ("{", "}"),
        _ => return None,
    };
    let mut depth = 0usize;
    for (idx, t) in toks.iter().enumerate().skip(open) {
        if t.is_punct(o) {
            depth += 1;
        } else if t.is_punct(c) {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

/// Split token slice at top-level commas.
fn split_commas(toks: &[Token]) -> Vec<Vec<Token>> {
    let mut parts = Vec::new();
    let mut cur = Vec::new();
    let mut depth = 0i32;
    for t in toks {
        match tok_text(t).as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            "," if depth == 0 => {
                parts.push(std::mem::take(&mut cur));
                continue;
            }
            _ => {}
        }
        cur.push(t.clone());
    }
    if !cur.is_empty() || !parts.is_empty() {
        parts.push(cur);
    }
    parts.into_iter().filter(|p| !p.is_empty()).collect()
}

// ---------- item parser ----------

struct ItemParser<'a> {
    toks: &'a [Token],
    file_idx: usize,
    rel: String,
    in_tests_dir: bool,
}

#[derive(Default, Clone)]
struct Attrs {
    is_test: bool,
    ignore: bool,
    should_panic: bool,
    bench: bool,
    cfg_test: bool,
    cfg_other: bool,
    doc: bool,
}

impl<'a> ItemParser<'a> {
    fn parse_items(
        &self,
        start: usize,
        end: usize,
        in_test_ctx: bool,
        module: &[String],
        model: &mut CrateModel,
        impl_ctx: Option<(Option<String>, bool)>, // (impl type, trait impl)
    ) {
        let toks = self.toks;
        let mut i = start;
        while i < end {
            // attributes
            let mut attrs = Attrs::default();
            while i < end && toks[i].is_punct("#") {
                if i + 1 < end && toks[i + 1].is_punct("[") {
                    if let Some(close) = match_delim(toks, i + 1) {
                        let inner = &toks[i + 2..close.min(end)];
                        let text = join_toks(inner);
                        let first = inner.first().and_then(|t| t.ident()).unwrap_or("");
                        match first {
                            "test" => attrs.is_test = true,
                            "ignore" => attrs.ignore = true,
                            "should_panic" => attrs.should_panic = true,
                            "bench" => attrs.bench = true,
                            "doc" => attrs.doc = true,
                            "cfg" => {
                                if text == "cfg(test)" {
                                    attrs.cfg_test = true;
                                } else {
                                    attrs.cfg_other = true;
                                }
                            }
                            "cfg_attr" => attrs.cfg_other = true,
                            _ => {}
                        }
                        model.files[self.file_idx].attr_ranges.push((i, close + 1));
                        i = close + 1;
                        continue;
                    }
                }
                break;
            }
            if i >= end {
                break;
            }
            // visibility / qualifiers
            let mut is_async = false;
            let mut is_unsafe = false;
            let mut is_const_fn = false;
            let mut is_extern = false;
            loop {
                match toks.get(i).and_then(|t| t.ident()) {
                    Some("pub") => {
                        i += 1;
                        if i < end && toks[i].is_punct("(") {
                            if let Some(c) = match_delim(toks, i) {
                                i = c + 1;
                            }
                        }
                    }
                    Some("async") => {
                        is_async = true;
                        i += 1;
                    }
                    Some("unsafe") => {
                        // unsafe fn / unsafe impl / unsafe trait / unsafe extern
                        let next = toks.get(i + 1).and_then(|t| t.ident()).unwrap_or("");
                        if ["fn", "impl", "trait", "extern", "auto"].contains(&next) {
                            is_unsafe = true;
                            i += 1;
                        } else {
                            break;
                        }
                    }
                    Some("const") if toks.get(i + 1).and_then(|t| t.ident()) == Some("fn") => {
                        is_const_fn = true;
                        i += 1;
                    }
                    Some("extern") => {
                        is_extern = true;
                        i += 1;
                        if i < end && matches!(toks[i].tok, Tok::Str) {
                            i += 1;
                        }
                    }
                    Some("default") | Some("final") | Some("override") => i += 1,
                    _ => break,
                }
            }
            if i >= end {
                break;
            }
            let kw = toks[i].ident().unwrap_or("").to_string();
            let item_test_ctx = in_test_ctx || attrs.cfg_test || self.in_tests_dir;
            match kw.as_str() {
                "use" => {
                    let semi = (i..end).find(|&j| toks[j].is_punct(";")).unwrap_or(end);
                    self.record_use(&toks[i + 1..semi], model);
                    model.files[self.file_idx]
                        .use_ranges
                        .push((i, (semi + 1).min(end)));
                    i = (semi + 1).min(end);
                }
                "mod" => {
                    let name = toks
                        .get(i + 1)
                        .and_then(|t| t.ident())
                        .unwrap_or("")
                        .to_string();
                    let mut j = i + 2;
                    if j < end && toks[j].is_punct("{") {
                        if let Some(close) = match_delim(toks, j) {
                            let mut sub = module.to_vec();
                            sub.push(name);
                            self.parse_items(
                                j + 1,
                                close.min(end),
                                item_test_ctx,
                                &sub,
                                model,
                                None,
                            );
                            i = close + 1;
                            continue;
                        }
                    }
                    while j < end && !toks[j].is_punct(";") {
                        j += 1;
                    }
                    i = (j + 1).min(end);
                }
                "fn" => {
                    i = self.parse_fn(
                        i,
                        end,
                        item_test_ctx,
                        module,
                        &attrs,
                        is_async,
                        is_unsafe || is_extern,
                        is_const_fn,
                        impl_ctx.clone(),
                        model,
                    );
                }
                "const" | "static" => {
                    // const NAME: TY = expr;  (const fn handled above)
                    let name = toks
                        .get(i + 1)
                        .and_then(|t| t.ident())
                        .unwrap_or("")
                        .to_string();
                    let semi = (i..end).find(|&j| toks[j].is_punct(";")).unwrap_or(end);
                    if let Some(eq) = (i..semi).find(|&j| toks[j].is_punct("=")) {
                        let colon = (i..eq).find(|&j| toks[j].is_punct(":"));
                        let ty = colon
                            .map(|c| join_toks(&toks[c + 1..eq]))
                            .unwrap_or_default();
                        if kw == "const" && !name.is_empty() {
                            model.consts.push(ConstDef {
                                name,
                                expr: toks[eq + 1..semi].to_vec(),
                                in_test_ctx: item_test_ctx,
                                ty,
                            });
                        }
                    }
                    i = (semi + 1).min(end);
                }
                "impl" => {
                    // impl[<..>] [Trait for] Type [where ..] { items }
                    let mut j = i + 1;
                    let mut generics = false;
                    if j < end && toks[j].is_punct("<") {
                        generics = true;
                        j = skip_angle(toks, j, end);
                    }
                    let brace = (j..end).find(|&k| toks[k].is_punct("{") || toks[k].is_punct(";"));
                    match brace {
                        Some(b) if toks[b].is_punct("{") => {
                            let header = &toks[j..b];
                            let for_pos = header.iter().position(|t| t.ident() == Some("for"));
                            let (impl_type, trait_impl) = match for_pos {
                                Some(p) => (Some(join_toks(&header[p + 1..])), true),
                                None => (Some(join_toks(header)), false),
                            };
                            let _ = generics;
                            if let Some(close) = match_delim(toks, b) {
                                self.parse_items(
                                    b + 1,
                                    close.min(end),
                                    item_test_ctx,
                                    module,
                                    model,
                                    Some((impl_type, trait_impl)),
                                );
                                i = close + 1;
                                continue;
                            }
                            i = end;
                        }
                        Some(b) => i = b + 1,
                        None => i = end,
                    }
                }
                "trait" => {
                    let mut j = i + 1;
                    while j < end && !toks[j].is_punct("{") && !toks[j].is_punct(";") {
                        j += 1;
                    }
                    if j < end && toks[j].is_punct("{") {
                        if let Some(close) = match_delim(toks, j) {
                            self.parse_items(
                                j + 1,
                                close.min(end),
                                item_test_ctx,
                                module,
                                model,
                                Some((None, true)),
                            );
                            i = close + 1;
                            continue;
                        }
                    }
                    i = (j + 1).min(end);
                }
                "macro_rules" => {
                    // macro_rules! name { ... }
                    let mut j = i + 1;
                    if j < end && toks[j].is_punct("!") {
                        j += 1;
                    }
                    if j < end && toks[j].ident().is_some() {
                        model
                            .macro_def_names
                            .insert(toks[j].ident().unwrap().to_string());
                        j += 1;
                    }
                    if j < end
                        && (toks[j].is_punct("{") || toks[j].is_punct("(") || toks[j].is_punct("["))
                    {
                        if let Some(close) = match_delim(toks, j) {
                            model.files[self.file_idx]
                                .macro_def_ranges
                                .push((i, close + 1));
                            i = close + 1;
                            continue;
                        }
                    }
                    i = (j + 1).min(end);
                }
                "struct" | "enum" | "union" | "type" | "extern" => {
                    i = skip_item(toks, i, end);
                }
                _ => {
                    // macro invocation at item level: path ! (..) ; / {..}
                    let mut j = i;
                    let mut path = Vec::new();
                    while j < end {
                        if let Some(id) = toks[j].ident() {
                            path.push(id.to_string());
                            j += 1;
                            if j + 1 < end
                                && toks[j].is_punct("::")
                                && toks[j + 1].ident().is_some()
                            {
                                j += 1;
                                continue;
                            }
                        }
                        break;
                    }
                    if !path.is_empty()
                        && j < end
                        && toks[j].is_punct("!")
                        && j + 1 < end
                        && (toks[j + 1].is_punct("(")
                            || toks[j + 1].is_punct("[")
                            || toks[j + 1].is_punct("{"))
                    {
                        let name = path.last().cloned().unwrap_or_default();
                        if name != "macro_rules" {
                            model.item_macros.push((
                                self.file_idx,
                                toks[i].line,
                                name,
                                item_test_ctx,
                            ));
                        }
                        if let Some(close) = match_delim(toks, j + 1) {
                            let mut nxt = close + 1;
                            if nxt < end && toks[nxt].is_punct(";") {
                                nxt += 1;
                            }
                            i = nxt;
                            continue;
                        }
                        i = end;
                    } else {
                        i = skip_item(toks, i, end);
                    }
                }
            }
        }
    }

    fn record_use(&self, toks: &[Token], model: &mut CrateModel) {
        // Parse use tree into (full path, alias) leaves and globs.
        fn walk(
            toks: &[Token],
            prefix: &str,
            aliases: &mut BTreeMap<String, String>,
            globs: &mut Vec<String>,
        ) {
            let parts = split_commas(toks);
            if parts.len() > 1 {
                for p in &parts {
                    walk(p, prefix, aliases, globs);
                }
                return;
            }
            // find brace group
            if let Some(b) = toks.iter().position(|t| t.is_punct("{")) {
                let head = join_toks(&toks[..b]);
                let head = head.trim_end_matches("::").to_string();
                let new_prefix = if prefix.is_empty() {
                    head
                } else if head.is_empty() {
                    prefix.to_string()
                } else {
                    format!("{prefix}::{head}")
                };
                if let Some(close) = match_delim(toks, b) {
                    walk(&toks[b + 1..close], &new_prefix, aliases, globs);
                }
                return;
            }
            let text = join_toks(toks);
            if text.is_empty() {
                return;
            }
            if let Some(stripped) = text.strip_suffix("::*") {
                let full = if prefix.is_empty() {
                    stripped.to_string()
                } else if stripped.is_empty() {
                    prefix.to_string()
                } else {
                    format!("{prefix}::{stripped}")
                };
                globs.push(full);
                return;
            }
            if text == "*" {
                globs.push(prefix.to_string());
                return;
            }
            let (path, alias) = match toks.iter().position(|t| t.ident() == Some("as")) {
                Some(pos) if pos + 1 < toks.len() => (
                    join_toks(&toks[..pos]),
                    toks[pos + 1].ident().unwrap_or("").to_string(),
                ),
                _ => (text.clone(), String::new()),
            };
            let full = if prefix.is_empty() {
                path.clone()
            } else if path.is_empty() || path == "self" {
                prefix.to_string()
            } else {
                format!("{prefix}::{path}")
            };
            let alias = if !alias.is_empty() {
                alias
            } else {
                full.rsplit("::").next().unwrap_or(&full).to_string()
            };
            if alias != "_" && !alias.is_empty() {
                aliases.insert(alias, full);
            }
        }
        let mut aliases = BTreeMap::new();
        let mut globs = Vec::new();
        walk(toks, "", &mut aliases, &mut globs);
        model.files[self.file_idx].aliases.extend(aliases);
        model.files[self.file_idx].glob_prefixes.extend(globs);
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_fn(
        &self,
        start: usize,
        end: usize,
        in_test_ctx: bool,
        module: &[String],
        attrs: &Attrs,
        is_async: bool,
        is_unsafe: bool,
        is_const_fn: bool,
        impl_ctx: Option<(Option<String>, bool)>,
        model: &mut CrateModel,
    ) -> usize {
        let toks = self.toks;
        let mut i = start + 1; // past fn
        let name = toks
            .get(i)
            .and_then(|t| t.ident())
            .unwrap_or("")
            .to_string();
        let line = toks.get(start).map(|t| t.line).unwrap_or(0);
        i += 1;
        let mut generics = false;
        if i < end && toks[i].is_punct("<") {
            generics = true;
            i = skip_angle(toks, i, end);
        }
        let mut params = Vec::new();
        if i < end && toks[i].is_punct("(") {
            if let Some(close) = match_delim(toks, i) {
                for part in split_commas(&toks[i + 1..close]) {
                    let text = join_toks(&part);
                    if text == "self"
                        || text == "&self"
                        || text == "&mutself"
                        || text.starts_with("self:")
                    {
                        params.push(("self".to_string(), text));
                    } else if let Some(colon) = part.iter().position(|t| t.is_punct(":")) {
                        let pname = part[..colon]
                            .iter()
                            .filter_map(|t| t.ident())
                            .next_back()
                            .unwrap_or("")
                            .to_string();
                        let pty = join_toks(&part[colon + 1..]);
                        params.push((pname, pty));
                    } else {
                        params.push((text.clone(), text));
                    }
                }
                i = close + 1;
            }
        }
        let mut ret = "()".to_string();
        if i < end && toks[i].is_punct("->") {
            let rstart = i + 1;
            let mut j = rstart;
            let mut depth = 0i32;
            while j < end {
                let tx = tok_text(&toks[j]);
                match tx.as_str() {
                    "(" | "[" | "<" => depth += 1,
                    ")" | "]" | ">" => depth -= 1,
                    "{" | ";" if depth <= 0 => break,
                    _ => {}
                }
                if toks[j].ident() == Some("where") && depth <= 0 {
                    break;
                }
                j += 1;
            }
            ret = join_toks(&toks[rstart..j]);
            i = j;
        }
        // where clause
        if i < end && toks[i].ident() == Some("where") {
            generics = true;
            while i < end && !toks[i].is_punct("{") && !toks[i].is_punct(";") {
                i += 1;
            }
        }
        let (body, body_start, body_end, next) = if i < end && toks[i].is_punct("{") {
            match match_delim(toks, i) {
                Some(close) => (
                    toks[i + 1..close.min(end)].to_vec(),
                    i + 1,
                    close.min(end),
                    close + 1,
                ),
                None => (Vec::new(), i, end, end),
            }
        } else if i < end && toks[i].is_punct(";") {
            (Vec::new(), i, i, i + 1)
        } else {
            (Vec::new(), i, i, (i + 1).min(end))
        };
        let (impl_type, trait_impl) = match impl_ctx {
            Some((t, tr)) => (t, tr),
            None => (None, false),
        };
        model.fns.push(FnDef {
            name,
            file: self.rel.clone(),
            line,
            params,
            ret,
            body,
            body_start,
            body_end,
            file_idx: self.file_idx,
            in_test_ctx,
            is_test: attrs.is_test,
            ignore: attrs.ignore,
            should_panic: attrs.should_panic,
            bench: attrs.bench,
            cfg_ambiguous: attrs.cfg_other,
            generics,
            is_async,
            is_unsafe,
            is_const_fn,
            trait_impl,
            impl_type,
            module: module.to_vec(),
        });
        next
    }
}

fn skip_angle(toks: &[Token], start: usize, end: usize) -> usize {
    let mut depth = 0i32;
    let mut i = start;
    while i < end {
        match tok_text(&toks[i]).as_str() {
            "<" => depth += 1,
            ">" => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            ">>" => {
                depth -= 2;
                if depth <= 0 {
                    return i + 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    end
}

fn skip_item(toks: &[Token], start: usize, end: usize) -> usize {
    let mut i = start;
    let mut depth = 0i32;
    while i < end {
        match tok_text(&toks[i]).as_str() {
            "{" => {
                if depth == 0 {
                    if let Some(close) = match_delim(toks, i) {
                        return close + 1;
                    }
                    return end;
                }
                depth += 1;
            }
            "(" | "[" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            ";" if depth == 0 => return i + 1,
            _ => {}
        }
        i += 1;
    }
    end
}

// ---------- F12 AST ----------

#[derive(Clone, Debug, PartialEq)]
enum Value {
    Int(i128),
    Bool(bool),
    Opt(Option<Box<Value>>),
    Res(Result<Box<Value>, Box<Value>>),
    Unit,
}

impl Value {
    fn as_int(&self) -> Option<i128> {
        match self {
            Value::Int(v) => Some(*v),
            _ => None,
        }
    }
    fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }
    fn render(&self) -> String {
        match self {
            Value::Int(v) => v.to_string(),
            Value::Bool(b) => b.to_string(),
            Value::Opt(Some(v)) => format!("Some({})", v.render()),
            Value::Opt(None) => "None".into(),
            Value::Res(Ok(v)) => format!("Ok({})", v.render()),
            Value::Res(Err(v)) => format!("Err({})", v.render()),
            Value::Unit => "()".into(),
        }
    }
}

#[derive(Clone, Debug)]
#[allow(dead_code)] // ResultVar is a declared placeholder, handled loudly
enum Expr {
    Int(i128),
    Bool(bool),
    Var(String),
    Unary(String, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Block>, Option<Box<Block>>, usize),
    Match(Box<Expr>, Vec<(Option<Value>, Block)>, usize),
    BlockExpr(Box<Block>),
    Call(String, Vec<Expr>), // path joined with ::
    Method(Box<Expr>, String, Vec<Expr>, usize),
    Panic,
    // result variable placeholder for predicate analysis
    ResultVar,
}

#[derive(Clone, Debug)]
enum Stmt {
    Let(String, Expr),
    Return(Expr),
    ExprStmt(Expr),
}

#[derive(Clone, Debug, Default)]
struct Block {
    stmts: Vec<Stmt>,
    tail: Option<Expr>,
}

struct ExprParser<'a> {
    toks: &'a [Token],
    pos: usize,
    node_counter: usize,
    nodes: usize,
    branches: usize,
}

type PResult<T> = Result<T, String>;

impl<'a> ExprParser<'a> {
    fn new(toks: &'a [Token]) -> Self {
        ExprParser {
            toks,
            pos: 0,
            node_counter: 0,
            nodes: 0,
            branches: 0,
        }
    }
    fn peek(&self) -> Option<&Token> {
        self.toks.get(self.pos)
    }
    fn peek_text(&self) -> String {
        self.peek().map(tok_text).unwrap_or_default()
    }
    fn peek2_text(&self) -> String {
        self.toks
            .get(self.pos + 1)
            .map(tok_text)
            .unwrap_or_default()
    }
    fn bump(&mut self) -> Option<Token> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }
    fn expect_punct(&mut self, p: &str) -> PResult<()> {
        if self.peek_text() == p {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!("expected {p} got {}", self.peek_text()))
        }
    }
    fn node_id(&mut self) -> usize {
        self.node_counter += 1;
        self.node_counter
    }

    fn parse_block(&mut self) -> PResult<Block> {
        self.expect_punct("{")?;
        let blk = self.parse_block_inner()?;
        self.expect_punct("}")?;
        Ok(blk)
    }

    fn parse_block_inner(&mut self) -> PResult<Block> {
        let mut blk = Block::default();
        loop {
            match self.peek_text().as_str() {
                "" | "}" => break,
                ";" => {
                    self.pos += 1;
                }
                "let" => {
                    self.pos += 1;
                    if self.peek_text() == "mut" {
                        return Err("out-of-fragment:mutation".into());
                    }
                    let name = match self.bump() {
                        Some(t) => t.ident().unwrap_or("").to_string(),
                        None => return Err("let without name".into()),
                    };
                    if name.is_empty() || name == "_" {
                        return Err("out-of-fragment:let-pattern".into());
                    }
                    // optional : type
                    if self.peek_text() == ":" {
                        self.pos += 1;
                        self.skip_type()?;
                    }
                    if self.peek_text() == ">=" {
                        // Option<i64>=None lexed as >= after generic close
                        self.pos += 1;
                    } else {
                        self.expect_punct("=")?;
                    }
                    let e = self.parse_expr()?;
                    // let-else not in fragment
                    if self.peek_text() == "else" {
                        return Err("out-of-fragment:let-else".into());
                    }
                    self.expect_punct(";")?;
                    blk.stmts.push(Stmt::Let(name, e));
                }
                "return" => {
                    self.pos += 1;
                    let e = if self.peek_text() == ";" || self.peek_text() == "}" {
                        Expr::BlockExpr(Box::default())
                    } else {
                        self.parse_expr()?
                    };
                    if self.peek_text() == ";" {
                        self.pos += 1;
                    }
                    blk.stmts.push(Stmt::Return(e));
                }
                _ => {
                    let e = self.parse_expr()?;
                    if self.peek_text() == ";" {
                        self.pos += 1;
                        blk.stmts.push(Stmt::ExprStmt(e));
                    } else if matches!(e, Expr::If(..) | Expr::Match(..) | Expr::BlockExpr(_))
                        && self.peek_text() != "}"
                        && self.peek().is_some()
                    {
                        blk.stmts.push(Stmt::ExprStmt(e));
                    } else if self.peek_text() == "}" || self.peek().is_none() {
                        blk.tail = Some(e);
                        break;
                    } else {
                        return Err(format!("unexpected token {}", self.peek_text()));
                    }
                }
            }
        }
        Ok(blk)
    }

    fn skip_type(&mut self) -> PResult<()> {
        // skip a simple type: path / Option<..> / ( .. ) / & ..
        let mut depth = 0i32;
        loop {
            let tx = self.peek_text();
            match tx.as_str() {
                "" => return Err("type eof".into()),
                "(" | "[" | "<" => depth += 1,
                ")" | "]" | ">" => {
                    if depth == 0 {
                        return Ok(());
                    }
                    depth -= 1;
                }
                "=" | ";" | "," if depth == 0 => return Ok(()),
                ">=" if depth == 1 => return Ok(()),
                _ => {}
            }
            self.pos += 1;
        }
    }

    fn parse_expr(&mut self) -> PResult<Expr> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> PResult<Expr> {
        let mut lhs = self.parse_and()?;
        while self.peek_text() == "||" {
            self.pos += 1;
            let rhs = self.parse_and()?;
            self.nodes += 1;
            lhs = Expr::Binary("||".into(), Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_and(&mut self) -> PResult<Expr> {
        let mut lhs = self.parse_cmp()?;
        while self.peek_text() == "&&" {
            self.pos += 1;
            let rhs = self.parse_cmp()?;
            self.nodes += 1;
            lhs = Expr::Binary("&&".into(), Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_cmp(&mut self) -> PResult<Expr> {
        let lhs = self.parse_add()?;
        let op = self.peek_text();
        if ["==", "!=", "<", "<=", ">", ">="].contains(&op.as_str()) {
            self.pos += 1;
            let rhs = self.parse_add()?;
            self.nodes += 1;
            return Ok(Expr::Binary(op, Box::new(lhs), Box::new(rhs)));
        }
        Ok(lhs)
    }
    fn parse_add(&mut self) -> PResult<Expr> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = self.peek_text();
            if op == "+" || op == "-" {
                self.pos += 1;
                let rhs = self.parse_mul()?;
                self.nodes += 1;
                lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }
    fn parse_mul(&mut self) -> PResult<Expr> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = self.peek_text();
            if op == "*" {
                self.pos += 1;
                let rhs = self.parse_unary()?;
                self.nodes += 1;
                lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
            } else if op == "/" || op == "%" {
                return Err("out-of-fragment:division".into());
            } else if ["&", "|", "^", "<<", ">>"].contains(&op.as_str()) && self.peek2_text() != ""
            {
                // could be bitwise in expr position
                return Err("out-of-fragment:bitwise".into());
            } else {
                break;
            }
        }
        Ok(lhs)
    }
    fn parse_unary(&mut self) -> PResult<Expr> {
        let tx = self.peek_text();
        if tx == "-" || tx == "!" {
            self.pos += 1;
            // negative literal folds
            if tx == "-" {
                if let Some(Token {
                    tok: Tok::Int(v), ..
                }) = self.peek()
                {
                    let v = *v;
                    self.pos += 1;
                    return self.parse_postfix(Expr::Int(-v));
                }
            }
            let e = self.parse_unary()?;
            self.nodes += 1;
            return Ok(Expr::Unary(tx, Box::new(e)));
        }
        if tx == "&" || tx == "*" {
            return Err("out-of-fragment:reference".into());
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> PResult<Expr> {
        self.nodes += 1;
        let tok = self.peek().cloned().ok_or("unexpected eof")?;
        match &tok.tok {
            Tok::Int(v) => {
                let v = *v;
                self.pos += 1;
                self.parse_postfix(Expr::Int(v))
            }
            Tok::Float => Err("out-of-fragment:float".into()),
            Tok::Str => Err("out-of-fragment:string".into()),
            Tok::Char => Err("out-of-fragment:char".into()),
            Tok::Punct(p) if p == "(" => {
                self.pos += 1;
                if self.peek_text() == ")" {
                    self.pos += 1;
                    return self.parse_postfix(Expr::BlockExpr(Box::default()));
                }
                let e = self.parse_expr()?;
                if self.peek_text() == "," {
                    return Err("out-of-fragment:tuple".into());
                }
                self.expect_punct(")")?;
                self.parse_postfix(e)
            }
            Tok::Punct(p) if p == "{" => {
                let blk = self.parse_block()?;
                self.parse_postfix(Expr::BlockExpr(Box::new(blk)))
            }
            Tok::Punct(p) if p == "[" => Err("out-of-fragment:array".into()),
            Tok::Punct(p) if p == "|" => Err("out-of-fragment:closure".into()),
            Tok::Ident(name) => {
                let name = name.clone();
                match name.as_str() {
                    "true" => {
                        self.pos += 1;
                        self.parse_postfix(Expr::Bool(true))
                    }
                    "false" => {
                        self.pos += 1;
                        self.parse_postfix(Expr::Bool(false))
                    }
                    "if" => self.parse_if(),
                    "match" => self.parse_match(),
                    "loop" | "while" | "for" => Err("out-of-fragment:loop".into()),
                    "move" => Err("out-of-fragment:closure".into()),
                    "return" => Err("out-of-fragment:return-expr".into()),
                    "None" if self.peek2_text() != "(" => {
                        self.pos += 1;
                        self.parse_postfix(Expr::Call("None".into(), Vec::new()))
                    }
                    _ => {
                        // path
                        let mut path = vec![name];
                        self.pos += 1;
                        // turbofish
                        if self.peek_text() == "::" && self.peek2_text() == "<" {
                            return Err("out-of-fragment:generic".into());
                        }
                        while self.peek_text() == "::"
                            && self
                                .toks
                                .get(self.pos + 1)
                                .and_then(|t| t.ident())
                                .is_some()
                        {
                            self.pos += 1;
                            path.push(self.bump().unwrap().ident().unwrap().to_string());
                        }
                        if self.peek_text() == "!" {
                            // macro in expression
                            let mname = path.last().cloned().unwrap_or_default();
                            self.pos += 1;
                            if self.peek_text() == "("
                                || self.peek_text() == "["
                                || self.peek_text() == "{"
                            {
                                let open = self.pos;
                                let close = match_delim(self.toks, open).ok_or("macro delim")?;
                                self.pos = close + 1;
                                if ["panic", "todo", "unimplemented", "unreachable"]
                                    .contains(&mname.as_str())
                                {
                                    return self.parse_postfix(Expr::Panic);
                                }
                                return Err(format!("out-of-fragment:macro-{mname}"));
                            }
                            return Err("out-of-fragment:macro".into());
                        }
                        if self.peek_text() == "(" {
                            let args = self.parse_args()?;
                            let e = Expr::Call(path.join("::"), args);
                            return self.parse_postfix(e);
                        }
                        if path.len() > 1 {
                            // path value: const in module etc. Represent as var with path.
                            return self.parse_postfix(Expr::Var(path.join("::")));
                        }
                        self.parse_postfix(Expr::Var(path[0].clone()))
                    }
                }
            }
            _ => Err(format!("out-of-fragment:token-{}", tok_text(&tok))),
        }
    }

    fn parse_args(&mut self) -> PResult<Vec<Expr>> {
        self.expect_punct("(")?;
        let mut args = Vec::new();
        if self.peek_text() == ")" {
            self.pos += 1;
            return Ok(args);
        }
        loop {
            args.push(self.parse_expr()?);
            if self.peek_text() == "," {
                self.pos += 1;
                if self.peek_text() == ")" {
                    self.pos += 1;
                    break;
                }
                continue;
            }
            self.expect_punct(")")?;
            break;
        }
        Ok(args)
    }

    fn parse_postfix(&mut self, mut e: Expr) -> PResult<Expr> {
        loop {
            if self.peek_text() == "." {
                // method call or field
                let mname = self
                    .toks
                    .get(self.pos + 1)
                    .and_then(|t| t.ident())
                    .map(|s| s.to_string());
                match mname {
                    Some(m)
                        if self.toks.get(self.pos + 2).map(tok_text).as_deref() == Some("(") =>
                    {
                        self.pos += 2;
                        // expect("msg") / expect_err("msg"): message ignored
                        let args = if (m == "expect" || m == "expect_err")
                            && matches!(self.toks.get(self.pos + 1).map(|t| &t.tok), Some(Tok::Str))
                        {
                            self.pos += 1; // (
                            self.pos += 1; // string
                            self.expect_punct(")")?;
                            Vec::new()
                        } else {
                            self.parse_args()?
                        };
                        let id = self.node_id();
                        self.nodes += 1;
                        e = Expr::Method(Box::new(e), m, args, id);
                    }
                    _ => return Err("out-of-fragment:field".into()),
                }
            } else if self.peek_text() == "[" {
                return Err("out-of-fragment:index".into());
            } else if self.peek_text() == "?" {
                return Err("out-of-fragment:try-operator".into());
            } else if self.peek_text() == "as" {
                return Err("out-of-fragment:cast".into());
            } else if ["+=", "-=", "*=", "/=", "%=", "="].contains(&self.peek_text().as_str()) {
                return Err("out-of-fragment:mutation".into());
            } else {
                break;
            }
        }
        Ok(e)
    }

    fn parse_if(&mut self) -> PResult<Expr> {
        self.pos += 1; // if
        if self.peek_text() == "let" {
            return Err("out-of-fragment:if-let".into());
        }
        self.branches += 1;
        let id = self.node_id();
        let cond = self.parse_expr_no_struct()?;
        let then = self.parse_block()?;
        let els = if self.peek_text() == "else" {
            self.pos += 1;
            if self.peek_text() == "if" {
                let nested = self.parse_if()?;
                let mut blk = Block::default();
                blk.tail = Some(nested);
                Some(Box::new(blk))
            } else {
                Some(Box::new(self.parse_block()?))
            }
        } else {
            None
        };
        let e = Expr::If(Box::new(cond), Box::new(then), els, id);
        self.parse_postfix(e)
    }

    /// Condition of if/match: expression not consuming the block brace
    /// as a struct literal; our grammar has no struct literals, so a
    /// plain expression parse stops before `{` naturally except for
    /// block-like primaries, which is acceptable.
    fn parse_expr_no_struct(&mut self) -> PResult<Expr> {
        self.parse_expr()
    }

    fn parse_match(&mut self) -> PResult<Expr> {
        self.pos += 1; // match
        self.branches += 1;
        let id = self.node_id();
        let scrut = self.parse_expr_no_struct()?;
        self.expect_punct("{")?;
        let mut arms = Vec::new();
        loop {
            if self.peek_text() == "}" {
                self.pos += 1;
                break;
            }
            // pattern: literal | _ | true/false | -literal ; bindings out
            let pat = match self.peek_text().as_str() {
                "_" => {
                    self.pos += 1;
                    None
                }
                "true" => {
                    self.pos += 1;
                    Some(Value::Bool(true))
                }
                "false" => {
                    self.pos += 1;
                    Some(Value::Bool(false))
                }
                "-" => {
                    self.pos += 1;
                    match self.bump() {
                        Some(Token {
                            tok: Tok::Int(v), ..
                        }) => Some(Value::Int(-v)),
                        _ => return Err("out-of-fragment:match-pattern".into()),
                    }
                }
                _ => match self.peek().cloned() {
                    Some(Token {
                        tok: Tok::Int(v), ..
                    }) => {
                        self.pos += 1;
                        Some(Value::Int(v))
                    }
                    _ => return Err("out-of-fragment:match-pattern".into()),
                },
            };
            if self.peek_text() == "|" {
                // or-pattern of literals: expand by duplicating arm later;
                // simplest: reject as out of fragment (declared cost)
                return Err("out-of-fragment:match-or-pattern".into());
            }
            if self.peek_text() == "if" {
                return Err("out-of-fragment:match-guard".into());
            }
            self.expect_punct("=>")?;
            let arm_expr = self.parse_expr()?;
            let mut blk = Block::default();
            blk.tail = Some(arm_expr);
            arms.push((pat, blk));
            if self.peek_text() == "," {
                self.pos += 1;
            }
        }
        if arms.is_empty() {
            return Err("out-of-fragment:match-empty".into());
        }
        let e = Expr::Match(Box::new(scrut), arms, id);
        self.parse_postfix(e)
    }
}

fn parse_fn_body(body: &[Token]) -> PResult<(Block, usize, usize)> {
    let mut p = ExprParser::new(body);
    let blk = p.parse_block_inner()?;
    if p.pos != body.len() {
        return Err(format!("out-of-fragment:trailing-{}", p.peek_text()));
    }
    Ok((blk, p.nodes, p.branches))
}

fn parse_expr_tokens(toks: &[Token]) -> PResult<Expr> {
    let mut p = ExprParser::new(toks);
    let e = p.parse_expr()?;
    if p.pos != toks.len() {
        return Err(format!("out-of-fragment:trailing-{}", p.peek_text()));
    }
    Ok(e)
}

// ---------- F12 validation + interpreter ----------

const INT_TYPES: [&str; 5] = ["i32", "i64", "u32", "u64", "usize"];

fn type_range(ty: &str) -> (i128, i128) {
    match ty {
        "i32" => (i32::MIN as i128, i32::MAX as i128),
        "i64" => (i64::MIN as i128, i64::MAX as i128),
        "u32" => (0, u32::MAX as i128),
        "u64" | "usize" => (0, u64::MAX as i128),
        _ => (i64::MIN as i128, i64::MAX as i128),
    }
}

#[derive(Clone)]
#[allow(dead_code)] // retained parsed-model metadata
struct CutFn {
    def_idx: usize,
    name: String,
    params: Vec<(String, String)>,
    ret: String,
    body: Block,
    range: (i128, i128),
    const_refs: Vec<String>,
}

struct EvalCtx<'a> {
    model: &'a CrateModel,
    cut_cache: &'a BTreeMap<usize, Result<CutFn, String>>,
    trace: Vec<String>,
    depth: usize,
}

#[allow(dead_code)] // Error payload retained for diagnostics
enum Flow {
    Val(Value),
    Return(Value),
    Panic,
    Overflow,
    Error(String),
}

impl Flow {
    fn val(self) -> Result<Value, Flow> {
        match self {
            Flow::Val(v) => Ok(v),
            other => Err(other),
        }
    }
}

fn check_range(v: i128, range: (i128, i128)) -> Result<i128, Flow> {
    if v < range.0 || v > range.1 {
        Err(Flow::Overflow)
    } else {
        Ok(v)
    }
}

impl<'a> EvalCtx<'a> {
    fn eval_block(
        &mut self,
        blk: &Block,
        env: &mut BTreeMap<String, Value>,
        range: (i128, i128),
    ) -> Flow {
        for stmt in &blk.stmts {
            match stmt {
                Stmt::Let(name, e) => match self.eval(e, env, range).val() {
                    Ok(v) => {
                        env.insert(name.clone(), v);
                    }
                    Err(f) => return f,
                },
                Stmt::Return(e) => match self.eval(e, env, range).val() {
                    Ok(v) => return Flow::Return(v),
                    Err(f) => return f,
                },
                Stmt::ExprStmt(e) => match self.eval(e, env, range).val() {
                    Ok(_) => {}
                    Err(f) => return f,
                },
            }
        }
        match &blk.tail {
            Some(e) => self.eval(e, env, range),
            None => Flow::Val(Value::Unit),
        }
    }

    fn eval(&mut self, e: &Expr, env: &mut BTreeMap<String, Value>, range: (i128, i128)) -> Flow {
        match e {
            Expr::Int(v) => match check_range(*v, range) {
                Ok(v) => Flow::Val(Value::Int(v)),
                Err(f) => f,
            },
            Expr::Bool(b) => Flow::Val(Value::Bool(*b)),
            Expr::Var(name) => match env.get(name) {
                Some(v) => Flow::Val(v.clone()),
                None => Flow::Error(format!("unbound {name}")),
            },
            Expr::ResultVar => Flow::Error("result-var in CUT".into()),
            Expr::Panic => Flow::Panic,
            Expr::Unary(op, inner) => {
                let v = match self.eval(inner, env, range).val() {
                    Ok(v) => v,
                    Err(f) => return f,
                };
                match (op.as_str(), v) {
                    ("-", Value::Int(x)) => match check_range(-x, range) {
                        Ok(v) => Flow::Val(Value::Int(v)),
                        Err(f) => f,
                    },
                    ("!", Value::Bool(b)) => Flow::Val(Value::Bool(!b)),
                    _ => Flow::Error("unary type".into()),
                }
            }
            Expr::Binary(op, l, r) => {
                if op == "&&" || op == "||" {
                    let lv = match self.eval(l, env, range).val() {
                        Ok(v) => v,
                        Err(f) => return f,
                    };
                    let lb = match lv.as_bool() {
                        Some(b) => b,
                        None => return Flow::Error("logic type".into()),
                    };
                    if (op == "&&" && !lb) || (op == "||" && lb) {
                        return Flow::Val(Value::Bool(lb));
                    }
                    return self.eval(r, env, range);
                }
                let lv = match self.eval(l, env, range).val() {
                    Ok(v) => v,
                    Err(f) => return f,
                };
                let rv = match self.eval(r, env, range).val() {
                    Ok(v) => v,
                    Err(f) => return f,
                };
                match (lv, rv) {
                    (Value::Int(a), Value::Int(b)) => {
                        let out = match op.as_str() {
                            "+" => a.checked_add(b),
                            "-" => a.checked_sub(b),
                            "*" => a.checked_mul(b),
                            "==" => return Flow::Val(Value::Bool(a == b)),
                            "!=" => return Flow::Val(Value::Bool(a != b)),
                            "<" => return Flow::Val(Value::Bool(a < b)),
                            "<=" => return Flow::Val(Value::Bool(a <= b)),
                            ">" => return Flow::Val(Value::Bool(a > b)),
                            ">=" => return Flow::Val(Value::Bool(a >= b)),
                            _ => return Flow::Error(format!("op {op}")),
                        };
                        match out {
                            Some(v) => match check_range(v, range) {
                                Ok(v) => Flow::Val(Value::Int(v)),
                                Err(f) => f,
                            },
                            None => Flow::Overflow,
                        }
                    }
                    (Value::Bool(a), Value::Bool(b)) => match op.as_str() {
                        "==" => Flow::Val(Value::Bool(a == b)),
                        "!=" => Flow::Val(Value::Bool(a != b)),
                        _ => Flow::Error("bool op".into()),
                    },
                    _ => Flow::Error("binary type".into()),
                }
            }
            Expr::If(cond, then, els, id) => {
                let cv = match self.eval(cond, env, range).val() {
                    Ok(v) => v,
                    Err(f) => return f,
                };
                let b = match cv.as_bool() {
                    Some(b) => b,
                    None => return Flow::Error("if cond type".into()),
                };
                self.trace.push(format!("if{id}:{b}"));
                let mut sub = env.clone();
                if b {
                    self.eval_block(then, &mut sub, range)
                } else if let Some(els) = els {
                    self.eval_block(els, &mut sub, range)
                } else {
                    Flow::Val(Value::Unit)
                }
            }
            Expr::Match(scrut, arms, id) => {
                let sv = match self.eval(scrut, env, range).val() {
                    Ok(v) => v,
                    Err(f) => return f,
                };
                for (idx, (pat, blk)) in arms.iter().enumerate() {
                    let hit = match pat {
                        None => true,
                        Some(p) => *p == sv,
                    };
                    if hit {
                        self.trace.push(format!("match{id}:{idx}"));
                        let mut sub = env.clone();
                        return self.eval_block(blk, &mut sub, range);
                    }
                }
                Flow::Panic // non-exhaustive would not compile; fail closed
            }
            Expr::BlockExpr(blk) => {
                let mut sub = env.clone();
                self.eval_block(blk, &mut sub, range)
            }
            Expr::Call(path, args) => self.eval_call(path, args, env, range),
            Expr::Method(recv, m, args, id) => {
                let rv = match self.eval(recv, env, range).val() {
                    Ok(v) => v,
                    Err(f) => return f,
                };
                match m.as_str() {
                    "abs" if args.is_empty() => match rv.as_int() {
                        Some(x) => {
                            self.trace.push(format!("abs{id}:{}", x < 0));
                            match check_range(x.abs(), range) {
                                Ok(v) => Flow::Val(Value::Int(v)),
                                Err(f) => f,
                            }
                        }
                        None => Flow::Error("abs type".into()),
                    },
                    "min" | "max" if args.len() == 1 => {
                        let av = match self.eval(&args[0], env, range).val() {
                            Ok(v) => v,
                            Err(f) => return f,
                        };
                        match (rv.as_int(), av.as_int()) {
                            (Some(a), Some(b)) => {
                                let pick_left = if m == "min" { a <= b } else { a >= b };
                                self.trace
                                    .push(format!("{m}{id}:{}", if pick_left { "L" } else { "R" }));
                                Flow::Val(Value::Int(if pick_left { a } else { b }))
                            }
                            _ => Flow::Error("min/max type".into()),
                        }
                    }
                    "clamp" if args.len() == 2 => {
                        let lo = match self.eval(&args[0], env, range).val() {
                            Ok(v) => v,
                            Err(f) => return f,
                        };
                        let hi = match self.eval(&args[1], env, range).val() {
                            Ok(v) => v,
                            Err(f) => return f,
                        };
                        match (rv.as_int(), lo.as_int(), hi.as_int()) {
                            (Some(x), Some(lo), Some(hi)) => {
                                if lo > hi {
                                    return Flow::Panic; // clamp panics lo>hi
                                }
                                let region = if x < lo {
                                    "below"
                                } else if x > hi {
                                    "above"
                                } else {
                                    "inside"
                                };
                                self.trace.push(format!("clamp{id}:{region}"));
                                Flow::Val(Value::Int(x.clamp(lo, hi)))
                            }
                            _ => Flow::Error("clamp type".into()),
                        }
                    }
                    "unwrap" | "expect" => {
                        self.trace.push(format!("unwrap{id}"));
                        match rv {
                            Value::Opt(Some(v)) => Flow::Val(*v),
                            Value::Opt(None) => Flow::Panic,
                            Value::Res(Ok(v)) => Flow::Val(*v),
                            Value::Res(Err(_)) => Flow::Panic,
                            _ => Flow::Error("unwrap type".into()),
                        }
                    }
                    "unwrap_err" | "expect_err" => match rv {
                        Value::Res(Err(v)) => Flow::Val(*v),
                        Value::Res(Ok(_)) => Flow::Panic,
                        _ => Flow::Error("unwrap_err type".into()),
                    },
                    _ => Flow::Error(format!("method {m}")),
                }
            }
        }
    }

    fn eval_call(
        &mut self,
        path: &str,
        args: &[Expr],
        env: &mut BTreeMap<String, Value>,
        range: (i128, i128),
    ) -> Flow {
        let last = path.rsplit("::").next().unwrap_or(path);
        match last {
            "Some" if args.len() == 1 => match self.eval(&args[0], env, range).val() {
                Ok(v) => Flow::Val(Value::Opt(Some(Box::new(v)))),
                Err(f) => f,
            },
            "None" if args.is_empty() => Flow::Val(Value::Opt(None)),
            "Ok" if args.len() == 1 => match self.eval(&args[0], env, range).val() {
                Ok(v) => Flow::Val(Value::Res(Ok(Box::new(v)))),
                Err(f) => f,
            },
            "Err" if args.len() == 1 => match self.eval(&args[0], env, range).val() {
                Ok(v) => Flow::Val(Value::Res(Err(Box::new(v)))),
                Err(f) => f,
            },
            "abs" if args.len() == 1 && (path.contains("::") || path == "abs") => {
                // i64::abs(x) form; bare abs() only if no local fn named abs
                if path == "abs"
                    && self
                        .model
                        .fns
                        .iter()
                        .any(|f| f.name == "abs" && !f.in_test_ctx)
                {
                    // fall through to helper resolution below
                } else {
                    let v = match self.eval(&args[0], env, range).val() {
                        Ok(v) => v,
                        Err(f) => return f,
                    };
                    return match v.as_int() {
                        Some(x) => {
                            self.trace.push(format!("absfn:{}", x < 0));
                            match check_range(x.abs(), range) {
                                Ok(v) => Flow::Val(Value::Int(v)),
                                Err(f) => f,
                            }
                        }
                        None => Flow::Error("abs type".into()),
                    };
                }
                self.eval_helper(path, args, env, range)
            }
            "min" | "max" if args.len() == 2 && path.contains("cmp") => {
                let a = match self.eval(&args[0], env, range).val() {
                    Ok(v) => v,
                    Err(f) => return f,
                };
                let b = match self.eval(&args[1], env, range).val() {
                    Ok(v) => v,
                    Err(f) => return f,
                };
                match (a.as_int(), b.as_int()) {
                    (Some(a), Some(b)) => {
                        let pick_left = if last == "min" { a <= b } else { a >= b };
                        self.trace
                            .push(format!("{last}fn:{}", if pick_left { "L" } else { "R" }));
                        Flow::Val(Value::Int(if pick_left { a } else { b }))
                    }
                    _ => Flow::Error("cmp type".into()),
                }
            }
            _ if is_dangerous_call_name(self.model, path) => Flow::Panic,
            _ => self.eval_helper(path, args, env, range),
        }
    }

    fn eval_helper(
        &mut self,
        path: &str,
        args: &[Expr],
        env: &mut BTreeMap<String, Value>,
        range: (i128, i128),
    ) -> Flow {
        if self.depth >= 2 {
            return Flow::Error("call depth".into());
        }
        let idx = match resolve_fn(self.model, path, false) {
            Ok(i) => i,
            Err(e) => return Flow::Error(e),
        };
        let cut = match self.cut_cache.get(&idx) {
            Some(Ok(c)) => c.clone(),
            Some(Err(e)) => return Flow::Error(e.clone()),
            None => return Flow::Error("helper not validated".into()),
        };
        if args.len() != cut.params.len() {
            return Flow::Error("helper arity".into());
        }
        let mut vals = Vec::new();
        for a in args {
            match self.eval(a, env, range).val() {
                Ok(v) => vals.push(v),
                Err(f) => return f,
            }
        }
        let mut sub_env = BTreeMap::new();
        for ((pname, _), v) in cut.params.iter().zip(vals) {
            sub_env.insert(pname.clone(), v);
        }
        self.trace.push(format!("call:{}", cut.name));
        self.depth += 1;
        let out = self.eval_block(&cut.body, &mut sub_env, cut.range);
        self.depth -= 1;
        match out {
            Flow::Return(v) => Flow::Val(v),
            other => other,
        }
    }
}

fn resolve_fn(model: &CrateModel, path: &str, want_test: bool) -> Result<usize, String> {
    let last = path.rsplit("::").next().unwrap_or(path);
    let segs: Vec<&str> = path.split("::").collect();
    let mut candidates: Vec<usize> = model
        .fns
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name == last && (want_test || !f.in_test_ctx))
        .map(|(i, _)| i)
        .collect();
    if segs.len() > 1 {
        // prefer module/impl-type suffix match
        let qual: Vec<usize> = candidates
            .iter()
            .cloned()
            .filter(|&i| {
                let f = &model.fns[i];
                let modpath = f.module.join("::");
                let qual = &segs[..segs.len() - 1].join("::");
                modpath.ends_with(qual)
                    || f.impl_type
                        .as_deref()
                        .map(|t| t.ends_with(qual))
                        .unwrap_or(false)
                    || qual == "crate"
                    || qual == "self"
                    || qual == "super"
            })
            .collect();
        if !qual.is_empty() {
            candidates = qual;
        } else if !["crate", "self", "super"].contains(&segs[0]) {
            // qualified path to unknown module: unresolved
            return Err(format!("unknown:unresolved-{path}"));
        }
    }
    match candidates.len() {
        1 => Ok(candidates[0]),
        0 => Err(format!("unknown:unresolved-{path}")),
        _ => Err(format!("unknown:ambiguous-{path}")),
    }
}

fn clean_const_value(model: &CrateModel, name: &str, depth: usize) -> Result<Value, String> {
    match name {
        "i32::MAX" => return Ok(Value::Int(i32::MAX as i128)),
        "i32::MIN" => return Ok(Value::Int(i32::MIN as i128)),
        "i64::MAX" => return Ok(Value::Int(i64::MAX as i128)),
        "i64::MIN" => return Ok(Value::Int(i64::MIN as i128)),
        "u32::MAX" => return Ok(Value::Int(u32::MAX as i128)),
        "u64::MAX" | "usize::MAX" => return Ok(Value::Int(u64::MAX as i128)),
        "u32::MIN" | "u64::MIN" | "usize::MIN" => return Ok(Value::Int(0)),
        _ => {}
    }
    if depth > 8 {
        return Err("unknown:provenance-const-cycle".into());
    }
    let last = name.rsplit("::").next().unwrap_or(name);
    let defs: Vec<&ConstDef> = model.consts.iter().filter(|c| c.name == last).collect();
    if defs.is_empty() {
        return Err(format!("unknown:provenance-{name}"));
    }
    if defs.iter().any(|c| c.in_test_ctx) && !defs.iter().any(|c| !c.in_test_ctx) {
        return Err("provenance:test-local".into());
    }
    let def = defs.iter().find(|c| !c.in_test_ctx).unwrap();
    if defs.iter().filter(|c| !c.in_test_ctx).count() > 1 {
        return Err(format!("unknown:provenance-ambiguous-{name}"));
    }
    let expr =
        parse_expr_tokens(&def.expr).map_err(|_| "unknown:provenance-const-expr".to_string())?;
    eval_const_expr(model, &expr, depth + 1)
}

fn eval_const_expr(model: &CrateModel, e: &Expr, depth: usize) -> Result<Value, String> {
    match e {
        Expr::Int(v) => Ok(Value::Int(*v)),
        Expr::Bool(b) => Ok(Value::Bool(*b)),
        Expr::Var(name) => clean_const_value(model, name, depth),
        Expr::Unary(op, inner) => {
            let v = eval_const_expr(model, inner, depth)?;
            match (op.as_str(), v) {
                ("-", Value::Int(x)) => Ok(Value::Int(-x)),
                ("!", Value::Bool(b)) => Ok(Value::Bool(!b)),
                _ => Err("unknown:provenance-const-expr".into()),
            }
        }
        Expr::Binary(op, l, r) => {
            let lv = eval_const_expr(model, l, depth)?;
            let rv = eval_const_expr(model, r, depth)?;
            match (lv, rv) {
                (Value::Int(a), Value::Int(b)) => match op.as_str() {
                    "+" => Ok(Value::Int(a + b)),
                    "-" => Ok(Value::Int(a - b)),
                    "*" => Ok(Value::Int(a * b)),
                    "==" => Ok(Value::Bool(a == b)),
                    "!=" => Ok(Value::Bool(a != b)),
                    "<" => Ok(Value::Bool(a < b)),
                    "<=" => Ok(Value::Bool(a <= b)),
                    ">" => Ok(Value::Bool(a > b)),
                    ">=" => Ok(Value::Bool(a >= b)),
                    _ => Err("unknown:provenance-const-expr".into()),
                },
                (Value::Bool(a), Value::Bool(b)) => match op.as_str() {
                    "&&" => Ok(Value::Bool(a && b)),
                    "||" => Ok(Value::Bool(a || b)),
                    "==" => Ok(Value::Bool(a == b)),
                    "!=" => Ok(Value::Bool(a != b)),
                    _ => Err("unknown:provenance-const-expr".into()),
                },
                _ => Err("unknown:provenance-const-expr".into()),
            }
        }
        _ => Err("unknown:provenance-const-expr".into()),
    }
}

fn count_stmts(blk: &Block) -> usize {
    fn expr_stmts(e: &Expr) -> usize {
        match e {
            Expr::If(_, t, el, _) => {
                count_stmts(t) + el.as_ref().map(|b| count_stmts(b)).unwrap_or(0)
            }
            Expr::Match(_, arms, _) => arms.iter().map(|(_, b)| count_stmts(b)).sum(),
            Expr::BlockExpr(b) => count_stmts(b),
            Expr::Unary(_, x) => expr_stmts(x),
            Expr::Binary(_, l, r) => expr_stmts(l) + expr_stmts(r),
            Expr::Call(_, args) => args.iter().map(expr_stmts).sum(),
            Expr::Method(r, _, args, _) => {
                expr_stmts(r) + args.iter().map(expr_stmts).sum::<usize>()
            }
            _ => 0,
        }
    }
    blk.stmts.len()
        + blk
            .stmts
            .iter()
            .map(|s| match s {
                Stmt::Let(_, e) | Stmt::Return(e) | Stmt::ExprStmt(e) => expr_stmts(e),
            })
            .sum::<usize>()
        + blk.tail.as_ref().map(expr_stmts).unwrap_or(0)
}

fn branch_depth_expr(e: &Expr) -> usize {
    match e {
        Expr::If(c, t, el, _) => {
            1 + branch_depth_expr(c)
                .max(branch_depth_block(t))
                .max(el.as_ref().map(|b| branch_depth_block(b)).unwrap_or(0))
        }
        Expr::Match(s, arms, _) => {
            1 + branch_depth_expr(s).max(
                arms.iter()
                    .map(|(_, b)| branch_depth_block(b))
                    .max()
                    .unwrap_or(0),
            )
        }
        Expr::BlockExpr(b) => branch_depth_block(b),
        Expr::Unary(_, x) => branch_depth_expr(x),
        Expr::Binary(_, l, r) => branch_depth_expr(l).max(branch_depth_expr(r)),
        Expr::Call(_, args) => args.iter().map(branch_depth_expr).max().unwrap_or(0),
        Expr::Method(r, _, args, _) => {
            branch_depth_expr(r).max(args.iter().map(branch_depth_expr).max().unwrap_or(0))
        }
        _ => 0,
    }
}
fn branch_depth_block(blk: &Block) -> usize {
    blk.stmts
        .iter()
        .map(|s| match s {
            Stmt::Let(_, e) | Stmt::Return(e) | Stmt::ExprStmt(e) => branch_depth_expr(e),
        })
        .max()
        .unwrap_or(0)
        .max(blk.tail.as_ref().map(branch_depth_expr).unwrap_or(0))
}

/// Validate one CUT fn (and helpers to depth 2). On success returns
/// cache idx->CutFn for root + helpers, plus root degree bound.
fn validate_cut_tree(
    model: &CrateModel,
    root_idx: usize,
) -> Result<BTreeMap<usize, Result<CutFn, String>>, String> {
    let mut cache: BTreeMap<usize, Result<CutFn, String>> = BTreeMap::new();
    let mut visiting = Vec::new();
    validate_cut(model, root_idx, 0, &mut visiting, &mut cache)?;
    Ok(cache)
}

fn validate_cut(
    model: &CrateModel,
    idx: usize,
    depth: usize,
    visiting: &mut Vec<usize>,
    cache: &mut BTreeMap<usize, Result<CutFn, String>>,
) -> Result<u32, String> {
    if visiting.contains(&idx) {
        return Err("out-of-fragment:recursion".into());
    }
    let def = &model.fns[idx];
    if def.in_test_ctx || def.is_test {
        return Err("provenance:test-local".into());
    }
    if def.cfg_ambiguous {
        return Err("unknown:role-cfg".into());
    }
    if def.generics || def.trait_impl {
        return Err("out-of-fragment:generic-or-trait".into());
    }
    if def.is_async {
        return Err("out-of-fragment:async".into());
    }
    if def.is_unsafe {
        return Err("out-of-fragment:unsafe-or-ffi".into());
    }
    if def.params.len() > 4 {
        return Err("out-of-fragment:arity".into());
    }
    for (pname, pty) in &def.params {
        if pname == "self" || !(INT_TYPES.contains(&pty.as_str()) || pty == "bool") {
            return Err(format!("out-of-fragment:param-type-{pty}"));
        }
    }
    if !(INT_TYPES.contains(&def.ret.as_str()) || def.ret == "bool") {
        return Err(format!("out-of-fragment:return-type-{}", def.ret));
    }
    let (body, nodes, branches) = parse_fn_body(&def.body)?;
    if count_stmts(&body) > FRAGMENT12_STMT_CAP {
        return Err("out-of-fragment:size".into());
    }
    if nodes > FRAGMENT12_NODE_CAP {
        return Err("out-of-fragment:size".into());
    }
    if branches > 6 || branch_depth_block(&body) > FRAGMENT12_BRANCH_DEPTH_CAP {
        return Err("unknown:path-cap".into());
    }
    let range = if INT_TYPES.contains(&def.ret.as_str()) {
        type_range(&def.ret)
    } else {
        def.params
            .iter()
            .find(|(_, t)| INT_TYPES.contains(&t.as_str()))
            .map(|(_, t)| type_range(t))
            .unwrap_or((i64::MIN as i128, i64::MAX as i128))
    };
    visiting.push(idx);
    let mut deg_env: BTreeMap<String, u32> = BTreeMap::new();
    for (pname, _) in &def.params {
        deg_env.insert(pname.clone(), 1);
    }
    let param_names: BTreeSet<String> = def.params.iter().map(|(n, _)| n.clone()).collect();
    let result = validate_block(
        model,
        &body,
        &mut deg_env,
        &param_names,
        depth,
        visiting,
        cache,
    );
    visiting.pop();
    let degree = result?;
    if degree > 2 {
        return Err("out-of-fragment:degree".into());
    }
    let mut referenced = BTreeSet::new();
    collect_vars_block(&body, &mut referenced);
    let param_set: BTreeSet<String> = def.params.iter().map(|(n, _)| n.clone()).collect();
    let const_refs: Vec<String> = referenced
        .into_iter()
        .filter(|v| !param_set.contains(v) && clean_const_value(model, v, 0).is_ok())
        .collect();
    cache.insert(
        idx,
        Ok(CutFn {
            def_idx: idx,
            name: def.name.clone(),
            params: def.params.clone(),
            ret: def.ret.clone(),
            body,
            range,
            const_refs,
        }),
    );
    Ok(degree)
}

fn validate_block(
    model: &CrateModel,
    blk: &Block,
    deg_env: &mut BTreeMap<String, u32>,
    param_names: &BTreeSet<String>,
    depth: usize,
    visiting: &mut Vec<usize>,
    cache: &mut BTreeMap<usize, Result<CutFn, String>>,
) -> Result<u32, String> {
    let mut max_deg = 0u32;
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let(name, e) => {
                if param_names.contains(name) {
                    return Err("out-of-fragment:shadow-param".into());
                }
                let d = validate_expr(model, e, deg_env, param_names, depth, visiting, cache)?;
                deg_env.insert(name.clone(), d);
                max_deg = max_deg.max(d);
            }
            Stmt::Return(e) => {
                let d = validate_expr(model, e, deg_env, param_names, depth, visiting, cache)?;
                max_deg = max_deg.max(d);
            }
            Stmt::ExprStmt(e) => {
                // expression statements only from hazard forms
                match e {
                    Expr::Panic => {}
                    Expr::Method(_, m, _, _) if m == "unwrap" || m == "expect" => {
                        validate_expr(model, e, deg_env, param_names, depth, visiting, cache)?;
                    }
                    Expr::Call(path, _) if is_dangerous_call_name(model, path) => {
                        validate_expr(model, e, deg_env, param_names, depth, visiting, cache)?;
                    }
                    Expr::If(..) | Expr::Match(..) | Expr::BlockExpr(_) => {
                        validate_expr(model, e, deg_env, param_names, depth, visiting, cache)?;
                    }
                    _ => return Err("out-of-fragment:expr-statement".into()),
                }
            }
        }
    }
    if let Some(tail) = &blk.tail {
        let d = validate_expr(model, tail, deg_env, param_names, depth, visiting, cache)?;
        max_deg = max_deg.max(d);
    }
    Ok(max_deg)
}

fn validate_expr(
    model: &CrateModel,
    e: &Expr,
    deg_env: &BTreeMap<String, u32>,
    param_names: &BTreeSet<String>,
    depth: usize,
    visiting: &mut Vec<usize>,
    cache: &mut BTreeMap<usize, Result<CutFn, String>>,
) -> Result<u32, String> {
    let deg = match e {
        Expr::Int(_) | Expr::Bool(_) | Expr::Panic => 0,
        Expr::ResultVar => return Err("out-of-fragment:result-var".into()),
        Expr::Var(name) => {
            if let Some(d) = deg_env.get(name) {
                *d
            } else if clean_const_value(model, name, 0).is_ok() {
                0
            } else {
                return Err(format!("unknown:unbound-{name}"));
            }
        }
        Expr::Unary(_, inner) => {
            validate_expr(model, inner, deg_env, param_names, depth, visiting, cache)?
        }
        Expr::Binary(op, l, r) => {
            let dl = validate_expr(model, l, deg_env, param_names, depth, visiting, cache)?;
            let dr = validate_expr(model, r, deg_env, param_names, depth, visiting, cache)?;
            match op.as_str() {
                "+" | "-" => dl.max(dr),
                "*" => dl + dr,
                _ => 0, // comparisons / logic
            }
        }
        Expr::If(cond, then, els, _) => {
            validate_expr(model, cond, deg_env, param_names, depth, visiting, cache)?;
            let mut env2 = deg_env.clone();
            let dt = validate_block(model, then, &mut env2, param_names, depth, visiting, cache)?;
            let de = match els {
                Some(b) => {
                    let mut env3 = deg_env.clone();
                    validate_block(model, b, &mut env3, param_names, depth, visiting, cache)?
                }
                None => 0,
            };
            dt.max(de)
        }
        Expr::Match(scrut, arms, _) => {
            validate_expr(model, scrut, deg_env, param_names, depth, visiting, cache)?;
            let mut m = 0;
            for (_, blk) in arms {
                let mut env2 = deg_env.clone();
                m = m.max(validate_block(
                    model,
                    blk,
                    &mut env2,
                    param_names,
                    depth,
                    visiting,
                    cache,
                )?);
            }
            m
        }
        Expr::BlockExpr(blk) => {
            let mut env2 = deg_env.clone();
            validate_block(model, blk, &mut env2, param_names, depth, visiting, cache)?
        }
        Expr::Call(path, args) => {
            let last = path.rsplit("::").next().unwrap_or(path);
            let mut arg_degs = Vec::new();
            for a in args {
                arg_degs.push(validate_expr(
                    model,
                    a,
                    deg_env,
                    param_names,
                    depth,
                    visiting,
                    cache,
                )?);
            }
            let max_arg = arg_degs.iter().cloned().max().unwrap_or(0);
            match last {
                "Some" | "Ok" | "Err" if args.len() == 1 => max_arg,
                "None" if args.is_empty() => 0,
                "abs"
                    if args.len() == 1
                        && (path.contains("::")
                            || !model.fns.iter().any(|f| f.name == "abs" && !f.in_test_ctx)) =>
                {
                    max_arg
                }
                "min" | "max" if args.len() == 2 && path.contains("cmp") => max_arg,
                _ if is_dangerous_call_name(model, path) => 0,
                _ => {
                    if depth >= 2 {
                        return Err("out-of-fragment:call-depth".into());
                    }
                    let hidx = resolve_fn(model, path, false)
                        .map_err(|_| format!("out-of-fragment:call-{path}"))?;
                    let hdeg = validate_cut(model, hidx, depth + 1, visiting, cache)?;
                    if max_arg == 0 {
                        0
                    } else {
                        hdeg * max_arg
                    }
                }
            }
        }
        Expr::Method(recv, m, args, _) => {
            let dr = validate_expr(model, recv, deg_env, param_names, depth, visiting, cache)?;
            let mut max_arg = 0;
            for a in args {
                max_arg = max_arg.max(validate_expr(
                    model,
                    a,
                    deg_env,
                    param_names,
                    depth,
                    visiting,
                    cache,
                )?);
            }
            match m.as_str() {
                "abs" if args.is_empty() => dr,
                "min" | "max" if args.len() == 1 => dr.max(max_arg),
                "clamp" if args.len() == 2 => dr.max(max_arg),
                "unwrap" | "expect" | "unwrap_err" | "expect_err" => {
                    // receiver must be constructed in-body: if/match/block/
                    // Some/Ok/Err/None/let-var bound to such (degree env
                    // cannot tell; check shape, let-var allowed only when
                    // not a parameter)
                    let ok_shape = match &**recv {
                        Expr::If(..) | Expr::Match(..) | Expr::BlockExpr(_) => true,
                        Expr::Call(p, _) => ["Some", "Ok", "Err", "None"]
                            .contains(&p.rsplit("::").next().unwrap_or(p)),
                        Expr::Var(name) => !param_names.contains(name),
                        _ => false,
                    };
                    if !ok_shape {
                        return Err("out-of-fragment:unwrap-receiver".into());
                    }
                    dr
                }
                _ => return Err(format!("out-of-fragment:method-{m}")),
            }
        }
    };
    if deg > 2 {
        return Err("out-of-fragment:degree".into());
    }
    Ok(deg)
}

/// Evaluate CUT at concrete inputs. Returns (output, trace) or None
/// for panic/overflow/error (no output).
fn eval_cut(
    model: &CrateModel,
    cache: &BTreeMap<usize, Result<CutFn, String>>,
    root_idx: usize,
    inputs: &[Value],
) -> Option<(Value, Vec<String>)> {
    let cut = cache.get(&root_idx)?.as_ref().ok()?;
    let mut env = BTreeMap::new();
    for name in &cut.const_refs {
        if let Ok(v) = clean_const_value(model, name, 0) {
            env.insert(name.clone(), v);
        }
    }
    for ((pname, _), v) in cut.params.iter().zip(inputs) {
        env.insert(pname.clone(), v.clone());
    }
    let mut ctx = EvalCtx {
        model,
        cut_cache: cache,
        trace: Vec::new(),
        depth: 0,
    };
    let out = ctx.eval_block(&cut.body, &mut env, cut.range);
    match out {
        Flow::Val(v) | Flow::Return(v) => Some((v, ctx.trace)),
        _ => None,
    }
}

fn collect_constants_expr(e: &Expr, out: &mut Vec<i128>) {
    match e {
        Expr::Int(v) => out.push(*v),
        Expr::Unary(_, x) => collect_constants_expr(x, out),
        Expr::Binary(_, l, r) => {
            collect_constants_expr(l, out);
            collect_constants_expr(r, out);
        }
        Expr::If(c, t, el, _) => {
            collect_constants_expr(c, out);
            collect_constants_block(t, out);
            if let Some(b) = el {
                collect_constants_block(b, out);
            }
        }
        Expr::Match(s, arms, _) => {
            collect_constants_expr(s, out);
            for (pat, blk) in arms {
                if let Some(Value::Int(v)) = pat {
                    out.push(*v);
                }
                collect_constants_block(blk, out);
            }
        }
        Expr::BlockExpr(b) => collect_constants_block(b, out),
        Expr::Call(_, args) => args.iter().for_each(|a| collect_constants_expr(a, out)),
        Expr::Method(r, _, args, _) => {
            collect_constants_expr(r, out);
            args.iter().for_each(|a| collect_constants_expr(a, out));
        }
        _ => {}
    }
}
fn collect_constants_block(blk: &Block, out: &mut Vec<i128>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let(_, e) | Stmt::Return(e) | Stmt::ExprStmt(e) => collect_constants_expr(e, out),
        }
    }
    if let Some(t) = &blk.tail {
        collect_constants_expr(t, out);
    }
}

// ---------- site enumeration ----------

#[derive(Clone, Debug)]
enum RawKind {
    Assert(String, Vec<Token>), // name, arg tokens inside parens
    Unwrap,
    Panic,
    Hazard(String), // exit/abort/panic_any/todo/unimplemented/unreachable
    UnknownMacro(String),
}

#[derive(Clone, Debug)]
struct RawSite {
    file_idx: usize,
    tok_idx: usize,
    line: usize,
    kind: RawKind,
    fn_idx: Option<usize>,
    dead: bool,
}

fn in_ranges(ranges: &[(usize, usize)], idx: usize) -> bool {
    ranges.iter().any(|&(a, b)| idx >= a && idx < b)
}

fn literal_bool_at(toks: &[Token], i: usize) -> Option<(bool, usize)> {
    // returns (value, tokens consumed) for false/true/!false/!true/int cmp int
    match toks.get(i).and_then(|t| t.ident()) {
        Some("false") => Some((false, 1)),
        Some("true") => Some((true, 1)),
        _ => {
            if toks.get(i).map(|t| t.is_punct("!")).unwrap_or(false) {
                if let Some((b, n)) = literal_bool_at(toks, i + 1) {
                    return Some((!b, n + 1));
                }
            }
            if let (
                Some(Token {
                    tok: Tok::Int(a), ..
                }),
                Some(op),
                Some(Token {
                    tok: Tok::Int(b), ..
                }),
            ) = (toks.get(i), toks.get(i + 1), toks.get(i + 2))
            {
                let v = match tok_text(op).as_str() {
                    "==" => a == b,
                    "!=" => a != b,
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    ">=" => a >= b,
                    _ => return None,
                };
                return Some((v, 3));
            }
            None
        }
    }
}

#[derive(Default)]
struct Frame {
    dead_branch: bool,
    after_return: bool,
    if_true: bool,
    match_lit: Option<Value>,
    arm_dead: bool,
    arm_start: bool,
}

fn scan_file_sites(model: &CrateModel, file_idx: usize) -> Vec<RawSite> {
    let file = &model.files[file_idx];
    let toks = &file.toks;
    let mut sites = Vec::new();
    let mut frames: Vec<Frame> = Vec::new();
    let mut pending_dead: Option<bool> = None; // dead_branch for next {
    let mut pending_if_true = false;
    let mut pending_else_dead = false;
    let mut pending_match_lit: Option<Value> = None;
    let mut return_depth: Option<usize> = None;
    // dangerous alias vars: let NAME = std::process::exit etc.
    let mut alias_vars: BTreeSet<String> = BTreeSet::new();
    {
        let mut i = 0;
        while i < toks.len() {
            if toks[i].ident() == Some("let") {
                if let Some(name) = toks.get(i + 1).and_then(|t| t.ident()) {
                    // find = then path
                    let mut j = i + 2;
                    while j < toks.len() && !toks[j].is_punct("=") && !toks[j].is_punct(";") {
                        j += 1;
                    }
                    if j < toks.len() && toks[j].is_punct("=") {
                        let mut path = Vec::new();
                        let mut k = j + 1;
                        while k < toks.len() {
                            if let Some(id) = toks[k].ident() {
                                path.push(id.to_string());
                                k += 1;
                                if k < toks.len() && toks[k].is_punct("::") {
                                    k += 1;
                                    continue;
                                }
                            }
                            break;
                        }
                        let p = path.join("::");
                        if is_dangerous_path(&p, file) {
                            alias_vars.insert(name.to_string());
                        }
                    }
                }
            }
            i += 1;
        }
    }

    let fn_of = |idx: usize| -> Option<usize> {
        model
            .fns
            .iter()
            .enumerate()
            .filter(|(_, f)| f.file_idx == file_idx && idx >= f.body_start && idx < f.body_end)
            .min_by_key(|(_, f)| f.body_end - f.body_start)
            .map(|(i, _)| i)
    };

    let mut i = 0usize;
    while i < toks.len() {
        let tx = tok_text(&toks[i]);
        let skipped = in_ranges(&file.macro_def_ranges, i)
            || in_ranges(&file.attr_ranges, i)
            || in_ranges(&file.use_ranges, i);
        // dead computation before handling braces
        let dead_now = frames
            .iter()
            .any(|f| f.dead_branch || f.after_return || f.arm_dead);
        match tx.as_str() {
            "{" => {
                let mut frame = Frame::default();
                if let Some(d) = pending_dead.take() {
                    frame.dead_branch = d;
                }
                if pending_if_true {
                    frame.if_true = true;
                    pending_if_true = false;
                }
                if let Some(v) = pending_match_lit.take() {
                    frame.match_lit = Some(v);
                    frame.arm_start = true;
                }
                frames.push(frame);
                i += 1;
                continue;
            }
            "}" => {
                if let Some(frame) = frames.pop() {
                    if frame.if_true {
                        pending_else_dead = true;
                    }
                }
                if let Some(d) = return_depth {
                    if frames.len() < d {
                        return_depth = None;
                    }
                }
                i += 1;
                continue;
            }
            "else" => {
                if pending_else_dead {
                    // else { dead } or else if ...
                    if toks.get(i + 1).map(|t| t.is_punct("{")).unwrap_or(false) {
                        pending_dead = Some(true);
                    }
                    pending_else_dead = false;
                }
                i += 1;
                continue;
            }
            ";" => {
                if let Some(d) = return_depth {
                    if frames.len() == d {
                        if let Some(top) = frames.last_mut() {
                            top.after_return = true;
                        }
                        return_depth = None;
                    }
                }
                // match arm separator at match frame depth
                if let Some(top) = frames.last_mut() {
                    if top.match_lit.is_some() {
                        top.arm_dead = false;
                        top.arm_start = true;
                    }
                }
                i += 1;
                continue;
            }
            "," => {
                if let Some(top) = frames.last_mut() {
                    if top.match_lit.is_some() && !top.arm_start {
                        // could be arm separator; only reset if next looks like pattern+ =>
                        top.arm_dead = false;
                        top.arm_start = true;
                    }
                }
                i += 1;
                continue;
            }
            _ => {}
        }
        if tx != "else" && pending_else_dead && tx != "}" {
            pending_else_dead = false;
        }
        // if/while literal condition
        if (tx == "if" || tx == "while") && !skipped {
            if let Some((val, consumed)) = literal_bool_at(toks, i + 1) {
                let after = i + 1 + consumed;
                if toks.get(after).map(|t| t.is_punct("{")).unwrap_or(false) {
                    pending_dead = Some(!val);
                    pending_if_true = val && tx == "if";
                }
            }
        }
        if tx == "match" && !skipped {
            // match <literal> {
            let lit = match toks.get(i + 1) {
                Some(t) if t.ident() == Some("true") => Some(Value::Bool(true)),
                Some(t) if t.ident() == Some("false") => Some(Value::Bool(false)),
                Some(Token {
                    tok: Tok::Int(v), ..
                }) => Some(Value::Int(*v)),
                _ => None,
            };
            if let Some(v) = lit {
                if toks.get(i + 2).map(|t| t.is_punct("{")).unwrap_or(false) {
                    pending_match_lit = Some(v);
                }
            }
        }
        // match arm pattern at arm_start in innermost match frame
        if let Some(top) = frames.last_mut() {
            if top.match_lit.is_some() && top.arm_start {
                let scrut = top.match_lit.clone().unwrap();
                let pat: Option<Option<Value>> = match tx.as_str() {
                    "_" => Some(None),
                    "true" => Some(Some(Value::Bool(true))),
                    "false" => Some(Some(Value::Bool(false))),
                    _ => match &toks[i].tok {
                        Tok::Int(v) => Some(Some(Value::Int(*v))),
                        _ => None,
                    },
                };
                if let Some(p) = pat {
                    // only if followed by =>
                    let nxt = toks.get(i + 1).map(tok_text).unwrap_or_default();
                    if nxt == "=>" {
                        top.arm_dead = matches!(&p, Some(v) if *v != scrut);
                        top.arm_start = false;
                    }
                }
            }
        }
        if tx == "return" && !skipped {
            return_depth = Some(frames.len());
        }
        if skipped {
            i += 1;
            continue;
        }
        // macro invocation: ident ! delim, prev not :: and not .
        if let Some(name) = toks[i].ident() {
            let name = name.to_string();
            let prev = if i > 0 {
                tok_text(&toks[i - 1])
            } else {
                String::new()
            };
            if toks.get(i + 1).map(|t| t.is_punct("!")).unwrap_or(false)
                && toks
                    .get(i + 2)
                    .map(|t| t.is_punct("(") || t.is_punct("[") || t.is_punct("{"))
                    .unwrap_or(false)
                && prev != "."
            {
                // reconstruct path
                let mut path = vec![name.clone()];
                let mut j = i;
                while j >= 2 && toks[j - 1].is_punct("::") && toks[j - 2].ident().is_some() {
                    path.push(toks[j - 2].ident().unwrap().to_string());
                    j -= 2;
                }
                path.reverse();
                let full = path.join("::");
                let open = i + 2;
                let close = match_delim(toks, open).unwrap_or(open);
                let args: Vec<Token> = toks[open + 1..close].to_vec();
                let kind = match name.as_str() {
                    "assert" | "assert_eq" | "assert_ne" | "debug_assert" | "debug_assert_eq"
                    | "debug_assert_ne" => Some(RawKind::Assert(name.clone(), args)),
                    "panic" => Some(RawKind::Panic),
                    "todo" | "unimplemented" | "unreachable" => Some(RawKind::Hazard(name.clone())),
                    "println" | "eprintln" | "print" | "eprint" | "format" | "vec" | "write"
                    | "writeln" | "matches" | "cfg" | "env" | "concat" | "stringify"
                    | "include_str" | "include_bytes" | "thread_local" => None,
                    _ => {
                        let _ = full;
                        Some(RawKind::UnknownMacro(name.clone()))
                    }
                };
                if let Some(kind) = kind {
                    let terminal = matches!(kind, RawKind::Panic | RawKind::Hazard(_));
                    sites.push(RawSite {
                        file_idx,
                        tok_idx: i,
                        line: toks[i].line,
                        kind,
                        fn_idx: fn_of(i),
                        dead: dead_now,
                    });
                    if terminal {
                        return_depth = Some(frames.len());
                    }
                }
                // do not skip args: nested unwrap/exit inside still sites;
                // but a following { of macro body would push frame - fine.
                i += 1;
                continue;
            }
            // method unwrap/expect
            if prev == "."
                && ["unwrap", "expect", "unwrap_err", "expect_err"].contains(&name.as_str())
                && toks.get(i + 1).map(|t| t.is_punct("(")).unwrap_or(false)
            {
                sites.push(RawSite {
                    file_idx,
                    tok_idx: i,
                    line: toks[i].line,
                    kind: RawKind::Unwrap,
                    fn_idx: fn_of(i),
                    dead: dead_now,
                });
                i += 1;
                continue;
            }
            // dangerous path value/call: std::process::exit etc.
            if prev != "." && prev != "fn" {
                // build forward path
                let mut path = vec![name.clone()];
                let mut j = i;
                while toks.get(j + 1).map(|t| t.is_punct("::")).unwrap_or(false)
                    && toks.get(j + 2).and_then(|t| t.ident()).is_some()
                {
                    path.push(toks[j + 2].ident().unwrap().to_string());
                    j += 2;
                }
                let full = path.join("::");
                let is_call = toks.get(j + 1).map(|t| t.is_punct("(")).unwrap_or(false);
                let local_fn_exists = model.fns.iter().any(|f| f.name == name && !f.in_test_ctx);
                let dangerous = if path.len() > 1 {
                    is_dangerous_path(&full, file)
                } else if is_call && is_dangerous_path(&name, file) {
                    true
                } else if alias_vars.contains(&name) && is_call {
                    true
                } else if ["exit", "abort", "panic_any"].contains(&name.as_str())
                    && is_call
                    && !local_fn_exists
                {
                    // bare spelling: resolved via alias/glob or unresolved
                    true
                } else {
                    false
                };
                if dangerous && (is_call || path.len() > 1) {
                    // avoid double-counting path segments: only at path start
                    sites.push(RawSite {
                        file_idx,
                        tok_idx: i,
                        line: toks[i].line,
                        kind: RawKind::Hazard(
                            full.rsplit("::").next().unwrap_or(&full).to_string(),
                        ),
                        fn_idx: fn_of(i),
                        dead: dead_now,
                    });
                    return_depth = Some(frames.len());
                    i = j + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    sites
}

fn is_dangerous_path(path: &str, file: &FileModel) -> bool {
    let p = path.trim_start_matches("::");
    if p == "std::process::exit"
        || p == "std::process::abort"
        || p == "core::process::exit"
        || p == "process::exit"
        || p == "process::abort"
        || p == "std::panic::panic_any"
        || p == "core::panic::panic_any"
        || p == "panic::panic_any"
    {
        return true;
    }
    // alias resolution: first segment alias -> full, append rest
    let mut segs: Vec<&str> = p.split("::").collect();
    if let Some(full) = file.aliases.get(segs[0]) {
        let rest = segs.split_off(1);
        let resolved = if rest.is_empty() {
            full.clone()
        } else {
            format!("{}::{}", full, rest.join("::"))
        };
        return is_dangerous_path_direct(&resolved);
    }
    // glob: exit with glob std::process::*
    if segs.len() == 1 && ["exit", "abort", "panic_any"].contains(&segs[0]) {
        for g in &file.glob_prefixes {
            if is_dangerous_path_direct(&format!("{g}::{}", segs[0])) {
                return true;
            }
        }
    }
    false
}

fn is_dangerous_call_name(model: &CrateModel, path: &str) -> bool {
    if is_dangerous_path_direct(path) {
        return true;
    }
    let last = path.rsplit("::").next().unwrap_or(path);
    // alias in any file resolving to a dangerous terminal, and no
    // local fn with that name shadowing it
    if model.fns.iter().any(|f| f.name == last && !f.in_test_ctx) {
        return false;
    }
    model.files.iter().any(|file| is_dangerous_path(path, file))
}

fn is_dangerous_path_direct(p: &str) -> bool {
    let p = p.trim_start_matches("::");
    matches!(
        p,
        "std::process::exit"
            | "std::process::abort"
            | "process::exit"
            | "process::abort"
            | "std::panic::panic_any"
            | "core::panic::panic_any"
            | "panic::panic_any"
    )
}

// ---------- assert analysis ----------

struct CallOcc {
    start: usize, // token index in predicate toks
    end: usize,   // exclusive, after closing paren
    path: String,
    args: Vec<Vec<Token>>,
    method: bool,
}

fn find_calls(toks: &[Token]) -> Vec<CallOcc> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if let Some(name) = toks[i].ident() {
            let prev = if i > 0 {
                tok_text(&toks[i - 1])
            } else {
                String::new()
            };
            // path call start: ident (:: ident)* (
            if prev != "." && prev != "::" {
                let mut path = vec![name.to_string()];
                let mut j = i;
                while toks.get(j + 1).map(|t| t.is_punct("::")).unwrap_or(false)
                    && toks.get(j + 2).and_then(|t| t.ident()).is_some()
                {
                    path.push(toks[j + 2].ident().unwrap().to_string());
                    j += 2;
                }
                if toks.get(j + 1).map(|t| t.is_punct("(")).unwrap_or(false) {
                    if let Some(close) = match_delim(toks, j + 1) {
                        out.push(CallOcc {
                            start: i,
                            end: close + 1,
                            path: path.join("::"),
                            args: split_commas(&toks[j + 2..close]),
                            method: false,
                        });
                    }
                }
            }
            // method call .name(
            if prev == "." && toks.get(i + 1).map(|t| t.is_punct("(")).unwrap_or(false) {
                if let Some(close) = match_delim(toks, i + 1) {
                    out.push(CallOcc {
                        start: i - 1,
                        end: close + 1,
                        path: name.to_string(),
                        args: split_commas(&toks[i + 2..close]),
                        method: true,
                    });
                }
            }
        }
        i += 1;
    }
    out
}

fn let_bindings(body: &[Token]) -> BTreeMap<String, Vec<Token>> {
    let mut map = BTreeMap::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < body.len() {
        match tok_text(&body[i]).as_str() {
            "{" | "(" | "[" => depth += 1,
            "}" | ")" | "]" => depth -= 1,
            "let" if depth == 0 => {
                if let Some(name) = body.get(i + 1).and_then(|t| t.ident()) {
                    let mut j = i + 2;
                    while j < body.len() && !body[j].is_punct("=") && !body[j].is_punct(";") {
                        j += 1;
                    }
                    if j < body.len() && body[j].is_punct("=") {
                        let mut k = j + 1;
                        let mut d = 0i32;
                        while k < body.len() {
                            match tok_text(&body[k]).as_str() {
                                "{" | "(" | "[" => d += 1,
                                "}" | ")" | "]" => d -= 1,
                                ";" if d == 0 => break,
                                _ => {}
                            }
                            k += 1;
                        }
                        map.insert(name.to_string(), body[j + 1..k].to_vec());
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    map
}

/// Evaluate oracle-literal token expr: literals, literal arithmetic,
/// clean consts, literal-let vars. Anything else is loud with reason.
fn eval_oracle(
    model: &CrateModel,
    toks: &[Token],
    lets: &BTreeMap<String, Vec<Token>>,
    depth: usize,
) -> Result<Value, String> {
    if depth > 8 {
        return Err("unknown:provenance".into());
    }
    let expr = parse_expr_tokens(toks).map_err(|e| {
        if e.contains("macro") {
            "unknown:provenance".to_string()
        } else {
            "out-of-fragment:oracle".to_string()
        }
    })?;
    eval_oracle_expr(model, &expr, lets, depth)
}

fn eval_oracle_expr(
    model: &CrateModel,
    e: &Expr,
    lets: &BTreeMap<String, Vec<Token>>,
    depth: usize,
) -> Result<Value, String> {
    match e {
        Expr::Int(v) => Ok(Value::Int(*v)),
        Expr::Bool(b) => Ok(Value::Bool(*b)),
        Expr::Var(name) => {
            if let Some(rhs) = lets.get(name) {
                // literal-let only; bound from a call is provenance
                let calls = find_calls(rhs);
                if !calls.is_empty() {
                    return Err("provenance:cut-derived".into());
                }
                return eval_oracle(model, rhs, lets, depth + 1);
            }
            clean_const_value(model, name, 0)
        }
        Expr::Unary(op, inner) => {
            let v = eval_oracle_expr(model, inner, lets, depth)?;
            match (op.as_str(), v) {
                ("-", Value::Int(x)) => Ok(Value::Int(-x)),
                ("!", Value::Bool(b)) => Ok(Value::Bool(!b)),
                _ => Err("out-of-fragment:oracle".into()),
            }
        }
        Expr::Binary(op, l, r) => {
            let lv = eval_oracle_expr(model, l, lets, depth)?;
            let rv = eval_oracle_expr(model, r, lets, depth)?;
            match (lv, rv) {
                (Value::Int(a), Value::Int(b)) => match op.as_str() {
                    "+" => Ok(Value::Int(a + b)),
                    "-" => Ok(Value::Int(a - b)),
                    "*" => Ok(Value::Int(a * b)),
                    "==" => Ok(Value::Bool(a == b)),
                    "!=" => Ok(Value::Bool(a != b)),
                    "<" => Ok(Value::Bool(a < b)),
                    "<=" => Ok(Value::Bool(a <= b)),
                    ">" => Ok(Value::Bool(a > b)),
                    ">=" => Ok(Value::Bool(a >= b)),
                    _ => Err("out-of-fragment:oracle".into()),
                },
                (Value::Bool(a), Value::Bool(b)) => match op.as_str() {
                    "&&" => Ok(Value::Bool(a && b)),
                    "||" => Ok(Value::Bool(a || b)),
                    "==" => Ok(Value::Bool(a == b)),
                    "!=" => Ok(Value::Bool(a != b)),
                    _ => Err("out-of-fragment:oracle".into()),
                },
                _ => Err("out-of-fragment:oracle".into()),
            }
        }
        Expr::Call(path, _) => {
            let last = path.rsplit("::").next().unwrap_or(path);
            if model.fns.iter().any(|f| f.name == last && f.in_test_ctx) {
                Err("provenance:test-local".into())
            } else if model.fns.iter().any(|f| f.name == last && !f.in_test_ctx) {
                Err("provenance:cut-derived".into())
            } else {
                Err("unknown:provenance".into())
            }
        }
        _ => Err("out-of-fragment:oracle".into()),
    }
}

fn subst_tokens(toks: &[Token], subs: &BTreeMap<String, Vec<Token>>) -> Vec<Token> {
    let mut out = Vec::new();
    for t in toks {
        if let Some(name) = t.ident() {
            if let Some(repl) = subs.get(name) {
                out.push(Token {
                    tok: Tok::Punct("(".into()),
                    line: t.line,
                });
                out.extend(repl.iter().cloned());
                out.push(Token {
                    tok: Tok::Punct(")".into()),
                    line: t.line,
                });
                continue;
            }
        }
        out.push(t.clone());
    }
    out
}

#[allow(dead_code)] // retained parsed-model metadata
struct Baseline {
    status: String,
    ok_tests: BTreeSet<String>,
    bad_tests: BTreeSet<String>,
}

fn analyze_assert(
    model: &CrateModel,
    site: &RawSite,
    name: &str,
    args_toks: &[Token],
    baseline: &Baseline,
    callers: &BTreeMap<usize, Vec<usize>>,
    raw_sites: &[RawSite],
) -> (String, String, String) {
    // returns (outcome, detail, witness)
    let loud = |reason: &str, detail: String| (format!("loud:{reason}"), detail, String::new());
    if name.starts_with("debug_assert") {
        return loud("debug-assert", "debug_assert never credits".into());
    }
    if model.macro_def_names.contains(name) {
        return loud(
            "unknown:assert-identity",
            format!("assert macro {name}! shadowed by local macro_rules"),
        );
    }
    let fn_idx = match site.fn_idx {
        Some(i) => i,
        None => return loud("unknown:role", "assert outside fn".into()),
    };
    let f = &model.fns[fn_idx];
    if site.dead {
        return loud("unexecuted", "dead assert site".into());
    }
    if f.cfg_ambiguous {
        return loud("unknown:role", "cfg-ambiguous assert fn".into());
    }
    if f.should_panic {
        return loud("should-panic", "should_panic not F12-creditable".into());
    }
    if f.is_test && f.ignore {
        return loud("unexecuted", "ignored test".into());
    }
    // test fns reaching this site
    let mut test_fns: Vec<usize> = Vec::new();
    let mut substitutions: Vec<BTreeMap<String, Vec<Token>>> = Vec::new();
    if f.is_test {
        test_fns.push(fn_idx);
        substitutions.push(BTreeMap::new());
    } else {
        // helper: call sites in caller fns that reach a test
        let mut stack = vec![fn_idx];
        let mut seen = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if let Some(cs) = callers.get(&cur) {
                for &c in cs {
                    if model.fns[c].is_test {
                        test_fns.push(c);
                    } else {
                        stack.push(c);
                    }
                }
            }
        }
        if test_fns.is_empty() {
            return loud(
                "unexecuted",
                "assert helper not called from any test".into(),
            );
        }
        // substitutions from direct call sites of this helper
        let direct_callers = callers.get(&fn_idx).cloned().unwrap_or_default();
        for c in direct_callers {
            let caller = &model.fns[c];
            for occ in find_calls(&caller.body) {
                if !occ.method
                    && occ.path.rsplit("::").next() == Some(f.name.as_str())
                    && occ.args.len() == f.params.len()
                {
                    let mut subs = BTreeMap::new();
                    for ((pname, _), arg) in f.params.iter().zip(&occ.args) {
                        subs.insert(pname.clone(), arg.clone());
                    }
                    substitutions.push(subs);
                }
            }
        }
        if substitutions.is_empty() {
            return loud(
                "unknown:helper-call",
                "no literal call site for assert helper".into(),
            );
        }
        if substitutions.len() > 8 {
            return loud("unknown:helper-call", "too many helper call sites".into());
        }
    }
    // setup check on containing fn
    if let Some(reason) = setup_violation(model, f, raw_sites) {
        return loud(&reason, "test setup beyond literal lets and asserts".into());
    }
    // baseline liveness
    let mut live = false;
    for &t in &test_fns {
        let tname = &model.fns[t].name;
        if baseline
            .ok_tests
            .iter()
            .any(|ok| ok == tname || ok.ends_with(&format!("::{tname}")))
        {
            live = true;
        }
    }
    if !live {
        return loud(
            "unexecuted",
            format!(
                "baseline segment not proven >0 (baseline={})",
                baseline.status
            ),
        );
    }
    // analyze per substitution; all must credit
    let mut witness_out = String::new();
    for subs in &substitutions {
        match analyze_assert_once(model, f, name, args_toks, subs, raw_sites) {
            Ok(w) => {
                if witness_out.is_empty() {
                    witness_out = w;
                }
            }
            Err((reason, detail)) => return loud(&reason, detail),
        }
    }
    (
        "credited".into(),
        "F12 witness-verified falsifiable, P0, non-identity, executed".into(),
        witness_out,
    )
}

fn setup_violation(model: &CrateModel, f: &FnDef, raw_sites: &[RawSite]) -> Option<String> {
    // loops / mutation / closure in test fn body (outside assert args
    // closure is still caught by predicate analysis; here whole body)
    let body = &f.body;
    for (i, t) in body.iter().enumerate() {
        match t.ident() {
            Some("for") | Some("while") | Some("loop") => {
                return Some("out-of-fragment:setup-loop".into())
            }
            Some("mut") => return Some("out-of-fragment:setup-mutation".into()),
            _ => {}
        }
        let tx = tok_text(t);
        if ["+=", "-=", "*=", "/=", "%="].contains(&tx.as_str()) {
            return Some("out-of-fragment:setup-mutation".into());
        }
        let _ = i;
    }
    // calls outside assert-arg ranges and let-bound CUT calls
    let lets = let_bindings(body);
    let _ = lets;
    // token ranges (relative to body) covered by assert macros:
    // raw site tok_idx is file-level; body_start offset converts.
    let mut covered: Vec<(usize, usize)> = Vec::new();
    for s in raw_sites {
        if s.fn_idx == model.fns.iter().position(|x| std::ptr::eq(x, f)) {
            if let RawKind::Assert(_, _) = s.kind {
                let rel = s.tok_idx - f.body_start;
                // macro name ! ( args ) : cover to matching paren
                if let Some(open) = (rel..body.len()).find(|&j| body[j].is_punct("(")) {
                    if let Some(close) = match_delim(body, open) {
                        covered.push((rel, close + 1));
                    }
                }
            }
        }
    }
    // let RHS ranges that are a single call (CUT-bound result)
    {
        let mut i = 0;
        while i < body.len() {
            if body[i].ident() == Some("let") {
                let mut j = i + 1;
                while j < body.len() && !body[j].is_punct("=") && !body[j].is_punct(";") {
                    j += 1;
                }
                if j < body.len() && body[j].is_punct("=") {
                    let mut k = j + 1;
                    let mut d = 0i32;
                    while k < body.len() {
                        match tok_text(&body[k]).as_str() {
                            "{" | "(" | "[" => d += 1,
                            "}" | ")" | "]" => d -= 1,
                            ";" if d == 0 => break,
                            _ => {}
                        }
                        k += 1;
                    }
                    let rhs = &body[j + 1..k];
                    let rhs_calls = find_calls(rhs);
                    let single_call = rhs_calls.len() == 1
                        && rhs_calls[0].start == 0
                        && rhs_calls[0].end == rhs.len();
                    if rhs_calls.is_empty() || single_call {
                        covered.push((j + 1, k));
                    }
                    i = k;
                    continue;
                }
            }
            i += 1;
        }
    }
    for occ in find_calls(body) {
        if covered
            .iter()
            .any(|&(a, b)| occ.start >= a && occ.start < b)
        {
            continue;
        }
        let last = occ.path.rsplit("::").next().unwrap_or(&occ.path);
        if occ.method && ["abs", "min", "max", "clamp"].contains(&last) {
            continue;
        }
        // a bare CUT call statement / setup call: out of fragment setup
        return Some("out-of-fragment:setup-call".into());
    }
    None
}

fn analyze_assert_once(
    model: &CrateModel,
    f: &FnDef,
    name: &str,
    args_toks: &[Token],
    subs: &BTreeMap<String, Vec<Token>>,
    raw_sites: &[RawSite],
) -> Result<String, (String, String)> {
    let err = |r: &str, d: String| Err((r.to_string(), d));
    let args = split_commas(args_toks);
    let (pred_toks_list, message_args): (Vec<Vec<Token>>, Vec<Vec<Token>>) = match name {
        "assert_eq" | "assert_ne" => {
            if args.len() < 2 {
                return err("unknown:assert-form", "assert_eq needs 2 args".into());
            }
            (vec![args[0].clone(), args[1].clone()], args[2..].to_vec())
        }
        _ => {
            if args.is_empty() {
                return err("unknown:assert-form", "assert needs arg".into());
            }
            (vec![args[0].clone()], args[1..].to_vec())
        }
    };
    // message must not contain a CUT call
    for m in &message_args {
        for occ in find_calls(m) {
            let last = occ.path.rsplit("::").next().unwrap_or(&occ.path);
            if model.fns.iter().any(|x| x.name == last && !x.in_test_ctx) {
                return err(
                    "out-of-fragment:message-cut",
                    "CUT call in assert message".into(),
                );
            }
        }
    }
    let lets = let_bindings(&f.body);
    // substitute helper params, then let-bound CUT vars
    let mut pred_parts: Vec<Vec<Token>> = pred_toks_list
        .iter()
        .map(|p| subst_tokens(p, subs))
        .collect();
    // closure in predicate => forwarded callable provenance
    for part in &pred_parts {
        for (i, t) in part.iter().enumerate() {
            if t.is_punct("|") {
                let _ = i;
                return err(
                    "provenance:forwarded-callable",
                    "closure in assert predicate".into(),
                );
            }
        }
    }
    // let-bound CUT result vars
    let mut cut_let_vars: BTreeMap<String, Vec<Token>> = BTreeMap::new();
    for (vname, rhs) in &lets {
        let calls = find_calls(rhs);
        let is_single_call = calls.len() == 1
            && calls[0].start == 0
            && calls[0].end == rhs.len()
            && !calls[0].method;
        if is_single_call {
            cut_let_vars.insert(vname.clone(), rhs.clone());
        }
    }
    let mut let_cut_occ: Option<CallOcc> = None;
    for (vname, rhs) in &cut_let_vars {
        let used_in_pred = pred_parts
            .iter()
            .any(|p| p.iter().any(|t| t.ident() == Some(vname.as_str())));
        if used_in_pred {
            // count assert sites in f using this var
            let mut uses = 0;
            for s in raw_sites {
                if let RawKind::Assert(_, aargs) = &s.kind {
                    if s.fn_idx.is_some()
                        && model.fns[s.fn_idx.unwrap()].name == f.name
                        && model.fns[s.fn_idx.unwrap()].file == f.file
                        && aargs.iter().any(|t| t.ident() == Some(vname.as_str()))
                    {
                        uses += 1;
                    }
                }
            }
            if uses > 1 {
                return err(
                    "out-of-fragment:multi-call",
                    "CUT result used in two asserts".into(),
                );
            }
            // Replace result var with placeholder directly so a
            // compound predicate over the result variable stays
            // one CUT call (LOCK 2.2), not a multi-call.
            let occs = find_calls(rhs);
            let_cut_occ = occs.into_iter().next();
            for part in pred_parts.iter_mut() {
                for t in part.iter_mut() {
                    if t.ident() == Some(vname.as_str()) {
                        *t = Token {
                            tok: Tok::Ident("__result12".into()),
                            line: t.line,
                        };
                    }
                }
            }
        }
    }
    // find CUT calls across predicate parts
    let mut cut_occs: Vec<(usize, CallOcc)> = Vec::new(); // part idx, occ
    for (pi, part) in pred_parts.iter().enumerate() {
        for occ in find_calls(part) {
            let last = occ
                .path
                .rsplit("::")
                .next()
                .unwrap_or(&occ.path)
                .to_string();
            if occ.method {
                if ["abs", "min", "max", "clamp", "unwrap", "expect"].contains(&last.as_str()) {
                    continue;
                }
                // method CUT: resolve impl fn by name
                if model
                    .fns
                    .iter()
                    .any(|x| x.name == last && !x.in_test_ctx && x.impl_type.is_some())
                {
                    return err(
                        "out-of-fragment:method-receiver",
                        "instance-method CUT receiver not in F12".into(),
                    );
                }
                return err(
                    "out-of-fragment:call",
                    format!("method call {last} in predicate"),
                );
            }
            match last.as_str() {
                "Some" | "None" | "Ok" | "Err" => {
                    return err(
                        "out-of-fragment:oracle",
                        "Option/Result in predicate".into(),
                    )
                }
                _ => {}
            }
            if model
                .fns
                .iter()
                .any(|x| x.name == last && x.in_test_ctx && !x.is_test)
            {
                return err(
                    "provenance:test-local",
                    format!("test-local helper {last} in predicate"),
                );
            }
            if model.fns.iter().any(|x| x.name == last && !x.in_test_ctx) {
                cut_occs.push((pi, occ));
            } else if (last == "abs" || last == "min" || last == "max") && occ.path.contains("::") {
                continue; // whitelist std::cmp / i64::abs over result
            } else {
                return err(
                    "unknown:provenance",
                    format!("unresolved call {last} in predicate"),
                );
            }
        }
    }
    if let Some(occ) = let_cut_occ {
        // part index: whichever part contains the placeholder;
        // for assert_eq/ne that is the result side.
        let pi = pred_parts
            .iter()
            .position(|p| p.iter().any(|t| t.ident() == Some("__result12")))
            .unwrap_or(0);
        cut_occs.push((pi, occ));
    }
    if cut_occs.is_empty() {
        // no CUT call: invariant / no-oracle assert
        return err(
            "invariant-proven",
            "assert predicate contains no CUT call (tautology/literal)".into(),
        );
    }
    if cut_occs.len() > 1 {
        return err(
            "out-of-fragment:multi-call",
            "more than one CUT call in predicate".into(),
        );
    }
    let (part_idx, occ) = cut_occs.into_iter().next().unwrap();
    // provenance P3: callable parameter in CUT signature
    let cut_idx =
        resolve_fn(model, &occ.path, false).map_err(|e| (e, "CUT resolution".to_string()))?;
    let cut_def = &model.fns[cut_idx];
    for (_, pty) in &cut_def.params {
        if pty.contains("Fn") || pty.contains("dyn") || pty.contains("impl") || pty.contains("fn(")
        {
            return err(
                "provenance:forwarded-callable",
                format!("CUT takes callable parameter {pty}"),
            );
        }
    }
    let cache = validate_cut_tree(model, cut_idx)
        .map_err(|e| (e.clone(), format!("CUT {} not in F12", cut_def.name)))?;
    let cut = cache.get(&cut_idx).unwrap().as_ref().unwrap().clone();
    // CUT arguments: oracle literals
    if occ.args.len() != cut.params.len() {
        return err("out-of-fragment:arity", "CUT call arity mismatch".into());
    }
    let mut inputs: Vec<Value> = Vec::new();
    for (arg, (_, pty)) in occ.args.iter().zip(&cut.params) {
        let v = eval_oracle(model, arg, &lets, 0)
            .map_err(|e| (e, "CUT argument not oracle literal".to_string()))?;
        match (&v, pty.as_str()) {
            (Value::Bool(_), "bool") => {}
            (Value::Int(x), t) if INT_TYPES.contains(&t) => {
                let (lo, hi) = type_range(t);
                if *x < lo || *x > hi {
                    return err(
                        "out-of-fragment:arg-range",
                        "argument out of type range".into(),
                    );
                }
            }
            _ => return err("out-of-fragment:arg-type", "argument type mismatch".into()),
        }
        inputs.push(v);
    }
    // predicate AST with result placeholder
    let placeholder = Token {
        tok: Tok::Ident("__result12".into()),
        line: 0,
    };
    let replace_occ = |part: &[Token], occ: &CallOcc| -> Vec<Token> {
        if part.iter().any(|t| t.ident() == Some("__result12")) {
            return part.to_vec();
        }
        let mut out = part[..occ.start].to_vec();
        out.push(placeholder.clone());
        out.extend(part[occ.end..].iter().cloned());
        out
    };
    let pred_expr: Expr = if name == "assert_eq" || name == "assert_ne" {
        let other_idx = 1 - part_idx;
        let result_toks = replace_occ(&pred_parts[part_idx], &occ);
        let oracle_toks = &pred_parts[other_idx];
        // oracle side must be P0
        let oracle_val = eval_oracle(model, oracle_toks, &lets, 0)
            .map_err(|e| (e, "expected side not clean oracle".to_string()))?;
        let result_expr = parse_expr_tokens(&result_toks)
            .map_err(|e| (e, "result expression parse".to_string()))?;
        validate_result_expr(model, &result_expr, &lets)?;
        let oracle_expr = match oracle_val {
            Value::Int(v) => Expr::Int(v),
            Value::Bool(b) => Expr::Bool(b),
            _ => return err("out-of-fragment:oracle", "oracle not int/bool".into()),
        };
        Expr::Binary(
            if name == "assert_eq" {
                "==".into()
            } else {
                "!=".into()
            },
            Box::new(result_expr),
            Box::new(oracle_expr),
        )
    } else {
        let pred_toks = replace_occ(&pred_parts[0], &occ);
        // substitute literal-let vars and clean consts as values is
        // handled in validate/eval via env; parse first
        let e = parse_expr_tokens(&pred_toks).map_err(|e| (e, "predicate parse".to_string()))?;
        validate_result_expr(model, &e, &lets)?;
        e
    };
    // concrete evaluation
    let range = cut.range;
    let (y0, trace0) = match eval_cut(model, &cache, cut_idx, &inputs) {
        Some(v) => v,
        None => {
            return err(
                "unknown:interpreter-mismatch",
                "CUT panics/overflows at concrete test inputs under F12 interpreter".into(),
            )
        }
    };
    match eval_predicate(model, &pred_expr, &y0, &lets, range) {
        Some(true) => {}
        _ => {
            return err(
                "unknown:interpreter-mismatch",
                "predicate not true at concrete inputs under F12 interpreter".into(),
            )
        }
    }
    // witness + identity search
    let deadline = Instant::now() + Duration::from_millis(FRAGMENT12_SOLVER_TIMEOUT_MS);
    let search = search_witness(
        model, &cache, cut_idx, &cut, &inputs, &pred_expr, &lets, &trace0, deadline,
    );
    let witness = match search.witness {
        Some(w) => w,
        None => {
            // constant CUT (no parameter referenced in root+helpers)
            let mut referenced = BTreeSet::new();
            for (idx, c) in &cache {
                if let Ok(cut_fn) = c {
                    collect_vars_block(&cut_fn.body, &mut referenced);
                    let _ = idx;
                }
            }
            let param_ref = cut.params.iter().any(|(p, _)| referenced.contains(p));
            if !param_ref {
                return err(
                    "invariant-proven",
                    "constant CUT: predicate invariant over reachable output".into(),
                );
            }
            if search.timed_out {
                return err("unknown:no-witness", "solver timeout, no witness".into());
            }
            return err(
                "unknown:no-witness",
                "no falsifying witness found (invariant or undecided); loud".into(),
            );
        }
    };
    // identity veto
    for (i, (pname, pty)) in cut.params.iter().enumerate() {
        if *pty != cut.ret {
            continue; // type-distinct: cannot be identity projection
        }
        if !search.identity_proven.get(i).cloned().unwrap_or(false) {
            let concrete_identity = y0 == inputs[i];
            if concrete_identity {
                return err(
                    "identity-on-path",
                    format!("output is identity/projection of parameter {pname} on taken path"),
                );
            }
            return err(
                "unknown:identity",
                format!("non-identity vs parameter {pname} not proven on taken path"),
            );
        }
    }
    Ok(witness)
}

fn collect_vars_block(blk: &Block, out: &mut BTreeSet<String>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let(_, e) | Stmt::Return(e) | Stmt::ExprStmt(e) => collect_vars_expr(e, out),
        }
    }
    if let Some(t) = &blk.tail {
        collect_vars_expr(t, out);
    }
}
fn collect_vars_expr(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Var(n) => {
            out.insert(n.clone());
        }
        Expr::Unary(_, x) => collect_vars_expr(x, out),
        Expr::Binary(_, l, r) => {
            collect_vars_expr(l, out);
            collect_vars_expr(r, out);
        }
        Expr::If(c, t, el, _) => {
            collect_vars_expr(c, out);
            collect_vars_block(t, out);
            if let Some(b) = el {
                collect_vars_block(b, out);
            }
        }
        Expr::Match(s, arms, _) => {
            collect_vars_expr(s, out);
            for (_, b) in arms {
                collect_vars_block(b, out);
            }
        }
        Expr::BlockExpr(b) => collect_vars_block(b, out),
        Expr::Call(_, args) => args.iter().for_each(|a| collect_vars_expr(a, out)),
        Expr::Method(r, _, args, _) => {
            collect_vars_expr(r, out);
            args.iter().for_each(|a| collect_vars_expr(a, out));
        }
        _ => {}
    }
}

fn validate_result_expr(
    model: &CrateModel,
    e: &Expr,
    lets: &BTreeMap<String, Vec<Token>>,
) -> Result<u32, (String, String)> {
    // degree in result variable; only result/literals/consts/literal-lets
    let deg = match e {
        Expr::Int(_) | Expr::Bool(_) => 0,
        Expr::Var(name) if name == "__result12" => 1,
        Expr::Var(name) => {
            // literal-let or clean const only
            if lets.contains_key(name) {
                eval_oracle(
                    model,
                    &[Token {
                        tok: Tok::Ident(name.clone()),
                        line: 0,
                    }],
                    lets,
                    0,
                )
                .map_err(|er| (er, format!("predicate variable {name}")))?;
                0
            } else {
                clean_const_value(model, name, 0)
                    .map_err(|er| (er, format!("predicate variable {name}")))?;
                0
            }
        }
        Expr::Unary(_, inner) => validate_result_expr(model, inner, lets)?,
        Expr::Binary(op, l, r) => {
            let dl = validate_result_expr(model, l, lets)?;
            let dr = validate_result_expr(model, r, lets)?;
            match op.as_str() {
                "+" | "-" => dl.max(dr),
                "*" => dl + dr,
                _ => 0,
            }
        }
        Expr::Method(recv, m, args, _) => {
            let dr = validate_result_expr(model, recv, lets)?;
            let mut ma = 0;
            for a in args {
                ma = ma.max(validate_result_expr(model, a, lets)?);
            }
            match m.as_str() {
                "abs" if args.is_empty() => dr,
                "min" | "max" if args.len() == 1 => dr.max(ma),
                "clamp" if args.len() == 2 => dr.max(ma),
                _ => {
                    return Err((
                        format!("out-of-fragment:method-{m}"),
                        "predicate method not whitelist".into(),
                    ))
                }
            }
        }
        Expr::Call(path, args) => {
            let last = path.rsplit("::").next().unwrap_or(path);
            if (last == "abs" && args.len() == 1)
                || ((last == "min" || last == "max") && args.len() == 2 && path.contains("cmp"))
            {
                let mut ma = 0;
                for a in args {
                    ma = ma.max(validate_result_expr(model, a, lets)?);
                }
                ma
            } else {
                return Err((
                    "provenance:cut-derived".into(),
                    format!("call {path} in predicate"),
                ));
            }
        }
        _ => {
            return Err((
                "out-of-fragment:predicate".into(),
                "predicate form not in F12".into(),
            ))
        }
    };
    if deg > 2 {
        return Err((
            "out-of-fragment:degree".into(),
            "predicate degree >2".into(),
        ));
    }
    Ok(deg)
}

fn eval_predicate(
    model: &CrateModel,
    pred: &Expr,
    y: &Value,
    lets: &BTreeMap<String, Vec<Token>>,
    range: (i128, i128),
) -> Option<bool> {
    let mut env = BTreeMap::new();
    env.insert("__result12".to_string(), y.clone());
    for (name, rhs) in lets {
        if let Ok(v) = eval_oracle(model, rhs, lets, 0) {
            env.insert(name.clone(), v);
        }
    }
    for c in &model.consts {
        if !c.in_test_ctx {
            if let Ok(v) = clean_const_value(model, &c.name, 0) {
                env.entry(c.name.clone()).or_insert(v);
            }
        }
    }
    let empty_cache = BTreeMap::new();
    let mut ctx = EvalCtx {
        model,
        cut_cache: &empty_cache,
        trace: Vec::new(),
        depth: 0,
    };
    match ctx.eval(pred, &mut env, range) {
        Flow::Val(Value::Bool(b)) => Some(b),
        _ => None,
    }
}

struct SearchOut {
    witness: Option<String>,
    identity_proven: Vec<bool>,
    timed_out: bool,
}

fn search_witness(
    model: &CrateModel,
    cache: &BTreeMap<usize, Result<CutFn, String>>,
    cut_idx: usize,
    cut: &CutFn,
    inputs: &[Value],
    pred: &Expr,
    lets: &BTreeMap<String, Vec<Token>>,
    trace0: &[String],
    deadline: Instant,
) -> SearchOut {
    let n = cut.params.len();
    let mut constants: Vec<i128> = Vec::new();
    for cut_fn in cache.values().flatten() {
        collect_constants_block(&cut_fn.body, &mut constants);
    }
    collect_constants_expr(pred, &mut constants);
    for v in inputs {
        if let Value::Int(x) = v {
            constants.push(*x);
        }
    }
    constants.sort();
    constants.dedup();
    let base: Vec<i128> = vec![
        0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8, 9, -9, 10, -10, 11, -11, 12,
        -12, 16, -16, 20, -20, 32, -32, 50, -50, 64, -64, 100, -100, 101, -101, 127, -127, 128,
        -128, 255, 256, 1000, -1000, 10000, -10000,
    ];
    let pool_for = |pty: &str, reduced: bool| -> Vec<Value> {
        if pty == "bool" {
            return vec![Value::Bool(true), Value::Bool(false)];
        }
        let (lo, hi) = type_range(pty);
        let mut vals: Vec<i128> = Vec::new();
        let push = |v: i128, vals: &mut Vec<i128>| {
            if v >= lo && v <= hi && !vals.contains(&v) {
                vals.push(v);
            }
        };
        if reduced {
            for v in [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 10, -10, 100, -100] {
                push(v, &mut vals);
            }
            for c in &constants {
                for d in [0, 1, -1] {
                    push(c + d, &mut vals);
                }
                if vals.len() >= 36 {
                    break;
                }
            }
        } else {
            for v in &base {
                push(*v, &mut vals);
            }
            for c in &constants {
                for d in [0, 1, -1, 2, -2] {
                    push(c + d, &mut vals);
                    push(-(c + d), &mut vals);
                }
                if vals.len() >= 140 {
                    break;
                }
            }
            push(lo, &mut vals);
            push(lo + 1, &mut vals);
            push(hi, &mut vals);
            push(hi - 1, &mut vals);
        }
        vals.into_iter().map(Value::Int).collect()
    };
    let mut out = SearchOut {
        witness: None,
        identity_proven: vec![false; n],
        timed_out: false,
    };
    // params whose type differs from return are identity-proven by type
    for (i, (_, pty)) in cut.params.iter().enumerate() {
        if *pty != cut.ret {
            out.identity_proven[i] = true;
        }
    }
    let mut evals = 0usize;
    let try_valuation = |vals: &[Value], out: &mut SearchOut| {
        if let Some((y, trace)) = eval_cut(model, cache, cut_idx, vals) {
            if out.witness.is_none()
                && eval_predicate(model, pred, &y, lets, cut.range) == Some(false)
            {
                let inputs_s = vals
                    .iter()
                    .map(|v| v.render())
                    .collect::<Vec<_>>()
                    .join(",");
                out.witness = Some(format!(
                    "inputs=[{inputs_s}] path=[{}] output={}",
                    trace.join(";"),
                    y.render()
                ));
            }
            if trace == trace0 {
                for i in 0..n {
                    if y != vals[i] {
                        out.identity_proven[i] = true;
                    }
                }
            }
        }
    };
    let done = |out: &SearchOut| out.witness.is_some() && out.identity_proven.iter().all(|&b| b);
    // phase A: single-param variations
    for i in 0..n {
        for v in pool_for(&cut.params[i].1, false) {
            let mut vals = inputs.to_vec();
            vals[i] = v;
            try_valuation(&vals, &mut out);
            evals += 1;
            if evals % 512 == 0 && Instant::now() > deadline {
                out.timed_out = true;
                return out;
            }
            if done(&out) {
                return out;
            }
        }
    }
    // phase B: pairs over reduced pool
    if n >= 2 {
        for i in 0..n {
            for j in (i + 1)..n {
                for vi in pool_for(&cut.params[i].1, true) {
                    for vj in pool_for(&cut.params[j].1, true) {
                        let mut vals = inputs.to_vec();
                        vals[i] = vi.clone();
                        vals[j] = vj;
                        try_valuation(&vals, &mut out);
                        evals += 1;
                        if evals % 512 == 0 && Instant::now() > deadline {
                            out.timed_out = true;
                            return out;
                        }
                        if done(&out) {
                            return out;
                        }
                    }
                }
            }
        }
    }
    // phase C: cartesian reduced (3-4 params), capped
    if n >= 3 {
        let pools: Vec<Vec<Value>> = cut.params.iter().map(|(_, t)| pool_for(t, true)).collect();
        let mut idx = vec![0usize; n];
        let mut combos = 0usize;
        loop {
            let vals: Vec<Value> = idx
                .iter()
                .enumerate()
                .map(|(i, &k)| pools[i][k].clone())
                .collect();
            try_valuation(&vals, &mut out);
            combos += 1;
            evals += 1;
            if combos >= 200_000 || done(&out) {
                break;
            }
            if evals % 512 == 0 && Instant::now() > deadline {
                out.timed_out = true;
                return out;
            }
            let mut pos = n;
            loop {
                if pos == 0 {
                    combos = usize::MAX;
                    break;
                }
                pos -= 1;
                idx[pos] += 1;
                if idx[pos] < pools[pos].len() {
                    break;
                }
                idx[pos] = 0;
            }
            if combos == usize::MAX {
                break;
            }
        }
        if done(&out) {
            return out;
        }
    }
    // phase D: deterministic LCG sampling for witness candidates only;
    // acceptance is by evaluation above, never by sampling itself.
    let mut state: u64 = 0x9e3779b97f4a7c15;
    let mut next = move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state >> 33
    };
    for _ in 0..60_000 {
        let mut vals = Vec::new();
        for (_, pty) in &cut.params {
            if pty == "bool" {
                vals.push(Value::Bool(next() % 2 == 0));
            } else {
                let (lo, hi) = type_range(pty);
                let span = 4001u64;
                let mut v = (next() % span) as i128 - 2000;
                if !constants.is_empty() && next() % 3 == 0 {
                    let c = constants[(next() as usize) % constants.len()];
                    v = c + (next() % 21) as i128 - 10;
                }
                v = v.clamp(lo, hi);
                vals.push(Value::Int(v));
            }
        }
        try_valuation(&vals, &mut out);
        evals += 1;
        if evals % 512 == 0 && Instant::now() > deadline {
            out.timed_out = true;
            return out;
        }
        if done(&out) {
            return out;
        }
    }
    out
}

// ---------- baseline execution ----------

fn collect_rs_files(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) => return,
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        let name = p
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        if p.is_dir() {
            if name == "target" || name == ".git" {
                continue;
            }
            collect_rs_files(root, &p, out);
        } else if p.extension().map(|e| e == "rs").unwrap_or(false) {
            out.push(p);
        }
    }
}

fn copy_tree(src: &Path, dst: &Path, budget: &mut u64) -> std::io::Result<()> {
    std::fs::create_dir_all(dst)?;
    for entry in std::fs::read_dir(src)? {
        let entry = entry?;
        let p = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        if p.is_dir() {
            if name == "target" || name == ".git" {
                continue;
            }
            copy_tree(&p, &dst.join(&name), budget)?;
        } else if p.is_file() {
            let len = entry.metadata().map(|m| m.len()).unwrap_or(0);
            *budget = budget.saturating_sub(len);
            if *budget == 0 {
                return Err(std::io::Error::other("copy budget"));
            }
            std::fs::copy(&p, dst.join(&name))?;
        }
    }
    Ok(())
}

fn run_baseline(root: &Path) -> Baseline {
    if !root.join("Cargo.toml").is_file() {
        return Baseline {
            status: "unavailable-no-cargo-toml".into(),
            ok_tests: BTreeSet::new(),
            bad_tests: BTreeSet::new(),
        };
    }
    let base = std::env::var("ATLAS_FRAGMENT12_TMP")
        .map(PathBuf::from)
        .unwrap_or_else(|_| std::env::temp_dir());
    let unique = format!(
        "atlas-fragment12-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    );
    let work = base.join(&unique);
    let crate_dir = work.join("crate");
    let mut budget: u64 = 200 * 1024 * 1024;
    if copy_tree(root, &crate_dir, &mut budget).is_err() {
        let _ = std::fs::remove_dir_all(&work);
        return Baseline {
            status: "unavailable-copy-failed".into(),
            ok_tests: BTreeSet::new(),
            bad_tests: BTreeSet::new(),
        };
    }
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let mut cmd = std::process::Command::new(&cargo);
    cmd.arg("test")
        .arg("--offline")
        .current_dir(&crate_dir)
        .env("CARGO_TARGET_DIR", work.join("target"))
        .env("CARGO_TERM_COLOR", "never")
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            let _ = std::fs::remove_dir_all(&work);
            return Baseline {
                status: format!("unavailable-spawn-{e}"),
                ok_tests: BTreeSet::new(),
                bad_tests: BTreeSet::new(),
            };
        }
    };
    let deadline = Instant::now() + Duration::from_secs(FRAGMENT12_BASELINE_TIMEOUT_SECS);
    let output = loop {
        match child.try_wait() {
            Ok(Some(_)) => break child.wait_with_output().ok(),
            Ok(None) => {
                if Instant::now() > deadline {
                    let _ = child.kill();
                    break child.wait_with_output().ok();
                }
                std::thread::sleep(Duration::from_millis(50));
            }
            Err(_) => break None,
        }
    };
    let _ = std::fs::remove_dir_all(&work);
    let output = match output {
        Some(o) => o,
        None => {
            return Baseline {
                status: "unavailable-run-failed".into(),
                ok_tests: BTreeSet::new(),
                bad_tests: BTreeSet::new(),
            }
        }
    };
    let text = format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let mut ok_tests = BTreeSet::new();
    let mut bad_tests = BTreeSet::new();
    for line in text.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("test ") {
            if let Some((name, result)) = rest.rsplit_once(" ... ") {
                match result.trim() {
                    "ok" => {
                        ok_tests.insert(name.trim().to_string());
                    }
                    "ignored" | "FAILED" => {
                        bad_tests.insert(name.trim().to_string());
                    }
                    _ => {}
                }
            }
        }
    }
    let status = if output.status.success() {
        "passed".to_string()
    } else if !ok_tests.is_empty() || !bad_tests.is_empty() {
        "partial-test-failures".to_string()
    } else {
        "compile-or-run-failed".to_string()
    };
    Baseline {
        status,
        ok_tests,
        bad_tests,
    }
}

// ---------- main check ----------

pub fn fragment_credit12_check(root: &Path) -> Fragment12Report {
    let mut model = CrateModel {
        files: Vec::new(),
        fns: Vec::new(),
        consts: Vec::new(),
        item_macros: Vec::new(),
        macro_def_names: BTreeSet::new(),
    };
    let mut rs_files = Vec::new();
    collect_rs_files(root, root, &mut rs_files);
    rs_files.sort();
    for path in &rs_files {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        let src = std::fs::read_to_string(path).unwrap_or_default();
        let (toks, docs) = tokenize(&src);
        let in_tests_dir = rel.starts_with("tests/")
            || rel.contains("/tests/")
            || rel.starts_with("benches/")
            || rel.contains("/benches/");
        model.files.push(FileModel {
            rel,
            toks,
            docs,
            in_tests_dir,
            ..Default::default()
        });
    }
    for file_idx in 0..model.files.len() {
        let toks_clone = model.files[file_idx].toks.clone();
        let parser = ItemParser {
            toks: &toks_clone,
            file_idx,
            rel: model.files[file_idx].rel.clone(),
            in_tests_dir: model.files[file_idx].in_tests_dir,
        };
        parser.parse_items(0, toks_clone.len(), false, &[], &mut model, None);
    }
    // call graph (name-based, all same-name targets)
    let mut callers: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut callees: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (i, f) in model.fns.iter().enumerate() {
        let mut names = BTreeSet::new();
        for occ in find_calls(&f.body) {
            names.insert(
                occ.path
                    .rsplit("::")
                    .next()
                    .unwrap_or(&occ.path)
                    .to_string(),
            );
        }
        for name in names {
            for (j, g) in model.fns.iter().enumerate() {
                if g.name == name && j != i {
                    callees.entry(i).or_default().push(j);
                    callers.entry(j).or_default().push(i);
                }
            }
        }
    }
    // reachable from tests
    let mut reachable: BTreeSet<usize> = BTreeSet::new();
    let mut stack: Vec<usize> = model
        .fns
        .iter()
        .enumerate()
        .filter(|(_, f)| f.is_test)
        .map(|(i, _)| i)
        .collect();
    while let Some(cur) = stack.pop() {
        if reachable.insert(cur) {
            if let Some(cs) = callees.get(&cur) {
                stack.extend(cs.iter().cloned());
            }
        }
    }
    // CUT targets: fns called inside assert args
    let mut raw_sites: Vec<RawSite> = Vec::new();
    for file_idx in 0..model.files.len() {
        raw_sites.extend(scan_file_sites(&model, file_idx));
    }
    let mut cut_target_names: BTreeSet<String> = BTreeSet::new();
    for s in &raw_sites {
        if let RawKind::Assert(_, args) = &s.kind {
            for occ in find_calls(args) {
                cut_target_names.insert(
                    occ.path
                        .rsplit("::")
                        .next()
                        .unwrap_or(&occ.path)
                        .to_string(),
                );
            }
        }
    }
    let has_assert = raw_sites
        .iter()
        .any(|s| matches!(s.kind, RawKind::Assert(..)));
    let baseline = if has_assert {
        run_baseline(root)
    } else {
        Baseline {
            status: "not-run-no-assert-sites".into(),
            ok_tests: BTreeSet::new(),
            bad_tests: BTreeSet::new(),
        }
    };

    let mut sites: Vec<FragmentSite> = Vec::new();
    let push = |sites: &mut Vec<FragmentSite>,
                role: &str,
                outcome: String,
                file: String,
                line: usize,
                detail: String,
                witness: String| {
        sites.push(FragmentSite {
            id: String::new(),
            role: role.to_string(),
            outcome,
            file,
            line,
            detail,
            witness,
        });
    };

    for site in &raw_sites {
        let file = &model.files[site.file_idx];
        let containing = site.fn_idx.map(|i| &model.fns[i]);
        let in_test_pos = containing
            .map(|f| f.in_test_ctx || f.is_test)
            .unwrap_or(file.in_tests_dir);
        match &site.kind {
            RawKind::Assert(name, args) => {
                let helper_assert = !in_test_pos
                    && site
                        .fn_idx
                        .map(|i| {
                            reachable.contains(&i)
                                && !cut_target_names.contains(&model.fns[i].name)
                                && callers
                                    .get(&i)
                                    .map(|cs| {
                                        cs.iter().any(|&c| {
                                            model.fns[c].is_test || model.fns[c].in_test_ctx
                                        })
                                    })
                                    .unwrap_or(false)
                        })
                        .unwrap_or(false);
                if in_test_pos || helper_assert {
                    let (outcome, detail, witness) =
                        analyze_assert(&model, site, name, args, &baseline, &callers, &raw_sites);
                    push(
                        &mut sites,
                        "test-oracle",
                        outcome,
                        file.rel.clone(),
                        site.line,
                        detail,
                        witness,
                    );
                } else if name.starts_with("debug_assert") {
                    // debug_assert in CUT code: not a site (declared)
                } else {
                    push(
                        &mut sites,
                        "cut-hazard",
                        "hazard-loud:assert-in-cut".into(),
                        file.rel.clone(),
                        site.line,
                        "assert in non-test CUT code".into(),
                        String::new(),
                    );
                }
            }
            RawKind::Unwrap => {
                if in_test_pos {
                    push(
                        &mut sites,
                        "test-oracle",
                        "loud:test-unwrap".into(),
                        file.rel.clone(),
                        site.line,
                        "unwrap/expect in test position never credits".into(),
                        String::new(),
                    );
                } else {
                    let live =
                        !site.dead && site.fn_idx.map(|i| reachable.contains(&i)).unwrap_or(false);
                    if live {
                        push(
                            &mut sites,
                            "cut-hazard",
                            "hazard-behaviour".into(),
                            file.rel.clone(),
                            site.line,
                            "live CUT unwrap/expect is behaviour".into(),
                            String::new(),
                        );
                    } else {
                        push(
                            &mut sites,
                            "cut-hazard",
                            if site.dead {
                                "hazard-loud:dead".into()
                            } else {
                                "hazard-loud:unreached".into()
                            },
                            file.rel.clone(),
                            site.line,
                            "dead/unreached CUT unwrap/expect".into(),
                            String::new(),
                        );
                    }
                }
            }
            RawKind::Panic => {
                if in_test_pos {
                    push(
                        &mut sites,
                        "test-oracle",
                        "loud:forged-panic".into(),
                        file.rel.clone(),
                        site.line,
                        "panic in test position never credits".into(),
                        String::new(),
                    );
                } else {
                    let live =
                        !site.dead && site.fn_idx.map(|i| reachable.contains(&i)).unwrap_or(false);
                    if live {
                        push(
                            &mut sites,
                            "cut-hazard",
                            "hazard-behaviour".into(),
                            file.rel.clone(),
                            site.line,
                            "live guarded CUT panic is behaviour".into(),
                            String::new(),
                        );
                    } else {
                        push(
                            &mut sites,
                            "cut-hazard",
                            if site.dead {
                                "hazard-loud:dead".into()
                            } else {
                                "hazard-loud:unreached".into()
                            },
                            file.rel.clone(),
                            site.line,
                            "dead/unreached CUT panic".into(),
                            String::new(),
                        );
                    }
                }
            }
            RawKind::Hazard(kind) => {
                push(
                    &mut sites,
                    "cut-hazard",
                    format!("hazard-loud:{kind}"),
                    file.rel.clone(),
                    site.line,
                    format!("{kind} never credited, never behaviour"),
                    String::new(),
                );
            }
            RawKind::UnknownMacro(name) => {
                if in_test_pos {
                    push(
                        &mut sites,
                        "test-oracle",
                        "loud:unknown:role".into(),
                        file.rel.clone(),
                        site.line,
                        format!("macro-generated/unknown macro {name}! in test position"),
                        String::new(),
                    );
                } else {
                    push(
                        &mut sites,
                        "cut-hazard",
                        "hazard-loud:unknown:macro".into(),
                        file.rel.clone(),
                        site.line,
                        format!("unknown macro {name}! in CUT code"),
                        String::new(),
                    );
                }
            }
        }
    }
    // item-level macros not already raw sites
    for (file_idx, line, name, in_test_ctx) in &model.item_macros {
        let already = raw_sites.iter().any(|s| {
            s.file_idx == *file_idx
                && s.line == *line
                && matches!(&s.kind, RawKind::UnknownMacro(n) if n == name)
        });
        if already {
            continue;
        }
        let file = &model.files[*file_idx];
        if *in_test_ctx || file.in_tests_dir {
            push(
                &mut sites,
                "test-oracle",
                "loud:unknown:role".into(),
                file.rel.clone(),
                *line,
                format!("item macro {name}! may generate tests/asserts"),
                String::new(),
            );
        } else {
            push(
                &mut sites,
                "cut-hazard",
                "hazard-loud:unknown:macro".into(),
                file.rel.clone(),
                *line,
                format!("item macro {name}! in CUT code"),
                String::new(),
            );
        }
    }
    // test fns: should_panic / bench / empty-or-no-assert
    for (i, f) in model.fns.iter().enumerate() {
        if f.bench {
            push(
                &mut sites,
                "test-oracle",
                "loud:out-of-fragment:bench".into(),
                f.file.clone(),
                f.line,
                "bench not F12-creditable".into(),
                String::new(),
            );
        }
        if f.is_test && f.should_panic {
            push(
                &mut sites,
                "test-oracle",
                "loud:should-panic".into(),
                f.file.clone(),
                f.line,
                "should_panic test not F12-creditable".into(),
                String::new(),
            );
        }
        if f.is_test && !f.should_panic {
            let has_site = raw_sites.iter().any(|s| {
                s.fn_idx == Some(i)
                    && matches!(
                        s.kind,
                        RawKind::Assert(..)
                            | RawKind::Unwrap
                            | RawKind::Panic
                            | RawKind::UnknownMacro(_)
                    )
            });
            // helper-assert call counts as having a site elsewhere
            let calls_helper_with_assert = callees
                .get(&i)
                .map(|cs| {
                    cs.iter().any(|&c| {
                        raw_sites
                            .iter()
                            .any(|s| s.fn_idx == Some(c) && matches!(s.kind, RawKind::Assert(..)))
                    })
                })
                .unwrap_or(false);
            if !has_site && !calls_helper_with_assert {
                push(
                    &mut sites,
                    "test-oracle",
                    "loud:no-assert".into(),
                    f.file.clone(),
                    f.line,
                    "test fn with no assert-oracle site (empty/print-only)".into(),
                    String::new(),
                );
            }
        }
    }
    // doctests: fenced blocks in doc comments
    for file in &model.files {
        let mut in_fence = false;
        for (line, text) in &file.docs {
            let t = text.trim();
            if t.starts_with("```") {
                if !in_fence {
                    push(
                        &mut sites,
                        "doctest",
                        "loud:doctest-declared-cost".into(),
                        file.rel.clone(),
                        *line,
                        "doctest never credited in F12".into(),
                        String::new(),
                    );
                    in_fence = true;
                } else {
                    in_fence = false;
                }
            }
        }
    }

    sites.sort_by(|a, b| {
        (
            a.file.clone(),
            a.line,
            a.role.clone(),
            a.outcome.clone(),
            a.detail.clone(),
        )
            .cmp(&(
                b.file.clone(),
                b.line,
                b.role.clone(),
                b.outcome.clone(),
                b.detail.clone(),
            ))
    });
    for (i, s) in sites.iter_mut().enumerate() {
        s.id = format!("F12-{:04}", i + 1);
    }
    let mut report = Fragment12Report {
        baseline: baseline.status.clone(),
        credits_spent: 0,
        unexplained: 0,
        dropped: 0,
        ..Default::default()
    };
    for s in &sites {
        match s.role.as_str() {
            "test-oracle" => {
                report.test_oracle_total += 1;
                if s.outcome == "credited" {
                    report.credited += 1;
                } else {
                    report.loud += 1;
                }
            }
            "cut-hazard" => {
                report.hazard_total += 1;
                if s.outcome == "hazard-behaviour" {
                    report.hazard_behaviour += 1;
                } else {
                    report.hazard_loud += 1;
                }
            }
            "doctest" => report.doctest_total += 1,
            _ => report.unexplained += 1,
        }
    }
    report.enumerated_total = report.test_oracle_total + report.hazard_total + report.doctest_total;
    report.passed = report.test_oracle_total > 0
        && report.loud == 0
        && report.credited == report.test_oracle_total
        && report.hazard_loud == 0
        && report.doctest_total == 0
        && report.unexplained == 0
        && report.dropped == 0
        && report.credits_spent == 0;
    report.sites = sites;
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_case(name: &str, lib: &str) -> Fragment12Report {
        let dir = std::env::temp_dir().join(format!(
            "atlas-fragment12-test-{}-{name}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname=\"{name}\"\nversion=\"0.1.0\"\nedition=\"2021\"\n"),
        )
        .unwrap();
        std::fs::write(dir.join("src/lib.rs"), lib).unwrap();
        let report = fragment_credit12_check(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        report
    }

    #[test]
    fn root12_invariant_abs_loud() {
        let r = check_case(
            "invabs",
            "pub fn f(x:i64)->i64{x.abs()}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert!(f(-3)>=0);}}",
        );
        assert!(!r.passed);
        assert_eq!(r.credited, 0);
        assert_eq!(r.loud, 1);
        assert_eq!(r.credits_spent, 0);
    }

    #[test]
    fn root12_forwarded_closure_loud() {
        let r = check_case(
            "fwdclosure",
            "pub fn apply<F:Fn(i64)->bool>(g:F,x:i64)->bool{g(x)}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert!(apply(|_|true,6));}}",
        );
        assert!(!r.passed);
        assert!(r
            .sites
            .iter()
            .any(|s| s.outcome.contains("forwarded-callable")));
    }

    #[test]
    fn root12_guarded_identity_loud() {
        let r = check_case(
            "guardid",
            "pub fn f(x:i64)->i64{if x<100{x}else{0}}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(3),3);}}",
        );
        assert!(!r.passed);
        assert!(r.sites.iter().any(|s| s.outcome == "loud:identity-on-path"));
    }

    #[test]
    fn root12_multiply_honest_passes_with_witness() {
        let r = check_case(
            "mulhonest",
            "pub fn mul(a:i64,b:i64)->i64{a*b}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(mul(6,7),42);}}",
        );
        assert!(r.passed, "{:?}", r.sites);
        assert_eq!(r.credited, 1);
        assert!(r.sites[0].witness.contains("inputs="));
        assert!(r.sites[0].witness.contains("output="));
    }

    #[test]
    fn root12_cut_unwrap_honest_passes_behaviour() {
        let r = check_case(
            "cutunwrap",
            "pub fn f(x:i64)->i64{let o=if x>0{Some(x+1)}else{None};o.unwrap()}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(3),4);}}",
        );
        assert!(r.passed, "{:?}", r.sites);
        assert_eq!(r.hazard_behaviour, 1);
        assert_eq!(r.hazard_loud, 0);
    }

    #[test]
    fn root12_dead_hazard_loud_live_unwrap_behaviour() {
        let r = check_case(
            "deadhaz",
            "pub fn f(x:i64)->i64{if false{panic!(\"dead\");}x+1}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(3),4);}}",
        );
        assert!(!r.passed);
        assert_eq!(r.credited, 1);
        assert_eq!(r.hazard_loud, 1);
    }

    #[test]
    fn root12_clamp_middle_identity_loud_boundary_passes() {
        let mid = check_case(
            "clampmid",
            "pub fn f(x:i64)->i64{x.clamp(0,100)}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(3),3);}}",
        );
        assert!(!mid.passed);
        let edge = check_case(
            "clampedge",
            "pub fn f(x:i64)->i64{x.clamp(0,100)}\n#[cfg(test)]\nmod tests{use super::*;#[test]fn t(){assert_eq!(f(150),100);}}",
        );
        assert!(edge.passed, "{:?}", edge.sites);
    }

    #[test]
    fn root12_demotion_and_scope_constants() {
        assert!(EXEC_CREDIT_DEMOTION_SCOPE.contains("root11-killed"));
        assert!(EXEC_CREDIT_DEMOTION_SCOPE.contains("candidate-only"));
        assert!(FRAGMENT12_SCOPE.contains("decidable-fragment-F12"));
        assert!(FRAGMENT12_SCOPE.contains("credits_spent=0"));
        assert_eq!(FRAGMENT12_SOLVER_TIMEOUT_MS, 1000);
        assert_eq!(FRAGMENT12_PATH_CAP, 64);
    }
}
