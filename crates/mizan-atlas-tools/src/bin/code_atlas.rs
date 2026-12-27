//! Rust conversion of tools/code_atlas.py (deleted after the
//! differential port). Fast paths `--search`/`--definitions` run
//! without a graph build; impact/similar/patterns/audit/
//! suggestions/fuzz-plan/baseline build the graph via
//! `atlas_graph`. `--write` (views/summary/cache), `--run-scip`
//! and `--run-fuzz` are converted in `atlas_write`/`atlas_modes`.
//! The default output dir is `<root>/code-atlas-out` (under
//! --root, never beside this binary); `--out` overrides it.
//!
//! Generalization defaults (next32): no layering order is
//! invented (`crate_order` defaults to []), no proof-card
//! requirement is invented (graph default off), and built-in
//! excludes can be re-included via `exclude_allow` globs or
//! `!`-negated `exclude` entries.

use mizan_atlas_tools::argparse::{parse, Kind, Spec};
use mizan_atlas_tools::globmatch::{fnmatch, glob_files};
use mizan_atlas_tools::hash::sha256_hex;
use mizan_atlas_tools::py;
use mizan_atlas_tools::toml::{parse as toml_parse, TomlValue};
use mizan_atlas_tools::{atlas_graph, atlas_impact, atlas_modes, json};
use std::collections::HashSet;
use std::path::{Path, PathBuf};

const USAGE: &str = "usage: code_atlas.py [-h] [--root ROOT] [--config CONFIG] [--scip SCIP]
                     [--run-scip] [--out OUT] [--impact IMPACT]
                     [--search SEARCH] [--definitions DEFINITIONS]
                     [--similar SIMILAR] [--audit] [--suggestions]
                     [--fuzz-plan] [--run-fuzz] [--fuzz-limit FUZZ_LIMIT]
                     [--fuzz-timeout FUZZ_TIMEOUT] [--baseline BASELINE]
                     [--write-baseline WRITE_BASELINE] [--patterns]
                     [--top TOP] [--depth DEPTH] [--dimensions DIMENSIONS]
                     [--write] [--no-write] [--no-cache]";

const HELP: &str = "usage: code_atlas.py [-h] [--root ROOT] [--config CONFIG] [--scip SCIP]
                     [--run-scip] [--out OUT] [--impact IMPACT]
                     [--search SEARCH] [--definitions DEFINITIONS]
                     [--similar SIMILAR] [--audit] [--suggestions]
                     [--fuzz-plan] [--run-fuzz] [--fuzz-limit FUZZ_LIMIT]
                     [--fuzz-timeout FUZZ_TIMEOUT] [--baseline BASELINE]
                     [--write-baseline WRITE_BASELINE] [--patterns]
                     [--top TOP] [--depth DEPTH] [--dimensions DIMENSIONS]
                     [--write] [--no-write] [--no-cache]

Mizan Code Atlas: a multidimensional relation map of this codebase.

options:
  -h, --help            show this help message and exit
  --root ROOT
  --config CONFIG       code-atlas.toml path (default: <root>/code-atlas.toml
                        if present, else layout-agnostic defaults:
                        no invented layering or proof-card requirement;
                        exclude_allow / !-negated exclude re-includes
                        built-in-excluded paths such as src/target/)
  --scip SCIP           path to a rust-analyzer SCIP index
  --run-scip            run rust-analyzer scip first (compiler precision;
                        takes about a minute here)
  --out OUT             output dir for --write (default:
                        <root>/code-atlas-out)
  --impact IMPACT       reverse-impact query
  --search SEARCH       exact line search (fast path, no graph build)
  --definitions DEFINITIONS
                        exact declaration search by item name (syntax-level,
                        no graph build)
  --similar SIMILAR     files with the most similar relation fingerprint
  --audit               measured security/drift audit JSON (textual signals,
                        not vulnerabilities)
  --suggestions         guarded unproven suggestions JSON (separate from
                        edges/deviation)
  --fuzz-plan           guarded fuzz/property target plan JSON (ranked by
                        impact/risk/proof gaps; executes nothing)
  --run-fuzz            explicitly execute top allowlisted discovered cargo-
                        test harnesses and link results to targets/proof
                        signals
  --fuzz-limit FUZZ_LIMIT
                        max harness commands for --run-fuzz
  --fuzz-timeout FUZZ_TIMEOUT
                        per-command timeout seconds (<=3600)
  --baseline BASELINE   hash baseline JSON to compare against
  --write-baseline WRITE_BASELINE
                        explicitly write current file hashes as an audit
                        baseline JSON
  --patterns            systematic dominant-relation patterns per crate
                        (engine rule: >=3 and >=34%)
  --top TOP
  --depth DEPTH
  --dimensions DIMENSIONS
                        comma-separated dimension filter for impact
  --write               also write atlas views/summary (queries do not write
                        by default)
  --no-write
  --no-cache            rebuild the graph instead of using the fingerprint-
                        checked cache";

const SPEC: Spec = Spec {
    prog: "code_atlas.py",
    usage: USAGE,
    help: HELP,
    opts: &[
        ("root", Kind::Str),
        ("config", Kind::Str),
        ("scip", Kind::Str),
        ("run-scip", Kind::Flag),
        ("out", Kind::Str),
        ("impact", Kind::Str),
        ("search", Kind::Str),
        ("definitions", Kind::Str),
        ("similar", Kind::Str),
        ("audit", Kind::Flag),
        ("suggestions", Kind::Flag),
        ("fuzz-plan", Kind::Flag),
        ("run-fuzz", Kind::Flag),
        ("fuzz-limit", Kind::Int),
        ("fuzz-timeout", Kind::Int),
        ("baseline", Kind::Str),
        ("write-baseline", Kind::Str),
        ("patterns", Kind::Flag),
        ("top", Kind::Int),
        ("depth", Kind::Int),
        ("dimensions", Kind::Str),
        ("write", Kind::Flag),
        ("no-write", Kind::Flag),
        ("no-cache", Kind::Flag),
    ],
};

struct Config {
    rust: Vec<String>,
    lean: Vec<String>,
    proof_cards: Vec<String>,
    exclude: Vec<String>,
    exclude_allow: Vec<String>,
    crate_order: Vec<String>,
    // validated but unused by the fast paths:
    #[allow(dead_code)]
    rest: Vec<(String, TomlValue)>,
}

fn default_config() -> Config {
    Config {
        rust: vec!["**/*.rs".into()],
        lean: vec!["**/*.lean".into()],
        proof_cards: vec!["**/proof/**/*.md".into(), "**/proof/*.md".into()],
        exclude: vec![
            "target/**".into(),
            ".git/**".into(),
            ".lake/**".into(),
            "node_modules/**".into(),
            "**/target/**".into(),
            "**/.lake/**".into(),
        ],
        exclude_allow: vec![],
        crate_order: vec![],
        rest: vec![],
    }
}

const CONFIG_KEYS: &[&str] = &[
    "name",
    "rust",
    "lean",
    "proof_cards",
    "exclude",
    "exclude_allow",
    "crate_order",
    "require_proof_cards",
    "proof_links",
    "proof_card_segment",
    "proof_link_pairs",
    "extraction_links",
    "audit_baseline",
    "suggestions",
    "fuzz_plan",
    "premise_registry",
    "premise_root",
];

fn config_type_ok(key: &str, v: &TomlValue) -> bool {
    match key {
        "name" | "proof_links" | "proof_card_segment" | "extraction_links" | "audit_baseline"
        | "premise_registry" | "premise_root" => matches!(v, TomlValue::Str(_)),
        "rust" | "lean" | "proof_cards" | "exclude" | "exclude_allow" | "crate_order"
        | "proof_link_pairs" => {
            matches!(v, TomlValue::List(_))
        }
        "require_proof_cards" => matches!(v, TomlValue::Bool(_)),
        "suggestions" | "fuzz_plan" => matches!(v, TomlValue::Bool(_)),
        _ => false,
    }
}

/// load_config: returns Err(message) mirroring Python ValueError text
/// (Python raises -> traceback exit 1; we print the message, exit 1;
/// declared difference is the missing traceback frames).
fn load_config(root: &Path, config: Option<&str>) -> Result<Config, String> {
    let raw: Vec<(String, TomlValue)> = if let Some(path) = config {
        let text = std::fs::read_to_string(path).map_err(|e| py::os_error(&e, Some(path)))?;
        toml_parse(&text).map_err(|e| format!("tomllib.TOMLDecodeError: {e}"))?
    } else if root.join("code-atlas.toml").exists() {
        let path = root.join("code-atlas.toml");
        let text = std::fs::read_to_string(&path)
            .map_err(|e| py::os_error(&e, Some(&path.to_string_lossy())))?;
        toml_parse(&text).map_err(|e| format!("tomllib.TOMLDecodeError: {e}"))?
    } else {
        vec![]
    };
    let mut unknown: Vec<String> = raw
        .iter()
        .map(|(k, _)| k.clone())
        .filter(|k| !CONFIG_KEYS.contains(&k.as_str()))
        .collect();
    unknown.sort();
    unknown.dedup();
    if !unknown.is_empty() {
        return Err(format!(
            "ValueError: code-atlas config: unknown keys {}",
            py::repr_str_list(&unknown)
        ));
    }
    let mut cfg = default_config();
    // scalar defaults for validation
    let mut proof_links = "both".to_string();
    let mut proof_card_segment = "path".to_string();
    let mut extraction_links = "infer".to_string();
    let mut proof_link_pairs: Vec<String> = vec![];
    for (key, value) in &raw {
        if !config_type_ok(key, value) {
            return Err(format!(
                "ValueError: code-atlas config: {key} has wrong type {}",
                value.type_name()
            ));
        }
        if let TomlValue::List(items) = value {
            if !items.iter().all(|v| matches!(v, TomlValue::Str(_))) {
                return Err(format!(
                    "ValueError: code-atlas config: {key} must be a list of strings"
                ));
            }
        }
        let strs = |v: &TomlValue| -> Vec<String> {
            match v {
                TomlValue::List(items) => items
                    .iter()
                    .filter_map(|i| match i {
                        TomlValue::Str(s) => Some(s.clone()),
                        _ => None,
                    })
                    .collect(),
                _ => vec![],
            }
        };
        match key.as_str() {
            "rust" => cfg.rust = strs(value),
            "lean" => cfg.lean = strs(value),
            "proof_cards" => cfg.proof_cards = strs(value),
            "exclude" => cfg.exclude = strs(value),
            "exclude_allow" => cfg.exclude_allow = strs(value),
            "crate_order" => cfg.crate_order = strs(value),
            "proof_link_pairs" => proof_link_pairs = strs(value),
            "proof_links" => {
                if let TomlValue::Str(s) = value {
                    proof_links = s.clone()
                }
            }
            "proof_card_segment" => {
                if let TomlValue::Str(s) = value {
                    proof_card_segment = s.clone()
                }
            }
            "extraction_links" => {
                if let TomlValue::Str(s) = value {
                    extraction_links = s.clone()
                }
            }
            _ => {}
        }
        cfg.rest.push((key.clone(), value.clone()));
    }
    if !matches!(proof_links.as_str(), "cards" | "stem" | "both") {
        return Err("ValueError: code-atlas config: proof_links must be cards|stem|both".into());
    }
    if !matches!(proof_card_segment.as_str(), "path" | "stem") {
        return Err("ValueError: code-atlas config: proof_card_segment must be path|stem".into());
    }
    if !matches!(extraction_links.as_str(), "infer" | "off") {
        return Err("ValueError: code-atlas config: extraction_links must be infer|off".into());
    }
    let unique_pairs: HashSet<&String> = proof_link_pairs.iter().collect();
    if unique_pairs.len() != proof_link_pairs.len() {
        return Err("ValueError: code-atlas config: proof_link_pairs entries must be unique (a duplicate would double-count one declared link)".into());
    }
    for pair in &proof_link_pairs {
        if pair.matches(" -> ").count() != 1 {
            return Err("ValueError: code-atlas config: proof_link_pairs entries must be 'rust.rs -> Lean.lean'".into());
        }
        let (rust_rel, lean_rel) = pair.split_once(" -> ").unwrap();
        let (rust_rel, lean_rel) = (rust_rel.trim(), lean_rel.trim());
        if !rust_rel.ends_with(".rs")
            || rust_rel.len() <= 3
            || !lean_rel.ends_with(".lean")
            || lean_rel.len() <= 5
            || rust_rel.starts_with('/')
            || lean_rel.starts_with('/')
            || rust_rel.split('/').any(|p| p == "..")
            || lean_rel.split('/').any(|p| p == "..")
        {
            return Err("ValueError: code-atlas config: proof_link_pairs entries must be root-relative 'rust.rs -> Lean.lean' paths".into());
        }
    }
    for (key, patterns) in [
        ("rust", &cfg.rust),
        ("lean", &cfg.lean),
        ("proof_cards", &cfg.proof_cards),
        ("exclude", &cfg.exclude),
        ("exclude_allow", &cfg.exclude_allow),
    ] {
        for pattern in patterns {
            // A leading '!' in exclude is a negation (re-include);
            // validate the glob it negates.
            let pattern = if key == "exclude" {
                pattern.strip_prefix('!').unwrap_or(pattern)
            } else {
                pattern
            };
            if pattern.is_empty()
                || pattern.starts_with('/')
                || pattern.contains('\\')
                || pattern.split('/').any(|p| p == "..")
            {
                return Err(format!(
                    "ValueError: code-atlas config: {key} pattern must be a non-empty root-relative glob: {}",
                    py::repr_str(pattern)
                ));
            }
        }
    }
    let unique_order: HashSet<&String> = cfg.crate_order.iter().collect();
    if unique_order.len() != cfg.crate_order.len() || cfg.crate_order.iter().any(|c| c.is_empty()) {
        return Err(
            "ValueError: code-atlas config: crate_order entries must be unique and non-empty"
                .into(),
        );
    }
    Ok(cfg)
}

/// Built-in excludes + `exclude` globs, unless re-included by an
/// `exclude_allow` glob or a `!`-negated exclude entry (next32;
/// mirrors atlas_graph::excluded).
fn excluded(rel: &str, cfg: &Config) -> bool {
    let allowed = cfg.exclude_allow.iter().any(|pat| fnmatch(rel, pat))
        || cfg
            .exclude
            .iter()
            .filter_map(|pat| pat.strip_prefix('!'))
            .any(|pat| fnmatch(rel, pat));
    if allowed {
        return false;
    }
    if rel
        .split('/')
        .any(|part| matches!(part, ".git" | "target" | ".lake" | "node_modules"))
    {
        return true;
    }
    cfg.exclude
        .iter()
        .filter(|pat| !pat.starts_with('!'))
        .any(|pat| fnmatch(rel, pat))
}

/// _glob_files: sorted unique files, minus excludes; symlink escape
/// is a loud error.
fn glob_files_checked(
    root: &Path,
    patterns: &[String],
    cfg: &Config,
) -> Result<Vec<(String, PathBuf)>, String> {
    if !root.is_dir() {
        return Err(format!(
            "ValueError: code-atlas: root is not an existing directory: {}",
            root.to_string_lossy()
        ));
    }
    let resolved_root = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let found = glob_files(root, patterns);
    let mut out = Vec::new();
    for (rel, path) in found {
        // resolved = path.resolve() if symlink else parent.resolve()/name
        let resolved = if path
            .symlink_metadata()
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false)
        {
            std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone())
        } else {
            let parent = path.parent().unwrap_or(root);
            let rp = std::fs::canonicalize(parent).unwrap_or_else(|_| parent.to_path_buf());
            rp.join(path.file_name().unwrap_or_default())
        };
        if !resolved.starts_with(&resolved_root) {
            return Err(format!(
                "ValueError: code-atlas: glob matched a file outside the root (symlink?): {}",
                path.to_string_lossy()
            ));
        }
        if !excluded(&rel, cfg) {
            out.push((rel, path));
        }
    }
    Ok(out)
}

fn decode_lossy(raw: &[u8]) -> String {
    String::from_utf8_lossy(raw).into_owned()
}

fn key(parts: &[&str]) -> String {
    parts
        .iter()
        .map(|p| format!("{}:{}", py::char_len(p), p))
        .collect()
}

fn nid(kind: &str, k: &str) -> String {
    format!("{kind}:{}", &sha256_hex(k.as_bytes())[..16])
}

fn line_id(rel: &str, line_no: usize, line: &str) -> String {
    nid("line", &key(&[rel, &line_no.to_string(), line]))
}

// ---------- comment/string stripping (verbatim ports) ----------

fn strip_rust(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut out: Vec<char> = Vec::with_capacity(n);
    let starts = |i: usize, pat: &str| -> bool {
        let p: Vec<char> = pat.chars().collect();
        i + p.len() <= n && chars[i..i + p.len()] == p[..]
    };
    let blank = |out: &mut Vec<char>, chars: &[char], a: usize, b: usize| {
        for c in &chars[a..b] {
            out.push(if *c == '\n' { '\n' } else { ' ' });
        }
    };
    let mut i = 0;
    while i < n {
        if starts(i, "//") {
            let mut end = i;
            while end < n && chars[end] != '\n' {
                end += 1;
            }
            out.extend(std::iter::repeat_n(' ', end - i));
            i = end;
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
            blank(&mut out, &chars, i, j);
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
                    j = match end {
                        Some(e) => e + endmark.len(),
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
                    if j > n {
                        j = n;
                    }
                }
                blank(&mut out, &chars, i, j);
                i = j;
            } else {
                out.push(chars[i]);
                i += 1;
            }
        } else if chars[i] == '\''
            && i + 3 < n
            && chars[i + 1] == '\\'
            && chars[i + 3] == '\''
            && chars[i + 2] != '\n'
        {
            out.extend([' ', ' ', ' ', ' ']);
            i += 4;
        } else if chars[i] == '\'' && i + 2 < n && chars[i + 2] == '\'' && chars[i + 1] != '\n' {
            out.extend([' ', ' ', ' ']);
            i += 3;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out.into_iter().collect()
}

fn strip_lean(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut out: Vec<char> = Vec::with_capacity(n);
    let starts = |i: usize, pat: &str| -> bool {
        let p: Vec<char> = pat.chars().collect();
        i + p.len() <= n && chars[i..i + p.len()] == p[..]
    };
    let mut i = 0;
    while i < n {
        if starts(i, "--") {
            let mut end = i;
            while end < n && chars[end] != '\n' {
                end += 1;
            }
            out.extend(std::iter::repeat_n(' ', end - i));
            i = end;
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
            for c in &chars[i..j] {
                out.push(if *c == '\n' { '\n' } else { ' ' });
            }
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
            for c in &chars[i..j] {
                out.push(if *c == '\n' { '\n' } else { ' ' });
            }
            i = j;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out.into_iter().collect()
}

// ---------- item extraction regexes (hand-rolled matchers) ----------

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}
fn is_name_start(c: char) -> bool {
    // [^\W\d]
    is_word(c) && !c.is_numeric()
}
fn is_space(c: char) -> bool {
    c.is_whitespace()
}

const RUST_KEYWORDS: &[&str] = &[
    "fn",
    "struct",
    "enum",
    "trait",
    "impl",
    "mod",
    "const",
    "static",
    "type",
    "union",
    "macro_rules",
    "mut",
    "pub",
    "async",
    "unsafe",
    "extern",
    "crate",
    "use",
    "where",
    "for",
    "in",
    "loop",
    "while",
    "match",
    "if",
    "else",
    "return",
    "break",
    "continue",
    "move",
    "ref",
    "self",
    "Self",
    "super",
    "dyn",
    "box",
];
const LEAN_KEYWORDS: &[&str] = &[
    "theorem",
    "lemma",
    "def",
    "structure",
    "inductive",
    "abbrev",
    "class",
    "instance",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "scoped",
    "local",
    "namespace",
    "section",
    "end",
    "variable",
    "open",
    "mutual",
    "where",
    "deriving",
];

fn valid_item(lang: &str, item: (String, String)) -> Option<(String, String)> {
    let kws = if lang == "rust" {
        RUST_KEYWORDS
    } else {
        LEAN_KEYWORDS
    };
    if kws.contains(&item.1.as_str()) {
        None
    } else {
        Some(item)
    }
}

fn skip_ws(chars: &[char], mut i: usize) -> usize {
    while i < chars.len() && is_space(chars[i]) {
        i += 1;
    }
    i
}
fn eat_word(chars: &[char], i: usize, word: &str) -> Option<usize> {
    let w: Vec<char> = word.chars().collect();
    if i + w.len() <= chars.len() && chars[i..i + w.len()] == w[..] {
        Some(i + w.len())
    } else {
        None
    }
}
fn eat_ws1(chars: &[char], i: usize) -> Option<usize> {
    if i < chars.len() && is_space(chars[i]) {
        Some(skip_ws(chars, i))
    } else {
        None
    }
}

/// _RUST_QUALIFIERS at position i; returns all end positions in
/// regex-greedy preference order (for backtracking).
fn rust_qualifier_ends(chars: &[char], i: usize) -> Vec<usize> {
    // (pub(\([^)]*\))?\s+)? ((const|async|unsafe)\s+)* (extern\s+"[^"]*"\s+)?
    let mut starts = vec![i];
    // pub variants first (greedy optional present before absent)
    let mut pub_ends = Vec::new();
    if let Some(after_pub) = eat_word(chars, i, "pub") {
        // pub(...) first
        if chars.get(after_pub) == Some(&'(') {
            let mut j = after_pub + 1;
            while j < chars.len() && chars[j] != ')' {
                j += 1;
            }
            if j < chars.len() {
                if let Some(e) = eat_ws1(chars, j + 1) {
                    pub_ends.push(e);
                }
            }
        }
        if let Some(e) = eat_ws1(chars, after_pub) {
            pub_ends.push(e);
        }
    }
    starts = pub_ends.into_iter().chain(starts).collect();
    let mut results = Vec::new();
    for s in starts {
        // (const|async|unsafe)\s+ repeated, greedy: collect all counts
        let mut positions = vec![s];
        let mut cur = s;
        loop {
            let mut next = None;
            for kw in ["const", "async", "unsafe"] {
                if let Some(after) = eat_word(chars, cur, kw) {
                    if let Some(e) = eat_ws1(chars, after) {
                        next = Some(e);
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
        // greedy: most repetitions first
        for pos in positions.iter().rev() {
            // extern "..." optional, present first
            if let Some(after) = eat_word(chars, *pos, "extern") {
                if let Some(e1) = eat_ws1(chars, after) {
                    if chars.get(e1) == Some(&'"') {
                        let mut j = e1 + 1;
                        while j < chars.len() && chars[j] != '"' {
                            j += 1;
                        }
                        if j < chars.len() {
                            if let Some(e2) = eat_ws1(chars, j + 1) {
                                results.push(e2);
                            }
                        }
                    }
                }
            }
            results.push(*pos);
        }
    }
    results
}

fn rust_item_at(chars: &[char], i: usize, kinds: &[&str]) -> Option<(String, String, usize)> {
    for qend in rust_qualifier_ends(chars, i) {
        for kind in kinds {
            if let Some(after_kind) = eat_word(chars, qend, kind) {
                if let Some(mut p) = eat_ws1(chars, after_kind) {
                    // (?:mut\s+)?
                    let mut name_positions = vec![p];
                    if let Some(after_mut) = eat_word(chars, p, "mut") {
                        if let Some(e) = eat_ws1(chars, after_mut) {
                            name_positions.insert(0, e);
                        }
                    }
                    for np in name_positions {
                        p = np;
                        if p < chars.len() && is_name_start(chars[p]) {
                            let mut j = p + 1;
                            while j < chars.len() && is_word(chars[j]) {
                                j += 1;
                            }
                            let name: String = chars[p..j].iter().collect();
                            return Some((kind.to_string(), name, j));
                        }
                    }
                }
            }
        }
    }
    None
}

fn attr_end(chars: &[char], i: usize, hash: bool) -> Option<usize> {
    // #\[[^\]]*\] or @\[[^\]]*\]
    let first = if hash { '#' } else { '@' };
    if chars.get(i) == Some(&first) && chars.get(i + 1) == Some(&'[') {
        let mut j = i + 2;
        while j < chars.len() && chars[j] != ']' {
            j += 1;
        }
        if j < chars.len() {
            return Some(j + 1);
        }
    }
    None
}

const RUST_KINDS: &[&str] = &[
    "fn", "struct", "enum", "trait", "impl", "mod", "const", "static", "type", "union",
];
const RUST_KINDS_INLINE: &[&str] = &[
    "fn", "struct", "enum", "trait", "mod", "const", "static", "type", "union",
];
const LEAN_KINDS: &[&str] = &[
    "theorem",
    "lemma",
    "def",
    "structure",
    "inductive",
    "abbrev",
    "class",
    "instance",
];
const LEAN_MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "scoped",
    "local",
];

fn rust_anchored(line: &str) -> Option<(String, String)> {
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    if chars.first() == Some(&'\u{feff}') {
        i = 1;
    }
    i = skip_ws(&chars, i);
    let mut starts = vec![i];
    if let Some(e) = attr_end(&chars, i, true) {
        starts.insert(0, skip_ws(&chars, e));
    }
    for s in starts {
        if let Some((kind, name, _)) = rust_item_at(&chars, s, RUST_KINDS) {
            return Some((kind, name));
        }
    }
    None
}

fn rust_macro_anchored(line: &str) -> Option<(String, String)> {
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    if chars.first() == Some(&'\u{feff}') {
        i = 1;
    }
    i = skip_ws(&chars, i);
    let mut starts = vec![i];
    if let Some(e) = attr_end(&chars, i, true) {
        starts.insert(0, skip_ws(&chars, e));
    }
    for s in starts {
        if let Some(after) = eat_word(&chars, s, "macro_rules") {
            if chars.get(after) == Some(&'!') {
                let p = skip_ws(&chars, after + 1);
                if p < chars.len() && is_name_start(chars[p]) {
                    let mut j = p + 1;
                    while j < chars.len() && is_word(chars[j]) {
                        j += 1;
                    }
                    return Some(("macro_rules".into(), chars[p..j].iter().collect()));
                }
            }
        }
    }
    None
}

fn lean_item_at(chars: &[char], i: usize) -> Option<(String, String, usize)> {
    // modifiers* kind \s+ name([^\s:(\[{=}\]),;]+)
    let mut positions = vec![i];
    let mut cur = i;
    loop {
        let mut next = None;
        for m in LEAN_MODIFIERS {
            if let Some(after) = eat_word(chars, cur, m) {
                if let Some(e) = eat_ws1(chars, after) {
                    next = Some(e);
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
    for pos in positions.iter().rev() {
        for kind in LEAN_KINDS {
            if let Some(after) = eat_word(chars, *pos, kind) {
                if let Some(p) = eat_ws1(chars, after) {
                    let mut j = p;
                    while j < chars.len()
                        && !is_space(chars[j])
                        && !matches!(
                            chars[j],
                            ':' | '(' | '[' | '{' | '=' | '}' | ']' | ')' | ',' | ';'
                        )
                    {
                        j += 1;
                    }
                    if j > p {
                        return Some((kind.to_string(), chars[p..j].iter().collect(), j));
                    }
                }
            }
        }
    }
    None
}

fn lean_anchored(line: &str) -> Option<(String, String)> {
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    if chars.first() == Some(&'\u{feff}') {
        i = 1;
    }
    i = skip_ws(&chars, i);
    let mut starts = vec![i];
    if let Some(e) = attr_end(&chars, i, false) {
        starts.insert(0, skip_ws(&chars, e));
    }
    for s in starts {
        if let Some((kind, name, _)) = lean_item_at(&chars, s) {
            return Some((kind, name));
        }
    }
    None
}

fn decl_keyword_search(lang: &str, line: &str) -> bool {
    let kinds: &[&str] = if lang == "rust" {
        &[
            "fn",
            "struct",
            "enum",
            "trait",
            "impl",
            "mod",
            "const",
            "static",
            "type",
            "union",
            "macro_rules",
        ]
    } else {
        LEAN_KINDS
    };
    let chars: Vec<char> = line.chars().collect();
    for i in 0..chars.len() {
        if i > 0 && is_word(chars[i - 1]) {
            continue;
        }
        for kind in kinds {
            if let Some(after) = eat_word(&chars, i, kind) {
                if after >= chars.len() || !is_word(chars[after]) {
                    return true;
                }
            }
        }
    }
    false
}

/// _inline_items: [(position, (kind, name))] on stripped line.
fn inline_items(lang: &str, line: &str) -> Vec<(usize, (String, String))> {
    let clean = if lang == "rust" {
        strip_rust(line)
    } else {
        strip_lean(line)
    };
    let chars: Vec<char> = clean.chars().collect();
    let mut out: Vec<(usize, (String, String))> = Vec::new();
    // pattern 1: [{;]\s*(attr)?qualifiers kind... (rust) / theorem (lean)
    let mut i = 0;
    while i < chars.len() {
        if matches!(chars[i], '{' | ';') {
            let after_brace = skip_ws(&chars, i + 1);
            let mut starts = vec![after_brace];
            let hash = lang == "rust";
            if let Some(e) = attr_end(&chars, after_brace, hash) {
                starts.insert(0, skip_ws(&chars, e));
            }
            let mut found = None;
            for s in starts {
                let cand = if lang == "rust" {
                    rust_item_at(&chars, s, RUST_KINDS_INLINE)
                } else {
                    lean_item_at(&chars, s)
                };
                if let Some((kind, name, end)) = cand {
                    found = Some((kind, name, end));
                    break;
                }
            }
            if let Some((kind, name, end)) = found {
                if let Some(valid) = valid_item(lang, (kind, name)) {
                    out.push((i, valid));
                }
                i = end.max(i + 1);
                continue;
            }
        }
        i += 1;
    }
    if lang == "rust" {
        // pattern 2: MACRO_RULES_INLINE, separate finditer pass
        let mut i = 0;
        while i < chars.len() {
            if matches!(chars[i], '{' | ';') {
                let after_brace = skip_ws(&chars, i + 1);
                let mut starts = vec![after_brace];
                if let Some(e) = attr_end(&chars, after_brace, true) {
                    starts.insert(0, skip_ws(&chars, e));
                }
                let mut found = None;
                for s in starts {
                    if let Some(after) = eat_word(&chars, s, "macro_rules") {
                        if chars.get(after) == Some(&'!') {
                            let p = skip_ws(&chars, after + 1);
                            if p < chars.len() && is_name_start(chars[p]) {
                                let mut j = p + 1;
                                while j < chars.len() && is_word(chars[j]) {
                                    j += 1;
                                }
                                found = Some((
                                    "macro_rules".to_string(),
                                    chars[p..j].iter().collect::<String>(),
                                    j,
                                ));
                                break;
                            }
                        }
                    }
                }
                if let Some((kind, name, end)) = found {
                    if let Some(valid) = valid_item(lang, (kind, name)) {
                        out.push((i, valid));
                    }
                    i = end.max(i + 1);
                    continue;
                }
            }
            i += 1;
        }
    }
    out.sort_by_key(|(pos, _)| *pos); // stable: pattern order on ties
    out
}

fn item_match(lang: &str, line: &str) -> Option<(String, String)> {
    let anchored = if lang == "rust" {
        rust_anchored(line)
    } else {
        lean_anchored(line)
    };
    if let Some(item) = anchored {
        if let Some(valid) = valid_item(lang, item) {
            return Some(valid);
        }
    }
    if lang == "rust" {
        if let Some(item) = rust_macro_anchored(line) {
            if let Some(valid) = valid_item(lang, item) {
                return Some(valid);
            }
        }
    }
    if !decl_keyword_search(lang, line) {
        return None;
    }
    inline_items(lang, line).into_iter().next().map(|(_, v)| v)
}

// ---------- fast paths ----------

fn fast_search(root: &Path, query: &str, config: Option<&str>) -> Result<Vec<String>, String> {
    let cfg = load_config(root, config)?;
    let mut files = glob_files_checked(root, &cfg.rust, &cfg)?;
    files.extend(glob_files_checked(root, &cfg.lean, &cfg)?);
    if query.is_empty() {
        return Ok(vec![]);
    }
    let needle = py::lower(query);
    let mut out = Vec::new();
    for (rel, path) in &files {
        let raw =
            std::fs::read(path).map_err(|e| py::os_error(&e, Some(&path.to_string_lossy())))?;
        let text = decode_lossy(&raw);
        if !py::lower(&text).contains(&needle) {
            continue;
        }
        for (i, line) in py::splitlines(&text).iter().enumerate() {
            if py::lower(line).contains(&needle) {
                out.push(format!(
                    "{}:{} {} {}",
                    rel,
                    i + 1,
                    line_id(rel, i + 1, line),
                    py::char_prefix(line, 160)
                ));
            }
        }
    }
    Ok(out)
}

fn definition_search(
    root: &Path,
    query: &str,
    config: Option<&str>,
) -> Result<Vec<String>, String> {
    let cfg = load_config(root, config)?;
    let groups: [(&str, Vec<(String, PathBuf)>); 2] = [
        ("rust", glob_files_checked(root, &cfg.rust, &cfg)?),
        ("lean", glob_files_checked(root, &cfg.lean, &cfg)?),
    ];
    let mut out = Vec::new();
    for (lang, files) in &groups {
        for (rel, path) in files {
            let raw =
                std::fs::read(path).map_err(|e| py::os_error(&e, Some(&path.to_string_lossy())))?;
            let text = decode_lossy(&raw);
            if !text.contains(query) {
                continue;
            }
            let clean = if *lang == "rust" {
                strip_rust(&text)
            } else {
                strip_lean(&text)
            };
            let clean_lines = py::splitlines(&clean);
            let original_lines = py::splitlines(&text);
            for (i, original) in original_lines.iter().enumerate() {
                let clean_line = clean_lines.get(i).map(|s| s.as_str()).unwrap_or("");
                if let Some((kind, name)) = item_match(lang, clean_line) {
                    if name == query {
                        out.push(format!(
                            "{}:{} {} {} {}",
                            rel,
                            i + 1,
                            line_id(rel, i + 1, original),
                            kind,
                            query
                        ));
                    }
                }
            }
        }
    }
    Ok(out)
}

fn default_root() -> PathBuf {
    if let Ok(r) = std::env::var("MIZAN_CODE_ATLAS_ROOT") {
        return PathBuf::from(r);
    }
    let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("."));
    let exe = py::abspath(&exe);
    exe.parent()
        .and_then(|p| p.parent())
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("."))
}

fn print_json(v: &json::Value) {
    println!(
        "{}",
        json::dumps(
            v,
            &json::DumpsOpts {
                indent: Some(1),
                sort_keys: false,
                ensure_ascii: false
            }
        )
    );
}
fn fail(e: String) -> ! {
    eprintln!("{e}");
    std::process::exit(1);
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let args = parse(&SPEC, &argv);
    let search = args.get("search").map(|s| s.to_string());
    let definitions = args.get("definitions").map(|s| s.to_string());
    let graph_mode = args.get("impact").is_some()
        || args.get("similar").is_some()
        || args.flag("patterns")
        || args.flag("audit")
        || args.flag("suggestions")
        || args.get("baseline").is_some()
        || args.flag("fuzz-plan")
        || args.flag("run-fuzz")
        || args.get("write-baseline").is_some();
    let has_fast = search.as_deref().map(|s| !s.is_empty()).unwrap_or(false)
        || definitions
            .as_deref()
            .map(|s| !s.is_empty())
            .unwrap_or(false);
    let root = args
        .get("root")
        .map(PathBuf::from)
        .unwrap_or_else(default_root);
    // Default output dir is under --root, never beside the
    // binary/install tree (next32); --out overrides it.
    let out_dir = args
        .get("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("code-atlas-out"));
    let query = graph_mode || has_fast;
    let write = args.flag("write") || (!query && !args.flag("no-write"));
    let config = args.get("config");
    if has_fast && !graph_mode && !write && !args.flag("run-scip") {
        let mut lines: Vec<String> = Vec::new();
        if let Some(q) = search.as_deref() {
            if !q.is_empty() {
                match fast_search(&root, q, config) {
                    Ok(v) => lines.extend(v),
                    Err(e) => fail(e),
                }
            }
        }
        if let Some(q) = definitions.as_deref() {
            if !q.is_empty() {
                match definition_search(&root, q, config) {
                    Ok(v) => lines.extend(v),
                    Err(e) => fail(e),
                }
            }
        }
        for line in lines {
            println!("{line}");
        }
        return;
    }
    let cfg_val = config.map(|c| json::Value::Str(c.to_string()));
    let mut scip_owned: Option<String> = args.get("scip").map(|s| s.to_string());
    if args.flag("run-scip") {
        let scip_path = out_dir.join("index.scip");
        match atlas_modes::run_scip(&root, &scip_path) {
            Ok(_) => scip_owned = Some(scip_path.to_string_lossy().into_owned()),
            Err(e) => fail(e),
        }
    }
    let mut data = if args.flag("no-cache") {
        match atlas_graph::build(&root, scip_owned.as_deref(), cfg_val.as_ref()) {
            Ok(d) => d,
            Err(e) => fail(e),
        }
    } else {
        match atlas_modes::build_cached(
            &root,
            scip_owned.as_deref(),
            &out_dir,
            write,
            cfg_val.as_ref(),
        ) {
            Ok(d) => d,
            Err(e) => fail(e),
        }
    };
    if write
        && data
            .get("lines")
            .map(|l| matches!(l, json::Value::Obj(p) if p.is_empty()))
            .unwrap_or(true)
    {
        data = match atlas_graph::build(&root, scip_owned.as_deref(), cfg_val.as_ref()) {
            Ok(d) => d,
            Err(e) => fail(e),
        };
    }
    if write || !query {
        // Python main() fall-through branch: whenever write is on
        // (bare, --write, or query+--write) it writes the views
        // and prints only the bare report (stats/deviation/
        // compression + search lines + impact rows); other query
        // JSON is not printed and --write-baseline is not acted
        // on in this branch. Bare --no-write prints the same
        // report without writing.
        let impact_rows = args.get("impact").map(|q| {
            let depth: i64 = args.get_int("depth", 3);
            // Python: `args.dimensions.split(",") if
            // args.dimensions else None` -- empty string is None.
            let dims: Option<Vec<String>> = args
                .get("dimensions")
                .filter(|d| !d.is_empty())
                .map(|d| d.split(',').map(|x| x.to_string()).collect());
            match atlas_impact::impact(&data, q, depth, dims.as_deref()) {
                Ok(r) => r,
                Err(e) => fail(e),
            }
        });
        let report = if write {
            atlas_modes::write_mode(
                &data,
                &out_dir,
                search.as_deref().filter(|q| !q.is_empty()),
                impact_rows.as_ref(),
            )
        } else {
            mizan_atlas_tools::atlas_write::bare_report(
                &data,
                search.as_deref().filter(|q| !q.is_empty()),
                impact_rows.as_ref(),
            )
        };
        match report {
            Ok(report) => println!("{report}"),
            Err(e) => fail(e),
        }
        return;
    }
    if let Some(q) = search.as_deref() {
        if !q.is_empty() {
            match fast_search(&root, q, config) {
                Ok(v) => {
                    for l in v {
                        println!("{l}");
                    }
                }
                Err(e) => fail(e),
            }
        }
    }
    if let Some(q) = definitions.as_deref() {
        if !q.is_empty() {
            match definition_search(&root, q, config) {
                Ok(v) => {
                    for l in v {
                        println!("{l}");
                    }
                }
                Err(e) => fail(e),
            }
        }
    }
    if let Some(q) = args.get("impact") {
        let depth: i64 = args.get_int("depth", 3);
        let dims: Option<Vec<String>> = args
            .get("dimensions")
            .filter(|d| !d.is_empty())
            .map(|d| d.split(',').map(|x| x.to_string()).collect());
        let rows = match atlas_impact::impact(&data, q, depth, dims.as_deref()) {
            Ok(r) => r,
            Err(e) => fail(e),
        };
        let list = rows.as_list().map(|l| l.to_vec()).unwrap_or_default();
        let count_kind = |k: &str| {
            list.iter()
                .filter(|r| r.get("kind").and_then(|v| v.as_str()) == Some(k))
                .count() as i64
        };
        print_json(&json::Value::Obj(vec![
            ("query".into(), json::Value::Str(q.to_string())),
            ("depth".into(), json::Value::Int(depth)),
            ("semantics".into(), json::Value::Str("conservative file-unit closure: a reached file expands to its contained/defined units at the same depth; node count is not an exact symbol blast radius".into())),
            ("impact_nodes".into(), json::Value::Int(list.len() as i64)),
            ("impact_files".into(), json::Value::Int(count_kind("file"))),
            ("impact_proof_cards".into(), json::Value::Int(count_kind("proof_card"))),
            ("rows".into(), json::Value::List(list.into_iter().take(100).collect())),
        ]));
    }
    if let Some(q) = args.get("similar") {
        let top: i64 = args.get_int("top", 10);
        match atlas_modes::similar(&data, q, &json::Value::Int(top)) {
            Ok(v) => print_json(&v),
            Err(e) => fail(e),
        }
    }
    if args.flag("patterns") {
        match atlas_modes::patterns_mode(&data) {
            Ok(v) => print_json(&v),
            Err(e) => fail(e),
        }
    }
    if args.flag("audit") || args.get("baseline").is_some() {
        let r = match args.get("baseline") {
            Some(b) => atlas_modes::audit_baseline_mode(&data, b),
            None => atlas_modes::audit_mode(&data),
        };
        match r {
            Ok(v) => print_json(&v),
            Err(e) => fail(e),
        }
    }
    if args.flag("suggestions") {
        match atlas_modes::suggestions_mode(&data) {
            Ok(v) => print_json(&v),
            Err(e) => fail(e),
        }
    }
    if args.flag("run-fuzz") {
        // Python defaults: --fuzz-limit 1, --fuzz-timeout 600.
        let limit: i64 = args.get_int("fuzz-limit", 1);
        let timeout: i64 = args.get_int("fuzz-timeout", 600);
        match atlas_modes::fuzz_run_mode(
            &data,
            &root,
            &json::Value::Int(limit),
            &json::Value::Int(timeout),
        ) {
            Ok(v) => print_json(&v),
            Err(e) => fail(e),
        }
    } else if args.flag("fuzz-plan") {
        match atlas_modes::fuzz_plan_mode(&data) {
            Ok(v) => print_json(&v),
            Err(e) => fail(e),
        }
    }
    if let Some(path) = args.get("write-baseline") {
        match atlas_modes::baseline_write_payload(&data, path) {
            Ok((payload, line)) => {
                if let Err(e) = std::fs::write(path, &payload) {
                    fail(format!("OSError: {e}"));
                }
                println!("{line}");
            }
            Err(e) => fail(e),
        }
    }
}
