//! Atlas graph builder (next31 port of `build` and everything
//! it calls in tools/code_atlas.py: load_config, glob/manifest
//! discovery, item/use/module edges D1-D2, SCIP or approximate
//! semantic edges D3, Lean imports, proof-card/stem/declared/
//! inferred extraction links D4, gap signals, node features,
//! D5 clone candidates, deviation, security audit, guarded
//! suggestions, guarded fuzz plan, premise summary, stats,
//! and validate_graph).
//!
//! The graph is returned as the crate JSON `Value` with
//! Python dict insertion order preserved, so `json::dumps`
//! reproduces `json.dumps(..., ensure_ascii=False, indent=1)`.
//! Impact queries over it live in `atlas_impact`.
//!
//! Not in this module (separate modes, not graph building):
//! similar/patterns, svg/summary views, fingerprint/cache
//! (build_cached), --run-scip / --run-fuzz execution, and the
//! CLI itself. `premise_stats` delegates to the ported
//! checker in `atlas_premise` instead of importing
//! check_premise_registry.py at runtime; if that Python file
//! were deleted, Python would error and this would not
//! (declared).
//!
//! Error strings carry the Python exception type prefix
//! (`ValueError: ...`); the missing traceback frames are the
//! declared difference, as in the next30 bin. TOML/JSON parse
//! error texts are the parsers', not tomllib's/json's exact
//! wording in every case (declared).

use crate::atlas_impact::{impact_index, impact_with_index, DIMENSIONS};
use crate::atlas_items;
use crate::globmatch::{fnmatch, glob_files};
use crate::hash::sha256_hex;
use crate::json::{self, Value};
use crate::py;
use crate::toml::TomlValue;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

pub const ATLAS_SCHEMA_VERSION: i64 = 9;

// Generalization defaults (next32): no layering order and no
// proof-card requirement are invented for a project that did not
// declare them. `crate_order` defaults to [] and
// `require_proof_cards` to false; a project declares its own spec
// in code-atlas.toml (Mizan's does, so its graph is unchanged).

// ---------------- Python semantics helpers ----------------

/// Python `\s` / str.strip whitespace set (unicode whitespace
/// plus \x1c-\x1f, which Rust is_whitespace excludes).
pub(crate) fn py_is_space(c: char) -> bool {
    c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}')
}

pub(crate) fn py_strip(s: &str) -> &str {
    let start = s
        .char_indices()
        .find(|(_, c)| !py_is_space(*c))
        .map(|(i, _)| i)
        .unwrap_or(s.len());
    let end = s
        .char_indices()
        .rev()
        .find(|(_, c)| !py_is_space(*c))
        .map(|(i, c)| i + c.len_utf8())
        .unwrap_or(start);
    &s[start..end.max(start)]
}

/// Python regex \d: unicode decimal digits (category Nd)
/// only -- Rust is_numeric also accepts Nl/No (e.g. '²'),
/// which Python tokenizes as a separate symbol (measured on
/// the product tree: lean/Fluctuation.lean line 517).
pub(crate) fn py_is_decimal_digit(c: char) -> bool {
    matches!(c,
        '0'..='9'
        | '\u{660}'..='\u{669}'   // Arabic-Indic
        | '\u{6f0}'..='\u{6f9}'   // Extended Arabic-Indic
        | '\u{7c0}'..='\u{7c9}'   // Nko
        | '\u{966}'..='\u{96f}'   // Devanagari
        | '\u{9e6}'..='\u{9ef}'   // Bengali
        | '\u{a66}'..='\u{a6f}'   // Gurmukhi
        | '\u{ae6}'..='\u{aef}'   // Gujarati
        | '\u{b66}'..='\u{b6f}'   // Oriya
        | '\u{be6}'..='\u{bef}'   // Tamil
        | '\u{c66}'..='\u{c6f}'   // Telugu
        | '\u{ce6}'..='\u{cef}'   // Kannada
        | '\u{d66}'..='\u{d6f}'   // Malayalam
        | '\u{e50}'..='\u{e59}'   // Thai
        | '\u{ed0}'..='\u{ed9}'   // Lao
        | '\u{f20}'..='\u{f29}'   // Tibetan
        | '\u{1040}'..='\u{1049}' // Myanmar
        | '\u{17e0}'..='\u{17e9}' // Khmer
        | '\u{1810}'..='\u{1819}' // Mongolian
        | '\u{ff10}'..='\u{ff19}' // Fullwidth
    )
}

/// Python regex \w approximation: alphabetic + Nd + '_'
/// (Python also includes combining marks and connector
/// punctuation; declared approximation).
fn is_word(c: char) -> bool {
    c == '_' || c.is_alphabetic() || py_is_decimal_digit(c)
}

fn char_prefix(s: &str, n: usize) -> String {
    s.chars().take(n).collect()
}

fn char_len(s: &str) -> usize {
    s.chars().count()
}

/// Python round(x, ndigits): round-half-even on the exact
/// binary value. Scaling method; matches Python except for
/// values where the scaling itself rounds across a tie
/// (declared; product-tree differential exercises thousands
/// of feature values).
fn py_round(x: f64, ndigits: i32) -> f64 {
    let scale = 10f64.powi(ndigits);
    let y = x * scale;
    let floor = y.floor();
    let frac = y - floor;
    let rounded = if frac > 0.5 {
        floor + 1.0
    } else if frac < 0.5 {
        floor
    } else if (floor % 2.0).abs() == 0.0 {
        floor
    } else {
        floor + 1.0
    };
    rounded / scale
}

/// Python round(x) -> int (half-even).
fn py_round_int(x: f64) -> i64 {
    py_round(x, 0) as i64
}

/// Python str(Path(s)) normalization for POSIX paths:
/// duplicate separators and "." components collapse, trailing
/// slash drops, "" becomes ".".
fn py_path_str(s: &str) -> String {
    let absolute = s.starts_with('/');
    let parts: Vec<&str> = s
        .split('/')
        .filter(|p| !p.is_empty() && *p != ".")
        .collect();
    if parts.is_empty() {
        return if absolute { "/".into() } else { ".".into() };
    }
    let joined = parts.join("/");
    if absolute {
        format!("/{joined}")
    } else {
        joined
    }
}

fn py_join_str(base: &str, rel: &str) -> String {
    if rel.starts_with('/') {
        return py_path_str(rel);
    }
    py_path_str(&format!("{base}/{rel}"))
}

/// Path(rel).parent as string ("." for a bare name).
fn parent_str(rel: &str) -> String {
    match rel.rfind('/') {
        Some(i) if i > 0 => rel[..i].to_string(),
        Some(_) => "/".into(),
        None => ".".into(),
    }
}

/// Path(rel).name
fn name_str(rel: &str) -> String {
    let trimmed = rel.trim_end_matches('/');
    match trimmed.rfind('/') {
        Some(i) => trimmed[i + 1..].to_string(),
        None => trimmed.to_string(),
    }
}

/// Path(rel).stem
fn stem_str(rel: &str) -> String {
    let name = name_str(rel);
    match name.rfind('.') {
        Some(i) if i > 0 => name[..i].to_string(),
        _ => name,
    }
}

/// Path.resolve() for possibly-nonexistent paths: absolutize,
/// resolve symlinks of the longest existing prefix, then
/// normalize "." / ".." lexically on the remainder.
fn resolve_lexical(path: &Path) -> PathBuf {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("/"))
            .join(path)
    };
    // Longest existing prefix.
    let mut prefix = abs.clone();
    let mut rest: Vec<String> = Vec::new();
    loop {
        if prefix.exists() {
            break;
        }
        match prefix.file_name() {
            Some(name) => {
                rest.push(name.to_string_lossy().into_owned());
                prefix.pop();
            }
            None => break,
        }
    }
    let mut out = std::fs::canonicalize(&prefix).unwrap_or(prefix);
    for comp in rest.iter().rev() {
        if comp == ".." {
            out.pop();
        } else if comp != "." {
            out.push(comp);
        }
    }
    out
}

fn os_err(e: &std::io::Error, path: Option<&str>) -> String {
    let kind = match e.raw_os_error() {
        Some(2) => "FileNotFoundError",
        Some(13) => "PermissionError",
        Some(21) => "IsADirectoryError",
        Some(20) => "NotADirectoryError",
        _ => "OSError",
    };
    format!("{kind}: {}", py::os_error(e, path))
}

fn read_bytes(path: &Path) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| os_err(&e, Some(&path.to_string_lossy())))
}

/// _decode_lossy: (text, replacement count). Strict UTF-8
/// first so a genuine U+FFFD counts 0.
fn decode_lossy(raw: &[u8]) -> (String, i64) {
    match std::str::from_utf8(raw) {
        Ok(s) => (s.to_string(), 0),
        Err(_) => {
            let text = String::from_utf8_lossy(raw).into_owned();
            let count = text.matches('\u{fffd}').count() as i64;
            (text, count)
        }
    }
}

// ---------------- node ids ----------------

fn key(parts: &[&str]) -> String {
    parts
        .iter()
        .map(|p| format!("{}:{}", char_len(p), p))
        .collect()
}

thread_local! {
    static NID_REGISTRY: RefCell<HashMap<String, String>> =
        RefCell::new(HashMap::new());
    static NID_CACHE: RefCell<HashMap<(String, String), String>> =
        RefCell::new(HashMap::new());
}

/// nid: kind + 64-bit SHA-256 prefix of key; a truncated-ID
/// collision between different keys fails loudly (registry is
/// process-global in Python; thread-local here).
pub fn nid(kind: &str, k: &str) -> Result<String, String> {
    if kind.is_empty() || kind.contains(':') {
        return Err(
            "ValueError: nid: kind must be a non-empty string without ':' and key a string".into(),
        );
    }
    let cache_key = (kind.to_string(), k.to_string());
    if let Some(hit) = NID_CACHE.with(|c| c.borrow().get(&cache_key).cloned()) {
        return Ok(hit);
    }
    let digest = sha256_hex(k.as_bytes());
    let node_id = format!("{kind}:{}", &digest[..16]);
    let collision = NID_REGISTRY.with(|r| {
        let mut reg = r.borrow_mut();
        match reg.get(&node_id) {
            Some(prev) if *prev != digest => true,
            Some(_) => false,
            None => {
                reg.insert(node_id.clone(), digest);
                false
            }
        }
    });
    if collision {
        return Err(format!(
            "ValueError: code-atlas: truncated ID collision on {node_id}: two different keys share the 64-bit prefix; refusing to merge distinct units silently"
        ));
    }
    NID_CACHE.with(|c| {
        c.borrow_mut().insert(cache_key, node_id.clone());
    });
    Ok(node_id)
}

fn is_local_symbol(symbol: &str) -> bool {
    symbol.starts_with("local ")
}

/// SCIP multi-definition scoping: the target root of a document is
/// its package's `src/lib.rs` (else `src/main.rs`) when indexed,
/// for ANY layout (`crates/<x>/src`, `libs/<x>/src`, root `src`),
/// resolved through the Cargo manifest index (`manifest_dirs`:
/// package dirs, "." for the root package) instead of a hardcoded
/// `crates/` prefix. Documents outside `src/` (examples/tests/
/// benches/build.rs/…) are their own target root, as before. With
/// no manifest ancestor, fall back to the first `src/` component.
fn target_root(
    document_path: &str,
    indexed_paths: &HashSet<String>,
    manifest_dirs: &HashSet<String>,
) -> String {
    let parts: Vec<&str> = document_path.split('/').collect();
    // Nearest ancestor package dir (longest manifest-dir prefix).
    let mut pkg_dir: Option<String> = None;
    for i in (0..parts.len()).rev() {
        let ancestor = if i == 0 {
            ".".to_string()
        } else {
            parts[..i].join("/")
        };
        if manifest_dirs.contains(&ancestor) {
            pkg_dir = Some(if i == 0 {
                String::new()
            } else {
                format!("{}/", parts[..i].join("/"))
            });
            break;
        }
    }
    let prefix = match pkg_dir {
        Some(p) => p,
        None => match parts.iter().position(|p| *p == "src") {
            // No manifest: scope by the first src/ component.
            Some(i) if i + 1 < parts.len() => {
                if i == 0 {
                    String::new()
                } else {
                    format!("{}/", parts[..i].join("/"))
                }
            }
            _ => return document_path.to_string(),
        },
    };
    let inside = document_path.strip_prefix(&prefix).unwrap_or(document_path);
    if !inside.starts_with("src/") || inside == "src/lib.rs" || inside == "src/main.rs" {
        return document_path.to_string();
    }
    for root_name in ["lib.rs", "main.rs"] {
        let candidate = format!("{prefix}src/{root_name}");
        if indexed_paths.contains(&candidate) {
            return candidate;
        }
    }
    document_path.to_string()
}

fn symbol_node_id(
    symbol: &str,
    document_path: &str,
    multi_def: &HashSet<String>,
    indexed_paths: &HashSet<String>,
    manifest_dirs: &HashSet<String>,
) -> Result<String, String> {
    if is_local_symbol(symbol) {
        nid("symbol", &key(&["scoped", document_path, symbol]))
    } else if multi_def.contains(symbol) {
        let scope = target_root(document_path, indexed_paths, manifest_dirs);
        nid("symbol", &key(&["scoped", &scope, symbol]))
    } else {
        nid("symbol", &key(&["global", symbol]))
    }
}

// ---------------- config ----------------

#[derive(Clone, Debug)]
enum Raw {
    Str(String),
    Bool(bool),
    Int(i64),
    Float(f64),
    List(Vec<Raw>),
    Table(Vec<(String, Raw)>),
    Datetime(String),
    Null,
}

impl Raw {
    fn type_name(&self) -> &'static str {
        match self {
            Raw::Str(_) => "str",
            Raw::Bool(_) => "bool",
            Raw::Int(_) => "int",
            Raw::Float(_) => "float",
            Raw::List(_) => "list",
            Raw::Table(_) => "dict",
            Raw::Datetime(_) => "datetime",
            Raw::Null => "NoneType",
        }
    }
    fn from_toml(v: &TomlValue) -> Raw {
        match v {
            TomlValue::Str(s) => Raw::Str(s.clone()),
            TomlValue::Bool(b) => Raw::Bool(*b),
            TomlValue::Int(i) => Raw::Int(*i),
            TomlValue::Float(f) => Raw::Float(*f),
            TomlValue::List(items) => Raw::List(items.iter().map(Raw::from_toml).collect()),
            TomlValue::Table(pairs) => Raw::Table(
                pairs
                    .iter()
                    .map(|(k, v)| (k.clone(), Raw::from_toml(v)))
                    .collect(),
            ),
            TomlValue::Datetime(s) => Raw::Datetime(s.clone()),
        }
    }
    fn from_json(v: &Value) -> Raw {
        match v {
            Value::Null => Raw::Null,
            Value::Bool(b) => Raw::Bool(*b),
            Value::Int(i) => Raw::Int(*i),
            Value::Float(f) => Raw::Float(*f),
            Value::Str(s) => Raw::Str(s.clone()),
            Value::List(items) => Raw::List(items.iter().map(Raw::from_json).collect()),
            Value::Obj(pairs) => Raw::Table(
                pairs
                    .iter()
                    .map(|(k, v)| (k.clone(), Raw::from_json(v)))
                    .collect(),
            ),
        }
    }
    fn get(&self, key: &str) -> Option<&Raw> {
        match self {
            Raw::Table(pairs) => pairs.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    fn as_table(&self) -> Option<&[(String, Raw)]> {
        match self {
            Raw::Table(pairs) => Some(pairs),
            _ => None,
        }
    }
    fn truthy(&self) -> bool {
        match self {
            Raw::Null => false,
            Raw::Bool(b) => *b,
            Raw::Int(i) => *i != 0,
            Raw::Float(f) => *f != 0.0,
            Raw::Str(s) => !s.is_empty(),
            Raw::List(l) => !l.is_empty(),
            Raw::Table(t) => !t.is_empty(),
            Raw::Datetime(_) => true,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Config {
    pub name: String,
    pub rust: Vec<String>,
    pub lean: Vec<String>,
    pub proof_cards: Vec<String>,
    pub exclude: Vec<String>,
    pub exclude_allow: Vec<String>,
    pub crate_order: Vec<String>,
    pub require_proof_cards: Option<bool>,
    pub proof_links: String,
    pub proof_card_segment: String,
    pub proof_link_pairs: Vec<String>,
    pub extraction_links: String,
    pub audit_baseline: String,
    pub suggestions: bool,
    pub fuzz_plan: bool,
    pub premise_registry: String,
    pub premise_root: String,
    pub source: String,
}

impl Config {
    fn defaults() -> Config {
        Config {
            name: String::new(),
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
            exclude_allow: Vec::new(),
            crate_order: Vec::new(),
            require_proof_cards: Some(false),
            proof_links: "both".into(),
            proof_card_segment: "path".into(),
            proof_link_pairs: Vec::new(),
            extraction_links: "infer".into(),
            audit_baseline: String::new(),
            suggestions: true,
            fuzz_plan: true,
            premise_registry: String::new(),
            premise_root: ".".into(),
            source: "defaults".into(),
        }
    }

    /// The `config` object embedded in the graph: DEFAULT_CONFIG
    /// key order, `_source` excluded. `exclude_allow` is embedded
    /// only when non-empty, so graphs of projects that do not use
    /// it (including Mizan's) are byte-identical to before.
    fn to_value(&self) -> Value {
        let strs = |v: &[String]| Value::List(v.iter().map(|s| Value::Str(s.clone())).collect());
        let mut pairs = vec![
            ("name".into(), Value::Str(self.name.clone())),
            ("rust".into(), strs(&self.rust)),
            ("lean".into(), strs(&self.lean)),
            ("proof_cards".into(), strs(&self.proof_cards)),
            ("exclude".into(), strs(&self.exclude)),
        ];
        if !self.exclude_allow.is_empty() {
            pairs.push(("exclude_allow".into(), strs(&self.exclude_allow)));
        }
        pairs.extend(vec![
            ("crate_order".into(), strs(&self.crate_order)),
            (
                "require_proof_cards".into(),
                self.require_proof_cards
                    .map(Value::Bool)
                    .unwrap_or(Value::Null),
            ),
            ("proof_links".into(), Value::Str(self.proof_links.clone())),
            (
                "proof_card_segment".into(),
                Value::Str(self.proof_card_segment.clone()),
            ),
            ("proof_link_pairs".into(), strs(&self.proof_link_pairs)),
            (
                "extraction_links".into(),
                Value::Str(self.extraction_links.clone()),
            ),
            (
                "audit_baseline".into(),
                Value::Str(self.audit_baseline.clone()),
            ),
            ("suggestions".into(), Value::Bool(self.suggestions)),
            ("fuzz_plan".into(), Value::Bool(self.fuzz_plan)),
            (
                "premise_registry".into(),
                Value::Str(self.premise_registry.clone()),
            ),
            ("premise_root".into(), Value::Str(self.premise_root.clone())),
        ]);
        Value::Obj(pairs)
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

fn config_type_ok(key: &str, v: &Raw) -> bool {
    match key {
        "name" | "proof_links" | "proof_card_segment" | "extraction_links" | "audit_baseline"
        | "premise_registry" | "premise_root" => {
            matches!(v, Raw::Str(_))
        }
        "rust" | "lean" | "proof_cards" | "exclude" | "exclude_allow" | "crate_order"
        | "proof_link_pairs" => {
            matches!(v, Raw::List(_))
        }
        "require_proof_cards" => matches!(v, Raw::Bool(_) | Raw::Null),
        "suggestions" | "fuzz_plan" => matches!(v, Raw::Bool(_)),
        _ => false,
    }
}

/// load_config(root, config): config is None (auto-discover
/// root/code-atlas.toml), a dict Value, or a path string Value.
pub fn load_config(root: &Path, config: Option<&Value>) -> Result<Config, String> {
    let root_str = root.to_string_lossy().into_owned();
    let (raw, source): (Vec<(String, Raw)>, String) = match config {
        Some(Value::Obj(pairs)) => (
            pairs
                .iter()
                .map(|(k, v)| (k.clone(), Raw::from_json(v)))
                .collect(),
            "dict".into(),
        ),
        Some(Value::Str(path)) => {
            let text = read_text(Path::new(path))?;
            let parsed = crate::atlas_toml::parse(&text)
                .map_err(|e| format!("tomllib.TOMLDecodeError: {e}"))?;
            (
                parsed
                    .into_iter()
                    .map(|(k, v)| (k, Raw::from_toml(&v)))
                    .collect(),
                py_path_str(path),
            )
        }
        Some(_) => {
            // Python: config neither dict nor None is treated as
            // a path; Path(non-str) raises TypeError.
            return Err("TypeError: expected str, bytes or os.PathLike object".into());
        }
        None => {
            let candidate = root.join("code-atlas.toml");
            if candidate.exists() {
                let text = read_text(&candidate)?;
                let parsed = crate::atlas_toml::parse(&text)
                    .map_err(|e| format!("tomllib.TOMLDecodeError: {e}"))?;
                (
                    parsed
                        .into_iter()
                        .map(|(k, v)| (k, Raw::from_toml(&v)))
                        .collect(),
                    py_join_str(&root_str, "code-atlas.toml"),
                )
            } else {
                (Vec::new(), "defaults".into())
            }
        }
    };
    let mut unknown: Vec<String> = raw
        .iter()
        .map(|(k, _)| k.clone())
        .filter(|k| !CONFIG_KEYS.contains(&k.as_str()))
        .collect();
    if !unknown.is_empty() {
        unknown.sort();
        unknown.dedup();
        return Err(format!(
            "ValueError: code-atlas config: unknown keys {}",
            py::repr_str_list(&unknown)
        ));
    }
    let mut cfg = Config::defaults();
    for (key, value) in &raw {
        if !config_type_ok(key, value) {
            return Err(format!(
                "ValueError: code-atlas config: {key} has wrong type {}",
                value.type_name()
            ));
        }
        if let Raw::List(items) = value {
            if !items.iter().all(|v| matches!(v, Raw::Str(_))) {
                return Err(format!(
                    "ValueError: code-atlas config: {key} must be a list of strings"
                ));
            }
        }
        let strs = |v: &Raw| -> Vec<String> {
            match v {
                Raw::List(items) => items
                    .iter()
                    .filter_map(|i| match i {
                        Raw::Str(s) => Some(s.clone()),
                        _ => None,
                    })
                    .collect(),
                _ => Vec::new(),
            }
        };
        match key.as_str() {
            "name" => {
                if let Raw::Str(s) = value {
                    cfg.name = s.clone()
                }
            }
            "rust" => cfg.rust = strs(value),
            "lean" => cfg.lean = strs(value),
            "proof_cards" => cfg.proof_cards = strs(value),
            "exclude" => cfg.exclude = strs(value),
            "exclude_allow" => cfg.exclude_allow = strs(value),
            "crate_order" => cfg.crate_order = strs(value),
            "require_proof_cards" => {
                cfg.require_proof_cards = match value {
                    Raw::Bool(b) => Some(*b),
                    _ => None,
                }
            }
            "proof_links" => {
                if let Raw::Str(s) = value {
                    cfg.proof_links = s.clone()
                }
            }
            "proof_card_segment" => {
                if let Raw::Str(s) = value {
                    cfg.proof_card_segment = s.clone()
                }
            }
            "proof_link_pairs" => cfg.proof_link_pairs = strs(value),
            "extraction_links" => {
                if let Raw::Str(s) = value {
                    cfg.extraction_links = s.clone()
                }
            }
            "audit_baseline" => {
                if let Raw::Str(s) = value {
                    cfg.audit_baseline = s.clone()
                }
            }
            "suggestions" => {
                if let Raw::Bool(b) = value {
                    cfg.suggestions = *b
                }
            }
            "fuzz_plan" => {
                if let Raw::Bool(b) = value {
                    cfg.fuzz_plan = *b
                }
            }
            "premise_registry" => {
                if let Raw::Str(s) = value {
                    cfg.premise_registry = s.clone()
                }
            }
            "premise_root" => {
                if let Raw::Str(s) = value {
                    cfg.premise_root = s.clone()
                }
            }
            _ => {}
        }
    }
    if !matches!(cfg.proof_links.as_str(), "cards" | "stem" | "both") {
        return Err("ValueError: code-atlas config: proof_links must be cards|stem|both".into());
    }
    if !matches!(cfg.proof_card_segment.as_str(), "path" | "stem") {
        return Err("ValueError: code-atlas config: proof_card_segment must be path|stem".into());
    }
    if !matches!(cfg.extraction_links.as_str(), "infer" | "off") {
        return Err("ValueError: code-atlas config: extraction_links must be infer|off".into());
    }
    let unique_pairs: HashSet<&String> = cfg.proof_link_pairs.iter().collect();
    if unique_pairs.len() != cfg.proof_link_pairs.len() {
        return Err("ValueError: code-atlas config: proof_link_pairs entries must be unique (a duplicate would double-count one declared link)".into());
    }
    for pair in &cfg.proof_link_pairs {
        if pair.matches(" -> ").count() != 1 {
            return Err("ValueError: code-atlas config: proof_link_pairs entries must be 'rust.rs -> Lean.lean'".into());
        }
        let (rust_rel, lean_rel) = pair.split_once(" -> ").unwrap();
        let (rust_rel, lean_rel) = (py_strip(rust_rel), py_strip(lean_rel));
        if !rust_rel.ends_with(".rs")
            || char_len(rust_rel) <= 3
            || !lean_rel.ends_with(".lean")
            || char_len(lean_rel) <= 5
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
    cfg.source = source;
    Ok(cfg)
}

/// Path.read_text(): UTF-8 strict, universal newlines (\r\n
/// and \r become \n).
fn read_text(path: &Path) -> Result<String, String> {
    let raw = read_bytes(path)?;
    let text = String::from_utf8(raw).map_err(|e| {
        format!(
            "UnicodeDecodeError: 'utf-8' codec can't decode byte 0x{:02x} in position {}: invalid start byte",
            e.as_bytes().get(e.utf8_error().valid_up_to()).copied().unwrap_or(0),
            e.utf8_error().valid_up_to()
        )
    })?;
    Ok(text.replace("\r\n", "\n").replace('\r', "\n"))
}

// ---------------- glob / manifest discovery ----------------

/// Exclusion: built-in component names (.git/target/.lake/
/// node_modules) and `exclude` globs, UNLESS re-included by an
/// `exclude_allow` glob or a `!`-negated exclude entry — so a real
/// `src/target/mod.rs` module is expressible (next32). Allow wins
/// over both builtins and exclude patterns.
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

/// _glob_files: sorted unique (rel, path), minus excludes;
/// a glob match escaping the root (symlink) is a loud error,
/// checked before exclusion, as in Python.
fn glob_files_checked(
    root: &Path,
    patterns: &[String],
    cfg: &Config,
) -> Result<Vec<(String, PathBuf)>, String> {
    if !root.is_dir() {
        return Err(format!(
            "ValueError: code-atlas: root is not an existing directory: {}",
            py_path_str(&root.to_string_lossy())
        ));
    }
    let resolved_root = resolve_lexical(root);
    let found = glob_files(root, patterns);
    let mut out = Vec::new();
    for (rel, path) in found {
        let resolved = if path
            .symlink_metadata()
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false)
        {
            resolve_lexical(&path)
        } else {
            let parent = path.parent().unwrap_or(root);
            resolve_lexical(parent).join(path.file_name().unwrap_or_default())
        };
        if !resolved.starts_with(&resolved_root) {
            return Err(format!(
                "ValueError: code-atlas: glob matched a file outside the root (symlink?): {}",
                py_join_str(&root.to_string_lossy(), &rel)
            ));
        }
        if !excluded(&rel, cfg) {
            out.push((rel, path));
        }
    }
    Ok(out)
}

fn parse_toml_raw(text: &str) -> Result<Raw, String> {
    let parsed = crate::atlas_toml::parse(text)?;
    Ok(Raw::Table(
        parsed
            .into_iter()
            .map(|(k, v)| (k, Raw::from_toml(&v)))
            .collect(),
    ))
}

/// _manifest_package
fn manifest_package(manifest_path: &Path, display: &str) -> Result<String, String> {
    let raw = read_bytes(manifest_path)?;
    let (text, lossy) = decode_lossy(&raw);
    if lossy > 0 {
        return Err(format!(
            "ValueError: code-atlas: manifest is not valid UTF-8: {display}"
        ));
    }
    let data = parse_toml_raw(&text).map_err(|e| {
        format!("ValueError: code-atlas: unparseable Cargo manifest {display}: {e}")
    })?;
    let parent_name = manifest_path
        .parent()
        .and_then(|p| p.file_name())
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    match data.get("package") {
        None => Ok(parent_name),
        Some(pkg) => {
            if pkg.as_table().is_none() {
                return Err(format!(
                    "ValueError: code-atlas: [package] is not a table in {display}"
                ));
            }
            match pkg.get("name") {
                None => Ok(parent_name),
                Some(Raw::Str(name)) if !name.is_empty() => Ok(name.clone()),
                Some(_) => Err(format!(
                    "ValueError: code-atlas: package name is not a non-empty string in {display}"
                )),
            }
        }
    }
}

/// _manifest_index: dir_rel -> (package_name, manifest_rel)
fn manifest_index(root: &Path, cfg: &Config) -> Result<HashMap<String, (String, String)>, String> {
    let mut index = HashMap::new();
    for (rel, path) in glob_files_checked(root, &["**/Cargo.toml".into()], cfg)? {
        let display = py_join_str(&root.to_string_lossy(), &rel);
        let pkg = manifest_package(&path, &display)?;
        index.insert(parent_str(&rel), (pkg, rel));
    }
    Ok(index)
}

fn crate_for_rel(rel: &str, index: &HashMap<String, (String, String)>) -> String {
    let parts: Vec<&str> = rel.split('/').collect();
    let dirs = &parts[..parts.len() - 1];
    for i in (0..=dirs.len()).rev() {
        let ancestor = if i == 0 {
            ".".to_string()
        } else {
            dirs[..i].join("/")
        };
        if let Some((pkg, _)) = index.get(&ancestor) {
            return pkg.clone();
        }
    }
    if rel.contains('/') {
        parts[0].to_string()
    } else {
        "root".into()
    }
}

// ---------------- Cargo dependencies ----------------

struct CargoDep {
    label: String,
    dep: String,
    path: Option<String>,
    kind: String,
}

fn record_deps(
    table: Option<&Raw>,
    kind: &str,
    workspace_deps: &HashMap<String, String>,
    known_packages: Option<&HashSet<String>>,
    deps: &mut Vec<CargoDep>,
) -> Result<(), String> {
    let Some(pairs) = table.and_then(|t| t.as_table()) else {
        return Ok(());
    };
    for (label, spec) in pairs {
        if spec.as_table().is_none() {
            continue;
        }
        if let Some(path_val) = spec.get("path") {
            let Raw::Str(path) = path_val else {
                return Err(format!(
                    "ValueError: code-atlas: dependency path is not a non-empty string for {}",
                    py::repr_str(label)
                ));
            };
            if path.is_empty() {
                return Err(format!(
                    "ValueError: code-atlas: dependency path is not a non-empty string for {}",
                    py::repr_str(label)
                ));
            }
            let package = spec.get("package");
            if let Some(pkg) = package {
                if !matches!(pkg, Raw::Str(_)) {
                    return Err(format!(
                        "ValueError: code-atlas: dependency package is not a string for {}",
                        py::repr_str(label)
                    ));
                }
            }
            let dep = match package {
                Some(Raw::Str(s)) if !s.is_empty() => s.clone(),
                _ => label.clone(),
            };
            deps.push(CargoDep {
                label: label.clone(),
                dep,
                path: Some(path.clone()),
                kind: kind.to_string(),
            });
        } else if matches!(spec.get("workspace"), Some(Raw::Bool(true))) {
            let dep = if let Some(d) = workspace_deps.get(label) {
                d.clone()
            } else if known_packages.is_none() || known_packages.is_some_and(|k| k.contains(label))
            {
                label.clone()
            } else {
                continue;
            };
            deps.push(CargoDep {
                label: label.clone(),
                dep,
                path: None,
                kind: kind.to_string(),
            });
        }
    }
    Ok(())
}

/// parse_cargo_dependencies_detailed
fn parse_cargo_dependencies_detailed(
    manifest_text: &str,
    workspace_deps: &HashMap<String, String>,
    known_packages: Option<&HashSet<String>>,
) -> Result<Vec<CargoDep>, String> {
    let data = parse_toml_raw(manifest_text)
        .map_err(|e| format!("ValueError: code-atlas: unparseable Cargo manifest text: {e}"))?;
    let mut deps = Vec::new();
    for table_name in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if let Some(table) = data.get(table_name) {
            if table.as_table().is_none() {
                return Err(format!(
                    "ValueError: code-atlas: [{table_name}] is not a table"
                ));
            }
        }
    }
    record_deps(
        data.get("dependencies"),
        "normal",
        workspace_deps,
        known_packages,
        &mut deps,
    )?;
    record_deps(
        data.get("dev-dependencies"),
        "dev",
        workspace_deps,
        known_packages,
        &mut deps,
    )?;
    record_deps(
        data.get("build-dependencies"),
        "build",
        workspace_deps,
        known_packages,
        &mut deps,
    )?;
    if let Some(target_table) = data.get("target") {
        if target_table.as_table().is_none() {
            return Err("ValueError: code-atlas: [target] is not a table".into());
        }
        for (_, target) in target_table.as_table().unwrap() {
            if target.as_table().is_some() {
                record_deps(
                    target.get("dependencies"),
                    "target:normal",
                    workspace_deps,
                    known_packages,
                    &mut deps,
                )?;
                record_deps(
                    target.get("dev-dependencies"),
                    "target:dev",
                    workspace_deps,
                    known_packages,
                    &mut deps,
                )?;
                record_deps(
                    target.get("build-dependencies"),
                    "target:build",
                    workspace_deps,
                    known_packages,
                    &mut deps,
                )?;
            }
        }
    }
    Ok(deps)
}

/// _workspace_dependency_map
fn workspace_dependency_map(root: &Path, cfg: &Config) -> Result<HashMap<String, String>, String> {
    let index = manifest_index(root, cfg)?;
    let resolved_root = resolve_lexical(root);
    let mut out: HashMap<String, String> = HashMap::new();
    for (rel, manifest) in glob_files_checked(root, &["**/Cargo.toml".into()], cfg)? {
        let display = py_join_str(&root.to_string_lossy(), &rel);
        let raw = read_bytes(&manifest)?;
        let (text, lossy) = decode_lossy(&raw);
        if lossy > 0 {
            return Err(format!(
                "ValueError: code-atlas: manifest is not valid UTF-8: {display}"
            ));
        }
        let data = parse_toml_raw(&text).map_err(|e| {
            format!("ValueError: code-atlas: unparseable Cargo manifest {display}: {e}")
        })?;
        // workspace = data.get("workspace") or {}
        let workspace = match data.get("workspace") {
            Some(w) if w.truthy() => Some(w),
            _ => None,
        };
        if let Some(w) = workspace {
            if w.as_table().is_none() {
                return Err(format!(
                    "ValueError: code-atlas: [workspace] is not a table in {display}"
                ));
            }
        }
        let table = workspace.and_then(|w| w.get("dependencies"));
        let table = match table {
            Some(t) if t.truthy() => Some(t),
            _ => None,
        };
        if let Some(t) = table {
            if t.as_table().is_none() {
                return Err(format!(
                    "ValueError: code-atlas: [workspace.dependencies] is not a table in {display}"
                ));
            }
        }
        let manifest_dir = manifest.parent().unwrap_or(root).to_path_buf();
        if let Some(pairs) = table.and_then(|t| t.as_table()) {
            for (label, spec) in pairs {
                if spec.as_table().is_none() || spec.get("path").is_none() {
                    continue;
                }
                let path_val = spec.get("path").unwrap();
                let path_str = match path_val {
                    Raw::Str(s) => s.clone(),
                    other => raw_str(other),
                };
                let target = resolve_lexical(&manifest_dir.join(&path_str));
                let target_rel = target.strip_prefix(&resolved_root).ok().map(|p| {
                    let s = p.to_string_lossy().replace('\\', "/");
                    if s.is_empty() {
                        ".".to_string()
                    } else {
                        s
                    }
                });
                if !matches!(path_val, Raw::Str(_)) {
                    return Err(format!(
                        "ValueError: code-atlas: workspace dependency path is not a string for {} in {display}",
                        py::repr_str(label)
                    ));
                }
                if let Some((pkg, _)) = target_rel.as_ref().and_then(|r| index.get(r)) {
                    out.insert(label.clone(), pkg.clone());
                } else {
                    let package = spec.get("package");
                    if let Some(pkg) = package {
                        if !matches!(pkg, Raw::Str(_)) {
                            return Err(format!(
                                "ValueError: code-atlas: workspace dependency package is not a string for {}",
                                py::repr_str(label)
                            ));
                        }
                    }
                    let dep = match package {
                        Some(Raw::Str(s)) if !s.is_empty() => s.clone(),
                        _ => name_str(&path_str),
                    };
                    out.insert(label.clone(), dep);
                }
            }
        }
    }
    Ok(out)
}

/// Python str() of a TOML value (only reached on the error
/// path where a non-string path is then rejected).
fn raw_str(v: &Raw) -> String {
    match v {
        Raw::Str(s) => s.clone(),
        Raw::Bool(b) => if *b { "True" } else { "False" }.into(),
        Raw::Int(i) => i.to_string(),
        Raw::Float(f) => json::py_float(*f),
        Raw::List(items) => format!(
            "[{}]",
            items
                .iter()
                .map(|i| match i {
                    Raw::Str(s) => py::repr_str(s),
                    other => raw_str(other),
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Raw::Table(_) => "{...}".into(),
        Raw::Datetime(s) => s.clone(),
        Raw::Null => "None".into(),
    }
}

// ---------------- module paths / use trees ----------------

/// _module_parts: (crate, [module, ...])
fn module_parts(rel: &str, crate_name: &str) -> (String, Vec<String>) {
    let parts: Vec<&str> = rel.split('/').collect();
    let mut crate_name = crate_name.to_string();
    let mut tail: Vec<String>;
    if let Some(src_idx) = parts.iter().position(|p| *p == "src") {
        tail = parts[src_idx + 1..].iter().map(|s| s.to_string()).collect();
        if crate_name.is_empty() && src_idx >= 1 {
            crate_name = parts[src_idx - 1].to_string();
        }
    } else {
        tail = parts.iter().map(|s| s.to_string()).collect();
        if crate_name.is_empty() {
            crate_name = if parts.len() > 1 {
                parts[0].to_string()
            } else {
                String::new()
            };
        }
    }
    if matches!(
        tail.last().map(|s| s.as_str()),
        Some("lib.rs" | "main.rs" | "mod.rs")
    ) {
        tail.pop();
    } else if let Some(last) = tail.last_mut() {
        // strip .rs (Python tail[-1][:-3], unconditional)
        let n = char_len(last);
        *last = last.chars().take(n.saturating_sub(3)).collect();
    }
    (crate_name.replace('_', "-"), tail)
}

/// _expand_use_tree
fn expand_use_tree(tree: &str, prefix: &[String]) -> Vec<(Vec<String>, Option<String>)> {
    let tree = py_strip(tree);
    let tree = if let Some(t) = tree.strip_suffix(';') {
        py_strip(t)
    } else {
        tree
    };
    if let Some(brace) = tree.find('{') {
        let (head, rest) = tree.split_at(brace);
        let head_parts: Vec<String> = py_strip(head)
            .trim_matches(':')
            .split("::")
            .filter(|p| !p.is_empty())
            .map(|p| p.to_string())
            .collect();
        let inner = match rest.rfind('}') {
            Some(end) => &rest[1..end],
            None => &rest[1..],
        };
        let mut pieces: Vec<String> = Vec::new();
        let (mut depth, mut start) = (0i64, 0usize);
        for (idx, ch) in inner.char_indices() {
            match ch {
                '{' => depth += 1,
                '}' => depth -= 1,
                ',' if depth == 0 => {
                    pieces.push(inner[start..idx].to_string());
                    start = idx + 1;
                }
                _ => {}
            }
        }
        pieces.push(inner[start..].to_string());
        let mut new_prefix: Vec<String> = prefix.to_vec();
        new_prefix.extend(head_parts);
        let mut out = Vec::new();
        for piece in &pieces {
            if !py_strip(piece).is_empty() {
                out.extend(expand_use_tree(piece, &new_prefix));
            }
        }
        return out;
    }
    let (tree, alias) = match tree.split_once(" as ") {
        Some((t, a)) => (py_strip(t), Some(py_strip(a).to_string())),
        None => (tree, None),
    };
    let parts: Vec<String> = tree
        .split("::")
        .map(|p| py_strip(p).to_string())
        .filter(|p| !p.is_empty())
        .collect();
    if parts.is_empty() {
        return Vec::new();
    }
    let mut full: Vec<String> = prefix.to_vec();
    full.extend(parts.iter().cloned());
    if parts.last().map(|s| s.as_str()) == Some("*") {
        return vec![(full, None)];
    }
    let alias = alias.unwrap_or_else(|| parts.last().unwrap().clone());
    vec![(full, Some(alias))]
}

/// _resolve_item_path
fn resolve_item_path(
    parts: &[String],
    current_crate: &str,
    current_module: &[String],
    item_index: &HashMap<(String, Vec<String>, String), Vec<String>>,
) -> Option<String> {
    if parts.is_empty() {
        return None;
    }
    let (crate_name, mut module, rest): (String, Vec<String>, &[String]) = match parts[0].as_str() {
        "crate" => (current_crate.to_string(), Vec::new(), &parts[1..]),
        "self" => (
            current_crate.to_string(),
            current_module.to_vec(),
            &parts[1..],
        ),
        "super" => {
            let mut ups = 0;
            while ups < parts.len() && parts[ups] == "super" {
                ups += 1;
            }
            if ups > current_module.len() {
                return None;
            }
            (
                current_crate.to_string(),
                current_module[..current_module.len() - ups].to_vec(),
                &parts[ups..],
            )
        }
        other => (other.replace('_', "-"), Vec::new(), &parts[1..]),
    };
    if rest.is_empty() {
        return None;
    }
    let name = rest.last().unwrap().clone();
    module.extend(rest[..rest.len() - 1].iter().cloned());
    let candidates = item_index.get(&(crate_name, module, name))?;
    if candidates.len() == 1 {
        Some(candidates[0].clone())
    } else {
        None
    }
}

// ---------------- regex scanners (hand-rolled ports) ----------------

fn chars_of(s: &str) -> Vec<char> {
    s.chars().collect()
}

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

fn skip_py_ws(chars: &[char], mut i: usize) -> usize {
    while i < chars.len() && py_is_space(chars[i]) {
        i += 1;
    }
    i
}

/// _LEAN_GAP finditer: returns (char_start, matched_text).
/// (?<!\.)(?<!def )(?<!theorem )\bsorry\b |
/// (?:(?m:^[ \t]*(?:[·|]\s*)?)|(?<=\bby )|(?<=; )|(?<=<;> ))
/// admit\b(?!\?)
pub(crate) fn lean_gap_search(text: &str) -> Vec<(usize, String)> {
    let chars = chars_of(text);
    let n = chars.len();
    let ends_with = |i: usize, pat: &str| -> bool {
        let p: Vec<char> = pat.chars().collect();
        i >= p.len() && chars[i - p.len()..i] == p[..]
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        // Alternative 1: sorry
        if let Some(after) = word_at(&chars, i, "sorry") {
            let prev_ok = i == 0 || !is_word(chars[i - 1]);
            let next_ok = after >= n || !is_word(chars[after]);
            if prev_ok
                && next_ok
                && !(i > 0 && chars[i - 1] == '.')
                && !ends_with(i, "def ")
                && !ends_with(i, "theorem ")
            {
                out.push((i, "sorry".to_string()));
                i = after;
                continue;
            }
        }
        // Alternative 2a: line-start prefix then admit
        if i == 0 || chars[i - 1] == '\n' {
            let mut p = i;
            while p < n && matches!(chars[p], ' ' | '\t') {
                p += 1;
            }
            // (?:[·|]\s*)? greedy, then backtrack to no-bullet.
            let mut candidates = Vec::new();
            if p < n && matches!(chars[p], '·' | '|') {
                candidates.push(skip_py_ws(&chars, p + 1));
            }
            candidates.push(p);
            let mut matched = None;
            for cand in candidates {
                if let Some(after) = word_at(&chars, cand, "admit") {
                    if (after >= n || !is_word(chars[after])) && chars.get(after) != Some(&'?') {
                        matched = Some(after);
                        break;
                    }
                }
            }
            if let Some(after) = matched {
                out.push((i, chars[i..after].iter().collect()));
                i = after;
                continue;
            }
        }
        // Alternative 2b: lookbehind forms, admit at i.
        if let Some(after) = word_at(&chars, i, "admit") {
            let by_ok = ends_with(i, "by ") && (i < 4 || !is_word(chars[i - 4]));
            if (by_ok || ends_with(i, "; ") || ends_with(i, "<;> "))
                && (after >= n || !is_word(chars[after]))
                && chars.get(after) != Some(&'?')
            {
                out.push((i, "admit".to_string()));
                i = after;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// _RUST_UNSAFE finditer: \bunsafe\s*(\{|fn\b|impl\b|trait\b)
fn rust_unsafe_search(text: &str) -> Vec<(usize, String)> {
    let chars = chars_of(text);
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        if i == 0 || !is_word(chars[i - 1]) {
            if let Some(after) = word_at(&chars, i, "unsafe") {
                let p = skip_py_ws(&chars, after);
                let mut end = None;
                if chars.get(p) == Some(&'{') {
                    end = Some(p + 1);
                } else {
                    for kw in ["fn", "impl", "trait"] {
                        if let Some(e) = word_at(&chars, p, kw) {
                            if e >= n || !is_word(chars[e]) {
                                end = Some(e);
                                break;
                            }
                        }
                    }
                }
                if let Some(e) = end {
                    out.push((i, chars[i..e].iter().collect()));
                    i = e;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// _LEAN_AXIOM finditer: ^\s*axiom\s+([A-Za-z_][\w.]*) with
/// re.M. \s* crosses newlines, so a match may start on a
/// blank line before the axiom (Python behaviour, kept).
fn lean_axiom_search(text: &str) -> Vec<(usize, String)> {
    let chars = chars_of(text);
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        if i == 0 || chars[i - 1] == '\n' {
            let p = skip_py_ws(&chars, i);
            if let Some(after) = word_at(&chars, p, "axiom") {
                if after < n && py_is_space(chars[after]) {
                    let q = skip_py_ws(&chars, after);
                    if q < n && (chars[q].is_ascii_alphabetic() || chars[q] == '_') {
                        let mut e = q + 1;
                        while e < n && (is_word(chars[e]) || chars[e] == '.') {
                            e += 1;
                        }
                        out.push((i, chars[i..e].iter().collect()));
                        i = e;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    out
}

/// USE.match(line): ^\s*(?:pub(?:\([^)]*\))?\s+)?use\s+([^;]+);
fn use_line_match(line: &str) -> Option<String> {
    let chars = chars_of(line);
    let start = skip_py_ws(&chars, 0);
    let mut starts = vec![start];
    if let Some(mut after) = word_at(&chars, start, "pub") {
        if chars.get(after) == Some(&'(') {
            let mut j = after + 1;
            while j < chars.len() && chars[j] != ')' {
                j += 1;
            }
            if j < chars.len() {
                after = j + 1;
            }
        }
        if after < chars.len() && py_is_space(chars[after]) {
            starts.insert(0, skip_py_ws(&chars, after));
        }
    }
    for s in starts {
        if let Some(after) = word_at(&chars, s, "use") {
            if after < chars.len() && py_is_space(chars[after]) {
                let p = skip_py_ws(&chars, after);
                // ([^;]+);
                let mut e = p;
                while e < chars.len() && chars[e] != ';' {
                    e += 1;
                }
                if e > p && e < chars.len() {
                    return Some(chars[p..e].iter().collect());
                }
            }
        }
    }
    None
}

/// re.match(r"^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", line)
fn module_decl_match(line: &str) -> Option<String> {
    let chars = chars_of(line);
    let start = skip_py_ws(&chars, 0);
    let mut starts = vec![start];
    if let Some(mut after) = word_at(&chars, start, "pub") {
        if chars.get(after) == Some(&'(') {
            let mut j = after + 1;
            while j < chars.len() && chars[j] != ')' {
                j += 1;
            }
            if j < chars.len() {
                after = j + 1;
            }
        }
        if after < chars.len() && py_is_space(chars[after]) {
            starts.insert(0, skip_py_ws(&chars, after));
        }
    }
    for s in starts {
        if let Some(after) = word_at(&chars, s, "mod") {
            if after < chars.len() && py_is_space(chars[after]) {
                let p = skip_py_ws(&chars, after);
                if p < chars.len() && (chars[p].is_ascii_alphabetic() || chars[p] == '_') {
                    let mut e = p + 1;
                    while e < chars.len() && (chars[e].is_ascii_alphanumeric() || chars[e] == '_') {
                        e += 1;
                    }
                    let q = skip_py_ws(&chars, e);
                    if chars.get(q) == Some(&';') {
                        return Some(chars[p..e].iter().collect());
                    }
                }
            }
        }
    }
    None
}

/// re.findall(r"^\s*(?:pub(?:\([^)]*\))?\s+)?use\s+(.*?);",
/// clean, re.M | re.S) -- \s* and \s+ cross newlines, (.*?)
/// is non-greedy to the first ';'.
fn use_statements(clean: &str) -> Vec<String> {
    let chars = chars_of(clean);
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        if i == 0 || chars[i - 1] == '\n' {
            let start = skip_py_ws(&chars, i);
            let mut starts = vec![start];
            if let Some(mut after) = word_at(&chars, start, "pub") {
                if chars.get(after) == Some(&'(') {
                    let mut j = after + 1;
                    while j < chars.len() && chars[j] != ')' {
                        j += 1;
                    }
                    if j < chars.len() {
                        after = j + 1;
                    }
                }
                if after < chars.len() && py_is_space(chars[after]) {
                    starts.insert(0, skip_py_ws(&chars, after));
                }
            }
            let mut matched = None;
            for s in starts {
                if let Some(after) = word_at(&chars, s, "use") {
                    if after < chars.len() && py_is_space(chars[after]) {
                        let p = skip_py_ws(&chars, after);
                        if let Some(semi) = (p..n).find(|&k| chars[k] == ';') {
                            matched = Some((p, semi));
                            break;
                        }
                    }
                }
            }
            if let Some((p, semi)) = matched {
                out.push(chars[p..semi].iter().collect());
                i = semi + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn ident_at(chars: &[char], i: usize) -> Option<usize> {
    if i < chars.len() && (chars[i].is_ascii_alphabetic() || chars[i] == '_') {
        let mut e = i + 1;
        while e < chars.len() && (chars[e].is_ascii_alphanumeric() || chars[e] == '_') {
            e += 1;
        }
        Some(e)
    } else {
        None
    }
}

/// Path of ident(::ident)* starting at i; returns end.
fn path_at(chars: &[char], i: usize) -> Option<usize> {
    let mut e = ident_at(chars, i)?;
    while chars.get(e) == Some(&':') && chars.get(e + 1) == Some(&':') {
        match ident_at(chars, e + 2) {
            Some(next) => e = next,
            None => break,
        }
    }
    Some(e)
}

/// re.findall(r"(?<![\w.])([A-Za-z_][A-Za-z0-9_]*"
/// r"(?:::[A-Za-z_][A-Za-z0-9_]*)+)", clean)
fn qualified_paths(clean: &str) -> Vec<String> {
    let chars = chars_of(clean);
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let prev_ok = i == 0 || (!is_word(chars[i - 1]) && chars[i - 1] != '.');
        if prev_ok {
            if let Some(e) = path_at(&chars, i) {
                let text: String = chars[i..e].iter().collect();
                if text.contains("::") {
                    out.push(text);
                    i = e;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// CALL.findall: (?<![\w.])(path)\s*(?:::)?\s*\(
fn call_paths(clean: &str) -> Vec<String> {
    let chars = chars_of(clean);
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        let prev_ok = i == 0 || (!is_word(chars[i - 1]) && chars[i - 1] != '.');
        if prev_ok {
            if let Some(e) = path_at(&chars, i) {
                let mut p = skip_py_ws(&chars, e);
                if chars.get(p) == Some(&':') && chars.get(p + 1) == Some(&':') {
                    p = skip_py_ws(&chars, p + 2);
                }
                if chars.get(p) == Some(&'(') {
                    out.push(chars[i..e].iter().collect());
                    i = p + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// len(re.findall(rf"(?<![\w.]){re.escape(alias)}(?![\w])", clean))
fn alias_occurrences(chars: &[char], alias: &str) -> usize {
    let a = chars_of(alias);
    if a.is_empty() {
        return 0;
    }
    let mut count = 0;
    let mut i = 0;
    while i + a.len() <= chars.len() {
        if chars[i..i + a.len()] == a[..] {
            let prev_ok = i == 0 || (!is_word(chars[i - 1]) && chars[i - 1] != '.');
            let next_ok = i + a.len() >= chars.len() || !is_word(chars[i + a.len()]);
            if prev_ok && next_ok {
                count += 1;
                i += a.len();
                continue;
            }
        }
        i += 1;
    }
    count
}

/// TOKEN.findall(line): [A-Za-z_][A-Za-z0-9_]* | \d+ |
/// [^\sA-Za-z0-9_]  (\d and \s are unicode in Python)
fn token_findall(line: &str) -> Vec<String> {
    let chars = chars_of(line);
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_ascii_alphabetic() || c == '_' {
            let e = ident_at(&chars, i).unwrap();
            out.push(chars[i..e].iter().collect());
            i = e;
        } else if py_is_decimal_digit(c) {
            let mut e = i + 1;
            while e < chars.len() && py_is_decimal_digit(chars[e]) {
                e += 1;
            }
            out.push(chars[i..e].iter().collect());
            i = e;
        } else if py_is_space(c) {
            i += 1;
        } else {
            out.push(c.to_string());
            i += 1;
        }
    }
    out
}

/// Lean imports: re.finditer(r"(?m)^\s*(?:public\s+|private\s+)?"
/// r"import\s+([A-Za-z_][\w.']*)", clean) -- \s* crosses lines.
fn lean_imports(clean: &str) -> Vec<String> {
    let chars = chars_of(clean);
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        if i == 0 || chars[i - 1] == '\n' {
            let start = skip_py_ws(&chars, i);
            let mut starts = vec![start];
            for kw in ["public", "private"] {
                if let Some(after) = word_at(&chars, start, kw) {
                    if after < n && py_is_space(chars[after]) {
                        starts.insert(0, skip_py_ws(&chars, after));
                        break;
                    }
                }
            }
            let mut matched = None;
            for s in starts {
                if let Some(after) = word_at(&chars, s, "import") {
                    if after < n && py_is_space(chars[after]) {
                        let p = skip_py_ws(&chars, after);
                        if p < n && (chars[p].is_ascii_alphabetic() || chars[p] == '_') {
                            let mut e = p + 1;
                            while e < n && (is_word(chars[e]) || matches!(chars[e], '.' | '\'')) {
                                e += 1;
                            }
                            matched = Some((p, e));
                            break;
                        }
                    }
                }
            }
            if let Some((p, e)) = matched {
                out.push(chars[p..e].iter().collect());
                i = e;
                continue;
            }
        }
        i += 1;
    }
    out
}

// ---------------- proof links ----------------

fn proof_negation_search(line: &str) -> bool {
    // \b(not|no|never|contrast|instead|unlike|excluded?)\b, i
    let lower = py::lower(line);
    let chars = chars_of(&lower);
    for i in 0..chars.len() {
        if i > 0 && is_word(chars[i - 1]) {
            continue;
        }
        for kw in [
            "not", "no", "never", "contrast", "instead", "unlike", "excluded", "exclude",
        ] {
            if let Some(after) = word_at(&chars, i, kw) {
                if after >= chars.len() || !is_word(chars[after]) {
                    return true;
                }
            }
        }
    }
    false
}

fn proof_label_match(line: &str) -> bool {
    // ^\s*(?:[-*]\s*)?(?:\*\*)?(?:proof|lean|
    // canonical(?:\s+lean)?(?:\s+proofs?|\s+files?)?)
    // (?:\*\*)?\s*[:\-]   IGNORECASE
    let lower = py::lower(line);
    let chars = chars_of(&lower);
    let n = chars.len();
    let mut starts = vec![skip_py_ws(&chars, 0)];
    // optional [-*]\s*
    let s0 = starts[0];
    if s0 < n && matches!(chars[s0], '-' | '*') {
        starts.insert(0, skip_py_ws(&chars, s0 + 1));
    }
    for s in starts {
        let mut mids = vec![s];
        if word_at(&chars, s, "**").is_some() {
            mids.insert(0, s + 2);
        }
        for m in mids {
            // label alternatives with optional suffixes; collect
            // every end position the regex could reach.
            let mut ends: Vec<usize> = Vec::new();
            for kw in ["proof", "lean"] {
                if let Some(e) = word_at(&chars, m, kw) {
                    ends.push(e);
                }
            }
            if let Some(mut e) = word_at(&chars, m, "canonical") {
                ends.push(e);
                if e < n && py_is_space(chars[e]) {
                    let p = skip_py_ws(&chars, e);
                    if let Some(e2) = word_at(&chars, p, "lean") {
                        ends.push(e2);
                        e = e2;
                    }
                }
                // (?:\s+proofs?|\s+files?)?
                for base in ends.clone() {
                    if base < n && py_is_space(chars[base]) {
                        let p = skip_py_ws(&chars, base);
                        for suf in ["proofs", "proof", "files", "file"] {
                            if let Some(e2) = word_at(&chars, p, suf) {
                                ends.push(e2);
                            }
                        }
                    }
                }
                let _ = e;
            }
            for e in ends {
                let mut tails = vec![e];
                if word_at(&chars, e, "**").is_some() {
                    tails.insert(0, e + 2);
                }
                for t in tails {
                    let p = skip_py_ws(&chars, t);
                    if p < n && matches!(chars[p], ':' | '-') {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn exact_name_mentions(line: &str, lean_names: &HashSet<String>) -> HashSet<String> {
    let chars = chars_of(line);
    let mut found = HashSet::new();
    for name in lean_names {
        let nc = chars_of(name);
        if nc.is_empty() || nc.len() > chars.len() {
            continue;
        }
        let mut start = 0;
        while start + nc.len() <= chars.len() {
            if chars[start..start + nc.len()] == nc[..] {
                let before_ok = start == 0
                    || !(chars[start - 1].is_alphanumeric()
                        || matches!(chars[start - 1], '_' | '-' | '.'));
                let after_idx = start + nc.len();
                let after_ok = after_idx >= chars.len()
                    || !(chars[after_idx].is_alphanumeric()
                        || matches!(chars[after_idx], '_' | '-'));
                if before_ok && after_ok {
                    found.insert(name.clone());
                    break;
                }
                start += 1;
            } else {
                start += 1;
            }
        }
    }
    found
}

/// MARKDOWN_LEAN_LINK.findall(line): \[[^\]]*\]\(([^)]*?\.lean)\)
fn markdown_lean_links(line: &str) -> Vec<String> {
    let chars = chars_of(line);
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        if chars[i] == '[' {
            // [^\]]* \]
            let mut j = i + 1;
            while j < n && chars[j] != ']' {
                j += 1;
            }
            if j < n && chars.get(j + 1) == Some(&'(') {
                let start = j + 2;
                let mut e = start;
                while e < n && chars[e] != ')' {
                    e += 1;
                }
                if e < n {
                    let target: String = chars[start..e].iter().collect();
                    if target.ends_with(".lean") {
                        out.push(target);
                        i = e + 1;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    out
}

/// re.match(r"^\s*[-*]\s+`(?:[^`]*?/)?([A-Za-z0-9_.-]+\.lean)`", line)
fn backtick_lean_item(line: &str) -> Option<String> {
    let chars = chars_of(line);
    let n = chars.len();
    let s = skip_py_ws(&chars, 0);
    if s >= n || !matches!(chars[s], '-' | '*') {
        return None;
    }
    if s + 1 >= n || !py_is_space(chars[s + 1]) {
        return None;
    }
    let p = skip_py_ws(&chars, s + 1);
    if chars.get(p) != Some(&'`') {
        return None;
    }
    // content up to closing backtick
    let mut e = p + 1;
    while e < n && chars[e] != '`' {
        e += 1;
    }
    if e >= n {
        return None;
    }
    let content: String = chars[p + 1..e].iter().collect();
    // (?:[^`]*?/)?([A-Za-z0-9_.-]+\.lean) must cover content
    // up to the closing backtick: the capture is the part
    // after the last '/' the lazy prefix can take... regex:
    // prefix [^`]*?/ lazy, capture [A-Za-z0-9_.-]+\.lean then
    // backtick. Capture cannot contain '/', so it is the
    // final path component if it matches, else no match
    // (prefix could also be absent with capture containing
    // no '/' at all -- same final component).
    let base = content.rsplit('/').next().unwrap_or("");
    if base.ends_with(".lean")
        && base.len() > 5
        && base
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))
    {
        // If content has no '/', prefix absent; capture = base.
        // If it has '/', prefix = up to some '/'; capture must
        // still be exactly the remainder, i.e. base.
        Some(base.to_string())
    } else {
        None
    }
}

/// parse_proof_links: (intended, mentions) Lean basenames.
fn parse_proof_links(
    card_text: &str,
    lean_names: &HashSet<String>,
) -> (HashSet<String>, HashSet<String>) {
    let mut intended: HashSet<String> = HashSet::new();
    let mut mentioned: HashSet<String> = HashSet::new();
    let mut in_canonical = false;
    for line in py::splitlines(card_text) {
        // heading ^#{1,6}\s+(.*)
        let chars = chars_of(&line);
        let hashes = chars.iter().take_while(|c| **c == '#').count();
        if (1..=6).contains(&hashes) && hashes < chars.len() && py_is_space(chars[hashes]) {
            let title: String = chars[skip_py_ws(&chars, hashes)..].iter().collect();
            let title = py::lower(&title);
            in_canonical = title.contains("canonical")
                && title.contains("lean")
                && !proof_negation_search(&title);
            continue;
        }
        let names_here = exact_name_mentions(&line, lean_names);
        mentioned.extend(names_here.iter().cloned());
        if names_here.is_empty() || proof_negation_search(&line) {
            continue;
        }
        if in_canonical {
            let mut declared: HashSet<String> = HashSet::new();
            for target in markdown_lean_links(&line) {
                let base = target.rsplit('/').next().unwrap_or("").to_string();
                if lean_names.contains(&base) {
                    declared.insert(base);
                }
            }
            if let Some(item) = backtick_lean_item(&line) {
                if lean_names.contains(&item) {
                    declared.insert(item);
                }
            }
            intended.extend(declared);
        } else if proof_label_match(&line) {
            intended.extend(names_here);
        }
    }
    let mentions: HashSet<String> = mentioned.difference(&intended).cloned().collect();
    (intended, mentions)
}

/// re.finditer(r"Source SHA-256[^`\n]*`([0-9a-fA-F]{64})`", text)
fn recorded_hashes(text: &str) -> Vec<String> {
    let chars = chars_of(text);
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        if let Some(after) = word_at(&chars, i, "Source SHA-256") {
            let mut p = after;
            while p < n && chars[p] != '`' && chars[p] != '\n' {
                p += 1;
            }
            if p < n && chars[p] == '`' && p + 65 < n {
                let hex: String = chars[p + 1..p + 65].iter().collect();
                if hex.chars().all(|c| c.is_ascii_hexdigit()) && chars[p + 65] == '`' {
                    out.push(py::lower(&hex));
                    i = p + 66;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// Extraction candidate paths in a line:
/// explicit: (?<![\w./-])((?:[\w.-]+/)*[\w.-]+\.rs)\b
/// config:   ((?:[\w.-]+/)*[\w.-]+\.(?:rs|lean))\b
fn path_candidates(text: &str, explicit: bool) -> Vec<String> {
    let chars = chars_of(text);
    let n = chars.len();
    let seg_char = |c: char| is_word(c) || c == '.' || c == '-';
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        let prev_ok = if explicit {
            i == 0 || !(is_word(chars[i - 1]) || matches!(chars[i - 1], '.' | '/' | '-'))
        } else {
            true
        };
        if prev_ok && seg_char(chars[i]) {
            // Try every end position where the text ends with
            // .rs/.lean at a word boundary and the prefix is
            // segments of [\w.-]+ joined by single '/'. Regex
            // greediness prefers the longest segment run, so
            // take the longest valid end.
            let mut best: Option<usize> = None;
            let mut e = i;
            while e < n && (seg_char(chars[e]) || chars[e] == '/') {
                e += 1;
                let cand: String = chars[i..e].iter().collect();
                let ext_ok = if explicit {
                    cand.ends_with(".rs")
                } else {
                    cand.ends_with(".rs") || cand.ends_with(".lean")
                };
                if !ext_ok {
                    continue;
                }
                // \b after final char (word char): next non-word
                if e < n && is_word(chars[e]) {
                    continue;
                }
                // segment structure: no empty segment, and the
                // part before the extension is [\w.-]+ (the
                // extension dot belongs to the last segment,
                // whose [\w.-]+ part may itself contain dots).
                let segments: Vec<&str> = cand.split('/').collect();
                if segments.iter().any(|s| s.is_empty()) {
                    continue;
                }
                let last = segments.last().unwrap();
                let stem = last
                    .strip_suffix(".rs")
                    .or_else(|| last.strip_suffix(".lean"))
                    .unwrap_or("");
                if stem.is_empty() {
                    continue;
                }
                best = Some(e);
            }
            if let Some(e) = best {
                out.push(chars[i..e].iter().collect());
                i = e;
                continue;
            }
        }
        i += 1;
    }
    out
}

// ---------------- D5 clone candidates ----------------

pub(crate) struct LineEntry {
    pub id: String,
    pub path: String,
    pub line: i64,
    pub hash: String,
    pub tokens: Vec<String>,
    pub text: String,
    pub text_chars: i64,
    pub text_truncated: bool,
}

impl LineEntry {
    fn to_value(&self) -> Value {
        Value::Obj(vec![
            ("id".into(), Value::Str(self.id.clone())),
            ("path".into(), Value::Str(self.path.clone())),
            ("line".into(), Value::Int(self.line)),
            ("hash".into(), Value::Str(self.hash.clone())),
            (
                "tokens".into(),
                Value::List(self.tokens.iter().map(|t| Value::Str(t.clone())).collect()),
            ),
            ("text".into(), Value::Str(self.text.clone())),
            ("text_chars".into(), Value::Int(self.text_chars)),
            ("text_truncated".into(), Value::Bool(self.text_truncated)),
        ])
    }
}

/// _clone_candidates(lines_index, window=5, top)
fn clone_candidates(lines_index: &[LineEntry], window: usize, top: usize) -> Vec<Value> {
    let trivial: HashSet<&str> = [
        "}",
        "{",
        "};",
        ")",
        ");",
        "]",
        "],",
        "else {",
        "#[derive(Debug, Clone)]",
    ]
    .into_iter()
    .collect();
    // by_file insertion order = first appearance in lines_index.
    let mut file_order: Vec<String> = Vec::new();
    let mut by_file: HashMap<String, Vec<(i64, String)>> = HashMap::new();
    for entry in lines_index {
        // re.sub(r"\s+", " ", entry["text"].strip())
        let stripped = py_strip(&entry.text);
        let mut text = String::new();
        let mut in_ws = false;
        for c in stripped.chars() {
            if py_is_space(c) {
                if !in_ws {
                    text.push(' ');
                }
                in_ws = true;
            } else {
                text.push(c);
                in_ws = false;
            }
        }
        if !by_file.contains_key(&entry.path) {
            file_order.push(entry.path.clone());
        }
        by_file
            .entry(entry.path.clone())
            .or_default()
            .push((entry.line, text));
    }
    let mut group_order: Vec<Vec<String>> = Vec::new();
    let mut groups: HashMap<Vec<String>, Vec<String>> = HashMap::new();
    for path in &file_order {
        let rows = &by_file[path];
        let meaningful: Vec<&(i64, String)> = rows
            .iter()
            .filter(|(_, text)| !text.is_empty() && !text.starts_with("//"))
            .collect();
        if meaningful.len() < window {
            continue;
        }
        for start in 0..=(meaningful.len() - window) {
            let seq: Vec<String> = meaningful[start..start + window]
                .iter()
                .map(|(_, t)| t.clone())
                .collect();
            let strong = seq
                .iter()
                .filter(|t| !trivial.contains(t.as_str()) && char_len(t) >= 8)
                .count();
            if strong < window - 1 {
                continue;
            }
            if !groups.contains_key(&seq) {
                group_order.push(seq.clone());
            }
            groups
                .entry(seq)
                .or_default()
                .push(format!("{path}:{}", meaningful[start].0));
        }
    }
    let mut candidates: Vec<Value> = Vec::new();
    for seq in &group_order {
        let occurrences = &groups[seq];
        if occurrences.len() < 2 {
            continue;
        }
        candidates.push(Value::Obj(vec![
            ("text".into(), Value::Str(seq.join("\n"))),
            ("count".into(), Value::Int(occurrences.len() as i64)),
            ("window_lines".into(), Value::Int(window as i64)),
            ("example".into(), Value::Str(occurrences[0].clone())),
            (
                "examples".into(),
                Value::List(
                    occurrences[..5.min(occurrences.len())]
                        .iter()
                        .map(|s| Value::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "examples_shown".into(),
                Value::Int(5.min(occurrences.len()) as i64),
            ),
            (
                "examples_total".into(),
                Value::Int(occurrences.len() as i64),
            ),
            ("examples_cap".into(), Value::Int(5)),
            (
                "saved_lines".into(),
                Value::Int(((occurrences.len() - 1) * window) as i64),
            ),
        ]));
    }
    candidates.sort_by(|a, b| {
        let saved = |v: &Value| match v.get("saved_lines") {
            Some(Value::Int(i)) => *i,
            _ => 0,
        };
        saved(b)
            .cmp(&saved(a))
            .then_with(|| {
                a.get("example")
                    .and_then(|v| v.as_str())
                    .cmp(&b.get("example").and_then(|v| v.as_str()))
            })
            .then_with(|| {
                a.get("text")
                    .and_then(|v| v.as_str())
                    .cmp(&b.get("text").and_then(|v| v.as_str()))
            })
    });
    candidates.truncate(top);
    candidates
}

// ---------------- SCIP ----------------

const ROLE_DEFINITION: u64 = 0x1;
const ROLE_IMPORT: u64 = 0x2;

fn varint(buf: &[u8], pos: &mut usize) -> Result<u64, String> {
    let mut result: u128 = 0;
    let mut shift = 0;
    for _ in 0..10 {
        if *pos >= buf.len() {
            return Err("ValueError: truncated protobuf varint".into());
        }
        let byte = buf[*pos];
        *pos += 1;
        result |= ((byte & 0x7f) as u128) << shift;
        if byte & 0x80 == 0 {
            if result >= (1u128 << 64) {
                return Err("ValueError: protobuf varint exceeds 64 bits".into());
            }
            return Ok(result as u64);
        }
        shift += 7;
    }
    Err("ValueError: protobuf varint longer than 10 bytes".into())
}

enum FieldValue<'a> {
    Varint(u64),
    Bytes(&'a [u8]),
}

fn fields(buf: &[u8]) -> Result<Vec<(u64, u64, FieldValue<'_>)>, String> {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < buf.len() {
        let key = varint(buf, &mut pos)?;
        let (number, wire) = (key >> 3, key & 7);
        if number == 0 {
            return Err("ValueError: protobuf field number 0".into());
        }
        let value = match wire {
            0 => FieldValue::Varint(varint(buf, &mut pos)?),
            2 => {
                let length = varint(buf, &mut pos)? as usize;
                if pos + length > buf.len() {
                    return Err("ValueError: truncated protobuf length field".into());
                }
                let v = &buf[pos..pos + length];
                pos += length;
                FieldValue::Bytes(v)
            }
            5 => {
                if pos + 4 > buf.len() {
                    return Err("ValueError: truncated protobuf 32-bit field".into());
                }
                let v = &buf[pos..pos + 4];
                pos += 4;
                FieldValue::Bytes(v)
            }
            1 => {
                if pos + 8 > buf.len() {
                    return Err("ValueError: truncated protobuf 64-bit field".into());
                }
                let v = &buf[pos..pos + 8];
                pos += 8;
                FieldValue::Bytes(v)
            }
            _ => return Err(format!("ValueError: unsupported protobuf wire type {wire}")),
        };
        out.push((number, wire, value));
    }
    Ok(out)
}

fn packed_ints(buf: &[u8]) -> Result<Vec<u64>, String> {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < buf.len() {
        out.push(varint(buf, &mut pos)?);
    }
    Ok(out)
}

fn decode_strict_utf8(raw: &[u8]) -> Result<String, String> {
    String::from_utf8(raw.to_vec()).map_err(|e| {
        format!(
            "UnicodeDecodeError: 'utf-8' codec can't decode byte 0x{:02x} in position {}: invalid start byte",
            raw.get(e.utf8_error().valid_up_to()).copied().unwrap_or(0),
            e.utf8_error().valid_up_to()
        )
    })
}

pub(crate) struct ScipOccurrence {
    range: Vec<u64>,
    symbol: String,
    roles: u64,
}

pub(crate) struct ScipRelationship {
    symbol: String,
    is_implementation: bool,
    is_type_definition: bool,
}

pub(crate) struct ScipSymbolInfo {
    display_name: String,
    kind: u64,
    relationships: Vec<ScipRelationship>,
}

pub(crate) struct ScipDocument {
    path: String,
    occurrences: Vec<ScipOccurrence>,
    /// (symbol, info) in document order; dict assignment in
    /// Python keeps first-insertion position, last value.
    symbols: Vec<(String, ScipSymbolInfo)>,
}

/// parse_scip
pub(crate) fn parse_scip(data: &[u8]) -> Result<Vec<ScipDocument>, String> {
    let mut documents = Vec::new();
    for (number, wire, value) in fields(data)? {
        if number == 1 {
            if wire != 2 {
                return Err("ValueError: SCIP metadata field wire type".into());
            }
            let FieldValue::Bytes(bytes) = value else {
                unreachable!()
            };
            for (mnum, mwire, mval) in fields(bytes)? {
                if mnum == 2 {
                    if mwire != 2 {
                        return Err("ValueError: SCIP tool_info field wire type".into());
                    }
                    let FieldValue::Bytes(mbytes) = mval else {
                        unreachable!()
                    };
                    for (_tnum, twire, _tval) in fields(mbytes)? {
                        if twire != 2 {
                            return Err("ValueError: SCIP tool_info value wire type".into());
                        }
                    }
                }
            }
            continue;
        }
        if number != 2 {
            continue;
        }
        if wire != 2 {
            return Err("ValueError: SCIP documents field is not a message".into());
        }
        let FieldValue::Bytes(bytes) = value else {
            unreachable!()
        };
        let mut doc = ScipDocument {
            path: String::new(),
            occurrences: Vec::new(),
            symbols: Vec::new(),
        };
        for (fnum, fwire, fval) in fields(bytes)? {
            if matches!(fnum, 1..=3) && fwire != 2 {
                return Err("ValueError: SCIP document field wire type".into());
            }
            match fnum {
                1 => {
                    if let FieldValue::Bytes(b) = fval {
                        doc.path = decode_strict_utf8(b)?;
                    }
                }
                2 => {
                    let FieldValue::Bytes(b) = fval else { continue };
                    let mut occ = ScipOccurrence {
                        range: Vec::new(),
                        symbol: String::new(),
                        roles: 0,
                    };
                    for (onum, owire, oval) in fields(b)? {
                        if matches!(onum, 1 | 2) && owire != 2 {
                            return Err("ValueError: SCIP occurrence wire type".into());
                        }
                        if onum == 3 && owire != 0 {
                            return Err("ValueError: SCIP roles wire type".into());
                        }
                        match (onum, oval) {
                            (1, FieldValue::Bytes(ob)) => {
                                occ.range = packed_ints(ob)?;
                            }
                            (2, FieldValue::Bytes(ob)) => {
                                occ.symbol = decode_strict_utf8(ob)?;
                            }
                            (3, FieldValue::Varint(v)) => occ.roles = v,
                            _ => {}
                        }
                    }
                    if !occ.symbol.is_empty() {
                        doc.occurrences.push(occ);
                    }
                }
                3 => {
                    let FieldValue::Bytes(b) = fval else { continue };
                    let mut info = ScipSymbolInfo {
                        display_name: String::new(),
                        kind: 0,
                        relationships: Vec::new(),
                    };
                    let mut symbol = String::new();
                    for (snum, swire, sval) in fields(b)? {
                        if matches!(snum, 1 | 4 | 6 | 8) && swire != 2 {
                            return Err("ValueError: SCIP symbol wire type".into());
                        }
                        if snum == 5 && swire != 0 {
                            return Err("ValueError: SCIP symbol kind wire type".into());
                        }
                        match (snum, sval) {
                            (1, FieldValue::Bytes(sb)) => {
                                symbol = decode_strict_utf8(sb)?;
                            }
                            (4, FieldValue::Bytes(sb)) => {
                                let mut rel = ScipRelationship {
                                    symbol: String::new(),
                                    is_implementation: false,
                                    is_type_definition: false,
                                };
                                for (rnum, rwire, rval) in fields(sb)? {
                                    if rnum == 1 && rwire != 2 {
                                        return Err(
                                            "ValueError: SCIP relationship wire type".into()
                                        );
                                    }
                                    if matches!(rnum, 2..=5) && rwire != 0 {
                                        return Err(
                                            "ValueError: SCIP relationship flag wire type".into()
                                        );
                                    }
                                    match (rnum, rval) {
                                        (1, FieldValue::Bytes(rb)) => {
                                            rel.symbol = String::from_utf8_lossy(rb).into_owned();
                                        }
                                        (3, FieldValue::Varint(v)) => {
                                            rel.is_implementation = v != 0;
                                        }
                                        (4, FieldValue::Varint(v)) => {
                                            rel.is_type_definition = v != 0;
                                        }
                                        _ => {}
                                    }
                                }
                                info.relationships.push(rel);
                            }
                            (5, FieldValue::Varint(v)) => info.kind = v,
                            (6, FieldValue::Bytes(sb)) => {
                                info.display_name = String::from_utf8_lossy(sb).into_owned();
                            }
                            _ => {}
                        }
                    }
                    if !symbol.is_empty() {
                        if let Some(slot) = doc.symbols.iter_mut().find(|(s, _)| *s == symbol) {
                            slot.1 = info;
                        } else {
                            doc.symbols.push((symbol, info));
                        }
                    }
                }
                _ => {}
            }
        }
        documents.push(doc);
    }
    Ok(documents)
}

/// parse_scip_metadata
pub(crate) fn parse_scip_metadata(data: &[u8]) -> Result<Value, String> {
    for (number, wire, value) in fields(data)? {
        if number != 1 {
            continue;
        }
        if wire != 2 {
            return Err("ValueError: SCIP metadata field wire type".into());
        }
        let FieldValue::Bytes(bytes) = value else {
            unreachable!()
        };
        let mut tool_name = Value::Null;
        let mut tool_version = Value::Null;
        let mut tool_arguments: Vec<Value> = Vec::new();
        for (mnum, mwire, mval) in fields(bytes)? {
            if mnum != 2 {
                continue;
            }
            if mwire != 2 {
                return Err("ValueError: SCIP tool_info field wire type".into());
            }
            let FieldValue::Bytes(mbytes) = mval else {
                unreachable!()
            };
            for (tnum, twire, tval) in fields(mbytes)? {
                if twire != 2 {
                    return Err("ValueError: SCIP tool_info value wire type".into());
                }
                let FieldValue::Bytes(tb) = tval else {
                    unreachable!()
                };
                let text = String::from_utf8_lossy(tb).into_owned();
                match tnum {
                    1 => tool_name = Value::Str(text),
                    2 => tool_version = Value::Str(text),
                    3 => tool_arguments.push(Value::Str(text)),
                    _ => {}
                }
            }
        }
        return Ok(Value::Obj(vec![
            ("tool_name".into(), tool_name),
            ("tool_version".into(), tool_version),
            ("tool_arguments".into(), Value::List(tool_arguments)),
        ]));
    }
    Ok(Value::Obj(vec![
        ("tool_name".into(), Value::Null),
        ("tool_version".into(), Value::Null),
        ("tool_arguments".into(), Value::List(Vec::new())),
    ]))
}

// ---------------- gap signals / SCCs ----------------

/// _gap_signals(file_text, cap=25)
fn gap_signals(file_text: &[(String, String)], cap: usize) -> Value {
    let mut stripped: HashMap<String, String> = HashMap::new();
    let mut out: Vec<(String, Value)> = Vec::new();
    for (key_name, suffix) in [
        ("lean_sorry_admit", ".lean"),
        ("lean_axiom_decl", ".lean"),
        ("rust_unsafe", ".rs"),
    ] {
        let mut hits: Vec<Value> = Vec::new();
        let mut rels: Vec<&String> = file_text
            .iter()
            .map(|(rel, _)| rel)
            .filter(|rel| rel.ends_with(suffix))
            .collect();
        rels.sort();
        for rel in rels {
            if !stripped.contains_key(rel) {
                let text = &file_text.iter().find(|(r, _)| r == rel).unwrap().1;
                let clean = if suffix == ".rs" {
                    atlas_items::strip_rust(text)
                } else {
                    atlas_items::strip_lean(text)
                };
                stripped.insert(rel.clone(), clean);
            }
            let text = &stripped[rel];
            let matches = match key_name {
                "lean_sorry_admit" => lean_gap_search(text),
                "lean_axiom_decl" => lean_axiom_search(text),
                _ => rust_unsafe_search(text),
            };
            let text_chars = chars_of(text);
            for (start, matched_raw) in matches {
                let line_no = text_chars[..start].iter().filter(|c| **c == '\n').count() + 1;
                let matched = py_strip(&matched_raw).to_string();
                hits.push(Value::Obj(vec![
                    ("path".into(), Value::Str(rel.clone())),
                    ("line".into(), Value::Int(line_no as i64)),
                    ("match".into(), Value::Str(char_prefix(&matched, 40))),
                    ("match_chars".into(), Value::Int(char_len(&matched) as i64)),
                    (
                        "match_truncated".into(),
                        Value::Bool(char_len(&matched) > 40),
                    ),
                ]));
            }
        }
        let files: HashSet<&str> = hits
            .iter()
            .filter_map(|h| h.get("path").and_then(|v| v.as_str()))
            .collect();
        out.push((
            key_name.to_string(),
            Value::Obj(vec![
                ("count".into(), Value::Int(hits.len() as i64)),
                ("files".into(), Value::Int(files.len() as i64)),
                (
                    "examples".into(),
                    Value::List(hits[..cap.min(hits.len())].to_vec()),
                ),
                (
                    "examples_shown".into(),
                    Value::Int(cap.min(hits.len()) as i64),
                ),
                ("examples_total".into(), Value::Int(hits.len() as i64)),
                ("examples_cap".into(), Value::Int(cap as i64)),
                ("precision".into(), Value::Str("textual-signal".into())),
            ]),
        ));
    }
    Value::Obj(out)
}

/// _sccs: iterative Tarjan, deterministic order.
fn sccs(graph: &HashMap<String, HashSet<String>>) -> Vec<Vec<String>> {
    let mut index: HashMap<String, usize> = HashMap::new();
    let mut low: HashMap<String, usize> = HashMap::new();
    let mut on_stack: HashSet<String> = HashSet::new();
    let mut stack: Vec<String> = Vec::new();
    let mut result: Vec<Vec<String>> = Vec::new();
    let mut counter = 0usize;
    let mut roots: Vec<&String> = graph.keys().collect();
    roots.sort();
    for root in roots {
        if index.contains_key(root) {
            continue;
        }
        // work: (node, sorted neighbours, next neighbour pos)
        let neighbours = |node: &str| -> Vec<String> {
            let mut v: Vec<String> = graph
                .get(node)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            v.sort();
            v
        };
        let mut work: Vec<(String, Vec<String>, usize)> = vec![(root.clone(), neighbours(root), 0)];
        index.insert(root.clone(), counter);
        low.insert(root.clone(), counter);
        counter += 1;
        stack.push(root.clone());
        on_stack.insert(root.clone());
        while !work.is_empty() {
            let (node, nbrs, pos) = work.last().unwrap().clone();
            let mut descended = false;
            let mut p = pos;
            while p < nbrs.len() {
                let nxt = nbrs[p].clone();
                p += 1;
                if !index.contains_key(&nxt) {
                    index.insert(nxt.clone(), counter);
                    low.insert(nxt.clone(), counter);
                    counter += 1;
                    stack.push(nxt.clone());
                    on_stack.insert(nxt.clone());
                    work.last_mut().unwrap().2 = p;
                    work.push((nxt.clone(), neighbours(&nxt), 0));
                    descended = true;
                    break;
                } else if on_stack.contains(&nxt) {
                    let cand = index[&nxt];
                    let cur = low[&node];
                    low.insert(node.clone(), cur.min(cand));
                }
            }
            if descended {
                continue;
            }
            work.pop();
            if let Some((parent, _, _)) = work.last() {
                let parent = parent.clone();
                let cand = low[&node];
                let cur = low[&parent];
                low.insert(parent, cur.min(cand));
            }
            if low[&node] == index[&node] {
                let mut comp = Vec::new();
                loop {
                    let member = stack.pop().unwrap();
                    on_stack.remove(&member);
                    let done = member == node;
                    comp.push(member);
                    if done {
                        break;
                    }
                }
                if comp.len() > 1 || graph.get(&node).is_some_and(|s| s.contains(&node)) {
                    comp.sort();
                    result.push(comp);
                }
            }
        }
    }
    result
}

// ---------------- Value helpers ----------------

fn vstr<'a>(v: &'a Value, key: &str) -> Option<&'a str> {
    v.get(key).and_then(|x| x.as_str())
}

fn vint(v: &Value, key: &str) -> Option<i64> {
    match v.get(key) {
        Some(Value::Int(i)) => Some(*i),
        _ => None,
    }
}

fn obj_set(v: &mut Value, key: &str, val: Value) {
    if let Value::Obj(pairs) = v {
        if let Some(slot) = pairs.iter_mut().find(|(k, _)| k == key) {
            slot.1 = val;
        } else {
            pairs.push((key.to_string(), val));
        }
    }
}

fn str_list(items: &[String]) -> Value {
    Value::List(items.iter().map(|s| Value::Str(s.clone())).collect())
}

fn sorted_counter_value(counts: &HashMap<String, i64>) -> Value {
    let mut keys: Vec<&String> = counts.keys().collect();
    keys.sort();
    Value::Obj(
        keys.into_iter()
            .map(|k| (k.clone(), Value::Int(counts[k])))
            .collect(),
    )
}

// ---------------- extraction inference ----------------

const EXTRACTION_TOOLS: &[&str] = &["hax", "aeneas", "charon"];
const GENERIC_ITEM_NAMES: &[&str] = &[
    "main", "lib", "mod", "test", "tests", "new", "from", "into", "default", "clone", "fmt",
    "drop", "len", "is_empty", "get", "set", "run", "init", "check", "verify", "proof", "spec",
];

fn norm_item_name(name: &str) -> String {
    py::lower(name)
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .collect()
}

/// _declared_item_names: norm -> raw, insertion order.
fn declared_item_names(text: &str, lang: &str) -> Vec<(String, String)> {
    let clean = if lang == "rust" {
        atlas_items::strip_rust(text)
    } else {
        atlas_items::strip_lean(text)
    };
    let allowed: &[&str] = if lang == "rust" {
        &["fn", "struct", "enum", "trait", "type", "const", "static"]
    } else {
        &["def", "structure", "inductive"]
    };
    let mut names: Vec<(String, String)> = Vec::new();
    for line in py::splitlines(&clean) {
        let Some((kind, name)) = atlas_items::anchored_raw(lang, &line) else {
            continue;
        };
        if !allowed.contains(&kind.as_str()) {
            continue;
        }
        let raw = name.rsplit('.').next().unwrap_or("").to_string();
        let norm = norm_item_name(&raw);
        if char_len(&norm) >= 4
            && !GENERIC_ITEM_NAMES.contains(&py::lower(&raw).as_str())
            && !names.iter().any(|(n, _)| *n == norm)
        {
            names.push((norm, raw));
        }
    }
    names
}

fn extraction_fingerprints(text: &str) -> Vec<String> {
    let lines = py::splitlines(text);
    let head = py::lower(&lines[..160.min(lines.len())].join("\n"));
    let whole = py::lower(text);
    let mut found: Vec<String> = Vec::new();
    for tool in EXTRACTION_TOOLS {
        let markers = [
            format!("generated by {tool}"),
            format!("generated with {tool}"),
            format!("{tool}-generated"),
            format!("import {tool}"),
            format!("use {tool}"),
            format!("{tool}_lib"),
            format!("{tool}::"),
            format!("#[{tool}"),
            format!("@{tool}"),
        ];
        if markers
            .iter()
            .any(|m| head.contains(m.as_str()) || whole.contains(m.as_str()))
        {
            found.push(tool.to_string());
        }
    }
    found.sort();
    found.dedup();
    found
}

fn resolve_unique_path(candidate: &str, rels: &HashSet<String>) -> (Option<String>, Vec<String>) {
    let candidate = py_strip(candidate).trim_matches(|c| {
        matches!(
            c,
            '`' | '\'' | '"' | '.' | ',' | ';' | ':' | '(' | ')' | '[' | ']' | '{' | '}'
        )
    });
    if rels.contains(candidate) {
        return (Some(candidate.to_string()), Vec::new());
    }
    let suffix = format!("/{candidate}");
    let mut hits: Vec<String> = rels
        .iter()
        .filter(|rel| rel.ends_with(&suffix))
        .cloned()
        .collect();
    hits.sort();
    if hits.len() == 1 {
        (Some(hits[0].clone()), Vec::new())
    } else {
        (None, hits)
    }
}

fn toml_strings(value: &Raw, out: &mut Vec<String>) {
    match value {
        Raw::Str(s) => out.push(s.clone()),
        Raw::List(items) => {
            for item in items {
                toml_strings(item, out);
            }
        }
        Raw::Table(pairs) => {
            for (_, v) in pairs {
                toml_strings(v, out);
            }
        }
        _ => {}
    }
}

struct ExtractionResult {
    links: Vec<Value>,
    ambiguities: Vec<Value>,
    configs_seen: i64,
}

/// infer_extraction_links
fn infer_extraction_links(
    root: &Path,
    cfg: &Config,
    file_text: &[(String, String)],
    rust_rels: &HashSet<String>,
    lean_rels: &HashSet<String>,
    existing_pairs: &HashSet<(String, String)>,
) -> Result<ExtractionResult, String> {
    let mut result = ExtractionResult {
        links: Vec::new(),
        ambiguities: Vec::new(),
        configs_seen: 0,
    };
    if cfg.extraction_links == "off" {
        return Ok(result);
    }
    let text_of = |rel: &str| -> &str {
        file_text
            .iter()
            .find(|(r, _)| r == rel)
            .map(|(_, t)| t.as_str())
            .unwrap_or("")
    };
    // accepted: (rust, lean) -> link Value, insertion order.
    let mut accepted: Vec<((String, String), Value)> = Vec::new();
    let accept = |accepted: &mut Vec<((String, String), Value)>,
                  rust_rel: &str,
                  lean_rel: &str,
                  precision: &str,
                  evidence: &[String],
                  matched: &[String]| {
        if existing_pairs.contains(&(rust_rel.to_string(), lean_rel.to_string())) {
            return;
        }
        let key = (rust_rel.to_string(), lean_rel.to_string());
        if let Some((_, old)) = accepted.iter_mut().find(|(k, _)| *k == key) {
            if precision == "declared-text" {
                obj_set(old, "precision", Value::Str("declared-text".into()));
            }
            let mut ev: Vec<String> = old
                .get("evidence")
                .and_then(|v| v.as_list())
                .map(|l| {
                    l.iter()
                        .filter_map(|x| x.as_str().map(|s| s.to_string()))
                        .collect()
                })
                .unwrap_or_default();
            ev.extend(evidence.iter().cloned());
            ev.sort();
            ev.dedup();
            obj_set(old, "evidence", str_list(&ev));
            let mut mi: Vec<String> = old
                .get("matched_items")
                .and_then(|v| v.as_list())
                .map(|l| {
                    l.iter()
                        .filter_map(|x| x.as_str().map(|s| s.to_string()))
                        .collect()
                })
                .unwrap_or_default();
            mi.extend(matched.iter().cloned());
            mi.sort();
            mi.dedup();
            obj_set(old, "match_count", Value::Int(mi.len() as i64));
            obj_set(old, "matched_items", str_list(&mi));
        } else {
            let mut ev: Vec<String> = evidence.to_vec();
            ev.sort();
            ev.dedup();
            let mut mi: Vec<String> = matched.to_vec();
            mi.sort();
            mi.dedup();
            accepted.push((
                key,
                Value::Obj(vec![
                    ("rust".into(), Value::Str(rust_rel.to_string())),
                    ("lean".into(), Value::Str(lean_rel.to_string())),
                    ("precision".into(), Value::Str(precision.to_string())),
                    ("evidence".into(), str_list(&ev)),
                    ("matched_items".into(), str_list(&mi)),
                    ("match_count".into(), Value::Int(mi.len() as i64)),
                ]),
            ));
        }
    };

    // 1. Explicit generated-from/source path in Lean header.
    let mut lean_sorted: Vec<&String> = lean_rels.iter().collect();
    lean_sorted.sort();
    for lean_rel in &lean_sorted {
        let head_lines = py::splitlines(text_of(lean_rel));
        for raw_line in head_lines.iter().take(160) {
            let line = py::lower(raw_line);
            if ![
                "generated",
                "source",
                "extracted",
                "translated",
                "hax",
                "aeneas",
                "charon",
            ]
            .iter()
            .any(|w| line.contains(w))
            {
                continue;
            }
            if proof_negation_search(&line) {
                continue;
            }
            for candidate in path_candidates(raw_line, true) {
                let (resolved, ambiguous) = resolve_unique_path(&candidate, rust_rels);
                if let Some(resolved) = resolved {
                    accept(
                        &mut accepted,
                        &resolved,
                        lean_rel,
                        "declared-text",
                        &["explicit_source_path_in_lean_header".to_string()],
                        &[],
                    );
                } else if !ambiguous.is_empty() {
                    result.ambiguities.push(Value::Obj(vec![
                        (
                            "kind".into(),
                            Value::Str("explicit_source_path_ambiguous".into()),
                        ),
                        ("lean".into(), Value::Str((*lean_rel).clone())),
                        ("candidate".into(), Value::Str(candidate)),
                        ("rust_candidates".into(), str_list(&ambiguous)),
                        ("action".into(), Value::Str("no_edge_emitted".into())),
                    ]));
                }
            }
        }
    }

    // Extraction configs naming endpoints.
    let mut config_pairs: Vec<((String, String), Vec<String>)> = Vec::new();
    let config_files = glob_files_checked(
        root,
        &[
            "**/Charon.toml".into(),
            "**/charon.toml".into(),
            "**/hax.toml".into(),
            "**/.hax.toml".into(),
        ],
        cfg,
    )?;
    result.configs_seen = config_files.len() as i64;
    for (config_rel, config_path) in &config_files {
        let raw = read_bytes(config_path)?;
        let (config_text, config_lossy) = decode_lossy(&raw);
        if config_lossy > 0 {
            result.ambiguities.push(Value::Obj(vec![
                (
                    "kind".into(),
                    Value::Str("extraction_config_not_utf8".into()),
                ),
                ("config".into(), Value::Str(config_rel.clone())),
                ("action".into(), Value::Str("no_edge_emitted".into())),
            ]));
            continue;
        }
        let parsed = match parse_toml_raw(&config_text) {
            Ok(p) => p,
            Err(_) => {
                result.ambiguities.push(Value::Obj(vec![
                    (
                        "kind".into(),
                        Value::Str("extraction_config_unparseable".into()),
                    ),
                    ("config".into(), Value::Str(config_rel.clone())),
                    ("action".into(), Value::Str("no_edge_emitted".into())),
                ]));
                continue;
            }
        };
        let mut strings = Vec::new();
        toml_strings(&parsed, &mut strings);
        let mut rust_hits: HashSet<String> = HashSet::new();
        let mut lean_hits: HashSet<String> = HashSet::new();
        for value in &strings {
            for candidate in path_candidates(value, false) {
                let is_rust = candidate.ends_with(".rs");
                let rels = if is_rust { rust_rels } else { lean_rels };
                let (resolved, _) = resolve_unique_path(&candidate, rels);
                if let Some(resolved) = resolved {
                    if is_rust {
                        rust_hits.insert(resolved);
                    } else {
                        lean_hits.insert(resolved);
                    }
                }
            }
        }
        // Python iterates sets here; config_pairs order is then
        // sorted before use, and evidence lists per pair are
        // appended in config-file order. Sort hits for
        // determinism (declared; Python order is hash-based).
        let mut rust_hits: Vec<String> = rust_hits.into_iter().collect();
        let mut lean_hits: Vec<String> = lean_hits.into_iter().collect();
        rust_hits.sort();
        lean_hits.sort();
        for rust_rel in &rust_hits {
            for lean_rel in &lean_hits {
                let key = (rust_rel.clone(), lean_rel.clone());
                let evidence = format!("extraction_config:{config_rel}");
                if let Some((_, ev)) = config_pairs.iter_mut().find(|(k, _)| *k == key) {
                    ev.push(evidence);
                } else {
                    config_pairs.push((key, vec![evidence]));
                }
            }
        }
    }

    // Globally unique distinctive item names.
    let mut rust_sorted: Vec<&String> = rust_rels.iter().collect();
    rust_sorted.sort();
    let rust_items: HashMap<String, Vec<(String, String)>> = rust_sorted
        .iter()
        .map(|rel| ((*rel).clone(), declared_item_names(text_of(rel), "rust")))
        .collect();
    let lean_items: HashMap<String, Vec<(String, String)>> = lean_sorted
        .iter()
        .map(|rel| ((*rel).clone(), declared_item_names(text_of(rel), "lean")))
        .collect();
    let mut rust_name_files: HashMap<String, HashSet<String>> = HashMap::new();
    for rel in &rust_sorted {
        for (norm, _) in &rust_items[*rel] {
            rust_name_files
                .entry(norm.clone())
                .or_default()
                .insert((*rel).clone());
        }
    }
    let mut lean_name_files: HashMap<String, HashSet<String>> = HashMap::new();
    for rel in &lean_sorted {
        for (norm, _) in &lean_items[*rel] {
            lean_name_files
                .entry(norm.clone())
                .or_default()
                .insert((*rel).clone());
        }
    }
    let unique_rust: HashMap<String, HashMap<String, String>> = rust_items
        .iter()
        .map(|(rel, names)| {
            (
                rel.clone(),
                names
                    .iter()
                    .filter(|(n, _)| rust_name_files[n].len() == 1)
                    .map(|(n, raw)| (n.clone(), raw.clone()))
                    .collect(),
            )
        })
        .collect();

    let mut candidates: Vec<((String, String), Vec<String>)> = Vec::new();
    let mut norms: Vec<&String> = rust_name_files.keys().collect();
    norms.sort();
    for norm in norms {
        let rust_files = &rust_name_files[norm];
        let Some(lean_files) = lean_name_files.get(norm) else {
            continue;
        };
        if rust_files.len() == 1 && lean_files.len() == 1 {
            let key = (
                rust_files.iter().next().unwrap().clone(),
                lean_files.iter().next().unwrap().clone(),
            );
            if let Some((_, names)) = candidates.iter_mut().find(|(k, _)| *k == key) {
                names.push(norm.clone());
            } else {
                candidates.push((key, vec![norm.clone()]));
            }
        }
    }
    for (_, names) in candidates.iter_mut() {
        names.sort();
    }
    let candidate_map: HashMap<(String, String), Vec<String>> =
        candidates.iter().cloned().collect();

    // 2. Config naming both endpoints + >=2 unique matches.
    config_pairs.sort_by(|a, b| a.0.cmp(&b.0));
    for ((rust_rel, lean_rel), evidence) in &config_pairs {
        let matched = candidate_map
            .get(&(rust_rel.clone(), lean_rel.clone()))
            .cloned()
            .unwrap_or_default();
        if matched.len() >= 2 {
            let mut ev = evidence.clone();
            ev.push("unique_item_matches>=2".into());
            let raw_names: Vec<String> = matched
                .iter()
                .map(|n| unique_rust[rust_rel][n].clone())
                .collect();
            accept(
                &mut accepted,
                rust_rel,
                lean_rel,
                "approximate",
                &ev,
                &raw_names,
            );
        } else {
            result.ambiguities.push(Value::Obj(vec![
                (
                    "kind".into(),
                    Value::Str("extraction_config_without_item_support".into()),
                ),
                ("rust".into(), Value::Str(rust_rel.clone())),
                ("lean".into(), Value::Str(lean_rel.clone())),
                ("match_count".into(), Value::Int(matched.len() as i64)),
                ("action".into(), Value::Str("no_edge_emitted".into())),
            ]));
        }
    }

    // 3. Mutual unique best, >=3 matches, tool fingerprint.
    let mut by_lean: Vec<(String, Vec<(usize, String)>)> = Vec::new();
    let mut by_rust: Vec<(String, Vec<(usize, String)>)> = Vec::new();
    for ((rust_rel, lean_rel), matched) in &candidates {
        if matched.len() >= 3 {
            match by_lean.iter_mut().find(|(k, _)| k == lean_rel) {
                Some((_, rows)) => rows.push((matched.len(), rust_rel.clone())),
                None => by_lean.push((lean_rel.clone(), vec![(matched.len(), rust_rel.clone())])),
            }
            match by_rust.iter_mut().find(|(k, _)| k == rust_rel) {
                Some((_, rows)) => rows.push((matched.len(), lean_rel.clone())),
                None => by_rust.push((rust_rel.clone(), vec![(matched.len(), lean_rel.clone())])),
            }
        }
    }
    fn unique_best(rows: &[(usize, String)]) -> Option<String> {
        if rows.is_empty() {
            return None;
        }
        let mut rows: Vec<(usize, String)> = rows.to_vec();
        rows.sort_by(|a, b| b.cmp(a));
        if rows.len() > 1 && rows[0].0 == rows[1].0 {
            return None;
        }
        Some(rows[0].1.clone())
    }
    by_lean.sort_by(|a, b| a.0.cmp(&b.0));
    for (lean_rel, rows) in &by_lean {
        let Some(best_rust) = unique_best(rows) else {
            let mut rust_candidates: Vec<String> = rows.iter().map(|(_, r)| r.clone()).collect();
            rust_candidates.sort();
            result.ambiguities.push(Value::Obj(vec![
                ("kind".into(), Value::Str("item_match_tie_for_lean".into())),
                ("lean".into(), Value::Str(lean_rel.clone())),
                ("rust_candidates".into(), str_list(&rust_candidates)),
                (
                    "match_counts".into(),
                    Value::Obj(
                        rows.iter()
                            .map(|(n, r)| (r.clone(), Value::Int(*n as i64)))
                            .collect(),
                    ),
                ),
                ("action".into(), Value::Str("no_edge_emitted".into())),
            ]));
            continue;
        };
        let rust_rows = by_rust
            .iter()
            .find(|(k, _)| *k == best_rust)
            .map(|(_, rows)| rows.clone())
            .unwrap_or_default();
        if unique_best(&rust_rows).as_deref() != Some(lean_rel.as_str()) {
            result.ambiguities.push(Value::Obj(vec![
                (
                    "kind".into(),
                    Value::Str("item_match_not_mutual_best".into()),
                ),
                ("lean".into(), Value::Str(lean_rel.clone())),
                ("rust".into(), Value::Str(best_rust.clone())),
                ("action".into(), Value::Str("no_edge_emitted".into())),
            ]));
            continue;
        }
        let mut tools = extraction_fingerprints(text_of(&best_rust));
        tools.extend(extraction_fingerprints(text_of(lean_rel)));
        tools.sort();
        tools.dedup();
        let already = accepted
            .iter()
            .any(|(k, _)| k.0 == best_rust && k.1 == *lean_rel);
        if tools.is_empty() && !already {
            result.ambiguities.push(Value::Obj(vec![
                (
                    "kind".into(),
                    Value::Str("item_matches_without_tool_fingerprint".into()),
                ),
                ("lean".into(), Value::Str(lean_rel.clone())),
                ("rust".into(), Value::Str(best_rust.clone())),
                (
                    "match_count".into(),
                    Value::Int(candidate_map[&(best_rust.clone(), lean_rel.clone())].len() as i64),
                ),
                ("action".into(), Value::Str("no_edge_emitted".into())),
            ]));
            continue;
        }
        let matched = candidate_map[&(best_rust.clone(), lean_rel.clone())].clone();
        let mut evidence: Vec<String> = tools
            .iter()
            .map(|t| format!("tool_fingerprint:{t}"))
            .collect();
        evidence.push("unique_item_matches>=3".into());
        evidence.push("mutual_unique_best".into());
        let raw_names: Vec<String> = matched
            .iter()
            .map(|n| unique_rust[&best_rust][n].clone())
            .collect();
        accept(
            &mut accepted,
            &best_rust,
            lean_rel,
            "approximate",
            &evidence,
            &raw_names,
        );
    }

    // Raw overlap failing global uniqueness.
    for lean_rel in &lean_sorted {
        if accepted.iter().any(|(k, _)| k.1 == **lean_rel) {
            continue;
        }
        let mut raw_by_rust: Vec<(String, HashSet<String>)> = Vec::new();
        for (norm, _) in &lean_items[*lean_rel] {
            if let Some(rust_files) = rust_name_files.get(norm) {
                for rust_rel in rust_files {
                    match raw_by_rust.iter_mut().find(|(k, _)| k == rust_rel) {
                        Some((_, set)) => {
                            set.insert(norm.clone());
                        }
                        None => raw_by_rust
                            .push((rust_rel.clone(), [norm.clone()].into_iter().collect())),
                    }
                }
            }
        }
        raw_by_rust.sort_by(|a, b| a.0.cmp(&b.0));
        let raw_rows: Vec<(String, Vec<String>)> = raw_by_rust
            .into_iter()
            .filter(|(_, raw)| raw.len() >= 3)
            .map(|(r, raw)| {
                let mut v: Vec<String> = raw.into_iter().collect();
                v.sort();
                (r, v)
            })
            .collect();
        let has_by_lean = by_lean
            .iter()
            .any(|(k, rows)| k == *lean_rel && !rows.is_empty());
        if !raw_rows.is_empty() && !has_by_lean {
            result.ambiguities.push(Value::Obj(vec![
                (
                    "kind".into(),
                    Value::Str("item_names_not_globally_unique".into()),
                ),
                ("lean".into(), Value::Str((*lean_rel).clone())),
                (
                    "rust_candidates".into(),
                    str_list(&raw_rows.iter().map(|(r, _)| r.clone()).collect::<Vec<_>>()),
                ),
                (
                    "raw_match_counts".into(),
                    Value::Obj(
                        raw_rows
                            .iter()
                            .map(|(r, raw)| (r.clone(), Value::Int(raw.len() as i64)))
                            .collect(),
                    ),
                ),
                ("action".into(), Value::Str("no_edge_emitted".into())),
            ]));
        }
    }

    accepted.sort_by(|a, b| a.0.cmp(&b.0));
    result.links = accepted.into_iter().map(|(_, v)| v).collect();
    Ok(result)
}

// ---------------- security audit ----------------

/// load_audit_baseline
pub fn load_audit_baseline(path: &Path) -> Result<HashMap<String, String>, String> {
    let display = py_path_str(&path.to_string_lossy());
    let text = read_text(path).map_err(|e| {
        // Python wraps OSError only; UnicodeDecodeError from
        // read_text propagates unwrapped there too.
        if e.starts_with("UnicodeDecodeError") {
            e
        } else {
            format!("ValueError: audit baseline not readable: {display}: {e}")
        }
    })?;
    let data = json::parse(&text).map_err(|e| {
        format!(
            "ValueError: audit baseline is not valid JSON: {display}: {}",
            e.0
        )
    })?;
    if let Some(obj) = data.as_obj() {
        if obj.iter().any(|(k, _)| k == "files") {
            let schema = data.get("schema").cloned().unwrap_or(Value::Int(1));
            if schema != Value::Int(1) {
                return Err("ValueError: audit baseline schema must be 1".into());
            }
        }
    }
    let files = match data.as_obj() {
        Some(_) => data.get("files").cloned().unwrap_or_else(|| data.clone()),
        None => Value::Null,
    };
    let Some(pairs) = files.as_obj() else {
        return Err("ValueError: audit baseline must map paths to SHA-256 hashes".into());
    };
    let mut out = HashMap::new();
    for (k, v) in pairs {
        let ok = v
            .as_str()
            .is_some_and(|s| s.len() == 64 && s.chars().all(|c| c.is_ascii_hexdigit()))
            && !k.is_empty()
            && !k.starts_with('/')
            && !k.split('/').any(|p| p == "..");
        if !ok {
            return Err("ValueError: audit baseline must map paths to SHA-256 hashes".into());
        }
        out.insert(k.clone(), py::lower(v.as_str().unwrap()));
    }
    Ok(out)
}

/// audit_baseline_document
pub fn audit_baseline_document(data: &Value) -> Value {
    let mut files: Vec<(String, Value)> = Vec::new();
    if let Some(nodes) = data.get("nodes").and_then(|v| v.as_list()) {
        for n in nodes {
            if vstr(n, "kind") == Some("file") {
                if let Some(sha) = n.get("sha256") {
                    if sha.truthy() {
                        files.push((vstr(n, "path").unwrap_or_default().to_string(), sha.clone()));
                    }
                }
            }
        }
    }
    Value::Obj(vec![
        ("schema".into(), Value::Int(1)),
        ("files".into(), Value::Obj(files)),
    ])
}

fn linked_rust_lean_pairs(node_list: &[Value], edges: &[Value]) -> HashSet<(String, String)> {
    let by_id: HashMap<&str, &Value> = node_list
        .iter()
        .filter_map(|n| vstr(n, "id").map(|id| (id, n)))
        .collect();
    let mut pairs: HashSet<(String, String)> = HashSet::new();
    let mut card_segment: HashMap<String, String> = HashMap::new();
    let mut card_lean: HashMap<String, Vec<String>> = HashMap::new();
    for edge in edges {
        if vstr(edge, "dimension") != Some("D4_proof") {
            continue;
        }
        let src = vstr(edge, "src").and_then(|id| by_id.get(id)).copied();
        let dst = vstr(edge, "dst").and_then(|id| by_id.get(id)).copied();
        let (src_lang, dst_lang) = (
            src.and_then(|n| vstr(n, "lang")),
            dst.and_then(|n| vstr(n, "lang")),
        );
        // Stem name-links are approximate coincidence, not proof
        // coverage (next32): they form no linked pair here.
        if src_lang == Some("rust")
            && dst_lang == Some("lean")
            && vstr(edge, "type") != Some("stem_proof_link")
        {
            pairs.insert((
                vstr(src.unwrap(), "path").unwrap_or_default().to_string(),
                vstr(dst.unwrap(), "path").unwrap_or_default().to_string(),
            ));
        } else if vstr(edge, "type") == Some("certifies_segment") {
            if let (Some(s), Some(d)) = (src, dst) {
                card_segment.insert(
                    vstr(s, "path").unwrap_or_default().to_string(),
                    vstr(d, "path").unwrap_or_default().to_string(),
                );
            }
        } else if vstr(edge, "type") == Some("proof_card_links") {
            if let (Some(s), Some(d)) = (src, dst) {
                card_lean
                    .entry(vstr(s, "path").unwrap_or_default().to_string())
                    .or_default()
                    .push(vstr(d, "path").unwrap_or_default().to_string());
            }
        }
    }
    for (card, segment) in &card_segment {
        if let Some(leans) = card_lean.get(card) {
            for lean_rel in leans {
                pairs.insert((segment.clone(), lean_rel.clone()));
            }
        }
    }
    pairs
}

/// build_security_audit
fn build_security_audit(
    node_list: &[Value],
    edges: &[Value],
    gap: &Value,
    card_records: &[Value],
    baseline: Option<&HashMap<String, String>>,
) -> Value {
    let by_path: HashMap<&str, &Value> = node_list
        .iter()
        .filter(|n| vstr(n, "kind") == Some("file"))
        .filter_map(|n| vstr(n, "path").map(|p| (p, n)))
        .collect();
    let rust_files: Vec<&Value> = node_list
        .iter()
        .filter(|n| vstr(n, "kind") == Some("file") && vstr(n, "lang") == Some("rust"))
        .collect();
    let lean_files: Vec<&Value> = node_list
        .iter()
        .filter(|n| vstr(n, "kind") == Some("file") && vstr(n, "lang") == Some("lean"))
        .collect();

    let mut drifted: Vec<Value> = Vec::new();
    let mut matched_cards = 0i64;
    let mut unchecked_cards: Vec<String> = Vec::new();
    for record in card_records {
        let segment = vstr(record, "segment");
        let recorded = vstr(record, "recorded_source_sha256");
        let card = vstr(record, "card").unwrap_or_default().to_string();
        match (segment, recorded) {
            (Some(segment), Some(recorded)) if by_path.contains_key(segment) => {
                let current = by_path[segment].get("sha256").cloned();
                if current.as_ref().and_then(|v| v.as_str()) == Some(recorded) {
                    matched_cards += 1;
                } else {
                    drifted.push(Value::Obj(vec![
                        ("card".into(), Value::Str(card)),
                        ("segment".into(), Value::Str(segment.to_string())),
                        (
                            "recorded_source_sha256".into(),
                            Value::Str(recorded.to_string()),
                        ),
                        (
                            "current_source_sha256".into(),
                            current.unwrap_or(Value::Null),
                        ),
                        (
                            "lean_files".into(),
                            record
                                .get("lean_files")
                                .cloned()
                                .unwrap_or(Value::List(Vec::new())),
                        ),
                        (
                            "meaning".into(),
                            Value::Str("source changed since card classification; proof correspondence must be re-read, not assumed stale or valid".into()),
                        ),
                    ]));
                }
            }
            _ => unchecked_cards.push(card),
        }
    }

    let signal = |key_name: &str, denominator_files: i64, denominator_lines: i64| -> Value {
        let raw = gap.get(key_name).cloned().unwrap_or(Value::Obj(Vec::new()));
        let count = vint(&raw, "count").unwrap_or(0);
        let examples = raw
            .get("examples")
            .cloned()
            .unwrap_or(Value::List(Vec::new()));
        let examples_len = examples.as_list().map(|l| l.len()).unwrap_or(0);
        Value::Obj(vec![
            ("count".into(), Value::Int(count)),
            ("files".into(), Value::Int(vint(&raw, "files").unwrap_or(0))),
            ("denominator_files".into(), Value::Int(denominator_files)),
            ("denominator_lines".into(), Value::Int(denominator_lines)),
            (
                "per_1000_lines".into(),
                if denominator_lines != 0 {
                    Value::Float(py_round(
                        1000.0 * count as f64 / denominator_lines as f64,
                        6,
                    ))
                } else {
                    Value::Null
                },
            ),
            ("examples_capped".into(), examples),
            ("examples_capped_at".into(), Value::Int(examples_len as i64)),
            ("examples_shown".into(), Value::Int(examples_len as i64)),
            ("examples_total".into(), Value::Int(count)),
            (
                "examples_cap".into(),
                Value::Int(vint(&raw, "examples_cap").unwrap_or(25)),
            ),
            ("precision".into(), Value::Str("textual-signal".into())),
            (
                "claim".into(),
                Value::Str("review surface only; not a vulnerability".into()),
            ),
        ])
    };
    let rust_lines: i64 = rust_files
        .iter()
        .map(|n| vint(n, "lines").unwrap_or(0))
        .sum();
    let lean_lines: i64 = lean_files
        .iter()
        .map(|n| vint(n, "lines").unwrap_or(0))
        .sum();
    let signals = Value::Obj(vec![
        (
            "rust_unsafe".into(),
            signal("rust_unsafe", rust_files.len() as i64, rust_lines),
        ),
        (
            "lean_sorry_admit".into(),
            signal("lean_sorry_admit", lean_files.len() as i64, lean_lines),
        ),
        (
            "lean_axiom_decl".into(),
            signal("lean_axiom_decl", lean_files.len() as i64, lean_lines),
        ),
    ]);

    let pairs = linked_rust_lean_pairs(node_list, edges);
    let baseline_report = match baseline {
        None => Value::Obj(vec![
            ("status".into(), Value::Str("not_declared".into())),
            (
                "meaning".into(),
                Value::Str("no hash baseline declared; card-hash drift above is the only drift measurement".into()),
            ),
        ]),
        Some(baseline) => {
            let current: HashMap<String, String> = by_path
                .iter()
                .filter_map(|(path, n)| {
                    n.get("sha256")
                        .and_then(|v| v.as_str())
                        .filter(|s| !s.is_empty())
                        .map(|s| (path.to_string(), s.to_string()))
                })
                .collect();
            let mut changed: Vec<String> = current
                .iter()
                .filter(|(p, sha)| baseline.get(*p).is_some_and(|b| b != *sha))
                .map(|(p, _)| p.clone())
                .collect();
            changed.sort();
            let mut added: Vec<String> = current
                .keys()
                .filter(|p| !baseline.contains_key(*p))
                .cloned()
                .collect();
            added.sort();
            let mut removed: Vec<String> = baseline
                .keys()
                .filter(|p| !current.contains_key(*p))
                .cloned()
                .collect();
            removed.sort();
            let unchanged: Vec<String> = current
                .iter()
                .filter(|(p, sha)| baseline.get(*p) == Some(*sha))
                .map(|(p, _)| p.clone())
                .collect();
            let changed_set: HashSet<&String> = changed.iter().collect();
            let unchanged_set: HashSet<&String> = unchanged.iter().collect();
            let mut sorted_pairs: Vec<&(String, String)> = pairs.iter().collect();
            sorted_pairs.sort();
            let pair_list = |keep: &dyn Fn(&String, &String) -> bool| -> Value {
                Value::List(
                    sorted_pairs
                        .iter()
                        .filter(|(r, l)| keep(r, l))
                        .map(|(r, l)| {
                            Value::Obj(vec![
                                ("rust".into(), Value::Str(r.clone())),
                                ("lean".into(), Value::Str(l.clone())),
                            ])
                        })
                        .collect(),
                )
            };
            Value::Obj(vec![
                ("status".into(), Value::Str("declared".into())),
                ("baseline_files".into(), Value::Int(baseline.len() as i64)),
                ("current_files".into(), Value::Int(current.len() as i64)),
                ("changed".into(), str_list(&changed)),
                ("added".into(), str_list(&added)),
                ("removed".into(), str_list(&removed)),
                ("unchanged_count".into(), Value::Int(unchanged.len() as i64)),
                ("linked_pairs".into(), Value::Int(pairs.len() as i64)),
                (
                    "code_changed_proof_unchanged".into(),
                    pair_list(&|r, l| {
                        changed_set.contains(r) && unchanged_set.contains(l)
                    }),
                ),
                (
                    "proof_changed_code_unchanged".into(),
                    pair_list(&|r, l| {
                        changed_set.contains(l) && unchanged_set.contains(r)
                    }),
                ),
                (
                    "both_changed".into(),
                    pair_list(&|r, l| {
                        changed_set.contains(r) && changed_set.contains(l)
                    }),
                ),
                (
                    "meaning".into(),
                    Value::Str("hash comparison only; a changed file with an unchanged linked proof is a re-verification candidate, not proof of invalidity".into()),
                ),
            ])
        }
    };

    Value::Obj(vec![
        (
            "label".into(),
            Value::Str("measured textual signals and hash drift; not a vulnerability audit".into()),
        ),
        (
            "denominators".into(),
            Value::Obj(vec![
                ("rust_files".into(), Value::Int(rust_files.len() as i64)),
                ("rust_lines".into(), Value::Int(rust_lines)),
                ("lean_files".into(), Value::Int(lean_files.len() as i64)),
                ("lean_lines".into(), Value::Int(lean_lines)),
                ("proof_cards".into(), Value::Int(card_records.len() as i64)),
                (
                    "linked_rust_lean_pairs".into(),
                    Value::Int(pairs.len() as i64),
                ),
            ]),
        ),
        ("signals".into(), signals),
        (
            "proof_card_drift".into(),
            Value::Obj(vec![
                (
                    "cards_checked".into(),
                    Value::Int(matched_cards + drifted.len() as i64),
                ),
                ("matched".into(), Value::Int(matched_cards)),
                ("drifted_count".into(), Value::Int(drifted.len() as i64)),
                ("drifted".into(), Value::List(drifted)),
                ("unchecked_cards".into(), str_list(&unchecked_cards)),
                (
                    "unchecked_count".into(),
                    Value::Int(unchecked_cards.len() as i64),
                ),
            ]),
        ),
        ("baseline".into(), baseline_report),
    ])
}

// ---------------- suggestions ----------------

const SUGGESTION_GATES: &[&str] = &[
    "human_or_model_review_of_evidence",
    "lean_build_no_sorryAx_where_lean_claimed",
    "rust_tests_and_equivalence_where_code_claimed",
    "fuzz_or_property_tests_where_edge_cases_claimed",
    "proof_map_and_organization_gates_where_cards_claimed",
];

fn build_suggestions(
    deviation: &Value,
    security_audit: &Value,
    compression_candidates: &[Value],
    cap: usize,
) -> Vec<Value> {
    let mut suggestions: Vec<Value> = Vec::new();
    let mut add = |kind: &str, target: &str, rationale: &str, evidence: Value| {
        suggestions.push(Value::Obj(vec![
            ("kind".into(), Value::Str(kind.to_string())),
            ("target".into(), Value::Str(target.to_string())),
            ("status".into(), Value::Str("unproven_suggestion".into())),
            ("claimed_as_proven".into(), Value::Bool(false)),
            ("rationale".into(), Value::Str(rationale.to_string())),
            ("evidence".into(), evidence),
            (
                "acceptance_gates".into(),
                str_list(
                    &SUGGESTION_GATES
                        .iter()
                        .map(|s| s.to_string())
                        .collect::<Vec<_>>(),
                ),
            ),
        ]));
    };
    let str_items = |v: Option<&Value>| -> Vec<String> {
        v.and_then(|x| x.as_list())
            .map(|l| {
                l.iter()
                    .filter_map(|x| x.as_str().map(|s| s.to_string()))
                    .collect()
            })
            .unwrap_or_default()
    };
    for path in str_items(deviation.get("rust_files_without_proof_card")) {
        add(
            "propose_proof_card",
            &path,
            "Rust file has no certifying proof card in scope; draft one only after reading the segment and naming its correspondence level and gap honestly.",
            Value::Obj(vec![("rust_file".into(), Value::Str(path.clone()))]),
        );
    }
    for path in str_items(deviation.get("lean_files_without_proof_link")) {
        add(
            "propose_declared_proof_link_review",
            &path,
            "Lean file has no proof link in scope; declare a pair only from extraction/card evidence, never from name resemblance alone.",
            Value::Obj(vec![("lean_file".into(), Value::Str(path.clone()))]),
        );
    }
    if let Some(drifted) = security_audit
        .get("proof_card_drift")
        .and_then(|d| d.get("drifted"))
        .and_then(|d| d.as_list())
    {
        for drift in drifted {
            add(
                "reverify_drifted_proof_card",
                vstr(drift, "segment").unwrap_or_default(),
                "Recorded source hash differs from current source; re-read segment and proof before renewing the card.",
                Value::Obj(vec![
                    (
                        "card".into(),
                        drift.get("card").cloned().unwrap_or(Value::Null),
                    ),
                    (
                        "lean_files".into(),
                        drift.get("lean_files").cloned().unwrap_or(Value::Null),
                    ),
                ]),
            );
        }
    }
    if let Some(pairs) = security_audit
        .get("baseline")
        .and_then(|b| b.get("code_changed_proof_unchanged"))
        .and_then(|p| p.as_list())
    {
        for pair in pairs {
            add(
                "reverify_changed_code_unchanged_proof",
                vstr(pair, "rust").unwrap_or_default(),
                "Rust hash changed since baseline while linked Lean hash did not; re-run extraction/proof gates.",
                pair.clone(),
            );
        }
    }
    for (key_name, kind, rationale) in [
        (
            "rust_unsafe",
            "propose_unsafe_boundary_fuzz_cases",
            "Unsafe review surface: propose boundary/property/fuzz cases for the exact unsafe blocks; count alone does not show a bug.",
        ),
        (
            "lean_sorry_admit",
            "propose_sorry_closure_review",
            "Unfinished-proof signal: propose closing, removing, or explicitly scoping each sorry/admit; context decides whether it is shipped proof or snapshot.",
        ),
        (
            "lean_axiom_decl",
            "propose_axiom_inventory_review",
            "Declared-assumption signal: propose an axiom inventory with scope and justification for each declaration.",
        ),
    ] {
        let signal = security_audit
            .get("signals")
            .and_then(|s| s.get(key_name))
            .cloned()
            .unwrap_or(Value::Obj(Vec::new()));
        let mut files: Vec<String> = signal
            .get("examples_capped")
            .and_then(|e| e.as_list())
            .map(|l| {
                l.iter()
                    .filter_map(|e| vstr(e, "path").map(|s| s.to_string()))
                    .collect()
            })
            .unwrap_or_default();
        files.sort();
        files.dedup();
        for path in files {
            add(
                kind,
                &path,
                rationale,
                Value::Obj(vec![
                    ("signal".into(), Value::Str(key_name.to_string())),
                    (
                        "total_count".into(),
                        signal.get("count").cloned().unwrap_or(Value::Null),
                    ),
                    (
                        "total_files".into(),
                        signal.get("files").cloned().unwrap_or(Value::Null),
                    ),
                    (
                        "denominator_files".into(),
                        signal
                            .get("denominator_files")
                            .cloned()
                            .unwrap_or(Value::Null),
                    ),
                ]),
            );
        }
    }
    for candidate in compression_candidates.iter().take(10) {
        add(
            "propose_gated_compression_review",
            vstr(candidate, "example").unwrap_or_default(),
            "Repeated block is a compression candidate only; accept a refactor only through impact, tests, equivalence/fuzz, and Lean spec preservation where a semantic model exists.",
            Value::Obj(vec![
                (
                    "count".into(),
                    candidate.get("count").cloned().unwrap_or(Value::Null),
                ),
                (
                    "saved_lines_upper_bound".into(),
                    candidate
                        .get("saved_lines")
                        .cloned()
                        .unwrap_or(Value::Null),
                ),
                (
                    "examples".into(),
                    candidate
                        .get("examples")
                        .cloned()
                        .unwrap_or(Value::List(Vec::new())),
                ),
            ]),
        );
    }
    let priority = |kind: &str| match kind {
        "reverify_drifted_proof_card" => 0,
        "reverify_changed_code_unchanged_proof" => 1,
        "propose_proof_card" => 2,
        "propose_declared_proof_link_review" => 3,
        _ => 4,
    };
    suggestions.sort_by(|a, b| {
        let (ka, kb) = (
            vstr(a, "kind").unwrap_or_default(),
            vstr(b, "kind").unwrap_or_default(),
        );
        priority(ka)
            .cmp(&priority(kb))
            .then_with(|| ka.cmp(kb))
            .then_with(|| {
                vstr(a, "target")
                    .unwrap_or_default()
                    .cmp(vstr(b, "target").unwrap_or_default())
            })
    });
    suggestions.truncate(cap);
    suggestions
}

// ---------------- fuzz plan ----------------

const FUZZ_HARNESS_TOKENS: &[&str] = &["proptest", "adversarial", "fuzz", "property"];
const FUZZ_EXCLUDED_TOKENS: &[&str] = &["seed_grinding", "k6d"];
const FUZZ_GATES: &[&str] = &[
    "explicit_run_opt_in",
    "allowlisted_cargo_test_harness_only",
    "no_shell_hard_timeout",
    "result_linked_to_target_and_proof_signals",
    "bounded_pass_is_not_proof",
    "failure_requires_triage_before_any_claim",
];

fn fuzz_harnesses(node_list: &[Value], file_text: &[(String, String)]) -> Vec<Value> {
    let mut harnesses = Vec::new();
    for node in node_list {
        if vstr(node, "kind") != Some("file") || vstr(node, "lang") != Some("rust") {
            continue;
        }
        let path = vstr(node, "path").unwrap_or_default();
        if !path.split('/').any(|p| p == "tests") || !path.ends_with(".rs") {
            continue;
        }
        let stem = stem_str(path);
        if FUZZ_EXCLUDED_TOKENS.iter().any(|tok| stem.contains(tok)) {
            continue;
        }
        let text = file_text
            .iter()
            .find(|(r, _)| r == path)
            .map(|(_, t)| t.as_str())
            .unwrap_or("");
        if !FUZZ_HARNESS_TOKENS.iter().any(|tok| stem.contains(tok)) && !text.contains("proptest!")
        {
            continue;
        }
        let crate_name = vstr(node, "crate").unwrap_or_default();
        if crate_name.is_empty() {
            continue;
        }
        harnesses.push(Value::Obj(vec![
            ("path".into(), Value::Str(path.to_string())),
            ("crate".into(), Value::Str(crate_name.to_string())),
            ("test_target".into(), Value::Str(stem.clone())),
            (
                "command".into(),
                str_list(&[
                    "cargo".into(),
                    "test".into(),
                    "-p".into(),
                    crate_name.to_string(),
                    "--test".into(),
                    stem,
                    "--locked".into(),
                ]),
            ),
            (
                "precision".into(),
                Value::Str("discovered-existing-harness".into()),
            ),
        ]));
    }
    harnesses.sort_by(|a, b| {
        vstr(a, "path")
            .unwrap_or_default()
            .cmp(vstr(b, "path").unwrap_or_default())
    });
    harnesses
}

fn stem_tokens(path: &str) -> HashSet<String> {
    // {t for t in re.split(r"[^a-z0-9]+", stem.lower()) if t}
    let lower = py::lower(&stem_str(path));
    lower
        .split(|c: char| !(c.is_ascii_lowercase() || c.is_ascii_digit()))
        .filter(|t| !t.is_empty())
        .map(|t| t.to_string())
        .collect()
}

fn harness_overlap(path: &str, harness: &Value) -> usize {
    let stem = stem_tokens(path);
    let harness_tokens: HashSet<String> =
        py::lower(vstr(harness, "test_target").unwrap_or_default())
            .split(|c: char| !(c.is_ascii_lowercase() || c.is_ascii_digit()))
            .filter(|t| !t.is_empty())
            .map(|t| t.to_string())
            .collect();
    stem.intersection(&harness_tokens)
        .filter(|t| !FUZZ_HARNESS_TOKENS.contains(&t.as_str()))
        .count()
}

fn harness_for<'a>(path: &str, crate_name: &str, harnesses: &'a [Value]) -> Option<&'a Value> {
    let mut best: Option<&Value> = None;
    let mut best_key: Option<(bool, usize, String)> = None;
    for harness in harnesses {
        let overlap = harness_overlap(path, harness);
        if overlap == 0 {
            continue;
        }
        let key = (
            vstr(harness, "crate") == Some(crate_name),
            overlap,
            vstr(harness, "path").unwrap_or_default().to_string(),
        );
        if best_key.as_ref().is_none_or(|bk| key > *bk) {
            best_key = Some(key);
            best = Some(harness);
        }
    }
    best
}

/// build_fuzz_plan(nodes, edges, deviation, security_audit,
/// card_records, file_text, cap=50)
fn build_fuzz_plan(
    node_list: &[Value],
    edges: &[Value],
    deviation: &Value,
    security_audit: &Value,
    card_records: &[Value],
    file_text: &[(String, String)],
    cap: usize,
) -> Result<Value, String> {
    let rust_files: Vec<&Value> = node_list
        .iter()
        .filter(|n| {
            vstr(n, "kind") == Some("file")
                && vstr(n, "lang") == Some("rust")
                && !format!("/{}", vstr(n, "path").unwrap_or_default()).contains("/tests/")
        })
        .collect();
    let harnesses = fuzz_harnesses(node_list, file_text);
    let pairs = linked_rust_lean_pairs(node_list, edges);
    let mut sorted_pairs: Vec<&(String, String)> = pairs.iter().collect();
    sorted_pairs.sort();
    let mut lean_by_rust: HashMap<String, Vec<String>> = HashMap::new();
    for (rust_rel, lean_rel) in sorted_pairs {
        lean_by_rust
            .entry(rust_rel.clone())
            .or_default()
            .push(lean_rel.clone());
    }
    let mut card_by_segment: HashMap<String, &Value> = HashMap::new();
    for record in card_records {
        if let Some(segment) = vstr(record, "segment") {
            if !segment.is_empty() {
                card_by_segment.insert(segment.to_string(), record);
            }
        }
    }
    let drifted: HashMap<String, &Value> = security_audit
        .get("proof_card_drift")
        .and_then(|d| d.get("drifted"))
        .and_then(|d| d.as_list())
        .map(|l| {
            l.iter()
                .filter_map(|d| vstr(d, "segment").map(|s| (s.to_string(), d)))
                .collect()
        })
        .unwrap_or_default();
    let changed_unchanged: HashSet<String> = security_audit
        .get("baseline")
        .and_then(|b| b.get("code_changed_proof_unchanged"))
        .and_then(|p| p.as_list())
        .map(|l| {
            l.iter()
                .filter_map(|p| vstr(p, "rust").map(|s| s.to_string()))
                .collect()
        })
        .unwrap_or_default();
    let signal_paths = |key_name: &str| -> HashMap<String, i64> {
        let mut counts: HashMap<String, i64> = HashMap::new();
        if let Some(examples) = security_audit
            .get("signals")
            .and_then(|s| s.get(key_name))
            .and_then(|s| s.get("examples_capped"))
            .and_then(|e| e.as_list())
        {
            for e in examples {
                if let Some(p) = vstr(e, "path") {
                    *counts.entry(p.to_string()).or_default() += 1;
                }
            }
        }
        counts
    };
    let unsafe_by_path = signal_paths("rust_unsafe");
    let sorry_by_path = signal_paths("lean_sorry_admit");
    let axiom_by_path = signal_paths("lean_axiom_decl");
    let uncarded: HashSet<String> = deviation
        .get("rust_files_without_proof_card")
        .and_then(|v| v.as_list())
        .map(|l| {
            l.iter()
                .filter_map(|x| x.as_str().map(|s| s.to_string()))
                .collect()
        })
        .unwrap_or_default();
    let partial = Value::Obj(vec![
        ("nodes".into(), Value::List(node_list.to_vec())),
        ("edges".into(), Value::List(edges.to_vec())),
    ]);
    let index = impact_index(&partial, None)?;

    let mut targets: Vec<Value> = Vec::new();
    for node in &rust_files {
        let path = vstr(node, "path").unwrap_or_default().to_string();
        let rows = impact_with_index(&index, &path, 2)?;
        let rows = rows.as_list().unwrap_or(&[]);
        let mut impact_files: Vec<String> = rows
            .iter()
            .filter(|r| vstr(r, "kind") == Some("file") && vint(r, "depth").unwrap_or(0) > 0)
            .filter_map(|r| vstr(r, "path").map(|s| s.to_string()))
            .collect();
        impact_files.sort();
        impact_files.dedup();
        let mut impact_files_depth1: Vec<String> = rows
            .iter()
            .filter(|r| vstr(r, "kind") == Some("file") && vint(r, "depth") == Some(1))
            .filter_map(|r| vstr(r, "path").map(|s| s.to_string()))
            .collect();
        impact_files_depth1.sort();
        impact_files_depth1.dedup();
        let mut impact_cards: Vec<String> = rows
            .iter()
            .filter(|r| vstr(r, "kind") == Some("proof_card"))
            .filter_map(|r| vstr(r, "path").map(|s| s.to_string()))
            .collect();
        impact_cards.sort();
        impact_cards.dedup();
        let linked_lean = lean_by_rust.get(&path).cloned().unwrap_or_default();
        let record = card_by_segment.get(&path).copied();
        let mut proof_signals: Vec<Value> = Vec::new();
        if let Some(drift) = drifted.get(&path) {
            proof_signals.push(Value::Obj(vec![
                ("kind".into(), Value::Str("proof_card_hash_drift".into())),
                (
                    "card".into(),
                    drift.get("card").cloned().unwrap_or(Value::Null),
                ),
                (
                    "lean_files".into(),
                    drift.get("lean_files").cloned().unwrap_or(Value::Null),
                ),
                (
                    "meaning".into(),
                    Value::Str("source changed since card classification; correspondence must be re-read, not assumed broken or valid".into()),
                ),
            ]));
        }
        if changed_unchanged.contains(&path) {
            proof_signals.push(Value::Obj(vec![
                (
                    "kind".into(),
                    Value::Str("code_changed_proof_unchanged".into()),
                ),
                ("lean_files".into(), str_list(&linked_lean)),
                (
                    "meaning".into(),
                    Value::Str(
                        "re-verification candidate from hash baseline; not proof of invalidity"
                            .into(),
                    ),
                ),
            ]));
        }
        for lean_rel in &linked_lean {
            if sorry_by_path.get(lean_rel).copied().unwrap_or(0) > 0 {
                proof_signals.push(Value::Obj(vec![
                    (
                        "kind".into(),
                        Value::Str("linked_lean_sorry_admit_signal".into()),
                    ),
                    ("lean_file".into(), Value::Str(lean_rel.clone())),
                    (
                        "examples_capped_count".into(),
                        Value::Int(sorry_by_path[lean_rel]),
                    ),
                    (
                        "meaning".into(),
                        Value::Str("unfinished-proof textual signal in linked Lean; context decides shipped proof vs snapshot".into()),
                    ),
                ]));
            }
            if axiom_by_path.get(lean_rel).copied().unwrap_or(0) > 0 {
                proof_signals.push(Value::Obj(vec![
                    (
                        "kind".into(),
                        Value::Str("linked_lean_axiom_signal".into()),
                    ),
                    ("lean_file".into(), Value::Str(lean_rel.clone())),
                    (
                        "examples_capped_count".into(),
                        Value::Int(axiom_by_path[lean_rel]),
                    ),
                    (
                        "meaning".into(),
                        Value::Str("declared-assumption textual signal; scope must be inventoried, an axiom is not automatically a flaw".into()),
                    ),
                ]));
            }
        }
        if uncarded.contains(&path) {
            proof_signals.push(Value::Obj(vec![
                ("kind".into(), Value::Str("no_proof_card_in_scope".into())),
                (
                    "meaning".into(),
                    Value::Str("coverage gap: no certifying card names this segment's correspondence level or gap".into()),
                ),
            ]));
        } else if let Some(record) = record {
            if !matches!(record.get("recorded_source_sha256"), Some(v) if v.truthy()) {
                proof_signals.push(Value::Obj(vec![
                    (
                        "kind".into(),
                        Value::Str("proof_card_unchecked_no_source_hash".into()),
                    ),
                    (
                        "card".into(),
                        record.get("card").cloned().unwrap_or(Value::Null),
                    ),
                    (
                        "meaning".into(),
                        Value::Str("card exists but drift cannot be checked without a recorded source hash".into()),
                    ),
                ]));
            }
        }
        if linked_lean.is_empty() {
            proof_signals.push(Value::Obj(vec![
                ("kind".into(), Value::Str("no_linked_lean_file".into())),
                (
                    "meaning".into(),
                    Value::Str(
                        "coverage gap: no declared/stem/inferred Lean link for this segment".into(),
                    ),
                ),
            ]));
        }
        let unsafe_count = unsafe_by_path.get(&path).copied().unwrap_or(0);
        let text_lower = py::lower(
            file_text
                .iter()
                .find(|(r, _)| *r == path)
                .map(|(_, t)| t.as_str())
                .unwrap_or(""),
        );
        let input_tokens: Vec<String> = [
            "parse",
            "decode",
            "from_json",
            "answer",
            "prompt",
            "input",
            "custom",
            "noise",
            "distort",
            "read_",
        ]
        .iter()
        .filter(|tok| text_lower.contains(**tok))
        .map(|s| s.to_string())
        .collect();
        let crate_name = vstr(node, "crate").unwrap_or_default();
        let harness = harness_for(&path, crate_name, &harnesses);
        let overlap = harness.map(|h| harness_overlap(&path, h)).unwrap_or(0);
        let surface_penalty: i64 = if format!("/{path}").contains("/examples/") {
            -15
        } else if matches!(stem_str(&path).as_str(), "main" | "lib") {
            -10
        } else {
            0
        };
        let proof_weakness: i64 = proof_signals
            .iter()
            .map(|s| match vstr(s, "kind").unwrap_or_default() {
                "proof_card_hash_drift" => 35,
                "code_changed_proof_unchanged" => 30,
                "linked_lean_sorry_admit_signal" => 30,
                "linked_lean_axiom_signal" => 15,
                "no_proof_card_in_scope" => 20,
                "proof_card_unchecked_no_source_hash" => 10,
                "no_linked_lean_file" => 5,
                _ => 0,
            })
            .sum();
        let impact_component = (24).min(py_round_int(
            5.0 * (impact_files_depth1.len() as f64).ln_1p()
                + 2.0 * (impact_files.len() as f64).ln_1p()
                + 2.0 * (impact_cards.len() as f64).ln_1p(),
        ));
        let code_risk = (30).min(15 * unsafe_count)
            + (10).min((vint(node, "lines").unwrap_or(0) as f64).ln_1p() as i64);
        let components: Vec<(&str, i64)> = vec![
            ("impact", impact_component),
            ("code_risk", code_risk),
            ("input_surface", (15).min(3 * input_tokens.len() as i64)),
            ("harness_relevance", if overlap > 0 { 10 } else { 0 }),
            ("surface_penalty", surface_penalty),
            ("proof_weakness", proof_weakness),
        ];
        let priority_score: i64 = components.iter().map(|(_, v)| v).sum();
        let mut reasons: Vec<String> = Vec::new();
        if !impact_files.is_empty() || !impact_cards.is_empty() {
            reasons.push(format!(
                "impact depth2 reaches {} files and {} proof cards",
                impact_files.len(),
                impact_cards.len()
            ));
        }
        if unsafe_count > 0 {
            reasons.push(format!(
                "{unsafe_count} unsafe textual signal(s) (examples capped; review surface, not a bug)"
            ));
        }
        reasons.extend(
            proof_signals
                .iter()
                .filter_map(|s| vstr(s, "kind").map(|k| k.to_string())),
        );
        if harness.is_none() {
            reasons
                .push("no existing property/adversarial harness discovered for this target".into());
        }
        targets.push(Value::Obj(vec![
            ("target".into(), Value::Str(path.clone())),
            ("crate".into(), Value::Str(crate_name.to_string())),
            (
                "status".into(),
                Value::Str("guarded_fuzz_target_unproven".into()),
            ),
            ("claimed_as_proven".into(), Value::Bool(false)),
            ("priority_score".into(), Value::Int(priority_score)),
            (
                "score_components".into(),
                Value::Obj(
                    components
                        .iter()
                        .map(|(k, v)| (k.to_string(), Value::Int(*v)))
                        .collect(),
                ),
            ),
            ("reasons".into(), str_list(&reasons)),
            ("impact_files_depth1".into(), str_list(&impact_files_depth1)),
            ("impact_files_depth2".into(), str_list(&impact_files)),
            ("input_surface_tokens".into(), str_list(&input_tokens)),
            ("impact_proof_cards".into(), str_list(&impact_cards)),
            ("linked_lean_files".into(), str_list(&linked_lean)),
            (
                "proof_card".into(),
                record
                    .and_then(|r| r.get("card").cloned())
                    .unwrap_or(Value::Null),
            ),
            ("proof_weakness_signals".into(), Value::List(proof_signals)),
            (
                "unsafe_signal_examples_capped".into(),
                Value::Int(unsafe_count),
            ),
            ("harness".into(), harness.cloned().unwrap_or(Value::Null)),
            ("runnable".into(), Value::Bool(harness.is_some())),
            (
                "acceptance_gates".into(),
                str_list(&FUZZ_GATES.iter().map(|s| s.to_string()).collect::<Vec<_>>()),
            ),
        ]));
    }
    targets.sort_by(|a, b| {
        vint(b, "priority_score")
            .unwrap_or(0)
            .cmp(&vint(a, "priority_score").unwrap_or(0))
            .then_with(|| {
                vstr(a, "target")
                    .unwrap_or_default()
                    .cmp(vstr(b, "target").unwrap_or_default())
            })
    });
    let targets_total = targets.len();
    targets.truncate(cap);
    Ok(Value::Obj(vec![
        (
            "label".into(),
            Value::Str("guarded fuzz/property target plan; ranked triage proposal, not proof coverage and not a bug probability".into()),
        ),
        (
            "denominator_rust_files".into(),
            Value::Int(rust_files.len() as i64),
        ),
        ("harnesses_discovered".into(), Value::List(harnesses)),
        ("targets".into(), Value::List(targets)),
        ("targets_total".into(), Value::Int(targets_total as i64)),
        ("cap".into(), Value::Int(cap as i64)),
        (
            "execution".into(),
            Value::Str("not_run_by_default; --run-fuzz executes only allowlisted discovered cargo-test harnesses".into()),
        ),
        (
            "limits".into(),
            str_list(&[
                "score is a declared triage ordering, not measured bug probability".into(),
                "unsafe/sorry/axiom are textual signals with capped examples; context decides meaning".into(),
                "drift/coverage signals do not prove a theorem false".into(),
                "a bounded passing run finds no counterexample in that run; it is not a proof".into(),
                "targets without a discovered harness are proposals only and are never executed by invention".into(),
            ]),
        ),
    ]))
}

// ---------------- deviation / validate ----------------

fn relative_score(deviation: i64) -> f64 {
    10.0 / (10.0 + deviation as f64)
}

/// deviation_report
fn deviation_report(
    node_list: &[Value],
    edges: &[Value],
    crate_deps: &[(String, String, String)],
    cfg: &Config,
    gap: &Value,
) -> Result<Value, String> {
    let declared_order = &cfg.crate_order;
    let unique: HashSet<&String> = declared_order.iter().collect();
    if unique.len() != declared_order.len() {
        return Err("ValueError: crate_order entries must be unique".into());
    }
    let order: HashMap<&str, usize> = declared_order
        .iter()
        .enumerate()
        .map(|(i, c)| (c.as_str(), i))
        .collect();
    let mut shipped: Vec<(String, String)> = Vec::new();
    for (c, d, kind) in crate_deps {
        if matches!(
            kind.as_str(),
            "normal" | "build" | "target:normal" | "target:build"
        ) && !shipped.contains(&(c.clone(), d.clone()))
        {
            shipped.push((c.clone(), d.clone()));
        }
    }
    let violations: Vec<Value> = shipped
        .iter()
        .filter(|(c, d)| {
            order.contains_key(c.as_str())
                && order.contains_key(d.as_str())
                && order[d.as_str()] >= order[c.as_str()]
        })
        .map(|(c, d)| {
            Value::Obj(vec![
                ("crate".into(), Value::Str(c.clone())),
                ("depends_on".into(), Value::Str(d.clone())),
            ])
        })
        .collect();
    let mut graph: HashMap<String, HashSet<String>> = HashMap::new();
    for (c, d) in &shipped {
        graph.entry(c.clone()).or_default().insert(d.clone());
        graph.entry(d.clone()).or_default();
    }
    let certified: HashSet<&str> = edges
        .iter()
        .filter(|e| vstr(e, "type") == Some("certifies_segment"))
        .filter_map(|e| vstr(e, "dst"))
        .collect();
    let mut uncertified: Vec<String> = node_list
        .iter()
        .filter(|n| {
            vstr(n, "kind") == Some("file")
                && vstr(n, "lang") == Some("rust")
                && !certified.contains(vstr(n, "id").unwrap_or_default())
        })
        .filter_map(|n| vstr(n, "path").map(|s| s.to_string()))
        .collect();
    uncertified.sort();
    // Default off unless configured: a stray proof/*.md note must
    // not invent a card requirement for every Rust file (next32).
    let require_cards = cfg.require_proof_cards.unwrap_or(false);
    let lean_linked: HashSet<&str> = edges
        .iter()
        .filter(|e| {
            vstr(e, "dimension") == Some("D4_proof")
                && matches!(
                    vstr(e, "type"),
                    // stem_proof_link is a name coincidence labelled
                    // approximate: it stays an edge but never counts
                    // as proof coverage (next32).
                    Some("proof_card_links" | "declared_proof_link" | "extraction_link_inferred")
                )
        })
        .filter_map(|e| vstr(e, "dst"))
        .collect();
    let mut lean_unlinked: Vec<String> = node_list
        .iter()
        .filter(|n| {
            vstr(n, "kind") == Some("file")
                && vstr(n, "lang") == Some("lean")
                && !lean_linked.contains(vstr(n, "id").unwrap_or_default())
        })
        .filter_map(|n| vstr(n, "path").map(|s| s.to_string()))
        .collect();
    lean_unlinked.sort();
    let cycles = sccs(&graph);
    let deviation_count = violations.len() as i64
        + cycles.len() as i64
        + if require_cards {
            uncertified.len() as i64
        } else {
            0
        };
    Ok(Value::Obj(vec![
        ("declared_crate_order".into(), str_list(declared_order)),
        ("proof_cards_required".into(), Value::Bool(require_cards)),
        (
            "lean_files_without_proof_link".into(),
            str_list(&lean_unlinked),
        ),
        ("gap_signals".into(), gap.clone()),
        ("layering_violations".into(), Value::List(violations)),
        (
            "crate_dependency_cycles".into(),
            Value::List(cycles.iter().map(|c| str_list(c)).collect()),
        ),
        (
            "rust_files_without_proof_card".into(),
            str_list(&uncertified),
        ),
        ("deviation_count".into(), Value::Int(deviation_count)),
        (
            "relative_score".into(),
            Value::Float(py_round(relative_score(deviation_count), 6)),
        ),
    ]))
}

/// validate_graph
pub fn validate_graph(data: &Value) -> Result<Value, String> {
    let mut violations: Vec<String> = Vec::new();
    if data.as_obj().is_none() {
        return Err("ValueError: validate_graph: data is not a dict".into());
    }
    let nodes: Vec<Value> = match data.get("nodes") {
        Some(Value::List(l)) => l.clone(),
        _ => {
            violations.push("nodes is not a list".into());
            Vec::new()
        }
    };
    let edges: Vec<Value> = match data.get("edges") {
        Some(Value::List(l)) => l.clone(),
        _ => {
            violations.push("edges is not a list".into());
            Vec::new()
        }
    };
    let mut node_ids: HashSet<String> = HashSet::new();
    for node in &nodes {
        if node.as_obj().is_none() {
            violations.push(format!("node is not a dict: {node:?}"));
            continue;
        }
        let node_id = vstr(node, "id");
        let well_formed = node_id.is_some_and(|id| {
            let Some((kind, hex)) = id.split_once(':') else {
                return false;
            };
            !kind.is_empty()
                && kind.chars().all(|c| c.is_ascii_alphabetic() || c == '_')
                && hex.len() == 16
                && hex
                    .chars()
                    .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
        });
        if !well_formed {
            violations.push(format!(
                "malformed node id: {}",
                node_id.map(py::repr_str).unwrap_or_else(|| "None".into())
            ));
            continue;
        }
        let node_id = node_id.unwrap().to_string();
        if node_ids.contains(&node_id) {
            violations.push(format!("duplicate node id: {node_id}"));
        }
        node_ids.insert(node_id.clone());
        for field in ["kind", "name", "path"] {
            if vstr(node, field).is_none() {
                violations.push(format!("node {node_id}: {field} is not a string"));
            }
        }
    }
    for edge in &edges {
        if edge.as_obj().is_none() {
            violations.push(format!("edge is not a dict: {edge:?}"));
            continue;
        }
        for end in ["src", "dst"] {
            let v = vstr(edge, end);
            if !v.is_some_and(|id| node_ids.contains(id)) {
                violations.push(format!(
                    "dangling edge {end}={} type={}",
                    v.map(py::repr_str).unwrap_or_else(|| "None".into()),
                    vstr(edge, "type")
                        .map(py::repr_str)
                        .unwrap_or_else(|| "None".into())
                ));
            }
        }
        if !DIMENSIONS
            .iter()
            .any(|(k, _)| Some(*k) == vstr(edge, "dimension"))
        {
            violations.push(format!(
                "unknown dimension: {}",
                vstr(edge, "dimension")
                    .map(py::repr_str)
                    .unwrap_or_else(|| "None".into())
            ));
        }
        if !matches!(
            vstr(edge, "precision"),
            Some("compiler" | "exact" | "declared-text" | "approximate")
        ) {
            violations.push(format!(
                "unknown precision: {}",
                vstr(edge, "precision")
                    .map(py::repr_str)
                    .unwrap_or_else(|| "None".into())
            ));
        }
        if vstr(edge, "type").is_none_or(|t| t.is_empty()) {
            violations.push(format!("edge type missing: {edge:?}"));
        }
        if let Some(count) = edge.get("count") {
            let ok = matches!(count, Value::Int(i) if *i >= 1);
            if !ok {
                violations.push(format!("edge count not a positive integer: {count:?}"));
            }
        }
    }
    if let Some(stats) = data.get("stats") {
        if stats.as_obj().is_some() {
            if let Some(n) = stats.get("nodes") {
                if *n != Value::Int(nodes.len() as i64) {
                    violations.push(format!("stats.nodes {n:?} != {}", nodes.len()));
                }
            }
            if let Some(n) = stats.get("edges") {
                if *n != Value::Int(edges.len() as i64) {
                    violations.push(format!("stats.edges {n:?} != {}", edges.len()));
                }
            }
            for (key_name, field) in [
                ("edges_by_dimension", "dimension"),
                ("edges_by_precision", "precision"),
            ] {
                if let Some(expected) = stats.get(key_name) {
                    let mut counts: HashMap<String, i64> = HashMap::new();
                    for e in &edges {
                        if e.as_obj().is_some() {
                            let k = vstr(e, field).unwrap_or_default().to_string();
                            *counts.entry(k).or_default() += 1;
                        }
                    }
                    if *expected != sorted_counter_value(&counts) {
                        violations.push(format!("stats.{key_name} does not reconcile"));
                    }
                }
            }
        }
    }
    if let Some(deviation) = data.get("deviation") {
        if deviation.as_obj().is_some() {
            if let Some(count) = deviation.get("deviation_count") {
                let len_of = |k: &str| {
                    deviation
                        .get(k)
                        .and_then(|v| v.as_list())
                        .map(|l| l.len() as i64)
                        .unwrap_or(0)
                };
                let expected = len_of("layering_violations")
                    + len_of("crate_dependency_cycles")
                    + if deviation
                        .get("proof_cards_required")
                        .is_some_and(|v| v.truthy())
                    {
                        len_of("rust_files_without_proof_card")
                    } else {
                        0
                    };
                if *count != Value::Int(expected) {
                    violations.push(format!(
                        "deviation_count {count:?} != declared parts {expected}"
                    ));
                }
            }
        }
    }
    if let Some(suggestions) = data.get("suggestions_unproven").and_then(|v| v.as_list()) {
        for suggestion in suggestions {
            let ok = suggestion.as_obj().is_some()
                && vstr(suggestion, "status") == Some("unproven_suggestion")
                && suggestion.get("claimed_as_proven") == Some(&Value::Bool(false));
            if !ok {
                violations.push(format!("suggestion not labelled unproven: {suggestion:?}"));
            }
        }
    }
    if !violations.is_empty() {
        return Err(format!(
            "ValueError: code-atlas graph invariant violations ({}): {}",
            violations.len(),
            violations[..20.min(violations.len())].join("; ")
        ));
    }
    Ok(Value::Obj(vec![
        ("nodes".into(), Value::Int(nodes.len() as i64)),
        ("edges".into(), Value::Int(edges.len() as i64)),
        ("node_ids_unique".into(), Value::Int(node_ids.len() as i64)),
        ("violations".into(), Value::Int(0)),
    ]))
}

/// premise_stats(root, cfg): {} if unconfigured, else the
/// checker summary (atlas_premise port; see module note).
fn premise_stats(root: &Path, cfg: &Config) -> Result<Value, String> {
    if cfg.premise_registry.is_empty() {
        return Ok(Value::Obj(Vec::new()));
    }
    let registry_path = if Path::new(&cfg.premise_registry).is_absolute() {
        PathBuf::from(&cfg.premise_registry)
    } else {
        root.join(&cfg.premise_registry)
    };
    if !registry_path.is_file() {
        return Err(format!(
            "ValueError: code-atlas: declared premise registry not found: {}",
            cfg.premise_registry
        ));
    }
    let text = read_text(&registry_path)?;
    let data = json::parse(&text).map_err(|e| format!("json.decoder.JSONDecodeError: {}", e.0))?;
    let proot = resolve_lexical(&root.join(&cfg.premise_root));
    Ok(crate::atlas_premise::check_registry_summary(&data, &proot))
}

// ---------------- build ----------------

struct NodeStore {
    list: Vec<Value>,
    pos: HashMap<String, usize>,
}

impl NodeStore {
    fn new() -> Self {
        NodeStore {
            list: Vec::new(),
            pos: HashMap::new(),
        }
    }
    fn set(&mut self, node: Value) {
        let id = vstr(&node, "id").unwrap_or_default().to_string();
        if let Some(&p) = self.pos.get(&id) {
            self.list[p] = node;
        } else {
            self.pos.insert(id, self.list.len());
            self.list.push(node);
        }
    }
    fn setdefault(&mut self, node: Value) {
        let id = vstr(&node, "id").unwrap_or_default().to_string();
        if !self.pos.contains_key(&id) {
            self.pos.insert(id, self.list.len());
            self.list.push(node);
        }
    }
    fn contains(&self, id: &str) -> bool {
        self.pos.contains_key(id)
    }
    fn get(&self, id: &str) -> Option<&Value> {
        self.pos.get(id).map(|&p| &self.list[p])
    }
}

fn add_edge(
    edges: &mut Vec<Value>,
    src: &str,
    dst: &str,
    dimension: &str,
    kind: &str,
    precision: &str,
    extra: Vec<(&str, Value)>,
) {
    let mut pairs = vec![
        ("src".to_string(), Value::Str(src.to_string())),
        ("dst".to_string(), Value::Str(dst.to_string())),
        ("dimension".to_string(), Value::Str(dimension.to_string())),
        ("type".to_string(), Value::Str(kind.to_string())),
        ("precision".to_string(), Value::Str(precision.to_string())),
    ];
    for (k, v) in extra {
        pairs.push((k.to_string(), v));
    }
    edges.push(Value::Obj(pairs));
}

/// build(root, scip_path, config): the multidimensional graph
/// as a JSON-ready Value. config: None, dict Value, or path
/// string Value (Python load_config contract).
pub fn build(
    root: &Path,
    scip_path: Option<&str>,
    config: Option<&Value>,
) -> Result<Value, String> {
    let root_str = root.to_string_lossy().into_owned();
    if !root.is_dir() {
        return Err(format!(
            "ValueError: code-atlas: root is not an existing directory: {}",
            py_path_str(&root_str)
        ));
    }
    if let Some(scip) = scip_path {
        if !Path::new(scip).is_file() {
            return Err(format!(
                "ValueError: code-atlas: declared SCIP index not found: {scip}"
            ));
        }
    }
    let cfg = load_config(root, config)?;
    let mut nodes = NodeStore::new();
    let mut edges: Vec<Value> = Vec::new();
    let mut lines_index: Vec<LineEntry> = Vec::new();
    let mut lossy_utf8: Vec<(String, i64)> = Vec::new();
    let rust_files = glob_files_checked(root, &cfg.rust, &cfg)?;
    let lean_files = glob_files_checked(root, &cfg.lean, &cfg)?;
    let manifest_idx = manifest_index(root, &cfg)?;
    let mut item_index: HashMap<(String, Vec<String>, String), Vec<String>> = HashMap::new();
    let mut extraction_misses: Vec<Value> = Vec::new();
    let rust_rels: HashSet<String> = rust_files.iter().map(|(r, _)| r.clone()).collect();
    let mut file_text: Vec<(String, String)> = Vec::new();
    // Token ids repeat millions of times on a large tree;
    // cache locally instead of paying nid() key clones per hit.
    let mut token_ids: HashMap<String, String> = HashMap::new();

    for (lang, files) in [("rust", &rust_files), ("lean", &lean_files)] {
        for (rel, path) in files {
            let raw = read_bytes(path)?;
            let (text, lossy) = decode_lossy(&raw);
            if lossy > 0 {
                lossy_utf8.push((rel.clone(), lossy));
            }
            file_text.push((rel.clone(), text.clone()));
            let lines = py::splitlines(&text);
            let clean_text = if lang == "rust" {
                atlas_items::strip_rust(&text)
            } else {
                atlas_items::strip_lean(&text)
            };
            let clean_lines = py::splitlines(&clean_text);
            let fid = nid("file", rel)?;
            let crate_name = if lang == "rust" {
                crate_for_rel(rel, &manifest_idx)
            } else {
                "lean".to_string()
            };
            nodes.set(Value::Obj(vec![
                ("id".into(), Value::Str(fid.clone())),
                ("kind".into(), Value::Str("file".into())),
                ("lang".into(), Value::Str(lang.to_string())),
                ("name".into(), Value::Str(name_str(rel))),
                ("path".into(), Value::Str(rel.clone())),
                ("crate".into(), Value::Str(crate_name.clone())),
                ("lines".into(), Value::Int(lines.len() as i64)),
                ("bytes".into(), Value::Int(raw.len() as i64)),
                ("utf8_lossy_replacements".into(), Value::Int(lossy)),
                ("sha256".into(), Value::Str(sha256_hex(&raw))),
            ]));
            for (idx, line) in lines.iter().enumerate() {
                let i = idx + 1;
                let mut tokens = Vec::new();
                for tok in token_findall(line) {
                    if let Some(id) = token_ids.get(&tok) {
                        tokens.push(id.clone());
                    } else {
                        let id = nid("tok", &tok)?;
                        token_ids.insert(tok, id.clone());
                        tokens.push(id);
                    }
                }
                lines_index.push(LineEntry {
                    id: nid("line", &key(&[rel, &i.to_string(), line]))?,
                    path: rel.clone(),
                    line: i as i64,
                    hash: sha256_hex(line.as_bytes())[..16].to_string(),
                    tokens,
                    text: char_prefix(line, 240),
                    text_chars: char_len(line) as i64,
                    text_truncated: char_len(line) > 240,
                });
                let clean = clean_lines.get(idx).map(|s| s.as_str()).unwrap_or("");
                let found_items = atlas_items::items_match(lang, clean);
                if found_items.is_empty()
                    && atlas_items::decl_keyword_search(lang, clean)
                    && atlas_items::decl_like(lang, clean)
                {
                    let stripped = py_strip(line);
                    extraction_misses.push(Value::Obj(vec![
                        ("path".into(), Value::Str(rel.clone())),
                        ("line".into(), Value::Int(i as i64)),
                        ("text".into(), Value::Str(char_prefix(stripped, 160))),
                        ("text_chars".into(), Value::Int(char_len(stripped) as i64)),
                        (
                            "text_truncated".into(),
                            Value::Bool(char_len(stripped) > 160),
                        ),
                    ]));
                }
                for (kind, name) in &found_items {
                    let iid = nid("item", &key(&[rel, &i.to_string(), kind, name]))?;
                    nodes.set(Value::Obj(vec![
                        ("id".into(), Value::Str(iid.clone())),
                        ("kind".into(), Value::Str(kind.clone())),
                        ("lang".into(), Value::Str(lang.to_string())),
                        ("name".into(), Value::Str(name.clone())),
                        ("path".into(), Value::Str(rel.clone())),
                        ("line".into(), Value::Int(i as i64)),
                        ("crate".into(), Value::Str(crate_name.clone())),
                        ("lines".into(), Value::Int(1)),
                    ]));
                    add_edge(
                        &mut edges,
                        &fid,
                        &iid,
                        "D1_structure",
                        "contains",
                        "exact",
                        Vec::new(),
                    );
                    if lang == "rust" {
                        let (item_crate, module) = module_parts(rel, &crate_name);
                        item_index
                            .entry((item_crate, module, name.clone()))
                            .or_default()
                            .push(iid);
                    }
                }
                if lang == "rust" {
                    if let Some(use_text) = use_line_match(line) {
                        let label = py_strip(&use_text).to_string();
                        let uid = nid("use", &label)?;
                        nodes.setdefault(Value::Obj(vec![
                            ("id".into(), Value::Str(uid.clone())),
                            ("kind".into(), Value::Str("use".into())),
                            ("lang".into(), Value::Str("rust".into())),
                            ("name".into(), Value::Str(label.clone())),
                            ("path".into(), Value::Str(String::new())),
                            ("crate".into(), Value::Str(String::new())),
                            ("lines".into(), Value::Int(0)),
                        ]));
                        add_edge(
                            &mut edges,
                            &fid,
                            &uid,
                            "D2_declared",
                            "imports_text",
                            "declared-text",
                            vec![("label", Value::Str(label))],
                        );
                    }
                    if let Some(mod_name) = module_decl_match(line) {
                        let parent = parent_str(rel);
                        let prefix = if parent == "." {
                            String::new()
                        } else {
                            format!("{parent}/")
                        };
                        let stem = stem_str(rel);
                        let mut tiers: Vec<(String, String)> = vec![(
                            format!("{prefix}{mod_name}.rs"),
                            format!("{prefix}{mod_name}/mod.rs"),
                        )];
                        if !matches!(stem.as_str(), "lib" | "main" | "mod") {
                            tiers.push((
                                format!("{prefix}{stem}/{mod_name}.rs"),
                                format!("{prefix}{stem}/{mod_name}/mod.rs"),
                            ));
                        }
                        for tier in tiers {
                            let existing: Vec<&String> = [&tier.0, &tier.1]
                                .into_iter()
                                .filter(|c| rust_rels.contains(*c))
                                .collect();
                            if existing.len() == 1 {
                                let dst = nid("file", existing[0])?;
                                add_edge(
                                    &mut edges,
                                    &fid,
                                    &dst,
                                    "D1_structure",
                                    "contains_module",
                                    "exact",
                                    Vec::new(),
                                );
                                break;
                            }
                            if existing.len() > 1 {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    // D2 declared: Cargo path dependencies.
    let workspace_deps = workspace_dependency_map(root, &cfg)?;
    let mut crate_deps: Vec<(String, String, String)> = Vec::new();
    let mut dependencies_outside_root: Vec<Value> = Vec::new();
    let mut crate_paths: HashMap<String, String> = HashMap::new();
    let known_packages: HashSet<String> =
        manifest_idx.values().map(|(pkg, _)| pkg.clone()).collect();
    let resolved_root = resolve_lexical(root);
    for (manifest_rel, manifest) in glob_files_checked(root, &["**/Cargo.toml".into()], &cfg)? {
        let manifest_dir_rel = parent_str(&manifest_rel);
        let crate_name = match manifest_idx.get(&manifest_dir_rel) {
            Some((pkg, _)) => pkg.clone(),
            None => manifest_package(&manifest, &py_join_str(&root_str, &manifest_rel))?,
        };
        crate_paths
            .entry(crate_name.clone())
            .or_insert_with(|| manifest_dir_rel.clone());
        let raw = read_bytes(&manifest)?;
        let (manifest_text, manifest_lossy) = decode_lossy(&raw);
        if manifest_lossy > 0 {
            return Err(format!(
                "ValueError: code-atlas: manifest is not valid UTF-8: {}",
                py_join_str(&root_str, &manifest_rel)
            ));
        }
        for dep in parse_cargo_dependencies_detailed(
            &manifest_text,
            &workspace_deps,
            Some(&known_packages),
        )? {
            let mut dep_name = dep.dep.clone();
            if let Some(dep_path) = &dep.path {
                let manifest_parent = manifest.parent().unwrap_or(root).to_path_buf();
                let target = resolve_lexical(&manifest_parent.join(dep_path));
                let target_rel = target.strip_prefix(&resolved_root).ok().map(|p| {
                    let s = p.to_string_lossy().replace('\\', "/");
                    if s.is_empty() {
                        ".".to_string()
                    } else {
                        s
                    }
                });
                match target_rel
                    .as_ref()
                    .and_then(|r| manifest_idx.get(r).map(|(pkg, _)| (r.clone(), pkg.clone())))
                {
                    Some((rel, pkg)) => {
                        dep_name = pkg.clone();
                        crate_paths.entry(pkg).or_insert(rel);
                    }
                    None => {
                        if target_rel.is_none() {
                            dependencies_outside_root.push(Value::Obj(vec![
                                ("crate".into(), Value::Str(crate_name.clone())),
                                ("dep".into(), Value::Str(dep.dep.clone())),
                                ("path".into(), Value::Str(dep_path.clone())),
                            ]));
                        }
                    }
                }
            }
            crate_deps.push((crate_name.clone(), dep_name.clone(), dep.kind.clone()));
            let src = nid("crate", &crate_name)?;
            let dst = nid("crate", &dep_name)?;
            add_edge(
                &mut edges,
                &src,
                &dst,
                "D2_declared",
                "cargo_dependency",
                "exact",
                vec![
                    ("label", Value::Str(dep.label.clone())),
                    ("dep_kind", Value::Str(dep.kind.clone())),
                ],
            );
        }
    }
    let mut dep_crates: Vec<String> = Vec::new();
    for (c, d, _) in &crate_deps {
        for name in [c, d] {
            if !dep_crates.contains(name) {
                dep_crates.push(name.clone());
            }
        }
    }
    dep_crates.sort();
    for crate_name in &dep_crates {
        let cid = nid("crate", crate_name)?;
        nodes.setdefault(Value::Obj(vec![
            ("id".into(), Value::Str(cid)),
            ("kind".into(), Value::Str("crate".into())),
            ("lang".into(), Value::Str("rust".into())),
            ("name".into(), Value::Str(crate_name.clone())),
            (
                "path".into(),
                Value::Str(
                    crate_paths
                        .get(crate_name)
                        .cloned()
                        .unwrap_or_else(|| crate_name.clone()),
                ),
            ),
            ("crate".into(), Value::Str(crate_name.clone())),
            ("lines".into(), Value::Int(0)),
        ]));
    }

    // D3 semantic.
    let mut scip_stats = Value::Null;
    if let Some(scip) = scip_path {
        let scip_bytes = read_bytes(Path::new(scip))?;
        let documents = parse_scip(&scip_bytes)?;
        let scip_producer = parse_scip_metadata(&scip_bytes)?;
        let indexed_paths: HashSet<String> = documents.iter().map(|d| d.path.clone()).collect();
        let manifest_dirs: HashSet<String> = manifest_idx.keys().cloned().collect();
        let mut definition_docs: HashMap<String, HashSet<String>> = HashMap::new();
        for doc in &documents {
            for occ in &doc.occurrences {
                if occ.roles & ROLE_DEFINITION != 0 && !is_local_symbol(&occ.symbol) {
                    definition_docs
                        .entry(occ.symbol.clone())
                        .or_default()
                        .insert(doc.path.clone());
                }
            }
        }
        let multi_def: HashSet<String> = definition_docs
            .iter()
            .filter(|(_, docs)| docs.len() > 1)
            .map(|(s, _)| s.clone())
            .collect();
        let (mut definitions, mut references, mut imports) = (0i64, 0i64, 0i64);
        let mut ref_counts: Vec<((String, String, String), i64)> = Vec::new();
        for doc in &documents {
            let fid = nid("file", &doc.path)?;
            if !nodes.contains(&fid) {
                continue;
            }
            for (symbol, info) in &doc.symbols {
                let sid = symbol_node_id(
                    symbol,
                    &doc.path,
                    &multi_def,
                    &indexed_paths,
                    &manifest_dirs,
                )?;
                nodes.setdefault(Value::Obj(vec![
                    ("id".into(), Value::Str(sid.clone())),
                    ("kind".into(), Value::Str("symbol".into())),
                    ("lang".into(), Value::Str("rust".into())),
                    (
                        "name".into(),
                        Value::Str(if info.display_name.is_empty() {
                            symbol.clone()
                        } else {
                            info.display_name.clone()
                        }),
                    ),
                    ("path".into(), Value::Str(doc.path.clone())),
                    ("crate".into(), Value::Str(String::new())),
                    ("lines".into(), Value::Int(0)),
                    ("symbol".into(), Value::Str(symbol.clone())),
                    ("local".into(), Value::Bool(is_local_symbol(symbol))),
                    (
                        "target_scoped".into(),
                        Value::Bool(multi_def.contains(symbol)),
                    ),
                    ("symbol_kind".into(), Value::Int(info.kind as i64)),
                ]));
                for rel in &info.relationships {
                    if !rel.symbol.is_empty() {
                        let kind = if rel.is_implementation {
                            "implements"
                        } else if rel.is_type_definition {
                            "type_definition"
                        } else {
                            "relationship"
                        };
                        let rid = symbol_node_id(
                            &rel.symbol,
                            &doc.path,
                            &multi_def,
                            &indexed_paths,
                            &manifest_dirs,
                        )?;
                        nodes.setdefault(Value::Obj(vec![
                            ("id".into(), Value::Str(rid.clone())),
                            ("kind".into(), Value::Str("symbol".into())),
                            ("lang".into(), Value::Str("rust".into())),
                            ("name".into(), Value::Str(rel.symbol.clone())),
                            ("path".into(), Value::Str(doc.path.clone())),
                            ("crate".into(), Value::Str(String::new())),
                            ("lines".into(), Value::Int(0)),
                            ("symbol".into(), Value::Str(rel.symbol.clone())),
                            ("local".into(), Value::Bool(is_local_symbol(&rel.symbol))),
                            (
                                "target_scoped".into(),
                                Value::Bool(multi_def.contains(&rel.symbol)),
                            ),
                        ]));
                        add_edge(
                            &mut edges,
                            &sid,
                            &rid,
                            "D3_semantic",
                            kind,
                            "compiler",
                            Vec::new(),
                        );
                    }
                }
            }
            for occ in &doc.occurrences {
                let sid = symbol_node_id(
                    &occ.symbol,
                    &doc.path,
                    &multi_def,
                    &indexed_paths,
                    &manifest_dirs,
                )?;
                nodes.setdefault(Value::Obj(vec![
                    ("id".into(), Value::Str(sid.clone())),
                    ("kind".into(), Value::Str("symbol".into())),
                    ("lang".into(), Value::Str("rust".into())),
                    ("name".into(), Value::Str(occ.symbol.clone())),
                    ("path".into(), Value::Str(doc.path.clone())),
                    ("crate".into(), Value::Str(String::new())),
                    ("lines".into(), Value::Int(0)),
                    ("symbol".into(), Value::Str(occ.symbol.clone())),
                    ("local".into(), Value::Bool(is_local_symbol(&occ.symbol))),
                    (
                        "target_scoped".into(),
                        Value::Bool(multi_def.contains(&occ.symbol)),
                    ),
                ]));
                if occ.roles & ROLE_DEFINITION != 0 {
                    definitions += 1;
                    add_edge(
                        &mut edges,
                        &fid,
                        &sid,
                        "D3_semantic",
                        "defines",
                        "compiler",
                        vec![(
                            "range",
                            Value::List(occ.range.iter().map(|v| Value::Int(*v as i64)).collect()),
                        )],
                    );
                } else if occ.roles & ROLE_IMPORT != 0 {
                    imports += 1;
                    bump_ref(&mut ref_counts, &fid, &sid, "imports");
                } else {
                    references += 1;
                    bump_ref(&mut ref_counts, &fid, &sid, "references");
                }
            }
        }
        ref_counts.sort_by(|a, b| a.0.cmp(&b.0));
        for ((fid, sid, kind), count) in ref_counts {
            add_edge(
                &mut edges,
                &fid,
                &sid,
                "D3_semantic",
                &kind,
                "compiler",
                vec![("count", Value::Int(count))],
            );
        }
        let local_nodes = nodes
            .list
            .iter()
            .filter(|n| {
                vstr(n, "kind") == Some("symbol") && n.get("local").is_some_and(|v| v.truthy())
            })
            .count();
        let mut documents_outside_scope = 0i64;
        for doc in &documents {
            if !nodes.contains(&nid("file", &doc.path)?) {
                documents_outside_scope += 1;
            }
        }
        let mut rust_files_not_indexed: Vec<String> = rust_files
            .iter()
            .map(|(r, _)| r.clone())
            .filter(|r| !indexed_paths.contains(r))
            .collect();
        rust_files_not_indexed.sort();
        scip_stats = Value::Obj(vec![
            ("producer".into(), scip_producer),
            (
                "documents_outside_scope".into(),
                Value::Int(documents_outside_scope),
            ),
            ("definitions".into(), Value::Int(definitions)),
            ("references".into(), Value::Int(references)),
            ("imports".into(), Value::Int(imports)),
            (
                "local_symbol_nodes_scoped".into(),
                Value::Int(local_nodes as i64),
            ),
            (
                "multi_definition_symbols_scoped".into(),
                Value::Int(multi_def.len() as i64),
            ),
            (
                "rust_files_not_indexed".into(),
                str_list(&rust_files_not_indexed),
            ),
        ]);
    } else {
        // Approximate resolution (precision-first).
        let mut module_files: HashMap<(String, Vec<String>), String> = HashMap::new();
        let mut ambiguous_modules: HashSet<(String, Vec<String>)> = HashSet::new();
        let mut sorted_rust_rels: Vec<&String> = rust_rels.iter().collect();
        sorted_rust_rels.sort();
        for other in sorted_rust_rels {
            let (oc, om) = module_parts(other, &crate_for_rel(other, &manifest_idx));
            let key = (oc, om);
            if module_files.contains_key(&key) {
                ambiguous_modules.insert(key);
            } else {
                module_files.insert(key, other.clone());
            }
        }
        for key in &ambiguous_modules {
            module_files.remove(key);
        }
        for (rel, text) in &file_text {
            if !rel.ends_with(".rs") {
                continue;
            }
            let fid = nid("file", rel)?;
            let (crate_name, module) = module_parts(rel, &crate_for_rel(rel, &manifest_idx));
            let clean = atlas_items::strip_rust(text);
            let mut alias_targets: Vec<(String, Vec<String>)> = Vec::new();
            for statement in use_statements(&clean) {
                for (parts, alias) in expand_use_tree(&statement, &[]) {
                    let Some(alias) = alias else { continue };
                    let mut dst = resolve_item_path(&parts, &crate_name, &module, &item_index);
                    if dst.is_none() && parts.len() >= 2 {
                        let dep_crate = parts[0].replace('_', "-");
                        if let Some(candidate) = module_files.get(&(dep_crate, parts[1..].to_vec()))
                        {
                            dst = Some(nid("file", candidate)?);
                        }
                    }
                    if let Some(dst) = dst {
                        let dst_path = nodes
                            .get(&dst)
                            .and_then(|n| vstr(n, "path"))
                            .unwrap_or_default();
                        if dst_path != rel.as_str() {
                            match alias_targets.iter_mut().find(|(a, _)| *a == alias) {
                                Some((_, targets)) => {
                                    if !targets.contains(&dst) {
                                        targets.push(dst);
                                    }
                                }
                                None => alias_targets.push((alias, vec![dst])),
                            }
                        }
                    }
                }
            }
            let aliases: Vec<(String, String)> = alias_targets
                .iter()
                .filter(|(_, targets)| targets.len() == 1)
                .map(|(alias, targets)| (alias.clone(), targets[0].clone()))
                .collect();
            let mut seen: Vec<(String, i64)> = Vec::new();
            for (_, dst) in &aliases {
                bump_seen(&mut seen, dst, 1);
            }
            for path_text in qualified_paths(&clean) {
                let parts: Vec<String> = path_text.split("::").map(|s| s.to_string()).collect();
                if let Some(dst) = resolve_item_path(&parts, &crate_name, &module, &item_index) {
                    if nodes.get(&dst).and_then(|n| vstr(n, "path")) != Some(rel.as_str()) {
                        bump_seen(&mut seen, &dst, 1);
                    }
                }
            }
            let clean_chars = chars_of(&clean);
            for (alias, dst) in &aliases {
                let occurrences = alias_occurrences(&clean_chars, alias) as i64;
                bump_seen(&mut seen, dst, (occurrences - 1).max(0));
            }
            for call in call_paths(&clean) {
                let parts: Vec<String> = call.split("::").map(|s| s.to_string()).collect();
                let dst = if parts.len() > 1 {
                    resolve_item_path(&parts, &crate_name, &module, &item_index)
                } else {
                    aliases
                        .iter()
                        .find(|(a, _)| *a == parts[0])
                        .map(|(_, d)| d.clone())
                };
                if let Some(dst) = dst {
                    if nodes.get(&dst).and_then(|n| vstr(n, "path")) != Some(rel.as_str()) {
                        bump_seen(&mut seen, &dst, 1);
                    }
                }
            }
            for (dst, count) in seen {
                add_edge(
                    &mut edges,
                    &fid,
                    &dst,
                    "D3_semantic",
                    "references_resolved_approximate",
                    "approximate",
                    vec![("count", Value::Int(count))],
                );
            }
        }
    }

    // D3 declared Lean imports.
    let mut lean_by_module: HashMap<String, Vec<String>> = HashMap::new();
    for (rel, _) in &lean_files {
        let stem_path = rel.strip_suffix(".lean").unwrap_or(rel);
        let parts: Vec<&str> = stem_path.split('/').collect();
        for start in 0..parts.len() {
            lean_by_module
                .entry(parts[start..].join("."))
                .or_default()
                .push(rel.clone());
        }
    }
    let (mut lean_import_edges, mut lean_imports_seen) = (0i64, 0i64);
    for (rel, _) in &lean_files {
        let text = file_text
            .iter()
            .find(|(r, _)| r == rel)
            .map(|(_, t)| t.as_str())
            .unwrap_or("");
        let clean = atlas_items::strip_lean(text);
        for module_name in lean_imports(&clean) {
            lean_imports_seen += 1;
            let candidates: Vec<&String> = lean_by_module
                .get(&module_name)
                .map(|v| v.iter().filter(|c| *c != rel).collect())
                .unwrap_or_default();
            if candidates.len() == 1 {
                let src = nid("file", rel)?;
                let dst = nid("file", candidates[0])?;
                add_edge(
                    &mut edges,
                    &src,
                    &dst,
                    "D3_semantic",
                    "lean_import",
                    "declared-text",
                    vec![("label", Value::Str(module_name))],
                );
                lean_import_edges += 1;
            }
        }
    }

    // D4 proof cards.
    let mut lean_by_name: Vec<(String, Vec<String>)> = Vec::new();
    for (rel, _) in &lean_files {
        let name = name_str(rel);
        match lean_by_name.iter_mut().find(|(n, _)| *n == name) {
            Some((_, rels)) => rels.push(rel.clone()),
            None => lean_by_name.push((name, vec![rel.clone()])),
        }
    }
    let lean_names: HashMap<String, String> = lean_by_name
        .iter()
        .filter(|(_, rels)| rels.len() == 1)
        .map(|(name, rels)| (name.clone(), rels[0].clone()))
        .collect();
    let all_lean_basenames: HashSet<String> = lean_by_name.iter().map(|(n, _)| n.clone()).collect();
    let ambiguous_lean_basenames: HashSet<String> = lean_by_name
        .iter()
        .filter(|(_, rels)| rels.len() > 1)
        .map(|(n, _)| n.clone())
        .collect();
    let mut proof_mentions: Vec<Value> = Vec::new();
    let mut card_records: Vec<Value> = Vec::new();
    let cards = if matches!(cfg.proof_links.as_str(), "cards" | "both") {
        glob_files_checked(root, &cfg.proof_cards, &cfg)?
    } else {
        Vec::new()
    };
    let mut rust_by_stem: HashMap<String, Vec<String>> = HashMap::new();
    for rel in &rust_rels {
        rust_by_stem
            .entry(stem_str(rel))
            .or_default()
            .push(rel.clone());
    }
    for (rel, card) in &cards {
        let cid = nid("card", rel)?;
        nodes.set(Value::Obj(vec![
            ("id".into(), Value::Str(cid.clone())),
            ("kind".into(), Value::Str("proof_card".into())),
            ("lang".into(), Value::Str("md".into())),
            ("name".into(), Value::Str(name_str(rel))),
            ("path".into(), Value::Str(rel.clone())),
            (
                "crate".into(),
                Value::Str(crate_for_rel(rel, &manifest_idx)),
            ),
            ("lines".into(), Value::Int(0)),
        ]));
        let mut segment = if let Some(rest) = rel.strip_prefix("proof/") {
            rest.to_string()
        } else if let Some(idx) = rel.rfind("/proof/") {
            format!("{}/{}", &rel[..idx], &rel[idx + "/proof/".len()..])
        } else {
            rel.clone()
        };
        segment = format!(
            "{}.rs",
            segment
                .rsplit_once(".md")
                .map(|(h, _)| h)
                .unwrap_or(&segment)
        );
        if !nodes.contains(&nid("file", &segment)?) && cfg.proof_card_segment == "stem" {
            if let Some(same_stem) = rust_by_stem.get(&stem_str(rel)) {
                if same_stem.len() == 1 {
                    segment = same_stem[0].clone();
                }
            }
        }
        let segment_exists = nodes.contains(&nid("file", &segment)?);
        if segment_exists {
            let dst = nid("file", &segment)?;
            add_edge(
                &mut edges,
                &cid,
                &dst,
                "D4_proof",
                "certifies_segment",
                "exact",
                Vec::new(),
            );
        }
        let raw = read_bytes(card)?;
        let (text, card_lossy) = decode_lossy(&raw);
        if card_lossy > 0 {
            match lossy_utf8.iter_mut().find(|(r, _)| r == rel) {
                Some((_, count)) => *count = card_lossy,
                None => lossy_utf8.push((rel.clone(), card_lossy)),
            }
        }
        let mut recorded_hashes = recorded_hashes(&text);
        recorded_hashes.sort();
        recorded_hashes.dedup();
        let recorded = if recorded_hashes.len() == 1 {
            Some(recorded_hashes[0].clone())
        } else {
            None
        };
        let (intended_all, mentions_all) = parse_proof_links(&text, &all_lean_basenames);
        let mut intended: Vec<String> = intended_all
            .iter()
            .filter(|n| lean_names.contains_key(*n))
            .cloned()
            .collect();
        intended.sort();
        let mut mentions: Vec<String> = mentions_all
            .iter()
            .filter(|n| lean_names.contains_key(*n))
            .cloned()
            .collect();
        mentions.sort();
        let mut ambiguous_declared: Vec<String> = intended_all
            .intersection(&ambiguous_lean_basenames)
            .cloned()
            .collect();
        ambiguous_declared.sort();
        let mut lean_files_of_card: Vec<String> =
            intended.iter().map(|n| lean_names[n].clone()).collect();
        lean_files_of_card.sort();
        card_records.push(Value::Obj(vec![
            ("card".into(), Value::Str(rel.clone())),
            (
                "segment".into(),
                if segment_exists {
                    Value::Str(segment.clone())
                } else {
                    Value::Null
                },
            ),
            (
                "recorded_source_sha256".into(),
                recorded.map(Value::Str).unwrap_or(Value::Null),
            ),
            (
                "recorded_source_sha256_ambiguous".into(),
                if recorded_hashes.len() > 1 {
                    str_list(&recorded_hashes)
                } else {
                    Value::List(Vec::new())
                },
            ),
            (
                "ambiguous_lean_basenames_declared".into(),
                str_list(&ambiguous_declared),
            ),
            ("lean_files".into(), str_list(&lean_files_of_card)),
        ]));
        for name in &intended {
            let dst = nid("file", &lean_names[name])?;
            add_edge(
                &mut edges,
                &cid,
                &dst,
                "D4_proof",
                "proof_card_links",
                "exact",
                Vec::new(),
            );
        }
        for name in &mentions {
            proof_mentions.push(Value::Obj(vec![
                ("card".into(), Value::Str(rel.clone())),
                ("lean".into(), Value::Str(lean_names[name].clone())),
                ("kind".into(), Value::Str("mention_only".into())),
            ]));
        }
        for name in &ambiguous_declared {
            let mut candidates = lean_by_name
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, rels)| rels.clone())
                .unwrap_or_default();
            candidates.sort();
            proof_mentions.push(Value::Obj(vec![
                ("card".into(), Value::Str(rel.clone())),
                ("lean".into(), Value::Str(name.clone())),
                (
                    "kind".into(),
                    Value::Str("ambiguous_basename_no_edge".into()),
                ),
                ("candidates".into(), str_list(&candidates)),
            ]));
        }
    }

    // Stem proof links.
    let mut stem_links = 0i64;
    if matches!(cfg.proof_links.as_str(), "stem" | "both") {
        let norm_stem = |stem: &str| -> String {
            py::lower(stem)
                .chars()
                .filter(|c| c.is_ascii_alphanumeric())
                .collect()
        };
        let mut lean_by_stem: Vec<(String, Vec<String>)> = Vec::new();
        for (rel, _) in &lean_files {
            let key = norm_stem(&stem_str(rel));
            match lean_by_stem.iter_mut().find(|(k, _)| *k == key) {
                Some((_, rels)) => rels.push(rel.clone()),
                None => lean_by_stem.push((key, vec![rel.clone()])),
            }
        }
        let mut rust_by_norm: HashMap<String, Vec<String>> = HashMap::new();
        for rel in &rust_rels {
            rust_by_norm
                .entry(norm_stem(&stem_str(rel)))
                .or_default()
                .push(rel.clone());
        }
        for (stem, lean_rels_stem) in &lean_by_stem {
            let rust_rels_stem = rust_by_norm.get(stem).cloned().unwrap_or_default();
            if lean_rels_stem.len() == 1
                && rust_rels_stem.len() == 1
                && !matches!(stem.as_str(), "lib" | "main" | "mod" | "test" | "tests")
            {
                let src = nid("file", &rust_rels_stem[0])?;
                let dst = nid("file", &lean_rels_stem[0])?;
                add_edge(
                    &mut edges,
                    &src,
                    &dst,
                    "D4_proof",
                    "stem_proof_link",
                    "approximate",
                    Vec::new(),
                );
                stem_links += 1;
            }
        }
    }

    // Declared extraction pairs.
    let mut declared_proof_links = 0i64;
    let lean_rels: HashSet<String> = lean_files.iter().map(|(r, _)| r.clone()).collect();
    for pair in &cfg.proof_link_pairs {
        let (rust_rel, lean_rel) = pair.split_once(" -> ").unwrap();
        let (rust_rel, lean_rel) = (py_strip(rust_rel), py_strip(lean_rel));
        if !rust_rels.contains(rust_rel) || !lean_rels.contains(lean_rel) {
            return Err(format!(
                "ValueError: code-atlas config: proof_link_pairs endpoint not in discovered scope: {}",
                py::repr_str(pair)
            ));
        }
        let src = nid("file", rust_rel)?;
        let dst = nid("file", lean_rel)?;
        add_edge(
            &mut edges,
            &src,
            &dst,
            "D4_proof",
            "declared_proof_link",
            "declared-text",
            Vec::new(),
        );
        declared_proof_links += 1;
    }

    // Inferred extraction links.
    let mut existing_pairs: HashSet<(String, String)> = HashSet::new();
    let mut card_segment: HashMap<String, String> = HashMap::new();
    let mut card_lean: HashMap<String, Vec<String>> = HashMap::new();
    for edge in &edges {
        if vstr(edge, "dimension") != Some("D4_proof") {
            continue;
        }
        let src = vstr(edge, "src").and_then(|id| nodes.get(id));
        let dst = vstr(edge, "dst").and_then(|id| nodes.get(id));
        let (src_kind, dst_kind) = (
            src.and_then(|n| vstr(n, "kind")),
            dst.and_then(|n| vstr(n, "kind")),
        );
        if src_kind == Some("file") && dst_kind == Some("file") {
            existing_pairs.insert((
                vstr(src.unwrap(), "path").unwrap_or_default().to_string(),
                vstr(dst.unwrap(), "path").unwrap_or_default().to_string(),
            ));
        } else if vstr(edge, "type") == Some("certifies_segment") {
            if let (Some(s), Some(d)) = (src, dst) {
                card_segment.insert(
                    vstr(s, "path").unwrap_or_default().to_string(),
                    vstr(d, "path").unwrap_or_default().to_string(),
                );
            }
        } else if vstr(edge, "type") == Some("proof_card_links") {
            if let (Some(s), Some(d)) = (src, dst) {
                card_lean
                    .entry(vstr(s, "path").unwrap_or_default().to_string())
                    .or_default()
                    .push(vstr(d, "path").unwrap_or_default().to_string());
            }
        }
    }
    for (card_rel, segment_rel) in &card_segment {
        if let Some(leans) = card_lean.get(card_rel) {
            for lean_rel in leans {
                existing_pairs.insert((segment_rel.clone(), lean_rel.clone()));
            }
        }
    }
    let extraction = infer_extraction_links(
        root,
        &cfg,
        &file_text,
        &rust_rels,
        &lean_rels,
        &existing_pairs,
    )?;
    for link in &extraction.links {
        let src = nid("file", vstr(link, "rust").unwrap_or_default())?;
        let dst = nid("file", vstr(link, "lean").unwrap_or_default())?;
        add_edge(
            &mut edges,
            &src,
            &dst,
            "D4_proof",
            "extraction_link_inferred",
            vstr(link, "precision").unwrap_or_default(),
            vec![
                (
                    "evidence",
                    link.get("evidence").cloned().unwrap_or(Value::Null),
                ),
                (
                    "matched_items",
                    link.get("matched_items").cloned().unwrap_or(Value::Null),
                ),
                (
                    "match_count",
                    link.get("match_count").cloned().unwrap_or(Value::Null),
                ),
            ],
        );
    }
    let inferred_proof_links = extraction.links.len() as i64;

    let gap = gap_signals(&file_text, 25);

    // Node features + projection coordinates.
    let mut crates: Vec<String> = nodes
        .list
        .iter()
        .map(|n| vstr(n, "crate").unwrap_or_default().to_string())
        .collect();
    crates.sort();
    crates.dedup();
    let mut degree: HashMap<String, i64> = HashMap::new();
    let mut degree_by_dim: HashMap<String, HashMap<String, i64>> = HashMap::new();
    let mut degree_in_by_dim: HashMap<String, HashMap<String, i64>> = HashMap::new();
    let mut degree_out_by_dim: HashMap<String, HashMap<String, i64>> = HashMap::new();
    for edge in &edges {
        let weight = vint(edge, "count").unwrap_or(1);
        let src = vstr(edge, "src").unwrap_or_default().to_string();
        let dst = vstr(edge, "dst").unwrap_or_default().to_string();
        let dimension = vstr(edge, "dimension").unwrap_or_default().to_string();
        *degree.entry(src.clone()).or_default() += 1;
        *degree.entry(dst.clone()).or_default() += 1;
        *degree_by_dim
            .entry(src.clone())
            .or_default()
            .entry(dimension.clone())
            .or_default() += weight;
        *degree_by_dim
            .entry(dst.clone())
            .or_default()
            .entry(dimension.clone())
            .or_default() += weight;
        *degree_out_by_dim
            .entry(src)
            .or_default()
            .entry(dimension.clone())
            .or_default() += weight;
        *degree_in_by_dim
            .entry(dst)
            .or_default()
            .entry(dimension)
            .or_default() += weight;
    }
    for node in nodes.list.iter_mut() {
        let id = vstr(node, "id").unwrap_or_default().to_string();
        let hashed = u64::from_str_radix(id.split(':').nth(1).unwrap_or("0"), 16).unwrap_or(0);
        let node_degree = degree.get(&id).copied().unwrap_or(0);
        let lines = vint(node, "lines").unwrap_or(1);
        let bytes_or_lines = vint(node, "bytes").unwrap_or(lines);
        let lang = vstr(node, "lang").unwrap_or_default().to_string();
        let crate_name = vstr(node, "crate").unwrap_or_default().to_string();
        obj_set(node, "degree", Value::Int(node_degree));
        obj_set(
            node,
            "degree_by_dimension",
            sorted_counter_value(degree_by_dim.get(&id).unwrap_or(&HashMap::new())),
        );
        obj_set(
            node,
            "degree_in_by_dimension",
            sorted_counter_value(degree_in_by_dim.get(&id).unwrap_or(&HashMap::new())),
        );
        obj_set(
            node,
            "degree_out_by_dimension",
            sorted_counter_value(degree_out_by_dim.get(&id).unwrap_or(&HashMap::new())),
        );
        obj_set(
            node,
            "features",
            Value::Obj(vec![
                (
                    "size_log_lines".into(),
                    Value::Float(py_round((lines as f64).ln_1p(), 4)),
                ),
                (
                    "layer".into(),
                    Value::Int(if lang == "rust" { 0 } else { 1 }),
                ),
                (
                    "complexity_proxy".into(),
                    Value::Float(py_round((bytes_or_lines as f64).ln_1p(), 4)),
                ),
                ("impact_degree".into(), Value::Int(node_degree)),
                (
                    "risk_proxy".into(),
                    Value::Float(py_round(
                        (node_degree as f64).ln_1p() * (lines as f64).ln_1p(),
                        4,
                    )),
                ),
            ]),
        );
        obj_set(
            node,
            "xy",
            Value::List(vec![
                Value::Float(py_round((hashed % 10000) as f64 / 100.0, 2)),
                Value::Float(py_round(((hashed / 10000) % 10000) as f64 / 100.0, 2)),
            ]),
        );
        obj_set(
            node,
            "crate_index",
            Value::Int(crates.iter().position(|c| *c == crate_name).unwrap_or(0) as i64),
        );
    }

    // D5 duplication.
    let duplicates_all = clone_candidates(&lines_index, 5, usize::MAX);
    let duplicates: Vec<Value> = duplicates_all.iter().take(50).cloned().collect();

    let deviation = deviation_report(&nodes.list, &edges, &crate_deps, &cfg, &gap)?;
    let baseline = if !cfg.audit_baseline.is_empty() {
        let baseline_path = if Path::new(&cfg.audit_baseline).is_absolute() {
            PathBuf::from(&cfg.audit_baseline)
        } else {
            root.join(&cfg.audit_baseline)
        };
        if !baseline_path.exists() {
            return Err(format!(
                "ValueError: code-atlas config: audit_baseline not found: {}",
                cfg.audit_baseline
            ));
        }
        Some(load_audit_baseline(&baseline_path)?)
    } else {
        None
    };
    let security_audit =
        build_security_audit(&nodes.list, &edges, &gap, &card_records, baseline.as_ref());
    let suggestions_all = if cfg.suggestions {
        build_suggestions(&deviation, &security_audit, &duplicates, usize::MAX)
    } else {
        Vec::new()
    };
    let suggestions: Vec<Value> = suggestions_all.iter().take(50).cloned().collect();
    let fuzz_plan = if cfg.fuzz_plan {
        build_fuzz_plan(
            &nodes.list,
            &edges,
            &deviation,
            &security_audit,
            &card_records,
            &file_text,
            50,
        )?
    } else {
        Value::Obj(vec![
            (
                "label".into(),
                Value::Str("guarded fuzz/property target plan disabled".into()),
            ),
            ("denominator_rust_files".into(), Value::Int(0)),
            ("harnesses_discovered".into(), Value::List(Vec::new())),
            ("targets".into(), Value::List(Vec::new())),
            ("targets_total".into(), Value::Int(0)),
            ("cap".into(), Value::Int(0)),
            ("execution".into(), Value::Str("disabled by config".into())),
            ("limits".into(), Value::List(Vec::new())),
        ])
    };

    let mut edges_by_dimension: HashMap<String, i64> = HashMap::new();
    let mut edges_by_precision: HashMap<String, i64> = HashMap::new();
    for e in &edges {
        *edges_by_dimension
            .entry(vstr(e, "dimension").unwrap_or_default().to_string())
            .or_default() += 1;
        *edges_by_precision
            .entry(vstr(e, "precision").unwrap_or_default().to_string())
            .or_default() += 1;
    }
    let mut cargo_by_kind: HashMap<String, i64> = HashMap::new();
    for (_, _, kind) in &crate_deps {
        *cargo_by_kind.entry(kind.clone()).or_default() += 1;
    }
    let mut lossy_files: Vec<String> = lossy_utf8.iter().map(|(r, _)| r.clone()).collect();
    lossy_files.sort();
    let mut stats = Value::Obj(vec![
        ("schema_version".into(), Value::Int(ATLAS_SCHEMA_VERSION)),
        ("rust_files".into(), Value::Int(rust_files.len() as i64)),
        ("lean_files".into(), Value::Int(lean_files.len() as i64)),
        ("proof_cards".into(), Value::Int(cards.len() as i64)),
        ("nodes".into(), Value::Int(nodes.list.len() as i64)),
        ("edges".into(), Value::Int(edges.len() as i64)),
        ("lines_indexed".into(), Value::Int(lines_index.len() as i64)),
        (
            "items".into(),
            Value::Int(
                nodes
                    .list
                    .iter()
                    .filter(|n| !matches!(vstr(n, "kind"), Some("file" | "crate" | "proof_card")))
                    .count() as i64,
            ),
        ),
        (
            "edges_by_dimension".into(),
            sorted_counter_value(&edges_by_dimension),
        ),
        (
            "edges_by_precision".into(),
            sorted_counter_value(&edges_by_precision),
        ),
        (
            "proof_mentions_only".into(),
            Value::Int(proof_mentions.len() as i64),
        ),
        (
            "proof_declared_links".into(),
            Value::Int(
                edges
                    .iter()
                    .filter(|e| vstr(e, "type") == Some("proof_card_links"))
                    .count() as i64,
            ),
        ),
        (
            "dependencies_outside_root".into(),
            Value::List(dependencies_outside_root.clone()),
        ),
        (
            "dependencies_outside_root_count".into(),
            Value::Int(dependencies_outside_root.len() as i64),
        ),
        (
            "cargo_dependencies_by_kind".into(),
            sorted_counter_value(&cargo_by_kind),
        ),
        ("config_source".into(), Value::Str(cfg.source.clone())),
        ("project_name".into(), Value::Str(cfg.name.clone())),
        ("stem_proof_links".into(), Value::Int(stem_links)),
        (
            "declared_proof_links".into(),
            Value::Int(declared_proof_links),
        ),
        (
            "inferred_extraction_links".into(),
            Value::Int(inferred_proof_links),
        ),
        (
            "extraction_link_ambiguities".into(),
            Value::Int(extraction.ambiguities.len() as i64),
        ),
        (
            "extraction_configs_seen".into(),
            Value::Int(extraction.configs_seen),
        ),
        (
            "proof_drift_cards".into(),
            security_audit
                .get("proof_card_drift")
                .and_then(|d| d.get("drifted_count"))
                .cloned()
                .unwrap_or(Value::Null),
        ),
        (
            "security_audit_baseline".into(),
            security_audit
                .get("baseline")
                .and_then(|b| b.get("status"))
                .cloned()
                .unwrap_or(Value::Null),
        ),
        (
            "unproven_suggestions".into(),
            Value::Int(suggestions.len() as i64),
        ),
        (
            "unproven_suggestions_total".into(),
            Value::Int(suggestions_all.len() as i64),
        ),
        ("unproven_suggestions_cap".into(), Value::Int(50)),
        (
            "compression_candidates_shown".into(),
            Value::Int(duplicates.len() as i64),
        ),
        (
            "compression_candidates_total".into(),
            Value::Int(duplicates_all.len() as i64),
        ),
        ("compression_candidates_cap".into(), Value::Int(50)),
        (
            "fuzz_targets".into(),
            Value::Int(
                fuzz_plan
                    .get("targets")
                    .and_then(|t| t.as_list())
                    .map(|l| l.len())
                    .unwrap_or(0) as i64,
            ),
        ),
        (
            "fuzz_targets_runnable".into(),
            Value::Int(
                fuzz_plan
                    .get("targets")
                    .and_then(|t| t.as_list())
                    .map(|l| {
                        l.iter()
                            .filter(|t| t.get("runnable").is_some_and(|v| v.truthy()))
                            .count()
                    })
                    .unwrap_or(0) as i64,
            ),
        ),
        (
            "fuzz_harnesses_discovered".into(),
            Value::Int(
                fuzz_plan
                    .get("harnesses_discovered")
                    .and_then(|t| t.as_list())
                    .map(|l| l.len())
                    .unwrap_or(0) as i64,
            ),
        ),
        ("lean_import_edges".into(), Value::Int(lean_import_edges)),
        ("lean_imports_seen".into(), Value::Int(lean_imports_seen)),
        (
            "lean_imports_unresolved".into(),
            Value::Int(lean_imports_seen - lean_import_edges),
        ),
        (
            "ambiguous_lean_basenames".into(),
            Value::Int(
                lean_by_name
                    .iter()
                    .filter(|(_, rels)| rels.len() > 1)
                    .count() as i64,
            ),
        ),
        (
            "ambiguous_lean_basenames_declared_in_cards".into(),
            Value::Int(
                card_records
                    .iter()
                    .map(|r| {
                        r.get("ambiguous_lean_basenames_declared")
                            .and_then(|v| v.as_list())
                            .map(|l| l.len())
                            .unwrap_or(0)
                    })
                    .sum::<usize>() as i64,
            ),
        ),
        (
            "cards_with_ambiguous_recorded_hash".into(),
            Value::Int(
                card_records
                    .iter()
                    .filter(|r| {
                        r.get("recorded_source_sha256_ambiguous")
                            .is_some_and(|v| v.truthy())
                    })
                    .count() as i64,
            ),
        ),
        (
            "extraction_misses".into(),
            Value::Int(extraction_misses.len() as i64),
        ),
        (
            "extraction_miss_examples".into(),
            Value::List(extraction_misses.iter().take(25).cloned().collect()),
        ),
        (
            "extraction_miss_examples_shown".into(),
            Value::Int(25.min(extraction_misses.len()) as i64),
        ),
        (
            "extraction_miss_examples_total".into(),
            Value::Int(extraction_misses.len() as i64),
        ),
        ("extraction_miss_examples_cap".into(), Value::Int(25)),
        ("lossy_utf8_files".into(), str_list(&lossy_files)),
        (
            "lossy_utf8_replacements".into(),
            Value::Int(lossy_utf8.iter().map(|(_, c)| c).sum()),
        ),
        ("scip".into(), scip_stats.clone()),
        (
            "semantic_precision".into(),
            Value::Str(
                if matches!(scip_stats, Value::Null) {
                    "approximate"
                } else {
                    "compiler"
                }
                .into(),
            ),
        ),
    ]);
    if let Value::Obj(pairs) = premise_stats(root, &cfg)? {
        for (k, v) in pairs {
            obj_set(&mut stats, &k, v);
        }
    }

    let mut sorted_nodes = nodes.list.clone();
    sorted_nodes.sort_by(|a, b| {
        vstr(a, "id")
            .unwrap_or_default()
            .cmp(vstr(b, "id").unwrap_or_default())
    });
    let result = Value::Obj(vec![
        ("schema_version".into(), Value::Int(ATLAS_SCHEMA_VERSION)),
        ("root".into(), Value::Str(py_path_str(&root_str))),
        ("config".into(), cfg.to_value()),
        (
            "dimensions".into(),
            Value::Obj(
                DIMENSIONS
                    .iter()
                    .map(|(k, v)| (k.to_string(), Value::Str(v.to_string())))
                    .collect(),
            ),
        ),
        ("nodes".into(), Value::List(sorted_nodes)),
        ("edges".into(), Value::List(edges)),
        (
            "lines".into(),
            Value::List(lines_index.iter().map(|l| l.to_value()).collect()),
        ),
        ("proof_mentions".into(), Value::List(proof_mentions)),
        ("extraction_links".into(), Value::List(extraction.links)),
        (
            "extraction_link_ambiguities".into(),
            Value::List(extraction.ambiguities),
        ),
        ("security_audit".into(), security_audit),
        ("suggestions_unproven".into(), Value::List(suggestions)),
        ("fuzz_plan".into(), fuzz_plan),
        ("compression_candidates".into(), Value::List(duplicates)),
        ("deviation".into(), deviation),
        ("stats".into(), stats),
    ]);
    validate_graph(&result)?;
    Ok(result)
}

fn bump_ref(
    ref_counts: &mut Vec<((String, String, String), i64)>,
    fid: &str,
    sid: &str,
    kind: &str,
) {
    let key = (fid.to_string(), sid.to_string(), kind.to_string());
    if let Some((_, count)) = ref_counts.iter_mut().find(|(k, _)| *k == key) {
        *count += 1;
    } else {
        ref_counts.push((key, 1));
    }
}

fn bump_seen(seen: &mut Vec<(String, i64)>, dst: &str, delta: i64) {
    if let Some((_, count)) = seen.iter_mut().find(|(d, _)| d == dst) {
        *count += delta;
    } else {
        seen.push((dst.to_string(), delta));
    }
}
