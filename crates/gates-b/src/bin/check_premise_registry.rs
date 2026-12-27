//! Rust conversion of tools/check_premise_registry.py (667 lines).
//! Same CLI, exit codes and output text; see REPORT.md for the
//! differential evidence and declared limits.  Std-only.

use gates_b::argparse::{parse, OptSpec, ParseOutcome, Spec};
use gates_b::decls::{declarations, name_matches, span_hash, strip_lean};
use gates_b::json::{dumps, parse as json_parse, Value};
use gates_b::pytext::{
    decode_replace, os_error_str, posix_has_dotdot, posix_is_absolute, py_join, py_name, py_parent,
    py_path_str, splitlines, strip,
};
use gates_b::regex::Regex;
use gates_b::sha256::sha256_hex;
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

const SCHEMA_VERSION: i64 = 1;
const STATUSES: [&str; 6] = [
    "proven",
    "mirrored",
    "tested",
    "partial",
    "empirical",
    "unlinked",
];
const DISCHARGED: [&str; 3] = ["proven", "mirrored", "tested"];
const LINK_KINDS: [&str; 3] = ["theorem", "code", "test"];
const FORBIDDEN_CLAIMS: [&str; 4] = [
    "executable-proven",
    "binary-proven",
    "fully-proven-rust",
    "proven-general-intelligence",
];

/// Python `re.match(r"^[0-9a-f]{64}$", s)`: `$` also matches just
/// before one trailing newline.
fn is_hex64(s: &str) -> bool {
    let body = s.strip_suffix('\n').unwrap_or(s);
    body.chars().count() == 64
        && body
            .chars()
            .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
}

fn lean_gap() -> Regex {
    Regex::new(
        r"(?<!\.)(?<!def )(?<!theorem )\bsorry\b|(?:(?m:^[ \t]*(?:[·|]\s*)?)|(?<=\bby )|(?<=; )|(?<=<;> ))admit\b(?!\?)",
    )
}

/// Parsed-file cache: Python re-reads and re-parses the bound file
/// for every link; reusing the parse when the file hash is
/// unchanged cannot change the result within one run.
#[derive(Clone)]
struct CachedFile {
    hash: String,
    lines: Vec<String>,
    decls: Vec<gates_b::decls::Decl>,
}
type FileCache = HashMap<String, CachedFile>;

fn cached_file(cache: &mut FileCache, rel: &str, raw: &[u8]) -> CachedFile {
    let hash = sha256_hex(raw);
    if let Some(hit) = cache.get(rel) {
        if hit.hash == hash {
            return hit.clone();
        }
    }
    let text = decode_replace(raw);
    let entry = CachedFile {
        hash,
        lines: splitlines(&text),
        decls: declarations(rel, &text),
    };
    cache.insert(rel.to_string(), entry.clone());
    entry
}

#[allow(clippy::too_many_arguments)]
fn resolve_link(
    root: &str,
    leaf_id: &str,
    kind: &str,
    link: &Value,
    errors: &mut Vec<String>,
    warnings: &mut Vec<String>,
    allow_stale: bool,
    strict_file_hash: bool,
    cache: &mut FileCache,
) -> &'static str {
    let tag = format!("{leaf_id}.{kind}");
    let Value::Obj(pairs) = link else {
        errors.push(format!(
            "{tag}: link must be an object with only file/name/sha256/decl_sha256"
        ));
        return "invalid";
    };
    if pairs
        .iter()
        .any(|(k, _)| !["file", "name", "sha256", "decl_sha256"].contains(&k.as_str()))
    {
        errors.push(format!(
            "{tag}: link must be an object with only file/name/sha256/decl_sha256"
        ));
        return "invalid";
    }
    let rel = link.get("file").and_then(Value::as_str);
    let name = link.get("name").and_then(Value::as_str);
    let (Some(rel), Some(name)) = (rel, name) else {
        errors.push(format!("{tag}: file and name are required strings"));
        return "invalid";
    };
    if rel.is_empty() || name.is_empty() {
        errors.push(format!("{tag}: file and name are required strings"));
        return "invalid";
    }
    if posix_is_absolute(rel) || posix_has_dotdot(rel) {
        errors.push(format!("{tag}: path must stay under root: {rel}"));
        return "invalid";
    }
    for key in ["sha256", "decl_sha256"] {
        let value = link.get(key).map(Value::py_str).unwrap_or_default();
        if !is_hex64(&value) {
            errors.push(format!(
                "{tag}: {key} missing/not sha256 hex (run --write-hashes after review)"
            ));
            return "invalid";
        }
    }
    let path = py_join(root, rel);
    if !Path::new(&path).is_file() {
        errors.push(format!("{tag}: missing file {rel}"));
        return "missing";
    }
    let raw = std::fs::read(&path).unwrap_or_default();
    let cached = cached_file(cache, rel, &raw);
    let lines = &cached.lines;
    let wanted = name.rsplit("::").next().unwrap_or(name);
    let mut matches: Vec<_> = cached
        .decls
        .clone()
        .into_iter()
        .filter(|d| name_matches(&d.name, wanted))
        .collect();
    match kind {
        "theorem" => {
            matches.retain(|d| d.kind == "theorem" || d.kind == "lemma");
            if matches.is_empty() {
                errors.push(format!("{tag}: no theorem/lemma {name} in {rel}"));
                return "missing";
            }
        }
        "test" => {
            if matches.is_empty() {
                errors.push(format!("{tag}: no test {name} in {rel}"));
                return "missing";
            }
            if !matches.iter().any(|d| d.is_test) {
                errors.push(format!(
                    "{tag}: {name} in {rel} is not a test (no #[test] / test_ prefix)"
                ));
                return "missing";
            }
            matches.retain(|d| d.is_test);
        }
        _ => {
            if matches.is_empty() {
                errors.push(format!("{tag}: no symbol {name} in {rel}"));
                return "missing";
            }
        }
    }
    if kind == "theorem" {
        let gap = lean_gap();
        for d in &matches {
            let span = strip_lean(&lines[d.start..d.end].join("\n"));
            if gap.is_match(&span) {
                errors.push(format!(
                    "{tag}: {name} span contains sorry/admit; cannot bind as proven"
                ));
                return "invalid";
            }
        }
    }
    let decl_hashes: BTreeSet<String> = matches
        .iter()
        .map(|d| span_hash(lines, d.start, d.end))
        .collect();
    let mut stale = false;
    if !decl_hashes.contains(link.get("decl_sha256").unwrap().as_str().unwrap_or("")) {
        let msg = format!(
            "{tag}: declaration {name} in {rel} changed since binding (decl hash drift); re-read and re-bind"
        );
        if allow_stale {
            warnings.push(msg);
        } else {
            errors.push(msg);
        }
        stale = true;
    }
    if sha256_hex(&raw) != link.get("sha256").unwrap().as_str().unwrap_or("") {
        let msg = format!("{tag}: file {rel} changed since binding");
        if stale {
            // Already failing on the declaration itself.
        } else if strict_file_hash && !allow_stale {
            errors.push(format!("{msg} (strict file hash)"));
            stale = true;
        } else {
            warnings.push(format!(
                "{msg}; declaration unchanged, re-read context then --write-hashes"
            ));
        }
    }
    if stale {
        "stale"
    } else {
        "fresh"
    }
}

fn status_rules(status: &str) -> (&'static [&'static str], &'static [&'static str], bool) {
    // (required links, forbidden links, note required)
    match status {
        "proven" => (&["theorem"], &[], false),
        "mirrored" => (&["theorem", "code", "test"], &[], false),
        "tested" => (&["code", "test"], &["theorem"], false),
        "partial" => (&["theorem"], &[], true),
        "empirical" => (&[], &["theorem"], true),
        // unlinked may still record a mechanism code link.
        _ => (&[], &["theorem", "test"], true),
    }
}

struct LeafResult {
    id: String,
    status: Value,
    links: Vec<(String, String)>, // kind -> state
    link_counts: Vec<(String, usize)>,
}

fn premise_summary(results: &[LeafResult], errors: &[String], warnings: &[String]) -> Value {
    let by_status = |s: &str| {
        results
            .iter()
            .filter(|r| r.status.as_str() == Some(s))
            .count()
    };
    let mut fresh = 0usize;
    let mut stale = 0usize;
    let mut missing = 0usize;
    let mut total_links = 0usize;
    for r in results {
        for (kind, state) in &r.links {
            let count = r
                .link_counts
                .iter()
                .find(|(k, _)| k == kind)
                .map(|(_, c)| *c)
                .unwrap_or(1);
            match state.as_str() {
                "fresh" => fresh += count,
                "stale" => stale += count,
                "missing" | "invalid" => missing += count,
                _ => {}
            }
        }
        total_links += r.link_counts.iter().map(|(_, c)| *c).sum::<usize>();
    }
    let mut unlinked_ids: Vec<String> = results
        .iter()
        .filter(|r| r.status.as_str() == Some("unlinked"))
        .map(|r| r.id.clone())
        .collect();
    unlinked_ids.sort();
    let mut stale_ids: Vec<String> = results
        .iter()
        .filter(|r| r.links.iter().any(|(_, s)| s == "stale"))
        .map(|r| r.id.clone())
        .collect();
    stale_ids.sort();
    Value::Obj(vec![
        ("premise_leaves".into(), Value::usize(results.len())),
        (
            "premise_by_status".into(),
            Value::Obj(
                STATUSES
                    .iter()
                    .map(|s| (s.to_string(), Value::usize(by_status(s))))
                    .collect(),
            ),
        ),
        (
            "premise_discharged".into(),
            Value::usize(DISCHARGED.iter().map(|s| by_status(s)).sum()),
        ),
        (
            "premise_empirical".into(),
            Value::usize(by_status("empirical")),
        ),
        (
            "premise_unlinked".into(),
            Value::usize(by_status("unlinked")),
        ),
        ("premise_links".into(), Value::usize(total_links)),
        ("premise_links_fresh".into(), Value::usize(fresh)),
        ("premise_links_stale".into(), Value::usize(stale)),
        ("premise_links_missing".into(), Value::usize(missing)),
        ("premise_errors".into(), Value::usize(errors.len())),
        ("premise_warnings".into(), Value::usize(warnings.len())),
        ("premise_ok".into(), Value::Bool(errors.is_empty())),
        (
            "premise_unlinked_ids".into(),
            Value::Arr(unlinked_ids.into_iter().map(Value::str).collect()),
        ),
        (
            "premise_stale_ids".into(),
            Value::Arr(stale_ids.into_iter().map(Value::str).collect()),
        ),
    ])
}

fn check_registry(
    data: &Value,
    root: &str,
    strict: bool,
    allow_unlinked: bool,
    allow_stale: bool,
    strict_file_hash: bool,
) -> (Vec<String>, Vec<String>, Value) {
    let mut errors: Vec<String> = Vec::new();
    let mut warnings: Vec<String> = Vec::new();
    if !matches!(data, Value::Obj(_))
        || !data
            .get("schema_version")
            .is_some_and(|v| v.eq_int(SCHEMA_VERSION))
    {
        let errors = vec![format!("registry schema_version must be {SCHEMA_VERSION}")];
        let summary = premise_summary(&[], &errors, &[]);
        return (errors, Vec::new(), summary);
    }
    if let Value::Obj(pairs) = data {
        let mut unknown: Vec<String> = pairs
            .iter()
            .map(|(k, _)| k.clone())
            .filter(|k| !["schema_version", "source", "leaves"].contains(&k.as_str()))
            .collect();
        if !unknown.is_empty() {
            unknown.sort();
            errors.push(format!(
                "registry unknown keys {}",
                Value::Arr(unknown.into_iter().map(Value::str).collect()).py_repr()
            ));
        }
    }
    if let Some(source) = data.get("source").filter(|v| !v.is_null()) {
        let source_ok = matches!(source, Value::Obj(pairs)
            if pairs.iter().all(|(k, _)| k == "file" || k == "sha256"))
            && is_hex64(&source.get("sha256").map(Value::py_str).unwrap_or_default());
        if !source_ok {
            errors.push("source must be {file, sha256}".to_string());
        } else {
            let file = source.get("file");
            let spath = py_join(root, &file.map(Value::py_str).unwrap_or_default());
            if !Path::new(&spath).is_file() {
                errors.push(format!(
                    "source missing file {}",
                    file.map(Value::py_str).unwrap_or_else(|| "None".into())
                ));
            } else if sha256_hex(&std::fs::read(&spath).unwrap_or_default())
                != source.get("sha256").unwrap().as_str().unwrap_or("")
            {
                errors.push(
                    "source document changed since transcription; re-derive leaf list".to_string(),
                );
            }
        }
    }
    let Some(Value::Arr(leaves)) = data.get("leaves") else {
        let errors = vec!["registry leaves must be a list".to_string()];
        let summary = premise_summary(&[], &errors, &[]);
        return (errors, Vec::new(), summary);
    };
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut cache: FileCache = HashMap::new();
    let mut results: Vec<LeafResult> = Vec::new();
    for leaf in leaves {
        if !matches!(leaf, Value::Obj(_)) {
            errors.push("leaf must be an object".to_string());
            continue;
        }
        let Some(leaf_id) = leaf
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        else {
            errors.push("leaf without string id".to_string());
            continue;
        };
        let leaf_id = leaf_id.to_string();
        if seen.contains(&leaf_id) {
            errors.push(format!("{leaf_id}: duplicate leaf id"));
        }
        seen.insert(leaf_id.clone());
        if let Value::Obj(pairs) = leaf {
            let mut unknown: Vec<String> = pairs
                .iter()
                .map(|(k, _)| k.clone())
                .filter(|k| {
                    ![
                        "id",
                        "statement",
                        "status",
                        "theorem",
                        "code",
                        "test",
                        "note",
                        "branch",
                    ]
                    .contains(&k.as_str())
                })
                .collect();
            if !unknown.is_empty() {
                unknown.sort();
                errors.push(format!(
                    "{leaf_id}: unknown keys {} (a typo here would silently unbind)",
                    Value::Arr(unknown.into_iter().map(Value::str).collect()).py_repr()
                ));
            }
        }
        match leaf.get("statement").and_then(Value::as_str) {
            Some(s) if !strip(s).is_empty() => {}
            _ => errors.push(format!("{leaf_id}: statement is required")),
        }
        let blob = dumps(leaf, None, false, true).to_lowercase();
        for claim in FORBIDDEN_CLAIMS {
            if blob.contains(claim) {
                errors.push(format!("{leaf_id}: forbidden claim {claim}"));
            }
        }
        let status_value = leaf.get("status").cloned().unwrap_or(Value::Null);
        let Some(status) = status_value
            .as_str()
            .filter(|s| STATUSES.contains(s))
            .map(str::to_string)
        else {
            errors.push(format!(
                "{leaf_id}: unknown status {}",
                status_value.py_repr()
            ));
            results.push(LeafResult {
                id: leaf_id,
                status: status_value,
                links: Vec::new(),
                link_counts: Vec::new(),
            });
            continue;
        };
        let (required, forbidden, note_needed) = status_rules(&status);
        if note_needed {
            let note = leaf.get("note").map(Value::py_str).unwrap_or_default();
            if strip(&note).is_empty() {
                errors.push(format!(
                    "{leaf_id}: status {status} requires a note saying why / what would discharge it"
                ));
            }
        }
        let mut link_states: Vec<(String, String)> = Vec::new();
        let mut link_counts: Vec<(String, usize)> = Vec::new();
        for kind in LINK_KINDS {
            let link = leaf.get(kind).filter(|v| !v.is_null());
            if required.contains(&kind) && link.is_none() {
                errors.push(format!("{leaf_id}: status {status} requires a {kind} link"));
            }
            if forbidden.contains(&kind) && link.is_some() {
                errors.push(format!(
                    "{leaf_id}: status {status} forbids a {kind} link (reclassify the leaf)"
                ));
            }
            if let Some(link) = link {
                let links: Vec<&Value> = match link {
                    Value::Arr(items) => items.iter().collect(),
                    other => vec![other],
                };
                if links.is_empty() {
                    errors.push(format!("{leaf_id}: {kind} link list empty"));
                }
                let states: Vec<&'static str> = links
                    .iter()
                    .map(|one| {
                        resolve_link(
                            root,
                            &leaf_id,
                            kind,
                            one,
                            &mut errors,
                            &mut warnings,
                            allow_stale,
                            strict_file_hash,
                            &mut cache,
                        )
                    })
                    .collect();
                let state = if !states.is_empty() && states.iter().all(|s| *s == "fresh") {
                    "fresh"
                } else if states.contains(&"stale") {
                    "stale"
                } else if let Some(first) = states.first() {
                    first
                } else {
                    "invalid"
                };
                link_states.push((kind.to_string(), state.to_string()));
                link_counts.push((kind.to_string(), links.len()));
            }
        }
        if status == "empirical" && !leaf.get("test").is_some_and(Value::truthy) {
            errors.push(format!(
                "{leaf_id}: empirical requires a test link as its evidence (code alone is not measurement; else it is unlinked)"
            ));
        }
        if status == "unlinked" && !allow_unlinked {
            errors.push(format!(
                "{leaf_id}: unlinked leaf (gate fails until bound; --allow-unlinked audits only)"
            ));
        }
        if status == "empirical" && strict {
            errors.push(format!("{leaf_id}: empirical leaf under --strict"));
        }
        results.push(LeafResult {
            id: leaf_id,
            status: status_value,
            links: link_states,
            link_counts,
        });
    }
    let summary = premise_summary(&results, &errors, &warnings);
    (errors, warnings, summary)
}

fn refresh_hashes(data: &mut Value, root: &str) -> Vec<String> {
    let mut errors = Vec::new();
    let Some(Value::Arr(leaves)) = data.get_mut("leaves") else {
        // Python: data.get("leaves", []) -- a missing key is an
        // empty loop; a non-list raises and tracebacks (declared).
        if data.get("leaves").is_none() {
            return errors;
        }
        errors.push("leaves must be a list; hashes not written".to_string());
        return errors;
    };
    let mut cache: FileCache = HashMap::new();
    for leaf in leaves.iter_mut() {
        let leaf_id = leaf
            .get("id")
            .map(Value::py_str)
            .unwrap_or_else(|| "None".into());
        for kind in LINK_KINDS {
            // Collect link positions first to satisfy the borrow checker.
            let count = match leaf.get(kind) {
                Some(Value::Arr(items)) => items.len(),
                Some(_) => 1,
                None => 0,
            };
            for index in 0..count {
                let link_snapshot = match leaf.get(kind) {
                    Some(Value::Arr(items)) => items[index].clone(),
                    Some(other) => other.clone(),
                    None => continue,
                };
                if !matches!(link_snapshot, Value::Obj(_)) {
                    continue;
                }
                let rel_value = link_snapshot.get("file").cloned().unwrap_or(Value::Null);
                let name_value = link_snapshot.get("name").cloned().unwrap_or(Value::Null);
                let rel = rel_value.py_str();
                let path = py_join(root, &rel);
                if !Path::new(&path).is_file() {
                    errors.push(format!("{leaf_id}.{kind}: missing {}", rel_value.py_str()));
                    continue;
                }
                let raw = std::fs::read(&path).unwrap_or_default();
                let cached = cached_file(&mut cache, &rel, &raw);
                let wanted_full = name_value.py_str();
                let wanted = wanted_full.rsplit("::").next().unwrap_or(&wanted_full);
                let mut matches: Vec<_> = cached
                    .decls
                    .clone()
                    .into_iter()
                    .filter(|d| name_matches(&d.name, wanted))
                    .collect();
                if kind == "theorem" {
                    matches.retain(|d| d.kind == "theorem" || d.kind == "lemma");
                }
                if kind == "test" {
                    let tests: Vec<_> = matches.iter().filter(|d| d.is_test).cloned().collect();
                    if !tests.is_empty() {
                        matches = tests;
                    }
                }
                let Some(first) = matches.first() else {
                    errors.push(format!(
                        "{leaf_id}.{kind}: no {} in {}; hashes not written",
                        name_value.py_str(),
                        rel_value.py_str()
                    ));
                    continue;
                };
                let file_hash = sha256_hex(&raw);
                let decl_hash = span_hash(&cached.lines, first.start, first.end);
                let link_mut = match leaf.get_mut(kind) {
                    Some(Value::Arr(items)) => &mut items[index],
                    Some(other) => other,
                    None => continue,
                };
                link_mut.set("sha256", Value::str(file_hash));
                link_mut.set("decl_sha256", Value::str(decl_hash));
            }
        }
    }
    errors
}

const OPTIONS: &[OptSpec] = &[
    OptSpec {
        long: "root",
        metavar: Some("ROOT"),
        help: "paths in registry are relative to this directory",
    },
    OptSpec {
        long: "json",
        metavar: None,
        help: "print machine summary JSON (Atlas fields)",
    },
    OptSpec {
        long: "strict",
        metavar: None,
        help: "also fail empirical leaves",
    },
    OptSpec {
        long: "strict-file-hash",
        metavar: None,
        help: "file-hash drift fails even if the bound declaration is unchanged",
    },
    OptSpec {
        long: "allow-unlinked",
        metavar: None,
        help: "audit only: report unlinked without failing",
    },
    OptSpec {
        long: "allow-stale-hash",
        metavar: None,
        help: "audit only: report hash drift without failing",
    },
    OptSpec {
        long: "write-hashes",
        metavar: None,
        help: "refresh hashes after re-reading; refuses dangling links",
    },
];

fn utf8_decode_error(bytes: &[u8]) -> String {
    // Python UnicodeDecodeError str for utf-8.
    match std::str::from_utf8(bytes) {
        Ok(_) => String::new(),
        Err(e) => {
            let pos = e.valid_up_to();
            let byte = bytes.get(pos).copied().unwrap_or(0);
            let reason = match e.error_len() {
                None => "unexpected end of data",
                Some(_) if byte < 0x80 => "invalid start byte",
                Some(_) if (0x80..0xc0).contains(&byte) => "invalid start byte",
                Some(_) => "invalid continuation byte",
            };
            format!("'utf-8' codec can't decode byte 0x{byte:02x} in position {pos}: {reason}")
        }
    }
}

fn main() {
    std::process::exit(run());
}

fn run() -> i32 {
    let spec = Spec {
        prog: "check_premise_registry.py",
        description: "Premise-registry gate: every sculpting leaf is bound to evidence.",
        positional: Some((
            "registry",
            "premise registry JSON (default: <root>/proof-map/premise-registry.json)",
        )),
        options: OPTIONS,
    };
    let argv: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let args = match parse(&spec, &argv) {
        ParseOutcome::Ok(p) => p,
        ParseOutcome::Help => return 0,
        ParseOutcome::Error => return 2,
    };
    let root_arg = args.value("root").filter(|s| !s.is_empty());
    let registry = if let Some(reg) = args.positional.as_deref().filter(|s| !s.is_empty()) {
        reg.to_string()
    } else if let Some(root) = root_arg {
        py_join(&py_join(root, "proof-map"), "premise-registry.json")
    } else {
        // Product layout: this checker lives in tools/, the registry
        // in proof-map/ beside it.  Python resolves __file__; the
        // Rust binary resolves its own executable path, so placing
        // the binary in tools/ gives the same default.
        let exe = std::env::current_exe()
            .and_then(std::fs::canonicalize)
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_default();
        py_join(
            &py_join(&py_parent(&py_parent(&exe)), "proof-map"),
            "premise-registry.json",
        )
    };
    let registry_display = py_path_str(&registry);
    let root = if let Some(root) = root_arg {
        root.to_string()
    } else if py_name(&py_parent(&registry)) == "proof-map" {
        py_parent(&py_parent(&registry))
    } else {
        py_parent(&registry)
    };
    let raw = match std::fs::read(&registry) {
        Ok(bytes) => bytes,
        Err(e) => {
            eprintln!(
                "FAIL cannot read registry {registry_display}: {}",
                os_error_str(&e, &registry_display)
            );
            return 2;
        }
    };
    let text = match String::from_utf8(raw.clone()) {
        Ok(t) => t,
        Err(_) => {
            eprintln!(
                "FAIL cannot read registry {registry_display}: {}",
                utf8_decode_error(&raw)
            );
            return 2;
        }
    };
    let mut data = match json_parse(&text) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("FAIL cannot read registry {registry_display}: {}", e.0);
            return 2;
        }
    };
    if args.flag("write-hashes") {
        let errs = refresh_hashes(&mut data, &root);
        if !errs.is_empty() {
            for err in &errs {
                eprintln!("FAIL {err}");
            }
            return 1;
        }
        let written = dumps(&data, Some(1), false, false) + "\n";
        if let Err(e) = std::fs::write(&registry, written) {
            eprintln!("FAIL {}", os_error_str(&e, &registry_display));
            return 1;
        }
        println!("hashes refreshed in {registry_display}; re-run without --write-hashes to gate");
        return 0;
    }
    let (errors, warnings, mut summary) = check_registry(
        &data,
        &root,
        args.flag("strict"),
        args.flag("allow-unlinked"),
        args.flag("allow-stale-hash"),
        args.flag("strict-file-hash"),
    );
    summary.set("premise_registry", Value::str(py_name(&registry)));
    if args.flag("json") {
        println!("{}", dumps(&summary, Some(1), true, true));
    } else {
        let get = |k: &str| {
            summary
                .get(k)
                .map(Value::py_str)
                .unwrap_or_else(|| "0".into())
        };
        println!(
            "leaves: {} (discharged {})",
            get("premise_leaves"),
            get("premise_discharged")
        );
        let by = summary
            .get("premise_by_status")
            .cloned()
            .unwrap_or(Value::Null);
        println!(
            "status: {}",
            STATUSES
                .iter()
                .map(|s| format!(
                    "{s}={}",
                    by.get(s).map(Value::py_str).unwrap_or_else(|| "0".into())
                ))
                .collect::<Vec<_>>()
                .join(", ")
        );
        println!(
            "links: {} fresh={} stale={} missing={}",
            get("premise_links"),
            get("premise_links_fresh"),
            get("premise_links_stale"),
            get("premise_links_missing")
        );
    }
    for warn in &warnings {
        println!("WARNING {warn}");
    }
    if !errors.is_empty() {
        for err in &errors {
            eprintln!("FAIL {err}");
        }
        return 1;
    }
    if !args.flag("json") {
        println!(
            "PREMISE REGISTRY OK: every leaf bound and fresh; binding is not executable proof"
        );
    }
    0
}
