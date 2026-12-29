//! Std-only Rust conversion of tools/check_proof_map.py.
//! Same CLI, exit codes, and stdout/stderr text.  Malformed-manifest
//! crashes (Python tracebacks) become a one-line stderr message with
//! the same exit code 1; see REPORT.md.

use mizan_gates_a::*;
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;

const ALLOWED: [&str; 5] = [
    "direct-model",
    "partial-model",
    "bounded-formal",
    "empirical-only",
    "interface-only",
];
const FORBIDDEN_CLAIMS: [&str; 3] = ["executable-proven", "binary-proven", "fully-proven-rust"];

/// Strict whole-manifest schema (silent-green rung 8,
/// 2026-12-28, yellow LOCK bars 1-2; entry core from rung 7;
/// rung 9 bars 1-2 add the `schema` value pin and the entry
/// value-type table): the exact key sets the honest manifest
/// carries (7 top-level keys, 5 `levels` keys, 12 entry keys;
/// 194/194 entries at rung10 introduction; 234 at rung11). Anything else is rejected
/// by name instead of silently ignored: unknown top-level /
/// `levels` / entry keys (including the legacy entry `tests`
/// key at any value, which rode along unread beside
/// `declared_test_marker_lines`, even as `tests=999`, and could
/// be read by an outside consumer as the test count the rename
/// abolished), missing required keys at every level, wrong
/// types for the top-level fields (`schema` exactly integer 1
/// — rung 9 bar 1: `2`, `0`, `-1`, `1.0`, `true`, and `"1"`
/// are all named FAILs, only the integer token `1` passes;
/// `snapshot` / `theory_note` / `canonical_lean` strings;
/// `theory_lean_files` array of strings; `levels` object of
/// strings; `entries` array), entry value types for all 12
/// keys (rung 9 bar 2: 7 string keys, 3 non-negative-integer
/// keys, 2 string-array keys with every element judged by
/// index — `capability:999` stringification in cards is no
/// longer a declared hole, and `--write-cards` writes nothing
/// while any strict-schema FAIL stands, so a bad manifest
/// cannot be laundered into cards), and duplicate JSON keys in
/// any object anywhere in the manifest, nested values
/// included, named by path + key (the GatesA parser preserves
/// duplicates and `get_last` would silently keep only the
/// last). Declared depth limit: beyond the parser's nesting
/// cap the manifest does not parse at all, so plants inside
/// that unparseable structure cannot be individually named;
/// the whole manifest is instead rejected by a named FAIL
/// (strict schema, nesting depth), with any unknown/duplicate
/// top-level keys still named by an iterative text pre-scan
/// that has no depth cap. Adding a legitimate key means
/// adding it here in the same reviewed change that regenerates
/// the manifest; there is no silent-ignore path. Type-check
/// scope (rung 9 lock): JSON type plus integer sign/form only;
/// empty string / empty array / `0` pass the type check, and
/// content rules belong to their own named gates.
const ENTRY_KEYS: [&str; 12] = [
    "source",
    "card",
    "crate",
    "lines",
    "functions",
    "declared_test_marker_lines",
    "sha256",
    "level",
    "lean",
    "capability",
    "gap",
    "verify",
];

/// Entry value-type table (rung 9 bar 2): the 12 entry keys
/// partitioned by declared JSON type, no key exempt. A unit
/// test pins that the three lists partition `ENTRY_KEYS`.
const ENTRY_STRING_KEYS: [&str; 7] = [
    "source",
    "card",
    "crate",
    "sha256",
    "level",
    "capability",
    "gap",
];
const ENTRY_NONNEG_INT_KEYS: [&str; 3] = ["lines", "functions", "declared_test_marker_lines"];
const ENTRY_STRING_ARRAY_KEYS: [&str; 2] = ["lean", "verify"];

/// Exact top-level key set (rung 8 bar 1), all required.
const TOP_KEYS: [&str; 7] = [
    "schema",
    "snapshot",
    "canonical_lean",
    "levels",
    "entries",
    "theory_lean_files",
    "theory_note",
];

/// Keys occurring more than once in a JSON object, each named
/// once, in order of its second occurrence.
fn duplicate_keys(pairs: &[(String, Json)]) -> Vec<String> {
    let mut seen: Vec<&str> = Vec::new();
    let mut dups: Vec<String> = Vec::new();
    for (key, _) in pairs {
        if seen.iter().any(|k| *k == key.as_str()) {
            if !dups.iter().any(|k| k == key) {
                dups.push(key.clone());
            }
        } else {
            seen.push(key.as_str());
        }
    }
    dups
}

/// JSON type name for named type FAILs. A boolean is not an
/// integer here, whatever Python `isinstance` says.
fn json_type(value: &Json) -> &'static str {
    match value {
        Json::Null => "null",
        Json::Bool(_) => "boolean",
        Json::Int(_) => "integer",
        Json::Float(_) => "float",
        Json::RawNum(_, true) => "integer",
        Json::RawNum(_, false) => "float",
        Json::Str(_) => "string",
        Json::Arr(_) => "array",
        Json::Obj(_) => "object",
    }
}

/// Actual type + value for named type FAILs (rung 9 bars
/// 1-2: the output names expected type, actual type, and
/// actual value). Scalars are shown by value (strings
/// truncated past 64 chars so a planted megabyte string
/// cannot flood the FAIL line); containers by type only.
fn describe_value(value: &Json) -> String {
    match value {
        Json::Null => "null".to_string(),
        Json::Bool(b) => format!("boolean {}", b),
        Json::Int(text) => format!("integer {}", text),
        Json::Float(f) => format!("float {:?}", f),
        Json::RawNum(raw, true) => format!("integer {}", raw),
        Json::RawNum(raw, false) => format!("float {}", raw),
        Json::Str(s) => {
            if s.chars().count() > 64 {
                let head: String = s.chars().take(64).collect();
                format!("string \"{}...\" ({} chars)", head, s.chars().count())
            } else {
                format!("string \"{}\"", s)
            }
        }
        Json::Arr(_) => "array".to_string(),
        Json::Obj(_) => "object".to_string(),
    }
}

/// Rung 9 bar 1 pin: `schema` is exactly integer 1. Only the
/// integer token `1` passes — the GatesA parser preserves the
/// raw number token, so `1.0` / `1e0` (float syntax), `01`
/// (non-canonical integer token the lax parser accepts), `2`,
/// `0`, `-1`, booleans, and `"1"` all fail the pin by name.
fn is_exactly_integer_one(value: &Json) -> bool {
    match value {
        Json::Int(text) => text == "1",
        Json::RawNum(raw, true) => raw == "1",
        _ => false,
    }
}

/// Rung 9 bar 2 integer keys: a non-negative integer token
/// only. Canonical form required (`0`, or a non-zero digit
/// followed by digits): negative values, `-0`, `01`-style
/// leading zeros, float syntax (`1.0`, `1e2`), booleans, and
/// strings all fail; `0` passes. Judged on the token text,
/// not an `i64` parse, so a huge positive integer still
/// passes the type check (the count comparison then names
/// the mismatch separately).
fn is_nonneg_int(value: &Json) -> bool {
    let token = match value {
        Json::Int(text) => text.as_str(),
        Json::RawNum(raw, true) => raw.as_str(),
        _ => return false,
    };
    token == "0"
        || (token.starts_with(|c: char| ('1'..='9').contains(&c))
            && token.bytes().all(|b| b.is_ascii_digit()))
}

/// Duplicate keys in every object at or below `value`, named
/// by path + key. The caller walks each manifest value with
/// its path and handles the top level, the `levels` object,
/// and entry objects itself (their duplicate messages keep
/// the rung-7 wording), so no duplicate is reported twice.
fn nested_duplicate_errors(value: &Json, path: &str, errors: &mut Vec<String>) {
    match value {
        Json::Obj(pairs) => {
            for key in duplicate_keys(pairs) {
                errors.push(format!(
                    "proof-map.json: duplicate JSON key '{}' at {} rejected (strict schema)",
                    key, path
                ));
            }
            for (key, child) in pairs {
                nested_duplicate_errors(child, &format!("{}.{}", path, key), errors);
            }
        }
        Json::Arr(items) => {
            for (index, child) in items.iter().enumerate() {
                nested_duplicate_errors(child, &format!("{}[{}]", path, index), errors);
            }
        }
        _ => {}
    }
}

/// `levels` schema for one occurrence of the top-level
/// `levels` value: object type, exact 5-key set (unknown and
/// missing named), string values, duplicates in `levels`
/// itself and in any nested value below it.
fn levels_schema_errors(levels: &Json, errors: &mut Vec<String>) {
    let Some(pairs) = levels.as_obj() else {
        errors.push(format!(
            "proof-map.json: top-level key 'levels' must be an object, found {} (strict schema)",
            json_type(levels)
        ));
        nested_duplicate_errors(levels, "levels", errors);
        return;
    };
    for key in duplicate_keys(pairs) {
        errors.push(format!(
            "proof-map.json: duplicate JSON key '{}' in 'levels' rejected (strict schema)",
            key
        ));
    }
    let mut judged: Vec<&str> = Vec::new();
    for (key, value) in pairs {
        if !judged.iter().any(|k| *k == key.as_str()) {
            judged.push(key.as_str());
            if !ALLOWED.iter().any(|k| *k == key.as_str()) {
                errors.push(format!(
                    "proof-map.json: unknown 'levels' key '{}' rejected (strict schema)",
                    key
                ));
            }
        }
        if ALLOWED.iter().any(|k| *k == key.as_str()) && value.as_str().is_none() {
            errors.push(format!(
                "proof-map.json: 'levels' key '{}' must be a string, found {} (strict schema)",
                key,
                json_type(value)
            ));
        }
        nested_duplicate_errors(value, &format!("levels.{}", key), errors);
    }
    for key in ALLOWED {
        if !judged.iter().any(|k| *k == key) {
            errors.push(format!(
                "proof-map.json: missing required 'levels' key '{}' (strict schema)",
                key
            ));
        }
    }
}

/// Entry schema for one occurrence of the top-level `entries`
/// value: array type, per entry object type, exact 12-key set
/// (legacy `tests`, unknown, and missing named), value types
/// for all 12 keys (rung 9 bar 2, every occurrence judged, so
/// a wrong-typed shadowed duplicate is named too), duplicates
/// in the entry and in any nested value below it.
fn entries_schema_errors(entries_value: &Json, errors: &mut Vec<String>) {
    let Some(entries) = entries_value.as_arr() else {
        errors.push(format!(
            "proof-map.json: top-level key 'entries' must be an array, found {} (strict schema)",
            json_type(entries_value)
        ));
        nested_duplicate_errors(entries_value, "entries", errors);
        return;
    };
    for (index, entry) in entries.iter().enumerate() {
        let Some(pairs) = entry.as_obj() else {
            errors.push(format!(
                "entries[{}]: entry is not a JSON object (found {}) (strict schema)",
                index,
                json_type(entry)
            ));
            nested_duplicate_errors(entry, &format!("entries[{}]", index), errors);
            continue;
        };
        let label = entry
            .get_last("source")
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
            .unwrap_or_else(|| format!("entries[{}]", index));
        // Each distinct key judged once, in first-appearance
        // order; duplicates are named separately below.
        let mut judged: Vec<&str> = Vec::new();
        for (key, value) in pairs {
            if !judged.iter().any(|k| *k == key.as_str()) {
                judged.push(key.as_str());
                if key == "tests" {
                    errors.push(format!(
                        "{}: legacy entry key 'tests' rejected at any value (strict schema; \
                         'declared_test_marker_lines' is not a test count)",
                        label
                    ));
                } else if !ENTRY_KEYS.iter().any(|k| *k == key.as_str()) {
                    errors.push(format!(
                        "{}: unknown entry key '{}' rejected (strict schema)",
                        label, key
                    ));
                }
            }
            // Value types (rung 9 bar 2), judged for every
            // occurrence, not only the first: entry, key,
            // expected type, and actual type + value named,
            // plus the element index for array elements. No
            // coercion: a number where a string belongs is a
            // named FAIL here, never stringified into a card.
            if ENTRY_STRING_KEYS.iter().any(|k| *k == key.as_str()) {
                if value.as_str().is_none() {
                    errors.push(format!(
                        "{}: entry key '{}' must be a string, found {} (strict schema)",
                        label,
                        key,
                        describe_value(value)
                    ));
                }
            } else if ENTRY_NONNEG_INT_KEYS.iter().any(|k| *k == key.as_str()) {
                if !is_nonneg_int(value) {
                    errors.push(format!(
                        "{}: entry key '{}' must be a non-negative integer, found {} \
                         (strict schema)",
                        label,
                        key,
                        describe_value(value)
                    ));
                }
            } else if ENTRY_STRING_ARRAY_KEYS.iter().any(|k| *k == key.as_str()) {
                match value.as_arr() {
                    Some(items) => {
                        for (elem_index, item) in items.iter().enumerate() {
                            if item.as_str().is_none() {
                                errors.push(format!(
                                    "{}: entry key '{}[{}]' must be a string, found {} \
                                     (strict schema)",
                                    label,
                                    key,
                                    elem_index,
                                    describe_value(item)
                                ));
                            }
                        }
                    }
                    None => {
                        errors.push(format!(
                            "{}: entry key '{}' must be an array of strings, found {} \
                             (strict schema)",
                            label,
                            key,
                            describe_value(value)
                        ));
                    }
                }
            }
            nested_duplicate_errors(value, &format!("entries[{}].{}", index, key), errors);
        }
        for key in ENTRY_KEYS {
            if !judged.iter().any(|k| *k == key) {
                errors.push(format!(
                    "{}: missing required entry key '{}' (strict schema)",
                    label, key
                ));
            }
        }
        for key in duplicate_keys(pairs) {
            errors.push(format!(
                "{}: duplicate JSON key '{}' in entry rejected (strict schema)",
                label, key
            ));
        }
    }
}

/// Strict-schema FAIL lines for the whole manifest (rung 8
/// bars 1-2). Pure over the parsed manifest so it is
/// unit-testable; the caller merges these into the gate's
/// error list first, so each one surfaces as a named
/// `FAIL ...` line and exit 1, and no later fault in `run`
/// may discard them. Every occurrence of a duplicated
/// top-level key is checked, not only the `get_last` one, so
/// a plant in a shadowed first copy is still named.
fn strict_schema_errors(data: &Json) -> Vec<String> {
    let mut errors = Vec::new();
    let Some(pairs) = data.as_obj() else {
        errors.push(format!(
            "proof-map.json: top level is not a JSON object (found {}); \
             manifest must be an object with required top-level keys {} (strict schema)",
            json_type(data),
            TOP_KEYS.join(", ")
        ));
        nested_duplicate_errors(data, "top level", &mut errors);
        return errors;
    };
    for key in duplicate_keys(pairs) {
        errors.push(format!(
            "proof-map.json: duplicate JSON key '{}' at top level rejected (strict schema)",
            key
        ));
    }
    let mut judged: Vec<&str> = Vec::new();
    for (key, value) in pairs {
        if !judged.iter().any(|k| *k == key.as_str()) {
            judged.push(key.as_str());
            if !TOP_KEYS.iter().any(|k| *k == key.as_str()) {
                errors.push(format!(
                    "proof-map.json: unknown top-level key '{}' rejected (strict schema)",
                    key
                ));
            }
        }
        match key.as_str() {
            "schema" => {
                // Rung 9 bar 1: exactly integer 1, every
                // occurrence judged (a shadowed first copy
                // with `schema:2` beside a later `schema:1`
                // is named, not silently kept by `get_last`).
                if !is_exactly_integer_one(value) {
                    errors.push(format!(
                        "proof-map.json: top-level key 'schema' must be exactly integer 1, \
                         found {} (strict schema)",
                        describe_value(value)
                    ));
                }
                nested_duplicate_errors(value, "schema", &mut errors);
            }
            "snapshot" | "theory_note" | "canonical_lean" => {
                if value.as_str().is_none() {
                    errors.push(format!(
                        "proof-map.json: top-level key '{}' must be a string, \
                         found {} (strict schema)",
                        key,
                        json_type(value)
                    ));
                }
                nested_duplicate_errors(value, key, &mut errors);
            }
            "theory_lean_files" => match value.as_arr() {
                Some(items) => {
                    for (index, item) in items.iter().enumerate() {
                        if item.as_str().is_none() {
                            errors.push(format!(
                                "proof-map.json: 'theory_lean_files[{}]' must be a string, \
                                 found {} (strict schema)",
                                index,
                                json_type(item)
                            ));
                        }
                        nested_duplicate_errors(
                            item,
                            &format!("theory_lean_files[{}]", index),
                            &mut errors,
                        );
                    }
                }
                None => {
                    errors.push(format!(
                        "proof-map.json: top-level key 'theory_lean_files' must be an array \
                         of strings, found {} (strict schema)",
                        json_type(value)
                    ));
                    nested_duplicate_errors(value, "theory_lean_files", &mut errors);
                }
            },
            "levels" => levels_schema_errors(value, &mut errors),
            "entries" => entries_schema_errors(value, &mut errors),
            _ => nested_duplicate_errors(value, key, &mut errors),
        }
    }
    for key in TOP_KEYS {
        if !judged.iter().any(|k| *k == key) {
            errors.push(format!(
                "proof-map.json: missing required top-level key '{}' (strict schema)",
                key
            ));
        }
    }
    errors
}

/// Card path containment (silent-green rung 10 bar 1,
/// 2026-12-28, yellow LOCK): every entry's `card` value must
/// be a relative path whose resolved location lies strictly
/// inside the canonical gate root. The rung-9 blind plant
/// `card: "../escape.md"` under `--write-cards` was named
/// FAIL for another reason yet still written outside the
/// root, because the write path was `root.join(card_rel)`
/// with no containment check and writes were gated on
/// `schema_clean` only. Now containment is judged in both
/// modes (an escaping read path is the same hole), any
/// containment FAIL blocks ALL card writes in that run, and
/// card reads/writes/link checks use only the resolved path
/// returned here, never the raw joined path.
///
/// Repair 2 (yellow ADDENDUM §3(a), before any Phase B
/// measurement; freeze `09dfb247...` rejected for Phase B):
/// containment alone still let a schema-clean manifest point
/// `card` inside the root at a non-card file (`README.md`, a
/// `.rs` source, the denominator lock, FACTS) and
/// `--write-cards` would overwrite it — the same
/// destructive-write defect class, merely inside the root.
/// So the resolved path must ALSO match the proof-card shape
/// `crates/<one component>/proof/<one or more components>.md`,
/// judged on the resolved path, not the raw string: an
/// internal `..` or symlinked parent/file resolving to a
/// proof-card path still passes, resolving inside to
/// anything else is a named shape FAIL in both modes and
/// blocks ALL writes in that run (same all-or-nothing
/// discipline). Honest cost at rung10: 194/194 then-current cards already
/// match the shape.
///
/// Resolution is component-wise against the canonical root,
/// simulating filesystem traversal: existing components are
/// checked one at a time, symlink components (parent or the
/// card file itself, absolute or relative target, dangling
/// included) are expanded in place, `..` pops the resolved
/// prefix (so `link/../escape.md` with `link` symlinked
/// outside resolves outside, not lexically inside), and a
/// non-existent tail is normalized lexically against the
/// canonical nearest existing ancestor — every later
/// component is still existence-checked, so popping back
/// from a non-existent tail onto a symlinked component
/// cannot smuggle it past. The final resolved path must
/// satisfy component-wise `starts_with(canonical_root)` and
/// differ from the root itself (strictly inside; a
/// prefix-sibling `root2` never passes). An internal `..`
/// or a symlinked parent that resolves inside the root is
/// allowed: containment is judged on the resolved path, not
/// on substrings. Form rules fail closed even where the
/// measuring OS would treat them as ordinary names, so the
/// manifest stays relative/portable: absolute paths (even
/// pointing inside), UNC `//server/share/...`, Windows
/// drive-letter `C:/...`, backslash separators, empty
/// string, control characters, and a trailing slash
/// (directory form). A resolved path that exists as a
/// directory or other non-regular file, or that traverses
/// an existing non-directory, is likewise a named FAIL.
/// Declared residual (lock literature line): a concurrent
/// filesystem attacker swapping a symlink between this
/// check and the write (TOCTOU) is out of this rung's
/// threat model (threat = manifest author); closing it
/// would need dir-fd/capability writes, not taken here.
enum PathToken {
    Parent,
    Normal(std::ffi::OsString),
}

/// Form rules shared by `card` (bar 1) and `source` (bar 6):
/// fail closed even where the measuring OS would treat them
/// as ordinary names, so the manifest stays relative and
/// portable. Reasons never print a resolved or candidate
/// filesystem path: a failing adjacent value must not leak
/// an outside absolute path (oracle closure, ADDENDUM6
/// section 1(b)/2).
fn relative_path_form_error(raw: &str, noun: &str) -> Option<String> {
    if raw.is_empty() {
        return Some(format!(
            "empty {noun} path; {noun} must be a relative path strictly inside the gate root"
        ));
    }
    if raw.chars().any(|c| c.is_control()) {
        return Some(format!(
            "control character in {noun} path form; {noun} must be a plain relative path"
        ));
    }
    if raw.contains('\\') {
        return Some(format!(
            "backslash separator form in {noun} path; {noun} must use '/' relative form"
        ));
    }
    let bytes = raw.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return Some(format!(
            "windows drive-letter form in {noun} path; {noun} must be a relative path"
        ));
    }
    if raw.starts_with("//") {
        return Some(format!(
            "UNC absolute form in {noun} path; {noun} must be a relative path strictly \
             inside the gate root"
        ));
    }
    if raw.starts_with('/') || Path::new(raw).is_absolute() {
        return Some(format!(
            "absolute {noun} path; {noun} must be a relative path strictly inside the \
             gate root, absolute paths fail even when they point inside"
        ));
    }
    if raw.ends_with('/') {
        return Some(format!(
            "trailing slash directory form in {noun} path; {noun} must name a file \
             strictly inside the gate root"
        ));
    }
    None
}

fn path_tokens(raw: &str) -> VecDeque<PathToken> {
    let mut queue: VecDeque<PathToken> = VecDeque::new();
    for part in raw.split('/') {
        match part {
            "" | "." => {}
            ".." => queue.push_back(PathToken::Parent),
            name => queue.push_back(PathToken::Normal(std::ffi::OsString::from(name))),
        }
    }
    queue
}

/// Component-wise resolution against the canonical root,
/// simulating filesystem traversal (bar 1 semantics, reused
/// for bar 6 per ADDENDUM6 section 2): existing components
/// are checked one at a time, symlink components (parent or
/// final, absolute or relative target, dangling included)
/// are expanded in place, `..` pops the resolved prefix (so
/// `link/../x` through an outside symlink resolves outside,
/// not lexically inside), and every later component is still
/// existence-checked, so popping back from a non-existent
/// tail onto a symlinked component cannot smuggle it past.
/// More than 40 expansions fails closed; traversal through
/// an existing non-directory fails by name. This only ever
/// `symlink_metadata`/`read_link`s components on the
/// resolution path; it never reads, hashes, counts, or
/// existence-probes the final target through the raw joined
/// path, and its reasons name no filesystem path, so a
/// failing value discloses neither an outside location nor
/// whether an outside target exists.
fn resolve_tokens(
    root_canon: &Path,
    mut queue: VecDeque<PathToken>,
    noun: &str,
) -> Result<PathBuf, String> {
    let mut resolved: PathBuf = root_canon.to_path_buf();
    let mut expansions: usize = 0;
    while let Some(token) = queue.pop_front() {
        match token {
            PathToken::Parent => {
                resolved.pop();
            }
            PathToken::Normal(name) => {
                let candidate = resolved.join(&name);
                match std::fs::symlink_metadata(&candidate) {
                    Ok(md) if md.file_type().is_symlink() => {
                        expansions += 1;
                        if expansions > 40 {
                            return Err(format!(
                                "symlink loop during {noun} containment resolution; \
                                 containment cannot be verified"
                            ));
                        }
                        let target = std::fs::read_link(&candidate).map_err(|_| {
                            format!(
                                "cannot read a symlink during {noun} containment \
                                 resolution; containment cannot be verified"
                            )
                        })?;
                        let mut expanded: VecDeque<PathToken> = VecDeque::new();
                        if target.is_absolute() {
                            resolved = PathBuf::from("/");
                        }
                        for component in target.components() {
                            match component {
                                Component::ParentDir => expanded.push_back(PathToken::Parent),
                                Component::Normal(part) => {
                                    expanded.push_back(PathToken::Normal(part.to_os_string()))
                                }
                                Component::CurDir | Component::RootDir | Component::Prefix(_) => {}
                            }
                        }
                        expanded.extend(queue);
                        queue = expanded;
                    }
                    Ok(md) => {
                        if !queue.is_empty() && !md.is_dir() {
                            return Err(format!(
                                "{noun} path traverses existing non-directory; {noun} must \
                                 name a file strictly inside the gate root"
                            ));
                        }
                        resolved = candidate;
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        resolved = candidate;
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotADirectory => {
                        return Err(format!(
                            "{noun} path traverses existing non-directory; {noun} must \
                             name a file strictly inside the gate root"
                        ));
                    }
                    Err(_) => {
                        return Err(format!(
                            "cannot verify {noun} containment during resolution"
                        ));
                    }
                }
            }
        }
    }
    Ok(resolved)
}

/// Strict containment of a resolved path inside the
/// canonical root, component-wise (`starts_with`), so a
/// prefix-sibling `root2` never passes and the root itself
/// is rejected. Returns the resolved relative components
/// on success. The reason names no path (oracle closure).
fn contained_rel_parts(
    root_canon: &Path,
    resolved: &Path,
    noun: &str,
) -> Result<Vec<std::ffi::OsString>, String> {
    if resolved == root_canon {
        return Err("resolved path is the gate root itself, not strictly inside it".to_string());
    }
    if !resolved.starts_with(root_canon) {
        return Err(format!(
            "resolved {noun} path is not strictly inside the gate root (containment)"
        ));
    }
    let rel = resolved.strip_prefix(root_canon).map_err(|_| {
        format!("resolved {noun} path is not strictly inside the gate root (containment)")
    })?;
    rel.components()
        .map(|component| match component {
            Component::Normal(part) => Some(part.to_os_string()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| {
            format!("resolved {noun} path is not strictly inside the gate root (containment)")
        })
}

fn resolve_card_path(root_canon: &Path, card_rel: &str) -> Result<PathBuf, String> {
    if let Some(reason) = relative_path_form_error(card_rel, "card") {
        return Err(reason);
    }
    let resolved = resolve_tokens(root_canon, path_tokens(card_rel), "card")?;
    let parts = contained_rel_parts(root_canon, &resolved, "card")?;
    match std::fs::metadata(&resolved) {
        Ok(md) => {
            if !md.is_file() {
                return Err(
                    "resolved card path exists and is not a regular file; card must name \
                     a file strictly inside the gate root"
                        .to_string(),
                );
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(_) => {
            return Err("cannot verify card containment at the resolved path".to_string());
        }
    }
    // Proof-card shape (repair 2, ADDENDUM section 3(a)):
    // judged on the resolved path relative to the canonical
    // root, so a raw string that looks like a proof card but
    // resolves (via `..` or a symlink) to a non-card inside
    // file fails, and a raw alias resolving to a proof card
    // passes. Shape: `crates/<one component>/proof/` then
    // one or more components, the last ending in `.md` with
    // a non-empty stem.
    let shape_ok = parts.len() >= 4
        && parts[0] == "crates"
        && parts[2] == "proof"
        && parts[parts.len() - 1]
            .to_str()
            .map(|name| name.len() > ".md".len() && name.ends_with(".md"))
            .unwrap_or(false);
    if !shape_ok {
        return Err("resolved card path does not match proof-card shape \
             crates/<crate>/proof/<one or more components>.md; card must resolve to a \
             proof card, not another inside file (card shape)"
            .to_string());
    }
    Ok(resolved)
}

/// Adjacent containment-or-shape (silent-green rung 10
/// bar 6, 2026-12-28, yellow ADDENDUM6 section 2): the
/// blind review refuted the central claim through adjacent
/// escapes the card rule did not cover — an escaped `lean`
/// or `theory_lean_files` value, a Lean file symlinked
/// outside, a source file or directory symlinked outside
/// all produced a full gate PASS with the certified content
/// outside the root, and an escaped `source` value leaked
/// the outside file's exact counts and acted as a
/// hash-confirmation oracle. Bar 6 judges every `source`
/// occurrence, every `lean` element, and every
/// `theory_lean_files` element, in both modes, before any
/// dependent read, existence check, hash, count, coverage
/// comparison, or card write uses the value; any bar 6 or
/// walk FAIL blocks ALL card writes in that run, and
/// `--allow-stale-hash` never downgrades one. A failing
/// value is never read, hashed, counted, or
/// existence-probed through the raw joined path, and its
/// FAIL line names the entry (or `theory layer`), the key,
/// the raw value, and the reason only — never the resolved
/// outside path, outside counts, or any line distinguishing
/// outside existence, content, or hash match (oracle
/// closure). Symlinks are in the threat model (committable
/// through git); hardlink, bind-mount, and TOCTOU
/// filesystem planting are the declared excluded residuals,
/// and `canonical_lean` / `snapshot` / `theory_note` /
/// `verify` strings plus existing-card link existence are
/// the named section 2.3 residuals, not claimed closed.

/// `source` (ADDENDUM6 section 2.1): resolved strictly
/// inside the canonical root, resolved shape
/// `crates/<one component>/<directory>/.../<file>.rs`
/// (at least four components, so `crates/x/a.rs` at depth 3
/// and `crates/<x>.rs` certify no segment; depth and the
/// third component are otherwise free — `src/`, `tests/`,
/// `examples/`, nested subdirectories are honest), the
/// resolved crate component equal to the entry `crate`
/// string when `crate` is a string, and the resolved path
/// existing as a regular file (missing, directory, FIFO,
/// or other non-regular is a named FAIL; a source is an
/// input, never created by the gate). An internal `..` or
/// re-entry resolving to the honest segment passes:
/// containment is judged on the resolved path.
fn resolve_source_path(
    root_canon: &Path,
    source_rel: &str,
    crate_name: Option<&str>,
) -> Result<PathBuf, String> {
    if let Some(reason) = relative_path_form_error(source_rel, "source") {
        return Err(reason);
    }
    let resolved = resolve_tokens(root_canon, path_tokens(source_rel), "source")?;
    let parts = contained_rel_parts(root_canon, &resolved, "source")?;
    let shape_ok = parts.len() >= 4
        && parts[0] == "crates"
        && parts[parts.len() - 1]
            .to_str()
            .map(|name| name.len() > ".rs".len() && name.ends_with(".rs"))
            .unwrap_or(false);
    if !shape_ok {
        return Err("resolved source path does not match source shape \
             crates/<crate>/<directory>/<one or more components>.rs; source must resolve \
             to a Rust segment inside a crate directory, not another inside file \
             (adjacent shape)"
            .to_string());
    }
    if let Some(crate_name) = crate_name {
        if parts[1].to_str() != Some(crate_name) {
            return Err(format!(
                "resolved source crate component {:?} does not equal entry crate {:?}; \
                 an entry may not claim one crate's attribution for another crate's \
                 segment (adjacent shape)",
                parts[1].to_string_lossy(),
                crate_name
            ));
        }
    }
    match std::fs::metadata(&resolved) {
        Ok(md) if md.is_file() => Ok(resolved),
        Ok(_) => Err(
            "resolved source path exists inside the gate root but is not a regular \
             file; source must name a regular Rust segment file (adjacent \
             containment-or-shape)"
                .to_string(),
        ),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Err(
            "resolved source path does not exist as a regular file inside the gate \
             root; source is an input and is never created by the gate (adjacent \
             containment-or-shape)"
                .to_string(),
        ),
        Err(_) => Err(
            "cannot verify the resolved source path inside the gate root (adjacent \
             containment-or-shape)"
                .to_string(),
        ),
    }
}

/// Raw form for a `lean` / `theory_lean_files` value
/// (ADDENDUM6 section 2.2): these are names, not paths — a
/// single component, non-empty stem plus `.lean`, no `/`,
/// backslash, control character, drive/UNC/absolute form,
/// not `.`/`..`/empty. `../lean/X.lean`, `sub/X.lean`, and
/// `link/secret.lean` fail by form even if they would
/// resolve inside; no honest value is a path. Returns the
/// named reason, or `None` for a form-valid name. The
/// model-level non-empty-`lean` requirement counts only
/// form-valid names, so `lean: [""]` no longer satisfies it.
fn lean_name_form_error(name: &str) -> Option<String> {
    if name.is_empty() {
        return Some(
            "empty lean name; lean values must be a single-component .lean name inside \
             lean/ (adjacent shape)"
                .to_string(),
        );
    }
    if name.chars().any(|c| c.is_control()) {
        return Some(
            "control character in lean name form; lean values must be a \
             single-component .lean name inside lean/ (adjacent shape)"
                .to_string(),
        );
    }
    if name.contains('\\') {
        return Some(
            "backslash separator form in lean name; lean values must be a \
             single-component .lean name inside lean/ (adjacent shape)"
                .to_string(),
        );
    }
    if name.contains('/') {
        return Some(
            "lean value is a path, not a name; lean values must be a single-component \
             .lean name inside lean/, with no '/' (adjacent shape)"
                .to_string(),
        );
    }
    let bytes = name.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return Some(
            "windows drive-letter form in lean name; lean values must be a \
             single-component .lean name inside lean/ (adjacent shape)"
                .to_string(),
        );
    }
    if name == "." || name == ".." {
        return Some(
            "lean value is '.' or '..', not a name; lean values must be a \
             single-component .lean name inside lean/ (adjacent shape)"
                .to_string(),
        );
    }
    if !(name.len() > ".lean".len() && name.ends_with(".lean")) {
        return Some(
            "lean name does not end in .lean with a non-empty stem; lean values must \
             be a single-component .lean name inside lean/ (adjacent shape)"
                .to_string(),
        );
    }
    None
}

/// Why a `lean` / `theory_lean_files` name failed: a
/// form-valid name resolving inside `lean/` but absent
/// keeps today's named `missing lean/<name>` FAIL (the only
/// existence distinction the gate may print: inside missing
/// vs inside present); every other failure is an adjacent
/// containment-or-shape FAIL whose line is identical
/// whether an outside target exists or not.
enum LeanNameError {
    Missing,
    Adjacent(String),
}

/// Resolved form for a Lean name (ADDENDUM6 section 2.2):
/// `lean/<name>` resolved component-wise from the canonical
/// root (a symlinked `lean/` directory or `lean/<name>`
/// file is expanded) must be exactly
/// `lean/<one component>.lean` relative to the root and
/// exist as a regular file. A symlink to another inside
/// `lean/<one>.lean` passes; a symlink outside, to a
/// non-Lean inside file, dangling to outside, or to a
/// directory/FIFO is a named adjacent FAIL.
fn resolve_lean_name(root_canon: &Path, name: &str) -> Result<PathBuf, LeanNameError> {
    if let Some(reason) = lean_name_form_error(name) {
        return Err(LeanNameError::Adjacent(reason));
    }
    let mut queue: VecDeque<PathToken> = VecDeque::new();
    queue.push_back(PathToken::Normal(std::ffi::OsString::from("lean")));
    queue.push_back(PathToken::Normal(std::ffi::OsString::from(name)));
    let resolved = resolve_tokens(root_canon, queue, "lean").map_err(LeanNameError::Adjacent)?;
    let parts =
        contained_rel_parts(root_canon, &resolved, "lean").map_err(LeanNameError::Adjacent)?;
    let shape_ok = parts.len() == 2
        && parts[0] == "lean"
        && parts[1]
            .to_str()
            .map(|file| file.len() > ".lean".len() && file.ends_with(".lean"))
            .unwrap_or(false);
    if !shape_ok {
        return Err(LeanNameError::Adjacent(
            "resolved lean path does not match lean/<one component>.lean inside the \
             gate root; lean values must resolve to a Lean file directly inside lean/ \
             (adjacent shape)"
                .to_string(),
        ));
    }
    match std::fs::metadata(&resolved) {
        Ok(md) if md.is_file() => Ok(resolved),
        Ok(_) => Err(LeanNameError::Adjacent(
            "resolved lean path exists inside lean/ but is not a regular file; lean \
             values must name a regular Lean file (adjacent containment-or-shape)"
                .to_string(),
        )),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Err(LeanNameError::Missing),
        Err(_) => Err(LeanNameError::Adjacent(
            "cannot verify the resolved lean path inside lean/ (adjacent \
             containment-or-shape)"
                .to_string(),
        )),
    }
}

/// Contained coverage walk (ADDENDUM6 section 2.4): the
/// two coverage enumerations (`crates/**/*.rs` for sources,
/// `crates/*/proof/**/*.md` for cards) previously used
/// `walk_suffix` in `lib.rs`, which follows directory
/// symlinks and collects symlinked files under their inside
/// names — blind plant (v) passed through exactly that.
/// This local walk, inside the one reserved file, never
/// follows a symlink: every symlink it would otherwise
/// traverse (any directory symlink under the walk root,
/// including `crates/` itself, a crate directory, or a
/// `proof/` directory) or collect (a `.rs` symlink in the
/// source walk, a `.md` symlink in the proof walk) is a
/// named `walk containment` FAIL, is not traversed, and is
/// not collected, whatever its target resolves to — an
/// inside-target alias directory is a phantom segment/card
/// set, not an honest alias. Symlinks it would neither
/// traverse nor collect (e.g. a `.txt` file symlink) are
/// ignored, as before; a manifest value naming one is
/// judged by the source/Lean rules above. Only regular
/// files are collected; a non-regular entry whose name
/// ends in the walk suffix (directory named `x.rs`, FIFO
/// named `x.md`) is a named FAIL, not traversed and not
/// collected. No visited-canonical-directory deduplication:
/// with no symlink following, cycles cannot occur.
/// Enumeration is sorted; collected paths are relative to
/// the root with `/` separators, built component by
/// component so no absolute path is ever printed. `lib.rs`
/// `walk_suffix` is deliberately not edited: it is shared
/// with other gates whose symlink-following walk is outside
/// this gate's PASS claim and a named residual.
struct ContainedWalk {
    collected: Vec<String>,
    errors: Vec<String>,
}

impl ContainedWalk {
    fn new() -> Self {
        ContainedWalk {
            collected: Vec::new(),
            errors: Vec::new(),
        }
    }

    fn symlink_fail(&mut self, rel: &str) {
        self.errors.push(format!(
            "walk containment: symlink at {} is not followed or collected by the \
             coverage walk (walk containment)",
            rel
        ));
    }

    fn non_regular_fail(&mut self, rel: &str) {
        self.errors.push(format!(
            "walk containment: non-regular entry at {} is not traversed or collected \
             by the coverage walk (walk containment)",
            rel
        ));
    }

    /// Walk one real directory (already verified not a
    /// symlink), collecting regular files ending in
    /// `suffix` under relative prefix `rel`.
    fn walk_dir(&mut self, dir: &Path, rel: &str, suffix: &str) {
        let read_dir = match std::fs::read_dir(dir) {
            Ok(read_dir) => read_dir,
            Err(_) => {
                self.errors.push(format!(
                    "walk containment: cannot read directory at {} during the coverage \
                     walk (walk containment)",
                    rel
                ));
                return;
            }
        };
        let mut names: Vec<std::ffi::OsString> = Vec::new();
        for entry in read_dir {
            match entry {
                Ok(entry) => names.push(entry.file_name()),
                Err(_) => {
                    self.errors.push(format!(
                        "walk containment: cannot read an entry in directory at {} \
                         during the coverage walk (walk containment)",
                        rel
                    ));
                }
            }
        }
        names.sort();
        for name in names {
            let Some(name_str) = name.to_str() else {
                self.errors.push(format!(
                    "walk containment: non-UTF-8 entry name under {} is not traversed \
                     or collected by the coverage walk (walk containment)",
                    rel
                ));
                continue;
            };
            let child_rel = format!("{}/{}", rel, name_str);
            let child = dir.join(&name);
            let metadata = match std::fs::symlink_metadata(&child) {
                Ok(metadata) => metadata,
                Err(_) => {
                    self.errors.push(format!(
                        "walk containment: cannot verify entry at {} during the \
                         coverage walk (walk containment)",
                        child_rel
                    ));
                    continue;
                }
            };
            if metadata.file_type().is_symlink() {
                // Collect-candidate by name, or
                // traverse-candidate because the target is a
                // directory: either way a named FAIL, never
                // followed. The target is classified by
                // `metadata` only; it is never read,
                // traversed, or collected, and the FAIL line
                // names only the inside relative path.
                let would_traverse = std::fs::metadata(&child)
                    .map(|md| md.is_dir())
                    .unwrap_or(false);
                if name_str.ends_with(suffix) || would_traverse {
                    self.symlink_fail(&child_rel);
                }
            } else if metadata.is_dir() {
                if name_str.ends_with(suffix) {
                    self.non_regular_fail(&child_rel);
                } else {
                    self.walk_dir(&child, &child_rel, suffix);
                }
            } else if metadata.is_file() {
                if name_str.ends_with(suffix) {
                    self.collected.push(child_rel);
                }
            } else if name_str.ends_with(suffix) {
                self.non_regular_fail(&child_rel);
            }
        }
    }

    /// Verify the `crates/` walk root itself: a symlinked
    /// `crates/` is a named FAIL and is never traversed; a
    /// missing `crates/` collects nothing (coverage names
    /// the mismatch); a non-directory `crates/` fails
    /// closed by name. Returns true when `crates/` is a real
    /// directory the caller may walk.
    fn crates_root_ok(&mut self, root: &Path) -> bool {
        match std::fs::symlink_metadata(root.join("crates")) {
            Ok(md) if md.file_type().is_symlink() => {
                self.symlink_fail("crates");
                false
            }
            Ok(md) if md.is_dir() => true,
            Ok(_) => {
                self.non_regular_fail("crates");
                false
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(_) => {
                self.errors.push(
                    "walk containment: cannot verify entry at crates during the \
                     coverage walk (walk containment)"
                        .to_string(),
                );
                false
            }
        }
    }
}

/// Source coverage enumeration: `crates/**/*.rs`, regular
/// files only, no symlink following.
fn contained_source_walk(root: &Path) -> ContainedWalk {
    let mut walk = ContainedWalk::new();
    if walk.crates_root_ok(root) {
        walk.walk_dir(&root.join("crates"), "crates", ".rs");
    }
    walk.collected.sort();
    walk
}

/// Card coverage enumeration: `crates/*/proof/**/*.md`,
/// regular files only, no symlink following. A symlinked
/// crate directory or `proof/` directory is a named FAIL
/// and is never traversed; a missing `proof/` collects
/// nothing (card coverage names the mismatch).
fn contained_card_walk(root: &Path) -> ContainedWalk {
    let mut walk = ContainedWalk::new();
    if !walk.crates_root_ok(root) {
        return walk;
    }
    let crates_dir = root.join("crates");
    let read_dir = match std::fs::read_dir(&crates_dir) {
        Ok(read_dir) => read_dir,
        Err(_) => {
            walk.errors.push(
                "walk containment: cannot read directory at crates during the \
                 coverage walk (walk containment)"
                    .to_string(),
            );
            return walk;
        }
    };
    let mut names: Vec<std::ffi::OsString> = Vec::new();
    for entry in read_dir {
        match entry {
            Ok(entry) => names.push(entry.file_name()),
            Err(_) => {
                walk.errors.push(
                    "walk containment: cannot read an entry in directory at crates \
                     during the coverage walk (walk containment)"
                        .to_string(),
                );
            }
        }
    }
    names.sort();
    for name in names {
        let Some(name_str) = name.to_str() else {
            walk.errors.push(
                "walk containment: non-UTF-8 entry name under crates is not traversed \
                 or collected by the coverage walk (walk containment)"
                    .to_string(),
            );
            continue;
        };
        let crate_rel = format!("crates/{}", name_str);
        let crate_dir = crates_dir.join(&name);
        match std::fs::symlink_metadata(&crate_dir) {
            Ok(md) if md.file_type().is_symlink() => {
                // The source walk names the same symlink;
                // the caller deduplicates identical lines.
                walk.symlink_fail(&crate_rel);
            }
            Ok(md) if md.is_dir() => {
                let proof_rel = format!("{}/proof", crate_rel);
                let proof_dir = crate_dir.join("proof");
                match std::fs::symlink_metadata(&proof_dir) {
                    Ok(md) if md.file_type().is_symlink() => {
                        walk.symlink_fail(&proof_rel);
                    }
                    Ok(md) if md.is_dir() => {
                        walk.walk_dir(&proof_dir, &proof_rel, ".md");
                    }
                    Ok(_) => {
                        walk.non_regular_fail(&proof_rel);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(_) => {
                        walk.errors.push(format!(
                            "walk containment: cannot verify entry at {} during the \
                             coverage walk (walk containment)",
                            proof_rel
                        ));
                    }
                }
            }
            Ok(_) => {}
            Err(_) => {
                walk.errors.push(format!(
                    "walk containment: cannot verify entry at {} during the coverage \
                     walk (walk containment)",
                    crate_rel
                ));
            }
        }
    }
    walk.collected.sort();
    walk
}

/// Declared `#[test]` marker lines (silent-green rung3,
/// 2026-12-28, yellow LOCK.md section 3): exactly the number
/// of lines where trim(line) == "#[test]". This is explicitly
/// NOT a test count and not an upper or lower bound on one in
/// either direction; phantom-error-versus-real-tests is
/// withdrawn as a claim, not asserted as 0. The attribute/
/// cfg/string-strip parsing of rung2 was the killed textual
/// root and is removed from the counting path.
///
/// Named residuals, not claimed exhaustive. Counted marker
/// lines that may not be real tests: same-line attributes
/// (a cfg(any()) attribute sharing a line with another
/// attribute or with the fn, above or below the marker,
/// C1-C4); marker nested in a fn body (C5); inner
/// #![cfg(any())] crate (C6); cfg(any()) on an enclosing
/// fn/module/impl (C7 and module form); exact marker line
/// inside a block comment or raw string; marker inside a
/// macro_rules! definition body. Real tests this count may
/// miss: marker and fn on one line; same-line attribute
/// forms where the marker itself shares the line;
/// cfg_attr-generated tests; macro-generated tests (e.g.
/// proptest!); path/argument attributes (e.g. tokio::test);
/// a marker split across lines. Unicode/line-ending
/// residuals (repair 2026-12-28, red): trim is Rust Unicode
/// whitespace, so a marker line wrapped in NBSP (U+00A0),
/// ideographic space (U+3000), ogham space mark (U+1680),
/// or narrow NBSP (U+202F) is counted although rustc does
/// not accept those characters as whitespace around an
/// attribute (counted, not a real test). Conversely a real
/// marker prefixed with BOM (U+FEFF), LRM (U+200E), or RLM
/// (U+200F), all rustc-valid before an attribute, is missed
/// because trim does not strip them, and a marker separated
/// by CR-only line endings is missed because lines() splits
/// on LF/CRLF only.
fn count_declared_test_marker_lines(text: &str) -> usize {
    text.lines().filter(|line| line.trim() == "#[test]").count()
}

fn card_text(entry: &Json, levels: &Json, card_depth: usize) -> Result<String, String> {
    let get_s = |k: &str| -> Result<String, String> {
        entry
            .get_last(k)
            .map(|v| v.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA))
            .ok_or_else(|| format!("missing entry key '{}'", k))
    };
    let lean = entry
        .get_last("lean")
        .and_then(|v| v.as_arr())
        .ok_or("missing or wrong-typed entry key 'lean' (must be an array)")?;
    // Link depth from the card's own directory up to the product
    // root: proof/src/x.md needs ../../../../ but proof/src/bin/x.md
    // needs one more. Hardcoding four silently broke every bin card
    // that gained a Lean link (latent until Atlas self-binding bound
    // the three mizan-atlas-tools bins, 2026-12-27). Rung 10 bar 1:
    // the caller passes the depth of the resolved card location
    // (containment-checked, strictly inside the root), so an
    // internal `..` or symlinked parent that resolves inside gets
    // link depth for where the card actually lands; for honest
    // cards the resolved relative path equals the manifest path.
    let up = "../".repeat(card_depth);
    let links = if !lean.is_empty() {
        lean.iter()
            .map(|n| {
                format!(
                    "- [`lean/{}`]({}lean/{})",
                    n.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA),
                    up,
                    n.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA)
                )
            })
            .collect::<Vec<_>>()
            .join("\n")
    } else {
        "- None. This segment makes no Lean theorem claim.".to_string()
    };
    let verify_arr = entry
        .get_last("verify")
        .and_then(|v| v.as_arr())
        .ok_or("missing or wrong-typed entry key 'verify' (must be an array)")?;
    let verify = verify_arr
        .iter()
        .map(|c| {
            format!(
                "  {}",
                c.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA)
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let level = get_s("level")?;
    let level_desc = levels
        .get_last(&level)
        .map(|v| v.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA))
        .unwrap_or_else(|| "FORBIDDEN/UNKNOWN LEVEL".to_string());
    let opt = |k: &str| {
        entry
            .get_last(k)
            .map(|v| v.py_str_flavor(mizan_tools_shared::json::Flavor::GatesA))
            .unwrap_or_else(|| "?".to_string())
    };
    Ok(format!(
        "# Proof certificate card — `{source}`\n\
         \n\
         > Adjacent index card, generated from `proof-map/proof-map.json`.\n\
         > Canonical proofs live once in `lean/`; do not copy theorem bodies here.\n\
         \n\
         - **Segment:** `{source}` ({lines} lines, {functions} functions, {marker_lines} declared #[test] marker lines at snapshot (not a test count, not a bound))\n\
         - **Crate:** `{krate}`\n\
         - **Correspondence level:** `{level}` — {level_desc}\n\
         - **Source SHA-256 at classification:** `{sha}`\n\
         \n\
         ## Canonical Lean file(s)\n\
         \n\
         {links}\n\
         \n\
         ## Capability covered\n\
         \n\
         {capability}.\n\
         \n\
         ## Explicit gap / refutation boundary\n\
         \n\
         {gap}.\n\
         \n\
         This card does **not** prove that the compiled Rust binary equals any Lean\n\
         model. Correspondence evidence is what the capability/gap above name\n\
         (a Lean model only where named there) plus executable tests,\n\
         equivalence/fuzz checks, and re-verification at admission boundaries.\n\
         \n\
         ## Re-verify\n\
         \n\
         ```sh\n\
         {verify}\n\
         ```\n\
         \n\
         If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,\n\
         reclassify it honestly, update the manifest hash/lines, then regenerate:\n\
         \n\
         ```sh\n\
         cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards\n\
         ```\n",
        source = get_s("source")?,
        lines = get_s("lines")?,
        functions = opt("functions"),
        marker_lines = opt("declared_test_marker_lines"),
        krate = get_s("crate")?,
        level = level,
        level_desc = level_desc,
        sha = get_s("sha256")?,
        links = links,
        capability = get_s("capability")?,
        gap = get_s("gap")?,
        verify = verify,
    ))
}

/// Count fn items under the same fn-shape definition as the
/// Atlas self-binding extractor (`check_atlas_selfbind` SCOPE,
/// rung8 bar 1): line-anchored, leading whitespace trimmed per
/// line, optional pub/pub(..) (a pub/pub(..) may also appear among
/// the qualifiers), then qualifiers
/// (default/async/unsafe/const/extern) in any order -- const is a
/// qualifier only when a qualifier, pub, or an item kind follows
/// (repair2: const extern/default/const/pub fn counts, no missed
/// fn), extern may carry a quoted ABI -- then the fn keyword plus
/// an ASCII identifier
/// prefix name. The two bins cannot import each other, so the
/// definition is mirrored textually and pinned by identical probe
/// tables in both files; any drift fails one side's unit tests
/// against the shared table. Declared residuals, exact behaviour:
/// a name on the next line after fn is not counted, a digit-led
/// name (fn 123) is not counted, a non-ASCII name counts by its
/// ASCII prefix (fn cafe-with-acute counts, a name starting
/// non-ASCII does not), a raw identifier counts (fn r#match), and
/// a string/comment continuation line matching the shape counts
/// as a phantom. This replaces the audit_claims regex
/// (pub?/async?/unsafe? only), which disagreed with the extractor
/// on const/default/extern fn shapes and deadlocked joint
/// satisfiability for any segment containing one.
fn count_functions(text: &str) -> usize {
    text.lines().filter(|line| is_fn_shape_line(line)).count()
}

fn is_fn_shape_line(line: &str) -> bool {
    fn take_word(s: &str) -> Option<(&str, &str)> {
        let s = s.trim_start();
        let mut end = 0;
        for (i, c) in s.char_indices() {
            if i == 0 {
                if !(c.is_ascii_alphabetic() || c == '_') {
                    return None;
                }
            } else if !(c.is_ascii_alphanumeric() || c == '_') {
                break;
            }
            end = i + c.len_utf8();
        }
        if end == 0 {
            None
        } else {
            Some((&s[..end], &s[end..]))
        }
    }
    let mut s = line.trim_start();
    if let Some((w, rest)) = take_word(s) {
        if w == "pub" {
            let r = rest.trim_start();
            if let Some(inner) = r.strip_prefix('(') {
                let Some(close) = inner.find(')') else {
                    return false;
                };
                s = inner[close + 1..].trim_start();
            } else {
                s = r;
            }
        }
    }
    loop {
        let Some((w, rest)) = take_word(s) else {
            return false;
        };
        match w {
            "default" | "async" | "unsafe" => s = rest.trim_start(),
            "pub" => {
                let r = rest.trim_start();
                if let Some(inner) = r.strip_prefix('(') {
                    let Some(close) = inner.find(')') else {
                        return false;
                    };
                    s = inner[close + 1..].trim_start();
                } else {
                    s = r;
                }
            }
            "extern" => {
                let r = rest.trim_start();
                if let Some(q) = r.strip_prefix('"') {
                    let Some(close) = q.find('"') else {
                        return false;
                    };
                    s = q[close + 1..].trim_start();
                } else {
                    s = r;
                }
            }
            "const" => {
                let next = take_word(rest).map(|(n, _)| n).unwrap_or("");
                if [
                    "fn", "async", "unsafe", "extern", "default", "const", "pub", "struct", "enum",
                    "trait", "type", "static", "mod", "union",
                ]
                .contains(&next)
                {
                    s = rest.trim_start();
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    let Some((kind, rest)) = take_word(s) else {
        return false;
    };
    kind == "fn" && take_word(rest).is_some()
}

#[cfg(test)]
mod count_functions_tests {
    use super::count_functions;

    #[test]
    fn count_functions_matches_extractor_fn_shape_probes() {
        // Rung8 bar 1 acceptance probes: the identical table is
        // pinned in check_atlas_selfbind extractor tests, so
        // counter == extractor fn on every probe, including the
        // const-fn joint-satisfiability case (one functions value
        // both gates accept for a segment containing a const fn).
        let counted = [
            "const fn a() {}",
            "pub const fn a() {}",
            "const unsafe fn a() {}",
            "unsafe async fn a() {}",
            "extern \"C\" fn a() {}",
            "pub extern \"C\" fn a() {}",
            "extern fn a() {}",
            "default fn a() {}",
            "default unsafe fn a() {}",
            "\tconst fn a() {}",
            "fn a() {}",
            "pub fn a() {}",
            "pub(crate) fn a() {}",
            "async fn a() {}",
            "unsafe fn a() {}",
            "async unsafe fn a() {}",
            "pub(in crate::x) fn a() {}",
        ];
        for probe in counted {
            assert_eq!(count_functions(probe), 1, "probe {probe:?}");
        }
        // Declared residuals, exact behaviour.
        assert_eq!(count_functions("fn\nname() {}"), 0);
        assert_eq!(count_functions("fn 123() {}"), 0);
        assert_eq!(count_functions("fn café() {}"), 1);
        assert_eq!(count_functions("fn r#match() {}"), 1);
        let continuation = format!("let s = \"a\\\n{}fn phantom() {{}}\";", " ".repeat(12));
        assert_eq!(count_functions(&continuation), 1);
        assert_eq!(count_functions("const MAX: usize = 3;"), 0);
        assert_eq!(count_functions("pub struct S;"), 0);
        // Repair2 H1 shapes: identical table pinned in
        // check_atlas_selfbind extractor tests with the same counts.
        for probe in [
            "const extern fn a() {}",
            "const extern \"C\" fn a() {}",
            "const default fn a() {}",
            "const const fn a() {}",
            "const pub fn a() {}",
            "const pub(crate) fn a() {}",
            "async pub fn a() {}",
            "pub pub fn a() {}",
        ] {
            assert_eq!(count_functions(probe), 1, "probe {probe:?}");
        }
        assert_eq!(count_functions("const trait T {}"), 0);
        assert_eq!(count_functions("static mut COUNT: u8 = 0;"), 0);
        assert_eq!(count_functions("pub static mut COUNT: u8 = 0;"), 0);
        assert_eq!(count_functions("pub macro_rules! m { () => {} }"), 0);
        assert_eq!(count_functions("pub(crate) macro_rules! m { () => {} }"), 0);
    }
}

/// `re.findall(r"\]\(([^)]+)\)", text)`
fn card_links(text: &str) -> Vec<String> {
    let c: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i + 1 < c.len() {
        if c[i] == ']' && c[i + 1] == '(' {
            let mut j = i + 2;
            while j < c.len() && c[j] != ')' {
                j += 1;
            }
            if j < c.len() && j > i + 2 {
                out.push(c[i + 2..j].iter().collect());
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Decode one JSON string token starting at `chars[start]`
/// (the opening quote). Returns the decoded text and the index
/// just past the closing quote, or `None` if unterminated.
/// Escapes are decoded so an escaped key (`"\u0074ests"`) is
/// named as the key it is (`tests`), matching the parser.
fn prescan_json_string(chars: &[char], start: usize) -> Option<(String, usize)> {
    let mut out = String::new();
    let mut i = start + 1;
    while i < chars.len() {
        match chars[i] {
            '"' => return Some((out, i + 1)),
            '\\' => {
                i += 1;
                let esc = *chars.get(i)?;
                i += 1;
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    '/' => out.push('/'),
                    'b' => out.push('\u{0008}'),
                    'f' => out.push('\u{000c}'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'u' => {
                        let hex = |chars: &[char], at: usize| -> Option<u32> {
                            let digits: String = chars.get(at..at + 4)?.iter().collect();
                            u32::from_str_radix(&digits, 16).ok()
                        };
                        let mut code = hex(chars, i)?;
                        i += 4;
                        // Combine a surrogate pair when present.
                        if (0xd800..0xdc00).contains(&code)
                            && chars.get(i) == Some(&'\\')
                            && chars.get(i + 1) == Some(&'u')
                        {
                            if let Some(low) = hex(chars, i + 2) {
                                if (0xdc00..0xe000).contains(&low) {
                                    code = 0x10000 + ((code - 0xd800) << 10) + (low - 0xdc00);
                                    i += 6;
                                }
                            }
                        }
                        out.push(char::from_u32(code).unwrap_or('\u{fffd}'));
                    }
                    other => out.push(other),
                }
            }
            c => {
                out.push(c);
                i += 1;
            }
        }
    }
    None
}

/// Top-level object keys by iterative text pre-scan: no
/// recursion and no depth cap, so it still names top-level
/// keys when the real parser has aborted on nesting depth
/// inside a value. Only strings at depth 1 (directly inside
/// the outermost object) followed by `:` count as keys;
/// strings inside nested values are skipped whole, so braces
/// or quotes inside them cannot fake a key. Approximate by
/// design and used only when parsing already failed: it can
/// name unknown/duplicate top-level keys, never acquit.
fn prescan_top_level_keys(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    if chars.iter().find(|c| !c.is_whitespace()) != Some(&'{') {
        return Vec::new();
    }
    let mut keys = Vec::new();
    let mut depth: i64 = 0;
    let mut i = 0usize;
    while i < chars.len() {
        match chars[i] {
            '"' => match prescan_json_string(&chars, i) {
                Some((decoded, next)) => {
                    if depth == 1 {
                        let mut j = next;
                        while j < chars.len() && chars[j].is_whitespace() {
                            j += 1;
                        }
                        if chars.get(j) == Some(&':') {
                            keys.push(decoded);
                        }
                    }
                    i = next;
                }
                None => break,
            },
            '{' | '[' => {
                depth += 1;
                i += 1;
            }
            '}' | ']' => {
                depth -= 1;
                i += 1;
            }
            _ => i += 1,
        }
    }
    keys
}

/// Named FAIL lines for a manifest that does not parse at all
/// (rung 8 blind hole: nesting past the parser cap used to
/// exit 1 with zero FAIL lines and a bare `nesting too deep`,
/// discarding even a top-level plant beside it). Unknown and
/// duplicate top-level keys are named from the text pre-scan;
/// the parse failure itself is a named whole-manifest
/// rejection. Declared limit: plants inside the unparseable
/// structure (e.g. a duplicate key 450 objects deep) cannot
/// be individually named — the whole manifest is rejected
/// named instead, never silently and never bare.
fn manifest_parse_failures(text: &str, parse_error: &str) -> Vec<String> {
    let mut failures: Vec<String> = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    for key in prescan_top_level_keys(text) {
        if seen.iter().any(|k| *k == key) {
            let line = format!(
                "proof-map.json: duplicate JSON key '{}' at top level rejected \
                 (strict schema; named by text pre-scan, manifest unparseable)",
                key
            );
            if !failures.contains(&line) {
                failures.push(line);
            }
        } else {
            seen.push(key.clone());
            if !TOP_KEYS.iter().any(|k| *k == key.as_str()) {
                failures.push(format!(
                    "proof-map.json: unknown top-level key '{}' rejected \
                     (strict schema; named by text pre-scan, manifest unparseable)",
                    key
                ));
            }
        }
    }
    failures.push(format!(
        "proof-map.json: manifest rejected whole, parse failed: {} \
         (strict schema{}); plants inside the unparseable structure \
         cannot be individually named",
        parse_error,
        if parse_error.contains("nesting") {
            ", nesting depth"
        } else {
            ""
        }
    ));
    failures
}


/// Semantic classification checks (rung11 bar 4, SEM1-SEM6).
/// Mechanical checks only: they raise the cost of dishonest
/// classification, they do not prove classification truth,
/// correctness, or Rust=Lean. Coordinated rewrite of this gate
/// plus the manifest remains undetectable while external_anchor
/// is null (central refutation, Mohamed pending).
///
/// `SEM_CLASSIFICATION` is the enumerated reviewed mapping
/// (source, level, comma-joined lean list) frozen at rung11
/// (234 entries, denominator freeze fingerprint in the rung
/// lock). A level upgrade or lean-link swap that is not a
/// reviewed diff to this table is a named semantic FAIL, and
/// `--write-cards` is blocked while any semantic FAIL stands,
/// so a tampered classification cannot be laundered into cards.
/// Adding/changing a classification means editing this table in
/// the same reviewed change; there is no silent waiver.
const SEM_CLASSIFICATION: &[(&str, &str, &str)] = &[
    ("crates/engine-audit/src/anticheat_gate.rs", "empirical-only", ""),
    ("crates/engine-audit/src/anticheat_gate/registry.rs", "interface-only", ""),
    ("crates/engine-audit/src/audit.rs", "partial-model", "AuditConditional.lean,NecessaryGate.lean"),
    ("crates/engine-audit/src/branch_validity.rs", "empirical-only", ""),
    ("crates/engine-audit/src/cluster.rs", "direct-model", "ClusterRobust.lean,ClusterDirect.lean"),
    ("crates/engine-audit/src/cluster_branch.rs", "direct-model", "ClusterBranch.lean,ClusterDirect.lean,ClusterBranchDirect.lean"),
    ("crates/engine-audit/src/degeneracy.rs", "empirical-only", ""),
    ("crates/engine-audit/src/dif_twin.rs", "direct-model", "DifTwinCalibration.lean,DifTwinDirect.lean"),
    ("crates/engine-audit/src/eb_pooling.rs", "direct-model", "EbPooling.lean,EbPoolingDirect.lean"),
    ("crates/engine-audit/src/eprocess.rs", "direct-model", "EProcess.lean,EProcessDirect.lean"),
    ("crates/engine-audit/src/gtheory.rs", "partial-model", "GTheory.lean"),
    ("crates/engine-audit/src/headline.rs", "empirical-only", ""),
    ("crates/engine-audit/src/identifiability.rs", "direct-model", "Identifiability.lean,IdentifiabilityDirect.lean"),
    ("crates/engine-audit/src/lib.rs", "interface-only", ""),
    ("crates/engine-audit/src/manski.rs", "direct-model", "Manski.lean,ManskiDirect.lean"),
    ("crates/engine-audit/src/premise_sims.rs", "partial-model", "PremiseSimsMirror.lean"),
    ("crates/engine-audit/src/stereotypy.rs", "partial-model", "DatasetStereotypyFortify.lean,DiverseGeneration.lean"),
    ("crates/engine-audit/src/tier_b_mirrors.rs", "direct-model", "TierBMirrorsDirect.lean,GrandProof.lean,DifficultyLadder.lean,BridgeTheory.lean,TransferChain.lean"),
    ("crates/engine-audit/src/tost.rs", "direct-model", "Tost.lean"),
    ("crates/engine-cli/examples/adversarial_dump.rs", "direct-model", "AdversarialDumpDirect.lean,EmpiricalExamples.lean"),
    ("crates/engine-cli/examples/axes_dump.rs", "direct-model", "AxesDumpDirect.lean,EmpiricalExamples.lean"),
    ("crates/engine-cli/examples/legacy_dump.rs", "direct-model", "EmpiricalExamples.lean,LegacyDumpDirect.lean"),
    ("crates/engine-cli/src/analysis.rs", "partial-model", "MeasurementAnalysis.lean,Fluctuation.lean,CoverageIntervals.lean,EProcess.lean,ClusterRobust.lean,ClusterBranch.lean"),
    ("crates/engine-cli/src/battery.rs", "partial-model", "SeedDistinctness.lean,UniqueAdmission.lean,Leaderboard.lean"),
    ("crates/engine-cli/src/binding.rs", "empirical-only", ""),
    ("crates/engine-cli/src/leaderboard.rs", "partial-model", "Leaderboard.lean,MeasurementAnalysis.lean,LeaderboardDirect.lean"),
    ("crates/engine-cli/src/lib.rs", "interface-only", ""),
    ("crates/engine-cli/src/main.rs", "partial-model", "EmpiricalCliUi.lean"),
    ("crates/engine-cli/src/ui.rs", "partial-model", "EmpiricalCliUi.lean"),
    ("crates/engine-complexity/examples/diversity_measure.rs", "direct-model", "DiversityMeasureDirect.lean,EmpiricalExamples.lean"),
    ("crates/engine-complexity/examples/infer_kernel_measure.rs", "direct-model", "EmpiricalMeasure.lean,InferKernelMeasureDirect.lean"),
    ("crates/engine-complexity/examples/infer_kernel_pred_measure.rs", "partial-model", "EmpiricalMeasure.lean"),
    ("crates/engine-complexity/examples/infer_kernel_robust_measure.rs", "partial-model", "EmpiricalMeasure.lean"),
    ("crates/engine-complexity/examples/infer_sim.rs", "direct-model", "EmpiricalMeasure.lean,InferSimDirect.lean"),
    ("crates/engine-complexity/examples/row_merge_library_measure.rs", "direct-model", "EmpiricalMeasure.lean,RowMergeLibraryMeasureDirect.lean"),
    ("crates/engine-complexity/examples/row_merge_measure.rs", "partial-model", "EmpiricalMeasure.lean"),
    ("crates/engine-complexity/examples/shortcut_gate_measure.rs", "direct-model", "EmpiricalExamples.lean,ShortcutGateMeasureDirect.lean"),
    ("crates/engine-complexity/src/adaptive.rs", "direct-model", "AdaptiveDifficulty.lean,AdaptiveDirect.lean"),
    ("crates/engine-complexity/src/adversarial.rs", "direct-model", "AttackBounds.lean,ErrorPatternAttack.lean,AdversarialDirect.lean"),
    ("crates/engine-complexity/src/agi_budget.rs", "bounded-formal", "AgiBudget.lean"),
    ("crates/engine-complexity/src/agi_composite.rs", "bounded-formal", "AgiComposite.lean"),
    ("crates/engine-complexity/src/agi_coupled.rs", "bounded-formal", "AgiCoupled.lean"),
    ("crates/engine-complexity/src/agi_coupled2.rs", "bounded-formal", "AgiCoupled2.lean"),
    ("crates/engine-complexity/src/agi_coupled3.rs", "bounded-formal", "AgiCoupled3.lean"),
    ("crates/engine-complexity/src/agi_coupled4.rs", "bounded-formal", "AgiCoupled4.lean"),
    ("crates/engine-complexity/src/agi_coupled5.rs", "bounded-formal", "AgiCoupled5.lean"),
    ("crates/engine-complexity/src/agi_fullwork.rs", "bounded-formal", "AgiFullwork.lean"),
    ("crates/engine-complexity/src/agi_graded.rs", "bounded-formal", "AgiGraded.lean"),
    ("crates/engine-complexity/src/agi_mitm.rs", "bounded-formal", "AgiMitm.lean"),
    ("crates/engine-complexity/src/agi_necessity.rs", "bounded-formal", "AgiNecessity.lean"),
    ("crates/engine-complexity/src/agi_parsework.rs", "bounded-formal", "AgiParsework.lean"),
    ("crates/engine-complexity/src/agi_thinwork.rs", "bounded-formal", "AgiThinwork.lean"),
    ("crates/engine-complexity/src/agi_thinwork2.rs", "bounded-formal", "AgiThinwork2.lean"),
    ("crates/engine-complexity/src/algebraic_cert_v11.rs", "bounded-formal", "AlgebraicCertV11.lean"),
    ("crates/engine-complexity/src/bayes_select.rs", "partial-model", "BayesSelect.lean"),
    ("crates/engine-complexity/src/complexity.rs", "partial-model", "ComplexityMechanisms.lean,MosaicExplosion.lean"),
    ("crates/engine-complexity/src/composite_lock_v10.rs", "bounded-formal", "CompositeLockV10.lean"),
    ("crates/engine-complexity/src/diagnostic.rs", "direct-model", "AdaptiveDifficulty.lean,ErrorPatternAttack.lean,DiagnosticDirect.lean"),
    ("crates/engine-complexity/src/difficulty_asymmetry.rs", "bounded-formal", "DifficultyAsymmetry.lean"),
    ("crates/engine-complexity/src/difficulty_floor_v3.rs", "empirical-only", ""),
    ("crates/engine-complexity/src/diversity.rs", "partial-model", "DiverseGeneration.lean,SeedDistinctness.lean,MeasurementAnalysis.lean"),
    ("crates/engine-complexity/src/dual_witness.rs", "direct-model", "DualCycleWitness.lean"),
    ("crates/engine-complexity/src/error_patterns.rs", "direct-model", "ErrorPatternAttack.lean,MeasurementAnalysis.lean"),
    ("crates/engine-complexity/src/exact_cover_planning.rs", "bounded-formal", "ExactCoverPlanning.lean"),
    ("crates/engine-complexity/src/graph_iso_v8.rs", "bounded-formal", "GraphIsoV8.lean"),
    ("crates/engine-complexity/src/held_out.rs", "partial-model", "Identification.lean,NecessaryGate.lean,MemorizationCollapse.lean"),
    ("crates/engine-complexity/src/hybrid_deviation.rs", "direct-model", "HybridDeviationDirect.lean"),
    ("crates/engine-complexity/src/infer_kernel.rs", "partial-model", "InferKernel.lean,RowMerge.lean"),
    ("crates/engine-complexity/src/infer_select.rs", "partial-model", "BayesSelect.lean"),
    ("crates/engine-complexity/src/inference.rs", "partial-model", "InferenceLevelsFortify.lean,Identification.lean"),
    ("crates/engine-complexity/src/levels.rs", "direct-model", "InferenceLevelsFortify.lean,AdaptiveDifficulty.lean,LevelsDirect.lean"),
    ("crates/engine-complexity/src/lib.rs", "interface-only", ""),
    ("crates/engine-complexity/src/manual_tests.rs", "direct-model", "ManualTests.lean"),
    ("crates/engine-complexity/src/mq_hfe_v12.rs", "bounded-formal", "MqHfeV12.lean"),
    ("crates/engine-complexity/src/mq_hfe_v13.rs", "bounded-formal", "MqHfeV13.lean"),
    ("crates/engine-complexity/src/pcas_lc.rs", "partial-model", "SyndromeWitness.lean,Identification.lean"),
    ("crates/engine-complexity/src/planning.rs", "partial-model", "PlanningFortify.lean,NestedAttack.lean"),
    ("crates/engine-complexity/src/rule_induct_v7.rs", "bounded-formal", "RuleInductV7.lean"),
    ("crates/engine-complexity/src/seq_erase_v4.rs", "bounded-formal", "SeqEraseV4.lean"),
    ("crates/engine-complexity/src/shortcut_gate.rs", "partial-model", "AuditConditional.lean,NecessaryGate.lean,UniqueAdmission.lean,GateDirect.lean"),
    ("crates/engine-complexity/src/syndrome_decoding_v9.rs", "bounded-formal", "SyndromeDecodingV9.lean"),
    ("crates/engine-complexity/src/syndrome_witness.rs", "partial-model", "SyndromeWitness.lean"),
    ("crates/engine-complexity/src/thinking_trace.rs", "partial-model", "ThinkingTrace.lean"),
    ("crates/engine-complexity/src/unified_witness.rs", "direct-model", "UnifiedDeviationWitness.lean,SyndromeWitness.lean,DualCycleWitness.lean,UnifiedWitnessDirect.lean"),
    ("crates/engine-complexity/tests/diversity_adversarial.rs", "partial-model", "AdversarialGateFortify2.lean"),
    ("crates/engine-complexity/tests/shortcut_gate_adversarial.rs", "direct-model", "AdversarialGateFortify2.lean,ShortcutGateAdversarialDirect.lean"),
    ("crates/engine-core/src/blocks.rs", "direct-model", "Foundation.lean,SymbolLanguage.lean,BlocksDirect.lean"),
    ("crates/engine-core/src/helpers.rs", "direct-model", "RustCorrespondence.lean,HelpersDirect.lean"),
    ("crates/engine-core/src/lib.rs", "interface-only", ""),
    ("crates/engine-core/src/program.rs", "direct-model", "EngineVerification.lean,SymbolLanguage.lean,ProgramDirect.lean"),
    ("crates/engine-core/src/pyrng.rs", "direct-model", "SeedCoverage.lean,SeedDistinctness.lean,PyRngFortify.lean,PyRngDirect.lean"),
    ("crates/engine-core/src/pyset.rs", "direct-model", "SeedDistinctness.lean,PySetHashFortify.lean,PySetDirect.lean"),
    ("crates/engine-extensions/src/chained.rs", "direct-model", "ChainedDirect.lean,NestedAttack.lean,RelationalRules.lean"),
    ("crates/engine-extensions/src/crosslingual.rs", "direct-model", "CrosslingualDirect.lean,SymbolLanguage.lean,MixedLanguage.lean,FairnessArchitecture.lean"),
    ("crates/engine-extensions/src/dataset.rs", "partial-model", "DatasetDirect.lean,DatasetStereotypyFortify.lean,MixedLanguage.lean"),
    ("crates/engine-extensions/src/distort.rs", "partial-model", "LetterDistortion.lean,FairnessArchitecture.lean"),
    ("crates/engine-extensions/src/drawing_anticheat.rs", "empirical-only", ""),
    ("crates/engine-extensions/src/extension.rs", "partial-model", "GeneralWitnessKernel.lean,UniqueAdmission.lean,NoiseChannel.lean,FairnessArchitecture.lean,WhitespaceTranslationValidation.lean"),
    ("crates/engine-extensions/src/extension_gate.rs", "partial-model", "UniqueAdmission.lean,NecessaryGate.lean,AuditConditional.lean,GateDirect.lean"),
    ("crates/engine-extensions/src/fairness.rs", "direct-model", "FairnessDirect.lean,FairnessArchitecture.lean,FairnessFix.lean"),
    ("crates/engine-extensions/src/general.rs", "partial-model", "GeneralWitnessKernel.lean"),
    ("crates/engine-extensions/src/glyph.rs", "partial-model", "GlyphDirect.lean,SemanticDrawing.lean"),
    ("crates/engine-extensions/src/lang_v2.rs", "partial-model", "MixedLanguage.lean,NoiseChannel.lean,LetterDistortion.lean,SymbolLanguage.lean,FairnessArchitecture.lean"),
    ("crates/engine-extensions/src/lang_v4.rs", "empirical-only", ""),
    ("crates/engine-extensions/src/lib.rs", "interface-only", ""),
    ("crates/engine-extensions/src/mixed.rs", "direct-model", "MixedDirect.lean,MixedLanguage.lean,PyRngDirect.lean"),
    ("crates/engine-extensions/src/mosaic.rs", "partial-model", "MosaicExplosion.lean,DiverseGeneration.lean"),
    ("crates/engine-extensions/src/nested.rs", "partial-model", "NestedAttack.lean,RelationalRules.lean,FairnessArchitecture.lean"),
    ("crates/engine-extensions/src/noise.rs", "partial-model", "NoiseChannel.lean"),
    ("crates/engine-extensions/src/relational.rs", "partial-model", "RelationalRules.lean,ErrorPatternAttack.lean,FairnessArchitecture.lean"),
    ("crates/engine-extensions/tests/correspondence.rs", "direct-model", "AdversarialGateFortify2.lean,CorrespondenceDirect.lean,WhitespaceTranslationValidation.lean"),
    ("crates/engine-generation/src/drawing.rs", "partial-model", "Propagation.lean,DiverseGeneration.lean,SeedDistinctness.lean,UnboundedEngine.lean"),
    ("crates/engine-generation/src/lib.rs", "interface-only", ""),
    ("crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs", "direct-model", "K6dSeedGrindingDirect.lean,SeedGrindingFortify2.lean"),
    ("crates/engine-rules/src/lib.rs", "interface-only", ""),
    ("crates/engine-rules/src/rules.rs", "partial-model", "Propagation.lean,EngineVerification.lean,RelationalRules.lean,RustCorrespondence.lean"),
    ("crates/engine-text/src/axes.rs", "partial-model", "AxesCardinality.lean,SeedCoverage.lean"),
    ("crates/engine-text/src/compositional.rs", "partial-model", "Infinitude.lean,AxesCardinality.lean,DiverseGeneration.lean"),
    ("crates/engine-text/src/custom.rs", "partial-model", "CustomQuestions.lean,ManualTests.lean,FairnessArchitecture.lean"),
    ("crates/engine-text/src/description.rs", "partial-model", "DescriptionEconomy.lean,DescriptionDSL.lean"),
    ("crates/engine-text/src/dsl.rs", "partial-model", "DescriptionDSL.lean"),
    ("crates/engine-text/src/lib.rs", "interface-only", ""),
    ("crates/engine-text/src/prompt_ast.rs", "partial-model", "CodeCertificate.lean,UniqueAdmission.lean"),
    ("crates/engine-text/src/semantic.rs", "partial-model", "SemanticDrawing.lean,CustomQuestions.lean"),
    ("crates/engine-text/src/textgen.rs", "partial-model", "EngineVerification.lean,CodeCertificate.lean"),
    ("crates/engine-uniqueness/src/independent.rs", "partial-model", "Uniqueness.lean,CodeCertificate.lean,IndependentFortify.lean,GateDirect.lean"),
    ("crates/engine-uniqueness/src/lib.rs", "interface-only", ""),
    ("crates/engine-uniqueness/src/propagate.rs", "partial-model", "Propagation.lean,RustCorrespondence.lean,PropagatorCompleteness.lean"),
    ("crates/engine-uniqueness/src/uniqueness.rs", "partial-model", "Uniqueness.lean,UniqueAdmission.lean,CodeCertificate.lean,GateDirect.lean"),
    ("crates/engine-verify/src/closeness.rs", "empirical-only", ""),
    ("crates/engine-verify/src/kani_proofs.rs", "partial-model", "RustCorrespondence.lean,ScoringFortify2.lean"),
    ("crates/engine-verify/src/lib.rs", "interface-only", ""),
    ("crates/engine-verify/src/scoring.rs", "partial-model", "EvaluationSoundness.lean,ConfigurableScoring.lean,RustCorrespondence.lean"),
    ("crates/engine-verify/src/verify.rs", "partial-model", "EngineVerification.lean,EvaluationSoundness.lean,RustCorrespondence.lean,FairnessArchitecture.lean"),
    ("crates/engine-verify/tests/parser_correspondence.rs", "partial-model", "ParserCorrespondenceFortify2.lean"),
    ("crates/engine-verify/tests/proptest_scoring.rs", "partial-model", "ScoringFortify2.lean"),
    ("crates/gates-b/src/bin/audit_claims.rs", "empirical-only", ""),
    ("crates/gates-b/src/bin/check_never_again.rs", "interface-only", ""),
    ("crates/gates-b/src/bin/check_no_jump.rs", "interface-only", ""),
    ("crates/gates-b/src/bin/check_premise_registry.rs", "interface-only", ""),
    ("crates/gates-b/src/decls.rs", "interface-only", ""),
    ("crates/gates-b/src/lib.rs", "interface-only", ""),
    ("crates/gates-b/src/never_again.rs", "empirical-only", ""),
    ("crates/gates-b/src/no_jump.rs", "empirical-only", ""),
    ("crates/gates-b/tests/never_again_no_jump.rs", "empirical-only", ""),
    ("crates/gates-b/tests/ported_audit_claims.rs", "empirical-only", ""),
    ("crates/gates-b/tests/ported_check_premise_registry.rs", "empirical-only", ""),
    ("crates/mizan-atlas-tools/src/argparse.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_contract.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_fragment12.rs", "empirical-only", ""),
    ("crates/mizan-atlas-tools/src/atlas_gate.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_general_gate.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_graph.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_impact.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_items.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_modes.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_premise.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_repair.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_toml.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/atlas_write.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/bin/atlas_general_gate.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/bin/atlas_remote_diff.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/bin/code_atlas.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/bin/gen_code_map.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/globmatch.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/hash.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/json.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/lib.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/py.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/src/toml.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_behavioral_binding.rs", "empirical-only", "AtlasBehavioralBinding.lean,AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_cli.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_depth16_targets.rs", "empirical-only", ""),
    ("crates/mizan-atlas-tools/tests/atlas_general_gate_cli.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_general_gate_oracle.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_obligations.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_obligations_lib.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_obligations_rung2.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_partition_binding.rs", "empirical-only", "AtlasPartitionBinding.lean,AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_repair.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/atlas_scoped_binding.rs", "empirical-only", "AtlasScopedBinding.lean,AtlasSelfBind.lean"),
    ("crates/mizan-atlas-tools/tests/ported_atlas_remote_diff.rs", "empirical-only", "AtlasSelfBind.lean"),
    ("crates/mizan-gates-a/src/axiom_gate.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/src/bin/atlas_snapshot_bind.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-gates-a/src/bin/check_axiom_gate.rs", "interface-only", ""),
    ("crates/mizan-gates-a/src/bin/check_organization.rs", "interface-only", ""),
    ("crates/mizan-gates-a/src/bin/check_proof_map.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/src/lib.rs", "interface-only", ""),
    ("crates/mizan-gates-a/tests/atlas_obligations.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/tests/atlas_obligations_rung2.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/tests/atlas_snapshot_bind.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/tests/axiom_gate.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/tests/denominator_lock.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/tests/ported_check_organization.rs", "empirical-only", ""),
    ("crates/mizan-gates-a/tests/silent_green.rs", "empirical-only", ""),
    ("crates/mizan-publish-tools/src/audit.rs", "empirical-only", ""),
    ("crates/mizan-publish-tools/src/bin/publish_corrections.rs", "interface-only", ""),
    ("crates/mizan-publish-tools/src/bin/publish_evidence.rs", "interface-only", ""),
    ("crates/mizan-publish-tools/src/evidence.rs", "interface-only", ""),
    ("crates/mizan-publish-tools/src/incident.rs", "interface-only", ""),
    ("crates/mizan-publish-tools/src/lib.rs", "interface-only", ""),
    ("crates/mizan-publish-tools/src/publish.rs", "interface-only", ""),
    ("crates/mizan-publish-tools/src/seal.rs", "interface-only", ""),
    ("crates/mizan-publish-tools/tests/ported_publish_corrections.rs", "empirical-only", ""),
    ("crates/mizan-runner-core/src/bin/diff_check.rs", "empirical-only", ""),
    ("crates/mizan-runner-core/src/lib.rs", "empirical-only", ""),
    ("crates/mizan-seal-incident/src/bin/incident_protocol.rs", "interface-only", ""),
    ("crates/mizan-seal-incident/src/bin/integrity_seal.rs", "interface-only", ""),
    ("crates/mizan-seal-incident/src/incident.rs", "interface-only", ""),
    ("crates/mizan-seal-incident/src/lib.rs", "interface-only", ""),
    ("crates/mizan-seal-incident/src/seal.rs", "partial-model", "SealDirect.lean"),
    ("crates/mizan-seal-incident/tests/ported_incident_protocol.rs", "empirical-only", ""),
    ("crates/mizan-small-tools/src/bayes.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/bin/bayes_calibration_check.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/bin/difficulty_calibration.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/bin/independent_reproduction.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/bin/infer_calibration_check.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/bin/k_remaining_local_audit.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/bin/read_leg.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/bin/reproduce_atlas.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-small-tools/src/common.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/difficulty.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/independent.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/infer.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/k_audit.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/lib.rs", "interface-only", ""),
    ("crates/mizan-small-tools/src/reproduce_atlas.rs", "interface-only", "AtlasSelfBind.lean"),
    ("crates/mizan-small-tools/tests/ported.rs", "empirical-only", ""),
    ("crates/mizan-tools-shared/src/argparse.rs", "interface-only", ""),
    ("crates/mizan-tools-shared/src/glob.rs", "interface-only", ""),
    ("crates/mizan-tools-shared/src/hash.rs", "interface-only", ""),
    ("crates/mizan-tools-shared/src/json.rs", "interface-only", ""),
    ("crates/mizan-tools-shared/src/lib.rs", "interface-only", ""),
    ("crates/mizan-tools-shared/src/pytext.rs", "interface-only", ""),
    ("crates/mizan-tools-shared/src/regex/mod.rs", "empirical-only", ""),
    ("crates/mizan-tools-shared/src/regex/publish_state_set.rs", "interface-only", ""),
    ("crates/mizan-tools-shared/src/toml.rs", "interface-only", ""),
];
/// Enumerated capability-token waivers (source + reason): these
/// 10 honest capabilities name a conversion/boundary whose
/// content tokens do not occur in the segment source, so the
/// >=2 source-token relevance rule would false-FAIL them.
/// Every other entry must pass the rule; a new waiver is a
/// reviewed diff naming the source here.
const SEM_CAP_TOKEN_WAIVERS: &[&str] = &[
    "crates/engine-complexity/src/held_out.rs",
    "crates/engine-rules/src/rules.rs",
    "crates/engine-text/src/axes.rs",
    "crates/engine-text/src/textgen.rs",
    "crates/mizan-atlas-tools/src/hash.rs",
    "crates/mizan-small-tools/src/bin/read_leg.rs",
    "crates/mizan-tools-shared/src/argparse.rs",
    "crates/mizan-tools-shared/src/hash.rs",
    "crates/mizan-tools-shared/src/regex/publish_state_set.rs",
    "crates/mizan-tools-shared/src/toml.rs",
];
/// Enumerated duplicate-pair waivers: sources whose frozen
/// (capability, gap) pair is honestly shared with another
/// segment (conversion/boundary groups). A duplicate pair
/// involving any source outside this list is a semantic FAIL.
const SEM_PAIR_DUP_WAIVERS: &[&str] = &[
    "crates/engine-complexity/examples/infer_kernel_pred_measure.rs",
    "crates/engine-complexity/examples/infer_kernel_robust_measure.rs",
    "crates/engine-complexity/examples/row_merge_measure.rs",
    "crates/engine-core/src/lib.rs",
    "crates/engine-generation/src/lib.rs",
    "crates/engine-rules/src/lib.rs",
    "crates/engine-text/src/lib.rs",
    "crates/engine-uniqueness/src/lib.rs",
    "crates/engine-verify/src/lib.rs",
    "crates/gates-b/src/bin/check_premise_registry.rs",
    "crates/gates-b/src/decls.rs",
    "crates/gates-b/src/lib.rs",
    "crates/mizan-atlas-tools/src/argparse.rs",
    "crates/mizan-atlas-tools/src/atlas_graph.rs",
    "crates/mizan-atlas-tools/src/atlas_impact.rs",
    "crates/mizan-atlas-tools/src/atlas_items.rs",
    "crates/mizan-atlas-tools/src/atlas_modes.rs",
    "crates/mizan-atlas-tools/src/atlas_premise.rs",
    "crates/mizan-atlas-tools/src/atlas_toml.rs",
    "crates/mizan-atlas-tools/src/bin/atlas_remote_diff.rs",
    "crates/mizan-atlas-tools/src/bin/code_atlas.rs",
    "crates/mizan-atlas-tools/src/bin/gen_code_map.rs",
    "crates/mizan-atlas-tools/src/globmatch.rs",
    "crates/mizan-atlas-tools/src/hash.rs",
    "crates/mizan-atlas-tools/src/lib.rs",
    "crates/mizan-atlas-tools/src/toml.rs",
    "crates/mizan-publish-tools/src/bin/publish_corrections.rs",
    "crates/mizan-publish-tools/src/bin/publish_evidence.rs",
    "crates/mizan-publish-tools/src/evidence.rs",
    "crates/mizan-publish-tools/src/incident.rs",
    "crates/mizan-publish-tools/src/lib.rs",
    "crates/mizan-publish-tools/src/publish.rs",
    "crates/mizan-publish-tools/src/seal.rs",
    "crates/mizan-seal-incident/src/bin/incident_protocol.rs",
    "crates/mizan-seal-incident/src/bin/integrity_seal.rs",
    "crates/mizan-seal-incident/src/incident.rs",
    "crates/mizan-seal-incident/src/lib.rs",
    "crates/mizan-small-tools/src/bayes.rs",
    "crates/mizan-small-tools/src/bin/bayes_calibration_check.rs",
    "crates/mizan-small-tools/src/bin/difficulty_calibration.rs",
    "crates/mizan-small-tools/src/bin/independent_reproduction.rs",
    "crates/mizan-small-tools/src/bin/infer_calibration_check.rs",
    "crates/mizan-small-tools/src/bin/k_remaining_local_audit.rs",
    "crates/mizan-small-tools/src/bin/reproduce_atlas.rs",
    "crates/mizan-small-tools/src/common.rs",
    "crates/mizan-small-tools/src/difficulty.rs",
    "crates/mizan-small-tools/src/independent.rs",
    "crates/mizan-small-tools/src/infer.rs",
    "crates/mizan-small-tools/src/k_audit.rs",
    "crates/mizan-small-tools/src/lib.rs",
    "crates/mizan-small-tools/src/reproduce_atlas.rs",
    "crates/mizan-tools-shared/src/argparse.rs",
    "crates/mizan-tools-shared/src/glob.rs",
    "crates/mizan-tools-shared/src/hash.rs",
    "crates/mizan-tools-shared/src/json.rs",
    "crates/mizan-tools-shared/src/lib.rs",
    "crates/mizan-tools-shared/src/pytext.rs",
    "crates/mizan-tools-shared/src/regex/publish_state_set.rs",
    "crates/mizan-tools-shared/src/toml.rs",
];
const SEM_BOILERPLATE: &[&str] = &[
    "generic", "copied everywhere", "placeholder", "lorem ipsum",
    "capability text", "important functionality", "does things",
    "todo", "tbd", "xxx",
];
fn sem_text_errors(label: &str, field: &str, text: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let trimmed = text.trim();
    if trimmed.chars().count() < 24 || trimmed.split_whitespace().count() < 2 {
        errs.push(format!(
            "{label}: {field} lacks minimum substance ({} chars, {} words; semantic)",
            trimmed.chars().count(),
            trimmed.split_whitespace().count()
        ));
    }
    let lower = trimmed.to_lowercase();
    for marker in SEM_BOILERPLATE {
        if lower.contains(marker) {
            errs.push(format!(
                "{label}: {field} is generic boilerplate (marker {marker:?}; semantic)"
            ));
        }
    }
    errs
}
fn sem_verify_errors(root: &Path, label: &str, verify: &[String]) -> Vec<String> {
    let mut errs = Vec::new();
    if verify.is_empty() {
        errs.push(format!("{label}: verify is empty (semantic)"));
        return errs;
    }
    for cmd in verify {
        let parts: Vec<&str> = cmd.split_whitespace().collect();
        if parts.is_empty() {
            errs.push(format!("{label}: verify command is empty (semantic)"));
            continue;
        }
        let mut crate_name: Option<&str> = None;
        let mut i = 0;
        while i < parts.len() {
            if parts[i] == "-p" && i + 1 < parts.len() {
                crate_name = Some(parts[i + 1]);
                let manifest = root.join("crates").join(parts[i + 1]).join("Cargo.toml");
                if !manifest.is_file() {
                    errs.push(format!(
                        "{label}: verify names nonexistent crate {:?} in {cmd:?} (semantic)",
                        parts[i + 1]
                    ));
                }
                i += 1;
            } else if parts[i] == "--bin" && i + 1 < parts.len() {
                let bin = parts[i + 1];
                let found = match crate_name {
                    Some(c) => root
                        .join("crates").join(c).join("src/bin")
                        .join(format!("{bin}.rs")).is_file(),
                    None => std::fs::read_dir(root.join("crates"))
                        .map(|rd| {
                            rd.flatten().any(|e| {
                                e.path().join("src/bin").join(format!("{bin}.rs")).is_file()
                            })
                        })
                        .unwrap_or(false),
                };
                if !found {
                    errs.push(format!(
                        "{label}: verify names nonexistent bin target {bin:?} in {cmd:?} (semantic)"
                    ));
                }
                i += 1;
            }
            i += 1;
        }
        if (parts[0] == "sh" || parts[0] == "python3") && parts.len() > 1 {
            if !root.join(parts[1]).is_file() && !root.join("..").join(parts[1]).is_file() {
                errs.push(format!(
                    "{label}: verify names nonexistent script {:?} in {cmd:?} (semantic)",
                    parts[1]
                ));
            }
        }
    }
    errs
}
fn semantic_errors(root: &Path, entries: &[Json]) -> Vec<String> {
    let mut errs = Vec::new();
    let get = |e: &Json, k: &str| e.get_last(k).and_then(|v| v.as_str()).map(|s| s.to_string());
    let mut pair_seen: Vec<((String, String), String)> = Vec::new();
    for (index, e) in entries.iter().enumerate() {
        if e.as_obj().is_none() { continue; }
        let label = get(e, "source").unwrap_or_else(|| format!("entries[{index}]"));
        let capability = get(e, "capability");
        let gap = get(e, "gap");
        if let Some(cap) = &capability {
            errs.extend(sem_text_errors(&label, "capability", cap));
            // Capability relevance: at least 2 content tokens
            // (len>=5) must occur in the segment source text,
            // unless the source is an enumerated waiver above.
            if !SEM_CAP_TOKEN_WAIVERS.contains(&label.as_str()) {
                if let Ok(source_text) = std::fs::read_to_string(root.join(&label)) {
                    let lower_src = source_text.to_lowercase();
                    let mut hits: Vec<String> = Vec::new();
                    for tok in cap.to_lowercase().split(|c: char| !c.is_ascii_alphanumeric()) {
                        if tok.len() >= 5
                            && tok.chars().next().map(|c| c.is_ascii_alphabetic()).unwrap_or(false)
                            && !hits.iter().any(|h| h == tok)
                            && lower_src.contains(tok)
                        {
                            hits.push(tok.to_string());
                        }
                    }
                    if hits.len() < 2 {
                        errs.push(format!(
                            "{label}: capability has {} source-token hits, below 2 (semantic relevance)",
                            hits.len()
                        ));
                    }
                }
            }
        }
        if let Some(g) = &gap {
            errs.extend(sem_text_errors(&label, "gap", g));
        }
        if let (Some(cap), Some(g)) = (&capability, &gap) {
            let pair = (cap.clone(), g.clone());
            if let Some((_, first)) = pair_seen.iter().find(|(p, _)| *p == pair) {
                if !(SEM_PAIR_DUP_WAIVERS.contains(&label.as_str())
                    && SEM_PAIR_DUP_WAIVERS.contains(&first.as_str()))
                {
                    errs.push(format!(
                        "{label}: capability/gap pair duplicates {first} without enumerated waiver (semantic uniqueness)"
                    ));
                }
            } else {
                pair_seen.push((pair, label.clone()));
            }
        }
        if let Some(items) = e.get_last("verify").and_then(|v| v.as_arr()) {
            let verify: Vec<String> = items.iter()
                .filter_map(|v| v.as_str().map(|s| s.to_string())).collect();
            if verify.len() == items.len() {
                errs.extend(sem_verify_errors(root, &label, &verify));
            }
        }
        // Classification mapping + lean theorem evidence.
        let level = get(e, "level").unwrap_or_default();
        let lean: Vec<String> = e.get_last("lean").and_then(|v| v.as_arr())
            .map(|items| items.iter().filter_map(|v| v.as_str().map(|s| s.to_string())).collect())
            .unwrap_or_default();
        match SEM_CLASSIFICATION.iter().find(|(s, _, _)| *s == label.as_str()) {
            None => errs.push(format!(
                "{label}: source not in enumerated semantic classification mapping (semantic)"
            )),
            Some((_, want_level, want_lean)) => {
                if level != *want_level {
                    errs.push(format!(
                        "{label}: level {level:?} != reviewed classification {want_level:?} (semantic)"
                    ));
                }
                if lean.join(",") != *want_lean {
                    errs.push(format!(
                        "{label}: lean {lean:?} != reviewed classification [{want_lean}] (semantic)"
                    ));
                }
            }
        }
        if ["direct-model", "partial-model", "bounded-formal"].contains(&level.as_str()) {
            for name in &lean {
                if let Ok(text) = std::fs::read_to_string(root.join("lean").join(name)) {
                    let theorems = text.lines()
                        .filter(|l| {
                            let t = l.trim_start();
                            t.starts_with("theorem ") || t.starts_with("lemma ")
                        })
                        .count();
                    if theorems == 0 {
                        errs.push(format!(
                            "{label}: model level lean/{name} contains no theorem (semantic)"
                        ));
                    }
                }
            }
        }
    }
    errs
}

fn run(write_cards: bool, allow_stale_hash: bool) -> Result<i32, String> {
    let root = gate_root();
    let map_path = root.join("proof-map/proof-map.json");
    let map_text = match read_text_py(&map_path) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("FAIL {}: {} (strict schema)", map_path.display(), e);
            return Ok(1);
        }
    };
    // A manifest that does not parse (including nesting past
    // the parser cap) is a named FAIL rejection, exit 1 —
    // never a bare parse message with zero FAIL lines, and a
    // top-level plant beside the unparseable structure is
    // still named by the text pre-scan.
    let data = match parse_json(&map_text) {
        Ok(data) => data,
        Err(e) => {
            for failure in manifest_parse_failures(&map_text, &format!("{}", e)) {
                eprintln!("FAIL {}", failure);
            }
            return Ok(1);
        }
    };

    // Strict whole-manifest schema first (rung 8 bars 1-2):
    // unknown/missing/duplicate/wrong-typed keys anywhere are
    // named FAILs collected before any dependent check runs.
    // Nothing below may abort with `?` and discard them: a
    // missing or wrong-typed key skips only the checks that
    // depend on it, after its named FAIL already fired, and
    // every other fault found below is one more named FAIL in
    // the same list. Reading/parsing the manifest itself also
    // fails as named FAIL lines above (parse failure rejects
    // the whole manifest named, top-level keys pre-scanned),
    // so no path out of `run` is a bare message.
    let mut errors: Vec<String> = strict_schema_errors(&data);
    // No laundering (rung 9 bars 1-2): while any strict-schema
    // FAIL stands — wrong `schema` value, wrong entry value
    // type, unknown/missing/duplicate key — `--write-cards`
    // writes no card at all, so a bad manifest cannot be
    // normalized, stringified, or partially regenerated into
    // cards and then pass. The named FAILs above still fire
    // and the exit stays 1.
    let schema_clean = errors.is_empty();
    // Semantic classification checks (rung11 bar 4): named
    // FAILs collected with the schema FAILs; any semantic FAIL
    // blocks --write-cards below (no laundering a tampered
    // classification into regenerated cards).
    let entries_for_semantic: Vec<Json> = data
        .get_last("entries")
        .and_then(|v| v.as_arr())
        .cloned()
        .unwrap_or_default();
    let semantic = semantic_errors(&root, &entries_for_semantic);
    let semantic_clean = semantic.is_empty();
    errors.extend(semantic);
    let mut warnings: Vec<String> = Vec::new();
    let levels = data.get_last("levels").cloned().unwrap_or(Json::Null);
    let levels_valid = levels.as_obj().is_some();
    let entries_value = data.get_last("entries");
    let entries_valid = entries_value.and_then(|v| v.as_arr()).is_some();
    let entries: Vec<Json> = entries_value
        .and_then(|v| v.as_arr())
        .cloned()
        .unwrap_or_default();

    // Coverage enumerations (bar 6, ADDENDUM6 section 2.4):
    // contained walks in this file, never following a
    // symlink, regular files only. Both walks run before
    // any card write so a walk FAIL blocks ALL writes in
    // that run; identical walk FAIL lines from the two
    // enumerations (e.g. a symlinked crate directory) are
    // named once.
    let source_walk = contained_source_walk(&root);
    let sources: Vec<String> = source_walk.collected.clone();
    let card_walk = contained_card_walk(&root);
    let actual_cards: Vec<String> = card_walk.collected.clone();
    let mut walk_clean = true;
    for walk_error in source_walk.errors.iter().chain(card_walk.errors.iter()) {
        walk_clean = false;
        if !errors.contains(walk_error) {
            errors.push(walk_error.clone());
        }
    }

    // String field of an entry, for the checks that depend on
    // it. Missing or wrong-typed was already named by the
    // strict-schema check above (rung 9 bar 2 judges every
    // entry value type), so here it only skips the dependent
    // check instead of repeating the identical FAIL line.
    fn entry_string(entry: &Json, key: &str) -> Option<String> {
        entry
            .get_last(key)
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
    }
    let entry_label = |index: usize, entry: &Json| -> String {
        entry
            .get_last("source")
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
            .unwrap_or_else(|| format!("entries[{}]", index))
    };
    let string_field = |entry: &Json, key: &str| -> Option<String> {
        entry
            .get_last(key)
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
    };

    // Card containment-or-shape (rung 10 bar 1, repair 2):
    // judged for every entry, every `card` occurrence, in
    // both modes, before any card is read or written. A
    // containment-or-shape FAIL names the entry, the
    // `card` value, and the reason; the entry
    // gets no resolved path, so its card is never read,
    // written, or link-checked through the escaping or
    // non-proof-card path, and any containment-or-shape
    // FAIL blocks ALL card writes in this run
    // (all-or-nothing, same discipline as the
    // rung-9 `schema_clean` gate). Two entries resolving to
    // the same card file (raw strings may differ, e.g. an
    // internal `..` alias) are likewise a named FAIL and
    // block writes. Coverage below compares resolved
    // relative card paths, so an internal `..` / symlinked
    // parent resolving to the honest card is coverage-equal;
    // an escaping or non-proof-card card keeps its raw
    // string there and still mismatches by name.
    let root_canon: Option<PathBuf> = match std::fs::canonicalize(&root) {
        Ok(canon) => Some(canon),
        Err(e) => {
            errors.push(format!(
                "gate root {} cannot be canonicalized ({}); card containment cannot be \
                 verified (card containment)",
                root.display(),
                e
            ));
            None
        }
    };
    let mut containment_shape_clean = root_canon.is_some();
    let mut resolved_duplicate_clean = true;
    // Adjacent containment-or-shape (bar 6): judged in the
    // same pre-pass, for every `source` occurrence and
    // every `lean` element of every entry, before any
    // dependent read/hash/count/coverage/write uses the
    // value. A failing source gets no resolved path, so it
    // is never read, hashed, or counted (oracle closure);
    // a failing Lean name is never existence-probed through
    // the raw joined path. Any adjacent FAIL (missing
    // inside Lean included) blocks ALL card writes below.
    let mut adjacent_clean = root_canon.is_some();
    let mut resolved_cards: Vec<Option<PathBuf>> = Vec::with_capacity(entries.len());
    let mut resolved_sources: Vec<Option<PathBuf>> = Vec::with_capacity(entries.len());
    let mut seen_resolved: Vec<(PathBuf, String)> = Vec::new();
    let mut seen_resolved_sources: Vec<(PathBuf, String)> = Vec::new();
    let mut coverage_cards: Vec<String> = Vec::new();
    for (index, e) in entries.iter().enumerate() {
        let label = entry_label(index, e);
        let crate_name = entry_string(e, "crate");
        let mut resolved_for_entry: Option<PathBuf> = None;
        let mut resolved_source_for_entry: Option<PathBuf> = None;
        if let (Some(canon), Some(pairs)) = (&root_canon, e.as_obj()) {
            for (key, value) in pairs {
                if key == "source" {
                    // Non-string `source` was already named
                    // by the strict-schema type check; it
                    // resolves to no path and writes are
                    // blocked by schema_clean.
                    if let Some(source_rel) = value.as_str() {
                        match resolve_source_path(canon, source_rel, crate_name.as_deref()) {
                            Ok(resolved) => resolved_source_for_entry = Some(resolved),
                            Err(reason) => {
                                adjacent_clean = false;
                                resolved_source_for_entry = None;
                                errors.push(format!(
                                    "{}: entry key 'source' value {:?} fails adjacent \
                                     containment-or-shape: {} (adjacent \
                                     containment-or-shape)",
                                    label, source_rel, reason
                                ));
                            }
                        }
                    }
                    continue;
                }
                if key == "lean" {
                    // Non-array `lean` / non-string elements
                    // were already named by the strict-schema
                    // type check.
                    if let Some(items) = value.as_arr() {
                        for item in items {
                            if let Some(name) = item.as_str() {
                                match resolve_lean_name(canon, name) {
                                    Ok(_) => {}
                                    Err(LeanNameError::Missing) => {
                                        adjacent_clean = false;
                                        errors.push(format!("{}: missing lean/{}", label, name));
                                    }
                                    Err(LeanNameError::Adjacent(reason)) => {
                                        adjacent_clean = false;
                                        errors.push(format!(
                                            "{}: entry key 'lean' value {:?} fails \
                                             adjacent containment-or-shape: {} \
                                             (adjacent containment-or-shape)",
                                            label, name, reason
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                if key != "card" {
                    continue;
                }
                // Non-string `card` was already named by the
                // strict-schema type check; it resolves to no
                // path and writes are blocked by schema_clean.
                if let Some(card_rel) = value.as_str() {
                    match resolve_card_path(canon, card_rel) {
                        Ok(resolved) => resolved_for_entry = Some(resolved),
                        Err(reason) => {
                            containment_shape_clean = false;
                            resolved_for_entry = None;
                            errors.push(format!(
                                "{}: entry key 'card' value {:?} fails card containment-or-shape: \
                                 {} (card containment-or-shape)",
                                label, card_rel, reason
                            ));
                        }
                    }
                }
            }
        }
        if let Some(resolved) = &resolved_for_entry {
            if let Some((_, first_label)) = seen_resolved.iter().find(|(seen, _)| seen == resolved)
            {
                resolved_duplicate_clean = false;
                errors.push(format!(
                    "{}: duplicate card paths: card resolves to {} already claimed by {} \
                     (card containment)",
                    label,
                    resolved.display(),
                    first_label
                ));
            } else {
                seen_resolved.push((resolved.clone(), label.clone()));
            }
        }
        if let Some(card_rel) = string_field(e, "card") {
            coverage_cards.push(match (&root_canon, &resolved_for_entry) {
                (Some(canon), Some(resolved)) => rel_str(canon, resolved),
                _ => card_rel,
            });
        }
        resolved_cards.push(resolved_for_entry);
        // Two entries resolving to the same source file are
        // a named duplicate FAIL blocking writes (bar 6
        // section 2.1), raw strings differing or not.
        if let Some(resolved) = &resolved_source_for_entry {
            if let Some((_, first_label)) = seen_resolved_sources
                .iter()
                .find(|(seen, _)| seen == resolved)
            {
                adjacent_clean = false;
                errors.push(format!(
                    "{}: duplicate source entries: source resolves to {} already \
                     claimed by {} (adjacent containment-or-shape)",
                    label,
                    root_canon
                        .as_ref()
                        .map(|canon| rel_str(canon, resolved))
                        .unwrap_or_default(),
                    first_label
                ));
            } else {
                seen_resolved_sources.push((resolved.clone(), label.clone()));
            }
        }
        resolved_sources.push(resolved_source_for_entry);
    }
    // Theory Lean names (bar 6 section 2.2): every
    // occurrence of `theory_lean_files`, every element,
    // judged before any card write; a failing name is
    // never existence-probed through the raw joined path.
    if let (Some(canon), Some(pairs)) = (&root_canon, data.as_obj()) {
        for (key, value) in pairs {
            if key != "theory_lean_files" {
                continue;
            }
            if let Some(items) = value.as_arr() {
                for item in items {
                    if let Some(name) = item.as_str() {
                        match resolve_lean_name(canon, name) {
                            Ok(_) => {}
                            Err(LeanNameError::Missing) => {
                                adjacent_clean = false;
                                errors.push(format!("theory layer: missing lean/{}", name));
                            }
                            Err(LeanNameError::Adjacent(reason)) => {
                                adjacent_clean = false;
                                errors.push(format!(
                                    "theory layer: key 'theory_lean_files' value {:?} \
                                     fails adjacent containment-or-shape: {} (adjacent \
                                     containment-or-shape)",
                                    name, reason
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    // No laundering, extended (rung 10 bars 1 and 6):
    // `--write-cards` writes no card at all while any
    // strict-schema FAIL, any card-containment-or-shape
    // FAIL, a resolved-duplicate card, any adjacent
    // source/lean/theory containment-or-shape FAIL, or any
    // walk FAIL stands — no partial write set from a bad
    // manifest, no write outside the root from an escaping
    // card, no overwrite of a non-proof-card inside file
    // from a shape-failing card, and no card regenerated
    // from an escaped source/Lean claim laundering it into
    // the tree. `--allow-stale-hash` never downgrades an
    // adjacent or walk FAIL.
    let writes_allowed = schema_clean
        && semantic_clean
        && containment_shape_clean
        && resolved_duplicate_clean
        && adjacent_clean
        && walk_clean;

    // Coverage is a dependent check: it runs only when
    // `entries` is an array and every entry names its source,
    // otherwise the named schema FAIL already fired and a
    // coverage mismatch would only restate it less precisely.
    // Coverage compares resolved relative source paths
    // against the contained walk set (bar 6 section 2.1),
    // so an internal-`..`/re-entry alias of the honest
    // source is coverage-equal; a failing source keeps its
    // raw string there and still mismatches by name,
    // identically whether an outside target exists or not.
    let mapped: Vec<String> = entries
        .iter()
        .enumerate()
        .filter_map(|(index, e)| {
            string_field(e, "source").map(|source_rel| {
                match (&root_canon, resolved_sources.get(index).cloned().flatten()) {
                    (Some(canon), Some(resolved)) => rel_str(canon, &resolved),
                    _ => source_rel,
                }
            })
        })
        .collect();
    if entries_valid && mapped.len() == entries.len() {
        let mut mapped_sorted = mapped.clone();
        mapped_sorted.sort();
        if mapped_sorted != sources {
            let src_set: HashSet<&String> = sources.iter().collect();
            let map_set: HashSet<&String> = mapped.iter().collect();
            let mut unmapped: Vec<String> =
                src_set.difference(&map_set).map(|s| (*s).clone()).collect();
            let mut orphan: Vec<String> =
                map_set.difference(&src_set).map(|s| (*s).clone()).collect();
            unmapped.sort();
            orphan.sort();
            errors.push(format!(
                "coverage mismatch: mapped={} actual={} unmapped={} orphan={}",
                mapped.len(),
                sources.len(),
                py_repr_str_list(&unmapped),
                py_repr_str_list(&orphan)
            ));
        }
    }
    if mapped.len() != mapped.iter().collect::<HashSet<_>>().len() {
        errors.push("duplicate source entries".to_string());
    }
    let cards: Vec<String> = entries
        .iter()
        .filter_map(|e| string_field(e, "card"))
        .collect();
    if cards.len() != cards.iter().collect::<HashSet<_>>().len() {
        errors.push("duplicate card paths".to_string());
    }

    for (index, e) in entries.iter().enumerate() {
        if e.as_obj().is_none() {
            // Named by the schema check; no dependent check can
            // run on a non-object entry.
            continue;
        }
        let label = entry_label(index, e);
        let source = entry_string(e, "source");
        let level = entry_string(e, "level");
        if let Some(level) = &level {
            if !ALLOWED.iter().any(|k| *k == level.as_str()) {
                errors.push(format!("{}: forbidden/unknown level {}", label, level));
            }
        }
        for claim in FORBIDDEN_CLAIMS {
            if e.contains_lower(claim) {
                errors.push(format!("{}: forbidden claim {}", label, claim));
            }
        }
        // Only the adjacent-resolved source path is ever
        // read, hashed, or counted (bar 6 oracle closure);
        // an entry whose source failed containment-or-shape
        // has no resolved path and is skipped here, its
        // named FAIL already fired, so no outside counts or
        // hash confirmation can leak.
        if let (Some(source), Some(src)) =
            (&source, &resolved_sources.get(index).cloned().flatten())
        {
            {
                match std::fs::read(src) {
                    Err(err) => {
                        errors.push(format!("{}: cannot read source: {}", source, err));
                    }
                    Ok(raw) => {
                        let digest = sha256_hex(&raw);
                        if let Some(claimed) = entry_string(e, "sha256") {
                            if digest != claimed {
                                let msg =
                                    format!("{}: source changed since classification", source);
                                if allow_stale_hash {
                                    warnings.push(msg);
                                } else {
                                    errors.push(msg);
                                }
                            }
                        }
                        match String::from_utf8(raw) {
                            Err(_) => {
                                errors.push(format!("{}: invalid utf-8", source));
                            }
                            Ok(text) => {
                                // Declared marker lines only (rung3
                                // section 3): trim(line) == the marker,
                                // not a test count and not a bound in
                                // either direction; residuals are named
                                // at the counter claim site above. The
                                // manifest key is renamed accordingly;
                                // entries still carrying the old `tests`
                                // key (or any unknown/missing/duplicate
                                // key) are rejected by the strict schema
                                // check at the top of `run`.
                                let actual: [(&str, i64); 3] = [
                                    ("lines", splitlines_count(&text) as i64),
                                    ("functions", count_functions(&text) as i64),
                                    (
                                        "declared_test_marker_lines",
                                        count_declared_test_marker_lines(&text) as i64,
                                    ),
                                ];
                                for (key, value) in actual {
                                    let claimed = e.get_last(key);
                                    let matches = claimed.and_then(|v| v.as_i64()) == Some(value);
                                    if !matches {
                                        errors.push(format!(
                                            "{}: card {}={} but source has {}",
                                            source,
                                            key,
                                            claimed
                                                .map(|v| {
                                                    v.py_str_flavor(
                                                        mizan_tools_shared::json::Flavor::GatesA,
                                                    )
                                                })
                                                .unwrap_or_else(|| "None".into()),
                                            value
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Lean names were judged in the adjacent pre-pass
        // above (bar 6); no existence check runs here, so a
        // failing name is never probed through the raw
        // joined path. The model-level requirement counts
        // only form-valid single-component `.lean` names,
        // so `lean: [""]` (or any path-form value) no longer
        // satisfies it; missing/wrong-typed `lean` was
        // already named by the strict schema check.
        if let Some(items) = e.get_last("lean").and_then(|v| v.as_arr()) {
            let form_valid = items
                .iter()
                .filter(|item| {
                    item.as_str()
                        .map(|name| lean_name_form_error(name).is_none())
                        .unwrap_or(false)
                })
                .count();
            if let Some(level) = &level {
                if ["direct-model", "partial-model", "bounded-formal"]
                    .iter()
                    .any(|k| *k == level.as_str())
                    && form_valid == 0
                {
                    errors.push(format!("{}: model level without Lean file", label));
                }
            }
        }
        // Card render/compare depends on source + card + a
        // usable `levels` object + the fields `card_text`
        // reads; a render failure is a named FAIL for this
        // entry, never an abort discarding the schema FAILs
        // collected above, and a missing/wrong-typed `levels`
        // (already named) skips rendering instead of flooding
        // stale-card FAILs or writing fallback-description
        // cards under `--write-cards`.
        let card_rel = entry_string(e, "card");
        // Only the containment-or-shape-resolved path is ever
        // read, written, or link-checked (rung 10 bar 1); an
        // entry whose card failed containment-or-shape has
        // no resolved path
        // and is skipped here, its named FAIL already fired.
        let resolved_card = resolved_cards.get(index).cloned().flatten();
        if let (Some(_), Some(card_rel), Some(card)) = (&source, &card_rel, &resolved_card) {
            if !levels_valid {
                continue;
            }
            let card_depth = root_canon
                .as_ref()
                .and_then(|canon| card.strip_prefix(canon).ok())
                .map(|rel| rel.components().count().saturating_sub(1))
                .unwrap_or(0);
            match card_text(e, &levels, card_depth) {
                Err(msg) => {
                    errors.push(format!("{}: card cannot be rendered: {}", label, msg));
                }
                Ok(expected) => {
                    if write_cards && !writes_allowed {
                        // No laundering / no escape: a
                        // strict-schema FAIL, a
                        // card-containment-or-shape FAIL, or a
                        // resolved-duplicate card
                        // already fired above; write no card at
                        // all in this run (rungs 9-10).
                    } else if write_cards {
                        let parent_ok = match card.parent() {
                            Some(parent) => match std::fs::create_dir_all(parent) {
                                Ok(()) => true,
                                Err(err) => {
                                    errors.push(format!(
                                        "{}: cannot create card directory: {}",
                                        card_rel, err
                                    ));
                                    false
                                }
                            },
                            None => true,
                        };
                        if parent_ok {
                            if let Err(err) = std::fs::write(card, &expected) {
                                errors.push(format!("{}: cannot write card: {}", card_rel, err));
                            }
                        }
                    } else if !card.exists() {
                        errors.push(format!("missing card {}", card_rel));
                    } else {
                        match read_text_py(card) {
                            Err(err) => {
                                errors.push(format!("{}: {}", card.display(), err));
                            }
                            Ok(actual_card) => {
                                if actual_card != expected {
                                    errors.push(format!(
                                        "stale card {} (run --write-cards after review)",
                                        card_rel
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            if card.exists() {
                match read_text_py(card) {
                    Err(err) => {
                        errors.push(format!("{}: {}", card.display(), err));
                    }
                    Ok(card_text_now) => {
                        let parent: PathBuf =
                            card.parent().map(|p| p.to_path_buf()).unwrap_or_default();
                        for link in card_links(&card_text_now) {
                            // (card.parent / link).resolve().exists()
                            if !parent.join(&link).exists() {
                                errors.push(format!("{}: broken link {}", card_rel, link));
                            }
                        }
                    }
                }
            }
        }
    }

    // Theory Lean names and the card coverage enumeration
    // were judged/computed in the adjacent pre-pass and the
    // contained walks above (bar 6), before any card write.

    // Dependent on every entry naming its card, like coverage.
    // Compared on resolved relative card paths (rung 10 bar 1).
    if entries_valid && !write_cards && coverage_cards.len() == entries.len() {
        let mut cards_sorted = coverage_cards.clone();
        cards_sorted.sort();
        if actual_cards != cards_sorted {
            let actual_set: HashSet<&String> = actual_cards.iter().collect();
            let card_set: HashSet<&String> = coverage_cards.iter().collect();
            let mut orphan: Vec<String> = actual_set
                .difference(&card_set)
                .map(|s| (*s).clone())
                .collect();
            orphan.sort();
            errors.push(format!(
                "card coverage mismatch: actual={} mapped={} orphan={}",
                actual_cards.len(),
                cards.len(),
                py_repr_str_list(&orphan)
            ));
        }
    }

    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for e in &entries {
        if let Some(level) = string_field(e, "level") {
            *counts.entry(level).or_insert(0) += 1;
        }
    }
    let lines_of = |e: &Json| e.get_last("lines").and_then(|v| v.as_i64()).unwrap_or(0);
    let mut large: Vec<(i64, String)> = entries
        .iter()
        .filter(|e| lines_of(e) >= 1500)
        .filter_map(|e| string_field(e, "source").map(|source| (lines_of(e), source)))
        .collect();
    println!("segments: {}", entries.len());
    println!(
        "levels: {}",
        counts
            .iter()
            .map(|(k, v)| format!("{}={}", k, v))
            .collect::<Vec<_>>()
            .join(", ")
    );
    println!(
        "rust lines mapped: {}",
        entries.iter().map(lines_of).sum::<i64>()
    );
    let sum_key = |k: &str| {
        entries
            .iter()
            .map(|e| e.get_last(k).and_then(|v| v.as_i64()).unwrap_or(0))
            .sum::<i64>()
    };
    println!(
        "functions mapped: {}; declared #[test] marker lines (not a test count, not a bound; residuals named at the counter claim site): {}",
        sum_key("functions"),
        sum_key("declared_test_marker_lines")
    );
    println!(
        "large segments >=1500 lines (split candidates): {}",
        large.len()
    );
    large.sort_by(|a, b| b.cmp(a)); // sorted(large, reverse=True)
    for (lines, source) in &large {
        println!("  {:5} {}", lines, source);
    }
    for w in &warnings {
        println!("WARNING {}", w);
    }
    if !errors.is_empty() {
        for err in &errors {
            eprintln!("FAIL {}", err);
        }
        return Ok(1);
    }
    println!("PROOF MAP OK: every Rust segment has one adjacent card; no executable-proof claim");
    Ok(0)
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let specs = [
        OptSpec {
            long: "write-cards",
            takes_value: false,
        },
        OptSpec {
            long: "allow-stale-hash",
            takes_value: false,
        },
    ];
    match parse_args(
        "check_proof_map.py",
        "[-h] [--write-cards] [--allow-stale-hash]",
        &specs,
        &argv,
    ) {
        ParseOutcome::Help => {
            print!(
                "usage: check_proof_map.py [-h] [--write-cards] [--allow-stale-hash]\n\
                 \n\
                 options:\n\
                 \x20 -h, --help          show this help message and exit\n\
                 \x20 --write-cards       regenerate adjacent cards\n\
                 \x20 --allow-stale-hash  report stale hashes without failing (audit only)\n"
            );
            ExitCode::from(0)
        }
        ParseOutcome::Error(text) => {
            eprint!("{}", text);
            ExitCode::from(2)
        }
        ParseOutcome::Ok(found) => {
            let write_cards = found.iter().any(|(n, _)| n == "write-cards");
            let allow_stale = found.iter().any(|(n, _)| n == "allow-stale-hash");
            match run(write_cards, allow_stale) {
                Ok(code) => ExitCode::from(code as u8),
                Err(msg) => {
                    eprintln!("{}", msg);
                    ExitCode::from(1)
                }
            }
        }
    }
}

// Keep Path referenced for the parent-join documentation above.
#[allow(dead_code)]
fn _path_marker(_: &Path) {}

#[cfg(test)]
mod tests {
    use super::{
        count_declared_test_marker_lines, manifest_parse_failures, parse_json, resolve_card_path,
        sem_text_errors, sem_verify_errors, semantic_errors,
        strict_schema_errors, ENTRY_KEYS, ENTRY_NONNEG_INT_KEYS, ENTRY_STRING_ARRAY_KEYS,
        ENTRY_STRING_KEYS,
    };
    use std::path::PathBuf;

    /// One honest entry, reused by the schema fixtures below.
    const HONEST_ENTRY: &str = r#"{"source":"crates/x/src/a.rs","card":"crates/x/proof/src/a.md",
        "crate":"x","lines":10,"functions":2,"declared_test_marker_lines":6,
        "sha256":"00","level":"interface-only","lean":[],
        "capability":"c","gap":"g","verify":["true"]}"#;

    /// Honest whole manifest (7 top keys, 5 `levels` keys)
    /// around one entry fixture.
    fn manifest_with_entry(entry: &str) -> String {
        format!(
            r#"{{"schema":1,"snapshot":"s","canonical_lean":"lean",
                "levels":{{"direct-model":"d","partial-model":"p","bounded-formal":"b",
                           "empirical-only":"e","interface-only":"i"}},
                "entries":[{entry}],"theory_lean_files":[],"theory_note":"n"}}"#
        )
    }

    fn errors_for_manifest(manifest: &str) -> Vec<String> {
        let data = parse_json(manifest).expect("fixture parses");
        strict_schema_errors(&data)
    }

    fn errors_for_entry(entry: &str) -> Vec<String> {
        errors_for_manifest(&manifest_with_entry(entry))
    }

    fn has(errors: &[String], needle: &str) -> bool {
        errors.iter().any(|e| e.contains(needle))
    }

    /// Strict entry schema (rung 7; rung-6 held-out plants):
    /// legacy `tests` at any value, unknown keys, missing
    /// keys, and duplicate JSON keys must each produce a named
    /// error, while an honest 12-key entry in an honest
    /// manifest produces none. The GatesA parser preserves
    /// duplicate keys, so these fixtures exercise the real
    /// parse path, not a hand-built object.
    #[test]
    fn strict_entry_schema_rejects_legacy_unknown_and_duplicate_keys() {
        assert_eq!(
            errors_for_entry(HONEST_ENTRY),
            Vec::<String>::new(),
            "honest manifest + entry"
        );
        // Both-keys plant: correct new key plus legacy key,
        // first at the same value, then at 999. Both flip.
        for legacy_value in [6, 999] {
            let both = HONEST_ENTRY.replacen(
                "\"declared_test_marker_lines\":6",
                &format!("\"declared_test_marker_lines\":6,\"tests\":{legacy_value}"),
                1,
            );
            let errors = errors_for_entry(&both);
            assert_eq!(errors.len(), 1, "tests={legacy_value}: {errors:?}");
            assert!(
                has(&errors, "crates/x/src/a.rs") && has(&errors, "legacy entry key 'tests'"),
                "{errors:?}"
            );
        }
        // Legacy key alone (revert plant): named as legacy AND
        // the renamed key named missing (rung 8 bar 2), not
        // merely caught as a missing new key elsewhere.
        let reverted = HONEST_ENTRY.replacen("declared_test_marker_lines", "tests", 1);
        let errors = errors_for_entry(&reverted);
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(has(&errors, "legacy entry key 'tests'"), "{errors:?}");
        assert!(
            has(
                &errors,
                "missing required entry key 'declared_test_marker_lines'"
            ),
            "{errors:?}"
        );
        // Unknown key.
        let unknown = HONEST_ENTRY.replacen("\"verify\"", "\"bogus_key\":1,\"verify\"", 1);
        let errors = errors_for_entry(&unknown);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(has(&errors, "unknown entry key 'bogus_key'"), "{errors:?}");
        // Duplicate key in the entry (first 999, then 6: the
        // get_last-silent shape from rung 6).
        let duplicate = HONEST_ENTRY.replacen(
            "\"declared_test_marker_lines\":6",
            "\"declared_test_marker_lines\":999,\"declared_test_marker_lines\":6",
            1,
        );
        let errors = errors_for_entry(&duplicate);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            has(
                &errors,
                "duplicate JSON key 'declared_test_marker_lines' in entry"
            ),
            "{errors:?}"
        );
        // Duplicate legacy key: named as legacy and duplicate.
        let dup_legacy = HONEST_ENTRY.replacen(
            "\"declared_test_marker_lines\":6",
            "\"declared_test_marker_lines\":6,\"tests\":6,\"tests\":999",
            1,
        );
        assert_eq!(errors_for_entry(&dup_legacy).len(), 2);
        // Non-object entry.
        let errors = errors_for_entry("42");
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            has(&errors, "entries[0]: entry is not a JSON object"),
            "{errors:?}"
        );
        // Duplicate keys at the top level and in `levels`.
        let manifest = manifest_with_entry(HONEST_ENTRY)
            .replacen(
                "\"interface-only\":\"i\"",
                "\"interface-only\":\"i\",\"interface-only\":\"j\"",
                1,
            )
            .replacen(
                "\"theory_note\":\"n\"",
                "\"theory_note\":\"n\",\"entries\":[]",
                1,
            );
        let errors = errors_for_manifest(&manifest);
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(
            has(&errors, "duplicate JSON key 'entries' at top level"),
            "{errors:?}"
        );
        assert!(
            has(&errors, "duplicate JSON key 'interface-only' in 'levels'"),
            "{errors:?}"
        );
    }

    /// Whole-manifest schema (rung 8 bar 1): top-level and
    /// `levels` unknown keys, top-level field types, missing
    /// top/`levels` keys, and duplicate keys in nested values
    /// anywhere, each named by location + key + reason.
    #[test]
    fn whole_manifest_schema_rejects_unknown_typed_and_nested_duplicate() {
        let honest = manifest_with_entry(HONEST_ENTRY);
        assert_eq!(errors_for_manifest(&honest), Vec::<String>::new());
        // T1/T3: unknown top-level keys, legacy-shaped and
        // forbidden-claim-shaped alike.
        for plant in ["\"tests\":999,", "\"fully-proven-rust\":\"claimed\","] {
            let errors = errors_for_manifest(&honest.replacen("{", &format!("{{{plant}"), 1));
            assert_eq!(errors.len(), 1, "{plant}: {errors:?}");
            assert!(has(&errors, "unknown top-level key"), "{errors:?}");
        }
        // L2/L4: unknown `levels` keys, claim-shaped and
        // lookalike alike.
        for plant in [
            "\"fully-proven-rust\":\"claimed\",",
            "\"direct_model\":\"lookalike\",",
        ] {
            let errors = errors_for_manifest(&honest.replacen(
                "\"levels\":{",
                &format!("\"levels\":{{{plant}"),
                1,
            ));
            assert_eq!(errors.len(), 1, "{plant}: {errors:?}");
            assert!(has(&errors, "unknown 'levels' key"), "{errors:?}");
        }
        // Y1-Y10 shapes: wrong top-level types, each named.
        let type_plants: [(&str, &str, &str); 10] = [
            ("\"schema\":1", "\"schema\":{\"tests\":999}", "'schema' must be exactly integer 1"),
            ("\"schema\":1", "\"schema\":\"1\"", "'schema' must be exactly integer 1"),
            (
                "\"snapshot\":\"s\"",
                "\"snapshot\":{\"tests\":999}",
                "'snapshot' must be a string",
            ),
            (
                "\"theory_note\":\"n\"",
                "\"theory_note\":{\"tests\":999}",
                "'theory_note' must be a string",
            ),
            (
                "\"canonical_lean\":\"lean\"",
                "\"canonical_lean\":{\"tests\":999}",
                "'canonical_lean' must be a string",
            ),
            (
                "\"theory_lean_files\":[]",
                "\"theory_lean_files\":{\"tests\":999}",
                "'theory_lean_files' must be an array of strings",
            ),
            (
                "\"theory_lean_files\":[]",
                "\"theory_lean_files\":[{\"tests\":999}]",
                "'theory_lean_files[0]' must be a string",
            ),
            (
                "\"interface-only\":\"i\"",
                "\"interface-only\":{\"tests\":999}",
                "'levels' key 'interface-only' must be a string",
            ),
            (
                "\"levels\":{\"direct-model\":\"d\",\"partial-model\":\"p\",\"bounded-formal\":\"b\",\n                           \"empirical-only\":\"e\",\"interface-only\":\"i\"}",
                "\"levels\":[]",
                "'levels' must be an object",
            ),
            ("\"entries\":[", "\"entries\":{", "'entries' must be an array"),
        ];
        for (from, to, needle) in type_plants {
            let planted = if from == "\"entries\":[" {
                honest.replacen(
                    &format!("\"entries\":[{HONEST_ENTRY}]"),
                    "\"entries\":{}",
                    1,
                )
            } else {
                honest.replacen(from, to, 1)
            };
            assert_ne!(planted, honest, "plant applied: {from}");
            let errors = errors_for_manifest(&planted);
            assert!(has(&errors, needle), "{from} -> {to}: {errors:?}");
        }
        // Missing top-level and `levels` keys are named
        // (bar 2 M-T / M-L shapes, sampled here only:
        // `theory_note` 1/7 top keys + `bounded-formal`;
        // no plant differential covering all 7 is claimed
        // or evidenced in the rung-8 logs).
        let errors = errors_for_manifest(&honest.replacen("\"theory_note\":\"n\"", "\"x\":1", 1));
        assert!(
            has(&errors, "missing required top-level key 'theory_note'"),
            "{errors:?}"
        );
        let errors = errors_for_manifest(&honest.replacen("\"bounded-formal\":\"b\",", "", 1));
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            has(&errors, "missing required 'levels' key 'bounded-formal'"),
            "{errors:?}"
        );
        // N1-N5 shapes: duplicate keys in nested values, named
        // by path + key, not only by a side-effect FAIL.
        let nested_plants: [(String, &str); 5] = [
            (
                manifest_with_entry(&HONEST_ENTRY.replacen(
                    "\"gap\":\"g\"",
                    "\"gap\":{\"x\":1,\"x\":2,\"tests\":999}",
                    1,
                )),
                "duplicate JSON key 'x' at entries[0].gap",
            ),
            (
                manifest_with_entry(&HONEST_ENTRY.replacen(
                    "\"verify\":[\"true\"]",
                    "\"verify\":[{\"x\":1,\"x\":2}]",
                    1,
                )),
                "duplicate JSON key 'x' at entries[0].verify[0]",
            ),
            (
                honest.replacen(
                    "\"levels\":{",
                    "\"levels\":{\"extra-level\":{\"a\":1,\"a\":2},",
                    1,
                ),
                "duplicate JSON key 'a' at levels.extra-level",
            ),
            (
                honest.replacen("{", "{\"extra\":{\"a\":1,\"a\":2,\"tests\":999},", 1),
                "duplicate JSON key 'a' at extra",
            ),
            (
                honest.replacen(
                    "\"theory_lean_files\":[]",
                    "\"theory_lean_files\":[{\"a\":1,\"a\":2}]",
                    1,
                ),
                "duplicate JSON key 'a' at theory_lean_files[0]",
            ),
        ];
        for (planted, needle) in nested_plants {
            let errors = errors_for_manifest(&planted);
            assert!(has(&errors, needle), "{needle}: {errors:?}");
        }
    }

    /// No masking (rung 8 bar 2): a schema plant plus an
    /// abort-shaped plant (missing key, wrong container,
    /// non-object entry/top) names BOTH in one error list;
    /// nothing collected is discarded. K1-K8 shapes.
    #[test]
    fn schema_errors_are_never_masked_by_missing_or_wrong_typed_keys() {
        let honest = manifest_with_entry(HONEST_ENTRY);
        // K1: entry legacy `tests` + missing `crate`.
        let entry = HONEST_ENTRY.replacen("\"crate\":\"x\",", "", 1).replacen(
            "\"verify\"",
            "\"tests\":999,\"verify\"",
            1,
        );
        let errors = errors_for_entry(&entry);
        assert!(has(&errors, "legacy entry key 'tests'"), "{errors:?}");
        assert!(
            has(&errors, "missing required entry key 'crate'"),
            "{errors:?}"
        );
        // K2: unknown entry key + missing `source` (label falls
        // back to entries[0]).
        let entry = HONEST_ENTRY
            .replacen("\"source\":\"crates/x/src/a.rs\",", "", 1)
            .replacen("\"verify\"", "\"bogus_key\":1,\"verify\"", 1);
        let errors = errors_for_entry(&entry);
        assert!(
            has(&errors, "entries[0]: unknown entry key 'bogus_key'"),
            "{errors:?}"
        );
        assert!(
            has(&errors, "entries[0]: missing required entry key 'source'"),
            "{errors:?}"
        );
        // K3: duplicate marker key + missing `level`.
        let entry = HONEST_ENTRY
            .replacen("\"level\":\"interface-only\",", "", 1)
            .replacen(
                "\"declared_test_marker_lines\":6",
                "\"declared_test_marker_lines\":999,\"declared_test_marker_lines\":6",
                1,
            );
        let errors = errors_for_entry(&entry);
        assert!(
            has(
                &errors,
                "duplicate JSON key 'declared_test_marker_lines' in entry"
            ),
            "{errors:?}"
        );
        assert!(
            has(&errors, "missing required entry key 'level'"),
            "{errors:?}"
        );
        // K4: top-level `tests` + missing `entries`.
        let planted = honest.replacen("{", "{\"tests\":999,", 1).replacen(
            &format!("\"entries\":[{HONEST_ENTRY}],"),
            "",
            1,
        );
        assert_ne!(planted, honest);
        let errors = errors_for_manifest(&planted);
        assert!(has(&errors, "unknown top-level key 'tests'"), "{errors:?}");
        assert!(
            has(&errors, "missing required top-level key 'entries'"),
            "{errors:?}"
        );
        // K5: `levels` claim key + entry missing `gap`.
        let planted = manifest_with_entry(&HONEST_ENTRY.replacen("\"gap\":\"g\",", "", 1))
            .replacen(
                "\"levels\":{",
                "\"levels\":{\"fully-proven-rust\":\"claimed\",",
                1,
            );
        let errors = errors_for_manifest(&planted);
        assert!(
            has(&errors, "unknown 'levels' key 'fully-proven-rust'"),
            "{errors:?}"
        );
        assert!(
            has(&errors, "missing required entry key 'gap'"),
            "{errors:?}"
        );
        // K6: non-object first entry + legacy key in the next.
        let planted = honest.replacen(
            "\"entries\":[",
            &format!(
                "\"entries\":[42,{},",
                HONEST_ENTRY.replacen("\"verify\"", "\"tests\":999,\"verify\"", 1)
            ),
            1,
        );
        // entries is now [42, {entry-with-tests}, {honest}]:
        // both the non-object and the legacy key are named.
        let errors = errors_for_manifest(&planted);
        assert!(
            has(&errors, "entries[0]: entry is not a JSON object"),
            "{errors:?}"
        );
        assert!(has(&errors, "legacy entry key 'tests'"), "{errors:?}");
        // K7: top-level `tests` + `entries` wrong container.
        let planted = honest.replacen("{", "{\"tests\":999,", 1).replacen(
            &format!("\"entries\":[{HONEST_ENTRY}]"),
            "\"entries\":{}",
            1,
        );
        let errors = errors_for_manifest(&planted);
        assert!(has(&errors, "unknown top-level key 'tests'"), "{errors:?}");
        assert!(has(&errors, "'entries' must be an array"), "{errors:?}");
        // K8: non-object manifest.
        let errors = errors_for_manifest("[]");
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(has(&errors, "top level is not a JSON object"), "{errors:?}");
        // Every missing entry key, one at a time, all 12 named
        // (M-E1..M-E12 shapes at schema level).
        let fragments: [(&str, &str); 12] = [
            ("\"source\":\"crates/x/src/a.rs\",", "source"),
            ("\"card\":\"crates/x/proof/src/a.md\",", "card"),
            ("\"crate\":\"x\",", "crate"),
            ("\"lines\":10,", "lines"),
            ("\"functions\":2,", "functions"),
            (
                "\"declared_test_marker_lines\":6,",
                "declared_test_marker_lines",
            ),
            ("\"sha256\":\"00\",", "sha256"),
            ("\"level\":\"interface-only\",", "level"),
            ("\"lean\":[],", "lean"),
            ("\"capability\":\"c\",", "capability"),
            ("\"gap\":\"g\",", "gap"),
            (",\"verify\":[\"true\"]", "verify"),
        ];
        for (fragment, key) in fragments {
            let entry = HONEST_ENTRY.replacen(fragment, "", 1);
            assert_ne!(entry, HONEST_ENTRY, "plant applied: {key}");
            let errors = errors_for_entry(&entry);
            assert!(
                has(&errors, &format!("missing required entry key '{key}'")),
                "{key}: {errors:?}"
            );
        }
    }

    /// Rung-8 blind hole: nesting past the parser cap used to
    /// exit 1 with zero FAIL lines and a bare `nesting too
    /// deep`, discarding a top-level plant beside it. The
    /// parse failure must now be named FAIL lines: unknown
    /// top-level keys from the text pre-scan plus a named
    /// whole-manifest rejection (strict schema, nesting
    /// depth). Declared limit asserted, not hidden: the
    /// duplicate key 450 objects deep is not individually
    /// named, because that structure never parses.
    #[test]
    fn unparseable_deep_manifest_rejected_by_named_fail_lines() {
        let mut deep = String::from("{\"tests\":999,\"extra\":");
        for _ in 0..450 {
            deep.push_str("{\"x\":");
        }
        deep.push_str("{\"x\":1,\"x\":2}");
        for _ in 0..450 {
            deep.push('}');
        }
        deep.push('}');
        let parse_error = match parse_json(&deep) {
            Ok(_) => panic!("450-deep manifest must not parse"),
            Err(e) => format!("{}", e),
        };
        assert!(parse_error.contains("nesting"), "{parse_error}");
        let failures = manifest_parse_failures(&deep, &parse_error);
        assert!(
            has(&failures, "unknown top-level key 'tests' rejected"),
            "{failures:?}"
        );
        assert!(
            has(&failures, "unknown top-level key 'extra' rejected"),
            "{failures:?}"
        );
        assert!(has(&failures, "manifest rejected whole"), "{failures:?}");
        assert!(has(&failures, "strict schema"), "{failures:?}");
        assert!(has(&failures, "nesting depth"), "{failures:?}");
        assert!(
            has(&failures, "cannot be individually named"),
            "{failures:?}"
        );
        // Declared limit: the inner duplicate is not named.
        assert!(!has(&failures, "duplicate JSON key 'x'"), "{failures:?}");
        // Escaped and duplicate top-level keys are named by
        // the pre-scan even when the text is truncated.
        let failures =
            manifest_parse_failures("{\"\\u0074ests\":1,\"tests\":2,", "unexpected end of input");
        assert!(
            has(&failures, "unknown top-level key 'tests' rejected"),
            "{failures:?}"
        );
        assert!(
            has(&failures, "duplicate JSON key 'tests' at top level"),
            "{failures:?}"
        );
        assert!(has(&failures, "manifest rejected whole"), "{failures:?}");
        assert!(!has(&failures, "nesting depth"), "{failures:?}");
        // Garbage with no top-level object still rejects named,
        // never an empty (bare) failure list.
        let failures = manifest_parse_failures("not json", "expected value");
        assert_eq!(failures.len(), 1, "{failures:?}");
        assert!(has(&failures, "manifest rejected whole"), "{failures:?}");
    }

    /// Schema value pin (rung 9 bar 1): exactly integer 1.
    /// Wrong integers, the float forms `1.0`/`1e0`, the
    /// non-canonical token `01` the lax parser accepts,
    /// booleans, string `"1"`, null, and containers each flip
    /// to one named FAIL stating expected and actual; the
    /// rung-8 silent case `schema=2` is the required flip. A
    /// shadowed first `schema:2` beside a later `schema:1`
    /// is named too (every occurrence judged).
    #[test]
    fn schema_pin_is_exactly_integer_one() {
        let honest = manifest_with_entry(HONEST_ENTRY);
        assert_eq!(errors_for_manifest(&honest), Vec::<String>::new());
        let plants: [(&str, &str); 12] = [
            ("2", "integer 2"),
            ("0", "integer 0"),
            ("-1", "integer -1"),
            ("1.0", "float 1.0"),
            ("1e0", "float 1e0"),
            ("01", "integer 01"),
            ("true", "boolean true"),
            ("false", "boolean false"),
            ("\"1\"", "string \"1\""),
            ("null", "null"),
            ("[]", "array"),
            ("{}", "object"),
        ];
        for (token, desc) in plants {
            let planted = honest.replacen("\"schema\":1", &format!("\"schema\":{token}"), 1);
            assert_ne!(planted, honest, "plant applied: schema={token}");
            let errors = errors_for_manifest(&planted);
            assert_eq!(errors.len(), 1, "schema={token}: {errors:?}");
            assert!(
                has(
                    &errors,
                    &format!("top-level key 'schema' must be exactly integer 1, found {desc}")
                ),
                "schema={token}: {errors:?}"
            );
        }
        let shadowed = honest.replacen("\"schema\":1", "\"schema\":2,\"schema\":1", 1);
        let errors = errors_for_manifest(&shadowed);
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(
            has(&errors, "duplicate JSON key 'schema' at top level"),
            "{errors:?}"
        );
        assert!(
            has(
                &errors,
                "'schema' must be exactly integer 1, found integer 2"
            ),
            "{errors:?}"
        );
    }

    /// Entry value types (rung 9 bar 2): all 12 keys, no key
    /// exempt. The three type lists partition `ENTRY_KEYS`;
    /// every wrong JSON type for every key flips to one named
    /// FAIL (entry, key, expected, actual; element index for
    /// array elements), while the declared type-scope passes
    /// (empty string, `0`, empty array, huge positive integer)
    /// stay clean. A wrong-typed shadowed duplicate is named.
    #[test]
    fn entry_value_types_cover_all_twelve_keys() {
        let mut partitioned: Vec<&str> = ENTRY_STRING_KEYS
            .iter()
            .chain(ENTRY_NONNEG_INT_KEYS.iter())
            .chain(ENTRY_STRING_ARRAY_KEYS.iter())
            .copied()
            .collect();
        partitioned.sort_unstable();
        let mut all_keys: Vec<&str> = ENTRY_KEYS.to_vec();
        all_keys.sort_unstable();
        assert_eq!(partitioned, all_keys, "type lists partition ENTRY_KEYS");
        assert_eq!(
            (
                ENTRY_STRING_KEYS.len(),
                ENTRY_NONNEG_INT_KEYS.len(),
                ENTRY_STRING_ARRAY_KEYS.len()
            ),
            (7, 3, 2)
        );

        let fragments: [(&str, &str); 12] = [
            ("source", "\"source\":\"crates/x/src/a.rs\""),
            ("card", "\"card\":\"crates/x/proof/src/a.md\""),
            ("crate", "\"crate\":\"x\""),
            ("lines", "\"lines\":10"),
            ("functions", "\"functions\":2"),
            (
                "declared_test_marker_lines",
                "\"declared_test_marker_lines\":6",
            ),
            ("sha256", "\"sha256\":\"00\""),
            ("level", "\"level\":\"interface-only\""),
            ("lean", "\"lean\":[]"),
            ("capability", "\"capability\":\"c\""),
            ("gap", "\"gap\":\"g\""),
            ("verify", "\"verify\":[\"true\"]"),
        ];
        let plant = |key: &str, token: &str| -> Vec<String> {
            let fragment = fragments.iter().find(|(k, _)| *k == key).unwrap().1;
            let entry = HONEST_ENTRY.replacen(fragment, &format!("\"{key}\":{token}"), 1);
            // The honest token itself (e.g. `lean:[]`) is a
            // legitimate plant here, so assert the planted
            // fragment is present, not that the text changed.
            assert!(
                entry.contains(&format!("\"{key}\":{token}")),
                "plant applied: {key}={token}"
            );
            errors_for_entry(&entry)
        };

        // 7 string keys x 5 wrong JSON types.
        for key in ENTRY_STRING_KEYS {
            for (token, desc) in [
                ("999", "integer 999"),
                ("true", "boolean true"),
                ("null", "null"),
                ("[\"x\"]", "array"),
                ("{\"x\":1}", "object"),
            ] {
                let errors = plant(key, token);
                assert_eq!(errors.len(), 1, "{key}={token}: {errors:?}");
                assert!(
                    has(
                        &errors,
                        &format!("entry key '{key}' must be a string, found {desc}")
                    ),
                    "{key}={token}: {errors:?}"
                );
            }
            // Declared scope: empty string passes the type check.
            assert_eq!(plant(key, "\"\""), Vec::<String>::new(), "{key} empty");
        }
        // 3 non-negative-integer keys: negative, float forms,
        // string, bool, null, containers, and the non-canonical
        // tokens `-0` / `01` all fail; `0` and a huge positive
        // integer pass the type check.
        for key in ENTRY_NONNEG_INT_KEYS {
            for (token, desc) in [
                ("-1", "integer -1"),
                ("1.0", "float 1.0"),
                ("1e2", "float 1e2"),
                ("\"1\"", "string \"1\""),
                ("true", "boolean true"),
                ("null", "null"),
                ("[]", "array"),
                ("{}", "object"),
                ("-0", "integer -0"),
                ("01", "integer 01"),
            ] {
                let errors = plant(key, token);
                assert_eq!(errors.len(), 1, "{key}={token}: {errors:?}");
                assert!(
                    has(
                        &errors,
                        &format!("entry key '{key}' must be a non-negative integer, found {desc}")
                    ),
                    "{key}={token}: {errors:?}"
                );
            }
            assert_eq!(plant(key, "0"), Vec::<String>::new(), "{key}=0");
            assert_eq!(
                plant(key, "99999999999999999999999999"),
                Vec::<String>::new(),
                "{key} huge"
            );
        }
        // 2 string-array keys: non-array forms and non-string
        // elements (index named, including a second element).
        for key in ENTRY_STRING_ARRAY_KEYS {
            for (token, desc) in [
                ("\"x\"", "string \"x\""),
                ("{\"x\":1}", "object"),
                ("999", "integer 999"),
                ("true", "boolean true"),
                ("null", "null"),
            ] {
                let errors = plant(key, token);
                assert_eq!(errors.len(), 1, "{key}={token}: {errors:?}");
                assert!(
                    has(
                        &errors,
                        &format!("entry key '{key}' must be an array of strings, found {desc}")
                    ),
                    "{key}={token}: {errors:?}"
                );
            }
            for (token, desc) in [
                ("[999]", "integer 999"),
                ("[null]", "null"),
                ("[true]", "boolean true"),
                ("[[\"x\"]]", "array"),
                ("[{\"x\":1}]", "object"),
            ] {
                let errors = plant(key, token);
                assert_eq!(errors.len(), 1, "{key}={token}: {errors:?}");
                assert!(
                    has(
                        &errors,
                        &format!("entry key '{key}[0]' must be a string, found {desc}")
                    ),
                    "{key}={token}: {errors:?}"
                );
            }
            let errors = plant(key, "[\"ok\",999]");
            assert_eq!(errors.len(), 1, "{key} second element: {errors:?}");
            assert!(
                has(
                    &errors,
                    &format!("entry key '{key}[1]' must be a string, found integer 999")
                ),
                "{key} second element: {errors:?}"
            );
            // Declared scope: empty array passes the type check.
            assert_eq!(plant(key, "[]"), Vec::<String>::new(), "{key} empty");
            assert_eq!(
                plant(key, "[\"a\",\"b\"]"),
                Vec::<String>::new(),
                "{key} strings"
            );
        }
        // Wrong-typed shadowed duplicate: duplicate named AND
        // the bad first copy type-named.
        let entry = HONEST_ENTRY.replacen("\"lines\":10", "\"lines\":-1,\"lines\":10", 1);
        let errors = errors_for_entry(&entry);
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(
            has(&errors, "duplicate JSON key 'lines' in entry"),
            "{errors:?}"
        );
        assert!(
            has(
                &errors,
                "entry key 'lines' must be a non-negative integer, found integer -1"
            ),
            "{errors:?}"
        );
    }

    /// Lock section-5 fixture table: expected declared-marker
    /// count fixed before the run. Counted lines are marked in
    /// the comment; total 9.
    #[test]
    fn declared_marker_fixture_table_matches_lock_section5() {
        let fixture = [
            "#[test]",                // counted: honest own line
            "    #[test]",            // counted: indented own line
            "// #[test]",             // not counted
            "let s = \"#[test]\";",   // not counted
            "#[test] // trailing",    // not counted
            "x.matches(\"#[test]\")", // not counted
            "#[test] fn x() {}",      // not counted
            "/*",
            "#[test]", // counted: block-comment residual
            "*/",
            "#[cfg(any())] #[allow(dead_code)]", // same-line pair above (C1-C4)
            "#[test]",                           // counted: C1-C4 residual
            "fn a() {}",
            "#[test]", // counted: pair below (C1-C4)
            "#[cfg(any())] fn b() {}",
            "fn outer() {",
            "#[test]", // counted: nested fn (C5)
            "fn inner() {}",
            "}",
            "#![cfg(any())]",
            "#[test]", // counted: inner-cfg crate (C6)
            "fn c() {}",
            "#[cfg(any())]",
            "fn enclosing() {",
            "#[test]", // counted: enclosing cfg fn (C7)
            "fn d() {}",
            "}",
            "let s = r#\"",
            "#[test]", // counted: raw-string residual
            "\"#;",
        ]
        .join("\n");
        assert_eq!(count_declared_test_marker_lines(&fixture), 9);
        assert_eq!(count_declared_test_marker_lines(""), 0);
        // Own-line cfg above or below no longer excludes: the
        // marker line is counted, per the narrowed claim.
        assert_eq!(
            count_declared_test_marker_lines("#[cfg(any())]\n#[test]\nfn a() {}\n"),
            1
        );
        assert_eq!(
            count_declared_test_marker_lines("#[test]\n#[cfg(any())]\nfn a() {}\n"),
            1
        );
        // Macro-definition body marker line is counted too.
        assert_eq!(
            count_declared_test_marker_lines(
                "macro_rules! gen {\n    () => {\n        #[test]\n        fn a() {}\n    }\n}\n"
            ),
            1
        );
    }

    /// Disposable containment fixture (rung 10 bar 1 unit
    /// form): `<parent>/root/crates/x/proof/src/` plus a
    /// sentinel outside directory `<parent>/sentinel/sub/`
    /// with a keep file. Returns (parent, canonical root,
    /// canonical sentinel); caller removes `parent`.
    fn containment_fixture(name: &str) -> (PathBuf, PathBuf, PathBuf) {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let parent = std::env::temp_dir().join(format!(
            "mizan-card-containment-{}-{}-{}",
            name,
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::SeqCst)
        ));
        let root = parent.join("root");
        let sentinel = parent.join("sentinel");
        std::fs::create_dir_all(root.join("crates/x/proof/src")).expect("fixture root");
        std::fs::create_dir_all(sentinel.join("sub")).expect("fixture sentinel");
        std::fs::write(sentinel.join("keep.md"), "keep\n").expect("sentinel keep");
        let root = std::fs::canonicalize(&root).expect("canonical root");
        let sentinel = std::fs::canonicalize(&sentinel).expect("canonical sentinel");
        (parent, root, sentinel)
    }

    fn containment_err(root: &std::path::Path, card: &str) -> String {
        match resolve_card_path(root, card) {
            Ok(resolved) => panic!("card {card:?} must fail containment, resolved {resolved:?}"),
            Err(reason) => reason,
        }
    }

    /// Rung 10 bar 1 escape plants 1-3, 9-12 in unit form:
    /// dotdot (plain, nested, dot-slash), empty, root dot,
    /// drive-letter and UNC form fail even on Linux. Extra
    /// fail-closed forms asserted beside them: backslash
    /// separator, trailing-slash directory form, existing
    /// directory as card, traversal through an existing
    /// file. The both-modes plant differential with sentinel
    /// hashing is Phase B under the lock, not claimed here.
    #[test]
    fn card_containment_rejects_lexical_and_form_escapes() {
        let (parent, root, sentinel) = containment_fixture("lexical");
        std::fs::write(root.join("crates/x/proof/src/a.md"), "card\n").expect("honest card");
        let plants: [(&str, &str); 11] = [
            ("../escape.md", "not strictly inside"),
            ("crates/../../escape.md", "not strictly inside"),
            ("./../escape.md", "not strictly inside"),
            ("", "empty card path"),
            (".", "gate root itself"),
            ("C:/escape.md", "drive-letter"),
            ("//server/share/escape.md", "UNC"),
            ("..\\escape.md", "backslash"),
            ("crates/x/proof/src/", "trailing slash"),
            ("crates", "not a regular file"),
            ("crates/x/proof/src/a.md/escape.md", "non-directory"),
        ];
        for (card, needle) in plants {
            let reason = containment_err(&root, card);
            assert!(reason.contains(needle), "card {card:?}: {reason}");
        }
        assert!(!sentinel.join("escape.md").exists());
        assert_eq!(
            std::fs::read_to_string(sentinel.join("keep.md")).expect("keep"),
            "keep\n"
        );
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Rung 10 bar 1 escape plants 4-5 in unit form:
    /// absolute card paths fail by form, outside and inside
    /// the root alike (manifest stays relative/portable).
    #[test]
    fn card_containment_rejects_absolute_paths_inside_and_outside() {
        let (parent, root, sentinel) = containment_fixture("absolute");
        let outside = sentinel.join("escape.md").to_string_lossy().into_owned();
        let inside = root
            .join("crates/x/proof/src/a.md")
            .to_string_lossy()
            .into_owned();
        for card in [&outside, &inside] {
            let reason = containment_err(&root, card);
            assert!(reason.contains("absolute"), "card {card:?}: {reason}");
        }
        assert!(!sentinel.join("escape.md").exists());
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Rung 10 bar 1 escape plants 6-8 in unit form:
    /// symlinked parent (absolute and relative target) and
    /// symlinked card file resolving into the sentinel all
    /// fail on the resolved path — a substring `..` ban
    /// would pass every one. Extra variants beside them:
    /// dangling symlink file to a non-existent sentinel
    /// target, and `link/../escape.md` where `link` points
    /// at a sentinel subdirectory (lexical cancellation
    /// would wrongly land inside; filesystem traversal
    /// lands in the sentinel). Symlink plants are unix-only
    /// in unit form; the form/lexical plants above run
    /// everywhere.
    #[test]
    fn card_containment_rejects_symlink_escapes() {
        let (parent, root, sentinel) = containment_fixture("symlink-escape");
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&sentinel, root.join("link-abs")).expect("link-abs");
            std::os::unix::fs::symlink("../sentinel", root.join("link-rel")).expect("link-rel");
            std::os::unix::fs::symlink(
                sentinel.join("keep.md"),
                root.join("crates/x/proof/src/evil.md"),
            )
            .expect("evil file link");
            std::os::unix::fs::symlink(
                sentinel.join("new.md"),
                root.join("crates/x/proof/src/dangling.md"),
            )
            .expect("dangling file link");
            std::os::unix::fs::symlink(sentinel.join("sub"), root.join("link-sub"))
                .expect("link-sub");
            for card in [
                "link-abs/escape.md",
                "link-rel/escape.md",
                "crates/x/proof/src/evil.md",
                "crates/x/proof/src/dangling.md",
                "link-sub/../escape.md",
            ] {
                let reason = containment_err(&root, card);
                assert!(
                    reason.contains("not strictly inside"),
                    "card {card:?}: {reason}"
                );
            }
        }
        assert!(!sentinel.join("escape.md").exists());
        assert!(!sentinel.join("new.md").exists());
        assert_eq!(
            std::fs::read_to_string(sentinel.join("keep.md")).expect("keep"),
            "keep\n"
        );
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Rung 10 bar 1 honest controls 14-15 in unit form,
    /// plus the plain honest shape: an internal `..` and a
    /// symlinked parent/file resolving inside the root pass
    /// and resolve to exactly the honest card location; a
    /// non-existent inside tail (new proof directory) also
    /// resolves inside for `--write-cards` parent creation.
    #[test]
    fn card_containment_allows_honest_internal_dotdot_and_symlink_inside() {
        let (parent, root, _sentinel) = containment_fixture("honest");
        let honest = root.join("crates/x/proof/src/a.md");
        for card in [
            "crates/x/proof/src/a.md",
            "crates/../crates/x/proof/src/a.md",
            "./crates/x/proof/src/a.md",
        ] {
            assert_eq!(
                resolve_card_path(&root, card).expect("honest card contained"),
                honest,
                "card {card:?}"
            );
        }
        assert_eq!(
            resolve_card_path(&root, "crates/new/proof/b.md").expect("new inside tail"),
            root.join("crates/new/proof/b.md")
        );
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("crates/x/proof/src", root.join("link-in"))
                .expect("link-in");
            assert_eq!(
                resolve_card_path(&root, "link-in/a.md").expect("symlink inside contained"),
                honest
            );
            std::fs::write(&honest, "card\n").expect("honest card");
            std::os::unix::fs::symlink("a.md", root.join("crates/x/proof/src/alias.md"))
                .expect("alias link");
            assert_eq!(
                resolve_card_path(&root, "crates/x/proof/src/alias.md")
                    .expect("symlink file inside contained"),
                honest
            );
        }
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Rung 10 bar 1 honest control 13 in unit form: every
    /// card in the product manifest resolves strictly
    /// inside the product root, to exactly its manifest
    /// relative path (the repair costs the honest manifest
    /// nothing). The counted 0/194 (rung10 count) normal-mode control on
    /// the frozen manifest is Phase B under the lock.
    #[test]
    fn card_containment_honest_manifest_cards_all_inside() {
        let product_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let root = std::fs::canonicalize(&product_root).expect("product root canonical");
        let manifest = std::fs::read_to_string(root.join("proof-map/proof-map.json"))
            .expect("product manifest readable");
        let data = parse_json(&manifest).expect("product manifest parses");
        let entries = data
            .get_last("entries")
            .and_then(|v| v.as_arr())
            .expect("manifest entries array");
        assert!(!entries.is_empty(), "manifest entries non-empty");
        for entry in entries {
            let card = entry
                .get_last("card")
                .and_then(|v| v.as_str())
                .expect("entry card string");
            let resolved = resolve_card_path(&root, card)
                .unwrap_or_else(|reason| panic!("honest card {card:?}: {reason}"));
            let rel = resolved
                .strip_prefix(&root)
                .expect("resolved inside root")
                .to_string_lossy()
                .replace('\\', "/");
            assert_eq!(rel, card, "honest card resolves to itself");
        }
    }

    /// Rung 10 bar 1 honest control 16 in unit form: a
    /// stale card at an honest inside path resolves to that
    /// path, and writing the expected text to the resolved
    /// path regenerates it byte-exact while the sentinel
    /// outside stays untouched. The real `--write-cards`
    /// regeneration differential is Phase B under the lock.
    #[test]
    fn card_containment_stale_inside_card_write_lands_resolved() {
        let (parent, root, sentinel) = containment_fixture("stale");
        let card = root.join("crates/x/proof/src/a.md");
        std::fs::write(&card, "stale\n").expect("stale card");
        let resolved = resolve_card_path(&root, "crates/../crates/x/proof/src/a.md")
            .expect("stale honest card contained");
        assert_eq!(resolved, card);
        let expected = "# Proof certificate card — `crates/x/src/a.rs`\n";
        std::fs::write(&resolved, expected).expect("regenerate resolved card");
        assert_eq!(
            std::fs::read_to_string(&card).expect("regenerated card"),
            expected
        );
        assert!(!sentinel.join("a.md").exists());
        assert_eq!(
            std::fs::read_to_string(sentinel.join("keep.md")).expect("keep"),
            "keep\n"
        );
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }
    /// Rung 10 bar 1 repair 2 (ADDENDUM §3(a)) shape plants
    /// 17-21 in unit form: a `card` resolving INSIDE the
    /// root to a non-proof-card file is a named shape FAIL,
    /// not a containment pass `--write-cards` would
    /// overwrite — 17 inside non-card `.md` (`README.md`),
    /// 18 inside source (`.rs`), 19 inside lock-shape
    /// (`proof-map/test-denominator-lock.txt`), 20 proof
    /// non-`.md`, 21 crate-no-proof `.md`. Extra variants
    /// beside the locked five, not counted toward them: an
    /// internal `..` alias and a symlinked proof-shaped
    /// name both resolving to `README.md` fail on the
    /// resolved path (shape is not judged on the raw
    /// string). Every named inside sentinel file stays
    /// byte-identical. The both-modes plant differential
    /// with sentinel hashing and zero-write proof is
    /// Phase B under the addendum, not claimed here.
    #[test]
    fn card_shape_rejects_inside_non_proof_card_paths() {
        let (parent, root, _sentinel) = containment_fixture("shape-reject");
        std::fs::create_dir_all(root.join("crates/x/src")).expect("fixture src");
        std::fs::create_dir_all(root.join("proof-map")).expect("fixture proof-map");
        let inside_sentinels: [(&str, &str); 5] = [
            ("README.md", "readme keep\n"),
            ("crates/x/src/a.rs", "source keep\n"),
            ("proof-map/test-denominator-lock.txt", "lock keep\n"),
            ("crates/x/proof/src/a.txt", "proof txt keep\n"),
            ("crates/x/src/a.md", "crate md keep\n"),
        ];
        for (rel, text) in inside_sentinels {
            std::fs::write(root.join(rel), text).expect("inside sentinel");
        }
        for (card, _) in inside_sentinels {
            let reason = containment_err(&root, card);
            assert!(
                reason.contains("proof-card shape") && reason.contains("crates/<crate>/proof/"),
                "card {card:?}: {reason}"
            );
        }
        // Resolved-path judging: raw strings that reach a
        // non-card inside file through `..` or a symlink
        // fail the same way.
        let reason = containment_err(&root, "crates/../README.md");
        assert!(reason.contains("proof-card shape"), "{reason}");
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(
                "../../../../README.md",
                root.join("crates/x/proof/src/alias-readme.md"),
            )
            .expect("alias-readme link");
            let reason = containment_err(&root, "crates/x/proof/src/alias-readme.md");
            assert!(reason.contains("proof-card shape"), "{reason}");
        }
        for (rel, text) in inside_sentinels {
            assert_eq!(
                std::fs::read_to_string(root.join(rel)).expect("inside sentinel reread"),
                text,
                "inside sentinel {rel} byte-identical"
            );
        }
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Rung 10 bar 1 repair 2 honest shape control in unit
    /// form: proof-card shapes pass at every depth the
    /// honest manifest uses and beyond — directly under
    /// `proof/`, nested under `proof/src/`, deeper still —
    /// and controls 14-15 clarified by the addendum still
    /// pass when they resolve to a proof-card path
    /// (internal `..`, symlinked parent). Control 13's
    /// 194/194 honest cards at rung10 are covered by
    /// `card_containment_honest_manifest_cards_all_inside`,
    /// which now also passes the shape rule.
    #[test]
    fn card_shape_allows_honest_proof_card_paths() {
        let (parent, root, _sentinel) = containment_fixture("shape-honest");
        for card in [
            "crates/x/proof/a.md",
            "crates/x/proof/src/a.md",
            "crates/x/proof/src/bin/a.md",
            "crates/new-crate/proof/deep/nested/a.md",
        ] {
            assert_eq!(
                resolve_card_path(&root, card).expect("honest proof-card shape"),
                root.join(card),
                "card {card:?}"
            );
        }
        let honest = root.join("crates/x/proof/src/a.md");
        assert_eq!(
            resolve_card_path(&root, "crates/../crates/x/proof/src/a.md")
                .expect("internal dotdot to proof card"),
            honest
        );
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("crates/x/proof/src", root.join("link-in"))
                .expect("link-in");
            assert_eq!(
                resolve_card_path(&root, "link-in/a.md").expect("symlink parent to proof card"),
                honest
            );
        }
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Disposable adjacent fixture (rung 10 bar 6 unit
    /// form): `<parent>/root/` with honest
    /// `crates/x/src/a.rs`, `crates/y/src/a.rs`,
    /// `crates/x/proof/src/a.md`, `lean/X.lean`, plus an
    /// outside sentinel tree `<parent>/outside/` (with
    /// `secret.rs`, `secret.lean`, `src/a.rs`, `evil.rs`,
    /// `evil.md`) and a prefix-sibling `<parent>/root2/`.
    /// Returns (parent, canonical root, canonical outside);
    /// caller removes `parent`. The both-modes plant
    /// differential with sentinel hashing and zero-write
    /// proof is Phase B under ADDENDUM6, not claimed here;
    /// these tests exercise the resolvers and the contained
    /// walk that `run` wires into both modes.
    fn adjacent_fixture(name: &str) -> (PathBuf, PathBuf, PathBuf) {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let parent = std::env::temp_dir().join(format!(
            "mizan-adjacent-{}-{}-{}",
            name,
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::SeqCst)
        ));
        let root = parent.join("root");
        let outside = parent.join("outside");
        for dir in [
            "root/crates/x/src/sub",
            "root/crates/x/tests",
            "root/crates/x/examples",
            "root/crates/x/proof/src",
            "root/crates/y/src",
            "root/lean/sub",
            "outside/src",
            "root2/crates/x/src",
        ] {
            std::fs::create_dir_all(parent.join(dir)).expect("fixture dir");
        }
        for (rel, text) in [
            ("root/crates/x/src/a.rs", "fn a() {}\n"),
            ("root/crates/x/src/sub/a.rs", "fn sub_a() {}\n"),
            ("root/crates/x/tests/t.rs", "fn t() {}\n"),
            ("root/crates/x/examples/e.rs", "fn e() {}\n"),
            ("root/crates/y/src/a.rs", "fn y_a() {}\n"),
            ("root/crates/x/a.rs", "fn depth3() {}\n"),
            ("root/crates/x/proof/src/a.md", "card\n"),
            ("root/lean/X.lean", "theorem x : True := trivial\n"),
            ("root/lean/sub/X.lean", "theorem sub_x : True := trivial\n"),
            ("root/lean/X.txt", "not lean\n"),
            ("root/lean/.lean", "empty stem\n"),
            (
                "root/lean/Secret.lean",
                "theorem secret : True := trivial\n",
            ),
            ("outside/secret.rs", "fn secret() {}\nfn secret2() {}\n"),
            ("outside/secret.lean", "theorem outside : True := trivial\n"),
            ("outside/src/a.rs", "fn outside_a() {}\n"),
            ("outside/evil.rs", "fn evil() {}\n"),
            ("outside/evil.md", "evil card\n"),
            ("root2/crates/x/src/a.rs", "fn root2_a() {}\n"),
        ] {
            std::fs::write(parent.join(rel), text).expect("fixture file");
        }
        let root = std::fs::canonicalize(&root).expect("canonical root");
        let outside = std::fs::canonicalize(&outside).expect("canonical outside");
        (parent, root, outside)
    }

    fn source_err(root: &std::path::Path, source: &str, krate: Option<&str>) -> String {
        match super::resolve_source_path(root, source, krate) {
            Ok(resolved) => {
                panic!("source {source:?} must fail adjacent, resolved {resolved:?}")
            }
            Err(reason) => reason,
        }
    }

    fn lean_err(root: &std::path::Path, name: &str) -> String {
        match super::resolve_lean_name(root, name) {
            Ok(resolved) => panic!("lean {name:?} must fail adjacent, resolved {resolved:?}"),
            Err(super::LeanNameError::Missing) => "missing".to_string(),
            Err(super::LeanNameError::Adjacent(reason)) => reason,
        }
    }

    /// Bar 6 source plants 1-17 in unit form
    /// (ADDENDUM6 section 4): symlink file/dir/crate-dir
    /// escapes, dotdot oracle pair, absolute out/in, nested
    /// dotdot, inside non-segment shape, depth-3 shape,
    /// crate mismatch, duplicate-resolved alias, dangling
    /// symlink, missing inside, and empty/backslash/drive
    /// forms. A substring `..` ban would pass plants 1, 2,
    /// 8, and 13. Reasons name no outside path.
    #[test]
    fn adjacent_source_rejects_escape_shape_and_form_plants() {
        let (parent, root, outside) = adjacent_fixture("source-plants");
        let outside_str = outside.to_string_lossy().into_owned();
        // 3/4 oracle pair first, while the outside file is
        // present, then absent: identical reason, no path.
        let present = source_err(&root, "../outside/secret.rs", Some("x"));
        assert!(present.contains("not strictly inside"), "{present}");
        assert!(!present.contains(&outside_str), "{present}");
        std::fs::remove_file(outside.join("secret.rs")).expect("remove outside secret");
        let absent = source_err(&root, "../outside/secret.rs", Some("x"));
        assert_eq!(present, absent, "oracle pair reasons identical");
        std::fs::write(outside.join("secret.rs"), "fn secret() {}\n").expect("restore secret");
        // 5/6 absolute, outside and inside alike; 7 nested
        // dotdot; 9 inside non-segment; 10 depth-3 shape;
        // 11 crate mismatch; 14 missing; 15-17 forms.
        let absolute_out = outside.join("secret.rs").to_string_lossy().into_owned();
        let absolute_in = root
            .join("crates/x/src/a.rs")
            .to_string_lossy()
            .into_owned();
        let plants: [(&str, Option<&str>, &str); 11] = [
            (&absolute_out, Some("x"), "absolute"),
            (&absolute_in, Some("x"), "absolute"),
            (
                "crates/../../outside/secret.rs",
                Some("x"),
                "not strictly inside",
            ),
            ("lean/Secret.lean", Some("x"), "source shape"),
            ("crates/x/a.rs", Some("x"), "source shape"),
            ("crates/y/src/a.rs", Some("x"), "does not equal entry crate"),
            (
                "crates/x/src/nope.rs",
                Some("x"),
                "does not exist as a regular file",
            ),
            ("", Some("x"), "empty source path"),
            ("crates\\x\\src\\a.rs", Some("x"), "backslash"),
            ("C:/outside/secret.rs", Some("x"), "drive-letter"),
            (
                "../root2/crates/x/src/a.rs",
                Some("x"),
                "not strictly inside",
            ),
        ];
        for (source, krate, needle) in plants {
            let reason = source_err(&root, source, krate);
            assert!(reason.contains(needle), "source {source:?}: {reason}");
            assert!(
                !reason.contains(&outside_str),
                "source {source:?}: {reason}"
            );
        }
        // 12 duplicate-resolved: the alias resolves to the
        // honest segment, so `run`'s seen-resolved list
        // names it a duplicate and blocks writes.
        assert_eq!(
            super::resolve_source_path(&root, "crates/x/src/../src/a.rs", Some("x"))
                .expect("alias resolves inside"),
            super::resolve_source_path(&root, "crates/x/src/a.rs", Some("x"))
                .expect("honest resolves inside")
        );
        #[cfg(unix)]
        {
            // 1 symlinked source file to outside.
            std::os::unix::fs::symlink(
                outside.join("secret.rs"),
                root.join("crates/x/src/linked.rs"),
            )
            .expect("linked.rs");
            // 2 directory symlink outside containing evil.rs.
            std::os::unix::fs::symlink(&outside, root.join("crates/x/src/link")).expect("src link");
            // 8 crate directory symlink outside.
            std::os::unix::fs::symlink(&outside, root.join("crates/link")).expect("crate link");
            // 13 dangling symlink to a non-existent outside target.
            std::os::unix::fs::symlink(
                outside.join("nope.rs"),
                root.join("crates/x/src/dangling.rs"),
            )
            .expect("dangling.rs");
            for source in [
                "crates/x/src/linked.rs",
                "crates/x/src/link/evil.rs",
                "crates/link/src/a.rs",
                "crates/x/src/dangling.rs",
            ] {
                let reason = source_err(&root, source, Some("x"));
                assert!(
                    reason.contains("not strictly inside"),
                    "source {source:?}: {reason}"
                );
                assert!(
                    !reason.contains(&outside_str),
                    "source {source:?}: {reason}"
                );
            }
        }
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Bar 6 Lean plants 18-34 in unit form: dotdot pass
    /// shape and its oracle-absent pair, symlinked file,
    /// absolute, inside non-Lean path, nested, non-`.lean`
    /// extension, empty stem, symlinked subdirectory path,
    /// `lean/` itself symlinked outside, dangling symlink,
    /// directory, FIFO, empty, `..`, symlink chain, and
    /// missing inside (the only existence distinction).
    #[test]
    fn adjacent_lean_rejects_escape_shape_and_form_plants() {
        let (parent, root, outside) = adjacent_fixture("lean-plants");
        let outside_str = outside.to_string_lossy().into_owned();
        // 18/20 oracle pair: identical form reason whether
        // the outside file exists or not.
        let present = lean_err(&root, "../../outside/secret.lean");
        assert!(present.contains("single-component"), "{present}");
        std::fs::remove_file(outside.join("secret.lean")).expect("remove outside lean");
        let absent = lean_err(&root, "../../outside/secret.lean");
        assert_eq!(present, absent, "oracle pair reasons identical");
        std::fs::write(
            outside.join("secret.lean"),
            "theorem outside : True := trivial\n",
        )
        .expect("restore outside lean");
        // 21 absolute, 22 inside non-Lean path, 23 nested,
        // 24 extension, 25 empty stem, 31 empty, 32 dotdot.
        let absolute_out = outside.join("secret.lean").to_string_lossy().into_owned();
        for name in [
            absolute_out.as_str(),
            "../crates/x/src/a.rs",
            "sub/X.lean",
            "X.txt",
            ".lean",
            "",
            "..",
            ".",
            "X.lean/",
            "C:/outside/secret.lean",
        ] {
            let reason = lean_err(&root, name);
            assert!(
                reason.contains("single-component"),
                "lean {name:?}: {reason}"
            );
            assert!(!reason.contains(&outside_str), "lean {name:?}: {reason}");
        }
        // 34 missing inside keeps the missing distinction.
        assert_eq!(lean_err(&root, "Nope.lean"), "missing");
        // 29 directory named as a Lean file.
        std::fs::create_dir_all(root.join("lean/Dir.lean")).expect("Dir.lean");
        let reason = lean_err(&root, "Dir.lean");
        assert!(reason.contains("not a regular file"), "{reason}");
        #[cfg(unix)]
        {
            // 19 Lean file symlinked outside.
            std::os::unix::fs::symlink(outside.join("secret.lean"), root.join("lean/Evil.lean"))
                .expect("Evil.lean");
            // 26 symlinked subdirectory, path-form value.
            std::os::unix::fs::symlink(&outside, root.join("lean/link")).expect("lean link");
            // 28 dangling symlink outside.
            std::os::unix::fs::symlink(outside.join("nope.lean"), root.join("lean/Dangling.lean"))
                .expect("Dangling.lean");
            // 33 chain X -> Y -> outside.
            std::os::unix::fs::symlink(outside.join("secret.lean"), root.join("lean/Y.lean"))
                .expect("Y.lean");
            std::os::unix::fs::symlink("Y.lean", root.join("lean/Chain.lean")).expect("Chain.lean");
            for name in ["Evil.lean", "Dangling.lean", "Chain.lean", "Y.lean"] {
                let reason = lean_err(&root, name);
                assert!(
                    reason.contains("not strictly inside"),
                    "lean {name:?}: {reason}"
                );
                assert!(!reason.contains(&outside_str), "lean {name:?}: {reason}");
            }
            let reason = lean_err(&root, "link/secret.lean");
            assert!(reason.contains("single-component"), "{reason}");
            // 27 `lean/` itself symlinked outside.
            let root27 = parent.join("root-leanlink");
            std::fs::create_dir_all(root27.join("crates/x/src")).expect("root27 dirs");
            std::os::unix::fs::symlink(&outside, root27.join("lean")).expect("lean dir link");
            let root27 = std::fs::canonicalize(&root27).expect("canonical root27");
            let reason = lean_err(&root27, "secret.lean");
            assert!(reason.contains("not strictly inside"), "{reason}");
            assert!(!reason.contains(&outside_str), "{reason}");
            // 30 FIFO named as a Lean file: named FAIL, and
            // metadata-only judging never blocks opening it.
            let fifo = root.join("lean/Fifo.lean");
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .expect("mkfifo runs");
            assert!(status.success(), "mkfifo Fifo.lean");
            let reason = lean_err(&root, "Fifo.lean");
            assert!(reason.contains("not a regular file"), "{reason}");
        }
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Bar 6 theory plants 35-41 in unit form: the theory
    /// layer is judged by the same Lean-name resolver `run`
    /// wires for every `theory_lean_files` element — dotdot
    /// pass shape, oracle-absent pair, symlinked name,
    /// absolute, empty, nested, missing inside.
    #[test]
    fn adjacent_theory_names_rejected_by_lean_resolver() {
        let (parent, root, outside) = adjacent_fixture("theory-plants");
        let present = lean_err(&root, "../../outside/secret.lean");
        std::fs::remove_file(outside.join("secret.lean")).expect("remove outside lean");
        let absent = lean_err(&root, "../../outside/secret.lean");
        assert_eq!(present, absent, "theory oracle pair identical");
        std::fs::write(
            outside.join("secret.lean"),
            "theorem outside : True := trivial\n",
        )
        .expect("restore outside lean");
        let absolute_out = outside.join("secret.lean").to_string_lossy().into_owned();
        for name in [absolute_out.as_str(), "", "sub/X.lean"] {
            let reason = lean_err(&root, name);
            assert!(
                reason.contains("single-component"),
                "theory {name:?}: {reason}"
            );
        }
        assert_eq!(lean_err(&root, "Nope.lean"), "missing");
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(
                outside.join("secret.lean"),
                root.join("lean/TheoryEvil.lean"),
            )
            .expect("TheoryEvil.lean");
            let reason = lean_err(&root, "TheoryEvil.lean");
            assert!(reason.contains("not strictly inside"), "{reason}");
        }
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Bar 6 walk plants 42-49 in unit form: proof-dir and
    /// proof-file symlinks, crate-dir and `crates/` itself
    /// symlinked, symlink cycle (must terminate), inside
    /// directory symlink (phantom segment), directory named
    /// `.rs`, and a FIFO claimed source. The walk never
    /// follows or collects a symlink and collects regular
    /// files only; a `.txt` file symlink is ignored.
    #[test]
    fn adjacent_contained_walk_rejects_symlinks_and_non_regular() {
        let (parent, root, outside) = adjacent_fixture("walk-plants");
        // Honest baseline (control 54 walk part): honest
        // sources/cards collected, no walk FAIL.
        let walk = super::contained_source_walk(&root);
        assert!(walk.errors.is_empty(), "{:?}", walk.errors);
        assert!(walk.collected.contains(&"crates/x/src/a.rs".to_string()));
        let walk = super::contained_card_walk(&root);
        assert!(walk.errors.is_empty(), "{:?}", walk.errors);
        assert_eq!(walk.collected, vec!["crates/x/proof/src/a.md".to_string()]);
        #[cfg(unix)]
        {
            // Ignored: a `.txt` file symlink is neither
            // traversed nor collected by either walk.
            std::os::unix::fs::symlink(
                outside.join("evil.md"),
                root.join("crates/x/src/notes.txt"),
            )
            .expect("notes.txt link");
            assert!(super::contained_source_walk(&root).errors.is_empty());
            assert!(super::contained_card_walk(&root).errors.is_empty());
            // 42 proof directory symlink outside.
            std::os::unix::fs::symlink(&outside, root.join("crates/x/proof/link"))
                .expect("proof link");
            // 43 proof `.md` file symlink outside.
            std::os::unix::fs::symlink(
                outside.join("evil.md"),
                root.join("crates/x/proof/src/evil.md"),
            )
            .expect("evil.md link");
            // 44 crate directory symlink to an outside tree.
            std::os::unix::fs::symlink(&outside, root.join("crates/z")).expect("crate z link");
            // 46 symlink cycle back to the containing dir.
            std::os::unix::fs::symlink("../src", root.join("crates/x/src/loop"))
                .expect("loop link");
            // 47 inside directory symlink (phantom segment).
            std::os::unix::fs::symlink("sub", root.join("crates/x/src/alias")).expect("alias link");
            let source_walk = super::contained_source_walk(&root);
            let card_walk = super::contained_card_walk(&root);
            for rel in [
                "crates/x/proof/link",
                "crates/z",
                "crates/x/src/loop",
                "crates/x/src/alias",
            ] {
                assert!(
                    source_walk
                        .errors
                        .iter()
                        .any(|e| e.contains("walk containment") && e.contains(rel)),
                    "source walk must name {rel}: {:?}",
                    source_walk.errors
                );
            }
            for rel in [
                "crates/x/proof/link",
                "crates/x/proof/src/evil.md",
                "crates/z",
            ] {
                assert!(
                    card_walk
                        .errors
                        .iter()
                        .any(|e| e.contains("walk containment") && e.contains(rel)),
                    "card walk must name {rel}: {:?}",
                    card_walk.errors
                );
            }
            // Nothing outside was collected under an inside
            // name, and the cycle terminated with the honest
            // source collected exactly once.
            assert!(!source_walk
                .collected
                .iter()
                .any(|p| p.contains("evil") || p.contains("link") || p.contains("alias")));
            assert_eq!(
                source_walk
                    .collected
                    .iter()
                    .filter(|p| *p == "crates/x/src/a.rs")
                    .count(),
                1
            );
            assert!(!card_walk.collected.iter().any(|p| p.contains("evil")));
            // 45 `crates/` itself symlinked outside.
            let root45 = parent.join("root-crateslink");
            std::fs::create_dir_all(&root45).expect("root45");
            std::os::unix::fs::symlink(&outside, root45.join("crates")).expect("crates link");
            for walk in [
                super::contained_source_walk(&root45),
                super::contained_card_walk(&root45),
            ] {
                assert!(walk.collected.is_empty(), "{:?}", walk.collected);
                assert!(
                    walk.errors
                        .iter()
                        .any(|e| e.contains("walk containment") && e.contains("crates")),
                    "{:?}",
                    walk.errors
                );
            }
        }
        // 48 directory named `.rs` containing evil.rs: named
        // FAIL, not traversed, evil.rs not collected.
        std::fs::create_dir_all(root.join("crates/x/src/dir.rs")).expect("dir.rs");
        std::fs::write(root.join("crates/x/src/dir.rs/evil.rs"), "fn evil() {}\n")
            .expect("dir.rs evil");
        let walk = super::contained_source_walk(&root);
        assert!(
            walk.errors
                .iter()
                .any(|e| e.contains("walk containment") && e.contains("crates/x/src/dir.rs")),
            "{:?}",
            walk.errors
        );
        assert!(!walk
            .collected
            .contains(&"crates/x/src/dir.rs/evil.rs".to_string()));
        #[cfg(unix)]
        {
            // 49 FIFO claimed as the source: resolver and
            // walk both FAIL by name without opening it.
            let fifo = root.join("crates/x/src/fifo.rs");
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .expect("mkfifo runs");
            assert!(status.success(), "mkfifo fifo.rs");
            let reason = source_err(&root, "crates/x/src/fifo.rs", Some("x"));
            assert!(reason.contains("not a regular file"), "{reason}");
            let walk = super::contained_source_walk(&root);
            assert!(
                walk.errors
                    .iter()
                    .any(|e| e.contains("walk containment") && e.contains("crates/x/src/fifo.rs")),
                "{:?}",
                walk.errors
            );
            assert!(!walk.collected.contains(&"crates/x/src/fifo.rs".to_string()));
        }
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Bar 6 honest controls 51-56 in unit form: internal
    /// `..` source, re-entry source, inside Lean symlink
    /// alias, minimal honest fixture, nested/tests/examples
    /// source shapes, and the stale-card write landing on
    /// the resolved card while adjacent values are clean.
    /// The full both-modes PASS/write differential is
    /// Phase B under ADDENDUM6.
    #[test]
    fn adjacent_honest_controls_resolve_inside() {
        let (parent, root, _outside) = adjacent_fixture("honest-controls");
        let honest_source = root.join("crates/x/src/a.rs");
        // 51 internal dotdot, 52 re-entry, 54 minimal honest.
        for source in [
            "crates/x/src/a.rs",
            "crates/x/../x/src/a.rs",
            "../root/crates/x/src/a.rs",
            "./crates/x/src/a.rs",
        ] {
            assert_eq!(
                super::resolve_source_path(&root, source, Some("x"))
                    .expect("honest source contained"),
                honest_source,
                "source {source:?}"
            );
        }
        // 55 nested and non-`src` third components.
        for source in [
            "crates/x/src/sub/a.rs",
            "crates/x/tests/t.rs",
            "crates/x/examples/e.rs",
        ] {
            assert_eq!(
                super::resolve_source_path(&root, source, Some("x"))
                    .expect("nested honest source contained"),
                root.join(source),
                "source {source:?}"
            );
        }
        // 53 inside Lean symlink alias; honest name itself.
        assert_eq!(
            super::resolve_lean_name(&root, "X.lean").ok(),
            Some(root.join("lean/X.lean"))
        );
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("X.lean", root.join("lean/Alias.lean")).expect("Alias.lean");
            assert_eq!(
                super::resolve_lean_name(&root, "Alias.lean").ok(),
                Some(root.join("lean/X.lean"))
            );
        }
        // 56 stale honest card with adjacent-clean source
        // and Lean: the resolved card path is the honest
        // card and writing the expected text regenerates it
        // byte-exact (the `--write-cards` gate itself is
        // wired in `run` on adjacent_clean && walk_clean).
        let card = root.join("crates/x/proof/src/a.md");
        std::fs::write(&card, "stale\n").expect("stale card");
        let resolved_card =
            resolve_card_path(&root, "crates/x/proof/src/a.md").expect("honest card contained");
        assert_eq!(resolved_card, card);
        let expected = "# Proof certificate card — `crates/x/src/a.rs`\n";
        std::fs::write(&resolved_card, expected).expect("regenerate resolved card");
        assert_eq!(
            std::fs::read_to_string(&card).expect("regenerated card"),
            expected
        );
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Bar 6 honest control 50 in unit form: every source,
    /// Lean reference, and theory name in the product
    /// manifest resolves inside at zero adjacent cost, and
    /// both contained walks run on the product tree with no
    /// walk FAIL and collect every mapped source/card. The
    /// counted 0/<frozen entries> control on the frozen
    /// manifest is Phase B under ADDENDUM6; counts here are
    /// read from the manifest itself, never hardcoded,
    /// because the manifest moves by a parallel track.
    #[test]
    fn adjacent_honest_manifest_zero_cost() {
        let product_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let root = std::fs::canonicalize(&product_root).expect("product root canonical");
        let manifest = std::fs::read_to_string(root.join("proof-map/proof-map.json"))
            .expect("product manifest readable");
        let data = parse_json(&manifest).expect("product manifest parses");
        let entries = data
            .get_last("entries")
            .and_then(|v| v.as_arr())
            .expect("manifest entries array");
        assert!(!entries.is_empty(), "manifest entries non-empty");
        let mut lean_refs = 0usize;
        for entry in entries {
            let source = entry
                .get_last("source")
                .and_then(|v| v.as_str())
                .expect("entry source string");
            let krate = entry.get_last("crate").and_then(|v| v.as_str());
            let resolved = super::resolve_source_path(&root, source, krate)
                .unwrap_or_else(|reason| panic!("honest source {source:?}: {reason}"));
            let rel = resolved
                .strip_prefix(&root)
                .expect("resolved source inside root")
                .to_string_lossy()
                .replace('\\', "/");
            assert_eq!(rel, source, "honest source resolves to itself");
            let lean = entry
                .get_last("lean")
                .and_then(|v| v.as_arr())
                .expect("entry lean array");
            for name in lean {
                let name = name.as_str().expect("lean name string");
                lean_refs += 1;
                super::resolve_lean_name(&root, name)
                    .unwrap_or_else(|_| panic!("honest lean {name:?} must resolve inside lean/"));
            }
        }
        assert!(lean_refs > 0, "manifest lean references non-empty");
        let theory = data
            .get_last("theory_lean_files")
            .and_then(|v| v.as_arr())
            .expect("theory_lean_files array");
        assert!(!theory.is_empty(), "theory names non-empty");
        for name in theory {
            let name = name.as_str().expect("theory name string");
            super::resolve_lean_name(&root, name)
                .unwrap_or_else(|_| panic!("honest theory {name:?} must resolve inside lean/"));
        }
        let source_walk = super::contained_source_walk(&root);
        assert!(
            source_walk.errors.is_empty(),
            "product source walk FAILs: {:?}",
            source_walk.errors
        );
        for entry in entries {
            let source = entry
                .get_last("source")
                .and_then(|v| v.as_str())
                .expect("entry source string");
            assert!(
                source_walk.collected.iter().any(|p| p == source),
                "mapped source {source} collected by contained walk"
            );
        }
        let card_walk = super::contained_card_walk(&root);
        assert!(
            card_walk.errors.is_empty(),
            "product card walk FAILs: {:?}",
            card_walk.errors
        );
        for entry in entries {
            let card = entry
                .get_last("card")
                .and_then(|v| v.as_str())
                .expect("entry card string");
            assert!(
                card_walk.collected.iter().any(|p| p == card),
                "mapped card {card} collected by contained walk"
            );
        }
    }

    /// Bar 6 oracle closure in unit form (ADDENDUM6
    /// section 1(b)): failing adjacent values produce the
    /// identical reason whether the outside target is
    /// present with matching content, present, or absent,
    /// and the reason contains no outside absolute path and
    /// no content-derived count. `run` wires this by giving
    /// a failing entry no resolved source path (never read,
    /// hashed, or counted) and never existence-probing a
    /// failing Lean/theory name; the output-level oracle
    /// assertion on the binary is Phase B.
    #[test]
    fn adjacent_oracle_reasons_identical_present_absent() {
        let (parent, root, outside) = adjacent_fixture("oracle");
        let outside_str = outside.to_string_lossy().into_owned();
        let source_present = source_err(&root, "../outside/secret.rs", Some("x"));
        let lean_present = lean_err(&root, "../../outside/secret.lean");
        std::fs::remove_file(outside.join("secret.rs")).expect("remove secret.rs");
        std::fs::remove_file(outside.join("secret.lean")).expect("remove secret.lean");
        let source_absent = source_err(&root, "../outside/secret.rs", Some("x"));
        let lean_absent = lean_err(&root, "../../outside/secret.lean");
        assert_eq!(source_present, source_absent);
        assert_eq!(lean_present, lean_absent);
        for reason in [&source_present, &lean_present] {
            assert!(!reason.contains(&outside_str), "{reason}");
            assert!(!reason.contains("source has"), "{reason}");
        }
        std::fs::remove_dir_all(&parent).expect("cleanup");
    }

    /// Rung11 bar 4 SEM plants: boilerplate capability, emptied
    /// gap, nonexistent-crate and emptied verify, level upgrade
    /// and lean swap against the reviewed classification mapping
    /// are each named semantic FAILs; the honest classification
    /// row passes the mapping check.
    #[test]
    fn semantic_checks_catch_sem1_to_sem6_shapes() {
        assert!(!sem_text_errors("x", "capability",
            "Generic capability text copied everywhere.").is_empty());
        assert!(!sem_text_errors("x", "gap", "").is_empty());
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        assert!(!sem_verify_errors(&root, "x",
            &["cargo test -p no-such-crate-xyz".to_string()]).is_empty());
        assert!(!sem_verify_errors(&root, "x", &[]).is_empty());
        assert!(sem_verify_errors(&root, "x",
            &["cargo test -p engine-complexity".to_string()]).is_empty());
        let honest = parse_json(
            r#"[{"source":"crates/engine-complexity/src/agi_budget.rs","level":"bounded-formal","lean":["AgiBudget.lean"],"capability":"charges total work units to declared solver classes and measures cumulative success budget curve","gap":"Lean proves abstract monotonicity only, not Rust counters equivalence declared approximation","verify":["cargo test -p engine-complexity"]}]"#,
        ).expect("honest semantic fixture parses");
        let entries = honest.as_arr().expect("array").clone();
        assert_eq!(semantic_errors(&root, &entries), Vec::<String>::new());
        for (level, lean) in [("direct-model", "AgiBudget.lean"),
                              ("bounded-formal", "AgiGraded.lean")] {
            let tampered = parse_json(&format!(
                r#"[{{"source":"crates/engine-complexity/src/agi_budget.rs","level":"{level}","lean":["{lean}"],"capability":"charges total work units to declared solver classes and measures cumulative success budget curve","gap":"Lean proves abstract monotonicity only, not Rust counters equivalence declared approximation","verify":["cargo test -p engine-complexity"]}}]"#
            )).expect("tampered semantic fixture parses");
            let entries = tampered.as_arr().expect("array").clone();
            let errs = semantic_errors(&root, &entries);
            assert!(errs.iter().any(|e| e.contains("semantic")), "{errs:?}");
        }
    }
}
