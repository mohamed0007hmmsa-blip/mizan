//! Port of tools/integrity_seal.py: heavyweight publish seals,
//! per-run-file seals, manifests, inspection (legacy / partial-tail
//! classification) and the at-write append/write helpers.
//!
//! Error strings are copied from the Python source. `_seal_label`
//! records the product-tree-relative path when the file lives inside
//! a Mizan tree (ancestor with Cargo.toml + lean-toolchain +
//! crates/mizan-seal-incident, or $MIZAN_SEAL_ROOT), matching the
//! Python rule (relative to the script's tree); outside a tree the
//! label is the basename, as in Python. Declared differences:
//! bool segment bounds normalize to ints (Python preserves False),
//! and flock is a no-op off Unix (Python fcntl is Unix-only).

pub use crate::json::canonical;
use crate::json::{dumps_default, dumps_indent1, loads, Value};
use crate::pyutil::*;
use crate::sha256::sha256;
pub use crate::sha256::sha256_hex;
use std::collections::HashMap;

pub const SCHEMA_VERSION: i64 = 1;
pub const DOMAIN: &str = "mizan-integrity-seal-v1";
pub const CATEGORIES: [&str; 4] = [
    "task_generation",
    "lean_ruler",
    "raw_records",
    "published_results",
];
pub const IMMUTABLE_SAME_RUN: [&str; 3] = ["task_generation", "lean_ruler", "raw_records"];
pub const ANCHOR_TYPES: [&str; 3] = ["rfc3161", "transparency-log", "public-git-commit"];
pub const RUN_SEAL_SCHEMA: &str = "mizan-run-seal-v1";
pub const RUN_MANIFEST_SCHEMA: &str = "mizan-run-seal-manifest-v1";
pub const RUN_SEGMENT_KINDS: [&str; 2] = ["at-write", "post-hoc"];
pub const RUN_SEAL_KINDS: [&str; 3] = ["at-write", "post-hoc", "mixed"];

pub type SealResult<T> = Result<T, String>;

fn require(condition: bool, message: impl Into<String>) -> SealResult<()> {
    if condition {
        Ok(())
    } else {
        Err(message.into())
    }
}

fn leaf(category: &str, value: &Value) -> [u8; 32] {
    let mut data = format!("{DOMAIN}\0{category}\0leaf\0").into_bytes();
    data.extend_from_slice(&canonical(value));
    sha256(&data)
}

pub fn merkle_root(category: &str, leaves: &[Value]) -> String {
    if leaves.is_empty() {
        return sha256_hex(format!("{DOMAIN}\0{category}\0empty").as_bytes());
    }
    let mut level: Vec<[u8; 32]> = leaves.iter().map(|l| leaf(category, l)).collect();
    while level.len() > 1 {
        let mut next = Vec::new();
        for index in (0..level.len()).step_by(2) {
            let mut data = format!("{DOMAIN}\0{category}\0node\0").into_bytes();
            data.extend_from_slice(&level[index]);
            if index + 1 < level.len() {
                data.extend_from_slice(&level[index + 1]);
            }
            next.push(sha256(&data));
        }
        level = next;
    }
    level[0].iter().map(|b| format!("{b:02x}")).collect()
}

pub fn file_entry(path: &str, data: &[u8]) -> Value {
    Value::obj(vec![
        ("path", Value::s(path)),
        ("sha256", Value::s(&sha256_hex(data))),
        ("bytes", Value::int(data.len() as i64)),
    ])
}

pub fn readme_section(text: &str, heading: &str) -> SealResult<String> {
    let lines = py_splitlines_keepends(text);
    let mut start = None;
    for (index, line) in lines.iter().enumerate() {
        if line.trim_end_matches('\n') == heading {
            start = Some(index);
            break;
        }
    }
    let Some(start) = start else {
        return Err(format!("README heading {} not found", py_repr_str(heading)));
    };
    let mut end = lines.len();
    for (index, line) in lines.iter().enumerate().skip(start + 1) {
        if line.starts_with("## ") {
            end = index;
            break;
        }
    }
    Ok(lines[start..end].concat())
}

fn task_entries(battery: &[u8]) -> SealResult<Vec<Value>> {
    let text = decode_utf8(battery)?;
    let tasks = loads(&text).map_err(|e| e.0)?;
    let Some(tasks) = tasks.as_array() else {
        return Err("battery file must be a non-empty JSON list of tasks".into());
    };
    require(
        !tasks.is_empty(),
        "battery file must be a non-empty JSON list of tasks",
    )?;
    let mut entries = Vec::new();
    for task in tasks {
        require(task.is_object(), "battery task must be an object")?;
        let Some(prompt) = task.get("prompt").and_then(Value::as_str) else {
            return Err("battery task has no prompt text".into());
        };
        let prompt_sha = sha256_hex(prompt.as_bytes());
        let matches = task
            .get("prompt_sha256")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::s(&prompt_sha),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false);
        require(
            matches,
            format!(
                "task {}: prompt_sha256 does not match the prompt text",
                py_repr(&task.get_or_null("id"))
            ),
        )?;
        let mut spec = task.clone();
        spec.remove("prompt_sha256");
        entries.push(Value::obj(vec![
            ("id", task.get_or_null("id")),
            ("family", task.get_or_null("family")),
            ("seed", task.get_or_null("seed")),
            ("prompt_sha256", Value::s(&prompt_sha)),
            ("task_sha256", Value::s(&sha256_hex(&canonical(&spec)))),
        ]));
    }
    Ok(entries)
}

fn raw_rows(data: &[u8], path: &str) -> SealResult<Vec<Value>> {
    let text = decode_utf8(data)?;
    let mut rows = Vec::new();
    for (index, line) in py_splitlines(&text).iter().enumerate() {
        let number = index + 1;
        if py_strip(line).is_empty() {
            continue;
        }
        let row = loads(line).map_err(|e| e.0)?;
        require(
            row.is_object(),
            format!("{path}:{number}: row not an object"),
        )?;
        let mut entry = Value::obj(vec![
            ("path", Value::s(path)),
            ("row", Value::int(number as i64)),
            ("id", row.get_or_null("id")),
            ("model", row.get_or_null("model")),
            ("prompt_sha256", row.get_or_null("prompt_sha256")),
            ("row_sha256", Value::s(&sha256_hex(&canonical(&row)))),
        ]);
        if let Some(reply) = row.get("reply_verbatim").and_then(Value::as_str) {
            entry.insert("reply_sha256", Value::s(&sha256_hex(reply.as_bytes())));
        }
        rows.push(entry);
    }
    Ok(rows)
}

fn category_root(name: &str, category: &Value) -> String {
    let mut leaves: Vec<Value> = Vec::new();
    if let Some(files) = category.get("files").and_then(Value::as_array) {
        for entry in files {
            leaves.push(Value::obj(vec![("file", entry.clone())]));
        }
    }
    match name {
        "task_generation" => {
            if let Some(tasks) = category.get("tasks").and_then(Value::as_array) {
                for entry in tasks {
                    leaves.push(Value::obj(vec![("task", entry.clone())]));
                }
            }
        }
        "raw_records" => {
            if let Some(rows) = category.get("rows").and_then(Value::as_array) {
                for entry in rows {
                    leaves.push(Value::obj(vec![("row", entry.clone())]));
                }
            }
        }
        "published_results" => {
            leaves.push(Value::obj(vec![(
                "readme_section",
                category.get_or_null("readme_section"),
            )]));
        }
        _ => {}
    }
    merkle_root(name, &leaves)
}

fn lean_paths(contents: &HashMap<String, Vec<u8>>) -> Vec<String> {
    let mut paths: Vec<String> = contents
        .keys()
        .filter(|rel| rel.starts_with("lean/") && rel.ends_with(".lean"))
        .cloned()
        .collect();
    if contents.contains_key("lean-toolchain") {
        paths.push("lean-toolchain".into());
    }
    paths.sort();
    paths
}

pub struct BuildSealArgs<'a> {
    pub seal_id: &'a str,
    pub run_id: &'a str,
    pub engine_build: &'a str,
    pub battery_path: &'a str,
    pub raw_paths: &'a [String],
    pub report_path: &'a str,
    pub readme_path: &'a str,
    pub readme_heading: &'a str,
    pub sequence: i64,
    pub previous_seal: Option<&'a Value>,
    pub recorded_at_utc: Option<&'a str>,
}

pub fn build_seal(contents: &HashMap<String, Vec<u8>>, args: &BuildSealArgs) -> SealResult<Value> {
    for path in [args.battery_path, args.report_path, args.readme_path]
        .into_iter()
        .chain(args.raw_paths.iter().map(String::as_str))
    {
        require(
            contents.contains_key(path),
            format!("seal input {} not in manifest", py_repr_str(path)),
        )?;
    }
    let lean = lean_paths(contents);
    require(!lean.is_empty(), "no Lean specification files to seal")?;
    let tasks = task_entries(&contents[args.battery_path])?;
    let mut rows: Vec<Value> = Vec::new();
    for path in args.raw_paths {
        rows.extend(raw_rows(&contents[path], path)?);
    }
    let readme_text = decode_utf8(&contents[args.readme_path])?;
    let section = readme_section(&readme_text, args.readme_heading)?;
    let reply_count = rows
        .iter()
        .filter(|r| r.get("reply_sha256").is_some())
        .count();

    let mut categories = Value::obj(vec![
        (
            "task_generation",
            Value::obj(vec![
                (
                    "files",
                    Value::Arr(vec![file_entry(
                        args.battery_path,
                        &contents[args.battery_path],
                    )]),
                ),
                ("task_count", Value::int(tasks.len() as i64)),
                ("tasks", Value::Arr(tasks)),
            ]),
        ),
        (
            "lean_ruler",
            Value::obj(vec![
                (
                    "files",
                    Value::Arr(
                        lean.iter()
                            .map(|rel| file_entry(rel, &contents[rel]))
                            .collect(),
                    ),
                ),
                (
                    "lean_file_count",
                    Value::int(lean.iter().filter(|r| r.ends_with(".lean")).count() as i64),
                ),
            ]),
        ),
        (
            "raw_records",
            Value::obj(vec![
                (
                    "files",
                    Value::Arr(
                        args.raw_paths
                            .iter()
                            .map(|rel| file_entry(rel, &contents[rel]))
                            .collect(),
                    ),
                ),
                ("row_count", Value::int(rows.len() as i64)),
                ("reply_count", Value::int(reply_count as i64)),
                ("rows", Value::Arr(rows)),
            ]),
        ),
        (
            "published_results",
            Value::obj(vec![
                (
                    "files",
                    Value::Arr(vec![file_entry(
                        args.report_path,
                        &contents[args.report_path],
                    )]),
                ),
                (
                    "readme_section",
                    Value::obj(vec![
                        ("path", Value::s(args.readme_path)),
                        ("heading", Value::s(args.readme_heading)),
                        ("sha256", Value::s(&sha256_hex(section.as_bytes()))),
                        ("bytes", Value::int(section.len() as i64)),
                    ]),
                ),
            ]),
        ),
    ]);
    for name in CATEGORIES {
        let root = category_root(name, categories.get(name).unwrap());
        if let Value::Obj(pairs) = &mut categories {
            let category = &mut pairs.iter_mut().find(|(k, _)| k == name).unwrap().1;
            category.insert("root_sha256", Value::s(&root));
        }
    }

    let previous_sha = args
        .previous_seal
        .map(|p| p.get_or_null("seal_sha256"))
        .unwrap_or(Value::Null);
    let mut seal = Value::obj(vec![
        ("schema_version", Value::int(SCHEMA_VERSION)),
        ("seal_id", Value::s(args.seal_id)),
        ("sequence", Value::int(args.sequence)),
        ("previous_seal_sha256", previous_sha),
        ("run_id", Value::s(args.run_id)),
        ("engine_build", Value::s(args.engine_build)),
        (
            "recorded_at_utc",
            Value::s(args.recorded_at_utc.map(str::to_string).unwrap_or_else(now_utc_stamp).as_str()),
        ),
        (
            "timestamp",
            Value::obj(vec![
                ("source", Value::s("local-system-clock")),
                ("trust", Value::s("untrusted-retrospective")),
                ("external_anchor", Value::Null),
            ]),
        ),
        (
            "commitment",
            Value::obj(vec![
                ("phase", Value::s("retrospective")),
                ("salted", Value::Bool(false)),
                ("freshness_claim", Value::Bool(false)),
            ]),
        ),
        ("categories", categories),
        (
            "limits",
            Value::Arr(vec![
                Value::s("Tamper-evident only: a matching seal shows sealed bytes did not change after sealing, not that they were honest when first written."),
                Value::s("No freshness or non-contamination proof: this seal was recorded after the run, its timestamp is a local clock, and a hash cannot show what a model saw in training."),
                Value::s("Seed values are public and small; hashing them is not a secret commitment. A future freshness claim needs a salted pre-run commitment anchored outside this repository before the model calls, revealed afterwards."),
            ]),
        ),
    ]);
    if let Some(previous) = args.previous_seal {
        require(
            !matches!(previous.get("seal_sha256"), None | Some(Value::Null)),
            "previous seal has no seal_sha256",
        )?;
        if previous
            .get("run_id")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::s(args.run_id),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false)
        {
            for name in IMMUTABLE_SAME_RUN {
                let mine = seal
                    .get("categories")
                    .and_then(|c| c.get(name))
                    .and_then(|c| c.get("root_sha256"))
                    .cloned();
                let theirs = previous
                    .get("categories")
                    .and_then(|c| c.get(name))
                    .and_then(|c| c.get("root_sha256"))
                    .cloned();
                // Python would KeyError on a malformed previous seal;
                // treat missing as a mismatch (declared).
                require(
                    mine.is_some() && mine == theirs,
                    format!(
                        "same-run reseal changed the {name} root; task, ruler, and raw-record roots are immutable for a run"
                    ),
                )?;
            }
        }
    }
    let digest = sha256_hex(&canonical(&seal));
    seal.insert("seal_sha256", Value::s(&digest));
    Ok(seal)
}

fn check_hex(value: Option<&Value>, what: &str) -> SealResult<String> {
    match value {
        Some(Value::Str(s))
            if s.len() == 64
                && s.bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) =>
        {
            Ok(s.clone())
        }
        _ => Err(format!("{what} must be a lowercase SHA-256 hex digest")),
    }
}

fn non_empty_str(value: Option<&Value>) -> bool {
    matches!(value, Some(Value::Str(s)) if !py_strip(s).is_empty())
}

pub fn verify_seal(
    seal: &Value,
    contents: &HashMap<String, Vec<u8>>,
    previous_seal: Option<&Value>,
) -> SealResult<Value> {
    require(seal.is_object(), "integrity seal must be an object")?;
    require(
        seal.get("schema_version")
            .map(|v| v.py_eq_flavor(&Value::int(1), mizan_tools_shared::json::Flavor::Seal))
            .unwrap_or(false),
        "integrity seal schema_version must be 1",
    )?;
    for field in ["seal_id", "run_id", "engine_build", "recorded_at_utc"] {
        require(
            non_empty_str(seal.get(field)),
            format!("integrity seal {field} must be a non-empty string"),
        )?;
    }
    let recorded = seal.get("recorded_at_utc").unwrap().as_str().unwrap();
    require(
        valid_stamp(recorded),
        "integrity seal recorded_at_utc must be YYYY-MM-DDTHH:MM:SSZ",
    )?;
    let sequence_ok = seal
        .get("sequence")
        .map(|v| {
            v.is_int()
                && crate::json::cmp_int(v, &Value::int(1))
                    .map(|o| o != std::cmp::Ordering::Less)
                    .unwrap_or(false)
        })
        .unwrap_or(false);
    require(
        sequence_ok,
        "integrity seal sequence must be a positive int",
    )?;

    let timestamp = seal.get("timestamp");
    require(
        matches!(timestamp, Some(v) if v.is_object()),
        "seal timestamp must be an object",
    )?;
    let commitment = seal.get("commitment");
    require(
        matches!(commitment, Some(v) if v.is_object()),
        "seal commitment must be an object",
    )?;
    let commitment = commitment.unwrap();
    if commitment.get("freshness_claim") == Some(&Value::Bool(true)) {
        let anchor = timestamp.unwrap().get("external_anchor");
        let anchor_ok = matches!(anchor, Some(a) if a.is_object()
            && a.get("type").and_then(Value::as_str).map(|t| ANCHOR_TYPES.contains(&t)).unwrap_or(false)
            && non_empty_str(a.get("reference")));
        require(
            commitment.get("phase").and_then(Value::as_str) == Some("pre-run")
                && commitment.get("salted") == Some(&Value::Bool(true))
                && anchor_ok,
            "freshness_claim requires a salted pre-run commitment with an external anchor; a hash and a local clock cannot prove tasks were unseen in training",
        )?;
    }

    let categories = seal.get("categories");
    let categories_ok = match categories {
        Some(Value::Obj(pairs)) => {
            pairs.len() == CATEGORIES.len()
                && CATEGORIES
                    .iter()
                    .all(|name| pairs.iter().any(|(k, _)| k == name))
        }
        _ => false,
    };
    require(
        categories_ok,
        "seal categories must be exactly ['lean_ruler', 'published_results', 'raw_records', 'task_generation']",
    )?;
    let categories = categories.unwrap();
    for name in CATEGORIES {
        let category = categories.get(name).unwrap();
        require(
            category.is_object(),
            format!("seal {name} must be an object"),
        )?;
        let files = category.get("files").and_then(Value::as_array);
        require(
            matches!(files, Some(f) if !f.is_empty()),
            format!("seal {name}.files must be a non-empty list"),
        )?;
        for entry in files.unwrap() {
            require(entry.is_object(), format!("seal {name} file entry"))?;
            let path = entry.get("path");
            let in_manifest = matches!(path, Some(Value::Str(p)) if contents.contains_key(p));
            require(
                in_manifest,
                format!(
                    "seal {name}: {} is not in the frozen manifest",
                    py_repr(&entry.get_or_null("path"))
                ),
            )?;
            let path = path.unwrap().as_str().unwrap();
            let actual = file_entry(path, &contents[path]);
            let same = entry
                .get("sha256")
                .map(|v| {
                    v.py_eq_flavor(
                        actual.get("sha256").unwrap(),
                        mizan_tools_shared::json::Flavor::Seal,
                    )
                })
                .unwrap_or(false)
                && entry
                    .get("bytes")
                    .map(|v| {
                        v.py_eq_flavor(
                            actual.get("bytes").unwrap(),
                            mizan_tools_shared::json::Flavor::Seal,
                        )
                    })
                    .unwrap_or(false);
            require(
                same,
                format!(
                    "seal {name}: {path} digest/size differs from the sealed original; tampered or resealed records cannot publish under this seal"
                ),
            )?;
        }
        let root = check_hex(
            category.get("root_sha256"),
            &format!("seal {name}.root_sha256"),
        )?;
        require(
            root == category_root(name, category),
            format!("seal {name}: Merkle root does not recompute"),
        )?;
    }

    let battery_path = categories
        .get("task_generation")
        .unwrap()
        .get("files")
        .unwrap()
        .as_array()
        .unwrap()[0]
        .get("path")
        .unwrap()
        .as_str()
        .unwrap()
        .to_string();
    let derived_tasks = Value::Arr(task_entries(&contents[&battery_path])?);
    require(
        categories
            .get("task_generation")
            .unwrap()
            .get("tasks")
            .map(|t| derived_tasks.py_eq_flavor(t, mizan_tools_shared::json::Flavor::Seal))
            .unwrap_or(false),
        "seal task_generation tasks do not re-derive from the battery",
    )?;
    let task_count = categories
        .get("task_generation")
        .unwrap()
        .get("tasks")
        .unwrap()
        .as_array()
        .map(|t| t.len())
        .unwrap_or(0);
    require(
        categories
            .get("task_generation")
            .unwrap()
            .get("task_count")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::int(task_count as i64),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false),
        "seal task_count mismatch",
    )?;
    let lean_in_manifest = lean_paths(contents);
    let sealed_lean: Vec<String> = categories
        .get("lean_ruler")
        .unwrap()
        .get("files")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|e| e.get("path").and_then(Value::as_str).map(str::to_string))
        .collect();
    require(
        sealed_lean == lean_in_manifest,
        "seal lean_ruler must cover every lean/*.lean file plus lean-toolchain in the manifest, no more and no less",
    )?;
    let mut rows: Vec<Value> = Vec::new();
    for entry in categories
        .get("raw_records")
        .unwrap()
        .get("files")
        .unwrap()
        .as_array()
        .unwrap()
    {
        let path = entry.get("path").unwrap().as_str().unwrap();
        rows.extend(raw_rows(&contents[path], path)?);
    }
    require(
        categories
            .get("raw_records")
            .unwrap()
            .get("rows")
            .map(|r| {
                Value::Arr(rows.clone()).py_eq_flavor(r, mizan_tools_shared::json::Flavor::Seal)
            })
            .unwrap_or(false),
        "seal raw_records rows do not re-derive from the raw files",
    )?;
    require(
        categories
            .get("raw_records")
            .unwrap()
            .get("row_count")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::int(rows.len() as i64),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false),
        "seal raw row_count mismatch",
    )?;
    let section_entry = categories
        .get("published_results")
        .unwrap()
        .get("readme_section");
    require(
        matches!(section_entry, Some(v) if v.is_object()),
        "seal published_results.readme_section is required",
    )?;
    let section_entry = section_entry.unwrap();
    // Python: contents[section_entry["path"]] KeyErrors if absent;
    // surface as the manifest-style message (declared difference).
    let section_path = section_entry
        .get("path")
        .and_then(Value::as_str)
        .unwrap_or("");
    let Some(readme_bytes) = contents.get(section_path) else {
        return Err(format!(
            "seal published_results: {} is not in the frozen manifest",
            py_repr(&section_entry.get_or_null("path"))
        ));
    };
    let heading = section_entry
        .get("heading")
        .and_then(Value::as_str)
        .unwrap_or("");
    let section = readme_section(&decode_utf8(readme_bytes)?, heading)?;
    require(
        section_entry
            .get("sha256")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::s(&sha256_hex(section.as_bytes())),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false),
        "seal README results section differs from the sealed table",
    )?;

    let mut body = seal.clone();
    body.remove("seal_sha256");
    require(
        seal.get("seal_sha256")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::s(&sha256_hex(&canonical(&body))),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false),
        "seal_sha256 does not recompute over the seal body",
    )?;

    if let Some(previous) = previous_seal {
        require(
            seal.get("previous_seal_sha256")
                .cloned()
                .unwrap_or(Value::Null)
                .py_eq_flavor(
                    &previous.get_or_null("seal_sha256"),
                    mizan_tools_shared::json::Flavor::Seal,
                ),
            "seal chain: previous_seal_sha256 does not link to the previous seal",
        )?;
        let prev_seq = previous
            .get("sequence")
            .and_then(Value::as_i128)
            .unwrap_or(0);
        require(
            seal.get("sequence").and_then(Value::as_i128) == Some(prev_seq + 1),
            "seal chain: sequence must increment by one",
        )?;
        if previous
            .get("run_id")
            .map(|v| {
                v.py_eq_flavor(
                    seal.get("run_id").unwrap(),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false)
        {
            for name in IMMUTABLE_SAME_RUN {
                let mine = categories.get(name).unwrap().get("root_sha256").cloned();
                let theirs = previous
                    .get("categories")
                    .and_then(|c| c.get(name))
                    .and_then(|c| c.get("root_sha256"))
                    .cloned();
                require(
                    mine.is_some() && mine == theirs,
                    format!(
                        "seal chain: same-run {name} root changed; a table update may not move the task, ruler, or raw roots"
                    ),
                )?;
            }
        }
    } else if seal.get("sequence").and_then(Value::as_i128) != Some(1) {
        require(
            !matches!(seal.get("previous_seal_sha256"), None | Some(Value::Null)),
            "seal sequence > 1 must link a previous seal",
        )?;
    }

    let roots = Value::Obj(
        CATEGORIES
            .iter()
            .map(|name| {
                (
                    name.to_string(),
                    categories.get(name).unwrap().get_or_null("root_sha256"),
                )
            })
            .collect(),
    );
    Ok(Value::obj(vec![
        ("seal_id", seal.get_or_null("seal_id")),
        ("run_id", seal.get_or_null("run_id")),
        ("seal_sha256", seal.get_or_null("seal_sha256")),
        ("roots", roots),
        (
            "task_count",
            categories
                .get("task_generation")
                .unwrap()
                .get_or_null("task_count"),
        ),
        (
            "lean_file_count",
            categories
                .get("lean_ruler")
                .unwrap()
                .get_or_null("lean_file_count"),
        ),
        (
            "raw_row_count",
            categories
                .get("raw_records")
                .unwrap()
                .get_or_null("row_count"),
        ),
        (
            "reply_count",
            categories
                .get("raw_records")
                .unwrap()
                .get_or_null("reply_count"),
        ),
    ]))
}

// ---------------- per-run seals ----------------

fn chained_rows(data: &[u8], path: &str) -> SealResult<(Vec<Value>, String)> {
    let mut rows = raw_rows(data, path).map_err(|error| {
        format!(
            "{path}: not clean JSONL rows ({error}); a truncated or corrupt run file fails closed, it is never sealed or verified as-is"
        )
    })?;
    let mut chain = sha256_hex(format!("{DOMAIN}\0run-seal\0genesis\0{path}").as_bytes());
    for entry in &mut rows {
        let row_sha = entry
            .get("row_sha256")
            .unwrap()
            .as_str()
            .unwrap()
            .to_string();
        chain = sha256_hex(format!("{DOMAIN}\0run-seal\0row\0{chain}\0{row_sha}").as_bytes());
        entry.insert("chain_sha256", Value::s(&chain));
    }
    Ok((rows, chain))
}

fn segment_chain_head(rows: &[Value], path: &str, row_end: usize) -> String {
    if row_end == 0 {
        sha256_hex(format!("{DOMAIN}\0run-seal\0genesis\0{path}").as_bytes())
    } else {
        rows[row_end - 1]
            .get("chain_sha256")
            .unwrap()
            .as_str()
            .unwrap()
            .to_string()
    }
}

fn normalize_segments(segments: &Value, rows: &[Value], path: &str) -> SealResult<Vec<Value>> {
    let Some(segments) = segments.as_array() else {
        return Err("run seal segments must be a non-empty list".into());
    };
    require(
        !segments.is_empty(),
        "run seal segments must be a non-empty list",
    )?;
    let mut normalized: Vec<Value> = Vec::new();
    let mut cursor: i128 = 0;
    for segment in segments {
        require(segment.is_object(), "run seal segment must be an object")?;
        let kind = segment.get("kind").and_then(Value::as_str);
        require(
            matches!(kind, Some(k) if RUN_SEGMENT_KINDS.contains(&k)),
            "run seal segment kind must be one of ('at-write', 'post-hoc')",
        )?;
        let kind = kind.unwrap();
        let start = segment.get("row_start");
        let end = segment.get("row_end");
        let valid = matches!((start, end), (Some(s), Some(e))
            if s.is_int() && e.is_int()
                && s.as_i128() == Some(cursor)
                && e.as_i128().map(|e| cursor <= e && e <= rows.len() as i128).unwrap_or(false));
        require(
            valid,
            "run seal segments must cover rows contiguously from 0 with no gap, overlap, or overrun",
        )?;
        let end = end.unwrap().as_i128().unwrap();
        let merged = normalized
            .last()
            .map(|last: &Value| last.get("kind").and_then(Value::as_str) == Some(kind))
            .unwrap_or(false);
        if merged {
            normalized
                .last_mut()
                .unwrap()
                .insert("row_end", Value::int(end as i64));
        } else {
            normalized.push(Value::obj(vec![
                ("kind", Value::s(kind)),
                ("row_start", Value::int(cursor as i64)),
                ("row_end", Value::int(end as i64)),
            ]));
        }
        cursor = end;
    }
    require(
        cursor == rows.len() as i128,
        "run seal segments must cover every row",
    )?;
    for segment in &mut normalized {
        let end = segment.get("row_end").unwrap().as_i128().unwrap() as usize;
        let head = segment_chain_head(rows, path, end);
        segment.insert("chain_head_sha256", Value::s(&head));
    }
    Ok(normalized)
}

fn segments_kind(segments: &[Value]) -> String {
    let mut kinds: Vec<&str> = Vec::new();
    for segment in segments {
        let kind = segment.get("kind").unwrap().as_str().unwrap();
        if !kinds.contains(&kind) {
            kinds.push(kind);
        }
    }
    if kinds.len() == 1 {
        kinds[0].to_string()
    } else {
        "mixed".into()
    }
}

pub fn build_run_seal(
    data: &[u8],
    path: &str,
    kind: &str,
    segments: Option<Value>,
    recorded_at_utc: Option<&str>,
) -> SealResult<Value> {
    require(
        RUN_SEAL_KINDS.contains(&kind),
        "run seal kind must be one of ('at-write', 'post-hoc', 'mixed')",
    )?;
    require(
        !py_strip(path).is_empty(),
        "run seal path must be a non-empty string",
    )?;
    let (rows, chain_head) = chained_rows(data, path)?;
    let segments = match segments {
        None => {
            require(
                RUN_SEGMENT_KINDS.contains(&kind),
                "a mixed run seal requires explicit segments",
            )?;
            Value::Arr(vec![Value::obj(vec![
                ("kind", Value::s(kind)),
                ("row_start", Value::int(0)),
                ("row_end", Value::int(rows.len() as i64)),
            ])])
        }
        Some(s) => s,
    };
    let segments = normalize_segments(&segments, &rows, path)?;
    let derived_kind = segments_kind(&segments);
    require(
        derived_kind == kind,
        format!(
            "run seal kind {} disagrees with its segments ({}); provenance labels must match the segments they summarize",
            py_repr_str(kind),
            py_repr_str(&derived_kind)
        ),
    )?;
    let reply_count = rows
        .iter()
        .filter(|r| r.get("reply_sha256").is_some())
        .count();
    let second_limit = match kind {
        "post-hoc" => "Post-hoc seal: proves the bytes are unchanged since the recorded date only; it cannot prove the rows were honest when first written.",
        "mixed" => "Mixed seal: post-hoc segments prove unchanged since their post-hoc sealing only; at-write segments prove unchanged since each append was sealed. Neither proves rows were honest when first written, and no post-hoc row is upgraded by later at-write appends.",
        _ => "At-write seal: proves the bytes are unchanged since sealing; it cannot prove the rows were honest when first written.",
    };
    let mut seal = Value::obj(vec![
        ("schema", Value::s(RUN_SEAL_SCHEMA)),
        ("kind", Value::s(kind)),
        ("segments", Value::Arr(segments)),
        ("path", Value::s(path)),
        (
            "recorded_at_utc",
            Value::s(recorded_at_utc.map(str::to_string).unwrap_or_else(now_utc_stamp).as_str()),
        ),
        (
            "timestamp",
            Value::obj(vec![
                ("source", Value::s("local-system-clock")),
                ("trust", Value::s("untrusted-retrospective")),
                ("external_anchor", Value::Null),
            ]),
        ),
        ("file", file_entry(path, data)),
        ("row_count", Value::int(rows.len() as i64)),
        ("reply_count", Value::int(reply_count as i64)),
        ("rows_root_sha256", Value::s(&merkle_root("run_rows", &rows))),
        ("rows", Value::Arr(rows)),
        ("chain_head_sha256", Value::s(&chain_head)),
        (
            "limits",
            Value::Arr(vec![
                Value::s("Tamper-evident only against this seal: a consistent reply+score edit, row deletion/insertion/reordering, or truncation after sealing changes a digest and fails verification."),
                Value::s(second_limit),
                Value::s("An attacker who rewrites both the run file and this seal is undetectable without an external anchor for seal_sha256 recorded before the tampering."),
            ]),
        ),
    ]);
    // Python dict order: rows before rows_root_sha256.
    if let Value::Obj(pairs) = &mut seal {
        let rows_pos = pairs.iter().position(|(k, _)| k == "rows").unwrap();
        let rows_pair = pairs.remove(rows_pos);
        let root_pos = pairs
            .iter()
            .position(|(k, _)| k == "rows_root_sha256")
            .unwrap();
        pairs.insert(root_pos, rows_pair);
    }
    let digest = sha256_hex(&canonical(&seal));
    seal.insert("seal_sha256", Value::s(&digest));
    Ok(seal)
}

pub fn verify_run_seal(
    seal: &Value,
    data: &[u8],
    expected_path: Option<&str>,
) -> SealResult<Value> {
    require(seal.is_object(), "run seal must be an object")?;
    require(
        seal.get("schema").and_then(Value::as_str) == Some(RUN_SEAL_SCHEMA),
        format!("run seal schema must be {}", py_repr_str(RUN_SEAL_SCHEMA)),
    )?;
    let kind = seal.get("kind").and_then(Value::as_str);
    require(
        matches!(kind, Some(k) if RUN_SEAL_KINDS.contains(&k)),
        "run seal kind must be one of ('at-write', 'post-hoc', 'mixed')",
    )?;
    let kind = kind.unwrap().to_string();
    require(
        non_empty_str(seal.get("path")),
        "run seal path must be a non-empty string",
    )?;
    let path = seal.get("path").unwrap().as_str().unwrap().to_string();
    if let Some(expected) = expected_path {
        require(
            path == expected
                || (!path.contains('/') && path == expected.rsplit('/').next().unwrap()),
            format!(
                "run seal is for {}, not {}",
                py_repr_str(&path),
                py_repr_str(expected)
            ),
        )?;
    }
    let recorded_ok = seal
        .get("recorded_at_utc")
        .and_then(Value::as_str)
        .map(valid_stamp)
        .unwrap_or(false);
    require(
        recorded_ok,
        "run seal recorded_at_utc must be YYYY-MM-DDTHH:MM:SSZ",
    )?;
    require(
        seal.get("file").map(|f| f.py_eq_flavor(&file_entry(&path, data), mizan_tools_shared::json::Flavor::Seal)).unwrap_or(false),
        format!(
            "run seal: {path} digest/size differs from the sealed original; a consistent reply+score edit is still an edit"
        ),
    )?;
    let (rows, chain_head) = chained_rows(data, &path)?;
    require(
        seal.get("rows")
            .map(|r| {
                Value::Arr(rows.clone()).py_eq_flavor(r, mizan_tools_shared::json::Flavor::Seal)
            })
            .unwrap_or(false),
        format!(
            "run seal: {path} rows do not re-derive (row edited, deleted, inserted, or reordered)"
        ),
    )?;
    require(
        seal.get("row_count")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::int(rows.len() as i64),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false),
        "run seal row_count mismatch",
    )?;
    let root = check_hex(seal.get("rows_root_sha256"), "run seal rows_root")?;
    require(
        root == merkle_root("run_rows", &rows),
        "run seal rows Merkle root does not recompute",
    )?;
    require(
        seal.get("chain_head_sha256").and_then(Value::as_str) == Some(chain_head.as_str()),
        "run seal hash-chain head does not recompute",
    )?;
    let segments = if let Some(raw_segments) = seal.get("segments") {
        let segments = normalize_segments(raw_segments, &rows, &path)?;
        require(
            Value::Arr(segments.clone())
                .py_eq_flavor(raw_segments, mizan_tools_shared::json::Flavor::Seal),
            "run seal segments do not re-derive (boundary moved or chain head forged)",
        )?;
        require(
            segments_kind(&segments) == kind,
            "run seal kind disagrees with its segments",
        )?;
        segments
    } else {
        require(
            RUN_SEGMENT_KINDS.contains(&kind.as_str()),
            "a mixed run seal requires explicit segments",
        )?;
        normalize_segments(
            &Value::Arr(vec![Value::obj(vec![
                ("kind", Value::s(&kind)),
                ("row_start", Value::int(0)),
                ("row_end", Value::int(rows.len() as i64)),
            ])]),
            &rows,
            &path,
        )?
    };
    let mut body = seal.clone();
    body.remove("seal_sha256");
    require(
        seal.get("seal_sha256")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::s(&sha256_hex(&canonical(&body))),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false),
        "run seal_sha256 does not recompute over the seal body; the seal file itself was edited",
    )?;
    Ok(Value::obj(vec![
        ("status", Value::s("sealed-verified")),
        ("kind", Value::s(&kind)),
        ("segments", Value::Arr(segments)),
        ("path", Value::s(&path)),
        ("row_count", Value::int(rows.len() as i64)),
        ("reply_count", seal.get_or_null("reply_count")),
        ("seal_sha256", seal.get_or_null("seal_sha256")),
        ("chain_head_sha256", Value::s(&chain_head)),
    ]))
}

pub fn inspect_run_file(
    data: &[u8],
    seal: Option<&Value>,
    expected_path: Option<&str>,
) -> SealResult<Value> {
    let Some(seal) = seal else {
        return Ok(Value::obj(vec![
            ("status", Value::s("legacy-unsealed")),
            ("path", expected_path.map(Value::s).unwrap_or(Value::Null)),
            ("bytes", Value::int(data.len() as i64)),
            ("sha256_unanchored", Value::s(&sha256_hex(data))),
        ]));
    };
    if let Ok(summary) = verify_run_seal(seal, data, expected_path) {
        return Ok(summary);
    }
    require(
        seal.is_object() && seal.get("schema").and_then(Value::as_str) == Some(RUN_SEAL_SCHEMA),
        "run seal does not verify and is not a run seal",
    )?;
    let mut body = seal.clone();
    body.remove("seal_sha256");
    require(
        seal.get("seal_sha256")
            .map(|v| v.py_eq_flavor(&Value::s(&sha256_hex(&canonical(&body))), mizan_tools_shared::json::Flavor::Seal)).unwrap_or(false),
        "run seal does not verify; seal_sha256 does not recompute over the seal body, so no sealed prefix can be claimed",
    )?;
    let entry = seal.get("file");
    let sealed_bytes = entry
        .and_then(|e| e.get("bytes"))
        .filter(|b| b.is_int())
        .and_then(Value::as_i128);
    require(
        matches!(entry, Some(e) if e.is_object())
            && matches!(sealed_bytes, Some(n) if 0 <= n && (n as usize) < data.len()),
        "run seal does not verify against the file (tampered, truncated, or rows edited/deleted/inserted/reordered)",
    )?;
    let sealed_bytes = sealed_bytes.unwrap() as usize;
    let (prefix, tail) = data.split_at(sealed_bytes);
    let summary = verify_run_seal(seal, prefix, expected_path)?;
    let (tail_rows, tail_state) =
        match chained_rows(tail, summary.get("path").unwrap().as_str().unwrap()) {
            Ok((rows, _)) => (rows.len(), "whole-rows"),
            Err(_) => (0, "partial-line"),
        };
    Ok(Value::obj(vec![
        ("status", Value::s("sealed-prefix-plus-unsealed-tail")),
        ("kind", summary.get_or_null("kind")),
        ("segments", summary.get_or_null("segments")),
        ("path", summary.get_or_null("path")),
        ("sealed_row_count", summary.get_or_null("row_count")),
        ("sealed_bytes", Value::int(sealed_bytes as i64)),
        ("unsealed_tail_bytes", Value::int(tail.len() as i64)),
        ("unsealed_tail_rows", Value::int(tail_rows as i64)),
        ("unsealed_tail_state", Value::s(tail_state)),
        ("seal_sha256", summary.get_or_null("seal_sha256")),
    ]))
}

/// Backward-compatible alias for [`inspect_run_file`]
/// (Python `classify_run_file`).
pub fn classify_run_file(
    data: &[u8],
    seal: Option<&Value>,
    expected_path: Option<&str>,
) -> SealResult<Value> {
    inspect_run_file(data, seal, expected_path)
}

// ---------------- manifests ----------------

pub fn build_run_manifest(seals: Vec<Value>, recorded_at_utc: Option<&str>) -> SealResult<Value> {
    let paths: Vec<Value> = seals.iter().map(|s| s.get_or_null("path")).collect();
    let mut unique: Vec<String> = Vec::new();
    for path in &paths {
        let key = String::from_utf8(canonical(path)).unwrap();
        if !unique.contains(&key) {
            unique.push(key);
        }
    }
    require(
        !seals.is_empty() && unique.len() == paths.len(),
        "run manifest needs a non-empty, duplicate-free seal list",
    )?;
    // Python indexes seal["row_count"] and seal["kind"] directly:
    // a malformed seal fails closed instead of counting as 0.
    let mut row_count: i128 = 0;
    for seal in &seals {
        match seal.get("row_count") {
            None => return Err("'row_count'".into()),
            Some(v) => match v.as_i128() {
                Some(n) if v.is_int() => row_count += n,
                _ => return Err("run manifest seal row_count must be an int".into()),
            },
        }
        if seal.get("kind").is_none() {
            return Err("'kind'".into());
        }
    }
    let kinds = Value::Obj(
        RUN_SEAL_KINDS
            .iter()
            .map(|kind| {
                (
                    kind.to_string(),
                    Value::int(
                        seals
                            .iter()
                            .filter(|s| s.get("kind").and_then(Value::as_str) == Some(kind))
                            .count() as i64,
                    ),
                )
            })
            .collect(),
    );
    let mut manifest = Value::obj(vec![
        ("schema", Value::s(RUN_MANIFEST_SCHEMA)),
        (
            "recorded_at_utc",
            Value::s(recorded_at_utc.map(str::to_string).unwrap_or_else(now_utc_stamp).as_str()),
        ),
        ("file_count", Value::int(seals.len() as i64)),
        ("row_count", Value::int(row_count as i64)),
        ("kinds", kinds),
        ("seals", Value::Arr(seals)),
        (
            "limits",
            Value::Arr(vec![
                Value::s("Each entry keeps its own kind: post-hoc entries prove unchanged-since-the-recorded-date only, never honesty at write time."),
                Value::s("Rewriting a run file together with this manifest is undetectable without an external anchor for manifest_sha256 recorded before the tampering."),
            ]),
        ),
    ]);
    let digest = sha256_hex(&canonical(&manifest));
    manifest.insert("manifest_sha256", Value::s(&digest));
    Ok(manifest)
}

pub fn verify_run_manifest(
    manifest: &Value,
    contents: &HashMap<String, Vec<u8>>,
) -> SealResult<Value> {
    require(
        manifest.is_object()
            && manifest.get("schema").and_then(Value::as_str) == Some(RUN_MANIFEST_SCHEMA),
        format!(
            "run manifest schema must be {}",
            py_repr_str(RUN_MANIFEST_SCHEMA)
        ),
    )?;
    let seals = manifest.get("seals").and_then(Value::as_array);
    require(
        matches!(seals, Some(s) if !s.is_empty()),
        "run manifest seals must be a non-empty list",
    )?;
    let mut body = manifest.clone();
    body.remove("manifest_sha256");
    require(
        manifest
            .get("manifest_sha256")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::s(&sha256_hex(&canonical(&body))),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false),
        "manifest_sha256 does not recompute; the manifest itself was edited",
    )?;
    let mut summaries = Vec::new();
    for seal in seals.unwrap() {
        let path = if seal.is_object() {
            seal.get("path")
        } else {
            None
        };
        let in_contents = matches!(path, Some(Value::Str(p)) if contents.contains_key(p));
        require(
            in_contents,
            format!(
                "run manifest: {} is not in the contents",
                py_repr(&path.cloned().unwrap_or(Value::Null))
            ),
        )?;
        let path = path.unwrap().as_str().unwrap();
        summaries.push(verify_run_seal(seal, &contents[path], Some(path))?);
    }
    require(
        manifest
            .get("file_count")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::int(summaries.len() as i64),
                    mizan_tools_shared::json::Flavor::Seal,
                )
            })
            .unwrap_or(false),
        "run manifest file_count mismatch",
    )?;
    let row_count: i128 = summaries
        .iter()
        .map(|s| s.get("row_count").and_then(Value::as_i128).unwrap_or(0))
        .sum();
    Ok(Value::obj(vec![
        ("status", Value::s("sealed-verified")),
        ("file_count", Value::int(summaries.len() as i64)),
        ("row_count", Value::int(row_count as i64)),
        ("manifest_sha256", manifest.get_or_null("manifest_sha256")),
        ("files", Value::Arr(summaries)),
    ]))
}

// ---------------- at-write helpers (library surface) ----------------

pub fn run_seal_sidecar(path: &str) -> String {
    format!("{path}.seal.json")
}

fn seal_label(path: &str) -> String {
    // Python: rust-tree-relative if inside the tree, else basename.
    // The Rust binary has no script tree, so discover the tree from
    // the file itself: nearest ancestor that is a Mizan product root
    // (Cargo.toml + lean-toolchain + crates/mizan-seal-incident), or
    // $MIZAN_SEAL_ROOT when set. The label is part of the chain
    // genesis, so in-tree appends must produce e.g. "runs/x.jsonl",
    // not "x.jsonl", to match Python-created seals byte-for-byte and
    // to be findable by verify-manifest contents lookup.
    let canonical = std::fs::canonicalize(path).unwrap_or_else(|_| std::path::PathBuf::from(path));
    let mut roots: Vec<std::path::PathBuf> = Vec::new();
    if let Ok(root) = std::env::var("MIZAN_SEAL_ROOT") {
        if !root.is_empty() {
            roots.push(
                std::fs::canonicalize(&root).unwrap_or_else(|_| std::path::PathBuf::from(root)),
            );
        }
    }
    let mut ancestor = canonical.parent().map(|p| p.to_path_buf());
    while let Some(dir) = ancestor {
        if dir.join("Cargo.toml").is_file()
            && dir.join("lean-toolchain").is_file()
            && dir.join("crates/mizan-seal-incident/Cargo.toml").is_file()
        {
            roots.push(dir.clone());
            break;
        }
        ancestor = dir.parent().map(|p| p.to_path_buf());
    }
    for root in &roots {
        if let Ok(rel) = canonical.strip_prefix(root) {
            let label = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            if !label.is_empty() {
                return label;
            }
        }
    }
    basename(path)
}

fn load_sidecar_seal(path: &str) -> SealResult<Option<Value>> {
    let sidecar = run_seal_sidecar(path);
    if !is_file(&sidecar) {
        return Ok(None);
    }
    let text = read_bytes(&sidecar)
        .and_then(|b| decode_utf8(&b))
        .and_then(|t| loads(&t).map_err(|e| e.0));
    match text {
        Ok(seal) => {
            require(
                seal.is_object(),
                format!(
                    "{sidecar}: sidecar seal is not an object; refusing to append, the run file was not modified"
                ),
            )?;
            Ok(Some(seal))
        }
        Err(error) => Err(format!(
            "{sidecar}: sidecar seal is unreadable ({error}); refusing to append -- repair or remove it explicitly, the run file was not modified"
        )),
    }
}

fn check_appendable(path: &str, data: &[u8], seal: Option<&Value>) -> SealResult<Vec<Value>> {
    let Some(seal) = seal else {
        let blank = decode_utf8(data)
            .map(|t| py_strip(&t).is_empty())
            .unwrap_or(false);
        require(
            blank,
            format!(
                "{path}: legacy unsealed run file; refusing to append, because the existing rows would be retroactively labelled at-write. Post-hoc seal it explicitly first (seal-run --kind post-hoc --out {}), after which appends chain as an explicit mixed seal, or start a new file. The file was not modified",
                run_seal_sidecar(path)
            ),
        )?;
        return Ok(Vec::new());
    };
    let result = inspect_run_file(data, Some(seal), Some(&seal_label(path)))?;
    require(
        result.get("status").and_then(Value::as_str) == Some("sealed-verified"),
        format!(
            "{path}: {} (sealed rows {}, unsealed tail {} bytes/{}); refusing to append onto an unsealed tail whose provenance is unknown. Truncate the tail back to the sealed prefix or post-hoc seal the whole file explicitly. The file was not modified",
            result.get("status").and_then(Value::as_str).unwrap_or(""),
            py_str(&result.get_or_null("sealed_row_count")),
            py_str(&result.get_or_null("unsealed_tail_bytes")),
            py_str(&result.get_or_null("unsealed_tail_state")),
        ),
    )?;
    Ok(result.get("segments").unwrap().as_array().unwrap().clone())
}

fn atomic_write(path: &str, data: &[u8]) -> SealResult<()> {
    use std::io::Write;
    let parent = match path.rfind('/') {
        Some(i) if i > 0 => &path[..i],
        Some(_) => "/",
        None => ".",
    };
    // Unique temp name like Python tempfile.mkstemp: pid alone
    // collides for concurrent same-process writers to one sidecar.
    static TMP_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let unique = TMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = format!(
        "{parent}/.{}-tmp-{}-{unique}-{nanos}",
        basename(path),
        std::process::id()
    );
    let write = (|| -> std::io::Result<()> {
        let mut handle = std::fs::File::create(&tmp)?;
        handle.write_all(data)?;
        handle.sync_all()?;
        drop(handle);
        std::fs::rename(&tmp, path)?;
        std::fs::File::open(parent)?.sync_all()
    })();
    write.map_err(|e| {
        let _ = std::fs::remove_file(&tmp);
        os_error(&e, path)
    })
}

fn write_seal_sidecar(path: &str, data: &[u8], segments: &[Value]) -> SealResult<Value> {
    let seal = build_run_seal(
        data,
        &seal_label(path),
        &segments_kind(segments),
        Some(Value::Arr(segments.to_vec())),
        None,
    )?;
    atomic_write(
        &run_seal_sidecar(path),
        format!("{}\n", dumps_indent1(&seal, false)).as_bytes(),
    )?;
    Ok(seal)
}

#[cfg(unix)]
fn flock_exclusive(file: &std::fs::File) {
    use std::os::unix::io::AsRawFd;
    extern "C" {
        fn flock(fd: i32, operation: i32) -> i32;
    }
    unsafe {
        flock(file.as_raw_fd(), 2); // LOCK_EX
    }
}
#[cfg(not(unix))]
fn flock_exclusive(_file: &std::fs::File) {}

fn ensure_parent(path: &str) -> SealResult<()> {
    if let Some(i) = path.rfind('/') {
        if i > 0 {
            std::fs::create_dir_all(&path[..i]).map_err(|e| os_error(&e, path))?;
        }
    }
    Ok(())
}

pub fn append_sealed_row(path: &str, row: &Value) -> SealResult<Value> {
    use std::io::{Read, Seek, SeekFrom, Write};
    require(row.is_object(), "run row must be an object")?;
    let line = format!("{}\n", dumps_default(row)).into_bytes();
    ensure_parent(path)?;
    if !std::path::Path::new(path).exists() && is_file(&run_seal_sidecar(path)) {
        return Err(format!(
            "{path}: run file is missing but its sidecar seal exists (deleted run file?); refusing to recreate it under the old seal"
        ));
    }
    let mut lock_handle = std::fs::OpenOptions::new()
        .read(true)
        .append(true)
        .create(true)
        .open(path)
        .map_err(|e| os_error(&e, path))?;
    flock_exclusive(&lock_handle);
    lock_handle
        .seek(SeekFrom::Start(0))
        .map_err(|e| os_error(&e, path))?;
    let mut data = Vec::new();
    lock_handle
        .read_to_end(&mut data)
        .map_err(|e| os_error(&e, path))?;
    let sidecar = load_sidecar_seal(path)?;
    let segments = check_appendable(path, &data, sidecar.as_ref())?;
    let separator: &[u8] = if data.is_empty() || data.ends_with(b"\n") {
        b""
    } else {
        b"\n"
    };
    let mut new_data = data.clone();
    new_data.extend_from_slice(separator);
    new_data.extend_from_slice(&line);
    lock_handle
        .write_all(separator)
        .map_err(|e| os_error(&e, path))?;
    lock_handle
        .write_all(&line)
        .map_err(|e| os_error(&e, path))?;
    lock_handle.sync_all().map_err(|e| os_error(&e, path))?;
    let row_count: i128 = segments
        .iter()
        .map(|s| {
            s.get("row_end").unwrap().as_i128().unwrap()
                - s.get("row_start").unwrap().as_i128().unwrap()
        })
        .sum();
    let mut extended = segments.clone();
    extended.push(Value::obj(vec![
        ("kind", Value::s("at-write")),
        ("row_start", Value::int(row_count as i64)),
        ("row_end", Value::int(row_count as i64 + 1)),
    ]));
    let (rows, _) = chained_rows(&new_data, &seal_label(path))?;
    let segments = normalize_segments(&Value::Arr(extended), &rows, &seal_label(path))?;
    let seal = write_seal_sidecar(path, &new_data, &segments)?;
    verify_run_seal(&seal, &new_data, Some(&seal_label(path)))
}

pub fn write_sealed_rows(path: &str, rows: &[Value]) -> SealResult<Value> {
    use std::io::{Read, Seek, SeekFrom, Write};
    for row in rows {
        require(row.is_object(), "run row must be an object")?;
    }
    let mut data = Vec::new();
    for row in rows {
        data.extend_from_slice(format!("{}\n", dumps_default(row)).as_bytes());
    }
    ensure_parent(path)?;
    if !std::path::Path::new(path).exists() && is_file(&run_seal_sidecar(path)) {
        return Err(format!(
            "{path}: file is missing but its sidecar seal exists; refusing to recreate it under the old seal"
        ));
    }
    let mut lock_handle = std::fs::OpenOptions::new()
        .read(true)
        .append(true)
        .create(true)
        .open(path)
        .map_err(|e| os_error(&e, path))?;
    flock_exclusive(&lock_handle);
    lock_handle
        .seek(SeekFrom::Start(0))
        .map_err(|e| os_error(&e, path))?;
    let mut existing = Vec::new();
    lock_handle
        .read_to_end(&mut existing)
        .map_err(|e| os_error(&e, path))?;
    let sidecar = load_sidecar_seal(path)?;
    match &sidecar {
        None => {
            let blank = decode_utf8(&existing)
                .map(|t| py_strip(&t).is_empty())
                .unwrap_or(false);
            require(
                blank,
                format!(
                    "{path}: legacy unsealed file; refusing to overwrite it (history would be destroyed silently). Use a new filename. The file was not modified"
                ),
            )?;
        }
        Some(seal) => {
            let result = inspect_run_file(&existing, Some(seal), Some(&seal_label(path)))?;
            require(
                result.get("status").and_then(Value::as_str) == Some("sealed-verified")
                    && result.get("kind").and_then(Value::as_str) == Some("at-write"),
                format!(
                    "{path}: refusing to overwrite a {}/{} file; only a verified at-write prep file may be regenerated. Use a new filename. The file was not modified",
                    result.get("status").and_then(Value::as_str).unwrap_or(""),
                    py_str(&result.get_or_null("kind")),
                ),
            )?;
        }
    }
    // Truncate + rewrite under the same lock handle.
    lock_handle.set_len(0).map_err(|e| os_error(&e, path))?;
    lock_handle
        .seek(SeekFrom::Start(0))
        .map_err(|e| os_error(&e, path))?;
    lock_handle
        .write_all(&data)
        .map_err(|e| os_error(&e, path))?;
    lock_handle.sync_all().map_err(|e| os_error(&e, path))?;
    let segments = vec![Value::obj(vec![
        ("kind", Value::s("at-write")),
        ("row_start", Value::int(0)),
        ("row_end", Value::int(rows.len() as i64)),
    ])];
    let (chained, _) = chained_rows(&data, &seal_label(path))?;
    let segments = normalize_segments(&Value::Arr(segments), &chained, &seal_label(path))?;
    let seal = write_seal_sidecar(path, &data, &segments)?;
    verify_run_seal(&seal, &data, Some(&seal_label(path)))
}

#[cfg(test)]
mod tests {
    //! Ported from tools/test_integrity_seal.py (which no longer runs:
    //! it imports the deleted tools/publish_evidence.py) plus
    //! regressions for the 2026-12-26 differential gaps: D-J7 row
    //! bytes, in-tree seal label, classify alias, manifest strictness.
    use super::*;

    const REC: &str = "2026-12-20T19:00:00Z";

    fn contents() -> HashMap<String, Vec<u8>> {
        let prompt = "Draw it.";
        let battery = format!(
            r#"[{{"id":"t1","family":"symmetry","seed":7001,"prompt":"{prompt}","prompt_sha256":"{}"}}]"#,
            sha256_hex(prompt.as_bytes())
        );
        let raw = format!(
            "{{\"id\": \"t1\", \"model\": \"m\", \"prompt_sha256\": \"{}\", \"reply_verbatim\": \".\", \"verdict\": 1}}\n",
            sha256_hex(prompt.as_bytes())
        );
        HashMap::from([
            (
                "README.md".into(),
                b"# M\n\n## Measured results (x)\n\n| A | 1 |\n\n## Next\n".to_vec(),
            ),
            (
                "lean/Example.lean".into(),
                b"theorem t : True := trivial\n".to_vec(),
            ),
            (
                "lean-toolchain".into(),
                b"leanprover/lean4:v4.36.0\n".to_vec(),
            ),
            ("research/report.md".into(), b"strict 1/1\n".to_vec()),
            ("runs/battery.json".into(), battery.into_bytes()),
            ("runs/raw.jsonl".into(), raw.into_bytes()),
        ])
    }

    fn seal_of(c: &HashMap<String, Vec<u8>>) -> Value {
        build_seal(
            c,
            &BuildSealArgs {
                seal_id: "s1",
                run_id: "run1",
                engine_build: "build1",
                battery_path: "runs/battery.json",
                raw_paths: &["runs/raw.jsonl".to_string()],
                report_path: "research/report.md",
                readme_path: "README.md",
                readme_heading: "## Measured results (x)",
                sequence: 1,
                previous_seal: None,
                recorded_at_utc: Some(REC),
            },
        )
        .unwrap()
    }

    #[test]
    fn heavyweight_verifies_and_tamper_rejected() {
        let c = contents();
        let seal = seal_of(&c);
        let summary = verify_seal(&seal, &c, None).unwrap();
        assert_eq!(summary.get("task_count"), Some(&Value::int(1)));
        assert_eq!(summary.get("raw_row_count"), Some(&Value::int(1)));
        for key in ["runs/raw.jsonl", "lean/Example.lean"] {
            let mut tampered = c.clone();
            tampered.get_mut(key).unwrap().push(b'X');
            assert!(verify_seal(&seal, &tampered, None).is_err(), "{key}");
        }
        // README tamper inside the sealed section (bytes after the
        // next heading are outside the seal by design, as in Python).
        let mut tampered = c.clone();
        let readme = String::from_utf8(tampered["README.md"].clone()).unwrap();
        tampered.insert(
            "README.md".into(),
            readme.replace("| A | 1 |", "| A | 2 |").into_bytes(),
        );
        assert!(verify_seal(&seal, &tampered, None).is_err());
    }

    #[test]
    fn freshness_claim_needs_salted_pre_run_anchor() {
        let c = contents();
        let mut seal = seal_of(&c);
        seal.insert(
            "commitment",
            loads(r#"{"phase":"pre-run","salted":true,"freshness_claim":true}"#).unwrap(),
        );
        let mut body = seal.clone();
        body.remove("seal_sha256");
        let digest = sha256_hex(&canonical(&body));
        seal.insert("seal_sha256", Value::s(&digest));
        assert!(verify_seal(&seal, &c, None).is_err());
    }

    #[test]
    fn run_seal_tamper_matrix_and_legacy() {
        let data = b"{\"id\":\"a\",\"verdict\":1}\n{\"id\":\"b\"}\n";
        let seal = build_run_seal(data, "runs/x.jsonl", "post-hoc", None, Some(REC)).unwrap();
        assert!(verify_run_seal(&seal, data, Some("runs/x.jsonl")).is_ok());
        for bad in [
            &b"{\"id\":\"a\",\"verdict\":0}\n{\"id\":\"b\"}\n"[..],
            b"{\"id\":\"a\",\"verdict\":1}\n",
            b"{\"id\":\"b\"}\n{\"id\":\"a\",\"verdict\":1}\n",
            b"{\"id\":\"a\",\"verdict\":1}\n{\"id\":\"b\"}\n{\"id\":\"c\"}\n",
        ] {
            assert!(verify_run_seal(&seal, bad, Some("runs/x.jsonl")).is_err());
        }
        let legacy = classify_run_file(data, None, Some("runs/x.jsonl")).unwrap();
        assert_eq!(
            legacy.get("status").and_then(Value::as_str),
            Some("legacy-unsealed")
        );
        let tail = inspect_run_file(
            b"{\"id\":\"a\",\"verdict\":1}\n{\"id\":\"b\"}\n{\"id\":\"c\"}\n",
            Some(&seal),
            Some("runs/x.jsonl"),
        )
        .unwrap();
        assert_eq!(
            tail.get("status").and_then(Value::as_str),
            Some("sealed-prefix-plus-unsealed-tail")
        );
    }

    #[test]
    fn manifest_strict_row_count() {
        let seal = build_run_seal(
            b"{\"id\":\"a\"}\n",
            "runs/a.jsonl",
            "at-write",
            None,
            Some(REC),
        )
        .unwrap();
        let manifest = build_run_manifest(vec![seal.clone()], Some(REC)).unwrap();
        let c = HashMap::from([("runs/a.jsonl".to_string(), b"{\"id\":\"a\"}\n".to_vec())]);
        assert!(verify_run_manifest(&manifest, &c).is_ok());
        let mut broken = seal;
        broken.remove("row_count");
        assert_eq!(
            build_run_manifest(vec![broken], Some(REC)).unwrap_err(),
            "'row_count'"
        );
    }

    fn temp_dir(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "mizan-seal-test-{tag}-{}-{:?}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn append_row_bytes_match_python_json_dumps() {
        // D-J7 regression: no space after '{' or '['.
        let dir = temp_dir("append");
        let path = dir.join("out.jsonl");
        let row = loads(r#"{"id":"t1","nested":[1,{"x":2}],"verdict":1.0}"#).unwrap();
        append_sealed_row(path.to_str().unwrap(), &row).unwrap();
        assert_eq!(
            std::fs::read_to_string(&path).unwrap(),
            "{\"id\": \"t1\", \"nested\": [1, {\"x\": 2}], \"verdict\": 1.0}\n"
        );
        let summary =
            append_sealed_row(path.to_str().unwrap(), &loads(r#"{"id":"t2"}"#).unwrap()).unwrap();
        assert_eq!(summary.get("row_count"), Some(&Value::int(2)));
        // Outside a product tree the label stays the basename.
        assert_eq!(
            summary.get("path").and_then(Value::as_str),
            Some("out.jsonl")
        );
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn append_in_tree_label_is_tree_relative() {
        let dir = temp_dir("intree");
        std::fs::create_dir_all(dir.join("crates/mizan-seal-incident")).unwrap();
        std::fs::create_dir_all(dir.join("runs")).unwrap();
        std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
        std::fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        std::fs::write(
            dir.join("crates/mizan-seal-incident/Cargo.toml"),
            "[package]\n",
        )
        .unwrap();
        let path = dir.join("runs/out.jsonl");
        let summary =
            append_sealed_row(path.to_str().unwrap(), &loads(r#"{"id":"t1"}"#).unwrap()).unwrap();
        assert_eq!(
            summary.get("path").and_then(Value::as_str),
            Some("runs/out.jsonl")
        );
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn append_legacy_refused_write_prep_semantics() {
        let dir = temp_dir("legacy");
        let path = dir.join("out.jsonl");
        std::fs::write(&path, "{\"id\":\"old\"}\n").unwrap();
        assert!(
            append_sealed_row(path.to_str().unwrap(), &loads(r#"{"id":"t1"}"#).unwrap()).is_err()
        );
        assert!(
            write_sealed_rows(path.to_str().unwrap(), &[loads(r#"{"id":"p1"}"#).unwrap()]).is_err()
        );
        let prep = dir.join("prep.jsonl");
        write_sealed_rows(prep.to_str().unwrap(), &[loads(r#"{"id":"p1"}"#).unwrap()]).unwrap();
        let summary =
            write_sealed_rows(prep.to_str().unwrap(), &[loads(r#"{"id":"p2"}"#).unwrap()]).unwrap();
        assert_eq!(
            summary.get("kind").and_then(Value::as_str),
            Some("at-write")
        );
        std::fs::remove_dir_all(&dir).ok();
    }
}
