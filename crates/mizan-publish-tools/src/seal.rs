//! Port of integrity_seal.py `verify_seal` (the path publish_evidence
//! calls), plus the leaf/Merkle helpers it recomputes.

use crate::hash::{sha256_digest, sha256_hex};
use crate::json::{self, Value};
use crate::{require, Contents};

const DOMAIN: &str = "mizan-integrity-seal-v1";
const CATEGORIES: [&str; 4] = [
    "task_generation",
    "lean_ruler",
    "raw_records",
    "published_results",
];
const IMMUTABLE_SAME_RUN: [&str; 3] = ["task_generation", "lean_ruler", "raw_records"];
const ANCHOR_TYPES: [&str; 3] = ["rfc3161", "transparency-log", "public-git-commit"];

fn leaf(category: &str, value: &Value) -> [u8; 32] {
    let mut data = format!("{DOMAIN}\0{category}\0leaf\0").into_bytes();
    data.extend_from_slice(&json::canonical(value));
    sha256_digest(&data)
}

pub fn merkle_root(category: &str, leaves: &[Value]) -> String {
    if leaves.is_empty() {
        return sha256_hex(format!("{DOMAIN}\0{category}\0empty").as_bytes());
    }
    let mut level: Vec<[u8; 32]> = leaves.iter().map(|l| leaf(category, l)).collect();
    while level.len() > 1 {
        let mut nxt = Vec::new();
        let mut i = 0;
        while i < level.len() {
            let mut data = format!("{DOMAIN}\0{category}\0node\0").into_bytes();
            data.extend_from_slice(&level[i]);
            if i + 1 < level.len() {
                data.extend_from_slice(&level[i + 1]);
            }
            nxt.push(sha256_digest(&data));
            i += 2;
        }
        level = nxt;
    }
    level[0].iter().map(|b| format!("{b:02x}")).collect()
}

fn file_entry(path: &str, data: &[u8]) -> Value {
    Value::Obj(vec![
        ("path".into(), Value::Str(path.into())),
        ("sha256".into(), Value::Str(sha256_hex(data))),
        ("bytes".into(), Value::RawNum(data.len().to_string(), true)),
    ])
}

pub fn readme_section(text: &str, heading: &str) -> Result<String, String> {
    // Python splitlines(keepends=True): lines end \n, \r\n or \r.
    let mut lines: Vec<&str> = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        match rest.find(['\n', '\r']) {
            Some(i) => {
                let end = if rest[i..].starts_with("\r\n") {
                    i + 2
                } else {
                    i + 1
                };
                lines.push(&rest[..end]);
                rest = &rest[end..];
            }
            None => {
                lines.push(rest);
                break;
            }
        }
    }
    let mut start = None;
    for (i, line) in lines.iter().enumerate() {
        if line.trim_end_matches('\n') == heading {
            start = Some(i);
            break;
        }
    }
    let start = match start {
        Some(s) => s,
        None => {
            return Err(format!(
                "README heading {} not found",
                json::py_repr_str(heading)
            ))
        }
    };
    let mut end = lines.len();
    for (i, line) in lines.iter().enumerate().skip(start + 1) {
        if line.starts_with("## ") {
            end = i;
            break;
        }
    }
    Ok(lines[start..end].concat())
}

fn task_entries(battery: &[u8]) -> Result<Vec<Value>, String> {
    let text = String::from_utf8_lossy(battery).into_owned();
    let tasks = json::parse(&text)?;
    let tasks = match &tasks {
        Value::Arr(a) if !a.is_empty() => a.clone(),
        _ => return Err("battery file must be a non-empty JSON list of tasks".into()),
    };
    let mut entries = Vec::new();
    for task in &tasks {
        require(
            task.as_obj().is_some(),
            "battery task must be an object".into(),
        )?;
        let prompt = match task.get_last("prompt") {
            Some(Value::Str(s)) => s.clone(),
            _ => return Err("battery task has no prompt text".into()),
        };
        let prompt_sha = sha256_hex(prompt.as_bytes());
        require(
            task.get_last("prompt_sha256").and_then(|v| v.as_str()) == Some(prompt_sha.as_str()),
            format!(
                "task {}: prompt_sha256 does not match the prompt text",
                task.get_last("id")
                    .map(json::py_repr)
                    .unwrap_or_else(|| "None".into())
            ),
        )?;
        let spec = Value::Obj(
            json::dedup(task.as_obj().unwrap())
                .into_iter()
                .filter(|(k, _)| k != "prompt_sha256")
                .collect(),
        );
        entries.push(Value::Obj(vec![
            (
                "id".into(),
                task.get_last("id").cloned().unwrap_or(Value::Null),
            ),
            (
                "family".into(),
                task.get_last("family").cloned().unwrap_or(Value::Null),
            ),
            (
                "seed".into(),
                task.get_last("seed").cloned().unwrap_or(Value::Null),
            ),
            ("prompt_sha256".into(), Value::Str(prompt_sha)),
            (
                "task_sha256".into(),
                Value::Str(sha256_hex(&json::canonical(&spec))),
            ),
        ]));
    }
    Ok(entries)
}

fn raw_rows(data: &[u8], path: &str) -> Result<Vec<Value>, String> {
    let text = String::from_utf8_lossy(data).into_owned();
    let mut rows = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let number = i + 1;
        if line.trim().is_empty() {
            continue;
        }
        let row = json::parse(line)?;
        require(
            row.as_obj().is_some(),
            format!("{path}:{number}: row not an object"),
        )?;
        let mut entry = vec![
            ("path".into(), Value::Str(path.into())),
            ("row".into(), Value::RawNum(number.to_string(), true)),
            (
                "id".into(),
                row.get_last("id").cloned().unwrap_or(Value::Null),
            ),
            (
                "model".into(),
                row.get_last("model").cloned().unwrap_or(Value::Null),
            ),
            (
                "prompt_sha256".into(),
                row.get_last("prompt_sha256")
                    .cloned()
                    .unwrap_or(Value::Null),
            ),
            (
                "row_sha256".into(),
                Value::Str(sha256_hex(&json::canonical(&row))),
            ),
        ];
        if let Some(Value::Str(reply)) = row.get_last("reply_verbatim") {
            entry.push((
                "reply_sha256".into(),
                Value::Str(sha256_hex(reply.as_bytes())),
            ));
        }
        rows.push(Value::Obj(entry));
    }
    Ok(rows)
}

fn category_root(name: &str, category: &Value) -> String {
    let mut leaves: Vec<Value> = Vec::new();
    if let Some(files) = category.get_last("files").and_then(|v| v.as_arr()) {
        for entry in files {
            leaves.push(Value::Obj(vec![("file".into(), entry.clone())]));
        }
    }
    match name {
        "task_generation" => {
            if let Some(tasks) = category.get_last("tasks").and_then(|v| v.as_arr()) {
                for entry in tasks {
                    leaves.push(Value::Obj(vec![("task".into(), entry.clone())]));
                }
            }
        }
        "raw_records" => {
            if let Some(rows) = category.get_last("rows").and_then(|v| v.as_arr()) {
                for entry in rows {
                    leaves.push(Value::Obj(vec![("row".into(), entry.clone())]));
                }
            }
        }
        "published_results" => {
            leaves.push(Value::Obj(vec![(
                "readme_section".into(),
                category
                    .get_last("readme_section")
                    .cloned()
                    .unwrap_or(Value::Null),
            )]));
        }
        _ => {}
    }
    merkle_root(name, &leaves)
}

fn check_hex(value: Option<&Value>, what: &str) -> Result<String, String> {
    match value {
        Some(Value::Str(s))
            if s.len() == 64
                && s.chars()
                    .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)) =>
        {
            Ok(s.clone())
        }
        _ => Err(format!("{what} must be a lowercase SHA-256 hex digest")),
    }
}

fn valid_timestamp(s: &str) -> bool {
    // datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ"): fields may be
    // single-digit except the year is 4-digit in practice.
    let Some((date, time)) = s.split_once('T') else {
        return false;
    };
    let Some(time) = time.strip_suffix('Z') else {
        return false;
    };
    let d: Vec<&str> = date.split('-').collect();
    let t: Vec<&str> = time.split(':').collect();
    if d.len() != 3 || t.len() != 3 {
        return false;
    }
    let num = |x: &str| -> Option<i64> {
        if x.is_empty() || !x.chars().all(|c| c.is_ascii_digit()) {
            None
        } else {
            x.parse().ok()
        }
    };
    let (Some(year), Some(month), Some(day), Some(hh), Some(mm), Some(ss)) = (
        num(d[0]),
        num(d[1]),
        num(d[2]),
        num(t[0]),
        num(t[1]),
        num(t[2]),
    ) else {
        return false;
    };
    if !(1..=9999).contains(&year) || !(1..=12).contains(&month) || hh > 23 || mm > 59 || ss > 59 {
        return false;
    }
    let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
    let days = [
        31,
        if leap { 29 } else { 28 },
        31,
        30,
        31,
        30,
        31,
        31,
        30,
        31,
        30,
        31,
    ];
    day >= 1 && day <= days[(month - 1) as usize]
}

pub struct SealSummary {
    pub seal_sha256: String,
}

pub fn verify_seal(
    seal: &Value,
    contents: &Contents,
    previous_seal: Option<&Value>,
) -> Result<SealSummary, String> {
    require(
        seal.as_obj().is_some(),
        "integrity seal must be an object".into(),
    )?;
    require(
        seal.get_last("schema_version")
            .map(|v| {
                v.py_eq_flavor(
                    &Value::RawNum("1".into(), true),
                    mizan_tools_shared::json::Flavor::Publish,
                )
            })
            .unwrap_or(false),
        "integrity seal schema_version must be 1".into(),
    )?;
    for field in ["seal_id", "run_id", "engine_build", "recorded_at_utc"] {
        let ok = matches!(seal.get_last(field), Some(Value::Str(s)) if !s.trim().is_empty());
        require(
            ok,
            format!("integrity seal {field} must be a non-empty string"),
        )?;
    }
    let recorded = seal
        .get_last("recorded_at_utc")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    require(
        valid_timestamp(recorded),
        "integrity seal recorded_at_utc must be YYYY-MM-DDTHH:MM:SSZ".into(),
    )?;
    let sequence_ok = seal
        .get_last("sequence")
        .map(|v| v.is_py_int() && v.py_int().map(|n| n >= 1).unwrap_or(false))
        .unwrap_or(false);
    require(
        sequence_ok,
        "integrity seal sequence must be a positive int".into(),
    )?;

    let timestamp = seal.get_last("timestamp");
    require(
        matches!(timestamp, Some(v) if v.as_obj().is_some()),
        "seal timestamp must be an object".into(),
    )?;
    let commitment = seal.get_last("commitment");
    require(
        matches!(commitment, Some(v) if v.as_obj().is_some()),
        "seal commitment must be an object".into(),
    )?;
    let commitment = commitment.unwrap();
    if matches!(
        commitment.get_last("freshness_claim"),
        Some(Value::Bool(true))
    ) {
        let anchor = timestamp.unwrap().get_last("external_anchor");
        let ok = commitment.get_last("phase").and_then(|v| v.as_str()) == Some("pre-run")
            && matches!(commitment.get_last("salted"), Some(Value::Bool(true)))
            && matches!(anchor, Some(v) if v.as_obj().is_some())
            && anchor
                .and_then(|a| a.get_last("type"))
                .and_then(|v| v.as_str())
                .map(|t| ANCHOR_TYPES.contains(&t))
                .unwrap_or(false)
            && matches!(
                anchor.and_then(|a| a.get_last("reference")),
                Some(Value::Str(s)) if !s.trim().is_empty()
            );
        require(
            ok,
            "freshness_claim requires a salted pre-run commitment with an external anchor; a hash and a local clock cannot prove tasks were unseen in training"
                .into(),
        )?;
    }

    let categories = seal.get_last("categories");
    let categories_ok = match categories {
        Some(Value::Obj(pairs)) => {
            let deduped = json::dedup(pairs);
            let keys: Vec<&str> = deduped.iter().map(|(k, _)| k.as_str()).collect();
            keys.len() == CATEGORIES.len() && CATEGORIES.iter().all(|c| keys.contains(c))
        }
        _ => false,
    };
    require(
        categories_ok,
        format!(
            "seal categories must be exactly {}",
            json::py_repr_str_list(
                &[
                    "lean_ruler",
                    "published_results",
                    "raw_records",
                    "task_generation"
                ]
                .iter()
                .map(|s| s.to_string())
                .collect::<Vec<_>>()
            )
        ),
    )?;
    let categories = categories.unwrap();
    for name in CATEGORIES {
        let category = categories.get(name).unwrap();
        require(
            category.as_obj().is_some(),
            format!("seal {name} must be an object"),
        )?;
        let files = category.get_last("files").and_then(|v| v.as_arr()).cloned();
        let files = match files {
            Some(f) if !f.is_empty() => f,
            _ => return Err(format!("seal {name}.files must be a non-empty list")),
        };
        for entry in &files {
            require(entry.as_obj().is_some(), format!("seal {name} file entry"))?;
            let path = entry.get_last("path").and_then(|v| v.as_str());
            let path = match path {
                Some(p) if contents.contains_key(p) => p.to_string(),
                other => {
                    return Err(format!(
                        "seal {name}: {} is not in the frozen manifest",
                        other.map(json::py_repr_str).unwrap_or_else(|| {
                            entry
                                .get_last("path")
                                .map(json::py_repr)
                                .unwrap_or_else(|| "None".into())
                        })
                    ))
                }
            };
            let actual = file_entry(&path, &contents[&path]);
            let same = entry
                .get_last("sha256")
                .map(|v| {
                    v.py_eq_flavor(
                        actual.get_last("sha256").unwrap(),
                        mizan_tools_shared::json::Flavor::Publish,
                    )
                })
                .unwrap_or(false)
                && entry
                    .get_last("bytes")
                    .map(|v| {
                        v.py_eq_flavor(
                            actual.get_last("bytes").unwrap(),
                            mizan_tools_shared::json::Flavor::Publish,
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
            category.get_last("root_sha256"),
            &format!("seal {name}.root_sha256"),
        )?;
        require(
            root == category_root(name, category),
            format!("seal {name}: Merkle root does not recompute"),
        )?;
    }

    let task_cat = categories.get("task_generation").unwrap();
    let battery_path = task_cat
        .get_last("files")
        .and_then(|v| v.as_arr())
        .and_then(|f| f.first())
        .and_then(|e| e.get_last("path"))
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let derived_tasks = Value::Arr(task_entries(&contents[&battery_path])?);
    require(
        task_cat
            .get_last("tasks")
            .map(|t| derived_tasks.py_eq_flavor(t, mizan_tools_shared::json::Flavor::Publish))
            .unwrap_or(false),
        "seal task_generation tasks do not re-derive from the battery".into(),
    )?;
    let task_count_ok = task_cat
        .get_last("task_count")
        .map(|v| {
            v.py_eq_flavor(
                &Value::RawNum(
                    task_cat
                        .get_last("tasks")
                        .and_then(|t| t.as_arr())
                        .map(|a| a.len())
                        .unwrap_or(0)
                        .to_string(),
                    true,
                ),
                mizan_tools_shared::json::Flavor::Publish,
            )
        })
        .unwrap_or(false);
    require(task_count_ok, "seal task_count mismatch".into())?;

    let mut lean_in_manifest: Vec<String> = contents
        .keys()
        .filter(|rel| rel.starts_with("lean/") && rel.ends_with(".lean"))
        .cloned()
        .collect();
    if contents.contains_key("lean-toolchain") {
        lean_in_manifest.push("lean-toolchain".into());
    }
    lean_in_manifest.sort();
    let lean_files: Vec<String> = categories
        .get_last("lean_ruler")
        .and_then(|c| c.get_last("files"))
        .and_then(|v| v.as_arr())
        .map(|files| {
            files
                .iter()
                .filter_map(|e| {
                    e.get_last("path")
                        .and_then(|v| v.as_str())
                        .map(|s| s.to_string())
                })
                .collect()
        })
        .unwrap_or_default();
    require(
        lean_files == lean_in_manifest,
        "seal lean_ruler must cover every lean/*.lean file plus lean-toolchain in the manifest, no more and no less"
            .into(),
    )?;

    let raw_cat = categories.get("raw_records").unwrap();
    let mut rows: Vec<Value> = Vec::new();
    if let Some(files) = raw_cat.get_last("files").and_then(|v| v.as_arr()) {
        for entry in files {
            let path = entry
                .get_last("path")
                .and_then(|v| v.as_str())
                .unwrap_or("");
            rows.extend(raw_rows(&contents[path], path)?);
        }
    }
    require(
        raw_cat
            .get_last("rows")
            .map(|r| {
                Value::Arr(rows.clone()).py_eq_flavor(r, mizan_tools_shared::json::Flavor::Publish)
            })
            .unwrap_or(false),
        "seal raw_records rows do not re-derive from the raw files".into(),
    )?;
    let row_count_ok = raw_cat
        .get_last("row_count")
        .map(|v| {
            v.py_eq_flavor(
                &Value::RawNum(rows.len().to_string(), true),
                mizan_tools_shared::json::Flavor::Publish,
            )
        })
        .unwrap_or(false);
    require(row_count_ok, "seal raw row_count mismatch".into())?;

    let published = categories.get("published_results").unwrap();
    let section_entry = published.get_last("readme_section");
    require(
        matches!(section_entry, Some(v) if v.as_obj().is_some()),
        "seal published_results.readme_section is required".into(),
    )?;
    let section_entry = section_entry.unwrap();
    let section_path = section_entry
        .get_last("path")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let heading = section_entry
        .get_last("heading")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let readme_text = contents
        .get(section_path)
        .map(|d| String::from_utf8_lossy(d).into_owned())
        .unwrap_or_default();
    let section = readme_section(&readme_text, heading)?;
    require(
        section_entry.get_last("sha256").and_then(|v| v.as_str())
            == Some(sha256_hex(section.as_bytes()).as_str()),
        "seal README results section differs from the sealed table".into(),
    )?;

    let body = Value::Obj(
        json::dedup(seal.as_obj().unwrap())
            .into_iter()
            .filter(|(k, _)| k != "seal_sha256")
            .collect(),
    );
    let expected = sha256_hex(&json::canonical(&body));
    require(
        seal.get_last("seal_sha256").and_then(|v| v.as_str()) == Some(expected.as_str()),
        "seal_sha256 does not recompute over the seal body".into(),
    )?;

    let sequence = seal
        .get_last("sequence")
        .and_then(|v| v.py_int())
        .unwrap_or(0);
    if let Some(previous) = previous_seal {
        require(
            seal.get_last("previous_seal_sha256")
                .map(|v| {
                    previous
                        .get_last("seal_sha256")
                        .map(|p| v.py_eq_flavor(p, mizan_tools_shared::json::Flavor::Publish))
                        .unwrap_or(false)
                })
                .unwrap_or(false),
            "seal chain: previous_seal_sha256 does not link to the previous seal".into(),
        )?;
        let prev_seq = previous
            .get_last("sequence")
            .and_then(|v| v.py_int())
            .unwrap_or(0);
        require(
            sequence == prev_seq + 1,
            "seal chain: sequence must increment by one".into(),
        )?;
        if previous
            .get_last("run_id")
            .map(|p| {
                seal.get_last("run_id")
                    .map(|s| s.py_eq_flavor(p, mizan_tools_shared::json::Flavor::Publish))
                    .unwrap_or(false)
            })
            .unwrap_or(false)
        {
            for name in IMMUTABLE_SAME_RUN {
                let cur = categories.get(name).and_then(|c| c.get_last("root_sha256"));
                let prev = previous
                    .get_last("categories")
                    .and_then(|c| c.get_last(name))
                    .and_then(|c| c.get_last("root_sha256"));
                require(
                    matches!((cur, prev), (Some(a), Some(b)) if a.py_eq_flavor(b, mizan_tools_shared::json::Flavor::Publish)),
                    format!(
                        "seal chain: same-run {name} root changed; a table update may not move the task, ruler, or raw roots"
                    ),
                )?;
            }
        }
    } else if sequence != 1 {
        require(
            !matches!(
                seal.get_last("previous_seal_sha256"),
                None | Some(Value::Null)
            ),
            "seal sequence > 1 must link a previous seal".into(),
        )?;
    }

    Ok(SealSummary {
        seal_sha256: expected,
    })
}
