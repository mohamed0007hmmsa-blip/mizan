//! CLI port of tools/incident_protocol.py `main()`.
//! Exit codes: 0 ok, 1 missing/invalid registry, 2 argparse error.
//! Registry JSON/type errors are uncaught in Python (traceback);
//! this port prints the traceback header plus the same final
//! exception line on stderr and exits 1 (frames differ, declared).

use mizan_seal_incident::argparse::{error_exit, parse, Opt, ParseOutcome};
use mizan_seal_incident::incident::*;
use mizan_seal_incident::json::{loads, Value};
use mizan_seal_incident::pyutil::*;
use std::collections::HashMap;
use std::process::ExitCode;

const HELP: &str = include_str!("../help/incident.txt");

fn uncaught(exception_line: &str) -> i32 {
    eprintln!("Traceback (most recent call last):");
    eprintln!("{exception_line}");
    1
}

fn py_type(value: &Value) -> &'static str {
    match value {
        Value::Null => "NoneType",
        Value::Bool(_) => "bool",
        Value::Int(_) => "int",
        Value::Float(_) => "float",
        Value::Str(_) => "str",
        Value::Arr(_) => "list",
        Value::Obj(_) => "dict",
        // RawNum: Publish/GatesA flavors only, never Seal.
        Value::RawNum(_, true) => "int",
        Value::RawNum(_, false) => "float",
    }
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let opts = vec![
        Opt::store("root"),
        Opt::flag("check-registry"),
        Opt::flag("checklist"),
        Opt::append("file-pattern", false),
        Opt::append("claim-type", false),
    ];
    let parsed = match parse(&argv, &opts, HELP, "incident_protocol.py") {
        ParseOutcome::Ok(p) => p,
        ParseOutcome::Help => return ExitCode::from(0),
        ParseOutcome::Error => return ExitCode::from(2),
    };
    if !parsed.extras.is_empty() {
        error_exit(
            HELP,
            "incident_protocol.py",
            &format!("unrecognized arguments: {}", parsed.extras.join(" ")),
        );
        return ExitCode::from(2);
    }
    let root = parsed.get("root").unwrap_or(".");
    let registry_path = join_path(root, REGISTRY_REL);
    if !std::path::Path::new(&registry_path).exists() {
        eprintln!("FAIL: {registry_path} missing");
        return ExitCode::from(1);
    }
    let raw = match read_bytes(&registry_path) {
        Ok(b) => b,
        Err(e) => {
            let name = if e.contains("[Errno 21]") {
                "IsADirectoryError"
            } else if e.contains("[Errno 13]") {
                "PermissionError"
            } else {
                "OSError"
            };
            return ExitCode::from(uncaught(&format!("{name}: {e}")) as u8);
        }
    };
    let registry = match decode_utf8(&raw).and_then(|t| loads(&t).map_err(|e| e.0)) {
        Ok(v) => v,
        Err(e) if e.starts_with("'utf-8' codec") => {
            return ExitCode::from(uncaught(&format!("UnicodeDecodeError: {e}")) as u8);
        }
        Err(e) => {
            return ExitCode::from(uncaught(&format!("json.decoder.JSONDecodeError: {e}")) as u8);
        }
    };
    if !registry.is_object() {
        return ExitCode::from(uncaught(&format!(
            "AttributeError: '{}' object has no attribute 'get'",
            py_type(&registry)
        )) as u8);
    }
    // contents: existing evidence paths only (Python main).
    let mut contents: HashMap<String, Vec<u8>> = HashMap::new();
    let incidents = registry
        .get("incidents")
        .cloned()
        .unwrap_or(Value::Arr(vec![]));
    let incident_items: Vec<Value> = match &incidents {
        Value::Arr(items) => items.clone(),
        Value::Obj(pairs) => pairs.iter().map(|(k, _)| Value::s(k)).collect(),
        Value::Str(s) => s.chars().map(|c| Value::s(&c.to_string())).collect(),
        other => {
            return ExitCode::from(uncaught(&format!(
                "TypeError: '{}' object is not iterable",
                py_type(other)
            )) as u8);
        }
    };
    for incident in &incident_items {
        if !incident.is_object() {
            return ExitCode::from(uncaught(&format!(
                "AttributeError: '{}' object has no attribute 'get'",
                py_type(incident)
            )) as u8);
        }
        let controls = incident
            .get("controls")
            .cloned()
            .unwrap_or(Value::Arr(vec![]));
        let control_items: Vec<Value> = match &controls {
            Value::Arr(items) => items.clone(),
            Value::Obj(pairs) => pairs.iter().map(|(k, _)| Value::s(k)).collect(),
            Value::Str(s) => s.chars().map(|c| Value::s(&c.to_string())).collect(),
            other => {
                return ExitCode::from(uncaught(&format!(
                    "TypeError: '{}' object is not iterable",
                    py_type(other)
                )) as u8);
            }
        };
        for control in &control_items {
            if !control.is_object() {
                return ExitCode::from(uncaught(&format!(
                    "AttributeError: '{}' object has no attribute 'get'",
                    py_type(control)
                )) as u8);
            }
            let paths = control
                .get("evidence_paths")
                .cloned()
                .unwrap_or(Value::Arr(vec![]));
            let path_items: Vec<Value> = match &paths {
                Value::Arr(items) => items.clone(),
                Value::Obj(pairs) => pairs.iter().map(|(k, _)| Value::s(k)).collect(),
                Value::Str(s) => s.chars().map(|c| Value::s(&c.to_string())).collect(),
                other => {
                    return ExitCode::from(uncaught(&format!(
                        "TypeError: '{}' object is not iterable",
                        py_type(other)
                    )) as u8);
                }
            };
            for path in &path_items {
                let Some(path) = path.as_str() else {
                    return ExitCode::from(uncaught(&format!(
                        "TypeError: unsupported operand type(s) for /: 'PosixPath' and '{}'",
                        py_type(path)
                    )) as u8);
                };
                let target = join_path(root, path);
                if std::path::Path::new(&target).exists() {
                    match read_bytes(&target) {
                        Ok(bytes) => {
                            contents.insert(path.to_string(), bytes);
                        }
                        Err(e) => {
                            return ExitCode::from(uncaught(&format!("OSError: {e}")) as u8);
                        }
                    }
                }
            }
        }
    }
    let summary = match validate_registry(&registry, Some(&contents)) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("FAIL: {e}");
            return ExitCode::from(1);
        }
    };
    println!(
        "incident registry: {} incidents, {} controls, sha256 {}",
        summary.get("incidents").unwrap().as_i128().unwrap(),
        summary.get("controls").unwrap().as_i128().unwrap(),
        registry_sha256(&raw)
    );
    if parsed.flag("checklist") {
        let file_patterns = parsed
            .lists
            .get("file-pattern")
            .cloned()
            .unwrap_or_default();
        let claim_types = parsed.lists.get("claim-type").cloned().unwrap_or_default();
        let relevant = relevant_incidents(&registry, &file_patterns, &claim_types);
        println!("relevant incidents: {}", relevant.len());
        for incident in &relevant {
            println!(
                "- {}: {}",
                py_str(&incident.get_or_null("id")),
                py_str(&incident.get_or_null("title"))
            );
            if let Some(controls) = incident.get("controls").and_then(Value::as_array) {
                for control in controls {
                    println!(
                        "  [ ] {} ({}): {}",
                        py_str(&control.get_or_null("id")),
                        py_str(&control.get_or_null("kind")),
                        py_str(&control.get_or_null("description"))
                    );
                }
            }
            println!(
                "  completion: {}",
                py_str(&incident.get_or_null("completion_rule"))
            );
        }
    }
    ExitCode::from(0)
}
