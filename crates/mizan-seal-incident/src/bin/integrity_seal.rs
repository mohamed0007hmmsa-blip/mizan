//! CLI port of tools/integrity_seal.py `main()` + `_run_seal_cli`.
//! Exit codes: 0 ok, 1 failure/tamper, 2 argparse error,
//! 3 legacy-unsealed/uncovered, 4 sealed-prefix-plus-unsealed-tail.
//! `create`/`verify` errors are uncaught in Python (traceback);
//! this port prints the traceback header plus the same final
//! exception line on stderr and exits 1 (frames differ, declared).

use mizan_seal_incident::argparse::{error_exit, parse, Opt, ParseOutcome};
use mizan_seal_incident::json::{dumps_indent1, loads, Value};
use mizan_seal_incident::pyutil::*;
use mizan_seal_incident::seal::*;
use std::collections::HashMap;
use std::process::ExitCode;

const HELP: &str = include_str!("../help/seal.txt");
const HELP_CREATE: &str = include_str!("../help/seal-create.txt");
const HELP_VERIFY: &str = include_str!("../help/seal-verify.txt");
const HELP_SEAL_RUN: &str = include_str!("../help/seal-seal-run.txt");
const HELP_VERIFY_RUN: &str = include_str!("../help/seal-verify-run.txt");
const HELP_SEAL_MANIFEST: &str = include_str!("../help/seal-seal-manifest.txt");
const HELP_VERIFY_MANIFEST: &str = include_str!("../help/seal-verify-manifest.txt");
const COMMANDS: [&str; 6] = [
    "create",
    "verify",
    "seal-run",
    "verify-run",
    "seal-manifest",
    "verify-manifest",
];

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
        // RawNum is produced only by Publish/GatesA flavors, never
        // by Seal; arms keep Python type semantics if it appears.
        Value::RawNum(_, true) => "int",
        Value::RawNum(_, false) => "float",
    }
}

fn fail(error: &str) -> i32 {
    println!("FAIL: {error}");
    1
}

fn load_json_file(path: &str) -> Result<Value, String> {
    let bytes = read_bytes(path)?;
    let text = decode_utf8(&bytes)?;
    loads(&text).map_err(|e| e.0)
}

fn run_seal_cli(command: &str, args: &mizan_seal_incident::argparse::Parsed) -> i32 {
    let root = args.get("root").unwrap_or(".");
    match command {
        "seal-run" => {
            let file = args.get("file").unwrap();
            let data = match read_bytes(&join_path(root, file)) {
                Ok(d) => d,
                Err(e) => return fail(&e),
            };
            let seal = match build_run_seal(&data, file, args.get("kind").unwrap(), None, None) {
                Ok(s) => s,
                Err(e) => return fail(&e),
            };
            if let Err(e) = write_text(
                args.get("out").unwrap(),
                &format!("{}\n", dumps_indent1(&seal, false)),
            ) {
                return fail(&e);
            }
            let data = match read_bytes(&join_path(root, file)) {
                Ok(d) => d,
                Err(e) => return fail(&e),
            };
            match verify_run_seal(&seal, &data, Some(file)) {
                Ok(summary) => {
                    println!("{}", dumps_indent1(&summary, true));
                    0
                }
                Err(e) => fail(&e),
            }
        }
        "verify-run" => {
            let file = args.get("file").unwrap();
            let data = match read_bytes(&join_path(root, file)) {
                Ok(d) => d,
                Err(e) => return fail(&e),
            };
            let mut seal_path: Option<String> = args.get("seal").map(str::to_string);
            if seal_path.is_none() {
                let sidecar = run_seal_sidecar(&join_path(root, file));
                if is_file(&sidecar) {
                    seal_path = Some(relative_to(&sidecar, root).unwrap_or(sidecar));
                }
            }
            let mut seal: Option<Value> = None;
            if let Some(path) = &seal_path {
                if is_file(path) {
                    match load_json_file(path) {
                        Ok(v) => seal = Some(v),
                        Err(e) => return fail(&e),
                    }
                } else if is_file(&join_path(root, path)) {
                    match load_json_file(&join_path(root, path)) {
                        Ok(v) => seal = Some(v),
                        Err(e) => return fail(&e),
                    }
                }
            }
            match inspect_run_file(&data, seal.as_ref(), Some(file)) {
                Ok(result) => {
                    println!("{}", dumps_indent1(&result, true));
                    match result.get("status").and_then(Value::as_str) {
                        Some("legacy-unsealed") => {
                            if args.flag("allow-legacy") {
                                0
                            } else {
                                3
                            }
                        }
                        Some("sealed-prefix-plus-unsealed-tail") => 4,
                        _ => 0,
                    }
                }
                Err(e) => fail(&e),
            }
        }
        "seal-manifest" => {
            let pattern = args.get("glob").unwrap();
            let paths = match glob_files(root, pattern) {
                Ok(p) => p,
                Err(e) if pattern.starts_with('/') => {
                    return uncaught(&format!("NotImplementedError: {e}"));
                }
                Err(e) => return fail(&e),
            };
            if paths.is_empty() {
                return fail(&format!("no files match {}", py_repr_str(pattern)));
            }
            let mut seals = Vec::new();
            let mut contents: HashMap<String, Vec<u8>> = HashMap::new();
            for path in &paths {
                let data = match read_bytes(&join_path(root, path)) {
                    Ok(d) => d,
                    Err(e) => return fail(&e),
                };
                match build_run_seal(&data, path, args.get("kind").unwrap(), None, None) {
                    Ok(s) => seals.push(s),
                    Err(e) => return fail(&e),
                }
                contents.insert(path.clone(), data);
            }
            let manifest = match build_run_manifest(seals, None) {
                Ok(m) => m,
                Err(e) => return fail(&e),
            };
            if let Err(e) = write_text(
                args.get("out").unwrap(),
                &format!("{}\n", dumps_indent1(&manifest, false)),
            ) {
                return fail(&e);
            }
            match verify_run_manifest(&manifest, &contents) {
                Ok(summary) => {
                    let picked = Value::obj(vec![
                        ("status", summary.get_or_null("status")),
                        ("file_count", summary.get_or_null("file_count")),
                        ("row_count", summary.get_or_null("row_count")),
                        ("manifest_sha256", summary.get_or_null("manifest_sha256")),
                    ]);
                    println!("{}", dumps_indent1(&picked, true));
                    0
                }
                Err(e) => fail(&e),
            }
        }
        _ => {
            // verify-manifest
            let manifest = match load_json_file(&join_path(root, args.get("manifest").unwrap())) {
                Ok(m) => m,
                Err(e) => return fail(&e),
            };
            if !manifest.is_object() {
                return uncaught(&format!(
                    "AttributeError: '{}' object has no attribute 'get'",
                    py_type(&manifest)
                ));
            }
            let mut contents: HashMap<String, Vec<u8>> = HashMap::new();
            if let Some(seals) = manifest.get("seals").and_then(Value::as_array) {
                for seal in seals {
                    if !seal.is_object() {
                        return uncaught(&format!(
                            "AttributeError: '{}' object has no attribute 'get'",
                            py_type(seal)
                        ));
                    }
                    if let Some(path) = seal.get("path").and_then(Value::as_str) {
                        if is_file(&join_path(root, path)) {
                            match read_bytes(&join_path(root, path)) {
                                Ok(d) => {
                                    contents.insert(path.to_string(), d);
                                }
                                Err(e) => return fail(&e),
                            }
                        }
                    }
                }
            }
            let summary = match verify_run_manifest(&manifest, &contents) {
                Ok(s) => s,
                Err(e) => return fail(&e),
            };
            let mut uncovered: Vec<String> = Vec::new();
            if let Some(pattern) = args.get("glob") {
                let covered: Vec<String> = manifest
                    .get("seals")
                    .and_then(Value::as_array)
                    .map(|seals| {
                        seals
                            .iter()
                            .filter_map(|s| {
                                s.get("path").and_then(Value::as_str).map(str::to_string)
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                match glob_files(root, pattern) {
                    Ok(paths) => {
                        uncovered = paths.into_iter().filter(|p| !covered.contains(p)).collect();
                    }
                    Err(e) if pattern.starts_with('/') => {
                        return uncaught(&format!("NotImplementedError: {e}"));
                    }
                    Err(e) => return fail(&e),
                }
            }
            let uncovered_count = uncovered.len();
            let out = Value::obj(vec![
                ("status", summary.get_or_null("status")),
                ("file_count", summary.get_or_null("file_count")),
                ("row_count", summary.get_or_null("row_count")),
                ("manifest_sha256", summary.get_or_null("manifest_sha256")),
                (
                    "uncovered_legacy_files",
                    Value::Arr(uncovered.into_iter().map(|p| Value::s(&p)).collect()),
                ),
            ]);
            println!("{}", dumps_indent1(&out, true));
            if uncovered_count > 0 {
                3
            } else {
                0
            }
        }
    }
}

/// pathlib `sidecar.relative_to(root)` when `is_relative_to(root)`.
fn relative_to(path: &str, root: &str) -> Option<String> {
    let root_norm = normalize_path(root);
    if root_norm == "." {
        if path.starts_with('/') {
            return None;
        }
        return Some(normalize_path(path));
    }
    let prefix = format!("{root_norm}/");
    path.strip_prefix(&prefix).map(str::to_string)
}

fn heavyweight_cli(command: &str, args: &mizan_seal_incident::argparse::Parsed) -> i32 {
    let root = args.get("root").unwrap_or(".");
    let mut wanted: Vec<String> = vec!["README.md".into(), "lean-toolchain".into()];
    if command == "create" {
        wanted.push(args.get("battery").unwrap().to_string());
        wanted.push(args.get("report").unwrap().to_string());
        if let Some(raw) = args.lists.get("raw") {
            wanted.extend(raw.iter().cloned());
        }
    } else {
        let seal_rel = args.get("seal").unwrap();
        wanted.push(seal_rel.to_string());
        let preview = match load_json_file(&join_path(root, seal_rel)) {
            Ok(v) => v,
            Err(e) => return uncaught(&exception_name(&e)),
        };
        if !preview.is_object() {
            return uncaught(&format!(
                "AttributeError: '{}' object has no attribute 'get'",
                py_type(&preview)
            ));
        }
        if let Some(categories) = preview.get("categories") {
            if let Value::Obj(pairs) = categories {
                for (_, category) in pairs {
                    if let Some(files) = category.get("files").and_then(Value::as_array) {
                        for entry in files {
                            match entry.get("path").and_then(Value::as_str) {
                                Some(path) => wanted.push(path.to_string()),
                                None => {
                                    return uncaught(&format!("KeyError: {}", py_repr_str("path")));
                                }
                            }
                        }
                    }
                }
            }
            if let Some(section) = categories
                .get("published_results")
                .and_then(|c| c.get("readme_section"))
            {
                if let Some(path) = section.get("path").and_then(Value::as_str) {
                    if !path.is_empty() {
                        wanted.push(path.to_string());
                    }
                }
            }
        }
    }
    wanted.sort();
    wanted.dedup();
    let mut contents: HashMap<String, Vec<u8>> = HashMap::new();
    for rel in &wanted {
        if is_file(&join_path(root, rel)) {
            match read_bytes(&join_path(root, rel)) {
                Ok(d) => {
                    contents.insert(rel.clone(), d);
                }
                Err(e) => return uncaught(&format!("OSError: {e}")),
            }
        }
    }
    // lean/*.lean under root (non-recursive, sorted).
    let lean_dir = join_path(root, "lean");
    if let Ok(entries) = std::fs::read_dir(&lean_dir) {
        let mut names: Vec<String> = entries
            .flatten()
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .filter(|n| n.ends_with(".lean"))
            .collect();
        names.sort();
        for name in names {
            let rel = format!("lean/{name}");
            match read_bytes(&join_path(root, &rel)) {
                Ok(d) => {
                    contents.insert(rel, d);
                }
                Err(e) => return uncaught(&format!("OSError: {e}")),
            }
        }
    }

    if command == "create" {
        let raw_paths = args.lists.get("raw").cloned().unwrap_or_default();
        let seal = match build_seal(
            &contents,
            &BuildSealArgs {
                seal_id: args.get("seal-id").unwrap(),
                run_id: args.get("run-id").unwrap(),
                engine_build: args.get("engine-build").unwrap(),
                battery_path: args.get("battery").unwrap(),
                raw_paths: &raw_paths,
                report_path: args.get("report").unwrap(),
                readme_path: "README.md",
                readme_heading: args.get("readme-heading").unwrap(),
                sequence: 1,
                previous_seal: None,
                recorded_at_utc: None,
            },
        ) {
            Ok(s) => s,
            Err(e) => return uncaught(&format!("SealError: {e}")),
        };
        if let Err(e) = write_text(
            args.get("out").unwrap(),
            &format!("{}\n", dumps_indent1(&seal, false)),
        ) {
            return uncaught(&format!("OSError: {e}"));
        }
        match verify_seal(&seal, &contents, None) {
            Ok(summary) => {
                println!("{}", dumps_indent1(&summary, true));
                0
            }
            Err(e) => uncaught(&format!("SealError: {e}")),
        }
    } else {
        let seal = match load_json_file(&join_path(root, args.get("seal").unwrap())) {
            Ok(v) => v,
            Err(e) => return uncaught(&exception_name(&e)),
        };
        match verify_seal(&seal, &contents, None) {
            Ok(summary) => {
                println!("{}", dumps_indent1(&summary, true));
                0
            }
            Err(e) => uncaught(&format!("SealError: {e}")),
        }
    }
}

/// Name the Python exception for a load failure message.
fn exception_name(error: &str) -> String {
    if error.starts_with("[Errno") {
        // FileNotFoundError / IsADirectoryError / PermissionError...
        let name = if error.contains("[Errno 2]") {
            "FileNotFoundError"
        } else if error.contains("[Errno 21]") {
            "IsADirectoryError"
        } else if error.contains("[Errno 20]") {
            "NotADirectoryError"
        } else if error.contains("[Errno 13]") {
            "PermissionError"
        } else {
            "OSError"
        };
        format!("{name}: {error}")
    } else if error.starts_with("'utf-8' codec") {
        format!("UnicodeDecodeError: {error}")
    } else {
        format!("json.decoder.JSONDecodeError: {error}")
    }
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    // Top-level scan for the subcommand (argparse subparsers).
    let mut extras: Vec<String> = Vec::new();
    let mut command: Option<&'static str> = None;
    let mut rest_start = argv.len();
    let mut i = 0;
    while i < argv.len() {
        let token = &argv[i];
        if token == "-h"
            || token == "--help"
            || token == "--hel"
            || token == "--he"
            || token == "--h"
            || (token.starts_with('-') && !token.starts_with("--") && token[1..].starts_with('h'))
        {
            print!("{HELP}");
            return ExitCode::from(0);
        }
        if let Some(found) = COMMANDS.iter().find(|c| *c == token) {
            command = Some(found);
            rest_start = i + 1;
            break;
        }
        if token.starts_with('-') && token.len() > 1 {
            extras.push(token.clone());
            i += 1;
            continue;
        }
        // Invalid subcommand choice.
        let listed: Vec<String> = COMMANDS.iter().map(|c| py_repr_str(c)).collect();
        error_exit(
            HELP,
            "integrity_seal.py",
            &format!(
                "argument command: invalid choice: {} (choose from {})",
                py_repr_str(token),
                listed.join(", ")
            ),
        );
        return ExitCode::from(2);
    }
    let Some(command) = command else {
        error_exit(
            HELP,
            "integrity_seal.py",
            "the following arguments are required: command",
        );
        return ExitCode::from(2);
    };
    let (opts, help): (Vec<Opt>, &str) = match command {
        "create" => (
            vec![
                Opt::store("root"),
                Opt::required("out"),
                Opt::required("seal-id"),
                Opt::required("run-id"),
                Opt::required("engine-build"),
                Opt::required("battery"),
                Opt::append("raw", true),
                Opt::required("report"),
                Opt::required("readme-heading"),
            ],
            HELP_CREATE,
        ),
        "verify" => (vec![Opt::store("root"), Opt::required("seal")], HELP_VERIFY),
        "seal-run" => (
            vec![
                Opt::store("root"),
                Opt::required("file"),
                Opt::required("out"),
                Opt::choice("kind", &RUN_SEGMENT_KINDS),
            ],
            HELP_SEAL_RUN,
        ),
        "verify-run" => (
            vec![
                Opt::store("root"),
                Opt::required("file"),
                Opt::store("seal"),
                Opt::flag("allow-legacy"),
            ],
            HELP_VERIFY_RUN,
        ),
        "seal-manifest" => (
            vec![
                Opt::store("root"),
                Opt::required("glob"),
                Opt::required("out"),
                Opt::choice("kind", &RUN_SEGMENT_KINDS),
            ],
            HELP_SEAL_MANIFEST,
        ),
        _ => (
            vec![
                Opt::store("root"),
                Opt::required("manifest"),
                Opt::store("glob"),
            ],
            HELP_VERIFY_MANIFEST,
        ),
    };
    let prog = format!("integrity_seal.py {command}");
    let parsed = match parse(&argv[rest_start..], &opts, help, &prog) {
        ParseOutcome::Ok(p) => p,
        ParseOutcome::Help => return ExitCode::from(0),
        ParseOutcome::Error => return ExitCode::from(2),
    };
    extras.extend(parsed.extras.iter().cloned());
    if !extras.is_empty() {
        error_exit(
            HELP,
            "integrity_seal.py",
            &format!("unrecognized arguments: {}", extras.join(" ")),
        );
        return ExitCode::from(2);
    }
    let code = if matches!(command, "create" | "verify") {
        heavyweight_cli(command, &parsed)
    } else {
        run_seal_cli(command, &parsed)
    };
    ExitCode::from(code as u8)
}
