//! Conversion of tools/code-atlas/reproduce_atlas.py (173 lines).

use crate::json::{parse, Value};
use crate::sha256::sha256_hex;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const BUNDLE_FILES: [&str; 8] = [
    "crates/mizan-atlas-tools/src/bin/code_atlas.rs",
    "crates/mizan-atlas-tools/tests/atlas_cli.rs",
    "crates/gates-b/src/bin/check_premise_registry.rs",
    "tools/code-atlas/CodeAtlasProofs.lean",
    "tools/code-atlas/AtlasCriteriaProofs.lean",
    "tools/code-atlas/ATLAS_QUALIFICATION.md",
    "tools/code-atlas/REPRODUCE.md",
    "crates/mizan-small-tools/src/reproduce_atlas.rs",
];
pub const LEAN_FILES: [&str; 2] = [
    "tools/code-atlas/AtlasCriteriaProofs.lean",
    "tools/code-atlas/CodeAtlasProofs.lean",
];

pub fn sha256_file(path: &Path) -> Result<String, String> {
    std::fs::read(path)
        .map(|b| sha256_hex(&b))
        .map_err(|e| format!("{}: {}", path.display(), e))
}

pub fn write_manifest(root: &Path, out: &Path) -> Result<Value, String> {
    let mut manifest = Value::Obj(Vec::new());
    for rel in BUNDLE_FILES {
        manifest.set(rel, Value::Str(sha256_file(&root.join(rel))?));
    }
    std::fs::write(
        out,
        manifest.dumps_flavor(Some(1), true, true, crate::json::Flavor::SmallTools) + "\n",
    )
    .map_err(|e| format!("{}: {}", out.display(), e))?;
    Ok(manifest)
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64
        && s.chars()
            .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
}

pub fn verify_manifest(root: &Path, manifest_path: &Path) -> Value {
    let manifest = match std::fs::read_to_string(manifest_path) {
        Ok(text) => match parse(&text) {
            Ok(v) => v,
            Err(e) => {
                return crate::json::obj(vec![
                    ("ok", Value::Bool(false)),
                    ("error", Value::Str(format!("manifest unreadable: {}", e))),
                    ("files", Value::Obj(Vec::new())),
                ])
            }
        },
        Err(e) => {
            // Mimic Python OSError str for the common missing-file case.
            let msg = if e.kind() == std::io::ErrorKind::NotFound {
                format!(
                    "[Errno 2] No such file or directory: '{}'",
                    manifest_path.display()
                )
            } else {
                e.to_string()
            };
            return crate::json::obj(vec![
                ("ok", Value::Bool(false)),
                ("error", Value::Str(format!("manifest unreadable: {}", msg))),
                ("files", Value::Obj(Vec::new())),
            ]);
        }
    };
    let entries = match manifest.as_obj() {
        Some(m) if !m.is_empty() => m.clone(),
        _ => {
            return crate::json::obj(vec![
                ("ok", Value::Bool(false)),
                (
                    "error",
                    Value::Str("manifest is not a non-empty object".into()),
                ),
                ("files", Value::Obj(Vec::new())),
            ])
        }
    };
    let mut sorted = entries.clone();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    let mut files = Value::Obj(Vec::new());
    for (rel, want) in &sorted {
        let path = root.join(rel);
        let verdict = match want.as_str() {
            Some(w) if is_hex64(w) => {
                if !path.is_file() {
                    "missing"
                } else if sha256_file(&path).unwrap_or_default() != w {
                    "mismatch"
                } else {
                    "ok"
                }
            }
            _ => "malformed_hash",
        };
        files.set(rel, Value::Str(verdict.into()));
    }
    let missing_entries: Vec<Value> = BUNDLE_FILES
        .iter()
        .filter(|rel| manifest.get(rel).is_none())
        .map(|rel| Value::Str(rel.to_string()))
        .collect();
    let verified = files
        .as_obj()
        .unwrap()
        .iter()
        .filter(|(_, v)| v.as_str() == Some("ok"))
        .count();
    let ok = files
        .as_obj()
        .unwrap()
        .iter()
        .all(|(_, v)| v.as_str() == Some("ok"))
        && missing_entries.is_empty();
    crate::json::obj(vec![
        ("ok", Value::Bool(ok)),
        ("files", files),
        ("missing_entries", Value::Arr(missing_entries)),
        ("verified", Value::int(verified as i64)),
        ("total", Value::int(entries.len() as i64)),
    ])
}

pub fn find_lean() -> Option<String> {
    if let Ok(path) = std::env::var("PATH") {
        for dir in path.split(':') {
            let cand = Path::new(dir).join("lean");
            if cand.is_file() {
                return Some(cand.display().to_string());
            }
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let cand =
            PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean");
        if cand.is_file() {
            return Some(cand.display().to_string());
        }
    }
    None
}

/// Run with timeout (Python subprocess timeout=900); returns
/// (exit_code, stdout+stderr). Timeout kills and reports -1
/// (Python raises TimeoutExpired -- declared divergence).
fn run_capture(cmd: &mut Command, timeout_secs: u64) -> (i32, String) {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => return (-1, e.to_string()),
    };
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let out = child.wait_with_output().unwrap();
                let mut text = String::from_utf8_lossy(&out.stdout).into_owned();
                text.push_str(&String::from_utf8_lossy(&out.stderr));
                return (status.code().unwrap_or(-1), text);
            }
            Ok(None) => {
                if start.elapsed() > Duration::from_secs(timeout_secs) {
                    let _ = child.kill();
                    return (-1, "timeout".into());
                }
                std::thread::sleep(Duration::from_millis(50));
            }
            Err(e) => return (-1, e.to_string()),
        }
    }
}

pub fn run(root: &Path, manifest_path: Option<&Path>, skip_lean: bool) -> Value {
    let mut report = crate::json::obj(vec![
        (
            "bundle_files",
            Value::Arr(
                BUNDLE_FILES
                    .iter()
                    .map(|s| Value::Str(s.to_string()))
                    .collect(),
            ),
        ),
        ("external", Value::Null),
        (
            "note",
            Value::Str(
                "runner cannot certify its own externality; the reporting party declares it".into(),
            ),
        ),
    ]);
    let mut ok = true;
    if let Some(mp) = manifest_path {
        let m = verify_manifest(root, mp);
        ok = ok && m.get("ok").map(|v| v.truthy()).unwrap_or(false);
        report.set("manifest", m);
    }
    // Clean-environment CLI regression tests: temp HOME and temp
    // target dir; the Rust atlas_cli integration tests replace the
    // archived Python test_code_atlas.py suite (2026-12-26).
    let home = std::env::temp_dir().join(format!("mizan-atlas-home-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&home);
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let orig_home = std::env::var("HOME").unwrap_or_default();
    let mut cmd = Command::new(&cargo);
    cmd.arg("test")
        .arg("--locked")
        .arg("--offline")
        .arg("-p")
        .arg("mizan-atlas-tools")
        .arg("--test")
        .arg("atlas_cli")
        .current_dir(root)
        .env_clear()
        .env("PATH", std::env::var("PATH").unwrap_or_default())
        .env("HOME", &home)
        .env("CARGO_TARGET_DIR", home.join("target"));
    if !orig_home.is_empty() {
        cmd.env("RUSTUP_HOME", format!("{orig_home}/.rustup"))
            .env("CARGO_HOME", format!("{orig_home}/.cargo"));
    }
    let (exit, text) = run_capture(&mut cmd, 900);
    let _ = std::fs::remove_dir_all(&home);
    let ran = text
        .lines()
        .filter_map(|ln| {
            let rest = ln.strip_prefix("test result: ok. ")?;
            let n: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
            n.parse::<i64>().ok()
        })
        .sum::<i64>();
    let tests_ok = exit == 0 && ran > 0;
    report.set(
        "tests",
        crate::json::obj(vec![
            ("ran", Value::int(ran)),
            ("ok", Value::Bool(tests_ok)),
            ("exit", Value::int(exit as i64)),
        ]),
    );
    ok = ok && tests_ok;
    if skip_lean {
        report.set(
            "lean",
            crate::json::obj(vec![
                ("skipped", Value::Bool(true)),
                ("ok", Value::Bool(false)),
                ("note", Value::Str("declared skip; incomplete".into())),
            ]),
        );
        ok = false;
    } else {
        match find_lean() {
            None => {
                report.set(
                    "lean",
                    crate::json::obj(vec![
                        ("ok", Value::Bool(false)),
                        (
                            "error",
                            Value::Str("lean toolchain not found; incomplete, not a pass".into()),
                        ),
                    ]),
                );
                ok = false;
            }
            Some(lean) => {
                let mut lean_obj = Value::Obj(Vec::new());
                for rel in LEAN_FILES {
                    let mut cmd = Command::new(&lean);
                    cmd.arg(root.join(rel));
                    let (exit, out) = run_capture(&mut cmd, 900);
                    let axiom_prints = out.matches("axioms").count() as i64;
                    let sorry = out.matches("sorryAx").count() as i64;
                    let entry_ok = exit == 0 && sorry == 0 && axiom_prints > 0;
                    lean_obj.set(
                        rel,
                        crate::json::obj(vec![
                            ("exit", Value::int(exit as i64)),
                            ("axiom_prints", Value::int(axiom_prints)),
                            ("sorryAx", Value::int(sorry)),
                            ("ok", Value::Bool(entry_ok)),
                        ]),
                    );
                    ok = ok && entry_ok;
                }
                report.set("lean", lean_obj);
            }
        }
    }
    report.set("ok", Value::Bool(ok));
    report
}
