//! Port of tools/publish_corrections.py: manifest, secret/stale scans,
//! gates on a frozen stage, GitHub connector compare/push/readback, CI
//! poll, and the argparse CLI surface (help text at 80 columns, prefix
//! abbreviations, error wording and exit codes).

use crate::audit;
use crate::evidence;
use crate::hash::sha1_hex;
use crate::json::{self, Value};
use crate::re::Regex;
use crate::Contents;
use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub const OWNER: &str = "mohamed0007hmmsa-blip";
pub const REPO: &str = "mizan";
pub const BRANCH: &str = "main";
pub const GITHUB_CLI: &str = "/opt/hatch/bin/github";
pub const MAX_PUSH_BYTES: usize = 512 * 1024;
pub const MAX_PUSH_FILES: usize = 400;

const EXCLUDED_DIRS: [&str; 5] = [".git", ".olean-out", "__pycache__", "target", "target-tmp"];
const EXCLUDED_PREFIXES: [&str; 1] = ["tools/code-atlas/out/"];
const EXCLUDED_FILES: [&str; 1] = [".github/workflows/release.yml"];
const STALE_CLAIM_EXEMPT: [&str; 4] = [
    "crates/gates-b/src/bin/audit_claims.rs",
    "crates/mizan-publish-tools/src/audit.rs",
    "crates/mizan-publish-tools/src/publish.rs",
    "crates/mizan-publish-tools/tests/ported_publish_corrections.rs",
];

pub fn manifest_paths(source: &Path) -> Vec<String> {
    let mut paths = Vec::new();
    fn walk(dir: &Path, source: &Path, paths: &mut Vec<String>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        let mut dirs: Vec<PathBuf> = Vec::new();
        let mut files: Vec<PathBuf> = Vec::new();
        for entry in entries.flatten() {
            let path = entry.path();
            let ft = entry.file_type().ok();
            let is_dir = ft.map(|t| t.is_dir()).unwrap_or(false);
            if is_dir {
                let name = entry.file_name().to_string_lossy().into_owned();
                if !EXCLUDED_DIRS.contains(&name.as_str()) {
                    dirs.push(path);
                }
            } else {
                files.push(path);
            }
        }
        dirs.sort();
        files.sort();
        for d in &dirs {
            walk(d, source, paths);
        }
        for f in &files {
            let rel = f
                .strip_prefix(source)
                .unwrap_or(f)
                .to_string_lossy()
                .replace('\\', "/");
            let name = f
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned();
            if EXCLUDED_FILES.contains(&rel.as_str()) {
                continue;
            }
            if EXCLUDED_PREFIXES.iter().any(|p| rel.starts_with(p)) {
                continue;
            }
            if name.ends_with(".muse-github-snapshot-sync.json") {
                continue;
            }
            if name.contains(".muse-github-snapshot-sync.json.tmp-") {
                continue;
            }
            if name.ends_with(".pyc") || name.ends_with(".rs.bk") {
                continue;
            }
            paths.push(rel);
        }
    }
    walk(source, source, &mut paths);
    paths.sort();
    paths
}

pub fn git_blob_sha(data: &[u8]) -> String {
    let mut blob = format!("blob {}\0", data.len()).into_bytes();
    blob.extend_from_slice(data);
    sha1_hex(&blob)
}

/// Err(message) is a STOP failure (exit 2), like Python `fail()`.
pub fn read_manifest(source: &Path, paths: &[String]) -> Result<Contents, String> {
    let mut contents = Contents::new();
    for rel in paths {
        let data =
            std::fs::read(source.join(rel)).map_err(|e| format!("cannot read {rel}: {e}"))?;
        if std::str::from_utf8(&data).is_err() {
            return Err(format!("non-UTF-8 file in manifest: {rel}"));
        }
        contents.insert(rel.clone(), data);
    }
    Ok(contents)
}

fn secret_patterns() -> Vec<Regex> {
    vec![
        Regex::new(r"sk-[A-Za-z0-9]{20,}", false, false),
        Regex::new(r"ghp_[A-Za-z0-9]{20,}", false, false),
        Regex::new(r"github_pat_[A-Za-z0-9_]{20,}", false, false),
        Regex::new(r"AKIA[0-9A-Z]{16}", false, false),
        Regex::new(
            r"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----",
            false,
            false,
        ),
    ]
}

pub fn secret_scan(contents: &Contents) -> Vec<String> {
    let patterns = secret_patterns();
    let mut hits = Vec::new();
    for (rel, data) in contents {
        let text = String::from_utf8_lossy(data);
        if patterns.iter().any(|p| p.is_match(&text)) {
            hits.push(rel.clone());
        }
    }
    hits
}

fn stale_claim_patterns() -> Vec<(&'static str, Regex)> {
    vec![
        (
            "sole-external-crate",
            Regex::new(r"sole external crate", true, false),
        ),
        (
            "sole-external-dependency-ar",
            Regex::new("الاعتماد الخارجي الوحيد", false, false),
        ),
        (
            "proptest-version-as-requirement",
            Regex::new(r"proptest 1\.12\.0 \(MIT OR Apache-2\.0", true, false),
        ),
        (
            "cargo-lock-pinned-claim",
            Regex::new(
                r"(?:exact|resolved) version (?:# |//! )?pinned in (?:the )?(?:workspace )?`?Cargo\.lock",
                true,
                false,
            ),
        ),
        (
            "proptest-dual-licensed-wording",
            Regex::new(r"dual-licensed MIT OR Apache-2\.0", true, false),
        ),
    ]
}

pub fn stale_claim_scan(contents: &Contents) -> Vec<String> {
    let patterns = stale_claim_patterns();
    let mut hits = Vec::new();
    for (rel, data) in contents {
        if STALE_CLAIM_EXEMPT.contains(&rel.as_str()) {
            continue;
        }
        let text = String::from_utf8_lossy(data);
        let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
        for (name, pattern) in &patterns {
            if pattern.is_match(&flat) {
                hits.push(format!("{rel}: {name}"));
            }
        }
    }
    hits
}

pub fn compare(
    contents: &Contents,
    remote: &BTreeMap<String, String>,
) -> (Vec<String>, Vec<String>, Vec<String>) {
    let mut differing = Vec::new();
    let mut missing = Vec::new();
    for (rel, data) in contents {
        match remote.get(rel) {
            None => missing.push(rel.clone()),
            Some(sha) if *sha != git_blob_sha(data) => differing.push(rel.clone()),
            _ => {}
        }
    }
    let extra: Vec<String> = remote
        .keys()
        .filter(|rel| !contents.contains_key(*rel))
        .cloned()
        .collect();
    differing.sort();
    missing.sort();
    (differing, missing, extra)
}

pub fn chunk_push_paths(
    changed: &[String],
    contents: &Contents,
    max_bytes: usize,
    max_files: usize,
) -> Vec<Vec<String>> {
    let mut chunks: Vec<Vec<String>> = Vec::new();
    let mut chunk: Vec<String> = Vec::new();
    let mut chunk_bytes = 0usize;
    for rel in changed {
        let size = contents.get(rel).map(|d| d.len()).unwrap_or(0);
        if !chunk.is_empty() && (chunk_bytes + size > max_bytes || chunk.len() >= max_files) {
            chunks.push(std::mem::take(&mut chunk));
            chunk_bytes = 0;
        }
        chunk.push(rel.clone());
        chunk_bytes += size;
    }
    if !chunk.is_empty() {
        chunks.push(chunk);
    }
    chunks
}

fn which(name: &str, path_var: &str) -> Option<String> {
    for dir in path_var.split(':') {
        if dir.is_empty() {
            continue;
        }
        let cand = Path::new(dir).join(name);
        if cand.is_file() {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if let Ok(meta) = cand.metadata() {
                    if meta.permissions().mode() & 0o111 == 0 {
                        continue;
                    }
                }
            }
            return Some(cand.to_string_lossy().into_owned());
        }
    }
    None
}

fn gate_env() -> Vec<(String, String)> {
    let home = std::env::var("HOME").unwrap_or_default();
    let extra = [
        format!("{home}/workspace/.cargo/bin"),
        format!("{home}/.elan/bin"),
    ];
    let mut env: BTreeMap<String, String> = std::env::vars().collect();
    let old_path = env.get("PATH").cloned().unwrap_or_default();
    env.insert("PATH".into(), format!("{}:{}", extra.join(":"), old_path));
    env.entry("RUSTUP_HOME".into())
        .or_insert_with(|| format!("{home}/workspace/.rustup"));
    env.entry("CARGO_HOME".into())
        .or_insert_with(|| format!("{home}/workspace/.cargo"));
    env.insert("RUSTDOCFLAGS".into(), "-D warnings".into());
    env.into_iter().collect()
}

fn run_gate(cmd: &[String], cwd: &Path, env: &[(String, String)]) -> Result<(), String> {
    println!("+ {}", cmd.join(" "));
    let _ = std::io::stdout().flush();
    let status = Command::new(&cmd[0])
        .args(&cmd[1..])
        .current_dir(cwd)
        .env_clear()
        .envs(env.iter().cloned())
        .status();
    match status {
        Ok(s) if s.success() => Ok(()),
        Ok(s) => Err(format!(
            "gate failed ({}): {}",
            s.code()
                .map(|c| c.to_string())
                .unwrap_or_else(|| "-1".into()),
            cmd.join(" ")
        )),
        Err(e) => Err(format!(
            "gate failed ({}): {}",
            e.raw_os_error().unwrap_or(-1),
            cmd.join(" ")
        )),
    }
}

fn run_gates(stage: &Path) -> Result<(), String> {
    let env = gate_env();
    let path_var = env
        .iter()
        .find(|(k, _)| k == "PATH")
        .map(|(_, v)| v.clone())
        .unwrap_or_default();
    let cargo = which("cargo", &path_var).unwrap_or_else(|| "cargo".into());
    let c = |args: &[&str]| -> Vec<String> {
        std::iter::once(cargo.clone())
            .chain(args.iter().map(|s| s.to_string()))
            .collect()
    };
    run_gate(&c(&["fmt", "--check"]), stage, &env)?;
    run_gate(
        &c(&[
            "clippy",
            "--all-targets",
            "--locked",
            "--",
            "-D",
            "warnings",
        ]),
        stage,
        &env,
    )?;
    run_gate(&c(&["test", "--workspace", "--locked"]), stage, &env)?;
    run_gate(&c(&["doc", "--no-deps", "--locked"]), stage, &env)?;
    // All-Python gate scripts were converted/archived 2026-12-26;
    // the gates are the Rust bins below plus `cargo test
    // --workspace` above (ported_* integration tests, atlas_cli,
    // seal inline tests, runner-core tests).
    for (pkg, bin, extra) in [
        ("mizan-gates-a", "check_proof_map", &[][..]),
        ("mizan-gates-a", "check_organization", &[][..]),
        ("gates-b", "check_premise_registry", &[][..]),
        (
            "mizan-seal-incident",
            "incident_protocol",
            &["--check-registry"][..],
        ),
        ("gates-b", "audit_claims", &[][..]),
    ] {
        let mut args = vec![
            "run".to_string(),
            "--locked".to_string(),
            "-q".to_string(),
            "-p".to_string(),
            pkg.to_string(),
            "--bin".to_string(),
            bin.to_string(),
            "--".to_string(),
        ];
        args.extend(extra.iter().map(|s| s.to_string()));
        run_gate(
            &std::iter::once(cargo.clone())
                .chain(args)
                .collect::<Vec<_>>(),
            stage,
            &env,
        )?;
    }
    run_gate(
        &c(&["build", "--release", "--locked", "-p", "engine-cli"]),
        stage,
        &env,
    )?;
    run_gate(&["sh".into(), "lean/count.sh".into()], stage, &env)?;
    run_gate(&["sh".into(), "lean/build.sh".into()], stage, &env)?;
    run_gate(&c(&["build", "--all-targets", "--locked"]), stage, &env)?;
    Ok(())
}

fn connector_read(tool: &str, arguments: &Value) -> Result<Value, String> {
    let args_json = String::from_utf8_lossy(&json::canonical(arguments)).into_owned();
    let output = Command::new(GITHUB_CLI)
        .args([
            "call-read-tool",
            "--name",
            tool,
            "--arguments-json",
            &args_json,
        ])
        .output()
        .map_err(|e| format!("connector read {tool} failed: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "connector read {tool} failed: {}",
            stderr.trim().chars().take(500).collect::<String>()
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let payload = json::parse(&stdout)
        .map_err(|e| format!("connector read {tool} returned invalid JSON: {e}"))?;
    if !matches!(payload.get_last("ok"), Some(Value::Bool(true))) {
        return Err(format!(
            "connector read {tool} not ok: {}",
            stdout.chars().take(500).collect::<String>()
        ));
    }
    let texts: Vec<String> = payload
        .get_last("result")
        .and_then(|r| r.get_last("content"))
        .and_then(|c| c.as_arr())
        .map(|items| {
            items
                .iter()
                .filter(|item| item.get_last("type").and_then(|v| v.as_str()) == Some("text"))
                .filter_map(|item| {
                    item.get_last("text")
                        .and_then(|v| v.as_str())
                        .map(|s| s.to_string())
                })
                .collect()
        })
        .unwrap_or_default();
    if texts.is_empty() {
        return Err(format!("connector read {tool} returned no text"));
    }
    json::parse(&texts[0]).map_err(|e| format!("connector read {tool} returned invalid JSON: {e}"))
}

fn obj(pairs: Vec<(&str, Value)>) -> Value {
    Value::Obj(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}
fn s(v: &str) -> Value {
    Value::Str(v.to_string())
}

fn remote_head() -> Result<String, String> {
    let commits = connector_read(
        "list_commits",
        &obj(vec![
            ("owner", s(OWNER)),
            ("repo", s(REPO)),
            ("sha", s(BRANCH)),
            ("perPage", Value::RawNum("1".into(), true)),
        ]),
    )?;
    match commits
        .as_arr()
        .and_then(|a| a.first())
        .and_then(|c| c.get_last("sha"))
        .and_then(|v| v.as_str())
    {
        Some(sha) => Ok(sha.to_string()),
        None => Err("remote branch has no commits".into()),
    }
}

fn remote_tree(reference: &str) -> Result<BTreeMap<String, String>, String> {
    let mut tree = BTreeMap::new();
    let mut stack = vec![String::new()];
    while let Some(directory) = stack.pop() {
        let entries = connector_read(
            "get_file_contents",
            &obj(vec![
                ("owner", s(OWNER)),
                ("repo", s(REPO)),
                ("path", s(&directory)),
                ("ref", s(reference)),
            ]),
        )?;
        let entries = match entries.as_arr() {
            Some(e) => e.clone(),
            None => {
                return Err(format!(
                    "remote listing for {} is not a directory",
                    json::py_repr_str(&directory)
                ))
            }
        };
        for entry in &entries {
            let path = entry
                .get_last("path")
                .and_then(|v| v.as_str())
                .unwrap_or("");
            match entry.get_last("type").and_then(|v| v.as_str()) {
                Some("dir") => stack.push(path.to_string()),
                Some("file") => {
                    let sha = entry.get_last("sha").and_then(|v| v.as_str()).unwrap_or("");
                    tree.insert(path.to_string(), sha.to_string());
                }
                other => {
                    return Err(format!(
                        "unsupported remote entry {path}: {}",
                        other.unwrap_or("")
                    ))
                }
            }
        }
    }
    Ok(tree)
}

fn push_chunk(source: &Path, paths: &[String], message: &str) -> Result<String, String> {
    let tmp = std::env::temp_dir().join(format!("mizan-push-paths-{}", std::process::id()));
    let mut data = paths.join("\0").into_bytes();
    data.push(0);
    std::fs::write(&tmp, &data).map_err(|e| format!("push-files failed: {e}"))?;
    let output = Command::new(GITHUB_CLI)
        .args([
            "push-files",
            "--owner",
            OWNER,
            "--repo",
            REPO,
            "--branch",
            BRANCH,
            "--message",
            message,
            "--source-dir",
            &source.to_string_lossy(),
            "--paths-file",
            &tmp.to_string_lossy(),
        ])
        .output();
    let _ = std::fs::remove_file(&tmp);
    let output = output.map_err(|e| format!("push-files failed: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    println!("{}", stdout.trim());
    if !output.status.success() {
        eprint!("{}", String::from_utf8_lossy(&output.stderr).trim());
        eprintln!();
        return Err("push-files failed; sync record not advanced".into());
    }
    let sha_rx = Regex::new(r"\b[0-9a-f]{40}\b", false, false);
    match sha_rx.search(&stdout) {
        Some(m) => Ok(m.groups[0].clone().unwrap()),
        None => Err(
            "push result carried no confirmed commit SHA; reconcile remote state before retrying, sync record not advanced"
                .into(),
        ),
    }
}

fn append_sync_record(source: &Path, commit_sha: &str, paths: &[String]) -> Result<(), String> {
    let record = PathBuf::from(format!(
        "{}.muse-github-snapshot-sync.json",
        source.to_string_lossy()
    ));
    let mut entries: Vec<Value> = Vec::new();
    if record.exists() {
        let text = std::fs::read_to_string(&record).map_err(|e| e.to_string())?;
        if let Ok(Value::Arr(a)) = json::parse(&text) {
            entries = a;
        }
    }
    entries.push(obj(vec![
        ("owner", s(OWNER)),
        ("repo", s(REPO)),
        ("branch", s(BRANCH)),
        ("source_dir", s(&source.to_string_lossy())),
        ("commit_sha", s(commit_sha)),
        ("paths", Value::Arr(paths.iter().map(|p| s(p)).collect())),
    ]));
    let tmp = PathBuf::from(format!(
        "{}.tmp-{}",
        record.to_string_lossy(),
        std::process::id()
    ));
    std::fs::write(&tmp, json::dumps_indent1(&Value::Arr(entries))).map_err(|e| e.to_string())?;
    std::fs::rename(&tmp, &record).map_err(|e| e.to_string())
}

fn check_ci(commit_sha: &str, timeout_s: u64) -> Result<String, String> {
    // Python uses urllib against the public Actions API; std Rust has
    // no TLS, so this shells to curl (documented delta in REPORT.md).
    let url =
        format!("https://api.github.com/repos/{OWNER}/{REPO}/actions/runs?head_sha={commit_sha}");
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(timeout_s);
    loop {
        let output = Command::new("curl")
            .args(["-s", "-H", "Accept: application/vnd.github+json", &url])
            .stdin(Stdio::null())
            .output()
            .map_err(|e| format!("CI check failed: {e}"))?;
        let payload = json::parse(&String::from_utf8_lossy(&output.stdout))
            .map_err(|e| format!("CI check returned invalid JSON: {e}"))?;
        let runs = payload
            .get_last("workflow_runs")
            .and_then(|v| v.as_arr())
            .cloned()
            .unwrap_or_default();
        let state;
        if let Some(run0) = runs.first() {
            let number = run0
                .get_last("run_number")
                .map(|v| match v {
                    Value::RawNum(raw, _) => raw.clone(),
                    other => json::py_repr(other),
                })
                .unwrap_or_default();
            if run0.get_last("status").and_then(|v| v.as_str()) == Some("completed") {
                let conclusion = run0
                    .get_last("conclusion")
                    .and_then(|v| v.as_str())
                    .unwrap_or("None");
                return Ok(format!("run #{number}: {conclusion}"));
            }
            state = format!(
                "run #{number}: {}",
                run0.get_last("status")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
            );
        } else {
            state = "no run yet".to_string();
        }
        if std::time::Instant::now() >= deadline {
            return Ok(format!("pending after {timeout_s}s ({state})"));
        }
        println!("CI {state}; waiting");
        let _ = std::io::stdout().flush();
        std::thread::sleep(std::time::Duration::from_secs(30));
    }
}

pub struct Args {
    pub source: String,
    pub message: String,
    pub evidence: Option<String>,
    pub check_only: bool,
    pub skip_gates: bool,
    pub full: bool,
    pub check_ci: bool,
    pub no_check_ci: bool,
}

pub const HELP: &str = include_str!("help.txt");
const USAGE: &str = "usage: publish_corrections.py [-h] [--source SOURCE] [--message MESSAGE]\n                              [--evidence EVIDENCE] [--check-only]\n                              [--skip-gates] [--full] [--check-ci]\n                              [--no-check-ci]";

fn argparse_error(message: &str) -> i32 {
    eprintln!("{USAGE}");
    eprintln!("publish_corrections.py: error: {message}");
    2
}

/// Returns Ok(args), or Err(exit_code) after printing help/error.
pub fn parse_args(argv: &[String], default_source: &str) -> Result<Args, i32> {
    let mut args = Args {
        source: default_source.to_string(),
        message: "Publish verified corrections".into(),
        evidence: None,
        check_only: false,
        skip_gates: false,
        full: false,
        check_ci: false,
        no_check_ci: false,
    };
    // (long name, takes value)
    let options: [(&str, bool); 8] = [
        ("--source", true),
        ("--message", true),
        ("--evidence", true),
        ("--check-only", false),
        ("--skip-gates", false),
        ("--full", false),
        ("--check-ci", false),
        ("--no-check-ci", false),
    ];
    let mut i = 0;
    let mut positional_only = false;
    let mut unrecognized: Vec<String> = Vec::new();
    while i < argv.len() {
        let arg = &argv[i];
        i += 1;
        if positional_only || !arg.starts_with('-') || arg == "-" {
            unrecognized.push(arg.clone());
            continue;
        }
        if arg == "--" {
            positional_only = true;
            continue;
        }
        if arg == "-h" || arg == "--help" {
            print!("{HELP}");
            return Err(0);
        }
        if !arg.starts_with("--") {
            // argparse: combined short options; only -h exists.
            if arg[1..].chars().all(|c| c == 'h') && arg.len() > 1 {
                print!("{HELP}");
                return Err(0);
            }
            unrecognized.push(arg.clone());
            continue;
        }
        let (name, inline_value) = match arg.split_once('=') {
            Some((n, v)) => (n.to_string(), Some(v.to_string())),
            None => (arg.clone(), None),
        };
        let exact = options.iter().find(|(n, _)| *n == name);
        let matched = match exact {
            Some(o) => Some(*o),
            None => {
                let candidates: Vec<(&str, bool)> = options
                    .iter()
                    .filter(|(n, _)| n.starts_with(&name))
                    .copied()
                    .collect();
                match candidates.len() {
                    1 => Some(candidates[0]),
                    0 => None,
                    _ => {
                        return Err(argparse_error(&format!(
                            "ambiguous option: {name} could match {}",
                            candidates
                                .iter()
                                .map(|(n, _)| *n)
                                .collect::<Vec<_>>()
                                .join(", ")
                        )));
                    }
                }
            }
        };
        let Some((opt_name, takes_value)) = matched else {
            unrecognized.push(arg.clone());
            continue;
        };
        if takes_value {
            let value = match inline_value {
                Some(v) => v,
                None => {
                    if i >= argv.len() {
                        return Err(argparse_error(&format!(
                            "argument {opt_name}: expected one argument"
                        )));
                    }
                    let v = argv[i].clone();
                    i += 1;
                    v
                }
            };
            match opt_name {
                "--source" => args.source = value,
                "--message" => args.message = value,
                "--evidence" => args.evidence = Some(value),
                _ => unreachable!(),
            }
        } else {
            if let Some(v) = inline_value {
                return Err(argparse_error(&format!(
                    "argument {opt_name}: ignored explicit argument '{v}'"
                )));
            }
            match opt_name {
                "--check-only" => args.check_only = true,
                "--skip-gates" => args.skip_gates = true,
                "--full" => args.full = true,
                "--check-ci" => args.check_ci = true,
                "--no-check-ci" => args.no_check_ci = true,
                _ => unreachable!(),
            }
        }
    }
    if !unrecognized.is_empty() {
        return Err(argparse_error(&format!(
            "unrecognized arguments: {}",
            unrecognized.join(" ")
        )));
    }
    Ok(args)
}

fn fail(message: &str) -> i32 {
    eprintln!("publish_corrections: STOP: {message}");
    2
}

pub fn main(argv: &[String], default_source: &str) -> i32 {
    let args = match parse_args(argv, default_source) {
        Ok(a) => a,
        Err(code) => return code,
    };
    if args.skip_gates {
        return fail(
            "--skip-gates is not allowed: only proven/tested improvements upload automatically, by the Lean 4 ruler",
        );
    }
    if args.no_check_ci && !args.check_only {
        return fail("--no-check-ci is not allowed when publishing");
    }
    if args.evidence.is_none() && !args.check_only {
        return fail(
            "--evidence is required to publish: name the proven/tested basis and label every assumption",
        );
    }
    let source = match std::fs::canonicalize(&args.source) {
        Ok(p) => p,
        Err(_) => {
            // Path.resolve() in Python does not require existence.
            let p = PathBuf::from(&args.source);
            if p.is_absolute() {
                p
            } else {
                std::env::current_dir().unwrap_or_default().join(p)
            }
        }
    };
    let lock = PathBuf::from(format!("{}.publish.lock", source.to_string_lossy()));
    match std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&lock)
    {
        Ok(mut f) => {
            let _ = write!(f, "{}", std::process::id());
        }
        Err(_) => {
            return fail(&format!(
                "another publish run holds {}; refusing to race it",
                lock.to_string_lossy()
            ));
        }
    }
    let mut stage_dir: Option<PathBuf> = None;
    let result = run_publish(&args, &source, &mut stage_dir);
    if let Some(stage) = stage_dir {
        let _ = std::fs::remove_dir_all(stage);
    }
    let _ = std::fs::remove_file(&lock);
    match result {
        Ok(code) => code,
        Err(message) => fail(&message),
    }
}

fn run_publish(args: &Args, source: &Path, stage_dir: &mut Option<PathBuf>) -> Result<i32, String> {
    let paths = manifest_paths(source);
    let contents = read_manifest(source, &paths)?;
    let total: usize = contents.values().map(|d| d.len()).sum();
    println!("manifest: {} files, {total} bytes", paths.len());
    println!(
        "deliberate exclusions: {} + dirs {} + prefixes {}",
        json::py_repr_str_list(
            &EXCLUDED_FILES
                .iter()
                .map(|s| s.to_string())
                .collect::<Vec<_>>()
        ),
        json::py_repr_str_list(&{
            let mut d: Vec<String> = EXCLUDED_DIRS.iter().map(|s| s.to_string()).collect();
            d.sort();
            d
        }),
        json::py_repr_str_list(
            &EXCLUDED_PREFIXES
                .iter()
                .map(|s| s.to_string())
                .collect::<Vec<_>>()
        )
    );
    let hits = secret_scan(&contents);
    if !hits.is_empty() {
        return Err(format!(
            "secret-pattern hits, resolve before publishing: {}",
            json::py_repr_str_list(&hits)
        ));
    }
    let stale_hits = stale_claim_scan(&contents);
    if !stale_hits.is_empty() {
        return Err(format!(
            "stale-claim hits, resolve before publishing: {}",
            json::py_repr_str_list(&stale_hits)
        ));
    }
    let audit_report = audit::audit(&contents);
    println!(
        "claim audit: {} files, {} lines, {} historical notes, {} blocking",
        audit_report.files_scanned,
        audit_report.lines_scanned,
        audit_report.historical_notes.len(),
        audit_report.blocking.len()
    );
    if !audit_report.blocking.is_empty() {
        return Err(format!(
            "claim-audit blocking contradictions: {}",
            audit_report
                .blocking
                .iter()
                .take(20)
                .cloned()
                .collect::<Vec<_>>()
                .join("; ")
        ));
    }
    let license_text = contents
        .get("LICENSE")
        .map(|d| String::from_utf8_lossy(d).into_owned())
        .unwrap_or_default();
    if !license_text.contains("Apache License") {
        return Err("LICENSE does not state the Apache License".into());
    }

    let mut evidence_summary: Option<evidence::Summary> = None;
    if let Some(evidence_rel) = &args.evidence {
        let summary = evidence::load_evidence(evidence_rel, &contents)
            .map_err(|e| format!("evidence gate: {e}"))?;
        println!(
            "evidence gate: {} claims, basis {}, {} labelled assumptions",
            summary.claims,
            json::py_repr_str_list(&summary.basis_claim_ids),
            summary.assumptions
        );
        evidence_summary = Some(summary);
    } else {
        println!("evidence gate: no packet supplied; check-only, not publishable");
    }

    let frozen: BTreeMap<String, String> = contents
        .iter()
        .map(|(rel, data)| (rel.clone(), git_blob_sha(data)))
        .collect();
    let parent = source
        .parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("/"));
    let stage = parent.join(format!(
        ".mizan-publish-stage-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    std::fs::create_dir_all(&stage).map_err(|e| e.to_string())?;
    *stage_dir = Some(stage.clone());
    for (rel, data) in &contents {
        let target = stage.join(rel);
        if let Some(dir) = target.parent() {
            std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        }
        std::fs::write(&target, data).map_err(|e| e.to_string())?;
    }
    if let Ok(shared_target) = std::env::var("CARGO_TARGET_DIR") {
        if !shared_target.is_empty() {
            let resolved = std::fs::canonicalize(&shared_target)
                .unwrap_or_else(|_| PathBuf::from(&shared_target));
            #[cfg(unix)]
            let _ = std::os::unix::fs::symlink(&resolved, stage.join("target"));
        }
    }
    run_gates(&stage)?;
    let live = read_manifest(source, &manifest_paths(source))?;
    let live_hashes: BTreeMap<String, String> = live
        .iter()
        .map(|(rel, data)| (rel.clone(), git_blob_sha(data)))
        .collect();
    if live_hashes != frozen {
        return Err("live tree changed while gates ran; rerun to refreeze".into());
    }

    let head = remote_head()?;
    println!("remote head: {head}");
    let (differing, missing, extra) = compare(&contents, &remote_tree(&head)?);
    let matched = contents.len() - differing.len() - missing.len();
    println!(
        "remote compare: matched {matched}/{}, differing {}, missing {}, extra {}",
        contents.len(),
        differing.len(),
        missing.len(),
        extra.len()
    );
    for rel in differing.iter().chain(missing.iter()) {
        println!("  to publish: {rel}");
    }
    for rel in &extra {
        println!("  extra remotely (snapshot push cannot delete): {rel}");
    }
    if !extra.is_empty() {
        return Err("remote has files outside the manifest; reconcile explicitly".into());
    }
    let mut changed = differing.clone();
    changed.extend(missing.clone());
    if let Some(summary) = &evidence_summary {
        evidence::validate_changed_coverage(
            summary,
            &changed,
            args.evidence.as_deref().unwrap_or(""),
        )
        .map_err(|e| format!("evidence gate: {e}"))?;
        println!(
            "evidence gate: packet covers all {} changed files",
            changed.len()
        );
    }
    if args.check_only {
        println!("check-only: nothing pushed");
        return Ok(0);
    }
    if changed.is_empty() {
        println!("already identical to remote; nothing to publish");
        return Ok(0);
    }
    if remote_head()? != head {
        return Err("remote head moved during checks; rerun to reconcile".into());
    }
    let live = read_manifest(source, &manifest_paths(source))?;
    let live_hashes: BTreeMap<String, String> = live
        .iter()
        .map(|(rel, data)| (rel.clone(), git_blob_sha(data)))
        .collect();
    if live_hashes != frozen {
        return Err("live tree changed after gates; rerun to refreeze".into());
    }

    let chunks = chunk_push_paths(&changed, &contents, MAX_PUSH_BYTES, MAX_PUSH_FILES);
    let mut last_sha = head.clone();
    for (index, chunk) in chunks.iter().enumerate() {
        let message = if chunks.len() > 1 {
            format!("{} ({}/{})", args.message, index + 1, chunks.len())
        } else {
            args.message.clone()
        };
        last_sha = push_chunk(&stage, chunk, &message)?;
        append_sync_record(source, &last_sha, chunk)?;
        println!(
            "pushed chunk {}/{}: {} files -> {last_sha}",
            index + 1,
            chunks.len(),
            chunk.len()
        );
    }
    let (differing, missing, extra) = compare(&contents, &remote_tree(&last_sha)?);
    let matched = contents.len() - differing.len() - missing.len();
    println!(
        "readback: matched {matched}/{}, differing {}, missing {}, extra {}",
        contents.len(),
        differing.len(),
        missing.len(),
        extra.len()
    );
    if !differing.is_empty() || !missing.is_empty() || !extra.is_empty() {
        return Err("readback is not exact; do not claim a matching upload".into());
    }
    let ci_verdict = check_ci(&last_sha, 1800)?;
    println!("CI: {ci_verdict}");
    if !ci_verdict.ends_with(": success") {
        return Err(format!(
            "CI for exact pushed commit {last_sha} is {ci_verdict}; upload is not claimed successful"
        ));
    }
    println!(
        "published exactly: {matched}/{} at {last_sha}",
        contents.len()
    );
    Ok(0)
}
