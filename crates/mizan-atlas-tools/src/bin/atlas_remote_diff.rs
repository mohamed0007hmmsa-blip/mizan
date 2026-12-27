//! Rust conversion of tools/atlas_remote_diff.py (547 lines).
//! Declared extensions/differences (see REPORT.md):
//!  * `--atlas-json PATH` (extra): impact graph from a saved atlas
//!    JSON instead of code_atlas.build_cached (the graph builder is
//!    the unconverted part of code_atlas.py). Without it and without
//!    --no-impact, a cached atlas under
//!    `<root>/tools`/code-atlas/out/ is used if present; otherwise a
//!    loud STOP error instead of building the graph.
//!  * MIZAN_GITHUB_CLI env overrides the connector CLI path
//!    (default /opt/hatch/bin/github, as in publish_corrections.py).

use mizan_atlas_tools::argparse::{parse, Kind, Spec};
use mizan_atlas_tools::hash::{git_blob_sha, sha256_hex};
use mizan_atlas_tools::json::{dumps, obj, parse as json_parse, s, DumpsOpts, Value};
use mizan_atlas_tools::py;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

const SCHEMA: &str = "mizan-atlas-remote-diff/v1";
const REMOTE_SCHEMA: &str = "mizan-atlas-remote-manifest/v1";

const USAGE: &str = "usage: atlas_remote_diff.py [-h] [--root ROOT]
                            [--remote-manifest REMOTE_MANIFEST]
                            [--fetch-remote] [--owner OWNER] [--repo REPO]
                            [--branch BRANCH]
                            [--write-remote-manifest WRITE_REMOTE_MANIFEST]
                            [--depth DEPTH] [--no-impact] [--config CONFIG]
                            [--scip SCIP] [--require-match]";

const HELP: &str = "usage: atlas_remote_diff.py [-h] [--root ROOT]
                            [--remote-manifest REMOTE_MANIFEST]
                            [--fetch-remote] [--owner OWNER] [--repo REPO]
                            [--branch BRANCH]
                            [--write-remote-manifest WRITE_REMOTE_MANIFEST]
                            [--depth DEPTH] [--no-impact] [--config CONFIG]
                            [--scip SCIP] [--require-match]

Atlas local-vs-remote manifest diff with impact/proof-card reachability

options:
  -h, --help            show this help message and exit
  --root ROOT           local publishable tree root
  --remote-manifest REMOTE_MANIFEST
                        saved remote manifest JSON
  --fetch-remote        read the whole remote tree through the GitHub
                        connector now
  --owner OWNER
  --repo REPO
  --branch BRANCH
  --write-remote-manifest WRITE_REMOTE_MANIFEST
                        with --fetch-remote, save the readback manifest here
                        for later diffs
  --depth DEPTH
  --no-impact           manifest diff only; do not build the atlas graph
  --config CONFIG       code-atlas.toml path
  --scip SCIP           rust-analyzer SCIP index
  --require-match       exit 1 unless verified match (gate)";

const SPEC: Spec = Spec {
    prog: "atlas_remote_diff.py",
    usage: USAGE,
    help: HELP,
    opts: &[
        ("root", Kind::Str),
        ("remote-manifest", Kind::Str),
        ("fetch-remote", Kind::Flag),
        ("owner", Kind::Str),
        ("repo", Kind::Str),
        ("branch", Kind::Str),
        ("write-remote-manifest", Kind::Str),
        ("depth", Kind::Int),
        ("no-impact", Kind::Flag),
        ("config", Kind::Str),
        ("scip", Kind::Str),
        ("require-match", Kind::Flag),
        ("atlas-json", Kind::Str), // declared extension
    ],
};

struct DiffError(String);

fn de<T>(msg: String) -> Result<T, DiffError> {
    Err(DiffError(msg))
}

fn exclusion_reason(rel: &str) -> Option<&'static str> {
    if rel == ".github/workflows/release.yml" {
        return Some("deliberate exclusion (connector cannot write it)");
    }
    if rel.starts_with("tools/code-atlas/out/") {
        return Some("generated atlas output");
    }
    let name = rel.rsplit('/').next().unwrap_or(rel);
    if name.ends_with(".muse-github-snapshot-sync.json")
        || name.contains(".muse-github-snapshot-sync.json.tmp-")
    {
        return Some("connector sync record");
    }
    if name.ends_with(".pyc") || name.ends_with(".rs.bk") {
        return Some("build/editor residue");
    }
    None
}

const EXCLUDED_DIRS: &[&str] = &["target", "target-tmp", "__pycache__", ".olean-out", ".git"];

struct LocalManifest {
    files: BTreeMap<String, Value>, // rel -> {sha256, git_blob_sha, bytes}
    excluded: Vec<Value>,
}

fn local_manifest(root: &Path) -> Result<LocalManifest, DiffError> {
    if !root.is_dir() {
        return de(format!(
            "local root is not a directory: {}",
            root.to_string_lossy()
        ));
    }
    let mut files = BTreeMap::new();
    let mut excluded: Vec<(String, Value)> = Vec::new();
    walk(root, root, &mut files, &mut excluded)?;
    excluded.sort_by(|a, b| a.0.cmp(&b.0)); // stable, like Python sorted
    Ok(LocalManifest {
        files,
        excluded: excluded.into_iter().map(|(_, v)| v).collect(),
    })
}

fn walk(
    root: &Path,
    dir: &Path,
    files: &mut BTreeMap<String, Value>,
    excluded: &mut Vec<(String, Value)>,
) -> Result<(), DiffError> {
    // os.walk: errors listing a directory are ignored (onerror=None),
    // except the root existence was checked by the caller.
    let entries: Vec<(String, PathBuf, bool, bool)> = match std::fs::read_dir(dir) {
        Ok(rd) => {
            let mut v: Vec<_> = rd
                .flatten()
                .map(|e| {
                    let ft = e.file_type().ok();
                    (
                        e.file_name().to_string_lossy().into_owned(),
                        e.path(),
                        ft.map(|t| t.is_dir()).unwrap_or(false),
                        ft.map(|t| t.is_symlink()).unwrap_or(false),
                    )
                })
                .collect();
            v.sort_by(|a, b| a.0.cmp(&b.0));
            v
        }
        Err(_) => return Ok(()),
    };
    // os.walk classifies by is_dir() following symlinks: a symlink to
    // a directory is a dirname; symlink to file / broken is filename.
    let mut dirnames: Vec<&(String, PathBuf, bool, bool)> = Vec::new();
    let mut filenames: Vec<&(String, PathBuf, bool, bool)> = Vec::new();
    for e in &entries {
        if e.1.is_dir() {
            dirnames.push(e);
        } else {
            filenames.push(e);
        }
    }
    let mut kept: Vec<PathBuf> = Vec::new();
    for (name, full, _is_dir, is_symlink) in &dirnames {
        let rel = rel_posix(root, full);
        if *is_symlink {
            return de(format!("symlinked directory in tree: {rel}"));
        }
        if EXCLUDED_DIRS.contains(&name.as_str()) {
            let p = format!("{rel}/");
            excluded.push((
                p.clone(),
                obj(vec![("path", s(&p)), ("reason", s("excluded directory"))]),
            ));
        } else {
            kept.push(full.clone());
        }
    }
    for (_name, full, _is_dir, is_symlink) in &filenames {
        let rel = rel_posix(root, full);
        if *is_symlink {
            return de(format!("symlinked file in tree: {rel}"));
        }
        if let Some(reason) = exclusion_reason(&rel) {
            excluded.push((
                rel.clone(),
                obj(vec![("path", s(&rel)), ("reason", s(reason))]),
            ));
            continue;
        }
        let data = std::fs::read(full)
            .map_err(|e| DiffError(py::os_error(&e, Some(&full.to_string_lossy()))))?;
        files.insert(
            rel,
            obj(vec![
                ("sha256", s(&sha256_hex(&data))),
                ("git_blob_sha", s(&git_blob_sha(&data))),
                ("bytes", Value::Int(data.len() as i64)),
            ]),
        );
    }
    for sub in kept {
        walk(root, &sub, files, excluded)?;
    }
    Ok(())
}

fn rel_posix(root: &Path, full: &Path) -> String {
    full.strip_prefix(root)
        .map(|r| r.to_string_lossy().replace('\\', "/"))
        .unwrap_or_else(|_| full.to_string_lossy().into_owned())
}

fn is_hex(s: &str, n: usize) -> bool {
    s.len() == n
        && s.chars()
            .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
}

fn check_rel_path(rel: &str) -> Result<(), DiffError> {
    if rel.is_empty() || rel.starts_with('/') || rel.contains('\\') || rel.contains('\0') {
        return de(format!("bad remote path: {}", py::repr_str(rel)));
    }
    if rel.split('/').any(|p| matches!(p, "" | "." | "..")) {
        return de(format!("bad remote path: {}", py::repr_str(rel)));
    }
    Ok(())
}

struct Remote {
    files: BTreeMap<String, Value>,
    claim_level: String,
    evidence_reasons: Vec<String>,
    owner: Value,
    repo: Value,
    branch: Value,
    commit_sha: Value,
    read_at: Value,
    source: Value,
}

fn validate_remote_manifest(doc: &Value) -> Result<Remote, DiffError> {
    let doc_obj = match doc {
        Value::Obj(_) => doc,
        _ => return de("remote manifest is not a JSON object".into()),
    };
    let raw_files = match doc_obj.get("files") {
        Some(Value::Obj(pairs)) => pairs.clone(),
        _ => return de("remote manifest has no 'files' object".into()),
    };
    let mut files = BTreeMap::new();
    for (rel, entry) in &raw_files {
        check_rel_path(rel)?;
        let entry_obj;
        let entry_ref = match entry {
            Value::Str(blob) => {
                entry_obj = obj(vec![("git_blob_sha", s(blob))]);
                &entry_obj
            }
            Value::Obj(_) => entry,
            _ => {
                return de(format!(
                    "remote entry for {} is not an object",
                    py::repr_str(rel)
                ))
            }
        };
        let blob = entry_ref.get("git_blob_sha");
        let blob_str = match blob {
            Some(Value::Str(b)) if is_hex(b, 40) => b.clone(),
            _ => {
                return de(format!(
                    "remote entry for {}: git_blob_sha must be 40 lowercase hex",
                    py::repr_str(rel)
                ))
            }
        };
        let mut normalised = vec![("git_blob_sha".to_string(), s(&blob_str))];
        if let Some(sha) = entry_ref.get("sha256") {
            if *sha != Value::Null {
                match sha {
                    Value::Str(v) if is_hex(v, 64) => {
                        normalised.push(("sha256".into(), s(v)));
                    }
                    _ => {
                        return de(format!(
                            "remote entry for {}: sha256 must be 64 lowercase hex",
                            py::repr_str(rel)
                        ))
                    }
                }
            }
        }
        if let Some(size) = entry_ref.get("bytes") {
            if *size != Value::Null {
                match size {
                    Value::Int(n) if *n >= 0 => {
                        normalised.push(("bytes".into(), Value::Int(*n)));
                    }
                    _ => {
                        return de(format!(
                            "remote entry for {}: bytes must be a non-negative integer",
                            py::repr_str(rel)
                        ))
                    }
                }
            }
        }
        files.insert(rel.clone(), Value::Obj(normalised));
    }

    let mut reasons: Vec<String> = Vec::new();
    if doc_obj.get("schema") != Some(&s(REMOTE_SCHEMA)) {
        reasons.push(format!("schema is not {REMOTE_SCHEMA}"));
    }
    let source = doc_obj.get("source").cloned().unwrap_or(Value::Null);
    if !matches!(&source, Value::Str(v) if v == "github-connector-tree-read" || v == "github-connector-readback")
    {
        reasons.push("source is not a connector tree read/readback".into());
    }
    for field in ["owner", "repo", "branch"] {
        match doc_obj.get(field) {
            Some(Value::Str(v)) if !v.is_empty() => {}
            _ => reasons.push(format!("{field} missing")),
        }
    }
    let commit = doc_obj.get("commit_sha").cloned().unwrap_or(Value::Null);
    if !matches!(&commit, Value::Str(v) if is_hex(v, 40)) {
        reasons.push("commit_sha is not a 40-hex commit id".into());
    }
    let read_at = doc_obj.get("read_at").cloned().unwrap_or(Value::Null);
    // Python: datetime.fromisoformat(str(read_at).replace("Z", "+00:00"))
    let read_at_str = py_str(&read_at).replace('Z', "+00:00");
    if !py::isoformat_valid(&read_at_str) {
        reasons.push("read_at is not an ISO-8601 timestamp".into());
    }
    match doc_obj.get("readback") {
        Some(Value::Obj(_)) => {
            let rb = doc_obj.get("readback").unwrap();
            if rb.get("complete_tree") != Some(&Value::Bool(true)) {
                reasons.push("readback does not attest a complete tree".into());
            }
            if rb.get("head_rechecked") != Some(&Value::Bool(true)) {
                reasons.push("branch head was not re-checked after traversal".into());
            }
        }
        _ => reasons.push("no readback record".into()),
    }
    let claim = if reasons.is_empty() {
        "remote-readback"
    } else {
        "unverified-remote-manifest"
    };
    Ok(Remote {
        files,
        claim_level: claim.to_string(),
        evidence_reasons: reasons,
        owner: doc_obj.get("owner").cloned().unwrap_or(Value::Null),
        repo: doc_obj.get("repo").cloned().unwrap_or(Value::Null),
        branch: doc_obj.get("branch").cloned().unwrap_or(Value::Null),
        commit_sha: commit,
        read_at,
        source,
    })
}

/// Python str(value) for JSON-decoded values.
fn py_str(v: &Value) -> String {
    match v {
        Value::Null => "None".into(),
        Value::Bool(b) => if *b { "True" } else { "False" }.into(),
        Value::Int(i) => i.to_string(),
        Value::Float(f) => mizan_atlas_tools::json::py_float(*f),
        Value::Str(s) => s.clone(),
        Value::List(items) => {
            let inner: Vec<String> = items.iter().map(py_repr).collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Obj(pairs) => {
            let inner: Vec<String> = pairs
                .iter()
                .map(|(k, v)| format!("{}: {}", py::repr_str(k), py_repr(v)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}
fn py_repr(v: &Value) -> String {
    match v {
        Value::Str(s) => py::repr_str(s),
        other => py_str(other),
    }
}

struct Diff {
    identical: Vec<String>,
    local_only: Vec<String>,
    remote_only: Vec<String>,
    differing: Vec<Value>,
}

fn compare_manifests(
    local_files: &BTreeMap<String, Value>,
    remote_files: &BTreeMap<String, Value>,
) -> Result<Diff, DiffError> {
    let mut diff = Diff {
        identical: vec![],
        local_only: vec![],
        remote_only: vec![],
        differing: vec![],
    };
    let keys: std::collections::BTreeSet<&String> =
        local_files.keys().chain(remote_files.keys()).collect();
    for rel in keys {
        let local = local_files.get(rel);
        let remote = remote_files.get(rel);
        let (local, remote) = match (local, remote) {
            (Some(l), None) => {
                let _ = l;
                diff.local_only.push(rel.clone());
                continue;
            }
            (None, Some(_)) => {
                diff.remote_only.push(rel.clone());
                continue;
            }
            (Some(l), Some(r)) => (l, r),
            (None, None) => unreachable!(),
        };
        let same_blob = local.get("git_blob_sha") == remote.get("git_blob_sha");
        if let Some(remote_sha) = remote.get("sha256") {
            let same_sha = local.get("sha256") == Some(remote_sha);
            if same_blob != same_sha {
                return de(format!(
                    "inconsistent remote evidence for {}: git blob and sha256 disagree about identity",
                    py::repr_str(rel)
                ));
            }
        }
        if same_blob {
            diff.identical.push(rel.clone());
        } else {
            diff.differing.push(obj(vec![
                ("path", s(rel)),
                (
                    "local_git_blob_sha",
                    local.get("git_blob_sha").cloned().unwrap_or(Value::Null),
                ),
                (
                    "remote_git_blob_sha",
                    remote.get("git_blob_sha").cloned().unwrap_or(Value::Null),
                ),
                (
                    "local_sha256",
                    local.get("sha256").cloned().unwrap_or(Value::Null),
                ),
                (
                    "remote_sha256",
                    remote.get("sha256").cloned().unwrap_or(Value::Null),
                ),
                (
                    "local_bytes",
                    local.get("bytes").cloned().unwrap_or(Value::Null),
                ),
                (
                    "remote_bytes",
                    remote.get("bytes").cloned().unwrap_or(Value::Null),
                ),
            ]));
        }
    }
    Ok(diff)
}

// ---- impact (mirrors impact_for_paths) ----

fn impact_for_paths(
    atlas: &Value,
    paths: &[String],
    depth: i64,
) -> Result<BTreeMap<String, Value>, DiffError> {
    if depth < 0 {
        return de("depth must be >= 0".into());
    }
    let nodes_list = atlas.get("nodes").and_then(|v| v.as_list()).unwrap_or(&[]);
    let edges_list = atlas.get("edges").and_then(|v| v.as_list()).unwrap_or(&[]);
    // nodes: id -> (kind, path)
    let mut nodes: HashMap<String, (String, String)> = HashMap::new();
    let mut by_path: HashMap<String, Vec<String>> = HashMap::new();
    for n in nodes_list {
        let id = n
            .get("id")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        let kind = n
            .get("kind")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        let path = n
            .get("path")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        if kind == "file" || kind == "proof_card" {
            by_path.entry(path.clone()).or_default().push(id.clone());
        }
        nodes.insert(id, (kind, path));
    }
    let mut reverse: HashMap<String, Vec<String>> = HashMap::new();
    let mut forward_expand: HashMap<String, Vec<String>> = HashMap::new();
    let mut defining_file: HashMap<String, Vec<String>> = HashMap::new();
    for e in edges_list {
        // edges may be objects (atlas.json) or compact lists
        // [src, dst, dimension, type, precision, extra] (cache file).
        let (src, dst, etype) = match e {
            Value::Obj(_) => (
                e.get("src")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
                e.get("dst")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
                e.get("type")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
            ),
            Value::List(items) => (
                items
                    .first()
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
                items
                    .get(1)
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
                items
                    .get(3)
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
            ),
            _ => continue,
        };
        reverse.entry(dst.clone()).or_default().push(src.clone());
        if matches!(etype.as_str(), "contains" | "defines" | "certifies_segment") {
            forward_expand
                .entry(src.clone())
                .or_default()
                .push(dst.clone());
            if matches!(etype.as_str(), "contains" | "defines") {
                defining_file.entry(dst).or_default().push(src);
            }
        }
    }

    fn expand(
        unit_ids: &[String],
        dist: i64,
        seen: &mut HashMap<String, i64>,
        nodes: &HashMap<String, (String, String)>,
        forward_expand: &HashMap<String, Vec<String>>,
        defining_file: &HashMap<String, Vec<String>>,
    ) {
        let mut stack: Vec<String> = unit_ids.to_vec();
        while let Some(node) = stack.pop() {
            if let Some(&d) = seen.get(&node) {
                if d <= dist {
                    continue;
                }
            }
            seen.insert(node.clone(), dist);
            match nodes.get(&node).map(|(k, _)| k.as_str()) {
                Some("file") | Some("proof_card") => {
                    if let Some(v) = forward_expand.get(&node) {
                        stack.extend(v.iter().cloned());
                    }
                }
                Some("crate") | None => {}
                Some(_) => {
                    if let Some(v) = defining_file.get(&node) {
                        stack.extend(v.iter().cloned());
                    }
                }
            }
        }
    }

    let mut result = BTreeMap::new();
    for path in paths {
        let starts = by_path.get(path).cloned().unwrap_or_default();
        if starts.is_empty() {
            result.insert(
                path.clone(),
                obj(vec![
                    ("in_atlas", Value::Bool(false)),
                    (
                        "note",
                        s("no atlas file/proof-card node; impact not computed, not zero"),
                    ),
                ]),
            );
            continue;
        }
        let mut seen: HashMap<String, i64> = HashMap::new();
        expand(
            &starts,
            0,
            &mut seen,
            &nodes,
            &forward_expand,
            &defining_file,
        );
        let mut frontier: Vec<String> = seen.keys().cloned().collect();
        for dist in 1..=depth {
            let mut reached: Vec<String> = Vec::new();
            for node in &frontier {
                if let Some(srcs) = reverse.get(node) {
                    for nxt in srcs {
                        if !seen.contains_key(nxt) {
                            reached.push(nxt.clone());
                        }
                    }
                }
            }
            if reached.is_empty() {
                break;
            }
            let before: HashSet<String> = seen.keys().cloned().collect();
            expand(
                &reached,
                dist,
                &mut seen,
                &nodes,
                &forward_expand,
                &defining_file,
            );
            frontier = seen
                .keys()
                .filter(|n| !before.contains(*n))
                .cloned()
                .collect();
        }
        let start_set: HashSet<&String> = starts.iter().collect();
        let mut files: BTreeMap<String, i64> = BTreeMap::new();
        let mut cards: BTreeMap<String, i64> = BTreeMap::new();
        for (node_id, dist) in &seen {
            if start_set.contains(node_id) {
                continue;
            }
            if let Some((kind, npath)) = nodes.get(node_id) {
                let target = match kind.as_str() {
                    "file" => &mut files,
                    "proof_card" => &mut cards,
                    _ => continue,
                };
                let e = target.entry(npath.clone()).or_insert(*dist);
                *e = (*e).min(*dist);
            }
        }
        let impact_files: Vec<Value> = files.keys().map(|k| s(k)).collect();
        let impact_cards: Vec<Value> = cards.keys().map(|k| s(k)).collect();
        result.insert(
            path.clone(),
            obj(vec![
                ("in_atlas", Value::Bool(true)),
                ("depth", Value::Int(depth)),
                ("impact_file_count", Value::Int(files.len() as i64)),
                ("impact_proof_card_count", Value::Int(cards.len() as i64)),
                ("impact_files", Value::List(impact_files)),
                ("impact_proof_cards", Value::List(impact_cards)),
                ("impact_nodes", Value::Int(seen.len() as i64)),
            ]),
        );
    }
    // Python dict key order in the per-path dict is insertion order:
    // in_atlas, depth, impact_files, impact_proof_cards,
    // impact_file_count, impact_proof_card_count, impact_nodes.
    // Rebuild to match exactly.
    let mut ordered = BTreeMap::new();
    for (path, v) in result {
        if v.get("in_atlas") == Some(&Value::Bool(true)) {
            ordered.insert(
                path,
                obj(vec![
                    ("in_atlas", Value::Bool(true)),
                    ("depth", v.get("depth").cloned().unwrap()),
                    ("impact_files", v.get("impact_files").cloned().unwrap()),
                    (
                        "impact_proof_cards",
                        v.get("impact_proof_cards").cloned().unwrap(),
                    ),
                    (
                        "impact_file_count",
                        v.get("impact_file_count").cloned().unwrap(),
                    ),
                    (
                        "impact_proof_card_count",
                        v.get("impact_proof_card_count").cloned().unwrap(),
                    ),
                    ("impact_nodes", v.get("impact_nodes").cloned().unwrap()),
                ]),
            );
        } else {
            ordered.insert(path, v);
        }
    }
    Ok(ordered)
}

fn build_report(
    root: &Path,
    remote_doc: &Value,
    atlas_data: Option<&Value>,
    depth: i64,
) -> Result<Value, DiffError> {
    let local = local_manifest(root)?;
    let remote = validate_remote_manifest(remote_doc)?;
    let mut diff = compare_manifests(&local.files, &remote.files)?;
    let verified = remote.claim_level == "remote-readback";
    let n_diff = diff.differing.len() + diff.local_only.len() + diff.remote_only.len();
    let (verdict, matches) = if !verified {
        ("unknown-unverified-remote-manifest", Value::Null)
    } else if n_diff == 0 {
        ("matches-remote-readback", Value::Bool(true))
    } else {
        ("differs-from-remote-readback", Value::Bool(false))
    };

    let impact = if let Some(atlas) = atlas_data {
        let mut wanted: Vec<String> = diff
            .differing
            .iter()
            .filter_map(|d| {
                d.get("path")
                    .and_then(|v| v.as_str())
                    .map(|x| x.to_string())
            })
            .collect();
        wanted.extend(diff.local_only.iter().cloned());
        impact_for_paths(atlas, &wanted, depth)?
    } else {
        BTreeMap::new()
    };
    let not_requested = || {
        obj(vec![
            ("in_atlas", Value::Null),
            ("note", s("impact not requested")),
        ])
    };
    for entry in &mut diff.differing {
        let path = entry
            .get("path")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        let imp = impact.get(&path).cloned().unwrap_or_else(not_requested);
        if let Value::Obj(pairs) = entry {
            pairs.push(("impact".to_string(), imp));
        }
    }
    let local_only: Vec<Value> = diff
        .local_only
        .iter()
        .map(|rel| {
            obj(vec![
                ("path", s(rel)),
                (
                    "impact",
                    impact.get(rel).cloned().unwrap_or_else(not_requested),
                ),
            ])
        })
        .collect();
    let mut all_cards: Vec<String> = Vec::new();
    let mut all_files: Vec<String> = Vec::new();
    for info in impact.values() {
        if let Some(cards) = info.get("impact_proof_cards").and_then(|v| v.as_list()) {
            for c in cards {
                if let Some(c) = c.as_str() {
                    if !all_cards.contains(&c.to_string()) {
                        all_cards.push(c.to_string());
                    }
                }
            }
        }
        if let Some(files) = info.get("impact_files").and_then(|v| v.as_list()) {
            for f in files {
                if let Some(f) = f.as_str() {
                    if !all_files.contains(&f.to_string()) {
                        all_files.push(f.to_string());
                    }
                }
            }
        }
    }
    all_cards.sort();
    all_files.sort();

    Ok(obj(vec![
        ("schema", s(SCHEMA)),
        ("verdict", s(verdict)),
        ("matches_remote", matches),
        ("claim_level", s(&remote.claim_level)),
        (
            "evidence_reasons",
            Value::List(remote.evidence_reasons.iter().map(|r| s(r)).collect()),
        ),
        (
            "remote",
            obj(vec![
                ("owner", remote.owner),
                ("repo", remote.repo),
                ("branch", remote.branch),
                ("commit_sha", remote.commit_sha),
                ("read_at", remote.read_at),
                ("source", remote.source),
            ]),
        ),
        (
            "counts",
            obj(vec![
                ("local_files", Value::Int(local.files.len() as i64)),
                ("remote_files", Value::Int(remote.files.len() as i64)),
                ("identical", Value::Int(diff.identical.len() as i64)),
                ("differing", Value::Int(diff.differing.len() as i64)),
                ("local_only", Value::Int(diff.local_only.len() as i64)),
                ("remote_only", Value::Int(diff.remote_only.len() as i64)),
                ("excluded_local", Value::Int(local.excluded.len() as i64)),
            ]),
        ),
        ("differing", Value::List(diff.differing)),
        ("local_only", Value::List(local_only)),
        (
            "remote_only",
            Value::List(diff.remote_only.iter().map(|r| s(r)).collect()),
        ),
        ("excluded_local", Value::List(local.excluded)),
        (
            "impact_union",
            obj(vec![
                (
                    "depth",
                    if atlas_data.is_some() {
                        Value::Int(depth)
                    } else {
                        Value::Null
                    },
                ),
                ("files", Value::List(all_files.iter().map(|f| s(f)).collect())),
                (
                    "proof_cards",
                    Value::List(all_cards.iter().map(|c| s(c)).collect()),
                ),
                ("file_count", Value::Int(all_files.len() as i64)),
                ("proof_card_count", Value::Int(all_cards.len() as i64)),
            ]),
        ),
        (
            "limits",
            Value::List(vec![
                s("remote state is claimed only at claim_level remote-readback (complete tree at a named commit, head re-checked); anything else is unknown"),
                s("impact is conservative reverse reachability over atlas D1-D4 edges at the stated depth, not an exact symbol blast radius"),
                s("remote-only files have no local atlas node; their impact is not computed here"),
                s("hash equality proves byte identity, not that either side is correct, proven, or safe to publish"),
            ]),
        ),
    ]))
}

// ---- fetch-remote via connector CLI (publish_corrections.connector_read) ----

enum FetchError {
    Diff(DiffError),
    /// publish_corrections.fail(): prints STOP, SystemExit(2)
    ConnectorStop(String),
}

fn connector_read(tool: &str, arguments: Value) -> Result<Value, FetchError> {
    let cli = std::env::var("MIZAN_GITHUB_CLI").unwrap_or_else(|_| "/opt/hatch/bin/github".into());
    let args_json = dumps(
        &arguments,
        &DumpsOpts {
            indent: None,
            sort_keys: false,
            ensure_ascii: true,
        },
    );
    let output = std::process::Command::new(&cli)
        .args([
            "call-read-tool",
            "--name",
            tool,
            "--arguments-json",
            &args_json,
        ])
        .output()
        .map_err(|e| FetchError::Diff(DiffError(py::os_error(&e, Some(&cli)))))?;
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    if !output.status.success() {
        return Err(FetchError::ConnectorStop(format!(
            "connector read {tool} failed: {}",
            py::char_prefix(stderr.trim(), 500)
        )));
    }
    let payload = json_parse(&stdout).map_err(|e| FetchError::Diff(DiffError(e.0)))?;
    if payload.get("ok") != Some(&Value::Bool(true)) {
        // Python: if not payload.get("ok")
        if !payload.get("ok").map(|v| v.truthy()).unwrap_or(false) {
            return Err(FetchError::ConnectorStop(format!(
                "connector read {tool} not ok: {}",
                py::char_prefix(&stdout, 500)
            )));
        }
    }
    let texts: Vec<String> = payload
        .get("result")
        .and_then(|r| r.get("content"))
        .and_then(|c| c.as_list())
        .map(|items| {
            items
                .iter()
                .filter(|it| it.get("type") == Some(&s("text")))
                .filter_map(|it| {
                    it.get("text")
                        .and_then(|t| t.as_str())
                        .map(|t| t.to_string())
                })
                .collect()
        })
        .unwrap_or_default();
    if texts.is_empty() {
        return Err(FetchError::ConnectorStop(format!(
            "connector read {tool} returned no text"
        )));
    }
    json_parse(&texts[0]).map_err(|e| FetchError::Diff(DiffError(e.0)))
}

fn fetch_remote_manifest(owner: &str, repo: &str, branch: &str) -> Result<Value, FetchError> {
    let head = |owner: &str, repo: &str, branch: &str| -> Result<String, FetchError> {
        let commits = connector_read(
            "list_commits",
            obj(vec![
                ("owner", s(owner)),
                ("repo", s(repo)),
                ("sha", s(branch)),
                ("perPage", Value::Int(1)),
            ]),
        )?;
        match commits.as_list() {
            Some(items) if !items.is_empty() => Ok(items[0]
                .get("sha")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string()),
            _ => Err(FetchError::Diff(DiffError(
                "remote branch has no commits".into(),
            ))),
        }
    };
    let commit = head(owner, repo, branch)?;
    let mut files: BTreeMap<String, Value> = BTreeMap::new();
    let mut stack: Vec<String> = vec![String::new()];
    while let Some(directory) = stack.pop() {
        let entries = connector_read(
            "get_file_contents",
            obj(vec![
                ("owner", s(owner)),
                ("repo", s(repo)),
                ("path", s(&directory)),
                ("ref", s(&commit)),
            ]),
        )?;
        let entries = match entries.as_list() {
            Some(l) => l.to_vec(),
            None => {
                return Err(FetchError::Diff(DiffError(format!(
                    "remote listing for {} is not a directory",
                    py::repr_str(&directory)
                ))))
            }
        };
        for entry in &entries {
            let etype = entry.get("type").and_then(|v| v.as_str()).unwrap_or("");
            let epath = entry.get("path").and_then(|v| v.as_str()).unwrap_or("");
            match etype {
                "dir" => stack.push(epath.to_string()),
                "file" => {
                    check_rel_path(epath).map_err(FetchError::Diff)?;
                    let sha = entry.get("sha").cloned().unwrap_or(Value::Null);
                    files.insert(epath.to_string(), obj(vec![("git_blob_sha", sha)]));
                }
                _ => {
                    return Err(FetchError::Diff(DiffError(format!(
                        "unsupported remote entry {epath}: {etype}"
                    ))))
                }
            }
        }
    }
    if head(owner, repo, branch)? != commit {
        return Err(FetchError::Diff(DiffError(
            "remote head moved during traversal; rerun to read one consistent tree".into(),
        )));
    }
    Ok(obj(vec![
        ("schema", s(REMOTE_SCHEMA)),
        ("source", s("github-connector-tree-read")),
        ("owner", s(owner)),
        ("repo", s(repo)),
        ("branch", s(branch)),
        ("commit_sha", s(&commit)),
        ("read_at", s(&py::now_isoformat_utc())),
        (
            "readback",
            obj(vec![
                ("complete_tree", Value::Bool(true)),
                ("head_rechecked", Value::Bool(true)),
                (
                    "method",
                    s("connector get_file_contents traversal at commit, list_commits head before and after"),
                ),
            ]),
        ),
        (
            "files",
            Value::Obj(files.into_iter().collect()),
        ),
    ]))
}

fn load_atlas_for_impact(root: &Path, atlas_json: Option<&str>) -> Result<Value, DiffError> {
    if let Some(path) = atlas_json {
        let text = read_text(Path::new(path))?;
        let doc = json_parse(&text).map_err(|e| DiffError(e.0))?;
        // accept either atlas.json shape or cache shape {data: {...}}
        if let Some(data) = doc.get("data") {
            return Ok(data.clone());
        }
        return Ok(doc);
    }
    let out = root.join("tools/code-atlas/out");
    for cand in ["atlas-graph-cache.json", "atlas.json"] {
        let p = out.join(cand);
        if p.exists() {
            let text = read_text(&p)?;
            let doc = json_parse(&text).map_err(|e| DiffError(e.0))?;
            if let Some(data) = doc.get("data") {
                return Ok(data.clone());
            }
            return Ok(doc);
        }
    }
    de(
        "impact graph build not converted (code_atlas.build_cached); \
         pass --no-impact or --atlas-json PATH"
            .into(),
    )
}

fn read_text(path: &Path) -> Result<String, DiffError> {
    let bytes = std::fs::read(path)
        .map_err(|e| DiffError(py::os_error(&e, Some(&path.to_string_lossy()))))?;
    // Python Path.read_text(): utf-8 strict, UnicodeDecodeError is
    // NOT caught by main (traceback). We surface it as STOP instead
    // (declared difference).
    String::from_utf8(bytes).map_err(|e| {
        DiffError(format!(
            "'utf-8' codec can't decode bytes: {}",
            e.utf8_error()
        ))
    })
}

fn run() -> i32 {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let args = parse(&SPEC, &argv);
    let root_str = args.get("root").unwrap_or(".").to_string();
    let root = PathBuf::from(&root_str);
    let depth = args.get_int("depth", 2);

    let result: Result<Value, DiffError> = (|| {
        let has_manifest = args.get("remote-manifest").is_some();
        let fetch = args.flag("fetch-remote");
        if has_manifest == fetch {
            return de("give exactly one of --remote-manifest or --fetch-remote".into());
        }
        let remote_doc = if fetch {
            let owner = args.get("owner").unwrap_or("mohamed0007hmmsa-blip");
            let repo = args.get("repo").unwrap_or("mizan");
            let branch = args.get("branch").unwrap_or("main");
            let doc = match fetch_remote_manifest(owner, repo, branch) {
                Ok(d) => d,
                Err(FetchError::Diff(e)) => return Err(e),
                Err(FetchError::ConnectorStop(msg)) => {
                    eprintln!("publish_corrections: STOP: {msg}");
                    std::process::exit(2);
                }
            };
            if let Some(w) = args.get("write-remote-manifest") {
                let text = dumps(
                    &doc,
                    &DumpsOpts {
                        indent: Some(1),
                        sort_keys: true,
                        ensure_ascii: true,
                    },
                );
                std::fs::write(w, text).map_err(|e| DiffError(py::os_error(&e, Some(w))))?;
            }
            doc
        } else {
            let path = args.get("remote-manifest").unwrap();
            let text = read_text(Path::new(path))?;
            json_parse(&text).map_err(|e| DiffError(e.0))?
        };
        let atlas_data = if args.flag("no-impact") {
            None
        } else {
            Some(load_atlas_for_impact(&root, args.get("atlas-json"))?)
        };
        build_report(&root, &remote_doc, atlas_data.as_ref(), depth)
    })();

    match result {
        Err(DiffError(msg)) => {
            eprintln!("atlas_remote_diff: STOP: {msg}");
            2
        }
        Ok(report) => {
            println!(
                "{}",
                dumps(
                    &report,
                    &DumpsOpts {
                        indent: Some(1),
                        sort_keys: false,
                        ensure_ascii: false,
                    },
                )
            );
            if report.get("matches_remote") == Some(&Value::Bool(true)) {
                0
            } else if args.flag("require-match") {
                1
            } else if report.get("matches_remote") == Some(&Value::Bool(false)) {
                3
            } else {
                4
            }
        }
    }
}

fn main() {
    std::process::exit(run());
}
