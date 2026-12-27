//! Shared helpers for the std-only Rust conversions of
//! `tools/check_proof_map.py` and `tools/check_organization.py`.
//!
//! Root resolution mirrors the Python scripts: `ROOT` is the parent of
//! the directory containing the script, i.e. a binary placed in
//! `<root>/tools/` operates on `<root>`.  For a binary run from a cargo
//! `target/` directory (differential testing against the read-only
//! product tree), `MIZAN_GATE_ROOT` overrides, and otherwise ancestors
//! of the current directory are searched for a proof-map manifest or a
//! `lean/` + `crates/` pair.

use std::path::{Path, PathBuf};

pub fn gate_root() -> PathBuf {
    if let Ok(v) = std::env::var("MIZAN_GATE_ROOT") {
        if !v.is_empty() {
            let p = PathBuf::from(v);
            return std::fs::canonicalize(&p).unwrap_or(p);
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        let exe = std::fs::canonicalize(&exe).unwrap_or(exe);
        if let Some(dir) = exe.parent() {
            // Binary in <root>/tools/: exactly the Python layout.
            if dir.file_name().map(|n| n == "tools").unwrap_or(false) {
                if let Some(root) = dir.parent() {
                    return root.to_path_buf();
                }
            }
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut cur: Option<&Path> = Some(&cwd);
        while let Some(d) = cur {
            if d.join("proof-map/proof-map.json").exists()
                || (d.join("lean").is_dir() && d.join("crates").is_dir())
            {
                return d.to_path_buf();
            }
            cur = d.parent();
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(root) = exe.parent().and_then(|d| d.parent()) {
            return root.to_path_buf();
        }
    }
    PathBuf::from(".")
}

/// Recursive walk collecting files under `dir` whose name ends with
/// `suffix` (e.g. ".rs").  Hidden entries are included, matching
/// pathlib glob.  Directory symlinks are followed with a visited set
/// so a symlink cycle cannot loop forever (pathlib would recurse).
pub fn walk_suffix(dir: &Path, suffix: &str, out: &mut Vec<PathBuf>) {
    fn inner(dir: &Path, suffix: &str, out: &mut Vec<PathBuf>, seen: &mut Vec<PathBuf>) {
        let canon = std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        if seen.contains(&canon) {
            return;
        }
        seen.push(canon);
        let rd = match std::fs::read_dir(dir) {
            Ok(r) => r,
            Err(_) => return,
        };
        let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
        entries.sort();
        for p in entries {
            let is_dir = std::fs::metadata(&p).map(|m| m.is_dir()).unwrap_or(false);
            if is_dir {
                inner(&p, suffix, out, seen);
            } else if p
                .file_name()
                .map(|n| n.to_string_lossy().ends_with(suffix))
                .unwrap_or(false)
            {
                out.push(p);
            }
        }
        seen.pop();
    }
    inner(dir, suffix, out, &mut Vec::new());
}

/// Path relative to root with `/` separators, as `str(p.relative_to(ROOT))`.
pub fn rel_str(root: &Path, p: &Path) -> String {
    match p.strip_prefix(root) {
        Ok(r) => r.to_string_lossy().replace('\\', "/"),
        Err(_) => p.to_string_lossy().replace('\\', "/"),
    }
}

// Helpers unified into mizan-tools-shared (next32 migration,
// Flavor::GatesA preserves declared differences incl. the
// surrogate bug D-J9); gate_root/walk_suffix/rel_str above are
// single-copy and stay local. NOTE: Json::py_str() method is
// gates-b flavor in the shared crate; call sites use
// py_str_flavor(Flavor::GatesA), and Json::get is first-match
// there, so gates-a call sites use get_last.
pub use mizan_tools_shared::compat::gates_a::{
    parse_args, parse_json, py_int, py_repr_str, py_repr_str_list, py_str, read_text_py,
    sha256_hex, slice_len, splitlines_count, universal_newlines, Json, OptSpec, ParseOutcome,
};

pub mod axiom_gate;
