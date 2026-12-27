//! fnmatch and pathlib Path.glob semantics (POSIX, case-sensitive).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// fnmatch.fnmatchcase: * matches everything including '/',
/// ? any single char, `[seq]/[!seq]` character classes.
pub fn fnmatch(name: &str, pat: &str) -> bool {
    let n: Vec<char> = name.chars().collect();
    let p: Vec<char> = pat.chars().collect();
    fnmatch_inner(&n, &p)
}

fn fnmatch_inner(n: &[char], p: &[char]) -> bool {
    if p.is_empty() {
        return n.is_empty();
    }
    match p[0] {
        '*' => {
            // collapse consecutive *
            let mut rest = &p[1..];
            while rest.first() == Some(&'*') {
                rest = &rest[1..];
            }
            if rest.is_empty() {
                return true;
            }
            for i in 0..=n.len() {
                if fnmatch_inner(&n[i..], rest) {
                    return true;
                }
            }
            false
        }
        '?' => !n.is_empty() && fnmatch_inner(&n[1..], &p[1..]),
        '[' => {
            if n.is_empty() {
                return false;
            }
            // parse class
            let mut i = 1;
            let neg = if i < p.len() && (p[i] == '!' || p[i] == '^') {
                // fnmatch: [!...] negates; [^...] is literal ^ in set?
                // Python fnmatch translates [!seq] -> [^seq]; a leading
                // ^ after [ is literal.
                if p[i] == '!' {
                    i += 1;
                    true
                } else {
                    false
                }
            } else {
                false
            };
            let mut matched = false;
            let mut first = true;
            let start = i;
            while i < p.len() && (p[i] != ']' || first) {
                first = false;
                if i + 2 < p.len() && p[i + 1] == '-' && p[i + 2] != ']' {
                    if p[i] <= n[0] && n[0] <= p[i + 2] {
                        matched = true;
                    }
                    i += 3;
                } else {
                    if p[i] == n[0] {
                        matched = true;
                    }
                    i += 1;
                }
            }
            if i >= p.len() {
                // unterminated [: literal '['
                return n[0] == '[' && fnmatch_inner(&n[1..], &p[1..]);
            }
            let _ = start;
            if matched != neg {
                fnmatch_inner(&n[1..], &p[i + 1..])
            } else {
                false
            }
        }
        c => !n.is_empty() && n[0] == c && fnmatch_inner(&n[1..], &p[1..]),
    }
}

fn has_magic(comp: &str) -> bool {
    comp.contains(['*', '?', '['])
}

/// Collect files under root matching any pattern (pathlib glob),
/// as rel-path -> full path, sorted by rel. Exclusion/symlink-escape
/// handling is the caller's (code_atlas._glob_files semantics are
/// implemented in the code_atlas binary using this walker).
pub fn glob_files(root: &Path, patterns: &[String]) -> BTreeMap<String, PathBuf> {
    let mut found = BTreeMap::new();
    for pat in patterns {
        let comps: Vec<&str> = pat.split('/').collect();
        let mut hits = Vec::new();
        walk_pattern(root, &comps, &mut hits);
        for path in hits {
            if path.is_file() {
                if let Ok(rel) = path.strip_prefix(root) {
                    found.insert(rel.to_string_lossy().replace('\\', "/"), path);
                }
            }
        }
    }
    found
}

fn list_dir(dir: &Path) -> Vec<(String, PathBuf, bool, bool)> {
    // (name, path, is_dir_follow, is_symlink)
    let mut out = Vec::new();
    if let Ok(rd) = std::fs::read_dir(dir) {
        for entry in rd.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            let path = entry.path();
            let is_symlink = entry.file_type().map(|t| t.is_symlink()).unwrap_or(false);
            let is_dir = path.is_dir();
            out.push((name, path, is_dir, is_symlink));
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

fn walk_pattern(dir: &Path, comps: &[&str], hits: &mut Vec<PathBuf>) {
    if comps.is_empty() {
        hits.push(dir.to_path_buf());
        return;
    }
    let comp = comps[0];
    let rest = &comps[1..];
    if comp == "**" {
        // zero components
        walk_pattern(dir, rest, hits);
        // one or more directory levels; pathlib (3.12) does not
        // descend into symlinked directories for **.
        for (_name, path, is_dir, is_symlink) in list_dir(dir) {
            if is_dir && !is_symlink {
                walk_pattern(&path, comps, hits);
            }
        }
        return;
    }
    if has_magic(comp) {
        for (name, path, is_dir, _sym) in list_dir(dir) {
            if fnmatch(&name, comp) {
                if rest.is_empty() {
                    hits.push(path);
                } else if is_dir {
                    walk_pattern(&path, rest, hits);
                }
            }
        }
    } else {
        let path = dir.join(comp);
        if rest.is_empty() {
            hits.push(path);
        } else if path.is_dir() {
            walk_pattern(&path, rest, hits);
        }
    }
}

/// Aliases: publish `fnmatchcase`, seal `fnmatch_case`. All three
/// copies agreed on the differential corpus (REPORT.md); if a future
/// corpus finds a class-parsing divergence, split by flavor here.
pub fn fnmatchcase(name: &str, pattern: &str) -> bool {
    fnmatch(name, pattern)
}
pub fn fnmatch_case(name: &str, pattern: &str) -> bool {
    fnmatch(name, pattern)
}

/// Seal `glob_files(root: &str, pattern: &str)`: pathlib Path.glob
/// with a single relative pattern, `**` only as a whole component;
/// returns sorted root-relative posix paths of matching files.
/// Distinct API/behaviour from atlas [`glob_files`] (multi-pattern,
/// map result, no pattern validation) — kept as its own function.
pub fn glob_files_str(root: &str, pattern: &str) -> Result<Vec<String>, String> {
    if pattern.starts_with('/') {
        return Err("Non-relative patterns are unsupported".into());
    }
    let components: Vec<&str> = pattern
        .split('/')
        .filter(|c| !c.is_empty() && *c != ".")
        .collect();
    for component in &components {
        if component.contains("**") && *component != "**" {
            return Err("Invalid pattern: '**' can only be an entire path component".into());
        }
    }
    let mut all: Vec<String> = Vec::new();
    collect_files(Path::new(root), "", &mut all);
    let mut matched: Vec<String> = all
        .into_iter()
        .filter(|rel| glob_match(&components, &rel.split('/').collect::<Vec<_>>()))
        .collect();
    matched.sort();
    Ok(matched)
}

fn collect_files(dir: &Path, prefix: &str, out: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let rel = if prefix.is_empty() {
            name.clone()
        } else {
            format!("{prefix}/{name}")
        };
        let path: PathBuf = entry.path();
        if path.is_dir() {
            collect_files(&path, &rel, out);
        } else if path.is_file() {
            out.push(rel);
        }
    }
}

fn glob_match(pattern: &[&str], path: &[&str]) -> bool {
    if pattern.is_empty() {
        return path.is_empty();
    }
    if pattern[0] == "**" {
        for skip in 0..=path.len() {
            if glob_match(&pattern[1..], &path[skip..]) {
                return true;
            }
        }
        return false;
    }
    if path.is_empty() {
        return false;
    }
    fnmatch(path[0], pattern[0]) && glob_match(&pattern[1..], &path[1..])
}
