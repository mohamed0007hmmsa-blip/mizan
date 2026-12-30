//! Rust conversion of tools/gen_code_map.py (382 lines).
//! Declared extension: MIZAN_GEN_CODE_MAP_ROOT overrides the root
//! (Python derives it from the script location: tools/..; the Rust
//! binary likewise uses exe_dir/../.. by default).
//! Extra CLI arguments are ignored, exactly like the Python script
//! (it has no argparse).

use mizan_atlas_tools::json::{dumps, obj, parse as json_parse, s, DumpsOpts, Value};
use mizan_atlas_tools::py;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const HTML_TEMPLATE: &str = include_str!("../html_template.txt");

fn root_dir() -> PathBuf {
    if let Ok(r) = std::env::var("MIZAN_GEN_CODE_MAP_ROOT") {
        return PathBuf::from(r);
    }
    let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("."));
    let exe = py::abspath(&exe);
    exe.parent()
        .and_then(|p| p.parent())
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("."))
}

fn cargo_bin_dir() -> String {
    // Respect the caller's Cargo home (CI and clean machines do
    // not have this project's old ~/workspace/.cargo layout).
    if let Ok(home) = std::env::var("CARGO_HOME") {
        if !home.is_empty() {
            return format!("{home}/bin");
        }
    }
    py::expanduser("~/.cargo/bin")
}

/// run(): env PATH prepended with $CARGO_HOME/bin (default
/// ~/.cargo/bin); RUSTUP_HOME / CARGO_HOME are inherited when
/// set and otherwise default to the standard home locations.
fn run(cmd: &[String], cwd: &Path) -> Output {
    let path_env = std::env::var("PATH").unwrap_or_default();
    let mut command = Command::new(&cmd[0]);
    command
        .args(&cmd[1..])
        .current_dir(cwd)
        .env("PATH", format!("{}:{}", cargo_bin_dir(), path_env));
    if std::env::var_os("RUSTUP_HOME").is_none() {
        command.env("RUSTUP_HOME", py::expanduser("~/.rustup"));
    }
    if std::env::var_os("CARGO_HOME").is_none() {
        command.env("CARGO_HOME", py::expanduser("~/.cargo"));
    }
    match command.output() {
        Ok(o) => o,
        Err(e) => {
            // Python: FileNotFoundError traceback, exit 1.
            eprintln!("FileNotFoundError: {}", py::os_error(&e, Some(&cmd[0])));
            std::process::exit(1);
        }
    }
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}
fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn which(name: &str) -> Option<String> {
    // shutil.which(name, path=cargo_bin + ":" + PATH)
    let path_env = std::env::var("PATH").unwrap_or_default();
    let search = format!("{}:{}", cargo_bin_dir(), path_env);
    for dir in search.split(':') {
        let cand = if dir.is_empty() {
            PathBuf::from(name)
        } else {
            Path::new(dir).join(name)
        };
        if is_executable(&cand) {
            return Some(cand.to_string_lossy().into_owned());
        }
    }
    None
}

fn is_executable(p: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    match std::fs::metadata(p) {
        Ok(m) => m.is_file() && m.permissions().mode() & 0o111 != 0,
        Err(_) => false,
    }
}

fn tool_version(name: &str, args: &[&str], root: &Path) -> (Option<String>, Option<String>) {
    let exe = match which(name) {
        Some(e) => e,
        None => return (None, None),
    };
    let mut cmd = vec![exe.clone()];
    cmd.extend(args.iter().map(|a| a.to_string()));
    let p = run(&cmd, root);
    let out = if !p.stdout.is_empty() {
        stdout(&p)
    } else {
        stderr(&p)
    };
    let out = out.trim();
    let first = out.lines().next().unwrap_or("unknown version").to_string();
    (Some(exe), Some(first))
}

/// Python: sum(1 for _ in open(src, encoding="utf-8")) with
/// universal newlines.
fn count_lines(path: &Path) -> usize {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!(
                "OSError: {}",
                py::os_error(&e, Some(&path.to_string_lossy()))
            );
            std::process::exit(1);
        }
    };
    let text = match String::from_utf8(bytes) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("UnicodeDecodeError: {}", e.utf8_error());
            std::process::exit(1);
        }
    };
    let norm = text.replace("\r\n", "\n").replace('\r', "\n");
    if norm.is_empty() {
        0
    } else {
        norm.matches('\n').count() + if norm.ends_with('\n') { 0 } else { 1 }
    }
}

fn read_text(path: &Path) -> String {
    match std::fs::read(path) {
        Ok(b) => match String::from_utf8(b) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("UnicodeDecodeError: {}", e.utf8_error());
                std::process::exit(1);
            }
        },
        Err(e) => {
            eprintln!(
                "OSError: {}",
                py::os_error(&e, Some(&path.to_string_lossy()))
            );
            std::process::exit(1);
        }
    }
}

#[derive(Clone)]
struct Module {
    name: String,
    path: String,
    lines: usize,
    kind: String,
    src: String,
}

struct Crate {
    name: String,
    dir: String,
    description: String,
    deps: Vec<(String, String)>,
    modules: Vec<Module>,
}

fn strip_ansi(text: &str) -> String {
    // re.sub(r"\x1b\[[0-9;]*m", "", text)
    let mut out = String::new();
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '\u{1b}' && chars.get(i + 1) == Some(&'[') {
            let mut j = i + 2;
            while j < chars.len() && (chars[j].is_ascii_digit() || chars[j] == ';') {
                j += 1;
            }
            if j < chars.len() && chars[j] == 'm' {
                i = j + 1;
                continue;
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// findall for \b(engine_[a-z_]+)::([a-z_]+) with Python
/// non-overlapping leftmost semantics.
fn find_engine_refs(text: &str) -> Vec<(String, String)> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        if let Some((ident, module, end)) = match_engine_at(&chars, i) {
            out.push((ident, module));
            i = end;
        } else {
            i += 1;
        }
    }
    out
}

fn word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn match_engine_at(chars: &[char], i: usize) -> Option<(String, String, usize)> {
    // \b before 'e'
    if i > 0 && word_char(chars[i - 1]) {
        return None;
    }
    let lit: Vec<char> = "engine_".chars().collect();
    if chars.len() < i + lit.len() || chars[i..i + lit.len()] != lit[..] {
        return None;
    }
    let mut j = i + lit.len();
    let start_suffix = j;
    while j < chars.len() && (chars[j].is_ascii_lowercase() || chars[j] == '_') {
        j += 1;
    }
    if j == start_suffix {
        return None;
    }
    // [a-z_]+ greedy, then :: ; backtrack suffix if needed
    let mut k = j;
    loop {
        if k > start_suffix && chars.get(k) == Some(&':') && chars.get(k + 1) == Some(&':') {
            let mut m = k + 2;
            let mstart = m;
            while m < chars.len() && (chars[m].is_ascii_lowercase() || chars[m] == '_') {
                m += 1;
            }
            if m > mstart {
                let ident: String = chars[i..k].iter().collect();
                let module: String = chars[mstart..m].iter().collect();
                return Some((ident, module, m));
            }
        }
        if k == start_suffix {
            return None;
        }
        k -= 1;
    }
}

/// `findall for \b<prefix>::([a-z_]+)`
fn find_prefix_refs(text: &str, prefix: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let lit: Vec<char> = format!("{prefix}::").chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let boundary = i == 0 || !word_char(chars[i - 1]);
        if boundary && chars.len() >= i + lit.len() && chars[i..i + lit.len()] == lit[..] {
            let mut m = i + lit.len();
            let mstart = m;
            while m < chars.len() && (chars[m].is_ascii_lowercase() || chars[m] == '_') {
                m += 1;
            }
            if m > mstart {
                out.push(chars[mstart..m].iter().collect());
                i = m;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn main() {
    let root = root_dir();
    let docs = root.join("docs");
    if let Err(e) = std::fs::create_dir_all(&docs) {
        eprintln!(
            "OSError: {}",
            py::os_error(&e, Some(&docs.to_string_lossy()))
        );
        std::process::exit(1);
    }
    let stamp = py::now_stamp_utc();
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());

    let p = run(
        &[
            cargo.clone(),
            "metadata".into(),
            "--format-version".into(),
            "1".into(),
            "--no-deps".into(),
        ],
        &root,
    );
    if !p.status.success() {
        // sys.exit(f"cargo metadata failed:\n{p.stderr}")
        eprintln!("cargo metadata failed:\n{}", stderr(&p));
        std::process::exit(1);
    }
    let meta = match json_parse(&stdout(&p)) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("json.decoder.JSONDecodeError: {}", e.0);
            std::process::exit(1);
        }
    };
    let cargo_ver = stdout(&run(&[cargo.clone(), "--version".into()], &root))
        .trim()
        .to_string();
    let members: HashSet<String> = meta
        .get("workspace_members")
        .and_then(|v| v.as_list())
        .map(|l| {
            l.iter()
                .filter_map(|v| v.as_str().map(|x| x.to_string()))
                .collect()
        })
        .unwrap_or_default();
    // pkgs by id (workspace members), by_name overwrites in order
    let mut by_name: BTreeMap<String, Value> = BTreeMap::new();
    if let Some(packages) = meta.get("packages").and_then(|v| v.as_list()) {
        for pkg in packages {
            let id = pkg.get("id").and_then(|v| v.as_str()).unwrap_or("");
            if members.contains(id) {
                let name = pkg
                    .get("name")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string();
                by_name.insert(name, pkg.clone());
            }
        }
    }

    let mut crates: Vec<Crate> = Vec::new();
    let mut mod_owner: HashMap<String, String> = HashMap::new();
    for (name, pkg) in &by_name {
        let manifest_path = pkg
            .get("manifest_path")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        let crate_dir = Path::new(manifest_path)
            .parent()
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_default();
        let mut deps: Vec<(String, String)> = Vec::new();
        if let Some(deplist) = pkg.get("dependencies").and_then(|v| v.as_list()) {
            for dep in deplist {
                let dname = dep.get("name").and_then(|v| v.as_str()).unwrap_or("");
                if by_name.contains_key(dname) {
                    let kind = dep
                        .get("kind")
                        .and_then(|v| v.as_str())
                        .unwrap_or("normal")
                        .to_string();
                    deps.push((dname.to_string(), kind));
                }
            }
        }
        let mut modules: Vec<Module> = Vec::new();
        let targets = pkg
            .get("targets")
            .and_then(|v| v.as_list())
            .map(|l| l.to_vec())
            .unwrap_or_default();
        for target in &targets {
            let src = target
                .get("src_path")
                .and_then(|v| v.as_str())
                .unwrap_or("");
            let kind = target
                .get("kind")
                .and_then(|v| v.as_list())
                .and_then(|l| l.first())
                .and_then(|v| v.as_str())
                .unwrap_or("");
            if matches!(kind, "lib" | "bin" | "example") {
                let base = Path::new(src)
                    .file_name()
                    .map(|f| f.to_string_lossy().into_owned())
                    .unwrap_or_default();
                let stem = base
                    .rsplit_once('.')
                    .map(|(a, _)| a.to_string())
                    .unwrap_or(base);
                let module_name = match kind {
                    "example" => format!("example:{stem}"),
                    "bin" => format!(
                        "bin:{}",
                        target.get("name").and_then(|v| v.as_str()).unwrap_or("")
                    ),
                    _ => stem,
                };
                let lines = count_lines(Path::new(src));
                modules.push(Module {
                    name: module_name.clone(),
                    path: py::relpath(Path::new(src), &root),
                    lines,
                    kind: kind.to_string(),
                    src: src.to_string(),
                });
                if kind == "lib" && module_name != "lib" {
                    mod_owner.insert(module_name, name.clone());
                }
            }
        }
        let lib_src = targets
            .iter()
            .find(|t| {
                t.get("kind")
                    .and_then(|v| v.as_list())
                    .map(|l| l.iter().any(|k| k.as_str() == Some("lib")))
                    .unwrap_or(false)
            })
            .and_then(|t| {
                t.get("src_path")
                    .and_then(|v| v.as_str())
                    .map(|x| x.to_string())
            });
        if let Some(lib_src) = lib_src {
            let src_dir = Path::new(&lib_src)
                .parent()
                .map(|p| p.to_path_buf())
                .unwrap_or_default();
            let mut fns: Vec<String> = std::fs::read_dir(&src_dir)
                .map(|rd| {
                    rd.flatten()
                        .map(|e| e.file_name().to_string_lossy().into_owned())
                        .collect()
                })
                .unwrap_or_default();
            fns.sort();
            for fn_name in fns {
                if fn_name.ends_with(".rs") && fn_name != "lib.rs" && fn_name != "main.rs" {
                    let module_name = fn_name[..fn_name.len() - 3].to_string();
                    let path = src_dir.join(&fn_name);
                    let lines = count_lines(&path);
                    modules.push(Module {
                        name: module_name.clone(),
                        path: py::relpath(&path, &root),
                        lines,
                        kind: "module".into(),
                        src: path.to_string_lossy().into_owned(),
                    });
                    mod_owner.insert(module_name, name.clone());
                }
            }
        }
        deps.sort();
        crates.push(Crate {
            name: name.clone(),
            dir: py::relpath(Path::new(&crate_dir), &root),
            description: pkg
                .get("description")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string(),
            deps,
            modules,
        });
    }

    // module dependency edges
    let ident2crate: HashMap<String, String> = crates
        .iter()
        .map(|c| (c.name.replace('-', "_"), c.name.clone()))
        .collect();
    let mut mod_edges: BTreeSet<(String, String, String, String)> = BTreeSet::new();
    for crate_ in &crates {
        for module in &crate_.modules {
            let text = read_text(Path::new(&module.src));
            // strip full-line // comments: re.sub(r"^\s*//.*$", "", M)
            let stripped: String = text
                .lines()
                .map(|line| {
                    if line.trim_start().starts_with("//") {
                        ""
                    } else {
                        line
                    }
                })
                .collect::<Vec<_>>()
                .join("\n");
            let mut refs: HashSet<(String, String)> = HashSet::new();
            for (ident, m) in find_engine_refs(&stripped) {
                if let Some(ocrate) = ident2crate.get(&ident) {
                    if mod_owner.contains_key(&m) {
                        refs.insert((ocrate.clone(), m));
                    }
                }
            }
            for m in find_prefix_refs(&stripped, "crate") {
                if mod_owner.contains_key(&m) {
                    refs.insert((crate_.name.clone(), m));
                }
            }
            for m in find_prefix_refs(&stripped, "engine") {
                if let Some(owner) = mod_owner.get(&m) {
                    refs.insert((owner.clone(), m));
                }
            }
            for (ocrate, omod) in refs {
                if (ocrate.as_str(), omod.as_str()) != (crate_.name.as_str(), module.name.as_str())
                {
                    mod_edges.insert((crate_.name.clone(), module.name.clone(), ocrate, omod));
                }
            }
        }
    }

    // optional tools
    let mut provenance: Vec<String> = vec![format!(
        "cargo metadata / cargo tree: {cargo_ver} (MIT OR Apache-2.0)"
    )];
    let (tokei_exe, tokei_ver) = tool_version("tokei", &["--version"], &root);
    let tokei: Option<Value> = if let (Some(exe), Some(ver)) = (&tokei_exe, &tokei_ver) {
        provenance.push(format!("tokei: {ver} (MIT OR Apache-2.0)"));
        let p = run(
            &[
                exe.clone(),
                "crates".into(),
                "--output".into(),
                "json".into(),
            ],
            &root,
        );
        let parsed = if p.status.success() {
            json_parse(&stdout(&p)).ok()
        } else {
            None
        };
        let p2 = run(&[exe.clone(), "crates".into()], &root);
        write_file(
            &docs.join("tokei.txt"),
            &format!(
                "# Generated by {ver} on {stamp}\n# Command: tokei crates\n\n{}",
                stdout(&p2)
            ),
        );
        parsed
    } else {
        provenance.push(
            "tokei: NOT INSTALLED (line counts are plain file line counts from this script)".into(),
        );
        write_file(
            &docs.join("tokei.txt"),
            &format!(
                "# tokei not installed on {stamp}; not faked.\n# Install: cargo install --locked tokei\n"
            ),
        );
        None
    };

    let (cm_exe, cm_ver) = tool_version("cargo-modules", &["modules", "--version"], &root);
    if let (Some(exe), Some(ver)) = (&cm_exe, &cm_ver) {
        provenance.push(format!("cargo-modules: {ver} (MPL-2.0, external tool)"));
        let mut chunks: Vec<String> = vec![format!(
            "# Generated by {ver} on {stamp}\n# Commands per crate: cargo modules structure --lib -p <crate>;\n# cargo modules orphans --lib -p <crate>\n"
        )];
        for crate_ in &crates {
            let po = run(
                &[
                    exe.clone(),
                    "modules".into(),
                    "orphans".into(),
                    "--lib".into(),
                    "-p".into(),
                    crate_.name.clone(),
                ],
                &root,
            );
            let orphans_raw = if !po.stdout.is_empty() {
                stdout(&po)
            } else {
                stderr(&po)
            };
            let orphans = strip_ansi(&orphans_raw).trim().to_string();
            chunks.push(format!("\n## {} orphans: {orphans}\n", crate_.name));
            let p = run(
                &[
                    exe.clone(),
                    "modules".into(),
                    "structure".into(),
                    "--lib".into(),
                    "-p".into(),
                    crate_.name.clone(),
                ],
                &root,
            );
            chunks.push(format!("\n## {}\n", crate_.name));
            let clean = strip_ansi(&stdout(&p));
            chunks.push(if p.status.success() {
                clean
            } else {
                format!("(cargo-modules failed: {})\n", stderr(&p).trim())
            });
        }
        write_file(&docs.join("module-tree.txt"), &chunks.join("\n"));
    } else {
        provenance.push(
            "cargo-modules: NOT INSTALLED (module list is from cargo metadata targets + src/*.rs)"
                .into(),
        );
        // Honest fallback: cargo-modules structure is not
        // faked, but the crate/module inventory already derived
        // from cargo metadata + src files is still emitted so
        // clean CI machines get a useful, deterministic map.
        let mut chunks: Vec<String> = vec![format!(
            "# cargo-modules not installed on {stamp}; structure not faked.\n# Install: cargo install --locked cargo-modules\n# Fallback inventory from cargo metadata targets + src/*.rs:\n"
        )];
        for crate_ in &crates {
            chunks.push(format!("\n## {}\n", crate_.name));
            if crate_.modules.is_empty() {
                chunks.push("(no modules found)\n".to_string());
            } else {
                for module in &crate_.modules {
                    chunks.push(format!("- {} ({})\n", module.name, module.path));
                }
            }
        }
        write_file(&docs.join("module-tree.txt"), &chunks.join(""));
    }

    let p = run(
        &[
            cargo.clone(),
            "tree".into(),
            "--workspace".into(),
            "--edges".into(),
            "normal,dev".into(),
        ],
        &root,
    );
    write_file(
        &docs.join("cargo-tree.txt"),
        &format!(
            "# Generated by {cargo_ver} on {stamp}\n# Command: cargo tree --workspace --edges normal,dev\n\n{}",
            stdout(&p)
        ),
    );

    // DOT
    let mut dot: Vec<String> = vec![
        "// Crate dependency graph of the symbol-engine workspace.".into(),
        format!("// Generated {stamp} by tools/gen_code_map.py from"),
        format!("// `cargo metadata --format-version 1` ({cargo_ver})."),
        "// cargo-depgraph was evaluated and rejected (GPL-3.0-or-later);".into(),
        "// this DOT is generated from metadata instead.".into(),
        "// Render: dot -Tsvg depgraph.dot -o depgraph.svg".into(),
        "digraph workspace {".into(),
        "  rankdir=BT; node [shape=box, style=rounded];".into(),
    ];
    for crate_ in &crates {
        let total: usize = crate_.modules.iter().map(|m| m.lines).sum();
        dot.push(format!(
            "  \"{}\" [label=\"{}\\n{} lines\"];",
            crate_.name, crate_.name, total
        ));
    }
    for crate_ in &crates {
        for (dep, kind) in &crate_.deps {
            let style = if kind == "dev" {
                " [style=dashed, label=\"dev\"]"
            } else {
                ""
            };
            dot.push(format!("  \"{}\" -> \"{dep}\"{style};", crate_.name));
        }
    }
    dot.push("}".into());
    write_file(&docs.join("depgraph.dot"), &(dot.join("\n") + "\n"));

    // HTML data
    let mut nodes: Vec<Value> = Vec::new();
    let mut edges: Vec<Value> = Vec::new();
    for crate_ in &crates {
        let total: usize = crate_.modules.iter().map(|m| m.lines).sum();
        nodes.push(obj(vec![
            ("id", s(&crate_.name)),
            ("label", s(&crate_.name)),
            ("crate", s(&crate_.name)),
            ("lines", Value::Int(total as i64)),
            ("kind", s("crate")),
            ("desc", s(&crate_.description)),
        ]));
        for module in &crate_.modules {
            let nid = format!("{}::{}", crate_.name, module.name);
            nodes.push(obj(vec![
                ("id", s(&nid)),
                ("label", s(&module.name)),
                ("crate", s(&crate_.name)),
                ("lines", Value::Int(module.lines as i64)),
                ("kind", s(&module.kind)),
                ("desc", s(&module.path)),
            ]));
            edges.push(obj(vec![
                ("a", s(&crate_.name)),
                ("b", s(&nid)),
                ("kind", s("contains")),
            ]));
        }
        for (dep, kind) in &crate_.deps {
            edges.push(obj(vec![
                ("a", s(&crate_.name)),
                ("b", s(dep)),
                ("kind", s(if kind == "dev" { "dev-dep" } else { "dep" })),
            ]));
        }
    }
    for (c1, m1, c2, m2) in &mod_edges {
        if c1 != c2 {
            edges.push(obj(vec![
                ("a", s(&format!("{c1}::{m1}"))),
                ("b", s(&format!("{c2}::{m2}"))),
                ("kind", s("module-dep")),
            ]));
        }
    }
    let tokei_rust_code = tokei
        .as_ref()
        .and_then(|t| t.get("Rust"))
        .and_then(|r| r.get("code"))
        .cloned()
        .unwrap_or(Value::Null);
    let data = obj(vec![
        ("generated", s(&stamp)),
        (
            "provenance",
            Value::List(provenance.iter().map(|p| s(p)).collect()),
        ),
        (
            "crates",
            Value::List(
                crates
                    .iter()
                    .map(|c| {
                        obj(vec![
                            ("name", s(&c.name)),
                            ("dir", s(&c.dir)),
                            ("description", s(&c.description)),
                            (
                                "deps",
                                Value::List(
                                    c.deps
                                        .iter()
                                        .map(|(n, k)| Value::List(vec![s(n), s(k)]))
                                        .collect(),
                                ),
                            ),
                        ])
                    })
                    .collect(),
            ),
        ),
        ("nodes", Value::List(nodes.clone())),
        ("edges", Value::List(edges.clone())),
        ("tokei_rust_code", tokei_rust_code),
    ]);
    let html = HTML_TEMPLATE.replace(
        "__DATA__",
        &dumps(
            &data,
            &DumpsOpts {
                indent: None,
                sort_keys: false,
                ensure_ascii: true,
            },
        ),
    );
    write_file(&docs.join("code-map-3d.html"), &html);

    let total_lines: i64 = nodes
        .iter()
        .filter(|n| n.get("kind").and_then(|v| v.as_str()) != Some("crate"))
        .filter_map(|n| match n.get("lines") {
            Some(Value::Int(i)) => Some(*i),
            _ => None,
        })
        .sum();
    println!(
        "crates={} nodes={} edges={} module_lines={}",
        crates.len(),
        nodes.len(),
        edges.len(),
        total_lines
    );
    for line in &provenance {
        println!("  {line}");
    }
    println!("wrote docs/code-map-3d.html docs/cargo-tree.txt docs/depgraph.dot docs/module-tree.txt docs/tokei.txt");
}

fn write_file(path: &Path, content: &str) {
    if let Err(e) = std::fs::write(path, content) {
        eprintln!(
            "OSError: {}",
            py::os_error(&e, Some(&path.to_string_lossy()))
        );
        std::process::exit(1);
    }
}
