//! Behavioral obligations for Atlas self-binding segments 34-36
//! (denominator lock v2 rung10 expansion, obligations lock v3,
//! 2026-12-28; segments 24-33 obligations live in the
//! mizan-atlas-tools wired files), registered in
//! `crates/mizan-gates-a/atlas-obligations.json`, plus the registry
//! mapping check. Sampled executable checks, not completeness.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

// Shims so the real reproduce_atlas segment source compiles here
// against the same shared JSON/SHA-256 its own crate re-exports.
mod json {
    pub use mizan_tools_shared::compat::small_tools::json::*;
}
mod sha256 {
    pub use mizan_tools_shared::compat::small_tools::sha256::*;
}

#[path = "../../mizan-small-tools/src/reproduce_atlas.rs"]
#[allow(dead_code)]
mod reproduce_atlas_segment;

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_root(name: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::SeqCst);
    let root = std::env::temp_dir().join(format!(
        "atlas-obligations-gates-{name}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    root
}

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    std::fs::create_dir_all(p.parent().unwrap()).unwrap();
    std::fs::write(p, text).unwrap();
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}
fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn bundle_fixture(name: &str) -> PathBuf {
    let root = temp_root(name);
    for rel in reproduce_atlas_segment::BUNDLE_FILES {
        write(&root, rel, &format!("content of {rel}\n"));
    }
    root
}

// ---- 34 mizan_small_tools_src_reproduce_atlas ----

#[test]
fn obl_reproduce_write_then_verify_manifest_roundtrip() {
    let root = bundle_fixture("reproduce-roundtrip");
    let manifest_path = root.join("manifest.json");
    let manifest = reproduce_atlas_segment::write_manifest(&root, &manifest_path).unwrap();
    assert_eq!(manifest.as_obj().map(|o| o.len()), Some(8));
    let report = reproduce_atlas_segment::verify_manifest(&root, &manifest_path);
    assert_eq!(
        report.get("ok"),
        Some(&json::Value::Bool(true)),
        "{report:?}"
    );
    assert_eq!(
        report.get("verified"),
        Some(&json::Value::Int("8".to_string()))
    );
}

#[test]
fn obl_reproduce_verify_detects_tampered_bundle_file() {
    let root = bundle_fixture("reproduce-tamper");
    let manifest_path = root.join("manifest.json");
    reproduce_atlas_segment::write_manifest(&root, &manifest_path).unwrap();
    // Tamper one bundle file after the manifest was written.
    write(
        &root,
        reproduce_atlas_segment::BUNDLE_FILES[0],
        "tampered content\n",
    );
    let report = reproduce_atlas_segment::verify_manifest(&root, &manifest_path);
    assert_eq!(
        report.get("ok"),
        Some(&json::Value::Bool(false)),
        "{report:?}"
    );
    let files = report.get("files").unwrap();
    assert_eq!(
        files
            .get(reproduce_atlas_segment::BUNDLE_FILES[0])
            .and_then(|v| v.as_str()),
        Some("mismatch")
    );
    // A malformed manifest is refused, never ok.
    let bad = root.join("bad.json");
    std::fs::write(&bad, "{}").unwrap();
    let report = reproduce_atlas_segment::verify_manifest(&root, &bad);
    assert_eq!(report.get("ok"), Some(&json::Value::Bool(false)));
}

// ---- 35 mizan_small_tools_src_bin_reproduce_atlas ----

fn reproduce_bin() -> PathBuf {
    // Built by the workspace build (CI builds before testing; the
    // flip-evidence script builds this bin explicitly). Missing
    // binary is a hard failure with instructions, never a skip.
    let exe = std::env::current_exe().unwrap();
    let candidate = exe
        .ancestors()
        .flat_map(|a| [a.join("reproduce_atlas"), a.join("debug/reproduce_atlas")])
        .find(|c| c.exists())
        .unwrap_or_else(|| exe.with_file_name("reproduce_atlas"));
    assert!(
        candidate.exists(),
        "reproduce_atlas binary not found at {}; build it first: \
         cargo build --locked -p mizan-small-tools --bin reproduce_atlas",
        candidate.display()
    );
    candidate
}

#[test]
fn obl_reproduce_bin_write_manifest_reports_eight_files() {
    let root = bundle_fixture("reproduce-bin-write");
    let manifest = root.join("out-manifest.json");
    let o = Command::new(reproduce_bin())
        .args([
            "--root",
            root.to_str().unwrap(),
            "--write-manifest",
            manifest.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", stderr(&o));
    assert!(stdout(&o).contains("\"files\": 8"), "{}", stdout(&o));
    assert!(manifest.exists());
}

#[test]
fn obl_reproduce_bin_verify_only_exit_codes() {
    let root = bundle_fixture("reproduce-bin-verify");
    let manifest = root.join("manifest.json");
    reproduce_atlas_segment::write_manifest(&root, &manifest).unwrap();
    let run_verify = |root: &Path| {
        Command::new(reproduce_bin())
            .args([
                "--root",
                root.to_str().unwrap(),
                "--verify-only",
                "--manifest",
                manifest.to_str().unwrap(),
            ])
            .output()
            .unwrap()
    };
    let ok = run_verify(&root);
    assert_eq!(ok.status.code(), Some(0), "{}", stdout(&ok));
    write(
        &root,
        reproduce_atlas_segment::BUNDLE_FILES[1],
        "changed after manifest\n",
    );
    let bad = run_verify(&root);
    assert_eq!(bad.status.code(), Some(1), "{}", stdout(&bad));
    // Unknown argument is a usage refusal, exit 2.
    let usage = Command::new(reproduce_bin())
        .arg("--no-such-flag")
        .output()
        .unwrap();
    assert_eq!(usage.status.code(), Some(2));
}

// ---- 36 mizan_gates_a_src_bin_check_atlas_selfbind ----

fn product_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

fn copy_tree(src: &Path, dst: &Path) {
    std::fs::create_dir_all(dst).unwrap();
    for entry in std::fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        let name = entry.file_name();
        if name == "target" {
            continue;
        }
        if path.is_dir() {
            copy_tree(&path, &dst.join(&name));
        } else {
            std::fs::copy(&path, dst.join(&name)).unwrap();
        }
    }
}

/// Minimal honest root: denominator sources/cards, proof-map,
/// bound artifacts, anchor, obligation registry and test files.
/// The gate segment's own proof-map sha is refreshed to the live
/// gate source so a planted fault in the gate flips the anchor
/// behavior under test, not merely its fingerprint.
fn gate_fixture(name: &str) -> PathBuf {
    let root = product_root();
    let dst = temp_root(name);
    for rel in [
        "crates/mizan-atlas-tools",
        "crates/mizan-gates-a",
        "crates/mizan-small-tools/src",
        "crates/mizan-small-tools/proof",
        "proof-map",
    ] {
        copy_tree(&root.join(rel), &dst.join(rel));
    }
    std::fs::create_dir_all(dst.join("lean")).unwrap();
    std::fs::copy(
        root.join("lean/AtlasSelfBind.lean"),
        dst.join("lean/AtlasSelfBind.lean"),
    )
    .unwrap();
    // Refresh the gate entry sha in the copied proof-map to the
    // live (possibly planted-fault) gate source, then regenerate
    // and re-anchor inside the copy: a coordinated rebind.
    let gate_src =
        std::fs::read(dst.join("crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs")).unwrap();
    let new_sha = mizan_tools_shared::hash::sha256_hex(&gate_src);
    let pm_path = dst.join("proof-map/proof-map.json");
    let pm = std::fs::read_to_string(&pm_path).unwrap();
    let registry =
        std::fs::read_to_string(dst.join("proof-map/atlas-selfbind-registry.json")).unwrap();
    // The registry records the honest gate sha; swap it in the
    // copied proof-map wherever it appears for the gate entry.
    let marker = "\"segment\": \"mizan_gates_a_src_bin_check_atlas_selfbind\"";
    let pos = registry.find(marker).expect("gate binding in registry");
    let sha_pos = registry[pos..].find("\"sha256\": \"").unwrap() + pos + 11;
    let old_sha = &registry[sha_pos..sha_pos + 64];
    if old_sha != new_sha {
        std::fs::write(&pm_path, pm.replace(old_sha, &new_sha)).unwrap();
    }
    let gate = env!("CARGO_BIN_EXE_check_atlas_selfbind");
    let write_out = Command::new(gate)
        .args(["--root", dst.to_str().unwrap(), "--write"])
        .output()
        .unwrap();
    assert!(
        stdout(&write_out).contains("wrote proof-map/atlas-selfbind-registry.json"),
        "{} / {}",
        stdout(&write_out),
        stderr(&write_out)
    );
    let append_out = Command::new(gate)
        .args(["--root", dst.to_str().unwrap(), "--anchor-append"])
        .output()
        .unwrap();
    assert!(
        append_out.status.success(),
        "{} / {}",
        stdout(&append_out),
        stderr(&append_out)
    );
    dst
}

fn gate_run(root: &Path, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_check_atlas_selfbind"))
        .arg("--root")
        .arg(root)
        .args(extra)
        .output()
        .unwrap()
}

#[test]
fn obl_gate_honest_copy_verifies_38_of_38_with_anchor() {
    let root = gate_fixture("gate-honest");
    let o = gate_run(&root, &[]);
    assert!(o.status.success(), "{} / {}", stdout(&o), stderr(&o));
    let s = stdout(&o);
    assert!(s.contains("ATLAS SELFBIND OK segments=38/38"), "{s}");
    assert!(s.contains("obligations=282"), "{s}");
    assert!(s.contains("anchor_seq="), "{s}");
    assert!(s.contains("external_anchor=pending"), "{s}");
    // Coordinated rewrite of a bound source + regeneration is
    // detected by the anchor while the anchor file is intact.
    let victim = root.join("crates/mizan-atlas-tools/src/hash.rs");
    let mut text = std::fs::read_to_string(&victim).unwrap();
    text.push_str("\n// coordinated rewrite\n");
    std::fs::write(&victim, &text).unwrap();
    let pm_path = root.join("proof-map/proof-map.json");
    let pm = std::fs::read_to_string(&pm_path).unwrap();
    let registry =
        std::fs::read_to_string(root.join("proof-map/atlas-selfbind-registry.json")).unwrap();
    let marker = "\"segment\": \"src_hash\"";
    let pos = registry.find(marker).unwrap();
    let sha_pos = registry[pos..].find("\"sha256\": \"").unwrap() + pos + 11;
    let old_sha = registry[sha_pos..sha_pos + 64].to_string();
    let new_sha = mizan_tools_shared::hash::sha256_hex(text.as_bytes());
    let lines_old = text.lines().count() - 1;
    let pm = pm.replace(&old_sha, &new_sha).replace(
        &format!("\"lines\": {lines_old}"),
        &format!("\"lines\": {}", lines_old + 1),
    );
    std::fs::write(&pm_path, pm).unwrap();
    let _ = gate_run(&root, &["--write"]);
    let o = gate_run(&root, &["--anchor-check"]);
    assert!(
        !o.status.success(),
        "rewrite must be detected: {}",
        stdout(&o)
    );
    assert!(stderr(&o).contains("anchor"), "{}", stderr(&o));
}

#[test]
fn obl_gate_missing_or_tampered_anchor_fails_closed() {
    let root = gate_fixture("gate-anchor-missing");
    std::fs::remove_file(root.join("proof-map/atlas-anchor.json")).unwrap();
    let o = gate_run(&root, &[]);
    assert!(!o.status.success(), "missing anchor must refuse");
    assert!(stderr(&o).contains("anchor missing"), "{}", stderr(&o));

    let root = gate_fixture("gate-anchor-tampered");
    let anchor_path = root.join("proof-map/atlas-anchor.json");
    let mut text = std::fs::read_to_string(&anchor_path).unwrap();
    // Flip one hex digit inside the latest root value.
    let pos = text.rfind("\"root\": \"").unwrap() + 9;
    let orig = text.as_bytes()[pos] as char;
    let flipped = if orig == 'a' { 'b' } else { 'a' };
    text.replace_range(pos..pos + 1, &flipped.to_string());
    std::fs::write(&anchor_path, text).unwrap();
    let o = gate_run(&root, &["--anchor-check"]);
    assert!(!o.status.success(), "tampered anchor must refuse");
    assert!(stderr(&o).contains("anchor"), "{}", stderr(&o));
}

// ---- registry mapping (not counted as an obligation) ----

#[test]
fn obligation_registry_covers_38_segments_with_282_entries() {
    let root = product_root();
    let text =
        std::fs::read_to_string(root.join("crates/mizan-gates-a/atlas-obligations.json")).unwrap();
    let doc = mizan_tools_shared::json::parse(&text).unwrap();
    assert_eq!(
        doc.get_last("schema").and_then(|v| v.as_str()),
        Some("atlas-obligations/1")
    );
    let items = match doc.get_last("obligations") {
        Some(mizan_tools_shared::json::Value::Arr(a)) => a.clone(),
        _ => panic!("no obligations array"),
    };
    assert_eq!(items.len(), 282);
    let mut segments: Vec<String> = items
        .iter()
        .filter_map(|i| {
            i.get_last("segment")
                .and_then(|v| v.as_str())
                .map(|s| s.to_string())
        })
        .collect();
    segments.sort();
    segments.dedup();
    assert_eq!(segments.len(), 38, "{segments:?}");
    for segment in &segments {
        let n = items
            .iter()
            .filter(|i| i.get_last("segment").and_then(|v| v.as_str()) == Some(segment))
            .count();
        let want = match segment.as_str() {
            // Rung11 floor expansion: modes/write/contract/
            // gate/repair/json/py carry the new obligations.
            "src_atlas_modes" => 21,
            "src_atlas_write" => 17,
            "src_atlas_contract" => 14,
            "src_atlas_graph" => 12,
            "src_atlas_gate" | "src_atlas_repair" | "src_json" | "src_py" => 10,
            "mizan_gates_a_src_bin_check_atlas_selfbind" => 9,
            "src_atlas_items" | "src_bin_gen_code_map" | "tests_atlas_repair" => 7,
            "src_atlas_impact"
            | "src_atlas_premise"
            | "src_atlas_toml"
            | "src_bin_atlas_remote_diff"
            | "src_bin_code_atlas"
            | "src_globmatch"
            | "src_toml"
            | "tests_atlas_cli"
            | "tests_ported_atlas_remote_diff" => 6,
            "src_argparse" | "src_lib" => 5,
            // Big segments (>=50 extracted fn) carry 8,
            // including scoped_binding at 50 fn (rung11).
            "src_atlas_fragment12"
            | "src_atlas_general_gate"
            | "tests_atlas_general_gate_oracle"
            | "tests_atlas_obligations"
            | "tests_atlas_obligations_rung2"
            | "tests_atlas_scoped_binding" => 8,
            _ => 4,
        };
        assert_eq!(n, want, "segment {segment} obligations {n}");
    }
}
