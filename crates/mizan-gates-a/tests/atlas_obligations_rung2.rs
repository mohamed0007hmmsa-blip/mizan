//! Behavioral obligations rung 2 (lock v2, 2026-12-28) for
//! segments 34-36 (renumbered by the rung10 denominator
//! expansion, lock v3), registered in
//! `crates/mizan-gates-a/atlas-obligations.json` with target fn
//! names and named planted faults. Sampled checks, not
//! completeness over the extracted-fn denominator.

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

// ---- 24 mizan_small_tools_src_reproduce_atlas ----

#[test]
fn obl2_reproduce_missing_bundle_file_classified() {
    let root = bundle_fixture("reproduce-missing");
    let manifest_path = root.join("manifest.json");
    reproduce_atlas_segment::write_manifest(&root, &manifest_path).unwrap();
    std::fs::remove_file(root.join(reproduce_atlas_segment::BUNDLE_FILES[2])).unwrap();
    let report = reproduce_atlas_segment::verify_manifest(&root, &manifest_path);
    assert_eq!(report.get("ok"), Some(&json::Value::Bool(false)));
    assert_eq!(
        report
            .get("files")
            .and_then(|f| f.get(reproduce_atlas_segment::BUNDLE_FILES[2]))
            .and_then(|v| v.as_str()),
        Some("missing")
    );
    assert_eq!(
        report.get("verified"),
        Some(&json::Value::Int("7".to_string()))
    );
}

#[test]
fn obl2_reproduce_sha256_file_known_vector_and_missing() {
    let root = temp_root("reproduce-sha");
    let path = root.join("abc.txt");
    std::fs::write(&path, b"abc").unwrap();
    assert_eq!(
        reproduce_atlas_segment::sha256_file(&path).unwrap(),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert!(reproduce_atlas_segment::sha256_file(&root.join("nope")).is_err());
    // write_manifest on an incomplete bundle refuses, never partial.
    let empty = temp_root("reproduce-empty");
    assert!(reproduce_atlas_segment::write_manifest(&empty, &empty.join("m.json")).is_err());
}

// ---- 25 mizan_small_tools_src_bin_reproduce_atlas ----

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
fn obl2_reproduce_bin_verify_only_needs_manifest() {
    let o = Command::new(reproduce_bin())
        .arg("--verify-only")
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(2), "{}", stdout(&o));
    assert!(
        stderr(&o).contains("--verify-only needs --manifest"),
        "{}",
        stderr(&o)
    );
}

#[test]
fn obl2_reproduce_bin_write_missing_bundle_exit_one() {
    let root = temp_root("reproduce-bin-empty");
    let o = Command::new(reproduce_bin())
        .args([
            "--root",
            root.to_str().unwrap(),
            "--write-manifest",
            root.join("m.json").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(stderr(&o).contains("error:"), "{}", stderr(&o));
}

// ---- 36 mizan_gates_a_src_bin_check_atlas_selfbind ----

#[test]
fn obl2_gate_help_and_unknown_arg() {
    let o = Command::new(env!("CARGO_BIN_EXE_check_atlas_selfbind"))
        .arg("--help")
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stdout(&o).contains("usage: check_atlas_selfbind"),
        "{}",
        stdout(&o)
    );
    let o = Command::new(env!("CARGO_BIN_EXE_check_atlas_selfbind"))
        .arg("--no-such-flag")
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(2), "{}", stdout(&o));
    assert!(stderr(&o).contains("unknown argument"), "{}", stderr(&o));
}

#[test]
fn obl2_gate_obligation_floor_enforced() {
    // Drop obligations below the locked floors in a copy: the gate
    // must refuse naming the floor, not merely count them.
    let root = gate_fixture("gate-floor");
    let path = root.join("crates/mizan-gates-a/atlas-obligations.json");
    let text = std::fs::read_to_string(&path).unwrap();
    let mut doc = mizan_tools_shared::json::parse(&text).unwrap();
    if let mizan_tools_shared::json::Value::Obj(pairs) = &mut doc {
        for (k, v) in pairs.iter_mut() {
            if k == "obligations" {
                if let mizan_tools_shared::json::Value::Arr(items) = v {
                    items.truncate(52);
                }
            }
        }
    }
    std::fs::write(
        &path,
        mizan_tools_shared::json::dumps(&doc, Some(2), false, false),
    )
    .unwrap();
    let o = gate_run(&root, &[]);
    assert!(!o.status.success(), "below-floor registry must refuse");
    assert!(
        stderr(&o).contains("below the locked floor"),
        "{}",
        stderr(&o)
    );
}

#[test]
fn obl2_gate_per_segment_floor_redistribution_refused() {
    // R26a repair: move 2 obligations from src_hash (4 -> 2) to
    // src_json, keeping the total unchanged. The per-segment floor
    // of 4 must refuse even after --write + --anchor-append try to
    // legitimize the redistributed registry; weakening the floor
    // to 2 lets the append and the verify pass, failing this test.
    let root = gate_fixture("gate-floor-redistribute");
    let path = root.join("crates/mizan-gates-a/atlas-obligations.json");
    let text = std::fs::read_to_string(&path).unwrap();
    let mut doc = mizan_tools_shared::json::parse(&text).unwrap();
    let mut total = 0usize;
    let mut moved = 0usize;
    if let mizan_tools_shared::json::Value::Obj(pairs) = &mut doc {
        for (k, v) in pairs.iter_mut() {
            if k == "obligations" {
                if let mizan_tools_shared::json::Value::Arr(items) = v {
                    total = items.len();
                    for item in items.iter_mut() {
                        if moved >= 2 {
                            break;
                        }
                        if let mizan_tools_shared::json::Value::Obj(fields) = item {
                            let is_hash = fields
                                .iter()
                                .any(|(fk, fv)| fk == "segment" && fv.as_str() == Some("src_hash"));
                            if is_hash {
                                for (fk, fv) in fields.iter_mut() {
                                    if fk == "segment" {
                                        *fv = mizan_tools_shared::json::Value::Str(
                                            "src_json".to_string(),
                                        );
                                        moved += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(moved, 2, "fixture must move exactly 2 obligations");
    assert!(total >= 260, "total stays above the total floor: {total}");
    std::fs::write(
        &path,
        mizan_tools_shared::json::dumps(&doc, Some(2), false, false),
    )
    .unwrap();
    // Regeneration writes the redistributed counts, but the
    // deliberate anchor append must still refuse on the floor.
    let _ = gate_run(&root, &["--write"]);
    let append = gate_run(&root, &["--anchor-append"]);
    assert!(
        !append.status.success(),
        "anchor-append must refuse a segment below the floor of 4: {} / {}",
        stdout(&append),
        stderr(&append)
    );
    assert!(
        stderr(&append).contains("segment src_hash carries 2"),
        "{}",
        stderr(&append)
    );
    assert!(
        stderr(&append).contains("below the locked floor of 4 per segment"),
        "{}",
        stderr(&append)
    );
    let o = gate_run(&root, &[]);
    assert!(!o.status.success(), "redistributed registry must refuse");
    assert!(
        stderr(&o).contains("below the locked floor of 4 per segment"),
        "{}",
        stderr(&o)
    );
}

// ---- redo2 (red re-attack S26a/S26b + anchor/naming residuals,
// 2026-12-28): floor redistribution, strict anchor schema, and
// naming-inflation guard obligations. ----

fn obligations_doc(root: &Path) -> (PathBuf, mizan_tools_shared::json::Value) {
    let path = root.join("crates/mizan-gates-a/atlas-obligations.json");
    let text = std::fs::read_to_string(&path).unwrap();
    let doc = mizan_tools_shared::json::parse(&text).unwrap();
    (path, doc)
}

fn write_obligations(path: &Path, doc: &mizan_tools_shared::json::Value) {
    std::fs::write(
        path,
        mizan_tools_shared::json::dumps(doc, Some(2), false, false),
    )
    .unwrap();
}

fn obligation_items_mut(
    doc: &mut mizan_tools_shared::json::Value,
) -> &mut Vec<mizan_tools_shared::json::Value> {
    use mizan_tools_shared::json::Value;
    let Value::Obj(pairs) = doc else {
        panic!("obligations doc is not an object");
    };
    for (k, v) in pairs.iter_mut() {
        if k == "obligations" {
            if let Value::Arr(items) = v {
                return items;
            }
        }
    }
    panic!("obligations array missing");
}

fn set_field(
    item: &mut mizan_tools_shared::json::Value,
    key: &str,
    value: mizan_tools_shared::json::Value,
) {
    use mizan_tools_shared::json::Value;
    if let Value::Obj(fields) = item {
        for (k, v) in fields.iter_mut() {
            if k == key {
                *v = value;
                return;
            }
        }
        fields.push((key.to_string(), value));
    }
}

fn get_field<'a>(
    item: &'a mizan_tools_shared::json::Value,
    key: &str,
) -> Option<&'a mizan_tools_shared::json::Value> {
    item.get(key)
}

#[test]
fn obl2r_gate_distinct_floor_redistribution_refused() {
    // S26a: collapse every obligation to its first target_fn only.
    // Total, per-segment and big-segment counts are unchanged, but
    // distinct body-named target fn falls below the locked floor
    // of 90 (while staying above 10), so --write + --anchor-append
    // must still refuse; lowering the floor to 10 lets it pass.
    use mizan_tools_shared::json::Value;
    let root = gate_fixture("gate-distinct-floor");
    let (path, mut doc) = obligations_doc(&root);
    let mut total = 0usize;
    for item in obligation_items_mut(&mut doc) {
        total += 1;
        let first = match get_field(item, "target_fns") {
            Some(Value::Arr(fns)) => fns.first().cloned().unwrap_or(Value::Null),
            _ => Value::Null,
        };
        set_field(item, "target_fns", Value::Arr(vec![first]));
    }
    assert!(total >= 260, "total stays above the total floor: {total}");
    write_obligations(&path, &doc);
    let _ = gate_run(&root, &["--write"]);
    let append = gate_run(&root, &["--anchor-append"]);
    assert!(
        !append.status.success(),
        "anchor-append must refuse distinct below the floor of 130: {} / {}",
        stdout(&append),
        stderr(&append)
    );
    assert!(
        stderr(&append).contains("distinct target fn"),
        "{}",
        stderr(&append)
    );
    assert!(
        stderr(&append).contains("below the locked floor of 130"),
        "{}",
        stderr(&append)
    );
    let o = gate_run(&root, &[]);
    assert!(
        !o.status.success(),
        "collapsed-distinct registry must refuse"
    );
}

#[test]
fn obl2r_gate_big_segment_floor_redistribution_refused() {
    // S26b: move obligations out of big segment src_atlas_graph
    // (at least 50 extracted fn) down to 6 obligations, keeping
    // the total unchanged and every segment at or above 4. The
    // big-segment floor of 8 must refuse even after --write +
    // --anchor-append; lowering it to 4 lets the append pass.
    use mizan_tools_shared::json::Value;
    let root = gate_fixture("gate-big-floor");
    let (path, mut doc) = obligations_doc(&root);
    let items = obligation_items_mut(&mut doc);
    let total = items.len();
    let graph_count = items
        .iter()
        .filter(|i| get_field(i, "segment").and_then(Value::as_str) == Some("src_atlas_graph"))
        .count();
    assert!(graph_count > 6, "fixture graph obligations: {graph_count}");
    let mut to_move = graph_count - 6;
    for item in items.iter_mut() {
        if to_move == 0 {
            break;
        }
        if get_field(item, "segment").and_then(Value::as_str) == Some("src_atlas_graph") {
            set_field(item, "segment", Value::Str("src_hash".to_string()));
            to_move -= 1;
        }
    }
    assert_eq!(to_move, 0);
    assert!(total >= 260, "total unchanged above floor: {total}");
    write_obligations(&path, &doc);
    let _ = gate_run(&root, &["--write"]);
    let append = gate_run(&root, &["--anchor-append"]);
    assert!(
        !append.status.success(),
        "anchor-append must refuse a big segment below 8: {} / {}",
        stdout(&append),
        stderr(&append)
    );
    assert!(
        stderr(&append).contains("src_atlas_graph"),
        "{}",
        stderr(&append)
    );
    assert!(
        stderr(&append).contains("below the locked floor of 8 for big segments"),
        "{}",
        stderr(&append)
    );
    let o = gate_run(&root, &[]);
    assert!(!o.status.success(), "redistributed registry must refuse");
}

#[test]
fn obl2r_gate_anchor_unknown_field_refused() {
    // anchor_verify_chain / anchor_load strict schema: an unknown
    // field at anchor top level, in an entry, or an empty
    // external_anchor object refuses instead of being ignored;
    // the honest anchor verifies again after restore.
    use mizan_tools_shared::json::Value;
    let root = gate_fixture("gate-anchor-strict");
    let path = root.join("proof-map/atlas-anchor.json");
    let honest = std::fs::read_to_string(&path).unwrap();

    let mut doc = mizan_tools_shared::json::parse(&honest).unwrap();
    set_field(&mut doc, "bogus_field", Value::Int("1".to_string()));
    std::fs::write(
        &path,
        mizan_tools_shared::json::dumps(&doc, Some(2), false, false),
    )
    .unwrap();
    let o = gate_run(&root, &[]);
    assert!(
        !o.status.success(),
        "unknown top-level anchor field must refuse"
    );
    assert!(
        stderr(&o).contains("unknown field \"bogus_field\""),
        "{}",
        stderr(&o)
    );

    let mut doc = mizan_tools_shared::json::parse(&honest).unwrap();
    if let Value::Obj(pairs) = &mut doc {
        for (k, v) in pairs.iter_mut() {
            if k == "entries" {
                if let Value::Arr(entries) = v {
                    let last = entries.last_mut().unwrap();
                    set_field(last, "bogus_field", Value::Int("1".to_string()));
                }
            }
        }
    }
    std::fs::write(
        &path,
        mizan_tools_shared::json::dumps(&doc, Some(2), false, false),
    )
    .unwrap();
    let o = gate_run(&root, &[]);
    assert!(
        !o.status.success(),
        "unknown entry anchor field must refuse"
    );
    assert!(
        stderr(&o).contains("unknown field \"bogus_field\""),
        "{}",
        stderr(&o)
    );

    let mut doc = mizan_tools_shared::json::parse(&honest).unwrap();
    if let Value::Obj(pairs) = &mut doc {
        for (k, v) in pairs.iter_mut() {
            if k == "entries" {
                if let Value::Arr(entries) = v {
                    let last = entries.last_mut().unwrap();
                    set_field(last, "external_anchor", Value::Obj(Vec::new()));
                }
            }
        }
    }
    std::fs::write(
        &path,
        mizan_tools_shared::json::dumps(&doc, Some(2), false, false),
    )
    .unwrap();
    let o = gate_run(&root, &[]);
    assert!(
        !o.status.success(),
        "empty external_anchor object must refuse"
    );
    assert!(stderr(&o).contains("external_anchor"), "{}", stderr(&o));

    std::fs::write(&path, &honest).unwrap();
    let o = gate_run(&root, &[]);
    assert!(
        o.status.success(),
        "honest anchor must verify: {} / {}",
        stdout(&o),
        stderr(&o)
    );
}

#[test]
fn obl2r_gate_naming_inflation_earns_no_distinct() {
    // load_obligations naming-inflation guard: adding extracted
    // fn names (build, load_config, validate_graph) to an
    // obligation whose test body never names them earns no
    // distinct credit, and a fifth target_fn breaches the cap.
    use mizan_tools_shared::json::Value;
    let root = gate_fixture("gate-naming-inflation");
    let before = gate_run(&root, &[]);
    assert!(before.status.success(), "{}", stderr(&before));
    let distinct_of = |text: &str| -> usize {
        let marker = "distinct_target_fn=";
        let start = text.find(marker).unwrap() + marker.len();
        let rest = &text[start..];
        let end = rest.find('/').unwrap();
        rest[..end].parse().unwrap()
    };
    let distinct_before = distinct_of(&stdout(&before));

    let (path, mut doc) = obligations_doc(&root);
    for item in obligation_items_mut(&mut doc) {
        if get_field(item, "test").and_then(Value::as_str)
            == Some("obl2_graph_nid_kind_separates_identity")
        {
            set_field(
                item,
                "target_fns",
                Value::Arr(vec![
                    Value::Str("nid".to_string()),
                    Value::Str("build".to_string()),
                    Value::Str("load_config".to_string()),
                    Value::Str("validate_graph".to_string()),
                ]),
            );
        }
    }
    write_obligations(&path, &doc);
    // --write regenerates, then still reports the stale anchor
    // until the deliberate append; that refusal is expected here.
    let write_out = gate_run(&root, &["--write"]);
    assert!(
        stdout(&write_out).contains("wrote proof-map/atlas-selfbind-registry.json"),
        "{} / {}",
        stdout(&write_out),
        stderr(&write_out)
    );
    let append = gate_run(&root, &["--anchor-append"]);
    assert!(append.status.success(), "{}", stderr(&append));
    let after = gate_run(&root, &[]);
    assert!(after.status.success(), "{}", stderr(&after));
    assert_eq!(
        distinct_of(&stdout(&after)),
        distinct_before,
        "naming extracted fns outside the test body must not inflate distinct"
    );

    // A fifth target_fn breaches the per-obligation cap of 4.
    let (path, mut doc) = obligations_doc(&root);
    for item in obligation_items_mut(&mut doc) {
        if get_field(item, "test").and_then(Value::as_str)
            == Some("obl2_graph_nid_kind_separates_identity")
        {
            set_field(
                item,
                "target_fns",
                Value::Arr(vec![
                    Value::Str("nid".to_string()),
                    Value::Str("build".to_string()),
                    Value::Str("load_config".to_string()),
                    Value::Str("validate_graph".to_string()),
                    Value::Str("stem_str".to_string()),
                ]),
            );
        }
    }
    write_obligations(&path, &doc);
    let o = gate_run(&root, &[]);
    assert!(!o.status.success(), "five target_fns must refuse");
    assert!(stderr(&o).contains("above the cap of 4"), "{}", stderr(&o));
}
