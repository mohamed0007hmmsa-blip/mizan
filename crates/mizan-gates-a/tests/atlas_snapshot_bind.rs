//! Integration tests for atlas_snapshot_bind (rungs
//! atlasdepth14/15): create/verify/integrate-check/gen-obligations
//! on a synthetic 42-file bound set, every B1 tamper class refused
//! by name, B2 drift classes refused and enumerated, deterministic
//! call-graph generation, and verify-flips honest derivation plus
//! forged-record classes refused by name.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const BOUND: [&str; 42] = [
    "crates/mizan-atlas-tools/src/argparse.rs",
    "crates/mizan-atlas-tools/src/atlas_contract.rs",
    "crates/mizan-atlas-tools/src/atlas_gate.rs",
    "crates/mizan-atlas-tools/src/atlas_graph.rs",
    "crates/mizan-atlas-tools/src/atlas_impact.rs",
    "crates/mizan-atlas-tools/src/atlas_items.rs",
    "crates/mizan-atlas-tools/src/atlas_modes.rs",
    "crates/mizan-atlas-tools/src/atlas_premise.rs",
    "crates/mizan-atlas-tools/src/atlas_repair.rs",
    "crates/mizan-atlas-tools/src/atlas_toml.rs",
    "crates/mizan-atlas-tools/src/atlas_write.rs",
    "crates/mizan-atlas-tools/src/bin/atlas_remote_diff.rs",
    "crates/mizan-atlas-tools/src/bin/code_atlas.rs",
    "crates/mizan-atlas-tools/src/bin/gen_code_map.rs",
    "crates/mizan-atlas-tools/src/globmatch.rs",
    "crates/mizan-atlas-tools/src/hash.rs",
    "crates/mizan-atlas-tools/src/json.rs",
    "crates/mizan-atlas-tools/src/lib.rs",
    "crates/mizan-atlas-tools/src/py.rs",
    "crates/mizan-atlas-tools/src/toml.rs",
    "crates/mizan-atlas-tools/tests/atlas_cli.rs",
    "crates/mizan-atlas-tools/tests/atlas_repair.rs",
    "crates/mizan-atlas-tools/tests/ported_atlas_remote_diff.rs",
    "crates/mizan-atlas-tools/src/atlas_general_gate.rs",
    "crates/mizan-atlas-tools/src/bin/atlas_general_gate.rs",
    "crates/mizan-atlas-tools/tests/atlas_behavioral_binding.rs",
    "crates/mizan-atlas-tools/tests/atlas_general_gate_cli.rs",
    "crates/mizan-atlas-tools/tests/atlas_general_gate_oracle.rs",
    "crates/mizan-atlas-tools/tests/atlas_obligations.rs",
    "crates/mizan-atlas-tools/tests/atlas_obligations_lib.rs",
    "crates/mizan-atlas-tools/tests/atlas_obligations_rung2.rs",
    "crates/mizan-atlas-tools/tests/atlas_partition_binding.rs",
    "crates/mizan-atlas-tools/tests/atlas_scoped_binding.rs",
    "crates/mizan-small-tools/src/reproduce_atlas.rs",
    "crates/mizan-small-tools/src/bin/reproduce_atlas.rs",
    "crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs",
    "proof-map/proof-map.json",
    "proof-map/atlas-selfbind-registry.json",
    "proof-map/ATLAS-SELFBIND-EXPLANATION.md",
    "lean/AtlasSelfBind.lean",
    "proof-map/atlas-anchor.json",
    "crates/mizan-gates-a/atlas-obligations.json",
];

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_root(tag: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!(
        "atlas-snapshot-bind-test-{}-{tag}-{n}",
        std::process::id()
    ));
    let _ = remove_tree(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn remove_tree(dir: &Path) -> std::io::Result<()> {
    fn rec(cur: &Path) {
        if let Ok(md) = std::fs::symlink_metadata(cur) {
            let _ = std::fs::set_permissions(
                cur,
                std::fs::Permissions::from_mode(if md.is_dir() { 0o755 } else { 0o644 }),
            );
            if md.is_dir() && !md.file_type().is_symlink() {
                if let Ok(rd) = std::fs::read_dir(cur) {
                    for e in rd.filter_map(|e| e.ok()) {
                        rec(&e.path());
                    }
                }
            }
        }
    }
    rec(dir);
    std::fs::remove_dir_all(dir)
}

fn write(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).unwrap();
    }
    std::fs::write(path, content).unwrap();
}

/// Synthetic live root: every segment has one unique fn; the
/// obligations test segment mentions/calls argparse's fn.
fn make_live(root: &Path) {
    for (i, rel) in BOUND.iter().enumerate() {
        let content = match *rel {
            "proof-map/atlas-selfbind-registry.json" => {
                let segs: Vec<String> = BOUND[..36].iter().map(|s| format!("\"{s}\"")).collect();
                // Bindings with non-matching sha: extraction check
                // only applies when binding sha matches snapshot.
                let bindings: Vec<String> = BOUND[..36]
                    .iter()
                    .map(|s| {
                        format!(
                            "{{\"source\":\"{s}\",\"sha256\":\"{}\",\"fn_count\":1}}",
                            "0".repeat(64)
                        )
                    })
                    .collect();
                format!(
                    "{{\"denominator_segments\":[{}],\"bindings\":[{}]}}",
                    segs.join(","),
                    bindings.join(",")
                )
            }
            "proof-map/atlas-anchor.json" => {
                "{\"entries\":[{\"external_anchor\":null}]}".to_string()
            }
            "crates/mizan-gates-a/atlas-obligations.json" => "{\"obligations\":[]}".to_string(),
            "crates/mizan-atlas-tools/tests/atlas_obligations.rs" => {
                "#[test]\nfn obl_synthetic() {\n    assert_eq!(unique_fn_0(), 41);\n}\n".to_string()
            }
            "crates/mizan-atlas-tools/src/argparse.rs" => {
                "pub fn unique_fn_0() -> usize {\n    let base = 40;\n    base + 1\n}\n".to_string()
            }
            _ if rel.ends_with(".rs") => {
                format!("pub fn unique_fn_{i}() -> usize {{\n    {i} + 1\n}}\n")
            }
            _ => format!("synthetic {rel}\n"),
        };
        write(&root.join(rel), &content);
    }
}

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_atlas_snapshot_bind"))
        .args(args)
        .output()
        .unwrap()
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Create a snapshot; return (snapshot dir, fingerprint).
fn create_snapshot(base: &Path) -> (PathBuf, String) {
    let live = base.join("live");
    let out_root = base.join("out");
    make_live(&live);
    let out = run(&[
        "create",
        "--live-root",
        live.to_str().unwrap(),
        "--out-root",
        out_root.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "create failed: {}", stdout(&out));
    let text = stdout(&out);
    assert!(text.contains("42/42"), "{text}");
    let fp = text
        .split("fingerprint=")
        .nth(1)
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .to_string();
    let snap = out_root.join(format!("snapshot-{}", &fp[..32]));
    assert!(snap.is_dir());
    (snap, fp)
}

/// Writable copy of a snapshot (modes reset read-only after edit
/// by `reseal`, unless the tamper class is the writable bit itself).
fn copy_snapshot(snap: &Path, dest: &Path) {
    fn rec(src: &Path, dst: &Path) {
        let md = std::fs::symlink_metadata(src).unwrap();
        if md.is_dir() {
            std::fs::create_dir_all(dst).unwrap();
            for e in std::fs::read_dir(src).unwrap().filter_map(|e| e.ok()) {
                rec(&e.path(), &dst.join(e.file_name()));
            }
        } else {
            std::fs::copy(src, dst).unwrap();
            std::fs::set_permissions(dst, std::fs::Permissions::from_mode(0o644)).unwrap();
        }
    }
    rec(snap, dest);
}

fn reseal(dir: &Path) {
    fn rec(cur: &Path) {
        let md = std::fs::symlink_metadata(cur).unwrap();
        if md.is_dir() && !md.file_type().is_symlink() {
            for e in std::fs::read_dir(cur).unwrap().filter_map(|e| e.ok()) {
                rec(&e.path());
            }
            std::fs::set_permissions(cur, std::fs::Permissions::from_mode(0o555)).unwrap();
        } else if md.is_file() {
            std::fs::set_permissions(cur, std::fs::Permissions::from_mode(0o444)).unwrap();
        }
    }
    rec(dir);
}

fn verify(dir: &Path, fp: &str) -> Output {
    run(&[
        "verify",
        "--snapshot",
        dir.to_str().unwrap(),
        "--expect-fingerprint",
        fp,
    ])
}

#[test]
fn create_verify_integrate_honest() {
    let base = temp_root("honest");
    let (snap, fp) = create_snapshot(&base);
    let out = verify(&snap, &fp);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(stdout(&out).contains("42/42"));
    // Re-create is EXISTING-VERIFIED, never overwrite.
    let out = run(&[
        "create",
        "--live-root",
        base.join("live").to_str().unwrap(),
        "--out-root",
        base.join("out").to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("EXISTING-VERIFIED"),
        "{}",
        stdout(&out)
    );
    // 0-drift integrate-check with locked wording.
    let out = run(&[
        "integrate-check",
        "--snapshot",
        snap.to_str().unwrap(),
        "--live-root",
        base.join("live").to_str().unwrap(),
        "--expect-fingerprint",
        &fp,
    ]);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("INTEGRATION-ELIGIBLE 0/42 drift"),
        "{}",
        stdout(&out)
    );
    // Wrong expected fingerprint refused.
    let out = verify(&snap, &"0".repeat(64));
    assert!(!out.status.success());
    assert!(
        stdout(&out).contains("FAIL fingerprint-mismatch"),
        "{}",
        stdout(&out)
    );
    let _ = remove_tree(&base);
}

#[test]
fn tamper_classes_refused_named() {
    let base = temp_root("tamper");
    let (snap, fp) = create_snapshot(&base);
    let victim = format!("files/{}", BOUND[0]);

    // Honest control copy verifies.
    let control = base.join(format!("control/snapshot-{}", &fp[..32]));
    copy_snapshot(&snap, &control);
    reseal(&control);
    let out = verify(&control, &fp);
    assert!(out.status.success(), "control: {}", stdout(&out));

    let cases: Vec<(&str, Box<dyn Fn(&Path)>)> = vec![
        (
            "tamper",
            Box::new(|d: &Path| {
                let p = d.join("files").join(BOUND[0]);
                let mut data = std::fs::read(&p).unwrap();
                data[0] ^= 1;
                std::fs::write(&p, data).unwrap();
            }),
        ),
        (
            "missing",
            Box::new(|d: &Path| {
                std::fs::remove_file(d.join("files").join(BOUND[0])).unwrap();
            }),
        ),
        (
            "extra",
            Box::new(|d: &Path| {
                write(&d.join("files/extra.txt"), "x");
            }),
        ),
        (
            "symlink",
            Box::new(|d: &Path| {
                let p = d.join("files").join(BOUND[0]);
                let target = d.join("files").join(BOUND[1]);
                std::fs::remove_file(&p).unwrap();
                std::os::unix::fs::symlink(&target, &p).unwrap();
            }),
        ),
        (
            "manifest-edit",
            Box::new(|d: &Path| {
                let p = d.join("MANIFEST.tsv");
                let mut data = std::fs::read(&p).unwrap();
                data.push(b'\n');
                std::fs::write(&p, data).unwrap();
            }),
        ),
        (
            "writable",
            Box::new(|d: &Path| {
                // reseal skipped by caller flag below via class name.
                let p = d.join("files").join(BOUND[0]);
                std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o644)).unwrap();
            }),
        ),
    ];
    for (class, mutate) in cases {
        let dir = base.join(format!("case-{class}/snapshot-{}", &fp[..32]));
        copy_snapshot(&snap, &dir);
        mutate(&dir);
        if class != "writable" {
            reseal(&dir);
        } else {
            // Seal everything except the victim file.
            reseal(&dir);
            let p = dir.join("files").join(BOUND[0]);
            std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o644)).unwrap();
        }
        let out = verify(&dir, &fp);
        assert!(!out.status.success(), "{class} accepted: {}", stdout(&out));
        assert!(
            stdout(&out).contains(&format!("FAIL {class}:")),
            "{class} misnamed (victim {victim}): {}",
            stdout(&out)
        );
    }

    // Fingerprint rename: wrong dir prefix.
    let dir = base.join(format!("case-rename/snapshot-{}", "0".repeat(32)));
    copy_snapshot(&snap, &dir);
    reseal(&dir);
    let out = verify(&dir, &fp);
    assert!(!out.status.success());
    assert!(
        stdout(&out).contains("FAIL fingerprint-rename:"),
        "{}",
        stdout(&out)
    );

    // Hardlink to the live file.
    let dir = base.join(format!("case-hardlink/snapshot-{}", &fp[..32]));
    copy_snapshot(&snap, &dir);
    let p = dir.join("files").join(BOUND[0]);
    std::fs::remove_file(&p).unwrap();
    std::fs::hard_link(base.join("live").join(BOUND[0]), &p).unwrap();
    reseal(&dir);
    let out = verify(&dir, &fp);
    assert!(!out.status.success(), "hardlink accepted: {}", stdout(&out));
    assert!(stdout(&out).contains("FAIL hardlink:"), "{}", stdout(&out));
    let _ = remove_tree(&base);
}

#[test]
fn integrate_drift_missing_symlink_refused() {
    let base = temp_root("drift");
    let (snap, fp) = create_snapshot(&base);
    let live = base.join("live");
    let integrate = |live: &Path| {
        run(&[
            "integrate-check",
            "--snapshot",
            snap.to_str().unwrap(),
            "--live-root",
            live.to_str().unwrap(),
            "--expect-fingerprint",
            &fp,
        ])
    };
    // Drifted bound file.
    let p = live.join(BOUND[0]);
    let orig = std::fs::read_to_string(&p).unwrap();
    std::fs::write(&p, format!("{orig}// drift\n")).unwrap();
    let out = integrate(&live);
    assert!(!out.status.success());
    assert!(
        stdout(&out).contains(&format!("DRIFT {}", BOUND[0])),
        "{}",
        stdout(&out)
    );
    assert!(
        stdout(&out).contains("FAIL integrate-drift:1/42"),
        "{}",
        stdout(&out)
    );
    // Missing live bound file.
    std::fs::remove_file(&p).unwrap();
    let out = integrate(&live);
    assert!(!out.status.success());
    assert!(stdout(&out).contains("live=MISSING"), "{}", stdout(&out));
    // Symlink live bound file.
    std::os::unix::fs::symlink(live.join(BOUND[1]), &p).unwrap();
    let out = integrate(&live);
    assert!(!out.status.success());
    assert!(stdout(&out).contains("live=SYMLINK"), "{}", stdout(&out));
    let _ = remove_tree(&base);
}

#[test]
fn create_refuses_forged_anchor_and_shrunk_registry() {
    let base = temp_root("refuse");
    let live = base.join("live");
    make_live(&live);
    write(
        &live.join("proof-map/atlas-anchor.json"),
        "{\"entries\":[{\"external_anchor\":{\"root\":\"x\"}}]}",
    );
    let out = run(&[
        "create",
        "--live-root",
        live.to_str().unwrap(),
        "--out-root",
        base.join("out").to_str().unwrap(),
    ]);
    assert!(!out.status.success());
    assert!(
        stdout(&out).contains("FAIL external-anchor:"),
        "{}",
        stdout(&out)
    );

    let live2 = base.join("live2");
    make_live(&live2);
    write(
        &live2.join("proof-map/atlas-selfbind-registry.json"),
        "{\"denominator_segments\":[],\"bindings\":[]}",
    );
    let out = run(&[
        "create",
        "--live-root",
        live2.to_str().unwrap(),
        "--out-root",
        base.join("out2").to_str().unwrap(),
    ]);
    assert!(!out.status.success());
    assert!(
        stdout(&out).contains("FAIL registry-denominator:"),
        "{}",
        stdout(&out)
    );
    let _ = remove_tree(&base);
}

#[test]
fn gen_obligations_deterministic_with_candidate() {
    let base = temp_root("gen");
    let (snap, fp) = create_snapshot(&base);
    let out1 = base.join("c1.jsonl");
    let out2 = base.join("c2.jsonl");
    for out_path in [&out1, &out2] {
        let out = run(&[
            "gen-obligations",
            "--snapshot",
            snap.to_str().unwrap(),
            "--expect-fingerprint",
            &fp,
            "--out",
            out_path.to_str().unwrap(),
        ]);
        // Synthetic floors: F=36, floor_obl=260, O=0, need=260,
        // candidates << need, so B3 shortfall refusal is correct;
        // the file is still written deterministically.
        assert!(!out.status.success(), "{}", stdout(&out));
        assert!(
            stdout(&out).contains("FLOORS F=36 O=0 D=0"),
            "{}",
            stdout(&out)
        );
        assert!(
            stdout(&out).contains("FAIL candidate-shortfall:"),
            "{}",
            stdout(&out)
        );
    }
    let a = std::fs::read(&out1).unwrap();
    let b = std::fs::read(&out2).unwrap();
    assert_eq!(a, b, "generation not byte-identical");
    let text = String::from_utf8(a).unwrap();
    assert!(text.contains("\"fn\":\"unique_fn_0\""), "{text}");
    assert!(text.contains("\"test\":\"obl_synthetic\""), "{text}");
    assert!(text.contains("\"id\":\"gen-"), "{text}");
    let _ = remove_tree(&base);
}

fn sha256_hex(data: &[u8]) -> String {
    use std::io::Write;
    let mut child = Command::new("sha256sum")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.as_mut().unwrap().write_all(data).unwrap();
    let out = child.wait_with_output().unwrap();
    String::from_utf8_lossy(&out.stdout)
        .split_whitespace()
        .next()
        .unwrap()
        .to_string()
}

fn json_field(line: &str, key: &str) -> String {
    let pat = format!("\"{key}\":\"");
    let start = line.find(&pat).unwrap() + pat.len();
    let mut out = String::new();
    let mut chars = line[start..].chars();
    loop {
        match chars.next().unwrap() {
            '"' => break,
            '\\' => match chars.next().unwrap() {
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                c => out.push(c),
            },
            c => out.push(c),
        }
    }
    out
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
}

/// Honest counted flip record for one candidate line, plus the
/// three leg output files under `outputs`.
fn counted_record(base: &Path, snap: &Path, cand_line: &str, order: usize) -> String {
    let id = json_field(cand_line, "id");
    let segment = json_field(cand_line, "segment");
    let find = json_field(cand_line, "find");
    let replace = json_field(cand_line, "replace");
    let seg_text = std::fs::read_to_string(snap.join("files").join(&segment)).unwrap();
    let snapshot_sha = sha256_hex(seg_text.as_bytes());
    let faulted = seg_text.replacen(&find, &replace, 1);
    let faulted_sha = sha256_hex(faulted.as_bytes());
    let outputs = base.join("outputs");
    std::fs::create_dir_all(&outputs).unwrap();
    let ok = "test obl_synthetic ... ok\ntest result: ok. 1 passed; 0 failed\n";
    let failed = "test obl_synthetic ... FAILED\ntest result: FAILED. 0 passed; 1 failed\n";
    write(&outputs.join(format!("{id}-baseline.txt")), ok);
    write(&outputs.join(format!("{id}-fault.txt")), failed);
    write(&outputs.join(format!("{id}-repass.txt")), ok);
    format!(
        "{{\"id\":\"{id}\",\"classification\":\"counted\",\"attempt_order\":{order},\"segment\":\"{}\",\"fn\":\"{}\",\"test_file\":\"{}\",\"test\":\"{}\",\"distance\":1,\"snapshot_sha256\":\"{snapshot_sha}\",\"faulted_sha256\":\"{faulted_sha}\",\"reverted_sha256\":\"{snapshot_sha}\",\"baseline_exit\":0,\"fault_exit\":101,\"repass_exit\":0,\"baseline_output\":\"{id}-baseline.txt\",\"baseline_output_sha256\":\"{}\",\"fault_output\":\"{id}-fault.txt\",\"fault_output_sha256\":\"{}\",\"repass_output\":\"{id}-repass.txt\",\"repass_output_sha256\":\"{}\"}}",
        json_escape(&segment),
        json_field(cand_line, "fn"),
        json_field(cand_line, "test_file"),
        json_field(cand_line, "test"),
        sha256_hex(ok.as_bytes()),
        sha256_hex(failed.as_bytes()),
        sha256_hex(ok.as_bytes()),
    )
}

fn skipped_record(cand_line: &str, order: usize) -> String {
    format!(
        "{{\"id\":\"{}\",\"classification\":\"skipped-cap\",\"attempt_order\":{order},\"segment\":\"{}\",\"fn\":\"{}\",\"test_file\":\"{}\",\"test\":\"{}\",\"distance\":1}}",
        json_field(cand_line, "id"),
        json_escape(&json_field(cand_line, "segment")),
        json_field(cand_line, "fn"),
        json_field(cand_line, "test_file"),
        json_field(cand_line, "test"),
    )
}

#[test]
fn verify_flips_honest_and_forged_classes_refused() {
    let base = temp_root("verify-flips");
    let (snap, fp) = create_snapshot(&base);
    let cands_path = base.join("candidates.jsonl");
    let out = run(&[
        "gen-obligations",
        "--snapshot",
        snap.to_str().unwrap(),
        "--expect-fingerprint",
        &fp,
        "--out",
        cands_path.to_str().unwrap(),
    ]);
    // Synthetic pool is below locked pool bars; file still written.
    assert!(!out.status.success(), "{}", stdout(&out));
    let cands_text = std::fs::read_to_string(&cands_path).unwrap();
    let cand_lines: Vec<&str> = cands_text.lines().collect();
    assert_eq!(cand_lines.len(), 2, "{cands_text}");
    assert!(cands_text.contains("\"distance\":1"), "{cands_text}");
    assert!(
        cands_text.contains("\"mutation_class\":\"numeric\""),
        "{cands_text}"
    );
    assert!(
        cands_text.contains("\"mutation_class\":\"arithmetic\""),
        "{cands_text}"
    );

    let verify_flips = |cands: &Path, flips: &Path| {
        run(&[
            "verify-flips",
            "--snapshot",
            snap.to_str().unwrap(),
            "--expect-fingerprint",
            &fp,
            "--candidates",
            cands.to_str().unwrap(),
            "--flip-results",
            flips.to_str().unwrap(),
            "--outputs",
            base.join("outputs").to_str().unwrap(),
        ])
    };
    // Honest: first candidate counted, second skipped-cap (same
    // (segment, fn) target already counted, distinct credit 1).
    let honest = format!(
        "{}\n{}\n",
        counted_record(&base, &snap, cand_lines[0], 1),
        skipped_record(cand_lines[1], 2)
    );
    let flips_path = base.join("flip-results.jsonl");
    write(&flips_path, &honest);
    let out = verify_flips(&cands_path, &flips_path);
    assert!(
        out.status.success(),
        "honest verify-flips: {}",
        stdout(&out)
    );
    assert!(
        stdout(&out)
            .contains("counted 1/1 segments 1 O+counted 1/260 D+counted 1/130 floors not met"),
        "{}",
        stdout(&out)
    );

    let first_id = json_field(cand_lines[0], "id");
    let cases: Vec<(&str, String, String)> = vec![
        // (expected class, candidates text, flip text)
        (
            "survivor-as-counted",
            cands_text.clone(),
            honest.replace("\"fault_exit\":101", "\"fault_exit\":0"),
        ),
        (
            "compile-error-as-fail",
            cands_text.clone(),
            {
                // Fault output becomes a compile error; hash updated
                // so only the marker classification can refuse it.
                let bad = "error[E0308]: mismatched types\nerror: could not compile `x`\n";
                write(
                    &base.join(format!("outputs/{first_id}-fault.txt")),
                    bad,
                );
                honest.replace(
                    &sha256_hex(
                        b"test obl_synthetic ... FAILED\ntest result: FAILED. 0 passed; 1 failed\n",
                    ),
                    &sha256_hex(bad.as_bytes()),
                )
            },
        ),
        (
            "unflipped",
            cands_text.clone(),
            honest.replace(",\"repass_exit\":0", ""),
        ),
        (
            "hash-mismatch",
            cands_text.clone(),
            honest.replace(
                &format!("\"faulted_sha256\":\"{}\"", {
                    let seg = json_field(cand_lines[0], "segment");
                    let seg_text =
                        std::fs::read_to_string(snap.join("files").join(&seg)).unwrap();
                    sha256_hex(
                        seg_text
                            .replacen(
                                &json_field(cand_lines[0], "find"),
                                &json_field(cand_lines[0], "replace"),
                                1,
                            )
                            .as_bytes(),
                    )
                }),
                &format!("\"faulted_sha256\":\"{}\"", "0".repeat(64)),
            ),
        ),
        (
            "output-hash-mismatch",
            cands_text.clone(),
            honest.replace(
                &sha256_hex(b"test obl_synthetic ... ok\ntest result: ok. 1 passed; 0 failed\n"),
                &"0".repeat(64),
            ),
        ),
        (
            "unknown-id",
            cands_text.clone(),
            format!(
                "{honest}{{\"id\":\"gen-0000000000000000\",\"classification\":\"counted\",\"attempt_order\":3}}\n"
            ),
        ),
        (
            "duplicate-record",
            cands_text.clone(),
            format!("{honest}{}", honest.lines().next().unwrap()),
        ),
        (
            "renamed-duplicate",
            cands_text.clone(),
            format!(
                "{}\n{}\n",
                counted_record(&base, &snap, cand_lines[0], 1),
                counted_record(&base, &snap, cand_lines[1], 2)
            ),
        ),
        (
            "forged-id",
            cands_text.replace(&first_id, "gen-1111111111111111"),
            honest.clone(),
        ),
        (
            "baseline-excluded-counted",
            cands_text.clone(),
            format!(
                "{{\"id\":\"{first_id}\",\"classification\":\"baseline-excluded\",\"segment\":\"{}\",\"fn\":\"{}\",\"test_file\":\"{}\",\"test\":\"{}\",\"distance\":1,\"baseline_exit\":101,\"baseline_output\":\"{first_id}-baseline.txt\",\"baseline_output_sha256\":\"{}\"}}\n{honest}",
                json_escape(&json_field(cand_lines[0], "segment")),
                json_field(cand_lines[0], "fn"),
                json_field(cand_lines[0], "test_file"),
                json_field(cand_lines[0], "test"),
                sha256_hex(b"test obl_synthetic ... ok\ntest result: ok. 1 passed; 0 failed\n"),
            ),
        ),
    ];
    for (class, cands, flips) in cases {
        // Restore honest fault output except for the compile-error
        // case, which mutated it as part of the attack.
        let failed = "test obl_synthetic ... FAILED\ntest result: FAILED. 0 passed; 1 failed\n";
        if class == "compile-error-as-fail" {
            let bad = "error[E0308]: mismatched types\nerror: could not compile `x`\n";
            write(&base.join(format!("outputs/{first_id}-fault.txt")), bad);
        } else {
            write(&base.join(format!("outputs/{first_id}-fault.txt")), failed);
        }
        let cpath = base.join(format!("cands-{class}.jsonl"));
        let fpath = base.join(format!("flips-{class}.jsonl"));
        write(&cpath, &cands);
        write(&fpath, &flips);
        let out = verify_flips(&cpath, &fpath);
        assert!(!out.status.success(), "{class} accepted: {}", stdout(&out));
        assert!(
            stdout(&out).contains(&format!("FAIL {class}:")),
            "{class} misnamed: {}",
            stdout(&out)
        );
        write(&base.join(format!("outputs/{first_id}-fault.txt")), failed);
    }
    let _ = remove_tree(&base);
}
