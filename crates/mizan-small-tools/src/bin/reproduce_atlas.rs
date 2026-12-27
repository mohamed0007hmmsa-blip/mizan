//! Rust reproduce_atlas: [--root D] [--manifest F]
//! [--write-manifest F] [--verify-only] [--skip-lean] [--report F]
use mizan_small_tools::json::Value;
use mizan_small_tools::reproduce_atlas::{run, verify_manifest, write_manifest};
use std::path::PathBuf;
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut root, mut manifest, mut write, mut report) = (
        None::<String>,
        None::<String>,
        None::<String>,
        None::<String>,
    );
    let (mut verify_only, mut skip_lean) = (false, false);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--root" if i + 1 < args.len() => {
                root = Some(args[i + 1].clone());
                i += 2;
            }
            "--manifest" if i + 1 < args.len() => {
                manifest = Some(args[i + 1].clone());
                i += 2;
            }
            "--write-manifest" if i + 1 < args.len() => {
                write = Some(args[i + 1].clone());
                i += 2;
            }
            "--report" if i + 1 < args.len() => {
                report = Some(args[i + 1].clone());
                i += 2;
            }
            "--verify-only" => {
                verify_only = true;
                i += 1;
            }
            "--skip-lean" => {
                skip_lean = true;
                i += 1;
            }
            other => {
                eprintln!("unknown argument: {}", other);
                std::process::exit(2);
            }
        }
    }
    // Python default root: two levels above tools/code-atlas/*.py,
    // i.e. the rust/ tree. Rust binary: --root or MIZAN_RUST_ROOT or
    // discovery (declared).
    let root = mizan_small_tools::common::discover_root(root.as_deref());
    if let Some(out) = write {
        match write_manifest(&root, &PathBuf::from(&out)) {
            Ok(m) => {
                let n = m.as_obj().map(|o| o.len()).unwrap_or(0);
                println!(
                    "{}",
                    mizan_small_tools::json::obj(vec![
                        ("wrote", Value::Str(out)),
                        ("files", Value::int(n as i64))
                    ])
                    .dumps_flavor(
                        Some(1),
                        false,
                        true,
                        mizan_small_tools::json::Flavor::SmallTools
                    )
                );
                return;
            }
            Err(e) => {
                eprintln!("error: {}", e);
                std::process::exit(1);
            }
        }
    }
    if verify_only {
        let Some(mp) = manifest else {
            eprintln!("--verify-only needs --manifest");
            std::process::exit(2);
        };
        let result = verify_manifest(&root, &PathBuf::from(mp));
        println!(
            "{}",
            result.dumps_flavor(
                Some(1),
                false,
                true,
                mizan_small_tools::json::Flavor::SmallTools
            )
        );
        std::process::exit(if result.get("ok").map(|v| v.truthy()).unwrap_or(false) {
            0
        } else {
            1
        });
    }
    let result = run(
        &root,
        manifest.as_deref().map(PathBuf::from).as_deref(),
        skip_lean,
    );
    println!(
        "{}",
        result.dumps_flavor(
            Some(1),
            false,
            true,
            mizan_small_tools::json::Flavor::SmallTools
        )
    );
    if let Some(rp) = report {
        let _ = std::fs::write(
            &rp,
            result.dumps_flavor(
                Some(1),
                false,
                true,
                mizan_small_tools::json::Flavor::SmallTools,
            ) + "\n",
        );
    }
    std::process::exit(if result.get("ok").map(|v| v.truthy()).unwrap_or(false) {
        0
    } else {
        1
    });
}
