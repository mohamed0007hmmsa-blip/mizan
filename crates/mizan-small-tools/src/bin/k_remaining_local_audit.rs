//! Rust k_remaining_local_audit: [--rust-root R] [--parent-runs D]
use mizan_small_tools::common::discover_root;
use std::path::PathBuf;
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut root_arg, mut parent_runs) = (None::<String>, None::<String>);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--rust-root" if i + 1 < args.len() => {
                root_arg = Some(args[i + 1].clone());
                i += 2;
            }
            "--parent-runs" if i + 1 < args.len() => {
                parent_runs = Some(args[i + 1].clone());
                i += 2;
            }
            other => {
                eprintln!("unknown argument: {}", other);
                std::process::exit(2);
            }
        }
    }
    let root = discover_root(root_arg.as_deref());
    let report = mizan_small_tools::k_audit::report(
        &root,
        parent_runs.as_deref().map(PathBuf::from).as_deref(),
    );
    println!(
        "{}",
        report.dumps_flavor(
            Some(2),
            true,
            false,
            mizan_small_tools::json::Flavor::SmallTools
        )
    );
}
