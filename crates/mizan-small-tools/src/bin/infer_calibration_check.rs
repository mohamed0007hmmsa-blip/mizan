//! Rust infer_calibration_check: `[path]`. Python ignores argv and
//! always reads the default run file; accepting an optional path is
//! a declared superset (default identical).
use mizan_small_tools::common::discover_root;
use std::path::PathBuf;
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let path = if let Some(p) = args.first() {
        PathBuf::from(p)
    } else {
        discover_root(None).join("runs/sol-all-branches-20261220.jsonl")
    };
    match mizan_small_tools::infer::report(&path) {
        Ok(r) => println!(
            "{}",
            r.dumps_flavor(
                Some(2),
                false,
                true,
                mizan_small_tools::json::Flavor::SmallTools
            )
        ),
        Err(e) => {
            eprintln!("error: {}", e);
            std::process::exit(1);
        }
    }
}
