//! Rust bayes_calibration_check: `[path]` (default root runs file).
use mizan_small_tools::common::discover_root;
use std::path::PathBuf;
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let path = if let Some(p) = args.first() {
        PathBuf::from(p)
    } else {
        discover_root(None).join("runs/sol-all-branches-20261220.jsonl")
    };
    match mizan_small_tools::bayes::report(&path) {
        Ok(r) => println!(
            "{}",
            r.dumps_flavor(
                Some(1),
                true,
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
