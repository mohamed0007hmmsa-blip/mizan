//! Rust independent_reproduction: [--root RUST_ROOT]
//! READ leg routed to the read-leg binary (MIZAN_READ_BIN or a
//! sibling `read-leg` next to this executable).
use mizan_small_tools::common::discover_root;
use mizan_small_tools::independent::{main_report, Ctx};
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut root_arg: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--root" && i + 1 < args.len() {
            root_arg = Some(args[i + 1].clone());
            i += 2;
        } else {
            eprintln!("usage: independent_reproduction [--root RUST_ROOT]");
            std::process::exit(2);
        }
    }
    let root = discover_root(root_arg.as_deref());
    let ctx = Ctx {
        bin: Ctx::find_bin(&root),
        read_bin: Ctx::find_read_bin(),
        root,
    };
    match main_report(&ctx) {
        Ok(report) => {
            println!(
                "{}",
                report.dumps_flavor(
                    Some(1),
                    true,
                    false,
                    mizan_small_tools::json::Flavor::SmallTools
                )
            );
            let ok = report
                .get("tamper_all_detected")
                .map(|v| v.truthy())
                .unwrap_or(false)
                && report
                    .get("unexplained_discrepancies")
                    .and_then(|v| v.as_arr())
                    .map(|a| a.is_empty())
                    .unwrap_or(false);
            std::process::exit(if ok { 0 } else { 1 });
        }
        Err(e) => {
            eprintln!("error: {}", e);
            std::process::exit(1);
        }
    }
}
