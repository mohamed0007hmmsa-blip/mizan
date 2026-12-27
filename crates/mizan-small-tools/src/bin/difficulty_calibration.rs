//! Rust difficulty_calibration: [--root RUST_ROOT]
use mizan_small_tools::common::discover_root;
use mizan_small_tools::difficulty::{fresh_analysis, saved_analysis};
use mizan_small_tools::json::Value;
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut root_arg: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--root" && i + 1 < args.len() {
            root_arg = Some(args[i + 1].clone());
            i += 2;
        } else {
            eprintln!("usage: difficulty_calibration [--root RUST_ROOT]");
            std::process::exit(2);
        }
    }
    let root = discover_root(root_arg.as_deref());
    let bin = root.join("target/release/symbol-engine");
    if !bin.exists() {
        println!(
            "{}",
            mizan_small_tools::json::obj(vec![(
                "error",
                Value::Str(format!("engine binary missing: {}", bin.display()))
            )])
            .dumps_flavor(
                None,
                false,
                true,
                mizan_small_tools::json::Flavor::SmallTools
            )
        );
        std::process::exit(1);
    }
    match saved_analysis(&root) {
        Ok(saved) => {
            let result = mizan_small_tools::json::obj(vec![
                ("saved", saved),
                ("fresh", fresh_analysis(&bin)),
            ]);
            println!(
                "{}",
                result.dumps_flavor(
                    Some(1),
                    false,
                    false,
                    mizan_small_tools::json::Flavor::SmallTools
                )
            );
        }
        Err(e) => {
            eprintln!("error: {}", e);
            std::process::exit(1);
        }
    }
}
