//! check_axiom_gate: full-corpus-capable Lean axiom gate.
//! Usage:
//!   check_axiom_gate --dir DIR --allowlist allowlist.json
//!                    [--lean PATH] [--lean-version 4.36.0]
//!                    [--out report.json] [--jobs N]
//!                    [--timeout-secs N] [--keep-audit DIR]
//!                    [--no-stale-check] [--quiet]
//!   check_axiom_gate --file FILE.lean --allowlist allowlist.json ...
//! Exit: 0 pass, 1 violations, 2 usage/internal error (fail closed).
//! --no-stale-check is for declared subset runs only; it is recorded
//! in the report and printed, never silent.

use mizan_gates_a::axiom_gate::{
    find_lean, lean_version, parse_allowlist, run_gate, GateConfig, DEFAULT_LEAN_VERSION,
};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut dir: Option<PathBuf> = None;
    let mut file: Option<PathBuf> = None;
    let mut allowlist_path: Option<PathBuf> = None;
    let mut lean: Option<PathBuf> = None;
    let mut lean_version_pin = DEFAULT_LEAN_VERSION.to_string();
    let mut out: Option<PathBuf> = None;
    let mut jobs = 4usize;
    let mut timeout_secs = 600u64;
    let mut keep_audit: Option<PathBuf> = None;
    let mut stale_check = true;
    let mut quiet = false;

    let mut i = 0;
    let take = |i: &mut usize, name: &str| -> Result<String, String> {
        *i += 1;
        args.get(*i)
            .cloned()
            .ok_or_else(|| format!("{name} needs a value"))
    };
    while i < args.len() {
        let a = args[i].as_str();
        let r: Result<(), String> = (|| {
            match a {
                "--dir" => dir = Some(PathBuf::from(take(&mut i, a)?)),
                "--file" => file = Some(PathBuf::from(take(&mut i, a)?)),
                "--allowlist" => allowlist_path = Some(PathBuf::from(take(&mut i, a)?)),
                "--lean" => lean = Some(PathBuf::from(take(&mut i, a)?)),
                "--lean-version" => lean_version_pin = take(&mut i, a)?,
                "--out" => out = Some(PathBuf::from(take(&mut i, a)?)),
                "--jobs" => {
                    jobs = take(&mut i, a)?
                        .parse()
                        .map_err(|_| "--jobs not a number")?;
                }
                "--timeout-secs" => {
                    timeout_secs = take(&mut i, a)?
                        .parse()
                        .map_err(|_| "--timeout-secs not a number")?;
                }
                "--keep-audit" => keep_audit = Some(PathBuf::from(take(&mut i, a)?)),
                "--no-stale-check" => stale_check = false,
                "--quiet" => quiet = true,
                "--help" | "-h" => {
                    println!("check_axiom_gate --dir DIR|--file FILE --allowlist JSON [--lean PATH] [--jobs N] [--out report.json] [--no-stale-check]");
                    std::process::exit(0);
                }
                other => return Err(format!("unknown argument: {other}")),
            }
            Ok(())
        })();
        if let Err(e) = r {
            eprintln!("FAIL usage: {e}");
            return ExitCode::from(2);
        }
        i += 1;
    }
    if dir.is_some() == file.is_some() {
        eprintln!("FAIL usage: exactly one of --dir / --file is required");
        return ExitCode::from(2);
    }
    let Some(allowlist_path) = allowlist_path else {
        eprintln!("FAIL usage: --allowlist is required (no implicit allowlist)");
        return ExitCode::from(2);
    };
    let allowlist_text = match std::fs::read_to_string(&allowlist_path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!(
                "FAIL cannot read allowlist {}: {e}",
                allowlist_path.display()
            );
            return ExitCode::from(2);
        }
    };
    let allowlist = parse_allowlist(&allowlist_text);
    let files: Vec<PathBuf> = if let Some(d) = &dir {
        let mut v: Vec<PathBuf> = match std::fs::read_dir(d) {
            Ok(rd) => rd
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().map(|x| x == "lean").unwrap_or(false))
                .collect(),
            Err(e) => {
                eprintln!("FAIL cannot read dir {}: {e}", d.display());
                return ExitCode::from(2);
            }
        };
        v.sort();
        v
    } else {
        vec![file.clone().unwrap()]
    };
    if files.is_empty() {
        eprintln!("FAIL no .lean files");
        return ExitCode::from(2);
    }
    let Some(lean_path) = find_lean(lean.as_deref()) else {
        eprintln!("FAIL lean binary not found (--lean / $LEAN / PATH / ~/.elan)");
        return ExitCode::from(2);
    };
    let version = lean_version(&lean_path);
    if !lean_version_pin.is_empty() && !version.contains(&lean_version_pin) {
        eprintln!(
            "FAIL lean version pin: expected {lean_version_pin}, got: {version} \
             (pass --lean-version '' to declare an unpinned run)"
        );
        return ExitCode::from(2);
    }
    let cfg = GateConfig {
        lean: lean_path,
        jobs,
        timeout: Duration::from_secs(timeout_secs),
        stale_check,
        keep_audit,
    };
    let report = match run_gate(&files, &allowlist, &cfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("FAIL internal error: {e}");
            return ExitCode::from(2);
        }
    };
    if let Some(o) = &out {
        if let Err(e) = std::fs::write(o, report.to_json()) {
            eprintln!("FAIL cannot write report {}: {e}", o.display());
            return ExitCode::from(2);
        }
    }
    if !quiet {
        let t = report.totals();
        println!(
            "files={} theorems={} defs={} generated_prints={} matched={} \
             native_decide_decls={} violations={} stale_check={}",
            t["files"],
            t["theorems"],
            t["defs"],
            t["generated_prints"],
            t["print_results_matched"],
            t["native_decide_decls"],
            t["violations"],
            report.stale_check
        );
        for v in report.violations.iter().take(50) {
            println!(
                "VIOLATION {} {} {} {}",
                v.kind,
                v.file,
                v.decl.as_deref().unwrap_or("-"),
                v.detail.chars().take(300).collect::<String>()
            );
        }
        println!("{}", if report.pass() { "PASS" } else { "FAIL" });
    }
    if report.pass() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
