//! check_never_again: validate the never-again registry and/or a
//! rendered claim line; headline wiring check.
//! Usage:
//!   check_never_again [--registry PATH]   (default: bundled registry
//!                     next to the crate, else registry/never_again_registry.json)
//!   check_never_again --claim-line "3/11 scope=product baseline=x date=2026-12-26 denominator=DEN-BRANCHES"
//!   check_never_again --headline branch=pass,other=fail
//! Exit: 0 valid/allowed, 1 rejected/refused, 2 usage/IO error.
use gates_b::json::parse;
use gates_b::never_again::{
    current_attested_branch_statuses, headline_allowed, validate_registry, validate_rendered_claim,
    REQUIRED_HEADLINE_BRANCHES,
};
use std::path::PathBuf;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut registry: Option<PathBuf> = None;
    let mut claim_line: Option<String> = None;
    let mut headline: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--registry" => {
                i += 1;
                registry = args.get(i).map(PathBuf::from);
            }
            "--claim-line" => {
                i += 1;
                claim_line = args.get(i).cloned();
            }
            "--headline" => {
                i += 1;
                headline = args.get(i).cloned();
            }
            "--help" | "-h" => {
                println!("check_never_again [--registry PATH] [--claim-line LINE] [--headline a=pass,b=fail]");
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("FAIL usage: unknown argument {other}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    if let Some(line) = &claim_line {
        let errors = validate_rendered_claim(line);
        if errors.is_empty() {
            println!("OK claim line valid: {line}");
            return ExitCode::SUCCESS;
        }
        for e in &errors {
            println!("REJECT claim line: {e}");
        }
        return ExitCode::from(1);
    }
    if let Some(h) = &headline {
        // Caller-supplied branch=pass pairs are not attestation
        // (red re-attack E9): they are parsed for shape only and
        // can never allow headline. Only gate-runner-attested
        // statuses count, and none are wired yet.
        let mut claimed = 0usize;
        for part in h.split(',').filter(|p| !p.trim().is_empty()) {
            match part.split_once('=') {
                Some(_) => claimed += 1,
                None => {
                    eprintln!("FAIL usage: --headline entry not branch=status: {part}");
                    return ExitCode::from(2);
                }
            }
        }
        let attested = current_attested_branch_statuses();
        if headline_allowed(&attested) {
            println!(
                "OK headline allowed: {}/{} attested branches pass",
                attested.len(),
                REQUIRED_HEADLINE_BRANCHES.len()
            );
            return ExitCode::SUCCESS;
        }
        println!(
            "REFUSED headline: {claimed} caller-claimed status(es) are not attestation; \
             {}/{} branches attested by a gate runner",
            attested.len(),
            REQUIRED_HEADLINE_BRANCHES.len()
        );
        return ExitCode::from(1);
    }
    let path = registry.unwrap_or_else(|| {
        let bundled =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("registry/never_again_registry.json");
        if bundled.exists() {
            bundled
        } else {
            PathBuf::from("registry/never_again_registry.json")
        }
    });
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("REJECT: cannot read registry {}: {e}", path.display());
            return ExitCode::from(1);
        }
    };
    let reg = match parse(&text) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("REJECT: cannot parse registry: {e:?}");
            return ExitCode::from(1);
        }
    };
    let errors = validate_registry(&reg);
    if !errors.is_empty() {
        println!("REJECT: {} error(s)", errors.len());
        for e in &errors {
            println!(" - {e}");
        }
        return ExitCode::from(1);
    }
    let entries = reg
        .get("entries")
        .and_then(|v| v.as_arr())
        .map(|a| a.len())
        .unwrap_or(0);
    let denoms = reg
        .get("denominators")
        .and_then(|v| v.as_obj())
        .map(|o| o.len())
        .unwrap_or(0);
    println!("OK: {entries}/{entries} entries valid, {denoms} denominators registered");
    ExitCode::SUCCESS
}
