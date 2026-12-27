//! check_no_jump: no-jump claim checker.
//! Usage:
//!   check_no_jump extract --lean-dir DIR [--out registry.json]
//!   check_no_jump check --lean-dir DIR --claims claims.json
//!                       [--axiom-report report.json] [--out results.json]
//! Exit: 0 all claims PASS / extract ok, 1 any REJECT, 2 usage/IO.
//! --axiom-report: a check_axiom_gate JSON report; declarations it
//! matched count as axiom-covered. The report must itself be
//! pass=true, else coverage is refused (fail closed).
use gates_b::json::{parse, Value};
use gates_b::no_jump::{check_claims, extract_corpus};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::ExitCode;

fn json_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first().cloned() else {
        eprintln!("FAIL usage: check_no_jump extract|check ...");
        return ExitCode::from(2);
    };
    let mut lean_dir: Option<PathBuf> = None;
    let mut claims_path: Option<PathBuf> = None;
    let mut axiom_report: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut i = 1;
    while i < args.len() {
        let slot = match args[i].as_str() {
            "--lean-dir" => &mut lean_dir,
            "--claims" => &mut claims_path,
            "--axiom-report" => &mut axiom_report,
            "--out" => &mut out,
            other => {
                eprintln!("FAIL usage: unknown argument {other}");
                return ExitCode::from(2);
            }
        };
        i += 1;
        match args.get(i) {
            Some(v) => *slot = Some(PathBuf::from(v)),
            None => {
                eprintln!("FAIL usage: {} needs a value", args[i - 1]);
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    let Some(lean_dir) = lean_dir else {
        eprintln!("FAIL usage: --lean-dir is required");
        return ExitCode::from(2);
    };
    let reg = extract_corpus(&lean_dir);
    if reg.counts.get("files").copied().unwrap_or(0) == 0 {
        eprintln!("FAIL no .lean files in {}", lean_dir.display());
        return ExitCode::from(2);
    }
    match cmd.as_str() {
        "extract" => {
            let counts: Vec<String> = reg
                .counts
                .iter()
                .map(|(k, v)| format!("{}: {v}", json_str(k)))
                .collect();
            let coverage = format!(
                "{}/{}",
                reg.counts
                    .get("theorems_with_print_axioms")
                    .copied()
                    .unwrap_or(0),
                reg.counts.get("theorems_and_lemmas").copied().unwrap_or(0)
            );
            let text = format!(
                "{{\"lean_dir\": {}, \"counts\": {{{}}}, \"print_axioms_coverage\": {}}}\n",
                json_str(&lean_dir.to_string_lossy()),
                counts.join(", "),
                json_str(&coverage)
            );
            print!("{text}");
            if let Some(o) = out {
                if let Err(e) = std::fs::write(&o, &text) {
                    eprintln!("FAIL cannot write {}: {e}", o.display());
                    return ExitCode::from(2);
                }
            }
            ExitCode::SUCCESS
        }
        "check" => {
            let Some(claims_path) = claims_path else {
                eprintln!("FAIL usage: --claims is required for check");
                return ExitCode::from(2);
            };
            let claims_text = match std::fs::read_to_string(&claims_path) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("FAIL cannot read claims: {e}");
                    return ExitCode::from(2);
                }
            };
            let claims = match parse(&claims_text) {
                Ok(Value::Arr(a)) => a,
                Ok(_) => {
                    eprintln!("FAIL claims file is not a JSON array");
                    return ExitCode::from(2);
                }
                Err(e) => {
                    eprintln!("FAIL cannot parse claims: {e:?}");
                    return ExitCode::from(2);
                }
            };
            let mut covered: Option<BTreeSet<(String, String)>> = None;
            if let Some(report_path) = &axiom_report {
                let text = match std::fs::read_to_string(report_path) {
                    Ok(t) => t,
                    Err(e) => {
                        eprintln!("FAIL cannot read axiom report: {e}");
                        return ExitCode::from(2);
                    }
                };
                let report = match parse(&text) {
                    Ok(v) => v,
                    Err(e) => {
                        eprintln!("FAIL cannot parse axiom report: {e:?}");
                        return ExitCode::from(2);
                    }
                };
                if report.get("pass") != Some(&Value::Bool(true)) {
                    eprintln!("REFUSED axiom coverage: axiom-gate report is not pass=true");
                    return ExitCode::from(1);
                }
                // Covered = every declaration in files the gate matched
                // fully (generated == matched). Per-decl lists are not
                // in the summary report, so coverage is file-granular
                // and only for fully-matched files: fail closed.
                let mut set = BTreeSet::new();
                let mut full_files: BTreeSet<String> = BTreeSet::new();
                if let Some(files) = report.get("files").and_then(Value::as_arr) {
                    for f in files {
                        let gen = f
                            .get("generated_prints")
                            .and_then(Value::as_i64)
                            .unwrap_or(-1);
                        let matched = f
                            .get("print_results_matched")
                            .and_then(Value::as_i64)
                            .unwrap_or(-2);
                        if gen >= 0 && gen == matched {
                            if let Some(name) = f.get("file").and_then(Value::as_str) {
                                full_files.insert(name.to_string());
                            }
                        }
                    }
                }
                for d in &reg.declarations {
                    if full_files.contains(&d.file) {
                        set.insert((d.file.clone(), d.qualified_name.clone()));
                    }
                }
                covered = Some(set);
            }
            let results = check_claims(&claims, &reg, covered.as_ref());
            let mut lines = Vec::new();
            let mut all_pass = true;
            for r in &results {
                if !r.pass {
                    all_pass = false;
                }
                let codes: Vec<String> = r
                    .rejections
                    .iter()
                    .map(|x| format!("{}: {}", x.code, x.detail))
                    .collect();
                lines.push(format!(
                    "{{\"claim_id\": {}, \"verdict\": {}, \"rejections\": [{}]}}",
                    r.claim_id
                        .as_deref()
                        .map(json_str)
                        .unwrap_or_else(|| "null".into()),
                    json_str(if r.pass { "PASS" } else { "REJECT" }),
                    codes
                        .iter()
                        .map(|c| json_str(c))
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            let text = format!("[\n{}\n]\n", lines.join(",\n"));
            print!("{text}");
            let passed = results.iter().filter(|r| r.pass).count();
            eprintln!("claims PASS {passed}/{}", results.len());
            if let Some(o) = out {
                if let Err(e) = std::fs::write(&o, &text) {
                    eprintln!("FAIL cannot write {}: {e}", o.display());
                    return ExitCode::from(2);
                }
            }
            if all_pass {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        other => {
            eprintln!("FAIL usage: unknown subcommand {other} (extract|check)");
            ExitCode::from(2)
        }
    }
}
