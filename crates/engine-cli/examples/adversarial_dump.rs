//! Adversarial suite dump: run the randomised attack criteria at
//! a larger budget than the unit tests and print JSON.
//!
//! Usage: `cargo run --release --example adversarial_dump -- [seed] [fuzz_cases] [battery]`
//! Defaults: seed 24301, 300 fuzz cases, 12-task small battery.
//! Also reports stereotypy over a default-size generated battery
//! and the unconstrained domain-extension attack. A failing
//! criterion is printed as failing (exit code stays 0: this is a
//! measurement dump, the criteria carry their own verdicts).
//! Generation failure is different: it exits 1 with no verdict.
//!
//! INTERNAL OPERATOR DUMP ONLY: the report names the seed and
//! criterion details. Never send it to a model being measured.
//!
//! Arguments are strict (audit 2026-12-20): an unparseable or
//! extra argument is a usage error (exit 2), never a silent
//! fall-back to the default seed/budget, which would run a
//! different measurement than the one requested. `battery`
//! must be positive; `fuzz_cases` may be 0 (the fuzz criterion
//! then reports failing with 0 cases, as before).

use engine::adversarial::{
    run_adversarial_suite, small_battery, unconstrained_battery, AdversarialConfig,
};
use engine::drawing::{generate_tasks, GenerateOptions};
use engine::stereotypy::measure_stereotypy;

const USAGE: &str = "usage: adversarial_dump [seed] [fuzz_cases] [battery]";

fn parse_args(args: &[String]) -> Result<(u64, usize, usize), String> {
    if args.len() > 3 {
        return Err(USAGE.into());
    }
    let parse = |i: usize, name: &str, default: u64| -> Result<u64, String> {
        match args.get(i) {
            None => Ok(default),
            Some(s) => s
                .parse::<u64>()
                .map_err(|_| format!("{name} must be a non-negative integer, got {s:?}\n{USAGE}")),
        }
    };
    let seed = parse(0, "seed", 24301)?;
    let fuzz_cases = usize::try_from(parse(1, "fuzz_cases", 300)?)
        .map_err(|_| "fuzz_cases too large".to_string())?;
    let battery =
        usize::try_from(parse(2, "battery", 12)?).map_err(|_| "battery too large".to_string())?;
    if battery == 0 {
        return Err(format!("battery must be positive\n{USAGE}"));
    }
    // Absurd budgets hung instead of erroring (fuzz 2026-12-23).
    if fuzz_cases > 1_000_000 || battery > 10_000 {
        return Err(format!(
            "fuzz_cases <= 1000000 and battery <= 10000\n{USAGE}"
        ));
    }
    Ok((seed, fuzz_cases, battery))
}

fn main() {
    // args_os: env::args panics on a non-UTF-8 argument.
    let args: Vec<String> = match std::env::args_os()
        .skip(1)
        .map(|a| a.into_string())
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(a) => a,
        Err(_) => {
            eprintln!("adversarial_dump: argument is not valid UTF-8");
            std::process::exit(2);
        }
    };
    let (seed, fuzz_cases, battery) = match parse_args(&args) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("adversarial_dump: {e}");
            std::process::exit(2);
        }
    };

    let config = AdversarialConfig {
        seed,
        fuzz_cases,
        prompt_mutations: 2000,
        max_audit_states: 60_000,
    };
    let tasks = match small_battery(seed, battery) {
        Ok(tasks) => tasks,
        Err(e) => {
            eprintln!("adversarial_dump: small battery generation failed: {e}");
            std::process::exit(1);
        }
    };
    let report = run_adversarial_suite(&tasks, &config);
    println!("{{\"small_constrained_suite\": {}}}", report.to_json());

    // Domain-extension attack on unconstrained generation: the
    // criterion is expected to FAIL on the current engine
    // (uniqueness over a finite palette, prompt/scorer allow any
    // symbol); printing it keeps the refutation visible.
    let unconstrained = match unconstrained_battery(seed, battery) {
        Ok(tasks) => tasks,
        Err(e) => {
            eprintln!("adversarial_dump: unconstrained battery failed: {e}");
            std::process::exit(1);
        }
    };
    let config = AdversarialConfig {
        fuzz_cases: 0,
        prompt_mutations: 200,
        ..config
    };
    let report = run_adversarial_suite(&unconstrained, &config);
    println!("{{\"unconstrained_suite\": {}}}", report.to_json());

    // Stereotypy over default-size generation (diagnostic only).
    let default_tasks = match generate_tasks(30, Some(seed), &GenerateOptions::default()) {
        Ok(tasks) => tasks,
        Err(e) => {
            eprintln!("adversarial_dump: default battery generation failed: {e}");
            std::process::exit(1);
        }
    };
    let stereotypy = measure_stereotypy(&default_tasks);
    println!(
        "{{\"default_battery_stereotypy\": {}}}",
        stereotypy.to_json()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn defaults_and_valid_args_unchanged() {
        assert_eq!(parse_args(&args(&[])), Ok((24301, 300, 12)));
        assert_eq!(parse_args(&args(&["7", "0", "1"])), Ok((7, 0, 1)));
    }

    #[test]
    fn empty_evidence_json_is_no_data_not_nan_or_pass() {
        // This dump only consumes reports through to_json();
        // pin that empty evidence stays null/no_data and
        // never a bare NaN or a pass, even though the CLI
        // itself rejects battery=0.
        let stereotypy = measure_stereotypy(&[]);
        let json = stereotypy.to_json();
        assert!(json.contains("\"no_data\": true"), "{json}");
        assert!(json.contains("\"duplicate_prompt_rate\": null"), "{json}");
        assert!(!json.contains("NaN"), "{json}");
        let config = AdversarialConfig {
            seed: 1,
            fuzz_cases: 0,
            prompt_mutations: 10,
            max_audit_states: 60_000,
        };
        let report = run_adversarial_suite(&[], &config);
        assert!(!report.passed());
        let json = report.to_json();
        assert!(json.contains("\"passed\": false"), "{json}");
        assert!(!json.contains("NaN"), "{json}");
    }

    #[test]
    fn bad_args_rejected_not_defaulted() {
        for v in [
            vec!["abc"],
            vec!["7", "-1"],
            vec!["7", "0", "0"],
            vec!["7", "0", "1", "extra"],
            vec!["7.5"],
        ] {
            assert!(parse_args(&args(&v)).is_err(), "accepted {v:?}");
        }
    }

    #[test]
    fn empirical_laws_parse_args_caps() {
        // Correspondence for lean/EmpiricalExamples.lean:
        // accepted iff battery in 1..=10000 and fuzz_cases
        // <= 1000000 (seed unbounded u64).
        assert!(parse_args(&args(&["1", "1000000", "10000"])).is_ok());
        assert!(parse_args(&args(&["1", "1000001", "12"])).is_err());
        assert!(parse_args(&args(&["1", "0", "10001"])).is_err());
        assert!(parse_args(&args(&["18446744073709551615", "0", "1"])).is_ok());
    }
}
