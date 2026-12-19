//! Adversarial suite dump: run the randomised attack criteria at
//! a larger budget than the unit tests and print JSON.
//!
//! Usage: `cargo run --release --example adversarial_dump -- [seed] [fuzz_cases] [battery]`
//! Defaults: seed 24301, 300 fuzz cases, 12-task small battery.
//! Also reports stereotypy over a default-size generated battery
//! and the unconstrained domain-extension attack. A failing
//! criterion is printed as failing (exit code stays 0: this is a
//! measurement dump, the criteria carry their own verdicts).

use engine::adversarial::{
    run_adversarial_suite, small_battery, unconstrained_battery, AdversarialConfig,
};
use engine::drawing::{generate_tasks, GenerateOptions};
use engine::stereotypy::measure_stereotypy;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let seed: u64 = args.first().and_then(|s| s.parse().ok()).unwrap_or(24301);
    let fuzz_cases: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(300);
    let battery: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(12);

    let config = AdversarialConfig {
        seed,
        fuzz_cases,
        prompt_mutations: 2000,
        max_audit_states: 60_000,
    };
    let tasks = small_battery(seed, battery).expect("small battery generation");
    let report = run_adversarial_suite(&tasks, &config);
    println!("{{\"small_constrained_suite\": {}}}", report.to_json());

    // Domain-extension attack on unconstrained generation: the
    // criterion is expected to FAIL on the current engine
    // (uniqueness over a finite palette, prompt/scorer allow any
    // symbol); printing it keeps the refutation visible.
    let unconstrained = unconstrained_battery(seed, battery).expect("unconstrained battery");
    let config = AdversarialConfig {
        fuzz_cases: 0,
        prompt_mutations: 200,
        ..config
    };
    let report = run_adversarial_suite(&unconstrained, &config);
    println!("{{\"unconstrained_suite\": {}}}", report.to_json());

    // Stereotypy over default-size generation (diagnostic only).
    let default_tasks = generate_tasks(30, Some(seed), &GenerateOptions::default())
        .expect("default battery generation");
    let stereotypy = measure_stereotypy(&default_tasks);
    println!(
        "{{\"default_battery_stereotypy\": {}}}",
        stereotypy.to_json()
    );
}
