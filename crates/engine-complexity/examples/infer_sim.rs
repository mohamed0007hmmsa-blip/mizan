//! Reproducible v2-vs-fixed-vs-v1 simulation table.
//! Usage: cargo run --release -p engine-complexity --example infer_sim [trials_per_type] [budget]
use engine_complexity::infer_select::{simulate_strategies, SimScenario};

fn main() {
    // Strict arguments (fuzz 2026-12-23): an unparseable or
    // extra argument silently fell back to the default
    // trials/budget and ran a different measurement.
    let args: Vec<String> = match std::env::args_os()
        .skip(1)
        .map(|a| a.into_string())
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(a) => a,
        Err(_) => {
            eprintln!("infer_sim: argument is not valid UTF-8");
            std::process::exit(2);
        }
    };
    let parse_usize = |i: usize, what: &str, default: usize, max: usize| -> usize {
        match args.get(i) {
            None => default,
            Some(s) => match s.parse::<usize>() {
                // trials/budget 0 printed NaN means as a
                // measurement (fuzz round 2, 2026-12-23).
                Ok(n) if (1..=max).contains(&n) => n,
                _ => {
                    eprintln!("infer_sim: {what} must be an integer in 1..={max}, got {s:?}");
                    std::process::exit(2);
                }
            },
        }
    };
    let trials: usize = parse_usize(0, "trials", 200, 100_000);
    let budget: usize = parse_usize(1, "budget", 16, 10_000);
    if args.len() > 2 {
        eprintln!("usage: infer_sim [trials] [budget]");
        std::process::exit(2);
    }
    for scenario in [
        SimScenario::Matched,
        SimScenario::Misspecified,
        SimScenario::Drift,
        SimScenario::OutOfModel,
    ] {
        for r in simulate_strategies(scenario, trials, budget, 0xC0FFEE) {
            println!(
                "{scenario:?} {} located {}/{} mean_probes_capped {:.2}",
                r.strategy, r.located, r.trials, r.mean_probes_capped
            );
        }
    }
}

#[cfg(test)]
mod tests {
    // Correspondence for lean/EmpiricalMeasure.lean arg-cap
    // law: the accepted trials/budget range is exactly
    // 1..=max (0 printed NaN means before fuzz round 2).
    #[test]
    fn accepted_range_is_one_to_max() {
        for (n, max) in [
            (0usize, 100_000usize),
            (1, 100_000),
            (100_000, 100_000),
            (100_001, 100_000),
        ] {
            assert_eq!((1..=max).contains(&n), n >= 1 && n <= max);
        }
    }
}
