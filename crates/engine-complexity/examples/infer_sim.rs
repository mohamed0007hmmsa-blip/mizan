//! Reproducible v2-vs-fixed-vs-v1 simulation table.
//! Usage: cargo run --release -p engine-complexity --example infer_sim [trials_per_type] [budget]
use engine_complexity::infer_select::{simulate_strategies, SimScenario};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let trials: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(200);
    let budget: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(16);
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
