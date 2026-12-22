//! Reproducible v3 kernel measurement: composite-weakness
//! simulation (matched + misspecified) and exact-compression
//! selection speed over duplicated candidate pools.
//! Usage: cargo run --release -p engine-complexity \
//!   --example infer_kernel_measure [trials_per_type] [budget]
use engine_complexity::infer_kernel::{
    grammar_hypotheses, mdl_prior, select_kernel, simulate_composite, standard_atoms,
    KernelCandidate, KernelConfig, KernelPosterior, DEFAULT_EPSILON, DEFAULT_GAMMA,
    DEFAULT_MDL_LAMBDA,
};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let trials: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(200);
    let budget: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(16);
    let speed_only = args.get(3).map(|s| s == "speed").unwrap_or(false);
    for misspecified in if speed_only {
        vec![]
    } else {
        vec![false, true]
    } {
        for r in simulate_composite(trials, budget, 0xC0FFEE, misspecified) {
            println!(
                "misspecified={misspecified} {} exact {}/{} component {}/{} \
                 mean_probes_capped {:.2} heldout_log_loss {:.4}",
                r.strategy,
                r.located_exact,
                r.trials,
                r.located_component,
                r.trials,
                r.mean_probes_capped,
                r.heldout_log_loss
            );
        }
    }

    // Exact-compression speed: pools of seed-duplicated
    // descriptors over 54 signatures (9 branches x 6 levels in
    // feature form). Same posterior, same argmax; only the
    // evaluation count changes. Scanning stays O(pool).
    let atoms = standard_atoms();
    let hyps = grammar_hypotheses(&atoms);
    let prior = mdl_prior(&hyps, DEFAULT_MDL_LAMBDA);
    let post = KernelPosterior::new(
        &prior,
        DEFAULT_GAMMA,
        DEFAULT_EPSILON,
        [0.30, 0.10, 0.20, 0.20, 0.05, 0.15],
    )
    .expect("prior");
    for pool_size in [10_000usize, 100_000, 1_000_000] {
        let pool: Vec<KernelCandidate> = (0..pool_size as u64)
            .map(|i| {
                let sig = (i % 54) as usize;
                KernelCandidate {
                    id: i,
                    branch: format!("branch{}", sig % 9),
                    features: vec![
                        (sig % 10, 0.30 + 0.15 * (sig / 9) as f64),
                        ((sig + 3) % 10, 0.45),
                    ],
                    twin_group: 0,
                    cost: 0.0,
                    shortcut_risk: 0.0,
                    seed: 500_000 + i,
                }
            })
            .collect();
        let t0 = Instant::now();
        let compressed = select_kernel(&post, &hyps, &pool, &[], &[], &KernelConfig::default())
            .expect("compressed");
        let t_compressed = t0.elapsed();
        // Uncompressed baseline only up to 100k: at 1M it is the
        // same computation repeated, reported from the 100k ratio
        // rather than burning minutes to re-prove linearity.
        if pool_size <= 100_000 {
            let t1 = Instant::now();
            let raw = select_kernel(
                &post,
                &hyps,
                &pool,
                &[],
                &[],
                &KernelConfig {
                    compress: false,
                    ..KernelConfig::default()
                },
            )
            .expect("raw");
            let t_raw = t1.elapsed();
            assert_eq!(
                pool[compressed.candidate_index].id, pool[raw.candidate_index].id,
                "compression must preserve exact argmax"
            );
            println!(
                "pool {pool_size} classes {} evaluated {} compressed {:?} \
                 uncompressed {:?} speedup {:.1}x argmax_id {}",
                compressed.classes,
                compressed.evaluated,
                t_compressed,
                t_raw,
                t_raw.as_secs_f64() / t_compressed.as_secs_f64(),
                pool[compressed.candidate_index].id
            );
        } else {
            println!(
                "pool {pool_size} classes {} evaluated {} compressed {:?} \
                 argmax_id {} (uncompressed not run at this size)",
                compressed.classes,
                compressed.evaluated,
                t_compressed,
                pool[compressed.candidate_index].id
            );
        }
    }
}
