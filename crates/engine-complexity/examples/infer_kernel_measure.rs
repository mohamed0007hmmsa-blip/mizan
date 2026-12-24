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
            eprintln!("infer_kernel_measure: argument is not valid UTF-8");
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
                    eprintln!(
                        "infer_kernel_measure: {what} must be an integer in 1..={max}, got {s:?}"
                    );
                    std::process::exit(2);
                }
            },
        }
    };
    let trials: usize = parse_usize(0, "trials", 200, 100_000);
    let budget: usize = parse_usize(1, "budget", 16, 10_000);
    let speed_only = match args.get(2).map(|s| s.as_str()) {
        None => false,
        Some("speed") => true,
        Some(other) => {
            eprintln!("infer_kernel_measure: unknown argument {other:?} (expected speed)");
            std::process::exit(2);
        }
    };
    if args.len() > 3 {
        eprintln!("usage: infer_kernel_measure [trials] [budget] [speed]");
        std::process::exit(2);
    }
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

#[cfg(test)]
mod tests {
    // Correspondence for lean/EmpiricalMeasure.lean: the
    // speed pool cycles 54 signatures (9 branches x 6
    // levels); signature of candidate i is i % 54, so a pool
    // of n has min(n, 54) distinct signatures.
    #[test]
    fn signature_cycle_law() {
        for n in [0usize, 1, 53, 54, 55, 10_000] {
            let distinct: std::collections::HashSet<usize> = (0..n).map(|i| i % 54).collect();
            assert_eq!(distinct.len(), n.min(54));
        }
        assert_eq!(54, 9 * 6);
    }
}
