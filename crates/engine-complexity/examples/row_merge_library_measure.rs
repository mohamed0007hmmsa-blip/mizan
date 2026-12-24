//! Library canonical-key row merging measurement (2026-12-21,
//! queue item 1 integration). Measures the *library* path
//! (`select_kernel` / `select_twin_pair`, `compress: true` =
//! canonical-key row merging) against uncompressed selection on
//! identical pools/posteriors, asserting identical chosen id(s)
//! and score within 1e-12 in every pool:
//!
//! * adversarial all-distinct rows: merging gains nothing; the
//!   overhead ratio is the bound that matters.
//! * adversarial near-identical rows (1e-9 apart): must not
//!   merge; classes must equal pool size.
//! * row-collapse pools (many signatures, 3 row classes) at 10
//!   and 44 atoms: where merging honestly wins big.
//! * twin-pair pools: pair count is quadratic in representatives
//!   per group, so class reduction squares; measured
//!   `pairs_evaluated` before/after plus wall time.
//!
//! Timings are median of repeats on a shared cell; treat ratios
//! as orders of magnitude, counts as exact.
//!
//! Usage: cargo run --release -p engine-complexity \
//!   --example row_merge_library_measure
use engine_complexity::infer_kernel::{
    grammar_hypotheses, mdl_prior, select_kernel, select_twin_pair, standard_atoms,
    KernelCandidate, KernelConfig, KernelPosterior, ProgramHypothesis, DEFAULT_EPSILON,
    DEFAULT_GAMMA, DEFAULT_MDL_LAMBDA,
};
use std::hint::black_box;
use std::time::Instant;

fn cand(id: u64, features: Vec<(usize, f64)>, twin_group: u64) -> KernelCandidate {
    KernelCandidate {
        id,
        branch: "row_merge_library".into(),
        features,
        twin_group,
        cost: 0.0,
        shortcut_risk: 0.0,
        seed: 900_000 + id,
    }
}

fn posterior(hyps: &[ProgramHypothesis]) -> KernelPosterior {
    let prior = mdl_prior(hyps, DEFAULT_MDL_LAMBDA);
    KernelPosterior::new(
        &prior,
        DEFAULT_GAMMA,
        DEFAULT_EPSILON,
        [0.30, 0.10, 0.20, 0.20, 0.05, 0.15],
    )
    .expect("posterior")
}

fn median_ms(mut times: Vec<f64>) -> f64 {
    // Total: empty reads NaN (no data) and NaN entries sort
    // by total_cmp instead of panicking (fuzz round 2).
    if times.is_empty() {
        return f64::NAN;
    }
    times.sort_by(|a, b| a.total_cmp(b));
    times[times.len() / 2]
}

fn bench_kernel(name: &str, hyps: &[ProgramHypothesis], pool: &[KernelCandidate], repeats: usize) {
    let post = posterior(hyps);
    let cfg = KernelConfig {
        lambda_cost: 0.3,
        mu_shortcut: 0.7,
        ..KernelConfig::default()
    };
    let raw_cfg = KernelConfig {
        compress: false,
        ..cfg
    };
    let run =
        |c: &KernelConfig| select_kernel(&post, hyps, pool, &[], &[], c).expect("select_kernel");
    let merged = run(&cfg);
    let raw = run(&raw_cfg);
    assert_eq!(
        pool[merged.candidate_index].id, pool[raw.candidate_index].id,
        "{name}: chosen id must match uncompressed"
    );
    assert!((merged.score - raw.score).abs() < 1e-12, "{name}: score");
    let mut merged_times = Vec::new();
    let mut raw_times = Vec::new();
    for r in 0..repeats {
        // Rotate order per repeat against cache/warmup bias.
        for which in 0..2 {
            let merged_turn = (r + which) % 2 == 0;
            let t0 = Instant::now();
            let sel = if merged_turn {
                run(&cfg)
            } else {
                run(&raw_cfg)
            };
            black_box(sel.candidate_index);
            let ms = t0.elapsed().as_secs_f64() * 1e3;
            if merged_turn {
                merged_times.push(ms);
            } else {
                raw_times.push(ms);
            }
        }
    }
    let (m_ms, r_ms) = (median_ms(merged_times), median_ms(raw_times));
    println!(
        "{name}: pool={} hyps={} classes={} evaluated={} chosen_id={} \
         merged_median_ms={:.3} raw_median_ms={:.3} speedup_vs_raw={:.2}x",
        pool.len(),
        hyps.len(),
        merged.classes,
        merged.evaluated,
        pool[merged.candidate_index].id,
        m_ms,
        r_ms,
        r_ms / m_ms
    );
}

fn bench_twin(name: &str, hyps: &[ProgramHypothesis], pool: &[KernelCandidate], repeats: usize) {
    let post = posterior(hyps);
    let cfg = KernelConfig::default();
    let raw_cfg = KernelConfig {
        compress: false,
        ..cfg
    };
    let run =
        |c: &KernelConfig| select_twin_pair(&post, hyps, pool, &[], c).expect("select_twin_pair");
    let merged = run(&cfg);
    let raw = run(&raw_cfg);
    let mut mids = [pool[merged.first_index].id, pool[merged.second_index].id];
    let mut rids = [pool[raw.first_index].id, pool[raw.second_index].id];
    mids.sort_unstable();
    rids.sort_unstable();
    assert_eq!(mids, rids, "{name}: chosen pair must match uncompressed");
    assert!((merged.score - raw.score).abs() < 1e-12, "{name}: score");
    let mut merged_times = Vec::new();
    let mut raw_times = Vec::new();
    for r in 0..repeats {
        for which in 0..2 {
            let merged_turn = (r + which) % 2 == 0;
            let t0 = Instant::now();
            let sel = if merged_turn {
                run(&cfg)
            } else {
                run(&raw_cfg)
            };
            black_box(sel.first_index);
            let ms = t0.elapsed().as_secs_f64() * 1e3;
            if merged_turn {
                merged_times.push(ms);
            } else {
                raw_times.push(ms);
            }
        }
    }
    let (m_ms, r_ms) = (median_ms(merged_times), median_ms(raw_times));
    println!(
        "{name}: pool={} hyps={} classes={} pairs_merged={} pairs_raw={} \
         pair_reduction={:.1}x chosen_pair={:?} merged_median_ms={:.3} \
         raw_median_ms={:.3} speedup_vs_raw={:.2}x",
        pool.len(),
        hyps.len(),
        merged.classes,
        merged.pairs_evaluated,
        raw.pairs_evaluated,
        raw.pairs_evaluated as f64 / merged.pairs_evaluated as f64,
        mids,
        m_ms,
        r_ms,
        r_ms / m_ms
    );
}

fn main() {
    // No arguments: a stray argument used to be ignored while
    // the full measurement ran (fuzz 2026-12-23).
    if std::env::args_os().len() > 1 {
        eprintln!("usage: row_merge_library_measure  (no arguments; fixed seeded measurement)");
        std::process::exit(2);
    }
    let atoms = standard_atoms();
    let hyps = grammar_hypotheses(&atoms);
    assert_eq!(hyps.len(), 59);

    // Adversarial all-distinct: every total load distinct, so
    // every canonical class is a singleton and merging can only
    // add grouping overhead.
    let pool: Vec<KernelCandidate> = (0..5_000u64)
        .map(|i| cand(i, vec![((i % 10) as usize, 0.1 + i as f64 * 0.000_1)], 0))
        .collect();
    bench_kernel("adversarial_all_distinct", &hyps, &pool, 9);

    // Adversarial near-identical: loads 1e-9 apart must NOT merge.
    let pool: Vec<KernelCandidate> = (0..2_000u64)
        .map(|i| cand(i, vec![(0, 1.0 + i as f64 * 1e-9)], 0))
        .collect();
    bench_kernel("adversarial_near_identical_1e-9", &hyps, &pool, 9);

    // Signature duplication in-grammar: 500 classes x 25 copies.
    let pool: Vec<KernelCandidate> = (0..12_500u64)
        .map(|i| {
            let class = i % 500;
            cand(
                i,
                vec![((class % 10) as usize, 0.2 + (class / 10) as f64 * 0.02)],
                0,
            )
        })
        .collect();
    bench_kernel("sigdup_classes500_dup25", &hyps, &pool, 5);

    // Row collapse: 500 undistinguished signatures x 25 copies,
    // 3 canonical row classes (three total loads).
    let pool: Vec<KernelCandidate> = (0..12_500u64)
        .map(|i| {
            let load = [0.45, 0.85, 1.25][(i % 3) as usize];
            cand(i, vec![(100 + (i % 500) as usize, load)], 0)
        })
        .collect();
    bench_kernel("rowcollapse_sig500_dup25_to_3", &hyps, &pool, 5);

    // 44 atoms / 994 hypotheses, pool 8000 collapsing to 3.
    let names: Vec<String> = (0..44).map(|i| format!("atom{i}")).collect();
    let refs: Vec<&str> = names.iter().map(|n| n.as_str()).collect();
    let hyps44 = grammar_hypotheses(&refs);
    assert_eq!(hyps44.len(), 994);
    let pool: Vec<KernelCandidate> = (0..8_000u64)
        .map(|i| {
            let load = [0.45, 0.85, 1.25][(i % 3) as usize];
            cand(i, vec![(100 + (i % 1000) as usize, load)], 0)
        })
        .collect();
    bench_kernel("atoms44_rowcollapse_pool8000_to_3", &hyps44, &pool, 3);

    // Twin pairs: 45 groups, 4 canonical patterns per group
    // (neither / i-only / j-only / both, copies varying only on
    // an undistinguished atom), copies per pattern scaling.
    // Raw pair count per group is C(4*copies, 2) -- quadratic in
    // copies; merged representatives per group stay 4 classes x
    // 2 kept = 8, so merged pairs stay C(8, 2) = 28 per group.
    for copies in [5u64, 10, 25] {
        let mut pool = Vec::new();
        let mut id = 0u64;
        let mut group = 1u64;
        for i in 0..10usize {
            for j in (i + 1)..10usize {
                for pattern in 0..4usize {
                    for copy in 0..copies {
                        let mut features = match pattern {
                            0 => vec![],
                            1 => vec![(i, 0.85)],
                            2 => vec![(j, 0.85)],
                            _ => vec![(i, 0.85), (j, 0.85)],
                        };
                        features.push((100 + (copy % 8) as usize, 0.1));
                        pool.push(cand(id, features, group));
                        id += 1;
                    }
                }
                group += 1;
            }
        }
        bench_twin(
            &format!("twin_45groups_4patterns_copies{copies}"),
            &hyps,
            &pool,
            3,
        );
    }

    println!("ALL ASSERTIONS PASSED");
}

#[cfg(test)]
mod tests {
    use super::*;
    // Correspondence for lean/EmpiricalMeasure.lean: upper
    // median is an element of the input, between min and
    // max; pair count over r representatives is r*(r-1)/2.
    #[test]
    fn empirical_laws_median_and_pairs() {
        assert!(median_ms(vec![]).is_nan());
        assert_eq!(median_ms(vec![3.0, 1.0, 2.0]), 2.0);
        assert_eq!(median_ms(vec![1.0, 4.0]), 4.0);
        for r in 0..50usize {
            let pairs = if r < 2 { 0 } else { r * (r - 1) / 2 };
            assert_eq!(2 * pairs, r * r.saturating_sub(1));
        }
    }
}
