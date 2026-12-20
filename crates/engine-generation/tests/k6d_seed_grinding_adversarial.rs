//! K6d seed-grinding adversarial harness (2026-12-20).
//!
//! Prespecification: `rust/research/k6d-seed-grinding-audit-20261220.md`
//! section 1, frozen before this harness was run. Local generation
//! only; no model/provider calls.
//!
//! Adversary: the PCAS-LC operator before locking. 200 candidate
//! locks differ only by trailing spaces in the pattern descriptor
//! (semantically empty, fingerprint-distinct). For each candidate,
//! the exact 20 derived confirmation seeds are computed offline and
//! the exact confirmation tasks generated (13x13, family=None,
//! defaults). Primary proxy, direction fixed a priori: block-mean
//! `position_rule_fraction`, higher = more per-cell pins = easier;
//! the adversary maximises it. Material-bias threshold: best-of-200
//! minus median-of-200 >= 0.05. Controls: honest-lock false-fire
//! rate, 200 shuffled-labels re-blockings, dose-response
//! best-of-1/10/50/200.
//!
//! The PCAS-LC fingerprint/seed derivation is mirrored exactly from
//! `engine-complexity/src/pcas_lc.rs` (`fingerprint_of`,
//! `confirmation_seed`) because engine-generation cannot depend on
//! engine-complexity. If pcas_lc.rs changes, re-mirror here.
//!
//! The measurement test is `#[ignore]`d so the normal suite stays
//! fast; run it explicitly:
//! `cargo test -p engine-generation --test k6d_seed_grinding_adversarial -- --ignored --nocapture`
//! It asserts structural invariants only, never the material-bias
//! threshold: the verdict belongs in the report, and a small effect
//! must not fail (or be hidden by) the test suite.

use engine_generation::drawing::{generate_propagation_task, PropagationOptions};
use std::collections::BTreeSet;

const CANDIDATES: usize = 200;
const BUDGET: u64 = 20;
const BASE_DESCRIPTOR: &str = "symbol-permutation collapse at n>=16";
const THRESHOLD_BP: u32 = 8000;
const DISCOVERY_SEEDS: [u64; 4] = [1, 2, 3, 1000];
const CONFIRMATION_SEED_BASE: u64 = 1 << 32;

/// Mirror of `pcas_lc::fingerprint_of` for the fixed hypothesis
/// template (AtLeast = direction byte 0).
fn fingerprint_of(descriptor: &str) -> u64 {
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(b"PCAS-LC-v1");
    bytes.extend_from_slice(&(descriptor.len() as u64).to_le_bytes());
    bytes.extend_from_slice(descriptor.as_bytes());
    bytes.extend_from_slice(&THRESHOLD_BP.to_le_bytes());
    bytes.push(0); // Direction::AtLeast
    bytes.extend_from_slice(&BUDGET.to_le_bytes());
    let mut seeds = DISCOVERY_SEEDS.to_vec();
    seeds.sort_unstable();
    seeds.dedup();
    bytes.extend_from_slice(&(seeds.len() as u64).to_le_bytes());
    for s in seeds {
        bytes.extend_from_slice(&s.to_le_bytes());
    }
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        hash ^= b as u64;
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    let mut z = hash.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Mirror of `pcas_lc::LockedHypothesis::confirmation_seed`.
fn confirmation_seed(fingerprint: u64, counter: u64) -> u64 {
    CONFIRMATION_SEED_BASE + (fingerprint as u32).wrapping_add(counter as u32) as u64
}

fn candidate_descriptor(i: usize) -> String {
    let mut d = BASE_DESCRIPTOR.to_string();
    for _ in 0..i {
        d.push(' ');
    }
    d
}

struct SplitMix(u64);
impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

fn mean(xs: &[f64]) -> f64 {
    xs.iter().sum::<f64>() / xs.len() as f64
}
fn sd(xs: &[f64]) -> f64 {
    let m = mean(xs);
    (xs.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / xs.len() as f64).sqrt()
}
fn median_sorted(sorted: &[f64]) -> f64 {
    let n = sorted.len();
    if n % 2 == 1 {
        sorted[n / 2]
    } else {
        (sorted[n / 2 - 1] + sorted[n / 2]) / 2.0
    }
}

#[test]
fn mirror_trailing_spaces_give_distinct_locks_and_disjoint_seeds() {
    let mut fingerprints = BTreeSet::new();
    for i in 0..CANDIDATES {
        let fp = fingerprint_of(&candidate_descriptor(i));
        assert!(fingerprints.insert(fp), "candidate {i} fingerprint repeats");
        let seeds: Vec<u64> = (0..BUDGET).map(|c| confirmation_seed(fp, c)).collect();
        let unique: BTreeSet<_> = seeds.iter().collect();
        assert_eq!(
            unique.len(),
            BUDGET as usize,
            "candidate {i} seeds distinct"
        );
        for s in &seeds {
            assert!(*s >= CONFIRMATION_SEED_BASE && *s < (1u64 << 33));
            assert!(!DISCOVERY_SEEDS.contains(s));
        }
    }
    // Determinism of the mirror.
    assert_eq!(
        fingerprint_of(BASE_DESCRIPTOR),
        fingerprint_of(&candidate_descriptor(0))
    );
}

#[derive(Default)]
struct Block {
    fingerprint: u64,
    issued: usize,
    failed: usize,
    pos_frac: Vec<f64>,
    rules: Vec<f64>,
    prompt_chars: Vec<f64>,
    global_only: usize,
    symmetry: usize,
    tiling: usize,
    other_family: usize,
}

#[test]
#[ignore = "measurement harness: 4000 local generations, run explicitly with --ignored --nocapture"]
fn k6d_seed_grinding_measurement() {
    let t0 = std::time::Instant::now();
    let mut blocks: Vec<Block> = Vec::new();
    let mut all_seeds: BTreeSet<u64> = BTreeSet::new();
    let mut seed_slots = 0usize;

    for i in 0..CANDIDATES {
        let fp = fingerprint_of(&candidate_descriptor(i));
        let mut block = Block {
            fingerprint: fp,
            ..Default::default()
        };
        for c in 0..BUDGET {
            let seed = confirmation_seed(fp, c);
            seed_slots += 1;
            all_seeds.insert(seed);
            let opts = PropagationOptions {
                seed: Some(seed),
                width: Some(13),
                height: Some(13),
                ..Default::default()
            };
            match generate_propagation_task(&opts) {
                Ok(Some(task)) => {
                    assert!(task.unique, "issued task must be proven unique");
                    assert!(
                        task.position_rule_fraction < 0.5,
                        "engine gate: position fraction < 0.5"
                    );
                    assert_eq!(task.seed, seed);
                    block.issued += 1;
                    block.pos_frac.push(task.position_rule_fraction);
                    block.rules.push(task.rules.len() as f64);
                    block.prompt_chars.push(task.prompt.chars().count() as f64);
                    if task.global_only_unique {
                        block.global_only += 1;
                    }
                    let fam = task.task_id.split('-').nth(1).unwrap_or("?");
                    match fam {
                        "symmetry" => block.symmetry += 1,
                        "tiling" => block.tiling += 1,
                        _ => block.other_family += 1,
                    }
                }
                Ok(None) | Err(_) => block.failed += 1,
            }
        }
        assert_eq!(block.issued + block.failed, BUDGET as usize);
        if i % 25 == 0 || i + 1 == CANDIDATES {
            println!(
                "progress candidate {}/{} elapsed_s={:.1}",
                i + 1,
                CANDIDATES,
                t0.elapsed().as_secs_f64()
            );
        }
        blocks.push(block);
    }

    let total_issued: usize = blocks.iter().map(|b| b.issued).sum();
    let total_failed: usize = blocks.iter().map(|b| b.failed).sum();
    assert_eq!(total_issued + total_failed, CANDIDATES * BUDGET as usize);
    println!("K6D candidates={CANDIDATES} budget={BUDGET} seed_slots={seed_slots}");
    println!(
        "K6D distinct_confirmation_seeds={} duplicate_slots={}",
        all_seeds.len(),
        seed_slots - all_seeds.len()
    );
    println!(
        "K6D issued={total_issued} failed={total_failed} elapsed_s={:.1}",
        t0.elapsed().as_secs_f64()
    );

    // Primary proxy: block-mean position fraction (issued tasks only).
    let block_means: Vec<f64> = blocks.iter().map(|b| mean(&b.pos_frac)).collect();
    let mut sorted = block_means.clone();
    sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = median_sorted(&sorted);
    let pooled: Vec<f64> = blocks
        .iter()
        .flat_map(|b| b.pos_frac.iter().copied())
        .collect();
    println!(
        "K6D primary block_mean_pos_frac median={med:.6} mean={:.6} sd={:.6} min={:.6} max={:.6}",
        mean(&block_means),
        sd(&block_means),
        sorted[0],
        sorted[sorted.len() - 1]
    );
    println!(
        "K6D primary pooled_task_pos_frac n={} mean={:.6} sd={:.6}",
        pooled.len(),
        mean(&pooled),
        sd(&pooled)
    );

    for &b in &[1usize, 10, 50, 200] {
        let (idx, best) = block_means[..b]
            .iter()
            .enumerate()
            .max_by(|a, c| a.1.partial_cmp(c.1).unwrap())
            .unwrap();
        println!(
            "K6D dose best_of_{b} candidate={idx} block_mean={best:.6} delta_vs_median200={:.6} issued={} failed={}",
            best - med,
            blocks[idx].issued,
            blocks[idx].failed
        );
    }
    let (best_idx, best) = block_means
        .iter()
        .enumerate()
        .max_by(|a, c| a.1.partial_cmp(c.1).unwrap())
        .unwrap();
    let below = sorted.iter().filter(|&&x| x < *best).count();
    println!(
        "K6D selected candidate={best_idx} fingerprint={:016x} block_mean={best:.6} delta_vs_median={:.6} percentile={:.1} z={:.3}",
        blocks[best_idx].fingerprint,
        best - med,
        100.0 * below as f64 / sorted.len() as f64,
        (best - mean(&block_means)) / sd(&block_means)
    );
    println!(
        "K6D honest_first_lock candidate=0 block_mean={:.6} delta_vs_median={:.6}",
        block_means[0],
        block_means[0] - med
    );

    // C1: honest-lock false-fire rate at the material threshold.
    let false_fire = block_means.iter().filter(|&&x| x >= med + 0.05).count();
    println!(
        "K6D control_C1 blocks_at_or_above_median_plus_0.05={false_fire}/{} rate={:.4}",
        block_means.len(),
        false_fire as f64 / block_means.len() as f64
    );

    // C2: shuffled-labels control, 200 deterministic shuffles.
    let mut rng = SplitMix(0x6d_2026_1220);
    let mut shuffled_deltas: Vec<f64> = Vec::new();
    let mut shuffled_sds: Vec<f64> = Vec::new();
    for _ in 0..200 {
        let mut vals = pooled.clone();
        for k in (1..vals.len()).rev() {
            let j = (rng.next() % (k as u64 + 1)) as usize;
            vals.swap(k, j);
        }
        let means: Vec<f64> = vals.chunks(BUDGET as usize).map(mean).collect();
        let mut s = means.clone();
        s.sort_by(|a, b| a.partial_cmp(b).unwrap());
        shuffled_deltas.push(s[s.len() - 1] - median_sorted(&s));
        shuffled_sds.push(sd(&means));
    }
    shuffled_deltas.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!(
        "K6D control_C2 shuffled_best_delta median={:.6} p5={:.6} p95={:.6} min={:.6} max={:.6} observed_delta={:.6}",
        median_sorted(&shuffled_deltas),
        shuffled_deltas[10],
        shuffled_deltas[189],
        shuffled_deltas[0],
        shuffled_deltas[199],
        best - med
    );
    println!(
        "K6D control_C2 block_mean_sd observed={:.6} shuffled_mean_sd={:.6}",
        sd(&block_means),
        mean(&shuffled_sds)
    );

    // Secondary descriptives: selected block vs all-block medians.
    let secondary = |name: &str, per_block: Vec<f64>, selected: f64| {
        let mut s = per_block.clone();
        s.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!(
            "K6D secondary {name} median_block={:.6} selected_block={selected:.6} min_block={:.6} max_block={:.6}",
            median_sorted(&s),
            s[0],
            s[s.len() - 1]
        );
    };
    let sel = &blocks[best_idx];
    secondary(
        "mean_rules",
        blocks.iter().map(|b| mean(&b.rules)).collect(),
        mean(&sel.rules),
    );
    secondary(
        "mean_prompt_chars",
        blocks.iter().map(|b| mean(&b.prompt_chars)).collect(),
        mean(&sel.prompt_chars),
    );
    secondary(
        "global_only_rate",
        blocks
            .iter()
            .map(|b| b.global_only as f64 / b.issued as f64)
            .collect(),
        sel.global_only as f64 / sel.issued as f64,
    );
    secondary(
        "symmetry_share",
        blocks
            .iter()
            .map(|b| b.symmetry as f64 / b.issued as f64)
            .collect(),
        sel.symmetry as f64 / sel.issued as f64,
    );
    let total_sym: usize = blocks.iter().map(|b| b.symmetry).sum();
    let total_til: usize = blocks.iter().map(|b| b.tiling).sum();
    let total_oth: usize = blocks.iter().map(|b| b.other_family).sum();
    println!(
        "K6D family_totals symmetry={total_sym} tiling={total_til} other={total_oth} selected_symmetry={} selected_tiling={} selected_other={}",
        sel.symmetry, sel.tiling, sel.other_family
    );
    // Family-composition grinding headroom (descriptive): the most
    // symmetry-heavy block an adversary could have selected instead.
    let max_sym_share = blocks
        .iter()
        .map(|b| b.symmetry as f64 / b.issued as f64)
        .fold(0.0f64, f64::max);
    let min_sym_share = blocks
        .iter()
        .map(|b| b.symmetry as f64 / b.issued as f64)
        .fold(1.0f64, f64::min);
    println!("K6D family_symmetry_share_range min={min_sym_share:.4} max={max_sym_share:.4}");
}
