#![allow(clippy::needless_range_loop)] // measurement scripts index parallel tables by hypothesis id
//! Exact row-merging verification for the infer_kernel (v3).
//!
//! Question: does the library already merge candidates whose
//! full likelihood-row vector across hypotheses is identical
//! (even when feature signatures differ), and what speedups
//! does such merging actually give at the claimed scales
//! (42x at 500-2000 classes; 778x at 44 atoms)?
//!
//! UPDATE 2026-12-21 (queue item 1): canonical-key row merging
//! is now integrated into the library, so `compress: true` is
//! the canonical scheme and the "signature" scheme below now
//! measures that library path (duplicating row-canonical).
//! The text below describes the pre-integration state this
//! example was written against; see
//! examples/row_merge_library_measure.rs for library numbers.
//!
//! The library (`select_kernel`, `compress: true`) merges by
//! exact feature signature only (`signature_eq`/`signature_hash`
//! in infer_kernel.rs). This example implements, in-example
//! only, two exact row-merging variants and compares all four
//! selectors on identical pools/posteriors:
//!
//! * raw:       library, `compress: false` (evaluates pool)
//! * signature: library, `compress: true`  (evaluates sig classes)
//! * row-literal: group by bit-identical full row matrix
//!   (all hypotheses x outcomes, via public `likelihood_row`)
//!   plus cost/risk bits; evaluate one feasible lowest-id rep
//!   per row class. NOTE: grouping itself computes every
//!   candidate's rows, which is the expensive part of scoring.
//! * row-canonical: group by a cheap sufficient statistic that
//!   implies bit-identical rows for any hypothesis set: cost
//!   bits, risk bits, total-load bits (summed in feature order,
//!   exactly as `program_load` does), and first-wins feature
//!   bits for every atom referenced by some hypothesis term.
//!   Atoms no hypothesis references, later duplicate entries,
//!   and split loads enter only through the total. This is
//!   sufficient, not necessary: saturation collisions (different
//!   loads rounding to identical rows) are merged by row-literal
//!   but not by row-canonical.
//!
//! Every scheme must return the identical chosen id as raw and
//! a score within 1e-12; asserted in every pool and trial.
//! EIG scoring of reps replicates the library's mixed-row
//! mutual-information arithmetic in the same summation order
//! (epsilon/base are the ones this example constructs the
//! posterior with), so scores are bit-comparable; the assert
//! against the library raw score checks the replica each time.
//!
//! Usage: cargo run --release -p engine-complexity \
//!   --example row_merge_measure
use engine_complexity::infer_kernel::{
    grammar_hypotheses, likelihood_row, mdl_prior, select_kernel, standard_atoms, KernelCandidate,
    KernelConfig, KernelPosterior, ProgramHypothesis, DEFAULT_EPSILON, DEFAULT_GAMMA,
    DEFAULT_MDL_LAMBDA, OUTCOMES,
};
use std::collections::{HashMap, HashSet};
use std::hint::black_box;
use std::time::Instant;

const BASE: [f64; OUTCOMES] = [0.30, 0.10, 0.20, 0.20, 0.05, 0.15];

fn cand(id: u64, features: Vec<(usize, f64)>) -> KernelCandidate {
    KernelCandidate {
        id,
        branch: "row_merge".into(),
        features,
        twin_group: 0,
        cost: 0.0,
        shortcut_risk: 0.0,
        seed: 900_000 + id,
    }
}

fn posterior(hyps: &[ProgramHypothesis]) -> KernelPosterior {
    let prior = mdl_prior(hyps, DEFAULT_MDL_LAMBDA);
    KernelPosterior::new(&prior, DEFAULT_GAMMA, DEFAULT_EPSILON, BASE).expect("posterior")
}

/// Normalized base exactly as KernelPosterior::new computes it.
fn normalized_base() -> [f64; OUTCOMES] {
    let s: f64 = BASE.iter().sum();
    let mut b = BASE;
    for v in b.iter_mut() {
        *v /= s;
    }
    b
}

/// Library-identical EIG from unmixed rows (mixed_rows +
/// eig_from_rows arithmetic, same summation order).
fn eig_from_unmixed(p: &[f64], rows: &[[f64; OUTCOMES]], base: &[f64; OUTCOMES]) -> f64 {
    let mixed = |row: &[f64; OUTCOMES], o: usize| {
        (1.0 - DEFAULT_EPSILON) * row[o] + DEFAULT_EPSILON * base[o]
    };
    let mut q = [0.0; OUTCOMES];
    for h in 0..p.len() {
        for o in 0..OUTCOMES {
            q[o] += p[h] * mixed(&rows[h], o);
        }
    }
    let mut mi = 0.0;
    for h in 0..p.len() {
        if p[h] <= 0.0 {
            continue;
        }
        for o in 0..OUTCOMES {
            let l = mixed(&rows[h], o);
            if l > 0.0 && q[o] > 0.0 {
                mi += p[h] * l * (l / q[o]).ln();
            }
        }
    }
    mi.max(0.0)
}

fn rows_of(hyps: &[ProgramHypothesis], c: &KernelCandidate) -> Vec<[f64; OUTCOMES]> {
    hyps.iter().map(|h| likelihood_row(h, c)).collect()
}

fn rows_bit_eq(a: &[[f64; OUTCOMES]], b: &[[f64; OUTCOMES]]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b.iter()).all(|(x, y)| {
            x.iter()
                .zip(y.iter())
                .all(|(u, v)| u.to_bits() == v.to_bits())
        })
}

fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58476D1CE4E5B9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94D049BB133111EB);
    x ^ (x >> 31)
}

struct Outcome {
    index: usize,
    id: u64,
    score: f64,
    classes: usize,
    evaluated: usize,
    rows_computed: usize,
}

/// Pick best rep with the library's tie rule (score tolerance
/// 1e-12, then lowest id). `score_of` returns penalized score.
fn pick_best(
    pool: &[KernelCandidate],
    reps: &[usize],
    mut score_of: impl FnMut(usize) -> f64,
) -> (usize, f64) {
    let mut best: Option<(usize, f64)> = None;
    for &i in reps {
        let score = score_of(i);
        let better = match best {
            None => true,
            Some((bi, bs)) => {
                score > bs + 1e-12 || ((score - bs).abs() <= 1e-12 && pool[i].id < pool[bi].id)
            }
        };
        if better {
            best = Some((i, score));
        }
    }
    best.expect("non-empty reps")
}

fn penalized(cfg: &KernelConfig, c: &KernelCandidate, eig: f64) -> f64 {
    eig - cfg.lambda_cost * c.cost - cfg.mu_shortcut * c.shortcut_risk
}

/// Literal identical-row merging: compute every feasible
/// candidate's full row matrix, group by (row bits, cost bits,
/// risk bits) with exact comparison on hash hits, rep =
/// feasible lowest id, score reps only.
fn select_row_literal(
    p: &[f64],
    hyps: &[ProgramHypothesis],
    pool: &[KernelCandidate],
    used: &HashSet<u64>,
    cfg: &KernelConfig,
    base: &[f64; OUTCOMES],
) -> Outcome {
    let mut reps: Vec<usize> = Vec::new();
    let mut rep_rows: Vec<Vec<[f64; OUTCOMES]>> = Vec::new();
    let mut by_hash: HashMap<u64, Vec<usize>, MixBuild> = HashMap::default();
    let mut rows_computed = 0usize;
    for (i, c) in pool.iter().enumerate() {
        if used.contains(&c.seed) {
            continue;
        }
        let rows = rows_of(hyps, c);
        rows_computed += 1;
        let mut h = mix64(c.cost.to_bits() ^ c.shortcut_risk.to_bits().rotate_left(32));
        for row in &rows {
            for v in row {
                // Cheap fx-style combine; exact row comparison
                // on hash hits keeps grouping exact regardless.
                h = (h.rotate_left(5) ^ v.to_bits()).wrapping_mul(0x517c_c1b7_2722_0a95);
            }
        }
        let slots = by_hash.entry(h).or_default();
        let mut matched = None;
        for &slot in slots.iter() {
            let r = &pool[reps[slot]];
            if r.cost.to_bits() == c.cost.to_bits()
                && r.shortcut_risk.to_bits() == c.shortcut_risk.to_bits()
                && rows_bit_eq(&rep_rows[slot], &rows)
            {
                matched = Some(slot);
                break;
            }
        }
        match matched {
            None => {
                slots.push(reps.len());
                reps.push(i);
                rep_rows.push(rows);
            }
            Some(slot) => {
                if c.id < pool[reps[slot]].id {
                    reps[slot] = i;
                    rep_rows[slot] = rows;
                }
            }
        }
    }
    let classes = reps.len();
    // Score from the cached rep rows (no recomputation).
    let rep_pos: HashMap<usize, usize> = reps.iter().enumerate().map(|(s, &i)| (i, s)).collect();
    let (index, score) = pick_best(pool, &reps, |i| {
        penalized(
            cfg,
            &pool[i],
            eig_from_unmixed(p, &rep_rows[rep_pos[&i]], base),
        )
    });
    Outcome {
        index,
        id: pool[index].id,
        score,
        classes,
        evaluated: classes,
        rows_computed,
    }
}

/// Splitmix-style hasher for grouping maps. Disclosed
/// asymmetry: the library signature path uses std SipHash on a
/// (u64, u64) key; canonical/row grouping here uses this
/// cheaper hasher, as a library integration would.
#[derive(Default)]
struct MixHasher(u64);
impl std::hash::Hasher for MixHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = mix64(self.0 ^ b as u64);
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = mix64(self.0 ^ n);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}
type MixBuild = std::hash::BuildHasherDefault<MixHasher>;

fn referenced_atoms(hyps: &[ProgramHypothesis]) -> Vec<bool> {
    let mut max_atom = 0usize;
    for h in hyps {
        for t in &h.terms {
            max_atom = max_atom.max(t.a).max(t.b.unwrap_or(0));
        }
    }
    let mut s = vec![false; max_atom + 1];
    for h in hyps {
        for t in &h.terms {
            s[t.a] = true;
            if let Some(b) = t.b {
                s[b] = true;
            }
        }
    }
    s
}

/// Sufficient statistic for bit-identical rows: flat key
/// [cost bits, risk bits, total-load bits, (atom, first-wins
/// load bits) for referenced atoms, sorted by atom], written
/// into a reusable buffer (no per-candidate allocation; the
/// key is cloned only when a new class is created).
/// See module doc.
fn canonical_key_into(c: &KernelCandidate, referenced: &[bool], key: &mut Vec<u64>) {
    let total: f64 = c.features.iter().map(|(_, v)| *v).sum();
    let mut pairs: Vec<(usize, u64)> = Vec::new();
    let mut seen: Vec<usize> = Vec::new();
    for (a, v) in &c.features {
        // First occurrence wins in feature(), even if it is 0.0
        // and a later duplicate is nonzero: mark seen before
        // the nonzero filter.
        if *a < referenced.len() && referenced[*a] && !seen.contains(a) {
            seen.push(*a);
            if *v != 0.0 {
                pairs.push((*a, v.to_bits()));
            }
        }
    }
    pairs.sort_unstable();
    key.clear();
    key.push(c.cost.to_bits());
    key.push(c.shortcut_risk.to_bits());
    key.push(total.to_bits());
    for (a, bits) in pairs {
        key.push(a as u64);
        key.push(bits);
    }
}

/// Canonical-key row merging: O(features) grouping per
/// candidate, score reps only (rows computed for reps only).
fn select_row_canonical(
    p: &[f64],
    hyps: &[ProgramHypothesis],
    pool: &[KernelCandidate],
    used: &HashSet<u64>,
    cfg: &KernelConfig,
    base: &[f64; OUTCOMES],
) -> Outcome {
    let referenced = referenced_atoms(hyps);
    let mut reps: Vec<usize> = Vec::new();
    let mut rep_keys: Vec<Vec<u64>> = Vec::new();
    let mut by_hash: HashMap<u64, Vec<usize>, MixBuild> = HashMap::default();
    let mut key_buf: Vec<u64> = Vec::new();
    for (i, c) in pool.iter().enumerate() {
        if used.contains(&c.seed) {
            continue;
        }
        canonical_key_into(c, &referenced, &mut key_buf);
        let mut h = 0x9E37_79B9_7F4A_7C15u64;
        for &w in &key_buf {
            h = (h.rotate_left(5) ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        let slots = by_hash.entry(h).or_default();
        let mut matched = None;
        for &slot in slots.iter() {
            if rep_keys[slot] == key_buf {
                matched = Some(slot);
                break;
            }
        }
        match matched {
            None => {
                slots.push(reps.len());
                reps.push(i);
                rep_keys.push(key_buf.clone());
            }
            Some(slot) => {
                if c.id < pool[reps[slot]].id {
                    reps[slot] = i;
                }
            }
        }
    }
    let classes = reps.len();
    let (index, score) = pick_best(pool, &reps, |i| {
        penalized(
            cfg,
            &pool[i],
            eig_from_unmixed(p, &rows_of(hyps, &pool[i]), base),
        )
    });
    Outcome {
        index,
        id: pool[index].id,
        score,
        classes,
        evaluated: classes,
        rows_computed: classes,
    }
}

fn library_select(
    post: &KernelPosterior,
    hyps: &[ProgramHypothesis],
    pool: &[KernelCandidate],
    used_seeds: &[u64],
    cfg: &KernelConfig,
) -> Outcome {
    let sel = select_kernel(post, hyps, pool, used_seeds, &[], cfg).expect("select_kernel");
    Outcome {
        index: sel.candidate_index,
        id: pool[sel.candidate_index].id,
        score: sel.score,
        classes: sel.classes,
        evaluated: sel.evaluated,
        rows_computed: sel.evaluated,
    }
}

fn median_ms(mut times: Vec<f64>) -> f64 {
    if times.is_empty() {
        return f64::NAN;
    }
    times.sort_by(|a, b| a.total_cmp(b));
    times[times.len() / 2]
}

/// Time all four schemes (median of `repeats`), assert exact
/// agreement with raw, print one accounting line.
fn bench(
    name: &str,
    hyps: &[ProgramHypothesis],
    pool: &[KernelCandidate],
    cfg: &KernelConfig,
    repeats: usize,
) {
    let post = posterior(hyps);
    let p = post.probabilities();
    let base = normalized_base();
    let used: HashSet<u64> = HashSet::new();
    let raw_cfg = KernelConfig {
        compress: false,
        ..*cfg
    };
    let sig_cfg = KernelConfig {
        compress: true,
        ..*cfg
    };

    // One untimed warmup per scheme, then timed repeats with
    // rotated scheme order (first-run/cache bias hit raw in an
    // earlier version of this bench).
    let run_scheme = |which: usize| -> Outcome {
        match which {
            0 => library_select(&post, hyps, pool, &[], &raw_cfg),
            1 => library_select(&post, hyps, pool, &[], &sig_cfg),
            2 => select_row_literal(&p, hyps, pool, &used, cfg, &base),
            _ => select_row_canonical(&p, hyps, pool, &used, cfg, &base),
        }
    };
    let mut outs: Vec<Option<Outcome>> = (0..4).map(|_| None).collect();
    let mut times: Vec<Vec<f64>> = vec![Vec::new(); 4];
    for which in 0..4 {
        black_box(run_scheme(which).id);
    }
    for r in 0..repeats {
        for k in 0..4 {
            let which = (k + r) % 4;
            let t0 = Instant::now();
            let o = run_scheme(which);
            times[which].push(t0.elapsed().as_secs_f64() * 1e3);
            black_box(o.id);
            outs[which] = Some(o);
        }
    }
    let mut outs = outs.into_iter().map(|o| o.unwrap());
    let (raw, sig, lit, can) = (
        outs.next().unwrap(),
        outs.next().unwrap(),
        outs.next().unwrap(),
        outs.next().unwrap(),
    );
    let (t_raw, t_sig, t_lit, t_can) = (
        median_ms(times[0].clone()),
        median_ms(times[1].clone()),
        median_ms(times[2].clone()),
        median_ms(times[3].clone()),
    );

    for (label, o) in [
        ("signature", &sig),
        ("row-literal", &lit),
        ("row-canonical", &can),
    ] {
        assert_eq!(o.id, raw.id, "{name}: {label} chosen id != raw");
        assert!(
            (o.score - raw.score).abs() < 1e-12,
            "{name}: {label} score diff {}",
            (o.score - raw.score).abs()
        );
    }
    println!(
        "{name}: pool={} hyps={} repeats={repeats} chosen_id={} score={:.12}\n  \
         raw       classes={} evaluated={} rows_computed={} median_ms={:.3}\n  \
         signature classes={} evaluated={} rows_computed={} median_ms={:.3} speedup_vs_raw={:.2}x\n  \
         row-lit   classes={} evaluated={} rows_computed={} median_ms={:.3} speedup_vs_raw={:.2}x\n  \
         row-canon classes={} evaluated={} rows_computed={} median_ms={:.3} speedup_vs_raw={:.2}x speedup_vs_signature={:.2}x",
        pool.len(),
        hyps.len(),
        raw.id,
        raw.score,
        raw.classes,
        raw.evaluated,
        raw.rows_computed,
        t_raw,
        sig.classes,
        sig.evaluated,
        sig.rows_computed,
        t_sig,
        t_raw / t_sig,
        lit.classes,
        lit.evaluated,
        lit.rows_computed,
        t_lit,
        t_raw / t_lit,
        can.classes,
        can.evaluated,
        can.rows_computed,
        t_can,
        t_raw / t_can,
        t_sig / t_can,
    );
}

/// Witness pairs: different signatures, identical rows (or not).
fn witnesses(hyps: &[ProgramHypothesis]) {
    let post = posterior(hyps);
    let base = normalized_base();
    let p = post.probabilities();
    let cases: Vec<(&str, KernelCandidate, KernelCandidate)> = vec![
        (
            "undistinguished_atom_swap (100,1.0) vs (101,1.0), hyps over atoms 0..10",
            cand(1, vec![(100, 1.0)]),
            cand(2, vec![(101, 1.0)]),
        ),
        (
            "split_load (100,0.5)+(101,0.5) vs (102,1.0)",
            cand(1, vec![(100, 0.5), (101, 0.5)]),
            cand(2, vec![(102, 1.0)]),
        ),
        (
            "duplicate_atom (0,0.5)+(0,0.9) vs (0,0.5)+(100,0.9) [first-wins + total]",
            cand(1, vec![(0, 0.5), (0, 0.9)]),
            cand(2, vec![(0, 0.5), (100, 0.9)]),
        ),
        (
            "saturation (100,10000.0) vs (101,20000.0) [strict underflows to 0, profile capped: rows equal, canonical keys differ]",
            cand(1, vec![(100, 10000.0)]),
            cand(2, vec![(101, 20000.0)]),
        ),
        (
            "permuted_in_grammar (0,1.0) vs (1,1.0) [ordered rows differ; EIG equal only under symmetric posterior]",
            cand(1, vec![(0, 1.0)]),
            cand(2, vec![(1, 1.0)]),
        ),
        (
            "near_identical (0,1.0) vs (0,1.0+1e-9) [must NOT merge]",
            cand(1, vec![(0, 1.0)]),
            cand(2, vec![(0, 1.0 + 1e-9)]),
        ),
        (
            "zero_entry (0,0.5) vs (0,0.5)+(3,0.0) [signature already merges]",
            cand(1, vec![(0, 0.5)]),
            cand(2, vec![(0, 0.5), (3, 0.0)]),
        ),
    ];
    for (label, a, b) in &cases {
        let (ra, rb) = (rows_of(hyps, a), rows_of(hyps, b));
        let max_diff = ra
            .iter()
            .zip(rb.iter())
            .flat_map(|(x, y)| x.iter().zip(y.iter()).map(|(u, v)| (u - v).abs()))
            .fold(0.0f64, f64::max);
        let pair = vec![a.clone(), b.clone()];
        let sig_classes = library_select(&post, hyps, &pair, &[], &KernelConfig::default()).classes;
        let eig_a = eig_from_unmixed(&p, &ra, &base);
        let eig_b = eig_from_unmixed(&p, &rb, &base);
        println!(
            "witness {label}: signature_classes={sig_classes}/2 rows_bit_identical={} max_row_diff={:.3e} eig_diff={:.3e}",
            rows_bit_eq(&ra, &rb),
            max_diff,
            (eig_a - eig_b).abs()
        );
    }
    // Identical rows but different cost: merging on rows alone
    // is WRONG under a cost penalty; the key must include cost.
    let mut cheap = cand(1, vec![(100, 1.0)]);
    let mut dear = cand(2, vec![(101, 1.0)]);
    cheap.cost = 0.0;
    dear.cost = 1.0;
    let cfg = KernelConfig {
        lambda_cost: 0.5,
        ..KernelConfig::default()
    };
    let pool = vec![dear.clone(), cheap.clone()];
    let raw = library_select(
        &post,
        hyps,
        &pool,
        &[],
        &KernelConfig {
            compress: false,
            ..cfg
        },
    );
    println!(
        "witness cost_differs_same_rows: raw chosen_id={} (cheap id=1 must win under lambda_cost=0.5); row key includes cost/risk bits",
        raw.id
    );
    assert_eq!(raw.id, 1);
}

/// Tie-break / feasibility: rep is feasible lowest id, not
/// first encountered; used seed of lowest id passes to next.
fn tie_and_feasibility(hyps: &[ProgramHypothesis]) {
    let post = posterior(hyps);
    let p = post.probabilities();
    let base = normalized_base();
    let cfg = KernelConfig::default();
    // Same row class, ids shuffled; a distinct weaker candidate.
    let mut pool = vec![
        cand(50, vec![(100, 1.0)]),
        cand(7, vec![(101, 1.0)]),
        cand(33, vec![(102, 0.5), (103, 0.5)]),
        cand(9, vec![(0, 0.05)]),
    ];
    for c in pool.iter_mut() {
        c.seed = 700_000 + c.id;
    }
    let raw = library_select(
        &post,
        hyps,
        &pool,
        &[],
        &KernelConfig {
            compress: false,
            ..cfg
        },
    );
    let lit = select_row_literal(&p, hyps, &pool, &HashSet::new(), &cfg, &base);
    let can = select_row_canonical(&p, hyps, &pool, &HashSet::new(), &cfg, &base);
    println!(
        "tie: raw_id={} row-lit_id={} row-canon_id={} row_classes={} canon_classes={}",
        raw.id, lit.id, can.id, lit.classes, can.classes
    );
    assert_eq!(raw.id, lit.id);
    assert_eq!(raw.id, can.id);
    // Mark the winning candidate's seed used: all schemes must
    // move to the next feasible member / next best identically.
    let winner_seed = pool[raw.index].seed;
    let used: HashSet<u64> = [winner_seed].into_iter().collect();
    let raw2 = library_select(
        &post,
        hyps,
        &pool,
        &[winner_seed],
        &KernelConfig {
            compress: false,
            ..cfg
        },
    );
    let lit2 = select_row_literal(&p, hyps, &pool, &used, &cfg, &base);
    let can2 = select_row_canonical(&p, hyps, &pool, &used, &cfg, &base);
    println!(
        "tie+used_seed: raw_id={} row-lit_id={} row-canon_id={}",
        raw2.id, lit2.id, can2.id
    );
    assert_eq!(raw2.id, lit2.id);
    assert_eq!(raw2.id, can2.id);
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        mix64(self.0)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn pick(&mut self, xs: &[f64]) -> f64 {
        xs[self.below(xs.len())]
    }
}

/// Randomized exactness trials with penalties on, mixing
/// in-grammar / undistinguished / duplicate / split /
/// saturation / zero features and shuffled ids.
fn exactness_trials(
    label: &str,
    hyps: &[ProgramHypothesis],
    n_atoms: usize,
    trials: usize,
    pool_size: usize,
) {
    let post = posterior(hyps);
    let p = post.probabilities();
    let base = normalized_base();
    let cfg = KernelConfig {
        lambda_cost: 0.3,
        mu_shortcut: 0.7,
        ..KernelConfig::default()
    };
    let loads = [0.0, 0.25, 0.5, 0.85, 1.2, 10000.0];
    let mut ok = 0usize;
    let mut sig_classes_total = 0usize;
    let mut row_classes_total = 0usize;
    let mut canon_classes_total = 0usize;
    for t in 0..trials {
        let mut rng = Rng(0x5EED_0001 + t as u64 * 7919 + n_atoms as u64);
        let mut pool: Vec<KernelCandidate> = Vec::new();
        for i in 0..pool_size {
            let nf = 1 + rng.below(3);
            let mut feats = Vec::new();
            for _ in 0..nf {
                let atom = match rng.below(4) {
                    0 | 1 => rng.below(n_atoms),
                    2 => n_atoms + rng.below(50), // undistinguished
                    _ => rng.below(n_atoms),      // may duplicate
                };
                feats.push((atom, rng.pick(&loads)));
            }
            let mut c = cand((pool_size - i) as u64, feats); // reversed ids
            c.cost = rng.pick(&[0.0, 0.1, 0.2]);
            c.shortcut_risk = rng.pick(&[0.0, 0.05]);
            pool.push(c);
        }
        let raw = library_select(
            &post,
            hyps,
            &pool,
            &[],
            &KernelConfig {
                compress: false,
                ..cfg
            },
        );
        let sig = library_select(&post, hyps, &pool, &[], &cfg);
        let lit = select_row_literal(&p, hyps, &pool, &HashSet::new(), &cfg, &base);
        let can = select_row_canonical(&p, hyps, &pool, &HashSet::new(), &cfg, &base);
        sig_classes_total += sig.classes;
        row_classes_total += lit.classes;
        canon_classes_total += can.classes;
        assert!(
            lit.classes <= sig.classes,
            "row classes must refine-coarsen signature"
        );
        assert!(
            lit.classes <= can.classes,
            "canonical is sufficient, not necessary"
        );
        if [sig.id, lit.id, can.id].iter().all(|&id| id == raw.id)
            && [sig.score, lit.score, can.score]
                .iter()
                .all(|s| (s - raw.score).abs() < 1e-12)
        {
            ok += 1;
        } else {
            panic!(
                "{label} trial {t}: raw id={} score={} sig id={} lit id={} can id={}",
                raw.id, raw.score, sig.id, lit.id, can.id
            );
        }
    }
    println!(
        "exactness {label}: {ok}/{trials} trials identical chosen id + score<1e-12 (raw vs signature vs row-lit vs row-canon); \
         mean classes pool={pool_size} signature={:.1} row={:.1} canonical={:.1}",
        sig_classes_total as f64 / trials as f64,
        row_classes_total as f64 / trials as f64,
        canon_classes_total as f64 / trials as f64,
    );
}

fn main() {
    // No arguments: a stray argument used to be ignored while
    // the full measurement ran (fuzz 2026-12-23).
    if std::env::args_os().len() > 1 {
        eprintln!("usage: row_merge_measure  (no arguments; fixed seeded measurement)");
        std::process::exit(2);
    }
    let atoms10 = standard_atoms();
    let hyps10 = grammar_hypotheses(&atoms10);
    println!(
        "atoms=10 hyps={} (4+10+45); atoms=44 hyps would be 4+44+946=994",
        hyps10.len()
    );
    witnesses(&hyps10);
    tie_and_feasibility(&hyps10);
    exactness_trials("atoms10", &hyps10, 10, 200, 120);

    let cfg = KernelConfig::default();

    // Claim scale A1: 500/1000/2000 signature classes, each
    // duplicated 25x (pool = 25 * classes), in-grammar features
    // (row classes == signature classes: row merging adds
    // nothing beyond signature compression here).
    for classes in [500usize, 1000, 2000] {
        let pool: Vec<KernelCandidate> = (0..classes * 25)
            .map(|i| {
                let s = i % classes;
                cand(
                    i as u64,
                    vec![
                        (s % 10, 0.20 + 0.01 * ((s / 10) % 20) as f64),
                        ((s + 3) % 10, 0.30 + 0.01 * ((s / 200) % 10) as f64),
                    ],
                )
            })
            .collect();
        bench(
            &format!("sigdup_classes{classes}_dup25"),
            &hyps10,
            &pool,
            &cfg,
            5,
        );
    }

    // Claim scale A2: 500/1000/2000 signature classes collapsing
    // to 3 row classes (undistinguished atom varies per
    // signature), each signature duplicated 25x. This is where
    // row merging can beat signature compression.
    for classes in [500usize, 1000, 2000] {
        let pool: Vec<KernelCandidate> = (0..classes * 25)
            .map(|i| {
                let s = i % classes;
                cand(i as u64, vec![(0, 0.5), (1000 + s, [0.3, 0.6, 0.9][s % 3])])
            })
            .collect();
        bench(
            &format!("rowcollapse_sigclasses{classes}_dup25"),
            &hyps10,
            &pool,
            &cfg,
            5,
        );
    }

    // Adversarial: all-distinct rows (no merging possible;
    // grouping is pure overhead).
    let pool: Vec<KernelCandidate> = (0..5000usize)
        .map(|i| {
            cand(
                i as u64,
                vec![
                    (i % 10, 0.10 + 0.001 * (i / 10) as f64),
                    ((i + 3) % 10, 0.45),
                ],
            )
        })
        .collect();
    bench("adversarial_all_distinct_rows", &hyps10, &pool, &cfg, 9);

    // Adversarial: near-identical but not identical rows.
    let pool: Vec<KernelCandidate> = (0..2000usize)
        .map(|i| cand(i as u64, vec![(0, 0.5 + i as f64 * 1e-9)]))
        .collect();
    bench("adversarial_near_identical_1e-9", &hyps10, &pool, &cfg, 9);

    // Claim scale B: 44 atoms => 994 hypotheses.
    let atom_names: Vec<String> = (0..44).map(|i| format!("atom{i}")).collect();
    let atoms44: Vec<&str> = atom_names.iter().map(|s| s.as_str()).collect();
    let hyps44 = grammar_hypotheses(&atoms44);
    println!("atoms=44 hyps={}", hyps44.len());
    exactness_trials("atoms44", &hyps44, 44, 20, 150);

    // B1: 8000 distinct signatures collapsing to 3 row classes.
    let pool: Vec<KernelCandidate> = (0..8000usize)
        .map(|i| cand(i as u64, vec![(0, 0.6), (1000 + i, [0.3, 0.6, 0.9][i % 3])]))
        .collect();
    bench("atoms44_rowcollapse_pool8000", &hyps44, &pool, &cfg, 3);

    // B2: existing signature compression at 44 atoms: 54
    // signatures duplicated over an 8000 pool (row classes ==
    // signature classes; row merging adds nothing).
    let pool: Vec<KernelCandidate> = (0..8000usize)
        .map(|i| {
            let s = i % 54;
            cand(
                i as u64,
                vec![(s % 44, 0.30 + 0.15 * (s / 9) as f64), ((s + 3) % 44, 0.45)],
            )
        })
        .collect();
    bench("atoms44_sigdup54_pool8000", &hyps44, &pool, &cfg, 3);

    println!("ALL ASSERTIONS PASSED");
}

#[cfg(test)]
mod tests {
    use super::*;
    // Correspondence for lean/EmpiricalMeasure.lean.
    #[test]
    fn empirical_laws_canonical_key_and_median() {
        // Canonical key: first occurrence wins, unreferenced
        // atoms and later duplicates do not enter the key;
        // equal keys for candidates differing only there.
        let referenced = vec![true, true, false];
        let a = cand(1, vec![(0, 0.5), (2, 9.0), (0, 7.0)]);
        let b = cand(2, vec![(0, 0.5), (2, 1.0)]);
        // Totals differ (17 vs 1.5) so keys differ by total;
        // with equal totals the keys coincide.
        let c = cand(3, vec![(0, 0.5), (2, 16.0)]);
        let (mut ka, mut kb, mut kc) = (Vec::new(), Vec::new(), Vec::new());
        canonical_key_into(&a, &referenced, &mut ka);
        canonical_key_into(&b, &referenced, &mut kb);
        canonical_key_into(&c, &referenced, &mut kc);
        assert_ne!(ka, kb);
        assert_eq!(ka, kc);
        // rows_bit_eq is reflexive and length-sensitive.
        let rows = vec![[0.5; OUTCOMES]];
        assert!(rows_bit_eq(&rows, &rows));
        assert!(!rows_bit_eq(&rows, &[]));
        // Penalized score: eig minus weighted cost/risk.
        let cfg = KernelConfig {
            lambda_cost: 0.3,
            mu_shortcut: 0.7,
            ..KernelConfig::default()
        };
        let mut cand1 = cand(1, vec![]);
        cand1.cost = 1.0;
        cand1.shortcut_risk = 1.0;
        assert!((penalized(&cfg, &cand1, 2.0) - 1.0).abs() < 1e-12);
        assert!(median_ms(vec![]).is_nan());
        assert_eq!(median_ms(vec![2.0, 1.0]), 2.0);
        // normalized_base sums to 1.
        assert!((normalized_base().iter().sum::<f64>() - 1.0).abs() < 1e-12);
    }
}
