//! HS/PERM size floor (difficulty v3, diagnostic only).
//!
//! Locked question (yellow/LOCK-V3.md §2): what is the smallest
//! `n` in {16,20,24} at which HS-PARITY and PERM-REL withstand
//! red's new cheap attacks, with every larger size also
//! withstanding them? Generation uses the existing
//! `difficulty_asymmetry::generate_with_secret` path unchanged
//! (this module imports it, never edits it); the measurement
//! secret follows the lock §5 protocol (yellow commitment, env
//! delivery, revealed afterwards for exact rerun).
//!
//! Prior basis: at n=10 the new attacks broke both families
//! (HS pair-flip 6/20, WalkSAT 3/20; PERM WalkSAT-swap 12/20,
//! insertion 5/20) and at n=28 all were 0/20 (red/HELDOUT2.md,
//! seeds 21001-21020, budget 30n). No family claim without a
//! size floor; a cell success is never read back onto smaller
//! sizes. Bars are the same as held-out (cheap <= 2/20 per cell,
//! honest/certificate 100%) on a fresh denominator with red's
//! own attacks added; no bar was lowered.
//!
//! Decision rule, locked before measurement: the declared floor
//! is the smallest n passing every bar provided every larger n
//! also passes in both families (one shared floor; per-family
//! floors also reported). Success at 16 = floor 16, not lower
//! (11-15 unmeasured). Failure at 24 in either family = no floor
//! <= 24 and the narrowing claim is killed. A non-monotone
//! result (smaller passes, larger fails) = no floor claim at
//! all and the floor form is killed; the passing cell is never
//! cherry-picked.
//!
//! Cheap battery per cell, hard budget `30*n` candidate
//! evaluations per task per solver (every evaluated candidate
//! counts 1; fixed and random starts inside the budget): the
//! whole existing named battery via `cheap_solve`, plus new —
//! HS: focused WalkSAT (noise 0.2), pair-flip, single-flip,
//! simulated annealing; PERM: focused WalkSAT-swap, Or-opt
//! insertion, 2-opt reversal, annealing. Enumeration is priced
//! in the same unit: HS space at n=16 is 65536 against a budget
//! of 480, so no enumeration sits inside the bar; any wider
//! enumeration is diagnostic, explicitly priced, outside the
//! bar, and never hidden.
//!
//! Ablation on the same ids (separate denominator): the
//! matching local solver (`ablation_solver`) must reach
//! >= 18/20 on the ablated variant and <= 2/20 on the full
//! > variant in every cell, else the load is formatting, not
//! > coupling.
//!
//! Marginal quietness: frozen classifiers fitted only on
//! dev-fit seeds 72001-72060 (dev secret declared in
//! `exact_cover_planning::DEV_SECRET`); HS per-bit accuracy
//! <= 0.550 (chance 0.500), PERM per-position accuracy
//! <= chance + 0.050, exact recovery <= 2/20 per cell.
//!
//! Diagnostic only; headline stays refused (memorization ruler
//! pass 0/11, fail 11/11) regardless. No AI-difficulty sentence
//! follows from this module alone.

use crate::difficulty_asymmetry::{
    ablation_solver, cheap_baselines, cheap_solve, count_solutions_capped,
    generate_ablated_with_secret, generate_with_secret, honest_solve, prompt_leaks,
    verify_certificate, Answer, Family, HsPresented, PermPresented, Presented, Rng, Task,
};
use crate::exact_cover_planning::{fit_logistic, SignatureClassifier, DEV_SECRET};
use std::collections::HashSet;

/// Locked A ids: HS/PERM x n in {16,20,24} x seeds 51001-51020
/// (120 ids). Never measured before fingerprint + yellow secret
/// commitment.
pub fn locked_floor_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(120);
    for family in [Family::HsParity, Family::PermRel] {
        for n in [16usize, 20, 24] {
            for seed in 51001..=51020usize {
                ids.push(format!("DA-{}-n{n}-s{seed}", family.name()));
            }
        }
    }
    ids
}

/// New cheap attacks added in v3, per family.
pub fn new_cheap_baselines(family: Family) -> &'static [&'static str] {
    match family {
        Family::HsParity => &["walksat-focused", "pair-flip", "single-flip", "annealing"],
        Family::PermRel => &[
            "walksat-swap",
            "or-opt-insertion",
            "two-opt-reversal",
            "annealing",
        ],
        Family::PlanIrrev => &[],
    }
}

fn hs_score(hs: &HsPresented, x: &[u8]) -> usize {
    hs.a.iter()
        .zip(&hs.b)
        .filter(|(row, bi)| {
            row.iter()
                .zip(x)
                .fold(0u8, |acc, (aij, xj)| acc ^ (aij & xj))
                == **bi
        })
        .count()
}

fn perm_score(perm: &PermPresented, order: &[usize]) -> usize {
    let pairs: HashSet<(usize, usize)> = perm.pairs.iter().copied().collect();
    order
        .windows(2)
        .filter(|w| pairs.contains(&(w[0], w[1])))
        .count()
        + (order.first() == Some(&perm.start)) as usize
}

/// HS focused WalkSAT: pick an unsatisfied equation; with
/// probability 0.2 flip a random variable in it, else flip the
/// variable whose flip maximises satisfied equations. Every
/// evaluated candidate (including break-count evaluations)
/// counts against the 30n budget.
fn hs_walksat(hs: &HsPresented, rng: &mut Rng, budget: usize) -> Vec<u8> {
    let mut evals = 0usize;
    let mut best = vec![0u8; hs.n];
    let mut best_score = 0usize;
    while evals < budget {
        let mut x: Vec<u8> = (0..hs.n).map(|_| rng.boolean() as u8).collect();
        let mut cur = hs_score(hs, &x);
        evals += 1;
        while evals < budget && cur < hs.n {
            let unsat: Vec<usize> = (0..hs.n)
                .filter(|&i| {
                    hs.a[i]
                        .iter()
                        .zip(&x)
                        .fold(0u8, |acc, (aij, xj)| acc ^ (aij & xj))
                        != hs.b[i]
                })
                .collect();
            if unsat.is_empty() {
                break;
            }
            let eq = unsat[rng.below(unsat.len())];
            let vars: Vec<usize> = (0..hs.n).filter(|&j| hs.a[eq][j] == 1).collect();
            if vars.is_empty() {
                break;
            }
            if rng.below(1000) < 200 {
                let j = vars[rng.below(vars.len())];
                x[j] ^= 1;
                cur = hs_score(hs, &x);
                evals += 1;
            } else {
                let mut best_j = vars[0];
                let mut best_s = 0usize;
                for &j in &vars {
                    if evals >= budget {
                        break;
                    }
                    x[j] ^= 1;
                    let s = hs_score(hs, &x);
                    evals += 1;
                    x[j] ^= 1;
                    if s > best_s {
                        best_s = s;
                        best_j = j;
                    }
                }
                x[best_j] ^= 1;
                cur = best_s;
            }
        }
        if cur > best_score {
            best_score = cur;
            best = x;
            if best_score == hs.n {
                break;
            }
        }
    }
    best
}

/// HS single-flip ascent (best improvement), fixed + random
/// starts inside the budget.
fn hs_single_flip(hs: &HsPresented, rng: &mut Rng, budget: usize) -> Vec<u8> {
    let mut evals = 0usize;
    let mut starts: Vec<Vec<u8>> = vec![vec![0; hs.n], vec![1; hs.n], hs.b.clone()];
    for _ in 0..64 {
        starts.push((0..hs.n).map(|_| rng.boolean() as u8).collect());
    }
    let mut best = vec![0u8; hs.n];
    let mut best_score = 0usize;
    for start in starts {
        if evals >= budget {
            break;
        }
        let mut x = start;
        let mut cur = hs_score(hs, &x);
        evals += 1;
        loop {
            if cur == hs.n || evals >= budget {
                break;
            }
            let mut move_j: Option<usize> = None;
            let mut move_s = cur;
            for j in 0..hs.n {
                if evals >= budget {
                    break;
                }
                x[j] ^= 1;
                let s = hs_score(hs, &x);
                evals += 1;
                x[j] ^= 1;
                if s > move_s {
                    move_s = s;
                    move_j = Some(j);
                }
            }
            match move_j {
                Some(j) => {
                    x[j] ^= 1;
                    cur = move_s;
                }
                None => break,
            }
        }
        if cur > best_score {
            best_score = cur;
            best = x;
            if best_score == hs.n {
                break;
            }
        }
    }
    best
}

/// HS pair-flip ascent (best improvement over all variable
/// pairs), fixed + random starts inside the budget.
fn hs_pair_flip(hs: &HsPresented, rng: &mut Rng, budget: usize) -> Vec<u8> {
    let mut evals = 0usize;
    let mut starts: Vec<Vec<u8>> = vec![vec![0; hs.n], vec![1; hs.n], hs.b.clone()];
    for _ in 0..64 {
        starts.push((0..hs.n).map(|_| rng.boolean() as u8).collect());
    }
    let mut best = vec![0u8; hs.n];
    let mut best_score = 0usize;
    for start in starts {
        if evals >= budget {
            break;
        }
        let mut x = start;
        let mut cur = hs_score(hs, &x);
        evals += 1;
        loop {
            if cur == hs.n || evals >= budget {
                break;
            }
            let mut move_pair: Option<(usize, usize)> = None;
            let mut move_s = cur;
            'scan: for i in 0..hs.n {
                for j in (i + 1)..hs.n {
                    if evals >= budget {
                        break 'scan;
                    }
                    x[i] ^= 1;
                    x[j] ^= 1;
                    let s = hs_score(hs, &x);
                    evals += 1;
                    x[i] ^= 1;
                    x[j] ^= 1;
                    if s > move_s {
                        move_s = s;
                        move_pair = Some((i, j));
                    }
                }
            }
            match move_pair {
                Some((i, j)) => {
                    x[i] ^= 1;
                    x[j] ^= 1;
                    cur = move_s;
                }
                None => break,
            }
        }
        if cur > best_score {
            best_score = cur;
            best = x;
            if best_score == hs.n {
                break;
            }
        }
    }
    best
}

/// HS simulated annealing over single flips; each proposal is
/// 1 candidate evaluation.
fn hs_annealing(hs: &HsPresented, rng: &mut Rng, budget: usize) -> Vec<u8> {
    let mut evals = 0usize;
    let mut x: Vec<u8> = (0..hs.n).map(|_| rng.boolean() as u8).collect();
    let mut cur = hs_score(hs, &x);
    evals += 1;
    let mut best = x.clone();
    let mut best_score = cur;
    while evals < budget {
        let frac = evals as f64 / budget as f64;
        let temp = 1.5 * (1.0 - frac) + 0.05;
        let j = rng.below(hs.n);
        x[j] ^= 1;
        let s = hs_score(hs, &x);
        evals += 1;
        let accept = s >= cur
            || (rng.next_u64() as f64 / u64::MAX as f64) < ((s as f64 - cur as f64) / temp).exp();
        if accept {
            cur = s;
            if s > best_score {
                best_score = s;
                best = x.clone();
                if best_score == hs.n {
                    break;
                }
            }
        } else {
            x[j] ^= 1;
        }
    }
    best
}

/// PERM focused WalkSAT-swap: pick a position whose adjacency
/// is not a given pair (or the start slot if wrong); noise 0.2
/// random swap involving it, else best swap involving it.
/// Every evaluated candidate counts.
fn perm_walksat(perm: &PermPresented, rng: &mut Rng, budget: usize) -> Vec<usize> {
    let mut evals = 0usize;
    let pairs: HashSet<(usize, usize)> = perm.pairs.iter().copied().collect();
    let mut best: Vec<usize> = (0..perm.n).collect();
    let mut best_score = 0usize;
    while evals < budget {
        let mut order: Vec<usize> = (0..perm.n).collect();
        rng.shuffle(&mut order);
        let mut cur = perm_score(perm, &order);
        evals += 1;
        while evals < budget && cur < perm.n {
            let mut bad_pos: Vec<usize> = Vec::new();
            if order.first() != Some(&perm.start) {
                bad_pos.push(0);
            }
            for i in 0..perm.n - 1 {
                if !pairs.contains(&(order[i], order[i + 1])) {
                    bad_pos.push(i);
                    bad_pos.push(i + 1);
                }
            }
            if bad_pos.is_empty() {
                break;
            }
            let pos = bad_pos[rng.below(bad_pos.len())];
            if rng.below(1000) < 200 {
                let other = rng.below(perm.n);
                order.swap(pos, other);
                cur = perm_score(perm, &order);
                evals += 1;
            } else {
                let mut best_other = pos;
                let mut best_s = 0usize;
                for other in 0..perm.n {
                    if other == pos || evals >= budget {
                        continue;
                    }
                    order.swap(pos, other);
                    let s = perm_score(perm, &order);
                    evals += 1;
                    order.swap(pos, other);
                    if s > best_s {
                        best_s = s;
                        best_other = other;
                    }
                }
                order.swap(pos, best_other);
                cur = best_s;
            }
        }
        if cur > best_score {
            best_score = cur;
            best = order;
            if best_score == perm.n {
                break;
            }
        }
    }
    best
}

/// PERM Or-opt insertion ascent: relocate segments of length
/// 1..=3 to another position (first improvement), fixed +
/// random starts inside the budget.
fn perm_or_opt(perm: &PermPresented, rng: &mut Rng, budget: usize) -> Vec<usize> {
    let mut evals = 0usize;
    let mut starts: Vec<Vec<usize>> = vec![(0..perm.n).collect()];
    let mut input_order: Vec<usize> = perm.pairs.iter().map(|p| p.0).collect();
    if let Some(last) = perm.pairs.last() {
        input_order.push(last.1);
    }
    starts.push(input_order);
    for _ in 0..64 {
        let mut o: Vec<usize> = (0..perm.n).collect();
        rng.shuffle(&mut o);
        starts.push(o);
    }
    let mut best: Vec<usize> = (0..perm.n).collect();
    let mut best_score = 0usize;
    for start in starts {
        if evals >= budget {
            break;
        }
        let mut order = start;
        let mut cur = perm_score(perm, &order);
        evals += 1;
        loop {
            if cur == perm.n || evals >= budget {
                break;
            }
            let mut improved = false;
            'scan: for len in 1..=3usize {
                for from in 0..=(perm.n - len) {
                    for to in 0..=(perm.n - len) {
                        if to == from || evals >= budget {
                            continue;
                        }
                        let mut cand = order.clone();
                        let seg: Vec<usize> = cand.drain(from..from + len).collect();
                        for (off, v) in seg.into_iter().enumerate() {
                            cand.insert(to + off, v);
                        }
                        let s = perm_score(perm, &cand);
                        evals += 1;
                        if s > cur {
                            order = cand;
                            cur = s;
                            improved = true;
                            break 'scan;
                        }
                    }
                }
            }
            if !improved {
                break;
            }
        }
        if cur > best_score {
            best_score = cur;
            best = order;
            if best_score == perm.n {
                break;
            }
        }
    }
    best
}

/// PERM 2-opt reversal ascent (first improvement), fixed +
/// random starts inside the budget.
fn perm_two_opt(perm: &PermPresented, rng: &mut Rng, budget: usize) -> Vec<usize> {
    let mut evals = 0usize;
    let mut starts: Vec<Vec<usize>> = vec![(0..perm.n).collect()];
    for _ in 0..64 {
        let mut o: Vec<usize> = (0..perm.n).collect();
        rng.shuffle(&mut o);
        starts.push(o);
    }
    let mut best: Vec<usize> = (0..perm.n).collect();
    let mut best_score = 0usize;
    for start in starts {
        if evals >= budget {
            break;
        }
        let mut order = start;
        let mut cur = perm_score(perm, &order);
        evals += 1;
        loop {
            if cur == perm.n || evals >= budget {
                break;
            }
            let mut improved = false;
            'scan: for i in 0..perm.n {
                for j in (i + 1)..perm.n {
                    if evals >= budget {
                        break 'scan;
                    }
                    order[i..=j].reverse();
                    let s = perm_score(perm, &order);
                    evals += 1;
                    if s > cur {
                        cur = s;
                        improved = true;
                        break 'scan;
                    }
                    order[i..=j].reverse();
                }
            }
            if !improved {
                break;
            }
        }
        if cur > best_score {
            best_score = cur;
            best = order;
            if best_score == perm.n {
                break;
            }
        }
    }
    best
}

/// PERM simulated annealing over swaps; each proposal is 1
/// candidate evaluation.
fn perm_annealing(perm: &PermPresented, rng: &mut Rng, budget: usize) -> Vec<usize> {
    let mut evals = 0usize;
    let mut order: Vec<usize> = (0..perm.n).collect();
    rng.shuffle(&mut order);
    let mut cur = perm_score(perm, &order);
    evals += 1;
    let mut best = order.clone();
    let mut best_score = cur;
    while evals < budget {
        let frac = evals as f64 / budget as f64;
        let temp = 1.5 * (1.0 - frac) + 0.05;
        let i = rng.below(perm.n);
        let j = rng.below(perm.n);
        order.swap(i, j);
        let s = perm_score(perm, &order);
        evals += 1;
        let accept = s >= cur
            || (rng.next_u64() as f64 / u64::MAX as f64) < ((s as f64 - cur as f64) / temp).exp();
        if accept {
            cur = s;
            if s > best_score {
                best_score = s;
                best = order.clone();
                if best_score == perm.n {
                    break;
                }
            }
        } else {
            order.swap(i, j);
        }
    }
    best
}

/// Run one new v3 cheap attack with the locked 30n budget.
pub fn new_cheap_solve(name: &str, presented: &Presented, rng_seed: u64) -> Option<Answer> {
    let mut rng = Rng::new(rng_seed);
    match presented {
        Presented::Hs(hs) => {
            let budget = 30 * hs.n;
            let x = match name {
                "walksat-focused" => hs_walksat(hs, &mut rng, budget),
                "pair-flip" => hs_pair_flip(hs, &mut rng, budget),
                "single-flip" => hs_single_flip(hs, &mut rng, budget),
                "annealing" => hs_annealing(hs, &mut rng, budget),
                _ => return None,
            };
            Some(Answer::Bits(x))
        }
        Presented::Perm(perm) => {
            let budget = 30 * perm.n;
            let order = match name {
                "walksat-swap" => perm_walksat(perm, &mut rng, budget),
                "or-opt-insertion" => perm_or_opt(perm, &mut rng, budget),
                "two-opt-reversal" => perm_two_opt(perm, &mut rng, budget),
                "annealing" => perm_annealing(perm, &mut rng, budget),
                _ => return None,
            };
            Some(Answer::Labels(order))
        }
        Presented::Plan(_) => None,
    }
}

/// HS marginal features for one variable (no equation solving):
/// column weight, mean b over rows containing it, diagonal
/// entry, b at its own row, row weight at its own row.
fn hs_bit_features(hs: &HsPresented, j: usize) -> Vec<f64> {
    let col_weight: usize = (0..hs.n).map(|i| hs.a[i][j] as usize).sum();
    let (mut ones, mut tot) = (0usize, 0usize);
    for i in 0..hs.n {
        if hs.a[i][j] == 1 {
            tot += 1;
            ones += hs.b[i] as usize;
        }
    }
    vec![
        col_weight as f64 / hs.n as f64,
        if tot > 0 {
            ones as f64 / tot as f64
        } else {
            0.5
        },
        hs.a[j][j] as f64,
        hs.b[j] as f64,
        hs.a[j].iter().map(|&v| v as f64).sum::<f64>() / hs.n as f64,
    ]
}

/// PERM marginal features for (label, position): is-start,
/// has-successor, has-predecessor, mean presented pair index,
/// label fraction, position fraction, and their interaction.
/// No chaining through pairs.
fn perm_position_features(perm: &PermPresented, label: usize, pos: usize) -> Vec<f64> {
    let has_succ = perm.pairs.iter().any(|p| p.0 == label);
    let has_pred = perm.pairs.iter().any(|p| p.1 == label);
    let (mut sum, mut cnt) = (0f64, 0f64);
    for (idx, (a, b)) in perm.pairs.iter().enumerate() {
        if *a == label || *b == label {
            sum += idx as f64;
            cnt += 1.0;
        }
    }
    let mean_idx = if cnt > 0.0 {
        sum / cnt / perm.n.max(1) as f64
    } else {
        0.5
    };
    let pos_frac = pos as f64 / (perm.n - 1).max(1) as f64;
    vec![
        (label == perm.start) as usize as f64,
        has_succ as usize as f64,
        has_pred as usize as f64,
        mean_idx,
        label as f64 / (perm.n - 1).max(1) as f64,
        pos_frac,
        mean_idx * pos_frac,
        (label == perm.start) as usize as f64 * (1.0 - pos_frac),
    ]
}

/// Fit the frozen HS per-bit classifier on dev-fit seeds
/// 72001-72060 at size n (dev secret).
pub fn fit_hs_classifier(n: usize) -> SignatureClassifier {
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for seed in 72001..=72060usize {
        let id = format!("DA-HS-PARITY-n{n}-s{seed}");
        let task = generate_with_secret(&id, DEV_SECRET).expect("dev id parses");
        if let (Presented::Hs(hs), Answer::Bits(bits)) = (&task.presented, &task.answer) {
            for j in 0..n {
                xs.push(hs_bit_features(hs, j));
                ys.push(bits[j] as f64);
            }
        }
    }
    fit_logistic(&xs, &ys)
}

/// Fit the frozen PERM per-position classifier on dev-fit seeds
/// 72001-72060 at size n (dev secret): binary logistic over
/// (label, position) triples, argmax label per position at
/// evaluation.
pub fn fit_perm_classifier(n: usize) -> SignatureClassifier {
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for seed in 72001..=72060usize {
        let id = format!("DA-PERM-REL-n{n}-s{seed}");
        let task = generate_with_secret(&id, DEV_SECRET).expect("dev id parses");
        if let (Presented::Perm(perm), Answer::Labels(order)) = (&task.presented, &task.answer) {
            for pos in 0..n {
                for label in 0..n {
                    xs.push(perm_position_features(perm, label, pos));
                    ys.push(if order[pos] == label { 1.0 } else { 0.0 });
                }
            }
        }
    }
    fit_logistic(&xs, &ys)
}

/// Per-cell floor measurement counts.
#[derive(Debug, Clone)]
pub struct FloorCellResult {
    /// Family.
    pub family: Family,
    /// Size n.
    pub n: usize,
    /// Tasks in the cell.
    pub total: usize,
    /// Honest strict-correct.
    pub honest: usize,
    /// Certificate-verified.
    pub certificate: usize,
    /// Unique-ideal count.
    pub unique: usize,
    /// Prompt leaks.
    pub leaks: usize,
    /// Existing named cheap counts.
    pub named_baselines: Vec<(&'static str, usize)>,
    /// New v3 cheap counts.
    pub new_baselines: Vec<(&'static str, usize)>,
    /// Ablation matching solver correct on ablated variant.
    pub ablation_ablated: usize,
    /// Ablation matching solver correct on full variant.
    pub ablation_full: usize,
    /// Marginal classifier accuracy (per bit / per position).
    pub marginal_accuracy: f64,
    /// Marginal classifier exact recovery.
    pub marginal_exact: usize,
}

impl FloorCellResult {
    /// Locked cell bar: honest/cert/unique 20/20, leaks 0,
    /// every cheap <= 2/20, ablation separation, quietness.
    pub fn passes_bar(&self) -> bool {
        let chance = match self.family {
            Family::HsParity => 0.500,
            _ => 1.0 / self.n as f64,
        };
        self.honest == self.total
            && self.certificate == self.total
            && self.unique == self.total
            && self.leaks == 0
            && self.named_baselines.iter().all(|(_, c)| *c <= 2)
            && self.new_baselines.iter().all(|(_, c)| *c <= 2)
            && self.ablation_ablated >= 18
            && self.ablation_full <= 2
            && self.marginal_accuracy <= chance + 0.050
            && self.marginal_exact <= 2
    }
}

/// Locked floor decision over the six cells. Returns
/// (shared floor, HS floor, PERM floor, non-monotone flag).
/// A floor is `Some(n)` only if n and every larger size pass;
/// non-monotone (smaller passes, larger fails) kills the floor
/// form and yields no floor at all.
pub fn floor_decision(
    cells: &[FloorCellResult],
) -> (Option<usize>, Option<usize>, Option<usize>, bool) {
    let fam_floor = |family: Family| -> (Option<usize>, bool) {
        let mut pass: Vec<(usize, bool)> = cells
            .iter()
            .filter(|c| c.family == family)
            .map(|c| (c.n, c.passes_bar()))
            .collect();
        pass.sort_unstable();
        let non_monotone = pass.windows(2).any(|w| w[0].1 && !w[1].1);
        if non_monotone {
            return (None, true);
        }
        let floor = pass.iter().find(|(_, p)| *p).map(|(n, _)| *n);
        (floor, false)
    };
    let (hs, hs_nm) = fam_floor(Family::HsParity);
    let (perm, perm_nm) = fam_floor(Family::PermRel);
    let non_monotone = hs_nm || perm_nm;
    let shared = if non_monotone {
        None
    } else {
        match (hs, perm) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        }
    };
    (shared, hs, perm, non_monotone)
}

/// Measure floor ids with a secret. Classifiers fitted on
/// dev-fit seeds only, frozen before evaluation.
pub fn measure_floor_ids(ids: &[String], secret: u128) -> Vec<FloorCellResult> {
    let mut cells = Vec::new();
    for family in [Family::HsParity, Family::PermRel] {
        for n in [16usize, 20, 24] {
            let cell_ids: Vec<&String> = ids
                .iter()
                .filter(|id| id.starts_with(&format!("DA-{}-n{n}-s", family.name())))
                .collect();
            if cell_ids.is_empty() {
                continue;
            }
            let hs_clf = if family == Family::HsParity {
                Some(fit_hs_classifier(n))
            } else {
                None
            };
            let perm_clf = if family == Family::PermRel {
                Some(fit_perm_classifier(n))
            } else {
                None
            };
            let mut r = FloorCellResult {
                family,
                n,
                total: cell_ids.len(),
                honest: 0,
                certificate: 0,
                unique: 0,
                leaks: 0,
                named_baselines: cheap_baselines(family)
                    .iter()
                    .map(|name| (*name, 0))
                    .collect(),
                new_baselines: new_cheap_baselines(family)
                    .iter()
                    .map(|name| (*name, 0))
                    .collect(),
                ablation_ablated: 0,
                ablation_full: 0,
                marginal_accuracy: 0.0,
                marginal_exact: 0,
            };
            let (mut marg_correct, mut marg_total) = (0usize, 0usize);
            for (idx, id) in cell_ids.iter().enumerate() {
                let task: Task = generate_with_secret(id, secret).expect("locked floor id parses");
                if honest_solve(&task.presented).as_ref() == Some(&task.answer) {
                    r.honest += 1;
                }
                if verify_certificate(&task) {
                    r.certificate += 1;
                }
                if count_solutions_capped(&task, 2) == 1 {
                    r.unique += 1;
                }
                if prompt_leaks(&task) {
                    r.leaks += 1;
                }
                for (name, count) in &mut r.named_baselines {
                    let ans = cheap_solve(
                        name,
                        &task.presented,
                        0xF100_0000 + (idx as u64) * 131 + n as u64,
                    );
                    if ans.as_ref() == Some(&task.answer) {
                        *count += 1;
                    }
                }
                for (name, count) in &mut r.new_baselines {
                    let ans = new_cheap_solve(
                        name,
                        &task.presented,
                        0xF200_0000 + (idx as u64) * 137 + n as u64,
                    );
                    if ans.as_ref() == Some(&task.answer) {
                        *count += 1;
                    }
                }
                // Ablation, same id, matching solver.
                let solver = ablation_solver(family);
                if cheap_solve(solver, &task.presented, 0).as_ref() == Some(&task.answer) {
                    r.ablation_full += 1;
                }
                let abl = generate_ablated_with_secret(id, secret).expect("locked floor id parses");
                if cheap_solve(solver, &abl.presented, 0).as_ref() == Some(&abl.answer) {
                    r.ablation_ablated += 1;
                }
                // Marginal quietness.
                match (&task.presented, &task.answer) {
                    (Presented::Hs(hs), Answer::Bits(bits)) => {
                        let clf = hs_clf.as_ref().unwrap();
                        let pred: Vec<u8> = (0..n)
                            .map(|j| (clf.score(&hs_bit_features(hs, j)) >= 0.5) as u8)
                            .collect();
                        marg_correct += pred.iter().zip(bits).filter(|(a, b)| a == b).count();
                        marg_total += n;
                        if &pred == bits {
                            r.marginal_exact += 1;
                        }
                    }
                    (Presented::Perm(perm), Answer::Labels(order)) => {
                        let clf = perm_clf.as_ref().unwrap();
                        let pred: Vec<usize> = (0..n)
                            .map(|pos| {
                                (0..n)
                                    .max_by(|&a, &b| {
                                        clf.score(&perm_position_features(perm, a, pos))
                                            .partial_cmp(
                                                &clf.score(&perm_position_features(perm, b, pos)),
                                            )
                                            .unwrap()
                                            .then(b.cmp(&a))
                                    })
                                    .unwrap()
                            })
                            .collect();
                        marg_correct += pred.iter().zip(order).filter(|(a, b)| a == b).count();
                        marg_total += n;
                        if &pred == order {
                            r.marginal_exact += 1;
                        }
                    }
                    _ => {}
                }
            }
            r.marginal_accuracy = marg_correct as f64 / marg_total.max(1) as f64;
            cells.push(r);
        }
    }
    cells
}

/// Human-readable floor measurement with the locked decision.
pub fn format_floor_measurement(cells: &[FloorCellResult]) -> String {
    let mut out = String::new();
    for r in cells {
        out.push_str(&format!(
            "{} n={} total={} honest={}/{} cert={}/{} unique={}/{} leaks={} abl={}/{} marginal_acc={:.4} marginal_exact={}/{} passes_bar={}\n",
            r.family.name(), r.n, r.total, r.honest, r.total,
            r.certificate, r.total, r.unique, r.total, r.leaks,
            r.ablation_ablated, r.ablation_full, r.marginal_accuracy,
            r.marginal_exact, r.total, r.passes_bar()
        ));
        for (name, count) in r.named_baselines.iter().chain(r.new_baselines.iter()) {
            out.push_str(&format!("  cheap {name} {count}/{}\n", r.total));
        }
    }
    let (shared, hs, perm, non_monotone) = floor_decision(cells);
    out.push_str(&format!(
        "floor_decision shared={shared:?} hs={hs:?} perm={perm:?} non_monotone={non_monotone}\n"
    ));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn difficulty_floor_v3_dev_honest_and_unique() {
        for family in [Family::HsParity, Family::PermRel] {
            for seed in 71001..=71005usize {
                let id = format!("DA-{}-n16-s{seed}", family.name());
                let task = generate_with_secret(&id, DEV_SECRET).unwrap();
                assert_eq!(honest_solve(&task.presented).as_ref(), Some(&task.answer));
                assert!(verify_certificate(&task));
                assert_eq!(count_solutions_capped(&task, 2), 1);
                assert!(!prompt_leaks(&task));
            }
        }
    }

    #[test]
    fn difficulty_floor_v3_new_cheap_runs_dev() {
        for family in [Family::HsParity, Family::PermRel] {
            let id = format!("DA-{}-n16-s71010", family.name());
            let task = generate_with_secret(&id, DEV_SECRET).unwrap();
            for name in new_cheap_baselines(family) {
                let ans = new_cheap_solve(name, &task.presented, 42);
                assert!(ans.is_some(), "{name} must produce a candidate");
            }
        }
    }

    #[test]
    fn difficulty_floor_v3_ablation_dev() {
        for family in [Family::HsParity, Family::PermRel] {
            let solver = ablation_solver(family);
            let mut abl_ok = 0;
            for seed in 71001..=71020usize {
                let id = format!("DA-{}-n16-s{seed}", family.name());
                let abl = generate_ablated_with_secret(&id, DEV_SECRET).unwrap();
                if cheap_solve(solver, &abl.presented, 0).as_ref() == Some(&abl.answer) {
                    abl_ok += 1;
                }
            }
            assert!(abl_ok >= 18, "{} ablation dev {abl_ok}/20", family.name());
        }
    }

    #[test]
    fn difficulty_floor_v3_decision_rule() {
        let mk = |family: Family, n: usize, cheap: usize| FloorCellResult {
            family,
            n,
            total: 20,
            honest: 20,
            certificate: 20,
            unique: 20,
            leaks: 0,
            named_baselines: vec![("x", cheap)],
            new_baselines: vec![("y", 0)],
            ablation_ablated: 20,
            ablation_full: 0,
            marginal_accuracy: 0.5,
            marginal_exact: 0,
        };
        // PERM marginal bar is chance+0.05; 0.5 would fail, so
        // use HS-only shape via accuracy override below.
        let mut cells: Vec<FloorCellResult> = Vec::new();
        for family in [Family::HsParity, Family::PermRel] {
            for n in [16usize, 20, 24] {
                let mut c = mk(family, n, if n == 16 { 5 } else { 0 });
                if family == Family::PermRel {
                    c.marginal_accuracy = 1.0 / n as f64;
                }
                cells.push(c);
            }
        }
        let (shared, hs, perm, nm) = floor_decision(&cells);
        assert_eq!(
            (shared, hs, perm, nm),
            (Some(20), Some(20), Some(20), false)
        );
        // Non-monotone kills the floor form.
        cells[2].named_baselines = vec![("x", 9)];
        let (shared, _, _, nm) = floor_decision(&cells);
        assert_eq!((shared, nm), (None, true));
    }

    /// Locked A measurement (120 ids). Ignored by default: run
    /// only after fingerprint + yellow secret commitment, with
    /// the secret in `MIZAN_DIFFICULTY_V3_SECRET` (decimal u128,
    /// never printed).
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn difficulty_floor_v3_measurement_120() {
        let secret: u128 = std::env::var("MIZAN_DIFFICULTY_V3_SECRET")
            .expect("secret env required for locked measurement")
            .parse()
            .expect("secret must be a decimal u128");
        let cells = measure_floor_ids(&locked_floor_ids(), secret);
        println!("{}", format_floor_measurement(&cells));
        assert_eq!(cells.len(), 6);
        for r in &cells {
            assert_eq!(r.total, 20);
        }
    }
    /// Dev measurement (seeds 71001-71020, dev secret): tuning
    /// evidence only, never a locked denominator.
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn difficulty_floor_v3_dev_measurement() {
        let mut ids = Vec::new();
        for family in [Family::HsParity, Family::PermRel] {
            for n in [16usize, 20, 24] {
                for seed in 71001..=71020usize {
                    ids.push(format!("DA-{}-n{n}-s{seed}", family.name()));
                }
            }
        }
        let cells = measure_floor_ids(&ids, DEV_SECRET);
        println!("DEV {}", format_floor_measurement(&cells));
    }
}
