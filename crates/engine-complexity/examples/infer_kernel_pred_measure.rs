#![allow(clippy::needless_range_loop)] // measurement scripts index parallel tables by hypothesis id
//! Predictive-only robustness successor measurement for the
//! infer kernel (2026-12-21, loop round next3).
//! Pre-registration, variants, seeds, choice rule, kill
//! criterion 1 thresholds and adversarial laws live in
//! `rust/research/loop-round-20261221-next3.md`, written before
//! this file. Selection/stopping/exact stay on the base grammar
//! posterior; only the held-out predictive changes (variants
//! A/B/C), plus a twin+grammar hybrid probe stream (D).
//! Per-trial seeds are splitmix64-mixed (queued fix for the
//! low-bit seed caveat). Library unchanged; kernel stays
//! disabled/diagnostic only.
//!
//! Usage:
//!   cargo run --release -p engine-complexity \
//!     --example infer_kernel_pred_measure [tune|final|adv] [trials_per_type]
use engine_complexity::infer_kernel::{
    grammar_hypotheses, likelihood_row, mdl_prior, program_load, select_kernel, select_twin_pair,
    sim_candidates, standard_atoms, KernelCandidate, KernelConfig, KernelPosterior,
    ProgramHypothesis, DEFAULT_EPSILON, DEFAULT_GAMMA, DEFAULT_MDL_LAMBDA, OUTCOMES, ROW_FLOOR,
};
use std::time::Instant;

const BUDGET: usize = 16;
const TUNE_SEED: u64 = 0xA11CE2026;
const FINAL_SEED: u64 = 0xF17A12026;
const ADV_SEED: u64 = 0xAD20261221;
const BASE: [f64; OUTCOMES] = [0.30, 0.10, 0.20, 0.20, 0.05, 0.15];
const BETA: f64 = 0.5;
const FLOOR: f64 = 0.10;

/// Frozen variant for final/adv: B, chosen by the
/// pre-registered choice rule from tuning (see freeze note
/// in research/loop-round-20261221-next3.md) before final
/// seeds were run.
const FROZEN: Variant = Variant::B;

#[derive(Clone, Copy, PartialEq)]
enum Variant {
    A,
    B,
    C,
    D,
}
impl Variant {
    fn name(self) -> &'static str {
        match self {
            Variant::A => "pred_law_avg_stop",
            Variant::B => "pred_grammar_full_budget",
            Variant::C => "pred_mix_grammar_single_full",
            Variant::D => "hybrid_twin_grammar_full",
        }
    }
}

#[derive(Clone, Copy)]
struct Member {
    slope: f64,
    epsilon: f64,
    alpha: f64,
    gamma: f64,
}
const MEMBERS: [Member; 5] = [
    Member {
        slope: 3.2,
        epsilon: 0.05,
        alpha: 1.0,
        gamma: 0.98,
    },
    Member {
        slope: 1.4,
        epsilon: 0.15,
        alpha: 0.6,
        gamma: 0.98,
    },
    Member {
        slope: 2.0,
        epsilon: 0.10,
        alpha: 0.8,
        gamma: 0.98,
    },
    Member {
        slope: 5.0,
        epsilon: 0.03,
        alpha: 1.0,
        gamma: 0.98,
    },
    Member {
        slope: 3.2,
        epsilon: 0.25,
        alpha: 0.5,
        gamma: 0.90,
    },
];

#[derive(Clone, Copy, PartialEq)]
enum Law {
    Matched,
    MisspecExp135,
    MisspecStep,
    MisspecSaturating,
    MisspecCliff,
    AdvHeavyProfile,
    AdvPermutedLabels,
}
impl Law {
    fn name(self) -> &'static str {
        match self {
            Law::Matched => "matched",
            Law::MisspecExp135 => "misspec_exp135",
            Law::MisspecStep => "misspec_step",
            Law::MisspecSaturating => "misspec_saturating",
            Law::MisspecCliff => "misspec_cliff",
            Law::AdvHeavyProfile => "misspec_heavy_profile",
            Law::AdvPermutedLabels => "misspec_permuted_labels",
        }
    }
    fn is_misspec(self) -> bool {
        self != Law::Matched
    }
}
const LAWS: [Law; 5] = [
    Law::Matched,
    Law::MisspecExp135,
    Law::MisspecStep,
    Law::MisspecSaturating,
    Law::MisspecCliff,
];
const ADV_LAWS: [Law; 2] = [Law::AdvHeavyProfile, Law::AdvPermutedLabels];

fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}
fn finish_row(strict: f64, profile: [f64; 5]) -> [f64; OUTCOMES] {
    let psum: f64 = profile.iter().sum();
    let mut row = [0.0; OUTCOMES];
    row[0] = strict;
    for i in 0..5 {
        row[i + 1] = (1.0 - strict) * profile[i] / psum;
    }
    for v in row.iter_mut() {
        *v = v.max(ROW_FLOOR);
    }
    let s: f64 = row.iter().sum();
    for v in row.iter_mut() {
        *v /= s;
    }
    row
}
fn true_row(law: Law, truth: &ProgramHypothesis, c: &KernelCandidate) -> [f64; OUTCOMES] {
    match law {
        Law::Matched => likelihood_row(truth, c),
        Law::MisspecExp135 | Law::AdvPermutedLabels => {
            let load = program_load(truth, c);
            let mut row = finish_row(
                (-1.35 * load).exp().min(0.97),
                [0.30, 0.15, 0.35, 0.05, 0.15],
            );
            if law == Law::AdvPermutedLabels {
                row.swap(1, 4);
            }
            row
        }
        Law::MisspecStep => {
            let load = program_load(truth, c);
            let strict = if load <= 0.55 {
                0.92
            } else if load <= 1.0 {
                0.55
            } else if load <= 1.5 {
                0.18
            } else {
                0.05
            };
            let mut profile = [0.0; 5];
            for i in 0..5 {
                profile[i] = truth.profile[(i + 2) % 5];
            }
            finish_row(strict, profile)
        }
        Law::MisspecSaturating => {
            let load = program_load(truth, c);
            let load_eff = load / (1.0 + 0.6 * load);
            let mut profile = [0.0; 5];
            for i in 0..5 {
                profile[i] = truth.profile[i].sqrt();
            }
            finish_row((-2.2 * load_eff).exp().min(0.95), profile)
        }
        Law::MisspecCliff => {
            let load = program_load(truth, c);
            finish_row(sigmoid(8.0 * (0.75 - load)), [0.05, 0.10, 0.55, 0.25, 0.05])
        }
        Law::AdvHeavyProfile => {
            let load = program_load(truth, c);
            finish_row(sigmoid(2.0 * (0.30 - load)), [0.05, 0.05, 0.10, 0.70, 0.10])
        }
    }
}
fn member_row(h: &ProgramHypothesis, c: &KernelCandidate, m: &Member) -> [f64; OUTCOMES] {
    let row = if h.flat {
        [0.20, 0.12, 0.20, 0.20, 0.10, 0.18]
    } else {
        let load = program_load(h, c);
        let strict = sigmoid(m.slope * (h.capacity - load));
        let mut profile = h.profile;
        profile[3] *= 1.0 + 2.0 * load.min(1.0);
        if load > h.capacity + 0.8 {
            profile[2] *= 2.0;
            profile[0] *= 0.6;
        }
        finish_row(strict, profile)
    };
    let bsum: f64 = BASE.iter().sum();
    let mut mixed = [0.0; OUTCOMES];
    for o in 0..OUTCOMES {
        mixed[o] = (1.0 - m.epsilon) * row[o] + m.epsilon * (BASE[o] / bsum);
    }
    mixed
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E3779B97F4A7C15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}
struct Rng(u64);
impl Rng {
    fn next_f64(&mut self) -> f64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        (x >> 11) as f64 / (1u64 << 53) as f64
    }
    fn sample(&mut self, row: &[f64; OUTCOMES]) -> usize {
        let mut u = self.next_f64();
        for (i, p) in row.iter().enumerate() {
            if u < *p {
                return i;
            }
            u -= p;
        }
        OUTCOMES - 1
    }
}
fn trial_seed(base: u64, law_idx: usize, truth_idx: usize, trial: usize) -> u64 {
    let s = splitmix64(
        base ^ ((law_idx as u64) << 48) ^ ((truth_idx as u64) << 32) ^ (trial as u64) ^ 0x9E3779B9,
    );
    if s == 0 {
        0x9E3779B97F4A7C15
    } else {
        s
    }
}

/// Member rows over pool/reference for variant A's predictive.
struct Tables {
    rows: Vec<[f64; OUTCOMES]>,
    ref_rows: Vec<[f64; OUTCOMES]>,
    n_hyps: usize,
    n_cands: usize,
    n_ref: usize,
}
impl Tables {
    fn build(
        hyps: &[ProgramHypothesis],
        cands: &[KernelCandidate],
        reference: &[KernelCandidate],
    ) -> Self {
        let (n_hyps, n_cands, n_ref) = (hyps.len(), cands.len(), reference.len());
        let mut rows = vec![[0.0; OUTCOMES]; MEMBERS.len() * n_hyps * n_cands];
        let mut ref_rows = vec![[0.0; OUTCOMES]; MEMBERS.len() * n_hyps * n_ref];
        for (mi, m) in MEMBERS.iter().enumerate() {
            for (h, hyp) in hyps.iter().enumerate() {
                for (c, cand) in cands.iter().enumerate() {
                    rows[((mi * n_hyps) + h) * n_cands + c] = member_row(hyp, cand, m);
                }
                for (r, cand) in reference.iter().enumerate() {
                    ref_rows[((mi * n_hyps) + h) * n_ref + r] = member_row(hyp, cand, m);
                }
            }
        }
        Self {
            rows,
            ref_rows,
            n_hyps,
            n_cands,
            n_ref,
        }
    }
    fn row(&self, m: usize, h: usize, c: usize) -> &[f64; OUTCOMES] {
        &self.rows[((m * self.n_hyps) + h) * self.n_cands + c]
    }
    fn ref_row(&self, m: usize, h: usize, r: usize) -> &[f64; OUTCOMES] {
        &self.ref_rows[((m * self.n_hyps) + h) * self.n_ref + r]
    }
}

/// Law-member posteriors + prequential floored weights; used
/// ONLY for variant A's predictive.
struct LawAvg {
    log_prior: Vec<f64>,
    log_w: Vec<Vec<f64>>,
    log_weights: Vec<f64>,
}
impl LawAvg {
    fn new(prior: &[f64]) -> Self {
        let log_prior: Vec<f64> = prior.iter().map(|w| w.ln()).collect();
        Self {
            log_w: vec![log_prior.clone(); MEMBERS.len()],
            log_prior,
            log_weights: vec![0.0; MEMBERS.len()],
        }
    }
    fn member_probabilities(&self) -> Vec<Vec<f64>> {
        self.log_w
            .iter()
            .map(|lw| {
                let max = lw.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
                let raw: Vec<f64> = lw.iter().map(|l| (l - max).exp()).collect();
                let sum: f64 = raw.iter().sum();
                raw.iter().map(|r| r / sum).collect()
            })
            .collect()
    }
    fn weights_use(&self) -> Vec<f64> {
        let max = self
            .log_weights
            .iter()
            .cloned()
            .fold(f64::NEG_INFINITY, f64::max);
        let raw: Vec<f64> = self.log_weights.iter().map(|l| (l - max).exp()).collect();
        let sum: f64 = raw.iter().sum();
        raw.iter()
            .map(|r| (1.0 - FLOOR) * (r / sum) + FLOOR / MEMBERS.len() as f64)
            .collect()
    }
    fn update(&mut self, tables: &Tables, cand_idx: usize, outcome: usize) {
        let pm = self.member_probabilities();
        for m in 0..MEMBERS.len() {
            let mut pred = 0.0;
            for h in 0..tables.n_hyps {
                pred += pm[m][h] * tables.row(m, h, cand_idx)[outcome];
            }
            self.log_weights[m] += BETA * pred.max(1e-300).ln();
        }
        let max = self
            .log_weights
            .iter()
            .cloned()
            .fold(f64::NEG_INFINITY, f64::max);
        for l in self.log_weights.iter_mut() {
            *l -= max;
        }
        for m in 0..MEMBERS.len() {
            let member = MEMBERS[m];
            for h in 0..tables.n_hyps {
                let discounted =
                    self.log_prior[h] + member.gamma * (self.log_w[m][h] - self.log_prior[h]);
                self.log_w[m][h] =
                    discounted + member.alpha * tables.row(m, h, cand_idx)[outcome].ln();
            }
        }
    }
    fn predictive_ref(&self, tables: &Tables, r: usize) -> [f64; OUTCOMES] {
        let w = self.weights_use();
        let pm = self.member_probabilities();
        let mut out = [0.0; OUTCOMES];
        for m in 0..MEMBERS.len() {
            for h in 0..tables.n_hyps {
                let coeff = w[m] * pm[m][h];
                let row = tables.ref_row(m, h, r);
                for o in 0..OUTCOMES {
                    out[o] += coeff * row[o];
                }
            }
        }
        out
    }
}

#[derive(Default, Clone)]
struct Acc {
    trials: usize,
    exact: usize,
    component: usize,
    probes_sum: usize,
    ll_sum: f64,
    wall_ms: f64,
}

struct Suite {
    hyps: Vec<ProgramHypothesis>,
    single_hyps: Vec<ProgramHypothesis>,
    cands: Vec<KernelCandidate>,
    reference: Vec<KernelCandidate>,
    tables: Tables,
    truths: Vec<usize>,
    components: Vec<Vec<String>>,
}
fn build_suite() -> Suite {
    let atoms = standard_atoms();
    let hyps = grammar_hypotheses(&atoms);
    let single_hyps: Vec<ProgramHypothesis> = hyps
        .iter()
        .filter(|h| h.terms.iter().all(|t| t.b.is_none()))
        .cloned()
        .collect();
    let cands = sim_candidates();
    let mut reference = Vec::new();
    let mut id = 900_000u64;
    for i in 0..atoms.len() {
        for j in (i + 1)..atoms.len() {
            reference.push(KernelCandidate {
                id,
                branch: "ref".into(),
                features: vec![(i, 0.65), (j, 0.65)],
                twin_group: 0,
                cost: 0.0,
                shortcut_risk: 0.0,
                seed: id,
            });
            id += 1;
        }
    }
    let truth_labels = [
        "weakness:language+noise",
        "weakness:depth3d+rotation3d",
        "weakness:symmetry+nesting",
        "weakness:spatial",
        "no_weakness",
    ];
    let truths: Vec<usize> = truth_labels
        .iter()
        .map(|l| hyps.iter().position(|h| &h.label == l).expect("truth"))
        .collect();
    let components: Vec<Vec<String>> = truths
        .iter()
        .map(|&t| {
            let mut v = vec![hyps[t].label.clone()];
            for term in &hyps[t].terms {
                v.push(format!("weakness:{}", atoms[term.a]));
                if let Some(b) = term.b {
                    v.push(format!("weakness:{}", atoms[b]));
                }
            }
            v
        })
        .collect();
    let tables = Tables::build(&hyps, &cands, &reference);
    Suite {
        hyps,
        single_hyps,
        cands,
        reference,
        tables,
        truths,
        components,
    }
}

fn heldout_ll<F: Fn(usize) -> [f64; OUTCOMES]>(
    suite: &Suite,
    law: Law,
    truth: &ProgramHypothesis,
    pred: F,
) -> f64 {
    let mut ll = 0.0;
    for (r, cand) in suite.reference.iter().enumerate() {
        let p = pred(r);
        let trow = true_row(law, truth, cand);
        for o in 0..OUTCOMES {
            ll -= trow[o] * p[o].max(1e-12).ln();
        }
    }
    ll / suite.reference.len() as f64
}

#[derive(Clone, Copy, PartialEq)]
enum Strategy {
    Single,
    Grammar,
    Twin,
}

/// Baseline trial (single/grammar/twin), replicating the
/// previous suite's stopping and predictive rules.
fn run_baseline(
    suite: &Suite,
    law: Law,
    truth_idx: usize,
    truth_pos: usize,
    strategy: Strategy,
    rng: &mut Rng,
    acc: &mut Acc,
) {
    let truth = &suite.hyps[truth_idx];
    let truth_label = &truth.label;
    acc.trials += 1;
    let (post_hyps, prior) = if strategy == Strategy::Single {
        (
            &suite.single_hyps,
            mdl_prior(&suite.single_hyps, DEFAULT_MDL_LAMBDA),
        )
    } else {
        (&suite.hyps, mdl_prior(&suite.hyps, DEFAULT_MDL_LAMBDA))
    };
    let mut post =
        KernelPosterior::new(&prior, DEFAULT_GAMMA, DEFAULT_EPSILON, BASE).expect("prior");
    let mut found_at = BUDGET;
    let mut probes = 0usize;
    while probes < BUDGET {
        let p = post.probabilities();
        let a = post.argmax();
        if probes > 0 && &post_hyps[a].label == truth_label && p[a] >= 0.5 {
            found_at = probes;
            break;
        }
        let chosen: Vec<usize> = match strategy {
            Strategy::Single | Strategy::Grammar => vec![
                select_kernel(
                    &post,
                    post_hyps,
                    &suite.cands,
                    &[],
                    &[],
                    &KernelConfig::default(),
                )
                .expect("feasible")
                .candidate_index,
            ],
            Strategy::Twin => {
                if probes + 1 < BUDGET {
                    let pair = select_twin_pair(
                        &post,
                        post_hyps,
                        &suite.cands,
                        &[],
                        &KernelConfig::default(),
                    )
                    .expect("pair feasible");
                    vec![pair.first_index, pair.second_index]
                } else {
                    vec![
                        select_kernel(
                            &post,
                            post_hyps,
                            &suite.cands,
                            &[],
                            &[],
                            &KernelConfig::default(),
                        )
                        .expect("feasible")
                        .candidate_index,
                    ]
                }
            }
        };
        for ci in chosen {
            if probes >= BUDGET {
                break;
            }
            let cand = &suite.cands[ci];
            let row = true_row(law, truth, cand);
            let outcome = rng.sample(&row);
            post.update(post_hyps, cand, outcome).expect("update");
            probes += 1;
        }
    }
    let p = post.probabilities();
    let a = post.argmax();
    let exact_now = &post_hyps[a].label == truth_label && p[a] >= 0.5;
    if found_at < BUDGET || exact_now {
        acc.exact += 1;
    }
    if suite.components[truth_pos].contains(&post_hyps[a].label) && p[a] >= 0.5 {
        acc.component += 1;
    }
    acc.probes_sum += found_at;
    acc.ll_sum += heldout_ll(suite, law, truth, |r| {
        post.predictive(post_hyps, &suite.reference[r])
    });
}

/// A/B/C shared-stream trial. Exact/stopping from base grammar
/// posterior; A predictive at stop, B/C predictive at full
/// budget. accs = [A, B, C].
fn run_abc(
    suite: &Suite,
    law: Law,
    truth_idx: usize,
    truth_pos: usize,
    rng: &mut Rng,
    accs: &mut [Acc; 3],
) {
    let truth = &suite.hyps[truth_idx];
    let truth_label = &truth.label;
    let prior = mdl_prior(&suite.hyps, DEFAULT_MDL_LAMBDA);
    let single_prior = mdl_prior(&suite.single_hyps, DEFAULT_MDL_LAMBDA);
    let mut post =
        KernelPosterior::new(&prior, DEFAULT_GAMMA, DEFAULT_EPSILON, BASE).expect("prior");
    let mut single_post =
        KernelPosterior::new(&single_prior, DEFAULT_GAMMA, DEFAULT_EPSILON, BASE).expect("prior");
    let mut law_avg = LawAvg::new(&prior);
    let mut found_at: Option<usize> = None;
    let mut ll_a: Option<f64> = None;
    let mut component_at_stop: Option<bool> = None;
    for probes in 0..BUDGET {
        let p = post.probabilities();
        let a = post.argmax();
        if probes > 0 && found_at.is_none() && &suite.hyps[a].label == truth_label && p[a] >= 0.5 {
            found_at = Some(probes);
            component_at_stop =
                Some(suite.components[truth_pos].contains(&suite.hyps[a].label) && p[a] >= 0.5);
            ll_a = Some(heldout_ll(suite, law, truth, |r| {
                law_avg.predictive_ref(&suite.tables, r)
            }));
        }
        let ci = select_kernel(
            &post,
            &suite.hyps,
            &suite.cands,
            &[],
            &[],
            &KernelConfig::default(),
        )
        .expect("feasible")
        .candidate_index;
        let cand = &suite.cands[ci];
        let row = true_row(law, truth, cand);
        let outcome = rng.sample(&row);
        post.update(&suite.hyps, cand, outcome).expect("update");
        single_post
            .update(&suite.single_hyps, cand, outcome)
            .expect("update");
        law_avg.update(&suite.tables, ci, outcome);
    }
    let p = post.probabilities();
    let a = post.argmax();
    let exact_now = &suite.hyps[a].label == truth_label && p[a] >= 0.5;
    let exact = found_at.is_some() || exact_now;
    let component = component_at_stop.unwrap_or_else(|| {
        suite.components[truth_pos].contains(&suite.hyps[a].label) && p[a] >= 0.5
    });
    let ll_a = ll_a.unwrap_or_else(|| {
        heldout_ll(suite, law, truth, |r| {
            law_avg.predictive_ref(&suite.tables, r)
        })
    });
    let ll_b = heldout_ll(suite, law, truth, |r| {
        post.predictive(&suite.hyps, &suite.reference[r])
    });
    let ll_c = heldout_ll(suite, law, truth, |r| {
        let g = post.predictive(&suite.hyps, &suite.reference[r]);
        let s = single_post.predictive(&suite.single_hyps, &suite.reference[r]);
        let mut out = [0.0; OUTCOMES];
        for o in 0..OUTCOMES {
            out[o] = 0.5 * g[o] + 0.5 * s[o];
        }
        out
    });
    let stop_probes = found_at.unwrap_or(BUDGET);
    for (i, (ll, probes)) in [(ll_a, stop_probes), (ll_b, BUDGET), (ll_c, BUDGET)]
        .iter()
        .enumerate()
    {
        accs[i].trials += 1;
        if exact {
            accs[i].exact += 1;
        }
        if component {
            accs[i].component += 1;
        }
        accs[i].probes_sum += probes;
        accs[i].ll_sum += ll;
    }
}

/// D: 4 twin pairs then grammar EIG, predictive at full budget.
fn run_d(
    suite: &Suite,
    law: Law,
    truth_idx: usize,
    truth_pos: usize,
    rng: &mut Rng,
    acc: &mut Acc,
) {
    let truth = &suite.hyps[truth_idx];
    let truth_label = &truth.label;
    acc.trials += 1;
    let prior = mdl_prior(&suite.hyps, DEFAULT_MDL_LAMBDA);
    let mut post =
        KernelPosterior::new(&prior, DEFAULT_GAMMA, DEFAULT_EPSILON, BASE).expect("prior");
    let mut found_at: Option<usize> = None;
    let mut probes = 0usize;
    while probes < BUDGET {
        let p = post.probabilities();
        let a = post.argmax();
        if probes > 0 && found_at.is_none() && &suite.hyps[a].label == truth_label && p[a] >= 0.5 {
            found_at = Some(probes);
        }
        let chosen: Vec<usize> = if probes < 8 {
            let pair = select_twin_pair(
                &post,
                &suite.hyps,
                &suite.cands,
                &[],
                &KernelConfig::default(),
            )
            .expect("pair feasible");
            vec![pair.first_index, pair.second_index]
        } else {
            vec![
                select_kernel(
                    &post,
                    &suite.hyps,
                    &suite.cands,
                    &[],
                    &[],
                    &KernelConfig::default(),
                )
                .expect("feasible")
                .candidate_index,
            ]
        };
        for ci in chosen {
            if probes >= BUDGET {
                break;
            }
            let cand = &suite.cands[ci];
            let row = true_row(law, truth, cand);
            let outcome = rng.sample(&row);
            post.update(&suite.hyps, cand, outcome).expect("update");
            probes += 1;
        }
    }
    let p = post.probabilities();
    let a = post.argmax();
    let exact_now = &suite.hyps[a].label == truth_label && p[a] >= 0.5;
    if found_at.is_some() || exact_now {
        acc.exact += 1;
    }
    if suite.components[truth_pos].contains(&suite.hyps[a].label) && p[a] >= 0.5 {
        acc.component += 1;
    }
    acc.probes_sum += BUDGET;
    acc.ll_sum += heldout_ll(suite, law, truth, |r| {
        post.predictive(&suite.hyps, &suite.reference[r])
    });
}

/// Strategy slots printed, in order. Abc expands to A/B/C.
fn slot_names(mode: &str) -> Vec<&'static str> {
    match mode {
        "tune" => vec![
            "single_only_greedy",
            "grammar_greedy",
            "grammar_twin_pairs",
            Variant::A.name(),
            Variant::B.name(),
            Variant::C.name(),
            Variant::D.name(),
        ],
        "final" => vec![
            "single_only_greedy",
            "grammar_greedy",
            "grammar_twin_pairs",
            FROZEN.name(),
        ],
        _ => vec!["single_only_greedy", "grammar_greedy", FROZEN.name()],
    }
}

fn main() {
    // Strict arguments (fuzz 2026-12-23): unparseable trials
    // silently fell back to the default; extra args were ignored.
    let args: Vec<String> = match std::env::args_os()
        .skip(1)
        .map(|a| a.into_string())
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(a) => a,
        Err(_) => {
            eprintln!("infer_kernel_pred_measure: argument is not valid UTF-8");
            std::process::exit(2);
        }
    };
    if args.len() > 2 {
        eprintln!("usage: infer_kernel_pred_measure [tune|final|adv] [trials]");
        std::process::exit(2);
    }
    let mode = args.first().map(|s| s.as_str()).unwrap_or("final");
    let (seed, default_trials, laws): (u64, usize, &[Law]) = match mode {
        "tune" => (TUNE_SEED, 80, &LAWS),
        "final" => (FINAL_SEED, 200, &LAWS),
        "adv" => (ADV_SEED, 100, &ADV_LAWS),
        other => {
            eprintln!("unknown mode {other:?}; expected tune|final|adv");
            std::process::exit(2);
        }
    };
    let trials_per_type: usize = match args.get(1) {
        None => default_trials,
        Some(s) => match s.parse::<usize>() {
            // trials 0 divided by zero in every mean
            // (NaN table) (fuzz round 2, 2026-12-23).
            Ok(n) if (1..=100_000).contains(&n) => n,
            _ => {
                eprintln!(
                    "infer_kernel_pred_measure: trials must be an integer in 1..=100000, got {s:?}"
                );
                std::process::exit(2);
            }
        },
    };
    println!(
        "mode={mode} seed={seed:#x} trials_per_type={trials_per_type} budget={BUDGET} laws={} truths=5 pool=sim_candidates seed_mixing=splitmix64",
        laws.len()
    );
    if mode != "tune" {
        println!("frozen_variant={}", FROZEN.name());
    }
    let suite = build_suite();
    // Self-check: member 0 row equals library row epsilon-mixed.
    {
        let bsum: f64 = BASE.iter().sum();
        let mut max_diff = 0.0f64;
        for (h, hyp) in suite.hyps.iter().enumerate() {
            for (c, cand) in suite.cands.iter().enumerate() {
                let lib = likelihood_row(hyp, cand);
                let mine = suite.tables.row(0, h, c);
                for o in 0..OUTCOMES {
                    let mixed =
                        (1.0 - DEFAULT_EPSILON) * lib[o] + DEFAULT_EPSILON * (BASE[o] / bsum);
                    max_diff = max_diff.max((mixed - mine[o]).abs());
                }
            }
        }
        println!("member0_row_max_diff_vs_library={max_diff:.3e}");
        assert!(max_diff < 1e-12, "member 0 must replicate the v3 law");
    }
    // Self-check: splitmix64 first uniforms spread within a cell
    // (the prior scheme's caveat). Report range over 200 trials.
    {
        let mut lo = 1.0f64;
        let mut hi = 0.0f64;
        for t in 0..200 {
            let mut rng = Rng(trial_seed(seed, 0, 0, t));
            let u = rng.next_f64();
            lo = lo.min(u);
            hi = hi.max(u);
        }
        println!("splitmix_first_uniform_range_cell00={:.4}..{:.4}", lo, hi);
    }
    println!(
        "pool_candidates={} grammar_hypotheses={} single_hypotheses={} reference={}",
        suite.cands.len(),
        suite.hyps.len(),
        suite.single_hyps.len(),
        suite.reference.len()
    );
    let names = slot_names(mode);
    let mut results = vec![vec![Acc::default(); names.len()]; laws.len()];
    let t0 = Instant::now();
    for (li, law) in laws.iter().enumerate() {
        for (ti, &truth_idx) in suite.truths.iter().enumerate() {
            for t in 0..trials_per_type {
                let s = trial_seed(seed, li, ti, t);
                // Slot layout per mode; see slot_names.
                let run_slot = |slot: usize, results: &mut Vec<Vec<Acc>>| {
                    let t_start = Instant::now();
                    match (mode, slot) {
                        (_, 0) => {
                            let mut rng = Rng(s);
                            run_baseline(
                                &suite,
                                *law,
                                truth_idx,
                                ti,
                                Strategy::Single,
                                &mut rng,
                                &mut results[li][0],
                            );
                        }
                        (_, 1) => {
                            let mut rng = Rng(s);
                            run_baseline(
                                &suite,
                                *law,
                                truth_idx,
                                ti,
                                Strategy::Grammar,
                                &mut rng,
                                &mut results[li][1],
                            );
                        }
                        ("tune", 2) | ("final", 2) => {
                            let mut rng = Rng(s);
                            run_baseline(
                                &suite,
                                *law,
                                truth_idx,
                                ti,
                                Strategy::Twin,
                                &mut rng,
                                &mut results[li][2],
                            );
                        }
                        ("tune", 3) => {
                            // A/B/C shared stream fills slots 3,4,5.
                            let mut rng = Rng(s);
                            let mut accs = [
                                results[li][3].clone(),
                                results[li][4].clone(),
                                results[li][5].clone(),
                            ];
                            // wall attributed to slot 3 only; B/C
                            // share the stream (disclosed).
                            run_abc(&suite, *law, truth_idx, ti, &mut rng, &mut accs);
                            results[li][3] = accs[0].clone();
                            results[li][4] = accs[1].clone();
                            results[li][5] = accs[2].clone();
                        }
                        ("tune", 4) | ("tune", 5) => {}
                        ("tune", 6) => {
                            let mut rng = Rng(s);
                            run_d(&suite, *law, truth_idx, ti, &mut rng, &mut results[li][6]);
                        }
                        ("final", 3) | ("adv", 2) => {
                            let slot = if mode == "final" { 3 } else { 2 };
                            match FROZEN {
                                Variant::D => {
                                    let mut rng = Rng(s);
                                    run_d(
                                        &suite,
                                        *law,
                                        truth_idx,
                                        ti,
                                        &mut rng,
                                        &mut results[li][slot],
                                    );
                                }
                                v => {
                                    let mut rng = Rng(s);
                                    let mut accs = [Acc::default(), Acc::default(), Acc::default()];
                                    run_abc(&suite, *law, truth_idx, ti, &mut rng, &mut accs);
                                    let idx = match v {
                                        Variant::A => 0,
                                        Variant::B => 1,
                                        Variant::C => 2,
                                        Variant::D => unreachable!(),
                                    };
                                    let dst = &mut results[li][slot];
                                    dst.trials += accs[idx].trials;
                                    dst.exact += accs[idx].exact;
                                    dst.component += accs[idx].component;
                                    dst.probes_sum += accs[idx].probes_sum;
                                    dst.ll_sum += accs[idx].ll_sum;
                                }
                            }
                        }
                        _ => unreachable!(),
                    }
                    results[li][slot].wall_ms += t_start.elapsed().as_secs_f64() * 1000.0;
                };
                for slot in 0..names.len() {
                    run_slot(slot, &mut results);
                }
            }
        }
    }
    for (li, law) in laws.iter().enumerate() {
        for (s, name) in names.iter().enumerate() {
            let r = &results[li][s];
            println!(
                "law={} {} exact {}/{} component {}/{} mean_probes_capped {:.2} heldout_log_loss {:.4} wall_ms {:.0}",
                law.name(),
                name,
                r.exact,
                r.trials,
                r.component,
                r.trials,
                r.probes_sum as f64 / r.trials as f64,
                r.ll_sum / r.trials as f64,
                r.wall_ms
            );
        }
    }
    for (s, name) in names.iter().enumerate() {
        let (mut exact, mut trials, mut ll) = (0usize, 0usize, 0.0f64);
        for (li, law) in laws.iter().enumerate() {
            if law.is_misspec() {
                exact += results[li][s].exact;
                trials += results[li][s].trials;
                ll += results[li][s].ll_sum;
            }
        }
        println!(
            "pooled_misspec {} exact {}/{} heldout_log_loss {:.4}",
            name,
            exact,
            trials,
            ll / trials as f64
        );
    }
    println!("total_wall_s {:.1}", t0.elapsed().as_secs_f64());
}

#[cfg(test)]
mod tests {
    use super::*;
    // Correspondence for lean/EmpiricalMeasure.lean.
    #[test]
    fn empirical_laws_rows_seeds_rng() {
        // finish_row: a probability row (non-negative, sums
        // to 1) for strict in [0,1] and positive profile.
        for strict in [0.0, 0.25, 0.9, 1.0] {
            let row = finish_row(strict, [0.3, 0.15, 0.35, 0.05, 0.15]);
            assert!(row.iter().all(|v| *v >= 0.0 && v.is_finite()));
            assert!((row.iter().sum::<f64>() - 1.0).abs() < 1e-12);
        }
        // trial_seed never 0 (xorshift fixed point) and is
        // deterministic; distinct trials give distinct seeds
        // on this grid (splitmix64 is a bijection on u64).
        let mut seen = std::collections::HashSet::new();
        for t in 0..1000 {
            let sd = trial_seed(FINAL_SEED, 1, 2, t);
            assert_ne!(sd, 0);
            assert_eq!(sd, trial_seed(FINAL_SEED, 1, 2, t));
            assert!(seen.insert(sd));
        }
        // Rng uniforms in [0,1); sample lands in range.
        let mut rng = Rng(0x1234_5678);
        for _ in 0..1000 {
            let u = rng.next_f64();
            assert!((0.0..1.0).contains(&u));
        }
        let row = finish_row(0.5, [0.2; 5]);
        for _ in 0..100 {
            assert!(rng.sample(&row) < OUTCOMES);
        }
        // Seed bases for tune/final/adv are pairwise distinct.
        assert_ne!(TUNE_SEED, FINAL_SEED);
        assert_ne!(TUNE_SEED, ADV_SEED);
        assert_ne!(FINAL_SEED, ADV_SEED);
        // BASE is a distribution up to float error.
        assert!((BASE.iter().sum::<f64>() - 1.0).abs() < 1e-12);
    }
}
