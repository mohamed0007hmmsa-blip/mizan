#![allow(clippy::needless_range_loop)] // measurement scripts index parallel tables by hypothesis id
//! Misspecification-robustness measurement for the v3 infer
//! kernel (Team A, 2026-12-21). Pre-registration, suite, tuning
//! protocol and success criterion live in
//! `rust/research/infer-kernel-robust-20261221.md`, written before
//! any run of this example.
//!
//! The variant under test is an ensemble (model averaging) over
//! five likelihood laws -- bracketing strict-curve slopes,
//! contamination epsilons, likelihood-tempering exponents and
//! forgetting factors -- with prequentially updated, floored
//! member weights. It is implemented here, in the example, using
//! only the public `infer_kernel` API; the library is unchanged
//! and the kernel stays disabled/diagnostic only.
//!
//! Usage:
//!   cargo run --release -p engine-complexity \
//!     --example infer_kernel_robust_measure [tune|final] [trials_per_type]
//! `tune` runs the pre-registered V1..V4 grid on tuning seeds;
//! `final` (default) runs the frozen variant on fresh final seeds.
use engine_complexity::infer_kernel::{
    grammar_hypotheses, likelihood_row, mdl_prior, program_load, select_kernel, select_twin_pair,
    sim_candidates, standard_atoms, KernelCandidate, KernelConfig, KernelPosterior,
    ProgramHypothesis, DEFAULT_EPSILON, DEFAULT_GAMMA, DEFAULT_MDL_LAMBDA, OUTCOMES, ROW_FLOOR,
};
use std::collections::HashMap;
use std::time::Instant;

const BUDGET: usize = 16;
const TUNE_SEED: u64 = 0x7A11CE;
const FINAL_SEED: u64 = 0xF1A15EED;
const BASE: [f64; OUTCOMES] = [0.30, 0.10, 0.20, 0.20, 0.05, 0.15];

/// One ensemble member's likelihood law. Member 0 is exactly the
/// v3 law (slope 3.2, epsilon 0.05, alpha 1, gamma 0.98).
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
enum Selection {
    /// Member-0 (grammar) EIG via library `select_kernel`.
    Grammar,
    /// Ensemble EIG I(H;Y) under the member mixture.
    Ensemble,
}

#[derive(Clone, Copy)]
struct EnsembleConfig {
    name: &'static str,
    selection: Selection,
    beta: f64,
    floor: f64,
}

/// Pre-registered tuning grid (see research note).
const GRID: [EnsembleConfig; 4] = [
    EnsembleConfig {
        name: "ensemble_v1_grammar_eig",
        selection: Selection::Grammar,
        beta: 0.5,
        floor: 0.10,
    },
    EnsembleConfig {
        name: "ensemble_v2_ens_eig",
        selection: Selection::Ensemble,
        beta: 0.5,
        floor: 0.10,
    },
    EnsembleConfig {
        name: "ensemble_v3_ens_eig_b1",
        selection: Selection::Ensemble,
        beta: 1.0,
        floor: 0.05,
    },
    EnsembleConfig {
        name: "ensemble_v4_ens_eig_b025",
        selection: Selection::Ensemble,
        beta: 0.25,
        floor: 0.20,
    },
];

/// Frozen variant for the final evaluation: V1, chosen by the
/// pre-registered choice rule from the tuning run (see research
/// note freeze section) before final seeds were run.
const FROZEN: EnsembleConfig = GRID[0];

/// Truth-generating laws, frozen in the pre-registration.
#[derive(Clone, Copy, PartialEq)]
enum Law {
    Matched,
    MisspecExp135,
    MisspecStep,
    MisspecSaturating,
    MisspecCliff,
}

impl Law {
    fn name(self) -> &'static str {
        match self {
            Law::Matched => "matched",
            Law::MisspecExp135 => "misspec_exp135",
            Law::MisspecStep => "misspec_step",
            Law::MisspecSaturating => "misspec_saturating",
            Law::MisspecCliff => "misspec_cliff",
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

/// True outcome row under a stated law. `Matched` and
/// `MisspecExp135` reproduce v3's `true_row` exactly.
fn true_row(law: Law, truth: &ProgramHypothesis, c: &KernelCandidate) -> [f64; OUTCOMES] {
    match law {
        Law::Matched => likelihood_row(truth, c),
        Law::MisspecExp135 => {
            let load = program_load(truth, c);
            finish_row(
                (-1.35 * load).exp().min(0.97),
                [0.30, 0.15, 0.35, 0.05, 0.15],
            )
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
    }
}

/// Member likelihood row: `likelihood_row` replicated with a
/// stated strict-law slope, then epsilon-mixed with the base
/// exactly as `KernelPosterior` mixes. At slope 3.2 / epsilon
/// 0.05 this is the v3 row.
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

/// Same xorshift64 as the library simulation.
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

/// Precomputed member rows over pool and reference, plus exact
/// feature-signature ids for the pool (identical features =>
/// identical rows for every member/hypothesis, so ensemble EIG
/// is evaluated once per signature; tie-break stays lowest id).
struct Tables {
    /// rows[((m * n_hyps) + h) * n_cands + c]
    rows: Vec<[f64; OUTCOMES]>,
    /// ref_rows[((m * n_hyps) + h) * n_ref + r]
    ref_rows: Vec<[f64; OUTCOMES]>,
    n_hyps: usize,
    n_cands: usize,
    n_ref: usize,
    sig_of: Vec<usize>,
    sig_rep: Vec<usize>,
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
        let mut sig_ids: HashMap<Vec<(usize, u64)>, usize> = HashMap::new();
        let mut sig_of = Vec::with_capacity(n_cands);
        let mut sig_rep = Vec::new();
        for (c, cand) in cands.iter().enumerate() {
            let key: Vec<(usize, u64)> = cand
                .features
                .iter()
                .map(|(a, v)| (*a, v.to_bits()))
                .collect();
            let id = *sig_ids.entry(key).or_insert_with(|| {
                sig_rep.push(c);
                sig_rep.len() - 1
            });
            sig_of.push(id);
        }
        Self {
            rows,
            ref_rows,
            n_hyps,
            n_cands,
            n_ref,
            sig_of,
            sig_rep,
        }
    }
    fn row(&self, m: usize, h: usize, c: usize) -> &[f64; OUTCOMES] {
        &self.rows[((m * self.n_hyps) + h) * self.n_cands + c]
    }
    fn ref_row(&self, m: usize, h: usize, r: usize) -> &[f64; OUTCOMES] {
        &self.ref_rows[((m * self.n_hyps) + h) * self.n_ref + r]
    }
}

/// Ensemble state: one log-posterior per member plus member
/// log-weights. All updates use the precomputed mixed rows.
struct Ensemble {
    cfg: EnsembleConfig,
    log_prior: Vec<f64>,
    log_w: Vec<Vec<f64>>,
    log_weights: Vec<f64>,
}

impl Ensemble {
    fn new(cfg: EnsembleConfig, prior: &[f64]) -> Self {
        let log_prior: Vec<f64> = prior.iter().map(|w| w.ln()).collect();
        Self {
            cfg,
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

    /// Floored weights actually used for averaging.
    fn weights_use(&self) -> Vec<f64> {
        let max = self
            .log_weights
            .iter()
            .cloned()
            .fold(f64::NEG_INFINITY, f64::max);
        let raw: Vec<f64> = self.log_weights.iter().map(|l| (l - max).exp()).collect();
        let sum: f64 = raw.iter().sum();
        raw.iter()
            .map(|r| (1.0 - self.cfg.floor) * (r / sum) + self.cfg.floor / MEMBERS.len() as f64)
            .collect()
    }

    /// Ensemble posterior p(h) = sum_m w_use_m p_m(h).
    fn probabilities(&self) -> Vec<f64> {
        let w = self.weights_use();
        let pm = self.member_probabilities();
        let mut p = vec![0.0; self.log_prior.len()];
        for m in 0..MEMBERS.len() {
            for h in 0..p.len() {
                p[h] += w[m] * pm[m][h];
            }
        }
        p
    }

    fn update(&mut self, tables: &Tables, cand_idx: usize, outcome: usize) {
        let pm = self.member_probabilities();
        // Prequential weight update from each member's predictive
        // for the outcome about to be absorbed.
        for m in 0..MEMBERS.len() {
            let mut pred = 0.0;
            for h in 0..tables.n_hyps {
                pred += pm[m][h] * tables.row(m, h, cand_idx)[outcome];
            }
            self.log_weights[m] += self.cfg.beta * pred.max(1e-300).ln();
        }
        let max = self
            .log_weights
            .iter()
            .cloned()
            .fold(f64::NEG_INFINITY, f64::max);
        for l in self.log_weights.iter_mut() {
            *l -= max;
        }
        // Member posterior updates: forgetting toward prior plus
        // tempered log-likelihood, as pre-registered.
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

    /// Ensemble EIG I(H;Y) for one candidate: p(h) and p(o|h)
    /// marginalized over members with floored weights.
    fn eig(&self, tables: &Tables, cand_idx: usize, w: &[f64], pm: &[Vec<f64>]) -> f64 {
        let mut joint = vec![[0.0; OUTCOMES]; tables.n_hyps]; // P(h, o)
        let mut q = [0.0; OUTCOMES];
        for m in 0..MEMBERS.len() {
            for h in 0..tables.n_hyps {
                let coeff = w[m] * pm[m][h];
                if coeff <= 0.0 {
                    continue;
                }
                let row = tables.row(m, h, cand_idx);
                for o in 0..OUTCOMES {
                    joint[h][o] += coeff * row[o];
                }
            }
        }
        for h in 0..tables.n_hyps {
            for o in 0..OUTCOMES {
                q[o] += joint[h][o];
            }
        }
        let mut mi = 0.0;
        for h in 0..tables.n_hyps {
            let p_h: f64 = joint[h].iter().sum();
            if p_h <= 0.0 {
                continue;
            }
            for o in 0..OUTCOMES {
                if joint[h][o] > 0.0 && q[o] > 0.0 {
                    mi += joint[h][o] * ((joint[h][o] / p_h) / q[o]).ln();
                }
            }
        }
        mi.max(0.0)
    }

    /// Argmax ensemble EIG over the pool, evaluated once per
    /// exact signature, tie-break lowest candidate id (pool is
    /// in id order; strict improvement beyond 1e-12 required,
    /// matching `select_kernel`).
    fn select(&self, tables: &Tables) -> usize {
        let w = self.weights_use();
        let pm = self.member_probabilities();
        let sig_eig: Vec<f64> = tables
            .sig_rep
            .iter()
            .map(|&rep| self.eig(tables, rep, &w, &pm))
            .collect();
        let mut best = 0usize;
        let mut best_score = f64::NEG_INFINITY;
        for c in 0..tables.n_cands {
            let score = sig_eig[tables.sig_of[c]];
            if score > best_score + 1e-12 {
                best_score = score;
                best = c;
            }
        }
        best
    }

    /// Ensemble predictive on reference candidate r.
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
    // Held-out reference identical to simulate_composite.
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

#[derive(Clone, Copy)]
enum Strategy {
    Fixed,
    Single,
    Grammar,
    Twin,
    Ensemble(EnsembleConfig),
}

impl Strategy {
    fn name(self) -> &'static str {
        match self {
            Strategy::Fixed => "fixed_rotation",
            Strategy::Single => "single_only_greedy",
            Strategy::Grammar => "grammar_greedy",
            Strategy::Twin => "grammar_twin_pairs",
            Strategy::Ensemble(cfg) => cfg.name,
        }
    }
}

/// One trial. Baselines replicate `simulate_composite` exactly
/// (library posterior/selectors, early stop on exact location,
/// held-out log-loss from the stopping posterior); the ensemble
/// uses the same stopping rule with its ensemble posterior.
fn run_trial(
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
    match strategy {
        Strategy::Ensemble(cfg) => {
            let prior = mdl_prior(&suite.hyps, DEFAULT_MDL_LAMBDA);
            let mut ens = Ensemble::new(cfg, &prior);
            // Parallel member-0 library posterior, only for
            // grammar-EIG selection (V1).
            let mut kpost = if cfg.selection == Selection::Grammar {
                Some(
                    KernelPosterior::new(&prior, DEFAULT_GAMMA, DEFAULT_EPSILON, BASE)
                        .expect("prior"),
                )
            } else {
                None
            };
            let mut found_at = BUDGET;
            let mut probes = 0usize;
            while probes < BUDGET {
                let p = ens.probabilities();
                let a = argmax(&p);
                if probes > 0 && &suite.hyps[a].label == truth_label && p[a] >= 0.5 {
                    found_at = probes;
                    break;
                }
                let ci = match (&kpost, cfg.selection) {
                    (Some(kp), Selection::Grammar) => {
                        select_kernel(
                            kp,
                            &suite.hyps,
                            &suite.cands,
                            &[],
                            &[],
                            &KernelConfig::default(),
                        )
                        .expect("feasible")
                        .candidate_index
                    }
                    _ => ens.select(&suite.tables),
                };
                let row = true_row(law, truth, &suite.cands[ci]);
                let outcome = rng.sample(&row);
                ens.update(&suite.tables, ci, outcome);
                if let Some(kp) = kpost.as_mut() {
                    kp.update(&suite.hyps, &suite.cands[ci], outcome)
                        .expect("update");
                }
                probes += 1;
            }
            let p = ens.probabilities();
            let a = argmax(&p);
            let exact_now = &suite.hyps[a].label == truth_label && p[a] >= 0.5;
            if found_at < BUDGET || exact_now {
                acc.exact += 1;
            }
            if suite.components[truth_pos].contains(&suite.hyps[a].label) && p[a] >= 0.5 {
                acc.component += 1;
            }
            acc.probes_sum += found_at;
            let mut ll = 0.0;
            for (r, cand) in suite.reference.iter().enumerate() {
                let pred = ens.predictive_ref(&suite.tables, r);
                let trow = true_row(law, truth, cand);
                for o in 0..OUTCOMES {
                    ll -= trow[o] * pred[o].max(1e-12).ln();
                }
            }
            acc.ll_sum += ll / suite.reference.len() as f64;
        }
        _ => {
            let (post_hyps, prior) = if matches!(strategy, Strategy::Single) {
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
            let mut fixed_cursor = 0usize;
            while probes < BUDGET {
                let p = post.probabilities();
                let a = post.argmax();
                if probes > 0 && &post_hyps[a].label == truth_label && p[a] >= 0.5 {
                    found_at = probes;
                    break;
                }
                let chosen: Vec<usize> = match strategy {
                    Strategy::Fixed => {
                        let ci = fixed_cursor % suite.cands.len();
                        fixed_cursor += 1;
                        vec![ci]
                    }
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
                    Strategy::Ensemble(_) => unreachable!(),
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
            let mut ll = 0.0;
            for r in &suite.reference {
                let pred = post.predictive(post_hyps, r);
                let trow = true_row(law, truth, r);
                for o in 0..OUTCOMES {
                    ll -= trow[o] * pred[o].max(1e-12).ln();
                }
            }
            acc.ll_sum += ll / suite.reference.len() as f64;
        }
    }
}

fn argmax(p: &[f64]) -> usize {
    // total_cmp: a NaN entry must not panic the measurement
    // (fuzz round 2); empty still reads as index 0 by the
    // caller's convention.
    p.iter()
        .enumerate()
        .max_by(|a, b| a.1.total_cmp(b.1))
        .map(|(i, _)| i)
        .unwrap_or(0)
}

/// Run all laws x strategies. Returns results[law][strategy].
fn run_suite(
    suite: &Suite,
    seed: u64,
    trials_per_type: usize,
    strategies: &[Strategy],
) -> Vec<Vec<Acc>> {
    let mut results = vec![vec![Acc::default(); strategies.len()]; LAWS.len()];
    for (li, law) in LAWS.iter().enumerate() {
        for (ti, &truth_idx) in suite.truths.iter().enumerate() {
            for t in 0..trials_per_type {
                for (s, strategy) in strategies.iter().enumerate() {
                    let mut rng = Rng(seed
                        ^ ((li as u64) << 48)
                        ^ ((ti as u64) << 32)
                        ^ (t as u64)
                        ^ 0x9E3779B9);
                    let t0 = Instant::now();
                    run_trial(
                        suite,
                        *law,
                        truth_idx,
                        ti,
                        *strategy,
                        &mut rng,
                        &mut results[li][s],
                    );
                    results[li][s].wall_ms += t0.elapsed().as_secs_f64() * 1000.0;
                }
            }
        }
    }
    results
}

fn print_results(strategies: &[Strategy], results: &[Vec<Acc>]) {
    for (li, law) in LAWS.iter().enumerate() {
        for (s, strategy) in strategies.iter().enumerate() {
            let r = &results[li][s];
            println!(
                "law={} {} exact {}/{} component {}/{} mean_probes_capped {:.2} \
                 heldout_log_loss {:.4} wall_ms {:.0}",
                law.name(),
                strategy.name(),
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
    // Pooled misspecified summary per strategy (equal trials per
    // law, so pooled mean = trial-weighted mean).
    for (s, strategy) in strategies.iter().enumerate() {
        let (mut exact, mut trials, mut ll) = (0usize, 0usize, 0.0f64);
        for (li, law) in LAWS.iter().enumerate() {
            if law.is_misspec() {
                exact += results[li][s].exact;
                trials += results[li][s].trials;
                ll += results[li][s].ll_sum;
            }
        }
        println!(
            "pooled_misspec {} exact {}/{} heldout_log_loss {:.4}",
            strategy.name(),
            exact,
            trials,
            ll / trials as f64
        );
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
            eprintln!("infer_kernel_robust_measure: argument is not valid UTF-8");
            std::process::exit(2);
        }
    };
    if args.len() > 2 {
        eprintln!("usage: infer_kernel_robust_measure [tune|final] [trials]");
        std::process::exit(2);
    }
    let mode = args.first().map(|s| s.as_str()).unwrap_or("final");
    let (seed, default_trials, strategies): (u64, usize, Vec<Strategy>) = match mode {
        "tune" => (
            TUNE_SEED,
            80,
            vec![
                Strategy::Fixed,
                Strategy::Single,
                Strategy::Grammar,
                Strategy::Twin,
                Strategy::Ensemble(GRID[0]),
                Strategy::Ensemble(GRID[1]),
                Strategy::Ensemble(GRID[2]),
                Strategy::Ensemble(GRID[3]),
            ],
        ),
        "final" => (
            FINAL_SEED,
            200,
            vec![
                Strategy::Fixed,
                Strategy::Single,
                Strategy::Grammar,
                Strategy::Twin,
                Strategy::Ensemble(FROZEN),
            ],
        ),
        other => {
            eprintln!("unknown mode {other:?}; expected tune|final");
            std::process::exit(2);
        }
    };
    let trials_per_type: usize = match args.get(1) {
        None => default_trials,
        Some(s) => {
            match s.parse::<usize>() {
                // trials 0 divided by zero in every mean
                // (NaN table) (fuzz round 2, 2026-12-23).
                Ok(n) if (1..=100_000).contains(&n) => n,
                _ => {
                    eprintln!("infer_kernel_robust_measure: trials must be an integer in 1..=100000, got {s:?}");
                    std::process::exit(2);
                }
            }
        }
    };
    println!(
        "mode={mode} seed={seed:#x} trials_per_type={trials_per_type} budget={BUDGET} \
         laws={} truths=5 pool=sim_candidates",
        LAWS.len()
    );
    if mode == "final" {
        println!(
            "frozen_variant={} beta={} floor={} selection={}",
            FROZEN.name,
            FROZEN.beta,
            FROZEN.floor,
            if FROZEN.selection == Selection::Grammar {
                "grammar_eig"
            } else {
                "ensemble_eig"
            }
        );
    }
    let suite = build_suite();
    // Self-check: member 0's replicated row must equal the
    // library likelihood_row epsilon-mixed with the base, for
    // every hypothesis/candidate pair.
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
    println!(
        "pool_candidates={} pool_signatures={} grammar_hypotheses={} single_hypotheses={} reference={}",
        suite.cands.len(),
        suite.tables.sig_rep.len(),
        suite.hyps.len(),
        suite.single_hyps.len(),
        suite.reference.len()
    );
    let t0 = Instant::now();
    let results = run_suite(&suite, seed, trials_per_type, &strategies);
    print_results(&strategies, &results);
    println!("total_wall_s {:.1}", t0.elapsed().as_secs_f64());
}

#[cfg(test)]
mod tests {
    use super::*;
    // Correspondence for lean/EmpiricalMeasure.lean.
    #[test]
    fn empirical_laws_rows_weights_argmax() {
        for strict in [0.0, 0.5, 1.0] {
            let row = finish_row(strict, [0.3, 0.15, 0.35, 0.05, 0.15]);
            assert!(row.iter().all(|v| *v >= 0.0 && v.is_finite()));
            assert!((row.iter().sum::<f64>() - 1.0).abs() < 1e-12);
        }
        // Floored ensemble weights: sum to 1, each at least
        // floor/members (no member ever fully excluded).
        let prior = vec![0.25, 0.25, 0.25, 0.25];
        let ens = Ensemble::new(FROZEN, &prior);
        let w = ens.weights_use();
        assert_eq!(w.len(), MEMBERS.len());
        assert!((w.iter().sum::<f64>() - 1.0).abs() < 1e-12);
        assert!(w
            .iter()
            .all(|x| *x >= FROZEN.floor / MEMBERS.len() as f64 - 1e-15));
        let probs = ens.probabilities();
        assert!((probs.iter().sum::<f64>() - 1.0).abs() < 1e-9);
        // argmax: first maximum wins ties in max_by last-max
        // semantics is NOT assumed; only value maximality and
        // NaN totality are pinned.
        assert_eq!(argmax(&[0.1, 0.9, 0.2]), 1);
        assert_eq!(argmax(&[]), 0);
        let _ = argmax(&[f64::NAN, 0.5]);
        assert_ne!(TUNE_SEED, FINAL_SEED);
    }
}
