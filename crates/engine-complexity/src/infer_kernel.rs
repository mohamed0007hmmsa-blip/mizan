//! Compositional intervention inference kernel (v3, optional).
//!
//! Why v1/v2 are not enough, stated plainly: v1 (`bayes_select`)
//! chose probes from fixed likelihood templates and was disabled
//! by measured evidence (held-out log-loss 1.578 vs base-rate
//! 1.011). v2 (`infer_select`) made likelihoods depend on branch,
//! pattern, level and intent, but its hypotheses are still single
//! named traits with hand-coded shifts. A weakness that only
//! appears when two loads combine -- language distance *with*
//! noise, 3D rotation *with* depth, symmetry *with* nesting --
//! is not in v2's hypothesis space at all, so no amount of probe
//! choice can identify it; the posterior can only crown a wrong
//! single trait or `Unknown`.
//!
//! v3 changes the hypothesis space and the selection computation,
//! not the separation contract (diagnostic discovery only, behind
//! the same kill gate, disabled unless evidence passes; headline
//! and locked confirmation are rejected):
//!
//! 1. **Program hypotheses.** A hypothesis is a small program over
//!    generalized load atoms (language, noise, symbol binding,
//!    spatial coupling, symmetry, depth, rotation, nesting,
//!    memory, relation arity, ...). The grammar generates the
//!    base hypotheses, every single-atom weakness, and every
//!    conjunctive pair (`min(x_i, x_j)` activation: the weakness
//!    engages only when both loads are present). Priors are MDL:
//!    each term pays `exp(-lambda)` so a composite must earn its
//!    complexity in predictive gain. A new modality (3D, audio,
//!    interactive) enters only as new atoms / candidate features;
//!    the inference core is unchanged.
//! 2. **Intervention twins, jointly scored.** Candidates carry a
//!    `twin_group`: matched counterfactuals differing in one
//!    factor. [`select_twin_pair`] scores the *joint* information
//!    of a pair, because complementary probes can each carry zero
//!    information alone and full information together (XOR
//!    refutation in `lean/InferKernel.lean`); any purely myopic
//!    selector, v2 included, can be arbitrarily bad there.
//! 3. **Targeted predictive value (EPIG-style).** Optionally, the
//!    top-k candidates by hypothesis information gain are
//!    re-ranked by expected mutual information between their
//!    outcome and outcomes on a stratified reference set: "will
//!    this probe improve held-out prediction everywhere?", not
//!    just "does it shrink hypothesis entropy?".
//! 4. **Exact canonical-key row merging.** A candidate's
//!    likelihood rows depend on it only through its total load
//!    (summed in feature order) and the first-wins load of every
//!    atom some hypothesis term references (`program_load`);
//!    unreferenced atoms, later duplicate entries and split loads
//!    enter only through the total. Candidates sharing that
//!    canonical key plus cost/risk bits therefore have
//!    bit-identical rows and penalized scores, so selection
//!    evaluates one representative per class (the feasible
//!    lowest id, preserving tie-breaks; two lowest ids per
//!    twin-scoped class, so a same-class twin pair is never
//!    merged away) and returns the exact same argmax as
//!    evaluating every candidate. The key is sufficient, not
//!    necessary: saturation collisions and permuted features
//!    whose total-load summation bits differ do not merge, and
//!    near-identical (1e-9 apart) rows never merge. This is
//!    where large speed ratios honestly live: evaluation count
//!    falls by the duplication factor, while scanning the pool
//!    stays O(candidates) -- no algorithm can beat reading its
//!    input, so a universal million-fold claim is refuted, not
//!    made (see research notes; abstract form proven in
//!    `lean/RowMerge.lean`, Rust correspondence tested).
//!
//! Honesty: components are classical (Bayesian experimental
//! design, MDL priors, cognitive-diagnostic Q-matrix loadings,
//! EPIG, causal twin contrasts). Novelty, if any, is composition
//! inside Mizan's certified-task / deviation-outcome / kill-gate
//! contract. One query yields at most `log2(outcomes)` bits, so
//! information-per-query gains over a sane baseline are bounded
//! by a small constant; large ratios are possible only in
//! *computation* over duplicated candidate pools, or against a
//! near-zero-information baseline. Simulation truth generated
//! from this same grammar favours v3 by construction; the
//! misspecified scenario (different strict law, rotated profile)
//! is the informative one and is reported beside it.

use crate::bayes_select::{KillGateEvidence, Outcome, SelectError, SelectionPurpose};
use std::collections::{HashMap, HashSet};

/// Outcome alphabet size (same six deviation outcomes as v1/v2).
pub const OUTCOMES: usize = Outcome::COUNT;
/// Maximum program hypotheses (grammar over 44 atoms = 994:
/// 4 base/unknown + 44 singles + 946 conjunctive pairs).
pub const MAX_KERNEL_HYPOTHESES: usize = 1024;
/// Default contamination weight in the robust update.
pub const DEFAULT_EPSILON: f64 = 0.05;
/// Default forgetting factor (1.0 = static posterior).
pub const DEFAULT_GAMMA: f64 = 0.98;
/// Default MDL price per program term, in nats of log-prior.
pub const DEFAULT_MDL_LAMBDA: f64 = 0.7;
/// Likelihood floor: no outcome ever zeroes a hypothesis.
pub const ROW_FLOOR: f64 = 0.001;

/// One term of a weakness program. `b = None` is a single-atom
/// load; `b = Some(j)` is a conjunctive interaction engaging
/// only when both atoms are loaded (`min(x_a, x_b)`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Term {
    /// First atom index.
    pub a: usize,
    /// Second atom index for an interaction term.
    pub b: Option<usize>,
    /// Load weight when the term engages.
    pub weight: f64,
}

/// A weakness program hypothesis. `capacity` is the load at which
/// strict success is a coin flip; `profile` distributes
/// non-strict mass over [FormOnly, ContentLow, ContentHigh,
/// PatternMatch, Other]; `flat` is the mandatory out-of-model
/// `Unknown`.
#[derive(Clone, Debug)]
pub struct ProgramHypothesis {
    /// Stable label for reports.
    pub label: String,
    /// Program terms (empty = no systematic weakness).
    pub terms: Vec<Term>,
    /// Load capacity (strict coin-flip point).
    pub capacity: f64,
    /// Non-strict outcome profile, outcomes 1..=5.
    pub profile: [f64; 5],
    /// Flat out-of-model row regardless of candidate features.
    pub flat: bool,
}

impl ProgramHypothesis {
    /// Program length in MDL units: one per term, plus one extra
    /// for an interaction term (it names two atoms).
    pub fn program_length(&self) -> usize {
        self.terms
            .iter()
            .map(|t| if t.b.is_some() { 2 } else { 1 })
            .sum()
    }
}

/// Generate the hypothesis grammar over named load atoms:
/// no-weakness, form-execution, content-planning, every
/// single-atom weakness, every conjunctive pair, and `Unknown`
/// last. Count is `4 + n + n*(n-1)/2` for `n` atoms.
pub fn grammar_hypotheses(atoms: &[&str]) -> Vec<ProgramHypothesis> {
    let mut out = vec![
        ProgramHypothesis {
            label: "no_weakness".into(),
            terms: vec![],
            capacity: 1.6,
            profile: [0.30, 0.35, 0.10, 0.05, 0.20],
            flat: false,
        },
        ProgramHypothesis {
            label: "form_execution".into(),
            terms: vec![],
            capacity: 0.9,
            profile: [0.62, 0.18, 0.04, 0.03, 0.13],
            flat: false,
        },
        ProgramHypothesis {
            label: "content_planning".into(),
            terms: vec![],
            capacity: 0.45,
            profile: [0.08, 0.38, 0.42, 0.04, 0.08],
            flat: false,
        },
    ];
    for (i, name) in atoms.iter().enumerate() {
        out.push(ProgramHypothesis {
            label: format!("weakness:{name}"),
            terms: vec![Term {
                a: i,
                b: None,
                weight: 1.0,
            }],
            capacity: 0.85,
            profile: [0.12, 0.28, 0.28, 0.22, 0.10],
            flat: false,
        });
    }
    for i in 0..atoms.len() {
        for j in (i + 1)..atoms.len() {
            out.push(ProgramHypothesis {
                label: format!("weakness:{}+{}", atoms[i], atoms[j]),
                terms: vec![Term {
                    a: i,
                    b: Some(j),
                    weight: 1.7,
                }],
                capacity: 0.85,
                profile: [0.09, 0.24, 0.27, 0.30, 0.10],
                flat: false,
            });
        }
    }
    out.push(ProgramHypothesis {
        label: "unknown".into(),
        terms: vec![],
        capacity: 0.0,
        profile: [0.20, 0.25, 0.25, 0.15, 0.15],
        flat: true,
    });
    out
}

/// MDL prior weights: `exp(-lambda * program_length)`, with the
/// flat `Unknown` given weight 1 so out-of-model weakness is
/// never prior-starved.
pub fn mdl_prior(hyps: &[ProgramHypothesis], lambda: f64) -> Vec<f64> {
    hyps.iter()
        .map(|h| {
            if h.flat {
                1.0
            } else {
                (-lambda * h.program_length() as f64).exp()
            }
        })
        .collect()
}

/// One candidate probe in generalized feature space. `features`
/// is sparse `(atom, load)` with loads typically in `[0, 1.5]`;
/// the caller turns the chosen descriptor into a certified fresh
/// task downstream. `twin_group = 0` means no twin family.
#[derive(Clone, Debug)]
pub struct KernelCandidate {
    /// Deterministic tie-break id.
    pub id: u64,
    /// Branch/track tag.
    pub branch: String,
    /// Sparse atom loads.
    pub features: Vec<(usize, f64)>,
    /// Matched counterfactual family (0 = none).
    pub twin_group: u64,
    /// Declared cost penalty weight.
    pub cost: f64,
    /// Shortcut risk in [0, 1].
    pub shortcut_risk: f64,
    /// Fresh seed the caller will generate with; must be unused.
    pub seed: u64,
}

impl KernelCandidate {
    fn feature(&self, atom: usize) -> f64 {
        self.features
            .iter()
            .find(|(a, _)| *a == atom)
            .map(|(_, v)| *v)
            .unwrap_or(0.0)
    }
    fn total_load(&self) -> f64 {
        self.features.iter().map(|(_, v)| *v).sum()
    }
}

/// Engaged load of a program under a candidate: term activations
/// plus a small generic load so even no-weakness degrades under
/// extreme total load.
pub fn program_load(h: &ProgramHypothesis, c: &KernelCandidate) -> f64 {
    let mut load = 0.06 * c.total_load();
    for t in &h.terms {
        let act = match t.b {
            None => c.feature(t.a),
            Some(b) => c.feature(t.a).min(c.feature(b)),
        };
        load += t.weight * act;
    }
    load
}

fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}

/// Outcome row for one program/candidate pair.
pub fn likelihood_row(h: &ProgramHypothesis, c: &KernelCandidate) -> [f64; OUTCOMES] {
    if h.flat {
        return [0.20, 0.12, 0.20, 0.20, 0.10, 0.18];
    }
    let load = program_load(h, c);
    let strict = sigmoid(3.2 * (h.capacity - load));
    let mut profile = h.profile;
    // Engaged weakness mass moves toward PatternMatch: the
    // deviation *kind* is evidence, not only strict pass/fail.
    profile[3] *= 1.0 + 2.0 * load.min(1.0);
    if load > h.capacity + 0.8 {
        profile[2] *= 2.0; // far past capacity: content collapse
        profile[0] *= 0.6;
    }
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

/// Robust posterior over program hypotheses: contamination
/// mixture bounds single-reply influence, forgetting discounts
/// old evidence toward the prior so drift stays trackable.
#[derive(Clone, Debug)]
pub struct KernelPosterior {
    log_w: Vec<f64>,
    log_prior: Vec<f64>,
    gamma: f64,
    epsilon: f64,
    base: [f64; OUTCOMES],
    /// Outcomes observed so far.
    pub observations: usize,
}

impl KernelPosterior {
    /// Build from prior weights. Zero prior stays zero forever,
    /// so callers must give `Unknown` positive weight; the gated
    /// entry point enforces it.
    pub fn new(
        prior: &[f64],
        gamma: f64,
        epsilon: f64,
        base: [f64; OUTCOMES],
    ) -> Result<Self, SelectError> {
        if prior.is_empty() || prior.len() > MAX_KERNEL_HYPOTHESES {
            return Err(SelectError::BadHypothesisCount);
        }
        if prior.iter().any(|w| !w.is_finite() || *w < 0.0)
            || prior.iter().all(|w| *w == 0.0)
            || !(gamma > 0.0 && gamma <= 1.0)
            || !(0.0..1.0).contains(&epsilon)
            || base.iter().any(|b| !b.is_finite() || *b <= 0.0)
        {
            return Err(SelectError::BadPrior);
        }
        let bsum: f64 = base.iter().sum();
        let mut base = base;
        for b in base.iter_mut() {
            *b /= bsum;
        }
        let log_prior: Vec<f64> = prior
            .iter()
            .map(|w| if *w == 0.0 { f64::NEG_INFINITY } else { w.ln() })
            .collect();
        Ok(Self {
            log_w: log_prior.clone(),
            log_prior,
            gamma,
            epsilon,
            base,
            observations: 0,
        })
    }

    /// Normalized probabilities.
    pub fn probabilities(&self) -> Vec<f64> {
        let max = self.log_w.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let raw: Vec<f64> = self.log_w.iter().map(|l| (l - max).exp()).collect();
        let sum: f64 = raw.iter().sum();
        raw.iter().map(|r| r / sum).collect()
    }

    /// Index of the most probable hypothesis.
    pub fn argmax(&self) -> usize {
        let p = self.probabilities();
        p.iter()
            .enumerate()
            .max_by(|a, b| a.1.partial_cmp(b.1).unwrap())
            .map(|(i, _)| i)
            .unwrap_or(0)
    }

    fn mixed(&self, row: &[f64; OUTCOMES], outcome: usize) -> f64 {
        (1.0 - self.epsilon) * row[outcome] + self.epsilon * self.base[outcome]
    }

    fn mixed_rows(&self, hyps: &[ProgramHypothesis], c: &KernelCandidate) -> Vec<[f64; OUTCOMES]> {
        hyps.iter()
            .map(|h| {
                let row = likelihood_row(h, c);
                let mut m = [0.0; OUTCOMES];
                for (o, cell) in m.iter_mut().enumerate() {
                    *cell = self.mixed(&row, o);
                }
                m
            })
            .collect()
    }

    /// Robust update from one observed outcome.
    pub fn update(
        &mut self,
        hyps: &[ProgramHypothesis],
        c: &KernelCandidate,
        outcome: usize,
    ) -> Result<(), SelectError> {
        if hyps.len() != self.log_w.len() {
            return Err(SelectError::BadLikelihood);
        }
        if outcome >= OUTCOMES {
            return Err(SelectError::BadOutcome);
        }
        for (h, hyp) in hyps.iter().enumerate() {
            if self.log_prior[h].is_finite() {
                let discounted =
                    self.log_prior[h] + self.gamma * (self.log_w[h] - self.log_prior[h]);
                let row = likelihood_row(hyp, c);
                self.log_w[h] = discounted + self.mixed(&row, outcome).ln();
            }
        }
        self.observations += 1;
        Ok(())
    }

    /// Posterior predictive outcome distribution.
    pub fn predictive(&self, hyps: &[ProgramHypothesis], c: &KernelCandidate) -> [f64; OUTCOMES] {
        let p = self.probabilities();
        let mut out = [0.0; OUTCOMES];
        for (h, hyp) in hyps.iter().enumerate() {
            let row = likelihood_row(hyp, c);
            for (o, cell) in out.iter_mut().enumerate() {
                *cell += p[h] * self.mixed(&row, o);
            }
        }
        out
    }

    /// Expected information gain `I(H; Y)` in nats, computed by
    /// the mutual-information form with no per-outcome posterior
    /// allocations (the v1/v2 entropy form allocates a posterior
    /// vector per outcome per candidate).
    pub fn expected_information_gain(
        &self,
        hyps: &[ProgramHypothesis],
        c: &KernelCandidate,
    ) -> f64 {
        let p = self.probabilities();
        let rows = self.mixed_rows(hyps, c);
        eig_from_rows(&p, &rows)
    }

    /// EPIG-style targeted value: mean mutual information between
    /// this candidate's outcome and the outcome on each reference
    /// candidate, under the posterior. Zero for an empty
    /// reference set.
    pub fn epig(
        &self,
        hyps: &[ProgramHypothesis],
        c: &KernelCandidate,
        reference: &[KernelCandidate],
    ) -> f64 {
        if reference.is_empty() {
            return 0.0;
        }
        let p = self.probabilities();
        let rows_c = self.mixed_rows(hyps, c);
        let mut total = 0.0;
        for r in reference {
            let rows_r = self.mixed_rows(hyps, r);
            total += outcome_mutual_information(&p, &rows_c, &rows_r);
        }
        total / reference.len() as f64
    }

    /// Joint information `I(H; Y1, Y2)` of a probe pair. This is
    /// the quantity myopic selection cannot see: it can exceed
    /// each single information by an arbitrary factor (XOR).
    pub fn joint_information_gain(
        &self,
        hyps: &[ProgramHypothesis],
        c1: &KernelCandidate,
        c2: &KernelCandidate,
    ) -> f64 {
        let p = self.probabilities();
        let rows1 = self.mixed_rows(hyps, c1);
        let rows2 = self.mixed_rows(hyps, c2);
        joint_from_rows(&p, &rows1, &rows2)
    }
}

/// `I(H; Y1, Y2)` from posterior weights and cached rows.
fn joint_from_rows(p: &[f64], rows1: &[[f64; OUTCOMES]], rows2: &[[f64; OUTCOMES]]) -> f64 {
    let mut q = [[0.0; OUTCOMES]; OUTCOMES];
    for h in 0..p.len() {
        for o1 in 0..OUTCOMES {
            for o2 in 0..OUTCOMES {
                q[o1][o2] += p[h] * rows1[h][o1] * rows2[h][o2];
            }
        }
    }
    let mut mi = 0.0;
    for h in 0..p.len() {
        if p[h] <= 0.0 {
            continue;
        }
        for o1 in 0..OUTCOMES {
            for o2 in 0..OUTCOMES {
                let joint = rows1[h][o1] * rows2[h][o2];
                if joint > 0.0 && q[o1][o2] > 0.0 {
                    mi += p[h] * joint * (joint / q[o1][o2]).ln();
                }
            }
        }
    }
    mi.max(0.0)
}

/// `I(H; Y)` from posterior weights and per-hypothesis rows.
fn eig_from_rows(p: &[f64], rows: &[[f64; OUTCOMES]]) -> f64 {
    let mut q = [0.0; OUTCOMES];
    for h in 0..p.len() {
        for o in 0..OUTCOMES {
            q[o] += p[h] * rows[h][o];
        }
    }
    let mut mi = 0.0;
    for h in 0..p.len() {
        if p[h] <= 0.0 {
            continue;
        }
        for o in 0..OUTCOMES {
            let l = rows[h][o];
            if l > 0.0 && q[o] > 0.0 {
                mi += p[h] * l * (l / q[o]).ln();
            }
        }
    }
    mi.max(0.0)
}

/// `I(Y1; Y2)` under posterior mixture of product rows.
fn outcome_mutual_information(
    p: &[f64],
    rows1: &[[f64; OUTCOMES]],
    rows2: &[[f64; OUTCOMES]],
) -> f64 {
    let mut q = [[0.0; OUTCOMES]; OUTCOMES];
    let mut q1 = [0.0; OUTCOMES];
    let mut q2 = [0.0; OUTCOMES];
    for h in 0..p.len() {
        for o1 in 0..OUTCOMES {
            q1[o1] += p[h] * rows1[h][o1];
            for o2 in 0..OUTCOMES {
                q[o1][o2] += p[h] * rows1[h][o1] * rows2[h][o2];
            }
        }
        for o2 in 0..OUTCOMES {
            q2[o2] += p[h] * rows2[h][o2];
        }
    }
    let mut mi = 0.0;
    for o1 in 0..OUTCOMES {
        for o2 in 0..OUTCOMES {
            if q[o1][o2] > 0.0 && q1[o1] > 0.0 && q2[o2] > 0.0 {
                mi += q[o1][o2] * (q[o1][o2] / (q1[o1] * q2[o2])).ln();
            }
        }
    }
    mi.max(0.0)
}

/// Selection knobs. Defaults: exact compression on, no EPIG
/// re-ranking, no penalties.
#[derive(Clone, Copy, Debug)]
pub struct KernelConfig {
    /// Penalty weight on candidate cost.
    pub lambda_cost: f64,
    /// Penalty weight on shortcut risk.
    pub mu_shortcut: f64,
    /// Exact canonical-key row merging of the pool (see
    /// module doc point 4). Off = evaluate every candidate.
    pub compress: bool,
    /// Weight of EPIG targeted value in the final score.
    pub epig_weight: f64,
    /// Top-k by EIG re-ranked by EPIG when `epig_weight > 0`.
    pub epig_top_k: usize,
}

impl Default for KernelConfig {
    fn default() -> Self {
        Self {
            lambda_cost: 0.0,
            mu_shortcut: 0.0,
            compress: true,
            epig_weight: 0.0,
            epig_top_k: 16,
        }
    }
}

/// A kernel selection decision with its compression accounting:
/// `feasible` candidates collapsed to `classes` equivalence
/// classes, of which `evaluated` were actually scored.
#[derive(Clone, Debug)]
pub struct KernelSelection {
    /// Index into the candidate slice.
    pub candidate_index: usize,
    /// Expected information gain of the chosen candidate.
    pub eig: f64,
    /// EPIG targeted value (0 when disabled).
    pub epig: f64,
    /// Penalized score actually maximized.
    pub score: f64,
    /// Selection probability under the declared policy (1.0
    /// deterministic argmax; logged for bias correction).
    pub selection_probability: f64,
    /// Feasible candidates considered (denominator).
    pub feasible: usize,
    /// Canonical-key row classes among feasible candidates
    /// (equals `feasible` when compression is off).
    pub classes: usize,
    /// Classes actually scored (equals `classes` without EPIG
    /// screening; the argmax is exact either way when EPIG is
    /// disabled, and exact within the screened top-k otherwise).
    pub evaluated: usize,
}

/// Atoms referenced by some hypothesis term. Only these atoms'
/// first-wins loads can move a likelihood row beyond the total
/// load, so they are exactly what the canonical merge key must
/// carry (see module doc point 4).
fn referenced_atoms(hyps: &[ProgramHypothesis]) -> Vec<bool> {
    let mut max_atom = 0usize;
    for h in hyps {
        for t in &h.terms {
            max_atom = max_atom.max(t.a).max(t.b.unwrap_or(0));
        }
    }
    let mut referenced = vec![false; max_atom + 1];
    for h in hyps {
        for t in &h.terms {
            referenced[t.a] = true;
            if let Some(b) = t.b {
                referenced[b] = true;
            }
        }
    }
    referenced
}

fn is_referenced(referenced: &[bool], atom: usize) -> bool {
    atom < referenced.len() && referenced[atom]
}

/// Canonical-key equality: same cost bits, same shortcut-risk
/// bits, same total-load bits (summed in feature order, exactly
/// as `program_load` sums it), and the same first-wins load for
/// every referenced atom (zero normalized: absent, `0.0` and
/// `-0.0` first entries all read as `feature() == 0.0`).
/// Equal keys imply bit-identical likelihood rows under every
/// hypothesis and identical penalized scores; the converse is
/// false (saturation, summation-order bits), so this merges a
/// subset of row-identical pairs and never a near-identical
/// pair. Duplicate entries are first-wins, so
/// `[(0, 0.5), (0, 0.9)]` and `[(0, 0.9), (0, 0.5)]` do NOT
/// merge -- their rows genuinely differ.
fn canonical_eq(a: &KernelCandidate, b: &KernelCandidate, referenced: &[bool]) -> bool {
    if a.cost.to_bits() != b.cost.to_bits()
        || a.shortcut_risk.to_bits() != b.shortcut_risk.to_bits()
        || a.total_load().to_bits() != b.total_load().to_bits()
    {
        return false;
    }
    // Compare first-wins referenced loads from both sides, so an
    // atom present on only one side is still checked against the
    // other side's absent (0.0) reading.
    for (x, y) in [(a, b), (b, a)] {
        for (idx, (atom, _)) in x.features.iter().enumerate() {
            if !is_referenced(referenced, *atom)
                || x.features[..idx].iter().any(|(earlier, _)| earlier == atom)
            {
                continue;
            }
            let (vx, vy) = (x.feature(*atom), y.feature(*atom));
            if !(vx == 0.0 && vy == 0.0) && vx.to_bits() != vy.to_bits() {
                return false;
            }
        }
    }
    true
}

/// 64-bit canonical-key hash (splitmix-style mixing; the
/// referenced first-wins part is summed order-insensitively).
/// Collisions are resolved by exact `canonical_eq`, so hashing
/// never changes the argmax; it only avoids allocating a key
/// vector per candidate when scanning huge pools. Equal keys
/// always hash equal: cost/risk/total bits are in the key, and
/// the summed part ranges over exactly the nonzero first-wins
/// referenced loads `canonical_eq` compares.
fn canonical_hash(c: &KernelCandidate, referenced: &[bool]) -> u64 {
    fn mix(mut x: u64) -> u64 {
        x ^= x >> 30;
        x = x.wrapping_mul(0xBF58476D1CE4E5B9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94D049BB133111EB);
        x ^ (x >> 31)
    }
    let mut h = mix(c.cost.to_bits()
        ^ c.shortcut_risk.to_bits().rotate_left(32)
        ^ c.total_load().to_bits().rotate_left(17));
    // First-wins tracking without allocation on the common path
    // (distinct referenced atoms are bounded by the grammar);
    // overflow only for hypothesis sets referencing >64 atoms.
    let mut seen = [0usize; 64];
    let mut seen_len = 0usize;
    let mut overflow: Vec<usize> = Vec::new();
    for (atom, v) in &c.features {
        if !is_referenced(referenced, *atom)
            || seen[..seen_len].contains(atom)
            || overflow.contains(atom)
        {
            continue;
        }
        if seen_len < seen.len() {
            seen[seen_len] = *atom;
            seen_len += 1;
        } else {
            overflow.push(*atom);
        }
        if *v != 0.0 {
            h = h.wrapping_add(mix(
                v.to_bits() ^ (*atom as u64).wrapping_mul(0x9E3779B97F4A7C15)
            ));
        }
    }
    h
}

fn validate_candidate(c: &KernelCandidate) -> Result<(), SelectError> {
    if !c.cost.is_finite()
        || !c.shortcut_risk.is_finite()
        || c.features.iter().any(|(_, v)| !v.is_finite() || *v < 0.0)
    {
        return Err(SelectError::BadLikelihood);
    }
    Ok(())
}

/// Representative indices of feasible canonical-key classes:
/// the feasible lowest-id candidate per class (or every
/// feasible candidate when compression is off). Twin-scoped
/// classes keep the two feasible lowest ids, because a twin
/// pair may consist of two same-class candidates and merging
/// to one representative would delete that pair -- possibly
/// the only feasible pair. Returns
/// `(representatives, feasible_count, class_count)`; class
/// count equals feasible count when compression is off.
fn representatives(
    candidates: &[KernelCandidate],
    used: &HashSet<u64>,
    compress: bool,
    twin_scoped: bool,
    referenced: &[bool],
) -> Result<(Vec<usize>, usize, usize), SelectError> {
    let mut feasible = 0usize;
    let mut reps: Vec<usize> = Vec::new();
    // Per class, the positions in `reps` holding its kept
    // representative(s): one, or two when twin-scoped.
    let mut class_reps: Vec<Vec<usize>> = Vec::new();
    let mut by_key: HashMap<(u64, u64), Vec<usize>> = HashMap::new();
    let keep = if twin_scoped { 2 } else { 1 };
    for (i, c) in candidates.iter().enumerate() {
        validate_candidate(c)?;
        if used.contains(&c.seed) {
            continue;
        }
        feasible += 1;
        if !compress {
            reps.push(i);
            continue;
        }
        let key = (
            canonical_hash(c, referenced),
            if twin_scoped { c.twin_group } else { 0 },
        );
        let slots = by_key.entry(key).or_default();
        let mut matched = None;
        for &class in slots.iter() {
            if canonical_eq(c, &candidates[reps[class_reps[class][0]]], referenced) {
                matched = Some(class);
                break;
            }
        }
        match matched {
            None => {
                slots.push(class_reps.len());
                class_reps.push(vec![reps.len()]);
                reps.push(i);
            }
            Some(class) => {
                let positions = &mut class_reps[class];
                if positions.len() < keep {
                    positions.push(reps.len());
                    reps.push(i);
                } else {
                    // Keep the `keep` lowest ids: evict the
                    // current highest-id representative if this
                    // candidate beats it.
                    let worst = *positions
                        .iter()
                        .max_by_key(|&&pos| candidates[reps[pos]].id)
                        .expect("class has a representative");
                    if c.id < candidates[reps[worst]].id {
                        reps[worst] = i;
                    }
                }
            }
        }
    }
    let classes = if compress { class_reps.len() } else { feasible };
    Ok((reps, feasible, classes))
}

/// Pick the feasible candidate maximizing
/// `EIG + epig_weight * EPIG - lambda*cost - mu*shortcut_risk`,
/// deterministic tie-break by candidate id. With EPIG disabled
/// the result is the exact argmax over the whole pool, computed
/// over equivalence classes only.
pub fn select_kernel(
    post: &KernelPosterior,
    hyps: &[ProgramHypothesis],
    candidates: &[KernelCandidate],
    used_seeds: &[u64],
    reference: &[KernelCandidate],
    cfg: &KernelConfig,
) -> Result<KernelSelection, SelectError> {
    if hyps.len() != post.log_w.len() {
        return Err(SelectError::BadLikelihood);
    }
    let used: HashSet<u64> = used_seeds.iter().cloned().collect();
    let referenced = referenced_atoms(hyps);
    let (reps, feasible, classes) =
        representatives(candidates, &used, cfg.compress, false, &referenced)?;
    if reps.is_empty() {
        return Err(SelectError::NoFeasibleCandidate);
    }
    let penalized = |i: usize, value: f64| {
        value - cfg.lambda_cost * candidates[i].cost - cfg.mu_shortcut * candidates[i].shortcut_risk
    };
    // Score every class by EIG (exact argmax when EPIG is off).
    // Posterior weights are computed once for the whole pool,
    // not once per candidate.
    let p = post.probabilities();
    let mut scored: Vec<(usize, f64)> = reps
        .iter()
        .map(|&i| {
            let rows = post.mixed_rows(hyps, &candidates[i]);
            (i, eig_from_rows(&p, &rows))
        })
        .collect();
    let evaluated = scored.len();
    if cfg.epig_weight > 0.0 && !reference.is_empty() {
        scored.sort_by(|a, b| {
            penalized(b.0, b.1)
                .partial_cmp(&penalized(a.0, a.1))
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| candidates[a.0].id.cmp(&candidates[b.0].id))
        });
        scored.truncate(cfg.epig_top_k.max(1));
    }
    let mut best: Option<KernelSelection> = None;
    for (i, eig) in scored {
        let epig = if cfg.epig_weight > 0.0 {
            post.epig(hyps, &candidates[i], reference)
        } else {
            0.0
        };
        let score = penalized(i, eig + cfg.epig_weight * epig);
        let better = match &best {
            None => true,
            Some(b) => {
                score > b.score + 1e-12
                    || ((score - b.score).abs() <= 1e-12
                        && candidates[i].id < candidates[b.candidate_index].id)
            }
        };
        if better {
            best = Some(KernelSelection {
                candidate_index: i,
                eig,
                epig,
                score,
                selection_probability: 1.0,
                feasible,
                classes,
                evaluated,
            });
        }
    }
    Ok(best.expect("non-empty feasible set"))
}

/// A jointly scored twin-pair decision.
#[derive(Clone, Debug)]
pub struct TwinPairSelection {
    /// First candidate index.
    pub first_index: usize,
    /// Second candidate index.
    pub second_index: usize,
    /// Joint information `I(H; Y1, Y2)` in nats.
    pub joint_eig: f64,
    /// Single information of the first candidate.
    pub first_eig: f64,
    /// Single information of the second candidate.
    pub second_eig: f64,
    /// Penalized joint score actually maximized.
    pub score: f64,
    /// Feasible candidates considered (denominator).
    pub feasible: usize,
    /// Twin-scoped canonical-key row classes (equals
    /// `feasible` when compression is off; representatives
    /// kept per class can be two, see `select_twin_pair`).
    pub classes: usize,
    /// Pairs actually scored.
    pub pairs_evaluated: usize,
}

/// Pick the twin pair (same nonzero `twin_group`, two distinct
/// candidates -- same canonical class allowed, since two
/// independent outcomes from identical rows still jointly
/// inform) maximizing penalized joint information, tie-break
/// by the pair's sorted ids. Exact over twin-scoped classes:
/// keeping two lowest-id representatives per class preserves
/// every same-class pair's score and tie-break standing.
pub fn select_twin_pair(
    post: &KernelPosterior,
    hyps: &[ProgramHypothesis],
    candidates: &[KernelCandidate],
    used_seeds: &[u64],
    cfg: &KernelConfig,
) -> Result<TwinPairSelection, SelectError> {
    if hyps.len() != post.log_w.len() {
        return Err(SelectError::BadLikelihood);
    }
    let used: HashSet<u64> = used_seeds.iter().cloned().collect();
    let referenced = referenced_atoms(hyps);
    let (reps, feasible, classes) =
        representatives(candidates, &used, cfg.compress, true, &referenced)?;
    // Rows are computed once per class, not once per pair:
    // pair scoring is then pure arithmetic over cached rows.
    let p = post.probabilities();
    let rep_rows: Vec<Vec<[f64; OUTCOMES]>> = reps
        .iter()
        .map(|&i| post.mixed_rows(hyps, &candidates[i]))
        .collect();
    let rep_eig: Vec<f64> = rep_rows.iter().map(|r| eig_from_rows(&p, r)).collect();
    let mut best: Option<TwinPairSelection> = None;
    let mut pairs_evaluated = 0usize;
    for a in 0..reps.len() {
        for b in (a + 1)..reps.len() {
            let (i, j) = (reps[a], reps[b]);
            if candidates[i].twin_group == 0 || candidates[i].twin_group != candidates[j].twin_group
            {
                continue;
            }
            pairs_evaluated += 1;
            let joint = joint_from_rows(&p, &rep_rows[a], &rep_rows[b]);
            let score = joint
                - cfg.lambda_cost * (candidates[i].cost + candidates[j].cost)
                - cfg.mu_shortcut * (candidates[i].shortcut_risk + candidates[j].shortcut_risk);
            let pair_ids = (
                candidates[i].id.min(candidates[j].id),
                candidates[i].id.max(candidates[j].id),
            );
            let better = match &best {
                None => true,
                Some(s) => {
                    let best_ids = (
                        candidates[s.first_index]
                            .id
                            .min(candidates[s.second_index].id),
                        candidates[s.first_index]
                            .id
                            .max(candidates[s.second_index].id),
                    );
                    score > s.score + 1e-12
                        || ((score - s.score).abs() <= 1e-12 && pair_ids < best_ids)
                }
            };
            if better {
                best = Some(TwinPairSelection {
                    first_index: i,
                    second_index: j,
                    joint_eig: joint,
                    first_eig: rep_eig[a],
                    second_eig: rep_eig[b],
                    score,
                    feasible,
                    classes,
                    pairs_evaluated: 0,
                });
            }
        }
    }
    let mut sel = best.ok_or(SelectError::NoFeasibleCandidate)?;
    sel.pairs_evaluated = pairs_evaluated;
    Ok(sel)
}

/// Gated entry point: same separation contract as v1/v2.
/// Headline and locked confirmation are rejected
/// unconditionally; diagnostic selection requires kill-gate
/// evidence passing every clause and a positive `Unknown`
/// prior. Optional, never mandatory.
#[allow(clippy::too_many_arguments)]
pub fn select_kernel_for_purpose(
    post: &KernelPosterior,
    hyps: &[ProgramHypothesis],
    candidates: &[KernelCandidate],
    used_seeds: &[u64],
    reference: &[KernelCandidate],
    cfg: &KernelConfig,
    purpose: SelectionPurpose,
    evidence: Option<&KillGateEvidence>,
) -> Result<KernelSelection, SelectError> {
    if purpose != SelectionPurpose::DiagnosticDiscovery {
        return Err(SelectError::ForbiddenPurpose);
    }
    let unknown_p: f64 = hyps
        .iter()
        .zip(post.probabilities())
        .filter(|(h, _)| h.flat)
        .map(|(_, p)| p)
        .sum();
    if unknown_p <= 0.0 {
        return Err(SelectError::SelectorKilled);
    }
    match evidence {
        Some(e) if e.enabled() => select_kernel(post, hyps, candidates, used_seeds, reference, cfg),
        _ => Err(SelectError::SelectorKilled),
    }
}

/// Standard atom set spanning the current and planned branches.
/// Order is stable: indices are part of candidate encodings.
pub fn standard_atoms() -> Vec<&'static str> {
    vec![
        "language",
        "noise",
        "symbol_binding",
        "spatial",
        "symmetry",
        "depth3d",
        "rotation3d",
        "nesting",
        "memory",
        "relation",
    ]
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

/// Simulation candidate pool over the standard atoms: single
/// loads, pair loads, generic loads, and twin families
/// (neither / i-only / j-only / both) for every atom pair.
pub fn sim_candidates() -> Vec<KernelCandidate> {
    let atoms = standard_atoms();
    let n = atoms.len();
    let mut out = Vec::new();
    let mut id = 0u64;
    let mut push =
        |out: &mut Vec<KernelCandidate>, features: Vec<(usize, f64)>, twin_group: u64| {
            out.push(KernelCandidate {
                id,
                branch: "sim".into(),
                features,
                twin_group,
                cost: 0.0,
                shortcut_risk: 0.0,
                seed: 20_000 + id,
            });
            id += 1;
        };
    for i in 0..n {
        for load in [0.45, 0.85, 1.25] {
            push(&mut out, vec![(i, load)], 0);
        }
    }
    for load in [0.25, 0.55] {
        push(&mut out, (0..n).map(|i| (i, load)).collect(), 0);
    }
    let mut group = 1u64;
    for i in 0..n {
        for j in (i + 1)..n {
            push(&mut out, vec![], group);
            push(&mut out, vec![(i, 0.85)], group);
            push(&mut out, vec![(j, 0.85)], group);
            push(&mut out, vec![(i, 0.85), (j, 0.85)], group);
            group += 1;
        }
    }
    out
}

/// True outcome row in simulation. `misspecified` uses a
/// different strict law and a rotated profile, so the selector's
/// model is wrong in a stated way.
fn true_row(truth: &ProgramHypothesis, c: &KernelCandidate, misspecified: bool) -> [f64; OUTCOMES] {
    if !misspecified {
        return likelihood_row(truth, c);
    }
    let load = program_load(truth, c);
    let strict = (-1.35 * load).exp().min(0.97);
    let profile = [0.30, 0.15, 0.35, 0.05, 0.15];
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

/// Per-strategy composite-simulation outcome with denominators.
#[derive(Clone, Debug)]
pub struct KernelSimResult {
    /// Strategy name.
    pub strategy: &'static str,
    /// Trials run.
    pub trials: usize,
    /// Trials locating the exact truth (argmax = truth,
    /// posterior >= 0.5) within budget.
    pub located_exact: usize,
    /// Trials locating truth-or-a-component (generous to
    /// single-trait strategies that cannot name a composite).
    pub located_component: usize,
    /// Mean probes to locate exact truth, capped at budget.
    pub mean_probes_capped: f64,
    /// Mean held-out predictive log-loss after the budget, on a
    /// fixed reference pool the strategies never selected from.
    pub heldout_log_loss: f64,
}

/// Compare fixed rotation, single-only grammar (v2-style
/// hypothesis space), full grammar greedy, and full grammar with
/// twin-pair steps, on identical pools and budgets. Truths are
/// three composites, one single, and no-weakness. Deterministic
/// given `seed`.
pub fn simulate_composite(
    trials_per_type: usize,
    budget: usize,
    seed: u64,
    misspecified: bool,
) -> Vec<KernelSimResult> {
    let atoms = standard_atoms();
    let hyps = grammar_hypotheses(&atoms);
    // Single-only ablation: base + singles + unknown (no pairs).
    let single_hyps: Vec<ProgramHypothesis> = hyps
        .iter()
        .filter(|h| h.terms.iter().all(|t| t.b.is_none()))
        .cloned()
        .collect();
    let cands = sim_candidates();
    // Held-out reference: pair loads at an unseen level.
    let reference: Vec<KernelCandidate> = {
        let mut v = Vec::new();
        let mut id = 900_000u64;
        for i in 0..atoms.len() {
            for j in (i + 1)..atoms.len() {
                v.push(KernelCandidate {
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
        v
    };
    let base = [0.30, 0.10, 0.20, 0.20, 0.05, 0.15];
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
    // Component labels per truth, for the generous criterion.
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
    let strategies = [
        "fixed_rotation",
        "single_only_greedy",
        "grammar_greedy",
        "grammar_twin_pairs",
    ];
    let mut located_exact = [0usize; 4];
    let mut located_component = [0usize; 4];
    let mut probes_sum = [0usize; 4];
    let mut heldout_sum = [0.0f64; 4];
    let mut trials = 0usize;
    for (ti, &truth) in truths.iter().enumerate() {
        for t in 0..trials_per_type {
            trials += 1;
            for s in 0..strategies.len() {
                let mut rng = Rng(seed ^ ((ti as u64) << 32) ^ (t as u64) ^ 0x9E3779B9);
                let (post_hyps, prior) = if s == 1 {
                    (&single_hyps, mdl_prior(&single_hyps, DEFAULT_MDL_LAMBDA))
                } else {
                    (&hyps, mdl_prior(&hyps, DEFAULT_MDL_LAMBDA))
                };
                let mut post = KernelPosterior::new(&prior, DEFAULT_GAMMA, DEFAULT_EPSILON, base)
                    .expect("prior");
                let truth_label = &hyps[truth].label;
                let mut found_at = budget;
                let mut probes = 0usize;
                let mut fixed_cursor = 0usize;
                while probes < budget {
                    let p = post.probabilities();
                    let a = post.argmax();
                    if probes > 0 && &post_hyps[a].label == truth_label && p[a] >= 0.5 {
                        found_at = probes;
                        break;
                    }
                    let chosen: Vec<usize> = match s {
                        0 => {
                            let ci = fixed_cursor % cands.len();
                            fixed_cursor += 1;
                            vec![ci]
                        }
                        1 | 2 => vec![
                            select_kernel(
                                &post,
                                post_hyps,
                                &cands,
                                &[],
                                &[],
                                &KernelConfig::default(),
                            )
                            .expect("feasible")
                            .candidate_index,
                        ],
                        _ => {
                            if probes + 1 < budget {
                                let pair = select_twin_pair(
                                    &post,
                                    post_hyps,
                                    &cands,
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
                                        &cands,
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
                        if probes >= budget {
                            break;
                        }
                        let cand = &cands[ci];
                        let row = true_row(&hyps[truth], cand, misspecified);
                        let outcome = rng.sample(&row);
                        post.update(post_hyps, cand, outcome).expect("update");
                        probes += 1;
                    }
                }
                let p = post.probabilities();
                let a = post.argmax();
                let exact_now = &post_hyps[a].label == truth_label && p[a] >= 0.5;
                if found_at < budget || exact_now {
                    located_exact[s] += 1;
                    if found_at == budget && exact_now {
                        found_at = budget;
                    }
                }
                if components[ti].contains(&post_hyps[a].label) && p[a] >= 0.5 {
                    located_component[s] += 1;
                }
                probes_sum[s] += found_at;
                // Held-out predictive log-loss (expected, over the
                // true row, so no extra sampling noise).
                let mut ll = 0.0;
                for r in &reference {
                    let pred = post.predictive(post_hyps, r);
                    let trow = true_row(&hyps[truth], r, misspecified);
                    for o in 0..OUTCOMES {
                        ll -= trow[o] * pred[o].max(1e-12).ln();
                    }
                }
                heldout_sum[s] += ll / reference.len() as f64;
            }
        }
    }
    strategies
        .iter()
        .enumerate()
        .map(|(s, name)| KernelSimResult {
            strategy: name,
            trials,
            located_exact: located_exact[s],
            located_component: located_component[s],
            mean_probes_capped: probes_sum[s] as f64 / trials as f64,
            heldout_log_loss: heldout_sum[s] / trials as f64,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cand(id: u64, features: Vec<(usize, f64)>, twin_group: u64) -> KernelCandidate {
        KernelCandidate {
            id,
            branch: "sim".into(),
            features,
            twin_group,
            cost: 0.0,
            shortcut_risk: 0.0,
            seed: 30_000 + id,
        }
    }

    #[test]
    fn grammar_count_and_mdl_prior() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        // 4 base/unknown + 10 singles + 45 pairs.
        assert_eq!(hyps.len(), 59);
        assert!(hyps.last().unwrap().flat);
        let prior = mdl_prior(&hyps, DEFAULT_MDL_LAMBDA);
        let single = hyps
            .iter()
            .position(|h| h.label == "weakness:language")
            .unwrap();
        let pair = hyps
            .iter()
            .position(|h| h.label == "weakness:language+noise")
            .unwrap();
        assert!(prior[pair] < prior[single]);
        assert_eq!(prior[hyps.len() - 1], 1.0);
    }

    #[test]
    fn composite_engages_only_when_both_loads_present() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let pair = hyps
            .iter()
            .find(|h| h.label == "weakness:depth3d+rotation3d")
            .unwrap();
        let both = cand(1, vec![(5, 0.85), (6, 0.85)], 0);
        let depth_only = cand(2, vec![(5, 0.85)], 0);
        let neither = cand(3, vec![], 0);
        let (rb, rd, rn) = (
            likelihood_row(pair, &both),
            likelihood_row(pair, &depth_only),
            likelihood_row(pair, &neither),
        );
        assert!(rb[0] < rd[0] * 0.6, "both loads collapse strict");
        assert!(rd[0] > 0.6, "one load alone barely engages");
        assert!(rn[0] > rd[0]);
        assert!(rb[4] > rn[4] * 2.0, "pattern-match mass engages");
        for row in [rb, rd, rn] {
            assert!((row.iter().sum::<f64>() - 1.0).abs() < 1e-9);
        }
    }

    #[test]
    fn compression_preserves_exact_argmax() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let prior = mdl_prior(&hyps, DEFAULT_MDL_LAMBDA);
        let post = KernelPosterior::new(
            &prior,
            DEFAULT_GAMMA,
            DEFAULT_EPSILON,
            [0.3, 0.1, 0.2, 0.2, 0.05, 0.15],
        )
        .unwrap();
        // Pool with heavy seed duplication of a few signatures.
        let mut pool = Vec::new();
        let mut rng = Rng(0xBEEF);
        for i in 0..5_000u64 {
            let sig = (rng.next_f64() * 24.0) as usize;
            let features = vec![(sig % 10, 0.45 + 0.4 * (sig / 10) as f64)];
            let mut c = cand(i, features, 0);
            c.seed = 100_000 + i;
            pool.push(c);
        }
        let compressed =
            select_kernel(&post, &hyps, &pool, &[], &[], &KernelConfig::default()).unwrap();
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
        .unwrap();
        assert_eq!(compressed.feasible, 5_000);
        assert!(compressed.classes <= 24, "classes {}", compressed.classes);
        assert_eq!(raw.evaluated, 5_000);
        assert_eq!(
            pool[compressed.candidate_index].id, pool[raw.candidate_index].id,
            "exact same argmax, tie-break included"
        );
        assert!((compressed.score - raw.score).abs() < 1e-12);
    }

    #[test]
    fn twin_pair_joint_information_beats_singles() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let prior = mdl_prior(&hyps, DEFAULT_MDL_LAMBDA);
        let post = KernelPosterior::new(
            &prior,
            DEFAULT_GAMMA,
            DEFAULT_EPSILON,
            [0.3, 0.1, 0.2, 0.2, 0.05, 0.15],
        )
        .unwrap();
        let cands = sim_candidates();
        let pair = select_twin_pair(&post, &hyps, &cands, &[], &KernelConfig::default()).unwrap();
        assert!(pair.joint_eig > pair.first_eig);
        assert!(pair.joint_eig > pair.second_eig);
        assert!(pair.pairs_evaluated > 0);
        assert_eq!(
            cands[pair.first_index].twin_group,
            cands[pair.second_index].twin_group
        );
        assert_ne!(cands[pair.first_index].twin_group, 0);
    }

    #[test]
    fn epig_rerank_is_finite_and_bounded() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let prior = mdl_prior(&hyps, DEFAULT_MDL_LAMBDA);
        let post = KernelPosterior::new(
            &prior,
            DEFAULT_GAMMA,
            DEFAULT_EPSILON,
            [0.3, 0.1, 0.2, 0.2, 0.05, 0.15],
        )
        .unwrap();
        let cands = sim_candidates();
        let reference: Vec<KernelCandidate> = cands.iter().take(12).cloned().collect();
        let sel = select_kernel(
            &post,
            &hyps,
            &cands,
            &[],
            &reference,
            &KernelConfig {
                epig_weight: 1.0,
                epig_top_k: 8,
                ..KernelConfig::default()
            },
        )
        .unwrap();
        assert!(sel.epig.is_finite() && sel.epig >= 0.0);
        // MI between two 6-outcome variables is at most ln 6.
        assert!(sel.epig <= (OUTCOMES as f64).ln() + 1e-9);
        assert!(sel.eig <= (OUTCOMES as f64).ln() + 1e-9);
    }

    #[test]
    fn gated_entry_rejects_headline_and_killed_evidence() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let prior = mdl_prior(&hyps, DEFAULT_MDL_LAMBDA);
        let post = KernelPosterior::new(
            &prior,
            DEFAULT_GAMMA,
            DEFAULT_EPSILON,
            [0.3, 0.1, 0.2, 0.2, 0.05, 0.15],
        )
        .unwrap();
        let cands = sim_candidates();
        let cfg = KernelConfig::default();
        assert_eq!(
            select_kernel_for_purpose(
                &post,
                &hyps,
                &cands,
                &[],
                &[],
                &cfg,
                SelectionPurpose::Headline,
                None
            )
            .unwrap_err(),
            SelectError::ForbiddenPurpose
        );
        assert_eq!(
            select_kernel_for_purpose(
                &post,
                &hyps,
                &cands,
                &[],
                &[],
                &cfg,
                SelectionPurpose::DiagnosticDiscovery,
                None
            )
            .unwrap_err(),
            SelectError::SelectorKilled
        );
    }

    fn posterior_for(hyps: &[ProgramHypothesis]) -> KernelPosterior {
        KernelPosterior::new(
            &mdl_prior(hyps, DEFAULT_MDL_LAMBDA),
            DEFAULT_GAMMA,
            DEFAULT_EPSILON,
            [0.3, 0.1, 0.2, 0.2, 0.05, 0.15],
        )
        .unwrap()
    }

    fn classes_of(
        post: &KernelPosterior,
        hyps: &[ProgramHypothesis],
        pool: &[KernelCandidate],
    ) -> (usize, u64) {
        let sel = select_kernel(post, hyps, pool, &[], &[], &KernelConfig::default()).unwrap();
        (sel.classes, pool[sel.candidate_index].id)
    }

    #[test]
    fn grammar_44_atoms_is_994_hypotheses() {
        let names: Vec<String> = (0..44).map(|i| format!("atom{i}")).collect();
        let refs: Vec<&str> = names.iter().map(|n| n.as_str()).collect();
        // 4 base/unknown + 44 singles + 946 pairs.
        assert_eq!(grammar_hypotheses(&refs).len(), 994);
        const _: () = assert!(MAX_KERNEL_HYPOTHESES >= 994);
    }

    #[test]
    fn row_merge_merges_row_identical_witnesses() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let post = posterior_for(&hyps);
        // Each pair: different feature signatures, bit-identical
        // rows over all 59 hypotheses, one canonical class, and
        // the feasible lowest id is the representative.
        #[allow(clippy::type_complexity)]
        let witnesses: Vec<(Vec<(usize, f64)>, Vec<(usize, f64)>)> = vec![
            // Undistinguished-atom swap: no term references 100/101.
            (vec![(100, 1.0)], vec![(101, 1.0)]),
            // Split load across undistinguished atoms.
            (vec![(100, 0.5), (101, 0.5)], vec![(102, 1.0)]),
            // Later duplicate entry enters only through the total.
            (vec![(0, 0.5), (0, 0.9)], vec![(0, 0.5), (100, 0.9)]),
            // Zero first entry wins over a later duplicate.
            (vec![(0, 0.0), (0, 0.9)], vec![(100, 0.9)]),
            // Zero entry on a referenced atom reads as absent.
            (vec![(0, 0.5)], vec![(0, 0.5), (3, 0.0)]),
        ];
        for (fa, fb) in witnesses {
            let pool = vec![cand(9, fa, 0), cand(4, fb, 0)];
            for h in &hyps {
                assert_eq!(
                    likelihood_row(h, &pool[0]).map(f64::to_bits),
                    likelihood_row(h, &pool[1]).map(f64::to_bits),
                    "witness rows must be bit-identical"
                );
            }
            assert_eq!(classes_of(&post, &hyps, &pool), (1, 4));
        }
    }

    #[test]
    fn row_merge_refutations_do_not_merge() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let post = posterior_for(&hyps);
        // Near-identical rows (1e-9 load apart) must NOT merge.
        let pool = vec![
            cand(1, vec![(0, 1.0)], 0),
            cand(2, vec![(0, 1.0 + 1e-9)], 0),
        ];
        assert_eq!(classes_of(&post, &hyps, &pool).0, 2);
        // Permuted in-grammar atoms: ordered rows differ, no merge
        // (EIG equality under a symmetric posterior is not row
        // equality and would break under an asymmetric one).
        let pool = vec![cand(1, vec![(0, 1.0)], 0), cand(2, vec![(1, 1.0)], 0)];
        assert_eq!(classes_of(&post, &hyps, &pool).0, 2);
        // Duplicate-atom order: first-wins makes the rows genuinely
        // differ, so no merge. (The previous multiset signature
        // compression merged this pair inexactly.)
        let pool = vec![
            cand(1, vec![(0, 0.5), (0, 0.9)], 0),
            cand(2, vec![(0, 0.9), (0, 0.5)], 0),
        ];
        assert_eq!(classes_of(&post, &hyps, &pool).0, 2);
        assert!(
            hyps.iter()
                .any(|h| likelihood_row(h, &pool[0]) != likelihood_row(h, &pool[1])),
            "duplicate-order rows must actually differ"
        );
        // Saturation: rows bit-identical but canonical keys differ
        // (total-load bits), so no merge -- the key is sufficient,
        // not necessary, and exactness is kept either way.
        let pool = vec![
            cand(1, vec![(100, 10_000.0)], 0),
            cand(2, vec![(101, 20_000.0)], 0),
        ];
        for h in &hyps {
            assert_eq!(
                likelihood_row(h, &pool[0]).map(f64::to_bits),
                likelihood_row(h, &pool[1]).map(f64::to_bits)
            );
        }
        assert_eq!(classes_of(&post, &hyps, &pool).0, 2);
        // Permuted features whose total-load summation bits differ
        // do not merge (floating summation order is part of the
        // row computation, so bit-exactness requires the bits).
        let pool = vec![
            cand(1, vec![(100, 1e16), (101, 1.0), (102, 1.0)], 0),
            cand(2, vec![(101, 1.0), (102, 1.0), (100, 1e16)], 0),
        ];
        assert_ne!(
            pool[0].total_load().to_bits(),
            pool[1].total_load().to_bits()
        );
        assert_eq!(classes_of(&post, &hyps, &pool).0, 2);
        // Identical rows, different cost: must NOT merge, and the
        // cheap higher-id candidate must win under a cost penalty
        // (merging to the lowest id would crown the expensive one).
        let mut expensive = cand(1, vec![(100, 1.0)], 0);
        expensive.cost = 1.0;
        let cheap = cand(2, vec![(101, 1.0)], 0);
        let pool = vec![expensive, cheap];
        let cfg = KernelConfig {
            lambda_cost: 0.5,
            ..KernelConfig::default()
        };
        let sel = select_kernel(&post, &hyps, &pool, &[], &[], &cfg).unwrap();
        assert_eq!(sel.classes, 2);
        assert_eq!(pool[sel.candidate_index].id, 2);
        // Identical rows, different shortcut risk: same refutation
        // on the risk penalty.
        let mut risky = cand(1, vec![(100, 1.0)], 0);
        risky.shortcut_risk = 1.0;
        let safe = cand(2, vec![(101, 1.0)], 0);
        let pool = vec![risky, safe];
        let cfg = KernelConfig {
            mu_shortcut: 0.5,
            ..KernelConfig::default()
        };
        let sel = select_kernel(&post, &hyps, &pool, &[], &[], &cfg).unwrap();
        assert_eq!(sel.classes, 2);
        assert_eq!(pool[sel.candidate_index].id, 2);
    }

    #[test]
    fn row_merge_tie_break_and_used_seed() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let post = posterior_for(&hyps);
        // One canonical class, ids out of pool order.
        let pool = vec![
            cand(9, vec![(100, 1.0)], 0),
            cand(4, vec![(101, 1.0)], 0),
            cand(7, vec![(102, 0.5), (103, 0.5)], 0),
        ];
        let cfg = KernelConfig::default();
        let sel = select_kernel(&post, &hyps, &pool, &[], &[], &cfg).unwrap();
        assert_eq!((sel.classes, pool[sel.candidate_index].id), (1, 4));
        // Winner's seed used: selection moves to the feasible
        // lowest id, exactly as uncompressed selection does.
        let used = [pool[1].seed];
        let sel = select_kernel(&post, &hyps, &pool, &used, &[], &cfg).unwrap();
        let raw = select_kernel(
            &post,
            &hyps,
            &pool,
            &used,
            &[],
            &KernelConfig {
                compress: false,
                ..cfg
            },
        )
        .unwrap();
        assert_eq!(pool[sel.candidate_index].id, 7);
        assert_eq!(pool[raw.candidate_index].id, 7);
        // Every seed used: no feasible candidate, merged or not.
        let all_used: Vec<u64> = pool.iter().map(|c| c.seed).collect();
        assert_eq!(
            select_kernel(&post, &hyps, &pool, &all_used, &[], &cfg).unwrap_err(),
            SelectError::NoFeasibleCandidate
        );
    }

    fn random_pool(
        rng: &mut Rng,
        size: usize,
        n_atoms: usize,
        twin_groups: u64,
    ) -> Vec<KernelCandidate> {
        let loads = [0.0, 0.25, 0.45, 0.85, 1.0, 1.25];
        let pick =
            |rng: &mut Rng, xs: &[f64]| xs[(rng.next_f64() * xs.len() as f64) as usize % xs.len()];
        let mut pool = Vec::new();
        for i in 0..size {
            let kind = (rng.next_f64() * 6.0) as usize;
            let a = (rng.next_f64() * n_atoms as f64) as usize % n_atoms;
            let load = pick(rng, &loads);
            let features = match kind {
                0 => vec![(a, load)],
                // Undistinguished atoms: mergeable across ids.
                1 => vec![(100 + (rng.next_f64() * 8.0) as usize, load)],
                2 => vec![
                    (a, load),
                    (100 + (rng.next_f64() * 8.0) as usize, pick(rng, &loads)),
                ],
                // Duplicate atom entries (first-wins).
                3 => vec![(a, load), (a, pick(rng, &loads))],
                // Split undistinguished load.
                4 => vec![(100, load / 2.0), (101, load / 2.0)],
                _ => vec![(a, load), ((a + 1) % n_atoms, pick(rng, &loads))],
            };
            // Ids permuted against pool order (37 coprime to the
            // pool sizes used here) so tie-breaks are exercised.
            let mut c = cand((i * 37 % size) as u64, features, 0);
            c.seed = 500_000 + i as u64;
            c.cost = pick(rng, &[0.0, 0.1, 0.5, 1.0]);
            c.shortcut_risk = pick(rng, &[0.0, 0.2, 0.7]);
            if twin_groups > 0 {
                c.twin_group = 1 + (i as u64 % twin_groups);
            }
            pool.push(c);
        }
        pool
    }

    #[test]
    fn row_merge_exact_vs_uncompressed_randomized() {
        // 10 atoms / 59 hypotheses, penalties on, some seeds used.
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let post = posterior_for(&hyps);
        let cfg = KernelConfig {
            lambda_cost: 0.3,
            mu_shortcut: 0.7,
            ..KernelConfig::default()
        };
        let raw_cfg = KernelConfig {
            compress: false,
            ..cfg
        };
        let mut rng = Rng(0xB0B5);
        let mut merged_trials = 0usize;
        for _ in 0..200 {
            let pool = random_pool(&mut rng, 120, 10, 0);
            let used: Vec<u64> = pool.iter().step_by(17).map(|c| c.seed).collect();
            let merged = select_kernel(&post, &hyps, &pool, &used, &[], &cfg).unwrap();
            let raw = select_kernel(&post, &hyps, &pool, &used, &[], &raw_cfg).unwrap();
            assert_eq!(
                pool[merged.candidate_index].id,
                pool[raw.candidate_index].id
            );
            assert!((merged.score - raw.score).abs() < 1e-12);
            assert_eq!(merged.feasible, raw.feasible);
            assert!(merged.classes <= merged.feasible);
            if merged.classes < merged.feasible {
                merged_trials += 1;
            }
        }
        assert!(
            merged_trials > 100,
            "merging must actually engage: {merged_trials}/200"
        );
        // 44 atoms / 994 hypotheses.
        let names: Vec<String> = (0..44).map(|i| format!("atom{i}")).collect();
        let refs: Vec<&str> = names.iter().map(|n| n.as_str()).collect();
        let hyps44 = grammar_hypotheses(&refs);
        let post44 = posterior_for(&hyps44);
        for _ in 0..20 {
            let pool = random_pool(&mut rng, 80, 44, 0);
            let merged = select_kernel(&post44, &hyps44, &pool, &[], &[], &cfg).unwrap();
            let raw = select_kernel(&post44, &hyps44, &pool, &[], &[], &raw_cfg).unwrap();
            assert_eq!(
                pool[merged.candidate_index].id,
                pool[raw.candidate_index].id
            );
            assert!((merged.score - raw.score).abs() < 1e-12);
        }
        // EPIG re-ranking with top-k covering every class is also
        // exact: identical rows give identical EPIG values.
        let reference: Vec<KernelCandidate> = sim_candidates().into_iter().take(8).collect();
        let epig_cfg = KernelConfig {
            epig_weight: 1.0,
            epig_top_k: 10_000,
            ..cfg
        };
        let epig_raw_cfg = KernelConfig {
            compress: false,
            ..epig_cfg
        };
        for _ in 0..50 {
            let pool = random_pool(&mut rng, 120, 10, 0);
            let merged = select_kernel(&post, &hyps, &pool, &[], &reference, &epig_cfg).unwrap();
            let raw = select_kernel(&post, &hyps, &pool, &[], &reference, &epig_raw_cfg).unwrap();
            assert_eq!(
                pool[merged.candidate_index].id,
                pool[raw.candidate_index].id
            );
            assert!((merged.score - raw.score).abs() < 1e-12);
        }
    }

    #[test]
    fn twin_same_class_pair_not_merged_away() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let post = posterior_for(&hyps);
        let cfg = KernelConfig::default();
        // The only feasible pair is two same-class candidates.
        // One representative per class would delete it entirely.
        let pool = vec![cand(8, vec![(100, 1.0)], 1), cand(3, vec![(101, 1.0)], 1)];
        let sel = select_twin_pair(&post, &hyps, &pool, &[], &cfg).unwrap();
        assert_eq!(sel.classes, 1);
        assert_eq!(sel.pairs_evaluated, 1);
        let mut ids = [pool[sel.first_index].id, pool[sel.second_index].id];
        ids.sort_unstable();
        assert_eq!(ids, [3, 8]);
        // Five same-class members: merged scoring evaluates the
        // single representative pair, uncompressed evaluates all
        // ten, and both return the two lowest ids at equal score.
        let pool: Vec<KernelCandidate> = [50u64, 10, 40, 20, 30]
            .iter()
            .enumerate()
            .map(|(k, &id)| cand(id, vec![(100 + k, 1.0)], 1))
            .collect();
        let merged = select_twin_pair(&post, &hyps, &pool, &[], &cfg).unwrap();
        let raw = select_twin_pair(
            &post,
            &hyps,
            &pool,
            &[],
            &KernelConfig {
                compress: false,
                ..cfg
            },
        )
        .unwrap();
        assert_eq!(merged.classes, 1);
        assert_eq!(merged.pairs_evaluated, 1);
        assert_eq!(raw.pairs_evaluated, 10);
        let mut mids = [pool[merged.first_index].id, pool[merged.second_index].id];
        mids.sort_unstable();
        assert_eq!(mids, [10, 20]);
        assert!((merged.score - raw.score).abs() < 1e-12);
        // Same canonical key in different twin groups must NOT
        // merge: twin scope is part of the class identity.
        let pool = vec![
            cand(1, vec![(100, 1.0)], 1),
            cand(2, vec![(101, 1.0)], 2),
            cand(3, vec![(0, 0.85)], 1),
        ];
        let sel = select_twin_pair(&post, &hyps, &pool, &[], &cfg).unwrap();
        assert_eq!(sel.classes, 3);
        let mut ids = [pool[sel.first_index].id, pool[sel.second_index].id];
        ids.sort_unstable();
        assert_eq!(ids, [1, 3]);
    }

    #[test]
    fn twin_row_merge_exact_vs_uncompressed_randomized() {
        let atoms = standard_atoms();
        let hyps = grammar_hypotheses(&atoms);
        let post = posterior_for(&hyps);
        let cfg = KernelConfig {
            lambda_cost: 0.3,
            mu_shortcut: 0.7,
            ..KernelConfig::default()
        };
        let raw_cfg = KernelConfig {
            compress: false,
            ..cfg
        };
        let mut rng = Rng(0x7A11);
        let mut reduced = 0usize;
        for _ in 0..60 {
            // Twin pools with real duplication: 8 patterns x 6
            // copies, copies differing only along undistinguished
            // atoms, so each twin group holds large canonical
            // classes. (A fully random pool almost never puts 3+
            // same-class members in one group, and keeping two
            // representatives per class then reduces no pairs --
            // measured 0/60 before this construction.)
            let patterns: Vec<Vec<(usize, f64)>> = vec![
                vec![(0, 0.85)],
                vec![(1, 0.85)],
                vec![(100, 1.0)],
                vec![(0, 0.45), (101, 0.4)],
                vec![(2, 1.25)],
                vec![(100, 0.5), (101, 0.5)],
                vec![(3, 0.85), (4, 0.85)],
                vec![],
            ];
            let mut pool = Vec::new();
            for (pi, pattern) in patterns.iter().enumerate() {
                for copy in 0..6usize {
                    let features: Vec<(usize, f64)> = pattern
                        .iter()
                        .map(|(a, v)| {
                            if *a >= 100 {
                                (100 + ((a - 100 + copy) % 8), *v)
                            } else {
                                (*a, *v)
                            }
                        })
                        .collect();
                    let idx = pi * 6 + copy;
                    let mut c = cand((idx * 37 % 48) as u64, features, 1 + (pi as u64 % 4));
                    c.seed = 700_000 + idx as u64;
                    c.cost = (pi % 3) as f64 * 0.1;
                    pool.push(c);
                }
            }
            let _ = rng.next_f64();
            let used: Vec<u64> = pool.iter().step_by(13).map(|c| c.seed).collect();
            let merged = select_twin_pair(&post, &hyps, &pool, &used, &cfg).unwrap();
            let raw = select_twin_pair(&post, &hyps, &pool, &used, &raw_cfg).unwrap();
            let mut mids = [pool[merged.first_index].id, pool[merged.second_index].id];
            let mut rids = [pool[raw.first_index].id, pool[raw.second_index].id];
            mids.sort_unstable();
            rids.sort_unstable();
            assert_eq!(mids, rids);
            assert!((merged.score - raw.score).abs() < 1e-12);
            assert!(merged.pairs_evaluated <= raw.pairs_evaluated);
            if merged.pairs_evaluated < raw.pairs_evaluated {
                reduced += 1;
            }
        }
        assert!(reduced > 30, "pair reduction must engage: {reduced}/60");
    }

    #[test]
    fn simulation_grammar_vs_single_only() {
        for misspecified in [false, true] {
            let results = simulate_composite(20, 16, 0xC0FFEE, misspecified);
            for r in &results {
                eprintln!(
                    "misspecified={misspecified} {} exact {}/{} component {}/{} \
                     mean_probes {:.2} heldout_ll {:.4}",
                    r.strategy,
                    r.located_exact,
                    r.trials,
                    r.located_component,
                    r.trials,
                    r.mean_probes_capped,
                    r.heldout_log_loss
                );
            }
            let single = &results[1];
            let grammar = &results[2];
            // Assertions set from measured runs with margin; see
            // research note for exact counts at larger n.
            assert!(
                grammar.located_exact >= single.located_exact,
                "misspecified={misspecified}: grammar {} vs single {}",
                grammar.located_exact,
                single.located_exact
            );
            assert!(
                grammar.heldout_log_loss <= single.heldout_log_loss + 0.05,
                "misspecified={misspecified}: grammar ll {} vs single {}",
                grammar.heldout_log_loss,
                single.heldout_log_loss
            );
        }
    }
}
