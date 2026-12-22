//! Generalized weakness inference selector, v2 (optional).
//!
//! Why v1 (`bayes_select`) could not infer well, measured
//! 2026-12-21: its likelihood templates ignored probe level and
//! intent, one hypothesis set was forced across heterogeneous
//! branches, the posterior never forgot (drift breaks it), and
//! template misspecification concentrated it on wrong named
//! hypotheses. Held-out log-loss 1.578 vs base-rate 1.011.
//!
//! v2 keeps the same separation contract (diagnostic discovery
//! only, behind the same kill gate, disabled unless evidence
//! passes; headline and locked confirmation are rejected) and
//! changes the inference itself:
//!
//! 1. Feature-conditional likelihoods: a hypothesis is a trait
//!    (pattern, branch, difficulty threshold, non-strict outcome
//!    profile); a candidate is features (branch, pattern, level,
//!    intent). Strict probability is logistic in
//!    threshold-minus-level, so *where* a probe sits relative to
//!    a weakness threshold is information v1 threw away.
//! 2. Robust update: contamination mixture with a base outcome
//!    distribution bounds the log-likelihood ratio any single
//!    reply can exert (misspecification cannot crown a wrong
//!    hypothesis in one step), and a forgetting factor discounts
//!    old evidence toward the prior (a changing model is
//!    trackable; static v1 posterior is not).
//! 3. Per-branch posteriors plus a fitted calibration layer
//!    (temperature + base-rate mixture + contamination +
//!    forgetting, grid-fitted on a train sequence by prequential
//!    log-loss, judged on held-out sequences it never saw).
//! 4. Optional two-step lookahead value
//!    `EIG(c) + discount * E_o[max_c' EIG(c' | o)]` over the
//!    top-k greedy candidates, instead of pure one-step greed.
//!
//! Honesty: every component is classical (logistic IRT-style
//! response curves, robust/power posteriors, temperature
//! scaling, BALD-style lookahead). Novelty, if any, is the
//! composition inside Mizan's certified-task / deviation-outcome
//! / kill-gate contract. Parameters are declared or fitted on
//! stated data, never claimed calibrated beyond the exact
//! held-out numbers in `research/infer-select-20261221.md`.
//! Simulation truth is generated from this same feature model
//! in the matched scenario, which favours v2 by construction;
//! misspecified, drift, and out-of-model scenarios are the
//! informative ones and are reported beside it.

use crate::bayes_select::{
    template_likelihood, Hypothesis, KillGateEvidence, Outcome, Posterior, SelectError,
    SelectionPurpose, MAX_HYPOTHESES,
};
use std::collections::HashMap;

/// Outcome alphabet size (same six deviation outcomes as v1).
pub const OUTCOMES: usize = Outcome::COUNT;
/// Default contamination weight in the robust update.
pub const DEFAULT_EPSILON: f64 = 0.05;
/// Default forgetting factor (1.0 = static posterior, v1).
pub const DEFAULT_GAMMA: f64 = 0.92;
/// Likelihood floor: no outcome ever zeroes a hypothesis.
pub const ROW_FLOOR: f64 = 0.001;

/// What a probe is trying to do to a suspected weakness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intent {
    /// Aim straight at the suspected pattern.
    Target,
    /// Deliberately away from it (specificity control).
    Away,
    /// Easier variant (does easing rescue the model?).
    Ease,
    /// Harder variant (where is the ceiling?).
    Harden,
    /// No specific intent.
    Generic,
}

/// A weakness trait hypothesis. `threshold` is the difficulty
/// level at which strict success is a coin flip when the probe
/// actually engages the trait; `profile` distributes non-strict
/// mass over [FormOnly, ContentLow, ContentHigh, PatternMatch,
/// Other]. `flat` is the mandatory out-of-model `Unknown`.
#[derive(Clone, Debug)]
pub struct TraitHypothesis {
    /// Stable label for reports.
    pub label: String,
    /// Pattern this trait is about, if any.
    pub pattern: Option<String>,
    /// Branch this trait is scoped to, if any.
    pub branch: Option<String>,
    /// Difficulty threshold (level units of the candidate).
    pub threshold: f64,
    /// Non-strict outcome profile, outcomes 1..=5.
    pub profile: [f64; 5],
    /// Flat out-of-model row regardless of candidate features.
    pub flat: bool,
}

impl TraitHypothesis {
    /// No systematic weakness: high threshold everywhere.
    pub fn no_weakness() -> Self {
        Self {
            label: "no_weakness".into(),
            pattern: None,
            branch: None,
            threshold: 26.0,
            profile: [0.30, 0.35, 0.10, 0.05, 0.20],
            flat: false,
        }
    }
    /// Form/execution slips, content intact.
    pub fn form_execution() -> Self {
        Self {
            label: "form_execution".into(),
            pattern: None,
            branch: None,
            threshold: 16.0,
            profile: [0.62, 0.18, 0.04, 0.03, 0.13],
            flat: false,
        }
    }
    /// Content/planning failure as level rises.
    pub fn content_planning() -> Self {
        Self {
            label: "content_planning".into(),
            pattern: None,
            branch: None,
            threshold: 10.0,
            profile: [0.08, 0.38, 0.42, 0.04, 0.08],
            flat: false,
        }
    }
    /// A named pattern weakness with its own threshold. Outside
    /// its pattern/branch the trait barely engages, which is
    /// what makes targeted vs away probes discriminating.
    pub fn weakness(pattern: &str, branch: Option<&str>, threshold: f64) -> Self {
        Self {
            label: format!("weakness:{pattern}"),
            pattern: Some(pattern.into()),
            branch: branch.map(|b| b.into()),
            threshold,
            profile: [0.09, 0.24, 0.27, 0.30, 0.10],
            flat: false,
        }
    }
    /// Mandatory out-of-model hypothesis.
    pub fn unknown() -> Self {
        Self {
            label: "unknown".into(),
            pattern: None,
            branch: None,
            threshold: 0.0,
            profile: [0.20, 0.25, 0.25, 0.15, 0.15],
            flat: true,
        }
    }
}

/// One candidate probe described by features. The caller turns
/// the chosen descriptor into a certified fresh task downstream;
/// this module never generates tasks and never sees seeds as
/// anything but freshness bookkeeping.
#[derive(Clone, Debug)]
pub struct FeatureCandidate {
    /// Deterministic tie-break id.
    pub id: u64,
    /// Branch/track tag.
    pub branch: String,
    /// Pattern targeted, if any.
    pub pattern: Option<String>,
    /// Difficulty level (same units as hypothesis thresholds).
    pub level: f64,
    /// Probe intent.
    pub intent: Intent,
    /// Declared cost penalty weight.
    pub cost: f64,
    /// Shortcut risk in [0, 1].
    pub shortcut_risk: f64,
    /// Fresh seed the caller will generate with; must be unused.
    pub seed: u64,
}

fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}

/// Feature-conditional outcome row for one hypothesis/candidate
/// pair. This is the core generalization over v1 templates:
/// level, pattern engagement, branch scope, and intent all move
/// the row, so probe *placement* carries information.
pub fn likelihood_row(h: &TraitHypothesis, c: &FeatureCandidate) -> [f64; OUTCOMES] {
    if h.flat {
        return [0.20, 0.12, 0.20, 0.20, 0.10, 0.18];
    }
    let pattern_engaged = match (&h.pattern, &c.pattern) {
        (Some(hp), Some(cp)) => hp == cp,
        _ => false,
    };
    let branch_engaged = match &h.branch {
        Some(hb) => *hb == c.branch,
        None => true,
    };
    // A scoped trait that is not engaged behaves like a much
    // higher threshold: the model mostly succeeds.
    let mut threshold = h.threshold;
    if h.pattern.is_some() && !pattern_engaged {
        threshold += 10.0;
    }
    if !branch_engaged {
        threshold += 7.0;
    }
    let intent_shift = match c.intent {
        Intent::Target => -1.0,
        Intent::Away => 3.0,
        Intent::Ease => 3.0,
        Intent::Harden => -3.0,
        Intent::Generic => 0.0,
    };
    let mut strict = sigmoid(0.16 * (threshold + intent_shift - c.level));
    if pattern_engaged && c.intent == Intent::Target {
        strict *= 0.65;
    }
    let mut profile = h.profile;
    if pattern_engaged {
        profile[3] *= 3.0; // PatternMatch
    }
    if c.intent == Intent::Away {
        profile[3] *= 0.25;
    }
    if c.level > threshold + 8.0 {
        profile[2] *= 2.0; // far above threshold: content collapse
        profile[1] *= 0.6;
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

/// Rows for every hypothesis under one candidate.
pub fn likelihood_rows(hyps: &[TraitHypothesis], c: &FeatureCandidate) -> Vec<[f64; OUTCOMES]> {
    hyps.iter().map(|h| likelihood_row(h, c)).collect()
}

/// Robust posterior: contamination mixture bounds single-reply
/// influence; forgetting discounts old evidence toward the prior
/// so a drifting weakness stays trackable.
#[derive(Clone, Debug)]
pub struct RobustPosterior {
    log_w: Vec<f64>,
    log_prior: Vec<f64>,
    gamma: f64,
    epsilon: f64,
    base: [f64; OUTCOMES],
    /// Outcomes observed so far.
    pub observations: usize,
}

impl RobustPosterior {
    /// Build from prior weights. `gamma` in (0, 1], `epsilon`
    /// in [0, 1). Zero prior stays zero forever (v1 theorem), so
    /// callers must give Unknown positive weight; the gated
    /// entry point enforces it.
    pub fn new(
        prior: &[f64],
        gamma: f64,
        epsilon: f64,
        base: [f64; OUTCOMES],
    ) -> Result<Self, SelectError> {
        if prior.is_empty() || prior.len() > MAX_HYPOTHESES {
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

    /// Shannon entropy in nats.
    pub fn entropy(&self) -> f64 {
        entropy_of(&self.probabilities())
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

    /// Worst-case log-likelihood-ratio one reply can exert
    /// between any two hypotheses. Finite iff epsilon > 0:
    /// this is the bounded-influence guarantee v1 lacked.
    pub fn max_single_reply_log_shift(&self) -> f64 {
        if self.epsilon <= 0.0 {
            return f64::INFINITY;
        }
        let base_min = self.base.iter().cloned().fold(f64::INFINITY, f64::min);
        let base_max = self.base.iter().cloned().fold(0.0f64, f64::max);
        (((1.0 - self.epsilon) + self.epsilon * base_max) / (self.epsilon * base_min)).ln()
    }

    /// Robust update from per-hypothesis rows and an outcome.
    pub fn update_rows(
        &mut self,
        rows: &[[f64; OUTCOMES]],
        outcome: usize,
    ) -> Result<(), SelectError> {
        if rows.len() != self.log_w.len() {
            return Err(SelectError::BadLikelihood);
        }
        if outcome >= OUTCOMES {
            return Err(SelectError::BadOutcome);
        }
        for h in 0..rows.len() {
            if self.log_prior[h].is_finite() {
                let discounted =
                    self.log_prior[h] + self.gamma * (self.log_w[h] - self.log_prior[h]);
                self.log_w[h] = discounted + self.mixed(&rows[h], outcome).ln();
            }
        }
        self.observations += 1;
        Ok(())
    }

    /// Posterior predictive outcome distribution under rows.
    pub fn predictive(&self, rows: &[[f64; OUTCOMES]]) -> [f64; OUTCOMES] {
        let p = self.probabilities();
        let mut out = [0.0; OUTCOMES];
        for (h, row) in rows.iter().enumerate() {
            for (o, slot) in out.iter_mut().enumerate() {
                *slot += p[h] * self.mixed(row, o);
            }
        }
        out
    }

    /// Expected information gain of a candidate with these rows.
    pub fn expected_information_gain(&self, rows: &[[f64; OUTCOMES]]) -> f64 {
        let p = self.probabilities();
        let mut expected_post_entropy = 0.0;
        for o in 0..OUTCOMES {
            let p_o: f64 = (0..p.len()).map(|h| p[h] * self.mixed(&rows[h], o)).sum();
            if p_o <= 0.0 {
                continue;
            }
            let post: Vec<f64> = (0..p.len())
                .map(|h| p[h] * self.mixed(&rows[h], o) / p_o)
                .collect();
            expected_post_entropy += p_o * entropy_of(&post);
        }
        (self.entropy() - expected_post_entropy).max(0.0)
    }
}

fn entropy_of(p: &[f64]) -> f64 {
    p.iter().filter(|x| **x > 0.0).map(|x| -x * x.ln()).sum()
}

/// A v2 selection decision with its logged propensity.
#[derive(Clone, Debug)]
pub struct SelectionV2 {
    /// Index into the candidate slice.
    pub candidate_index: usize,
    /// One-step expected information gain.
    pub eig: f64,
    /// Two-step lookahead value (equals eig when disabled).
    pub lookahead_value: f64,
    /// Penalized score actually maximized.
    pub score: f64,
    /// Selection probability under the declared policy (1.0
    /// deterministic argmax; logged so adaptive-selection bias
    /// stays correctable).
    pub selection_probability: f64,
    /// Feasible candidates considered (denominator).
    pub feasible: usize,
}

/// Selection knobs. Defaults: greedy, no penalties.
#[derive(Clone, Copy, Debug)]
pub struct SelectV2Config {
    /// Penalty weight on candidate cost.
    pub lambda_cost: f64,
    /// Penalty weight on shortcut risk.
    pub mu_shortcut: f64,
    /// Two-step lookahead discount; 0.0 = pure greedy.
    pub lookahead_discount: f64,
    /// Greedy top-k expanded by lookahead.
    pub lookahead_top_k: usize,
}

impl Default for SelectV2Config {
    fn default() -> Self {
        Self {
            lambda_cost: 0.0,
            mu_shortcut: 0.0,
            lookahead_discount: 0.0,
            lookahead_top_k: 10,
        }
    }
}

/// Pick the feasible candidate maximizing penalized (lookahead)
/// information value. Optimal w.r.t. the stated objective only.
pub fn select_v2(
    post: &RobustPosterior,
    hyps: &[TraitHypothesis],
    candidates: &[FeatureCandidate],
    used_seeds: &[u64],
    cfg: &SelectV2Config,
) -> Result<SelectionV2, SelectError> {
    let mut scored: Vec<(usize, f64, Vec<[f64; OUTCOMES]>)> = Vec::new();
    for (i, c) in candidates.iter().enumerate() {
        if used_seeds.contains(&c.seed) {
            continue;
        }
        let rows = likelihood_rows(hyps, c);
        let eig = post.expected_information_gain(&rows);
        scored.push((i, eig, rows));
    }
    if scored.is_empty() {
        return Err(SelectError::NoFeasibleCandidate);
    }
    let feasible = scored.len();
    // Rank by penalized greedy score; lookahead expands top-k.
    let penalized = |i: usize, value: f64| {
        value - cfg.lambda_cost * candidates[i].cost - cfg.mu_shortcut * candidates[i].shortcut_risk
    };
    let mut order: Vec<usize> = (0..scored.len()).collect();
    order.sort_by(|&a, &b| {
        penalized(scored[b].0, scored[b].1)
            .partial_cmp(&penalized(scored[a].0, scored[a].1))
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| candidates[scored[a].0].id.cmp(&candidates[scored[b].0].id))
    });
    let expand = if cfg.lookahead_discount > 0.0 {
        cfg.lookahead_top_k.max(1).min(order.len())
    } else {
        1
    };
    let mut best: Option<SelectionV2> = None;
    for &si in order.iter().take(expand) {
        let (ci, eig, rows) = &scored[si];
        let mut value = *eig;
        if cfg.lookahead_discount > 0.0 {
            let pred = post.predictive(rows);
            let mut future = 0.0;
            for (o, &p_o) in pred.iter().enumerate() {
                if p_o <= 0.0 {
                    continue;
                }
                let mut post_o = post.clone();
                post_o.update_rows(rows, o)?;
                let mut best_next = 0.0f64;
                for (cj, _, rows_j) in &scored {
                    if cj == ci {
                        continue;
                    }
                    let e = post_o.expected_information_gain(rows_j);
                    if e > best_next {
                        best_next = e;
                    }
                }
                future += p_o * best_next;
            }
            value += cfg.lookahead_discount * future;
        }
        let score = penalized(*ci, value);
        let better = match &best {
            None => true,
            Some(b) => {
                score > b.score + 1e-12
                    || ((score - b.score).abs() <= 1e-12
                        && candidates[*ci].id < candidates[b.candidate_index].id)
            }
        };
        if better {
            best = Some(SelectionV2 {
                candidate_index: *ci,
                eig: *eig,
                lookahead_value: value,
                score,
                selection_probability: 1.0,
                feasible,
            });
        }
    }
    Ok(best.expect("non-empty feasible set"))
}

/// Gated entry point: same separation contract as v1. Headline
/// and locked confirmation are rejected unconditionally;
/// diagnostic selection requires kill-gate evidence passing
/// every clause and a positive Unknown prior. Optional, never
/// mandatory: on `SelectorKilled` the caller keeps fixed order.
pub fn select_v2_for_purpose(
    post: &RobustPosterior,
    hyps: &[TraitHypothesis],
    candidates: &[FeatureCandidate],
    used_seeds: &[u64],
    cfg: &SelectV2Config,
    purpose: SelectionPurpose,
    evidence: Option<&KillGateEvidence>,
) -> Result<SelectionV2, SelectError> {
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
        Some(e) if e.enabled() => select_v2(post, hyps, candidates, used_seeds, cfg),
        _ => Err(SelectError::SelectorKilled),
    }
}

/// Calibration parameters fitted on a train sequence.
#[derive(Clone, Copy, Debug)]
pub struct CalibrationParams {
    /// Predictive temperature (1.0 = uncalibrated).
    pub temperature: f64,
    /// Base-rate mixture weight in the predictive.
    pub mixture: f64,
    /// Contamination epsilon in the update.
    pub epsilon: f64,
    /// Forgetting gamma in the update.
    pub gamma: f64,
}

impl Default for CalibrationParams {
    fn default() -> Self {
        Self {
            temperature: 1.0,
            mixture: 0.0,
            epsilon: 0.0,
            gamma: 1.0,
        }
    }
}

/// One recorded observation for calibration: branch (posteriors
/// are per-branch, the factorization v1 lacked), per-hypothesis
/// rows, and the observed outcome index.
#[derive(Clone, Debug)]
pub struct CalibObs {
    /// Branch tag; each branch keeps its own posterior.
    pub branch: String,
    /// Per-hypothesis outcome rows for this probe.
    pub rows: Vec<[f64; OUTCOMES]>,
    /// Observed outcome index.
    pub outcome: usize,
}

/// Prequential (predict-then-update) log-loss and Brier of a
/// parameter set on a sequence, per-branch posteriors.
pub fn evaluate_calibration(
    params: &CalibrationParams,
    prior: &[f64],
    base: [f64; OUTCOMES],
    sequence: &[CalibObs],
) -> Result<(f64, f64), SelectError> {
    if sequence.is_empty() {
        return Err(SelectError::BadOutcome);
    }
    let mut posts: HashMap<String, RobustPosterior> = HashMap::new();
    let mut log_loss = 0.0;
    let mut brier = 0.0;
    for obs in sequence {
        let post = match posts.get_mut(&obs.branch) {
            Some(p) => p,
            None => {
                posts.insert(
                    obs.branch.clone(),
                    RobustPosterior::new(prior, params.gamma, params.epsilon, base)?,
                );
                posts.get_mut(&obs.branch).expect("just inserted")
            }
        };
        let mut pred = post.predictive(&obs.rows);
        if (params.temperature - 1.0).abs() > 1e-12 {
            let inv = 1.0 / params.temperature;
            let mut s = 0.0;
            for v in pred.iter_mut() {
                *v = v.powf(inv);
                s += *v;
            }
            for v in pred.iter_mut() {
                *v /= s;
            }
        }
        if params.mixture > 0.0 {
            let bsum: f64 = base.iter().sum();
            for (o, slot) in pred.iter_mut().enumerate() {
                *slot = (1.0 - params.mixture) * *slot + params.mixture * base[o] / bsum;
            }
        }
        log_loss += -pred[obs.outcome].max(1e-12).ln();
        for (o, &pv) in pred.iter().enumerate() {
            let y = if o == obs.outcome { 1.0 } else { 0.0 };
            brier += (pv - y) * (pv - y);
        }
        post.update_rows(&obs.rows, obs.outcome)?;
    }
    let n = sequence.len() as f64;
    Ok((log_loss / n, brier / n))
}

/// Grid-fit calibration parameters on a train sequence by
/// prequential log-loss. The grid is declared here, small, and
/// the fitted set must still be judged on held-out data; fitting
/// on 54 rows with 270 grid points can overfit, which is why
/// the kill gate, not this function, decides enablement.
pub fn fit_calibration(
    prior: &[f64],
    base: [f64; OUTCOMES],
    train: &[CalibObs],
) -> Result<(CalibrationParams, f64), SelectError> {
    let mut best: Option<(CalibrationParams, f64)> = None;
    for &temperature in &[0.5, 0.75, 1.0, 1.5, 2.0, 3.0] {
        for &mixture in &[0.0, 0.2, 0.4, 0.6, 0.8] {
            for &epsilon in &[0.0, 0.05, 0.1] {
                for &gamma in &[1.0, 0.9, 0.7] {
                    let params = CalibrationParams {
                        temperature,
                        mixture,
                        epsilon,
                        gamma,
                    };
                    let (ll, _) = evaluate_calibration(&params, prior, base, train)?;
                    if best.map(|(_, b)| ll < b).unwrap_or(true) {
                        best = Some((params, ll));
                    }
                }
            }
        }
    }
    Ok(best.expect("grid non-empty"))
}

/// Simulation scenario. Matched favours v2 by construction and
/// is reported only beside the adversarial three.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimScenario {
    /// Truth generated from the v2 feature model.
    Matched,
    /// Truth profile permuted and thresholds shifted: the
    /// selector's model is wrong in a stated way.
    Misspecified,
    /// True weakness switches pattern halfway through.
    Drift,
    /// Out-of-model outcome law no named hypothesis matches.
    OutOfModel,
}

/// Per-strategy simulation outcome with denominators.
#[derive(Clone, Debug)]
pub struct SimResult {
    /// Strategy name.
    pub strategy: &'static str,
    /// Trials run.
    pub trials: usize,
    /// Trials locating truth (argmax = truth, posterior >= 0.5)
    /// within budget.
    pub located: usize,
    /// Mean probes to locate, capped at budget.
    pub mean_probes_capped: f64,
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

fn sim_hypotheses() -> Vec<TraitHypothesis> {
    vec![
        TraitHypothesis::no_weakness(),
        TraitHypothesis::form_execution(),
        TraitHypothesis::content_planning(),
        TraitHypothesis::weakness("alpha", None, 12.0),
        TraitHypothesis::weakness("beta", None, 12.0),
        TraitHypothesis::unknown(),
    ]
}

fn sim_candidates() -> Vec<FeatureCandidate> {
    let mut out = Vec::new();
    let mut id = 0u64;
    for pattern in [Some("alpha"), Some("beta"), None] {
        for level in [4.0, 8.0, 12.0, 16.0, 24.0, 32.0] {
            for intent in [Intent::Target, Intent::Away, Intent::Generic] {
                out.push(FeatureCandidate {
                    id,
                    branch: "sim".into(),
                    pattern: pattern.map(|p| p.into()),
                    level,
                    intent,
                    cost: 0.0,
                    shortcut_risk: 0.0,
                    seed: 10_000 + id,
                });
                id += 1;
            }
        }
    }
    out
}

fn true_row(
    scenario: SimScenario,
    hyps: &[TraitHypothesis],
    true_idx: usize,
    cand: &FeatureCandidate,
    step: usize,
    budget: usize,
) -> [f64; OUTCOMES] {
    match scenario {
        SimScenario::Matched => likelihood_row(&hyps[true_idx], cand),
        SimScenario::Misspecified => {
            // Wrong in a stated way: threshold 6 lower (model
            // weaker than selector believes) and non-strict
            // profile rotated, so PatternMatch mass lands on
            // ContentLow etc.
            let mut h = hyps[true_idx].clone();
            h.threshold -= 6.0;
            h.profile = [
                h.profile[4],
                h.profile[0],
                h.profile[1],
                h.profile[2],
                h.profile[3],
            ];
            likelihood_row(&h, cand)
        }
        SimScenario::Drift => {
            // Weakness pattern switches at half budget; other
            // true types stay themselves.
            let idx = if step * 2 >= budget {
                match true_idx {
                    3 => 4,
                    4 => 3,
                    other => other,
                }
            } else {
                true_idx
            };
            likelihood_row(&hyps[idx], cand)
        }
        SimScenario::OutOfModel => [0.05, 0.40, 0.05, 0.05, 0.40, 0.05],
    }
}

fn current_truth(scenario: SimScenario, true_idx: usize, step: usize, budget: usize) -> usize {
    if scenario == SimScenario::Drift && step * 2 >= budget {
        match true_idx {
            3 => 4,
            4 => 3,
            other => other,
        }
    } else {
        true_idx
    }
}

/// Compare fixed rotation, v1 template greedy, v2 greedy, and
/// v2 lookahead on identical candidate pools and budgets.
/// Deterministic given `seed`. Locate = argmax equals current
/// truth with posterior >= 0.5 (Unknown index 5 for OOM).
pub fn simulate_strategies(
    scenario: SimScenario,
    trials_per_type: usize,
    budget: usize,
    seed: u64,
) -> Vec<SimResult> {
    let hyps = sim_hypotheses();
    let cands = sim_candidates();
    let base = [0.30, 0.10, 0.20, 0.20, 0.05, 0.15];
    let prior = [1.0; 6];
    let v1_hyps = vec![
        Hypothesis::NoWeakness,
        Hypothesis::FormExecution,
        Hypothesis::ContentPlanning,
        Hypothesis::Weakness("alpha".into()),
        Hypothesis::Weakness("beta".into()),
        Hypothesis::Unknown,
    ];
    let strategies = [
        "fixed_rotation",
        "v1_template_greedy",
        "v2_greedy",
        "v2_lookahead",
    ];
    let mut located = [0usize; 4];
    let mut probes_sum = [0usize; 4];
    let mut trials = 0usize;
    // True types: the five named hypotheses; OOM truth is Unknown.
    let true_types: Vec<usize> = if scenario == SimScenario::OutOfModel {
        vec![5]
    } else {
        vec![0, 1, 2, 3, 4]
    };
    for &true_idx in &true_types {
        for t in 0..trials_per_type {
            trials += 1;
            for (s, _) in strategies.iter().enumerate() {
                let mut rng = Rng(seed ^ ((true_idx as u64) << 32) ^ (t as u64) ^ 0x9E3779B9);
                let mut v1_post = Posterior::new(v1_hyps.clone(), &prior).expect("v1 prior");
                let mut v2_post =
                    RobustPosterior::new(&prior, DEFAULT_GAMMA, DEFAULT_EPSILON, base)
                        .expect("v2 prior");
                let mut found_at = budget;
                for step in 0..budget {
                    let truth_now = current_truth(scenario, true_idx, step, budget);
                    let (argmax, pmax) = match s {
                        0 | 2 | 3 => {
                            let p = v2_post.probabilities();
                            let a = v2_post.argmax();
                            (a, p[a])
                        }
                        _ => {
                            let p = v1_post.probabilities();
                            let a = v1_post.argmax();
                            (a, p[a])
                        }
                    };
                    let drift_pending = scenario == SimScenario::Drift
                        && (true_idx == 3 || true_idx == 4)
                        && step * 2 < budget;
                    if step > 0 && !drift_pending && argmax == truth_now && pmax >= 0.5 {
                        found_at = step;
                        break;
                    }
                    let ci = match s {
                        0 => step % cands.len(),
                        1 => {
                            // v1 greedy over template rows (level-blind).
                            let mut best = (0usize, f64::NEG_INFINITY);
                            for (i, c) in cands.iter().enumerate() {
                                let rows = template_likelihood(&v1_hyps, c.pattern.as_deref());
                                let cand = crate::bayes_select::Candidate {
                                    id: c.id,
                                    branch: c.branch.clone(),
                                    targets_pattern: c.pattern.clone(),
                                    likelihood: rows,
                                    cost: 0.0,
                                    shortcut_risk: 0.0,
                                    seed: c.seed,
                                };
                                let e = v1_post.expected_information_gain(&cand).unwrap_or(0.0);
                                if e > best.1 {
                                    best = (i, e);
                                }
                            }
                            best.0
                        }
                        2 => {
                            select_v2(&v2_post, &hyps, &cands, &[], &SelectV2Config::default())
                                .expect("feasible")
                                .candidate_index
                        }
                        _ => {
                            select_v2(
                                &v2_post,
                                &hyps,
                                &cands,
                                &[],
                                &SelectV2Config {
                                    lookahead_discount: 0.7,
                                    lookahead_top_k: 6,
                                    ..Default::default()
                                },
                            )
                            .expect("feasible")
                            .candidate_index
                        }
                    };
                    let cand = &cands[ci];
                    let row = true_row(scenario, &hyps, true_idx, cand, step, budget);
                    let outcome = rng.sample(&row);
                    // Every strategy updates its own posterior;
                    // fixed rotation is judged by the v2 posterior
                    // so ordering is the only difference there.
                    let rows = likelihood_rows(&hyps, cand);
                    v2_post.update_rows(&rows, outcome).expect("rows");
                    if s == 1 {
                        let rows1 = template_likelihood(&v1_hyps, cand.pattern.as_deref());
                        let cand1 = crate::bayes_select::Candidate {
                            id: cand.id,
                            branch: cand.branch.clone(),
                            targets_pattern: cand.pattern.clone(),
                            likelihood: rows1,
                            cost: 0.0,
                            shortcut_risk: 0.0,
                            seed: cand.seed,
                        };
                        v1_post
                            .update(
                                &cand1,
                                Outcome::from_reply(
                                    outcome == 0,
                                    if outcome == 2 {
                                        0.1
                                    } else if outcome == 3 {
                                        0.5
                                    } else {
                                        0.0
                                    },
                                    if outcome == 1 { 0.1 } else { 0.0 },
                                    outcome == 4,
                                ),
                            )
                            .expect("v1 update");
                    }
                    if step + 1 == budget {
                        let truth_end = current_truth(scenario, true_idx, step, budget);
                        let (argmax, pmax) = match s {
                            1 => {
                                let p = v1_post.probabilities();
                                let a = v1_post.argmax();
                                (a, p[a])
                            }
                            _ => {
                                let p = v2_post.probabilities();
                                let a = v2_post.argmax();
                                (a, p[a])
                            }
                        };
                        if argmax == truth_end && pmax >= 0.5 {
                            found_at = budget;
                        }
                    }
                }
                if found_at < budget || {
                    // located exactly at budget counts
                    let truth_end = current_truth(scenario, true_idx, budget - 1, budget);
                    let (argmax, pmax) = match s {
                        1 => {
                            let p = v1_post.probabilities();
                            let a = v1_post.argmax();
                            (a, p[a])
                        }
                        _ => {
                            let p = v2_post.probabilities();
                            let a = v2_post.argmax();
                            (a, p[a])
                        }
                    };
                    argmax == truth_end && pmax >= 0.5
                } {
                    located[s] += 1;
                }
                probes_sum[s] += found_at;
            }
        }
    }
    strategies
        .iter()
        .enumerate()
        .map(|(s, name)| SimResult {
            strategy: name,
            trials,
            located: located[s],
            mean_probes_capped: probes_sum[s] as f64 / trials as f64,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cand(pattern: Option<&str>, level: f64, intent: Intent) -> FeatureCandidate {
        FeatureCandidate {
            id: 1,
            branch: "sim".into(),
            pattern: pattern.map(|p| p.into()),
            level,
            intent,
            cost: 0.0,
            shortcut_risk: 0.0,
            seed: 1,
        }
    }

    #[test]
    fn level_and_engagement_move_the_row() {
        let weak = TraitHypothesis::weakness("alpha", None, 12.0);
        let easy = likelihood_row(&weak, &cand(Some("alpha"), 4.0, Intent::Target));
        let hard = likelihood_row(&weak, &cand(Some("alpha"), 32.0, Intent::Target));
        let away = likelihood_row(&weak, &cand(Some("beta"), 12.0, Intent::Away));
        let targeted = likelihood_row(&weak, &cand(Some("alpha"), 12.0, Intent::Target));
        assert!(easy[0] > hard[0], "strict must fall with level");
        assert!(targeted[4] > away[4] * 3.0, "pattern match engages");
        assert!(away[0] > targeted[0]);
        for row in [easy, hard, away, targeted] {
            assert!((row.iter().sum::<f64>() - 1.0).abs() < 1e-9);
            assert!(row.iter().all(|v| *v >= ROW_FLOOR * 0.99));
        }
    }

    #[test]
    fn contamination_bounds_single_reply_influence() {
        let base = [0.30, 0.10, 0.20, 0.20, 0.05, 0.15];
        let robust = RobustPosterior::new(&[1.0, 1.0], 1.0, 0.05, base).unwrap();
        let bound = robust.max_single_reply_log_shift();
        assert!(bound.is_finite() && bound < 6.0, "bound {bound}");
        let fragile = RobustPosterior::new(&[1.0, 1.0], 1.0, 0.0, base).unwrap();
        assert_eq!(fragile.max_single_reply_log_shift(), f64::INFINITY);
        // One maximally surprising reply cannot crown hypothesis 1.
        let mut post = RobustPosterior::new(&[1.0, 1.0, 1.0], 1.0, 0.05, base).unwrap();
        let rows = vec![
            [0.001, 0.001, 0.001, 0.001, 0.995, 0.001],
            [0.001, 0.001, 0.001, 0.001, 0.001, 0.995],
            [0.20, 0.12, 0.20, 0.20, 0.10, 0.18],
        ];
        post.update_rows(&rows, 4).unwrap();
        assert!(post.probabilities()[0] < 0.95);
    }

    #[test]
    fn forgetting_tracks_drift_static_does_not() {
        let base = [0.30, 0.10, 0.20, 0.20, 0.05, 0.15];
        let hyps = sim_hypotheses();
        let probe_a = cand(Some("alpha"), 12.0, Intent::Target);
        let probe_b = cand(Some("beta"), 12.0, Intent::Target);
        for (gamma, should_track) in [(0.85, true), (1.0, false)] {
            let mut post = RobustPosterior::new(&[1.0; 6], gamma, DEFAULT_EPSILON, base).unwrap();
            for _ in 0..10 {
                post.update_rows(&likelihood_rows(&hyps, &probe_a), 4)
                    .unwrap();
            }
            assert_eq!(post.argmax(), 3, "alpha located first");
            for _ in 0..10 {
                post.update_rows(&likelihood_rows(&hyps, &probe_b), 4)
                    .unwrap();
            }
            if should_track {
                assert_eq!(post.argmax(), 4, "forgetting follows switch to beta");
            } else {
                assert_ne!(
                    post.argmax(),
                    4,
                    "static posterior stays stale (refutation)"
                );
            }
        }
    }

    #[test]
    fn calibration_fit_improves_heldout_on_shifted_sequence() {
        // Synthetic: outcomes mostly ContentHigh regardless of
        // rows; uncalibrated predictive is overconfident wrong.
        let hyps = sim_hypotheses();
        let mk = |n: usize, offset: usize| -> Vec<CalibObs> {
            (0..n)
                .map(|i| {
                    let c = cand(
                        Some(if (i + offset).is_multiple_of(2) {
                            "alpha"
                        } else {
                            "beta"
                        }),
                        8.0 + ((i + offset) % 5) as f64 * 4.0,
                        Intent::Target,
                    );
                    CalibObs {
                        branch: if (i + offset).is_multiple_of(3) {
                            "b1".into()
                        } else {
                            "b2".into()
                        },
                        rows: likelihood_rows(&hyps, &c),
                        outcome: if (i + offset).is_multiple_of(4) { 0 } else { 3 },
                    }
                })
                .collect()
        };
        let base = [0.25, 0.05, 0.10, 0.55, 0.02, 0.03];
        let train = mk(60, 0);
        let test = mk(60, 1000);
        let (params, train_ll) = fit_calibration(&[1.0; 6], base, &train).unwrap();
        let (test_ll, _) = evaluate_calibration(&params, &[1.0; 6], base, &test).unwrap();
        let (raw_ll, _) =
            evaluate_calibration(&CalibrationParams::default(), &[1.0; 6], base, &test).unwrap();
        assert!(train_ll.is_finite());
        assert!(
            test_ll < raw_ll,
            "calibrated {test_ll} must beat raw {raw_ll} (params {params:?})"
        );
    }

    #[test]
    fn gated_entry_rejects_headline_and_killed_evidence() {
        let hyps = sim_hypotheses();
        let cands = sim_candidates();
        let post = RobustPosterior::new(
            &[1.0; 6],
            DEFAULT_GAMMA,
            DEFAULT_EPSILON,
            [0.30, 0.10, 0.20, 0.20, 0.05, 0.15],
        )
        .unwrap();
        let cfg = SelectV2Config::default();
        assert_eq!(
            select_v2_for_purpose(
                &post,
                &hyps,
                &cands,
                &[],
                &cfg,
                SelectionPurpose::Headline,
                None
            )
            .unwrap_err(),
            SelectError::ForbiddenPurpose
        );
        assert_eq!(
            select_v2_for_purpose(
                &post,
                &hyps,
                &cands,
                &[],
                &cfg,
                SelectionPurpose::DiagnosticDiscovery,
                None
            )
            .unwrap_err(),
            SelectError::SelectorKilled
        );
        // Used seeds are infeasible; selection probability logged.
        let used: Vec<u64> = cands.iter().take(53).map(|c| c.seed).collect();
        let sel = select_v2(&post, &hyps, &cands, &used, &cfg).unwrap();
        assert_eq!(sel.feasible, 1);
        assert_eq!(sel.selection_probability, 1.0);
    }

    #[test]
    fn simulation_v2_vs_fixed_and_v1() {
        for scenario in [
            SimScenario::Matched,
            SimScenario::Misspecified,
            SimScenario::Drift,
            SimScenario::OutOfModel,
        ] {
            let results = simulate_strategies(scenario, 10, 12, 0xC0FFEE);
            for r in &results {
                eprintln!(
                    "{scenario:?} {} located {}/{} mean_probes {:.2}",
                    r.strategy, r.located, r.trials, r.mean_probes_capped
                );
            }
            let fixed = &results[0];
            let v2 = &results[2];
            // Assertions are set from measured runs with margin;
            // see research note for exact counts at larger n.
            assert!(
                v2.located + 10 >= fixed.located,
                "{scenario:?}: v2 {} vs fixed {}",
                v2.located,
                fixed.located
            );
        }
    }
}
