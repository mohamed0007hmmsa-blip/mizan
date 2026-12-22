//! Deviation-outcome Bayesian selector (DOBS): which diagnostic
//! probe to ask next, chosen by expected information gain over
//! weakness hypotheses instead of fixed +/-2 level offsets.
//!
//! **Why.** The staircase (`adaptive`) sees one bit per task
//! (strict pass/fail) and `error_patterns::design_targeted_probes`
//! uses fixed offsets, while the engine already computes a rich
//! deviation vector per reply. DOBS predicts the *full deviation
//! outcome* (strict / form-only / content-low / content-high /
//! pattern-match / other), updates a posterior over hypotheses
//! (including an explicit `Unknown` out-of-model hypothesis), and
//! picks the feasible candidate with maximal expected information
//! gain minus declared cost/shortcut-risk penalties. The contract
//! is branch-agnostic: any modality supplies an outcome mapping
//! and per-candidate likelihoods; certified task generation and
//! the headline ruler are untouched.
//!
//! **Separation.** Discovery only. DOBS never selects locked
//! confirmation tasks (`pcas_lc`) and never headline tasks; the
//! winning hypothesis is frozen and confirmed on prespecified
//! fresh seeds. Every selection logs its selection probability
//! (propensity) so adaptive-selection bias stays correctable.
//!
//! **Honesty.** Likelihood templates are declared, versioned
//! parameters, not calibrated probabilities. Components are
//! classical (Bayesian active learning / CAT); novelty, if any,
//! is composition. Kill conditions were predeclared in
//! `research/bayes-select-20261221.md` and are implemented below
//! as [`KillGateEvidence::evaluate`]. Measured 2026-12-21 (see
//! `research/bayes-select-wiring-20261221.md`): the simulation
//! gain over fixed rotation and the held-out log-loss on saved
//! replies both FAILED their thresholds, so the selector is
//! wired into the diagnostic attack loop behind the kill gate
//! and is DISABLED by default -- the loop falls back to the
//! fixed-offset probe order until evidence passes every clause.
//! Mohamed's rule (2026-12-21): experimental and optional,
//! never mandatory. `DiagnosticMode::OptionalExperimental`
//! allows explicit opt-in ordering of diagnostic discovery
//! probes only, labelled experimental with kill reasons still
//! reported, so attack data can be gathered to improve the
//! selector; headline and locked-confirmation selection stay
//! forbidden in every mode. Intent-aware templates
//! (`ProbeKind`, model-averaged over `STRENGTH_GRID`) and
//! optional forgetting (`Posterior::discount`) are the
//! inference improvements measured in
//! `research/bayes-optional-intent-20261221.md`; they do not
//! by themselves pass the kill gate, whose held-out clause
//! still fails on saved replies.
//!
//! Std only. Weights are f64 log-weights (documented float
//! boundary, like scoring); exactness is checked against a
//! rational oracle in tests for small cases.

/// Maximum hypotheses (keeps selection O(H * O * C) trivial).
pub const MAX_HYPOTHESES: usize = 64;
/// Maximum deviation outcomes in the alphabet.
pub const MAX_OUTCOMES: usize = 16;
/// Likelihood floor in per-mille: no outcome ever zeroes a
/// hypothesis, so one surprising reply cannot kill `Unknown`.
pub const EPSILON_PER_MILLE: u32 = 1;
/// Likelihood rows are integer per-mille summing to this.
pub const PER_MILLE: u32 = 1000;

/// A weakness hypothesis. `Unknown` is mandatory in any set:
/// without it, out-of-model weakness forces false concentration
/// (Lean refutation in `lean/BayesSelect.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hypothesis {
    /// No systematic weakness; errors are baseline noise.
    NoWeakness,
    /// Form/execution slips with content intact.
    FormExecution,
    /// Content/planning failure.
    ContentPlanning,
    /// A named systematic error pattern (from `collect_patterns`).
    Weakness(String),
    /// Out-of-model: broad outcome distribution.
    Unknown,
    /// Base hypothesis paired with a declared level-effect
    /// strength (per-mille of the full intent transform).
    /// Model averaging over a strength grid (including 0 =
    /// "level/intent does not matter") avoids betting the
    /// posterior on one guessed effect size: if eased/hardened
    /// probes behave like matched ones, strength-0 copies win;
    /// if intent strongly changes outcomes, high-strength
    /// copies win. See `expand_strength_grid`.
    Scaled {
        /// Underlying weakness hypothesis.
        base: Box<Hypothesis>,
        /// Intent-transform strength, per-mille (0..=2000).
        strength_per_mille: u32,
    },
}

impl Hypothesis {
    /// Underlying base hypothesis (itself unless `Scaled`).
    pub fn base(&self) -> &Hypothesis {
        match self {
            Hypothesis::Scaled { base, .. } => base.base(),
            other => other,
        }
    }
    /// Declared level-effect strength per-mille; unscaled
    /// hypotheses carry the full declared transform (1000).
    pub fn strength_per_mille(&self) -> u32 {
        match self {
            Hypothesis::Scaled {
                strength_per_mille, ..
            } => *strength_per_mille,
            _ => 1000,
        }
    }
    /// True for `Unknown` and strength-scaled copies of it.
    pub fn is_unknown(&self) -> bool {
        matches!(self.base(), Hypothesis::Unknown)
    }
}

impl Hypothesis {
    /// Stable label for reports/audit logs.
    pub fn label(&self) -> String {
        match self {
            Hypothesis::NoWeakness => "no_weakness".into(),
            Hypothesis::FormExecution => "form_execution".into(),
            Hypothesis::ContentPlanning => "content_planning".into(),
            Hypothesis::Weakness(name) => format!("weakness:{name}"),
            Hypothesis::Unknown => "unknown".into(),
            Hypothesis::Scaled {
                base,
                strength_per_mille,
            } => format!("{}@s{}", base.label(), strength_per_mille),
        }
    }
}

/// Deviation outcome alphabet (provider rows are never an
/// outcome; they are excluded before mapping).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Strict pass (verdict 1).
    Strict,
    /// Content perfect, form imperfect.
    FormOnly,
    /// Content error in (0, 0.25].
    ContentLow,
    /// Content error above 0.25.
    ContentHigh,
    /// Dominant error kind matches the probed pattern.
    PatternMatch,
    /// Anything else.
    Other,
}

impl Outcome {
    /// Index into likelihood rows.
    pub fn index(self) -> usize {
        match self {
            Outcome::Strict => 0,
            Outcome::FormOnly => 1,
            Outcome::ContentLow => 2,
            Outcome::ContentHigh => 3,
            Outcome::PatternMatch => 4,
            Outcome::Other => 5,
        }
    }
    /// Number of outcomes in the default alphabet.
    pub const COUNT: usize = 6;

    /// Map a scored reply to an outcome. `pattern_matched` is
    /// whether the dominant deviation kind equals the pattern the
    /// probe targeted; it only refines non-strict replies.
    pub fn from_reply(
        strict: bool,
        content_error: f64,
        form_error: f64,
        pattern_matched: bool,
    ) -> Outcome {
        if strict {
            return Outcome::Strict;
        }
        if pattern_matched {
            return Outcome::PatternMatch;
        }
        if content_error <= 0.0 && form_error > 0.0 {
            Outcome::FormOnly
        } else if content_error > 0.0 && content_error <= 0.25 {
            Outcome::ContentLow
        } else if content_error > 0.25 {
            Outcome::ContentHigh
        } else {
            Outcome::Other
        }
    }
}

/// One candidate probe: a descriptor the caller turns into a
/// certified fresh task downstream, plus declared likelihoods.
#[derive(Clone, Debug)]
pub struct Candidate {
    /// Deterministic tie-break id.
    pub id: u64,
    /// Branch/track tag for quota constraints.
    pub branch: String,
    /// Pattern this probe targets, if any.
    pub targets_pattern: Option<String>,
    /// `likelihood[h][o]` per-mille; each row sums to 1000 and
    /// every entry is >= [`EPSILON_PER_MILLE`].
    pub likelihood: Vec<Vec<u32>>,
    /// Declared cost penalty weight (e.g. expected tokens / 1000).
    pub cost: f64,
    /// Shortcut risk in [0, 1] from `shortcut_gate` scores.
    pub shortcut_risk: f64,
    /// Fresh seed the caller will generate with; must be unused.
    pub seed: u64,
}

/// Why a candidate set / update was rejected. Loud, never silent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SelectError {
    /// No hypotheses, or more than [`MAX_HYPOTHESES`].
    BadHypothesisCount,
    /// Hypothesis set lacks the mandatory `Unknown`.
    MissingUnknown,
    /// Prior weight negative, NaN, or all zero.
    BadPrior,
    /// Likelihood shape/row-sum/floor violation.
    BadLikelihood,
    /// Outcome index outside the alphabet.
    BadOutcome,
    /// No feasible candidate (quota/seed constraints).
    NoFeasibleCandidate,
    /// Selector asked to choose headline or locked-confirmation
    /// tasks: forbidden by the separation contract, always.
    ForbiddenPurpose,
    /// Kill gate not passed (or no evidence supplied, or zero
    /// `Unknown` prior): selector disabled, caller must fall
    /// back to the fixed-offset heuristic.
    SelectorKilled,
}

/// Posterior over hypotheses, stored as log-weights.
#[derive(Clone, Debug)]
pub struct Posterior {
    hypotheses: Vec<Hypothesis>,
    log_w: Vec<f64>,
    /// Outcomes observed so far (audit trail).
    pub observations: usize,
}

impl Posterior {
    /// Build from prior weights (need not sum to 1; zeros allowed
    /// but a zero prior stays zero forever -- Lean theorem -- so
    /// callers should give `Unknown` positive weight).
    pub fn new(hypotheses: Vec<Hypothesis>, prior: &[f64]) -> Result<Posterior, SelectError> {
        if hypotheses.is_empty()
            || hypotheses.len() > MAX_HYPOTHESES
            || prior.len() != hypotheses.len()
        {
            return Err(SelectError::BadHypothesisCount);
        }
        if !hypotheses.iter().any(|h| h.is_unknown()) {
            return Err(SelectError::MissingUnknown);
        }
        if prior.iter().any(|w| !w.is_finite() || *w < 0.0) || prior.iter().all(|w| *w == 0.0) {
            return Err(SelectError::BadPrior);
        }
        Ok(Posterior {
            hypotheses,
            log_w: prior
                .iter()
                .map(|w| if *w == 0.0 { f64::NEG_INFINITY } else { w.ln() })
                .collect(),
            observations: 0,
        })
    }

    /// Hypotheses in order.
    pub fn hypotheses(&self) -> &[Hypothesis] {
        &self.hypotheses
    }

    /// Normalized probabilities (sum to 1 up to float error).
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

    fn validate_likelihood(&self, likelihood: &[Vec<u32>]) -> Result<usize, SelectError> {
        if likelihood.len() != self.hypotheses.len() {
            return Err(SelectError::BadLikelihood);
        }
        let outcomes = likelihood.first().map(|r| r.len()).unwrap_or(0);
        if outcomes == 0 || outcomes > MAX_OUTCOMES {
            return Err(SelectError::BadLikelihood);
        }
        for row in likelihood {
            if row.len() != outcomes
                || row.iter().sum::<u32>() != PER_MILLE
                || row.iter().any(|v| *v < EPSILON_PER_MILLE)
            {
                return Err(SelectError::BadLikelihood);
            }
        }
        Ok(outcomes)
    }

    /// Exact Bayes update for one observed outcome under a
    /// candidate's declared likelihoods.
    pub fn update(&mut self, candidate: &Candidate, outcome: Outcome) -> Result<(), SelectError> {
        self.update_likelihood(&candidate.likelihood, outcome.index())
    }

    /// Bayes update from a raw per-mille likelihood matrix and
    /// an outcome column index. Used by the pass/fail ablation
    /// (2-column collapsed likelihoods) and calibration harness.
    pub fn update_likelihood(
        &mut self,
        likelihood: &[Vec<u32>],
        outcome_index: usize,
    ) -> Result<(), SelectError> {
        let outcomes = self.validate_likelihood(likelihood)?;
        if outcome_index >= outcomes {
            return Err(SelectError::BadOutcome);
        }
        for (h, row) in likelihood.iter().enumerate() {
            self.log_w[h] += (row[outcome_index] as f64 / PER_MILLE as f64).ln();
        }
        self.observations += 1;
        Ok(())
    }

    /// Optional forgetting: raise every posterior probability
    /// to `gamma` in (0, 1] and renormalize (power posterior).
    /// `gamma = 1` is the static posterior; smaller values
    /// discount old evidence toward uniform so a model whose
    /// weakness moves can be re-located. Measured trade-off
    /// (intent simulation, `simulate_intent_policies`):
    /// gamma 0.94 recovers a switched weakness far more often
    /// and costs a few points when nothing switches, so it is
    /// a caller opt-in, never a default. Zero priors stay zero.
    pub fn discount(&mut self, gamma: f64) -> Result<(), SelectError> {
        if !gamma.is_finite() || gamma <= 0.0 || gamma > 1.0 {
            return Err(SelectError::BadPrior);
        }
        for w in self.log_w.iter_mut() {
            if w.is_finite() {
                *w *= gamma;
            }
        }
        Ok(())
    }

    /// Posterior predictive outcome probabilities under a
    /// candidate's declared likelihoods: `p(o) = sum_h p(h) L[h][o]`.
    pub fn predictive(&self, candidate: &Candidate) -> Result<Vec<f64>, SelectError> {
        let outcomes = self.validate_likelihood(&candidate.likelihood)?;
        let p = self.probabilities();
        Ok((0..outcomes)
            .map(|o| {
                (0..p.len())
                    .map(|h| p[h] * candidate.likelihood[h][o] as f64 / PER_MILLE as f64)
                    .sum()
            })
            .collect())
    }

    /// Posterior probability of the mandatory `Unknown`
    /// hypothesis (0.0 only if its prior was zero, which the
    /// wiring gate rejects: a zero prior stays zero forever).
    pub fn unknown_probability(&self) -> f64 {
        let p = self.probabilities();
        self.hypotheses
            .iter()
            .zip(p.iter())
            .filter(|(h, _)| h.is_unknown())
            .map(|(_, prob)| *prob)
            .sum()
    }

    /// Expected information gain (nats) of a candidate:
    /// `H(posterior) - sum_o p(o) H(posterior | o)`. Always >= 0
    /// up to float error; 0 iff outcome is independent of the
    /// hypothesis on the posterior support.
    pub fn expected_information_gain(&self, candidate: &Candidate) -> Result<f64, SelectError> {
        let outcomes = self.validate_likelihood(&candidate.likelihood)?;
        let p = self.probabilities();
        let mut expected_post_entropy = 0.0;
        for o in 0..outcomes {
            let p_o: f64 = (0..p.len())
                .map(|h| p[h] * candidate.likelihood[h][o] as f64 / 1000.0)
                .sum();
            if p_o <= 0.0 {
                continue;
            }
            let post: Vec<f64> = (0..p.len())
                .map(|h| p[h] * candidate.likelihood[h][o] as f64 / 1000.0 / p_o)
                .collect();
            expected_post_entropy += p_o * entropy_of(&post);
        }
        Ok((self.entropy() - expected_post_entropy).max(0.0))
    }
}

fn entropy_of(p: &[f64]) -> f64 {
    p.iter().filter(|x| **x > 0.0).map(|x| -x * x.ln()).sum()
}

/// Selection constraints: hard feasibility first, then score.
#[derive(Clone, Debug, Default)]
pub struct Constraints {
    /// Branches with an unserved quota deficit; if non-empty,
    /// only candidates on these branches are feasible.
    pub deficit_branches: Vec<String>,
    /// Seeds already used; candidates reusing one are infeasible.
    pub used_seeds: Vec<u64>,
    /// Penalty weight on candidate cost.
    pub lambda_cost: f64,
    /// Penalty weight on shortcut risk.
    pub mu_shortcut: f64,
}

/// A selection decision with its logged propensity.
#[derive(Clone, Debug)]
pub struct Selection {
    /// Index into the candidate slice.
    pub candidate_index: usize,
    /// Expected information gain of the chosen candidate.
    pub eig: f64,
    /// Penalized score actually maximized.
    pub score: f64,
    /// Probability this candidate would be selected under the
    /// declared policy (1.0 for pure argmax; logged always).
    pub selection_probability: f64,
    /// Feasible candidates considered (denominator).
    pub feasible: usize,
}

/// Pick the feasible candidate maximizing
/// `EIG - lambda*cost - mu*shortcut_risk`, deterministic
/// tie-break by candidate id. Optimal w.r.t. the stated
/// objective only -- not a claim about the true weakness.
pub fn select(
    posterior: &Posterior,
    candidates: &[Candidate],
    constraints: &Constraints,
) -> Result<Selection, SelectError> {
    let mut best: Option<Selection> = None;
    let mut feasible = 0usize;
    for (i, c) in candidates.iter().enumerate() {
        if !constraints.deficit_branches.is_empty()
            && !constraints.deficit_branches.contains(&c.branch)
        {
            continue;
        }
        if constraints.used_seeds.contains(&c.seed) {
            continue;
        }
        feasible += 1;
        let eig = posterior.expected_information_gain(c)?;
        let score =
            eig - constraints.lambda_cost * c.cost - constraints.mu_shortcut * c.shortcut_risk;
        let better = match &best {
            None => true,
            Some(b) => {
                score > b.score + 1e-12
                    || ((score - b.score).abs() <= 1e-12 && c.id < candidates[b.candidate_index].id)
            }
        };
        if better {
            best = Some(Selection {
                candidate_index: i,
                eig,
                score,
                selection_probability: 1.0,
                feasible: 0,
            });
        }
    }
    let mut sel = best.ok_or(SelectError::NoFeasibleCandidate)?;
    sel.feasible = feasible;
    Ok(sel)
}

/// Declared likelihood template (per-mille, 6 outcomes) for a
/// probe targeting `pattern` (or a generic probe when `None`),
/// one row per hypothesis. Parameters are declared, not
/// calibrated; see module honesty note.
pub fn template_likelihood(
    hypotheses: &[Hypothesis],
    targets_pattern: Option<&str>,
) -> Vec<Vec<u32>> {
    hypotheses
        .iter()
        .map(|h| {
            // [Strict, FormOnly, ContentLow, ContentHigh,
            //  PatternMatch, Other], each row sums to 1000.
            let row: [u32; 6] = match h {
                Hypothesis::NoWeakness => [700, 100, 100, 30, 20, 50],
                Hypothesis::FormExecution => [250, 450, 150, 30, 20, 100],
                Hypothesis::ContentPlanning => [150, 50, 300, 350, 50, 100],
                Hypothesis::Weakness(name) => {
                    if targets_pattern == Some(name.as_str()) {
                        [80, 40, 130, 150, 550, 50]
                    } else {
                        [600, 100, 120, 50, 30, 100]
                    }
                }
                Hypothesis::Unknown => [200, 150, 200, 200, 100, 150],
                // Matched-probe row of the base hypothesis;
                // strength only acts through intent transforms
                // (`template_likelihood_kind`).
                Hypothesis::Scaled { base, .. } => {
                    return template_likelihood(
                        std::slice::from_ref(base.as_ref()),
                        targets_pattern,
                    )
                    .into_iter()
                    .next()
                    .expect("one row");
                }
            };
            row.to_vec()
        })
        .collect()
}

/// What a diagnostic probe is *for*, relative to the pattern
/// and level where a weakness was observed. The fixed plan
/// (`error_patterns::design_targeted_probes`) already emits
/// eased / hardened / away probes; v1 templates ignored this,
/// so an eased probe that mostly passes and a hardened probe
/// that mostly saturates were scored as if matched -- the
/// single largest measured inference error (intent simulation:
/// level-blind accuracy collapses as true intent effect grows).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeKind {
    /// Same pattern, same level as observed.
    Matched,
    /// Same pattern, easier (level - 2): weakness may mask.
    Eased,
    /// Same pattern, harder (level + 2), or strength
    /// escalation: outcomes saturate toward content failure.
    Hardened,
    /// Different axis/pattern at the observed level: a named
    /// weakness should NOT fire its pattern here.
    Away,
}

/// Declared eased outcome profile (strict-heavy).
pub const EASED_PROFILE: [u32; 6] = [850, 50, 50, 10, 10, 30];
/// Declared hardened outcome profile (content-failure-heavy).
pub const HARDENED_PROFILE: [u32; 6] = [60, 40, 200, 550, 50, 100];
/// Full-strength intent transform mixes this fraction of the
/// profile into the matched row. Declared, not calibrated;
/// model averaging over strength (including 0) is what makes
/// the selector robust when this guess is wrong.
pub const INTENT_MIX_PER_MILLE: u32 = 550;
/// Default strength grid for model averaging: no effect,
/// half effect, full declared effect.
pub const STRENGTH_GRID: [u32; 3] = [0, 500, 1000];

fn mix_row(row: &[u32], profile: &[u32; 6], weight: f64) -> Vec<u32> {
    let raw: Vec<f64> = row
        .iter()
        .zip(profile.iter())
        .map(|(a, b)| (1.0 - weight) * *a as f64 + weight * *b as f64)
        .collect();
    let mut out: Vec<u32> = raw.iter().map(|x| x.floor() as u32).collect();
    // Largest-remainder rounding: row sums to exactly 1000 and
    // every entry stays >= 1 (profiles and base rows are >= 10
    // before mixing, and weight <= 1.1 keeps the floor >= 1 for
    // the declared grid; clamp defensively anyway).
    let mut remainder = PER_MILLE as i64 - out.iter().map(|v| *v as i64).sum::<i64>();
    let mut order: Vec<usize> = (0..raw.len()).collect();
    order.sort_by(|a, b| {
        (raw[*b] - raw[*b].floor())
            .partial_cmp(&(raw[*a] - raw[*a].floor()))
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let mut i = 0;
    while remainder > 0 {
        out[order[i % order.len()]] += 1;
        remainder -= 1;
        i += 1;
    }
    while remainder < 0 {
        let idx = order[order.len() - 1 - (i % order.len())];
        if out[idx] > EPSILON_PER_MILLE {
            out[idx] -= 1;
            remainder += 1;
        }
        i += 1;
    }
    for v in out.iter_mut() {
        if *v < EPSILON_PER_MILLE {
            *v = EPSILON_PER_MILLE;
        }
    }
    out
}

/// Intent-aware likelihood rows: matched rows transformed by
/// probe kind at each hypothesis's declared strength. `Away`
/// turns a targeted weakness row into its other-target row
/// (the pattern should not fire away from itself).
pub fn template_likelihood_kind(
    hypotheses: &[Hypothesis],
    targets_pattern: Option<&str>,
    kind: ProbeKind,
) -> Vec<Vec<u32>> {
    hypotheses
        .iter()
        .map(|h| {
            let weight =
                INTENT_MIX_PER_MILLE as f64 / 1000.0 * h.strength_per_mille() as f64 / 1000.0;
            match kind {
                ProbeKind::Matched => template_likelihood(std::slice::from_ref(h), targets_pattern)
                    .into_iter()
                    .next()
                    .expect("one row"),
                ProbeKind::Eased => mix_row(
                    &template_likelihood(std::slice::from_ref(h), targets_pattern)[0],
                    &EASED_PROFILE,
                    weight.min(0.95),
                ),
                ProbeKind::Hardened => mix_row(
                    &template_likelihood(std::slice::from_ref(h), targets_pattern)[0],
                    &HARDENED_PROFILE,
                    weight.min(0.95),
                ),
                ProbeKind::Away => template_likelihood(std::slice::from_ref(h), None)
                    .into_iter()
                    .next()
                    .expect("one row"),
            }
        })
        .collect()
}

/// Expand base hypotheses over a strength grid (base-major
/// order). The posterior then averages over effect size
/// instead of betting on it.
pub fn expand_strength_grid(hypotheses: &[Hypothesis], grid: &[u32]) -> Vec<Hypothesis> {
    let mut out = Vec::with_capacity(hypotheses.len() * grid.len());
    for h in hypotheses {
        for &strength in grid {
            out.push(Hypothesis::Scaled {
                base: Box::new(h.base().clone()),
                strength_per_mille: strength,
            });
        }
    }
    out
}

/// Marginal posterior over base hypotheses from an expanded
/// (base-major) posterior: sum each base's strength copies.
pub fn marginal_probabilities(
    posterior: &Posterior,
    base_count: usize,
    grid_len: usize,
) -> Vec<f64> {
    let p = posterior.probabilities();
    (0..base_count)
        .map(|b| {
            (0..grid_len)
                .map(|g| p.get(b * grid_len + g).copied().unwrap_or(0.0))
                .sum()
        })
        .collect()
}

/// What the selector is being asked to choose tasks for. Only
/// diagnostic discovery is ever permitted: headline tasks come
/// from the fixed ruler and locked-confirmation tasks from
/// prespecified seeds (`pcas_lc`), never from an adaptive
/// selector -- adaptive selection of either would contaminate
/// the standardized comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectionPurpose {
    /// Diagnostic/adversarial discovery probes (allowed).
    DiagnosticDiscovery,
    /// Headline ruler tasks (forbidden, always).
    Headline,
    /// Locked-confirmation tasks (forbidden, always).
    LockedConfirmation,
}

/// One failed kill clause. Any non-empty list disables the
/// selector; the attack loop falls back to fixed-offset order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KillReason {
    /// Simulation gain over the fixed heuristic below the
    /// predeclared bar (>=15% fewer probes to locate OR
    /// >=10pp higher identification accuracy).
    SimulationGainTooSmall,
    /// Held-out log-loss on saved replies not better than the
    /// base-rate predictor (gain <= 0).
    HeldOutLogLossNotBetter,
    /// `Unknown` posterior does not rise under out-of-model
    /// synthetic weakness (mean rise < 0.10 over prior).
    UnknownDoesNotRise,
    /// Deviation-outcome ablation shows no gain over
    /// pass/fail-only EIG (gain <= 0pp).
    AblationNoGain,
    /// Headline contamination, unlogged selection probability,
    /// or confirmation tasks selected by the selector.
    SeparationViolated,
    /// Too few trials / held-out rows, or non-finite numbers:
    /// absence of evidence is a kill, never a pass.
    InsufficientEvidence,
}

impl KillReason {
    /// Stable name for reports.
    pub fn name(self) -> &'static str {
        match self {
            KillReason::SimulationGainTooSmall => "simulation_gain_too_small",
            KillReason::HeldOutLogLossNotBetter => "heldout_logloss_not_better",
            KillReason::UnknownDoesNotRise => "unknown_does_not_rise",
            KillReason::AblationNoGain => "ablation_no_gain",
            KillReason::SeparationViolated => "separation_violated",
            KillReason::InsufficientEvidence => "insufficient_evidence",
        }
    }
}

/// Minimum simulation trials (summed over weakness types and
/// budgets) before simulation evidence counts at all.
pub const KILL_MIN_SIM_TRIALS: usize = 300;
/// Minimum held-out saved replies before log-loss evidence counts.
pub const KILL_MIN_HELDOUT_N: usize = 30;
/// Predeclared simulation bar: percent fewer probes to locate.
pub const KILL_MIN_PROBE_REDUCTION_PCT: f64 = 15.0;
/// Predeclared simulation bar: accuracy gain in percentage points.
pub const KILL_MIN_ACCURACY_GAIN_PP: f64 = 10.0;
/// Predeclared `Unknown` rise bar (mean posterior minus prior).
pub const KILL_MIN_UNKNOWN_RISE: f64 = 0.10;

/// Evidence bundle the kill gate judges. Every field is a
/// measured number with its denominator; the gate never trusts
/// a bare claim of "calibrated" or "better".
#[derive(Clone, Debug)]
pub struct KillGateEvidence {
    /// Total simulation trials behind the simulation numbers.
    pub sim_trials: usize,
    /// Percent fewer probes to locate vs fixed heuristic.
    pub sim_probe_reduction_pct: f64,
    /// Identification accuracy gain vs fixed heuristic, pp.
    pub sim_accuracy_gain_pp: f64,
    /// Held-out saved replies behind the log-loss number.
    pub heldout_n: usize,
    /// Base-rate mean log-loss minus selector mean log-loss
    /// on held-out replies (positive = selector better).
    pub heldout_logloss_gain: f64,
    /// Mean `Unknown` posterior under out-of-model weakness.
    pub unknown_mean_probability: f64,
    /// `Unknown` prior probability in that simulation.
    pub unknown_prior_probability: f64,
    /// Deviation-outcome accuracy minus pass/fail-only
    /// accuracy in simulation, percentage points.
    pub ablation_accuracy_gain_pp: f64,
    /// Any headline task was selected by the selector.
    pub headline_contamination: bool,
    /// Every selection logged its selection probability.
    pub selection_probability_logged: bool,
    /// Any locked-confirmation task was selected by selector.
    pub confirmation_selected_by_selector: bool,
}

impl KillGateEvidence {
    /// All failed kill clauses; empty means the selector may
    /// be enabled for diagnostic discovery. Non-finite or
    /// undersized evidence fails closed.
    pub fn evaluate(&self) -> Vec<KillReason> {
        let mut out = Vec::new();
        let finite = [
            self.sim_probe_reduction_pct,
            self.sim_accuracy_gain_pp,
            self.heldout_logloss_gain,
            self.unknown_mean_probability,
            self.unknown_prior_probability,
            self.ablation_accuracy_gain_pp,
        ]
        .iter()
        .all(|x| x.is_finite());
        if !finite || self.sim_trials < KILL_MIN_SIM_TRIALS || self.heldout_n < KILL_MIN_HELDOUT_N {
            out.push(KillReason::InsufficientEvidence);
        }
        if self.sim_probe_reduction_pct < KILL_MIN_PROBE_REDUCTION_PCT
            && self.sim_accuracy_gain_pp < KILL_MIN_ACCURACY_GAIN_PP
        {
            out.push(KillReason::SimulationGainTooSmall);
        }
        if self.heldout_logloss_gain <= 0.0 {
            out.push(KillReason::HeldOutLogLossNotBetter);
        }
        if self.unknown_mean_probability - self.unknown_prior_probability < KILL_MIN_UNKNOWN_RISE {
            out.push(KillReason::UnknownDoesNotRise);
        }
        if self.ablation_accuracy_gain_pp <= 0.0 {
            out.push(KillReason::AblationNoGain);
        }
        if self.headline_contamination
            || !self.selection_probability_logged
            || self.confirmation_selected_by_selector
        {
            out.push(KillReason::SeparationViolated);
        }
        out
    }

    /// Selector may run only when no kill clause failed.
    pub fn enabled(&self) -> bool {
        self.evaluate().is_empty()
    }
}

fn gate_check(
    posterior: &Posterior,
    purpose: SelectionPurpose,
    evidence: Option<&KillGateEvidence>,
) -> Result<(), SelectError> {
    if purpose != SelectionPurpose::DiagnosticDiscovery {
        return Err(SelectError::ForbiddenPurpose);
    }
    if posterior.unknown_probability() <= 0.0 {
        return Err(SelectError::SelectorKilled);
    }
    match evidence {
        Some(e) if e.enabled() => Ok(()),
        _ => Err(SelectError::SelectorKilled),
    }
}

/// Wired selection entry point used by the diagnostic attack
/// loop. Rejects headline/confirmation purposes unconditionally
/// and rejects diagnostic selection unless kill-gate evidence
/// passes every clause. This is the separation proof in code:
/// there is no call path from here to headline or confirmation
/// task choice.
pub fn select_for_purpose(
    posterior: &Posterior,
    candidates: &[Candidate],
    constraints: &Constraints,
    purpose: SelectionPurpose,
    evidence: Option<&KillGateEvidence>,
) -> Result<Selection, SelectError> {
    gate_check(posterior, purpose, evidence)?;
    select(posterior, candidates, constraints)
}

/// Order candidate indices by penalized EIG (descending,
/// deterministic tie-break by candidate id), behind the same
/// gate as [`select_for_purpose`]. The attack loop uses this
/// to order its fixed-offset probe plan; on `SelectorKilled`
/// it keeps the original order unchanged.
pub fn order_for_purpose(
    posterior: &Posterior,
    candidates: &[Candidate],
    constraints: &Constraints,
    purpose: SelectionPurpose,
    evidence: Option<&KillGateEvidence>,
) -> Result<Vec<usize>, SelectError> {
    gate_check(posterior, purpose, evidence)?;
    let mut scored: Vec<(usize, f64)> = Vec::new();
    for (i, c) in candidates.iter().enumerate() {
        if !constraints.deficit_branches.is_empty()
            && !constraints.deficit_branches.contains(&c.branch)
        {
            continue;
        }
        if constraints.used_seeds.contains(&c.seed) {
            continue;
        }
        let eig = posterior.expected_information_gain(c)?;
        let score =
            eig - constraints.lambda_cost * c.cost - constraints.mu_shortcut * c.shortcut_risk;
        scored.push((i, score));
    }
    if scored.is_empty() {
        return Err(SelectError::NoFeasibleCandidate);
    }
    scored.sort_by(|a, b| {
        b.1.partial_cmp(&a.1)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| candidates[a.0].id.cmp(&candidates[b.0].id))
    });
    Ok(scored.into_iter().map(|(i, _)| i).collect())
}

/// How the diagnostic attack loop may use the selector.
/// Mohamed's rule (2026-12-21): experimental and optional,
/// never mandatory. The default is the fixed-offset order;
/// the selector only ever reorders diagnostic discovery
/// probes, and headline / locked-confirmation selection is
/// forbidden in every mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticMode {
    /// Default: fixed-offset probe order, selector unused.
    FixedDefault,
    /// Explicit opt-in experimental ordering for diagnostic
    /// discovery while kill-gate evidence is still failing.
    /// Results are labelled experimental/diagnostic, kill
    /// reasons are reported beside them, and nothing measured
    /// this way enters the headline ruler. This is how attack
    /// data to improve the selector is gathered without
    /// pretending the evidence already passed.
    OptionalExperimental,
    /// Kill-gate evidence passed every clause; ordering may
    /// be applied as the standard diagnostic policy.
    KillGateEnabled,
}

impl DiagnosticMode {
    /// Stable label for reports/audit logs.
    pub fn name(self) -> &'static str {
        match self {
            DiagnosticMode::FixedDefault => "fixed_default",
            DiagnosticMode::OptionalExperimental => "optional_experimental",
            DiagnosticMode::KillGateEnabled => "kill_gate_enabled",
        }
    }
}

/// Optional experimental ordering: same EIG order as
/// [`order_for_purpose`], but gated on explicit opt-in instead
/// of passing kill-gate evidence. Headline and locked
/// confirmation purposes are rejected even with opt-in, a
/// zero `Unknown` prior is rejected, and without opt-in the
/// selector stays off (`SelectorKilled` = keep fixed order).
/// Callers must label any plan produced this way experimental
/// and report the kill reasons beside it.
pub fn order_optional_diagnostic(
    posterior: &Posterior,
    candidates: &[Candidate],
    constraints: &Constraints,
    purpose: SelectionPurpose,
    opt_in: bool,
) -> Result<Vec<usize>, SelectError> {
    if purpose != SelectionPurpose::DiagnosticDiscovery {
        return Err(SelectError::ForbiddenPurpose);
    }
    if !opt_in || posterior.unknown_probability() <= 0.0 {
        return Err(SelectError::SelectorKilled);
    }
    let mut scored: Vec<(usize, f64)> = Vec::new();
    for (i, c) in candidates.iter().enumerate() {
        if !constraints.deficit_branches.is_empty()
            && !constraints.deficit_branches.contains(&c.branch)
        {
            continue;
        }
        if constraints.used_seeds.contains(&c.seed) {
            continue;
        }
        let eig = posterior.expected_information_gain(c)?;
        let score =
            eig - constraints.lambda_cost * c.cost - constraints.mu_shortcut * c.shortcut_risk;
        scored.push((i, score));
    }
    if scored.is_empty() {
        return Err(SelectError::NoFeasibleCandidate);
    }
    scored.sort_by(|a, b| {
        b.1.partial_cmp(&a.1)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| candidates[a.0].id.cmp(&candidates[b.0].id))
    });
    Ok(scored.into_iter().map(|(i, _)| i).collect())
}

/// Calibration harness output: prequential (predict-then-update)
/// scoring of a recorded outcome sequence. This measures how
/// well the declared templates predict; it does not make them
/// calibrated.
#[derive(Clone, Debug)]
pub struct CalibrationReport {
    /// Outcomes scored.
    pub n: usize,
    /// Mean negative log predictive probability (nats).
    pub mean_log_loss: f64,
    /// Mean multi-class Brier score.
    pub mean_brier: f64,
    /// Posterior after the whole sequence.
    pub final_probabilities: Vec<f64>,
}

/// Prequential log-loss/Brier of the posterior predictive over
/// a recorded `(candidate, outcome)` sequence, starting from
/// `posterior` (not mutated). Provider rows must be excluded
/// by the caller before mapping to outcomes.
pub fn prequential_calibration(
    posterior: &Posterior,
    sequence: &[(Candidate, Outcome)],
) -> Result<CalibrationReport, SelectError> {
    let mut post = posterior.clone();
    let mut log_loss = 0.0;
    let mut brier = 0.0;
    for (candidate, outcome) in sequence {
        let pred = post.predictive(candidate)?;
        let o = outcome.index();
        if o >= pred.len() {
            return Err(SelectError::BadOutcome);
        }
        log_loss += -pred[o].max(1e-300).ln();
        brier += pred
            .iter()
            .enumerate()
            .map(|(k, p)| {
                let y = if k == o { 1.0 } else { 0.0 };
                (p - y) * (p - y)
            })
            .sum::<f64>();
        post.update(candidate, *outcome)?;
    }
    let n = sequence.len();
    Ok(CalibrationReport {
        n,
        mean_log_loss: if n > 0 { log_loss / n as f64 } else { f64::NAN },
        mean_brier: if n > 0 { brier / n as f64 } else { f64::NAN },
        final_probabilities: post.probabilities(),
    })
}

/// Base-rate predictor mean log-loss: outcome frequencies from
/// `train_counts` with Laplace `alpha` smoothing, scored on
/// held-out `test` outcomes. The kill gate compares the
/// selector against this, never against zero.
pub fn base_rate_log_loss(
    train_counts: &[usize],
    test: &[Outcome],
    alpha: f64,
) -> Result<f64, SelectError> {
    if train_counts.is_empty() || test.is_empty() || !alpha.is_finite() || alpha <= 0.0 {
        return Err(SelectError::BadOutcome);
    }
    let total: usize = train_counts.iter().sum();
    let denom = total as f64 + alpha * train_counts.len() as f64;
    let mut sum = 0.0;
    for o in test {
        let i = o.index();
        if i >= train_counts.len() {
            return Err(SelectError::BadOutcome);
        }
        sum += -((train_counts[i] as f64 + alpha) / denom).ln();
    }
    Ok(sum / test.len() as f64)
}

/// Selector policy under simulation comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectorPolicy {
    /// DOBS: EIG over the full deviation-outcome alphabet.
    BayesDeviation,
    /// Ablation: EIG/update over strict-vs-rest only.
    BayesPassFailOnly,
    /// Baseline: fixed rotation over candidate probes (the
    /// fixed-offset heuristic's ordering analogue).
    FixedRotation,
}

/// Simulation outcome counts. Template-matched simulation: the
/// true outcome distribution IS the declared template row of
/// the true hypothesis, which favours the selector; a failure
/// here is therefore strong, a pass is only necessary.
#[derive(Clone, Debug)]
pub struct SimulationReport {
    /// Trials run.
    pub trials: usize,
    /// Probe budget per trial.
    pub budget: usize,
    /// Trials whose final argmax is the true hypothesis
    /// (for out-of-model: `Unknown`).
    pub argmax_correct: usize,
    /// Trials that located the truth (argmax = truth with
    /// posterior >= 0.5) at some probe within budget.
    pub located: usize,
    /// Mean probes to locate, unlocated trials capped at budget.
    pub mean_probes_to_locate_capped: f64,
    /// Mean final `Unknown` posterior probability.
    pub mean_unknown_probability: f64,
}

fn sim_candidates(hypotheses: &[Hypothesis], step: u64) -> Vec<Candidate> {
    let mut targets: Vec<Option<String>> = hypotheses
        .iter()
        .filter_map(|h| match h {
            Hypothesis::Weakness(name) => Some(Some(name.clone())),
            _ => None,
        })
        .collect();
    targets.push(None);
    targets
        .into_iter()
        .enumerate()
        .map(|(i, target)| Candidate {
            id: i as u64,
            branch: "diagnostic".into(),
            likelihood: template_likelihood(hypotheses, target.as_deref()),
            targets_pattern: target,
            cost: 0.0,
            shortcut_risk: 0.0,
            seed: 1_000_000 + step * 16 + i as u64,
        })
        .collect()
}

fn collapse_pass_fail(likelihood: &[Vec<u32>]) -> Vec<Vec<u32>> {
    likelihood
        .iter()
        .map(|r| vec![r[0], PER_MILLE - r[0]])
        .collect()
}

struct Lcg(u64);
impl Lcg {
    fn next_f64(&mut self) -> f64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) as f64 / (1u64 << 31) as f64
    }
    fn sample(&mut self, per_mille: &[u32]) -> usize {
        let x = self.next_f64() * PER_MILLE as f64;
        let mut acc = 0.0;
        for (i, v) in per_mille.iter().enumerate() {
            acc += *v as f64;
            if x < acc {
                return i;
            }
        }
        per_mille.len() - 1
    }
}

fn outcome_from_index(i: usize) -> Outcome {
    match i {
        0 => Outcome::Strict,
        1 => Outcome::FormOnly,
        2 => Outcome::ContentLow,
        3 => Outcome::ContentHigh,
        4 => Outcome::PatternMatch,
        _ => Outcome::Other,
    }
}

/// Template-matched simulation for one true hypothesis index.
/// Deterministic given `seed`; no provider calls.
pub fn simulate_template_matched(
    hypotheses: &[Hypothesis],
    true_index: usize,
    policy: SelectorPolicy,
    budget: usize,
    trials: usize,
    seed: u64,
) -> Result<SimulationReport, SelectError> {
    if true_index >= hypotheses.len() {
        return Err(SelectError::BadHypothesisCount);
    }
    let prior = vec![1.0; hypotheses.len()];
    let mut rng = Lcg(seed);
    let (mut correct, mut located, mut probes_sum, mut unknown_sum) = (0, 0, 0usize, 0.0);
    for _ in 0..trials {
        let mut post = Posterior::new(hypotheses.to_vec(), &prior)?;
        let mut located_at = None;
        for step in 0..budget {
            let candidates = sim_candidates(hypotheses, step as u64);
            let chosen = match policy {
                SelectorPolicy::FixedRotation => step % candidates.len(),
                SelectorPolicy::BayesDeviation => {
                    select(&post, &candidates, &Constraints::default())?.candidate_index
                }
                SelectorPolicy::BayesPassFailOnly => {
                    let collapsed: Vec<Candidate> = candidates
                        .iter()
                        .map(|c| Candidate {
                            likelihood: collapse_pass_fail(&c.likelihood),
                            ..c.clone()
                        })
                        .collect();
                    select(&post, &collapsed, &Constraints::default())?.candidate_index
                }
            };
            let cand = &candidates[chosen];
            let o = rng.sample(&cand.likelihood[true_index]);
            match policy {
                SelectorPolicy::BayesPassFailOnly => {
                    post.update_likelihood(
                        &collapse_pass_fail(&cand.likelihood),
                        usize::from(o != 0),
                    )?;
                }
                _ => post.update(cand, outcome_from_index(o))?,
            }
            if located_at.is_none()
                && post.argmax() == true_index
                && post.probabilities()[true_index] >= 0.5
            {
                located_at = Some(step + 1);
            }
        }
        if post.argmax() == true_index {
            correct += 1;
        }
        if let Some(at) = located_at {
            located += 1;
            probes_sum += at;
        } else {
            probes_sum += budget;
        }
        unknown_sum += post.unknown_probability();
    }
    Ok(SimulationReport {
        trials,
        budget,
        argmax_correct: correct,
        located,
        mean_probes_to_locate_capped: if trials > 0 {
            probes_sum as f64 / trials as f64
        } else {
            f64::NAN
        },
        mean_unknown_probability: if trials > 0 {
            unknown_sum / trials as f64
        } else {
            f64::NAN
        },
    })
}

/// Out-of-model simulation: outcomes come from a fixed
/// per-mille distribution that is no hypothesis's template
/// row; the selector still chooses probes by EIG. The kill
/// clause asks whether `Unknown` rises instead of false
/// concentration on a named hypothesis.
pub fn simulate_out_of_model(
    hypotheses: &[Hypothesis],
    true_distribution: &[u32; Outcome::COUNT],
    budget: usize,
    trials: usize,
    seed: u64,
) -> Result<SimulationReport, SelectError> {
    if true_distribution.iter().sum::<u32>() != PER_MILLE {
        return Err(SelectError::BadLikelihood);
    }
    let prior = vec![1.0; hypotheses.len()];
    let unknown_index = hypotheses
        .iter()
        .position(|h| *h == Hypothesis::Unknown)
        .ok_or(SelectError::MissingUnknown)?;
    let mut rng = Lcg(seed);
    let (mut correct, mut located, mut probes_sum, mut unknown_sum) = (0, 0, 0usize, 0.0);
    for _ in 0..trials {
        let mut post = Posterior::new(hypotheses.to_vec(), &prior)?;
        let mut located_at = None;
        for step in 0..budget {
            let candidates = sim_candidates(hypotheses, step as u64);
            let chosen = select(&post, &candidates, &Constraints::default())?.candidate_index;
            let o = rng.sample(true_distribution);
            post.update(&candidates[chosen], outcome_from_index(o))?;
            if located_at.is_none()
                && post.argmax() == unknown_index
                && post.probabilities()[unknown_index] >= 0.5
            {
                located_at = Some(step + 1);
            }
        }
        if post.argmax() == unknown_index {
            correct += 1;
        }
        if let Some(at) = located_at {
            located += 1;
            probes_sum += at;
        } else {
            probes_sum += budget;
        }
        unknown_sum += post.unknown_probability();
    }
    Ok(SimulationReport {
        trials,
        budget,
        argmax_correct: correct,
        located,
        mean_probes_to_locate_capped: if trials > 0 {
            probes_sum as f64 / trials as f64
        } else {
            f64::NAN
        },
        mean_unknown_probability: if trials > 0 {
            unknown_sum / trials as f64
        } else {
            f64::NAN
        },
    })
}

/// Policy under the intent simulation below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntentPolicy {
    /// Fixed rotation over the diagnostic plan candidates.
    FixedRotation,
    /// v1: intent-blind templates (every probe scored matched).
    LevelBlind,
    /// Intent-aware templates, model-averaged over the
    /// strength grid [`STRENGTH_GRID`].
    ModelAveraged,
    /// Ablation: model-averaged but pass/fail outcomes only.
    PassFailModelAveraged,
}

/// Intent simulation report (summed over the five named true
/// types; `Unknown` is never the truth here).
#[derive(Clone, Debug)]
pub struct IntentSimReport {
    /// Trials summed over true types.
    pub trials: usize,
    /// Final marginal argmax = truth.
    pub argmax_correct: usize,
    /// Located (marginal argmax = truth, prob >= 0.5) in budget.
    pub located: usize,
    /// Mean probes to locate, unlocated capped at budget.
    pub mean_probes_to_locate_capped: f64,
}

fn intent_candidates(
    hypotheses: &[Hypothesis],
    step: u64,
    declared: IntentPolicy,
) -> Vec<Candidate> {
    // The real diagnostic plan shape: per pattern an eased, a
    // hardened and an away probe, plus a generic hardened
    // escalation probe. No matched probe is offered, matching
    // `design_targeted_probes`.
    let plan: [(Option<&str>, ProbeKind); 7] = [
        (Some("alpha"), ProbeKind::Eased),
        (Some("alpha"), ProbeKind::Hardened),
        (Some("alpha"), ProbeKind::Away),
        (Some("beta"), ProbeKind::Eased),
        (Some("beta"), ProbeKind::Hardened),
        (Some("beta"), ProbeKind::Away),
        (None, ProbeKind::Hardened),
    ];
    plan.iter()
        .enumerate()
        .map(|(i, (target, kind))| Candidate {
            id: i as u64,
            branch: "diagnostic".into(),
            targets_pattern: target.map(|s| s.to_string()),
            likelihood: match declared {
                IntentPolicy::LevelBlind => template_likelihood(hypotheses, *target),
                _ => template_likelihood_kind(hypotheses, *target, *kind),
            },
            cost: 0.0,
            shortcut_risk: 0.0,
            seed: 2_000_000 + step * 16 + i as u64,
        })
        .collect()
}

/// Simulation where probe intent truly changes outcomes at
/// `true_strength_per_mille` of the declared transform
/// (0 = intent does not matter, 1000 = declared transform is
/// exact, 1400 = effect stronger than declared). The truth is
/// generated from the declared profiles, so this measures
/// robustness to effect-size misspecification, not calibration
/// on real models; the held-out clause still governs that.
/// `gamma` applies optional forgetting after each update;
/// `switch_at` moves the true weakness alpha -> beta mid-trial
/// (drift scenario; located/probes then track the final type
/// only through final argmax, located is not meaningful and
/// callers should read `argmax_correct`).
pub fn simulate_intent_policies(
    policy: IntentPolicy,
    true_strength_per_mille: u32,
    budget: usize,
    trials_per_type: usize,
    seed: u64,
    gamma: f64,
    switch_at: Option<usize>,
) -> Result<IntentSimReport, SelectError> {
    let base = vec![
        Hypothesis::NoWeakness,
        Hypothesis::FormExecution,
        Hypothesis::ContentPlanning,
        Hypothesis::Weakness("alpha".into()),
        Hypothesis::Weakness("beta".into()),
        Hypothesis::Unknown,
    ];
    let declared_hyps = match policy {
        IntentPolicy::ModelAveraged | IntentPolicy::PassFailModelAveraged => {
            expand_strength_grid(&base, &STRENGTH_GRID)
        }
        _ => base.clone(),
    };
    let true_hyps = expand_strength_grid(&base, &[true_strength_per_mille]);
    // Candidate likelihoods are step-invariant (only seeds
    // differ, and selection ignores them here): build once.
    let declared_candidates = intent_candidates(&declared_hyps, 0, policy);
    let collapsed_candidates: Vec<Candidate> = declared_candidates
        .iter()
        .map(|c| Candidate {
            likelihood: collapse_pass_fail(&c.likelihood),
            ..c.clone()
        })
        .collect();
    let true_candidates = intent_candidates(&true_hyps, 0, IntentPolicy::ModelAveraged);
    let (mut correct, mut located, mut probes_sum, mut trials) = (0, 0, 0usize, 0);
    for true_index in 0..5usize {
        let mut rng = Lcg(seed ^ (true_index as u64).wrapping_mul(0x9e37_79b9));
        for _ in 0..trials_per_type {
            trials += 1;
            let prior = vec![1.0; declared_hyps.len()];
            let mut post = Posterior::new(declared_hyps.clone(), &prior)?;
            let mut current = true_index;
            let mut located_at = None;
            for step in 0..budget {
                if switch_at == Some(step) {
                    current = 4; // alpha -> beta drift
                }
                let candidates = &declared_candidates;
                let chosen = match policy {
                    IntentPolicy::FixedRotation => step % candidates.len(),
                    IntentPolicy::PassFailModelAveraged => {
                        select(&post, &collapsed_candidates, &Constraints::default())?
                            .candidate_index
                    }
                    _ => select(&post, candidates, &Constraints::default())?.candidate_index,
                };
                let o = rng.sample(&true_candidates[chosen].likelihood[current]);
                match policy {
                    IntentPolicy::PassFailModelAveraged => {
                        post.update_likelihood(
                            &collapsed_candidates[chosen].likelihood,
                            usize::from(o != 0),
                        )?;
                    }
                    _ => post.update(&candidates[chosen], outcome_from_index(o))?,
                }
                if gamma < 1.0 {
                    post.discount(gamma)?;
                }
                let marginal = if declared_hyps.len() == base.len() {
                    post.probabilities()
                } else {
                    marginal_probabilities(&post, base.len(), STRENGTH_GRID.len())
                };
                let argmax = marginal
                    .iter()
                    .enumerate()
                    .max_by(|a, b| a.1.partial_cmp(b.1).unwrap())
                    .map(|(i, _)| i)
                    .unwrap_or(0);
                if located_at.is_none() && argmax == current && marginal[current] >= 0.5 {
                    located_at = Some(step + 1);
                }
                if step + 1 == budget && argmax == current {
                    correct += 1;
                }
            }
            if let Some(at) = located_at {
                located += 1;
                probes_sum += at;
            } else {
                probes_sum += budget;
            }
        }
    }
    Ok(IntentSimReport {
        trials,
        argmax_correct: correct,
        located,
        mean_probes_to_locate_capped: probes_sum as f64 / trials.max(1) as f64,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hyps() -> Vec<Hypothesis> {
        vec![
            Hypothesis::NoWeakness,
            Hypothesis::FormExecution,
            Hypothesis::Weakness("symmetry".into()),
            Hypothesis::Unknown,
        ]
    }

    fn cand(id: u64, target: Option<&str>, seed: u64) -> Candidate {
        Candidate {
            id,
            branch: "spatial".into(),
            targets_pattern: target.map(|s| s.to_string()),
            likelihood: template_likelihood(&hyps(), target),
            cost: 0.0,
            shortcut_risk: 0.0,
            seed,
        }
    }

    #[test]
    fn posterior_sums_to_one_and_unknown_survives_surprise() {
        let mut post = Posterior::new(hyps(), &[1.0, 1.0, 1.0, 1.0]).unwrap();
        let c = cand(1, Some("symmetry"), 7);
        for _ in 0..20 {
            post.update(&c, Outcome::PatternMatch).unwrap();
        }
        let p = post.probabilities();
        assert!((p.iter().sum::<f64>() - 1.0).abs() < 1e-9);
        assert!(p.iter().all(|x| *x >= 0.0));
        // Weakness(symmetry) wins, Unknown is not zeroed.
        assert_eq!(post.argmax(), 2);
        assert!(p[3] > 0.0);
    }

    #[test]
    fn missing_unknown_and_bad_likelihood_rejected() {
        assert_eq!(
            Posterior::new(vec![Hypothesis::NoWeakness], &[1.0]).unwrap_err(),
            SelectError::MissingUnknown
        );
        let post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        let mut bad = cand(1, None, 1);
        bad.likelihood[0][0] = 0; // below floor and breaks row sum
        assert_eq!(
            post.expected_information_gain(&bad).unwrap_err(),
            SelectError::BadLikelihood
        );
    }

    #[test]
    fn eig_nonnegative_and_zero_for_uninformative() {
        let post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        let informative = cand(1, Some("symmetry"), 1);
        assert!(post.expected_information_gain(&informative).unwrap() > 0.05);
        let mut flat = cand(2, None, 2);
        flat.likelihood = vec![vec![200, 200, 200, 200, 100, 100]; 4];
        assert!(post.expected_information_gain(&flat).unwrap() < 1e-9);
    }

    #[test]
    fn selection_respects_quota_and_used_seeds() {
        let post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        let mut other_branch = cand(1, Some("symmetry"), 11);
        other_branch.branch = "noise".into();
        let used = cand(2, Some("symmetry"), 12);
        let ok = cand(3, None, 13);
        let constraints = Constraints {
            deficit_branches: vec!["spatial".into()],
            used_seeds: vec![12],
            ..Default::default()
        };
        let sel = select(&post, &[other_branch, used, ok], &constraints).unwrap();
        assert_eq!(sel.candidate_index, 2);
        assert_eq!(sel.feasible, 1);
        assert_eq!(sel.selection_probability, 1.0);
    }

    /// Synthetic-model simulation: a model whose true weakness is
    /// symmetry emits PatternMatch on symmetry probes with p=0.55
    /// (template-matched) and mostly Strict elsewhere. DOBS must
    /// identify Weakness(symmetry) within 12 probes, and must ask
    /// symmetry probes more often than the fixed rotation would.
    /// Deterministic LCG, no provider calls.
    #[test]
    fn simulation_identifies_planted_weakness() {
        let mut state = 0x1234_5678u64;
        let mut rand = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as f64 / (1u64 << 31) as f64
        };
        let mut post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        let mut symmetry_asked = 0;
        for step in 0..12u64 {
            let candidates = vec![
                cand(1, Some("symmetry"), 100 + step * 2),
                cand(2, None, 101 + step * 2),
            ];
            let sel = select(&post, &candidates, &Constraints::default()).unwrap();
            let chosen = &candidates[sel.candidate_index];
            let targeted = chosen.targets_pattern.is_some();
            if targeted {
                symmetry_asked += 1;
            }
            let r = rand();
            let outcome = if targeted {
                if r < 0.55 {
                    Outcome::PatternMatch
                } else if r < 0.75 {
                    Outcome::ContentHigh
                } else {
                    Outcome::Strict
                }
            } else if r < 0.7 {
                Outcome::Strict
            } else {
                Outcome::ContentLow
            };
            post.update(chosen, outcome).unwrap();
        }
        assert_eq!(post.argmax(), 2, "probs {:?}", post.probabilities());
        assert!(symmetry_asked >= 6, "asked {symmetry_asked}/12");
    }

    #[test]
    fn outcome_mapping() {
        assert_eq!(Outcome::from_reply(true, 0.0, 0.0, false), Outcome::Strict);
        assert_eq!(
            Outcome::from_reply(false, 0.0, 0.2, false),
            Outcome::FormOnly
        );
        assert_eq!(
            Outcome::from_reply(false, 0.5, 0.0, true),
            Outcome::PatternMatch
        );
        assert_eq!(
            Outcome::from_reply(false, 0.5, 0.0, false),
            Outcome::ContentHigh
        );
    }

    fn passing_evidence() -> KillGateEvidence {
        KillGateEvidence {
            sim_trials: 2000,
            sim_probe_reduction_pct: 20.0,
            sim_accuracy_gain_pp: 0.0,
            heldout_n: 108,
            heldout_logloss_gain: 0.05,
            unknown_mean_probability: 0.9,
            unknown_prior_probability: 0.2,
            ablation_accuracy_gain_pp: 5.0,
            headline_contamination: false,
            selection_probability_logged: true,
            confirmation_selected_by_selector: false,
        }
    }

    #[test]
    fn kill_gate_fails_closed_and_separation_is_absolute() {
        assert!(passing_evidence().enabled());
        // Measured 2026-12-21 evidence (see research note):
        // simulation and held-out clauses fail, ablation passes.
        let measured = KillGateEvidence {
            sim_probe_reduction_pct: 10.21,
            sim_accuracy_gain_pp: 0.70,
            heldout_logloss_gain: -0.566,
            ..passing_evidence()
        };
        let reasons = measured.evaluate();
        assert!(reasons.contains(&KillReason::SimulationGainTooSmall));
        assert!(reasons.contains(&KillReason::HeldOutLogLossNotBetter));
        assert!(!measured.enabled());
        // NaN / undersized evidence fails closed.
        let nan = KillGateEvidence {
            heldout_logloss_gain: f64::NAN,
            ..passing_evidence()
        };
        assert!(nan.evaluate().contains(&KillReason::InsufficientEvidence));
        // Headline / confirmation purposes are forbidden even
        // with passing evidence; diagnostic without evidence is
        // killed; diagnostic with passing evidence runs.
        let post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        let cands = vec![cand(1, Some("symmetry"), 1)];
        for purpose in [
            SelectionPurpose::Headline,
            SelectionPurpose::LockedConfirmation,
        ] {
            assert_eq!(
                select_for_purpose(
                    &post,
                    &cands,
                    &Constraints::default(),
                    purpose,
                    Some(&passing_evidence())
                )
                .unwrap_err(),
                SelectError::ForbiddenPurpose
            );
        }
        assert_eq!(
            select_for_purpose(
                &post,
                &cands,
                &Constraints::default(),
                SelectionPurpose::DiagnosticDiscovery,
                None
            )
            .unwrap_err(),
            SelectError::SelectorKilled
        );
        assert!(select_for_purpose(
            &post,
            &cands,
            &Constraints::default(),
            SelectionPurpose::DiagnosticDiscovery,
            Some(&passing_evidence())
        )
        .is_ok());
        // Zero Unknown prior: killed even with passing evidence,
        // and stays zero after updates (Lean zero-prior theorem).
        let mut zero_unknown = Posterior::new(hyps(), &[1.0, 1.0, 1.0, 0.0]).unwrap();
        zero_unknown.update(&cands[0], Outcome::Other).unwrap();
        assert_eq!(zero_unknown.unknown_probability(), 0.0);
        assert_eq!(
            select_for_purpose(
                &zero_unknown,
                &cands,
                &Constraints::default(),
                SelectionPurpose::DiagnosticDiscovery,
                Some(&passing_evidence())
            )
            .unwrap_err(),
            SelectError::SelectorKilled
        );
    }

    #[test]
    fn calibration_harness_exact_small_case() {
        let post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        let c = cand(1, Some("symmetry"), 7);
        let seq = vec![(c.clone(), Outcome::PatternMatch), (c, Outcome::Strict)];
        let report = prequential_calibration(&post, &seq).unwrap();
        assert_eq!(report.n, 2);
        // First predictive PatternMatch: mean of column
        // (20+20+550+100)/4 per-mille = 0.1725 exactly.
        assert!(report.mean_log_loss > 0.0 && report.mean_log_loss.is_finite());
        assert!((report.final_probabilities.iter().sum::<f64>() - 1.0).abs() < 1e-9);
        // Base rate: train counts [3 strict, 1 other-ish...],
        // Laplace alpha=1 over 6 outcomes.
        let ll = base_rate_log_loss(
            &[31, 2, 5, 16, 0, 0],
            &[Outcome::Strict, Outcome::ContentHigh],
            1.0,
        )
        .unwrap();
        let expected = (-(32.0f64 / 60.0).ln() - (17.0f64 / 60.0).ln()) / 2.0;
        assert!((ll - expected).abs() < 1e-12);
        assert!(base_rate_log_loss(&[1], &[Outcome::Other], 1.0).is_err());
    }

    fn sim_hyps() -> Vec<Hypothesis> {
        vec![
            Hypothesis::NoWeakness,
            Hypothesis::FormExecution,
            Hypothesis::ContentPlanning,
            Hypothesis::Weakness("alpha".into()),
            Hypothesis::Weakness("beta".into()),
            Hypothesis::Unknown,
        ]
    }

    /// Predeclared kill-condition simulation, template-matched
    /// (favours the selector): 5 true weakness types x 400
    /// trials, budgets 20 and 40, DOBS vs fixed rotation vs
    /// pass/fail ablation. Prints exact counts; assertions
    /// encode the measured verdict as a regression, not a hope.
    #[test]
    fn kill_condition_simulation_vs_fixed_and_ablation() {
        let hyps = sim_hyps();
        for budget in [20usize, 40] {
            let (mut d_correct, mut f_correct, mut p_correct) = (0, 0, 0);
            let (mut d_probes, mut f_probes) = (0.0, 0.0);
            for true_index in 0..5 {
                let d = simulate_template_matched(
                    &hyps,
                    true_index,
                    SelectorPolicy::BayesDeviation,
                    budget,
                    400,
                    42,
                )
                .unwrap();
                let f = simulate_template_matched(
                    &hyps,
                    true_index,
                    SelectorPolicy::FixedRotation,
                    budget,
                    400,
                    42,
                )
                .unwrap();
                let p = simulate_template_matched(
                    &hyps,
                    true_index,
                    SelectorPolicy::BayesPassFailOnly,
                    budget,
                    400,
                    42,
                )
                .unwrap();
                println!(
                    "budget={budget} true={} dobs={}/400 probes={:.3} fixed={}/400 probes={:.3} passfail={}/400",
                    hyps[true_index].label(),
                    d.argmax_correct,
                    d.mean_probes_to_locate_capped,
                    f.argmax_correct,
                    f.mean_probes_to_locate_capped,
                    p.argmax_correct
                );
                d_correct += d.argmax_correct;
                f_correct += f.argmax_correct;
                p_correct += p.argmax_correct;
                d_probes += d.mean_probes_to_locate_capped;
                f_probes += f.mean_probes_to_locate_capped;
            }
            let reduction_pct = 100.0 * (f_probes - d_probes) / f_probes;
            let acc_gain_pp = 100.0 * (d_correct as f64 - f_correct as f64) / 2000.0;
            let ablation_pp = 100.0 * (d_correct as f64 - p_correct as f64) / 2000.0;
            println!(
                "budget={budget} TOTAL dobs={d_correct}/2000 fixed={f_correct}/2000 passfail={p_correct}/2000 probe_reduction={reduction_pct:.2}% acc_gain={acc_gain_pp:.2}pp ablation={ablation_pp:.2}pp"
            );
            // Ablation clause passes decisively: deviation
            // outcomes carry real information over pass/fail.
            assert!(ablation_pp > 5.0, "ablation {ablation_pp}pp");
            // Simulation clause vs fixed rotation FAILS its
            // predeclared bar in this template-matched design:
            // neither >=15% fewer probes nor >=10pp accuracy.
            // This is the measured kill verdict; if a future
            // design passes, this assertion must be revisited
            // with the new numbers, not silently relaxed.
            assert!(
                reduction_pct < KILL_MIN_PROBE_REDUCTION_PCT
                    && acc_gain_pp < KILL_MIN_ACCURACY_GAIN_PP,
                "reduction {reduction_pct}% acc gain {acc_gain_pp}pp"
            );
        }
    }

    #[test]
    fn unknown_rises_for_other_heavy_but_not_form_pattern_mix() {
        let hyps = sim_hyps();
        // Out-of-model: mostly Other. Unknown must rise.
        let other = simulate_out_of_model(&hyps, &[50, 50, 50, 100, 50, 700], 20, 400, 7).unwrap();
        println!(
            "oom other-heavy unknown_argmax={}/400 mean_unknown={:.4}",
            other.argmax_correct, other.mean_unknown_probability
        );
        assert!(other.argmax_correct > 200);
        assert!(other.mean_unknown_probability > 1.0 / 6.0 + KILL_MIN_UNKNOWN_RISE);
        // Refutation: an out-of-model mix of FormOnly +
        // PatternMatch is absorbed by named hypotheses;
        // Unknown does NOT dominate. The design as specified
        // does not guarantee Unknown rise for every OOM law.
        let mix = simulate_out_of_model(&hyps, &[50, 400, 50, 50, 400, 50], 20, 400, 7).unwrap();
        println!(
            "oom form+pattern unknown_argmax={}/400 mean_unknown={:.4}",
            mix.argmax_correct, mix.mean_unknown_probability
        );
        assert!(
            mix.argmax_correct < 200,
            "unknown {}/400",
            mix.argmax_correct
        );
    }

    #[test]
    fn adversarial_prior_shift_and_misspecification_refutations() {
        // Adversarial prior: 1e6 on NoWeakness, truth is the
        // symmetry weakness; 3 PatternMatch outcomes (LR 27.5
        // each vs NoWeakness) cannot overcome it. Identification
        // is prior-dependent, not guaranteed.
        let mut post = Posterior::new(hyps(), &[1e6, 1.0, 1.0, 1.0]).unwrap();
        let c = cand(1, Some("symmetry"), 7);
        for _ in 0..3 {
            post.update(&c, Outcome::PatternMatch).unwrap();
        }
        assert_eq!(post.argmax(), 0, "adversarial prior wins at n=3");
        // Distribution shift: weakness present for 10 probes,
        // then model becomes clean; posterior stays stale on
        // the old weakness after 10 strict generic replies.
        let mut post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        for _ in 0..10 {
            post.update(&c, Outcome::PatternMatch).unwrap();
        }
        let generic = cand(2, None, 8);
        for _ in 0..10 {
            post.update(&generic, Outcome::Strict).unwrap();
        }
        assert_eq!(post.argmax(), 2, "stale weakness after shift");
        // Misspecified likelihoods: swap Weakness/Unknown rows;
        // PatternMatch evidence then crowns Unknown. EIG-optimal
        // under wrong templates need not identify truth.
        let mut swapped = cand(3, Some("symmetry"), 9);
        swapped.likelihood.swap(2, 3);
        let mut post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        for _ in 0..5 {
            post.update(&swapped, Outcome::PatternMatch).unwrap();
        }
        assert_eq!(post.argmax(), 3, "misspecification crowns Unknown");
        // Unknown dominance collapse: repeated Other outcomes
        // concentrate on Unknown and remaining EIG shrinks.
        let mut post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        let eig_before = post.expected_information_gain(&c).unwrap();
        for _ in 0..30 {
            post.update(&c, Outcome::Other).unwrap();
        }
        assert_eq!(post.argmax(), 3);
        assert!(post.unknown_probability() > 0.9);
        assert!(post.expected_information_gain(&c).unwrap() < eig_before);
    }

    #[test]
    fn optional_experimental_requires_opt_in_and_never_headline() {
        let post = Posterior::new(hyps(), &[1.0; 4]).unwrap();
        let cands = vec![cand(1, Some("symmetry"), 1), cand(2, None, 2)];
        // No opt-in: selector stays off (fixed order default).
        assert_eq!(
            order_optional_diagnostic(
                &post,
                &cands,
                &Constraints::default(),
                SelectionPurpose::DiagnosticDiscovery,
                false
            )
            .unwrap_err(),
            SelectError::SelectorKilled
        );
        // Opt-in diagnostic: ordering runs, permutation only.
        let order = order_optional_diagnostic(
            &post,
            &cands,
            &Constraints::default(),
            SelectionPurpose::DiagnosticDiscovery,
            true,
        )
        .unwrap();
        let mut sorted = order.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, vec![0, 1]);
        // Headline / confirmation forbidden even with opt-in.
        for purpose in [
            SelectionPurpose::Headline,
            SelectionPurpose::LockedConfirmation,
        ] {
            assert_eq!(
                order_optional_diagnostic(&post, &cands, &Constraints::default(), purpose, true)
                    .unwrap_err(),
                SelectError::ForbiddenPurpose
            );
        }
        assert_eq!(DiagnosticMode::FixedDefault.name(), "fixed_default");
        assert_eq!(
            DiagnosticMode::OptionalExperimental.name(),
            "optional_experimental"
        );
    }

    #[test]
    fn intent_templates_rows_valid_and_strength_zero_is_matched() {
        let base = sim_hyps();
        let expanded = expand_strength_grid(&base, &STRENGTH_GRID);
        assert_eq!(expanded.len(), base.len() * 3);
        for kind in [
            ProbeKind::Matched,
            ProbeKind::Eased,
            ProbeKind::Hardened,
            ProbeKind::Away,
        ] {
            for row in template_likelihood_kind(&expanded, Some("alpha"), kind) {
                assert_eq!(row.iter().sum::<u32>(), PER_MILLE, "{kind:?} {row:?}");
                assert!(row.iter().all(|v| *v >= EPSILON_PER_MILLE));
            }
        }
        // Strength 0 copies: eased/hardened rows equal matched.
        let zero = expand_strength_grid(&base, &[0]);
        assert_eq!(
            template_likelihood_kind(&zero, Some("alpha"), ProbeKind::Eased),
            template_likelihood_kind(&zero, Some("alpha"), ProbeKind::Matched)
        );
        // Away: targeted weakness row becomes other-target row
        // (PatternMatch mass collapses 550 -> 30).
        let away = template_likelihood_kind(&base, Some("alpha"), ProbeKind::Away);
        assert_eq!(away[3][Outcome::PatternMatch.index()], 30);
        let matched = template_likelihood_kind(&base, Some("alpha"), ProbeKind::Matched);
        assert_eq!(matched[3][Outcome::PatternMatch.index()], 550);
        // Marginal sums to 1.
        let post = Posterior::new(expanded.clone(), &vec![1.0; expanded.len()]).unwrap();
        let marginal = marginal_probabilities(&post, base.len(), STRENGTH_GRID.len());
        assert!((marginal.iter().sum::<f64>() - 1.0).abs() < 1e-9);
        assert!(post.unknown_probability() > 0.0);
    }

    /// Intent-effect simulation: truth generated from declared
    /// profiles at several effect sizes. Assertions encode the
    /// measured verdict; exact counts print for the note.
    #[test]
    fn intent_model_averaging_beats_fixed_and_level_blind() {
        for (strength, budget) in [(0u32, 20usize), (600, 20), (1000, 20), (1400, 20)] {
            let fixed = simulate_intent_policies(
                IntentPolicy::FixedRotation,
                strength,
                budget,
                200,
                42,
                1.0,
                None,
            )
            .unwrap();
            let blind = simulate_intent_policies(
                IntentPolicy::LevelBlind,
                strength,
                budget,
                200,
                42,
                1.0,
                None,
            )
            .unwrap();
            let ma = simulate_intent_policies(
                IntentPolicy::ModelAveraged,
                strength,
                budget,
                200,
                42,
                1.0,
                None,
            )
            .unwrap();
            let pf = simulate_intent_policies(
                IntentPolicy::PassFailModelAveraged,
                strength,
                budget,
                200,
                42,
                1.0,
                None,
            )
            .unwrap();
            println!(
                "intent strength={strength} budget={budget} fixed={}/{} p{:.2} blind={} p{:.2} ma={} p{:.2} passfail={} p{:.2}",
                fixed.argmax_correct,
                fixed.trials,
                fixed.mean_probes_to_locate_capped,
                blind.argmax_correct,
                blind.mean_probes_to_locate_capped,
                ma.argmax_correct,
                ma.mean_probes_to_locate_capped,
                pf.argmax_correct,
                pf.mean_probes_to_locate_capped
            );
            // Deviation outcomes still carry the information.
            assert!(ma.argmax_correct > pf.argmax_correct);
            if strength == 0 {
                // No intent effect in truth: model averaging
                // must not collapse vs fixed (strength-0 copies
                // absorb it); small probe overhead is allowed.
                assert!(
                    ma.argmax_correct + 20 >= fixed.argmax_correct,
                    "ma {} fixed {}",
                    ma.argmax_correct,
                    fixed.argmax_correct
                );
            } else {
                // Real intent effect: model-averaged beats
                // fixed on accuracy and probes-to-locate, and
                // level-blind v1 collapses (798/2000 at declared
                // strength) -- intent is the load-bearing feature.
                assert!(ma.argmax_correct > fixed.argmax_correct);
                assert!(ma.argmax_correct > blind.argmax_correct + 100);
            }
        }
    }

    #[test]
    fn discount_forgetting_recovers_switched_weakness_at_a_cost() {
        // Drift: alpha for 20 probes, beta after; budget 40.
        // Only alpha-true trials switch; other types are summed
        // in too, so read the difference, not the level.
        let statik =
            simulate_intent_policies(IntentPolicy::ModelAveraged, 1000, 40, 200, 7, 1.0, Some(20))
                .unwrap();
        let forgetting = simulate_intent_policies(
            IntentPolicy::ModelAveraged,
            1000,
            40,
            200,
            7,
            0.94,
            Some(20),
        )
        .unwrap();
        println!(
            "drift switch static={}/{} gamma0.94={}/{}",
            statik.argmax_correct, statik.trials, forgetting.argmax_correct, forgetting.trials
        );
        assert!(forgetting.argmax_correct > statik.argmax_correct);
        // Bad gamma rejected; zero prior stays zero.
        let mut post = Posterior::new(hyps(), &[1.0, 1.0, 1.0, 0.0]).unwrap();
        assert!(post.discount(0.0).is_err());
        assert!(post.discount(1.5).is_err());
        post.discount(0.9).unwrap();
        assert_eq!(post.unknown_probability(), 0.0);
    }
}
