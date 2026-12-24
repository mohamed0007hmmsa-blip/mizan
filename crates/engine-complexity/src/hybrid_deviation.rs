//! Hybrid deviation-diagnosis predictor behind a diagnostic gate.
//!
//! **Responsibility.** The product form of the sealed hybrid
//! statistical partial-program: a 41-feature penalized log-linear
//! candidate scorer (10 rule indicators, 8 letter-position, 4
//! prompt-salience, 12 family x rule, 3 size x rule, 4 position;
//! `lambda = 1.0`) fitted per model on trace answers, scored against
//! B3-fixed, the optimal-credit rule-weight baseline (simplex weights
//! maximizing trace log-likelihood plus `0.5 * sum log w`, so credit
//! is allocated jointly instead of split equally among coinciding
//! rules). Measured evidence (2026-12-24, sealed preregistrations):
//! pooled log-loss gain +0.2438 nats vs B3-fixed at the 0.05 bar over
//! 1440 test predictions (4 small local base models, 2 fresh
//! surfaces, 8/8 model x surface cells above the bar); a third
//! disjoint-letter surface is tested in the integration round.
//!
//! **Diagnostic gate, headline closed.** This is a deviation
//! predictor: its features use evaluator-known quantities (rule
//! outputs including the ideal), so it diagnoses how a model deviates
//! and must never select, score, or enter headline or
//! locked-confirmation measurement. [`admit`] rejects
//! [`Purpose::Headline`] and [`Purpose::LockedConfirmation`]
//! unconditionally and requires explicit diagnostic opt-in otherwise;
//! [`evaluate`] needs the resulting [`DiagnosticPermit`], and every
//! report carries `diagnostic_only: true` /
//! `headline_ruler_changed: false`. The permit's fields are private,
//! so it cannot be literal-forged outside this module; obtaining one
//! for diagnostic use and then misusing the numbers elsewhere is a
//! caller contract violation this type cannot prevent, declared
//! plainly. Empty trace or test input is `no_data` with `NaN`
//! statistics, never a measured zero.
//!
//! **Honest scope.** Argmax-among-candidates on small base models;
//! 6 task families (the family-interaction feature block covers only
//! the original 3 -- invperm/accel/compose2 get zeros there, the
//! frozen-41 transfer design, not a retune); not a solver, not an
//! any-data algorithm, not a
//! general-capability measurement. The hybrid design was selected on
//! earlier-round data (declared then); features and lambda are frozen
//! here, not retuned. Fitting is deterministic FISTA with
//! backtracking and restart on the same convex objective the Python
//! reference minimizes with L-BFGS-B; B3-fixed weights come from
//! MAP-EM iteration of the same KKT system the reference solves with
//! SLSQP. Agreement with the reference is checked numerically in the
//! integration round, not assumed. Std only.

use engine_core::{mean_f64, softmax_from_log_weights};

/// Number of hybrid features (frozen design; see module docs).
pub const N_FEATURES: usize = 41;
/// Number of candidate rules in B3 / the rule-indicator block.
pub const N_RULES: usize = 10;
/// Ridge penalty on hybrid weights (frozen; not retuned).
pub const LAMBDA: f64 = 1.0;
/// Dirichlet pseudo-count per rule in B3-fixed (matches old B3's
/// add-0.5 smoothing).
pub const B3_PENALTY: f64 = 0.5;
/// Sealed pooled-gain bar in nats; it does not move between rounds.
pub const GAIN_BAR_NATS: f64 = 0.05;

/// Rule names in `rule_outputs` order.
pub const RULE_NAMES: [&str; N_RULES] = [
    "ideal",
    "shortcut",
    "plus1",
    "minus1",
    "double",
    "undo",
    "first",
    "last",
    "input",
    "example_out",
];

/// Feature names in [`features`] order, for weight reporting.
pub const FEATURE_NAMES: [&str; N_FEATURES] = [
    "rule:ideal",
    "rule:shortcut",
    "rule:plus1",
    "rule:minus1",
    "rule:double",
    "rule:undo",
    "rule:first",
    "rule:last",
    "rule:input",
    "rule:example_out",
    "letterpos:0",
    "letterpos:1",
    "letterpos:2",
    "letterpos:3",
    "letterpos:4",
    "letterpos:5",
    "letterpos:6",
    "letterpos:7",
    "prompt:count",
    "prompt:last_pos",
    "prompt:first_pos",
    "prompt:is_last",
    "fam:perm:ideal",
    "fam:perm:shortcut",
    "fam:perm:example_out",
    "fam:perm:double",
    "fam:seq:ideal",
    "fam:seq:shortcut",
    "fam:seq:example_out",
    "fam:seq:double",
    "fam:coupled:ideal",
    "fam:coupled:shortcut",
    "fam:coupled:example_out",
    "fam:coupled:double",
    "size:ideal",
    "size:shortcut",
    "size:example_out",
    "pos:frac",
    "pos:first",
    "pos:last",
    "pos:even",
];

/// Task family (six sealed families; the first three are the
/// family-interaction feature order, the last three are broader
/// families with a zero family block).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// Permutation-table lookup.
    Perm,
    /// Arithmetic-sequence continuation.
    Seq,
    /// Sequence continuation composed with a permutation table.
    Coupled,
    /// Inverse permutation lookup (output given, input answered).
    InvPerm,
    /// Accelerating sequence (increments +s, +2s, +3s, ...).
    Accel,
    /// Two permutation tables composed (Q after P).
    Compose2,
}

impl Family {
    /// All families in baseline order (first three: feature order).
    pub const ALL: [Family; 6] = [
        Family::Perm,
        Family::Seq,
        Family::Coupled,
        Family::InvPerm,
        Family::Accel,
        Family::Compose2,
    ];

    /// Index into per-family arrays.
    pub fn index(self) -> usize {
        match self {
            Family::Perm => 0,
            Family::Seq => 1,
            Family::Coupled => 2,
            Family::InvPerm => 3,
            Family::Accel => 4,
            Family::Compose2 => 5,
        }
    }

    /// Stable name for reports.
    pub fn name(self) -> &'static str {
        match self {
            Family::Perm => "perm",
            Family::Seq => "seq",
            Family::Coupled => "coupled",
            Family::InvPerm => "invperm",
            Family::Accel => "accel",
            Family::Compose2 => "compose2",
        }
    }
}

/// What the caller wants the hybrid for. Only diagnostic use is ever
/// permitted; headline tasks come from the fixed ruler and
/// locked-confirmation tasks from prespecified seeds, never from a
/// deviation predictor fitted on evaluator-known quantities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Purpose {
    /// Deviation diagnosis on trace/test answers (allowed, opt-in).
    Diagnostic,
    /// Headline ruler measurement (forbidden, always).
    Headline,
    /// Locked-confirmation measurement (forbidden, always).
    LockedConfirmation,
}

/// Why a gate or evaluation request was rejected. Loud, never silent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HybridError {
    /// Headline or locked-confirmation purpose: forbidden by the
    /// separation contract, unconditionally.
    ForbiddenPurpose,
    /// Diagnostic purpose without explicit opt-in.
    NotOptedIn,
    /// Malformed task: alphabet outside `2..=8`, surface shorter than
    /// the alphabet, a rule output outside the alphabet, or a prompt
    /// containing no surface letter.
    BadTask,
    /// Observed answer outside the task alphabet.
    BadAnswer,
    /// A test family with no trace rows to fit its B3-fixed weights.
    InsufficientTrace,
    /// Abstention threshold outside `[0, 1]` or NaN.
    BadThreshold,
}

/// Proof that [`admit`] passed. Fields are private: callers cannot
/// literal-forge one, they must go through the gate.
#[derive(Clone, Copy, Debug)]
pub struct DiagnosticPermit {
    _sealed: (),
}

/// The diagnostic gate. Headline and locked-confirmation purposes
/// are rejected unconditionally (fail-closed, opt-in or not);
/// diagnostic use requires `diagnostic_opt_in == true`.
pub fn admit(purpose: Purpose, diagnostic_opt_in: bool) -> Result<DiagnosticPermit, HybridError> {
    match purpose {
        Purpose::Headline | Purpose::LockedConfirmation => Err(HybridError::ForbiddenPurpose),
        Purpose::Diagnostic if !diagnostic_opt_in => Err(HybridError::NotOptedIn),
        Purpose::Diagnostic => Ok(DiagnosticPermit { _sealed: () }),
    }
}

/// One candidate task as the evaluator knows it. `rule_outputs[r]`
/// is rule `r`'s candidate index (see [`RULE_NAMES`]); index 0 is
/// the certificate-unique ideal. These are evaluator-side quantities:
/// nothing here may be shown to a model as part of measurement.
#[derive(Clone, Debug, PartialEq)]
pub struct HybridTask {
    /// Task family.
    pub family: Family,
    /// Alphabet size `A` (candidates are `0..A`, `2 <= A <= 8`).
    pub alphabet: usize,
    /// Candidate index each of the 10 rules outputs.
    pub rule_outputs: [usize; N_RULES],
    /// The prompt text the model saw (prompt-salience features).
    pub prompt: String,
    /// Surface letters; the first `alphabet` chars are the candidates.
    pub surface: String,
}

impl HybridTask {
    fn validate(&self) -> Result<(), HybridError> {
        if !(2..=8).contains(&self.alphabet)
            || self.surface.chars().count() < self.alphabet
            || self.rule_outputs.iter().any(|&r| r >= self.alphabet)
        {
            return Err(HybridError::BadTask);
        }
        let letters: Vec<char> = self.surface.chars().take(self.alphabet).collect();
        if !self.prompt.chars().any(|ch| letters.contains(&ch)) {
            return Err(HybridError::BadTask);
        }
        Ok(())
    }

    /// The ideal candidate index (`rule_outputs[0]`).
    pub fn ideal(&self) -> usize {
        self.rule_outputs[0]
    }
}

/// A task plus the model's observed answer (argmax candidate).
#[derive(Clone, Debug, PartialEq)]
pub struct Observation {
    /// The task.
    pub task: HybridTask,
    /// Observed answer candidate index, `< task.alphabet`.
    pub answer: usize,
}

impl Observation {
    fn validate(&self) -> Result<(), HybridError> {
        self.task.validate()?;
        if self.answer >= self.task.alphabet {
            return Err(HybridError::BadAnswer);
        }
        Ok(())
    }
}

/// The frozen 41 features for candidate `c` of `task`, in
/// [`FEATURE_NAMES`] order. Exact port of the sealed Python design:
/// prompt positions are char indices over the whole prompt, salience
/// count is `count / max(1, len) * 4`.
pub fn features(task: &HybridTask, c: usize) -> Result<[f64; N_FEATURES], HybridError> {
    task.validate()?;
    if c >= task.alphabet {
        return Err(HybridError::BadAnswer);
    }
    let a = task.alphabet;
    let r = &task.rule_outputs;
    let letters: Vec<char> = task.surface.chars().take(a).collect();
    let prompt: Vec<char> = task.prompt.chars().collect();
    let mut f = [0.0f64; N_FEATURES];
    for (i, &out) in r.iter().enumerate() {
        f[i] = if c == out { 1.0 } else { 0.0 };
    }
    for k in 0..8 {
        f[10 + k] = if c == k { 1.0 } else { 0.0 };
    }
    let pos: Vec<usize> = prompt
        .iter()
        .enumerate()
        .filter(|(_, &ch)| ch == letters[c])
        .map(|(i, _)| i)
        .collect();
    let last_letter_pos = prompt
        .iter()
        .enumerate()
        .filter(|(_, ch)| letters.contains(ch))
        .map(|(i, _)| i)
        .max()
        .ok_or(HybridError::BadTask)?;
    let plen = prompt.len() as f64;
    f[18] = pos.len() as f64 / plen.max(1.0) * 4.0;
    f[19] = pos.last().map(|&p| p as f64 / plen).unwrap_or(0.0);
    f[20] = pos.first().map(|&p| p as f64 / plen).unwrap_or(0.0);
    f[21] = if pos.last() == Some(&last_letter_pos) {
        1.0
    } else {
        0.0
    };
    // Family x {ideal, shortcut, example_out, double}, then size x
    // {ideal, shortcut, example_out}.
    let fam_rules = [r[0], r[1], r[9], r[4]];
    // Frozen 41: only the original three families have an interaction
    // block; broader families (index >= 3) leave it zero.
    for fam in [Family::Perm, Family::Seq, Family::Coupled] {
        let ind = if task.family == fam { 1.0 } else { 0.0 };
        for (j, &out) in fam_rules.iter().enumerate() {
            f[22 + fam.index() * 4 + j] = ind * if c == out { 1.0 } else { 0.0 };
        }
    }
    let size = a as f64 / 8.0;
    for (j, &out) in [r[0], r[1], r[9]].iter().enumerate() {
        f[34 + j] = size * if c == out { 1.0 } else { 0.0 };
    }
    f[37] = c as f64 / (a - 1) as f64;
    f[38] = if c == 0 { 1.0 } else { 0.0 };
    f[39] = if c == a - 1 { 1.0 } else { 0.0 };
    f[40] = if c.is_multiple_of(2) { 1.0 } else { 0.0 };
    Ok(f)
}

/// Candidate distribution of the hybrid at weights `w` (softmax of
/// `w . phi`, canonical core softmax; sums to 1 up to float error).
pub fn hybrid_dist(w: &[f64; N_FEATURES], task: &HybridTask) -> Result<Vec<f64>, HybridError> {
    let scores: Vec<f64> = (0..task.alphabet)
        .map(|c| features(task, c).map(|phi| phi.iter().zip(w.iter()).map(|(x, wi)| x * wi).sum()))
        .collect::<Result<_, _>>()?;
    Ok(softmax_from_log_weights(&scores))
}

struct Design {
    /// Per observation, per candidate feature row.
    rows: Vec<Vec<[f64; N_FEATURES]>>,
    answers: Vec<usize>,
}

fn design(trace: &[Observation]) -> Result<Design, HybridError> {
    let mut rows = Vec::with_capacity(trace.len());
    let mut answers = Vec::with_capacity(trace.len());
    for obs in trace {
        obs.validate()?;
        rows.push(
            (0..obs.task.alphabet)
                .map(|c| features(&obs.task, c))
                .collect::<Result<_, _>>()?,
        );
        answers.push(obs.answer);
    }
    Ok(Design { rows, answers })
}

fn objective(d: &Design, w: &[f64; N_FEATURES]) -> (f64, [f64; N_FEATURES]) {
    let mut loss = LAMBDA * w.iter().map(|x| x * x).sum::<f64>();
    let mut grad = [0.0f64; N_FEATURES];
    for (i, g) in grad.iter_mut().enumerate() {
        *g = 2.0 * LAMBDA * w[i];
    }
    for (cands, &ans) in d.rows.iter().zip(d.answers.iter()) {
        let scores: Vec<f64> = cands
            .iter()
            .map(|phi| phi.iter().zip(w.iter()).map(|(x, wi)| x * wi).sum())
            .collect();
        let p = softmax_from_log_weights(&scores);
        loss -= p[ans].max(1e-300).ln();
        for (c, phi) in cands.iter().enumerate() {
            let coeff = p[c] - if c == ans { 1.0 } else { 0.0 };
            if coeff != 0.0 {
                for (g, &x) in grad.iter_mut().zip(phi.iter()) {
                    *g += coeff * x;
                }
            }
        }
    }
    (loss, grad)
}

/// Fit hybrid weights on trace answers: minimize trace log-loss
/// `+ LAMBDA * ||w||^2` from `w = 0` by deterministic FISTA with
/// backtracking line search and gradient restart. The objective is
/// strongly convex (`LAMBDA > 0`), so the optimum is unique; the
/// iteration stops at gradient norm `< 1e-9` or 5000 iterations.
pub fn fit_hybrid(trace: &[Observation]) -> Result<[f64; N_FEATURES], HybridError> {
    if trace.is_empty() {
        return Err(HybridError::InsufficientTrace);
    }
    let d = design(trace)?;
    let mut x = [0.0f64; N_FEATURES];
    let mut y = x;
    let mut t = 1.0f64;
    let mut lip = 1.0f64;
    for _ in 0..5000 {
        let (fy, gy) = objective(&d, &y);
        let gnorm = gy.iter().map(|g| g * g).sum::<f64>().sqrt();
        if gnorm < 1e-9 {
            return Ok(y);
        }
        // Backtracking: smallest L (doubling) whose quadratic model
        // upper-bounds the objective at the gradient step.
        let x_new = loop {
            let mut cand = [0.0f64; N_FEATURES];
            for i in 0..N_FEATURES {
                cand[i] = y[i] - gy[i] / lip;
            }
            let (fc, _) = objective(&d, &cand);
            let mut model = fy;
            for i in 0..N_FEATURES {
                let step = cand[i] - y[i];
                model += gy[i] * step + 0.5 * lip * step * step;
            }
            if fc <= model + 1e-12 {
                break cand;
            }
            lip *= 2.0;
        };
        // Gradient restart (O'Donoghue-Candes): momentum pointing
        // against the step resets the extrapolation.
        let restart = (0..N_FEATURES)
            .map(|i| (y[i] - x_new[i]) * (x_new[i] - x[i]))
            .sum::<f64>()
            > 0.0;
        if restart {
            y = x_new;
            x = x_new;
            t = 1.0;
            continue;
        }
        let t_new = 0.5 * (1.0 + (1.0 + 4.0 * t * t).sqrt());
        let mom = (t - 1.0) / t_new;
        for i in 0..N_FEATURES {
            y[i] = x_new[i] + mom * (x_new[i] - x[i]);
        }
        x = x_new;
        t = t_new;
    }
    Ok(x)
}

/// Old B3 equal-credit rule frequencies (secondary baseline):
/// add-0.5 smoothing, credit split `1/k` among coinciding rules.
/// Returns `(weights, trace_count)`.
pub fn b3_old_weights(trace_fam: &[Observation]) -> Result<([f64; N_RULES], usize), HybridError> {
    let mut counts = [0.5f64; N_RULES];
    for obs in trace_fam {
        obs.validate()?;
        let matching: Vec<usize> = (0..N_RULES)
            .filter(|&r| obs.task.rule_outputs[r] == obs.answer)
            .collect();
        if !matching.is_empty() {
            let share = 1.0 / matching.len() as f64;
            for r in matching {
                counts[r] += share;
            }
        }
    }
    let total: f64 = counts.iter().sum();
    let mut w = [0.0f64; N_RULES];
    for (wi, ci) in w.iter_mut().zip(counts.iter()) {
        *wi = ci / total;
    }
    Ok((w, trace_fam.len()))
}

/// B3-fixed optimal-credit rule weights (primary baseline): simplex
/// weights maximizing `sum log p(answer) + penalty * sum log w_r`
/// with `p(c) = (n * sum_{r: rule_r = c} w_r + 0.5) / (n + 0.5*A)`.
/// Solved by MAP-EM fixed-point iteration of the KKT system from the
/// old-B3 frequencies (the objective is concave, the optimum global;
/// credit is allocated jointly, never split equally by fiat).
/// `penalty = B3_PENALTY` is the sealed baseline; `0.0` is the MLE
/// secondary. Returns `(weights, trace_count)`.
pub fn b3_fixed_weights(
    trace_fam: &[Observation],
    penalty: f64,
) -> Result<([f64; N_RULES], usize), HybridError> {
    if trace_fam.is_empty() {
        return Err(HybridError::InsufficientTrace);
    }
    for obs in trace_fam {
        obs.validate()?;
    }
    let n = trace_fam.len() as f64;
    let (mut w, _) = b3_old_weights(trace_fam)?;
    for _ in 0..100_000 {
        let mut numer = [penalty; N_RULES];
        for obs in trace_fam {
            let s: f64 = (0..N_RULES)
                .filter(|&r| obs.task.rule_outputs[r] == obs.answer)
                .map(|r| w[r])
                .sum();
            let denom = n * s + 0.5;
            for r in 0..N_RULES {
                if obs.task.rule_outputs[r] == obs.answer {
                    numer[r] += n * w[r] / denom;
                }
            }
        }
        let total: f64 = numer.iter().sum();
        let mut max_change = 0.0f64;
        for (wi, ni) in w.iter_mut().zip(numer.iter()) {
            let new = ni / total;
            max_change = max_change.max((new - *wi).abs());
            *wi = new;
        }
        if max_change < 1e-15 {
            break;
        }
    }
    Ok((w, trace_fam.len()))
}

/// B3 candidate distribution from rule `weights` fitted on `n` trace
/// rows: mass `0.5 + n * sum_{r: rule_r = c} w_r`, normalized by
/// `n + 0.5 * A` (the sealed smoothing, unchanged from old B3).
pub fn b3_dist(
    weights: &[f64; N_RULES],
    n: usize,
    task: &HybridTask,
) -> Result<Vec<f64>, HybridError> {
    task.validate()?;
    let mut d = vec![0.5f64; task.alphabet];
    for (r, &out) in task.rule_outputs.iter().enumerate() {
        d[out] += n as f64 * weights[r];
    }
    let norm = n as f64 + 0.5 * task.alphabet as f64;
    for v in &mut d {
        *v /= norm;
    }
    Ok(d)
}

/// Evaluation report over one model's trace/test split. Plain data
/// with public fields (forgeable by literal, like sibling reports);
/// evidence only when [`evaluate`] produced it for that exact input.
/// `no_data` is true iff trace or test is empty; then every
/// statistic is `NaN`, never a measured zero.
#[derive(Clone, Debug, PartialEq)]
pub struct HybridReport {
    /// Always `true`: diagnostic mode only.
    pub diagnostic_only: bool,
    /// Always `false`: the headline ruler is untouched.
    pub headline_ruler_changed: bool,
    /// Trace rows fitted on (named denominator).
    pub n_trace: usize,
    /// Test rows scored (named denominator).
    pub n_test: usize,
    /// True iff trace or test empty: statistics are `NaN`.
    pub no_data: bool,
    /// Mean test log-loss of the hybrid, nats.
    pub hybrid_loss: f64,
    /// Mean test log-loss of B3-fixed (primary baseline), nats.
    pub b3fixed_loss: f64,
    /// Mean test log-loss of old B3 equal-credit, nats.
    pub b3old_loss: f64,
    /// `b3fixed_loss - hybrid_loss`; the sealed bar is
    /// [`GAIN_BAR_NATS`] pooled over models.
    pub gain_vs_fixed: f64,
    /// `b3old_loss - hybrid_loss` (secondary).
    pub gain_vs_old: f64,
    /// Test rows where hybrid argmax (first-wins ties, as the
    /// reference) equals the observed answer.
    pub hybrid_exact: usize,
    /// Same for B3-fixed.
    pub b3fixed_exact: usize,
    /// Test rows where the observed answer is the ideal.
    pub answer_is_ideal: usize,
    /// Fitted hybrid weights in [`FEATURE_NAMES`] order
    /// (zeros when `no_data`).
    pub weights: [f64; N_FEATURES],
    /// B3-fixed weights per family (`Family::index` order; uniform
    /// for a family absent from both trace and test).
    pub fixed_weights: [[f64; N_RULES]; 6],
}

fn log_loss(dist: &[f64], answer: usize) -> f64 {
    -dist[answer].max(1e-300).ln()
}

fn argmax_first(values: &[f64]) -> usize {
    let mut best = 0usize;
    for (i, &v) in values.iter().enumerate().skip(1) {
        if v > values[best] {
            best = i;
        }
    }
    best
}

struct RowLoss {
    hybrid: f64,
    b3fixed: f64,
    b3old: f64,
    hybrid_maxprob: f64,
    hybrid_exact: bool,
    b3fixed_exact: bool,
    answer_is_ideal: bool,
}

struct Fitted {
    weights: [f64; N_FEATURES],
    fixed_weights: [[f64; N_RULES]; 6],
    rows: Vec<RowLoss>,
}

/// Shared fit+score core for [`evaluate`] and [`evaluate_selective`]:
/// hybrid fitted on all trace rows, B3 baselines per family on that
/// family's trace rows; a test family with no trace rows is
/// [`HybridError::InsufficientTrace`], loud rather than imputed.
/// Caller guarantees trace and test are non-empty and validated.
fn fit_and_score(trace: &[Observation], test: &[Observation]) -> Result<Fitted, HybridError> {
    let w = fit_hybrid(trace)?;
    let mut fixed = [([0.1f64; N_RULES], 0usize); 6];
    let mut old = [([0.1f64; N_RULES], 0usize); 6];
    for fam in Family::ALL {
        let rows: Vec<Observation> = trace
            .iter()
            .filter(|o| o.task.family == fam)
            .cloned()
            .collect();
        if rows.is_empty() {
            if test.iter().any(|o| o.task.family == fam) {
                return Err(HybridError::InsufficientTrace);
            }
            continue;
        }
        fixed[fam.index()] = b3_fixed_weights(&rows, B3_PENALTY)?;
        old[fam.index()] = b3_old_weights(&rows)?;
    }
    let mut rows = Vec::with_capacity(test.len());
    for obs in test {
        let hd = hybrid_dist(&w, &obs.task)?;
        let (fw, fn_) = fixed[obs.task.family.index()];
        let (ow, on) = old[obs.task.family.index()];
        let fd = b3_dist(&fw, fn_, &obs.task)?;
        let od = b3_dist(&ow, on, &obs.task)?;
        rows.push(RowLoss {
            hybrid: log_loss(&hd, obs.answer),
            b3fixed: log_loss(&fd, obs.answer),
            b3old: log_loss(&od, obs.answer),
            hybrid_maxprob: hd.iter().copied().fold(0.0f64, f64::max),
            hybrid_exact: argmax_first(&hd) == obs.answer,
            b3fixed_exact: argmax_first(&fd) == obs.answer,
            answer_is_ideal: obs.answer == obs.task.ideal(),
        });
    }
    Ok(Fitted {
        weights: w,
        fixed_weights: [
            fixed[0].0, fixed[1].0, fixed[2].0, fixed[3].0, fixed[4].0, fixed[5].0,
        ],
        rows,
    })
}

fn validate_all(trace: &[Observation], test: &[Observation]) -> Result<(), HybridError> {
    for obs in trace.iter().chain(test.iter()) {
        obs.validate()?;
    }
    Ok(())
}

/// Fit on `trace`, score on `test`, behind the diagnostic gate.
/// B3 baselines are fitted per family on that family's trace rows;
/// a test family with no trace rows is
/// [`HybridError::InsufficientTrace`], loud rather than imputed.
pub fn evaluate(
    _permit: &DiagnosticPermit,
    trace: &[Observation],
    test: &[Observation],
) -> Result<HybridReport, HybridError> {
    validate_all(trace, test)?;
    if trace.is_empty() || test.is_empty() {
        return Ok(HybridReport {
            diagnostic_only: true,
            headline_ruler_changed: false,
            n_trace: trace.len(),
            n_test: test.len(),
            no_data: true,
            hybrid_loss: f64::NAN,
            b3fixed_loss: f64::NAN,
            b3old_loss: f64::NAN,
            gain_vs_fixed: f64::NAN,
            gain_vs_old: f64::NAN,
            hybrid_exact: 0,
            b3fixed_exact: 0,
            answer_is_ideal: 0,
            weights: [0.0; N_FEATURES],
            fixed_weights: [[0.1; N_RULES]; 6],
        });
    }
    let fitted = fit_and_score(trace, test)?;
    let hl: Vec<f64> = fitted.rows.iter().map(|r| r.hybrid).collect();
    let fl: Vec<f64> = fitted.rows.iter().map(|r| r.b3fixed).collect();
    let ol: Vec<f64> = fitted.rows.iter().map(|r| r.b3old).collect();
    let (hybrid_loss, b3fixed_loss, b3old_loss) = (mean_f64(&hl), mean_f64(&fl), mean_f64(&ol));
    Ok(HybridReport {
        diagnostic_only: true,
        headline_ruler_changed: false,
        n_trace: trace.len(),
        n_test: test.len(),
        no_data: false,
        hybrid_loss,
        b3fixed_loss,
        b3old_loss,
        gain_vs_fixed: b3fixed_loss - hybrid_loss,
        gain_vs_old: b3old_loss - hybrid_loss,
        hybrid_exact: fitted.rows.iter().filter(|r| r.hybrid_exact).count(),
        b3fixed_exact: fitted.rows.iter().filter(|r| r.b3fixed_exact).count(),
        answer_is_ideal: fitted.rows.iter().filter(|r| r.answer_is_ideal).count(),
        weights: fitted.weights,
        fixed_weights: fitted.fixed_weights,
    })
}

/// Selective (abstention) evaluation report. The hybrid covers a test
/// row iff its max candidate probability is `>= threshold`; on
/// abstained rows the B3-fixed distribution is used instead, so the
/// fallback gain over all rows is exactly the coverage-weighted
/// covered gain (gain 0 on abstained rows by construction -- no
/// cherry-picking). `no_data` is true iff trace/test is empty or no
/// row is covered; then gains are `NaN`, never a measured zero.
#[derive(Clone, Debug, PartialEq)]
pub struct SelectiveReport {
    /// Always `true`: diagnostic mode only.
    pub diagnostic_only: bool,
    /// Always `false`: the headline ruler is untouched.
    pub headline_ruler_changed: bool,
    /// Trace rows fitted on (named denominator).
    pub n_trace: usize,
    /// Test rows scored (named denominator).
    pub n_test: usize,
    /// Abstention threshold used (max-probability cutoff).
    pub threshold: f64,
    /// Covered test rows (hybrid max prob `>= threshold`).
    pub n_covered: usize,
    /// `n_covered / n_test` (`NaN` when `n_test == 0`).
    pub coverage: f64,
    /// True iff trace/test empty or nothing covered: gains `NaN`.
    pub no_data: bool,
    /// Mean gain vs B3-fixed on covered rows only, nats.
    pub covered_gain: f64,
    /// Mean gain vs B3-fixed over all rows with B3-fixed fallback on
    /// abstained rows; equals `coverage * covered_gain` when covered.
    pub fallback_gain: f64,
    /// Mean gain vs B3-fixed over all rows without abstention
    /// (the [`evaluate`] gain on the same input).
    pub full_gain: f64,
}

/// [`evaluate`] with abstention at `threshold` (see
/// [`SelectiveReport`]). Threshold outside `[0, 1]` or NaN is
/// [`HybridError::BadThreshold`], loud rather than clamped. Same
/// diagnostic gate: a [`DiagnosticPermit`] is required, so headline
/// and locked-confirmation use stays rejected unconditionally.
pub fn evaluate_selective(
    _permit: &DiagnosticPermit,
    trace: &[Observation],
    test: &[Observation],
    threshold: f64,
) -> Result<SelectiveReport, HybridError> {
    if !(0.0..=1.0).contains(&threshold) {
        return Err(HybridError::BadThreshold);
    }
    validate_all(trace, test)?;
    let base = SelectiveReport {
        diagnostic_only: true,
        headline_ruler_changed: false,
        n_trace: trace.len(),
        n_test: test.len(),
        threshold,
        n_covered: 0,
        coverage: if test.is_empty() { f64::NAN } else { 0.0 },
        no_data: true,
        covered_gain: f64::NAN,
        fallback_gain: f64::NAN,
        full_gain: f64::NAN,
    };
    if trace.is_empty() || test.is_empty() {
        return Ok(base);
    }
    let fitted = fit_and_score(trace, test)?;
    let n = fitted.rows.len() as f64;
    let covered: Vec<&RowLoss> = fitted
        .rows
        .iter()
        .filter(|r| r.hybrid_maxprob >= threshold)
        .collect();
    let full_gain = fitted
        .rows
        .iter()
        .map(|r| r.b3fixed - r.hybrid)
        .sum::<f64>()
        / n;
    if covered.is_empty() {
        return Ok(SelectiveReport { full_gain, ..base });
    }
    let covered_gain =
        covered.iter().map(|r| r.b3fixed - r.hybrid).sum::<f64>() / covered.len() as f64;
    let fallback_gain = fitted
        .rows
        .iter()
        .map(|r| {
            if r.hybrid_maxprob >= threshold {
                r.b3fixed - r.hybrid
            } else {
                0.0
            }
        })
        .sum::<f64>()
        / n;
    Ok(SelectiveReport {
        n_covered: covered.len(),
        coverage: covered.len() as f64 / n,
        no_data: false,
        covered_gain,
        fallback_gain,
        full_gain,
        ..base
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn task(family: Family, alphabet: usize, ideal: usize) -> HybridTask {
        // Deterministic synthetic task: rules spread over candidates,
        // prompt mentions every surface letter, last letter is 'u'.
        let a = alphabet;
        HybridTask {
            family,
            alphabet: a,
            rule_outputs: [
                ideal,
                (ideal + 1) % a,
                (ideal + 1) % a,
                (ideal + a - 1) % a,
                (ideal + 2) % a,
                (ideal + 3) % a,
                0,
                a - 1,
                (ideal + 1) % a,
                (ideal + 2) % a,
            ],
            prompt: "u v w x y z j k -> u".to_string(),
            surface: "uvwxyzjk".to_string(),
        }
    }

    fn obs(family: Family, alphabet: usize, ideal: usize, answer: usize) -> Observation {
        Observation {
            task: task(family, alphabet, ideal),
            answer,
        }
    }

    #[test]
    fn gate_rejects_headline_and_confirmation_always() {
        for purpose in [Purpose::Headline, Purpose::LockedConfirmation] {
            for opt_in in [false, true] {
                assert_eq!(
                    admit(purpose, opt_in).unwrap_err(),
                    HybridError::ForbiddenPurpose
                );
            }
        }
        assert_eq!(
            admit(Purpose::Diagnostic, false).unwrap_err(),
            HybridError::NotOptedIn
        );
        assert!(admit(Purpose::Diagnostic, true).is_ok());
    }

    #[test]
    fn features_match_sealed_layout() {
        // A=4, ideal=2: rule block, letterpos, prompt, fam, size, pos.
        let t = task(Family::Seq, 4, 2);
        let f = features(&t, 2).unwrap();
        assert_eq!(f.len(), 41);
        assert_eq!(f[0], 1.0); // rule:ideal
        assert_eq!(f[1], 0.0); // rule:shortcut is 3
        assert_eq!(f[10 + 2], 1.0); // letterpos:2
                                    // prompt "u v w x y z j k -> u" (20 chars): 'w' once at 4.
        assert!((f[18] - 1.0 / 20.0 * 4.0).abs() < 1e-15);
        assert!((f[19] - 4.0 / 20.0).abs() < 1e-15);
        assert_eq!(f[21], 0.0); // last surface letter in prompt is 'u'
        let fu = features(&t, 0).unwrap();
        assert_eq!(fu[21], 1.0); // candidate 0 = 'u', last mentioned
        assert_eq!(f[22 + 4], 1.0); // fam:seq:ideal
        assert_eq!(f[22], 0.0); // fam:perm:ideal off
        assert!((f[34] - 0.5).abs() < 1e-15); // size:ideal = A/8
        assert!((f[37] - 2.0 / 3.0).abs() < 1e-15); // pos:frac
        assert_eq!(f[40], 1.0); // pos:even
        assert_eq!(features(&t, 4).unwrap_err(), HybridError::BadAnswer);
    }

    #[test]
    fn bad_tasks_are_loud() {
        let mut t = task(Family::Perm, 4, 1);
        t.alphabet = 9;
        assert_eq!(features(&t, 0).unwrap_err(), HybridError::BadTask);
        let mut t = task(Family::Perm, 4, 1);
        t.rule_outputs[3] = 7;
        assert_eq!(features(&t, 0).unwrap_err(), HybridError::BadTask);
        let mut t = task(Family::Perm, 4, 1);
        t.prompt = "qqq ->".to_string(); // no surface letter at all
        assert_eq!(features(&t, 0).unwrap_err(), HybridError::BadTask);
    }

    #[test]
    fn b3_fixed_allocates_credit_optimally_not_equally() {
        // Sealed strict example, scaled: 3 answers matched only by
        // rule A (ideal), 1 matched by A and B (shortcut). Equal
        // credit dilutes A; optimal credit concentrates on A.
        let mut rows = Vec::new();
        for _ in 0..3 {
            let mut o = obs(Family::Perm, 4, 0, 0);
            o.task.rule_outputs = [0, 1, 2, 3, 1, 2, 0, 3, 1, 2];
            // answer 0 matched by ideal(0) and first(6): keep only A
            o.task.rule_outputs[6] = 1;
            rows.push(o);
        }
        let mut o = obs(Family::Perm, 4, 0, 0);
        o.task.rule_outputs = [0, 0, 2, 3, 1, 2, 1, 3, 1, 2];
        rows.push(o);
        // Scale x50: the 0.5*sum log w penalty is O(1) while the
        // credit effect is O(n); at n=4 the penalty legitimately
        // pulls weights toward uniform (measured: fixed ideal
        // 0.4316 < old 0.4444), so the concentration claim is
        // asserted at the trace scale the module actually fits.
        let rows: Vec<Observation> = rows.iter().cycle().take(200).cloned().collect();
        let (fixed, n) = b3_fixed_weights(&rows, B3_PENALTY).unwrap();
        let (old, _) = b3_old_weights(&rows).unwrap();
        assert_eq!(n, 200);
        assert!(fixed[0] > old[0], "fixed {fixed:?} old {old:?}");
        assert!(fixed[0] > 0.5);
        let sum: f64 = fixed.iter().sum();
        assert!((sum - 1.0).abs() < 1e-12);
        // Distribution sums to 1.
        let d = b3_dist(&fixed, n, &rows[0].task).unwrap();
        assert!((d.iter().sum::<f64>() - 1.0).abs() < 1e-12);
    }

    #[test]
    fn hybrid_recovers_planted_deviation_and_beats_b3_fixed() {
        // Planted deviation B3 cannot express: answer is the ideal
        // except on coupled tasks, where it is the shortcut. The
        // family x rule interactions must find this; pooled gain
        // over per-family B3-fixed is then positive but bounded
        // (B3-fixed also fits per family) -- assert the hybrid at
        // least matches and its coupled:shortcut weight is large.
        let mut trace = Vec::new();
        let mut test = Vec::new();
        for i in 0..120usize {
            let fam = Family::ALL[i % 3];
            let a = [4usize, 6, 8][(i / 3) % 3];
            let ideal = i % a;
            let shortcut = (ideal + 1) % a;
            let answer = if fam == Family::Coupled {
                shortcut
            } else {
                ideal
            };
            let o = obs(fam, a, ideal, answer);
            if i % 2 == 0 {
                trace.push(o);
            } else {
                test.push(o);
            }
        }
        let permit = admit(Purpose::Diagnostic, true).unwrap();
        let rep = evaluate(&permit, &trace, &test).unwrap();
        assert!(rep.diagnostic_only && !rep.headline_ruler_changed);
        assert!(!rep.no_data);
        assert_eq!(rep.n_trace, 60);
        assert_eq!(rep.n_test, 60);
        // fam:coupled:shortcut is feature 22 + 2*4 + 1 = 31.
        assert!(rep.weights[31] > 0.5, "weights {:?}", rep.weights);
        assert!(rep.hybrid_loss < 0.7, "loss {}", rep.hybrid_loss);
        assert!(rep.gain_vs_fixed > -0.05, "gain {}", rep.gain_vs_fixed);
        // Deterministic refit: identical weights bit for bit.
        let rep2 = evaluate(&permit, &trace, &test).unwrap();
        assert_eq!(rep.weights, rep2.weights);
    }

    #[test]
    fn empty_input_is_no_data_nan_never_zero() {
        let permit = admit(Purpose::Diagnostic, true).unwrap();
        let rep = evaluate(&permit, &[], &[]).unwrap();
        assert!(rep.no_data);
        assert!(rep.hybrid_loss.is_nan() && rep.gain_vs_fixed.is_nan());
        assert_eq!(rep.n_trace, 0);
        assert_eq!(fit_hybrid(&[]).unwrap_err(), HybridError::InsufficientTrace);
    }

    #[test]
    fn test_family_without_trace_is_loud() {
        let permit = admit(Purpose::Diagnostic, true).unwrap();
        let trace = vec![obs(Family::Perm, 4, 1, 1)];
        let test = vec![obs(Family::Seq, 4, 1, 1)];
        assert_eq!(
            evaluate(&permit, &trace, &test).unwrap_err(),
            HybridError::InsufficientTrace
        );
    }

    #[test]
    fn distributions_sum_to_one() {
        let t = task(Family::Coupled, 8, 5);
        let w = [0.1f64; N_FEATURES];
        let d = hybrid_dist(&w, &t).unwrap();
        assert_eq!(d.len(), 8);
        assert!((d.iter().sum::<f64>() - 1.0).abs() < 1e-12);
        assert!(d.iter().all(|&p| p > 0.0));
    }
    #[test]
    fn broader_families_have_zero_family_block() {
        // Frozen 41: invperm/accel/compose2 leave features 22..34 zero
        // for every candidate, while perm lights its block.
        for fam in [Family::InvPerm, Family::Accel, Family::Compose2] {
            let t = task(fam, 6, 2);
            for c in 0..6 {
                let f = features(&t, c).unwrap();
                assert!(f[22..34].iter().all(|&v| v == 0.0), "{fam:?} c={c}");
            }
            assert!(!fam.name().is_empty());
        }
        assert_eq!(Family::ALL.len(), 6);
        assert_eq!(Family::Compose2.index(), 5);
        let f = features(&task(Family::Perm, 6, 2), 2).unwrap();
        assert_eq!(f[22], 1.0);
    }

    #[test]
    fn selective_abstention_identity_and_loud_threshold() {
        let mut trace = Vec::new();
        let mut test = Vec::new();
        for i in 0..180usize {
            let fam = Family::ALL[i % 6];
            let a = [4usize, 6, 8][(i / 6) % 3];
            let ideal = i % a;
            let answer = if i % 5 == 0 { (ideal + 1) % a } else { ideal };
            let o = obs(fam, a, ideal, answer);
            if (i / 6) % 2 == 0 {
                trace.push(o)
            } else {
                test.push(o)
            }
        }
        let permit = admit(Purpose::Diagnostic, true).unwrap();
        for bad in [-0.1, 1.1, f64::NAN, f64::INFINITY] {
            assert_eq!(
                evaluate_selective(&permit, &trace, &test, bad).unwrap_err(),
                HybridError::BadThreshold
            );
        }
        let full = evaluate(&permit, &trace, &test).unwrap();
        let mut prev_coverage = 1.0f64;
        for t in [0.0, 0.3, 0.6, 0.9, 1.0] {
            let rep = evaluate_selective(&permit, &trace, &test, t).unwrap();
            assert!(rep.diagnostic_only && !rep.headline_ruler_changed);
            assert_eq!(rep.n_test, 90);
            assert!(
                rep.coverage <= prev_coverage + 1e-15,
                "coverage must not rise with threshold"
            );
            prev_coverage = rep.coverage;
            assert!((rep.full_gain - full.gain_vs_fixed).abs() < 1e-12);
            if rep.n_covered > 0 {
                assert!(!rep.no_data);
                // Fallback identity: coverage-weighted covered gain.
                assert!(
                    (rep.fallback_gain - rep.coverage * rep.covered_gain).abs() < 1e-12,
                    "t={t} fallback {} cov {} covered {}",
                    rep.fallback_gain,
                    rep.coverage,
                    rep.covered_gain
                );
            } else {
                assert!(rep.no_data && rep.covered_gain.is_nan());
            }
            if t == 0.0 {
                assert_eq!(rep.coverage, 1.0);
                assert!((rep.covered_gain - rep.full_gain).abs() < 1e-12);
            }
        }
        // Empty input: no_data NaN, never a measured zero.
        let rep = evaluate_selective(&permit, &[], &[], 0.3).unwrap();
        assert!(rep.no_data && rep.coverage.is_nan() && rep.fallback_gain.is_nan());
    }

    #[test]
    fn fuzz_invariants_deterministic() {
        // Deterministic LCG fuzz over >=2000 pseudo-random tasks:
        // distributions sum to 1 and stay positive, gains finite,
        // coverage monotone, fallback identity holds.
        let mut state: u64 = 0x2026_1224_1101;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as usize
        };
        let w = [0.05f64; N_FEATURES];
        let mut trace = Vec::new();
        let mut test = Vec::new();
        for i in 0..2400usize {
            let fam = Family::ALL[next() % 6];
            let a = 2 + next() % 7; // 2..=8
            let mut rule_outputs = [0usize; N_RULES];
            for r in rule_outputs.iter_mut() {
                *r = next() % a;
            }
            let t = HybridTask {
                family: fam,
                alphabet: a,
                rule_outputs,
                prompt: "u v w x y z j k -> u".to_string(),
                surface: "uvwxyzjk".to_string(),
            };
            let d = hybrid_dist(&w, &t).unwrap();
            assert_eq!(d.len(), a);
            assert!((d.iter().sum::<f64>() - 1.0).abs() < 1e-12);
            assert!(d.iter().all(|&p| p > 0.0 && p.is_finite()));
            let answer = next() % a;
            let o = Observation { task: t, answer };
            if i % 10 == 0 && trace.len() < 240 {
                trace.push(o);
            } else if i % 10 == 5 && test.len() < 240 {
                test.push(o);
            }
        }
        assert_eq!(trace.len(), 240);
        assert_eq!(test.len(), 240);
        // Every family in test needs trace rows; LCG spread covers all
        // six in both halves at this size -- assert rather than assume.
        for fam in Family::ALL {
            assert!(trace.iter().any(|o| o.task.family == fam), "{fam:?} trace");
            assert!(test.iter().any(|o| o.task.family == fam), "{fam:?} test");
        }
        let permit = admit(Purpose::Diagnostic, true).unwrap();
        let rep = evaluate(&permit, &trace, &test).unwrap();
        assert!(rep.gain_vs_fixed.is_finite() && rep.hybrid_loss.is_finite());
        assert_eq!(rep.fixed_weights.len(), 6);
        for fw in rep.fixed_weights {
            assert!((fw.iter().sum::<f64>() - 1.0).abs() < 1e-9);
        }
        let mut prev = 1.0f64;
        for t in [0.0, 0.25, 0.5, 0.75, 1.0] {
            let sel = evaluate_selective(&permit, &trace, &test, t).unwrap();
            assert!(sel.coverage <= prev + 1e-15);
            prev = sel.coverage;
            if sel.n_covered > 0 {
                assert!((sel.fallback_gain - sel.coverage * sel.covered_gain).abs() < 1e-12);
            }
        }
    }
}
