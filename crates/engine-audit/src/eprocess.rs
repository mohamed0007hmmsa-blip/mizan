//! Anytime-valid e-processes and e-BH for sequential
//! measurement reporting.
//!
//! Mizan batteries are peeked at while they run (interim
//! scores, "test until the API ends", branches compared
//! repeatedly), so a fixed-horizon p-value recomputed at
//! every peek inflates type-I error and BH on peeked
//! p-values inflates FDR. An e-process is a nonnegative
//! supermartingale starting at 1: rejecting the first time
//! it reaches `1 / alpha` keeps the ever-reject probability
//! at most `alpha` under ANY peeking/stopping rule (Ville),
//! and e-BH (Wang & Ramdas 2022) keeps FDR at most `alpha`
//! under arbitrary dependence between hypotheses, including
//! e-values stopped at data-dependent times. Sealed evidence
//! (next3 team1, 12/12 checks): naive peeked binomial at
//! nominal 5% false-alarmed 24.635% vs e-process 4.46%;
//! e-BH FDR 1.294% vs naive BH 28.110% under correlated
//! nulls with optional stopping.
//!
//! **Premise, per stream, load-bearing.** Every validity
//! statement is conditional on the factor premise: under
//! the declared null, each factor's conditional mean given
//! the past is at most 1. A misspecified factor destroys
//! validity completely (sealed arm A5: 100% false alarm).
//! The premise must be argued per stream (task-generation
//! process, declared null, stream order, stopping rule)
//! before any headline use; this module therefore carries
//! an explicit [`PremiseStatus`] and the headline gate
//! stays closed while it is merely declared. Reporting in
//! `engine-cli::analysis` is diagnostic-only for exactly
//! this reason: no stream there has a discharged premise.
//!
//! **What this does not do.** It does not prove any model
//! capability (hH/coverage untouched), does not change the
//! headline ruler (strict remains `verdict == 1`), and does
//! not license multiplying e-values across streams that
//! share tasks/models without a dependence argument
//! (dependent product refuted in `lean/EProcess.lean`;
//! use a mixture or e-BH instead). `max_log_value` is not
//! itself an e-value (its expectation can exceed 1); it
//! licenses only the anytime p-value / ever-crossed test.
//! For e-BH use a stopped/final value, never the maximum.
//!
//! Lean mirror: `lean/EProcess.lean` (finite counting
//! core: Markov, mixture, independent product, conditional
//! step, Ville, e-BH pointwise inequality, refutations,
//! factor-premise and headline-gate arithmetic). The
//! e-BH expectation combination (division + linearity) is
//! the standard Wang-Ramdas step, checked exactly in the
//! sealed Python arm, not formalised in core Lean.
//! Correspondence Rust = Lean is tested, not extracted;
//! executed Rust = Lean remains 0 in the corpus count.

/// Alpha for the anytime-valid rejection test reported
/// beside the 95% intervals (reject when `E >= 20`).
pub const EPROCESS_ALPHA: f64 = 0.05;

/// Alpha for e-BH across streams (families within a label,
/// labels across a report). FDR is an expectation bound,
/// not a per-realisation bound (refuted in Lean).
pub const EBH_ALPHA: f64 = 0.05;

/// Declared null for the strict-verdict stream reported in
/// `engine-cli::analysis`: per-task strict-pass probability
/// at most 1/2, conditional on the past. This is a
/// diagnostic reference null, not a capability claim.
pub const STRICT_NULL_P0: f64 = 0.5;

/// Design alternative for the strict-verdict stream
/// (power choice only; validity does not depend on it).
/// Factors: success `0.7/0.5 = 1.4`, failure `0.3/0.5 = 0.6`.
pub const STRICT_DESIGN_P1: f64 = 0.7;

/// Whether a stream's factor premise
/// (`E[factor | past] <= 1` under the declared null) has
/// been discharged for that stream, or only declared.
///
/// `DeclaredUndischarged` is the honest default for every
/// replayed result file: the rows alone do not prove the
/// conditional-mean premise about the process that
/// generated them. Only a per-stream argument (fresh-task
/// generation, declared null, order, stopping rule) may
/// promote a stream to `Discharged`, and that argument
/// lives outside this module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PremiseStatus {
    /// Premise stated, not discharged: diagnostic only.
    DeclaredUndischarged,
    /// Premise discharged by a per-stream argument.
    Discharged,
}

impl PremiseStatus {
    /// Stable machine-readable label for reports.
    pub fn as_str(self) -> &'static str {
        match self {
            PremiseStatus::DeclaredUndischarged => "declared_undischarged",
            PremiseStatus::Discharged => "discharged",
        }
    }
}

/// Headline gate: an e-process rejection may gate a
/// headline claim only when the stream premise is
/// discharged AND the process rejected. A rejection with
/// a merely declared premise is diagnostic evidence about
/// the stream, never a headline verdict; a discharged
/// premise without rejection gates nothing either.
/// Mirrored in Lean (`headlineEligible` theorems).
pub fn headline_eligible(premise: PremiseStatus, rejected: bool) -> bool {
    premise == PremiseStatus::Discharged && rejected
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum FactorKind {
    Bernoulli { p0: f64, p1: f64 },
    Bounded { mu0: f64, lambda: f64 },
}

/// One e-process over one declared stream, tracked in log
/// space so long streams cannot overflow the state.
/// `E_0 = 1`; each update multiplies by one factor whose
/// conditional mean under the declared null is at most 1
/// (the per-stream premise, see module docs).
#[derive(Clone, Debug)]
pub struct EProcess {
    kind: FactorKind,
    log_value: f64,
    max_log_value: f64,
    n: usize,
    passes: usize,
}

fn valid_prob(p: f64) -> bool {
    p.is_finite() && p > 0.0 && p < 1.0
}

fn valid_alpha(alpha: f64) -> bool {
    alpha.is_finite() && alpha > 0.0 && alpha < 1.0
}

impl EProcess {
    /// Bernoulli likelihood-ratio e-process for
    /// `H0: p <= p0` against design alternative `p1 > p0`:
    /// factor `p1/p0` on success, `(1-p1)/(1-p0)` on
    /// failure. Conditional mean under true `p` is
    /// increasing in `p` and equals 1 at `p = p0`, so the
    /// factor premise holds exactly on the null.
    /// `None` unless `0 < p0 < p1 < 1` (both finite): a
    /// design alternative at or below the null would bet
    /// the wrong way and is refused, never silently flipped.
    pub fn bernoulli(p0: f64, p1: f64) -> Option<Self> {
        if !valid_prob(p0) || !valid_prob(p1) || p1 <= p0 {
            return None;
        }
        Some(Self {
            kind: FactorKind::Bernoulli { p0, p1 },
            log_value: 0.0,
            max_log_value: 0.0,
            n: 0,
            passes: 0,
        })
    }

    /// Betting e-process for a bounded score `x in [0, 1]`
    /// under `H0: E[x | past] <= mu0`: factor
    /// `1 + lambda * (x - mu0)`, nonnegative on `[0, 1]`
    /// iff `lambda <= 1 / mu0`. For mean-type streams
    /// (e.g. a `p_ideal`-style score). `None` unless
    /// `0 < mu0 < 1` and `0 <= lambda <= 1 / mu0`, finite.
    pub fn bounded(mu0: f64, lambda: f64) -> Option<Self> {
        if !valid_prob(mu0) || !lambda.is_finite() || lambda < 0.0 || lambda > 1.0 / mu0 {
            return None;
        }
        Some(Self {
            kind: FactorKind::Bounded { mu0, lambda },
            log_value: 0.0,
            max_log_value: 0.0,
            n: 0,
            passes: 0,
        })
    }

    /// The strict-verdict stream process used in reporting:
    /// null [`STRICT_NULL_P0`], design [`STRICT_DESIGN_P1`].
    pub fn strict_verdict() -> Self {
        Self::bernoulli(STRICT_NULL_P0, STRICT_DESIGN_P1)
            .expect("declared strict null/design constants are valid")
    }

    fn push_log_factor(&mut self, log_factor: f64) {
        self.log_value += log_factor;
        if self.log_value > self.max_log_value {
            self.max_log_value = self.log_value;
        }
        self.n += 1;
    }

    /// Feed one Bernoulli outcome. Returns `false` without
    /// changing state when this is a bounded process:
    /// mixing stream kinds is a caller bug and must not
    /// silently reinterpret the observation.
    pub fn update_bernoulli(&mut self, success: bool) -> bool {
        let FactorKind::Bernoulli { p0, p1 } = self.kind else {
            return false;
        };
        if success {
            self.passes += 1;
            self.push_log_factor((p1 / p0).ln());
        } else {
            self.push_log_factor(((1.0 - p1) / (1.0 - p0)).ln());
        }
        true
    }

    /// Feed one bounded score `x in [0, 1]`. Returns
    /// `false` without changing state for a Bernoulli
    /// process or an out-of-range/non-finite `x` (an
    /// out-of-range score would break factor
    /// nonnegativity, hence the premise).
    pub fn update_bounded(&mut self, x: f64) -> bool {
        let FactorKind::Bounded { mu0, lambda } = self.kind else {
            return false;
        };
        if !x.is_finite() || !(0.0..=1.0).contains(&x) {
            return false;
        }
        if x == 1.0 {
            self.passes += 1;
        }
        let factor = 1.0 + lambda * (x - mu0);
        // factor >= 0 by construction; factor == 0 sends
        // log E to -inf, which is absorbing and correct
        // (E = 0 forever after), never NaN.
        self.push_log_factor(factor.ln());
        true
    }

    /// Observations fed so far.
    pub fn n(&self) -> usize {
        self.n
    }

    /// Successes (Bernoulli) / unit scores (bounded) so far.
    pub fn passes(&self) -> usize {
        self.passes
    }

    /// Current `log E`. Primary reported quantity: finite
    /// for every reachable state except the absorbing
    /// `E = 0` case (`-inf`, only via a zero bounded factor).
    pub fn log_value(&self) -> f64 {
        self.log_value
    }

    /// Largest `log E` reached so far (including `E_0 = 1`,
    /// so at least 0). Licenses the anytime p-value and
    /// ever-crossed test only; the maximum is NOT an
    /// e-value and must never be fed to e-BH.
    pub fn max_log_value(&self) -> f64 {
        self.max_log_value
    }

    /// Current `E = exp(log E)`. May overflow to `inf` on
    /// very long favourable streams; reports must emit
    /// `log_value` beside it and render a non-finite `E`
    /// as no-data, never as a number.
    pub fn value(&self) -> f64 {
        self.log_value.exp()
    }

    /// Anytime-valid p-value `min(1, 1 / max_E_so_far)`:
    /// valid at any peeking/stopping time by Ville.
    pub fn anytime_p(&self) -> f64 {
        (-self.max_log_value).exp().min(1.0)
    }

    /// Ever-crossed rejection at level `alpha`:
    /// `max_E >= 1 / alpha`. `None` for invalid alpha
    /// (alpha must be fixed before seeing data; choosing
    /// it post hoc always "rejects" — Lean refutation).
    pub fn rejected(&self, alpha: f64) -> Option<bool> {
        valid_alpha(alpha).then_some(self.max_log_value >= -alpha.ln())
    }

    /// Report bundle for one stream under a premise status.
    /// `headline_eligible` applies the gate honestly: it is
    /// `false` for every merely-declared premise, however
    /// large `E` grows.
    pub fn report(&self, premise: PremiseStatus) -> EReport {
        let rejected = self
            .rejected(EPROCESS_ALPHA)
            .expect("EPROCESS_ALPHA is a valid alpha");
        EReport {
            n: self.n,
            passes: self.passes,
            log_value: self.log_value,
            max_log_value: self.max_log_value,
            value: self.value(),
            anytime_p: self.anytime_p(),
            alpha: EPROCESS_ALPHA,
            rejected,
            premise,
            headline_eligible: headline_eligible(premise, rejected),
        }
    }
}

/// One stream's e-process report (plain data; evidence
/// only when produced by [`EProcess::report`] for that
/// exact stream, like other audit reports).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EReport {
    /// Observations in the stream.
    pub n: usize,
    /// Successes in the stream.
    pub passes: usize,
    /// Final `log E` (the e-BH input, via `value`).
    pub log_value: f64,
    /// Maximum `log E` reached (anytime test input).
    pub max_log_value: f64,
    /// Final `E`; may be `inf` on overflow (see
    /// [`EProcess::value`]) — render non-finite as no-data.
    pub value: f64,
    /// Anytime-valid p-value from the maximum.
    pub anytime_p: f64,
    /// Rejection level used (`EPROCESS_ALPHA`).
    pub alpha: f64,
    /// Ever crossed `1 / alpha`.
    pub rejected: bool,
    /// Per-stream premise status carried into the report.
    pub premise: PremiseStatus,
    /// Gate result: discharged premise AND rejected.
    pub headline_eligible: bool,
}

/// Conditional mean of the Bernoulli factor under true
/// success probability `p`: `f(0) + p * (f(1) - f(0))`.
/// At most 1 iff `p <= p0` (for `p1 > p0`) — the factor
/// premise in one line. `None` on invalid inputs. A
/// misspecified factor pair with mean above 1 under the
/// null is exactly the sealed A5 failure mode.
pub fn bernoulli_factor_mean(p: f64, p0: f64, p1: f64) -> Option<f64> {
    if !p.is_finite() || !(0.0..=1.0).contains(&p) || !valid_prob(p0) || !valid_prob(p1) || p1 <= p0
    {
        return None;
    }
    let f1 = p1 / p0;
    let f0 = (1.0 - p1) / (1.0 - p0);
    Some(f0 + p * (f1 - f0))
}

/// Closed-form final `log E` for a Bernoulli stream with
/// `passes` successes in `n` (order-free; the maximum and
/// anytime p-value are order-dependent and need the
/// process itself). `None` on invalid inputs or
/// `passes > n`.
pub fn bernoulli_log_e(passes: usize, n: usize, p0: f64, p1: f64) -> Option<f64> {
    if passes > n || !valid_prob(p0) || !valid_prob(p1) || p1 <= p0 {
        return None;
    }
    Some(passes as f64 * (p1 / p0).ln() + (n - passes) as f64 * ((1.0 - p1) / (1.0 - p0)).ln())
}

/// Mixture of e-values with nonnegative weights summing
/// to 1: again an e-value, under arbitrary dependence
/// (Lean `mixture_evalue`). The dependence-safe way to
/// combine streams when a product is not licensed.
/// `None` on length mismatch, empty input, negative or
/// non-finite weights/e-values, or weights not summing
/// to 1 within `1e-9`.
pub fn mixture_evalue(evalues: &[f64], weights: &[f64]) -> Option<f64> {
    if evalues.is_empty() || evalues.len() != weights.len() {
        return None;
    }
    if evalues.iter().any(|e| !e.is_finite() || *e < 0.0)
        || weights.iter().any(|w| !w.is_finite() || *w < 0.0)
    {
        return None;
    }
    let total: f64 = weights.iter().sum();
    if (total - 1.0).abs() > 1e-9 {
        return None;
    }
    Some(evalues.iter().zip(weights).map(|(e, w)| e * w).sum::<f64>())
}

/// e-BH rejection mask (Wang & Ramdas 2022): sort
/// e-values descending `e_(1) >= ... >= e_(K)`, let
/// `k* = max{k : k * e_(k) >= K / alpha}` (0 if none),
/// reject the `k*` largest. FDR at most
/// `alpha * (#null / K) <= alpha` under arbitrary
/// dependence, provided each null input is a genuine
/// e-value (expectation at most 1) — stopped/final
/// values, never maxima, never peeked p-values in
/// disguise. Ties at the boundary are all rejected or
/// all kept together by rank: equal e-values occupy
/// consecutive ranks and `k*` cuts by rank, so a tie
/// straddling `k*` is split by input order; callers
/// needing tie-symmetry must declare it. (The sealed
/// Python implementation has the same rank semantics.)
/// `None` on invalid alpha or negative/non-finite
/// e-values; empty input is `Some(vec![])` (no data,
/// no rejections — not an error).
pub fn e_bh(evalues: &[f64], alpha: f64) -> Option<Vec<bool>> {
    if !valid_alpha(alpha) || evalues.iter().any(|e| !e.is_finite() || *e < 0.0) {
        return None;
    }
    let k_total = evalues.len();
    let mut order: Vec<usize> = (0..k_total).collect();
    order.sort_by(|&a, &b| {
        evalues[b]
            .partial_cmp(&evalues[a])
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.cmp(&b))
    });
    let threshold = k_total as f64 / alpha;
    let mut k_star = 0usize;
    for (rank, &idx) in order.iter().enumerate() {
        let k = rank + 1;
        if k as f64 * evalues[idx] >= threshold {
            k_star = k;
        }
    }
    let mut rejected = vec![false; k_total];
    for &idx in order.iter().take(k_star) {
        rejected[idx] = true;
    }
    Some(rejected)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_strict(outcomes: &[bool]) -> EProcess {
        let mut e = EProcess::strict_verdict();
        for &x in outcomes {
            assert!(e.update_bernoulli(x));
        }
        e
    }

    #[test]
    fn bernoulli_factors_and_closed_form_match() {
        // 9 successes: E = 1.4^9 >= 20 (Lean null_path_can_cross).
        let e = run_strict(&[true; 9]);
        assert_eq!(e.n(), 9);
        assert_eq!(e.passes(), 9);
        assert!((e.log_value() - 9.0 * 1.4f64.ln()).abs() < 1e-12);
        assert!(e.value() >= 20.0, "{}", e.value());
        assert_eq!(e.rejected(EPROCESS_ALPHA), Some(true));
        assert!(e.anytime_p() <= 0.05);
        // 12 failures never cross (Lean alt_path_can_miss).
        let e = run_strict(&[false; 12]);
        assert!(e.value() < 1.0);
        assert_eq!(e.rejected(EPROCESS_ALPHA), Some(false));
        assert_eq!(e.anytime_p(), 1.0);
        // Closed form equals sequential process, any order.
        let seq = run_strict(&[true, false, true, true, false, true]);
        let closed = bernoulli_log_e(4, 6, STRICT_NULL_P0, STRICT_DESIGN_P1).unwrap();
        assert!((seq.log_value() - closed).abs() < 1e-12);
        assert_eq!(bernoulli_log_e(7, 6, 0.5, 0.7), None);
        assert_eq!(bernoulli_log_e(1, 6, 0.7, 0.5), None);
    }

    #[test]
    fn factor_premise_holds_exactly_on_null() {
        // Mean = 0.6 + 0.8p: =1 at p=0.5, <1 below, >1 above.
        assert!((bernoulli_factor_mean(0.5, 0.5, 0.7).unwrap() - 1.0).abs() < 1e-12);
        assert!(bernoulli_factor_mean(0.3, 0.5, 0.7).unwrap() < 1.0);
        assert!(bernoulli_factor_mean(0.7, 0.5, 0.7).unwrap() > 1.0);
        // Misspecified pair 1.6/0.8 has mean 1.2 under null:
        // the sealed A5 refutation, in arithmetic.
        assert!((0.8f64 + 0.5 * (1.6 - 0.8) - 1.2).abs() < 1e-12);
        assert_eq!(bernoulli_factor_mean(1.5, 0.5, 0.7), None);
        assert_eq!(bernoulli_factor_mean(0.5, 0.0, 0.7), None);
    }

    #[test]
    fn invalid_construction_and_updates_refused() {
        assert!(EProcess::bernoulli(0.5, 0.5).is_none());
        assert!(EProcess::bernoulli(0.7, 0.5).is_none());
        assert!(EProcess::bernoulli(0.0, 0.5).is_none());
        assert!(EProcess::bernoulli(0.5, 1.0).is_none());
        assert!(EProcess::bernoulli(f64::NAN, 0.7).is_none());
        assert!(EProcess::bounded(0.25, 4.0).is_some());
        assert!(EProcess::bounded(0.25, 4.1).is_none());
        assert!(EProcess::bounded(0.25, -1.0).is_none());
        assert!(EProcess::bounded(1.0, 1.0).is_none());
        // Wrong-kind and out-of-range updates change nothing.
        let mut b = EProcess::bounded(0.25, 1.0).unwrap();
        assert!(!b.update_bernoulli(true));
        assert!(!b.update_bounded(1.5));
        assert!(!b.update_bounded(f64::NAN));
        assert_eq!(b.n(), 0);
        assert_eq!(b.log_value(), 0.0);
        let mut e = EProcess::strict_verdict();
        assert!(!e.update_bounded(0.5));
        assert_eq!(e.n(), 0);
        // Invalid alpha is no verdict, never a rejection.
        assert_eq!(e.rejected(0.0), None);
        assert_eq!(e.rejected(1.0), None);
        assert_eq!(e.rejected(f64::NAN), None);
    }

    #[test]
    fn bounded_process_and_absorbing_zero() {
        // Arm D mechanics: mu0=0.25, lambda=1, x=1 -> 1.75.
        let mut b = EProcess::bounded(0.25, 1.0).unwrap();
        assert!(b.update_bounded(1.0));
        assert!((b.value() - 1.75).abs() < 1e-12);
        assert!(b.update_bounded(0.25));
        assert!((b.value() - 1.75).abs() < 1e-12, "x=mu0 factor is 1");
        // lambda = 1/mu0 and x = 0 gives factor 0: E = 0
        // absorbing, log -inf, anytime p still from max.
        let mut z = EProcess::bounded(0.25, 4.0).unwrap();
        assert!(z.update_bounded(1.0));
        assert!(z.update_bounded(0.0));
        assert_eq!(z.value(), 0.0);
        assert_eq!(z.log_value(), f64::NEG_INFINITY);
        assert!(z.anytime_p() < 1.0);
        assert!(z.update_bounded(1.0));
        assert_eq!(z.value(), 0.0, "zero is absorbing");
    }

    #[test]
    fn headline_gate_closed_without_discharged_premise() {
        let e = run_strict(&[true; 30]);
        let declared = e.report(PremiseStatus::DeclaredUndischarged);
        assert!(declared.rejected);
        assert!(
            !declared.headline_eligible,
            "huge E with declared-only premise must not gate headline"
        );
        let discharged = e.report(PremiseStatus::Discharged);
        assert!(discharged.headline_eligible);
        let weak = run_strict(&[false; 30]).report(PremiseStatus::Discharged);
        assert!(!weak.rejected && !weak.headline_eligible);
        assert!(!headline_eligible(
            PremiseStatus::DeclaredUndischarged,
            true
        ));
        assert!(!headline_eligible(PremiseStatus::Discharged, false));
        assert_eq!(
            PremiseStatus::DeclaredUndischarged.as_str(),
            "declared_undischarged"
        );
    }

    #[test]
    fn exact_enumeration_h12_matches_sealed_counts() {
        // Sealed arm C: H=12, all 4096 paths, factor 1.4/0.6,
        // ever-cross 20 on exactly 17 paths; naive peeked
        // binomial rejects on exactly 258. Recomputed here
        // through the executed Rust process.
        let mut e_cross = 0usize;
        let mut naive_cross = 0usize;
        // c_t = smallest k with P(Bin(t,1/2) >= k) <= 0.05.
        let crit: Vec<usize> = (1..=12usize)
            .map(|t| {
                let total = 1u64 << t;
                let mut tail = 0u64;
                let mut c = t + 1;
                for k in (0..=t).rev() {
                    // C(t,k) exact small integers.
                    let comb = (0..k).fold(1u64, |acc, i| acc * (t - i) as u64 / (i + 1) as u64);
                    tail += comb;
                    if tail * 20 <= total {
                        c = k;
                    } else {
                        break;
                    }
                }
                c
            })
            .collect();
        for mask in 0..4096u32 {
            let mut e = EProcess::strict_verdict();
            let mut s = 0usize;
            let mut naive = false;
            for (t, &c) in crit.iter().enumerate() {
                let x = (mask >> (11 - t)) & 1 == 1;
                assert!(e.update_bernoulli(x));
                s += x as usize;
                if s >= c {
                    naive = true;
                }
            }
            if e.rejected(0.05) == Some(true) {
                e_cross += 1;
            }
            if naive {
                naive_cross += 1;
            }
        }
        assert_eq!(e_cross, 17, "sealed C1: 17/4096 <= 1/20");
        assert_eq!(naive_cross, 258, "sealed C2: 258/4096 > 1/20");
    }

    #[test]
    fn e_bh_known_cases_and_refutations() {
        // K=2, alpha=1/2, e=[4,0]: 1*4 >= 2/0.5=4 rejects
        // first only; FDP can be 1 per realisation (Lean).
        assert_eq!(e_bh(&[4.0, 0.0], 0.5), Some(vec![true, false]));
        // Nothing reaches K/alpha: no rejections.
        assert_eq!(e_bh(&[1.0, 1.0, 1.0], 0.05), Some(vec![false; 3]));
        // All huge: k*=K rejects all (K*e_(K) >= K/alpha).
        assert_eq!(e_bh(&[100.0, 100.0], 0.05), Some(vec![true, true]));
        // Order is restored to input positions.
        assert_eq!(
            e_bh(&[0.0, 1000.0, 0.0], 0.05),
            Some(vec![false, true, false])
        );
        // k* is the MAX satisfying k, not the first: e sorted
        // [30, 30, 0], alpha=0.1, K/alpha=30: k=1:30>=30,
        // k=2:60>=30, k=3:0<30 -> reject 2.
        assert_eq!(e_bh(&[30.0, 0.0, 30.0], 0.1), Some(vec![true, false, true]));
        assert_eq!(e_bh(&[], 0.05), Some(vec![]));
        assert_eq!(e_bh(&[1.0], 0.0), None);
        assert_eq!(e_bh(&[-1.0], 0.05), None);
        assert_eq!(e_bh(&[f64::INFINITY], 0.05), None);
        assert_eq!(e_bh(&[f64::NAN], 0.05), None);
    }

    #[test]
    fn mixture_dependence_safe_product_not_offered() {
        assert_eq!(mixture_evalue(&[4.0, 0.0], &[0.5, 0.5]), Some(2.0));
        assert_eq!(mixture_evalue(&[4.0], &[1.0]), Some(4.0));
        assert_eq!(mixture_evalue(&[4.0, 0.0], &[0.5, 0.4]), None);
        assert_eq!(mixture_evalue(&[4.0], &[-1.0]), None);
        assert_eq!(mixture_evalue(&[], &[]), None);
        assert_eq!(mixture_evalue(&[f64::INFINITY], &[1.0]), None);
    }

    #[test]
    fn deterministic_fuzz_sweep_invariants() {
        // LCG sweep: invariants that must hold on every
        // stream / e-value vector, no seed shopping.
        let mut state = 0x0020_2612_2403_0101_u64;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as u32
        };
        for _ in 0..2000 {
            let len = (next() % 80) as usize;
            let mut e = EProcess::strict_verdict();
            let mut prev_max = 0.0f64;
            for _ in 0..len {
                assert!(e.update_bernoulli(next() % 2 == 0));
                assert!(e.max_log_value() >= prev_max);
                assert!(e.max_log_value() >= e.log_value());
                prev_max = e.max_log_value();
            }
            let closed =
                bernoulli_log_e(e.passes(), e.n(), STRICT_NULL_P0, STRICT_DESIGN_P1).unwrap();
            assert!((e.log_value() - closed).abs() < 1e-9);
            let p = e.anytime_p();
            assert!((0.0..=1.0).contains(&p));
            assert_eq!(
                e.rejected(0.05),
                Some(p <= 0.05 || e.max_log_value() >= 20f64.ln())
            );
            // e-BH: rejected set is exactly the top-k* by rank
            // and every rejected e satisfies the pointwise
            // bound k* * e >= K / alpha (Lean ebh_pointwise
            // hypothesis shape).
            let k = (next() % 12) as usize;
            let evals: Vec<f64> = (0..k).map(|_| (next() % 4000) as f64 / 10.0).collect();
            let rej = e_bh(&evals, EBH_ALPHA).unwrap();
            let r = rej.iter().filter(|&&x| x).count();
            if r > 0 {
                let min_rej = evals
                    .iter()
                    .zip(&rej)
                    .filter(|(_, &x)| x)
                    .map(|(&e, _)| e)
                    .fold(f64::INFINITY, f64::min);
                assert!(
                    r as f64 * min_rej >= k as f64 / EBH_ALPHA - 1e-9,
                    "r={r} min_rej={min_rej} k={k}"
                );
                let max_kept = evals
                    .iter()
                    .zip(&rej)
                    .filter(|(_, &x)| !x)
                    .map(|(&e, _)| e)
                    .fold(f64::NEG_INFINITY, f64::max);
                assert!(min_rej >= max_kept, "rejected are the largest");
            }
        }
    }
}
