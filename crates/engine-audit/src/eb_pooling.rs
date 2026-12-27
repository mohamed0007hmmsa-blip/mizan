//! Empirical-Bayes (beta-binomial) partial pooling of small
//! per-cell rates: each cell with `s` successes in `k` trials
//! gets a shrunk rate `(a + s) / (a + b + k)`, where the prior
//! `Beta(a, b)` is fitted to all cells by marginal maximum
//! likelihood (the beta-binomial likelihood). Equivalently the
//! shrunk rate is the convex combination
//! `w * raw + (1 - w) * prior_mean` with weight
//! `w = k / (k + a + b)` on the cell's own raw rate `s / k`
//! and prior mean `a / (a + b)`, so it always lies between
//! the raw rate and the prior mean (Lean `EbPooling.lean`).
//!
//! **Why.** Branched/cell scores come from small counts, where
//! raw rates are needlessly noisy (only `0 / 0.5 / 1` at
//! `k = 2`). Classical partial pooling (Stein / Efron–Morris;
//! beta-binomial is the conjugate form for rates) — no
//! novelty claimed. Sealed isolated prototype on real traces
//! (next8 team4, 3 models x 72 cells, 2000 splits, k = 2):
//! held-out Brier 0.1952 vs raw 0.2610 (ratio 0.7481, wins
//! 3/3 models) and vs complete pooling 0.1961 — most of the
//! gain is shrinkage itself, not captured heterogeneity,
//! because 2 rows per cell carry little cell-specific
//! signal. This module is that estimator, integrated as a
//! diagnostic beside the raw rate and its `n`, never instead
//! of them.
//!
//! **Declared limits.** Cells are treated as exchangeable
//! draws from one prior; Mizan cells have family/surface
//! structure this ignores, so a structured hierarchy is a
//! separate, unbuilt step. Plug-in `(a, b)` ignores
//! hyperparameter uncertainty: this module returns point
//! estimates only and no interval, because a plug-in
//! interval would be too narrow. Shrinkage is not guaranteed
//! to help any given cell or battery: when branches are
//! truly heterogeneous the fitted prior is weak and pooling
//! buys little, and a badly fitting prior can pull a cell
//! the wrong way (refuted unconditionally in Lean,
//! `refute_shrinkage_always_helps`). The fitted `(a, b)` is
//! bounded to `[1e-3, 1e4]` each (as in the sealed
//! prototype); identical cells drive the strength to that
//! cap (the `tau = 0` complete-pooling limit), flagged by
//! `at_boundary`, not hidden. Strict-verdict rates only in
//! reporting — never applied to, or mixed with, the
//! closeness/content-error score.
//!
//! **Honest gating.** Diagnostic-only, headline gate closed,
//! ruler unchanged: `headline_eligible` requires a discharged
//! exchangeability premise AND accounted hyperparameter
//! uncertainty AND a validated structured hierarchy.
//! Reporting always passes
//! [`EbPremise::DeclaredUndischarged`] and neither of the
//! other two, so it is always `false` there, and
//! [`EbReport::headline_shrunk_rate`] refuses outright. The
//! shrunk rate is reported beside the raw cell rate and `n`,
//! never instead of the strict score.
//!
//! **No-data discipline.** Fewer than two cells, any
//! `successes > trials`, zero total trials, a degenerate
//! battery (all successes or all failures, where the prior
//! mean sits on the boundary), or Bernoulli-only cells
//! (every `k <= 1`, where prior strength is unidentified
//! and shrinkage would be an optimizer artefact) is refused
//! (`None`), never zeroed. A single cell with `trials == 0` is kept: its raw
//! rate is `None` (no data is not a measured zero), its
//! shrinkage weight is 0, and its shrunk rate is the prior
//! mean learned from the other cells.

/// Lower bound for each fitted prior parameter (sealed
/// prototype bound; keeps the prior proper).
pub const MIN_PRIOR_PARAM: f64 = 1e-3;
/// Upper bound for each fitted prior parameter (sealed
/// prototype bound; identical cells hit it, see
/// `at_boundary`).
pub const MAX_PRIOR_PARAM: f64 = 1e4;

/// Whether the exchangeability premise (cells are draws from
/// one common prior) is merely declared or actually
/// discharged by a structured-hierarchy validation.
/// Reporting always uses `DeclaredUndischarged`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EbPremise {
    /// Declared in the report, not discharged by the cells.
    DeclaredUndischarged,
    /// Discharged by an external validation (never by the
    /// counts alone).
    Discharged,
}

impl EbPremise {
    /// Stable machine-readable name for reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            EbPremise::DeclaredUndischarged => "declared_undischarged",
            EbPremise::Discharged => "discharged",
        }
    }
}

/// One cell's counts: `successes` strict passes in `trials`
/// scored rows. `trials == 0` is a no-data cell (kept, raw
/// rate `None`); `successes > trials` invalidates the whole
/// fit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CellCount {
    /// Strict passes in the cell.
    pub successes: usize,
    /// Scored rows in the cell.
    pub trials: usize,
}

/// One cell's raw and shrunk rates. Plain data, forgeable by
/// literal like the other audit reports: evidence only when
/// this crate produced it for that input.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EbCellReport {
    /// Strict passes in the cell, `s`.
    pub successes: usize,
    /// Scored rows in the cell, `k`.
    pub trials: usize,
    /// Raw rate `s / k`; `None` when `k == 0` (no data, not
    /// a measured zero).
    pub raw_rate: Option<f64>,
    /// Shrunk rate `(a + s) / (a + b + k)`, between the raw
    /// rate and the prior mean; the prior mean itself when
    /// `k == 0`.
    pub shrunk_rate: f64,
    /// Weight on the cell's own raw rate,
    /// `k / (k + a + b)`, in `[0, 1]`; 0 when `k == 0`.
    pub shrinkage_weight: f64,
}

/// Fitted beta-binomial partial-pooling report over a set of
/// cells. Diagnostic-only; see module docs for limits.
#[derive(Clone, Debug, PartialEq)]
pub struct EbReport {
    /// Fitted prior shape `a` (pseudo-successes).
    pub alpha: f64,
    /// Fitted prior shape `b` (pseudo-failures).
    pub beta: f64,
    /// Prior mean `a / (a + b)`: the point every cell is
    /// shrunk toward. Close to, but not identical to, the
    /// empirical grand mean.
    pub prior_mean: f64,
    /// Prior strength `a + b` in pseudo-rows.
    pub prior_strength: f64,
    /// Empirical grand mean: total successes / total trials
    /// (complete pooling). Reported beside the prior mean so
    /// the two are never conflated.
    pub grand_mean: f64,
    /// Total strict passes over all cells.
    pub total_successes: usize,
    /// Total scored rows over all cells.
    pub total_trials: usize,
    /// Number of cells fitted (including no-data cells).
    pub n_cells: usize,
    /// Beta-binomial log marginal likelihood at `(a, b)`,
    /// binomial coefficients included.
    pub log_marginal_likelihood: f64,
    /// The optimizer's simplex collapsed to tolerance.
    pub converged: bool,
    /// `a` or `b` sits at a bound (`1e-3` or `1e4`): the
    /// `tau = 0` complete-pooling limit (identical cells) or
    /// the extreme-heterogeneity limit. The shrunk rates are
    /// still the bounded fit, but the boundary must be
    /// visible, not hidden.
    pub at_boundary: bool,
    /// Per-cell raw/shrunk rates, input order.
    pub cells: Vec<EbCellReport>,
    /// Premise status this report was produced under.
    pub premise: EbPremise,
    /// Always `true`: this is a diagnostic beside raw counts.
    pub diagnostic_only: bool,
    /// Headline gate; always `false` in reporting.
    pub headline_eligible: bool,
}

impl EbReport {
    /// Headline use is refused outright: a shrunk rate is a
    /// diagnostic beside the raw rate and `n`, never a
    /// headline score. Always `None`.
    pub fn headline_shrunk_rate(&self, _cell_index: usize) -> Option<f64> {
        None
    }
}

/// Headline gate, isolated so it can be refuted directly:
/// eligible only with a discharged exchangeability premise
/// AND accounted hyperparameter uncertainty AND a validated
/// structured hierarchy. None holds in reporting, so the
/// gate is closed there; a good Brier ratio alone opens
/// nothing (Lean `refute_gate_opens_on_fit_alone`).
pub fn headline_eligible(
    premise: EbPremise,
    hyperparameter_uncertainty_accounted: bool,
    structured_hierarchy_validated: bool,
) -> bool {
    premise == EbPremise::Discharged
        && hyperparameter_uncertainty_accounted
        && structured_hierarchy_validated
}

/// Weight on a cell's own raw rate, `k / (k + strength)`, in
/// `[0, 1]`, nondecreasing in `k`. `None` for a non-finite
/// or non-positive strength.
pub fn shrinkage_weight(prior_strength: f64, trials: usize) -> Option<f64> {
    if !prior_strength.is_finite() || prior_strength <= 0.0 {
        return None;
    }
    let k = trials as f64;
    Some(k / (k + prior_strength))
}

/// Shrunk (posterior-mean) rate `(a + s) / (a + b + k)` for
/// a given prior. Between the raw rate and the prior mean;
/// the prior mean when `k == 0`. `None` for non-finite or
/// non-positive `a`/`b`, or `s > k`.
pub fn shrunk_rate(alpha: f64, beta: f64, successes: usize, trials: usize) -> Option<f64> {
    if !alpha.is_finite() || !beta.is_finite() || alpha <= 0.0 || beta <= 0.0 {
        return None;
    }
    if successes > trials {
        return None;
    }
    Some((alpha + successes as f64) / (alpha + beta + trials as f64))
}

/// Log beta-binomial probability of `s` successes in `k`
/// trials under prior `Beta(a, b)`, binomial coefficient
/// included. `None` on the same invalid inputs as
/// [`shrunk_rate`].
pub fn beta_binomial_log_pmf(
    alpha: f64,
    beta: f64,
    successes: usize,
    trials: usize,
) -> Option<f64> {
    if !alpha.is_finite() || !beta.is_finite() || alpha <= 0.0 || beta <= 0.0 {
        return None;
    }
    if successes > trials {
        return None;
    }
    let (s, k) = (successes as f64, trials as f64);
    let log_choose = ln_gamma(k + 1.0) - ln_gamma(s + 1.0) - ln_gamma(k - s + 1.0);
    // For small k (the reporting regime) use rising-factorial
    // sums of logs: the betaln difference cancels catastrophically
    // when a + b is huge (identical cells drive strength to the
    // 2e4 cap, where ln_gamma values are ~1e5 and their f64
    // difference loses ~1e-11). The sum form has no cancellation.
    // Above the threshold the O(k) sum is not worth it and the
    // Lanczos betaln form is used.
    if trials <= 256 {
        // Kahan summation: partial sums reach ~1e3 when the
        // prior strength is at its cap, and naive summation
        // loses ~1e-11 there (measured against SciPy).
        let mut acc = 0.0f64;
        let mut comp = 0.0f64;
        let mut add = |x: f64| {
            let y = x - comp;
            let next = acc + y;
            comp = (next - acc) - y;
            acc = next;
        };
        // log C(k, s) as a sum of log ratios, no cancellation.
        let m = successes.min(trials - successes);
        for i in 1..=m {
            add(((trials - m + i) as f64 / i as f64).ln());
        }
        for i in 0..successes {
            add((alpha + i as f64).ln());
        }
        for j in 0..(trials - successes) {
            add((beta + j as f64).ln());
        }
        for t in 0..trials {
            add(-(alpha + beta + t as f64).ln());
        }
        return Some(acc);
    }
    Some(log_choose + ln_beta(alpha + s, beta + k - s) - ln_beta(alpha, beta))
}

fn ln_beta(a: f64, b: f64) -> f64 {
    ln_gamma(a) + ln_gamma(b) - ln_gamma(a + b)
}

/// Lanczos log-gamma (g = 7, 9 coefficients), reflection for
/// `x < 0.5`. Std-only; accurate to ~1e-15 relative on the
/// positive arguments used here (checked against the
/// reference implementation in the differential harness).
fn ln_gamma(x: f64) -> f64 {
    const C: [f64; 9] = [
        0.9999999999998099,
        676.5203681218851,
        -1259.1392167224028,
        771.3234287776531,
        -176.6150291621406,
        12.507343278686905,
        -0.13857109526572012,
        9.984369578019572e-6,
        1.5056327351493116e-7,
    ];
    if x < 0.5 {
        // Reflection: Gamma(x) Gamma(1-x) = pi / sin(pi x).
        let pi = std::f64::consts::PI;
        return (pi / (pi * x).sin()).ln() - ln_gamma(1.0 - x);
    }
    let x = x - 1.0;
    let mut acc = C[0];
    for (i, &c) in C.iter().enumerate().skip(1) {
        acc += c / (x + i as f64);
    }
    let t = x + 7.5;
    0.5 * (2.0 * std::f64::consts::PI).ln() + (x + 0.5) * t.ln() - t + acc.ln()
}

/// Negative log marginal likelihood at `(ln a, ln b)`, with
/// the prototype's box bounds enforced by clamping plus a
/// quadratic penalty outside, so the simplex can sit on a
/// boundary (identical / extreme cells) instead of escaping.
fn neg_log_marginal(cells: &[CellCount], x: [f64; 2]) -> f64 {
    let lo = MIN_PRIOR_PARAM.ln();
    let hi = MAX_PRIOR_PARAM.ln();
    let mut penalty = 0.0;
    let mut clamped = x;
    for v in clamped.iter_mut() {
        if *v < lo {
            penalty += 1000.0 * (*v - lo) * (*v - lo);
            *v = lo;
        } else if *v > hi {
            penalty += 1000.0 * (*v - hi) * (*v - hi);
            *v = hi;
        }
    }
    let (a, b) = (clamped[0].exp(), clamped[1].exp());
    let ll: f64 = cells
        .iter()
        .map(|c| beta_binomial_log_pmf(a, b, c.successes, c.trials).unwrap_or(f64::NEG_INFINITY))
        .sum();
    -ll + penalty
}

/// Deterministic Nelder–Mead in log space from one start.
/// Returns `(ln a, ln b, objective, converged)`.
fn nelder_mead(cells: &[CellCount], start: [f64; 2], step: f64) -> ([f64; 2], f64, bool) {
    let mut simplex = [
        start,
        [start[0] + step, start[1]],
        [start[0], start[1] + step],
    ];
    let mut f: [f64; 3] = simplex.map(|p| neg_log_marginal(cells, p));
    let mut converged = false;
    for _ in 0..2000 {
        // Order best..worst.
        let mut idx = [0usize, 1, 2];
        idx.sort_by(|&i, &j| f[i].partial_cmp(&f[j]).unwrap_or(std::cmp::Ordering::Equal));
        let simplex_old = simplex;
        let f_old = f;
        for (slot, &i) in idx.iter().enumerate() {
            simplex[slot] = simplex_old[i];
            f[slot] = f_old[i];
        }
        let size = (0..2)
            .map(|d| {
                (simplex[2][d] - simplex[0][d])
                    .abs()
                    .max((simplex[1][d] - simplex[0][d]).abs())
            })
            .fold(0.0f64, f64::max);
        if size < 1e-11 && (f[2] - f[0]).abs() < 1e-12 {
            converged = true;
            break;
        }
        let centroid = [
            (simplex[0][0] + simplex[1][0]) / 2.0,
            (simplex[0][1] + simplex[1][1]) / 2.0,
        ];
        let reflect = [
            centroid[0] + (centroid[0] - simplex[2][0]),
            centroid[1] + (centroid[1] - simplex[2][1]),
        ];
        let f_reflect = neg_log_marginal(cells, reflect);
        if f_reflect < f[0] {
            let expand = [
                centroid[0] + 2.0 * (centroid[0] - simplex[2][0]),
                centroid[1] + 2.0 * (centroid[1] - simplex[2][1]),
            ];
            let f_expand = neg_log_marginal(cells, expand);
            if f_expand < f_reflect {
                simplex[2] = expand;
                f[2] = f_expand;
            } else {
                simplex[2] = reflect;
                f[2] = f_reflect;
            }
        } else if f_reflect < f[1] {
            simplex[2] = reflect;
            f[2] = f_reflect;
        } else {
            let contract = if f_reflect < f[2] {
                [
                    centroid[0] + 0.5 * (reflect[0] - centroid[0]),
                    centroid[1] + 0.5 * (reflect[1] - centroid[1]),
                ]
            } else {
                [
                    centroid[0] + 0.5 * (simplex[2][0] - centroid[0]),
                    centroid[1] + 0.5 * (simplex[2][1] - centroid[1]),
                ]
            };
            let f_contract = neg_log_marginal(cells, contract);
            if f_contract < f_reflect.min(f[2]) {
                simplex[2] = contract;
                f[2] = f_contract;
            } else {
                for i in 1..3 {
                    simplex[i] = [
                        simplex[0][0] + 0.5 * (simplex[i][0] - simplex[0][0]),
                        simplex[0][1] + 0.5 * (simplex[i][1] - simplex[0][1]),
                    ];
                    f[i] = neg_log_marginal(cells, simplex[i]);
                }
            }
        }
    }
    let mut best = 0usize;
    for i in 1..3 {
        if f[i] < f[best] {
            best = i;
        }
    }
    (simplex[best], f[best], converged)
}

/// Fit beta-binomial partial pooling to `cells` by marginal
/// maximum likelihood (deterministic multi-start Nelder–Mead
/// in log space, bounds `[1e-3, 1e4]` per parameter, as in
/// the sealed prototype). Refuses (`None`) fewer than two
/// cells, any `successes > trials`, zero total trials, a
/// degenerate all-success / all-failure battery, or
/// Bernoulli-only cells (every `k <= 1`: prior strength is
/// unidentified there, so shrinkage would be an optimizer
/// artefact).
pub fn eb_pooling_report(cells: &[CellCount], premise: EbPremise) -> Option<EbReport> {
    if cells.len() < 2 || cells.iter().any(|c| c.successes > c.trials) {
        return None;
    }
    let total_successes: usize = cells.iter().map(|c| c.successes).sum();
    let total_trials: usize = cells.iter().map(|c| c.trials).sum();
    if total_trials == 0 || total_successes == 0 || total_successes == total_trials {
        return None;
    }
    // Bernoulli-only cells (every k <= 1) identify the mean
    // but carry no information about heterogeneity: the
    // marginal likelihood is flat in prior strength, so any
    // shrunk rate would be an optimizer artefact. Refuse.
    if cells.iter().all(|c| c.trials <= 1) {
        return None;
    }
    let grand_mean = total_successes as f64 / total_trials as f64;
    let mu = grand_mean.clamp(0.01, 0.99);
    // Multi-start over prior strengths at the grand mean:
    // the likelihood can be flat or boundary-seeking, and a
    // single start (the prototype's strength-5 start) is not
    // trusted alone.
    let mut best: Option<([f64; 2], f64, bool)> = None;
    for strength in [0.5f64, 2.0, 8.0, 32.0, 128.0] {
        let start = [(mu * strength).ln(), ((1.0 - mu) * strength).ln()];
        let run = nelder_mead(cells, start, 0.5);
        if best.as_ref().is_none_or(|b| run.1 < b.1) {
            best = Some(run);
        }
    }
    // Polish from the best point with a small simplex: flat /
    // boundary-seeking likelihoods (few cells, identical cells)
    // otherwise stop with the simplex still wide.
    if let Some((x, _, _)) = best {
        let polished = nelder_mead(cells, x, 0.05);
        if polished.1 <= best.expect("checked").1 {
            best = Some(polished);
        }
    }
    let (x, _objective, converged) = best.expect("at least one start");
    let alpha = x[0].exp().clamp(MIN_PRIOR_PARAM, MAX_PRIOR_PARAM);
    let beta = x[1].exp().clamp(MIN_PRIOR_PARAM, MAX_PRIOR_PARAM);
    let at_boundary = alpha <= MIN_PRIOR_PARAM * 1.000001
        || beta <= MIN_PRIOR_PARAM * 1.000001
        || alpha >= MAX_PRIOR_PARAM * 0.999999
        || beta >= MAX_PRIOR_PARAM * 0.999999;
    let log_marginal_likelihood: f64 = cells
        .iter()
        .map(|c| beta_binomial_log_pmf(alpha, beta, c.successes, c.trials).unwrap_or(0.0))
        .sum();
    let prior_strength = alpha + beta;
    let cell_reports = cells
        .iter()
        .map(|c| EbCellReport {
            successes: c.successes,
            trials: c.trials,
            raw_rate: (c.trials > 0).then_some(c.successes as f64 / c.trials as f64),
            shrunk_rate: shrunk_rate(alpha, beta, c.successes, c.trials)
                .expect("fitted prior is valid and counts were checked"),
            shrinkage_weight: shrinkage_weight(prior_strength, c.trials)
                .expect("fitted strength is positive"),
        })
        .collect();
    Some(EbReport {
        alpha,
        beta,
        prior_mean: alpha / prior_strength,
        prior_strength,
        grand_mean,
        total_successes,
        total_trials,
        n_cells: cells.len(),
        log_marginal_likelihood,
        converged,
        at_boundary,
        cells: cell_reports,
        premise,
        diagnostic_only: true,
        // Neither hyperparameter uncertainty nor a structured
        // hierarchy exists in this module.
        headline_eligible: headline_eligible(premise, false, false),
    })
}

/// One-line diagnostic rendering beside the raw counts; the
/// line itself carries `diagnostic_only` and
/// `headline_eligible=false` so it cannot be read as a
/// headline score.
pub fn render_eb_line(report: &EbReport) -> String {
    format!(
        "eb_pooling diagnostic_only=true headline_eligible=false premise={} \
         cells={} alpha={:.4} beta={:.4} prior_mean={:.4} prior_strength={:.4} \
         grand_mean={:.4} at_boundary={} converged={}",
        report.premise.as_str(),
        report.n_cells,
        report.alpha,
        report.beta,
        report.prior_mean,
        report.prior_strength,
        report.grand_mean,
        report.at_boundary,
        report.converged,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cells(pairs: &[(usize, usize)]) -> Vec<CellCount> {
        pairs
            .iter()
            .map(|&(successes, trials)| CellCount { successes, trials })
            .collect()
    }

    #[test]
    fn weight_in_unit_interval_and_monotone_in_k() {
        for strength in [0.01, 0.5, 8.0, 20000.0] {
            let mut prev = -1.0;
            for k in 0..=100usize {
                let w = shrinkage_weight(strength, k).unwrap();
                assert!((0.0..=1.0).contains(&w), "w={w}");
                assert!(w >= prev, "not monotone at k={k}");
                prev = w;
            }
        }
        assert_eq!(shrinkage_weight(8.0, 0), Some(0.0));
        assert_eq!(shrinkage_weight(0.0, 2), None);
        assert_eq!(shrinkage_weight(f64::NAN, 2), None);
    }

    #[test]
    fn shrunk_between_raw_and_prior_mean() {
        for &(a, b) in &[(2.0, 6.0), (0.1, 0.1), (50.0, 5.0), (5.0, 50.0)] {
            let mu = a / (a + b);
            for k in 1..=20usize {
                for s in 0..=k {
                    let shrunk = shrunk_rate(a, b, s, k).unwrap();
                    let raw = s as f64 / k as f64;
                    let (lo, hi) = (raw.min(mu), raw.max(mu));
                    assert!(shrunk >= lo - 1e-15 && shrunk <= hi + 1e-15);
                    // Convex-combination identity.
                    let w = shrinkage_weight(a + b, k).unwrap();
                    assert!((shrunk - (w * raw + (1.0 - w) * mu)).abs() < 1e-12);
                }
            }
        }
    }

    #[test]
    fn shrunk_at_zero_trials_is_prior_mean_and_large_k_is_raw() {
        assert!((shrunk_rate(2.0, 6.0, 0, 0).unwrap() - 0.25).abs() < 1e-15);
        let big = shrunk_rate(2.0, 6.0, 300_000, 1_000_000).unwrap();
        assert!((big - 0.3).abs() < 1e-4);
        assert_eq!(shrunk_rate(2.0, 6.0, 3, 2), None);
        assert_eq!(shrunk_rate(-1.0, 6.0, 0, 2), None);
        assert_eq!(shrunk_rate(f64::INFINITY, 6.0, 0, 2), None);
    }

    #[test]
    fn log_pmf_sums_to_one_over_s() {
        for &(a, b, k) in &[(2.0, 6.0, 2usize), (0.5, 0.5, 10), (20.0, 3.0, 7)] {
            let total: f64 = (0..=k)
                .map(|s| beta_binomial_log_pmf(a, b, s, k).unwrap().exp())
                .sum();
            assert!((total - 1.0).abs() < 1e-12, "total={total}");
        }
        assert_eq!(beta_binomial_log_pmf(2.0, 6.0, 3, 2), None);
    }

    #[test]
    fn refusals_are_none_never_zero() {
        let p = EbPremise::DeclaredUndischarged;
        assert!(eb_pooling_report(&[], p).is_none());
        assert!(eb_pooling_report(&cells(&[(1, 2)]), p).is_none());
        assert!(eb_pooling_report(&cells(&[(3, 2), (1, 2)]), p).is_none());
        assert!(eb_pooling_report(&cells(&[(0, 0), (0, 0)]), p).is_none());
        // Degenerate batteries: prior mean on the boundary.
        assert!(eb_pooling_report(&cells(&[(2, 2), (3, 3)]), p).is_none());
        assert!(eb_pooling_report(&cells(&[(0, 2), (0, 3)]), p).is_none());
        // Bernoulli-only: strength unidentified, refuse.
        assert!(eb_pooling_report(&cells(&[(1, 1), (0, 1)]), p).is_none());
        assert!(eb_pooling_report(&cells(&[(1, 1), (0, 1), (1, 1), (0, 0)]), p).is_none());
    }

    #[test]
    fn fit_recovers_heterogeneous_prior_direction() {
        // Half the cells near 0.1, half near 0.9, k=20: the
        // fitted prior must be weak (small strength) and the
        // shrunk rates must stay near their raw rates.
        let mut pairs = Vec::new();
        for _ in 0..10 {
            pairs.push((2, 20));
            pairs.push((18, 20));
        }
        let r = eb_pooling_report(&cells(&pairs), EbPremise::DeclaredUndischarged).unwrap();
        assert!(r.prior_strength < 2.0, "strength={}", r.prior_strength);
        assert!((r.prior_mean - 0.5).abs() < 0.05);
        for c in &r.cells {
            assert!((c.shrunk_rate - c.raw_rate.unwrap()).abs() < 0.05);
            assert!(c.shrinkage_weight > 0.9);
        }
    }

    #[test]
    fn identical_cells_hit_strength_cap_and_pool_fully() {
        // tau = 0 degenerate: every cell 1/2. Strength runs
        // to the cap, flagged, shrunk ~= grand mean.
        let r = eb_pooling_report(&cells(&[(1, 2); 12]), EbPremise::DeclaredUndischarged).unwrap();
        assert!(r.at_boundary);
        assert!(r.prior_strength > 1000.0, "strength={}", r.prior_strength);
        for c in &r.cells {
            assert!((c.shrunk_rate - 0.5).abs() < 1e-3);
            assert!(c.shrinkage_weight < 0.01);
        }
    }

    #[test]
    fn extreme_heterogeneity_barely_shrinks() {
        // Refutation-shaped: half 0/10, half 10/10. No
        // shrinkage gain is available; the fit must say so
        // (weak prior) instead of pooling toward 0.5.
        let mut pairs = Vec::new();
        for _ in 0..8 {
            pairs.push((0, 10));
            pairs.push((10, 10));
        }
        let r = eb_pooling_report(&cells(&pairs), EbPremise::DeclaredUndischarged).unwrap();
        assert!(r.prior_strength < 0.5, "strength={}", r.prior_strength);
        for c in &r.cells {
            assert!((c.shrunk_rate - c.raw_rate.unwrap()).abs() < 0.03);
        }
    }

    #[test]
    fn small_k_shrinks_hard_like_sealed_prototype() {
        // Prototype regime: strength ~8-9.5, k=2, so the
        // cell's own data gets ~18% weight. Constructed
        // counts with mild spread around 0.25.
        let pairs = [
            (0, 2),
            (1, 2),
            (0, 2),
            (0, 2),
            (1, 2),
            (2, 2),
            (0, 2),
            (1, 2),
            (0, 2),
            (0, 2),
            (1, 2),
            (0, 2),
        ];
        let r = eb_pooling_report(&cells(&pairs), EbPremise::DeclaredUndischarged).unwrap();
        assert!(r.converged);
        assert!((r.grand_mean - 6.0 / 24.0).abs() < 1e-15);
        for c in &r.cells {
            assert!(c.shrinkage_weight < 0.5, "w={}", c.shrinkage_weight);
            let raw = c.raw_rate.unwrap();
            let (lo, hi) = (raw.min(r.prior_mean), raw.max(r.prior_mean));
            assert!(c.shrunk_rate >= lo - 1e-15 && c.shrunk_rate <= hi + 1e-15);
        }
    }

    #[test]
    fn no_data_cell_kept_with_prior_mean() {
        let r = eb_pooling_report(
            &cells(&[(1, 4), (2, 4), (0, 0), (3, 4)]),
            EbPremise::DeclaredUndischarged,
        )
        .unwrap();
        let nd = r.cells[2];
        assert_eq!(nd.raw_rate, None);
        assert_eq!(nd.shrinkage_weight, 0.0);
        assert!((nd.shrunk_rate - r.prior_mean).abs() < 1e-15);
        assert_eq!(r.n_cells, 4);
        assert_eq!(r.total_trials, 12);
    }

    #[test]
    fn varying_trials_weight_grows_with_k() {
        let r = eb_pooling_report(
            &cells(&[(1, 2), (5, 10), (25, 50), (0, 4), (4, 4), (2, 8)]),
            EbPremise::DeclaredUndischarged,
        )
        .unwrap();
        assert!(r.cells[0].shrinkage_weight < r.cells[1].shrinkage_weight);
        assert!(r.cells[1].shrinkage_weight < r.cells[2].shrinkage_weight);
        // Same raw rate 0.5, more trials: closer to raw.
        let d = |c: &EbCellReport| (c.shrunk_rate - 0.5).abs();
        assert!(d(&r.cells[2]) <= d(&r.cells[0]) + 1e-15);
    }

    #[test]
    fn headline_gate_closed_in_reporting() {
        let r = eb_pooling_report(
            &cells(&[(1, 4), (2, 4), (3, 4)]),
            EbPremise::DeclaredUndischarged,
        )
        .unwrap();
        assert!(r.diagnostic_only);
        assert!(!r.headline_eligible);
        assert_eq!(r.headline_shrunk_rate(0), None);
        // Even a discharged premise alone opens nothing.
        let r2 =
            eb_pooling_report(&cells(&[(1, 4), (2, 4), (3, 4)]), EbPremise::Discharged).unwrap();
        assert!(!r2.headline_eligible);
        assert!(!headline_eligible(EbPremise::Discharged, true, false));
        assert!(!headline_eligible(EbPremise::Discharged, false, true));
        assert!(!headline_eligible(
            EbPremise::DeclaredUndischarged,
            true,
            true
        ));
        assert!(headline_eligible(EbPremise::Discharged, true, true));
    }

    #[test]
    fn fit_is_deterministic_and_render_carries_gate() {
        let input = cells(&[(0, 6), (2, 6), (5, 6), (3, 6), (1, 6), (4, 6)]);
        let r1 = eb_pooling_report(&input, EbPremise::DeclaredUndischarged).unwrap();
        let r2 = eb_pooling_report(&input, EbPremise::DeclaredUndischarged).unwrap();
        assert_eq!(r1, r2);
        let line = render_eb_line(&r1);
        assert!(line.contains("diagnostic_only=true"));
        assert!(line.contains("headline_eligible=false"));
        assert!(line.contains("premise=declared_undischarged"));
    }

    #[test]
    fn fitted_likelihood_beats_prototype_start_and_laplace_prior() {
        // The MLE must do at least as well as fixed priors
        // (strength-5 at grand mean; Laplace a=b=1).
        let input = cells(&[
            (0, 6),
            (2, 6),
            (5, 6),
            (3, 6),
            (1, 6),
            (4, 6),
            (6, 6),
            (0, 6),
        ]);
        let r = eb_pooling_report(&input, EbPremise::DeclaredUndischarged).unwrap();
        let ll = |a: f64, b: f64| -> f64 {
            input
                .iter()
                .map(|c| beta_binomial_log_pmf(a, b, c.successes, c.trials).unwrap())
                .sum()
        };
        assert!(r.log_marginal_likelihood >= ll(1.0, 1.0) - 1e-9);
        let mu = r.grand_mean;
        assert!(r.log_marginal_likelihood >= ll(mu * 5.0, (1.0 - mu) * 5.0) - 1e-9);
        assert!(r.alpha >= MIN_PRIOR_PARAM && r.alpha <= MAX_PRIOR_PARAM);
        assert!(r.beta >= MIN_PRIOR_PARAM && r.beta <= MAX_PRIOR_PARAM);
    }
}
