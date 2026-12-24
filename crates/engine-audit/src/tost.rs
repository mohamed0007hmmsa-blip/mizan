//! TOST equivalence reporting for paired differences
//! (twin/surface comparisons): two one-sided tests
//! (Schuirmann 1987; Lakens 2017) as a three-way verdict
//! instead of the naive "non-significant => no effect".
//!
//! **Why.** A non-significant difference test at Mizan's
//! usual pair counts claims "no surface effect" most of
//! the time even when the effect is real. Sealed
//! simulation (next6 team3, 5/5, normal paired
//! differences, sigma=0.5, margin 5pp): naive false
//! "no effect" was 16508/20000 = 0.8254 at a true 10pp
//! effect, n=24 pairs, and 9906/20000 = 0.4953 at 20pp;
//! TOST never falsely claimed equivalence above alpha
//! (max 1003/20000 = 0.0502 at the boundary), but at
//! n=24 and n=96 it claimed equivalence 0/20000 even at
//! true effect 0 — equivalence at 5pp is unprovable at
//! those n (80% power at mu=0 needs 857 pairs,
//! sigma=0.5), and the honest verdict is "inconclusive".
//! Classical method, no novelty claimed.
//!
//! **Verdict.** With prespecified margin `delta` and
//! level `alpha`, the `(1-2*alpha)` t interval
//! `mean +- t_{df,1-alpha} * SE` decides:
//! `EquivalentWithin(delta)` iff the interval lies
//! strictly inside `(-delta, delta)`; `Different` iff it
//! lies entirely at or beyond one margin (`lo >= delta`
//! or `hi <= -delta`, effect proven at least `delta` in
//! magnitude); otherwise `Inconclusive`. The three are
//! mutually exclusive and exhaustive (Lean
//! `lean/Tost.lean`: `verdict_exclusive`,
//! `verdict_exhaustive`). An equivalent interval may
//! still exclude 0 (nonzero but within margin); that is
//! reported separately as `excludes_zero`, never merged
//! into the verdict. A claim bounds `|mu| < delta` at
//! level alpha; it never proves `mu = 0` (Lean
//! `refute_claim_not_exact_zero`), and no claim does not
//! prove a large effect (`refute_no_claim_not_large_effect`).
//!
//! **Prespecification is structural.** `delta` and
//! `alpha` are required arguments with no defaults and
//! no module constants, because widening the margin can
//! only create claims (Lean `claim_mono_margin`;
//! simulation: at mu=10pp, n=384, prespecified 5pp
//! claimed 1/20000, widened 15pp claimed
//! 12439/20000 = 0.6220 on identical draws). Choosing
//! either after seeing the data voids the level.
//! `alpha` is restricted to {0.10, 0.05, 0.01} (exact
//! t tables df<=30, Cornish-Fisher expansion above,
//! as in `cluster::t_crit_975`); any other alpha is
//! refused (`None`), never approximated silently.
//! t quantiles, not z: z with estimated SE is mildly
//! anti-conservative at small n.
//!
//! **Streams never mix.** The caller must declare
//! [`StreamKind`] (strict verdict or content error);
//! the two scores are run and reported separately,
//! exactly as everywhere else in the engine.
//!
//! **Composition.** [`tost_paired`] computes the naive
//! paired SE `sd/sqrt(n)`, valid only for independent
//! pairs. Family-clustered pairs must instead pass a
//! cluster-robust SE (see `cluster`) with its degrees
//! of freedom to [`tost_summary`]; a naive SE on
//! clustered pairs understates the halfwidth and breaks
//! the level. This module does not check which SE it
//! was handed — that is part of the premise below.
//!
//! **Honest gating.** Diagnostic-only, headline gate
//! closed, ruler unchanged: `headline_eligible` (the
//! only state in which "no effect within delta"
//! wording is permitted) requires a discharged premise
//! — margin and alpha prespecified before data, pairs
//! independent or cluster-robust SE used, stream kind
//! correct — AND an `EquivalentWithin` verdict.
//! Reporting always passes
//! [`TostPremise::DeclaredUndischarged`], so it is
//! always `false` there. [`permitted_wording`] prints
//! the delta with every equivalence claim and refuses
//! "no effect" phrasing for the other two verdicts.
//!
//! **No-data discipline.** Fewer than 2 pairs, a
//! non-finite difference, `delta <= 0`, an unsupported
//! alpha, or (summary form) non-finite mean, negative
//! or non-finite SE, or `df == 0` is refused (`None`),
//! never zeroed. Zero observed variance is data, not
//! no-data: SE = 0 and the interval is the point mean.
//!
//! **Limits.** The level statement rests on the
//! t pivot (normal paired differences, or large n);
//! real paired binary differences are discrete and
//! bounded, so at small n the verdict is a declared
//! approximation, and Lean proves only the finite
//! algebra of the claim, not the sampling bound.
//! `required_n_80` is the known-sigma analytic
//! approximation at mu=0 using the observed sd as
//! sigma; it is a planning number, not a guarantee.

/// Which score stream the paired differences came from.
/// Required so strict verdict and content error can
/// never be silently pooled into one equivalence claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamKind {
    /// Strict-verdict difference per pair (in {-1, 0, 1}).
    StrictVerdict,
    /// Content-error difference per pair.
    ContentError,
}

impl StreamKind {
    /// Stable machine-readable name for reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            StreamKind::StrictVerdict => "strict_verdict",
            StreamKind::ContentError => "content_error",
        }
    }
}

/// Whether the TOST premises (margin and alpha
/// prespecified, independent pairs or cluster-robust
/// SE, correct stream) are merely declared or actually
/// discharged by a design argument. Reporting always
/// uses `DeclaredUndischarged`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TostPremise {
    /// Declared in the report, not discharged by the rows.
    DeclaredUndischarged,
    /// Discharged by an external design argument (never
    /// by the differences alone).
    Discharged,
}

impl TostPremise {
    /// Stable machine-readable name for reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            TostPremise::DeclaredUndischarged => "declared_undischarged",
            TostPremise::Discharged => "discharged",
        }
    }
}

/// Three-way equivalence verdict. Mutually exclusive
/// and exhaustive for every finite interval and
/// `delta > 0` (Lean `verdict_exclusive`,
/// `verdict_exhaustive`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TostVerdict {
    /// `(1-2*alpha)` interval strictly inside
    /// `(-delta, delta)`: `|mu| < delta` at level alpha.
    /// Never read as `mu = 0`.
    EquivalentWithin,
    /// Interval entirely at or beyond one margin:
    /// effect proven at least `delta` in magnitude.
    Different,
    /// Neither: the data do not decide at this margin
    /// and n. Never read as "no effect".
    Inconclusive,
}

impl TostVerdict {
    /// Stable machine-readable name for reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            TostVerdict::EquivalentWithin => "equivalent_within",
            TostVerdict::Different => "different",
            TostVerdict::Inconclusive => "inconclusive",
        }
    }
}

/// Equivalence summary of one labelled paired stream.
/// Plain data, forgeable by literal like the other
/// audit reports: evidence only when this crate
/// produced it for that exact input.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TostReport {
    /// Declared score stream (strict or content).
    pub stream: StreamKind,
    /// Number of pairs; `None` in summary form, where
    /// the caller supplied mean/SE/df directly.
    pub n_pairs: Option<usize>,
    /// Mean paired difference.
    pub mean: f64,
    /// Standard error used (paired or cluster-robust,
    /// per the premise).
    pub se: f64,
    /// Degrees of freedom of the t critical value.
    pub df: usize,
    /// Prespecified margin, echoed so every claim
    /// carries the delta it was proven at.
    pub delta: f64,
    /// Prespecified level (0.10, 0.05, or 0.01).
    pub alpha: f64,
    /// `t_{df,1-alpha}` critical value used.
    pub t_crit: f64,
    /// `(1-2*alpha)` interval `(lo, hi)`, unclamped.
    pub interval: (f64, f64),
    /// Three-way verdict.
    pub verdict: TostVerdict,
    /// Interval excludes 0. Can hold together with
    /// `EquivalentWithin` (nonzero but within margin);
    /// reported beside the verdict, never merged.
    pub excludes_zero: bool,
    /// Analytic pairs for 80% power at mu=0 with
    /// sigma = observed sd (paired form only; `None`
    /// in summary form or when sd is 0). Planning
    /// approximation, not a guarantee.
    pub required_n_80: Option<usize>,
    /// Premise status this report was produced under.
    pub premise: TostPremise,
    /// Headline gate: discharged premise AND
    /// `EquivalentWithin`. Always `false` in replay
    /// reporting.
    pub headline_eligible: bool,
}

/// Supported alphas and their normal quantiles
/// `z_{1-alpha}` for the expansion / required-n.
fn z_for_alpha(alpha: f64) -> Option<f64> {
    if alpha == 0.10 {
        Some(1.281_551_565_544_600_4)
    } else if alpha == 0.05 {
        Some(1.644_853_626_951_472_2)
    } else if alpha == 0.01 {
        Some(2.326_347_874_040_840_8)
    } else {
        None
    }
}

/// Student-t critical value `t_{df,1-alpha}` for
/// alpha in {0.10, 0.05, 0.01}; `None` for `df == 0`
/// or any other alpha (refused, never approximated
/// silently). Exact table for `df <= 30`,
/// Hill/Cornish-Fisher expansion in `1/df` above that
/// (same form as `cluster::t_crit_975`; differential
/// vs scipy `t.ppf` in the integration patch tests:
/// max abs error < 1e-6 over df 31..=2000).
pub fn t_crit(df: usize, alpha: f64) -> Option<f64> {
    // Standard t_{df,0.90} / t_{df,0.95} / t_{df,0.99}
    // tables, df = 1..=30.
    const T90: [f64; 30] = [
        3.077684, 1.885618, 1.637744, 1.533206, 1.475884, 1.439756, 1.414924, 1.396815, 1.383029,
        1.372184, 1.363430, 1.356217, 1.350171, 1.345030, 1.340606, 1.336757, 1.333379, 1.330391,
        1.327728, 1.325341, 1.323188, 1.321237, 1.319460, 1.317836, 1.316345, 1.314972, 1.313703,
        1.312527, 1.311434, 1.310415,
    ];
    const T95: [f64; 30] = [
        6.313752, 2.919986, 2.353363, 2.131847, 2.015048, 1.943180, 1.894579, 1.859548, 1.833113,
        1.812461, 1.795885, 1.782288, 1.770933, 1.761310, 1.753050, 1.745884, 1.739607, 1.734064,
        1.729133, 1.724718, 1.720743, 1.717144, 1.713872, 1.710882, 1.708141, 1.705618, 1.703288,
        1.701131, 1.699127, 1.697261,
    ];
    const T99: [f64; 30] = [
        31.820516, 6.964557, 4.540703, 3.746947, 3.364930, 3.142668, 2.997952, 2.896459, 2.821438,
        2.763769, 2.718079, 2.680998, 2.650309, 2.624494, 2.602480, 2.583487, 2.566934, 2.552380,
        2.539483, 2.527977, 2.517648, 2.508325, 2.499867, 2.492159, 2.485107, 2.478630, 2.472660,
        2.467140, 2.462021, 2.457262,
    ];
    let z = z_for_alpha(alpha)?;
    if df == 0 {
        return None;
    }
    if df <= 30 {
        let table = if alpha == 0.10 {
            &T90
        } else if alpha == 0.05 {
            &T95
        } else {
            &T99
        };
        return Some(table[df - 1]);
    }
    let d = df as f64;
    let z2 = z * z;
    let g1 = (z * z2 + z) / 4.0;
    let g2 = (5.0 * z * z2 * z2 + 16.0 * z * z2 + 3.0 * z) / 96.0;
    let g3 = (3.0 * z * z2 * z2 * z2 + 19.0 * z * z2 * z2 + 17.0 * z * z2 - 15.0 * z) / 384.0;
    let g4 = (79.0 * z * z2 * z2 * z2 * z2 + 776.0 * z * z2 * z2 * z2 + 1482.0 * z * z2 * z2
        - 1920.0 * z * z2
        - 945.0 * z)
        / 92160.0;
    Some(z + g1 / d + g2 / (d * d) + g3 / (d * d * d) + g4 / (d * d * d * d))
}

/// Headline gate, isolated so it can be refuted
/// directly: "no effect within delta" wording is
/// eligible only with a discharged premise and an
/// `EquivalentWithin` verdict. `Different` and
/// `Inconclusive` never gate a no-effect claim, at
/// any n (Lean `headline_gate_closed`).
pub fn headline_eligible(premise: TostPremise, verdict: TostVerdict) -> bool {
    premise == TostPremise::Discharged && verdict == TostVerdict::EquivalentWithin
}

/// Decide the three-way verdict from an interval and
/// margin. Pure; `delta > 0` and `lo <= hi` assumed
/// (callers validate). Boundary discipline: touching
/// a margin from inside is not equivalence (strict),
/// touching it from outside is `Different` (`>=`).
pub fn verdict_of(interval: (f64, f64), delta: f64) -> TostVerdict {
    let (lo, hi) = interval;
    if lo > -delta && hi < delta {
        TostVerdict::EquivalentWithin
    } else if lo >= delta || hi <= -delta {
        TostVerdict::Different
    } else {
        TostVerdict::Inconclusive
    }
}

/// Analytic pairs for 80% TOST power at mu=0, known
/// sigma: `ceil(((z_{1-alpha} + z_{0.90}) * sigma /
/// delta)^2)`. `None` for unsupported alpha,
/// `delta <= 0`, or non-finite/non-positive sigma
/// (sigma = 0 needs no planning number). At
/// sigma=0.5, delta=0.05, alpha=0.05 this is 857,
/// matching the sealed simulation (power 0.8043 at
/// n=864). Approximation: ignores t-vs-z and sd
/// estimation, so it slightly understates small n.
pub fn required_n_80(sigma: f64, delta: f64, alpha: f64) -> Option<usize> {
    let z = z_for_alpha(alpha)?;
    if !sigma.is_finite() || sigma <= 0.0 || !delta.is_finite() || delta <= 0.0 {
        return None;
    }
    let n = ((z + 1.281_551_565_544_600_4) * sigma / delta).powi(2);
    if !n.is_finite() || n > usize::MAX as f64 {
        return None;
    }
    Some((n.ceil() as usize).max(2))
}

/// Bundled inputs for [`build`] (one struct instead of
/// nine positional arguments, several of them bare
/// `f64`s that a transposed call would silently swap).
struct BuildArgs {
    stream: StreamKind,
    n_pairs: Option<usize>,
    mean: f64,
    se: f64,
    df: usize,
    delta: f64,
    alpha: f64,
    required: Option<usize>,
    premise: TostPremise,
}

fn build(args: BuildArgs) -> Option<TostReport> {
    let BuildArgs {
        stream,
        n_pairs,
        mean,
        se,
        df,
        delta,
        alpha,
        required,
        premise,
    } = args;
    if !mean.is_finite() || !se.is_finite() || se < 0.0 {
        return None;
    }
    if !delta.is_finite() || delta <= 0.0 {
        return None;
    }
    let t = t_crit(df, alpha)?;
    let h = t * se;
    let interval = (mean - h, mean + h);
    let verdict = verdict_of(interval, delta);
    Some(TostReport {
        stream,
        n_pairs,
        mean,
        se,
        df,
        delta,
        alpha,
        t_crit: t,
        interval,
        verdict,
        excludes_zero: interval.0 > 0.0 || interval.1 < 0.0,
        required_n_80: required,
        premise,
        headline_eligible: headline_eligible(premise, verdict),
    })
}

/// Equivalence report from paired differences with the
/// naive paired SE `sd/sqrt(n)` (df = n-1). Valid
/// only for independent pairs; clustered pairs must
/// go through [`tost_summary`] with a cluster-robust
/// SE. `delta` and `alpha` are required, no defaults:
/// both must be prespecified before data. Refuses
/// (`None`) fewer than 2 pairs, any non-finite
/// difference, `delta <= 0`, or unsupported alpha.
pub fn tost_paired(
    stream: StreamKind,
    diffs: &[f64],
    delta: f64,
    alpha: f64,
    premise: TostPremise,
) -> Option<TostReport> {
    if diffs.len() < 2 || diffs.iter().any(|d| !d.is_finite()) {
        return None;
    }
    let n = diffs.len();
    let mean = diffs.iter().sum::<f64>() / n as f64;
    let var = diffs.iter().map(|d| (d - mean) * (d - mean)).sum::<f64>() / (n - 1) as f64;
    let sd = var.sqrt();
    let se = sd / (n as f64).sqrt();
    let required = required_n_80(sd, delta, alpha);
    build(BuildArgs {
        stream,
        n_pairs: Some(n),
        mean,
        se,
        df: n - 1,
        delta,
        alpha,
        required,
        premise,
    })
}

/// Equivalence report from a caller-supplied mean, SE,
/// and df — the composition point for cluster-robust
/// SEs (`cluster`: SE with df = C-1) or DIF strata.
/// This module cannot verify the SE matches the
/// design; that is part of the premise. Refuses
/// (`None`) non-finite mean, negative/non-finite SE,
/// `df == 0`, `delta <= 0`, or unsupported alpha.
pub fn tost_summary(
    stream: StreamKind,
    mean: f64,
    se: f64,
    df: usize,
    delta: f64,
    alpha: f64,
    premise: TostPremise,
) -> Option<TostReport> {
    build(BuildArgs {
        stream,
        n_pairs: None,
        mean,
        se,
        df,
        delta,
        alpha,
        required: None,
        premise,
    })
}

/// The only wording a report may carry. Equivalence
/// wording always prints the delta and alpha and
/// says "within", never "no effect" unqualified and
/// never "exactly zero"; `Inconclusive` wording names
/// the margin it failed to decide at; `Different`
/// states the proven minimum magnitude. Diagnostic
/// reports (premise undischarged) are prefixed as
/// such, so a diagnostic claim cannot be quoted as a
/// headline one.
pub fn permitted_wording(report: &TostReport) -> String {
    let diag = if report.headline_eligible {
        ""
    } else {
        "diagnostic only (headline gate closed): "
    };
    match report.verdict {
        TostVerdict::EquivalentWithin => format!(
            "{diag}equivalent within delta={:.4} at alpha={:.2} \
             ({} stream, interval [{:.4}, {:.4}]); \
             this bounds |effect| < delta, it does not prove effect = 0",
            report.delta,
            report.alpha,
            report.stream.as_str(),
            report.interval.0,
            report.interval.1
        ),
        TostVerdict::Different => format!(
            "{diag}different: effect proven at least delta={:.4} \
             in magnitude at alpha={:.2} ({} stream, \
             interval [{:.4}, {:.4}])",
            report.delta,
            report.alpha,
            report.stream.as_str(),
            report.interval.0,
            report.interval.1
        ),
        TostVerdict::Inconclusive => format!(
            "{diag}inconclusive at delta={:.4}, alpha={:.2} \
             ({} stream, interval [{:.4}, {:.4}]); \
             no equivalence claim and no no-effect claim is licensed",
            report.delta,
            report.alpha,
            report.stream.as_str(),
            report.interval.0,
            report.interval.1
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DECLARED: TostPremise = TostPremise::DeclaredUndischarged;
    const STRICT: StreamKind = StreamKind::StrictVerdict;

    #[test]
    fn t_crit_tables_and_refusals() {
        // Spot values vs scipy.stats.t.ppf (differential
        // script in the integration patch checks all).
        assert_eq!(t_crit(1, 0.05), Some(6.313752));
        assert_eq!(t_crit(23, 0.05), Some(1.713872));
        assert_eq!(t_crit(30, 0.01), Some(2.457262));
        assert_eq!(t_crit(0, 0.05), None);
        assert_eq!(t_crit(23, 0.025), None); // unsupported: refused
        assert_eq!(t_crit(23, 0.5), None);
        // Expansion tends to z from above.
        let big = t_crit(100_000, 0.05).unwrap();
        assert!(big > 1.644_853_626_951_472_2 && big < 1.6450);
        // Monotone decreasing in df across the seam.
        assert!(t_crit(30, 0.05).unwrap() > t_crit(31, 0.05).unwrap());
        assert!(t_crit(31, 0.05).unwrap() > t_crit(100, 0.05).unwrap());
    }

    #[test]
    fn verdict_boundaries() {
        // Strict inside: touching from inside is not a claim.
        assert_eq!(
            verdict_of((-0.04, 0.04), 0.05),
            TostVerdict::EquivalentWithin
        );
        assert_eq!(verdict_of((-0.05, 0.04), 0.05), TostVerdict::Inconclusive);
        assert_eq!(verdict_of((-0.04, 0.05), 0.05), TostVerdict::Inconclusive);
        // Touching from outside is Different.
        assert_eq!(verdict_of((0.05, 0.09), 0.05), TostVerdict::Different);
        assert_eq!(verdict_of((-0.09, -0.05), 0.05), TostVerdict::Different);
        // Straddling a margin or zero widely: inconclusive.
        assert_eq!(verdict_of((-0.20, 0.20), 0.05), TostVerdict::Inconclusive);
        assert_eq!(verdict_of((0.0, 0.20), 0.05), TostVerdict::Inconclusive);
    }

    #[test]
    fn low_n_zero_mean_is_inconclusive_not_no_effect() {
        // The sealed-simulation regime: n=24, mean exactly
        // 0, sd=0.5 => halfwidth >> delta => inconclusive.
        let mut diffs = vec![0.5; 12];
        diffs.extend(vec![-0.5; 12]);
        let r = tost_paired(STRICT, &diffs, 0.05, 0.05, DECLARED).unwrap();
        assert_eq!(r.mean, 0.0);
        assert_eq!(r.verdict, TostVerdict::Inconclusive);
        assert!(!r.headline_eligible);
        assert!(permitted_wording(&r).contains("inconclusive"));
        assert!(!permitted_wording(&r).contains("equivalent within"));
    }

    #[test]
    fn large_n_zero_mean_claims_equivalence_but_gate_stays_closed() {
        let mut diffs = vec![0.5; 768];
        diffs.extend(vec![-0.5; 768]);
        let r = tost_paired(STRICT, &diffs, 0.05, 0.05, DECLARED).unwrap();
        assert_eq!(r.verdict, TostVerdict::EquivalentWithin);
        assert!(!r.excludes_zero);
        // Diagnostic posture: even a claim is not headline
        // without a discharged premise.
        assert!(!r.headline_eligible);
        assert!(permitted_wording(&r).starts_with("diagnostic only"));
        let d = tost_paired(STRICT, &diffs, 0.05, 0.05, TostPremise::Discharged).unwrap();
        assert!(d.headline_eligible);
        assert!(permitted_wording(&d).contains("does not prove effect = 0"));
    }

    #[test]
    fn equivalent_can_exclude_zero() {
        // Nonzero but within margin: both facts reported,
        // neither merged into the other.
        let r = tost_summary(STRICT, 0.03, 0.005, 100, 0.05, 0.05, DECLARED).unwrap();
        assert_eq!(r.verdict, TostVerdict::EquivalentWithin);
        assert!(r.excludes_zero);
    }

    #[test]
    fn different_and_margin_monotonicity() {
        let r = tost_summary(STRICT, 0.10, 0.01, 100, 0.05, 0.05, DECLARED).unwrap();
        assert_eq!(r.verdict, TostVerdict::Different);
        // Widening delta only creates claims (margin
        // shopping, Lean claim_mono_margin).
        let wide = tost_summary(STRICT, 0.10, 0.01, 100, 0.15, 0.05, DECLARED).unwrap();
        assert_eq!(wide.verdict, TostVerdict::EquivalentWithin);
    }

    #[test]
    fn required_n_matches_sealed_simulation() {
        assert_eq!(required_n_80(0.5, 0.05, 0.05), Some(857));
        assert_eq!(required_n_80(0.0, 0.05, 0.05), None);
        assert_eq!(required_n_80(0.5, 0.0, 0.05), None);
        assert_eq!(required_n_80(0.5, 0.05, 0.025), None);
        // Halving delta quadruples n (sigma^2/delta^2 law).
        let a = required_n_80(0.5, 0.05, 0.05).unwrap() as f64;
        let b = required_n_80(0.5, 0.025, 0.05).unwrap() as f64;
        assert!((b / a - 4.0).abs() < 0.01);
    }

    #[test]
    fn refusals_are_none_never_zeroed() {
        assert!(tost_paired(STRICT, &[], 0.05, 0.05, DECLARED).is_none());
        assert!(tost_paired(STRICT, &[0.0], 0.05, 0.05, DECLARED).is_none());
        assert!(tost_paired(STRICT, &[0.0, f64::NAN], 0.05, 0.05, DECLARED).is_none());
        assert!(tost_paired(STRICT, &[0.0, 1.0], 0.0, 0.05, DECLARED).is_none());
        assert!(tost_paired(STRICT, &[0.0, 1.0], -0.05, 0.05, DECLARED).is_none());
        assert!(tost_paired(STRICT, &[0.0, 1.0], 0.05, 0.025, DECLARED).is_none());
        assert!(tost_summary(STRICT, f64::INFINITY, 0.01, 10, 0.05, 0.05, DECLARED).is_none());
        assert!(tost_summary(STRICT, 0.0, -0.01, 10, 0.05, 0.05, DECLARED).is_none());
        assert!(tost_summary(STRICT, 0.0, 0.01, 0, 0.05, 0.05, DECLARED).is_none());
    }

    #[test]
    fn zero_variance_is_data() {
        let r = tost_paired(STRICT, &[0.0; 24], 0.05, 0.05, DECLARED).unwrap();
        assert_eq!(r.se, 0.0);
        assert_eq!(r.interval, (0.0, 0.0));
        assert_eq!(r.verdict, TostVerdict::EquivalentWithin);
        assert_eq!(r.required_n_80, None);
        // Constant difference at the margin: Different.
        let r = tost_paired(STRICT, &[0.05; 24], 0.05, 0.05, DECLARED).unwrap();
        assert_eq!(r.verdict, TostVerdict::Different);
    }

    #[test]
    fn headline_gate_truth_table() {
        for v in [
            TostVerdict::EquivalentWithin,
            TostVerdict::Different,
            TostVerdict::Inconclusive,
        ] {
            assert!(!headline_eligible(DECLARED, v));
        }
        assert!(headline_eligible(
            TostPremise::Discharged,
            TostVerdict::EquivalentWithin
        ));
        assert!(!headline_eligible(
            TostPremise::Discharged,
            TostVerdict::Different
        ));
        assert!(!headline_eligible(
            TostPremise::Discharged,
            TostVerdict::Inconclusive
        ));
    }

    #[test]
    fn stream_kind_is_carried_not_mixed() {
        let r = tost_summary(
            StreamKind::ContentError,
            0.0,
            0.001,
            100,
            0.05,
            0.05,
            DECLARED,
        )
        .unwrap();
        assert_eq!(r.stream, StreamKind::ContentError);
        assert!(permitted_wording(&r).contains("content_error"));
    }
}
