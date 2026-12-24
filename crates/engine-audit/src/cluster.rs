//! Cluster-robust correction for strict-pass rates grouped
//! into families (clusters): ANOVA intracluster correlation
//! (ICC), Kish design effect `DEFF = 1 + (m0 - 1) * rho`,
//! effective sample size `n_eff = N / DEFF`, and a
//! task-weighted cluster-robust (sandwich) standard error
//! with a `t_{C-1}` interval beside the naive per-task one.
//!
//! **Why.** Tasks inside one family share rule/skeleton, so
//! one model's outcomes within a family are plausibly
//! correlated (`rho > 0`). Per-task intervals then overstate
//! precision by about `DEFF`; `n_eff` is closer to the
//! number of families than to the number of tasks. Classical
//! (Kish 1965; Liang–Zeger; Cameron–Miller) — no novelty
//! claimed. Sealed simulation (next4 team1, 8/8): at
//! `C=20, m=12, rho=0.2` naive 95% coverage was 0.7377 vs
//! cluster-t 0.9482; at `rho=0.5`, 0.5673 vs 0.9489.
//! Mizan's actual `rho` per branch/model is measured from
//! the supplied rows here, never assumed.
//!
//! **Estimand.** Task-weighted mean (every scored task
//! counts once), declared in every report. The unweighted
//! cluster mean is reported beside it only to expose
//! informative cluster size: when family sizes correlate
//! with family rates the two differ, and silently swapping
//! them changes the estimand (refuted in
//! `lean/ClusterRobust.lean`, `refute_unweighted_cluster_mean`).
//!
//! **Honest gating.** Diagnostic-only, headline gate closed:
//! replayed rows do not discharge the premises (families are
//! the right cluster unit; clusters independent of each
//! other; no global shock shared across families — provider,
//! day, format — which clustering does *not* fix, refuted in
//! Lean `refute_global_shock`). `headline_eligible` requires
//! a discharged premise *and* at least two clusters *and* a
//! defined interval; reporting always passes
//! [`ClusterPremise::DeclaredUndischarged`], so it is always
//! `false` there. A narrow interval alone gates nothing.
//!
//! **No-data discipline.** No clusters, an empty cluster, or
//! `passes > n` is refused (`None`), never zeroed. One
//! cluster: rate is defined, ICC/DEFF/`n_eff`/cluster
//! interval are `None` (no between-cluster information).
//! All-identical outcomes: ICC is `None` (0/0), while the
//! sandwich SE is genuinely 0. Negative ICC estimates are
//! reported raw and clamped to `[0, 1]` only for DEFF, so
//! DEFF never claims *more* precision than naive from
//! estimation noise (antithetic `rho < 0` exists in theory;
//! claiming it from a noisy estimate would be dishonest).

/// Alpha for the cluster-t interval (95% nominal).
pub const CLUSTER_ALPHA: f64 = 0.05;

/// Whether the cluster premises (right unit, independent
/// clusters, no global shock) are merely declared or
/// actually discharged by a design argument. Reporting
/// always uses `DeclaredUndischarged`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClusterPremise {
    /// Declared in the report, not discharged by the rows.
    DeclaredUndischarged,
    /// Discharged by an external design argument (never by
    /// replayed rows alone).
    Discharged,
}

impl ClusterPremise {
    /// Stable machine-readable name for reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            ClusterPremise::DeclaredUndischarged => "declared_undischarged",
            ClusterPremise::Discharged => "discharged",
        }
    }
}

/// One cluster's strict outcome count: `passes` of `n`
/// scored tasks in one family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClusterCount {
    /// Strict passes in this cluster.
    pub passes: usize,
    /// Scored tasks in this cluster (`>= 1`).
    pub n: usize,
}

/// Cluster-robust summary of one labelled strict stream.
/// Plain data, forgeable by literal like the other audit
/// reports: evidence only when this crate produced it for
/// that exact input.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ClusterReport {
    /// Number of clusters (families), `C`.
    pub clusters: usize,
    /// Total scored tasks, `N`.
    pub n: usize,
    /// Total strict passes.
    pub passes: usize,
    /// Task-weighted strict rate (the estimand).
    pub rate: f64,
    /// Unweighted mean of cluster rates; differs from `rate`
    /// under informative cluster size. Diagnostic only.
    pub unweighted_cluster_mean: f64,
    /// Smallest cluster size.
    pub cluster_size_min: usize,
    /// Largest cluster size.
    pub cluster_size_max: usize,
    /// Mean cluster size `N / C`.
    pub cluster_size_mean: f64,
    /// ANOVA ICC estimate, raw (may be negative). `None`
    /// when undefined: `C < 2`, every cluster size 1, or
    /// zero total variance (all outcomes identical).
    pub icc: Option<f64>,
    /// ICC clamped to `[0, 1]`; the value DEFF uses.
    pub icc_clamped: Option<f64>,
    /// Effective cluster size `m0` of the unequal-size ANOVA
    /// estimator; equals `m` when sizes are equal. `None`
    /// exactly when `icc` is `None`.
    pub m0: Option<f64>,
    /// Design effect `1 + (m0 - 1) * icc_clamped`, `>= 1`.
    pub deff: Option<f64>,
    /// Effective sample size `N / DEFF`, `<= N`.
    pub n_eff: Option<f64>,
    /// Naive per-task Wald standard error
    /// `sqrt(rate * (1 - rate) / N)` (independence assumed).
    pub naive_se: f64,
    /// Task-weighted cluster-robust sandwich standard error
    /// `sqrt(C/(C-1) * sum_c (k_c - n_c*rate)^2) / N`.
    /// `None` when `C < 2`. For equal cluster sizes this is
    /// exactly the cluster-mean standard error.
    pub cluster_se: Option<f64>,
    /// `t_{C-1, 1-alpha/2}` critical value used.
    pub t_crit: Option<f64>,
    /// Cluster-t interval `rate +- t_crit * cluster_se`,
    /// clamped to `[0, 1]`. `None` when `C < 2`.
    pub cluster_t_interval: Option<(f64, f64)>,
    /// Unclamped half-width ratio cluster-t / naive-Wald
    /// (`z = 1.959964`); `None` when either half-width is
    /// undefined or the naive one is 0 (rate 0 or 1).
    pub width_ratio: Option<f64>,
    /// `C < 10`: t interval is honest but wide and the ICC
    /// estimate is noisy; named, never hidden.
    pub few_clusters: bool,
    /// Premise status this report was produced under.
    pub premise: ClusterPremise,
    /// Headline gate: discharged premise AND `C >= 2` AND a
    /// defined interval. Always `false` in replay reporting.
    pub headline_eligible: bool,
}

/// Two-sided 97.5% Student-t critical value for `df`
/// degrees of freedom; `None` for `df == 0`. Exact table
/// for `df <= 30`, Hill/Cornish–Fisher expansion in `1/df`
/// above that (error < 1e-4 at `df = 31`, shrinking).
pub fn t_crit_975(df: usize) -> Option<f64> {
    // Standard t_{df,0.975} table, df = 1..=30.
    const TABLE: [f64; 30] = [
        12.706_205, 4.302_653, 3.182_446, 2.776_445, 2.570_582, 2.446_912, 2.364_624, 2.306_004,
        2.262_157, 2.228_139, 2.200_985, 2.178_813, 2.160_369, 2.144_787, 2.131_450, 2.119_905,
        2.109_816, 2.100_922, 2.093_024, 2.085_963, 2.079_614, 2.073_873, 2.068_658, 2.063_899,
        2.059_539, 2.055_529, 2.051_831, 2.048_407, 2.045_230, 2.042_272,
    ];
    if df == 0 {
        return None;
    }
    if df <= 30 {
        return Some(TABLE[df - 1]);
    }
    let z = 1.959_963_984_540_054_f64;
    let d = df as f64;
    let g1 = (z * z * z + z) / 4.0;
    let g2 = (5.0 * z.powi(5) + 16.0 * z * z * z + 3.0 * z) / 96.0;
    Some(z + g1 / d + g2 / (d * d))
}

/// Kish design effect `1 + (m - 1) * rho` for cluster size
/// `m` and ICC `rho` clamped to `[0, 1]`; `None` for
/// `m == 0` or non-finite `rho`. `m == 1` gives exactly 1
/// at any `rho` (one task per family is independent
/// sampling; Lean `deff_m_one`).
pub fn design_effect(m: f64, rho: f64) -> Option<f64> {
    if !m.is_finite() || m < 1.0 || !rho.is_finite() {
        return None;
    }
    Some(1.0 + (m - 1.0) * rho.clamp(0.0, 1.0))
}

/// Effective sample size `n / deff`; `None` unless both are
/// finite and positive and `deff >= 1` (a DEFF below 1
/// would claim more information than tasks supplied).
pub fn effective_n(n: usize, deff: f64) -> Option<f64> {
    if n == 0 || !deff.is_finite() || deff < 1.0 {
        return None;
    }
    Some(n as f64 / deff)
}

/// Headline gate, isolated so it can be refuted directly:
/// eligible only with a discharged premise, at least two
/// clusters, and a defined cluster-t interval.
pub fn headline_eligible(premise: ClusterPremise, clusters: usize, interval_defined: bool) -> bool {
    premise == ClusterPremise::Discharged && clusters >= 2 && interval_defined
}

/// Summarise strict counts grouped by cluster (family).
/// Refuses (`None`) an empty slice, an empty cluster, or
/// `passes > n` — impossible counts are no data, never a
/// measured zero.
pub fn cluster_report(counts: &[ClusterCount], premise: ClusterPremise) -> Option<ClusterReport> {
    if counts.is_empty() || counts.iter().any(|c| c.n == 0 || c.passes > c.n) {
        return None;
    }
    let clusters = counts.len();
    // Checked totals: `ClusterCount` fields are public, so a
    // forged huge count must be refused (`None`, no data)
    // like every other impossible count above -- an unchecked
    // sum panics on overflow in debug and wraps to a wrong
    // rate in release (regression: two clusters near
    // `usize::MAX`).
    let mut n: usize = 0;
    let mut passes: usize = 0;
    for c in counts {
        n = n.checked_add(c.n)?;
        passes = passes.checked_add(c.passes)?;
    }
    let rate = passes as f64 / n as f64;
    let unweighted_cluster_mean = counts
        .iter()
        .map(|c| c.passes as f64 / c.n as f64)
        .sum::<f64>()
        / clusters as f64;
    let cluster_size_min = counts.iter().map(|c| c.n).min().unwrap_or(0);
    let cluster_size_max = counts.iter().map(|c| c.n).max().unwrap_or(0);
    let cluster_size_mean = n as f64 / clusters as f64;
    let naive_se = (rate * (1.0 - rate) / n as f64).sqrt();

    // One-way ANOVA ICC(1,1), unequal sizes (Shrout-Fleiss /
    // Donner): MSB between, MSW within, m0 effective size.
    let (icc, m0) = if clusters < 2 || n <= clusters {
        (None, None)
    } else {
        let c = clusters as f64;
        let nf = n as f64;
        let ss_between: f64 = counts
            .iter()
            .map(|k| {
                let p = k.passes as f64 / k.n as f64;
                k.n as f64 * (p - rate) * (p - rate)
            })
            .sum();
        let ss_within: f64 = counts
            .iter()
            .map(|k| {
                let p = k.passes as f64 / k.n as f64;
                k.n as f64 * p * (1.0 - p)
            })
            .sum();
        let msb = ss_between / (c - 1.0);
        let msw = ss_within / (nf - c);
        let sum_sq_sizes: f64 = counts.iter().map(|k| (k.n as f64).powi(2)).sum();
        let m0 = (nf - sum_sq_sizes / nf) / (c - 1.0);
        let denom = msb + (m0 - 1.0) * msw;
        if denom <= 0.0 || !denom.is_finite() {
            // All outcomes identical: ICC is 0/0, no data.
            (None, None)
        } else {
            (Some((msb - msw) / denom), Some(m0))
        }
    };
    let icc_clamped = icc.map(|r| r.clamp(0.0, 1.0));
    let deff = match (m0, icc_clamped) {
        (Some(m), Some(rho)) => design_effect(m, rho),
        _ => None,
    };
    let n_eff = deff.and_then(|d| effective_n(n, d));

    // Task-weighted sandwich SE with the C/(C-1) factor;
    // equal sizes reduce exactly to cluster-mean SE.
    let (cluster_se, t_crit, cluster_t_interval) = if clusters < 2 {
        (None, None, None)
    } else {
        let c = clusters as f64;
        let ss_resid: f64 = counts
            .iter()
            .map(|k| {
                let resid = k.passes as f64 - k.n as f64 * rate;
                resid * resid
            })
            .sum();
        let se = ((c / (c - 1.0)) * ss_resid).sqrt() / n as f64;
        let t = t_crit_975(clusters - 1);
        let interval = t.map(|t| {
            (
                (rate - t * se).clamp(0.0, 1.0),
                (rate + t * se).clamp(0.0, 1.0),
            )
        });
        (Some(se), t, interval)
    };
    let width_ratio = match (cluster_se, t_crit) {
        (Some(se), Some(t)) if naive_se > 0.0 => Some(t * se / (1.959_963_984_540_054 * naive_se)),
        _ => None,
    };

    Some(ClusterReport {
        clusters,
        n,
        passes,
        rate,
        unweighted_cluster_mean,
        cluster_size_min,
        cluster_size_max,
        cluster_size_mean,
        icc,
        icc_clamped,
        m0,
        deff,
        n_eff,
        naive_se,
        cluster_se,
        t_crit,
        cluster_t_interval,
        width_ratio,
        few_clusters: clusters < 10,
        premise,
        headline_eligible: headline_eligible(premise, clusters, cluster_t_interval.is_some()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cc(passes: usize, n: usize) -> ClusterCount {
        ClusterCount { passes, n }
    }
    const DECLARED: ClusterPremise = ClusterPremise::DeclaredUndischarged;

    #[test]
    fn overflowing_totals_refused_not_panic() {
        // Regression (next9 safety): public ClusterCount
        // fields near usize::MAX used to overflow the total
        // sums (panic in debug, wrapped rate in release).
        let counts = [cc(usize::MAX, usize::MAX), cc(1, 1)];
        assert!(cluster_report(&counts, DECLARED).is_none());
        let counts = [cc(usize::MAX / 2 + 1, usize::MAX / 2 + 1), cc(1, 1)];
        assert!(cluster_report(&counts, DECLARED).is_some());
    }

    #[test]
    fn perfect_correlation_deff_is_m_and_n_eff_is_c() {
        // 20 families x 12, half all-pass half all-fail:
        // rho = 1, DEFF = 12, n_eff = 20 (Lean deff_rho_one).
        let mut counts = vec![cc(12, 12); 10];
        counts.extend(vec![cc(0, 12); 10]);
        let r = cluster_report(&counts, DECLARED).unwrap();
        assert_eq!((r.clusters, r.n, r.passes), (20, 240, 120));
        assert!((r.rate - 0.5).abs() < 1e-12);
        assert!((r.icc.unwrap() - 1.0).abs() < 1e-12, "{:?}", r.icc);
        assert!((r.deff.unwrap() - 12.0).abs() < 1e-9);
        assert!((r.n_eff.unwrap() - 20.0).abs() < 1e-9);
        // Sandwich SE = sqrt(sample var of cluster rates / C)
        // = sqrt((20*0.25/19)/20) = sqrt(0.25/19); naive
        // understates ~12x in variance (refute_naive_perfect).
        assert!((r.cluster_se.unwrap() - (0.25_f64 / 19.0).sqrt()).abs() < 1e-12);
        assert!((r.naive_se - (0.25_f64 / 240.0).sqrt()).abs() < 1e-12);
        let ratio = r.width_ratio.unwrap();
        assert!(ratio > 3.6 && ratio < 3.8, "{ratio}"); // sqrt(12)*t19/z
        assert!(!r.headline_eligible && !r.few_clusters);
    }

    #[test]
    fn no_correlation_icc_near_zero_deff_near_one() {
        // Every family exactly 6/12: MSB = 0, ICC negative
        // raw, clamped 0, DEFF exactly 1, n_eff = N.
        let counts = vec![cc(6, 12); 20];
        let r = cluster_report(&counts, DECLARED).unwrap();
        assert!(r.icc.unwrap() < 0.0, "{:?}", r.icc);
        assert_eq!(r.icc_clamped, Some(0.0));
        assert_eq!(r.deff, Some(1.0));
        assert_eq!(r.n_eff, Some(240.0));
        assert_eq!(r.cluster_se, Some(0.0));
        assert_eq!(r.cluster_t_interval, Some((0.5, 0.5)));
    }

    #[test]
    fn known_icc_deff_n_eff_values() {
        // Hand-checked: C=4, m=4, passes 4,4,0,0 -> rho=1.
        // C=2 families (3/4, 1/4): rate .5, ss_between=.5,
        // MSB=.5, ss_within=1.5, MSW=.25, m0=4,
        // ICC=(.5-.25)/(.5+3*.25)=.2, DEFF=1+3*.2=1.6,
        // n_eff=8/1.6=5.
        let r = cluster_report(&[cc(3, 4), cc(1, 4)], DECLARED).unwrap();
        assert!((r.icc.unwrap() - 0.2).abs() < 1e-12);
        assert!((r.m0.unwrap() - 4.0).abs() < 1e-12);
        assert!((r.deff.unwrap() - 1.6).abs() < 1e-12);
        assert!((r.n_eff.unwrap() - 5.0).abs() < 1e-12);
        assert!(r.few_clusters);
        // t_1 = 12.706: interval clamps to [0,1], honest.
        assert_eq!(r.cluster_t_interval, Some((0.0, 1.0)));
    }

    #[test]
    fn informative_cluster_size_task_weighted_estimand() {
        // Refutation arm: m=4 p=.8 vs m=20 p=.2 style, exact
        // counts: (16/20?) use (4/5?) keep integers:
        // A: 8/10 (.8), B: 4/20 (.2) -> task rate 12/30=.4,
        // unweighted cluster mean .5. Estimand stays .4.
        let r = cluster_report(&[cc(8, 10), cc(4, 20)], DECLARED).unwrap();
        assert!((r.rate - 0.4).abs() < 1e-12);
        assert!((r.unweighted_cluster_mean - 0.5).abs() < 1e-12);
        assert_eq!((r.cluster_size_min, r.cluster_size_max), (10, 20));
    }

    #[test]
    fn single_cluster_and_singletons_are_no_data_not_zero() {
        let r = cluster_report(&[cc(7, 10)], DECLARED).unwrap();
        assert_eq!(r.rate, 0.7);
        assert_eq!(r.icc, None);
        assert_eq!(r.deff, None);
        assert_eq!(r.n_eff, None);
        assert_eq!(r.cluster_se, None);
        assert_eq!(r.cluster_t_interval, None);
        assert!(!r.headline_eligible);
        // All singletons: m=1, DEFF would be 1 but ICC is
        // unidentified; sandwich SE still defined.
        let r = cluster_report(&[cc(1, 1), cc(0, 1), cc(1, 1), cc(0, 1)], DECLARED).unwrap();
        assert_eq!(r.icc, None);
        assert_eq!(r.deff, None);
        assert!(r.cluster_se.is_some());
        // All identical: ICC 0/0 -> None, SE genuinely 0.
        let r = cluster_report(&[cc(5, 5), cc(5, 5)], DECLARED).unwrap();
        assert_eq!(r.icc, None);
        assert_eq!(r.cluster_se, Some(0.0));
        assert_eq!(r.width_ratio, None); // naive SE = 0
    }

    #[test]
    fn invalid_counts_refused() {
        assert_eq!(cluster_report(&[], DECLARED), None);
        assert_eq!(cluster_report(&[cc(0, 0)], DECLARED), None);
        assert_eq!(cluster_report(&[cc(3, 2)], DECLARED), None);
        assert_eq!(design_effect(0.0, 0.5), None);
        assert_eq!(design_effect(12.0, f64::NAN), None);
        assert_eq!(design_effect(1.0, 1.0), Some(1.0));
        assert_eq!(design_effect(12.0, 0.2), Some(1.0 + 11.0 * 0.2));
        assert_eq!(design_effect(12.0, -0.5), Some(1.0)); // clamped
        assert_eq!(effective_n(240, 0.5), None); // DEFF < 1 refused
        assert_eq!(effective_n(0, 2.0), None);
        assert_eq!(t_crit_975(0), None);
    }

    #[test]
    fn t_crit_table_and_expansion() {
        assert!((t_crit_975(4).unwrap() - 2.776_445).abs() < 1e-9);
        assert!((t_crit_975(19).unwrap() - 2.093_024).abs() < 1e-9);
        // Expansion continuity at df=31 (table df=30: 2.042272)
        // and limit z.
        let t31 = t_crit_975(31).unwrap();
        assert!(t31 < 2.042_272 && t31 > 2.03, "{t31}");
        assert!((t_crit_975(100_000).unwrap() - 1.959_964).abs() < 1e-4);
        // Monotone decreasing in df.
        let mut prev = f64::INFINITY;
        for df in 1..=200 {
            let t = t_crit_975(df).unwrap();
            assert!(t < prev, "df {df}");
            prev = t;
        }
    }

    #[test]
    fn headline_gate_closed_without_discharged_premise() {
        // Even perfect data + defined interval: declared
        // premise never gates (Lean gate refutations).
        let counts = vec![cc(6, 12); 20];
        let r = cluster_report(&counts, DECLARED).unwrap();
        assert!(!r.headline_eligible);
        assert!(!headline_eligible(DECLARED, 20, true));
        assert!(!headline_eligible(ClusterPremise::Discharged, 1, true));
        assert!(!headline_eligible(ClusterPremise::Discharged, 20, false));
        assert!(headline_eligible(ClusterPremise::Discharged, 20, true));
        let r = cluster_report(&counts, ClusterPremise::Discharged).unwrap();
        assert!(r.headline_eligible);
    }

    #[test]
    fn boundary_exactly_two_clusters_singletons_and_t_crit_df30() {
        // Mutation survivors (team3 rocket-fortify): the gate
        // boundary clusters >= 2 was only tested at 1 and 20.
        assert!(headline_eligible(ClusterPremise::Discharged, 2, true));
        assert!(!headline_eligible(ClusterPremise::Discharged, 2, false));
        assert!(!headline_eligible(DECLARED, 2, true));
        let r = cluster_report(&[cc(6, 12), cc(3, 12)], ClusterPremise::Discharged).unwrap();
        assert!(r.headline_eligible);
        assert!(r.cluster_t_interval.is_some());
        // All-singleton clusters: n == clusters, ICC is no
        // data (None), never a measured zero.
        let r = cluster_report(&[cc(1, 1), cc(0, 1), cc(1, 1)], DECLARED).unwrap();
        assert_eq!(r.icc, None);
        assert_eq!(r.m0, None);
        assert_eq!(r.deff, None);
        assert_eq!(r.n_eff, None);
        // Near-zero-variance ICC: denom = 0.5 (in (0, 1]), so
        // ICC is defined and exactly 0 here; a denom <= 1.0
        // guard would wrongly report no data.
        let r = cluster_report(&[cc(1, 2), cc(0, 2)], DECLARED).unwrap();
        assert_eq!(r.icc, Some(0.0));
        assert_eq!(r.m0, Some(2.0));
        // t-crit table/expansion boundary pinned tightly:
        // df=30 is the last table entry, df=31 the first
        // Cornish-Fisher value (g2 term included).
        assert!((t_crit_975(30).unwrap() - 2.042_272).abs() < 1e-9);
        assert!((t_crit_975(31).unwrap() - 2.039_425_906_241_401_5).abs() < 1e-12);
        assert!((t_crit_975(60).unwrap() - 2.000_285_865_771_624_5).abs() < 1e-12);
    }

    #[test]
    fn invariant_sweep_lcg() {
        // Deterministic sweep: DEFF >= 1, n_eff <= N,
        // interval inside [0,1] containing rate, ICC clamped
        // in [0,1], gate closed under declared premise.
        let mut state = 0x2026_1224_u64;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as usize
        };
        for _ in 0..5_000 {
            let c = 1 + next() % 30;
            let counts: Vec<ClusterCount> = (0..c)
                .map(|_| {
                    let n = 1 + next() % 24;
                    cc(next() % (n + 1), n)
                })
                .collect();
            let r = cluster_report(&counts, DECLARED).unwrap();
            assert!(!r.headline_eligible);
            assert!(r.rate >= 0.0 && r.rate <= 1.0);
            if let Some(d) = r.deff {
                assert!(d >= 1.0 && d <= r.cluster_size_max as f64 + 1e-9, "{d}");
                assert!(r.n_eff.unwrap() <= r.n as f64 + 1e-9);
                assert!(r.n_eff.unwrap() > 0.0);
            }
            if let Some(rho) = r.icc_clamped {
                assert!((0.0..=1.0).contains(&rho));
            }
            if let Some((lo, hi)) = r.cluster_t_interval {
                assert!(lo >= 0.0 && hi <= 1.0 && lo <= r.rate && r.rate <= hi);
            }
            assert_eq!(r.few_clusters, r.clusters < 10);
        }
    }

    #[test]
    fn equal_size_sandwich_equals_cluster_mean_se() {
        // Differential identity: equal m, sandwich SE ==
        // sd(cluster rates)/sqrt(C) exactly (float dust only).
        let counts = [cc(9, 12), cc(3, 12), cc(6, 12), cc(12, 12), cc(0, 12)];
        let r = cluster_report(&counts, DECLARED).unwrap();
        let rates: Vec<f64> = counts.iter().map(|k| k.passes as f64 / 12.0).collect();
        let mean = rates.iter().sum::<f64>() / 5.0;
        let var = rates.iter().map(|p| (p - mean).powi(2)).sum::<f64>() / 4.0;
        assert!((r.cluster_se.unwrap() - (var / 5.0).sqrt()).abs() < 1e-12);
        assert!((r.rate - mean).abs() < 1e-12);
    }
}
