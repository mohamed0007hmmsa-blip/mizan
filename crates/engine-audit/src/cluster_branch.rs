//! Per-branch cluster correction: each branch (track) gets
//! its own ICC `rho`, DEFF, `n_eff` and cluster-robust SE,
//! beside the current uniform pooled correction.
//!
//! **Why.** The uniform correction in [`crate::cluster`]
//! pools every family as a cluster and estimates ONE rho.
//! Measured binary rho (mu = 0.5715, one mu point only) was
//! pooled 0.0674 but concentrated: crosslingual 0.5562,
//! excluding it -0.0371. A single rho therefore understates
//! the design effect of the high-rho branch (at m = 12:
//! DEFF 1 + 11*0.0674 = 1.74 uniform vs 1 + 11*0.5562 =
//! 7.12 for that branch, >4x) and overstates it for the
//! rest. Per-branch rho is required before any branch-level
//! precision claim; the pooled sandwich SE itself stays
//! consistent under heterogeneity, so this module does not
//! claim the pooled SE was wrong — it claims branch DEFF /
//! `n_eff` / intervals were.
//!
//! **Estimand and combination.** Task-weighted strict rate
//! over all branches (identical to the uniform pooled rate,
//! proved in `lean/ClusterBranch.lean`). Combined variance
//! `sum_b (N_b/N)^2 * se_b^2` under declared branch
//! independence, with a Satterthwaite df for the t interval.
//! The combined SE is sandwich-based: the noisy per-branch
//! rho estimates never enter it, they only drive the
//! per-branch DEFF/`n_eff` display. A branch with fewer
//! than two clusters has no identified rho/SE, so the
//! combined variance is `None` (no data) — never repaired
//! by assuming rho = 0 for that branch.
//!
//! **Honest gating.** Diagnostic-only, headline gate
//! closed, same discipline as [`crate::cluster`]: reporting
//! passes [`ClusterPremise::DeclaredUndischarged`], so
//! `headline_eligible` is always `false` there. Eligibility
//! additionally requires at least two branches and a
//! defined combined interval. Branch independence and
//! no-global-shock are declared, not discharged by rows.
//! One measured mu point: nothing here claims rho is
//! constant across mu, model, or difficulty.

use crate::cluster::{
    cluster_report, effective_n, t_crit_975, ClusterCount, ClusterPremise, ClusterReport,
};

/// One branch's clusters: `clusters` are the families (or
/// other declared cluster unit) inside branch `name`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchInput<'a> {
    /// Branch name (track); must be unique across inputs.
    pub name: &'a str,
    /// Cluster counts inside this branch (`>= 1` cluster).
    pub clusters: &'a [ClusterCount],
}

/// One branch's per-branch correction beside its weight in
/// the combined rate.
#[derive(Clone, Debug, PartialEq)]
pub struct BranchRho {
    /// Branch name, copied from the input.
    pub name: String,
    /// Task share `N_b / N` of this branch.
    pub weight: f64,
    /// This branch's own cluster report (own rho/DEFF/SE).
    pub report: ClusterReport,
    /// `(N_b/N)^2 * se_b^2`, this branch's contribution to
    /// the combined variance; `None` when `se_b` undefined.
    pub var_contribution: Option<f64>,
}

/// Per-branch correction for one labelled strict stream,
/// with the uniform pooled report kept beside it as the
/// differential. Plain data, forgeable by literal like the
/// other audit reports.
#[derive(Clone, Debug, PartialEq)]
pub struct BranchClusterReport {
    /// Per-branch reports, input order.
    pub branches: Vec<BranchRho>,
    /// Total clusters across branches.
    pub clusters: usize,
    /// Total scored tasks `N`.
    pub n: usize,
    /// Total strict passes.
    pub passes: usize,
    /// Task-weighted strict rate (the estimand; equals the
    /// uniform pooled rate exactly).
    pub rate: f64,
    /// Naive per-task Wald SE (independence assumed).
    pub naive_se: f64,
    /// Combined variance `sum_b (N_b/N)^2 se_b^2`; `None`
    /// when any branch SE is undefined (< 2 clusters).
    pub combined_var: Option<f64>,
    /// `sqrt(combined_var)`.
    pub combined_se: Option<f64>,
    /// Satterthwaite df for the combined variance; `None`
    /// when combined variance is undefined or exactly 0.
    pub satterthwaite_df: Option<f64>,
    /// Integer df used for t: floor of Satterthwaite,
    /// clamped to `[1, sum_b (C_b - 1)]`.
    pub df_used: Option<usize>,
    /// `t_{df_used, 0.975}` critical value used.
    pub t_crit: Option<f64>,
    /// Combined interval `rate +- t_crit * combined_se`,
    /// clamped to `[0, 1]`; a point interval when the
    /// combined SE is genuinely 0.
    pub combined_interval: Option<(f64, f64)>,
    /// `combined_var / naive_var`, raw (may be < 1 when
    /// sandwich SEs beat naive; reported, not hidden).
    pub deff_combined: Option<f64>,
    /// `N / deff_combined` via [`effective_n`]: `None`
    /// when `deff_combined < 1` (never claim more
    /// information than tasks supplied from a noisy SE).
    pub n_eff_combined: Option<f64>,
    /// Uniform pooled report over all clusters (the current
    /// correction), for the differential below.
    pub uniform: ClusterReport,
    /// `max_b rho_b - min_b rho_b` over branches with a
    /// defined raw ICC; `None` with fewer than two.
    pub rho_spread: Option<f64>,
    /// Branch with the largest raw ICC, when defined.
    pub rho_max_branch: Option<String>,
    /// Largest raw per-branch ICC, when defined.
    pub rho_max: Option<f64>,
    /// `combined_se / uniform.cluster_se`; near 1 means
    /// pooling did not distort the pooled SE even when
    /// branch rhos differ. `None` when either is undefined
    /// or the uniform SE is 0.
    pub se_ratio_vs_uniform: Option<f64>,
    /// Branches whose SE is undefined (< 2 clusters);
    /// combined variance is `None` iff this is > 0.
    pub branches_undefined_se: usize,
    /// Branches whose raw ICC is undefined.
    pub branches_undefined_rho: usize,
    /// Premise status this report was produced under.
    pub premise: ClusterPremise,
    /// Headline gate: discharged premise AND >= 2 branches
    /// AND defined combined interval. Always `false` in
    /// replay reporting.
    pub headline_eligible: bool,
}

/// Headline gate, isolated so it can be refuted directly.
pub fn branch_headline_eligible(
    premise: ClusterPremise,
    branches: usize,
    interval_defined: bool,
) -> bool {
    premise == ClusterPremise::Discharged && branches >= 2 && interval_defined
}

/// Summarise strict counts grouped by branch, each branch
/// grouped by cluster. Refuses (`None`) no branches, a
/// duplicate branch name (would double-count silently), an
/// empty branch, or any impossible cluster count — the
/// same no-data discipline as [`cluster_report`].
pub fn branch_cluster_report(
    inputs: &[BranchInput<'_>],
    premise: ClusterPremise,
) -> Option<BranchClusterReport> {
    if inputs.is_empty() {
        return None;
    }
    let mut names: Vec<&str> = inputs.iter().map(|b| b.name).collect();
    names.sort_unstable();
    if names.windows(2).any(|w| w[0] == w[1]) {
        return None;
    }
    let mut reports: Vec<ClusterReport> = Vec::with_capacity(inputs.len());
    for b in inputs {
        reports.push(cluster_report(b.clusters, premise)?);
    }
    let all: Vec<ClusterCount> = inputs
        .iter()
        .flat_map(|b| b.clusters.iter().copied())
        .collect();
    let uniform = cluster_report(&all, premise)?;

    let n = uniform.n;
    let passes = uniform.passes;
    let rate = uniform.rate;
    let naive_se = uniform.naive_se;

    let mut branches: Vec<BranchRho> = Vec::with_capacity(inputs.len());
    let mut branches_undefined_se = 0usize;
    let mut branches_undefined_rho = 0usize;
    for (b, report) in inputs.iter().zip(reports) {
        let weight = report.n as f64 / n as f64;
        let var_contribution = report.cluster_se.map(|se| weight * weight * se * se);
        if var_contribution.is_none() {
            branches_undefined_se += 1;
        }
        if report.icc.is_none() {
            branches_undefined_rho += 1;
        }
        branches.push(BranchRho {
            name: b.name.to_string(),
            weight,
            report,
            var_contribution,
        });
    }

    let (combined_var, satterthwaite_df, df_used, t_crit, combined_interval) =
        if branches_undefined_se > 0 {
            (None, None, None, None, None)
        } else {
            let contribs: Vec<f64> = branches
                .iter()
                .map(|b| b.var_contribution.unwrap_or(0.0))
                .collect();
            let var: f64 = contribs.iter().sum();
            if var <= 0.0 {
                // Every branch SE genuinely 0: point interval,
                // no df (0/0), named by df_used = None.
                (Some(0.0), None, None, None, Some((rate, rate)))
            } else {
                let denom: f64 = branches
                    .iter()
                    .zip(&contribs)
                    .map(|(b, a)| a * a / (b.report.clusters - 1) as f64)
                    .sum();
                let df_sat = var * var / denom;
                let df_cap: usize = branches.iter().map(|b| b.report.clusters - 1).sum();
                let df = (df_sat.floor() as usize).clamp(1, df_cap.max(1));
                let t = t_crit_975(df);
                let se = var.sqrt();
                let interval = t.map(|t| {
                    (
                        (rate - t * se).clamp(0.0, 1.0),
                        (rate + t * se).clamp(0.0, 1.0),
                    )
                });
                (Some(var), Some(df_sat), Some(df), t, interval)
            }
        };
    let combined_se = combined_var.map(f64::sqrt);
    let deff_combined = match combined_var {
        Some(v) if naive_se > 0.0 => Some(v / (naive_se * naive_se)),
        _ => None,
    };
    let n_eff_combined = deff_combined.and_then(|d| effective_n(n, d));
    let se_ratio_vs_uniform = match (combined_se, uniform.cluster_se) {
        (Some(se), Some(u)) if u > 0.0 => Some(se / u),
        _ => None,
    };

    let defined_rhos: Vec<(&str, f64)> = branches
        .iter()
        .filter_map(|b| b.report.icc.map(|r| (b.name.as_str(), r)))
        .collect();
    let (rho_spread, rho_max_branch, rho_max) = if defined_rhos.len() < 2 {
        (None, None, None)
    } else {
        let (max_name, max_rho) =
            defined_rhos
                .iter()
                .copied()
                .fold(defined_rhos[0], |a, b| if b.1 > a.1 { b } else { a });
        let min_rho = defined_rhos
            .iter()
            .map(|(_, r)| *r)
            .fold(f64::INFINITY, f64::min);
        (
            Some(max_rho - min_rho),
            Some(max_name.to_string()),
            Some(max_rho),
        )
    };

    Some(BranchClusterReport {
        clusters: uniform.clusters,
        branches,
        n,
        passes,
        rate,
        naive_se,
        combined_var,
        combined_se,
        satterthwaite_df,
        df_used,
        t_crit,
        combined_interval,
        deff_combined,
        n_eff_combined,
        uniform,
        rho_spread,
        rho_max_branch,
        rho_max,
        se_ratio_vs_uniform,
        branches_undefined_se,
        branches_undefined_rho,
        premise,
        headline_eligible: branch_headline_eligible(
            premise,
            inputs.len(),
            combined_interval.is_some(),
        ),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cc(passes: usize, n: usize) -> ClusterCount {
        ClusterCount { passes, n }
    }
    const DECLARED: ClusterPremise = ClusterPremise::DeclaredUndischarged;

    /// Prior-shaped fixture: one high-rho branch (clusters
    /// all-or-nothing), eight flat branches (every cluster
    /// exactly half), m = 12, C = 20 per branch.
    fn prior_shaped() -> (Vec<ClusterCount>, Vec<Vec<ClusterCount>>) {
        let mut hot = vec![cc(12, 12); 10];
        hot.extend(vec![cc(0, 12); 10]);
        let flat = (0..8).map(|_| vec![cc(6, 12); 20]).collect();
        (hot, flat)
    }

    #[test]
    fn overflowing_branch_totals_refused_not_panic() {
        let a = [cc(usize::MAX, usize::MAX), cc(1, 1)];
        let b = [cc(1, 2), cc(0, 2)];
        assert!(branch_cluster_report(
            &[
                BranchInput {
                    name: "a",
                    clusters: &a
                },
                BranchInput {
                    name: "b",
                    clusters: &b
                },
            ],
            DECLARED
        )
        .is_none());
    }

    #[test]
    fn concentrated_rho_per_branch_vs_uniform() {
        let (hot, flat) = prior_shaped();
        let names = [
            "crosslingual",
            "b1",
            "b2",
            "b3",
            "b4",
            "b5",
            "b6",
            "b7",
            "b8",
        ];
        let mut inputs = vec![BranchInput {
            name: names[0],
            clusters: &hot,
        }];
        for (i, f) in flat.iter().enumerate() {
            inputs.push(BranchInput {
                name: names[i + 1],
                clusters: f,
            });
        }
        let r = branch_cluster_report(&inputs, DECLARED).unwrap();
        // Hot branch rho = 1, DEFF = 12; flat rho < 0 raw,
        // DEFF = 1. Uniform pooled rho is diluted far below 1.
        assert!((r.branches[0].report.icc.unwrap() - 1.0).abs() < 1e-12);
        assert!((r.branches[0].report.deff.unwrap() - 12.0).abs() < 1e-9);
        assert_eq!(r.branches[1].report.deff, Some(1.0));
        assert!(r.uniform.icc.unwrap() < 0.2, "{:?}", r.uniform.icc);
        assert!(r.rho_spread.unwrap() > 1.0);
        assert_eq!(r.rho_max_branch.as_deref(), Some("crosslingual"));
        // Rate identity: combined rate == uniform rate == 0.5.
        assert!((r.rate - r.uniform.rate).abs() < 1e-12);
        assert!((r.rate - 0.5).abs() < 1e-12);
        // Combined var: only hot branch contributes,
        // (1/9)^2 * (0.25/19). Uniform sandwich pools the
        // flat clusters too; ratio reported, gate closed.
        let expect = (1.0_f64 / 81.0) * (0.25 / 19.0);
        assert!((r.combined_var.unwrap() - expect).abs() < 1e-15);
        assert!(r.se_ratio_vs_uniform.is_some());
        assert!(!r.headline_eligible);
        assert_eq!(r.branches_undefined_se, 0);
    }

    #[test]
    fn single_branch_reduces_to_uniform() {
        let counts = [cc(9, 12), cc(3, 12), cc(6, 12), cc(12, 12), cc(0, 12)];
        let r = branch_cluster_report(
            &[BranchInput {
                name: "only",
                clusters: &counts,
            }],
            DECLARED,
        )
        .unwrap();
        assert!((r.combined_se.unwrap() - r.uniform.cluster_se.unwrap()).abs() < 1e-15);
        assert!((r.se_ratio_vs_uniform.unwrap() - 1.0).abs() < 1e-12);
        assert_eq!(r.rho_spread, None); // one branch: no spread
                                        // Gate needs >= 2 branches even if premise discharged.
        assert!(!branch_headline_eligible(
            ClusterPremise::Discharged,
            1,
            true
        ));
        assert!(branch_headline_eligible(
            ClusterPremise::Discharged,
            2,
            true
        ));
        assert!(!branch_headline_eligible(DECLARED, 9, true));
        assert!(!branch_headline_eligible(
            ClusterPremise::Discharged,
            9,
            false
        ));
    }

    #[test]
    fn single_cluster_branch_is_no_data_not_rho_zero() {
        // Refutation arm: assuming rho = 0 for the
        // single-cluster branch would fabricate a combined
        // SE; the module refuses (combined None) instead.
        let a = [cc(6, 12), cc(3, 12), cc(9, 12)];
        let b = [cc(12, 12)];
        let r = branch_cluster_report(
            &[
                BranchInput {
                    name: "a",
                    clusters: &a,
                },
                BranchInput {
                    name: "b",
                    clusters: &b,
                },
            ],
            DECLARED,
        )
        .unwrap();
        assert_eq!(r.combined_var, None);
        assert_eq!(r.combined_se, None);
        assert_eq!(r.combined_interval, None);
        assert_eq!(r.branches_undefined_se, 1);
        assert_eq!(r.branches[1].report.icc, None);
        assert!(!r.headline_eligible);
        // Uniform pooled is still defined — differential
        // shows exactly what pooling hides.
        assert!(r.uniform.cluster_se.is_some());
    }

    #[test]
    fn invalid_inputs_refused() {
        let a = [cc(1, 2), cc(0, 2)];
        assert!(branch_cluster_report(&[], DECLARED).is_none());
        assert!(branch_cluster_report(
            &[
                BranchInput {
                    name: "x",
                    clusters: &a
                },
                BranchInput {
                    name: "x",
                    clusters: &a
                },
            ],
            DECLARED
        )
        .is_none()); // duplicate name
        assert!(branch_cluster_report(
            &[BranchInput {
                name: "x",
                clusters: &[]
            }],
            DECLARED
        )
        .is_none()); // empty branch
        let bad = [cc(3, 2), cc(0, 2)];
        assert!(branch_cluster_report(
            &[BranchInput {
                name: "x",
                clusters: &bad
            }],
            DECLARED
        )
        .is_none()); // passes > n
    }

    #[test]
    fn satterthwaite_df_between_min_and_sum() {
        // Two branches, C = 5 and C = 20: df_sat in
        // [min(4,19), 4+19], df_used its clamped floor.
        let a: Vec<ClusterCount> = (0..5).map(|i| cc(i * 3, 12)).collect();
        let b: Vec<ClusterCount> = (0..20).map(|i| cc((i * 7) % 13, 12)).collect();
        let r = branch_cluster_report(
            &[
                BranchInput {
                    name: "a",
                    clusters: &a,
                },
                BranchInput {
                    name: "b",
                    clusters: &b,
                },
            ],
            DECLARED,
        )
        .unwrap();
        let df = r.satterthwaite_df.unwrap();
        assert!((4.0 - 1e-9..=23.0 + 1e-9).contains(&df), "{df}");
        assert!(r.df_used.unwrap() >= 1 && r.df_used.unwrap() <= 23);
        let (lo, hi) = r.combined_interval.unwrap();
        assert!(lo >= 0.0 && hi <= 1.0 && lo <= r.rate && r.rate <= hi);
    }

    #[test]
    fn zero_variance_point_interval_no_df() {
        let a = vec![cc(6, 12); 10];
        let b = vec![cc(6, 12); 10];
        let r = branch_cluster_report(
            &[
                BranchInput {
                    name: "a",
                    clusters: &a,
                },
                BranchInput {
                    name: "b",
                    clusters: &b,
                },
            ],
            DECLARED,
        )
        .unwrap();
        assert_eq!(r.combined_var, Some(0.0));
        assert_eq!(r.combined_interval, Some((0.5, 0.5)));
        assert_eq!(r.satterthwaite_df, None);
        assert_eq!(r.df_used, None);
        // deff_combined = 0 < 1: n_eff refused, not > N.
        assert_eq!(r.deff_combined, Some(0.0));
        assert_eq!(r.n_eff_combined, None);
    }

    #[test]
    fn invariant_sweep_lcg() {
        let mut state = 0x0020_2612_2402_u64;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as usize
        };
        for _ in 0..3_000 {
            let nb = 1 + next() % 6;
            let owned: Vec<Vec<ClusterCount>> = (0..nb)
                .map(|_| {
                    let c = 1 + next() % 15;
                    (0..c)
                        .map(|_| {
                            let n = 1 + next() % 16;
                            cc(next() % (n + 1), n)
                        })
                        .collect()
                })
                .collect();
            let names: Vec<String> = (0..nb).map(|i| format!("b{i}")).collect();
            let inputs: Vec<BranchInput> = owned
                .iter()
                .zip(&names)
                .map(|(clusters, name)| BranchInput { name, clusters })
                .collect();
            let r = branch_cluster_report(&inputs, DECLARED).unwrap();
            assert!(!r.headline_eligible);
            assert!((r.rate - r.uniform.rate).abs() < 1e-12);
            let wsum: f64 = r.branches.iter().map(|b| b.weight).sum();
            assert!((wsum - 1.0).abs() < 1e-12);
            assert_eq!(r.combined_var.is_none(), r.branches_undefined_se > 0);
            if let Some(v) = r.combined_var {
                assert!(v >= 0.0);
                // Combined var <= max branch var (weights^2
                // sum <= 1): no branch amplified.
                let maxv = r
                    .branches
                    .iter()
                    .filter_map(|b| b.report.cluster_se)
                    .map(|se| se * se)
                    .fold(0.0_f64, f64::max);
                assert!(v <= maxv + 1e-15, "{v} > {maxv}");
            }
            if let Some((lo, hi)) = r.combined_interval {
                assert!(lo >= 0.0 && hi <= 1.0 && lo <= r.rate && r.rate <= hi);
            }
            if let Some(df) = r.satterthwaite_df {
                let cap: usize = r.branches.iter().map(|b| b.report.clusters - 1).sum();
                assert!(df <= cap as f64 + 1e-9, "{df} > {cap}");
            }
        }
    }
}
