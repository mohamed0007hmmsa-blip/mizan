//! Generalizability theory (G-theory) variance components for a
//! balanced models x branches x seeds battery: how dependably a
//! model's mean score generalizes beyond the exact branches and
//! seeds tested, and which facet (branch difficulty, item within
//! branch, model-by-branch profile, residual/dice) caps that
//! dependability.
//!
//! **Why.** Classical internal consistency (Cronbach alpha over all
//! branch-seed items) silently answers the fixed-facet question
//! "dependable on THESE branches/items". Mizan's claim is about
//! unseen task families, so the declared universe matters: with a
//! random-branch universe the model-by-branch profile variance
//! enters relative error as `vpb / B`, and no number of extra seeds
//! within the same branches removes that floor (sealed isolated
//! prototype, next15 team6-lit, 6/6 bars: alpha 0.987 vs G 0.939 vs
//! Phi 0.889 at illustrative components; doubling seeds 12->24
//! gained only +0.0041 G; G_fixed - G_random = 0.055 on identical
//! data). G-theory (Cronbach et al. 1972; Brennan 2001) is the
//! standard tool that prices exactly this. No novelty claimed.
//!
//! **Design.** Balanced `P` models x `B` branches x `I` seeds,
//! seed nested in branch, crossed with model (same seeds for every
//! model), one observation per cell, so model-by-item is confounded
//! with the residual. ANOVA method-of-moments components
//! `(vp, vb, vi, vpb, ve)`; raw estimates are reported untruncated
//! (negatives are sampling noise around a near-zero component and
//! are flagged, not hidden), coefficients use zero-truncated
//! components. Relative error `vpb/B + ve/(B*I)` (ranking models);
//! absolute error adds `vb/B + vi/(B*I)` (the headline percentage
//! against a fixed bar); `G_fixed` treats the tested branches as
//! the whole universe. The D-study table re-evaluates the same
//! formulas at other `(B, I)` so call allocation (more branches vs
//! more seeds) is priced before spending.
//!
//! **Declared limits.** Balanced designs only: unbalanced input is
//! refused with a typed error, never silently cell-dropped (REML /
//! unbalanced estimation is a separate unbuilt step). Branches and
//! seeds are treated as exchangeable draws from the declared
//! universe; that premise is declared, not discharged. With few
//! models the coefficient itself is unstable (next15: G RMSE 0.121
//! at P=6 vs 0.017 at P=40) — the report warns below P=10 and the
//! components, which rest on many cells, should be read first.
//! Binary strict scores give linear-probability components; prefer
//! the near-continuous content-error score for any
//! headline-adjacent reading, and never mix the two scores in one
//! table (the caller runs this once per score).
//!
//! **Honest gating.** Diagnostic-only, headline gate closed, ruler
//! unchanged: `headline_eligible` requires a discharged
//! exchangeable-universe premise AND at least 20 models (or pooled
//! waves) AND preregistered universe AND validated binary-score
//! behaviour. Reporting always passes
//! [`GtheoryPremise::DeclaredUndischarged`] and none of the rest,
//! so it is always `false` there, and
//! [`GReport::headline_coefficient`] refuses outright. Coefficients
//! are reported beside the branched leaderboard, each labelled with
//! its universe, never instead of the strict score.

/// Minimum models for a report at all (below this the model
/// component rests on <2 df and is refused, not zeroed).
pub const MIN_MODELS: usize = 3;
/// Minimum branches (a single branch has no branch facet).
pub const MIN_BRANCHES: usize = 2;
/// Minimum seeds per branch (one seed confounds item with branch).
pub const MIN_SEEDS: usize = 2;
/// Below this many models the coefficient is flagged unstable
/// (next15 B5: G RMSE 0.121 at P=6).
pub const SMALL_P_WARN: usize = 10;
/// Models (or pooled-wave equivalent) required before any
/// headline use could even be considered.
pub const HEADLINE_MIN_MODELS: usize = 20;

/// Whether the exchangeable-universe premise (branches/seeds are
/// draws from the declared universe of admissible tasks) is merely
/// declared or actually discharged. Reporting always uses
/// `DeclaredUndischarged`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GtheoryPremise {
    /// Declared in the report, not evidenced.
    DeclaredUndischarged,
    /// Discharged by a universe-sampling validation (unbuilt).
    Discharged,
}

impl GtheoryPremise {
    /// Stable string form for rendered reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            GtheoryPremise::DeclaredUndischarged => "declared_undischarged",
            GtheoryPremise::Discharged => "discharged",
        }
    }
}

/// One scored cell. Indices are dense ids assigned by the caller;
/// `score` is one score only (strict verdict OR content error,
/// never a mix — one report per score).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GCell {
    /// Model id, `0..P`.
    pub model: usize,
    /// Branch id, `0..B`.
    pub branch: usize,
    /// Seed id within branch, `0..I`.
    pub seed: usize,
    /// The cell score (finite).
    pub score: f64,
}

/// Why a battery was refused. Refusal is typed and total: no
/// partial report, no silent cell dropping, no zeroed fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GtheoryError {
    /// No cells at all.
    Empty,
    /// Fewer than [`MIN_MODELS`] models.
    TooFewModels,
    /// Fewer than [`MIN_BRANCHES`] branches.
    TooFewBranches,
    /// Fewer than [`MIN_SEEDS`] seeds per branch.
    TooFewSeeds,
    /// A cell score is NaN or infinite.
    NonFiniteScore,
    /// The same (model, branch, seed) appears twice.
    DuplicateCell,
    /// Some (model, branch, seed) combination is missing, so the
    /// design is not balanced.
    Unbalanced,
}

impl GtheoryError {
    /// Stable string form for rendered reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            GtheoryError::Empty => "empty",
            GtheoryError::TooFewModels => "too_few_models",
            GtheoryError::TooFewBranches => "too_few_branches",
            GtheoryError::TooFewSeeds => "too_few_seeds",
            GtheoryError::NonFiniteScore => "non_finite_score",
            GtheoryError::DuplicateCell => "duplicate_cell",
            GtheoryError::Unbalanced => "unbalanced",
        }
    }
}

/// Raw (untruncated) ANOVA variance-component estimates. Negatives
/// are kept and flagged in the report.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GComponents {
    /// Model (universe-score) variance.
    pub vp: f64,
    /// Branch-difficulty variance.
    pub vb: f64,
    /// Item-within-branch variance.
    pub vi: f64,
    /// Model-by-branch profile variance.
    pub vpb: f64,
    /// Residual variance (model-by-item confounded with dice).
    pub ve: f64,
}

impl GComponents {
    /// Zero-truncated copy used for coefficients.
    pub fn truncated(&self) -> GComponents {
        GComponents {
            vp: self.vp.max(0.0),
            vb: self.vb.max(0.0),
            vi: self.vi.max(0.0),
            vpb: self.vpb.max(0.0),
            ve: self.ve.max(0.0),
        }
    }

    /// True if any raw component is negative.
    pub fn any_negative(&self) -> bool {
        self.vp < 0.0 || self.vb < 0.0 || self.vi < 0.0 || self.vpb < 0.0 || self.ve < 0.0
    }
}

/// Coefficients at one design size, from truncated components.
/// `None` when the truncated model variance is zero (no signal to
/// generalize; a coefficient would be 0/0, not a measured zero).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GCoefficients {
    /// Branches in this design.
    pub branches: usize,
    /// Seeds per branch in this design.
    pub seeds: usize,
    /// Relative (ranking) coefficient, random-branch universe.
    pub g_random: Option<f64>,
    /// Absolute dependability, random-branch universe.
    pub phi_random: Option<f64>,
    /// Relative coefficient, fixed-branch universe (these branches
    /// are the whole universe).
    pub g_fixed: Option<f64>,
}

/// Coefficients from truncated components at design `(b, i)`.
/// Pure formula, shared by the report and the D-study table.
pub fn coefficients(c: &GComponents, b: usize, i: usize) -> GCoefficients {
    let t = c.truncated();
    let (bf, itf) = (b as f64, (b * i) as f64);
    let rel = t.vpb / bf + t.ve / itf;
    let abs = rel + t.vb / bf + t.vi / itf;
    // 0/0 guard: when universe variance and error are both
    // numerical zero relative to total component mass (degenerate
    // battery, e.g. scores determined by branch+item alone), the
    // ratio is noise, not a coefficient. A genuinely tiny vp with
    // normal error still yields a defined near-zero coefficient.
    let total = t.vp + t.vb + t.vi + t.vpb + t.ve;
    let ratio = |num: f64, err: f64| {
        if num <= 0.0 || num + err <= 1e-12 * total {
            None
        } else {
            Some(num / (num + err))
        }
    };
    GCoefficients {
        branches: b,
        seeds: i,
        g_random: ratio(t.vp, rel),
        phi_random: ratio(t.vp, abs),
        g_fixed: ratio(t.vp + t.vpb / bf, t.ve / itf),
    }
}

/// A full diagnostic report. Plain data; evidence only when this
/// crate produced it for that exact input.
#[derive(Clone, Debug, PartialEq)]
pub struct GReport {
    /// Models in the battery.
    pub models: usize,
    /// Branches in the battery.
    pub branches: usize,
    /// Seeds per branch.
    pub seeds: usize,
    /// Raw components (negatives kept).
    pub components: GComponents,
    /// Coefficients at the observed design.
    pub observed: GCoefficients,
    /// Cronbach alpha over all branch-seed items (fixed-facet
    /// comparator; `None` if total-score variance is zero).
    pub alpha: Option<f64>,
    /// D-study rows: seeds in {6,12,24,48} at observed branches,
    /// then branches in {9,12,18} at observed seeds.
    pub dstudy: Vec<GCoefficients>,
    /// True when models < [`SMALL_P_WARN`]: coefficient unstable.
    pub small_p_warning: bool,
    /// True when any raw component is negative (truncation used).
    pub negative_component_warning: bool,
    /// Premise the report was produced under.
    pub premise: GtheoryPremise,
    /// Always false under reporting premises; see module docs.
    pub headline_eligible: bool,
}

impl GReport {
    /// The headline coefficient, if eligible. Refuses (`None`)
    /// whenever the gate is closed, which is always in reporting.
    pub fn headline_coefficient(&self) -> Option<f64> {
        if self.headline_eligible {
            self.observed.g_random
        } else {
            None
        }
    }
}

/// Headline gate: discharged universe premise AND enough models
/// AND preregistered universe AND validated binary behaviour.
/// Reporting passes none of these, so this is false there.
pub fn headline_eligible(
    premise: GtheoryPremise,
    models: usize,
    universe_preregistered: bool,
    binary_validated: bool,
) -> bool {
    premise == GtheoryPremise::Discharged
        && models >= HEADLINE_MIN_MODELS
        && universe_preregistered
        && binary_validated
}

/// Estimate components and coefficients from a balanced battery.
/// Refuses (typed error) anything unbalanced, duplicated,
/// non-finite, or below the minimum design sizes.
pub fn gtheory_report(cells: &[GCell], premise: GtheoryPremise) -> Result<GReport, GtheoryError> {
    if cells.is_empty() {
        return Err(GtheoryError::Empty);
    }
    if cells.iter().any(|c| !c.score.is_finite()) {
        return Err(GtheoryError::NonFiniteScore);
    }
    let p = cells.iter().map(|c| c.model).max().unwrap() + 1;
    let b = cells.iter().map(|c| c.branch).max().unwrap() + 1;
    let i = cells.iter().map(|c| c.seed).max().unwrap() + 1;
    if p < MIN_MODELS {
        return Err(GtheoryError::TooFewModels);
    }
    if b < MIN_BRANCHES {
        return Err(GtheoryError::TooFewBranches);
    }
    if i < MIN_SEEDS {
        return Err(GtheoryError::TooFewSeeds);
    }
    // Dense balanced grid; a second write to a cell is a duplicate,
    // an unwritten cell is unbalanced. No silent dropping.
    let mut y = vec![f64::NAN; p * b * i];
    for c in cells {
        let slot = &mut y[(c.model * b + c.branch) * i + c.seed];
        if !slot.is_nan() {
            return Err(GtheoryError::DuplicateCell);
        }
        *slot = c.score;
    }
    if y.iter().any(|v| v.is_nan()) {
        return Err(GtheoryError::Unbalanced);
    }
    let at = |m: usize, br: usize, s: usize| y[(m * b + br) * i + s];
    let (pf, bf, itf) = (p as f64, b as f64, i as f64);
    let grand = y.iter().sum::<f64>() / y.len() as f64;
    let pm: Vec<f64> = (0..p)
        .map(|m| {
            (0..b)
                .flat_map(|br| (0..i).map(move |s| at(m, br, s)))
                .sum::<f64>()
                / (bf * itf)
        })
        .collect();
    let bm: Vec<f64> = (0..b)
        .map(|br| {
            (0..p)
                .flat_map(|m| (0..i).map(move |s| at(m, br, s)))
                .sum::<f64>()
                / (pf * itf)
        })
        .collect();
    let im: Vec<f64> = (0..b)
        .flat_map(|br| (0..i).map(move |s| (0..p).map(|m| at(m, br, s)).sum::<f64>() / pf))
        .collect();
    let pbm: Vec<f64> = (0..p)
        .flat_map(|m| (0..b).map(move |br| (0..i).map(|s| at(m, br, s)).sum::<f64>() / itf))
        .collect();
    let ms_p = bf * itf * pm.iter().map(|v| (v - grand).powi(2)).sum::<f64>() / (pf - 1.0);
    let ms_b = pf * itf * bm.iter().map(|v| (v - grand).powi(2)).sum::<f64>() / (bf - 1.0);
    let mut ss_i = 0.0;
    for br in 0..b {
        for s in 0..i {
            ss_i += (im[br * i + s] - bm[br]).powi(2);
        }
    }
    let ms_i = pf * ss_i / (bf * (itf - 1.0));
    let mut ss_pb = 0.0;
    for m in 0..p {
        for br in 0..b {
            ss_pb += (pbm[m * b + br] - pm[m] - bm[br] + grand).powi(2);
        }
    }
    let ms_pb = itf * ss_pb / ((pf - 1.0) * (bf - 1.0));
    let mut ss_e = 0.0;
    for m in 0..p {
        for br in 0..b {
            for s in 0..i {
                let resid = at(m, br, s) - pbm[m * b + br] - im[br * i + s] + bm[br];
                ss_e += resid * resid;
            }
        }
    }
    let ms_e = ss_e / (bf * (pf - 1.0) * (itf - 1.0));
    let ve = ms_e;
    let vpb = (ms_pb - ms_e) / itf;
    let vi = (ms_i - ms_e) / pf;
    let vb = (ms_b - pf * vi - itf * vpb - ve) / (pf * itf);
    let vp = (ms_p - itf * vpb - ve) / (bf * itf);
    let components = GComponents {
        vp,
        vb,
        vi,
        vpb,
        ve,
    };

    // Cronbach alpha over all B*I items (models x items).
    let k = b * i;
    let item_var_sum: f64 = (0..b)
        .flat_map(|br| (0..i).map(move |s| (br, s)))
        .map(|(br, s)| {
            let mean = im[br * i + s];
            (0..p).map(|m| (at(m, br, s) - mean).powi(2)).sum::<f64>() / (pf - 1.0)
        })
        .sum();
    let total_mean = pm.iter().sum::<f64>() / pf * k as f64;
    let total_var = pm
        .iter()
        .map(|v| (v * k as f64 - total_mean).powi(2))
        .sum::<f64>()
        / (pf - 1.0);
    // Same 0/0 guard as coefficients: total-score variance at
    // numerical zero relative to score scale makes alpha a noise
    // ratio (all models identical), so it is no-data, not a value.
    let t = components.truncated();
    let scale = grand * grand + t.vp + t.vb + t.vi + t.vpb + t.ve;
    let alpha = if total_var > 1e-12 * (k as f64).powi(2) * scale {
        Some(k as f64 / (k as f64 - 1.0) * (1.0 - item_var_sum / total_var))
    } else {
        None
    };

    let mut dstudy: Vec<GCoefficients> = [6usize, 12, 24, 48]
        .iter()
        .map(|&s| coefficients(&components, b, s))
        .collect();
    dstudy.extend(
        [9usize, 12, 18]
            .iter()
            .map(|&br| coefficients(&components, br, i)),
    );

    Ok(GReport {
        models: p,
        branches: b,
        seeds: i,
        components,
        observed: coefficients(&components, b, i),
        alpha,
        dstudy,
        small_p_warning: p < SMALL_P_WARN,
        negative_component_warning: components.any_negative(),
        premise,
        headline_eligible: headline_eligible(premise, p, false, false),
    })
}

/// One-line diagnostic rendering, universe-labelled, beside (never
/// instead of) the branched leaderboard.
pub fn render_gtheory_line(report: &GReport) -> String {
    let fmt = |v: Option<f64>| match v {
        Some(x) => format!("{x:.4}"),
        None => "no-data".to_string(),
    };
    let c = &report.components;
    format!(
        "gtheory diagnostic-only premise={} P={} B={} I={} \
         vp={:.4} vb={:.4} vi={:.4} vpb={:.4} ve={:.4} \
         G_random={} Phi_random={} G_fixed={} alpha_fixed_items={} \
         small_p_warning={} negative_component_warning={} headline_eligible={}",
        report.premise.as_str(),
        report.models,
        report.branches,
        report.seeds,
        c.vp,
        c.vb,
        c.vi,
        c.vpb,
        c.ve,
        fmt(report.observed.g_random),
        fmt(report.observed.phi_random),
        fmt(report.observed.g_fixed),
        fmt(report.alpha),
        report.small_p_warning,
        report.negative_component_warning,
        report.headline_eligible,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn grid(p: usize, b: usize, i: usize, f: impl Fn(usize, usize, usize) -> f64) -> Vec<GCell> {
        let mut out = Vec::new();
        for m in 0..p {
            for br in 0..b {
                for s in 0..i {
                    out.push(GCell {
                        model: m,
                        branch: br,
                        seed: s,
                        score: f(m, br, s),
                    });
                }
            }
        }
        out
    }

    #[test]
    fn ordering_and_gate() {
        // Deterministic pseudo-effects, no rng dependency.
        let cells = grid(12, 9, 12, |m, br, s| {
            ((m * 37 + br * 11 + s * 7) % 13) as f64 / 13.0 + m as f64 * 0.1
        });
        let r = gtheory_report(&cells, GtheoryPremise::DeclaredUndischarged).unwrap();
        let (g, phi, gf) = (
            r.observed.g_random.unwrap(),
            r.observed.phi_random.unwrap(),
            r.observed.g_fixed.unwrap(),
        );
        assert!(phi <= g && g <= gf, "{phi} {g} {gf}");
        assert!(!r.headline_eligible);
        assert_eq!(r.headline_coefficient(), None);
        assert!(!r.small_p_warning);
    }

    #[test]
    fn refusals_are_typed() {
        let d = GtheoryPremise::DeclaredUndischarged;
        assert_eq!(gtheory_report(&[], d), Err(GtheoryError::Empty));
        let mut cells = grid(4, 3, 3, |m, br, s| (m + br + s) as f64);
        cells.pop();
        assert_eq!(gtheory_report(&cells, d), Err(GtheoryError::Unbalanced));
        let mut cells = grid(4, 3, 3, |m, br, s| (m + br + s) as f64);
        cells.push(cells[0]);
        assert_eq!(gtheory_report(&cells, d), Err(GtheoryError::DuplicateCell));
        let cells = grid(2, 3, 3, |m, br, s| (m + br + s) as f64);
        assert_eq!(gtheory_report(&cells, d), Err(GtheoryError::TooFewModels));
        let cells = grid(4, 1, 3, |m, br, s| (m + br + s) as f64);
        assert_eq!(gtheory_report(&cells, d), Err(GtheoryError::TooFewBranches));
        let cells = grid(4, 3, 1, |m, br, s| (m + br + s) as f64);
        assert_eq!(gtheory_report(&cells, d), Err(GtheoryError::TooFewSeeds));
        let mut cells = grid(4, 3, 3, |m, br, s| (m + br + s) as f64);
        cells[0].score = f64::NAN;
        assert_eq!(gtheory_report(&cells, d), Err(GtheoryError::NonFiniteScore));
    }

    #[test]
    fn dstudy_branches_beat_seeds_when_profile_variance() {
        let c = GComponents {
            vp: 1.0,
            vb: 0.5,
            vi: 0.5,
            vpb: 0.5,
            ve: 1.0,
        };
        let g = |b: usize, i: usize| coefficients(&c, b, i).g_random.unwrap();
        // Fixed 108 calls: more branches strictly better.
        assert!(g(3, 36) < g(6, 18) && g(6, 18) < g(9, 12) && g(9, 12) < g(18, 6));
        // Seed doubling at B=9 gains little (profile floor).
        assert!(g(9, 24) - g(9, 12) < 0.01);
        // No profile variance: allocation-invariant at fixed calls.
        let c0 = GComponents { vpb: 0.0, ..c };
        let g0 = |b: usize, i: usize| coefficients(&c0, b, i).g_random.unwrap();
        assert!((g0(3, 36) - g0(36, 3)).abs() < 1e-12);
    }
}
