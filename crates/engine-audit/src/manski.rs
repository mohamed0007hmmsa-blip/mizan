//! Manski partial-identification bounds for attrition on the
//! strict-verdict rate: with `s` strict passes observed among
//! `scored` rows and `m` missing (provider failure /
//! empty-no-usage = no-data under the locked attrition rule),
//! intended `N = scored + m`, the true strict rate over the
//! intended battery lies in `[s/N, (s+m)/N]` under NO
//! assumption on why rows are missing. Width is exactly the
//! missing share `m/N`; a two-model difference interval has
//! width `q_A + q_B`.
//!
//! **Why.** Every reported strict rate is a complete-case
//! estimate. Nothing else in the engine prices how far
//! provider missingness alone could move that rate or flip a
//! ranking. Classical (Manski 1990 worst-case bounds) — no
//! novelty claimed. Sealed isolated prototype (next5 team5,
//! 6/6): under fail-missing MNAR the naive rate overstated by
//! +0.0738 while the bounds covered the realized rate in
//! 20000/20000 reps, and in naive-ranking-flip reps the
//! difference interval contained 0 in 0.9352 of cases.
//!
//! **Declared limits.** Identification only: these bounds say
//! where the intended-battery rate must lie given the counts;
//! they carry NO sampling-uncertainty claim. Imbens–Manski
//! confidence widening is NOT done here, so a narrow (even
//! zero-width, `m = 0`) interval is not a confidence interval
//! for an underlying capability rate. Bounds do not repair
//! contamination, surface effects, or bias inside the scored
//! rows, and monotone/Lee-style tightening is deliberately
//! not offered: it is an assumption about the missingness
//! mechanism that can be wholly wrong (refuted in
//! `lean/Manski.lean`, `refute_monotone_unconditional`).
//! Strict verdict only — never applied to, or mixed with,
//! the closeness/content-error score.
//!
//! **Honest gating.** Diagnostic-only, headline gate closed,
//! ruler unchanged: `headline_eligible` requires a discharged
//! premise (attrition classification of every row correct:
//! missing rows truly no-data, empty-with-usage already
//! scored as true zero) AND a done-and-sealed sampling
//! widening. Reporting always passes
//! [`ManskiPremise::DeclaredUndischarged`] and no sampling
//! widening, so it is always `false` there. The bounds are
//! reported beside the leaderboard attrition counts they are
//! computed from, never instead of the strict score.
//!
//! **No-data discipline.** `intended == 0` or
//! `strict_passes > scored` is refused (`None`), never
//! zeroed. All-missing (`scored == 0`, `m > 0`) is the full
//! `[0, 1]` interval with `naive_rate == None` — no data is
//! not a measured zero. Endpoints are also exposed as exact
//! integer numerator/denominator pairs; sign identification
//! and the tipping point are decided by exact `u128`
//! cross-multiplication, never by float comparison.

/// Whether the attrition-classification premise is merely
/// declared or actually discharged by an audit of the rows.
/// Reporting always uses `DeclaredUndischarged`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ManskiPremise {
    /// Declared in the report, not discharged by the rows.
    DeclaredUndischarged,
    /// Discharged by an external row-classification audit
    /// (never by the counts alone).
    Discharged,
}

impl ManskiPremise {
    /// Stable machine-readable name for reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            ManskiPremise::DeclaredUndischarged => "declared_undischarged",
            ManskiPremise::Discharged => "discharged",
        }
    }
}

/// One model's attrition counts for the strict verdict:
/// `strict_passes` among `scored` rows, plus `missing`
/// no-data rows (provider errors / empty-no-usage). These
/// are exactly the leaderboard's scored/provider-error
/// counts; empty-with-usage rows are scored true zeros and
/// belong in `scored`, never in `missing`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AttritionCount {
    /// Strict passes among scored rows.
    pub strict_passes: usize,
    /// Scored rows (verdict present).
    pub scored: usize,
    /// Missing rows (no-data under the locked attrition rule).
    pub missing: usize,
}

impl AttritionCount {
    /// Intended battery size `scored + missing`.
    pub fn intended(&self) -> usize {
        self.scored + self.missing
    }
    /// Counts are usable: some intended row exists and
    /// passes cannot exceed scored rows.
    pub fn is_valid(&self) -> bool {
        self.intended() > 0 && self.strict_passes <= self.scored
    }
}

/// Manski bounds for one model's strict rate. Plain data,
/// forgeable by literal like the other audit reports:
/// evidence only when this crate produced it for that input.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ManskiReport {
    /// Strict passes observed, `s`.
    pub strict_passes: usize,
    /// Scored rows.
    pub scored: usize,
    /// Missing (no-data) rows, `m`.
    pub missing: usize,
    /// Intended battery size, `N = scored + missing`.
    pub intended: usize,
    /// Complete-case strict rate `s / scored`; `None` when
    /// nothing was scored (no data, not a measured zero).
    pub naive_rate: Option<f64>,
    /// Lower bound `s / N` (every missing row fails).
    pub lower: f64,
    /// Upper bound `(s + m) / N` (every missing row passes).
    pub upper: f64,
    /// Exact lower endpoint `(s, N)`.
    pub lower_exact: (usize, usize),
    /// Exact upper endpoint `(s + m, N)`.
    pub upper_exact: (usize, usize),
    /// Width `upper - lower`, exactly the missing share.
    pub width: f64,
    /// Missing share `m / N` (identical to `width`).
    pub missing_share: f64,
    /// Premise status this report was produced under.
    pub premise: ManskiPremise,
    /// Headline gate: discharged premise AND sealed sampling
    /// widening. Always `false` in reporting (neither holds).
    pub headline_eligible: bool,
}

/// Sign of a two-model strict-rate difference when attrition
/// alone cannot overturn it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignIdentified {
    /// Every completion has A strictly above B.
    AAboveB,
    /// Every completion has A strictly below B.
    ABelowB,
}

impl SignIdentified {
    /// Stable machine-readable name for reports.
    pub fn as_str(&self) -> &'static str {
        match self {
            SignIdentified::AAboveB => "a_above_b",
            SignIdentified::ABelowB => "a_below_b",
        }
    }
}

/// Manski bounds for the strict-rate difference A − B.
/// Width is `q_A + q_B` exactly; the sign is identified only
/// when the interval excludes 0 (touching 0 does not count).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ManskiDiffReport {
    /// Lower bound `s_A/N_A − (s_B + m_B)/N_B`.
    pub lower: f64,
    /// Upper bound `(s_A + m_A)/N_A − s_B/N_B`.
    pub upper: f64,
    /// Width, exactly `missing_share_a + missing_share_b`.
    pub width: f64,
    /// A's missing share `m_A / N_A`.
    pub missing_share_a: f64,
    /// B's missing share `m_B / N_B`.
    pub missing_share_b: f64,
    /// `Some` only when the interval excludes 0, decided by
    /// exact integer cross-multiplication.
    pub sign_identified: Option<SignIdentified>,
    /// Minimum passes among A's missing rows for A's rate to
    /// reach B's upper bound (B's missing all fail); `None`
    /// if impossible even if every A-missing row passes.
    pub tipping_point_a: Option<usize>,
    /// Premise status this report was produced under.
    pub premise: ManskiPremise,
    /// Headline gate; always `false` in reporting.
    pub headline_eligible: bool,
}

/// Headline gate, isolated so it can be refuted directly:
/// eligible only with a discharged premise AND a done,
/// sealed sampling widening (Imbens–Manski). Neither holds
/// in reporting, so the gate is closed there; a narrow or
/// zero width alone opens nothing (Lean
/// `refute_gate_opens_on_zero_width`).
pub fn headline_eligible(premise: ManskiPremise, sampling_widening_sealed: bool) -> bool {
    premise == ManskiPremise::Discharged && sampling_widening_sealed
}

/// Manski bounds for one model. Refuses (`None`) an empty
/// intended battery or `strict_passes > scored` — impossible
/// counts are no data, never a measured zero.
pub fn manski_report(count: AttritionCount, premise: ManskiPremise) -> Option<ManskiReport> {
    if !count.is_valid() {
        return None;
    }
    let n = count.intended();
    let lower = count.strict_passes as f64 / n as f64;
    let upper = (count.strict_passes + count.missing) as f64 / n as f64;
    let missing_share = count.missing as f64 / n as f64;
    Some(ManskiReport {
        strict_passes: count.strict_passes,
        scored: count.scored,
        missing: count.missing,
        intended: n,
        naive_rate: (count.scored > 0).then_some(count.strict_passes as f64 / count.scored as f64),
        lower,
        upper,
        lower_exact: (count.strict_passes, n),
        upper_exact: (count.strict_passes + count.missing, n),
        width: missing_share,
        missing_share,
        premise,
        // No sampling widening exists in this module.
        headline_eligible: headline_eligible(premise, false),
    })
}

/// Minimum passes among A's missing rows for A's strict rate
/// to reach B's upper bound, assuming B's missing rows all
/// fail. `None` if impossible even if all A's missing pass;
/// `Some(0)` if already there. Exact integer arithmetic:
/// smallest `k <= m_A` with `(s_A + k) * N_B >= (s_B + m_B) * N_A`.
/// Refuses invalid counts.
pub fn tipping_point(a: AttritionCount, b: AttritionCount) -> Option<Option<usize>> {
    if !a.is_valid() || !b.is_valid() {
        return None;
    }
    let (na, nb) = (a.intended() as u128, b.intended() as u128);
    let target = (b.strict_passes + b.missing) as u128 * na;
    // (s_A + k) * N_B >= target  <=>  s_A + k >= ceil(target / N_B)
    let need = target.div_ceil(nb);
    let k = need.saturating_sub(a.strict_passes as u128);
    Some((k <= a.missing as u128).then_some(k as usize))
}

/// Manski bounds for the strict-rate difference A − B.
/// Refuses invalid counts on either side.
pub fn manski_diff_report(
    a: AttritionCount,
    b: AttritionCount,
    premise: ManskiPremise,
) -> Option<ManskiDiffReport> {
    if !a.is_valid() || !b.is_valid() {
        return None;
    }
    let (na, nb) = (a.intended(), b.intended());
    let lower =
        a.strict_passes as f64 / na as f64 - (b.strict_passes + b.missing) as f64 / nb as f64;
    let upper =
        (a.strict_passes + a.missing) as f64 / na as f64 - b.strict_passes as f64 / nb as f64;
    let missing_share_a = a.missing as f64 / na as f64;
    let missing_share_b = b.missing as f64 / nb as f64;
    // Sign by exact cross-multiplication, never floats:
    // lower > 0 <=> s_A * N_B > (s_B + m_B) * N_A, etc.
    let (na128, nb128) = (na as u128, nb as u128);
    let sign_identified =
        if a.strict_passes as u128 * nb128 > (b.strict_passes + b.missing) as u128 * na128 {
            Some(SignIdentified::AAboveB)
        } else if (a.strict_passes + a.missing) as u128 * nb128 < b.strict_passes as u128 * na128 {
            Some(SignIdentified::ABelowB)
        } else {
            None
        };
    Some(ManskiDiffReport {
        lower,
        upper,
        width: missing_share_a + missing_share_b,
        missing_share_a,
        missing_share_b,
        sign_identified,
        tipping_point_a: tipping_point(a, b)?,
        premise,
        headline_eligible: headline_eligible(premise, false),
    })
}

/// One diagnostic line to print beside a model's leaderboard
/// attrition counts. Always states the width (= missing
/// share), the identification-only scope, and the closed
/// headline gate, so the line cannot be read as a confidence
/// interval or a replacement score.
pub fn render_line(label: &str, r: &ManskiReport) -> String {
    let naive = match r.naive_rate {
        Some(v) => format!("{v:.4}"),
        None => "no_data".to_string(),
    };
    format!(
        "{label} manski_attrition_diagnostic: strict {}/{} scored, {} missing of {} intended; \
         naive_rate={naive}; identified_rate=[{:.4}, {:.4}]; width={:.4} (=missing_share); \
         identification_only_no_sampling_claim; headline_eligible=false",
        r.strict_passes, r.scored, r.missing, r.intended, r.lower, r.upper, r.width
    )
}

/// JSON fragment for the same diagnostic, for beside-attrition
/// machine reporting. Numbers are finite by construction
/// (intended >= 1); `naive_rate` renders `null` when nothing
/// was scored, never NaN.
pub fn render_json(r: &ManskiReport) -> String {
    let naive = match r.naive_rate {
        Some(v) => format!("{v:.6}"),
        None => "null".to_string(),
    };
    format!(
        "{{\"diagnostic_only\":true,\"headline_eligible\":false,\
         \"scope\":\"identification_only_no_sampling_claim\",\
         \"strict_passes\":{},\"scored\":{},\"missing\":{},\"intended\":{},\
         \"naive_rate\":{naive},\"lower\":{:.6},\"upper\":{:.6},\
         \"width\":{:.6},\"missing_share\":{:.6},\"premise\":\"{}\"}}",
        r.strict_passes,
        r.scored,
        r.missing,
        r.intended,
        r.lower,
        r.upper,
        r.width,
        r.missing_share,
        r.premise.as_str()
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ac(strict_passes: usize, scored: usize, missing: usize) -> AttritionCount {
        AttritionCount {
            strict_passes,
            scored,
            missing,
        }
    }
    const DECLARED: ManskiPremise = ManskiPremise::DeclaredUndischarged;
    const EPS: f64 = 1e-12;

    #[test]
    fn prototype_differential_bounds() {
        // Isolated prototype (next5 team5) test values:
        // bounds(105, 168, 32) = (105/200, 137/200).
        let r = manski_report(ac(105, 168, 32), DECLARED).unwrap();
        assert_eq!(r.lower_exact, (105, 200));
        assert_eq!(r.upper_exact, (137, 200));
        assert!((r.lower - 105.0 / 200.0).abs() < EPS);
        assert!((r.upper - 137.0 / 200.0).abs() < EPS);
        assert!((r.width - 32.0 / 200.0).abs() < EPS);
        assert_eq!(r.width, r.missing_share);
        assert!((r.naive_rate.unwrap() - 0.625).abs() < EPS);
        assert!(!r.headline_eligible);
        // bounds(7, 10, 0) collapses; bounds(0, 0, 5) = [0, 1].
        let r = manski_report(ac(7, 10, 0), DECLARED).unwrap();
        assert_eq!((r.lower, r.upper, r.width), (0.7, 0.7, 0.0));
        let r = manski_report(ac(0, 0, 5), DECLARED).unwrap();
        assert_eq!((r.lower, r.upper, r.width), (0.0, 1.0, 1.0));
        assert_eq!(r.naive_rate, None); // no data, not zero
    }

    #[test]
    fn prototype_differential_diff_and_tipping() {
        // Prototype: diff_bounds(105,168,32, 110,190,10)
        // = (-15/200, 27/200), width 42/200, tipping 15.
        let d = manski_diff_report(ac(105, 168, 32), ac(110, 190, 10), DECLARED).unwrap();
        assert!((d.lower - (-15.0 / 200.0)).abs() < EPS, "{}", d.lower);
        assert!((d.upper - 27.0 / 200.0).abs() < EPS, "{}", d.upper);
        assert!((d.width - 42.0 / 200.0).abs() < EPS);
        assert_eq!(d.sign_identified, None); // naive flip refused
        assert_eq!(d.tipping_point_a, Some(15));
        assert!(!d.headline_eligible);
        // Prototype tipping edges.
        assert_eq!(tipping_point(ac(0, 10, 0), ac(9, 10, 0)), Some(None));
        assert_eq!(tipping_point(ac(9, 10, 0), ac(0, 10, 0)), Some(Some(0)));
    }

    #[test]
    fn invalid_counts_refused_not_zeroed() {
        // Deliberate stricter-than-prototype deviation:
        // prototype bounds(0,0,0) = (0,1); product no-data
        // discipline refuses an empty intended battery.
        assert_eq!(manski_report(ac(0, 0, 0), DECLARED), None);
        assert_eq!(manski_report(ac(3, 2, 5), DECLARED), None);
        assert_eq!(manski_diff_report(ac(0, 0, 0), ac(1, 2, 0), DECLARED), None);
        assert_eq!(manski_diff_report(ac(1, 2, 0), ac(3, 2, 0), DECLARED), None);
        assert_eq!(tipping_point(ac(0, 0, 0), ac(1, 2, 0)), None);
    }

    #[test]
    fn sign_identified_both_directions_and_touching_zero() {
        // A [0.80, 0.85] vs B [0.50, 0.55]: sign identified.
        let d = manski_diff_report(ac(80, 95, 5), ac(50, 95, 5), DECLARED).unwrap();
        assert_eq!(d.sign_identified, Some(SignIdentified::AAboveB));
        let d = manski_diff_report(ac(50, 95, 5), ac(80, 95, 5), DECLARED).unwrap();
        assert_eq!(d.sign_identified, Some(SignIdentified::ABelowB));
        // Unequal intended N, hand-checked: A s=1, scored=2,
        // m=2 -> [1/4, 3/4]; B s=1, scored=4, m=0 -> [1/4,1/4].
        // Diff [0, 1/2], width 2/4 + 0; touching 0 is NOT
        // sign-identified; tipping k=0 (already at B upper).
        let d = manski_diff_report(ac(1, 2, 2), ac(1, 4, 0), DECLARED).unwrap();
        assert!((d.lower - 0.0).abs() < EPS && (d.upper - 0.5).abs() < EPS);
        assert!((d.width - 0.5).abs() < EPS);
        assert_eq!(d.sign_identified, None);
        assert_eq!(d.tipping_point_a, Some(0));
    }

    #[test]
    fn monotone_tightening_not_offered_refutation_arm() {
        // Lean refute_monotone_unconditional counts: s=50 of
        // 100 scored, m=100, k=90 missing pass -> true 0.70,
        // above the naive 0.50. Bounds must contain 0.70 and
        // the upper bound must exceed the naive rate: no
        // free tightening to the complete-case rate.
        let r = manski_report(ac(50, 100, 100), DECLARED).unwrap();
        assert!((r.naive_rate.unwrap() - 0.5).abs() < EPS);
        assert!(r.lower <= 0.70 && 0.70 <= r.upper);
        assert!(r.upper > r.naive_rate.unwrap());
        assert!((r.width - 0.5).abs() < EPS);
    }

    #[test]
    fn headline_gate_closed_in_reporting() {
        // Even zero width (m = 0) + discharged premise: no
        // sealed sampling widening, gate stays closed.
        let r = manski_report(ac(7, 10, 0), ManskiPremise::Discharged).unwrap();
        assert_eq!(r.width, 0.0);
        assert!(!r.headline_eligible);
        assert!(!headline_eligible(DECLARED, true));
        assert!(!headline_eligible(ManskiPremise::Discharged, false));
        assert!(!headline_eligible(DECLARED, false));
        assert!(headline_eligible(ManskiPremise::Discharged, true));
    }

    #[test]
    fn render_beside_attrition_states_limits() {
        let r = manski_report(ac(105, 168, 32), DECLARED).unwrap();
        let line = render_line("model-x", &r);
        assert!(line.contains("32 missing of 200 intended"), "{line}");
        assert!(line.contains("width=0.1600 (=missing_share)"), "{line}");
        assert!(
            line.contains("identification_only_no_sampling_claim"),
            "{line}"
        );
        assert!(line.contains("headline_eligible=false"), "{line}");
        let json = render_json(&r);
        assert!(json.contains("\"diagnostic_only\":true"), "{json}");
        assert!(json.contains("\"headline_eligible\":false"), "{json}");
        assert!(!json.contains("NaN") && !json.contains("inf"), "{json}");
        // All-missing renders null naive, never NaN/zero.
        let r = manski_report(ac(0, 0, 5), DECLARED).unwrap();
        assert!(render_json(&r).contains("\"naive_rate\":null"));
        assert!(render_line("m", &r).contains("naive_rate=no_data"));
    }

    #[test]
    fn invariant_sweep_lcg() {
        // Deterministic sweep: width = missing share exactly,
        // every completion k in [0, m] inside the bounds
        // (exact integer form), naive inside bounds, diff
        // width = q_A + q_B, sign soundness against sampled
        // completions, tipping minimality by brute force,
        // gate always closed under declared premise.
        let mut state = 0x2026_1224_u64;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as usize
        };
        for _ in 0..5_000 {
            let mk = |next: &mut dyn FnMut() -> usize| {
                let scored = next() % 60;
                let missing = next() % 60;
                let s = if scored == 0 {
                    0
                } else {
                    next() % (scored + 1)
                };
                ac(s, scored, missing)
            };
            let a = mk(&mut next);
            let b = mk(&mut next);
            if !a.is_valid() || !b.is_valid() {
                continue;
            }
            let r = manski_report(a, DECLARED).unwrap();
            assert!(!r.headline_eligible);
            assert_eq!(r.width, a.missing as f64 / a.intended() as f64);
            assert!(r.lower <= r.upper && r.lower >= 0.0 && r.upper <= 1.0);
            for k in 0..=a.missing {
                let done = a.strict_passes + k;
                assert!(r.lower_exact.0 <= done && done <= r.upper_exact.0);
            }
            if let Some(naive) = r.naive_rate {
                assert!(r.lower - EPS <= naive && naive <= r.upper + EPS);
            }
            let d = manski_diff_report(a, b, DECLARED).unwrap();
            assert!(!d.headline_eligible);
            let expect_w =
                a.missing as f64 / a.intended() as f64 + b.missing as f64 / b.intended() as f64;
            assert!((d.width - expect_w).abs() < EPS);
            assert!((d.upper - d.lower - d.width).abs() < 1e-9);
            // Sign soundness over corner completions.
            let rate =
                |c: AttritionCount, k: usize| (c.strict_passes + k) as f64 / c.intended() as f64;
            match d.sign_identified {
                Some(SignIdentified::AAboveB) => {
                    assert!(rate(a, 0) > rate(b, b.missing))
                }
                Some(SignIdentified::ABelowB) => {
                    assert!(rate(a, a.missing) < rate(b, 0))
                }
                None => assert!(d.lower <= EPS && d.upper >= -EPS),
            }
            // Tipping point vs brute force (exact integers).
            let brute = (0..=a.missing).find(|&k| {
                (a.strict_passes + k) as u128 * b.intended() as u128
                    >= (b.strict_passes + b.missing) as u128 * a.intended() as u128
            });
            assert_eq!(d.tipping_point_a, brute);
        }
    }
}
