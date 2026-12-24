//! DIF twin calibration: paired surface-renaming contrasts and the
//! flag scale they support.
//!
//! **Responsibility.** Given per-pair logit contrasts `d_i`
//! (renamed-twin minus base, same certificate-unique ideal, disjoint
//! surface letters) and separated-control contrasts `c_i`, compute
//! the uniform-DIF mean, per-stratum means, heterogeneity `Q`
//! (nonuniform DIF), the pairing variance ratio, and the calibration
//! scale `t_n = 1.96 * sd_d / sqrt(n)` with the pair count required
//! for a 0.25-logit flag. This is the product form of the sealed
//! 2026-12-24 twin-calibration design (32 pairs/stratum, strata
//! A in {4,5,6}, Pythia-160m + Qwen2.5-0.5B local exact candidate
//! distributions).
//!
//! **Honest scope.** Fresh tasks measure surface non-invariance /
//! the false-flag baseline, never contamination: nothing here is
//! planted or memorized, and a calibrated `t_n` bounds false flags
//! without proving invariance (Lean: `lean/DifTwinCalibration.lean`,
//! refutations included). Pairing efficiency (variance ratio < 1)
//! validates the instrument, not the null. Empty or degenerate
//! input is `no_data` with `NaN` statistics, never a measured zero.
//!
//! **Depends on.** `engine-core` canonical `mean_f64`/`sample_var_f64` only. Deterministic: no RNG; bootstrap and
//! sign-flip inference stay in the measurement harness, this module
//! owns the closed-form statistics both sides must agree on.

use engine_core::{mean_f64 as mean, sample_var_f64 as sample_var};

/// Practical flag threshold in logits (preregistered; ~ETS delta
/// 0.59, below category B). A flag additionally needs the bootstrap
/// CI to exclude 0 -- the point estimate alone never flags.
pub const FLAG_LOGITS: f64 = 0.25;
/// Normal multiplier for the calibration scale `t_n`.
pub const Z_95: f64 = 1.96;
/// Negligible band: `|mean d|` below this is killed-negligible when
/// the CI also covers 0 (preregistered, both families).
pub const NEGLIGIBLE_LOGITS: f64 = 0.10;

/// One stratum's paired contrasts (e.g. one alphabet size).
#[derive(Clone, Debug, PartialEq)]
pub struct Stratum {
    /// Paired renamed-minus-base logit contrasts `d_i`.
    pub d: Vec<f64>,
    /// Separated-control contrasts `c_i` (different item, renamed
    /// surface); same length as `d` in a well-formed battery.
    pub c: Vec<f64>,
}

/// Calibration report over a whole twin battery.
///
/// `no_data` is true iff there are zero pairs or any contrast is
/// non-finite; then every statistic is `NaN`. Reports are plain
/// data and forgeable by literal; they are evidence only when this
/// module produced them for that exact input.
#[derive(Clone, Debug, PartialEq)]
pub struct DifTwinReport {
    /// Total pairs across strata (the named denominator).
    pub n_pairs: usize,
    /// True iff no usable pairs: statistics are `NaN`, not zero.
    pub no_data: bool,
    /// Pooled mean paired contrast (uniform surface DIF, logits).
    pub mean_d: f64,
    /// Sample sd of paired contrasts (per-pair surface noise).
    pub sd_d: f64,
    /// Per-stratum mean contrasts, input order.
    pub stratum_mean_d: Vec<f64>,
    /// Heterogeneity `Q` across strata (inverse-variance weights).
    pub heterogeneity_q: f64,
    /// `Q` degrees of freedom (`strata - 1`, saturating).
    pub heterogeneity_df: usize,
    /// `Var(d) / Var(c)`; below 1 means pairing cuts contrast
    /// variance versus separated controls.
    pub var_ratio_d_over_c: f64,
    /// Calibration scale `t_n = 1.96 * sd_d / sqrt(n_pairs)`.
    pub flag_scale_t: f64,
    /// Pairs required for `t_n <= FLAG_LOGITS` at this `sd_d`
    /// (`usize::MAX` when `sd_d` is not finite/positive... a zero
    /// sd needs 0 pairs by the formula; declared, not hidden).
    pub n_required_for_flag: usize,
    /// Split-half means (even/odd pair index within stratum).
    pub half_mean_d: [f64; 2],
}

/// Calibration scale `t_n = 1.96 * sd / sqrt(n)`; `NaN` for
/// `n == 0` or non-finite/negative `sd`. More pairs never raise it
/// (Lean `flag_scale_antitone_in_n`, squared form).
pub fn flag_scale(sd_d: f64, n_pairs: usize) -> f64 {
    if n_pairs == 0 || !sd_d.is_finite() || sd_d < 0.0 {
        return f64::NAN;
    }
    Z_95 * sd_d / (n_pairs as f64).sqrt()
}

/// Least `n` with `flag_scale(sd_d, n) <= FLAG_LOGITS`, i.e.
/// `ceil((1.96 * sd_d / 0.25)^2)`; `usize::MAX` for invalid `sd_d`.
pub fn n_required(sd_d: f64) -> usize {
    if !sd_d.is_finite() || sd_d < 0.0 {
        return usize::MAX;
    }
    let raw = (Z_95 * sd_d / FLAG_LOGITS).powi(2);
    if raw >= usize::MAX as f64 {
        return usize::MAX;
    }
    raw.ceil() as usize
}

/// Logit with the preregistered clip `[1e-9, 1 - 1e-9]`;
/// `NaN` in, `NaN` out.
pub fn logit_clipped(p: f64) -> f64 {
    if !p.is_finite() {
        return f64::NAN;
    }
    let p = p.clamp(1e-9, 1.0 - 1e-9);
    (p / (1.0 - p)).ln()
}

/// Analyze a twin battery. Strata with mismatched `d`/`c` lengths
/// or non-finite contrasts make the whole report `no_data`:
/// silently dropping pairs would change the denominator.
pub fn analyze(strata: &[Stratum]) -> DifTwinReport {
    let n_pairs: usize = strata.iter().map(|s| s.d.len()).sum();
    let well_formed = n_pairs > 0
        && strata
            .iter()
            .all(|s| s.d.len() == s.c.len() && s.d.iter().chain(s.c.iter()).all(|x| x.is_finite()));
    if !well_formed {
        return DifTwinReport {
            n_pairs,
            no_data: true,
            mean_d: f64::NAN,
            sd_d: f64::NAN,
            stratum_mean_d: Vec::new(),
            heterogeneity_q: f64::NAN,
            heterogeneity_df: strata.len().saturating_sub(1),
            var_ratio_d_over_c: f64::NAN,
            flag_scale_t: f64::NAN,
            n_required_for_flag: usize::MAX,
            half_mean_d: [f64::NAN, f64::NAN],
        };
    }
    let all_d: Vec<f64> = strata.iter().flat_map(|s| s.d.iter().copied()).collect();
    let all_c: Vec<f64> = strata.iter().flat_map(|s| s.c.iter().copied()).collect();
    let mean_d = mean(&all_d);
    let var_d = sample_var(&all_d, mean_d);
    let sd_d = var_d.sqrt();
    let mean_c = mean(&all_c);
    let var_c = sample_var(&all_c, mean_c);
    let stratum_mean_d: Vec<f64> = strata
        .iter()
        .map(|s| if s.d.is_empty() { f64::NAN } else { mean(&s.d) })
        .collect();
    // Heterogeneity Q, inverse-variance weights from stratum
    // sample variances (Breslow-Day analogue on paired contrasts).
    let mut w_sum = 0.0;
    let mut wm_num = 0.0;
    let mut weights = Vec::with_capacity(strata.len());
    for s in strata {
        let w = if s.d.len() >= 2 {
            let v = sample_var(&s.d, mean(&s.d)) / s.d.len() as f64;
            if v > 0.0 && v.is_finite() {
                1.0 / v
            } else {
                f64::NAN
            }
        } else {
            f64::NAN
        };
        weights.push(w);
        if w.is_finite() {
            w_sum += w;
            wm_num += w * mean(&s.d);
        }
    }
    let heterogeneity_q = if w_sum > 0.0 && weights.iter().all(|w| w.is_finite()) {
        let wm = wm_num / w_sum;
        weights
            .iter()
            .zip(stratum_mean_d.iter())
            .map(|(w, m)| w * (m - wm) * (m - wm))
            .sum()
    } else {
        f64::NAN
    };
    let mut half_sum = [0.0f64; 2];
    let mut half_n = [0usize; 2];
    for s in strata {
        for (i, d) in s.d.iter().enumerate() {
            half_sum[i % 2] += d;
            half_n[i % 2] += 1;
        }
    }
    let half_mean_d = [
        if half_n[0] > 0 {
            half_sum[0] / half_n[0] as f64
        } else {
            f64::NAN
        },
        if half_n[1] > 0 {
            half_sum[1] / half_n[1] as f64
        } else {
            f64::NAN
        },
    ];
    DifTwinReport {
        n_pairs,
        no_data: false,
        mean_d,
        sd_d,
        stratum_mean_d,
        heterogeneity_q,
        heterogeneity_df: strata.len().saturating_sub(1),
        var_ratio_d_over_c: var_d / var_c,
        flag_scale_t: flag_scale(sd_d, n_pairs),
        n_required_for_flag: n_required(sd_d),
        half_mean_d,
    }
}

/// Preregistered verdicts that need only this report plus the
/// harness bootstrap CI. `ci95` is `(low, high)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DifVerdicts {
    /// H1 flag: `|mean_d| >= 0.25` and CI excludes 0.
    pub h1_flag: bool,
    /// H1 negligible: CI covers 0 or `|mean_d| < 0.10`.
    pub h1_negligible: bool,
    /// H3 pairing: variance ratio below 1.
    pub h3_pairing: bool,
    /// H4 calibration: `t_n <= 0.25` and both split-half means
    /// inside `t_{n/2}` (no false flag on fresh null halves).
    pub h4_calibration: bool,
}

/// Evaluate H1/H3/H4 for one family. H2 needs the `Q` p-value
/// (`exp(-Q/2)` at df 2), computed by the harness so this module
/// stays free of distribution tables.
pub fn verdicts(report: &DifTwinReport, ci95: (f64, f64)) -> DifVerdicts {
    if report.no_data {
        return DifVerdicts {
            h1_flag: false,
            h1_negligible: false,
            h3_pairing: false,
            h4_calibration: false,
        };
    }
    let ci_excludes_zero = ci95.0 > 0.0 || ci95.1 < 0.0;
    let t_half = flag_scale(report.sd_d, report.n_pairs / 2);
    DifVerdicts {
        h1_flag: report.mean_d.abs() >= FLAG_LOGITS && ci_excludes_zero,
        h1_negligible: !ci_excludes_zero || report.mean_d.abs() < NEGLIGIBLE_LOGITS,
        h3_pairing: report.var_ratio_d_over_c < 1.0,
        h4_calibration: report.flag_scale_t <= FLAG_LOGITS
            && report.half_mean_d.iter().all(|m| m.abs() < t_half),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stratum(d: &[f64], c: &[f64]) -> Stratum {
        Stratum {
            d: d.to_vec(),
            c: c.to_vec(),
        }
    }

    #[test]
    fn known_values() {
        // d = [1,-1,2,-2] in two strata; mean 0, var 10/3.
        let r = analyze(&[
            stratum(&[1.0, -1.0], &[2.0, -2.0]),
            stratum(&[2.0, -2.0], &[4.0, -4.0]),
        ]);
        assert!(!r.no_data && r.n_pairs == 4);
        assert!(r.mean_d.abs() < 1e-12);
        assert!((r.sd_d - (10.0f64 / 3.0).sqrt()).abs() < 1e-12);
        assert_eq!(r.stratum_mean_d, vec![0.0, 0.0]);
        assert!(r.heterogeneity_q.abs() < 1e-12 && r.heterogeneity_df == 1);
        // var_c = 40/3, ratio = 1/4.
        assert!((r.var_ratio_d_over_c - 0.25).abs() < 1e-12);
        assert!((r.flag_scale_t - 1.96 * r.sd_d / 2.0).abs() < 1e-12);
        assert_eq!(r.half_mean_d, [1.5, -1.5]);
    }

    #[test]
    fn heterogeneity_positive_when_strata_differ() {
        let r = analyze(&[
            stratum(&[1.0, 1.2, 0.8, 1.0], &[0.0; 4]),
            stratum(&[-1.0, -0.8, -1.2, -1.0], &[0.0; 4]),
        ]);
        assert!(r.heterogeneity_q > 10.0, "Q={}", r.heterogeneity_q);
    }

    #[test]
    fn empty_and_malformed_are_no_data_not_zero() {
        for strata in [
            vec![],
            vec![stratum(&[], &[])],
            vec![stratum(&[1.0], &[1.0, 2.0])],
            vec![stratum(&[f64::NAN], &[0.0])],
            vec![stratum(&[f64::INFINITY], &[0.0])],
        ] {
            let r = analyze(&strata);
            assert!(r.no_data && r.mean_d.is_nan() && r.flag_scale_t.is_nan());
            assert!(!verdicts(&r, (-1.0, 1.0)).h1_negligible);
        }
    }

    #[test]
    fn calibration_scale_and_required_n() {
        // Prior-round sd_d values: Pythia 1.0921, Qwen 0.6820.
        assert!((flag_scale(1.0921, 144) - 0.1784).abs() < 1e-3);
        assert!((flag_scale(0.6820, 144) - 0.1114).abs() < 1e-3);
        assert_eq!(n_required(1.0921), 74);
        assert_eq!(n_required(0.6820), 29);
        assert!(flag_scale(1.0, 0).is_nan());
        assert_eq!(n_required(f64::NAN), usize::MAX);
        // Antitone in n, monotone in sd.
        for n in [12usize, 48, 144, 576] {
            assert!(flag_scale(1.0, n) >= flag_scale(1.0, n * 2));
        }
        assert!(n_required(2.0) > n_required(1.0));
    }

    #[test]
    fn logit_clip() {
        assert!(logit_clipped(0.5).abs() < 1e-12);
        assert!((logit_clipped(0.0) - logit_clipped(1e-9)).abs() < 1e-9);
        assert!(logit_clipped(f64::NAN).is_nan());
    }

    #[test]
    fn verdict_logic() {
        let r = analyze(&[stratum(
            &[0.01, -0.01, 0.02, -0.02],
            &[3.0, -3.0, 3.0, -3.0],
        )]);
        let v = verdicts(&r, (-0.1, 0.1));
        assert!(!v.h1_flag && v.h1_negligible && v.h3_pairing && v.h4_calibration);
        // Point estimate alone never flags (CI covers 0).
        let r2 = analyze(&[stratum(&[0.3, 0.3, 0.3, 0.3], &[0.0; 4])]);
        assert!(!verdicts(&r2, (-0.1, 0.7)).h1_flag);
        assert!(verdicts(&r2, (0.1, 0.5)).h1_flag);
    }

    #[test]
    fn fuzz_invariants_deterministic() {
        // Deterministic LCG fuzz: invariants on every battery.
        let mut state = 0x0020_2612_2402_0201_u64;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((state >> 33) as f64 / (1u64 << 31) as f64) * 6.0 - 3.0
        };
        let mut cases = 0usize;
        for _ in 0..2000 {
            let strata: Vec<Stratum> = (0..3)
                .map(|_| {
                    let d: Vec<f64> = (0..16).map(|_| next()).collect();
                    let c: Vec<f64> = (0..16).map(|_| next() * 2.0).collect();
                    Stratum { d, c }
                })
                .collect();
            let r = analyze(&strata);
            assert!(!r.no_data && r.n_pairs == 48);
            assert!(r.sd_d >= 0.0 && r.heterogeneity_q >= 0.0);
            assert!(r.var_ratio_d_over_c >= 0.0);
            assert!(r.flag_scale_t >= 0.0);
            // Pooled mean is the average of equal half means.
            let pooled_from_halves = (r.half_mean_d[0] + r.half_mean_d[1]) / 2.0;
            assert!((pooled_from_halves - r.mean_d).abs() < 1e-9);
            // Sign flip negates mean, keeps sd/Q/ratio (sign-flip null).
            let flipped: Vec<Stratum> = strata
                .iter()
                .map(|s| Stratum {
                    d: s.d.iter().map(|x| -x).collect(),
                    c: s.c.clone(),
                })
                .collect();
            let rf = analyze(&flipped);
            assert!((rf.mean_d + r.mean_d).abs() < 1e-9);
            assert!((rf.sd_d - r.sd_d).abs() < 1e-9);
            assert!((rf.heterogeneity_q - r.heterogeneity_q).abs() < 1e-6);
            cases += 1;
        }
        assert_eq!(cases, 2000);
    }
}
