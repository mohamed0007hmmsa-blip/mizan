//! Identifiability design criteria for latent loadings (L, m, a).
//!
//! **Responsibility.** Exact-integer checks mirroring
//! `lean/Identifiability.lean`: determinant / adjugate contrast weights
//! for a 3-task loading matrix, exact rational recovery when the
//! determinant is nonzero, proportional-column impossibility detection,
//! contrast noise amplification, and the Le Cam / Fano counting bounds
//! in the count form proved there.
//!
//! **Declared scope, honestly.** The model is linear and additive:
//! a task with loading row `(p, q, r)` has mean score
//! `p*L + q*m + r*a` for capability `L`, memorization `m`, shortcut
//! `a`. Nothing here measures a real model's loadings: no real loading
//! matrix, anchor task, noise bound, or per-task separation is
//! established by this module, and no sculpting leaf is discharged by
//! it (see `docs/IDENTIFIABILITY.md`). A zero determinant means only
//! that this sufficient condition fails; it is **not** reported as
//! impossibility (that direction is not formalized for 3 tasks).
//! Impossibility is reported only for the proved cases: a memorization
//! or shortcut column proportional to the capability column on every
//! task, or no capability loading at all.
//!
//! Correspondence with the Lean file is by mirrored definitions and
//! the tests below, not extraction; executed Rust = Lean is not
//! claimed. Std only, exact `i128` arithmetic (no floats).

/// One task's loadings on (capability, memorization, shortcut).
pub type LoadingRow = [i64; 3];

/// A reduced rational `(numerator, denominator)` with denominator > 0.
pub type Rational = (i128, i128);

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn reduce(num: i128, den: i128) -> Rational {
    debug_assert!(den != 0);
    let g = gcd(num, den).max(1);
    let (num, den) = (num / g, den / g);
    if den < 0 {
        (-num, -den)
    } else {
        (num, den)
    }
}

/// Determinant of the 3x3 loading matrix (Lean `Identifiability.det3`).
pub fn det3(rows: &[LoadingRow; 3]) -> i128 {
    let [[a, b, c], [d, e, f], [g, h, i]] = *rows;
    let (a, b, c, d, e, f, g, h, i) = (
        a as i128, b as i128, c as i128, d as i128, e as i128, f as i128, g as i128, h as i128,
        i as i128,
    );
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
}

/// Adjugate contrast weights: row `j` dotted with the three task scores
/// equals `det3(rows) * theta[j]` (Lean `adjugate_*` identities +
/// `contrast_recovery_*`). These are the weights whose absolute sum
/// bounds noise amplification; near-collinear loadings force them large.
pub fn contrast_weights(rows: &[LoadingRow; 3]) -> [[i128; 3]; 3] {
    let [[a, b, c], [d, e, f], [g, h, i]] = *rows;
    let (a, b, c, d, e, f, g, h, i) = (
        a as i128, b as i128, c as i128, d as i128, e as i128, f as i128, g as i128, h as i128,
        i as i128,
    );
    [
        [e * i - f * h, c * h - b * i, b * f - c * e],
        [f * g - d * i, a * i - c * g, c * d - a * f],
        [d * h - e * g, b * g - a * h, a * e - b * d],
    ]
}

/// Exact recovery of `(L, m, a)` from three noiseless scores, as reduced
/// rationals, when `det3(rows) != 0` (Lean `identifiable_of_det_ne_zero`).
/// `None` means only that this sufficient condition fails; it does not
/// prove the latents are unidentifiable.
pub fn recover_exact(rows: &[LoadingRow; 3], scores: [i128; 3]) -> Option<[Rational; 3]> {
    let det = det3(rows);
    if det == 0 {
        return None;
    }
    let w = contrast_weights(rows);
    let mut out = [(0, 1); 3];
    for (j, slot) in out.iter_mut().enumerate() {
        let num: i128 = (0..3).map(|k| w[j][k] * scores[k]).sum();
        *slot = reduce(num, det);
    }
    Some(out)
}

/// Mean scores of `theta` under `rows` (Lean `Identifiability.dot`).
pub fn observe(rows: &[LoadingRow], theta: [i64; 3]) -> Vec<i128> {
    rows.iter()
        .map(|r| (0..3).map(|j| r[j] as i128 * theta[j] as i128).sum())
        .collect()
}

/// Proved impossibility cases for separating capability `L`
/// (Lean `not_LIdentifiable_of_m_collinear`,
/// `not_LIdentifiable_of_a_collinear`,
/// `not_LIdentifiable_of_no_L_loading`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LImpossible {
    /// Memorization loading is `k` times capability loading on every
    /// task (`k != 0`): adding more such tasks never helps.
    MemorizationProportional {
        /// The proportionality constant.
        k: i64,
    },
    /// Shortcut loading is `k` times capability loading on every task.
    ShortcutProportional {
        /// The proportionality constant.
        k: i64,
    },
    /// No task loads on capability at all.
    NoCapabilityLoading,
}

fn proportional_k(rows: &[LoadingRow], col: usize) -> Option<i64> {
    // col == k * L-column on every row, k != 0. If some row has
    // L-loading 0 then its col entry must be 0 for any k.
    let mut k: Option<i64> = None;
    for r in rows {
        if r[0] == 0 {
            if r[col] != 0 {
                return None;
            }
        } else if r[col] % r[0] != 0 {
            return None;
        } else {
            let cand = r[col] / r[0];
            match k {
                None => k = Some(cand),
                Some(prev) if prev != cand => return None,
                _ => {}
            }
        }
    }
    k.filter(|&k| k != 0)
}

/// Detect the proved impossibility cases above. `None` does **not**
/// prove `L` is identifiable; it only rules out these three cases.
/// An empty task list loads on nothing, so it is `NoCapabilityLoading`.
pub fn l_impossible(rows: &[LoadingRow]) -> Option<LImpossible> {
    if rows.iter().all(|r| r[0] == 0) {
        return Some(LImpossible::NoCapabilityLoading);
    }
    if let Some(k) = proportional_k(rows, 1) {
        return Some(LImpossible::MemorizationProportional { k });
    }
    if let Some(k) = proportional_k(rows, 2) {
        return Some(LImpossible::ShortcutProportional { k });
    }
    None
}

/// Noise amplification of a contrast: if each score carries error at
/// most `E` in absolute value, the recovered `t * L` is off by at most
/// `(sum |w_j|) * E` (Lean `contrast_noise_bound`). Returns `sum |w_j|`
/// for the capability contrast of a 3-task design, as a reduced
/// rational per unit determinant: `(sum |w_j|, |det|)`, so the bound on
/// `L` itself is that ratio times `E`. `None` when `det == 0`.
pub fn l_noise_amplification(rows: &[LoadingRow; 3]) -> Option<Rational> {
    let det = det3(rows);
    if det == 0 {
        return None;
    }
    let w = contrast_weights(rows)[0];
    let sum: i128 = w.iter().map(|x| x.abs()).sum();
    Some(reduce(sum, det.abs()))
}

/// Le Cam two-point bound, count form (Lean `lecam_two_point`): with
/// total count `T` and count-distance budget `D` between the two
/// hypotheses, every decoder's two error counts sum to at least
/// `T - D`. Returns that lower bound (may be negative, i.e. vacuous).
pub fn lecam_error_sum_lower_bound(total: i128, distance: i128) -> i128 {
    total - distance
}

/// Hybrid sample lower bound (Lean `sample_lower_bound_hybrid`): if
/// each of `n` tasks moves the count distance by at most `d`, both
/// errors `<= E` (count form, total `T`) require `n * d >= T - 2E`.
/// Returns the smallest such `n`, or `None` when `d <= 0` and the
/// requirement is positive (unreachable at any `n`). This linear bound
/// is loose: the sharp scale is `1/delta^2`, measured exactly in the
/// isolated simulation, not proved here (see docs/IDENTIFIABILITY.md).
pub fn hybrid_min_tasks(total: i128, err: i128, per_task: i128) -> Option<i128> {
    let need = total - 2 * err;
    if need <= 0 {
        return Some(0);
    }
    if per_task <= 0 {
        return None;
    }
    Some((need + per_task - 1) / per_task)
}

/// Fano counting core (Lean `exact_identification_needs_patterns`):
/// exact identification of `combos` latent combinations from `n`
/// binary outcomes needs `2^n >= combos`. Returns the smallest such
/// `n` (0 when `combos <= 1`).
pub fn fano_min_binary_tasks(combos: u128) -> u32 {
    let mut n = 0u32;
    let mut patterns: u128 = 1;
    while patterns < combos {
        patterns = patterns.saturating_mul(2);
        n += 1;
        if patterns == u128::MAX {
            break;
        }
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;

    fn thetas() -> Vec<[i64; 3]> {
        let mut v = Vec::new();
        for l in -3..=3 {
            for m in -3..=3 {
                for a in -3..=3 {
                    v.push([l, m, a]);
                }
            }
        }
        v
    }

    #[test]
    fn anchor_design_recovers_all_343() {
        // Lean anchor_identifiable; isolated sim P2: 343/343.
        let rows = [[1, 0, 0], [1, 1, 0], [1, 1, 1]];
        assert_eq!(det3(&rows), 1);
        let mut ok = 0;
        for th in thetas() {
            let y = observe(&rows, th);
            let rec = recover_exact(&rows, [y[0], y[1], y[2]]).unwrap();
            assert_eq!(
                rec,
                [(th[0] as i128, 1), (th[1] as i128, 1), (th[2] as i128, 1)]
            );
            ok += 1;
        }
        assert_eq!(ok, 343);
    }

    #[test]
    fn collinear_design_collides_all_343_and_is_flagged() {
        // Lean not_LIdentifiable_of_m_collinear (k=1); sim P1: 343/343.
        let rows = [
            [1, 1, 0],
            [2, 2, 1],
            [3, 3, -2],
            [1, 1, 2],
            [2, 2, -1],
            [3, 3, 0],
        ];
        assert_eq!(
            l_impossible(&rows),
            Some(LImpossible::MemorizationProportional { k: 1 })
        );
        let mut collide = 0;
        for th in thetas() {
            let partner = [th[0] + 1, th[1] - 1, th[2]];
            assert_eq!(observe(&rows, th), observe(&rows, partner));
            collide += 1;
        }
        assert_eq!(collide, 343);
        // More tasks of the same profile never help: any prefix with a
        // capability loading is already flagged.
        for n in 1..=rows.len() {
            assert!(l_impossible(&rows[..n]).is_some());
        }
    }

    #[test]
    fn proportional_shortcut_and_no_loading_flagged() {
        assert_eq!(
            l_impossible(&[[1, 0, 2], [3, 1, 6], [0, 5, 0]]),
            Some(LImpossible::ShortcutProportional { k: 2 })
        );
        assert_eq!(
            l_impossible(&[[0, 1, 1], [0, 2, 2]]),
            Some(LImpossible::NoCapabilityLoading)
        );
        assert_eq!(l_impossible(&[]), Some(LImpossible::NoCapabilityLoading));
        // Anchor design: none of the proved impossibility cases apply.
        assert_eq!(l_impossible(&[[1, 0, 0], [1, 1, 0], [1, 1, 1]]), None);
        // k = 0 (memorization column identically zero) is not the
        // proportional impossibility: it is the anchor direction.
        assert_eq!(l_impossible(&[[1, 0, 0], [2, 0, 1]]), None);
    }

    #[test]
    fn det_nonzero_enumeration_and_recovery() {
        // Sim P6 exact enumeration: 1,647,744 / 1,953,125 matrices with
        // entries in -2..2 have det != 0; recovery exact whenever so.
        let mut total = 0u64;
        let mut nonzero = 0u64;
        let theta = [2i64, -3, 5];
        for code in 0..5u32.pow(9) {
            let mut x = code;
            let mut e = [0i64; 9];
            for slot in e.iter_mut() {
                *slot = (x % 5) as i64 - 2;
                x /= 5;
            }
            let rows = [[e[0], e[1], e[2]], [e[3], e[4], e[5]], [e[6], e[7], e[8]]];
            total += 1;
            if det3(&rows) != 0 {
                nonzero += 1;
                let y = observe(&rows, theta);
                let rec = recover_exact(&rows, [y[0], y[1], y[2]]).unwrap();
                assert_eq!(rec, [(2, 1), (-3, 1), (5, 1)]);
            } else {
                // Sufficient condition fails; NOT claimed impossible.
                assert_eq!(recover_exact(&rows, [0, 0, 0]), None);
            }
        }
        assert_eq!(total, 1_953_125);
        assert_eq!(nonzero, 1_647_744);
    }

    #[test]
    fn noise_amplification_near_collinear_vs_anchor() {
        // Sim P3: max |Lhat - L| under adversarial +-1 noise is 21/10
        // near-collinear vs 1 anchor. The amplification ratio is the
        // same 21/10 vs 1 (Lean contrast_noise_bound).
        let near = [[10, 10, 0], [10, 11, 0], [0, 0, 1]];
        let anchor = [[1, 0, 0], [1, 1, 0], [1, 1, 1]];
        assert_eq!(l_noise_amplification(&near), Some((21, 10)));
        assert_eq!(l_noise_amplification(&anchor), Some((1, 1)));
        // Exhaustive adversarial check of the bound itself.
        let w = contrast_weights(&near)[0];
        let det = det3(&near);
        let mut worst = (0i128, 1i128);
        for e1 in -1..=1i128 {
            for e2 in -1..=1i128 {
                for e3 in -1..=1i128 {
                    let err = reduce(w[0] * e1 + w[1] * e2 + w[2] * e3, det);
                    if err.0.abs() * worst.1 > worst.0 * err.1 {
                        worst = (err.0.abs(), err.1);
                    }
                }
            }
        }
        assert_eq!(worst, (21, 10));
    }

    #[test]
    fn lecam_and_hybrid_bounds() {
        // Lean lecam_two_point / sample_lower_bound_numeric shapes.
        assert_eq!(lecam_error_sum_lower_bound(100, 30), 70);
        assert_eq!(lecam_error_sum_lower_bound(100, 100), 0);
        // Both errors <= E needs n*d >= T - 2E.
        assert_eq!(hybrid_min_tasks(100, 10, 5), Some(16));
        assert_eq!(hybrid_min_tasks(100, 50, 5), Some(0));
        assert_eq!(hybrid_min_tasks(100, 10, 0), None);
        // Loose linear bound from the isolated sim: delta=1/20 gives
        // n >= 18 in normalized form, vs measured sharp n* = 1079.
        // Here T=100, E=5 (5%), d=5 (=100*delta): n >= 18.
        assert_eq!(hybrid_min_tasks(100, 5, 5), Some(18));
    }

    #[test]
    fn fano_thresholds() {
        // Sim P7 / Lean exact_identification_needs_patterns.
        for (s, n) in [(2u128, 3u32), (4, 6), (8, 9), (16, 12)] {
            assert_eq!(fano_min_binary_tasks(s * s * s), n);
        }
        assert_eq!(fano_min_binary_tasks(1), 0);
        assert_eq!(fano_min_binary_tasks(64), 6);
        assert_eq!(fano_min_binary_tasks(65), 7);
    }

    #[test]
    fn mimic_same_score_not_separated_by_scalar() {
        // Lean mimic_same_score: L=0,m=a=10 ties L=20,m=a=0 on (1,1,1).
        assert_eq!(
            observe(&[[1, 1, 1]], [0, 10, 10]),
            observe(&[[1, 1, 1]], [20, 0, 0])
        );
        // L identifiable without full rank (Lean example): anchor row
        // plus m/a only as a sum. det = 0 so recover_exact refuses,
        // yet L itself is pinned by row 1 -- None is not impossibility.
        let rows = [[1, 0, 0], [0, 1, 1], [0, 2, 2]];
        assert_eq!(det3(&rows), 0);
        assert_eq!(recover_exact(&rows, [7, 3, 6]), None);
        assert_eq!(l_impossible(&rows), None);
    }
}
