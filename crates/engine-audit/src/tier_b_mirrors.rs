//! Exact-rational mirrors for the Tier B premise leaves 2.1.1,
//! 3.1.1, 5.1.2, 5.1.3 (bound 2026-12-24).
//!
//! **Responsibility.** Mirror, in exact `i128` rational arithmetic
//! (no floats), the Lean definitions and theorem statements bound to
//! those four sculpting leaves in `proof-map/premise-registry.json`:
//! surface-trivial deep tasks and the forcing steps lower bound
//! (`lean/GrandProof.lean`), the difficulty ladder / learnable band /
//! GRPO variance (`lean/DifficultyLadder.lean`), the integration
//! threshold iff and zero-bridge/zero-compression exact forms
//! (`lean/BridgeTheory.lean`), and the bridge/transfer propagation
//! bound with its equality model (`lean/TransferChain.lean`).
//!
//! **Declared scope, honestly.** This is model-class arithmetic
//! only. Nothing here measures a real model, a real bridge, a real
//! difficulty ladder, or a real solver's step count; the
//! real-parameter sibling leaves (2.2.x, 3.2.x, 5.2.x) stay
//! unlinked, and leaf 1.1.2 stays `partial` because its counting
//! premise is assumed in Lean, not derived. Correspondence with the
//! Lean files is by mirrored definitions and the counted checks
//! below, not extraction; executed Rust = Lean is not claimed.
//! Inputs are expected small enough that `i128` cross-products do
//! not overflow (the checks use small grids); this module is an
//! audit mirror, not a general bignum rational library.

use std::cmp::Ordering;

/// A reduced rational with positive denominator (Lean `Rat` mirror
/// for the small values used in the Tier B checks).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    num: i128,
    den: i128,
}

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

impl Rational {
    /// Reduced `num / den`; panics on `den == 0`.
    pub fn new(num: i128, den: i128) -> Rational {
        assert!(den != 0, "rational with zero denominator");
        let g = gcd(num, den).max(1);
        let (num, den) = (num / g, den / g);
        if den < 0 {
            Rational {
                num: -num,
                den: -den,
            }
        } else {
            Rational { num, den }
        }
    }

    /// The integer `n` as a rational.
    pub fn int(n: i128) -> Rational {
        Rational { num: n, den: 1 }
    }

    /// Numerator of the reduced form.
    pub fn numerator(self) -> i128 {
        self.num
    }

    /// Denominator of the reduced form (always positive).
    pub fn denominator(self) -> i128 {
        self.den
    }

    fn add(self, o: Rational) -> Rational {
        Rational::new(self.num * o.den + o.num * self.den, self.den * o.den)
    }

    fn sub(self, o: Rational) -> Rational {
        Rational::new(self.num * o.den - o.num * self.den, self.den * o.den)
    }

    fn mul(self, o: Rational) -> Rational {
        Rational::new(self.num * o.num, self.den * o.den)
    }

    fn div(self, o: Rational) -> Rational {
        assert!(o.num != 0, "division by zero rational");
        Rational::new(self.num * o.den, self.den * o.num)
    }

    fn neg(self) -> Rational {
        Rational {
            num: -self.num,
            den: self.den,
        }
    }

    fn pow(self, n: u32) -> Rational {
        let mut acc = Rational::int(1);
        for _ in 0..n {
            acc = acc.mul(self);
        }
        acc
    }

    fn cmp_rat(self, o: Rational) -> Ordering {
        (self.num * o.den).cmp(&(o.num * self.den))
    }

    fn is_positive(self) -> bool {
        self.num > 0
    }

    fn is_negative(self) -> bool {
        self.num < 0
    }
}

/// Counted assertion helper, as in `premise_sims`: every claim goes
/// through here so the returned count is exact.
struct Checker {
    count: usize,
}

impl Checker {
    fn check(&mut self, cond: bool, label: &str) {
        self.count += 1;
        assert!(cond, "FAILED: {label}");
    }
}

// ---------------------------------------------------------- 2.1.1 steps

/// Lean `GrandProof.TaskSpec` surface/depth fields: a task with the
/// given surface length, output size 1, and the given depth
/// (`surface_independent_of_depth`). Returns
/// `(surface_len, output_size, depth)`.
pub fn surface_trivial_task(surface_len: u64, depth: u64) -> (u64, u64, u64) {
    (surface_len, 1, depth)
}

/// Minimal sequential steps `S` with `depth <= S * r`, the forcing
/// lower bound of `forcing_steps_lower_bound` rearranged. `None`
/// when `r == 0 < depth` (no finite step count resolves anything).
pub fn forcing_steps_lower_bound(depth: u64, r: u64) -> Option<u64> {
    if depth == 0 {
        return Some(0);
    }
    if r == 0 {
        return None;
    }
    Some(depth.div_ceil(r))
}

/// Leaf 2.1.1 checks: surface-trivial deep tasks exist at every
/// surface length/depth pair on the grid, and the steps lower bound
/// is exact (attained, and one step fewer never suffices), including
/// the `r == 0` refutation case. Returns the assertion count.
pub fn steps_lower_bound_checks() -> usize {
    let mut k = Checker { count: 0 };
    for surface_len in [0u64, 1, 10, 1000] {
        for depth in [0u64, 1, 2, 1000] {
            let (len, out, dep) = surface_trivial_task(surface_len, depth);
            k.check(
                len == surface_len && out == 1 && dep == depth,
                "surface-trivial deep task",
            );
        }
    }
    for depth in 0..=64u64 {
        for r in 1..=8u64 {
            let s = forcing_steps_lower_bound(depth, r).expect("r > 0");
            k.check(depth <= s * r, "bound attained: depth <= S*r");
            if s > 0 {
                k.check(depth > (s - 1) * r, "one step fewer never suffices");
            }
            // Resolved-levels recurrence at maximal rate reaches
            // exactly S*r after S steps (resolved_le_steps_mul).
            let mut resolved = 0u64;
            for _ in 0..s {
                resolved += r;
            }
            k.check(
                resolved == s * r && resolved >= depth,
                "maximal resolution reaches depth",
            );
        }
    }
    k.check(
        forcing_steps_lower_bound(1, 0).is_none(),
        "r=0, depth>0: no step count suffices",
    );
    k.check(
        forcing_steps_lower_bound(0, 0) == Some(0),
        "depth=0 needs no steps",
    );
    k.count
}

// ---------------------------------------------------------- 3.1.1 ladder

/// Lean `DifficultyLadder.difficulty`: `d0 + n * delta`.
pub fn difficulty(d0: Rational, delta: Rational, n: u64) -> Rational {
    d0.add(delta.mul(Rational::int(n as i128)))
}

/// Lean `DifficultyLadder.successP`: `1/2 + (cap - d)/2`.
pub fn success_p(d: Rational, cap: Rational) -> Rational {
    Rational::new(1, 2).add(cap.sub(d).div(Rational::int(2)))
}

/// Lean `DifficultyLadder.bernVar`: `p * (1 - p)`.
pub fn bern_var(p: Rational) -> Rational {
    p.mul(Rational::int(1).sub(p))
}

/// Lean `DifficultyLadder.reward`: 1 iff answer equals the ideal.
pub fn level_reward(ideal: u64, ans: u64) -> Rational {
    if ans == ideal {
        Rational::int(1)
    } else {
        Rational::int(0)
    }
}

/// Leaf 3.1.1 checks: ladder formula and unboundedness witness,
/// unique-ideal reward iff at every rung, success probability in
/// `[1/4, 3/4]` exactly when capability tracks difficulty within
/// `1/2`, Bernoulli/GRPO variance at least `3/16` in the band and
/// exactly 0 at `p = 0, 1`. Returns the assertion count.
pub fn difficulty_ladder_checks() -> usize {
    let mut k = Checker { count: 0 };
    let quarter = Rational::new(1, 4);
    let three_quarters = Rational::new(3, 4);
    let three_sixteenths = Rational::new(3, 16);
    for d0 in [Rational::int(0), Rational::new(1, 2), Rational::int(3)] {
        for delta in [Rational::new(1, 4), Rational::int(1), Rational::new(3, 2)] {
            for n in 0..=20u64 {
                let expect = d0.add(delta.mul(Rational::int(n as i128)));
                k.check(difficulty(d0, delta, n) == expect, "d_n = d0 + n*delta");
                if n > 0 {
                    k.check(
                        difficulty(d0, delta, n).cmp_rat(difficulty(d0, delta, n - 1))
                            == Ordering::Greater,
                        "ladder strictly increasing for delta > 0",
                    );
                }
            }
            // Unbounded: some rung exceeds any target on the grid.
            for target in [Rational::int(0), Rational::int(10), Rational::int(100)] {
                let mut n = 0u64;
                while difficulty(d0, delta, n).cmp_rat(target) != Ordering::Greater {
                    n += 1;
                    assert!(n < 100_000, "unbounded witness search");
                }
                k.check(
                    difficulty(d0, delta, n).cmp_rat(target) == Ordering::Greater,
                    "difficulty unbounded witness",
                );
            }
        }
    }
    // Unique ideal per rung: reward maximal (1) iff answer = ideal.
    for rung in 0..16u64 {
        let ideal = rung * 7 + 3;
        for ans in 0..128u64 {
            k.check(
                (level_reward(ideal, ans) == Rational::int(1)) == (ans == ideal),
                "reward maximal iff answer = unique ideal",
            );
        }
    }
    // Band: |cap - d| <= 1/2 puts p in [1/4, 3/4]; outside, p exits.
    for d_num in -4..=4i128 {
        for gap_num in -4..=4i128 {
            let d = Rational::new(d_num, 2);
            let cap = d.add(Rational::new(gap_num, 4));
            let p = success_p(d, cap);
            let in_band = p.cmp_rat(quarter) != Ordering::Less
                && p.cmp_rat(three_quarters) != Ordering::Greater;
            k.check(
                in_band == (gap_num.abs() <= 2),
                "p in [1/4,3/4] iff |cap-d| <= 1/2",
            );
            if in_band {
                k.check(
                    bern_var(p).cmp_rat(three_sixteenths) != Ordering::Less,
                    "variance >= 3/16 in band",
                );
                // GRPO group form: G * (var / G) = var >= 3/16.
                for g in [1i128, 4, 16] {
                    let group = Rational::int(g).mul(bern_var(p).div(Rational::int(g)));
                    k.check(
                        group.cmp_rat(three_sixteenths) != Ordering::Less,
                        "GRPO group variance >= 3/16 in band",
                    );
                }
            }
        }
    }
    // Variance floor over the whole band grid, zero at extremes.
    for p_num in 0..=16i128 {
        let p = Rational::new(p_num, 16);
        if p.cmp_rat(quarter) != Ordering::Less && p.cmp_rat(three_quarters) != Ordering::Greater {
            k.check(
                bern_var(p).cmp_rat(three_sixteenths) != Ordering::Less,
                "bernVar >= 3/16 on band grid",
            );
        }
    }
    k.check(
        bern_var(Rational::int(0)) == Rational::int(0),
        "variance 0 at p=0",
    );
    k.check(
        bern_var(Rational::int(1)) == Rational::int(0),
        "variance 0 at p=1",
    );
    k.count
}

// ---------------------------------------------------------- 5.1.2 threshold

/// Lean `BridgeTheory.delta`: `I*c*b*g - d*h`.
pub fn bridge_delta(
    i: Rational,
    c: Rational,
    b: Rational,
    d: Rational,
    g: Rational,
    h: Rational,
) -> Rational {
    i.mul(c).mul(b).mul(g).sub(d.mul(h))
}

/// Integration threshold `I0 = d*h/(c*b*g)`, present iff
/// `c*b*g > 0` (Lean `integration_threshold_iff`). `None` is the
/// proved no-rescue case, not a missing value.
pub fn integration_threshold(
    c: Rational,
    b: Rational,
    d: Rational,
    g: Rational,
    h: Rational,
) -> Option<Rational> {
    let denom = c.mul(b).mul(g);
    if denom.is_positive() {
        Some(d.mul(h).div(denom))
    } else {
        None
    }
}

/// Leaf 5.1.2 checks: threshold exists iff `c*b*g > 0` on the sign
/// grid, delta flips sign exactly across `I0`, and zero bridge or
/// destroyed compression gives `delta = -(d*h)` at every `I`.
/// Returns the assertion count.
pub fn integration_threshold_checks() -> usize {
    let mut k = Checker { count: 0 };
    let vals = [
        Rational::int(-1),
        Rational::new(-1, 2),
        Rational::int(0),
        Rational::new(1, 2),
        Rational::int(1),
        Rational::int(2),
    ];
    for c in vals {
        for b in vals {
            for g in vals {
                for (d, h) in [
                    (Rational::int(1), Rational::int(1)),
                    (Rational::new(1, 2), Rational::int(3)),
                    (Rational::int(0), Rational::int(2)),
                ] {
                    let denom = c.mul(b).mul(g);
                    let thr = integration_threshold(c, b, d, g, h);
                    k.check(
                        thr.is_some() == denom.is_positive(),
                        "threshold iff c*b*g > 0",
                    );
                    if let Some(i0) = thr {
                        k.check(i0 == d.mul(h).div(denom), "I0 = d*h/(c*b*g)");
                        for step in [Rational::new(1, 8), Rational::int(1), Rational::int(5)] {
                            k.check(
                                bridge_delta(i0.add(step), c, b, d, g, h).is_positive(),
                                "delta > 0 above I0",
                            );
                            k.check(
                                bridge_delta(i0.sub(step), c, b, d, g, h).is_negative(),
                                "delta < 0 below I0",
                            );
                        }
                        k.check(
                            bridge_delta(i0, c, b, d, g, h) == Rational::int(0),
                            "delta = 0 exactly at I0",
                        );
                    } else {
                        // No rescue: delta(I0+1) - delta(I0-1) = 2*c*b*g <= 0
                        // for every candidate I0, so the sign-flip pair
                        // (positive above, negative below) is impossible.
                        for i0 in vals {
                            let diff = bridge_delta(i0.add(Rational::int(1)), c, b, d, g, h)
                                .sub(bridge_delta(i0.sub(Rational::int(1)), c, b, d, g, h));
                            k.check(
                                diff == Rational::int(2).mul(denom) && !diff.is_positive(),
                                "no threshold when c*b*g <= 0",
                            );
                        }
                    }
                }
            }
        }
    }
    // Zero bridge / destroyed compression: exact burden at every I.
    for i in vals {
        for (c, b, d, g, h) in [
            (
                Rational::int(1),
                Rational::int(0),
                Rational::int(2),
                Rational::int(3),
                Rational::new(1, 2),
            ),
            (
                Rational::int(0),
                Rational::int(1),
                Rational::int(2),
                Rational::int(3),
                Rational::new(1, 2),
            ),
            (
                Rational::int(0),
                Rational::int(0),
                Rational::int(0),
                Rational::int(5),
                Rational::int(7),
            ),
        ] {
            k.check(
                bridge_delta(i, c, b, d, g, h) == d.mul(h).neg(),
                "c=0 or b=0 => delta = -(d*h) for all I",
            );
        }
    }
    k.count
}

// ---------------------------------------------------------- 5.1.3 propagation

/// Lean `geom`: `geom a 0 = 0`, `geom a (n+1) = a * geom a n + 1`.
pub fn geom(a: Rational, n: u32) -> Rational {
    let mut acc = Rational::int(0);
    for _ in 0..n {
        acc = a.mul(acc).add(Rational::int(1));
    }
    acc
}

/// Propagation lower bound `alpha^n * d0 - beta * geom(alpha, n)`
/// (Lean `bridge_propagation` / `transfer_decay_geom`), with
/// `alpha = I*c*b` at the call site.
pub fn propagation_bound(alpha: Rational, beta: Rational, d0: Rational, n: u32) -> Rational {
    alpha.pow(n).mul(d0).sub(beta.mul(geom(alpha, n)))
}

/// Equality model iterated by the per-edge recurrence
/// `d_{i+1} = alpha * d_i - beta` (Lean
/// `transfer_bound_tight_general`): attains the bound exactly.
pub fn equality_model(alpha: Rational, beta: Rational, d0: Rational, n: u32) -> Rational {
    let mut d = d0;
    for _ in 0..n {
        d = alpha.mul(d).sub(beta);
    }
    d
}

/// Leaf 5.1.3 checks: bound holds for every per-edge sequence with
/// nonnegative slack on the grid (chain and path indexing), and the
/// equality model attains it exactly at every `n`, so the bound is
/// tight for arbitrary leak. Returns the assertion count.
pub fn propagation_bound_checks() -> usize {
    let mut k = Checker { count: 0 };
    let alphas = [
        Rational::int(0),
        Rational::new(1, 4),
        Rational::new(1, 2),
        Rational::new(9, 10),
        Rational::int(1),
        Rational::new(3, 2),
    ];
    for alpha in alphas {
        for beta in [Rational::int(0), Rational::new(1, 8), Rational::int(1)] {
            for d0 in [Rational::int(0), Rational::int(1), Rational::int(5)] {
                for n in 0..=12u32 {
                    k.check(
                        equality_model(alpha, beta, d0, n) == propagation_bound(alpha, beta, d0, n),
                        "equality model attains bound (tight, any leak)",
                    );
                    // Slack sequences stay at or above the bound.
                    for slack in [Rational::new(1, 16), Rational::int(1)] {
                        let mut d = d0;
                        for _ in 0..n {
                            d = alpha.mul(d).sub(beta).add(slack);
                        }
                        k.check(
                            d.cmp_rat(propagation_bound(alpha, beta, d0, n)) != Ordering::Less,
                            "slack sequence respects bound",
                        );
                    }
                    // Path indexing: same bound along a vertex path.
                    let path: Vec<u32> = (0..=n).map(|i| i * 3 + 1).collect();
                    let mut vals = vec![Rational::int(0); (3 * n + 2) as usize];
                    vals[path[0] as usize] = d0;
                    for w in path.windows(2) {
                        vals[w[1] as usize] = alpha.mul(vals[w[0] as usize]).sub(beta);
                    }
                    k.check(
                        vals[path[n as usize] as usize] == propagation_bound(alpha, beta, d0, n),
                        "path equality model attains bound",
                    );
                }
            }
        }
    }
    // alpha = I*c*b instantiation: bound with composed alpha.
    let (i, c, b) = (
        Rational::new(1, 2),
        Rational::new(4, 5),
        Rational::new(3, 4),
    );
    let alpha = i.mul(c).mul(b);
    k.check(alpha == Rational::new(3, 10), "alpha = I*c*b");
    for n in 0..=10u32 {
        k.check(
            equality_model(alpha, Rational::new(1, 8), Rational::int(2), n)
                == propagation_bound(alpha, Rational::new(1, 8), Rational::int(2), n),
            "composed-alpha bound tight",
        );
    }
    k.count
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn steps_lower_bound_2_1_1() {
        assert_eq!(steps_lower_bound_checks(), 1570);
    }

    #[test]
    fn difficulty_ladder_3_1_1() {
        assert_eq!(difficulty_ladder_checks(), 2716);
    }

    #[test]
    fn integration_threshold_5_1_2() {
        assert_eq!(integration_threshold_checks(), 4932);
    }

    #[test]
    fn propagation_bound_5_1_3() {
        assert_eq!(propagation_bound_checks(), 2820);
    }
}
