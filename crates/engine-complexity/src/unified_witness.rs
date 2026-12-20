//! Unified deviation witness: syndrome + dual cycle-regret
//! merged over one witness permutation.
//!
//! **Hypothesis first.** `lean/UnifiedDeviationWitness.lean`
//! states and proves the merge before this code: a
//! permutation error `e_i = answer_i - witness_i` always has
//! zeroth syndrome moment zero (the free check), so `r`
//! transmitted shifted checks (moments `1..=r`) decode
//! weight-`t` errors whenever `2t <= r + 1` — one check
//! fewer than the general syndrome mechanism. Vanishing
//! shifted syndrome with moved support `<= r + 1` forces the
//! witness even when a tight cycle punctures the dual
//! certificate (mutual puncture protection). Nonzero shifted
//! syndrome forces regret `>= 2 * floor`; zero regret forces
//! zero syndrome. Refuted in Lean: syndrome zero past the
//! radius, regret determining syndrome, syndrome determining
//! regret, the free moment outside bijections.
//!
//! **Ladder rule.** This module is kept only while it beats
//! both parents on the empirical comparison in
//! [`compare_previous`]: decoding radius per transmitted
//! check (vs syndrome alone) and false-accept under a tight
//! cycle puncture (vs dual alone). If a future step fails
//! that comparison, the ladder stops there.
//!
//! Arithmetic is over `F_q`, `q` prime, `q > 2n`, so signed
//! errors in `-(n-1)..=(n-1)` recover uniquely from residues
//! and evaluation points `1..=n` are distinct and nonzero.
//! The Lean proof is over `Int`; transfer needs exactly
//! these bounds, enforced at generation.

use crate::dual_witness::{is_permutation, permutations, DeviationProfile, DualScore, DualWitness};
use crate::syndrome_witness::{decode_error, is_prime, vandermonde_checks};

/// Smallest prime `> bound`, for field choice at generation.
fn prime_above(bound: u64) -> u64 {
    let mut q = bound + 1;
    while !is_prime(q) {
        q += 1;
    }
    q
}

/// One witness, two certificates: dual regret kernel plus
/// shifted syndrome checks over the permutation error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HybridWitness {
    /// Dual cycle-regret witness (unique optimum + regret).
    pub dual: DualWitness,
    /// Prime field modulus, `q > 2n`.
    pub q: u64,
    /// Transmitted shifted checks: moments `1..=r`.
    pub r: usize,
}

/// Score of one answer under both readings of one deviation.
#[derive(Debug, Clone, PartialEq)]
pub struct HybridScore {
    /// 1 iff regret zero AND shifted syndrome zero.
    pub verdict: u8,
    /// Dual reading: regret, moved, cycle anatomy.
    pub dual: DualScore,
    /// Syndrome reading: shifted moments `s_1..s_r` in `F_q`.
    pub syndrome: Vec<u64>,
    /// Unified deviation profile for comparison/consistency/
    /// generation guidance (family `unified-deviation`).
    pub profile: DeviationProfile,
}

impl HybridWitness {
    /// Generate witness, dual kernel, and field together from
    /// one seed. `r` shifted checks decode moved sets of size
    /// `<= floor((r + 1) / 2)` from the syndrome alone.
    pub fn generate(seed: u64, n: usize, scale: i64, r: usize) -> Result<Self, String> {
        if r == 0 || r > 64 {
            return Err(format!("r must be in 1..=64, got {r}"));
        }
        let dual = DualWitness::generate(seed, n, scale)?;
        let q = prime_above(2 * n as u64);
        Ok(Self { dual, q, r })
    }

    /// Wrap an explicit dual witness (e.g. a punctured one)
    /// with syndrome checks, validating the field bound.
    pub fn from_dual(dual: DualWitness, q: u64, r: usize) -> Result<Self, String> {
        let hybrid = Self { dual, q, r };
        hybrid.validate()?;
        Ok(hybrid)
    }

    /// Structural validity, including for instances built by
    /// struct literal (public fields): `r` in 1..=64 (r = 0
    /// would make the syndrome reading vacuous and let a
    /// punctured dual false-accept), prime `q` with
    /// `2n < q <= i64::MAX` (signed error residues are computed
    /// in i64; a larger prime silently wraps the cast and
    /// breaks the free moment), and a structurally valid dual
    /// (shapes, permutation, nonnegative reduced costs, tight
    /// witness cells; punctured zero cells pass).
    fn validate(&self) -> Result<(), String> {
        if self.r == 0 || self.r > 64 {
            return Err(format!("r must be in 1..=64, got {}", self.r));
        }
        self.dual.validate_structure()?;
        if !is_prime(self.q)
            || self.q as u128 <= 2 * self.dual.n as u128
            || self.q > i64::MAX as u64
        {
            return Err(format!(
                "need prime q with 2n < q <= i64::MAX for signed error recovery, got q={} n={}",
                self.q, self.dual.n
            ));
        }
        Ok(())
    }

    /// Decoding radius from the syndrome alone:
    /// `floor((r + 1) / 2)` moved points.
    pub fn decoding_radius(&self) -> usize {
        self.r.div_ceil(2)
    }

    /// Signed permutation error residues in `F_q`.
    fn error_residues(&self, answer: &[usize]) -> Vec<u64> {
        answer
            .iter()
            .zip(&self.dual.witness)
            .map(|(&a, &w)| {
                let e = a as i64 - w as i64;
                e.rem_euclid(self.q as i64) as u64
            })
            .collect()
    }

    /// Full syndrome moments `0..=r`; moment 0 is the free
    /// check and is always zero for a permutation answer
    /// (Lean: `perm_error_syn_zero`).
    pub fn full_syndrome(&self, answer: &[usize]) -> Result<Vec<u64>, String> {
        self.validate()?;
        if answer.len() != self.dual.n || !is_permutation(answer, self.dual.n) {
            return Err("answer is not a permutation of the columns".to_string());
        }
        vandermonde_checks(self.q, self.r + 1, &self.error_residues(answer))
    }

    /// Transmitted shifted syndrome `s_1..s_r`.
    pub fn shifted_syndrome(&self, answer: &[usize]) -> Result<Vec<u64>, String> {
        Ok(self.full_syndrome(answer)?[1..].to_vec())
    }

    /// Score under both readings. Verdict 1 iff regret zero
    /// and shifted syndrome zero; either reading alone can
    /// reject, so puncturing one certificate cannot create a
    /// false accept inside the syndrome radius.
    pub fn score(&self, answer: &[usize]) -> Result<HybridScore, String> {
        self.validate()?;
        let dual = self.dual.score(answer)?;
        let syndrome = self.shifted_syndrome(answer)?;
        let verdict = u8::from(dual.regret == 0 && syndrome.iter().all(|&s| s == 0));
        let mut pattern = vec![dual.moved as i64];
        pattern.extend(dual.pattern.iter().copied());
        pattern.push(syndrome.iter().filter(|&&s| s != 0).count() as i64);
        let profile = DeviationProfile::new(
            "unified-deviation",
            dual.regret,
            self.dual.floor().max(1),
            pattern,
        )?;
        Ok(HybridScore {
            verdict,
            dual,
            syndrome,
            profile,
        })
    }

    /// Decode the exact answer from the shifted syndrome
    /// alone (blind diagnosis: no answer, no witness values
    /// beyond the dual structure). Succeeds uniquely when
    /// the moved set has size `<= decoding_radius()`; past
    /// the radius it refuses or may miscorrect, and callers
    /// must treat a decoded answer as a hypothesis confirmed
    /// by re-scoring, never as proof.
    pub fn decode_from_syndrome(&self, shifted: &[u64]) -> Result<Vec<usize>, String> {
        self.validate()?;
        if shifted.len() != self.r {
            return Err(format!(
                "shifted syndrome must have {} entries, got {}",
                self.r,
                shifted.len()
            ));
        }
        let mut full = vec![0u64];
        full.extend_from_slice(shifted);
        let e_mod = decode_error(self.dual.n, self.q, self.r + 1, &full)?;
        let mut answer = Vec::with_capacity(self.dual.n);
        for (i, &em) in e_mod.iter().enumerate() {
            let e = if em > self.q / 2 {
                em as i64 - self.q as i64
            } else {
                em as i64
            };
            let a = self.dual.witness[i] as i64 + e;
            if a < 0 || a >= self.dual.n as i64 {
                return Err("decoded error leaves the permutation range".to_string());
            }
            answer.push(a as usize);
        }
        if !is_permutation(&answer, self.dual.n) {
            return Err("decoded error is not a permutation error".to_string());
        }
        Ok(answer)
    }

    /// Puncture the dual certificate along a cycle of rows:
    /// the rotated alternative then has regret zero (dual
    /// alone false-accepts), while the hybrid verdict still
    /// rejects it whenever the cycle fits the syndrome
    /// separation radius `r + 1`.
    pub fn puncture_cycle(&self, rows: &[usize]) -> Result<(Self, Vec<usize>), String> {
        self.validate()?;
        let (dual, alt) = self.dual.puncture_cycle(rows)?;
        Ok((Self::from_dual(dual, self.q, self.r)?, alt))
    }
}

/// Empirical ladder comparison against both parent
/// mechanisms, on identical instances. The hybrid is kept
/// only while both gains are positive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LadderComparison {
    /// Instances compared.
    pub instances: usize,
    /// Weight-2 permutation errors decoded exactly by the
    /// hybrid from 3 shifted checks.
    pub hybrid_decoded_weight2: usize,
    /// Weight-2 errors attempted.
    pub weight2_attempted: usize,
    /// Weight-2 general errors the parent syndrome mechanism
    /// decodes from 3 general checks (radius 1: must fail or
    /// miscorrect on genuinely weight-2 patterns).
    pub parent_syndrome_decoded_weight2: usize,
    /// Tight-cycle alternatives the dual alone false-accepts
    /// (regret zero, wrong answer).
    pub dual_false_accepts: usize,
    /// Of those, alternatives the hybrid verdict rejects.
    pub hybrid_rejects_punctured: usize,
    /// Puncture attempts.
    pub puncture_attempted: usize,
}

/// Run the ladder comparison: hybrid vs syndrome-alone
/// (decoding per transmitted check) and hybrid vs dual-alone
/// (false accept under tight-cycle puncture).
pub fn compare_previous(instances: usize, n: usize) -> Result<LadderComparison, String> {
    if instances == 0 || instances > 100 {
        return Err(format!(
            "instances must be in 1..=100, got {instances}: zero instances is empty evidence, not a ladder result"
        ));
    }
    if !(3..=8).contains(&n) {
        return Err(format!(
            "n must be in 3..=8 for the exhaustive ladder comparison, got {n}"
        ));
    }
    let mut out = LadderComparison {
        instances,
        hybrid_decoded_weight2: 0,
        weight2_attempted: 0,
        parent_syndrome_decoded_weight2: 0,
        dual_false_accepts: 0,
        hybrid_rejects_punctured: 0,
        puncture_attempted: 0,
    };
    for seed in 0..instances as u64 {
        // r = 3 shifted checks: hybrid radius 2, parent
        // general syndrome radius floor(3/2) = 1.
        let h = HybridWitness::generate(seed * 7919 + 13, n, 9, 3)?;
        for perm in permutations(n) {
            let s = h.score(&perm)?;
            if s.dual.moved == 2 {
                out.weight2_attempted += 1;
                if h.decode_from_syndrome(&s.syndrome).as_deref() == Ok(perm.as_slice()) {
                    out.hybrid_decoded_weight2 += 1;
                }
                // Parent: 3 general checks s_0..s_2 of the same
                // error residues, decoded by the parent radius.
                let full = h.full_syndrome(&perm)?;
                if let Ok(e) = decode_error(n, h.q, 3, &full[..3]) {
                    let residues = h.error_residues(&perm);
                    if e == residues {
                        out.parent_syndrome_decoded_weight2 += 1;
                    }
                }
            }
        }
        // Puncture a 3-cycle: dual alone false-accepts the
        // rotated alternative; hybrid must reject (3 <= r+1).
        if n >= 3 {
            out.puncture_attempted += 1;
            let (punctured, alt) = h.puncture_cycle(&[0, 1, 2])?;
            let s = punctured.score(&alt)?;
            if s.dual.regret == 0 && alt != punctured.dual.witness {
                out.dual_false_accepts += 1;
                if s.verdict == 0 {
                    out.hybrid_rejects_punctured += 1;
                }
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn free_moment_and_verdict_exhaustive() {
        for seed in 0..30u64 {
            for n in 2..=7usize {
                let h = HybridWitness::generate(seed * 100 + n as u64, n, 9, 3).unwrap();
                assert!(h.dual.verify_certificate());
                for perm in permutations(n) {
                    let full = h.full_syndrome(&perm).unwrap();
                    assert_eq!(full[0], 0, "free moment must vanish");
                    let s = h.score(&perm).unwrap();
                    assert_eq!(s.verdict, u8::from(perm == h.dual.witness));
                    // Syndrome separation inside radius r+1 = 4.
                    if s.syndrome.iter().all(|&x| x == 0) && s.dual.moved <= 4 {
                        assert_eq!(perm, h.dual.witness);
                    }
                    // Nonzero syndrome forces regret floor.
                    if s.syndrome.iter().any(|&x| x != 0) {
                        assert!(s.dual.regret >= 2 * h.dual.floor());
                    }
                }
            }
        }
    }

    #[test]
    fn decode_radius_gain_exact() {
        // r = 3 shifted checks decode every moved<=2 answer;
        // r = 5 decode moved<=3 (one check fewer than parent).
        for (r, radius) in [(3usize, 2usize), (5, 3)] {
            let mut decoded = 0usize;
            for seed in 0..20u64 {
                let h = HybridWitness::generate(seed * 31 + r as u64, 8, 9, r).unwrap();
                assert_eq!(h.decoding_radius(), radius);
                for perm in permutations(6) {
                    // Embed a 6-permutation answer into n = 8 by
                    // fixing the last two rows to the witness.
                    let mut answer = h.dual.witness.clone();
                    // Permute witness values among first 6 rows.
                    let vals: Vec<usize> = (0..6).map(|i| h.dual.witness[perm[i]]).collect();
                    answer[..6].copy_from_slice(&vals);
                    let s = h.score(&answer).unwrap();
                    if s.dual.moved <= radius && s.dual.moved > 0 {
                        assert_eq!(
                            h.decode_from_syndrome(&s.syndrome).unwrap(),
                            answer,
                            "in-radius decode must be exact"
                        );
                        decoded += 1;
                    }
                }
            }
            assert!(decoded > 0);
        }
    }

    #[test]
    fn puncture_protection_and_past_radius_breaking() {
        let mut rejected = 0usize;
        let mut past_radius_miscorrect_or_refuse = 0usize;
        let mut past_radius_attempted = 0usize;
        for seed in 0..40u64 {
            let h = HybridWitness::generate(seed * 17 + 5, 9, 9, 3).unwrap();
            // Tight 3-cycle and 4-cycle (<= r+1): hybrid rejects.
            for rows in [&[0usize, 1, 2][..], &[0, 1, 2, 3][..]] {
                let (punctured, alt) = h.puncture_cycle(rows).unwrap();
                let s = punctured.score(&alt).unwrap();
                assert_eq!(s.dual.regret, 0, "dual alone false-accepts");
                assert_eq!(s.verdict, 0, "hybrid must reject in radius");
                rejected += 1;
            }
            // Past decoding radius (moved 5 > 2): decode must
            // refuse or miscorrect sometimes; never claim proof.
            for perm in permutations(7) {
                let mut answer = h.dual.witness.clone();
                let vals: Vec<usize> = (0..7).map(|i| h.dual.witness[perm[i]]).collect();
                answer[..7].copy_from_slice(&vals);
                let s = h.score(&answer).unwrap();
                if s.dual.moved == 5 {
                    past_radius_attempted += 1;
                    match h.decode_from_syndrome(&s.syndrome) {
                        Ok(decoded) if decoded == answer => {}
                        _ => past_radius_miscorrect_or_refuse += 1,
                    }
                }
            }
        }
        assert_eq!(rejected, 80);
        assert!(past_radius_attempted > 0);
        assert!(
            past_radius_miscorrect_or_refuse > 0,
            "past-radius decoding must visibly break sometimes"
        );
    }

    #[test]
    fn ladder_beats_both_parents() {
        let c = compare_previous(12, 7).unwrap();
        eprintln!("ladder comparison: {c:?}");
        assert!(c.weight2_attempted > 0);
        assert_eq!(
            c.hybrid_decoded_weight2, c.weight2_attempted,
            "hybrid decodes all weight-2 from 3 shifted checks"
        );
        assert!(
            c.parent_syndrome_decoded_weight2 < c.weight2_attempted,
            "parent syndrome radius 1 cannot decode weight 2: {c:?}"
        );
        assert_eq!(c.dual_false_accepts, c.puncture_attempted);
        assert_eq!(c.hybrid_rejects_punctured, c.puncture_attempted);
    }

    #[test]
    fn invalid_inputs_rejected_loudly() {
        assert!(HybridWitness::generate(1, 8, 9, 0).is_err());
        let h = HybridWitness::generate(1, 8, 9, 3).unwrap();
        assert!(h.score(&[0, 0, 1, 2, 3, 4, 5, 6]).is_err());
        assert!(h.decode_from_syndrome(&[1, 2]).is_err());
        assert!(HybridWitness::from_dual(h.dual.clone(), 7, 3).is_err());
    }
}

#[cfg(test)]
mod audit_tests {
    use super::*;

    #[test]
    fn audit_forged_hybrid_rejected() {
        let h = HybridWitness::generate(1, 6, 9, 3).unwrap();
        // Prime above i64::MAX wrapped the signed-residue cast.
        assert!(HybridWitness::from_dual(h.dual.clone(), 18446744073709551557, 3).is_err());
        // Forged dual shapes.
        let bad_dual = crate::dual_witness::DualWitness {
            n: 6,
            witness: vec![0],
            u: vec![],
            v: vec![],
            reduced: vec![],
            cost: vec![],
        };
        assert!(HybridWitness::from_dual(bad_dual, 101, 3).is_err());
        // Struct-literal r = 0: vacuous syndrome must not let a
        // punctured dual false-accept.
        let (punctured, alt) = h.puncture_cycle(&[0, 1, 2]).unwrap();
        let forged = HybridWitness {
            dual: punctured.dual.clone(),
            q: punctured.q,
            r: 0,
        };
        assert!(forged.score(&alt).is_err());
        assert!(forged.decode_from_syndrome(&[]).is_err());
        // Empty / out-of-scope ladder evidence.
        assert!(compare_previous(0, 7).is_err());
        assert!(compare_previous(1, 2).is_err());
        assert!(compare_previous(1, 9).is_err());
        assert!(compare_previous(101, 7).is_err());
    }
}
