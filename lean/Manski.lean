/-
  Manski.lean — partial-identification bounds for attrition,
  finite algebraic core. Standalone Lean 4.36.0, core only, no sorry.

  Literature: Manski (1990) worst-case bounds with missing outcomes;
  partial identification. Applied to Mizan: provider failure /
  empty-no-usage is no-data under the locked attrition rule, so the
  reported strict rate is a complete-case estimate. With s strict
  passes observed, m missing, N = n_obs + m, and k passes among the
  missing (0 <= k <= m, unknown), the true strict rate (s+k)/N lies
  in [s/N, (s+m)/N] under NO assumption on why data are missing.
  Width is exactly the missing share m/N.

  Integrated into the product 2026-12-24 (next6 team2):
  `crates/engine-audit/src/manski.rs` (bounds, difference bounds,
  exact-integer sign identification and tipping point, render
  helpers beside leaderboard attrition counts), diagnostic-only,
  headline gate closed, ruler unchanged, strict verdict only —
  never mixed with the closeness/content-error score.
  Correspondence is tested (Rust tests + differential values from
  the sealed next5 prototype), not extracted; f64 rendering is not
  modelled here. The gate mirror below matches the Rust
  `headline_eligible` truth table.

  Scope, stated honestly: statements are cross-multiplied Nat/Int
  forms of the rate inequalities (common denominator N), conditional
  only on k <= m. Identification only: nothing here bounds sampling
  uncertainty (Imbens–Manski widening is a separate, undone step,
  so even a zero-width interval is not a confidence interval), and
  nothing repairs bias in the observed rows themselves. Refutations
  of the absolute / free-tightening / gate-opening forms are
  included.
-/
namespace Manski

/-- Lower endpoint numerator over intended N: every missing row
    fails. Mirrors Rust `lower_exact = (s, N)`. -/
def lowerNum (s : Nat) : Nat := s

/-- Upper endpoint numerator over intended N: every missing row
    passes. Mirrors Rust `upper_exact = (s + m, N)`. -/
def upperNum (s m : Nat) : Nat := s + m

/-- Headline gate mirror of Rust `headline_eligible`:
    discharged premise AND sealed sampling widening. -/
def gate (premiseDischarged samplingWideningSealed : Bool) : Bool :=
  premiseDischarged && samplingWideningSealed

/-! ## Bounds contain every completion; width = missing share -/

/-- Every completion lies between the bounds. -/
theorem bounds_contain (s m k : Nat) (hk : k ≤ m) :
    lowerNum s ≤ s + k ∧ s + k ≤ upperNum s m := by
  simp only [lowerNum, upperNum]; omega

/-- Width in counts is exactly the missing count, so the rate
    width is exactly the missing share m/N. -/
theorem width_eq_missing (s m : Nat) :
    upperNum s m - lowerNum s = m := by
  simp only [lowerNum, upperNum]; omega

/-- No missing data: bounds collapse to the observed count and
    width is 0. (Collapse is identification, not a sampling
    claim; see `refute_gate_opens_on_zero_width`.) -/
theorem no_missing_collapses (s : Nat) :
    upperNum s 0 = lowerNum s ∧ upperNum s 0 - lowerNum s = 0 := by
  simp only [lowerNum, upperNum]; omega

/-- All missing: bounds are the whole range, width N. -/
theorem all_missing_full_range (N : Nat) :
    upperNum 0 N - lowerNum 0 = N ∧ lowerNum 0 = 0 := by
  unfold lowerNum upperNum; omega

/-- The naive complete-case rate lies inside the bounds
    (cross-multiplied: s/N <= s/n_obs <= (s+m)/N), so the bounds
    never contradict the reported number; they price its
    attrition uncertainty. Requires s <= n_obs. -/
theorem naive_inside_bounds (s n_obs m : Nat) (hs : s ≤ n_obs) :
    lowerNum s * n_obs ≤ s * (n_obs + m) ∧
    s * (n_obs + m) ≤ upperNum s m * n_obs := by
  have h : s * m ≤ n_obs * m := Nat.mul_le_mul_right m hs
  simp only [lowerNum, upperNum]
  constructor
  · exact Nat.mul_le_mul_left s (Nat.le_add_right n_obs m)
  · rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm m n_obs]
    omega

/-! ## Difference bounds and sign identification -/

/-- Difference bounds (common N, scaled by N): every completion
    difference lies in [sa-(sb+mb), (sa+ma)-sb]. The Rust code
    allows unequal intended N; there the same containment holds
    endpointwise by `bounds_contain`, and sign/tipping are decided
    by exact cross-multiplication. -/
theorem diff_bounds_contain (sa ma sb mb ka kb : Nat)
    (hka : ka ≤ ma) (hkb : kb ≤ mb) :
    (lowerNum sa : Int) - upperNum sb mb ≤ (sa + ka : Int) - (sb + kb) ∧
    (sa + ka : Int) - (sb + kb) ≤ (upperNum sa ma : Int) - lowerNum sb := by
  simp only [lowerNum, upperNum]; omega

/-- Difference width in counts is ma + mb: rate width q_A + q_B. -/
theorem diff_width (sa ma sb mb : Nat) :
    ((upperNum sa ma : Int) - lowerNum sb) -
      ((lowerNum sa : Int) - upperNum sb mb) = ma + mb := by
  simp only [lowerNum, upperNum]; omega

/-- Sign identification: if the difference interval excludes 0,
    every completion has that sign. This is the ONLY ranking claim
    attrition alone cannot overturn. Touching 0 does not count
    (strict inequality), matching the Rust exact-integer test. -/
theorem sign_identified_pos (sa ma sb mb ka kb : Nat)
    (_hka : ka ≤ ma) (hkb : kb ≤ mb)
    (h : 0 < (lowerNum sa : Int) - upperNum sb mb) :
    0 < (sa + ka : Int) - (sb + kb) := by
  simp only [lowerNum, upperNum] at h; omega

theorem sign_identified_neg (sa ma sb mb ka kb : Nat)
    (hka : ka ≤ ma) (_hkb : kb ≤ mb)
    (h : (upperNum sa ma : Int) - lowerNum sb < 0) :
    (sa + ka : Int) - (sb + kb) < 0 := by
  simp only [lowerNum, upperNum] at h; omega

/-! ## Conditional tightening and tipping point -/

/-- Monotone tightening is CONDITIONAL: IF the missing pass-rate
    is at most the observed rate (cross form k*n_obs <= s*m), THEN
    the true rate is at most the observed rate
    ((s+k)*n_obs <= s*(n_obs+m)). The premise is an assumption
    about the missingness mechanism, not a theorem; the Rust code
    therefore does not offer the tightened bound. -/
theorem monotone_tightening_conditional (s n_obs m k : Nat)
    (hprem : k * n_obs ≤ s * m) :
    (s + k) * n_obs ≤ s * (n_obs + m) := by
  rw [Nat.add_mul, Nat.mul_add]
  omega

/-- Tipping-point monotonicity: if k missing passes reach a target
    count, any larger k' <= m reaches it too. -/
theorem tipping_monotone (sa target k k' : Nat) (h : k ≤ k')
    (hreach : target ≤ sa + k) : target ≤ sa + k' := by omega

/-- Tipping point impossible iff even all missing passes fall
    short: the Rust `tipping_point = None` case. -/
theorem tipping_none_iff (sa ma target : Nat) :
    (∀ k, k ≤ ma → sa + k < target) ↔ sa + ma < target := by
  constructor
  · intro h; exact h ma (Nat.le_refl ma)
  · intro h k hk; omega

/-- Tipping point zero iff already at the target: the Rust
    `tipping_point = Some 0` case. -/
theorem tipping_zero_iff (sa target : Nat) :
    target ≤ sa + 0 ↔ target ≤ sa := by omega

/-! ## Headline gate mirror -/

/-- Reporting form: declared-undischarged premise never opens the
    gate, whatever the sampling status. -/
theorem gate_closed_declared (samplingWideningSealed : Bool) :
    gate false samplingWideningSealed = false := by
  simp [gate]

/-- No sealed sampling widening (the current product state:
    Imbens–Manski not done) never opens the gate, whatever the
    premise status. -/
theorem gate_closed_no_sampling (premiseDischarged : Bool) :
    gate premiseDischarged false = false := by
  simp [gate]

/-- The gate opens only in the both-true case. -/
theorem gate_open_requires_both (p w : Bool) (h : gate p w = true) :
    p = true ∧ w = true := by
  simp [gate] at h; exact h

/-! ## Refutations -/

/-- REFUTE naive ranking under attrition: N=200 each. A observed
    105/168 (naive 62.5%), B observed 110/190 (naive 57.9%), so
    naive ranks A > B. A completion with ka=5, kb=6 gives true
    A=110/200=55% < B=116/200=58%: ranking flips, and the Manski
    difference interval (scaled) [-15, 27] contains 0, refusing
    the naive sign. Cross-multiplied naive comparison:
    105*190 > 110*168. -/
theorem refute_naive_ranking :
    110 * 168 < 105 * 190 ∧
    105 + 5 < 110 + 6 ∧
    (lowerNum 105 : Int) - upperNum 110 10 ≤ 0 ∧
    0 ≤ (upperNum 105 32 : Int) - lowerNum 110 := by
  simp only [lowerNum, upperNum]; omega

/-- REFUTE free monotone tightening: s=50 of n_obs=100 observed,
    m=100 missing of which k=90 pass. Tightened upper rate would
    be the observed 50%, but the true rate is 140/200=70%
    (cross form: (50+90)*100 > 50*200). Success-missing
    mechanisms (long correct reasoning timing out) break it. -/
theorem refute_monotone_unconditional :
    50 * (100 + 100) < (50 + 90) * 100 := by omega

/-- REFUTE "bounds are always informative": 20% missing per model
    (40 of 200 each) makes the difference interval 80 counts wide
    = 40 percentage points; any gap under 40pp can be overturned
    by attrition alone at that missing share. -/
theorem refute_width_at_20pct :
    ((upperNum 0 40 : Int) - lowerNum 0) -
        ((lowerNum 0 : Int) - upperNum 0 40) = 80 ∧
    80 * 5 = 2 * 200 := by
  unfold lowerNum upperNum; omega

/-- REFUTE complete-case point identification: same observed
    data (s=105, n_obs=168, m=32) are consistent with true rates
    105/200 and 137/200, 32 counts apart; no function of the
    observed rows alone separates them. -/
theorem refute_complete_case_point_identified :
    lowerNum 105 ≤ upperNum 105 32 ∧
    upperNum 105 32 - lowerNum 105 = 32 := by
  unfold lowerNum upperNum; omega

/-- REFUTE "zero width opens the headline gate": with m = 0 the
    bounds collapse (width 0, exact identification of the
    intended-battery rate), yet without a sealed sampling
    widening the gate stays closed — identification of this
    battery's rate is not a sampling claim about capability. -/
theorem refute_gate_opens_on_zero_width (s : Nat) (p : Bool) :
    upperNum s 0 - lowerNum s = 0 ∧ gate p false = false := by
  constructor
  · simp only [lowerNum, upperNum]; omega
  · simp [gate]

/-- REFUTE "sign identified when the interval touches 0":
    A s=1, m=2, B s=1, m=0 (scaled, common N): the difference
    interval is [0, 2] in counts, touching 0, and the completion
    ka=0 gives an exact tie — no strict sign is identified.
    Matches the Rust unequal-N touching-zero test. -/
theorem refute_sign_when_touching_zero :
    (lowerNum 1 : Int) - upperNum 1 0 = 0 ∧
    (1 + 0 : Int) - (1 + 0) = 0 := by
  simp only [lowerNum, upperNum]; omega

end Manski

#print axioms Manski.bounds_contain
#print axioms Manski.width_eq_missing
#print axioms Manski.naive_inside_bounds
#print axioms Manski.diff_bounds_contain
#print axioms Manski.sign_identified_pos
#print axioms Manski.monotone_tightening_conditional
#print axioms Manski.tipping_none_iff
#print axioms Manski.gate_closed_no_sampling
#print axioms Manski.refute_naive_ranking
#print axioms Manski.refute_monotone_unconditional
#print axioms Manski.refute_gate_opens_on_zero_width
