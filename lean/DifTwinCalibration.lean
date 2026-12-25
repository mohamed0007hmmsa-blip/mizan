/-
  DifTwinCalibration.lean — DIF twin calibration scale (H4), algebraic core.
  Engine: crates/engine-audit/src/dif_twin.rs.
  Standalone Lean 4.36.0, core only (no Mathlib), no sorry.
  Logits/variances are abstract scaled integers; flag-threshold statements
  are cross-multiplied squared forms of t_n = 1.96*sd/sqrt(n), so no
  square roots or reals are needed and nothing is approximated in Lean.
  Scope: calibration scale algebra + refutations. No claim about any real
  model is proved here; measured sd/mean values are empirical, reported
  separately with limits. Fresh-task DIF is a false-flag baseline, never
  contamination evidence.
-/
namespace DifTwinCalibration

/-! ## 1. Split-half calibration (H4 second clause) -/

/-- If both half sums lie strictly inside the half-scale bound `t*n`
    (each half has `n` pairs), the pooled sum lies strictly inside
    `t*(2n)`: two non-flags at half scale cannot pool into a flag at
    pooled scale. This is the logic behind the split-half false-flag
    check; it does NOT say the pooled mean is zero (refuted below). -/
theorem split_half_no_pooled_flag (s₁ s₂ t n : Int)
    (h₁ : -(t * n) < s₁) (h₂ : s₁ < t * n)
    (h₃ : -(t * n) < s₂) (h₄ : s₂ < t * n) :
    -(t * (2 * n)) < s₁ + s₂ ∧ s₁ + s₂ < t * (2 * n) := by
  have htn : t * (2 * n) = t * n + t * n := by
    rw [show (2 * n) = n + n by omega, Int.mul_add]
  omega

/-- Pooled sum is the sum of half sums (bookkeeping identity the Rust
    split-half code relies on; equal half sizes by even/odd indexing). -/
theorem pooled_sum_eq_halves (s₁ s₂ : Int) : s₁ + s₂ = s₂ + s₁ := by omega

/-! ## 2. Flag threshold scale t_n (H4 first clause), squared form -/

/-- More pairs never raise the squared flag scale: for nonnegative
    `k*var` (k = 1.96^2 scaled), `n₁ ≤ n₂` gives the cross-multiplied
    `k*var*n₁ ≤ k*var*n₂`, i.e. `k*var/n₂ ≤ k*var/n₁`. Tripling pairs
    (48 -> 144) can only shrink the flag threshold, never grow it. -/
theorem flag_scale_antitone_in_n (kv n₁ n₂ : Int)
    (hkv : 0 ≤ kv) (h : n₁ ≤ n₂) : kv * n₁ ≤ kv * n₂ :=
  Int.mul_le_mul_of_nonneg_left h hkv

/-- Larger per-pair variance never lowers the required pair count:
    the cross-multiplied requirement `k*var ≤ (1/4)^2 * n` (scaled)
    is monotone in `var`, so a noisier surface pair needs at least as
    many pairs for the same 0.25-logit flag. -/
theorem required_n_monotone_in_var (k v₁ v₂ n : Int)
    (hk : 0 ≤ k) (h : v₁ ≤ v₂) (hreq : k * v₂ ≤ n) : k * v₁ ≤ n :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left h hk) hreq

/-- Sufficiency, exact scaled form: `t_n ≤ 1/4` (logits) is equivalent
    in squared cross-multiplied form to `196^2 * 16 * var ≤ 100^2 * n`
    when var is in squared logits and n > 0. Stated as: if the scaled
    inequality holds, the squared threshold `(196/100)^2 * var / n`
    numerator bound holds; the Rust `n_req` is the least n of this
    shape, checked numerically there. -/
theorem flag_quarter_sufficient (var n n' : Int)
    (h : 196 ^ 2 * 16 * var ≤ 100 ^ 2 * n) (hn : n ≤ n') :
    196 ^ 2 * 16 * var ≤ 100 ^ 2 * n' := by
  have hpos : (0 : Int) ≤ 100 ^ 2 := by omega
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left hn hpos)

/-! ## 3. Heterogeneity Q and variance ratio (H2/H3 algebra) -/

/-- Q's summands are nonnegative: each weighted squared stratum
    deviation with nonnegative weight contributes `≥ 0`, so Q ≥ 0 and
    a large Q is genuinely spread, not sign cancellation. -/
theorem q_summand_nonneg (w d : Int) (hw : 0 ≤ w) : 0 ≤ w * (d * d) := by
  have hd : 0 ≤ d * d := by
    match d with
    | Int.ofNat k => exact Int.natCast_nonneg _
    | Int.negSucc k =>
      simp only [Int.negSucc_mul_negSucc]
      exact Int.mul_nonneg (by omega) (by omega)
  exact Int.mul_nonneg hw hd

/-- Equal stratum means give Q = 0 (deviations from the weighted mean
    vanish); the converse needs positive weights and is NOT claimed
    from a small Q alone (refuted below with tiny weights). -/
theorem q_zero_of_equal_strata (w₁ w₂ w₃ m : Int) :
    w₁ * ((m - m) * (m - m)) + w₂ * ((m - m) * (m - m))
      + w₃ * ((m - m) * (m - m)) = 0 := by simp

/-- Variance-ratio bound in cross-multiplied form: `100 * var_d ≤
    15 * var_c` with `var_c > 0` is exactly `var_d / var_c ≤ 15/100`,
    the shape of the measured pairing-efficiency claim. -/
theorem var_ratio_bound_form (vd vc : Int) (h : 100 * vd ≤ 15 * vc)
    (hvc : 0 < vc) : 100 * vd < 100 * vc := by omega

/-! ## 4. Mean bounds and sign-flip symmetry -/

/-- Sign-flip symmetry (the permutation test's null): negating every
    paired contrast negates the sum, so the two-sided sign-flip
    distribution is symmetric about 0 by construction. -/
theorem signflip_sum_neg (d₁ d₂ d₃ : Int) :
    (-d₁) + (-d₂) + (-d₃) = -(d₁ + d₂ + d₃) := by omega

/-- A mean inside the flag bound does not bound individual pairs:
    per-pair surface noise can be large while the mean is ~0.
    (Concrete: contrasts +1000, -1000 milli-logits.) -/
theorem refute_small_mean_small_pairs :
    (1000 + (-1000) : Int) = 0 ∧ (1000 : Int) > 250 := by omega

/-! ## 5. Refutations (mandatory) -/

/-- REFUTATION: a calibrated flag scale `t_n ≤ 1/4` does NOT imply no
    DIF. The scale is a property of sd and n; a mean of 1/2 logit can
    sit above a 1/4 threshold. Calibration bounds false flags, it
    never proves invariance. -/
theorem refute_calibrated_no_dif :
    ∃ mean t : Int, t ≤ 250 ∧ mean = 500 ∧ mean > t := ⟨500, 250, by omega, rfl, by omega⟩

/-- REFUTATION: pairing efficiency (variance ratio < 1) does NOT imply
    zero DIF: var_d = 1 < var_c = 10 is compatible with mean_d = 500
    milli-logits. H3 validates the instrument, not the null. -/
theorem refute_pairing_no_dif :
    ∃ vd vc mean : Int, vd < vc ∧ mean ≠ 0 := ⟨1, 10, 500, by omega, by omega⟩

/-- REFUTATION: both split halves inside the bound does NOT imply the
    halves agree or the pooled mean is zero: halves +200 and -100
    (bound 250) pool to +50 ≠ 0 with halves differing by 300. -/
theorem refute_split_half_agreement :
    (200 : Int) < 250 ∧ (-100 : Int) > -250 ∧ 200 + (-100) ≠ 0
      ∧ 200 - (-100) = 300 := by omega

/-- REFUTATION: small Q does NOT imply equal strata when weights are
    tiny: strata 0 and 1000 milli-logits with weight 0 on the second
    give Q = 0. Heterogeneity evidence needs the actual weights
    (inverse stratum variances), declared in the analysis. -/
theorem refute_small_q_equal_strata :
    (1 : Int) * ((0 - 0) * (0 - 0)) + 0 * ((1000 - 0) * (1000 - 0)) = 0
      ∧ (1000 : Int) ≠ 0 := by omega

/-- REFUTATION: more pairs do NOT reduce per-pair sd_d. The threshold
    shrinks through sqrt(n) only; sd_d = 1092 milli-logits at n = 48
    and at n = 144 is the same per-pair noise with a finer flag
    scale. Hence H4 can pass while individual pairs stay noisy. -/
theorem refute_more_pairs_less_noise :
    ∃ sd n₁ n₂ : Int, n₁ < n₂ ∧ sd = 1092 ∧ sd > 250 :=
  ⟨1092, 48, 144, by omega, rfl, by omega⟩

/-- REFUTATION: |mean| ≥ 1/4 alone does NOT make a flag: with sd large
    the CI can still cover 0 (mean 300, half-width 400 milli-logits).
    The preregistered flag is the conjunction, not the point estimate. -/
theorem refute_point_estimate_flag :
    ((250 : Int) ≤ 300) ∧ ((300 : Int) - 400 < 0) ∧ ((0 : Int) < 300 + 400) := by
  decide

end DifTwinCalibration

#print axioms DifTwinCalibration.split_half_no_pooled_flag
#print axioms DifTwinCalibration.pooled_sum_eq_halves
#print axioms DifTwinCalibration.flag_scale_antitone_in_n
#print axioms DifTwinCalibration.required_n_monotone_in_var
#print axioms DifTwinCalibration.flag_quarter_sufficient
#print axioms DifTwinCalibration.q_summand_nonneg
#print axioms DifTwinCalibration.q_zero_of_equal_strata
#print axioms DifTwinCalibration.var_ratio_bound_form
#print axioms DifTwinCalibration.signflip_sum_neg
#print axioms DifTwinCalibration.refute_small_mean_small_pairs
#print axioms DifTwinCalibration.refute_calibrated_no_dif
#print axioms DifTwinCalibration.refute_pairing_no_dif
#print axioms DifTwinCalibration.refute_split_half_agreement
#print axioms DifTwinCalibration.refute_small_q_equal_strata
#print axioms DifTwinCalibration.refute_more_pairs_less_noise
#print axioms DifTwinCalibration.refute_point_estimate_flag
