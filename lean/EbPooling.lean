/-
  EbPooling.lean — empirical-Bayes (beta-binomial) partial
  pooling, finite algebraic core. Standalone Lean 4.36.0,
  core only, no sorry.

  Literature: Stein / Efron–Morris shrinkage; beta-binomial
  partial pooling for rates. Applied to Mizan: per-cell
  strict rates from small counts are noisy; with s successes
  in k trials and a fitted Beta(a, b) prior, the shrunk
  (posterior-mean) rate is (a+s)/(a+b+k), the convex
  combination w*(s/k) + (1-w)*(a/(a+b)) with weight
  w = k/(k+a+b) on the cell's own raw rate. Sealed isolated
  prototype on real traces (next8 team4): held-out Brier
  0.1952 vs raw 0.2610 (ratio 0.7481, 3/3 models), vs
  complete pooling 0.1961 — most of the gain is shrinkage
  itself, not captured heterogeneity.

  Integrated into the product 2026-12-24 (next9 team1):
  `crates/engine-audit/src/eb_pooling.rs` (marginal-MLE fit
  of (a, b) bounded to [1e-3, 1e4] each, per-cell raw/shrunk
  rates and weights beside raw counts), diagnostic-only,
  headline gate closed, ruler unchanged, strict verdict
  only — never mixed with the closeness/content-error
  score. Correspondence is tested (Rust tests + differential
  against a SciPy reference), not extracted; the f64
  optimizer and log-gamma are not modelled here. The gate
  mirror below matches the Rust `headline_eligible` truth
  table.

  Scope, stated honestly: statements are cross-multiplied
  Nat forms of the rate inequalities (common denominators),
  conditional only on the stated hypotheses. Nothing here
  proves shrinkage helps on any real battery — that is an
  empirical, exchangeability-dependent claim, and the
  unconditional forms are refuted below: a raw rate that
  already equals the truth is pulled away from it
  (`refute_shrinkage_always_helps`), truly heterogeneous
  cells are pulled toward a mean none of them has
  (`refute_pooling_heterogeneous_cells`), at tau = 0
  (identical cells) the prior strength is unidentified and
  the fit runs to its cap (`identical_cells_strength_
  unidentified`), and betweenness holds toward the prior
  mean a/(a+b), not necessarily toward the empirical grand
  mean (`refute_between_raw_and_empirical_grand`).
  Plug-in (a, b) also ignores hyperparameter uncertainty;
  no interval is claimed anywhere.
-/
namespace EbPooling

/-- Shrunk-rate numerator: prior pseudo-successes plus
    observed successes. Mirrors Rust `(alpha + s)`. -/
def pooledNum (a s : Nat) : Nat := a + s

/-- Shrunk-rate denominator: prior strength plus trials.
    Mirrors Rust `(alpha + beta + k)`. -/
def pooledDen (a b k : Nat) : Nat := a + b + k

/-- Headline gate mirror of Rust `headline_eligible`:
    discharged exchangeability premise AND accounted
    hyperparameter uncertainty AND validated structured
    hierarchy. -/
def gate (premiseDischarged hyperAccounted hierarchyValidated : Bool) : Bool :=
  premiseDischarged && hyperAccounted && hierarchyValidated

/-! ## Shrinkage weight w = k / (k + S), S = a + b -/

/-- Weight numerator never exceeds its denominator:
    cross-multiplied form of `w ≤ 1`. -/
theorem weight_le_one (S k : Nat) : k ≤ k + S := by omega

/-- With positive prior strength the weight is strictly
    below 1: finite data never fully escapes the prior.
    Cross-multiplied form of `w < 1`. -/
theorem weight_lt_one_of_strength_pos (S k : Nat) (hS : 0 < S) :
    k < k + S := by omega

/-- Weight is 0 exactly at no data: a no-data cell's shrunk
    rate is the prior mean, not a measured zero. -/
theorem weight_zero_iff_no_trials (S k : Nat) :
    (k = 0 ↔ k + S = S) := by omega

/-- Weight is nondecreasing in the cell's own trials:
    cross-multiplied form of `k1/(k1+S) ≤ k2/(k2+S)` for
    `k1 ≤ k2`. More own data, less shrinkage. -/
theorem weight_mono_in_trials (S k1 k2 : Nat) (h : k1 ≤ k2) :
    k1 * (k2 + S) ≤ k2 * (k1 + S) := by
  have hm : k1 * S ≤ k2 * S := Nat.mul_le_mul_right S h
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm k1 k2]; omega

/-- Weight is nonincreasing in prior strength:
    cross-multiplied form of `k/(k+S2) ≤ k/(k+S1)` for
    `S1 ≤ S2`. A stronger prior shrinks harder. -/
theorem weight_antimono_in_strength (k S1 S2 : Nat) (h : S1 ≤ S2) :
    k * (k + S1) ≤ k * (k + S2) :=
  Nat.mul_le_mul_left k (by omega)

/-- Once trials reach prior strength the cell's own data
    carries at least half the weight: `S ≤ k` gives
    `k + S ≤ 2k`, cross-multiplied form of `w ≥ 1/2`. -/
theorem weight_at_least_half (S k : Nat) (h : S ≤ k) :
    k + S ≤ 2 * k := by omega

/-- Below prior strength the prior carries at least half:
    `k ≤ S` gives `2k ≤ k + S`, cross-multiplied form of
    `w ≤ 1/2`. The sealed-prototype regime (k = 2,
    strength ~8-9.5) sits here, own-data weight ~18%. -/
theorem weight_at_most_half (S k : Nat) (h : k ≤ S) :
    2 * k ≤ k + S := by omega

/-! ## Betweenness: pooled lies between raw and prior mean -/

/-- If the raw rate is at or below the prior mean
    (`s/k ≤ a/(a+b)`, cross-multiplied `s*(a+b) ≤ k*a`),
    the pooled rate is between them:
    `s/k ≤ (a+s)/(a+b+k) ≤ a/(a+b)`, cross-multiplied. -/
theorem pooled_between_of_raw_le_prior (a b k s : Nat)
    (h : s * (a + b) ≤ k * a) :
    s * pooledDen a b k ≤ k * pooledNum a s ∧
    pooledNum a s * (a + b) ≤ a * pooledDen a b k := by
  constructor
  · have e1 : s * pooledDen a b k = s * (a + b) + s * k := by
      simp only [pooledDen]; rw [Nat.mul_add]
    have e2 : k * pooledNum a s = k * a + k * s := by
      simp only [pooledNum]; rw [Nat.mul_add]
    rw [e1, e2, Nat.mul_comm s k]; omega
  · have e1 : pooledNum a s * (a + b) = a * (a + b) + s * (a + b) := by
      simp only [pooledNum]; rw [Nat.add_mul]
    have e2 : a * pooledDen a b k = a * (a + b) + a * k := by
      simp only [pooledDen]; rw [Nat.mul_add]
    rw [e1, e2, Nat.mul_comm a k]; omega

/-- If the prior mean is at or below the raw rate
    (`k*a ≤ s*(a+b)`), the pooled rate is between them the
    other way: `a/(a+b) ≤ (a+s)/(a+b+k) ≤ s/k`,
    cross-multiplied. -/
theorem pooled_between_of_prior_le_raw (a b k s : Nat)
    (h : k * a ≤ s * (a + b)) :
    a * pooledDen a b k ≤ pooledNum a s * (a + b) ∧
    k * pooledNum a s ≤ s * pooledDen a b k := by
  constructor
  · have e1 : pooledNum a s * (a + b) = a * (a + b) + s * (a + b) := by
      simp only [pooledNum]; rw [Nat.add_mul]
    have e2 : a * pooledDen a b k = a * (a + b) + a * k := by
      simp only [pooledDen]; rw [Nat.mul_add]
    rw [e1, e2, Nat.mul_comm a k]; omega
  · have e1 : s * pooledDen a b k = s * (a + b) + s * k := by
      simp only [pooledDen]; rw [Nat.mul_add]
    have e2 : k * pooledNum a s = k * a + k * s := by
      simp only [pooledNum]; rw [Nat.mul_add]
    rw [e1, e2, Nat.mul_comm s k]; omega

/-- Unconditional betweenness, as a disjunction over the
    two orders: the pooled rate never overshoots either
    endpoint. -/
theorem pooled_between (a b k s : Nat) :
    (s * pooledDen a b k ≤ k * pooledNum a s ∧
      pooledNum a s * (a + b) ≤ a * pooledDen a b k) ∨
    (a * pooledDen a b k ≤ pooledNum a s * (a + b) ∧
      k * pooledNum a s ≤ s * pooledDen a b k) := by
  rcases Nat.le_total (s * (a + b)) (k * a) with h | h
  · exact Or.inl (pooled_between_of_raw_le_prior a b k s h)
  · exact Or.inr (pooled_between_of_prior_le_raw a b k s h)

/-- No data: pooled rate equals the prior mean exactly,
    cross-multiplied `(a+0)/(a+b+0) = a/(a+b)`. -/
theorem pooled_no_trials_eq_prior (a b : Nat) :
    pooledNum a 0 * (a + b) = a * pooledDen a b 0 := by
  simp only [pooledNum, pooledDen, Nat.add_zero]

/-- Raw equal to prior mean: pooling changes nothing, for
    every strength. Cross-multiplied from `s*(a+b) = k*a`
    to `(a+s)*k = s*(a+b+k)`. This is the tau = 0 core:
    identical cells give the fit no signal about strength. -/
theorem pooled_eq_raw_of_raw_eq_prior (a b k s : Nat)
    (h : s * (a + b) = k * a) :
    pooledNum a s * k = s * pooledDen a b k := by
  have e1 : pooledNum a s * k = a * k + s * k := by
    simp only [pooledNum]; rw [Nat.add_mul]
  have e2 : s * pooledDen a b k = s * (a + b) + s * k := by
    simp only [pooledDen]; rw [Nat.mul_add]
  rw [e1, e2, Nat.mul_comm a k]; omega

/-! ## Refutations -/

/-- Shrinkage does not always help: a cell whose raw rate
    already equals its true rate (9/10) is pulled strictly
    below it by a prior centred at 1/2 (a = b = 5, pooled
    14/20). Pooling trades variance for bias; the gain is
    empirical and exchangeability-dependent, never a
    per-cell guarantee. -/
theorem refute_shrinkage_always_helps :
    ∃ a b k s : Nat, 0 < k ∧ s ≤ k ∧
      pooledNum a s * k < s * pooledDen a b k := by
  exact ⟨5, 5, 10, 9, by decide⟩

/-- Truly heterogeneous cells: truths 0/10 and 10/10, raw
    rates exact, yet any prior centred at 1/2 with strength
    10 pulls both strictly toward a mean neither cell has
    (pooled 5/20 and 15/20). No shrinkage gain is guaranteed
    when branches are truly heterogeneous; the fitted prior
    must go weak instead, which is a fit outcome, not a
    theorem. -/
theorem refute_pooling_heterogeneous_cells :
    ∃ a b k : Nat,
      pooledNum a 0 * k > 0 ∧
      pooledNum a k * k < k * pooledDen a b k := by
  exact ⟨5, 5, 10, by decide⟩

/-- Tau = 0 degenerate: identical cells (1/2) pool to the
    same rate under strength 2 (a = b = 1) and strength 200
    (a = b = 100), cross-multiplied. The strength is
    unidentified, so the marginal-MLE fit runs to its cap;
    Rust flags this `at_boundary` instead of reporting a
    finite strength as if measured. -/
theorem identical_cells_strength_unidentified :
    pooledNum 1 1 * pooledDen 100 100 2 =
      pooledNum 100 1 * pooledDen 1 1 2 := by decide

/-- Betweenness is toward the prior mean, not necessarily
    toward the empirical grand mean: raw 0/2, prior
    a = 9, b = 1 (mean 9/10, pooled 9/12), empirical grand
    mean 1/10 — the pooled rate lies strictly above both
    the raw rate and the grand mean. Rust therefore reports
    `prior_mean` and `grand_mean` as separate fields. -/
theorem refute_between_raw_and_empirical_grand :
    ∃ a b k s gNum gDen : Nat,
      s * pooledDen a b k < pooledNum a s * k ∧
      gNum * pooledDen a b k < pooledNum a s * gDen := by
  exact ⟨9, 1, 2, 0, 1, 10, by decide⟩

/-- A good fit alone opens no gate: every proper subset of
    the three gate conditions leaves it closed. -/
theorem refute_gate_opens_on_fit_alone :
    gate true false true = false ∧
    gate true true false = false ∧
    gate false true true = false ∧
    gate false false false = false := by decide

/-- The gate's only open row, for the truth table: all
    three conditions discharged. Reporting never reaches
    it. -/
theorem gate_opens_only_all_discharged :
    gate true true true = true := by decide

#print axioms weight_le_one
#print axioms weight_lt_one_of_strength_pos
#print axioms weight_zero_iff_no_trials
#print axioms weight_mono_in_trials
#print axioms weight_antimono_in_strength
#print axioms weight_at_least_half
#print axioms weight_at_most_half
#print axioms pooled_between_of_raw_le_prior
#print axioms pooled_between_of_prior_le_raw
#print axioms pooled_between
#print axioms pooled_no_trials_eq_prior
#print axioms pooled_eq_raw_of_raw_eq_prior
#print axioms refute_shrinkage_always_helps
#print axioms refute_pooling_heterogeneous_cells
#print axioms identical_cells_strength_unidentified
#print axioms refute_between_raw_and_empirical_grand
#print axioms refute_gate_opens_on_fit_alone
#print axioms gate_opens_only_all_discharged

end EbPooling
