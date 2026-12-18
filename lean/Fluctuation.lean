/-
  Fluctuation.lean — Project 2, Proof Blue Team, LOOP ROUND 6
  (Mohamed's fluctuation idea: SEVERAL exams + measuring
  FLUCTUATION — if fluctuation is stable (low) together with
  high performance, it is NOT luck, it is pure intelligence).

  Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`,
  no `native_decide`. Every theorem carries exactly one
  `#print axioms` line. Namespace FL.

  THE MODEL: a model's scores over n FRESH held-out exams are a
  finite list `e : List Rat` of rationals. Its measured total is
  the list mean `flMean e`. The LUCK component is the list of
  per-exam deviations from the model's true level; the luck
  bound is Chebyshev-style 1/√n.

  WHAT IS REUSED vs RE-PROVED (old project file
  `~/workspace/symbol-intelligence/lean/FluctuationAccuracy.lean`,
  Round 10, cited by name below):
  * RE-PROVED here, adapted to the exam/luck model (same proofs,
    `fl_` prefix, Rat-valued length): the square helpers
    (`r10_sq_nonneg`, `r10_sq_eq`, `r10_sq_add`, `r10_sq_sub2`,
    `r10_pow_le_pow_of_le`, `r10_pow_lt_pow_of_lt`,
    `r10_sq_pos`), the division helpers (`r10_div_le_div_right`,
    `r10_div_le_div_left`, `r10_div_le_div`, `r10_inv_le_inv`),
    the finite Chebyshev bound (`r10_cheb_mul`, `r10_cheb_frac`,
    `r10_var_mul`), the mean-variance scaling (`r10_meanVar`,
    `r10_meanVar_anti_n`, `r10_meanVar_times`), the Chebyshev
    bound function and its monotonicity (`r10_chebBound`,
    `r10_bound_mono_sig`, `r10_bound_anti_n`, `r10_bound_times`),
    and the bias–variance decomposition (`r10_bias_variance`,
    `r10_mse_eq_var_of_zero_bias`, `r10_zero_bias_zero_var`,
    `r10_stable_wrong`, `r10_same_var_diff_accuracy`, via
    `r10_sqDev_diff` / `r10_cross_cancel`).
  * NEW in Round 6 (not in the old file): the luck headline
    (`fl_luck_needs_exams`, `fl_mean_luck_bound`), the
    square-to-interval bridge (`fl_sq_lt_imp_bounds`), the
    pin split (`fl_split_pin`, `fl_split_pin_needs_hH`), and
    the R18b refutation (`fl_stable_wrong_r18b`).

  THE HONEST LIMIT, STATED IN THE FILE (not left to red):
  stability rules out LUCK, not systematic narrow skill.
  `fl_stable_wrong_r18b` / `fl_stable_wrong_general` /
  `fl_same_var_diff_accuracy` prove it: a memorized template
  scores high EVERY time, stably — the R18b witness (L = 0,
  spec = 100, J = 900) has ZERO fluctuation. Stability =
  precision, NOT accuracy (already the old result: a stable
  model can be stably wrong). So "stable + high" does NOT by
  itself prove pure L; it proves "not luck". The remaining gap
  is SYSTEMATIC: does the measured skill transfer? That stays
  empirical (decisive transfer experiment), and hH stays an
  explicit named premise (manager's binding decision — do NOT
  close hH by redefinition or by stability).

  CONSEQUENCE FOR THE PIN (`fl_split_pin`): the pin's premise
  splits into two components — RANDOM (bounded by repetition +
  stability, provable: `fl_luck_needs_exams`) vs SYSTEMATIC
  (hH, unprovable, empirical: `fl_split_pin_needs_hH`). This
  round closes the RANDOM half, conditional on the named
  premise `hInd` (below); the SYSTEMATIC half stays open.

  THE NAMED PREMISE `hInd`: `(flMean e) ^ 2 * flLen e ≤ σ ^ 2` —
  the realized luck list obeys the independence scaling (the
  squared mean luck shrinks like σ²/n). It is a premise about
  the LIST, not a theorem: the derivation of σ²/n from
  per-trial independence is NOT re-derived here (as in the old
  file, `r10_meanVar` is a classical definition, and the 1/n
  monotonicity is proved about the definition). Freshness ⇒
  independent luck is an EMPIRICAL claim about the engine's
  exam generation, not proved in this file.

  ENGINE INSTRUMENTS (measurable check, named here, proved
  only in conditional form): run n FRESH held-out exams, record
  the per-exam scores e, compute flMean e and flVar e. The
  collapse/luck claim is CONFIRMED by measurement if the
  squared mean luck falls like 1/n as n grows (the bound
  `flLuckBound` halves when n doubles — see
  `fl_luck_bound_times`); it is REFUTED if the mean luck stays
    flat while n grows (systematic, not luck). No theorem here
    asserts anything about the real engine — §4 (Round 8) is
    the exception in form, not in substance: it models the
    engine's reported numbers (mean, variance, luck bound) as
    Lean functions of the exam list and proves the arithmetic
    interface exact and the hInd discharge impossible; it
    still asserts nothing about the real engine beyond the
    modeled numbers.
-/

namespace FL

/-! ## §0. Small helpers (re-proven here so this file is standalone).
    Names are prefixed fl_. Proofs follow the old project's
    FluctuationAccuracy.lean (§0) with renames. -/

/-- Powers are monotone in the base (non-strict). -/
theorem fl_pow_le_pow_of_le {a b : Rat} {n : Nat} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have hb : 0 ≤ b := Rat.le_trans ha hab
    have h1 : a ^ n * a ≤ b ^ n * a :=
      Rat.mul_le_mul_of_nonneg_right ih ha
    have h2 : b ^ n * a ≤ b ^ n * b :=
      Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg hb)
    exact Rat.le_trans h1 h2
#print axioms fl_pow_le_pow_of_le

/-- Powers are strictly monotone in the base (for n ≥ 1). -/
theorem fl_pow_lt_pow_of_lt {a b : Rat} {n : Nat} (ha : 0 < a) (hab : a < b)
    (hn : 1 ≤ n) :
    a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [Rat.pow_succ]
      exact hab
    · have hn1 : 1 ≤ n := by omega
      have ih' := ih hn1
      have hb : 0 < b := Std.lt_trans ha hab
      rw [Rat.pow_succ, Rat.pow_succ]
      have h1 : a ^ n * a < b ^ n * a :=
        Rat.mul_lt_mul_of_pos_right ih' ha
      have h2 : b ^ n * a < b ^ n * b :=
        Rat.mul_lt_mul_of_pos_left hab (Rat.pow_pos hb)
      exact Std.lt_trans h1 h2
#print axioms fl_pow_lt_pow_of_lt

/-- A square is the product with itself. -/
theorem fl_sq_eq (a : Rat) : a ^ 2 = a * a := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
#print axioms fl_sq_eq

/-- Squares are non-negative. -/
theorem fl_sq_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have h3 : (0 : Rat) ≤ -a := Rat.neg_le_neg h2
    have h4 : 0 ≤ (-a) * (-a) := Rat.mul_nonneg h3 h3
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h4
    exact h4
#print axioms fl_sq_nonneg

/-- Squaring kills the sign. -/
theorem fl_sq_neg (a : Rat) : (-a) ^ 2 = a ^ 2 := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.neg_mul, Rat.mul_neg,
    Rat.neg_neg]
#print axioms fl_sq_neg

/-- Square of a sum (cross term kept as a sum, since core Lean has no
    `ring` and no `2 * x = x + x` lemma). -/
theorem fl_sq_add (a b : Rat) : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by
  have e1 : (a + b) ^ 2 = (a * a + a * b) + (a * b + b * b) := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  have e2 : (a * a + a * b) + (a * b + b * b)
      = a ^ 2 + b ^ 2 + (a * b + a * b) := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    rw [Rat.add_assoc, Rat.add_comm (a * b) (b * b),
      Rat.add_comm (a * b) (b * b + a * b),
      Rat.add_assoc (b * b) (a * b) (a * b),
      ← Rat.add_assoc (a * a) (b * b) (a * b + a * b)]
  exact e1.trans e2
#print axioms fl_sq_add

/-- Square of a difference, in subtracted form. -/
theorem fl_sq_sub2 (x m : Rat) : (x - m) ^ 2 = x ^ 2 + m ^ 2 - (m * x + m * x) := by
  have h1 : x - m = x + -m := Rat.sub_eq_add_neg x m
  rw [h1, fl_sq_add, fl_sq_neg, Rat.mul_neg, Rat.mul_comm x m,
    Rat.sub_eq_add_neg, Rat.neg_add]
#print axioms fl_sq_sub2

/-- Subtraction is antitone in its second argument. -/
theorem fl_sub_anti {a b : Rat} (h : a ≤ b) : 1 - b ≤ 1 - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact (Rat.add_le_add_left).mpr (Rat.neg_le_neg h)
#print axioms fl_sub_anti

/-- Linear cancellation: subtracting a term and adding it back cancels. -/
theorem fl_lin_cancel {A U D V : Rat} : (A - U + D) + (U + V) = (A + D) + V := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc (A + -U) D (U + V),
    ← Rat.add_assoc D U V, Rat.add_comm D U,
    ← Rat.add_assoc (A + -U) (U + D) V, Rat.add_assoc A (-U) (U + D),
    ← Rat.add_assoc (-U) U D, Rat.neg_add_cancel, Rat.zero_add]
#print axioms fl_lin_cancel

/-- Linear regrouping: (a+b)+(a+b) = (a+a)+(b+b). -/
theorem fl_lin_swap {a b : Rat} : (a + b) + (a + b) = (a + a) + (b + b) := by
  rw [← Rat.add_assoc (a + b) a b, Rat.add_assoc a b a, Rat.add_comm b a,
    ← Rat.add_assoc a a b, Rat.add_assoc (a + a) b b]
#print axioms fl_lin_swap

/-- Division is monotone in the numerator. -/
theorem fl_div_le_div_right {a b c : Rat} (hc : 0 < c) (h : a ≤ b) :
    a / c ≤ b / c := by
  show a * c⁻¹ ≤ b * c⁻¹
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
#print axioms fl_div_le_div_right

/-- Division is strictly monotone in the numerator. -/
theorem fl_div_lt_div_right {a b c : Rat} (hc : 0 < c) (h : a < b) :
    a / c < b / c := by
  show a * c⁻¹ < b * c⁻¹
  exact Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hc)
#print axioms fl_div_lt_div_right

/-- A positive rational is non-zero. -/
theorem fl_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 :=
  fun h0 => Rat.ne_of_lt h h0.symm
#print axioms fl_ne_of_pos

/-- From `¬ a < b` to `b ≤ a` (core Lean has no `not_lt`). -/
theorem fl_not_lt_mp {a b : Rat} (h : ¬ a < b) : b ≤ a := by
  apply Classical.byContradiction
  intro hc
  exact h (Rat.not_le.mp hc)
#print axioms fl_not_lt_mp

/-- From `b ≤ a` to `¬ a < b` (core Lean has no `not_lt`). -/
theorem fl_not_lt_mpr {a b : Rat} (h : b ≤ a) : ¬ a < b := by
  intro hlt
  exact (Rat.not_le.mpr hlt) h
#print axioms fl_not_lt_mpr

/-- Inversion reverses order (for positives). -/
theorem fl_inv_le_inv {c d : Rat} (hc : 0 < c) (hd : 0 < d) (h : c ≤ d) :
    d⁻¹ ≤ c⁻¹ := by
  have e1 : d⁻¹ * (c * d) = c := by
    rw [← Rat.mul_assoc, Rat.mul_comm d⁻¹ c, Rat.mul_assoc,
      Rat.inv_mul_cancel d (fl_ne_of_pos hd), Rat.mul_one]
  have e2 : c⁻¹ * (c * d) = d := by
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel c (fl_ne_of_pos hc), Rat.one_mul]
  have hle : d⁻¹ * (c * d) ≤ c⁻¹ * (c * d) := by rw [e1, e2]; exact h
  exact Rat.le_of_mul_le_mul_right hle (Rat.mul_pos hc hd)
#print axioms fl_inv_le_inv

/-- Division is antitone in the denominator (for non-negative numerators). -/
theorem fl_div_le_div_left {a c d : Rat} (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d)
    (h : c ≤ d) : a / d ≤ a / c := by
  show a * d⁻¹ ≤ a * c⁻¹
  exact Rat.mul_le_mul_of_nonneg_left (fl_inv_le_inv hc hd h) ha
#print axioms fl_div_le_div_left

/-- Cross-multiplication form: a/c ≤ b/d iff a*d ≤ b*c (positive denominators). -/
theorem fl_div_le_div {a b c d : Rat} (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) : a / c ≤ b / d := by
  have e1 : a / c * (c * d) = a * d := by
    show a * c⁻¹ * (c * d) = a * d
    rw [← Rat.mul_assoc (a * c⁻¹) c d, Rat.mul_assoc a c⁻¹ c,
      Rat.inv_mul_cancel c (fl_ne_of_pos hc), Rat.mul_one]
  have e2 : b / d * (c * d) = b * c := by
    show b * d⁻¹ * (c * d) = b * c
    rw [← Rat.mul_assoc (b * d⁻¹) c d, Rat.mul_assoc b d⁻¹ c,
      Rat.mul_comm d⁻¹ c, Rat.mul_assoc b (c * d⁻¹) d, Rat.mul_assoc c d⁻¹ d,
      Rat.inv_mul_cancel d (fl_ne_of_pos hd), Rat.mul_one]
  exact Rat.le_of_mul_le_mul_right (by rw [e1, e2]; exact h) (Rat.mul_pos hc hd)
#print axioms fl_div_le_div

/-- A product of non-zero rationals is non-zero. -/
theorem fl_ne_zero_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rw [Rat.mul_eq_zero] at h
  rcases h with h1 | h2
  · exact ha h1
  · exact hb h2
#print axioms fl_ne_zero_mul

/-- Zero squared is zero. -/
theorem fl_zero_sq : (0 : Rat) ^ 2 = 0 := by
  rw [fl_sq_eq]
  exact Rat.zero_mul 0
#print axioms fl_zero_sq

/-- One inverted is one. -/
theorem fl_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h10 : (1 : Rat) ≠ 0 := (Rat.ne_of_lt (by decide : (0 : Rat) < 1)).symm
  have h := Rat.mul_inv_cancel (1 : Rat) h10
  rwa [Rat.one_mul] at h
#print axioms fl_inv_one

/-- A positive rational has a positive square. -/
theorem fl_sq_pos {a : Rat} (h : a ≠ 0) : 0 < a ^ 2 := by
  rcases (Rat.le_iff_lt_or_eq.mp (fl_sq_nonneg a)) with h1 | h1
  · exact h1
  · exfalso
    apply h
    have h2 : a * a = 0 := by rw [← fl_sq_eq]; exact h1.symm
    exact (Rat.mul_eq_zero.mp h2).elim id id
#print axioms fl_sq_pos

/-- Difference of two squares, in factored form. -/
theorem fl_sq_diff (x m t : Rat) :
    (x - m) ^ 2 - (x - t) ^ 2
      = (m - t) * (m + t) - ((m - t) * x + (m - t) * x) := by
  grind
#print axioms fl_sq_diff

/-- Subtracting two sums regroups into differences. -/
theorem fl_sub_add_rearr (a b A B : Rat) :
    (a + A) - (b + B) = (a - b) + (A - B) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_left_comm]
#print axioms fl_sub_add_rearr

/-- Adding a difference back cancels. -/
theorem fl_add_sub_self (a b : Rat) : a + (b - a) = b := by
  rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc,
    Rat.add_neg_cancel, Rat.add_zero]
#print axioms fl_add_sub_self

/-- Division distributes over subtraction. -/
theorem fl_sub_div {A B L : Rat} : (A - B) / L = A / L - B / L := by
  show (A - B) * L⁻¹ = A * L⁻¹ - B * L⁻¹
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
#print axioms fl_sub_div

/-! ## §1. Finite list statistics and Chebyshev's bound.
    Scores are a finite list of rationals. Length is Rat-valued
    (so no Nat casts are needed anywhere). The "bad" count is
    the number of trials whose SQUARED deviation reaches δ² —
    with δ ≥ 0 this is exactly the trials deviating by ≥ δ, in
    squared form, so no absolute-value lemmas are needed.
    Re-proved from the old project's §1 with `fl_` names. -/

/-- Rat-valued length of a list. -/
def flLen : List Rat → Rat
  | [] => 0
  | _ :: xs => 1 + flLen xs

/-- Sum of a list. -/
def flSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + flSum xs

/-- Sum of squares of a list. -/
def flSumSq : List Rat → Rat
  | [] => 0
  | x :: xs => x ^ 2 + flSumSq xs

/-- Sample mean. -/
def flMean (xs : List Rat) : Rat := flSum xs / flLen xs

/-- Sum of squared deviations from a fixed centre m. -/
def flSqDev (m : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - m) ^ 2 + flSqDev m xs

/-- Population variance: mean squared deviation from the mean. -/
def flVar (xs : List Rat) : Rat := flSqDev (flMean xs) xs / flLen xs

/-- Number of trials whose squared deviation from m reaches δ². -/
def flBad (m δ : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (if δ ^ 2 ≤ (x - m) ^ 2 then 1 else 0) + flBad m δ xs

/-- Length is non-negative. -/
theorem fl_len_nonneg : ∀ xs : List Rat, 0 ≤ flLen xs
  | [] => Rat.le_refl
  | _ :: xs => by
    show (0 : Rat) ≤ 1 + flLen xs
    exact Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) (fl_len_nonneg xs)
#print axioms fl_len_nonneg

/-- A non-empty list has positive length. -/
theorem fl_len_pos_cons (x : Rat) (xs : List Rat) : 0 < flLen (x :: xs) := by
  show (0 : Rat) < 1 + flLen xs
  have h1 : (1 : Rat) ≤ 1 + flLen xs := by
    have h2 := (Rat.add_le_add_left (c := (1 : Rat))).mpr (fl_len_nonneg xs)
    rwa [Rat.add_zero] at h2
  rcases (Rat.le_iff_lt_or_eq.mp h1) with hlt | heq
  · exact Std.lt_trans (by decide : (0 : Rat) < 1) hlt
  · rw [← heq]; decide
#print axioms fl_len_pos_cons

/-- Squared deviations sum to something non-negative. -/
theorem fl_sqDev_nonneg (m : Rat) : ∀ xs : List Rat, 0 ≤ flSqDev m xs
  | [] => Rat.le_refl
  | x :: xs => by
    show (0 : Rat) ≤ (x - m) ^ 2 + flSqDev m xs
    have h1 : (0 : Rat) ≤ (x - m) ^ 2 := fl_sq_nonneg _
    have h2 : (0 : Rat) ≤ flSqDev m xs := fl_sqDev_nonneg m xs
    have h3 : (0 : Rat) + 0 ≤ (x - m) ^ 2 + flSqDev m xs :=
      Rat.le_trans ((Rat.add_le_add_right (c := (0 : Rat))).mpr h1)
        ((Rat.add_le_add_left (c := (x - m) ^ 2)).mpr h2)
    rwa [Rat.add_zero] at h3
#print axioms fl_sqDev_nonneg

/-- CHEBYSHEV, MULTIPLIED FORM: bad-count × δ² ≤ sum of squared
    deviations. Every trial that counts as "bad" contributes at
    least δ² to the sum; the others contribute something ≥ 0. -/
theorem fl_cheb_mul (m δ : Rat) (xs : List Rat) :
    flBad m δ xs * δ ^ 2 ≤ flSqDev m xs := by
  induction xs with
  | nil =>
    show (0 : Rat) * δ ^ 2 ≤ 0
    rw [Rat.zero_mul]
    exact Rat.le_refl
  | cons x xs ih =>
    by_cases h : δ ^ 2 ≤ (x - m) ^ 2
    · have hbad : flBad m δ (x :: xs) = 1 + flBad m δ xs := by
        show (if δ ^ 2 ≤ (x - m) ^ 2 then (1 : Rat) else 0) + flBad m δ xs
          = 1 + flBad m δ xs
        rw [ite_eq_left h]
      have hdev : flSqDev m (x :: xs) = (x - m) ^ 2 + flSqDev m xs := rfl
      rw [hbad, hdev]
      have h1 : (1 + flBad m δ xs) * δ ^ 2
          = δ ^ 2 + flBad m δ xs * δ ^ 2 := by
        rw [Rat.add_mul, Rat.one_mul]
      rw [h1]
      exact Rat.le_trans
        ((Rat.add_le_add_right (c := flBad m δ xs * δ ^ 2)).mpr h)
        ((Rat.add_le_add_left (c := (x - m) ^ 2)).mpr ih)
    · have hbad : flBad m δ (x :: xs) = 0 + flBad m δ xs := by
        show (if δ ^ 2 ≤ (x - m) ^ 2 then (1 : Rat) else 0) + flBad m δ xs
          = 0 + flBad m δ xs
        rw [ite_eq_right h]
      have hdev : flSqDev m (x :: xs) = (x - m) ^ 2 + flSqDev m xs := rfl
      rw [hbad, hdev, Rat.zero_add]
      exact Rat.le_trans ih
        (by
          have hnn : (0 : Rat) ≤ (x - m) ^ 2 := fl_sq_nonneg _
          have h2 := (Rat.add_le_add_right (c := flSqDev m xs)).mpr hnn
          rwa [Rat.zero_add] at h2)
#print axioms fl_cheb_mul

/-- Variance times length is the sum of squared deviations. -/
theorem fl_var_mul (xs : List Rat) (hL : flLen xs ≠ 0) :
    flVar xs * flLen xs = flSqDev (flMean xs) xs := by
  rw [flVar]
  exact Rat.div_mul_cancel hL
#print axioms fl_var_mul

/-- CHEBYSHEV, FRACTION FORM: the fraction of trials deviating
    by ≥ δ is at most variance / δ². This is the bound that
    falls as trials accumulate (see §1c below). -/
theorem fl_cheb_frac {δ : Rat} (hδ : 0 < δ) (xs : List Rat)
    (hL : flLen xs ≠ 0) :
    flBad (flMean xs) δ xs / flLen xs ≤ flVar xs / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := Rat.pow_pos hδ
  have hLpos : 0 < flLen xs := by
    rcases (Rat.le_iff_lt_or_eq.mp (fl_len_nonneg xs)) with h | h
    · exact h
    · exact absurd h.symm hL
  apply fl_div_le_div hLpos hδ2
  rw [fl_var_mul xs hL]
  exact fl_cheb_mul (flMean xs) δ xs
#print axioms fl_cheb_frac

/-- THE CHEBYSHEV BOUND, fraction form: the fraction of trials
    deviating from the mean by at least δ is at most variance/δ². -/
theorem fl_cheb_bound {δ : Rat} (hδ : 0 < δ) (xs : List Rat)
    (hL : flLen xs ≠ 0) :
    flBad (flMean xs) δ xs / flLen xs ≤ flVar xs / δ ^ 2 :=
  fl_cheb_frac hδ xs hL
#print axioms fl_cheb_bound

/-- The Chebyshev bound as a function of (σ, n, δ). -/
def flLuckBound (σ : Rat) (n : Nat) (δ : Rat) : Rat :=
  σ ^ 2 / ((n : Rat) * δ ^ 2)

/-- The bound falls when the per-trial spread falls. -/
theorem fl_luck_bound_mono_sig {σ1 σ2 : Rat} (h : σ1 ^ 2 ≤ σ2 ^ 2)
    {n : Nat} (hn : 0 < n) {δ : Rat} (hδ : δ ≠ 0) :
    flLuckBound σ1 n δ ≤ flLuckBound σ2 n δ := by
  have hnR : (0 : Rat) < n := by exact_mod_cast hn
  have hδ2 : 0 < δ ^ 2 := fl_sq_pos hδ
  exact fl_div_le_div_right (Rat.mul_pos hnR hδ2) h
#print axioms fl_luck_bound_mono_sig

/-- The bound falls when the trial count grows — the
    law-of-large-numbers direction. -/
theorem fl_luck_bound_anti_n {σ : Rat} {n1 n2 : Nat} (hn : n1 ≤ n2) (hn1 : 0 < n1)
    {δ : Rat} (hδ : δ ≠ 0) :
    flLuckBound σ n2 δ ≤ flLuckBound σ n1 δ := by
  have h1 : (0 : Rat) < n1 := by exact_mod_cast hn1
  have h2 : (n1 : Rat) ≤ n2 := by exact_mod_cast hn
  have hδ2 : 0 < δ ^ 2 := fl_sq_pos hδ
  have hden : (n1 : Rat) * δ ^ 2 ≤ (n2 : Rat) * δ ^ 2 :=
    Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hδ2)
  have h3 : (0 : Rat) < n2 := by exact_mod_cast (Nat.lt_of_lt_of_le hn1 hn)
  exact fl_div_le_div_left (fl_sq_nonneg σ) (Rat.mul_pos h1 hδ2)
    (Rat.mul_pos h3 hδ2) hden
#print axioms fl_luck_bound_anti_n

/-- The bound times n·δ² is constant: bound × n = σ²/δ², so the
    bound itself is exactly proportional to 1/n. -/
theorem fl_luck_bound_times {σ : Rat} {n : Nat} (hn : 0 < n) {δ : Rat} (hδ : δ ≠ 0) :
    flLuckBound σ n δ * ((n : Rat) * δ ^ 2) = σ ^ 2 := by
  have hnR : (n : Rat) ≠ 0 := fl_ne_of_pos (by exact_mod_cast hn)
  have hδ2 : δ ^ 2 ≠ 0 := fl_ne_of_pos (fl_sq_pos hδ)
  exact Rat.div_mul_cancel (fl_ne_zero_mul hnR hδ2)
#print axioms fl_luck_bound_times

/-- The variance of the sample mean (classical definition σ²/n). -/
def flMeanVar (σ : Rat) (n : Nat) : Rat := σ ^ 2 / (n : Rat)

/-- The standard error FALLS as 1/√n: its square σ²/n is
    antitone in n. -/
theorem fl_meanVar_anti_n {σ : Rat} {n1 n2 : Nat} (hn : n1 ≤ n2) (hn1 : 0 < n1) :
    flMeanVar σ n2 ≤ flMeanVar σ n1 := by
  have h1 : (0 : Rat) < n1 := by exact_mod_cast hn1
  have h2 : (n1 : Rat) ≤ n2 := by exact_mod_cast hn
  have h3 : (0 : Rat) < n2 := by exact_mod_cast (Nat.lt_of_lt_of_le hn1 hn)
  exact fl_div_le_div_left (fl_sq_nonneg σ) h1 h3 h2
#print axioms fl_meanVar_anti_n

/-- The squared standard error times n is constant σ². -/
theorem fl_meanVar_times {σ : Rat} {n : Nat} (hn : 0 < n) :
    flMeanVar σ n * (n : Rat) = σ ^ 2 := by
  exact Rat.div_mul_cancel (fl_ne_of_pos (by exact_mod_cast hn))
#print axioms fl_meanVar_times

/-! ## §2. Bias–variance: precision is not accuracy.
    Re-proved from the old project's §5 with `fl_` names. -/

/-- The difference of two sums of squared deviations telescopes
    into a length term minus a sum term. -/
theorem fl_sqDev_diff (m θ : Rat) (xs : List Rat) :
    flSqDev m xs - flSqDev θ xs
      = flLen xs * (m - θ) * (m + θ)
        - (flSum xs * (m - θ) + flSum xs * (m - θ)) := by
  induction xs with
  | nil =>
    show (0 : Rat) - 0
        = 0 * (m - θ) * (m + θ) - (0 * (m - θ) + 0 * (m - θ))
    rw [Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
  | cons x xs ih =>
    have h1 : flSqDev m (x :: xs) = (x - m) ^ 2 + flSqDev m xs := rfl
    have h2 : flSqDev θ (x :: xs) = (x - θ) ^ 2 + flSqDev θ xs := rfl
    have h3 : flLen (x :: xs) = 1 + flLen xs := rfl
    have h4 : flSum (x :: xs) = x + flSum xs := rfl
    have hd : (x - m) ^ 2 - (x - θ) ^ 2
        = (m - θ) * (m + θ) - ((m - θ) * x + (m - θ) * x) :=
      fl_sq_diff x m θ
    rw [h1, h2, h3, h4]
    grind
#print axioms fl_sqDev_diff

/-- The cross term vanishes: the sum of squares about the mean is
    the sum of squares about any centre minus n times the squared
    bias. -/
theorem fl_cross_cancel (θ : Rat) (xs : List Rat) (hL : flLen xs ≠ 0) :
    flSqDev (flMean xs) xs
      = flSqDev θ xs - flLen xs * (flMean xs - θ) ^ 2 := by
  have hd := fl_sqDev_diff (flMean xs) θ xs
  have hsum : flLen xs * flMean xs = flSum xs := by
    rw [flMean, Rat.mul_comm (flLen xs), Rat.div_mul_cancel hL]
  rw [← hsum] at hd
  have key : flLen xs * (flMean xs - θ) * (flMean xs + θ)
      - (flLen xs * flMean xs * (flMean xs - θ)
         + flLen xs * flMean xs * (flMean xs - θ))
      = -(flLen xs * (flMean xs - θ) ^ 2) := by
    grind
  rw [← fl_add_sub_self (flSqDev θ xs) (flSqDev (flMean xs) xs), hd, key]
  grind
#print axioms fl_cross_cancel

/-- BIAS–VARIANCE DECOMPOSITION: the mean squared error of the
    measurement about θ splits exactly into squared bias plus
    variance. The cross term vanishes because the deviations
    sum to zero. -/
theorem fl_bias_variance (xs : List Rat) (hL : flLen xs ≠ 0) (θ : Rat) :
    flSqDev θ xs / flLen xs
      = (flMean xs - θ) ^ 2 + flVar xs := by
  have hne : (flLen xs : Rat) ≠ 0 := hL
  have h1 : flVar xs * flLen xs
      = flSqDev θ xs - flLen xs * (flMean xs - θ) ^ 2 := by
    rw [fl_var_mul xs hL]
    exact fl_cross_cancel θ xs hL
  have h2 : flVar xs = (flSqDev θ xs - flLen xs * (flMean xs - θ) ^ 2)
      / flLen xs := by
    rw [← h1]
    exact (Rat.mul_div_cancel hne).symm
  have hB : flLen xs * (flMean xs - θ) ^ 2 / flLen xs
      = (flMean xs - θ) ^ 2 := by
    rw [Rat.mul_comm, Rat.mul_div_cancel hne]
  have h3 : (flSqDev θ xs - flLen xs * (flMean xs - θ) ^ 2) / flLen xs
      = flSqDev θ xs / flLen xs - (flMean xs - θ) ^ 2 := by
    rw [fl_sub_div, hB]
  rw [h2, h3, Rat.add_comm ((flMean xs - θ) ^ 2)
    (flSqDev θ xs / flLen xs - (flMean xs - θ) ^ 2),
    Rat.sub_add_cancel]
#print axioms fl_bias_variance

/-- If bias is zero, MSE is exactly the variance. -/
theorem fl_mse_eq_var_of_zero_bias (xs : List Rat) (hL : flLen xs ≠ 0)
    (θ : Rat) (hb : flMean xs = θ) :
    flSqDev θ xs / flLen xs = flVar xs := by
  have h := fl_bias_variance xs hL θ
  rw [hb] at h
  rw [Rat.sub_self] at h
  rw [fl_zero_sq] at h
  rw [Rat.zero_add] at h
  exact h
#print axioms fl_mse_eq_var_of_zero_bias

/-- When bias and variance are both zero, the error is zero. -/
theorem fl_zero_bias_zero_var (xs : List Rat) (hL : flLen xs ≠ 0) (θ : Rat)
    (hb : flMean xs = θ) (hv : flVar xs = 0) :
    flSqDev θ xs / flLen xs = 0 := by
  rw [fl_bias_variance xs hL θ, hb, Rat.sub_self, fl_zero_sq, Rat.zero_add, hv]
#print axioms fl_zero_bias_zero_var

/-- A singleton list has non-zero length. -/
theorem fl_len_singleton_ne_zero {a : Rat} : flLen [a] ≠ 0 := by
  have h : flLen [a] = 1 := by
    show 1 + flLen [] = 1
    rw [show flLen [] = 0 from rfl, Rat.add_zero]
  rw [h]
  exact (Rat.ne_of_lt (by decide : (0 : Rat) < 1)).symm
#print axioms fl_len_singleton_ne_zero

/-- The mean of a singleton is its element. -/
theorem fl_mean_singleton {a : Rat} : flMean [a] = a := by
  have h1 : flSum [a] = a := by
    show a + flSum [] = a
    rw [show flSum [] = 0 from rfl, Rat.add_zero]
  have h2 : flLen [a] = 1 := by
    show 1 + flLen [] = 1
    rw [show flLen [] = 0 from rfl, Rat.add_zero]
  rw [flMean, h1, h2]
  show a * (1 : Rat)⁻¹ = a
  rw [fl_inv_one, Rat.mul_one]
#print axioms fl_mean_singleton

/-- A singleton has zero variance. -/
theorem fl_var_singleton {a : Rat} : flVar [a] = 0 := by
  have h1 : flSqDev (flMean [a]) [a] = 0 := by
    rw [fl_mean_singleton]
    show (a - a) ^ 2 + flSqDev a [] = 0
    rw [show flSqDev a [] = 0 from rfl, Rat.add_zero, Rat.sub_self,
      fl_zero_sq]
  rw [flVar, h1]
  show (0 : Rat) * (flLen [a])⁻¹ = 0
  exact Rat.zero_mul _
#print axioms fl_var_singleton

/-! ## §3. THE LUCK HEADLINE (NEW in Round 6) and the honest limit.

    The random half: with n fresh held-out exams, the luck
    component of the measured mean is bounded — under the named
    premise `hInd` (the realized luck list obeys the independence
    scaling `(flMean e) ^ 2 * flLen e ≤ σ ^ 2`), either the
    squared mean luck is already below δ², or n is at most
    σ²/δ². So with n > σ²/δ² exams, the mean luck is below δ:
    repetition + stability provably bound the RANDOM part.

    The systematic half stays open: `fl_split_pin` separates
    the two components (random R, bounded; systematic S, named
    but unprovable), and `fl_split_pin_needs_hH` shows that
    without the systematic premise the mean can sit 100 away
    from L while the luck is exactly 0. Stability is precision,
    not accuracy: `fl_stable_wrong_r18b` (the R18b witness:
    nine exams, all 100, L = 0 — zero fluctuation, squared
    error 100²) and `fl_stable_wrong_general` /
    `fl_same_var_diff_accuracy` prove it. -/

/-- From a product bound to a division bound (helper). -/
theorem fl_le_div_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) :
    a ≤ b / c := by
  have h2 := fl_div_le_div_right hc h
  rwa [Rat.mul_div_cancel (fl_ne_of_pos hc)] at h2
#print axioms fl_le_div_of_mul_le

/-- THE LUCK HEADLINE: under the independence premise `hInd`,
    either the squared mean luck is already below δ², or the
    exam count n is at most σ²/δ². The contrapositive is the
    usable form: n > σ²/δ² forces the mean luck below δ. -/
theorem fl_luck_needs_exams {e : List Rat} {σ δ : Rat} (hδ : 0 < δ)
    (hInd : (flMean e) ^ 2 * flLen e ≤ σ ^ 2) :
    (flMean e) ^ 2 < δ ^ 2 ∨ (flLen e) ≤ σ ^ 2 / δ ^ 2 := by
  by_cases h1 : (flMean e) ^ 2 < δ ^ 2
  · exact Or.inl h1
  · right
    have hδ2 : 0 < δ ^ 2 := Rat.pow_pos hδ
    have hδ2ne : δ ^ 2 ≠ 0 := fl_ne_of_pos hδ2
    have hge : δ ^ 2 ≤ (flMean e) ^ 2 := fl_not_lt_mp h1
    have hmul : δ ^ 2 * flLen e ≤ σ ^ 2 := by
      have h2 : δ ^ 2 * flLen e ≤ (flMean e) ^ 2 * flLen e :=
        Rat.mul_le_mul_of_nonneg_right hge (fl_len_nonneg e)
      exact Rat.le_trans h2 hInd
    have h3 : flLen e * δ ^ 2 ≤ σ ^ 2 := by
      rw [Rat.mul_comm]; exact hmul
    have h4 : flLen e * δ ^ 2 / δ ^ 2 ≤ σ ^ 2 / δ ^ 2 :=
      fl_div_le_div_right hδ2 h3
    rwa [Rat.mul_div_cancel hδ2ne] at h4
#print axioms fl_luck_needs_exams

/-- THE LUCK HEADLINE, USABLE FORM: with more than σ²/δ² fresh
    exams, the squared mean luck is below δ² — the random part
    of the measured mean is small. -/
theorem fl_mean_luck_bound {e : List Rat} {σ δ : Rat} (hδ : 0 < δ)
    (hInd : (flMean e) ^ 2 * flLen e ≤ σ ^ 2)
    (hn : σ ^ 2 / δ ^ 2 < flLen e) :
    (flMean e) ^ 2 < δ ^ 2 := by
  rcases fl_luck_needs_exams hδ hInd with h | h
  · exact h
  · exact absurd h (Rat.not_le.mpr hn)
#print axioms fl_mean_luck_bound

/-- A squared bound is a two-sided bound: R² < δ² (with δ > 0)
    means −δ < R < δ. The bridge from the luck headline's
    squared form to the split pin's interval form. -/
theorem fl_sq_lt_imp_bounds {R δ : Rat} (hδ : 0 < δ) (h : R ^ 2 < δ ^ 2) :
    -δ < R ∧ R < δ := by
  constructor
  · apply Classical.byContradiction
    intro hcon
    have hle : R ≤ -δ := fl_not_lt_mp hcon
    have hR : δ ≤ -R := by grind
    have h2 : δ ^ 2 ≤ (-R) ^ 2 :=
      fl_pow_le_pow_of_le (Rat.le_of_lt hδ) hR
    rw [fl_sq_neg] at h2
    exact absurd h (fl_not_lt_mpr h2)
  · apply Classical.byContradiction
    intro hcon
    have hle : δ ≤ R := fl_not_lt_mp hcon
    have h2 : δ ^ 2 ≤ R ^ 2 :=
      fl_pow_le_pow_of_le (Rat.le_of_lt hδ) hle
    exact absurd h (fl_not_lt_mpr h2)
#print axioms fl_sq_lt_imp_bounds

/-- THE PIN SPLIT: the measured mean's error against L splits
    into a RANDOM part R (bounded in [−δ, δ] — supplied by the
    luck headline) and a SYSTEMATIC part S (named, unprovable):
    the error lies in [S − δ, S + δ]. The random half is closed
    by repetition; the systematic half is exactly hH, and it
    stays open (see `fl_split_pin_needs_hH`). -/
theorem fl_split_pin {e : List Rat} {L R S δ : Rat}
    (hSplit : flMean e - L = R + S) (hRlo : -δ ≤ R) (hRhi : R ≤ δ) :
    S - δ ≤ flMean e - L ∧ flMean e - L ≤ S + δ := by
  constructor <;> grind
#print axioms fl_split_pin

/-- THE PIN SPLIT NEEDS hH: without the systematic premise, the
    mean can sit 100 away from L while the luck is exactly 0.
    One exam scoring 100, true level 0: the deviation list is
    [0], its mean luck is 0, and the error is 100. Repetition
    cannot help here — there is no luck to average away. -/
theorem fl_split_pin_needs_hH :
    ∃ e : List Rat, ∃ L : Rat,
      flMean e - L = 100 ∧ flMean (e.map (fun x => x - flMean e)) = 0 := by
  refine ⟨[100], 0, ?_, ?_⟩
  · rw [fl_mean_singleton]
    show (100 : Rat) - 0 = 100
    grind
  · have hm : flMean [(100 : Rat)] = 100 := fl_mean_singleton
    have hmap : ([(100 : Rat)].map (fun x => x - flMean [100])) = [0] := by
      simp [hm] <;> grind
    rw [hmap]
    exact fl_mean_singleton
#print axioms fl_split_pin_needs_hH

/-- Sum over n copies of one score. -/
theorem flSum_replicate (c : Rat) : ∀ n : Nat,
    flSum (List.replicate n c) = (n : Rat) * c
  | 0 => by simp [flSum]
  | n + 1 => by
    have h1 : flSum (List.replicate (n + 1) c) = c + flSum (List.replicate n c) := by
      simp [flSum, List.replicate_succ]
    rw [h1, flSum_replicate c n]
    push_cast
    grind
#print axioms flSum_replicate

/-- Length of n copies of one score. -/
theorem flLen_replicate (c : Rat) : ∀ n : Nat,
    flLen (List.replicate n c) = (n : Rat)
  | 0 => by simp [flLen]
  | n + 1 => by
    have h1 : flLen (List.replicate (n + 1) c) = 1 + flLen (List.replicate n c) := by
      simp [flLen, List.replicate_succ]
    rw [h1, flLen_replicate c n]
    push_cast
    grind
#print axioms flLen_replicate

/-- Squared deviations of n copies of one score about that score: 0. -/
theorem flSqDev_replicate_const (c : Rat) : ∀ n : Nat,
    flSqDev c (List.replicate n c) = 0
  | 0 => by simp [flSqDev]
  | n + 1 => by
    have h1 : flSqDev c (List.replicate (n + 1) c) =
        (c - c) ^ 2 + flSqDev c (List.replicate n c) := by
      simp [flSqDev, List.replicate_succ]
    rw [h1, flSqDev_replicate_const c n, Rat.sub_self, fl_zero_sq, Rat.zero_add]
#print axioms flSqDev_replicate_const

/-- REFUTATION — THE R18b WITNESS HAS ZERO FLUCTUATION: nine
    exams, every score 100, true level 0. Variance is 0, the
    mean is 100, and the squared error against L is 100².
    Stability + high performance, with L = 0: stability does
    NOT imply hH, and "stable + high" does NOT prove pure L. -/
theorem fl_stable_wrong_r18b :
    ∃ e : List Rat, ∃ L : Rat,
      flVar e = 0 ∧ flMean e = 100 ∧ L = 0 ∧ (flMean e - L) ^ 2 = 100 ^ 2 := by
  have hmean : flMean (List.replicate 9 (100 : Rat)) = 100 := by
    show flSum (List.replicate 9 (100 : Rat)) / flLen (List.replicate 9 (100 : Rat)) = 100
    rw [flSum_replicate, flLen_replicate]
    rw [Rat.mul_comm,
      Rat.mul_div_cancel (show ((9 : Nat) : Rat) ≠ 0 by decide)]
  refine ⟨List.replicate 9 (100 : Rat), 0, ?_, ?_, ?_, ?_⟩
  · show flSqDev (flMean (List.replicate 9 (100 : Rat)))
        (List.replicate 9 (100 : Rat)) /
        flLen (List.replicate 9 (100 : Rat)) = 0
    rw [hmean, flSqDev_replicate_const]
    show (0 : Rat) * (flLen (List.replicate 9 (100 : Rat)))⁻¹ = 0
    exact Rat.zero_mul _
  · exact hmean
  · rfl
  · rw [hmean, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
#print axioms fl_stable_wrong_r18b

/-- REFUTATION — A MODEL CAN BE PERFECTLY STABLE AND PERFECTLY
    WRONG: variance 0, mean −b, squared error about 0 is b².
    Stability measures precision, not accuracy: bias b > 0
    remains. -/
theorem fl_stable_wrong_general {b : Rat} (_hb : 0 < b) :
    ∃ e : List Rat, flVar e = 0 ∧ flMean e = -b ∧
      flSqDev 0 e / flLen e = b ^ 2 := by
  refine ⟨[-b], ?_, ?_, ?_⟩
  · exact fl_var_singleton
  · exact fl_mean_singleton
  · have h1 : flSqDev 0 [-b] = b ^ 2 := by
      show (-b - 0) ^ 2 + flSqDev 0 [] = b ^ 2
      rw [show flSqDev 0 [] = 0 from rfl, Rat.add_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, fl_sq_neg]
    have h2 : flLen [-b] = 1 := by
      show 1 + flLen [] = 1
      rw [show flLen [] = 0 from rfl, Rat.add_zero]
    rw [h1, h2]
    show b ^ 2 * (1 : Rat)⁻¹ = b ^ 2
    rw [fl_inv_one, Rat.mul_one]
#print axioms fl_stable_wrong_general

/-- REFUTATION — TWO MODELS CAN SHARE THE SAME VARIANCE (same
    stability) AND DIFFER IN ACCURACY BY AN ARBITRARY BIAS. -/
theorem fl_same_var_diff_accuracy {b : Rat} (hb : 0 < b) :
    ∃ e f : List Rat, flVar e = flVar f ∧ flMean e ≠ flMean f ∧
      flSqDev 0 e / flLen e ≠ flSqDev 0 f / flLen f := by
  refine ⟨[-b], [0], ?_, ?_, ?_⟩
  · rw [fl_var_singleton, fl_var_singleton]
  · rw [fl_mean_singleton, fl_mean_singleton]
    intro hEq
    have h2 := congrArg (fun x : Rat => -x) hEq
    rw [Rat.neg_neg, Rat.neg_zero] at h2
    exact Rat.ne_of_lt hb h2.symm
  · have h1 : flSqDev 0 [-b] / flLen [-b] = b ^ 2 := by
      have hs : flSqDev 0 [-b] = b ^ 2 := by
        show (-b - 0) ^ 2 + flSqDev 0 [] = b ^ 2
        rw [show flSqDev 0 [] = 0 from rfl, Rat.add_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, fl_sq_neg]
      have hl : flLen [-b] = 1 := by
        show 1 + flLen [] = 1
        rw [show flLen [] = 0 from rfl, Rat.add_zero]
      rw [hs, hl]
      show b ^ 2 * (1 : Rat)⁻¹ = b ^ 2
      rw [fl_inv_one, Rat.mul_one]
    have h2 : flSqDev 0 [0] / flLen [0] = 0 := by
      have hs : flSqDev 0 [(0 : Rat)] = 0 := by
        show (0 - 0 : Rat) ^ 2 + flSqDev 0 [] = 0
        rw [show flSqDev 0 [] = 0 from rfl, Rat.add_zero, Rat.sub_self, fl_zero_sq]
      have hl : flLen [(0 : Rat)] = 1 := by
        show 1 + flLen [] = 1
        rw [show flLen [] = 0 from rfl, Rat.add_zero]
      rw [hs, hl]
      show (0 : Rat) * (1 : Rat)⁻¹ = 0
      exact Rat.zero_mul _
    rw [h1, h2]
    exact Rat.ne_of_gt (fl_sq_pos (Rat.ne_of_lt hb).symm)
#print axioms fl_same_var_diff_accuracy


/-! ## §4. ROUND 8 — THE ENGINE INTERFACE (R37n/R37o), AND WHAT THE
    MEASUREMENT MEANS.

    DECISION (proof blue, Round 8; recorded in
    `research/loop-log.md`): the POSITIVE unconditional interface
    — a Lean theorem discharging `hInd` from the engine's
    repeated-exam output alone — is IMPOSSIBLE, and it is proved
    impossible here, not merely not attempted. What is delivered
    instead is BOTH halves, stated exactly:
    (a) the CONDITIONAL interface `fl_engine_interface`: IF
    `hInd` holds for the engine's measured variance, THEN the
    luck headline `fl_mean_luck_bound` fires on the engine's
    own numbers (mean, variance, luck bound as
    `engine/held_out.py: repeated_exam_stats` /
    `measure_held_out_repeated` report them). The engine's
    reported luck bound IS `flLuckBound` at the measured σ
    (`fl_engine_luck_bound_eq`), and its squared standard
    error IS `flMeanVar` at the measured σ
    (`fl_engine_stdErrSq_eq`) — the arithmetic interface is
    exact; only `hInd` is extra.
    (b) the IMPOSSIBILITY side: `hInd` with σ² := measured
    variance is FALSE for a constant-100 scorer
    (`fl_engine_hInd_fails_constant`, red R37n re-proved in
    blue's own defs), the engine's luck bound reads 0 there
    (`fl_engine_luck_bound_zero_constant`, R37o), and — sharp
    — the reported luck bound does NOT determine `hInd`
    (`fl_luck_bound_does_not_discharge_hInd`): two exam lists
    with the SAME variance (0), the SAME length, and the SAME
    engine luck bound (0) have `hInd` holding for one and
    failing for the other. The engine's fresh seeds and
    per-exam schema-disjointness flags do not imply `hInd`
    either: `hInd` is a NUMERICAL condition on the realized
    list, checkable only from the numbers, and the engine does
    not check it (its `luck_bound` is computed from the
    variance unconditionally). Coordination note: the engine
    blue team owns the engine side of this interface
    (`held_out.py`); this section is the Lean side, and it
    does not claim the engine checks anything it does not.

    THE MEASUREMENT RESTATED (what the engine output means):
    the repeated-exam measurement is a VARIANCE measurement,
    not a luck measurement. `fl_engine_luck_bound_zero_iff`
    proves the engine's luck bound is 0 exactly when the
    measured variance is 0 (n ≥ 1, δ ≠ 0); a zero luck bound
    says the model never varied, nothing about how far its
    mean sits from any latent level. `fl_engine_hInd_div_form`
    states `hInd` in the form the engine's numbers invite:
    with σ² := measured variance, `hInd` is exactly
    "(squared mean) ≤ variance / n" — a mean bound, as red
    R36s proved of `hInd` itself. So "stable + high" rules
    out LUCK only in the conditional sense of (a); without
    `hInd` it rules out variation only. hH stays an explicit
    named premise (manager's binding decision); nothing here
    redefines L, and nothing here closes hH. -/

/-- flLen is the Nat length, cast. -/
theorem flLen_eq_length : ∀ xs : List Rat, flLen xs = (xs.length : Rat)
  | [] => by simp [flLen]
  | _ :: xs => by
    show 1 + flLen xs = ((xs.length + 1 : Nat) : Rat)
    rw [flLen_eq_length xs]
    push_cast
    grind
#print axioms flLen_eq_length

/-- Mean of n copies of one score is that score (n ≥ 1). -/
theorem fl_mean_replicate (c : Rat) {n : Nat} (hn : 1 ≤ n) :
    flMean (List.replicate n c) = c := by
  show flSum (List.replicate n c) / flLen (List.replicate n c) = c
  rw [flSum_replicate, flLen_replicate]
  have hnR : ((n : Nat) : Rat) ≠ 0 := by
    have : (0 : Rat) < n := by exact_mod_cast hn
    exact (Rat.ne_of_lt this).symm
  rw [Rat.mul_comm, Rat.mul_div_cancel hnR]
#print axioms fl_mean_replicate

/-- Variance of n copies of one score is 0 (n ≥ 1). -/
theorem fl_var_replicate (c : Rat) {n : Nat} (hn : 1 ≤ n) :
    flVar (List.replicate n c) = 0 := by
  show flSqDev (flMean (List.replicate n c)) (List.replicate n c) /
    flLen (List.replicate n c) = 0
  rw [fl_mean_replicate c hn, flSqDev_replicate_const]
  show (0 : Rat) * (flLen (List.replicate n c))⁻¹ = 0
  exact Rat.zero_mul _
#print axioms fl_var_replicate

/-- THE ENGINE'S LUCK BOUND, in Lean: the number
    `engine/held_out.py: repeated_exam_stats` reports as
    `luck_bound` — measured variance divided by (n · δ²). -/
def flEngineLuckBound (e : List Rat) (δ : Rat) : Rat :=
  flVar e / (flLen e * δ ^ 2)

/-- THE ENGINE'S STANDARD-ERROR SQUARED: variance / n. -/
def flEngineStdErrSq (e : List Rat) : Rat := flVar e / flLen e

/-- The engine's luck bound IS flLuckBound, when σ² is the
    measured variance: the engine's reported number is exactly
    the Lean function's value at the measured σ. -/
theorem fl_engine_luck_bound_eq (e : List Rat) (σ δ : Rat)
    (hσ : σ ^ 2 = flVar e) :
    flEngineLuckBound e δ = flLuckBound σ e.length δ := by
  show flVar e / (flLen e * δ ^ 2) = σ ^ 2 / ((e.length : Rat) * δ ^ 2)
  rw [flLen_eq_length, ← hσ]
#print axioms fl_engine_luck_bound_eq

/-- The engine's squared standard error IS flMeanVar at the
    measured σ. -/
theorem fl_engine_stdErrSq_eq (e : List Rat) (σ : Rat)
    (hσ : σ ^ 2 = flVar e) :
    flEngineStdErrSq e = flMeanVar σ e.length := by
  show flVar e / flLen e = σ ^ 2 / (e.length : Rat)
  rw [flLen_eq_length, ← hσ]
#print axioms fl_engine_stdErrSq_eq

/-- R37n, RE-PROVED IN BLUE'S OWN DEFS: for n ≥ 1 exams all
    scoring 100, hInd with σ² := measured variance (0) is
    FALSE. The luck headline never fires on the engine's own
    data for a constant high scorer — the very case ("stable
    + high") the fluctuation measurement exists to certify. -/
theorem fl_engine_hInd_fails_constant {n : Nat} (hn : 1 ≤ n) :
    ¬ ((flMean (List.replicate n (100 : Rat))) ^ 2 *
      flLen (List.replicate n (100 : Rat)) ≤ flVar (List.replicate n (100 : Rat))) := by
  rw [fl_mean_replicate 100 hn, flLen_replicate, fl_var_replicate 100 hn]
  have hnR : (1 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
  have hpos : (0 : Rat) < (100 : Rat) ^ 2 * (n : Rat) := by grind
  exact (Rat.not_le.mpr hpos)
#print axioms fl_engine_hInd_fails_constant

/-- R37o, RE-PROVED: the engine's luck bound reads 0 for the
    constant-100 scorer. -/
theorem fl_engine_luck_bound_zero_constant {n : Nat} (hn : 1 ≤ n) (δ : Rat) :
    flEngineLuckBound (List.replicate n (100 : Rat)) δ = 0 := by
  show flVar (List.replicate n (100 : Rat)) / _ = 0
  rw [fl_var_replicate 100 hn]
  show (0 : Rat) * _ = 0
  exact Rat.zero_mul _
#print axioms fl_engine_luck_bound_zero_constant

/-- THE LUCK BOUND IS ZERO EXACTLY WHEN THE VARIANCE IS ZERO
    (n ≥ 1, δ ≠ 0): a zero luck bound is a statement about
    variance, nothing else. -/
theorem fl_engine_luck_bound_zero_iff {e : List Rat} {δ : Rat}
    (hL : flLen e ≠ 0) (hδ : δ ≠ 0) :
    flEngineLuckBound e δ = 0 ↔ flVar e = 0 := by
  have hδ2 : δ ^ 2 ≠ 0 := (Rat.ne_of_lt (fl_sq_pos hδ)).symm
  have hden : flLen e * δ ^ 2 ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · exact hL h1
    · exact hδ2 h1
  constructor
  · intro h
    unfold flEngineLuckBound at h
    have h2 : flVar e * (flLen e * δ ^ 2)⁻¹ = 0 := h
    have h3 := Rat.mul_eq_zero.mp h2
    rcases h3 with h4 | h4
    · exact h4
    · exfalso
      have h5 : (flLen e * δ ^ 2)⁻¹ * (flLen e * δ ^ 2) = 1 :=
        Rat.inv_mul_cancel _ hden
      rw [h4, Rat.zero_mul] at h5
      exact (by decide : (1 : Rat) ≠ 0) h5.symm
  · intro h
    unfold flEngineLuckBound
    rw [h]
    show (0 : Rat) * _ = 0
    exact Rat.zero_mul _
#print axioms fl_engine_luck_bound_zero_iff

/-- hInd, in division form: with σ² := measured variance, hInd
    is exactly "squared mean ≤ variance / n". -/
theorem fl_engine_hInd_div_form {e : List Rat} (hL : 0 < flLen e) :
    ((flMean e) ^ 2 * flLen e ≤ flVar e) ↔
    (flMean e) ^ 2 ≤ flVar e / flLen e := by
  constructor
  · intro h
    have h2 : (flMean e) ^ 2 * flLen e / flLen e ≤ flVar e / flLen e := by
      show ((flMean e) ^ 2 * flLen e) * (flLen e)⁻¹ ≤ flVar e * (flLen e)⁻¹
      exact Rat.mul_le_mul_of_nonneg_right h
        (Rat.le_of_lt (Rat.inv_pos.mpr hL))
    rwa [Rat.mul_div_cancel (Rat.ne_of_lt hL).symm] at h2
  · intro h
    have h2 : (flMean e) ^ 2 * flLen e ≤ flVar e / flLen e * flLen e := by
      exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hL)
    rwa [Rat.div_mul_cancel (Rat.ne_of_lt hL).symm] at h2
#print axioms fl_engine_hInd_div_form

/-- SHARP: the reported luck bound does NOT determine hInd.
    Two exam lists with the SAME variance (0), the SAME
    length, and the SAME engine luck bound (0) — hInd holds
    for one and fails for the other. The luck bound carries
    no information about hInd beyond the variance it already
    reports. -/
theorem fl_luck_bound_does_not_discharge_hInd (δ : Rat) :
    ∃ e₁ e₂ : List Rat,
      flVar e₁ = flVar e₂ ∧ flLen e₁ = flLen e₂ ∧
      flEngineLuckBound e₁ δ = flEngineLuckBound e₂ δ ∧
      (flMean e₁) ^ 2 * flLen e₁ ≤ flVar e₁ ∧
      ¬ ((flMean e₂) ^ 2 * flLen e₂ ≤ flVar e₂) := by
  refine ⟨List.replicate 2 (0 : Rat), List.replicate 2 (100 : Rat),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [fl_var_replicate 0 (by decide : 1 ≤ 2),
      fl_var_replicate 100 (by decide : 1 ≤ 2)]
  · rw [flLen_replicate, flLen_replicate]
  · show flEngineLuckBound (List.replicate 2 (0 : Rat)) δ =
      flEngineLuckBound (List.replicate 2 (100 : Rat)) δ
    unfold flEngineLuckBound
    rw [fl_var_replicate 0 (by decide : 1 ≤ 2),
      fl_var_replicate 100 (by decide : 1 ≤ 2), flLen_replicate,
      flLen_replicate]
  · rw [fl_mean_replicate 0 (by decide : 1 ≤ 2), flLen_replicate,
      fl_var_replicate 0 (by decide : 1 ≤ 2)]
    grind
  · exact fl_engine_hInd_fails_constant (by decide : 1 ≤ 2)
#print axioms fl_luck_bound_does_not_discharge_hInd

/-- THE CONDITIONAL INTERFACE: IF hInd holds for the engine's
    measured variance, THEN the luck headline fires on the
    engine's own numbers — mean, variance, luck bound as the
    engine reports them. hInd is an extra numerical premise
    the engine does not check; this theorem states exactly
    what the engine output buys when it is supplied. -/
theorem fl_engine_interface {e : List Rat} {σ δ : Rat} (hδ : 0 < δ)
    (hσ : σ ^ 2 = flVar e)
    (hInd : (flMean e) ^ 2 * flLen e ≤ flVar e)
    (hn : flVar e / δ ^ 2 < flLen e) :
    (flMean e) ^ 2 < δ ^ 2 := by
  apply fl_mean_luck_bound hδ
  · rw [hσ]; exact hInd
  · have hn' : σ ^ 2 / δ ^ 2 < flLen e := by rw [hσ]; exact hn
    exact hn'
#print axioms fl_engine_interface

end FL
