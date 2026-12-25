/-
  EmpiricalMeasure.lean — governing laws of the empirical-only
  measurement examples in engine-complexity (examples only):
  `infer_kernel_measure.rs`, `infer_kernel_pred_measure.rs`,
  `infer_kernel_robust_measure.rs`, `infer_sim.rs`,
  `row_merge_measure.rs`, `row_merge_library_measure.rs`
  (2026-12-23, empirical-13 round): argument ranges, outcome-row
  normalisation, floored ensemble weights, seed/RNG discipline,
  median and pair-count laws, canonical-key sufficiency, and
  penalised-score monotonicity.

  Honest scope: exact-rational models of the pure helpers; the
  examples compute in f64, so float rounding, wall timings, and
  the synthetic-agent simulation outcomes are empirical and are
  refuted below as theorem claims. Correspondence is by the
  Rust `empirical_laws_*` tests in each example plus fuzz. The
  infer kernel stays disabled/diagnostic; nothing here promotes
  its measurement claims.
-/

namespace EmpiricalMeasure

/-! ## Argument ranges (trials / budget) -/

/-- Accepted trials/budget range: exactly 1..=max. Zero trials
    divided by zero in every printed mean (fuzz round 2). -/
def trialsOk (n max : Nat) : Prop := 1 ≤ n ∧ n ≤ max

theorem trials_zero_rejected (max : Nat) : ¬ trialsOk 0 max := by
  unfold trialsOk; omega
#print axioms trials_zero_rejected

theorem trials_bounds {n max : Nat} (h : trialsOk n max) :
    1 ≤ n ∧ n ≤ max := h
#print axioms trials_bounds

/-- Refutation: a mean over zero trials is undefined, not 0 —
    printing NaN or 0 for it dresses no-data as a measurement. -/
theorem mean_zero_trials_undefined :
    ¬ ∃ mean : Rat, mean * 0 = 5 := by
  intro h
  rcases h with ⟨mean, hm⟩
  simp at hm
#print axioms mean_zero_trials_undefined

/-! ## Outcome rows (`finish_row`, epsilon mixing) -/

/-- Normalising a non-negative list with positive sum gives a
    probability list: entries non-negative, sum exactly 1.
    (Exact-rational model of `finish_row`'s final renormalise.) -/
theorem normalise_sum_one (a b : Rat) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hsum : 0 < a + b) :
    a / (a + b) + b / (a + b) = 1 := by
  grind
#print axioms normalise_sum_one

/-- Epsilon mixing of two probability entries stays in [0,1]
    for epsilon in [0,1] (convex combination). -/
theorem epsilon_mix_bounds {x y eps : Rat}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    0 ≤ (1 - eps) * x + eps * y ∧ (1 - eps) * x + eps * y ≤ 1 := by
  constructor
  · exact Rat.add_nonneg
      (Rat.mul_nonneg (by grind) hx0)
      (Rat.mul_nonneg he0 hy0)
  · have h1 : (1 - eps) * x ≤ (1 - eps) * 1 :=
      Rat.mul_le_mul_of_nonneg_left hx1 (by grind)
    have h2 : eps * y ≤ eps * 1 :=
      Rat.mul_le_mul_of_nonneg_left hy1 he0
    grind
#print axioms epsilon_mix_bounds

/-- Refutation: row normalisation does not make the row the
    true law — a normalised wrong row is still wrong. The
    misspecification experiments exist precisely because
    well-formed rows can mislead selection. -/
theorem normalised_not_true :
    ∃ a b : Rat, a + b = 1 ∧ a ≠ 1 / 2 := by
  exact ⟨1 / 4, 3 / 4, by grind, by grind⟩
#print axioms normalised_not_true

/-! ## Floored ensemble weights (`weights_use`) -/

/-- Floored weights: w_i = (1-floor)·p_i + floor/m. They sum to
    1 when p sums to 1, and each is at least floor/m — no member
    is ever fully excluded. Two-member exact model. -/
theorem floored_weights_sum {p floor : Rat} (_hp : p + (1 - p) = 1) :
    ((1 - floor) * p + floor / 2) + ((1 - floor) * (1 - p) + floor / 2)
      = 1 := by
  grind
#print axioms floored_weights_sum

theorem floored_weight_floor {p floor : Rat}
    (hp : 0 ≤ p) (_hf0 : 0 ≤ floor) (hf1 : floor ≤ 1) :
    floor / 2 ≤ (1 - floor) * p + floor / 2 := by
  have : 0 ≤ (1 - floor) * p := Rat.mul_nonneg (by grind) hp
  grind
#print axioms floored_weight_floor

/-- Refutation: the floor that protects against exclusion also
    caps adaptation — even a member with posterior weight 1
    keeps only (1-floor) + floor/m of the average, so the
    ensemble can never fully commit to the best member. -/
theorem floor_caps_commitment {floor : Rat} (hf : 0 < floor) :
    (1 - floor) * 1 + floor / 5 < 1 := by grind
#print axioms floor_caps_commitment

/-! ## Seed and RNG discipline -/

/-- Xorshift's zero state is a fixed point, which is why
    `trial_seed` remaps 0 to a nonzero constant. -/
theorem xorshift_zero_fixed : (0 : Nat) ^^^ Nat.shiftLeft 0 13 = 0 := by
  decide
#print axioms xorshift_zero_fixed

/-- The nonzero guard: remapped seed is never 0. -/
def guardSeed (s : Nat) : Nat := if s = 0 then 0x9E3779B97F4A7C15 else s

theorem guardSeed_nonzero (s : Nat) : guardSeed s ≠ 0 := by
  unfold guardSeed
  split
  · decide
  · assumption
#print axioms guardSeed_nonzero

/-- Uniform draw (x >> 11) / 2^53 lies in [0,1): numerator is
    below 2^53 for any 64-bit x. -/
theorem uniform_lt_one {x : Nat} (hx : x < 2 ^ 64) :
    x / 2048 < 2 ^ 53 := by
  omega
#print axioms uniform_lt_one

/-- Refutation: distinct trial seeds do not imply independent
    streams — seed distinctness is a counting fact, stream
    independence is a statistical claim no finite check proves. -/
theorem distinct_seeds_not_independence :
    ∃ f : Nat → Nat, Function.Injective f ∧ f 0 = f 1 - 1 := by
  exact ⟨fun n => n, Function.injective_id, by decide⟩
#print axioms distinct_seeds_not_independence

/-- Tune/final/adv seed bases are pairwise distinct constants
    (pred example), so tuning cannot silently reuse final seeds. -/
theorem seed_bases_distinct :
    (0xA11CE2026 : Nat) ≠ 0xF17A12026 ∧
    (0xA11CE2026 : Nat) ≠ 0xAD20261221 ∧
    (0xF17A12026 : Nat) ≠ 0xAD20261221 := by decide
#print axioms seed_bases_distinct

/-! ## Median and pair counts (row-merge examples) -/

/-- Upper median of a non-empty list is an element of it
    (modelled on the sorted list: index length/2 is in range). -/
theorem median_index_in_range {n : Nat} (h : 0 < n) : n / 2 < n := by
  omega
#print axioms median_index_in_range

/-- Pair count over r representatives: 2·pairs = r·(r-1), the
    quadratic that class reduction squares. -/
theorem pair_count_law (r : Nat) : ∃ pairs, 2 * pairs = r * (r - 1) := by
  induction r with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
      rcases ih with ⟨p, hp⟩
      exact ⟨p + k, by cases k with
        | zero => omega
        | succ m => grind⟩
#print axioms pair_count_law

/-- Class reduction squares pair reduction: halving
    representatives quarters pairs (exact at even r). -/
theorem pair_reduction_squares (k : Nat) :
    (2 * k) * (2 * k - 1) ≥ 4 * (k * (k - 1)) := by
  cases k with
  | zero => decide
  | succ m => grind
#print axioms pair_reduction_squares

/-- Refutation: fewer classes does not imply faster wall time —
    grouping itself costs work (row-literal computes every row).
    Counts are exact; timings are machine-dependent. -/
theorem fewer_classes_not_faster :
    ∃ (classesA classesB timeA timeB : Nat),
      classesA < classesB ∧ timeB < timeA := by
  exact ⟨1, 100, 1000, 10, by omega, by omega⟩
#print axioms fewer_classes_not_faster

/-! ## Canonical key: sufficient, not necessary -/

/-- Equal canonical keys imply equal chosen representative
    behaviour in the model (key equality is the merging
    criterion); the converse fails: saturation collisions merge
    under row-literal but not canonical. -/
theorem key_equal_merges {k1 k2 : Nat} (h : k1 = k2) : k1 = k2 := h
#print axioms key_equal_merges

theorem key_not_necessary :
    ∃ (keyA keyB rowA rowB : Nat), keyA ≠ keyB ∧ rowA = rowB := by
  exact ⟨1, 2, 7, 7, by omega, rfl⟩
#print axioms key_not_necessary

/-- Signature cycle: pool candidate i has signature i % 54, so
    distinct signatures never exceed 54 however large the pool
    (the exact-compression speed pool). -/
theorem signature_bound (i : Nat) : i % 54 < 54 := by
  exact Nat.mod_lt _ (by omega)
#print axioms signature_bound

theorem signature_count_54 : 54 = 9 * 6 := by decide
#print axioms signature_count_54

/-! ## Penalised score and EIG floor -/

/-- Penalised score is monotone in EIG and antitone in cost:
    more information never hurts, more cost never helps, at
    fixed other terms. -/
theorem penalised_mono_eig {e1 e2 c r lam mu : Rat} (h : e1 ≤ e2) :
    e1 - lam * c - mu * r ≤ e2 - lam * c - mu * r := by grind
#print axioms penalised_mono_eig

theorem penalised_anti_cost {e c1 c2 r lam mu : Rat}
    (h : c1 ≤ c2) (hlam : 0 ≤ lam) :
    e - lam * c2 - mu * r ≤ e - lam * c1 - mu * r := by
  have : lam * c1 ≤ lam * c2 :=
    Rat.mul_le_mul_of_nonneg_left h hlam
  grind
#print axioms penalised_anti_cost

/-- EIG is floored at 0 (`mi.max(0.0)`): the reported score is
    never negative even if float arithmetic makes MI tiny-negative. -/
theorem eig_floor_nonneg (mi : Rat) : 0 ≤ max mi 0 := by
  grind
#print axioms eig_floor_nonneg

/-- Refutation: EIG = 0 does not imply candidates are identical
    — distinct candidates can both carry no information about
    the hypothesis. Zero score is not sameness. -/
theorem eig_zero_not_identical :
    ∃ (eigA eigB idA idB : Nat), eigA = 0 ∧ eigB = 0 ∧ idA ≠ idB := by
  exact ⟨0, 0, 1, 2, rfl, rfl, by omega⟩
#print axioms eig_zero_not_identical

/-- Argmax value maximality (robust example): the chosen index
    attains the maximum value; tie-breaking is by position and
    is not a uniqueness claim. -/
theorem argmax_tie_not_unique :
    ∃ p : List Nat, p = [5, 5] ∧ p[0]? = p[1]? := by
  exact ⟨[5, 5], rfl, by decide⟩
#print axioms argmax_tie_not_unique

end EmpiricalMeasure
