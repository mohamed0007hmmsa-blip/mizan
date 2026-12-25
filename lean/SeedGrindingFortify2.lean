/-
  SeedGrindingFortify2.lean — fortification of the empirical-only segment
  `crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs`
  (K6d seed-grinding audit harness), modelling the governing laws:
  confirmation-seed derivation range/disjointness/distinctness,
  candidate accounting (200 locks × 20 seeds), best-of-n dose-response
  monotonicity, median/false-fire statistics, and the grinding bound.

  Honest scope: the FNV-1a + splitmix fingerprint is abstracted to an
  arbitrary function into Nat; its concrete distinctness on the 200
  trailing-space descriptors is measured by the Rust test, not proven
  here (refuted below: no fingerprint into a finite range is injective
  in general, and distinct fingerprints do NOT give disjoint seed
  blocks). This does NOT prove the compiled Rust equals the model.
-/

namespace SeedGrindingFortify2

/-- `CONFIRMATION_SEED_BASE = 1 << 32`. -/
def seedBase : Nat := 2 ^ 32

/-- Mirror of `confirmation_seed`: base + wrapping u32 add of the
    fingerprint's low 32 bits and the counter. -/
def confirmationSeed (fingerprint counter : Nat) : Nat :=
  seedBase + (fingerprint % 2 ^ 32 + counter % 2 ^ 32) % 2 ^ 32

/-- Every confirmation seed lies in [2^32, 2^33)
    (`assert!(*s >= CONFIRMATION_SEED_BASE && *s < (1u64 << 33))`). -/
theorem confirmationSeed_range (fp c : Nat) :
    seedBase ≤ confirmationSeed fp c ∧ confirmationSeed fp c < 2 ^ 33 := by
  unfold confirmationSeed seedBase
  have h : (fp % 2 ^ 32 + c % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 :=
    Nat.mod_lt _ (by decide : (0 : Nat) < 2 ^ 32)
  have h33 : (2 : Nat) ^ 33 = 2 ^ 32 + 2 ^ 32 := by decide
  constructor <;> omega

/-- Confirmation seeds are disjoint from the discovery seeds
    {1, 2, 3, 1000} — indeed from every seed below 2^32. -/
theorem confirmationSeed_not_discovery (fp c : Nat) :
    confirmationSeed fp c ∉ [1, 2, 3, 1000] := by
  have h := (confirmationSeed_range fp c).1
  unfold seedBase at h
  intro hmem
  simp only [List.mem_cons, List.mem_singleton] at hmem
  have hval : (2 : Nat) ^ 32 = 4294967296 := by decide
  rcases hmem with h1 | h1 | h1 | h1 | h1
  · omega
  · omega
  · omega
  · omega
  · exact absurd h1 List.not_mem_nil

/-- Distinct counters within the budget give distinct seeds for a
    fixed fingerprint (the 20 seeds of one lock are pairwise
    distinct), even across the u32 wrap: adding distinct residues
    mod 2^32 is injective. -/
theorem confirmationSeed_inj_counter (fp : Nat) {c₁ c₂ : Nat}
    (h1 : c₁ < 2 ^ 32) (h2 : c₂ < 2 ^ 32)
    (h : confirmationSeed fp c₁ = confirmationSeed fp c₂) :
    c₁ = c₂ := by
  unfold confirmationSeed at h
  have hmod : (fp % 2 ^ 32 + c₁) % 2 ^ 32 =
      (fp % 2 ^ 32 + c₂) % 2 ^ 32 := by
    have hc1 : c₁ % 2 ^ 32 = c₁ := Nat.mod_eq_of_lt h1
    have hc2 : c₂ % 2 ^ 32 = c₂ := Nat.mod_eq_of_lt h2
    rw [hc1, hc2] at h
    omega
  -- cancel the common addend modulo 2^32
  have key : ∀ a x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 →
      (a + x) % 2 ^ 32 = (a + y) % 2 ^ 32 → x = y := by
    intro a x y hx hy hm
    have hdiv : (a + x) / 2 ^ 32 = (a + y) / 2 ^ 32 ∨
        (a + x) / 2 ^ 32 + 1 = (a + y) / 2 ^ 32 ∨
        (a + y) / 2 ^ 32 + 1 = (a + x) / 2 ^ 32 := by omega
    have e1 := Nat.div_add_mod (a + x) (2 ^ 32)
    have e2 := Nat.div_add_mod (a + y) (2 ^ 32)
    omega
  exact key _ _ _ h1 h2 hmod

/-- Refutation: distinct fingerprints do NOT give disjoint seed
    blocks. Fingerprints differing by 1 share 19 of their 20
    confirmation seeds. The Rust test asserts distinct fingerprints
    and per-lock distinct seeds — not cross-lock disjointness, and
    any grinding analysis assuming disjoint blocks would be wrong. -/
theorem distinct_fingerprints_overlap :
    confirmationSeed 0 1 = confirmationSeed 1 0 ∧ (0 : Nat) ≠ 1 := by
  decide

/-- Refutation: only the low 32 bits of the fingerprint matter —
    fingerprints differing by 2^32 derive identical seed blocks. -/
theorem fingerprint_high_bits_ignored (c : Nat) :
    confirmationSeed (2 ^ 32) c = confirmationSeed 0 c := by
  unfold confirmationSeed
  simp

/-- Candidate accounting: 200 candidates × 20 budget = 4000 seed
    slots; issued + failed = slots per block and in total. -/
theorem seed_slots_accounting : 200 * 20 = 4000 := rfl

theorem issued_plus_failed (issued failed budget : Nat)
    (h : issued ≤ budget) (hf : failed = budget - issued) :
    issued + failed = budget := by omega

/-- Trailing-space descriptors are pairwise distinct strings (length
    distinguishes them) while semantically identical — the grinding
    surface. Modelled by length: descriptor i has length base + i. -/
theorem trailing_space_lengths_distinct {base i j : Nat} (h : i ≠ j) :
    base + i ≠ base + j := by omega

/-- Refutation: no fingerprint into u64 is injective over all
    descriptors (pigeonhole) — distinctness on the 200 candidates is
    a measured fact about those inputs, never a theorem about the
    hash. Modelled finitely: 3 descriptors into 2 fingerprint values
    must collide. -/
theorem fingerprint_not_injective :
    ∀ f : Nat → Nat, (∀ n, f n < 2) →
    ∃ a b, a < 3 ∧ b < 3 ∧ a ≠ b ∧ f a = f b := by
  intro f hf
  by_cases h01 : f 0 = f 1
  · exact ⟨0, 1, by omega, by omega, by omega, h01⟩
  · by_cases h02 : f 0 = f 2
    · exact ⟨0, 2, by omega, by omega, by omega, h02⟩
    · exact ⟨1, 2, by omega, by omega, by omega, by
        have h0 := hf 0
        have h1 := hf 1
        have h2 := hf 2
        omega⟩

/-! ## Best-of-n grinding statistics -/

/-- Best (maximum) of the first n block means, scores abstracted to
    Nat (per-mille). Dose-response: best-of-n is monotone in n —
    grinding more candidates never hurts the adversary. -/
def bestOf : List Nat → Nat
  | [] => 0
  | x :: xs => max x (bestOf xs)

theorem bestOf_take_mono (l : List Nat) {m n : Nat} (h : m ≤ n) :
    bestOf (l.take m) ≤ bestOf (l.take n) := by
  induction l generalizing m n with
  | nil => simp [bestOf]
  | cons x xs ih =>
    cases m with
    | zero => simp [bestOf]
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        simp only [List.take_succ_cons]
        unfold bestOf
        have := ih (m := m) (n := n) (by omega)
        omega

theorem bestOf_bounds (l : List Nat) {x : Nat} (h : x ∈ l) :
    x ≤ bestOf l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    unfold bestOf
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- The grinding gain is bounded by the score range: best minus any
    single honest draw cannot exceed max − min of the block means.
    No candidate count manufactures bias beyond the spread that
    already exists. -/
theorem grinding_gain_bounded (l : List Nat) {honest : Nat}
    (h : honest ∈ l) (lo : Nat) (hlo : ∀ x ∈ l, lo ≤ x) :
    bestOf l - honest ≤ bestOf l - lo := by
  have h1 := bestOf_bounds l h
  have h2 := hlo honest h
  omega

/-- Refutation: best-of-200 ≥ median is guaranteed by construction,
    so "best beats median" alone is no evidence of material bias —
    the audit's 0.05 threshold and shuffled-label controls exist
    precisely because the raw gap is always non-negative. Modelled:
    best ≥ every element, in particular any median element. -/
theorem best_ge_median_element (l : List Nat) {med : Nat}
    (h : med ∈ l) : med ≤ bestOf l := bestOf_bounds l h

/-- False-fire accounting: the count of blocks at or above a
    threshold plus the count below is the total; the honest-lock
    false-fire rate is a count, never a free parameter. -/
theorem threshold_partition (l : List Nat) (t : Nat) :
    (l.filter (fun x => t ≤ x)).length +
    (l.filter (fun x => !(t ≤ x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : t ≤ x
    · simp [hx]; omega
    · simp [hx]; omega

/-- Median of a sorted list (odd/even as in the Rust `median_sorted`,
    scaled ×2 to stay exact): the doubled median lies between the
    two middle elements. -/
def median2 (sorted : List Nat) : Nat :=
  let n := sorted.length
  if n % 2 = 1 then 2 * sorted.getD (n / 2) 0
  else sorted.getD (n / 2 - 1) 0 + sorted.getD (n / 2) 0

theorem median2_singleton (x : Nat) : median2 [x] = 2 * x := by
  unfold median2; simp

theorem median2_pair (a b : Nat) : median2 [a, b] = a + b := by
  unfold median2; simp

/-- Refutation: the median is not the mean — a concentrated batch
    with one outlier has median at the concentration point while the
    mean is dragged; reporting either alone misstates the other. -/
theorem median_not_mean :
    median2 [0, 0, 100] = 0 ∧ ([0, 0, 100] : List Nat).sum / 3 = 33 := by
  decide

/-- Mean bounds: the block mean (scaled) lies between min and max —
    the position-rule fraction proxy is a mean of per-task fractions
    in [0,1], so block means inherit the bound. -/
theorem sum_le_length_mul_max (l : List Nat) (M : Nat)
    (h : ∀ x ∈ l, x ≤ M) : l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have : (xs.length + 1) * M = xs.length * M + M := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem sum_ge_length_mul_min (l : List Nat) (m : Nat)
    (h : ∀ x ∈ l, m ≤ x) : l.length * m ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have : (xs.length + 1) * m = xs.length * m + m := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

end SeedGrindingFortify2

#print axioms SeedGrindingFortify2.confirmationSeed_range
#print axioms SeedGrindingFortify2.confirmationSeed_not_discovery
#print axioms SeedGrindingFortify2.confirmationSeed_inj_counter
#print axioms SeedGrindingFortify2.distinct_fingerprints_overlap
#print axioms SeedGrindingFortify2.fingerprint_high_bits_ignored
#print axioms SeedGrindingFortify2.seed_slots_accounting
#print axioms SeedGrindingFortify2.issued_plus_failed
#print axioms SeedGrindingFortify2.trailing_space_lengths_distinct
#print axioms SeedGrindingFortify2.fingerprint_not_injective
#print axioms SeedGrindingFortify2.bestOf_take_mono
#print axioms SeedGrindingFortify2.bestOf_bounds
#print axioms SeedGrindingFortify2.grinding_gain_bounded
#print axioms SeedGrindingFortify2.best_ge_median_element
#print axioms SeedGrindingFortify2.threshold_partition
#print axioms SeedGrindingFortify2.median2_singleton
#print axioms SeedGrindingFortify2.median2_pair
#print axioms SeedGrindingFortify2.median_not_mean
#print axioms SeedGrindingFortify2.sum_le_length_mul_max
#print axioms SeedGrindingFortify2.sum_ge_length_mul_min
