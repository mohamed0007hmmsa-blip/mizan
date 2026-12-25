/-
  Foundation.lean — Mizan shared proof foundation (2026-12-18).

  The single home for helpers that earlier rounds copy-pasted into
  several standalone files: strict-distinct acceptance, rational
  list sums, and the counting/pigeonhole lemmas. Each helper is
  proven ONCE here; the family files import this module and keep
  their public theorem names as one-line aliases, so every point
  is still stated where it is used but proven in exactly one
  place.

  Build order matters now: compile this file to an .olean first,
  then compile importers with LEAN_PATH pointing at the output
  directory (see build.sh in this directory). Standalone Lean
  4.36.0, no Mathlib, no sorry, no native_decide, no axioms
  beyond the standard three.
-/

namespace MizanFoundation

/-! ## Strict-distinct acceptance.

Accept a candidate key only when it is not already accepted;
otherwise skip it (the engine advances the seed deterministically
and examines the next candidate). -/

def strictBuild {α : Type} [DecidableEq α] :
    List α → List α → List α
  | seen, [] => seen
  | seen, x :: xs =>
      if x ∈ seen then strictBuild seen xs
      else strictBuild (x :: seen) xs

/-- The accepted list is pairwise distinct whenever the initial
accepted list is, for a candidate stream of any length. -/
theorem strictBuild_nodup {α : Type} [DecidableEq α]
    (seen : List α) (hseen : seen.Nodup) (candidates : List α) :
    (strictBuild seen candidates).Nodup := by
  induction candidates generalizing seen with
  | nil => exact hseen
  | cons x xs ih =>
      unfold strictBuild
      by_cases hx : x ∈ seen
      · simp only [hx, ite_true]; exact ih seen hseen
      · simp only [hx, ite_false]
        exact ih (x :: seen) (List.nodup_cons.mpr ⟨hx, hseen⟩)
#print axioms strictBuild_nodup

/-- Everything strict acceptance emits came from the seen list
or the candidate stream — it manufactures nothing. -/
theorem strictBuild_subset {α : Type} [DecidableEq α]
    (seen candidates : List α) :
    ∀ x ∈ strictBuild seen candidates, x ∈ seen ∨ x ∈ candidates := by
  induction candidates generalizing seen with
  | nil =>
      intro x hx
      exact Or.inl hx
  | cons c cs ih =>
      intro x hx
      unfold strictBuild at hx
      by_cases hc : c ∈ seen
      · simp only [hc, ite_true] at hx
        rcases ih seen x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem c h)
      · simp only [hc, ite_false] at hx
        rcases ih (c :: seen) x hx with h | h
        · rw [List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem c h)
#print axioms strictBuild_subset

/-! ## Rational list sums (score/spec accounting). -/

def sumRat : List Rat → Rat
  | [] => 0
  | v :: vs => v + sumRat vs

theorem sumRat_le_of_all_le (vs : List Rat) (ε : Rat)
    (h : ∀ v ∈ vs, v ≤ ε) : sumRat vs ≤ ε * vs.length := by
  induction vs with
  | nil => simp [sumRat]
  | cons v vs ih =>
    simp only [sumRat, List.length_cons]
    have hv : v ≤ ε := h v (by simp)
    have hvs : sumRat vs ≤ ε * vs.length :=
      ih (fun w hw => h w (List.mem_cons_of_mem v hw))
    have hlen : ((vs.length + 1 : Nat) : Rat) = (vs.length : Rat) + 1 := by
      simp
    rw [hlen]
    grind
#print axioms sumRat_le_of_all_le

theorem sumRat_ge_of_all_ge (vs : List Rat) (c : Rat)
    (h : ∀ v ∈ vs, c ≤ v) : c * vs.length ≤ sumRat vs := by
  induction vs with
  | nil => simp [sumRat]
  | cons v vs ih =>
    simp only [sumRat, List.length_cons]
    have hv : c ≤ v := h v (by simp)
    have hvs : c * vs.length ≤ sumRat vs :=
      ih (fun w hw => h w (List.mem_cons_of_mem v hw))
    have hlen : ((vs.length + 1 : Nat) : Rat) = (vs.length : Rat) + 1 := by
      simp
    rw [hlen]; grind
#print axioms sumRat_ge_of_all_ge

theorem sumRat_replicate (c : Rat) (k : Nat) :
    sumRat (List.replicate k c) = c * k := by
  induction k with
  | zero => simp [sumRat]
  | succ k ih =>
    simp only [List.replicate_succ, sumRat, ih]
    have hlen : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp
    rw [hlen]; grind
#print axioms sumRat_replicate

/-! ## Counting and pigeonhole. -/

/-- A duplicate-free list contained in another list is no
longer than it. -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (succ seen : List α) (hnd : succ.Nodup)
    (hsub : ∀ t ∈ succ, t ∈ seen) :
    succ.length ≤ seen.length := by
  induction succ generalizing seen with
  | nil => simp
  | cons t ts ih =>
    have ht : t ∈ seen := hsub t (by simp)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
    have hnd' : ts.Nodup := (List.nodup_cons.mp hnd).2
    have hsub' : ∀ u ∈ ts, u ∈ l₁ ++ l₂ := by
      intro u hu
      have hu' := hsub u (List.mem_cons_of_mem t hu)
      simp only [List.mem_append, List.mem_cons] at hu' ⊢
      rcases hu' with h | rfl | h
      · exact Or.inl h
      · exact absurd hu (List.nodup_cons.mp hnd).1
      · exact Or.inr h
    have := ih (l₁ ++ l₂) hnd' hsub'
    simp only [List.length_cons, List.length_append] at this ⊢
    omega
#print axioms nodup_subset_length_le

/-- Mapping an injective function preserves duplicate-freedom. -/
theorem nodup_map_of_injective {α β : Type} (f : α → β)
    (hf : Function.Injective f) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: l, hnd => by
      have hnd' := (List.nodup_cons.mp hnd)
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        exact hnd'.1 (hf hfb.symm ▸ hb)
      · exact nodup_map_of_injective f hf l hnd'.2
#print axioms nodup_map_of_injective

/-- Any seed map into a finite range collides: raw seeds alone
never guarantee distinctness; strict acceptance is what does. -/
theorem finite_range_seed_map_collides {Task : Type}
    (f : Nat → Task) (range : List Task)
    (hrange : ∀ s, f s ∈ range) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  apply Classical.byContradiction
  intro hcon
  have hinj : Function.Injective f := by
    intro a b hab
    apply Classical.byContradiction
    intro hne
    exact hcon ⟨a, b, hne, hab⟩
  have hnd : ((List.range (range.length + 1)).map f).Nodup :=
    nodup_map_of_injective f hinj _ List.nodup_range
  have hsub : (List.range (range.length + 1)).map f ⊆ range := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact hrange s
  have hlen := List.Nodup.length_le_of_subset hnd hsub
  simp at hlen
  omega
#print axioms finite_range_seed_map_collides

/-! ## Rational map sums (canonical; family files import, never re-prove). -/

/-- Pointwise ≤ gives sum ≤ for rational-valued maps. -/
theorem map_sum_le_map_rat (f g : Nat → Rat) (idxs : List Nat)
    (h : ∀ i ∈ idxs, f i ≤ g i) :
    (idxs.map f).sum ≤ (idxs.map g).sum := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : f i ≤ g i := h i (by simp)
    have hr : ∀ j ∈ idxs, f j ≤ g j := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons]
    grind
#print axioms map_sum_le_map_rat

/-- A sum of constant terms is length × the constant. -/
theorem map_const_sum_rat (f : Nat → Rat) (idxs : List Nat) (c : Rat)
    (h : ∀ i ∈ idxs, f i = c) :
    (idxs.map f).sum = (idxs.length : Rat) * c := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : f i = c := h i (by simp)
    have hr : ∀ j ∈ idxs, f j = c := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rw [hi, ih2]
    grind
#print axioms map_const_sum_rat

/-- Pointwise equality of functions gives equality of maps. -/
theorem map_eq_of_pointwise_rat (f g : Nat → Rat) (l : List Nat)
    (h : ∀ i ∈ l, f i = g i) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : f a = g a := h a (by simp)
    have hr : ∀ i ∈ l, f i = g i := fun i hi => h i (by simp [hi])
    simp only [List.map_cons, ha, ih hr]
#print axioms map_eq_of_pointwise_rat

/-- Mapping a function injective on a duplicate-free list keeps
it duplicate-free. Canonical home (2026-12-21 dedup tranche):
formerly full re-proofs in AxesCardinality, SeedCoverage and
SeedDistinctness (as `nodup_map_inj`) and in DiverseGeneration
and MosaicExplosion (as `nodup_map_inj_on`, same statement). -/
theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.nodup_cons]
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      constructor
      · intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        have hba : b = a :=
          hinj b (List.mem_cons_of_mem a hb) a (by simp) hfb
        exact ha (hba ▸ hb)
      · exact ih hl' (fun x hx y hy =>
          hinj x (List.mem_cons_of_mem a hx) y
            (List.mem_cons_of_mem a hy))
#print axioms nodup_map_inj

/-- A flatMap of duplicate-free, pairwise-disjoint blocks over a
duplicate-free index list is duplicate-free. Canonical home
(2026-12-21 dedup tranche): formerly full re-proofs in
DiverseGeneration and MosaicExplosion. -/
theorem nodup_flatMap_disjoint {α β : Type} {l : List α}
    {f : α → List β} (hnd : l.Nodup)
    (hblock : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨hblock a (by simp),
        ih hnd'.2
          (fun u hu => hblock u (List.mem_cons_of_mem a hu))
          (fun u hu v hv =>
            hdisj u (List.mem_cons_of_mem a hu)
              v (List.mem_cons_of_mem a hv)), ?_⟩
      intro x hx y hy hxy
      obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
      exact hdisj a (by simp) b (List.mem_cons_of_mem a hb)
        (fun hab => hnd'.1 (hab ▸ hb)) x hx (hxy ▸ hyb)
#print axioms nodup_flatMap_disjoint

/-- Summing a constant over `range A` multiplies. Canonical home
(2026-12-21 dedup tranche): formerly full re-proofs in
DiverseGeneration and MosaicExplosion. -/
theorem sum_const_range (A c : Nat) :
    ((List.range A).map (fun _ => c)).sum = A * c := by
  induction A with
  | zero => simp
  | succ A ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Nat.succ_mul, Nat.add_comm]
#print axioms sum_const_range


/-! ## Count lemmas and row relabelling (canonical; family files
import, never re-prove). Extracted 2026-12-23 (Team D dedup):
countP_le_of_le / countP_eq_of_le were full re-proofs in both
CustomQuestions.lean and SemanticDrawing.lean; mapRow_injective was
a full re-proof in both ComplexityMechanisms.lean and
SymbolLanguage.lean. Statements and proofs below are verbatim. -/

/-- Count monotonicity under pointwise implication. -/
theorem countP_le_of_le (f g : Nat → Bool) :
    ∀ l : List Nat,
      (∀ x ∈ l, f x = true → g x = true) →
      l.countP f ≤ l.countP g
  | [], _ => by simp
  | a :: l, hle => by
      have ih := countP_le_of_le f g l
        (fun x hx => hle x (List.mem_cons_of_mem a hx))
      simp only [List.countP_cons]
      by_cases ha : f a = true
      · have hg : g a = true := hle a (by simp) ha
        simp [ha, hg]; omega
      · have haf : f a = false := by
            cases hfa : f a with
            | false => rfl
            | true => exact absurd hfa ha
        simp [haf]; omega
#print axioms countP_le_of_le

/-- Count lemma: pointwise ≤ plus equal counts forces equality
    on the list. -/
theorem countP_eq_of_le (f g : Nat → Bool) :
    ∀ l : List Nat,
      (∀ x ∈ l, f x = true → g x = true) →
      l.countP f = l.countP g →
      ∀ x ∈ l, f x = g x
  | [], _, _, x, hx => by simp at hx
  | a :: l, hle, hcount, x, hx => by
      simp only [List.countP_cons] at hcount
      have hle' : ∀ x ∈ l, f x = true → g x = true :=
        fun x hx => hle x (List.mem_cons_of_mem a hx)
      have htail_le : l.countP f ≤ l.countP g :=
        countP_le_of_le f g l hle'
      have hcount_tail : l.countP f = l.countP g := by
        by_cases ha : f a = true
        · have hg : g a = true := hle a (by simp) ha
          simp [ha, hg] at hcount; omega
        · have haf : f a = false := by
                cases hfa : f a with
                | false => rfl
                | true => exact absurd hfa ha
          by_cases hg : g a = true
          · simp [haf, hg] at hcount; omega
          · have hgf : g a = false := by
                  cases hga : g a with
                  | false => rfl
                  | true => exact absurd hga hg
            simp [haf, hgf] at hcount; exact hcount
      cases hx with
      | head =>
          by_cases ha : f a = true
          · rw [ha, hle a (by simp) ha]
          · have haf : f a = false := by
                    cases hfa : f a with
                    | false => rfl
                    | true => exact absurd hfa ha
            by_cases hg : g a = true
            · simp [haf, hg] at hcount; omega
            · have hgf : g a = false := by
                      cases hga : g a with
                      | false => rfl
                      | true => exact absurd hga hg
              rw [haf, hgf]
      | tail _ hx' =>
          exact countP_eq_of_le f g l hle' hcount_tail x hx'
#print axioms countP_eq_of_le

/-- Relabelling a row by an injective map is injective. -/
theorem mapRow_injective {p : Nat → Nat} (hp : Function.Injective p) :
    Function.Injective (fun row : List Nat => row.map p) := by
  intro row row' h
  induction row generalizing row' with
  | nil =>
      cases row' with
      | nil => rfl
      | cons y ys => simp at h
  | cons x xs ih =>
      cases row' with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [hp h.1, ih h.2]
#print axioms mapRow_injective


/-! ## Generic rational helpers.

Canonical home (2026-12-23 dedup tranche 2): these 16 statements were
formerly full re-proofs / aliases in Fluctuation.lean (`fl_*`) and
RedCounterexamples.lean (`r6_*`, `r7fl_*`, `r8fl_*`) — 45 copies,
29 extra. Statements and proofs are verbatim from Fluctuation.lean;
every caller in both files was rewired to `MizanFoundation.rat_*`.
Kernel-checked once here; a red-team attack using one of these is an
attack on the same statement, not on a copy. -/

/-- Powers are strictly monotone in the base (for n ≥ 1). -/
theorem rat_pow_lt_pow_of_lt {a b : Rat} {n : Nat} (ha : 0 < a) (hab : a < b)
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
#print axioms rat_pow_lt_pow_of_lt

/-- A square is the product with itself. -/
theorem rat_sq_eq (a : Rat) : a ^ 2 = a * a := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
#print axioms rat_sq_eq

/-- Squares are non-negative. -/
theorem rat_sq_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have h3 : (0 : Rat) ≤ -a := Rat.neg_le_neg h2
    have h4 : 0 ≤ (-a) * (-a) := Rat.mul_nonneg h3 h3
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h4
    exact h4
#print axioms rat_sq_nonneg

/-- Squaring kills the sign. -/
theorem rat_sq_neg (a : Rat) : (-a) ^ 2 = a ^ 2 := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.neg_mul, Rat.mul_neg,
    Rat.neg_neg]
#print axioms rat_sq_neg

/-- Square of a sum (cross term kept as a sum, since core Lean has no
    `ring` and no `2 * x = x + x` lemma). -/
theorem rat_sq_add (a b : Rat) : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by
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
#print axioms rat_sq_add

/-- Division is monotone in the numerator. -/
theorem rat_div_le_div_right {a b c : Rat} (hc : 0 < c) (h : a ≤ b) :
    a / c ≤ b / c := by
  show a * c⁻¹ ≤ b * c⁻¹
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
#print axioms rat_div_le_div_right

/-- Division is strictly monotone in the numerator. -/
theorem rat_div_lt_div_right {a b c : Rat} (hc : 0 < c) (h : a < b) :
    a / c < b / c := by
  show a * c⁻¹ < b * c⁻¹
  exact Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hc)
#print axioms rat_div_lt_div_right

/-- A positive rational is non-zero. -/
theorem rat_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 :=
  fun h0 => Rat.ne_of_lt h h0.symm
#print axioms rat_ne_of_pos

/-- Inversion reverses order (for positives). -/
theorem rat_inv_le_inv {c d : Rat} (hc : 0 < c) (hd : 0 < d) (h : c ≤ d) :
    d⁻¹ ≤ c⁻¹ := by
  have e1 : d⁻¹ * (c * d) = c := by
    rw [← Rat.mul_assoc, Rat.mul_comm d⁻¹ c, Rat.mul_assoc,
      Rat.inv_mul_cancel d (rat_ne_of_pos hd), Rat.mul_one]
  have e2 : c⁻¹ * (c * d) = d := by
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel c (rat_ne_of_pos hc), Rat.one_mul]
  have hle : d⁻¹ * (c * d) ≤ c⁻¹ * (c * d) := by rw [e1, e2]; exact h
  exact Rat.le_of_mul_le_mul_right hle (Rat.mul_pos hc hd)
#print axioms rat_inv_le_inv

/-- Division is antitone in the denominator (for non-negative numerators). -/
theorem rat_div_le_div_left {a c d : Rat} (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d)
    (h : c ≤ d) : a / d ≤ a / c := by
  show a * d⁻¹ ≤ a * c⁻¹
  exact Rat.mul_le_mul_of_nonneg_left (rat_inv_le_inv hc hd h) ha
#print axioms rat_div_le_div_left

/-- Cross-multiplication form: a/c ≤ b/d iff a*d ≤ b*c (positive denominators). -/
theorem rat_div_le_div {a b c d : Rat} (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) : a / c ≤ b / d := by
  have e1 : a / c * (c * d) = a * d := by
    show a * c⁻¹ * (c * d) = a * d
    rw [← Rat.mul_assoc (a * c⁻¹) c d, Rat.mul_assoc a c⁻¹ c,
      Rat.inv_mul_cancel c (rat_ne_of_pos hc), Rat.mul_one]
  have e2 : b / d * (c * d) = b * c := by
    show b * d⁻¹ * (c * d) = b * c
    rw [← Rat.mul_assoc (b * d⁻¹) c d, Rat.mul_assoc b d⁻¹ c,
      Rat.mul_comm d⁻¹ c, Rat.mul_assoc b (c * d⁻¹) d, Rat.mul_assoc c d⁻¹ d,
      Rat.inv_mul_cancel d (rat_ne_of_pos hd), Rat.mul_one]
  exact Rat.le_of_mul_le_mul_right (by rw [e1, e2]; exact h) (Rat.mul_pos hc hd)
#print axioms rat_div_le_div

/-- A product of non-zero rationals is non-zero. -/
theorem rat_ne_zero_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rw [Rat.mul_eq_zero] at h
  rcases h with h1 | h2
  · exact ha h1
  · exact hb h2
#print axioms rat_ne_zero_mul

/-- Zero squared is zero. -/
theorem rat_zero_sq : (0 : Rat) ^ 2 = 0 := by
  rw [rat_sq_eq]
  exact Rat.zero_mul 0
#print axioms rat_zero_sq

/-- One inverted is one. -/
theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h10 : (1 : Rat) ≠ 0 := (Rat.ne_of_lt (by decide : (0 : Rat) < 1)).symm
  have h := Rat.mul_inv_cancel (1 : Rat) h10
  rwa [Rat.one_mul] at h
#print axioms rat_inv_one

/-- A positive rational has a positive square. -/
theorem rat_sq_pos {a : Rat} (h : a ≠ 0) : 0 < a ^ 2 := by
  rcases (Rat.le_iff_lt_or_eq.mp (rat_sq_nonneg a)) with h1 | h1
  · exact h1
  · exfalso
    apply h
    have h2 : a * a = 0 := by rw [← rat_sq_eq]; exact h1.symm
    exact (Rat.mul_eq_zero.mp h2).elim id id
#print axioms rat_sq_pos

/-- From a product bound to a division bound (helper). -/
theorem rat_le_div_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) :
    a ≤ b / c := by
  have h2 := rat_div_le_div_right hc h
  rwa [Rat.mul_div_cancel (rat_ne_of_pos hc)] at h2
#print axioms rat_le_div_of_mul_le

/-- A non-negative rational stays non-negative under powers.
Canonical home (2026-12-23 dedup tranche 2b): formerly full re-proofs
in BridgeTheory, GrandProof, ExplosionCascade. -/
theorem rat_pow_nonneg_of_nonneg {a : Rat} (ha : 0 <= a) :
    ∀ n : Nat, 0 <= a ^ n := by
  intro n
  induction n with
  | zero => simp; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih ha
#print axioms rat_pow_nonneg_of_nonneg

/-- Canonical home (G04): pointwise domination bounds snd-sum by
    fst-sum. Verbatim from Bridge; Red copy was byte-identical. -/
theorem sndSum_le_fstSum_of_dom (gains : List (Rat × Rat))
    (h : ∀ p ∈ gains, p.2 ≤ p.1) :
    (gains.map Prod.snd).sum ≤ (gains.map Prod.fst).sum := by
  induction gains with
  | nil => simp
  | cons p gains ih =>
    show p.2 + (gains.map Prod.snd).sum ≤ p.1 + (gains.map Prod.fst).sum
    have hp : p.2 ≤ p.1 := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    grind
#print axioms sndSum_le_fstSum_of_dom

/-- Canonical home (G06): exclusion + exact count pin the ideal.
    Verbatim from CustomQ; Sem copy was byte-identical. -/
theorem private_constraints_unique (ideal d : Nat → Bool)
    (grid : List Nat)
    (hexcl : ∀ x ∈ grid, ideal x = false → d x = false)
    (hcount : grid.countP d = grid.countP ideal) :
    ∀ x ∈ grid, d x = ideal x := by
  apply MizanFoundation.countP_eq_of_le d ideal grid _ hcount
  intro x hx hdx
  by_cases hi : ideal x = true
  · exact hi
  · have hif : ideal x = false := by
      cases h : ideal x with
      | false => rfl
      | true => exact absurd h hi
    rw [hexcl x hx hif] at hdx
    exact absurd hdx (by simp)
#print axioms private_constraints_unique

end MizanFoundation
