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

end MizanFoundation
