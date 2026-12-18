/-
  SeedDistinctness.lean — guaranteed seed distinctness by
  construction (Mohamed order 2026-12-18: no seed collision
  ever, whatever it takes). Engine: rust battery strict-distinct
  mode (default) + grid_index seed encoding.

  Proven, exactly:
  §1 Strict acceptance invariant: the strict builder accepts a
     candidate key only when it is not among already-accepted
     keys (duplicates advance the seed deterministically in the
     engine; here candidates are the examined key stream).
     The accepted list is therefore pairwise distinct (Nodup)
     by construction, at any size, and every accepted key came
     from the candidate stream.
  §2 Injective seed encoding: encoding the seed index into the
     parameter grid (combo = grid[seed % |grid|]) gives distinct
     parameter combinations for distinct seeds inside any window
     of |grid| consecutive seeds, when the grid has no duplicates.
  §3 Impossibility boundary (honest math): a finite task space
     of size m cannot supply more than m pairwise-distinct tasks;
     requesting more must fail (exhaustion), never collide.
     Any seed map into a finite range collides once more than
     |range| seeds are drawn (pigeonhole).

  NOT proven: Rust<->Lean correspondence (tested, not proven);
  that a given finite space contains enough distinct tasks for
  a requested count (measured; strict mode fails loudly when
  its bounded candidate search exhausts).

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace SeedDistinctness

/-! ## §1 Strict acceptance: pairwise distinct by construction. -/

/-- Strict builder over a candidate key stream: accept a key
only when it is not already accepted; otherwise skip it (the
engine advances the seed deterministically and examines the
next candidate). -/
def strictBuild {α : Type} [DecidableEq α] :
    List α → List α → List α
  | seen, [] => seen
  | seen, x :: xs =>
      if x ∈ seen then strictBuild seen xs
      else strictBuild (x :: seen) xs

/-- The accepted list is pairwise distinct whenever the initial
accepted list is: the invariant is maintained at every step,
for a candidate stream of any length. -/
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

/-- Every accepted key was either already accepted or examined
as a candidate: strict mode invents nothing. -/
theorem strictBuild_mem {α : Type} [DecidableEq α]
    (seen : List α) (candidates : List α) (y : α) :
    y ∈ strictBuild seen candidates ↔ y ∈ seen ∨ y ∈ candidates := by
  induction candidates generalizing seen with
  | nil => simp [strictBuild]
  | cons x xs ih =>
      unfold strictBuild
      by_cases hx : x ∈ seen
      · simp only [hx, ite_true, ih]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem x h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inl hx
            · exact Or.inr h
      · simp only [hx, ite_false, ih]
        constructor
        · rintro (h | h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inr (by simp)
            · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem x h)
        · rintro (h | h)
          · exact Or.inl (List.mem_cons_of_mem x h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inl (by simp)
            · exact Or.inr h

/-- A strict battery emitted from scratch is pairwise distinct:
no two accepted tasks share a key, whatever the sizes. -/
theorem strict_battery_pairwise_distinct {α : Type} [DecidableEq α]
    (candidates : List α) :
    (strictBuild [] candidates).Nodup :=
  strictBuild_nodup [] (by simp) candidates

/-- Accepted count never exceeds examined candidates: skipped
duplicates are exactly the difference (seeds consumed vs
accepted accounting in the engine). -/
theorem strictBuild_length_le {α : Type} [DecidableEq α]
    (seen : List α) (candidates : List α) :
    (strictBuild seen candidates).length
      ≤ seen.length + candidates.length := by
  induction candidates generalizing seen with
  | nil => simp [strictBuild]
  | cons x xs ih =>
      unfold strictBuild
      by_cases hx : x ∈ seen
      · simp only [hx, ite_true]
        have := ih seen
        simp at this ⊢; omega
      · simp only [hx, ite_false]
        have := ih (x :: seen)
        simp at this ⊢; omega

/-! ## §2 Injective seed encoding into the parameter grid. -/

/-- Distinct seeds inside one grid-sized window have distinct
residues, hence distinct encoded combinations. -/
theorem window_seeds_distinct_mod {m s a b : Nat} (_hm : 0 < m)
    (ha : s ≤ a ∧ a < s + m) (hb : s ≤ b ∧ b < s + m)
    (hab : a ≠ b) : a % m ≠ b % m := by
  intro h
  apply hab
  have ha2 := Nat.div_add_mod a m
  have hb2 := Nat.div_add_mod b m
  rcases Nat.lt_trichotomy (a / m) (b / m) with hlt | heq | hgt
  · have hmul : m * (a / m) + m ≤ m * (b / m) := by
      have := Nat.mul_le_mul_left m (show a / m + 1 ≤ b / m by omega)
      rwa [Nat.mul_add, Nat.mul_one] at this
    omega
  · have hmul : m * (a / m) = m * (b / m) := by rw [heq]
    omega
  · have hmul : m * (b / m) + m ≤ m * (a / m) := by
      have := Nat.mul_le_mul_left m (show b / m + 1 ≤ a / m by omega)
      rwa [Nat.mul_add, Nat.mul_one] at this
    omega

/-- Grid-index encoding: combo = grid[seed % |grid|]. Distinct
seeds in a |grid|-window give distinct parameter combinations
when the grid itself has no duplicates. -/
theorem grid_index_encoding_injective {α : Type}
    {grid : List α} (hnd : grid.Nodup) (hpos : 0 < grid.length)
    {s a b : Nat}
    (ha : s ≤ a ∧ a < s + grid.length)
    (hb : s ≤ b ∧ b < s + grid.length)
    (hab : a ≠ b) :
    grid[a % grid.length]'(Nat.mod_lt a hpos)
      ≠ grid[b % grid.length]'(Nat.mod_lt b hpos) := by
  intro h
  have hmod : a % grid.length = b % grid.length :=
    (List.Nodup.getElem_inj hnd).mp h
  exact window_seeds_distinct_mod hpos ha hb hab hmod

/-! ## §3 Impossibility boundary: finite space, pigeonhole. -/

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.nodup_cons]
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      constructor
      · intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        exact ha ((hinj b (List.mem_cons_of_mem a hb) a (by simp) hfb) ▸ hb)
      · exact ih hl' (fun x hx y hy =>
          hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

/-- No pairwise-distinct list drawn from a finite space exceeds
the space: requesting more distinct tasks than the space holds
must fail (exhaustion), it cannot be satisfied without a
collision. This is the exact boundary of the guarantee. -/
theorem distinct_count_le_space {α : Type}
    (space tasks : List α) (hnd : tasks.Nodup)
    (hsub : tasks ⊆ space) :
    tasks.length ≤ space.length :=
  List.Nodup.length_le_of_subset hnd hsub

/-- Any seed map into a finite range collides once more seeds
are drawn than the range holds: raw seeds alone never guarantee
distinctness; strict acceptance (section 1) is what does. -/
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
    nodup_map_inj List.nodup_range (fun a _ b _ hab => hinj hab)
  have hsub : (List.range (range.length + 1)).map f ⊆ range := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact hrange s
  have hlen := List.Nodup.length_le_of_subset hnd hsub
  simp at hlen
  omega

end SeedDistinctness

#print axioms SeedDistinctness.strict_battery_pairwise_distinct
#print axioms SeedDistinctness.grid_index_encoding_injective
#print axioms SeedDistinctness.distinct_count_le_space
#print axioms SeedDistinctness.finite_range_seed_map_collides
