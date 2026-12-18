/-
  SeedCoverage.lean — customizable task/difficulty profiles:
  parameter-space coverage and seed distinctness (Mohamed,
  2026-12-18). Engine: rust battery profile (families x sizes x
  contents x symbols, fresh seeds, stratified execution order).

  Proven, exactly:
  §1 The declared parameter grid is a product: its cardinality
     is the product of the axis counts, membership is componentwise.
  §2 Rotation coverage: slot i takes grid[i % |grid|]; every grid
     combination is visited within the first |grid| slots
     (surjectivity onto the declared grid), slots repeat with
     period |grid|, and the first |grid| slots are pairwise
     distinct combinations when the grid has no duplicates.
  §3 Covered subset characterization: covered = grid filtered by
     the honourable predicate; membership iff in grid AND
     honourable. Unhonourable combinations (irregular+multi,
     combined+single in the engine) are exactly the excluded set.
  §4 Seed distinctness: an injective seed family gives distinct
     tasks for distinct seeds (witness: size grows with seed).
     REFUTED in general: a finite-range seed map collides
     (witness seed % 2; engine instance: repeating one custom
     spec), and any map into a range of size m collides once
     more than m seeds are drawn (pigeonhole bound on collision
     rate: distinct <= m, so collisions >= count - m).

  NOT proven: that distinct seeds of the concrete Rust generator
  always give distinct ideals (measured: collision counts are
  reported by the battery; 0 in the tested batteries), and
  Rust<->Lean correspondence (tested, not proven).

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace SeedCoverage

/-! ## §1 Product parameter grid. -/

/-- All combinations of two axes. -/
def prodGrid {α β : Type} (as : List α) (bs : List β) : List (α × β) :=
  as.flatMap fun a => bs.map fun b => (a, b)

theorem sum_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem prodGrid_length {α β : Type} (as : List α) (bs : List β) :
    (prodGrid as bs).length = as.length * bs.length := by
  simp only [prodGrid, List.length_flatMap, List.length_map]
  exact sum_const as bs.length

theorem mem_prodGrid {α β : Type} {as : List α} {bs : List β} {p : α × β} :
    p ∈ prodGrid as bs ↔ p.1 ∈ as ∧ p.2 ∈ bs := by
  simp [prodGrid, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨p.1, ha, p.2, hb, rfl⟩

/-- Four-axis grid cardinality (family x size x content x symbol). -/
theorem grid4_cardinality {α β γ δ : Type}
    (as : List α) (bs : List β) (cs : List γ) (ds : List δ) :
    (prodGrid (prodGrid as bs) (prodGrid cs ds)).length
      = as.length * bs.length * (cs.length * ds.length) := by
  rw [prodGrid_length, prodGrid_length, prodGrid_length]

/-! ## §2 Rotation coverage (surjectivity onto the declared grid). -/

/-- Slot `i` of the rotation over a grid. -/
def slotCombo {α : Type} (grid : List α) (i : Nat) : Option α :=
  grid[i % grid.length]?

/-- Every declared combination is visited within the first
`|grid|` slots: the rotation is surjective onto the grid. -/
theorem rotation_covers_grid {α : Type} {grid : List α} {x : α}
    (hx : x ∈ grid) : ∃ i < grid.length, slotCombo grid i = some x := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i, hi, ?_⟩
  unfold slotCombo
  rw [Nat.mod_eq_of_lt hi]
  exact List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩

/-- The rotation is periodic with period `|grid|`: possibilities
rotate, they do not run out. -/
theorem rotation_periodic {α : Type} (grid : List α) (i : Nat)
    (_h : 0 < grid.length) :
    slotCombo grid (i + grid.length) = slotCombo grid i := by
  unfold slotCombo
  rw [Nat.add_mod_right]

/-- Within one period, distinct slots give distinct combinations
when the grid itself has no duplicates: each seed slot in the
first period differs from the others in its parameter combination. -/
theorem first_period_distinct {α : Type} {grid : List α}
    (hnd : grid.Nodup) {i j : Nat} (hi : i < grid.length)
    (hj : j < grid.length) (hij : i ≠ j) :
    slotCombo grid i ≠ slotCombo grid j := by
  intro h
  unfold slotCombo at h
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  have hval : grid[i]'hi = grid[j]'hj := by
    have e1 : grid[i]? = some (grid[i]'hi) :=
      List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
    have e2 : grid[j]? = some (grid[j]'hj) :=
      List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩
    rw [h] at e1
    exact Option.some.inj (e1.symm.trans e2)
  exact hij ((List.Nodup.getElem_inj hnd).mp hval)

/-! ## §3 Covered subset = grid minus unhonourable combinations. -/

/-- Covered combinations: declared grid filtered by honourable. -/
def covered {α : Type} (grid : List α) (honourable : α → Bool) : List α :=
  grid.filter honourable

theorem mem_covered {α : Type} {grid : List α} {honourable : α → Bool} {x : α} :
    x ∈ covered grid honourable ↔ x ∈ grid ∧ honourable x = true := by
  simp [covered]

/-- Coverage of the covered subset by the same rotation. -/
theorem rotation_covers_covered {α : Type} {grid : List α}
    {honourable : α → Bool} {x : α}
    (hx : x ∈ covered grid honourable) :
    ∃ i < (covered grid honourable).length,
      slotCombo (covered grid honourable) i = some x :=
  rotation_covers_grid hx

/-! ## §4 Seed distinctness and its exact boundary. -/

/-- Injective seed family: distinct seeds, distinct tasks. -/
theorem injective_seeds_distinct {Task : Type} {f : Nat → Task}
    (hf : Function.Injective f) {a b : Nat} (h : a ≠ b) : f a ≠ f b :=
  fun he => h (hf he)

/-- Concrete injective witness: grid size grows with the seed. -/
def sizeFamily (seed : Nat) : Nat × Nat := (seed + 13, seed + 13)

theorem sizeFamily_injective : Function.Injective sizeFamily := by
  intro a b h
  have := congrArg Prod.fst h
  simp [sizeFamily] at this
  omega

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

/-- REFUTED in general: a finite-range seed map collides.
Engine instance: rotating a single custom spec, or any family
whose pattern space at fixed size is finite. -/
theorem finite_range_seed_map_collides {Task : Type}
    (f : Nat → Task) (range : List Task)
    (hrange : ∀ s, f s ∈ range) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  -- seeds 0..range.length map into range; pigeonhole via nodup length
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

/-- Collision-rate bound: drawing `count` seeds into a range of
size `m` gives at most `m` distinct tasks, so at least
`count - m` draws collide with an earlier one. -/
theorem distinct_le_range {Task : Type}
    (f : Nat → Task) (range : List Task) (hrange : ∀ s, f s ∈ range)
    (drawn : List Task) (hnd : drawn.Nodup)
    (hdrawn : ∀ x ∈ drawn, ∃ s, f s = x) :
    drawn.length ≤ range.length := by
  apply List.Nodup.length_le_of_subset hnd
  intro x hx
  obtain ⟨s, rfl⟩ := hdrawn x hx
  exact hrange s

/-- Witness collision: seed modulo a finite pattern count. -/
theorem mod_seed_collides (m : Nat) (hm : 0 < m) :
    (fun s => s % m) 0 = (fun s => s % m) m ∧ (0 : Nat) ≠ m := by
  constructor
  · simp [Nat.mod_self, Nat.zero_mod]
  · omega

end SeedCoverage

#print axioms SeedCoverage.rotation_covers_grid
#print axioms SeedCoverage.first_period_distinct
#print axioms SeedCoverage.finite_range_seed_map_collides
#print axioms SeedCoverage.distinct_le_range
