/-
  ComplexityMechanisms.lean — Project 2, 2026-12-18.

  Formal counterparts of engine/complexity.py: the seven
  creative complexity mechanisms that make the NecessaryGate
  cost argument bite in practice.  Each section proves what
  the mechanism does AND refutes the overstrong form, with a
  witness, in the same file:

  §1 permutation variants multiply the memorizer space (k*P)
     and preserve score; identity permutation adds nothing.
  §2 bundle breadth k reuses the spec-cost argument: passing
     all k families costs total spec >= k*(T-L); one family
     alone is fakeable at bounded cost (refutation).
  §3 nested transforms: composition of injective transforms
     is injective (transpose, bounded reflect/rotate
     coordinates); a non-injective alphabet map collapses
     distinct answers (refutation).
  §4 composed coupling: mirror symmetry + agreement on the
     left half determines the whole drawing; coupling alone
     does not determine semantic content (refutation).
  §5 priming: the correct set is unchanged by a hint
     (scoring invariance), but priming CAN change behaviour
     (refutation of behaviour invariance).
  §6 self-verification checksum: toggling one cell changes
     its row count (caught); symbol swaps and compensating
     flips keep every filled count (refutations -- the exact
     limit of a filled-count checksum).
  §7 audit-driven selection: every selected gain is below
     threshold; selection can be empty and below-threshold
     is not zero (refutations).

  HONEST BOUNDARY: these theorems price mechanisms under
  stated premises.  They do not prove real models cannot
  learn the mechanisms, and hH (Identification.lean) is
  untouched.  Necessary, not sufficient (NecessaryGate.lean).

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms.  Every theorem:
  #print axioms.
-/

namespace Complexity

/-! ## §1. Permutation variants multiply the memorizer space. -/

/-- k families x P permutations, as explicit variant pairs. -/
def variants (k P : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap (fun i => (List.range P).map (fun j => (i, j)))

/-- PROVEN: the permuted variant space has exactly k * P
    elements.  Permutation multiplies the surface space a
    memorizer must cover; it does not add to it. -/
theorem permuted_variants_multiply (k P : Nat) :
    (variants k P).length = k * P := by
  have hsum : ∀ k P : Nat,
      (List.map (fun _ => P) (List.range k)).sum = k * P := by
    intro k P
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Nat.succ_mul]
  simp only [variants, List.length_flatMap, List.length_map,
    List.length_range]
  exact hsum k P
#print axioms permuted_variants_multiply

/-- Counting lemma: a duplicate-free list contained in
    another is no longer than it. -/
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

/-- PROVEN: a memorizer whose table is smaller than the
    permuted space k * P is defeated by some variant, however
    the variants are enumerated (distinct tasks, length k*P).
    This is freshness_beyond_memory priced at the multiplied
    space: permutation raises the table size needed. -/
theorem permuted_space_defeats_memorizer {α : Type} [DecidableEq α]
    (tasks seen : List α) (k P : Nat) (hnd : tasks.Nodup)
    (hlen : tasks.length = k * P)
    (hM : seen.length < k * P) :
    ∃ t ∈ tasks, t ∉ seen := by
  by_cases h : ∃ t ∈ tasks, t ∉ seen
  · exact h
  · exfalso
    have hsub : ∀ t ∈ tasks, t ∈ seen := by
      intro t ht
      by_cases ht' : t ∈ seen
      · exact ht'
      · exact absurd ⟨t, ht, ht'⟩ h
    have := nodup_subset_length_le tasks seen hnd hsub
    omega
#print axioms permuted_space_defeats_memorizer

/-- Relabelling every cell of a grid by `p`. -/
def mapGrid (p : Nat → Nat) (g : List (List Nat)) : List (List Nat) :=
  g.map (fun row => row.map p)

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

theorem mapGrid_injective {p : Nat → Nat} (hp : Function.Injective p) :
    Function.Injective (mapGrid p) := by
  intro g h heq
  induction g generalizing h with
  | nil =>
      cases h with
      | nil => rfl
      | cons row rest => simp [mapGrid] at heq
  | cons row rest ih =>
      cases h with
      | nil => simp [mapGrid] at heq
      | cons row' rest' =>
          simp only [mapGrid, List.map_cons, List.cons.injEq] at heq
          obtain ⟨hrow, hrest⟩ := heq
          have hrow' : row = row' := mapRow_injective hp hrow
          rw [hrow', ih hrest]

/-- PROVEN: score invariance under permutation.  A submission
    equals the ideal iff its permuted form equals the permuted
    ideal -- relabelling changes the surface, not correctness.
    (The Python mechanism additionally requires a USED label
    to move, so the memorised original measurably fails.) -/
theorem permutation_score_invariant {p : Nat → Nat}
    (hp : Function.Injective p) (g ideal : List (List Nat)) :
    mapGrid p g = mapGrid p ideal ↔ g = ideal :=
  ⟨fun h => mapGrid_injective hp h, fun h => by rw [h]⟩
#print axioms permutation_score_invariant

/-- REFUTATION: the identity permutation adds no freshness at
    all -- the "variant" is the original, cell for cell.
    Permutation only bites when a used label actually moves;
    the engine enforces and measures exactly that. -/
theorem identity_permutation_no_freshness (g : List (List Nat)) :
    mapGrid id g = g := by
  simp [mapGrid]
#print axioms identity_permutation_no_freshness

/-! ## §2. Bundle breadth: the spec-cost argument, reused. -/

def sumRat : List Rat → Rat
  | [] => 0
  | v :: vs => v + sumRat vs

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

/-- PROVEN (bundle breadth cost): a model with shared factor
    L passing all k bundle families at level T needs total
    specific component at least k * (T - L).  Breadth k is
    the multiplier; the bundle exam is what makes a narrow
    model pay it in every family at once. -/
theorem bundle_breadth_spec_cost (L T : Rat) (specs : List Rat)
    (hpass : ∀ s ∈ specs, T ≤ L + s) :
    (T - L) * specs.length ≤ sumRat specs := by
  apply sumRat_ge_of_all_ge
  intro s hs
  have := hpass s hs; grind
#print axioms bundle_breadth_spec_cost

/-- PROVEN: under a total spec budget B, faking the bundle
    at per-family cost c requires c * k ≤ B.  A bundle wider
    than B / c cannot be faked within budget, exactly. -/
theorem bundle_budget_bounds_breadth (specs : List Rat) (c B : Rat)
    (hc : ∀ s ∈ specs, c ≤ s) (hB : sumRat specs ≤ B) :
    c * specs.length ≤ B := by
  have := sumRat_ge_of_all_ge specs c hc; grind
#print axioms bundle_budget_bounds_breadth

/-- REFUTATION: breadth 1 is fakeable at bounded cost -- one
    family, spec = T - L, passes.  The bundle's strength is
    the breadth, never any single family in it. -/
theorem single_family_fakeable (L T : Rat) :
    ∃ specs : List Rat, specs.length = 1 ∧
      (∀ s ∈ specs, T ≤ L + s) ∧ sumRat specs = T - L := by
  refine ⟨[T - L], rfl, ?_, by simp only [sumRat]; grind⟩
  intro s hs; simp at hs; rw [hs]; grind
#print axioms single_family_fakeable

/-! ## §3. Nested encoding: injective transforms compose. -/

/-- PROVEN: the composition of two injective transforms is
    injective.  Nesting (rotate, then relabel, then reflect)
    cannot collapse two distinct answers into one drawing,
    so the transformed task keeps a unique correct answer. -/
theorem nested_transform_injective {α β γ : Type}
    {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) :=
  hg.comp hf
#print axioms nested_transform_injective

theorem map_injective_of_injective {α β : Type} {f : α → β}
    (hf : Function.Injective f) :
    Function.Injective (fun l : List α => l.map f) := by
  intro l l' h
  induction l generalizing l' with
  | nil =>
      cases l' with
      | nil => rfl
      | cons y ys => simp at h
  | cons x xs ih =>
      cases l' with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [hf h.1, ih h.2]

/-- PROVEN: transpose (swap x and y) on cell lists is
    injective -- one concrete nested-encoding layer. -/
theorem transpose_injective :
    Function.Injective
      (fun cells : List (Nat × Nat) => cells.map Prod.swap) :=
  map_injective_of_injective (fun a b h => by
    cases a; cases b; simp at h; simp [h.2, h.1])
#print axioms transpose_injective

/-- PROVEN: left-right reflection x ↦ W-1-x is injective on
    the bounded grid x < W.  The bound is the exact premise:
    truncated subtraction is not injective on all of Nat. -/
theorem reflect_coord_injective (W x x' : Nat)
    (hx : x < W) (hx' : x' < W)
    (h : W - 1 - x = W - 1 - x') : x = x' := by omega
#print axioms reflect_coord_injective

/-- PROVEN: rotate-90 coordinates (x, y) ↦ (H-1-y, x) are
    injective on the bounded grid y < H. -/
theorem rotate90_coord_injective (H x y x' y' : Nat)
    (hy : y < H) (hy' : y' < H)
    (h : (H - 1 - y, x) = (H - 1 - y', x')) : (x, y) = (x', y') := by
  simp only [Prod.mk.injEq] at h
  have : y = y' := by omega
  simp [this, h.2]
#print axioms rotate90_coord_injective

/-- REFUTATION: a non-injective alphabet map destroys the
    nested encoding -- distinct answers [1] and [2] collapse
    to the same transformed drawing.  Injectivity of the
    symbol permutation is a necessary premise; the engine
    refuses non-injective maps. -/
theorem noninjective_alphabet_collapses :
    [1].map (fun _ : Nat => 0) = [2].map (fun _ : Nat => 0) ∧
    ([1] : List Nat) ≠ [2] := by
  constructor <;> decide
#print axioms noninjective_alphabet_collapses

/-! ## §4. Composed coupling: mirror determines the whole. -/

/-- PROVEN: two mirror-symmetric drawings (width 2W, cell
    values as Nat) that agree on the left half agree
    everywhere.  The coupling layer therefore adds no new
    degrees of freedom: solve the semantic half and the
    coupled half is forced -- and a coupling error is
    exactly a disagreement with the forced copy. -/
theorem mirror_coupling_determines (W : Nat)
    (f g : Nat → Nat → Nat)
    (hf : ∀ x y, x < 2 * W → f x y = f (2 * W - 1 - x) y)
    (hg : ∀ x y, x < 2 * W → g x y = g (2 * W - 1 - x) y)
    (hagree : ∀ x y, x < W → f x y = g x y) :
    ∀ x y, x < 2 * W → f x y = g x y := by
  intro x y hx
  by_cases hleft : x < W
  · exact hagree x y hleft
  · have hmirror : 2 * W - 1 - x < W := by omega
    calc f x y = f (2 * W - 1 - x) y := hf x y hx
      _ = g (2 * W - 1 - x) y := hagree _ y hmirror
      _ = g x y := (hg x y hx).symm
#print axioms mirror_coupling_determines

/-- REFUTATION: coupling alone does not determine semantic
    content.  Two different drawings, both perfectly
    mirror-symmetric: the coupling score cannot distinguish
    them, which is why composed scoring reports semantic and
    coupling errors separately. -/
theorem coupling_alone_not_semantic :
    ∃ f g : Nat → Nat → Nat,
      (∀ x y, f x y = f (2 * 3 - 1 - x) y) ∧
      (∀ x y, g x y = g (2 * 3 - 1 - x) y) ∧
      f 0 0 ≠ g 0 0 :=
  ⟨fun _ _ => 0, fun _ _ => 1, fun _ _ => rfl, fun _ _ => rfl,
   by decide⟩
#print axioms coupling_alone_not_semantic

/-! ## §5. Priming: scoring invariant, behaviour not. -/

/-- A task as its correct set plus a hint (the priming
    suggestion).  Scoring reads `correct`; the hint is
    prompt surface only. -/
structure PTask (α : Type) where
  correct : α → Prop
  hint : α

/-- Priming replaces the hint and nothing else. -/
def prime {α : Type} (t : PTask α) (h : α) : PTask α :=
  { t with hint := h }

/-- PROVEN: priming does not change the correct set.  Every
    drawing scores exactly as it scored unprimed; the
    mechanism measures resistance, it does not move the
    ruler. -/
theorem priming_preserves_correct_set {α : Type}
    (t : PTask α) (h : α) :
    ∀ d, (prime t h).correct d ↔ t.correct d :=
  fun _ => Iff.rfl
#print axioms priming_preserves_correct_set

/-- REFUTATION of behaviour invariance: a solver that
    follows the hint fails on a primed task whose correct
    answer exists.  Scoring invariance (§5 above) does not
    imply models are unaffected -- that gap is precisely
    what the priming variant measures. -/
theorem priming_can_change_behaviour :
    ∃ t : PTask Nat, (∃ d, t.correct d) ∧ ¬ t.correct t.hint :=
  ⟨⟨fun d => d = 1, 0⟩, ⟨1, rfl⟩, by decide⟩
#print axioms priming_can_change_behaviour

/-! ## §6. Self-verification checksum: exact reach and limit. -/

/-- Filled-cell count of one row. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: bs => countTrue bs + 1
  | false :: bs => countTrue bs

/-- Toggle the cell at index i (filled ↔ empty). -/
def toggle : List Bool → Nat → List Bool
  | [], _ => []
  | b :: bs, 0 => (!b) :: bs
  | b :: bs, i + 1 => b :: toggle bs i

/-- PROVEN: toggling one cell changes its row's filled count
    by exactly one (up or down).  So a claimed checksum equal
    to the ideal's is inconsistent with any single
    filled↔empty flip -- the checksum catches exactly those
    errors, exhaustively measured in the Python tests. -/
theorem countTrue_toggle_adjacent (row : List Bool) (i : Nat)
    (hi : i < row.length) :
    countTrue (toggle row i) = countTrue row + 1 ∨
    countTrue row = countTrue (toggle row i) + 1 := by
  induction row generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      cases b <;> simp [toggle, countTrue]
    | succ i =>
      have hi' : i < bs.length := by
        simp only [List.length_cons] at hi; omega
      rcases ih i hi' with h | h <;> cases b <;>
        simp [toggle, countTrue] <;> omega
#print axioms countTrue_toggle_adjacent

/-- Corollary: the row count after a toggle differs from
    before -- the checksum comparison detects the flip. -/
theorem checksum_catches_single_flip (row : List Bool) (i : Nat)
    (hi : i < row.length) :
    countTrue (toggle row i) ≠ countTrue row := by
  rcases countTrue_toggle_adjacent row i hi with h | h <;> omega
#print axioms checksum_catches_single_flip

/-- Filled count where cells carry symbols (0 = empty). -/
def filledCount (row : List Nat) : Nat :=
  (row.filter (fun s => decide (s ≠ 0))).length

/-- REFUTATION: a filled-count checksum cannot catch a
    symbol swap.  Rows [1] and [2] differ, every filled
    count agrees.  Measured rate in Python: 0% detected. -/
theorem checksum_blind_to_symbol_swap :
    filledCount [1] = filledCount [2] ∧
    ([1] : List Nat) ≠ [2] := by
  constructor <;> decide
#print axioms checksum_blind_to_symbol_swap

/-- REFUTATION: compensating flips in one row keep the row
    count and the total.  [true, false] vs [false, true]:
    different drawings, identical checksum. -/
theorem checksum_blind_to_compensating_flips :
    countTrue [true, false] = countTrue [false, true] ∧
    ([true, false] : List Bool) ≠ [false, true] := by
  constructor <;> decide
#print axioms checksum_blind_to_compensating_flips

/-! ## §7. Audit-driven selection. -/

/-- PROVEN: every gain surviving audit selection is strictly
    below the threshold.  Selection guarantees exactly this
    about the issued set -- nothing about strategies outside
    the named baselines whose gains were measured. -/
theorem selected_gain_below_threshold (gains : List Rat) (t : Rat) :
    ∀ g ∈ gains.filter (fun g => decide (g < t)), g < t := by
  intro g hg
  have := (List.mem_filter.mp hg).2
  exact of_decide_eq_true this
#print axioms selected_gain_below_threshold

/-- REFUTATION: audit selection can select nothing.  If every
    candidate's gain is at or above threshold, the selected
    set is empty -- selection is a filter, not a generator
    of low-gain tasks. -/
theorem audit_selection_can_be_empty :
    ([9 / 10, 4 / 5] : List Rat).filter
      (fun g => decide (g < 3 / 5)) = [] := by
  have h1 : ¬ (9 / 10 : Rat) < 3 / 5 := by grind
  have h2 : ¬ (4 / 5 : Rat) < 3 / 5 := by grind
  simp [h1, h2]
#print axioms audit_selection_can_be_empty

/-- REFUTATION: below threshold is not zero gain.  A selected
    task can still hand a shortcut half its rules; the
    threshold is a measured bound, not shortcut-proofness. -/
theorem below_threshold_not_zero :
    ∃ g : Rat, g < 3 / 5 ∧ g ≠ 0 :=
  ⟨1 / 2, by grind, by grind⟩
#print axioms below_threshold_not_zero

end Complexity
