/-
  ExactCoverPlanning.lean — difficulty round v3, 2026-12-28.
  Companion to `crates/engine-complexity/src/exact_cover_planning.rs`
  (EC-PLANT: planted exact cover, K tiles of 4 cells, 8K tiles,
  every cell in exactly 8 tiles, unique cover certified by exact
  counting in Rust).

  Self-contained Lean 4.36.0 core only, no imports, no sorry,
  no native_decide, no empirical axioms. Every theorem has a
  `#print axioms` line at the end of the file.

  HONEST BOUNDARY — read before citing any theorem here.
  Nothing here proves EC-PLANT is hard for a language model, or
  computationally hard at all: exact cover has an exact DLX /
  Algorithm-X solver, and the Rust honest solver is exactly that.
  The only unconditional bound is against solvers whose per-tile
  decision factors through a local signature alone. Conditional
  hardness appears ONLY as an explicit hypothesis parameter.
  No Rust = Lean equality is claimed. Diagnostic only: headline
  stays refused (memorization ruler pass 0/11, fail 11/11)
  regardless of this file.

  Refutations are mandatory and explicit (red list): planting
  alone is not uniqueness and not hardness; nominal branching
  >= 8 alone is not hardness (obviously-invalid decoys); forced
  propagation collapses degree-1 cells; uniqueness does not
  imply signature quietness; a fitness local optimum need not
  be an exact cover.
-/

namespace ExactCoverPlanning

/-! ## 0. Concrete exact-cover checker and fitness -/

/-- Occurrences of a cell in a selection of tiles. -/
def occ (c : Nat) : List (List Nat) → Nat
  | [] => 0
  | t :: ts => (t.filter (fun x => x == c)).length + occ c ts

/-- Boolean exact-cover check over an explicit cells list:
every cells cell occurs exactly once, and no selected tile
mentions a cell outside the cells. -/
def isExactCover (cells : List Nat) (sel : List (List Nat)) : Bool :=
  cells.all (fun c => occ c sel == 1) &&
    sel.all (fun t => t.all (fun c => cells.contains c))

/-- Deceptive fitness from the lock: cells covered exactly once
minus cells covered twice or more. Maximum is the cells size,
attained exactly at an exact cover (on the cells cells). -/
def fitness (cells : List Nat) (sel : List (List Nat)) : Int :=
  cells.foldl
    (fun acc c =>
      acc + (if occ c sel == 1 then 1
             else if occ c sel >= 2 then -1 else 0))
    0

/-- Degree of a cell in a tile pool. -/
def degree (c : Nat) (tiles : List (List Nat)) : Nat :=
  (tiles.filter (fun t => t.contains c)).length

/-! ## 1. Restricted bound: local-signature-only decisions -/

/-- A per-tile decision that factors through a local signature
cannot always be right: if one signature value is planted in one
instance and a decoy in another, any decision function of the
signature alone errs on at least one of the two. This binds only
signature-factoring solvers; a solver reading the whole instance
(global exact-cover reasoning) does not factor this way. -/
theorem signature_only_decision_not_always_correct
    {Inst Tile Sig : Type}
    {signature : Inst → Tile → Sig}
    {planted : Inst → Tile → Prop}
    {i1 i2 : Inst} {t1 t2 : Tile}
    (hsig : signature i1 t1 = signature i2 t2)
    (h1 : planted i1 t1) (h2 : ¬ planted i2 t2)
    (decide : Sig → Bool) :
    ¬ ((decide (signature i1 t1) = true ↔ planted i1 t1) ∧
       (decide (signature i2 t2) = true ↔ planted i2 t2)) := by
  rintro ⟨hc1, hc2⟩
  have e1 : decide (signature i1 t1) = true := hc1.mpr h1
  rw [hsig] at e1
  exact h2 (hc2.mp e1)

/-- Conditional form, hypothesis explicit: IF a hardness
hypothesis says every solver in a named restricted class fails
somewhere, THEN no solver in that class is always correct. The
hypothesis is an assumption, never proved here; this theorem is
bookkeeping, not evidence of hardness. -/
theorem conditional_hardness_bookkeeping
    {Inst Ans Solver : Type}
    {correct : Solver → Inst → Ans → Prop}
    {answer : Inst → Ans}
    (hardHypothesis :
      ∀ s : Solver, ∃ i : Inst, ¬ correct s i (answer i))
    (s : Solver) :
    ¬ ∀ i : Inst, correct s i (answer i) := by
  intro hall
  obtain ⟨i, hi⟩ := hardHypothesis s
  exact hi (hall i)

/-! ## 2. Refutation: planting alone is not uniqueness -/

/-- A planted exact cover with a second, different exact cover:
planting a witness does not by itself give uniqueness, so a
uniqueness certificate must count, not merely exhibit the plant. -/
theorem planting_not_uniqueness :
    isExactCover [0, 1, 2, 3] [[0, 1], [2, 3]] = true ∧
    isExactCover [0, 1, 2, 3] [[0, 2], [1, 3]] = true ∧
    ([[0, 1], [2, 3]] : List (List Nat)) ≠ [[0, 2], [1, 3]] := by
  decide

/-- Planting alone is not hardness either: with no decoys, taking
every tile is already the exact cover, so the planted structure
by itself loads nothing. -/
theorem planting_alone_not_hard :
    isExactCover [0, 1, 2, 3, 4, 5, 6, 7]
      [[0, 1, 2, 3], [4, 5, 6, 7]] = true := by
  decide

/-! ## 3. Refutation: nominal branching and forced cells -/

/-- Forced propagation, abstractly: if every exact cover must
cover cell `c`, and exactly one tile contains `c`, then every
exact cover contains that tile — nominal branching elsewhere is
irrelevant to this cell. -/
theorem forced_tile_of_degree_one
    {Cover Tile Cell : Type}
    {contains : Tile → Cell → Prop}
    {inCover : Tile → Cover → Prop}
    {coversCell : Cover → Cell → Prop}
    {t : Tile} {c : Cell}
    (honly : ∀ t' : Tile, contains t' c → t' = t)
    (hmust : ∀ cov : Cover, coversCell cov c →
      ∃ t', inCover t' cov ∧ contains t' c)
    (cov : Cover) (hcov : coversCell cov c) :
    inCover t cov := by
  obtain ⟨t', hin, hcon⟩ := hmust cov hcov
  rw [← honly t' hcon]
  exact hin

/-- Nominal degree 8 with obviously-invalid decoys: cell 0 lies
in 8 listed tiles, but 7 of them repeat a cell, so none of those
7 can belong to any exact cover (its repeated cell would occur
at least twice). Branching >= 8 alone therefore does not imply
difficulty; effective branching after validity/forced
propagation is what matters. -/
theorem nominal_branching_eight_not_hard :
    degree 0
      [[0, 1, 2, 3], [0, 0, 1, 2], [0, 0, 3, 4], [0, 0, 5, 6],
       [0, 0, 7, 8], [0, 0, 9, 10], [0, 0, 11, 12],
       [0, 0, 13, 14]] = 8 ∧
    ∀ sel : List (List Nat),
      [0, 0, 1, 2] ∈ sel → isExactCover [0, 1, 2, 3] sel = false := by
  constructor
  · decide
  · intro sel hmem
    -- occ 0 sel >= 2 because the invalid tile alone contributes 2.
    have hocc : 2 ≤ occ 0 sel := by
      induction sel with
      | nil => cases hmem
      | cons t ts ih =>
        simp only [occ]
        by_cases ht : t = [0, 0, 1, 2]
        · subst ht
          simp
        · have hmem' : [0, 0, 1, 2] ∈ ts := by
            cases hmem with
            | head => exact absurd rfl ht
            | tail _ h => exact h
          have := ih hmem'
          omega
    unfold isExactCover
    have hne : (occ 0 sel == 1) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      omega
    simp [List.all_cons, hne]

/-! ## 4. Refutation: uniqueness does not imply quietness -/

/-- Unique cover, loud signature: tiles `[[0,1],[2,3],[0,2]]`
over `[0,1,2,3]` have the unique exact cover `[[0,1],[2,3]]`
(checked over all 8 in/out choices), yet cells 1 and 3 have
degree 1, so "contains a degree-1 cell" separates planted tiles
from the decoy perfectly. Uniqueness alone therefore does not
give signature quietness; quietness must be measured. -/
theorem uniqueness_not_quietness :
    (∀ a b c : Bool,
      isExactCover [0, 1, 2, 3]
        ((if a then [[0, 1]] else []) ++
         (if b then [[2, 3]] else []) ++
         (if c then [[0, 2]] else [])) = true →
      a = true ∧ b = true ∧ c = false) ∧
    degree 1 [[0, 1], [2, 3], [0, 2]] = 1 ∧
    degree 3 [[0, 1], [2, 3], [0, 2]] = 1 ∧
    degree 0 [[0, 1], [2, 3], [0, 2]] = 2 ∧
    degree 2 [[0, 1], [2, 3], [0, 2]] = 2 := by
  decide

/-! ## 5. Refutation: fitness local optimum need not cover -/

/-- The lock fitness has non-cover local optima under single-tile
swap: over 12 cells with planted cover
`[[0,1,2,3],[4,5,6,7],[8,9,10,11]]`, the selection
`[[0,1,4,8],[0,1,5,9],[0,1,6,10]]` has fitness 4 (maximum 12),
is not an exact cover, and no single swap of one selected tile
for any pool tile raises fitness. Deceptive fitness therefore
traps swap-ascent — and, symmetrically, would trap any solver
relying on that fitness alone; it is not by itself evidence of
capability loading. -/
theorem fitness_local_optimum_not_cover :
    let cells := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    let pool : List (List Nat) :=
      [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11],
       [0, 1, 4, 8], [0, 1, 5, 9], [0, 1, 6, 10]]
    let sel : List (List Nat) := [[0, 1, 4, 8], [0, 1, 5, 9], [0, 1, 6, 10]]
    isExactCover cells [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]] = true ∧
    isExactCover cells sel = false ∧
    fitness cells sel = 4 ∧
    ∀ t ∈ pool,
      fitness cells [t, [0, 1, 5, 9], [0, 1, 6, 10]] ≤ 4 ∧
      fitness cells [[0, 1, 4, 8], t, [0, 1, 6, 10]] ≤ 4 ∧
      fitness cells [[0, 1, 4, 8], [0, 1, 5, 9], t] ≤ 4 := by
  decide

/-- Fitness maximum characterisation on a concrete cover: the
planted cover attains fitness = cells size, strictly above
the local optimum above. -/
theorem fitness_cover_is_max_concrete :
    fitness [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
      [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]] = 12 := by
  decide

end ExactCoverPlanning

#print axioms ExactCoverPlanning.signature_only_decision_not_always_correct
#print axioms ExactCoverPlanning.conditional_hardness_bookkeeping
#print axioms ExactCoverPlanning.planting_not_uniqueness
#print axioms ExactCoverPlanning.planting_alone_not_hard
#print axioms ExactCoverPlanning.forced_tile_of_degree_one
#print axioms ExactCoverPlanning.nominal_branching_eight_not_hard
#print axioms ExactCoverPlanning.uniqueness_not_quietness
#print axioms ExactCoverPlanning.fitness_local_optimum_not_cover
#print axioms ExactCoverPlanning.fitness_cover_is_max_concrete
