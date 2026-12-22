/-
  RowMerge.lean — exact identical-row merging for infer_kernel
  selection (Team B verification, 2026-12-21).

  Engine: crates/engine-complexity/src/infer_kernel.rs;
  measurement: crates/engine-complexity/examples/
  row_merge_measure.rs; report: research/
  row-merge-verify-20261221.md.

  The library currently compresses candidate pools by exact
  feature signature only. This file proves the abstract
  statement a row-merging integration would rely on, in the
  same finite/Nat model as InferKernel.lean:

  §1 If the penalized score factors through a merge key
     (identical key => identical score; for row merging the
     key is (full likelihood-row vector, cost, shortcut risk),
     NOT the row alone), and every pool candidate has a
     representative with the same key and no larger id, with
     representatives drawn from the pool, then the maximum
     score over representatives equals the maximum over the
     whole pool.
  §2 Tie-break: an optimal candidate (max score, then lowest
     id) can always be replaced by its representative, which
     is then also optimal in the whole pool. So merging
     preserves the exact argmax including tie-break, provided
     the representative is the feasible lowest-id member.
  §3 Refutations: (a) merging on the likelihood row alone,
     ignoring cost/risk penalties, does not preserve scores;
     (b) near-identical rows (differing by the smallest unit)
     need not have equal scores, so the equality hypothesis
     cannot be relaxed to closeness.

  NOT proven: Rust<->Lean correspondence (tested in the
  example: 220/220 randomized trials, identical chosen id);
  that the canonical key used in the example implies identical
  rows in floating point (argued from program_load's formula
  and tested bit-exactly, not formalized); any speedup ratio
  (measured, machine- and pool-dependent); twin-pair joint
  selection, where merging additionally needs the twin group
  in the key and care not to merge away a pair partner.

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace RowMerge

/-- Maximum score in a finite list (0 for empty), as in
    InferKernel.lean. -/
def maxScore : List Nat → Nat
  | [] => 0
  | s :: ss => max s (maxScore ss)

theorem le_maxScore : ∀ (scores : List Nat) (s : Nat),
    s ∈ scores → s <= maxScore scores
  | [], _, h => by simp at h
  | x :: xs, s, h => by
      simp only [maxScore]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxScore xs s hmem) (Nat.le_max_right _ _)

theorem maxScore_le_of_forall_le :
    ∀ (scores : List Nat) (bound : Nat),
      (∀ s ∈ scores, s <= bound) → maxScore scores <= bound
  | [], _, _ => Nat.zero_le _
  | x :: xs, bound, h => by
      simp only [maxScore]
      apply Nat.max_le.mpr
      constructor
      · exact h x List.mem_cons_self
      · exact maxScore_le_of_forall_le xs bound
          (fun s hs => h s (List.mem_cons_of_mem x hs))

/-- §1 Row merging preserves the maximum score. `key` is the
    merge key (row vector + cost + risk, encoded as a Nat);
    the hypothesis `hfactor` is exactly "identical key =>
    identical penalized score". `hcover` says every candidate
    has a representative with the same key and no larger id;
    `hsub` says representatives are pool members. -/
theorem row_merge_preserves_max
    {α : Type} (pool reps : List α)
    (score key id : α → Nat)
    (hfactor : ∀ a b, key a = key b → score a = score b)
    (hcover : ∀ a ∈ pool, ∃ r ∈ reps, key r = key a ∧ id r <= id a)
    (hsub : ∀ r ∈ reps, r ∈ pool) :
    maxScore (reps.map score) = maxScore (pool.map score) := by
  apply Nat.le_antisymm
  · apply maxScore_le_of_forall_le
    intro s hs
    rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    exact le_maxScore (pool.map score) (score r)
      (List.mem_map.mpr ⟨r, hsub r hr, rfl⟩)
  · apply maxScore_le_of_forall_le
    intro s hs
    rcases List.mem_map.mp hs with ⟨a, ha, rfl⟩
    rcases hcover a ha with ⟨r, hr, hkey, _⟩
    have hscore : score r = score a := hfactor r a hkey
    rw [← hscore]
    exact le_maxScore (reps.map score) (score r)
      (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Optimal = in the pool, and no pool member beats it on
    score, or ties it on score with a lower id. This is the
    library's deterministic tie-break, in exact form (the
    Rust code uses a 1e-12 score tolerance; see report). -/
def Optimal {α : Type} (pool : List α) (score id : α → Nat)
    (a : α) : Prop :=
  a ∈ pool ∧ ∀ b ∈ pool,
    score b < score a ∨ (score b = score a ∧ id a <= id b)

/-- §2 The representative of an optimal candidate is optimal:
    same key => same score, and its id is no larger, so it
    wins every comparison the original won. Hence the merged
    selection returns an exact argmax with tie-break. -/
theorem representative_of_optimal_is_optimal
    {α : Type} (pool : List α)
    (score key id : α → Nat)
    (hfactor : ∀ a b, key a = key b → score a = score b)
    {a r : α} (ha : Optimal pool score id a)
    (hr : r ∈ pool) (hkey : key r = key a) (hid : id r <= id a) :
    Optimal pool score id r := by
  constructor
  · exact hr
  · intro b hb
    have hscore : score r = score a := hfactor r a hkey
    rcases ha.2 b hb with hlt | ⟨heq, hid'⟩
    · left
      omega
    · right
      constructor
      · omega
      · omega

/-- §2b Corollary form used by an integration: if the pool has
    an optimal candidate and representatives cover the pool
    as in §1, some representative is optimal in the whole
    pool, so scoring representatives only is exact. -/
theorem exists_optimal_representative
    {α : Type} (pool reps : List α)
    (score key id : α → Nat)
    (hfactor : ∀ a b, key a = key b → score a = score b)
    (hcover : ∀ a ∈ pool, ∃ r ∈ reps, key r = key a ∧ id r <= id a)
    (hsub : ∀ r ∈ reps, r ∈ pool)
    {a : α} (ha : Optimal pool score id a) :
    ∃ r ∈ reps, Optimal pool score id r := by
  rcases hcover a ha.1 with ⟨r, hr, hkey, hid⟩
  exact ⟨r, hr,
    representative_of_optimal_is_optimal pool score key id
      hfactor ha (hsub r hr) hkey hid⟩

/-- §3a Refutation: identical likelihood rows alone do not
    imply identical penalized scores. Two candidates with the
    same row but different costs score differently under a
    cost penalty, so a merge key of the row alone can keep
    the wrong representative and change the argmax. The key
    must include cost and shortcut risk. -/
theorem refute_row_only_key :
    ∃ (row score : Nat → Nat) (a b : Nat),
      row a = row b ∧ score a ≠ score b := by
  refine ⟨fun _ => 0, fun n => if n = 0 then 5 else 3, 0, 1, ?_, ?_⟩
  · rfl
  · decide

/-- §3b Refutation: near-identical rows need not merge.
    Rows differing by one unit (the Nat analogue of a 1e-9
    load difference) can carry different scores, so exact
    equality in `hfactor` cannot be relaxed to closeness
    without an additional error bound. -/
theorem refute_near_identical_merge :
    ∃ (row score : Nat → Nat) (a b : Nat),
      row a + 1 = row b ∧ score a ≠ score b := by
  refine ⟨fun n => n, fun n => if n = 0 then 5 else 3, 0, 1, ?_, ?_⟩
  · rfl
  · decide

#print axioms le_maxScore
#print axioms maxScore_le_of_forall_le
#print axioms row_merge_preserves_max
#print axioms representative_of_optimal_is_optimal
#print axioms exists_optimal_representative
#print axioms refute_row_only_key
#print axioms refute_near_identical_merge

end RowMerge
