/-
  PlanningModel.lean — abstract model of crates/engine-complexity/src/planning.rs
  (Mizan fortify-next 2026-12-22, team-planning). Self-contained, Lean core only.

  Scope (honest): models the mathematics the Rust implements — maze
  simulation, optimal-path scoring, blocksworld apply/conservation, the
  Spearman d² formula — NOT the Rust parsers, RNG, JSON, or BFS queue.
  Correspondence to Rust is by vectors in correspondence.md, not extraction.
  Refutations are concrete counterexamples to claims pre-patch Rust made.
-/

namespace Planning

/-! ## Maze simulation -/

inductive Move | U | D | L | R deriving DecidableEq, Repr

def delta : Move → Int × Int
  | .U => (-1, 0) | .D => (1, 0) | .L => (0, -1) | .R => (0, 1)

def step (p : Int × Int) (m : Move) : Int × Int :=
  (p.1 + (delta m).1, p.2 + (delta m).2)

/-- Fold of moves, mirroring `simulate_maze` position update
    (wall/illegality handled by validity predicates below). -/
def run (p : Int × Int) : List Move → Int × Int
  | [] => p
  | m :: ms => run (step p m) ms

theorem run_append (p : Int × Int) (a b : List Move) :
    run p (a ++ b) = run (run p a) b := by
  induction a generalizing p with
  | nil => rfl
  | cons m ms ih => exact ih (p := step p m)

def revMove : Move → Move
  | .U => .D | .D => .U | .L => .R | .R => .L

theorem step_rev (p : Int × Int) (m : Move) : step (step p m) (revMove m) = p := by
  cases m <;> apply Prod.ext <;> simp [step, delta, revMove] <;> omega

/-! ## Optimality and scoring -/

def Optimal (family : List Move → Prop) (p : List Move) : Prop :=
  family p ∧ ∀ q, family q → p.length ≤ q.length

theorem optimal_length_unique {family : List Move → Prop} {p q : List Move}
    (hp : Optimal family p) (hq : Optimal family q) : p.length = q.length :=
  Nat.le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

theorem not_lt_imp_le {x y : Rat} (h : ¬ x < y) : y ≤ x := by
  rcases (Rat.le_total (a := x) (b := y)) with hle | hle
  · rcases Rat.le_iff_lt_or_eq.mp hle with hlt | heq
    · exact absurd hlt h
    · exact heq ▸ Rat.le_refl
  · exact hle

/-- Rust scoring core: actual=0 ⇒ 100, else min 100 (100·optimal/actual). -/
def scoreRat (optimal actual : Nat) : Rat :=
  if actual = 0 then 100 else min 100 (100 * optimal / actual)

theorem scoreRat_le_100 (o a : Nat) : scoreRat o a ≤ 100 := by
  unfold scoreRat
  split
  · exact Rat.le_refl
  · rw [Rat.min_def]
    by_cases hge : (100 : Rat) ≤ 100 * o / a
    · rw [if_pos hge]; exact Rat.le_refl
    · rw [if_neg hge]
      exact not_lt_imp_le (fun hlt => hge (Rat.le_of_lt hlt))

theorem scoreRat_optimal (o : Nat) (ho : 0 < o) : scoreRat o o = 100 := by
  unfold scoreRat
  rw [if_neg (by omega : ¬ o = 0)]
  have ho' : (o : Rat) ≠ 0 := by simp; omega
  rw [Rat.mul_div_cancel ho', Rat.min_def, if_pos Rat.le_refl]

theorem scoreRat_eq_100_iff {o a : Nat} (ha : 0 < a) :
    scoreRat o a = 100 ↔ a ≤ o := by
  unfold scoreRat
  rw [if_neg (by omega : ¬ a = 0)]
  have ha' : (0 : Rat) < a := by simp [Rat.lt_iff]; omega
  constructor
  · intro h
    by_cases hle : a ≤ o
    · exact hle
    · exfalso
      have hlt : (100 : Rat) * o / a < 100 := by
        rw [Rat.div_lt_iff ha']
        have h' : (o : Rat) < a := by simp [Rat.lt_iff]; omega
        exact Rat.mul_lt_mul_of_pos_left h' (by decide)
      rw [Rat.min_def, if_neg (by intro hge; grind)] at h
      grind
  · intro hle
    have hge : (100 : Rat) ≤ 100 * o / a := by
      apply not_lt_imp_le
      intro hlt
      rw [Rat.div_lt_iff ha'] at hlt
      have h' : (a : Rat) ≤ o := by simp [Rat.le_iff]; omega
      have h2 : (100 : Rat) * a ≤ 100 * o :=
        Rat.mul_le_mul_of_nonneg_left h' (by decide)
      grind
    rw [Rat.min_def, if_pos hge]

/-- REFUTATION 1 (score inflation): inflated claimed optimum makes a
    longer-than-true-optimal plan score 100 (true 10, plan 12, claimed 12),
    while honest score < 100. Trusting stored `optimal_length` unchecked
    is unsound; scorer must recompute/cross-check it. -/
theorem refute_inflated_optimal_scores_100 :
    scoreRat 12 12 = 100 ∧ scoreRat 10 12 < 100 := by
  refine ⟨scoreRat_optimal 12 (by decide), ?_⟩
  unfold scoreRat
  rw [if_neg (by decide : ¬ (12 : Nat) = 0), Rat.min_def]
  split <;> grind

/-- REFUTATION 2 (degenerate empty plan): actual=0 ⇒ 100 regardless of
    claimed optimum; empty answer scores 100 even when optimal = 5.
    Sound only if optimal = 0 is separately verified. -/
theorem refute_empty_plan_any_optimal : scoreRat 5 0 = 100 := rfl

/-- Patched rule: empty plan scores 100 only when optimal = 0, and then
    (with recomputed optimum) score 100 forces actual ≤ optimal, i.e.
    for a genuine optimum actual = optimal. -/
def scoreRatFixed (optimal actual : Nat) : Rat :=
  if actual = 0 then (if optimal = 0 then 100 else 0)
  else min 100 (100 * optimal / actual)

theorem scoreRatFixed_empty (o : Nat) (ho : o ≠ 0) : scoreRatFixed o 0 = 0 := by
  unfold scoreRatFixed; rw [if_pos rfl, if_neg ho]

theorem scoreRatFixed_eq_100_imp {o a : Nat} (h : scoreRatFixed o a = 100) :
    a ≤ o := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have h2 : scoreRat o a = 100 := by
      unfold scoreRat scoreRatFixed at *
      rw [if_neg ha] at h ⊢; exact h
    exact (scoreRat_eq_100_iff ha').mp h2

/-! ## Walls: start/goal validity -/

def Free (wall : Int × Int → Bool) (p : Int × Int) : Prop := wall p = false

/-- REFUTATION 3: empty path "reaches" start=goal even on a wall.
    Pre-patch bfs_shortest (start inserted unconditionally, break at
    goal) returned Some([]) there; simulate_maze never checked
    start/goal cells. Validity of both endpoints is a precondition. -/
theorem refute_wall_start_goal_empty_path :
    ∃ wall : Int × Int → Bool, ∃ p : Int × Int,
      wall p = true ∧ run p [] = p ∧ ¬ Free wall p :=
  ⟨fun _ => true, (0, 0), rfl, rfl, by simp [Free]⟩

theorem empty_path_sound {wall : Int × Int → Bool} {s g : Int × Int}
    (hs : Free wall s) (hreach : run s [] = g) : s = g ∧ Free wall g := by
  subst hreach; exact ⟨rfl, hs⟩

/-! ## Blocksworld (recursive model of bw_apply, distinct names) -/

abbrev Stacks := List (List Nat)

def total (s : Stacks) : Nat := (s.map List.length).sum

/-- Pop first stack topped by b (dropLast), keeping other stacks. -/
def popTop : Stacks → Nat → Option Stacks
  | [], _ => none
  | st :: rest, b =>
    if st.getLast? = some b then some (st.dropLast :: rest)
    else (popTop rest b).map (st :: ·)

/-- Push b onto first stack topped by d. -/
def pushTop : Stacks → Nat → Nat → Option Stacks
  | [], _, _ => none
  | st :: rest, b, d =>
    if st.getLast? = some d then some ((st ++ [b]) :: rest)
    else (pushTop rest b d).map (st :: ·)

/-- d = none: table (new singleton appended, empties dropped), as Rust. -/
def applyMove (s : Stacks) (b : Nat) (d : Option Nat) : Option Stacks :=
  match popTop s b with
  | none => none
  | some s' =>
    match d with
    | none => some ((s' ++ [[b]]).filter (fun st => !st.isEmpty))
    | some dst =>
      if b = dst then none
      else (pushTop s' b dst).map (fun t => t.filter (fun st => !st.isEmpty))

theorem total_filter_nonempty (s : Stacks) :
    total (s.filter (fun st => !st.isEmpty)) = total s := by
  induction s with
  | nil => rfl
  | cons st rest ih =>
    by_cases h : st = []
    · subst h; simp [total] at ih ⊢; exact ih
    · have hne : (!st.isEmpty) = true := by
        cases st with
        | nil => exact absurd rfl h
        | cons _ _ => rfl
      simp [total, hne] at ih ⊢; omega

theorem popTop_total {s t : Stacks} {b : Nat} (h : popTop s b = some t) :
    total t + 1 = total s := by
  induction s generalizing t with
  | nil => simp [popTop] at h
  | cons st rest ih =>
    unfold popTop at h
    by_cases htop : st.getLast? = some b
    · rw [if_pos htop] at h
      simp only [Option.some.injEq] at h; subst h
      have hne : st ≠ [] := by
        intro he; subst he; simp at htop
      have hlen : st.dropLast.length + 1 = st.length := by
        rw [List.length_dropLast]
        have : 0 < st.length := by cases st with | nil => exact absurd rfl hne | cons _ _ => simp
        omega
      simp [total]; omega
    · rw [if_neg htop] at h
      cases hpop : popTop rest b with
      | none => simp [hpop] at h
      | some t' =>
        simp [hpop] at h; subst h
        have := ih hpop
        simp [total] at this ⊢; omega

theorem pushTop_total {s t : Stacks} {b d : Nat} (h : pushTop s b d = some t) :
    total t = total s + 1 := by
  induction s generalizing t with
  | nil => simp [pushTop] at h
  | cons st rest ih =>
    unfold pushTop at h
    by_cases htop : st.getLast? = some d
    · rw [if_pos htop] at h
      simp only [Option.some.injEq] at h; subst h
      unfold total; simp; omega
    · rw [if_neg htop] at h
      cases hpush : pushTop rest b d with
      | none => simp [hpush] at h
      | some t' =>
        simp [hpush] at h; subst h
        have := ih hpush
        simp [total] at this ⊢; omega

/-- Conservation: successful applyMove preserves total block count. -/
theorem applyMove_total {s t : Stacks} {b : Nat} {d : Option Nat}
    (h : applyMove s b d = some t) : total t = total s := by
  unfold applyMove at h
  cases hpop : popTop s b with
  | none => simp [hpop] at h
  | some s' =>
    have hpopT := popTop_total hpop
    cases d with
    | none =>
      simp only [hpop, Option.some.injEq] at h; subst h
      rw [total_filter_nonempty]
      simp [total] at hpopT ⊢; omega
    | some dst =>
      by_cases hbd : b = dst
      · cases hbd; simp [hpop] at h
      · cases hpush : pushTop s' b dst with
        | none => simp [hpop, hbd, hpush] at h
        | some t' =>
          simp only [hpop, if_neg hbd, hpush, Option.map_some, Option.some.injEq] at h; subst h
          rw [total_filter_nonempty, pushTop_total hpush]
          omega

/-- REFUTATION 4 (sole block to table reorders): not a no-op; stack
    moves to the end, and goal comparison is order-sensitive. -/
theorem refute_sole_to_table_not_identity :
    applyMove [[1], [2]] 1 none = some [[2], [1]] := rfl

/-- REFUTATION 5 (duplicate names ambiguous): move text "1 onto 2"
    from [[1],[2],[1]] — model/Rust act on first 1 giving
    [[2,1],[1]]; acting on the second 1 would give [[1],[2,1]].
    Distinctness is a real, pre-patch unenforced precondition. -/
theorem refute_duplicate_names_ambiguous :
    applyMove [[1], [2], [1]] 1 (some 2) = some [[2, 1], [1]] ∧
    ([[2, 1], [1]] : Stacks) ≠ [[1], [2, 1]] := ⟨rfl, by decide⟩

/-! ## Spearman d² formula under ties -/

def spearmanD2 (n : Nat) (d2 : Rat) : Rat := 1 - 6 * d2 / (n * (n * n - 1))

/-- REFUTATION 6 (ties): a=[90,80,80,10], b=[10,20,20,90], average
    ranks [1,5/2,5/2,4] vs [4,5/2,5/2,1], Pearson-on-ranks = -1,
    d²=18, but d² formula gives -4/5 ≠ -1. Formula is Spearman
    only without ties; patched code uses Pearson on average ranks. -/
theorem refute_spearman_ties : spearmanD2 4 18 = -4 / 5 ∧ spearmanD2 4 18 ≠ -1 := by
  unfold spearmanD2; constructor <;> grind

/-- REFUTATION 7 (all tied): zero variance ⇒ correlation undefined,
    yet d² formula returns 1/2 (n=3, d²=2). Patched: None. -/
theorem refute_spearman_all_tied : spearmanD2 3 2 = 1 / 2 := by
  unfold spearmanD2; grind

theorem spearmanD2_zero (n : Nat) : spearmanD2 n 0 = 1 := by
  unfold spearmanD2; grind

/-! ## Parser form accounting (abstract) -/

inductive Piece | covered | separator | junk deriving DecidableEq

def formOk (ps : List Piece) : Prop := ∀ p ∈ ps, p ≠ Piece.junk

theorem formOk_no_junk {ps : List Piece} (h : formOk ps) :
    Piece.junk ∉ ps := fun hj => h Piece.junk hj rfl

/-- Extraction alone drops junk; form check is load-bearing. -/
theorem refute_extraction_alone_drops_junk :
    ¬ formOk [Piece.covered, Piece.junk] :=
  fun h => h Piece.junk (by simp) rfl

end Planning

#print axioms Planning.run_append
#print axioms Planning.step_rev
#print axioms Planning.optimal_length_unique
#print axioms Planning.scoreRat_le_100
#print axioms Planning.scoreRat_eq_100_iff
#print axioms Planning.refute_inflated_optimal_scores_100
#print axioms Planning.refute_empty_plan_any_optimal
#print axioms Planning.scoreRatFixed_eq_100_imp
#print axioms Planning.refute_wall_start_goal_empty_path
#print axioms Planning.applyMove_total
#print axioms Planning.refute_sole_to_table_not_identity
#print axioms Planning.refute_duplicate_names_ambiguous
#print axioms Planning.refute_spearman_ties
#print axioms Planning.refute_spearman_all_tied
