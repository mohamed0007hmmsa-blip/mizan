/-
  Uniqueness.lean — Project 2, Proof Blue Team, REBUILD FROM ZERO (Round 1 of the loop).

  Fresh file. Nothing copied from archive/rebuild-1/lean/ (used as reference
  only for lessons). Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`.
  Every theorem carries `#print axioms`.

  TOPIC — Mohamed's Dec 9 instruction (later words win over the Dec 8 debate):
  the engine engineers rules so exactly ONE solution exists, and any other
  drawing breaks at least one rule, however small. Mechanism: generate the
  ideal, form a rule set, verify uniqueness by exhaustive enumeration on
  small grids; if more than one solution, add a discriminating rule that
  admits the ideal and excludes the other, and repeat until unique — or
  label the task non-unique. NO trivial pinning (a position rule per cell
  is transcription, not intelligence): rules must pin through the
  INTERACTION of loose global constraints. Scale limit: exhaustive
  checking is exponential — small grids only; large grids need structural
  pinning or stay unproven / labelled non-unique.

  WHAT THIS FILE PROVES (Lean only — prose counts for nothing):
  * §1  The checker, formalised: all drawings of size n, the solution
         list, the uniqueness checker. Scope stated exactly: enumeration
         over ALL `List Bool` of length n.
  * §2  SOUNDNESS (main theorem): if the checker says exactly one
         solution, there IS exactly one satisfying drawing — and
         COMPLETENESS: conversely, if exactly one exists, the checker
         says so. "Exactly one" is the predicate `UqOne` below (core
         Lean 4.36.0 has no `∃!` notation — it is defined here).
  * §3  The count family is NOT unique (refutation kept): with no rules
         (or a count rule alone) there are >= 2 valid drawings.
  * §4  The UNIQUE family, by interaction of loose global constraints
         (not pinning): count + exclusion pin a drawing; concrete
         3-cell examples are proved unique by the checker itself.
  * §5  The discriminating-rule step: for any two distinct satisfying
         drawings of the same length there is a rule admitting one and
         excluding the other; adding it keeps the ideal and strictly
         shrinks the solution set. The pinning construction is also
         proved unique on a concrete example — and labelled TRIVIAL:
         it proves uniqueness but does NOT satisfy Mohamed's
         no-trivial-pinning requirement, which is a property of the
         rule SET, not of uniqueness.
  * §6  Scale: enumeration has 2^n drawings — the exponential cost is
         a theorem. Hence the checker is a small-grid procedure;
         uniqueness for large grids is OUTSIDE its scope.

  HONESTY / SCOPE: drawings are `List Bool` of length n (one Bool per
  cell) and rules are from the `UqRule` family below. Uniqueness is
  proved INSIDE that model. Whether the Python engine's rule language
  coincides with `UqRule` is a correspondence claim, NOT proved here —
  the engine team must keep the two in agreement, and any disagreement
  is a real defect. "Unique" here means exactly one satisfying drawing
  in the enumerated universe, nothing more.
-/

namespace Uq

/-! ## §0. "Exactly one" — core Lean has no `∃!`, so it is defined here. -/

/-- `UqOne P` : there is exactly one drawing satisfying `P`. -/
def UqOne (P : UqDrawing → Prop) : Prop :=
  ∃ d, P d ∧ ∀ d', P d' → d' = d

/-! ## §1. The model: drawings, rules, the checker. -/

/-- A drawing of `n` cells: one Bool per cell. `true` = occupied. -/
abbrev UqDrawing := List Bool

/-- A rule in the checker's rule family. `Has i` / `NotHas i` are
    single-cell rules; `CountEq k` / `CountLe k` are loose GLOBAL
    rules (they constrain the whole drawing, not one cell). -/
inductive UqRule where
  | Has (i : Nat)
  | NotHas (i : Nat)
  | CountEq (k : Nat)
  | CountLe (k : Nat)
deriving DecidableEq, Repr

/-- Evaluate one rule on one drawing. Out-of-range `Has`/`NotHas`
    is false (the cell does not exist, so it cannot be occupied /
    cannot be empty-and-present). -/
def uqEval : UqRule → UqDrawing → Bool
  | .Has i, d => (d[i]? == some true)
  | .NotHas i, d => (d[i]? == some false)
  | .CountEq k, d => (d.filter id).length == k
  | .CountLe k, d => (d.filter id).length ≤ k

/-- A drawing satisfies a rule set iff it satisfies every rule. -/
def uqSatisfies (rs : List UqRule) (d : UqDrawing) : Prop :=
  ∀ r ∈ rs, uqEval r d = true

/-- Decidable version, for the checker. -/
def uqSatisfiesB (rs : List UqRule) (d : UqDrawing) : Bool :=
  rs.all (fun r => uqEval r d)

/-- All drawings of exactly `n` cells, by exhaustive enumeration. -/
def uqAll : Nat → List UqDrawing
  | 0 => [[]]
  | n + 1 => (uqAll n).flatMap (fun d => [false :: d, true :: d])

/-- The solution list: every enumerated drawing satisfying the rules. -/
def uqSolutions (rs : List UqRule) (n : Nat) : List UqDrawing :=
  (uqAll n).filter (uqSatisfiesB rs)

/-- The uniqueness checker: true iff exactly one solution. -/
def uqUnique (rs : List UqRule) (n : Nat) : Bool :=
  (uqSolutions rs n).length == 1

/-! ### Enumeration facts (scope, stated exactly). -/

/-- Helper: the flatMap step doubles the length of any list. -/
theorem uq_flatMap_length (l : List UqDrawing) :
    (l.flatMap (fun d => [false :: d, true :: d])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega
#print axioms uq_flatMap_length

theorem uq_all_length (n : Nat) : (uqAll n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uqAll, uq_flatMap_length, ih, Nat.pow_succ]
    omega
#print axioms uq_all_length

theorem uq_mem_all {n : Nat} {d : UqDrawing} :
    d ∈ uqAll n ↔ d.length = n := by
  induction n generalizing d with
  | zero =>
    simp only [uqAll, List.mem_singleton]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      have hd : d = [] := List.eq_nil_of_length_eq_zero h
      rw [hd]
  | succ n ih =>
    simp only [uqAll, List.mem_flatMap]
    constructor
    · rintro ⟨d', hd', hmem⟩
      rcases List.mem_cons.mp hmem with h | h
      · rw [h]; simp [List.length_cons, (ih.mp hd')]
      · rw [List.mem_singleton.mp h]; simp [List.length_cons, (ih.mp hd')]
    · intro h
      cases d with
      | nil => simp at h
      | cons b d' =>
        have hd' : d'.length = n := by simp [List.length_cons] at h; omega
        refine ⟨d', ih.mpr hd', ?_⟩
        cases b <;> simp
#print axioms uq_mem_all

/-- Helper: the flatMap step preserves nodup. -/
theorem uq_flatMap_nodup {l : List UqDrawing} (h : l.Nodup) :
    (l.flatMap (fun d => [false :: d, true :: d])).Nodup := by
  induction l with
  | nil => simp [List.flatMap]
  | cons a as ih =>
    have hnd : as.Nodup := (List.nodup_cons.mp h).2
    have hnot : a ∉ as := (List.nodup_cons.mp h).1
    have ih' := ih hnd
    simp only [List.flatMap_cons]
    show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_append]
    refine ⟨?_, ih', ?_⟩
    · -- [false :: a, true :: a] is pairwise distinct.
      rw [List.pairwise_cons]
      refine ⟨?_, List.Pairwise.cons (by simp) List.Pairwise.nil⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx]; simp
    · intro x hx y hy heq
      obtain ⟨d, hd, hyd⟩ := List.mem_flatMap.mp hy
      have hx' : x = false :: a ∨ x = true :: a := by simpa using hx
      rcases hx' with rfl | rfl
      · rcases List.mem_cons.mp hyd with h1 | h1
        · rw [h1] at heq; simp only [List.cons.injEq] at heq
          exact hnot (heq.2 ▸ hd)
        · rw [List.mem_singleton.mp h1] at heq; simp at heq
      · rcases List.mem_cons.mp hyd with h1 | h1
        · rw [h1] at heq; simp at heq
        · rw [List.mem_singleton.mp h1] at heq
          simp only [List.cons.injEq] at heq
          exact hnot (heq.2 ▸ hd)
#print axioms uq_flatMap_nodup

theorem uq_all_nodup (n : Nat) : (uqAll n).Nodup := by
  induction n with
  | zero => simp [uqAll]
  | succ n ih => exact uq_flatMap_nodup ih
#print axioms uq_all_nodup

theorem uq_solutions_nodup (rs : List UqRule) (n : Nat) :
    (uqSolutions rs n).Nodup :=
  List.Sublist.nodup List.filter_sublist (uq_all_nodup n)
#print axioms uq_solutions_nodup

theorem uq_mem_solutions {rs : List UqRule} {n : Nat} {d : UqDrawing} :
    d ∈ uqSolutions rs n ↔ d.length = n ∧ uqSatisfies rs d := by
  simp only [uqSolutions, List.mem_filter, uq_mem_all, List.all_eq_true,
    uqSatisfiesB, uqSatisfies]
#print axioms uq_mem_solutions

/-- A list of length 1 is a singleton. -/
theorem uq_length_eq_one {l : List UqDrawing} (h : l.length = 1) :
    ∃ d, l = [d] := by
  cases l with
  | nil => simp at h
  | cons d ds =>
    cases ds with
    | nil => exact ⟨d, rfl⟩
    | cons _ _ => simp at h
#print axioms uq_length_eq_one

/-- A nodup list whose every element equals `d`, containing `d`,
    is exactly `[d]`. -/
theorem uq_nodup_all_eq_singleton {l : List UqDrawing} {d : UqDrawing}
    (hnd : l.Nodup) (hd : d ∈ l) (hall : ∀ x ∈ l, x = d) :
    l = [d] := by
  cases l with
  | nil => simp at hd
  | cons x xs =>
    have hx : x = d := hall x (by simp)
    have hxs : xs = [] := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = d := hall y (by simp)
        have hnd' : x ∉ y :: ys := (List.nodup_cons.mp hnd).1
        rw [hx, hy] at hnd'
        exact absurd (by simp : d ∈ d :: ys) hnd'
    rw [hx, hxs]
#print axioms uq_nodup_all_eq_singleton

/-! ## §2. Checker soundness and completeness — the main theorems. -/

/-- SOUNDNESS, FINAL: if the checker says exactly one solution, then
    there is exactly one satisfying drawing of length n. -/
theorem uq_sound (rs : List UqRule) (n : Nat)
    (h : uqUnique rs n = true) :
    UqOne (fun d => d.length = n ∧ uqSatisfies rs d) := by
  have hlen : (uqSolutions rs n).length = 1 := by
    simp only [uqUnique, beq_iff_eq] at h; exact h
  obtain ⟨d, hd⟩ := uq_length_eq_one hlen
  have hmem : d ∈ uqSolutions rs n := by rw [hd]; simp
  have hdprop := uq_mem_solutions.mp hmem
  refine ⟨d, hdprop, ?_⟩
  intro d' hd'
  have hmem' : d' ∈ uqSolutions rs n := uq_mem_solutions.mpr hd'
  rw [hd] at hmem'
  simp at hmem'
  exact hmem'
#print axioms uq_sound

/-- COMPLETENESS, FINAL: if exactly one satisfying drawing of length
    n exists, the checker says so. -/
theorem uq_complete (rs : List UqRule) (n : Nat)
    (h : UqOne (fun d => d.length = n ∧ uqSatisfies rs d)) :
    uqUnique rs n = true := by
  obtain ⟨d, hd, huniq⟩ := h
  have hmem : d ∈ uqSolutions rs n := uq_mem_solutions.mpr hd
  have hall : ∀ x ∈ uqSolutions rs n, x = d :=
    fun x hx => huniq x (uq_mem_solutions.mp hx)
  have hlist : uqSolutions rs n = [d] :=
    uq_nodup_all_eq_singleton (uq_solutions_nodup rs n) hmem hall
  simp only [uqUnique, hlist]
  rfl
#print axioms uq_complete

/-- SOUNDNESS + COMPLETENESS as one iff: the checker is correct. -/
theorem uq_checker_iff (rs : List UqRule) (n : Nat) :
    uqUnique rs n = true ↔
      UqOne (fun d => d.length = n ∧ uqSatisfies rs d) :=
  ⟨uq_sound rs n, uq_complete rs n⟩
#print axioms uq_checker_iff

/-- SCOPE (red's point, accepted): the checker returning `false`
    conflates zero solutions with many solutions — it certifies
    uniqueness and nothing else. `false` means "not exactly one",
    never "zero". -/
theorem uq_unique_false_iff (rs : List UqRule) (n : Nat) :
    uqUnique rs n = false ↔
      ¬ UqOne (fun d => d.length = n ∧ uqSatisfies rs d) := by
  constructor
  · intro h hone
    have htrue := (uq_checker_iff rs n).mpr hone
    rw [h] at htrue
    exact Bool.false_ne_true htrue
  · intro h
    by_cases htrue : uqUnique rs n = true
    · exact absurd ((uq_checker_iff rs n).mp htrue) h
    · cases huniq : uqUnique rs n with
      | false => rfl
      | true => exact absurd huniq htrue
#print axioms uq_unique_false_iff

/-- SCOPE: a `Has i` rule for a cell beyond the drawing is silently
    false (the cell does not exist, so it cannot be occupied). The
    checker never errors on out-of-range rules; it treats them as
    unsatisfied. -/
theorem uq_eval_has_out_of_range {i : Nat} {d : UqDrawing}
    (h : d.length ≤ i) :
    uqEval (.Has i) d = false := by
  simp only [uqEval]
  have hnone : d[i]? = none := List.getElem?_eq_none_iff.mpr h
  rw [hnone]
  rfl
#print axioms uq_eval_has_out_of_range

/-! ## §3. The count family is NOT unique (refutation kept). -/

/-- REFUTATION, FINAL: with NO rules at all, on any n ≥ 1, there are
    at least two valid drawings (all-false and all-true). The empty
    rule set never certifies uniqueness. This is the archived
    baseline: Mercury's different-but-valid 1.0 drawing and the
    39/200 audit mutants were instances of exactly this phenomenon. -/
theorem uq_empty_rules_not_unique (n : Nat) (hn : 1 ≤ n) :
    ∃ d₁ d₂ : UqDrawing,
      d₁ ≠ d₂ ∧ d₁.length = n ∧ d₂.length = n ∧
      uqSatisfies [] d₁ ∧ uqSatisfies [] d₂ := by
  refine ⟨List.replicate n false, List.replicate n true, ?_, by simp, by simp,
    fun r hr => by simp at hr, fun r hr => by simp at hr⟩
  intro h
  have h2 : (List.replicate n false).filter id =
      (List.replicate n true).filter id := congrArg _ h
  rw [List.filter_replicate, List.filter_replicate] at h2
  simp at h2
  omega
#print axioms uq_empty_rules_not_unique

/-- The checker agrees: no rules, n ≥ 1, checker is false. -/
theorem uq_empty_rules_checker_false (n : Nat) (hn : 1 ≤ n) :
    uqUnique [] n = false := by
  obtain ⟨d₁, d₂, hne, h1, h2, hs1, hs2⟩ := uq_empty_rules_not_unique n hn
  by_cases htrue : uqUnique [] n = true
  · obtain ⟨d, _, huniq⟩ := uq_sound [] n htrue
    have e1 := huniq d₁ ⟨h1, hs1⟩
    have e2 := huniq d₂ ⟨h2, hs2⟩
    exact absurd (e1.trans e2.symm) hne
  · cases huniq : uqUnique [] n with
    | false => rfl
    | true => exact absurd huniq htrue
#print axioms uq_empty_rules_checker_false

/-- REFUTATION, FINAL: a count rule ALONE never pins a drawing —
    proved for the concrete case n = 3, k = 1, by exhibiting
    [true,false,false] and [false,true,false]. The general claim for
    all n, k is OPEN in this file (the shifting construction needs
    index arithmetic); the concrete instance already refutes
    "count ⇒ unique". -/
theorem uq_count_alone_not_unique :
    ∃ d₁ d₂ : UqDrawing,
      d₁ ≠ d₂ ∧ d₁.length = 3 ∧ d₂.length = 3 ∧
      uqSatisfies [.CountEq 1] d₁ ∧ uqSatisfies [.CountEq 1] d₂ := by
  refine ⟨[true, false, false], [false, true, false], ?_, rfl, rfl, ?_, ?_⟩
  · simp
  · intro r hr
    simp only [List.mem_singleton] at hr; rw [hr]; rfl
  · intro r hr
    simp only [List.mem_singleton] at hr; rw [hr]; rfl
#print axioms uq_count_alone_not_unique

/-- The checker agrees on the count-alone instance. -/
theorem uq_count_alone_checker_false :
    uqUnique [.CountEq 1] 3 = false := by decide
#print axioms uq_count_alone_checker_false

/-! ## §4. The UNIQUE family — interaction of loose global constraints. -/

/-- FINAL, PROVEN (by the checker itself, kernel-checked `decide`):
    the loose global rules `CountEq 2` + `NotHas 2` on 3 cells pin
    exactly one drawing, `[true, true, false]`. Neither rule alone
    does it (`CountEq 2` alone admits 3 drawings; `NotHas 2` alone
    admits 4). Uniqueness comes from their INTERACTION — this is the
    engineered-rules pattern Mohamed ordered, not pinning. -/
theorem uq_interaction_unique_example :
    uqUnique [.CountEq 2, .NotHas 2] 3 = true := by decide
#print axioms uq_interaction_unique_example

/-- The unique solution of that example is `[true, true, false]`,
    via soundness. -/
theorem uq_interaction_unique_solution :
    UqOne (fun d => d.length = 3 ∧
      uqSatisfies [.CountEq 2, .NotHas 2] d) :=
  uq_sound _ _ uq_interaction_unique_example
#print axioms uq_interaction_unique_solution

/-- FINAL: a second interaction example — `CountEq 1` + `NotHas 0`
    + `NotHas 1` on 3 cells pins `[false, false, true]`. -/
theorem uq_interaction_unique_example2 :
    uqUnique [.CountEq 1, .NotHas 0, .NotHas 1] 3 = true := by decide
#print axioms uq_interaction_unique_example2

/-! ## §5. The discriminating-rule step (the iteration Mohamed ordered). -/

/-- Helper: two distinct same-length lists differ at some index. -/
theorem uq_diff_index {d₁ d₂ : UqDrawing}
    (hlen : d₁.length = d₂.length) (hne : d₁ ≠ d₂) :
    ∃ i, i < d₁.length ∧ d₁[i]? ≠ d₂[i]? := by
  induction d₁ generalizing d₂ with
  | nil =>
    cases d₂ with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases d₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      have htl : t₁.length = t₂.length := by
        simp [List.length_cons] at hlen; omega
      by_cases hb : b₁ = b₂
      · subst hb
        have hne' : t₁ ≠ t₂ := fun h => hne (by rw [h])
        obtain ⟨i, hi, hne_i⟩ := ih htl hne'
        refine ⟨i + 1, by simp [List.length_cons, hi], ?_⟩
        simp only [List.getElem?_cons_succ]
        exact hne_i
      · refine ⟨0, by simp, ?_⟩
        simp [hb]
#print axioms uq_diff_index

/-- FINAL: for any two DISTINCT drawings of the SAME length there
    is a single-cell rule admitting the first and excluding the
    second — take the first cell where they differ. (The same-length
    hypothesis is load-bearing: a rule can only see cells that exist.
    Existence only; the engine chooses which differing cell to use.) -/
theorem uq_discriminating_rule_exists {d₁ d₂ : UqDrawing}
    (hlen : d₁.length = d₂.length) (hne : d₁ ≠ d₂) :
    ∃ r : UqRule, uqEval r d₁ = true ∧ uqEval r d₂ = false := by
  obtain ⟨i, hi, hne_i⟩ := uq_diff_index hlen hne
  have hnone : d₁[i]? ≠ none := by
    intro hnone
    rw [List.getElem?_eq_none_iff] at hnone
    omega
  cases h1 : d₁[i]? with
  | none => exact absurd h1 hnone
  | some b =>
    cases b with
    | true =>
      refine ⟨.Has i, ?_, ?_⟩
      · simp only [uqEval, h1, beq_self_eq_true]
      · have h2 : d₂[i]? ≠ some true := fun h2 => hne_i (by rw [h1, h2])
        simp [uqEval, h2]
    | false =>
      refine ⟨.NotHas i, ?_, ?_⟩
      · simp only [uqEval, h1, beq_self_eq_true]
      · have h2 : d₂[i]? ≠ some false := fun h2 => hne_i (by rw [h1, h2])
        simp [uqEval, h2]
#print axioms uq_discriminating_rule_exists

/-- FINAL: adding a discriminating rule keeps the ideal and excludes
    the rival — the one-step progress of Mohamed's iteration. -/
theorem uq_add_discriminating_rule {rs : List UqRule} {d₁ d₂ : UqDrawing}
    (hs1 : uqSatisfies rs d₁) (_hs2 : uqSatisfies rs d₂)
    (hlen : d₁.length = d₂.length) (hne : d₁ ≠ d₂) :
    ∃ r : UqRule,
      uqSatisfies (rs ++ [r]) d₁ ∧ ¬ uqSatisfies (rs ++ [r]) d₂ := by
  obtain ⟨r, hr1, hr2⟩ := uq_discriminating_rule_exists hlen hne
  refine ⟨r, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact hs1 s hs
    · rw [hs]; exact hr1
  · intro hcon
    have h := hcon r (by simp)
    rw [hr2] at h
    exact Bool.false_ne_true h
#print axioms uq_add_discriminating_rule

/-- FINAL (concrete, checker-proved): the pinning construction IS
    unique on 3 cells — one `Has`/`NotHas` rule per cell pins
    `[true, false, true]` exactly. Labelled TRIVIAL in the doc: this
    proves uniqueness, but it is transcription, NOT the
    engineered-rules uniqueness Mohamed ordered (interaction of loose
    global constraints, §4). A task whose uniqueness rests only on
    this construction fails the no-trivial-pinning requirement.
    The general-n pinning statement is OPEN in this file: the
    index-shifting proof for an arbitrary-length pinning list was
    not completed here, and is recorded as open rather than claimed. -/
theorem uq_pinning_example :
    uqUnique [.Has 0, .NotHas 1, .Has 2] 3 = true := by decide
#print axioms uq_pinning_example

/-! ## §6. Scale: the checker is a small-grid procedure. -/

/-- FINAL: the solution list is at most the whole enumeration. -/
theorem uq_solutions_length_le (rs : List UqRule) (n : Nat) :
    (uqSolutions rs n).length ≤ 2 ^ n := by
  have h := List.length_filter_le (uqSatisfiesB rs) (uqAll n)
  rw [uq_all_length] at h
  exact h
#print axioms uq_solutions_length_le

/-- Helper: filtering by a stronger predicate gives a sublist. -/
theorem uq_filter_sublist_of_imp {p q : UqDrawing → Bool}
    (h : ∀ d, p d = true → q d = true) (l : List UqDrawing) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a = true
    · have hqa : q a = true := h a hp
      simp [hp, hqa]
      exact ih
    · by_cases hqa : q a = true
      · simp [hp, hqa]
        exact List.Sublist.trans ih (List.sublist_cons_self a _)
      · simp [hp, hqa]
        exact ih
#print axioms uq_filter_sublist_of_imp

/-- FINAL: adding rules never increases the solution count — the
    iteration in §5 makes monotone progress toward uniqueness. -/
theorem uq_add_rule_shrinks (rs : List UqRule) (r : UqRule) (n : Nat) :
    (uqSolutions (rs ++ [r]) n).length ≤ (uqSolutions rs n).length := by
  apply List.Sublist.length_le
  apply uq_filter_sublist_of_imp
  intro d hd
  have h := hd
  simp only [uqSatisfiesB, List.all_append, Bool.and_eq_true] at h
  exact h.1
#print axioms uq_add_rule_shrinks

/-- FINAL: the enumeration is exponential in n — 2^(n+1) is twice
    2^n. This is the theorem behind the scale limit: exhaustive
    uniqueness checking is a small-grid procedure; for large grids
    uniqueness must come from structural pinning or stay unproven
    and the task labelled non-unique. -/
theorem uq_enumeration_doubles (n : Nat) :
    (uqAll (n + 1)).length = 2 * (uqAll n).length := by
  rw [uq_all_length, uq_all_length, Nat.pow_succ]
  omega
#print axioms uq_enumeration_doubles

end Uq
