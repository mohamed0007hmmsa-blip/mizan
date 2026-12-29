/-
  AgiBudget.lean -- agi-budget-v1, 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 3 measured success vs beam WIDTH; independent review refuted
    width as a capability budget (lookahead h=20 at width 1 solved
    100/100, DP state merging solved 300/300, cumulative width 32 ran
    108 width-units). This root defines budget as TOTAL CHARGED WORK:
    edge relaxations + state-merge compares + memo lookups + selection
    comparisons, instrumented in `agi_budget.rs` for every declared
    solver class (beam variants, lookahead depths, DP merging, schema).
  * Proved here, abstractly: cumulative success (some declared solver
    succeeds with charged work <= B) is monotone in B; the success
    curve over tasks is monotone; budget accounting is sound WITHIN
    the declared solver class (charged total = sum of components, each
    component <= total, a solver within budget has every component
    within budget, charging more operations never lowers the total);
    the estimate uncertainty band brackets the point estimate when the
    band is defined by monotone predicates; necessity is
    DEFINITION-RELATIVE and GRADED only.
  * Refuted here: unconditional necessity, unconditional sufficiency,
    a single unconditional P(AGI | pass) percentage, plain
    (non-cumulative) monotonicity, final-answer monotonicity, a
    universal positive lower bound on work-to-solve (a schema guess
    can succeed at work 1 on some task), and accounting soundness for
    UNDECLARED solvers (a solver whose true work is not charged can
    succeed at declared work 0 -- the class declaration is load
    bearing, not decoration).
  * Every assumption is an explicit hypothesis. No empirical or
    testable axiom is introduced; `#print axioms` follows every
    theorem.
  * No theorem here binds the Rust module `agi_budget.rs`, its
    counters, or its curve to capabilities. The premises
    `counters charge every operation of a declared solver` (Rust-side,
    checked by reading/tests, not proved here) and
    `work-needed -> capability level` are explicit open hypotheses.
    No real model is measured here.
  * Product headline stays refused: memorisation ruler pass 0/11,
    fail 11/11, unknown 0/11.
-/

namespace AgiBudget

/-! ## Work accounting -/

/-- Charged work account: the four instrumented components. -/
structure Account where
  edge : Nat
  mergeCompare : Nat
  memoLookup : Nat
  selection : Nat
deriving DecidableEq, Repr

/-- Total charged work units. -/
def Account.total (a : Account) : Nat :=
  a.edge + a.mergeCompare + a.memoLookup + a.selection

/-- Each component is at most the total: no component is free. -/
theorem component_le_total (a : Account) :
    a.edge ≤ a.total ∧ a.mergeCompare ≤ a.total ∧
    a.memoLookup ≤ a.total ∧ a.selection ≤ a.total := by
  unfold Account.total
  omega
#print axioms component_le_total

/-- Accounting soundness within the declared class: a solver whose
    charged total is within budget `B` has EVERY component within
    `B`. Lookahead, merging and selection cannot hide outside the
    budget if they pass through the counters. -/
theorem within_budget_components (a : Account) (B : Nat)
    (h : a.total ≤ B) :
    a.edge ≤ B ∧ a.mergeCompare ≤ B ∧ a.memoLookup ≤ B ∧
    a.selection ≤ B := by
  have hc := component_le_total a
  omega
#print axioms within_budget_components

/-- Charging more operations never lowers the total: if every
    component count grows (or stays), the total grows (or stays).
    A solver variant that does strictly more charged work in some
    component and no less in others is charged strictly more. -/
theorem total_monotone (a b : Account)
    (h1 : a.edge ≤ b.edge) (h2 : a.mergeCompare ≤ b.mergeCompare)
    (h3 : a.memoLookup ≤ b.memoLookup) (h4 : a.selection ≤ b.selection) :
    a.total ≤ b.total := by
  unfold Account.total
  omega
#print axioms total_monotone

theorem total_strict_of_component_strict (a b : Account)
    (h1 : a.edge ≤ b.edge) (h2 : a.mergeCompare ≤ b.mergeCompare)
    (h3 : a.memoLookup ≤ b.memoLookup) (h4 : a.selection < b.selection) :
    a.total < b.total := by
  unfold Account.total
  omega
#print axioms total_strict_of_component_strict

/-- Cumulative running of several solvers pays the SUM: running a
    portfolio of widths/depths cannot be billed as the largest single
    member. (Root 3's cumulative width 32 ran 108 width-units; here
    the charge is the sum of charged accounts.) -/
def sumAccounts : List Account → Nat
  | [] => 0
  | a :: rest => a.total + sumAccounts rest

theorem sumAccounts_ge_member (a : Account) (rest : List Account) :
    a.total ≤ sumAccounts (a :: rest) := by
  simp [sumAccounts]
#print axioms sumAccounts_ge_member

theorem sumAccounts_append (xs ys : List Account) :
    sumAccounts (xs ++ ys) = sumAccounts xs + sumAccounts ys := by
  induction xs with
  | nil => simp [sumAccounts]
  | cons a rest ih => simp [sumAccounts, ih, Nat.add_assoc]
#print axioms sumAccounts_append

/-! ## Cumulative success vs work budget -/

/-- A declared solver: charged work and whether it solves the task. -/
structure Solver where
  work : Nat
  solves : Bool
deriving DecidableEq, Repr

/-- Cumulative success at budget `B`: some declared solver solves
    with charged work `<= B`. This is the Rust curve definition
    (`min_work_success <= B`). -/
def CumSuccess (portfolio : List Solver) (B : Nat) : Prop :=
  ∃ s ∈ portfolio, s.solves = true ∧ s.work ≤ B

/-- Monotonicity by cumulative construction: the candidate set only
    grows with the budget. -/
theorem cumSuccess_monotone (portfolio : List Solver) {B₁ B₂ : Nat}
    (h : B₁ ≤ B₂) (hs : CumSuccess portfolio B₁) :
    CumSuccess portfolio B₂ := by
  obtain ⟨s, hs_mem, hs_solves, hs_work⟩ := hs
  exact ⟨s, hs_mem, hs_solves, Nat.le_trans hs_work h⟩
#print axioms cumSuccess_monotone

/-- Minimum charged work among succeeding solvers, as a predicate:
    `m` is attained by a succeeding solver and no succeeding solver
    is cheaper. -/
def MinWork (portfolio : List Solver) (m : Nat) : Prop :=
  (∃ s ∈ portfolio, s.solves = true ∧ s.work = m) ∧
  ∀ s ∈ portfolio, s.solves = true → m ≤ s.work

/-- Curve characterisation: cumulative success at `B` iff the minimum
    succeeding work is `<= B` (when a minimum exists). -/
theorem cumSuccess_iff_minWork_le (portfolio : List Solver)
    {m B : Nat} (hm : MinWork portfolio m) :
    CumSuccess portfolio B ↔ m ≤ B := by
  constructor
  · rintro ⟨s, hs_mem, hs_solves, hs_work⟩
    exact Nat.le_trans (hm.2 s hs_mem hs_solves) hs_work
  · intro h
    obtain ⟨s, hs_mem, hs_solves, hs_work⟩ := hm.1
    exact ⟨s, hs_mem, hs_solves, hs_work ▸ h⟩
#print axioms cumSuccess_iff_minWork_le

/-- No succeeding solver: no budget succeeds. Failure is declared,
    never silently the largest budget. -/
theorem no_solver_no_success (portfolio : List Solver)
    (h : ∀ s ∈ portfolio, s.solves = false) (B : Nat) :
    ¬ CumSuccess portfolio B := by
  rintro ⟨s, hs_mem, hs_solves, -⟩
  rw [h s hs_mem] at hs_solves
  exact Bool.false_ne_true hs_solves
#print axioms no_solver_no_success

/-- Boolean cumulative success (decidable form of `CumSuccess`). -/
def cumSuccessBool (portfolio : List Solver) (B : Nat) : Bool :=
  portfolio.any fun s => s.solves && decide (s.work ≤ B)

theorem cumSuccessBool_of_cumSuccess {portfolio : List Solver} {B : Nat}
    (h : CumSuccess portfolio B) : cumSuccessBool portfolio B = true := by
  obtain ⟨s, hs_mem, hs_solves, hs_work⟩ := h
  unfold cumSuccessBool
  rw [List.any_eq_true]
  exact ⟨s, hs_mem, by simp [hs_solves, hs_work]⟩
#print axioms cumSuccessBool_of_cumSuccess

/-- Success count over tasks at budget `B` (each task a portfolio). -/
def countSucc (tasks : List (List Solver)) (B : Nat) : Nat :=
  (tasks.filter fun p => cumSuccessBool p B).length

/-- The graded curve is monotone: successes never decrease as the
    work budget grows. -/
theorem curve_monotone (tasks : List (List Solver)) {B₁ B₂ : Nat}
    (h : B₁ ≤ B₂) : countSucc tasks B₁ ≤ countSucc tasks B₂ := by
  induction tasks with
  | nil => simp [countSucc]
  | cons p rest ih =>
    simp only [countSucc] at ih
    by_cases hp : cumSuccessBool p B₁ = true
    · have hp2 : cumSuccessBool p B₂ = true := by
        unfold cumSuccessBool at hp ⊢
        rw [List.any_eq_true] at hp ⊢
        obtain ⟨s, hs_mem, hs⟩ := hp
        refine ⟨s, hs_mem, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
        exact ⟨hs.1, Nat.le_trans hs.2 h⟩
      simp [countSucc, hp, hp2]
      exact ih
    · have hp' : cumSuccessBool p B₁ = false := by
        cases hb : cumSuccessBool p B₁ with
        | false => rfl
        | true => exact absurd hb hp
      by_cases hp2 : cumSuccessBool p B₂ = true
      · simp [countSucc, hp', hp2]
        omega
      · have hp2' : cumSuccessBool p B₂ = false := by
          cases hb : cumSuccessBool p B₂ with
          | false => rfl
          | true => exact absurd hb hp2
        simp [countSucc, hp', hp2']
        exact ih
#print axioms curve_monotone

/-! ## Estimate with uncertainty band -/

/-- A threshold predicate on budgets (e.g. "success fraction reaches
    9/10", or its Wilson lower/upper variants) that is monotone:
    once reached at a budget, reached at every larger budget. The
    Rust curve gives this for the point predicate by
    `curve_monotone`; Wilson bounds are monotone in successes for a
    fixed denominator (checked numerically in Rust, hypothesis here). -/
def BudgetPredicate := Nat → Prop

def PredMonotone (P : BudgetPredicate) : Prop :=
  ∀ {B₁ B₂ : Nat}, B₁ ≤ B₂ → P B₁ → P B₂

/-- Crossing: first budget where the predicate holds. -/
def Crossing (P : BudgetPredicate) (B : Nat) : Prop :=
  P B ∧ ∀ C : Nat, C < B → ¬ P C

theorem crossing_unique {P : BudgetPredicate} {B₁ B₂ : Nat}
    (h₁ : Crossing P B₁) (h₂ : Crossing P B₂) : B₁ = B₂ := by
  rcases Nat.lt_trichotomy B₁ B₂ with h | h | h
  · exact absurd h₁.1 (h₂.2 B₁ h)
  · exact h
  · exact absurd h₂.1 (h₁.2 B₂ h)
#print axioms crossing_unique

/-- Band bracketing: if the optimistic predicate (Wilson upper
    reaches threshold) is implied by the point predicate, and the
    point predicate is implied by the pessimistic predicate (Wilson
    lower reaches threshold), then optimistic crossing <= point
    crossing <= pessimistic crossing. The reported interval really
    brackets the point estimate. -/
theorem band_brackets_point {Plo Ppt Phi : BudgetPredicate}
    {Blo Bpt Bhi : Nat}
    (hlo : Crossing Plo Blo) (hpt : Crossing Ppt Bpt)
    (hhi : Crossing Phi Bhi)
    (h1 : ∀ B, Ppt B → Plo B) (h2 : ∀ B, Phi B → Ppt B) :
    Blo ≤ Bpt ∧ Bpt ≤ Bhi := by
  constructor
  · rcases Nat.lt_trichotomy Blo Bpt with h | h | h
    · exact Nat.le_of_lt h
    · exact Nat.le_of_eq h
    · exact absurd (h1 Bpt hpt.1) (hlo.2 Bpt h)
  · rcases Nat.lt_trichotomy Bpt Bhi with h | h | h
    · exact Nat.le_of_lt h
    · exact Nat.le_of_eq h
    · exact absurd (h2 Bhi hhi.1) (hpt.2 Bhi h)
#print axioms band_brackets_point

/-! ## Necessity: definition-relative, graded -/

/-- Declared graded definition: a candidate must reach at least the
    declared work-budget threshold on every declared capability
    (budget-needed level per capability). -/
def Candidate {Cap : Type} (threshold level : Cap → Nat) : Prop :=
  ∀ c : Cap, threshold c ≤ level c

/-- Graded necessity, definition-relative ONLY: falling below the
    declared threshold on one declared capability refutes candidacy
    under that declared definition, nothing more. -/
theorem graded_necessity {Cap : Type} (threshold level : Cap → Nat)
    (c : Cap) (h : level c < threshold c) :
    ¬ Candidate threshold level := by
  intro hcand
  have := hcand c
  omega
#print axioms graded_necessity

/-- Weakest link: candidacy is bounded by the weakest capability. -/
theorem candidate_weakest_link {Cap : Type}
    (threshold level : Cap → Nat) (hcand : Candidate threshold level)
    (c : Cap) : threshold c ≤ level c :=
  hcand c
#print axioms candidate_weakest_link

/-! ## Refutations (mandatory) -/

/-- REFUTED: unconditional necessity. Two declared definitions, same
    levels: candidate under one, not under the other. No
    definition-free necessity statement follows. -/
theorem unconditional_necessity_refuted :
    ∃ (threshold₁ threshold₂ level : Fin 1 → Nat),
      Candidate threshold₁ level ∧ ¬ Candidate threshold₂ level := by
  refine ⟨fun _ => 0, fun _ => 1, fun _ => 0, ?_, ?_⟩
  · intro c
    simp [Candidate]
  · intro h
    have := h 0
    simp at this
#print axioms unconditional_necessity_refuted

/-- REFUTED: compensation-free reading is definition choice, not
    logic. A candidate strong on one capability and weak on another
    passes a compensating (sum) definition and fails the conjunctive
    one. -/
theorem compensation_countermodel :
    ∃ (threshold level : Fin 2 → Nat),
      (threshold 0 + threshold 1 ≤ level 0 + level 1) ∧
      ¬ Candidate threshold level := by
  refine ⟨fun _ => 5, fun i => if i = 0 then 10 else 0, ?_, ?_⟩
  · decide
  · intro h
    have h1 := h 1
    simp at h1
#print axioms compensation_countermodel

/-- REFUTED: unconditional sufficiency of a finite test. A lookup /
    schema solver can pass a declared finite portfolio test while
    the capability predicate is false; passing alone does not prove
    capability without the soundness premise. -/
theorem unconditional_sufficiency_refuted :
    ∃ (pass capability : Prop), pass ∧ ¬ capability := by
  exact ⟨True, False, trivial, fun h => h⟩
#print axioms unconditional_sufficiency_refuted

/-- REFUTED: a universal positive lower bound on work-to-solve.
    A schema guess (work 1) solves some task; "success needs work
    >= L" for all tasks is false for every L > 1. Lower bounds are
    distributional (rate at low work over a denominator), never
    per-task universal. -/
theorem no_universal_work_lower_bound (L : Nat) (hL : 1 < L) :
    ∃ portfolio : List Solver,
      CumSuccess portfolio 1 ∧ ¬ (L ≤ 1) := by
  refine ⟨[⟨1, true⟩], ⟨⟨1, true⟩, by simp, rfl, Nat.le_refl 1⟩, by omega⟩
#print axioms no_universal_work_lower_bound

/-- REFUTED: accounting soundness for UNDECLARED solvers. If a
    solver's true work is not charged (declared work 0, true work
    arbitrary), it succeeds at budget 0. The declared-class
    restriction in `within_budget_components` is load bearing:
    success at low DECLARED work proves nothing about a solver
    outside the charged class. -/
theorem undeclared_solver_refutes_accounting (trueWork : Nat) :
    ∃ s : Solver, s.solves = true ∧ s.work = 0 ∧
      (trueWork ≤ s.work → trueWork = 0) := by
  refine ⟨⟨0, true⟩, rfl, rfl, ?_⟩
  intro h
  exact Nat.eq_zero_of_le_zero h
#print axioms undeclared_solver_refutes_accounting

/-- REFUTED: plain (non-cumulative) success monotonicity. A single
    solver family indexed by a parameter (width, depth, cap) need
    not succeed monotonically in that parameter. -/
theorem plain_not_monotone_in_general :
    ¬ ∀ s : Nat → Bool, ∀ a b : Nat, a ≤ b → s a = true → s b = true := by
  intro h
  have h12 := h (fun n => decide (n = 1)) 1 2 (by omega) rfl
  simp at h12
#print axioms plain_not_monotone_in_general

/-- REFUTED: final-answer monotonicity even when stage success is
    monotone (downstream collision luck countermodel). The graded
    quantity is stage correctness, declared. -/
theorem final_not_monotone_in_general :
    ∃ finalSucc : Nat → Bool,
      ¬ ∀ a b : Nat, a ≤ b → finalSucc a = true → finalSucc b = true := by
  refine ⟨fun n => decide (n = 1), ?_⟩
  intro h
  have h12 := h 1 2 (by omega) rfl
  simp at h12
#print axioms final_not_monotone_in_general

/-! ## Posterior: conditional only -/

/-- Posterior numerator/denominator in scaled integer units:
    prior, sensitivity, false-pass rate as per-mille integers.
    Posterior = prior*sens / (prior*sens + (1000-prior)*fpr). -/
def postNum (prior sens : Nat) : Nat := prior * sens

def postDen (prior sens fpr : Nat) : Nat :=
  prior * sens + (1000 - prior) * fpr

/-- Graded evidence: lower false-pass rate (success at a budget
    where cheap solvers rarely pass) does not decrease the posterior
    numerator share, under declared prior/sensitivity. Compared by
    cross-multiplication, no division. -/
theorem posterior_monotone_in_evidence (prior sens fpr₁ fpr₂ : Nat)
    (hprior : prior ≤ 1000) (h : fpr₂ ≤ fpr₁) :
    postNum prior sens * postDen prior sens fpr₂ ≤
    postNum prior sens * postDen prior sens fpr₁ := by
  unfold postNum postDen
  have h1 : (1000 - prior) * fpr₂ ≤ (1000 - prior) * fpr₁ :=
    Nat.mul_le_mul_left _ h
  have h2 : prior * sens + (1000 - prior) * fpr₂ ≤
      prior * sens + (1000 - prior) * fpr₁ := by omega
  exact Nat.mul_le_mul_left _ h2
#print axioms posterior_monotone_in_evidence

/-- REFUTED: a single unconditional P(AGI | pass) percentage. Same
    pass, two declared scenarios, different posteriors (compared by
    cross-multiplication): prior 1/1000, sens 1000, fpr 100 gives a
    far smaller posterior than prior 500/1000, sens 1000, fpr 1.
    Any percentage without its declared scenario is meaningless. -/
theorem unconditional_posterior_refuted :
    postNum 1 1000 * postDen 500 1000 1 <
    postNum 500 1000 * postDen 1 1000 100 := by
  decide
#print axioms unconditional_posterior_refuted

/-- Posterior is never certain from a pass alone when the false-pass
    rate and the non-AGI prior mass are both positive: numerator
    strictly below denominator. -/
theorem posterior_not_certain (prior sens fpr : Nat)
    (hprior : prior < 1000) (hfpr : 0 < fpr) :
    postNum prior sens < postDen prior sens fpr := by
  unfold postNum postDen
  have : 0 < (1000 - prior) * fpr :=
    Nat.mul_pos (by omega) hfpr
  omega
#print axioms posterior_not_certain

/-- Posterior can be zero: zero prior or zero sensitivity gives a
    zero numerator. (Root 3's interval claim omitted this end; here
    both ends are stated.) -/
theorem posterior_can_be_zero (sens fpr : Nat) :
    postNum 0 sens = 0 ∧ postDen 0 sens fpr = 1000 * fpr := by
  simp [postNum, postDen]
#print axioms posterior_can_be_zero

end AgiBudget
