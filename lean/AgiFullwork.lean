/-
  AgiFullwork.lean -- agi-fullwork-v1, 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 4 measured success vs charged work for the GREEDY stage
    only; independent review marked NOT COUNTED full literal work
    (memo-table init and DP state scan uncharged, six of seven
    stages excluded), graded capability (sharp DP cliff), wiring,
    real model, lock independence. This root charges FULL work for
    the WHOLE task in `agi_fullwork.rs`: scan (prompt bytes +
    tokens + lines), init (every allocated table/list cell,
    including memo tables and branch `w * P` DP tables), decode
    (every data number/symbol, all seven stages), arith (including
    zero-cell table scans), edge, merge_compare, memo_lookup,
    selection (declared formula approximation), output. No
    component of a solver run is excluded. Success is the FINAL
    answer on the chained seven-stage task.
  * Proved here, abstractly: each of the nine components is at most
    the total (scan/init/decode cannot hide outside the budget);
    a solver within budget has every component within budget;
    charging more never lowers the total; a chained solver's total
    is the sum of its stage accounts (seven stages pay seven
    times, weakest stage cannot be billed as free); cumulative
    success and the success curve are monotone in total-work
    budget; the estimate band brackets the point when defined by
    monotone predicates; necessity is DEFINITION-RELATIVE and
    graded only; under a declared chain-injectivity premise a
    wrong stage value refutes final success (weakest link).
  * Refuted here: unconditional necessity, compensation-free
    reading as logic, unconditional sufficiency, a single
    unconditional P(AGI | pass), a universal positive work lower
    bound, accounting soundness for UNDECLARED solvers, plain
    single-solver monotonicity, final-answer monotonicity,
    work-equals-capability (padding: same success at arbitrary
    extra charged work; and a cheap solver succeeding where an
    expensive one fails), universal smooth gradedness of the
    curve (cliff countermodel: success jumps from none to all in
    one budget step), and weakest-link without the injectivity
    premise (collision countermodel).
  * Every assumption is an explicit hypothesis. No empirical or
    testable axiom is introduced; `#print axioms` follows every
    theorem.
  * No theorem here binds the Rust module `agi_fullwork.rs`, its
    counters, or its curve to capabilities. The premises
    `counters charge every operation of a declared solver`
    (Rust-side, checked by reading/tests, not proved here),
    `chain injectivity` (wrong stage value changes the final
    answer; empirically collisions occur at rate about 1/P), and
    `total-work-needed -> capability level` are explicit open
    hypotheses. Work units are declared pseudocode operations,
    not CPU cycles. No real model is measured here (0 measured).
  * Product headline stays refused: memorisation ruler pass 0/11,
    fail 11/11, unknown 0/11.
-/

namespace AgiFullwork

/-! ## Full-work accounting: nine components, no exclusions -/

/-- Full charged work account: scan, init, decode, arith, edge,
    merge-compare, memo lookup, selection, output. -/
structure Account where
  scan : Nat
  init : Nat
  decode : Nat
  arith : Nat
  edge : Nat
  mergeCompare : Nat
  memoLookup : Nat
  selection : Nat
  output : Nat
deriving DecidableEq, Repr

/-- Total charged work units: sum of ALL components. -/
def Account.total (a : Account) : Nat :=
  a.scan + a.init + a.decode + a.arith + a.edge + a.mergeCompare +
    a.memoLookup + a.selection + a.output

/-- Each component is at most the total: scan, init and decode
    (the root-4 exclusions) are inside the budget, not free. -/
theorem component_le_total (a : Account) :
    a.scan ≤ a.total ∧ a.init ≤ a.total ∧ a.decode ≤ a.total ∧
    a.arith ≤ a.total ∧ a.edge ≤ a.total ∧
    a.mergeCompare ≤ a.total ∧ a.memoLookup ≤ a.total ∧
    a.selection ≤ a.total ∧ a.output ≤ a.total := by
  unfold Account.total
  omega
#print axioms component_le_total

/-- Accounting soundness within the declared class: a solver whose
    charged total is within budget `B` has EVERY component within
    `B`. Reading the prompt, allocating tables and decoding the
    chain cannot hide outside the budget. -/
theorem within_budget_components (a : Account) (B : Nat)
    (h : a.total ≤ B) :
    a.scan ≤ B ∧ a.init ≤ B ∧ a.decode ≤ B ∧ a.arith ≤ B ∧
    a.edge ≤ B ∧ a.mergeCompare ≤ B ∧ a.memoLookup ≤ B ∧
    a.selection ≤ B ∧ a.output ≤ B := by
  have hc := component_le_total a
  omega
#print axioms within_budget_components

/-- Charging more operations never lowers the total. -/
theorem total_monotone (a b : Account)
    (h1 : a.scan ≤ b.scan) (h2 : a.init ≤ b.init)
    (h3 : a.decode ≤ b.decode) (h4 : a.arith ≤ b.arith)
    (h5 : a.edge ≤ b.edge) (h6 : a.mergeCompare ≤ b.mergeCompare)
    (h7 : a.memoLookup ≤ b.memoLookup)
    (h8 : a.selection ≤ b.selection) (h9 : a.output ≤ b.output) :
    a.total ≤ b.total := by
  unfold Account.total
  omega
#print axioms total_monotone

/-- Strict version: strictly more charged work in one component
    and no less in others is charged strictly more. In particular
    allocating a memo table (init) or scanning the prompt (scan)
    strictly raises the total, other things equal. -/
theorem total_strict_of_init_strict (a b : Account)
    (h1 : a.scan ≤ b.scan) (h2 : a.init < b.init)
    (h3 : a.decode ≤ b.decode) (h4 : a.arith ≤ b.arith)
    (h5 : a.edge ≤ b.edge) (h6 : a.mergeCompare ≤ b.mergeCompare)
    (h7 : a.memoLookup ≤ b.memoLookup)
    (h8 : a.selection ≤ b.selection) (h9 : a.output ≤ b.output) :
    a.total < b.total := by
  unfold Account.total
  omega
#print axioms total_strict_of_init_strict

/-! ## Seven-stage composition: stage accounts sum -/

/-- Sum of charged accounts (stages of one chained run, or solvers
    of one portfolio run). -/
def sumAccounts : List Account → Nat
  | [] => 0
  | a :: rest => a.total + sumAccounts rest

/-- A chained run pays at least each stage's account: no stage of
    the seven is free, and the whole task cannot be billed as its
    cheapest stage. -/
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

/-- Seven-stage total is exactly the sum of the seven stage
    totals plus scan/output overhead when those are carried as
    their own accounts: composition is additive, nothing dropped. -/
theorem seven_stage_total (s1 s2 s3 s4 s5 s6 s7 : Account) :
    sumAccounts [s1, s2, s3, s4, s5, s6, s7] =
      s1.total + s2.total + s3.total + s4.total + s5.total +
        s6.total + s7.total := by
  simp [sumAccounts]
  omega
#print axioms seven_stage_total

/-! ## Cumulative success vs total-work budget -/

/-- A declared solver: charged total work and whether its FINAL
    answer is correct. -/
structure Solver where
  work : Nat
  solves : Bool
deriving DecidableEq, Repr

/-- Cumulative success at budget `B`: some declared solver solves
    the whole task with total charged work `<= B`. -/
def CumSuccess (portfolio : List Solver) (B : Nat) : Prop :=
  ∃ s ∈ portfolio, s.solves = true ∧ s.work ≤ B

/-- Monotonicity by cumulative construction. -/
theorem cumSuccess_monotone (portfolio : List Solver) {B₁ B₂ : Nat}
    (h : B₁ ≤ B₂) (hs : CumSuccess portfolio B₁) :
    CumSuccess portfolio B₂ := by
  obtain ⟨s, hs_mem, hs_solves, hs_work⟩ := hs
  exact ⟨s, hs_mem, hs_solves, Nat.le_trans hs_work h⟩
#print axioms cumSuccess_monotone

/-- Minimum succeeding total work, as a predicate. -/
def MinWork (portfolio : List Solver) (m : Nat) : Prop :=
  (∃ s ∈ portfolio, s.solves = true ∧ s.work = m) ∧
  ∀ s ∈ portfolio, s.solves = true → m ≤ s.work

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

/-- No succeeding solver: no budget succeeds (declared failure,
    never silently the largest budget). -/
theorem no_solver_no_success (portfolio : List Solver)
    (h : ∀ s ∈ portfolio, s.solves = false) (B : Nat) :
    ¬ CumSuccess portfolio B := by
  rintro ⟨s, hs_mem, hs_solves, -⟩
  rw [h s hs_mem] at hs_solves
  exact Bool.false_ne_true hs_solves
#print axioms no_solver_no_success

/-- Boolean cumulative success (decidable form). -/
def cumSuccessBool (portfolio : List Solver) (B : Nat) : Bool :=
  portfolio.any fun s => s.solves && decide (s.work ≤ B)

/-- Success count over tasks at budget `B`. -/
def countSucc (tasks : List (List Solver)) (B : Nat) : Nat :=
  (tasks.filter fun p => cumSuccessBool p B).length

/-- The graded curve is monotone in total-work budget. -/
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

def BudgetPredicate := Nat → Prop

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

/-- Band bracketing for the Wilson-banded estimate. -/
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

/-! ## Necessity: definition-relative, graded; weakest link -/

/-- Declared graded definition: reach the declared threshold on
    every declared capability. -/
def Candidate {Cap : Type} (threshold level : Cap → Nat) : Prop :=
  ∀ c : Cap, threshold c ≤ level c

/-- Graded necessity, definition-relative ONLY. -/
theorem graded_necessity {Cap : Type} (threshold level : Cap → Nat)
    (c : Cap) (h : level c < threshold c) :
    ¬ Candidate threshold level := by
  intro hcand
  have := hcand c
  omega
#print axioms graded_necessity

theorem candidate_weakest_link {Cap : Type}
    (threshold level : Cap → Nat) (hcand : Candidate threshold level)
    (c : Cap) : threshold c ≤ level c :=
  hcand c
#print axioms candidate_weakest_link

/-- Weakest link in the chain, UNDER the declared injectivity
    premise: if the final answer is an injective function of one
    stage value (other stages fixed), a wrong value at that stage
    cannot give the correct final answer. The premise is explicit
    and empirical (collisions at rate about 1/P refute it as a
    universal; see the refutation below). -/
theorem chain_weakest_link {Val : Type} (finalOf : Val → Val)
    (hinj : Function.Injective finalOf) (correct guessed : Val)
    (h : guessed ≠ correct) :
    finalOf guessed ≠ finalOf correct :=
  fun heq => h (hinj heq)
#print axioms chain_weakest_link

/-! ## Refutations (mandatory) -/

/-- REFUTED: weakest link without injectivity. A non-injective
    chain map sends a wrong stage value to the correct final
    answer (collision luck); final success alone does not prove
    every stage was correct. -/
theorem weakest_link_without_injectivity_refuted :
    ∃ (finalOf : Nat → Nat) (correct guessed : Nat),
      guessed ≠ correct ∧ finalOf guessed = finalOf correct := by
  exact ⟨fun _ => 0, 1, 2, by omega, rfl⟩
#print axioms weakest_link_without_injectivity_refuted

/-- REFUTED: unconditional necessity (definition choice). -/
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

/-- REFUTED: compensation-free reading is definition, not logic. -/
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

/-- REFUTED: unconditional sufficiency of a finite test. -/
theorem unconditional_sufficiency_refuted :
    ∃ (pass capability : Prop), pass ∧ ¬ capability := by
  exact ⟨True, False, trivial, fun h => h⟩
#print axioms unconditional_sufficiency_refuted

/-- REFUTED: universal positive lower bound on total work. A
    constant guesser (work 8, no scan) solves some task; lower
    bounds are distributional rates, never per-task universal. -/
theorem no_universal_work_lower_bound (L : Nat) (hL : 8 < L) :
    ∃ portfolio : List Solver,
      CumSuccess portfolio 8 ∧ ¬ (L ≤ 8) := by
  refine ⟨[⟨8, true⟩], ⟨⟨8, true⟩, by simp, rfl, Nat.le_refl 8⟩, by omega⟩
#print axioms no_universal_work_lower_bound

/-- REFUTED: accounting soundness for UNDECLARED solvers. -/
theorem undeclared_solver_refutes_accounting (trueWork : Nat) :
    ∃ s : Solver, s.solves = true ∧ s.work = 0 ∧
      (trueWork ≤ s.work → trueWork = 0) := by
  refine ⟨⟨0, true⟩, rfl, rfl, ?_⟩
  intro h
  exact Nat.eq_zero_of_le_zero h
#print axioms undeclared_solver_refutes_accounting

/-- REFUTED: work equals capability. Padding: the same success
    can be charged arbitrarily more work (wasted operations), so
    charged work alone, without a declared efficient-solver
    class, does not measure capability. -/
theorem work_not_capability_padding (extra : Nat) :
    ∃ s t : Solver,
      s.solves = true ∧ t.solves = true ∧ t.work = s.work + extra := by
  exact ⟨⟨10, true⟩, ⟨10 + extra, true⟩, rfl, rfl, rfl⟩
#print axioms work_not_capability_padding

/-- REFUTED: more charged work implies success. A cheap solver
    can succeed where an expensive one fails. -/
theorem expensive_can_fail_cheap_can_succeed :
    ∃ s t : Solver,
      s.work < t.work ∧ s.solves = true ∧ t.solves = false := by
  exact ⟨⟨8, true⟩, ⟨1000000, false⟩, by decide, rfl, rfl⟩
#print axioms expensive_can_fail_cheap_can_succeed

/-- REFUTED: universal smooth gradedness of the curve. Cliff
    countermodel: every task's cheapest succeeding solver costs
    exactly `T`, so success jumps from 0 tasks below `T` to all
    tasks at `T` -- a sharp organisation threshold, not a smooth
    ladder. Gradedness is an empirical shape claim, never a
    theorem of the construction. -/
theorem cliff_countermodel (T n : Nat) (hT : 0 < T) :
    ∃ tasks : List (List Solver),
      tasks.length = n ∧ countSucc tasks (T - 1) = 0 ∧
      countSucc tasks T = n := by
  refine ⟨List.replicate n [⟨T, true⟩], by simp, ?_, ?_⟩
  · induction n with
    | zero => simp [countSucc]
    | succ k ih =>
      have h1 : cumSuccessBool [⟨T, true⟩] (T - 1) = false := by
        unfold cumSuccessBool
        simp
        omega
      simp [countSucc, h1] at ih ⊢
  · induction n with
    | zero => simp [countSucc]
    | succ k ih =>
      have h1 : cumSuccessBool [⟨T, true⟩] T = true := by
        unfold cumSuccessBool
        simp
      simp [countSucc, h1] at ih ⊢
#print axioms cliff_countermodel

/-- REFUTED: plain (non-cumulative) monotonicity in a solver
    parameter (width/depth/cap). -/
theorem plain_not_monotone_in_general :
    ¬ ∀ s : Nat → Bool, ∀ a b : Nat, a ≤ b → s a = true → s b = true := by
  intro h
  have h12 := h (fun n => decide (n = 1)) 1 2 (by omega) rfl
  simp at h12
#print axioms plain_not_monotone_in_general

/-- REFUTED: final-answer monotonicity in a solver parameter
    (collision luck), even though the cumulative curve is
    monotone. -/
theorem final_not_monotone_in_general :
    ∃ finalSucc : Nat → Bool,
      ¬ ∀ a b : Nat, a ≤ b → finalSucc a = true → finalSucc b = true := by
  refine ⟨fun n => decide (n = 1), ?_⟩
  intro h
  have h12 := h 1 2 (by omega) rfl
  simp at h12
#print axioms final_not_monotone_in_general

/-! ## Posterior: conditional only -/

def postNum (prior sens : Nat) : Nat := prior * sens

def postDen (prior sens fpr : Nat) : Nat :=
  prior * sens + (1000 - prior) * fpr

/-- Graded evidence: lower false-pass rate does not decrease the
    posterior share, under declared prior/sensitivity. -/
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

/-- REFUTED: a single unconditional P(AGI | pass) percentage. -/
theorem unconditional_posterior_refuted :
    postNum 1 1000 * postDen 500 1000 1 <
    postNum 500 1000 * postDen 1 1000 100 := by
  decide
#print axioms unconditional_posterior_refuted

/-- Posterior never certain from a pass alone when false-pass
    rate and non-AGI prior mass are positive. -/
theorem posterior_not_certain (prior sens fpr : Nat)
    (hprior : prior < 1000) (hfpr : 0 < fpr) :
    postNum prior sens < postDen prior sens fpr := by
  unfold postNum postDen
  have : 0 < (1000 - prior) * fpr :=
    Nat.mul_pos (by omega) hfpr
  omega
#print axioms posterior_not_certain

/-- Posterior can be zero (zero prior). -/
theorem posterior_can_be_zero (sens fpr : Nat) :
    postNum 0 sens = 0 ∧ postDen 0 sens fpr = 1000 * fpr := by
  simp [postNum, postDen]
#print axioms posterior_can_be_zero

end AgiFullwork
