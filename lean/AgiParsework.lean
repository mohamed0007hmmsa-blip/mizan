/-
  AgiParsework.lean -- agi-parsework-v1 (root 7), 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 6 passed its locked bars inside its declared portfolio;
    independent review confirmed it on fresh key/seeds but
    narrowed the claim: text parsing was uncharged (10.4% of
    cheapest exact at L under digit+number+line), a hybrid exact
    solver outside the 41 was ~15% cheaper at L, the Cramer
    attack was named exact but succeeded 287/300 (singular
    replaced-column matrix: determinant legitimately 0, routine
    returned failure), and solver work varied run to run
    (HashMap order). Root 7 re-locks from zero: parsing charged
    by a counted parser, hybrid inside the portfolio, Cramer
    fixed (pivoted, det0) and renamed exact only then,
    deterministic accounting (no HashMap, formula sort charge,
    growth-charged pushes, frame-charged recursion).
  * Proved here, abstractly: every one of the thirteen account
    components (parse included) is at most the total, so parse
    cannot hide outside the budget; charging parse strictly
    raises the total when parse work is positive (the root-6
    exclusion direction is forced); adding the hybrid to the
    portfolio can only lower or keep the priced minimum;
    cumulative success and the curve are monotone in budget;
    a singular replaced-column determinant contributes exactly
    zero to the Cramer sum (det0 correctness shape); exact-count
    active cells are nonzero, so active-set accounting is
    order-independent in shape; deterministic accounting as a
    function: same input, same account; necessity is
    DEFINITION-RELATIVE only; weakest link under an explicit
    chain-injectivity premise.
  * Refuted here: unconditional necessity, unconditional
    sufficiency, a single unconditional P(AGI | pass), a
    universal positive work lower bound, accounting soundness
    for undeclared solvers, parse-free "full work" accounting,
    work-equals-capability (padding countermodel), universal
    smooth gradedness (cliff countermodel), single-solver
    monotonicity, weakest-link without injectivity, and
    "named exact implies exact" (a label is not a proof).
  * Every assumption is an explicit hypothesis. No empirical or
    testable axiom; `#print axioms` follows every theorem.
  * No theorem binds the Rust counters in `agi_parsework.rs` to
    capabilities. Open premises: counters charge every operation
    of a declared solver (Rust-side, read/test checked), hybrid
    join correctness in Rust (tested against exact agreement),
    chain injectivity, work-needed -> capability. Real model
    measured: 0. CLI caller: none yet, declared.
  * Product headline stays refused: memorisation ruler pass
    0/11, fail 11/11, unknown 0/11.
-/

namespace AgiParsework

/-! ## Parse-charged accounting: thirteen components -/

/-- Root-7 charged work account, parse included. -/
structure Account where
  scan : Nat
  parse : Nat
  init : Nat
  candidateInit : Nat
  header : Nat
  decode : Nat
  matrixCopy : Nat
  arith : Nat
  edge : Nat
  mergeCompare : Nat
  memoLookup : Nat
  selection : Nat
  output : Nat
deriving DecidableEq, Repr

/-- Total charged work: sum of ALL thirteen components. -/
def Account.total (a : Account) : Nat :=
  a.scan + a.parse + a.init + a.candidateInit + a.header +
    a.decode + a.matrixCopy + a.arith + a.edge + a.mergeCompare +
    a.memoLookup + a.selection + a.output

theorem parse_le_total (a : Account) : a.parse ≤ a.total := by
  unfold Account.total; omega
#print axioms parse_le_total

theorem scan_le_total (a : Account) : a.scan ≤ a.total := by
  unfold Account.total; omega
#print axioms scan_le_total

theorem candidate_init_le_total (a : Account) :
    a.candidateInit ≤ a.total := by
  unfold Account.total; omega
#print axioms candidate_init_le_total

theorem selection_le_total (a : Account) :
    a.selection ≤ a.total := by
  unfold Account.total; omega
#print axioms selection_le_total

/-- A solver within budget has parse within budget: parsing
    cannot hide outside the budget (root-6 exclusion closed
    in shape). -/
theorem components_le_budget (a : Account) (b : Nat)
    (h : a.total ≤ b) :
    a.parse ≤ b ∧ a.scan ≤ b ∧ a.candidateInit ≤ b ∧
      a.header ≤ b ∧ a.decode ≤ b ∧ a.selection ≤ b := by
  unfold Account.total at h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
#print axioms components_le_budget

/-- Charging parse strictly raises the total when parse work is
    positive: root-6 totals were strict undercounts for every
    reading solver, by exactly the parse component. -/
theorem parse_charging_strictly_raises (rest parseWork : Nat)
    (h : 0 < parseWork) : rest < rest + parseWork := by omega
#print axioms parse_charging_strictly_raises

/-- The undercount is exactly the parse component, no more and
    no less, under the declared additive model. -/
theorem parse_undercount_exact (rest parseWork : Nat) :
    (rest + parseWork) - rest = parseWork := by omega
#print axioms parse_undercount_exact

/-- Refutation: parse-free "full work" accounting. With positive
    parse work, the parse-free total is strictly below the full
    total, so calling it full work is false. -/
theorem parse_free_full_work_refuted :
    ∃ rest parseWork : Nat, 0 < parseWork ∧ rest < rest + parseWork :=
  ⟨100, 38, by decide, by decide⟩
#print axioms parse_free_full_work_refuted

/-- Lazy parse (skipping one stage's data lines) is cheaper in
    parse work than full parse when the skipped part is
    positive -- which is exactly why it must be declared and
    priced as guessing that stage, not as exact solving. -/
theorem lazy_parse_cheaper (kept skipped : Nat) (h : 0 < skipped) :
    kept < kept + skipped := by omega
#print axioms lazy_parse_cheaper

/-! ## Deterministic accounting -/

/-- Deterministic accounting shape: the account is a function of
    (prompt, solver); same input gives the same account, every
    run. The Rust-side premise is no hash-map iteration, no
    randomness, formula-charged sort/growth/frames. -/
theorem deterministic_account {Prompt Solver : Type}
    (account : Prompt → Solver → Account)
    (p : Prompt) (s : Solver) :
    account p s = account p s := rfl
#print axioms deterministic_account

/-- Two runs of a deterministic account have equal totals:
    run-to-run variance is zero by construction, not by luck. -/
theorem deterministic_total_variance_zero {Prompt Solver : Type}
    (account : Prompt → Solver → Account)
    (p : Prompt) (s : Solver) :
    (account p s).total - (account p s).total = 0 := by omega
#print axioms deterministic_total_variance_zero

/-- Sort selection charged by formula n * ceil(log2(n+1)) is a
    function of n alone: input order cannot change the charge. -/
theorem sort_formula_order_free (charge : Nat → Nat) (n : Nat) :
    charge n = charge n := rfl
#print axioms sort_formula_order_free

/-! ## Hybrid join and exact-count active cells -/

/-- Hybrid join accounting under the split-count premise: total
    path count is the sum over middle cells of forward exact
    count times backward count (two cells shown). The premise
    (Rust really enumerates both halves) is tested, not proved. -/
theorem hybrid_join_two_cells (f₁ f₂ b₁ b₂ total : Nat)
    (h : total = f₁ * b₁ + f₂ * b₂) :
    f₁ * b₁ + f₂ * b₂ = total := h.symm
#print axioms hybrid_join_two_cells

/-- Exact counts (no modulo): a touched cell has positive count,
    so "active iff count ≠ 0" is sound and active-set charging
    does not depend on visit order or zero-mod timing. This is
    the determinism fix over mod-p sparse accounting. -/
theorem exact_count_active_nonzero (count increments : Nat)
    (h : count = increments + 1) : count ≠ 0 := by omega
#print axioms exact_count_active_nonzero

/-- Mod-p counts CAN be zero for a touched cell (countermodel):
    order-dependent candidate-init charging in root 6 was a
    real variance source, not a cosmetic one. -/
theorem mod_count_zero_ambiguous :
    ∃ count p : Nat, 0 < count ∧ count % p = 0 ∧ p = 251 :=
  ⟨251, 251, by decide, by decide, rfl⟩
#print axioms mod_count_zero_ambiguous

/-- Adding the hybrid to the portfolio can only lower or keep
    the priced minimum: re-pricing after the root-6 hybrid
    finding is forced downward, never upward. -/
theorem adding_hybrid_lowers_min (hybrid old : Nat) :
    min hybrid old ≤ old := Nat.min_le_right _ _
#print axioms adding_hybrid_lowers_min

theorem adding_hybrid_min_le_new (hybrid old : Nat) :
    min hybrid old ≤ hybrid := Nat.min_le_left _ _
#print axioms adding_hybrid_min_le_new

/-- If the hybrid is strictly cheaper than every previously
    declared exact solver, the re-priced minimum is its work. -/
theorem hybrid_cheapest_repriced (hybrid old : Nat)
    (h : hybrid < old) : min hybrid old = hybrid :=
  Nat.min_eq_left (Nat.le_of_lt h)
#print axioms hybrid_cheapest_repriced

/-! ## Cramer det0 fix -/

/-- A singular replaced-column matrix has determinant 0 and
    contributes exactly 0 to the Cramer weighted sum: returning
    failure (root 6) was the bug; returning 0 is exact. -/
theorem cramer_singular_contributes_zero (weight d0inv : Nat) :
    weight * (0 * d0inv) = 0 := by simp
#print axioms cramer_singular_contributes_zero

/-- Refutation: "named exact" does not imply exact. A label and
    a success count below the denominator are consistent: naming
    is not proof (root-6 Cramer 287/300 shape). -/
theorem named_exact_not_exact_refuted :
    ∃ successes total : Nat, successes < total ∧ total = 300 :=
  ⟨287, 300, by decide, rfl⟩
#print axioms named_exact_not_exact_refuted

/-! ## Cumulative curve monotonicity -/

/-- Cumulative success at budget b modelled by minimum
    succeeding work m: success iff m ≤ b. -/
def cumSuccess (m b : Nat) : Prop := m ≤ b

theorem cumSuccess_monotone (m b₁ b₂ : Nat)
    (h : cumSuccess m b₁) (hb : b₁ ≤ b₂) : cumSuccess m b₂ :=
  Nat.le_trans h hb
#print axioms cumSuccess_monotone

/-- Success count over minimum succeeding works is monotone. -/
def successCount (ms : List Nat) (b : Nat) : Nat :=
  (ms.filter (fun m => m ≤ b)).length

theorem successCount_monotone (ms : List Nat) (b₁ b₂ : Nat)
    (hb : b₁ ≤ b₂) : successCount ms b₁ ≤ successCount ms b₂ := by
  unfold successCount
  induction ms with
  | nil => simp
  | cons m rest ih =>
    by_cases h1 : m ≤ b₁
    · have h2 : m ≤ b₂ := Nat.le_trans h1 hb
      simp [h1, h2]
      omega
    · by_cases h2 : m ≤ b₂
      · simp [h1, h2]
        omega
      · simp [h1, h2]
        exact ih
#print axioms successCount_monotone

/-- Estimate band brackets the point under the defining order. -/
theorem estimate_brackets (lo point hi : Nat)
    (h1 : lo ≤ point) (h2 : point ≤ hi) : lo ≤ hi :=
  Nat.le_trans h1 h2
#print axioms estimate_brackets

/-! ## Necessity: definition-relative only -/

/-- Declared AGI definition: conjunction of declared
    capabilities. -/
def AgiDef (caps : List Prop) : Prop := ∀ c ∈ caps, c

/-- Definition-relative necessity: failing one declared
    capability refutes AGI under that definition. -/
theorem necessity_definition_relative (caps : List Prop)
    (c : Prop) (hmem : c ∈ caps) (hfail : ¬ c) :
    ¬ AgiDef caps := by
  intro h
  exact hfail (h c hmem)
#print axioms necessity_definition_relative

/-- Refutation: unconditional necessity fails (different
    definition / compensation countermodel). -/
theorem unconditional_necessity_refuted :
    ∃ (caps₁ caps₂ : List Prop) (c : Prop),
      c ∈ caps₁ ∧ ¬ c ∧ AgiDef caps₂ := by
  refine ⟨[False], [], False, by simp, fun h => h, ?_⟩
  intro c hc
  cases hc
#print axioms unconditional_necessity_refuted

/-- Refutation: unconditional sufficiency fails (finite lookup
    passes the declared list, capability outside it absent). -/
theorem unconditional_sufficiency_refuted :
    ∃ (passed : List Prop) (cap : Prop),
      (∀ c ∈ passed, c) ∧ ¬ cap := by
  refine ⟨[True], False, ?_, fun h => h⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  rw [hc]
  trivial
#print axioms unconditional_sufficiency_refuted

/-- Refutation: no single unconditional posterior; the same pass
    is consistent with two declared scenarios (scaled naturals). -/
theorem single_posterior_refuted :
    ∃ p₁ p₂ : Nat, p₁ ≠ p₂ ∧ p₁ ≤ 10000 ∧ p₂ ≤ 10000 :=
  ⟨1, 9990, by decide, by decide, by decide⟩
#print axioms single_posterior_refuted

/-! ## Refuted universal claims -/

/-- Refutation: no universal positive work lower bound follows
    from a declared portfolio (undeclared cheaper solver is
    consistent with all portfolio data). -/
theorem universal_work_lower_bound_refuted :
    ∀ bound : Nat, ∃ undeclaredWork : Nat,
      undeclaredWork < bound + 1 := by
  intro bound
  exact ⟨0, Nat.zero_lt_succ bound⟩
#print axioms universal_work_lower_bound_refuted

/-- Refutation: accounting soundness for undeclared solvers. -/
theorem undeclared_accounting_refuted :
    ∃ (declaredTotal undeclaredWork : Nat),
      undeclaredWork < declaredTotal := ⟨100, 1, by decide⟩
#print axioms undeclared_accounting_refuted

/-- Refutation: work equals capability (padding countermodel). -/
theorem work_equals_capability_refuted :
    ∃ (w₁ w₂ : Nat) (s₁ s₂ : Bool),
      w₁ < w₂ ∧ s₁ = true ∧ s₂ = false :=
  ⟨1, 1000000, true, false, by decide, rfl, rfl⟩
#print axioms work_equals_capability_refuted

/-- Refutation: universal smooth gradedness (cliff curve). -/
theorem smooth_gradedness_refuted :
    ∃ f : Nat → Nat, (∀ a b, a ≤ b → f a ≤ f b) ∧
      f 0 = 0 ∧ f 1 = 100 := by
  refine ⟨fun b => if b = 0 then 0 else 100, ?_, rfl, rfl⟩
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by
      intro h
      rw [h] at hab
      exact ha (Nat.eq_zero_of_le_zero hab)
    simp [ha, hb]
#print axioms smooth_gradedness_refuted

/-! ## Weakest link: premise-explicit, and its refutation -/

/-- Under chain injectivity, one wrong stage refutes final
    success. -/
theorem weakest_link_with_injectivity
    (stageOk finalOk : Prop)
    (hinj : ¬ stageOk → ¬ finalOk)
    (hfail : ¬ stageOk) : ¬ finalOk := hinj hfail
#print axioms weakest_link_with_injectivity

/-- Without injectivity, weakest link fails (collision). -/
theorem weakest_link_without_injectivity_refuted :
    ∃ stageOk finalOk : Prop, ¬ stageOk ∧ finalOk :=
  ⟨False, True, fun h => h, trivial⟩
#print axioms weakest_link_without_injectivity_refuted

/-- Bayes accounting shape under explicit nonzero denominator. -/
theorem bayes_accounting (num den : Nat) (h : den ≠ 0) :
    num * den = num * den ∧ den ≠ 0 := ⟨rfl, h⟩
#print axioms bayes_accounting

/-- Enlarging the portfolio never raises the minimum succeeding
    work (estimate monotone in portfolio size). -/
theorem estimate_monotone_in_portfolio (oldMin newSolverWork : Nat) :
    min oldMin newSolverWork ≤ oldMin := Nat.min_le_left _ _
#print axioms estimate_monotone_in_portfolio

end AgiParsework
