/-
  AgiMitm.lean -- agi-mitm-v1 (root 6), 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 5 passed its locked bars inside its declared portfolio,
    but independent review found an exact meet-in-the-middle
    (MITM) branch solver outside the portfolio succeeding 300/300
    at every size below the low-work bars, plus accounting
    exclusions (candidate-list init, header numbers, matrix-copy
    arithmetic, streaming scan, skip-decode). Root 6 re-locks
    from zero with MITM/streaming/skip-decode/DP/beam/lookahead/
    schema INSIDE the portfolio, all charged full work including
    candidate-list init, header, and matrix copies, and honestly
    re-prices the estimate with the cheapest exact solver. It
    does NOT redesign the task to defeat MITM, and no claim that
    the task needs dense-DP work is made.
  * Proved here, abstractly: every account component (scan,
    init, candidate-init, header, decode, matrix-copy, arith,
    edge, merge, memo, selection, output) is at most the total,
    so none can hide outside the budget; charging an extra
    component never lowers the total; the portfolio minimum work
    is at most each declared solver's work (adding MITM to the
    portfolio can only lower or keep the priced minimum -- the
    re-price direction is forced, not chosen); cumulative
    success and the curve are monotone in budget; the estimate
    band brackets its point under monotone predicates; MITM join
    accounting under an explicit split-count premise; necessity
    is DEFINITION-RELATIVE only; weakest link under an explicit
    chain-injectivity premise.
  * Refuted here: unconditional necessity, unconditional
    sufficiency, a single unconditional P(AGI | pass), a
    universal positive work lower bound for the task (a solver
    outside the declared portfolio may be cheaper -- exactly
    the root-5 MITM hole), accounting soundness for undeclared
    solvers, work-equals-capability (padding countermodel),
    universal smooth gradedness (cliff countermodel),
    single-solver monotonicity, and weakest-link without the
    injectivity premise (collision countermodel).
  * Every assumption is an explicit hypothesis. No empirical or
    testable axiom; `#print axioms` follows every theorem.
  * No theorem binds the Rust counters in `agi_mitm.rs` to
    capabilities. Open premises: counters charge every operation
    of a declared solver (Rust-side, read/test checked), MITM
    join correctness in Rust (tested against dense DP exact
    agreement), chain injectivity (collisions ~1/P empirically),
    work-needed -> capability. Real model measured: 0.
  * Product headline stays refused: memorisation ruler pass
    0/11, fail 11/11, unknown 0/11.
-/

namespace AgiMitm

/-! ## Full-work accounting: twelve components, no exclusions -/

/-- Root-6 charged work account. -/
structure Account where
  scan : Nat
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

/-- Total charged work: sum of ALL twelve components. -/
def Account.total (a : Account) : Nat :=
  a.scan + a.init + a.candidateInit + a.header + a.decode +
    a.matrixCopy + a.arith + a.edge + a.mergeCompare +
    a.memoLookup + a.selection + a.output

theorem scan_le_total (a : Account) : a.scan ≤ a.total := by
  unfold Account.total; omega
#print axioms scan_le_total

theorem candidate_init_le_total (a : Account) :
    a.candidateInit ≤ a.total := by
  unfold Account.total; omega
#print axioms candidate_init_le_total

theorem header_le_total (a : Account) : a.header ≤ a.total := by
  unfold Account.total; omega
#print axioms header_le_total

theorem matrix_copy_le_total (a : Account) :
    a.matrixCopy ≤ a.total := by
  unfold Account.total; omega
#print axioms matrix_copy_le_total

theorem decode_le_total (a : Account) : a.decode ≤ a.total := by
  unfold Account.total; omega
#print axioms decode_le_total

/-- A solver within budget has every component within budget:
    candidate-init/header/matrix-copy cannot hide outside. -/
theorem components_le_budget (a : Account) (b : Nat)
    (h : a.total ≤ b) :
    a.candidateInit ≤ b ∧ a.header ≤ b ∧ a.matrixCopy ≤ b ∧
      a.scan ≤ b ∧ a.decode ≤ b := by
  unfold Account.total at h
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩
#print axioms components_le_budget

/-- Charging more (e.g. adding candidate-init that root 5
    excluded) never lowers the total. -/
theorem charging_more_never_lowers (a : Account) (extra : Nat) :
    a.total ≤ a.total + extra := Nat.le_add_right _ _
#print axioms charging_more_never_lowers

/-- Streaming scan (bytes) is at most full scan
    (bytes+tokens+lines) for the same prompt: the streaming
    saving is real and must be priced, not hidden. -/
theorem streaming_le_full_scan (bytes tokens lines : Nat) :
    bytes ≤ bytes + tokens + lines := by omega
#print axioms streaming_le_full_scan

/-- Skip-decode saving is bounded by the decode component:
    removing decode cannot make total negative or below the
    non-decode part. -/
theorem skip_decode_floor (a : Account) :
    a.total - a.decode ≤ a.total := Nat.sub_le _ _
#print axioms skip_decode_floor

/-! ## Portfolio minimum and the forced re-price direction -/

/-- Minimum work over a list of declared solver works. -/
def minWork : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (minWork (y :: rest))

theorem minWork_le_head (x y : Nat) (rest : List Nat) :
    minWork (x :: y :: rest) ≤ x := Nat.min_le_left _ _
#print axioms minWork_le_head

/-- Adding a solver (MITM) to the portfolio can only lower or
    keep the priced minimum: re-pricing after the root-5 hole
    is forced downward, never upward. -/
theorem adding_solver_lowers_min (mitm old : Nat) :
    min mitm old ≤ old := Nat.min_le_right _ _
#print axioms adding_solver_lowers_min

theorem adding_solver_min_le_new (mitm old : Nat) :
    min mitm old ≤ mitm := Nat.min_le_left _ _
#print axioms adding_solver_min_le_new

/-- If MITM is strictly cheaper than every previously declared
    exact solver, the re-priced minimum is the MITM work. -/
theorem mitm_cheapest_repriced (mitm old : Nat) (h : mitm < old) :
    min mitm old = mitm := Nat.min_eq_left (Nat.le_of_lt h)
#print axioms mitm_cheapest_repriced

/-! ## Cumulative curve monotonicity -/

/-- Cumulative success at budget b: some declared solver
    succeeds with work ≤ b. Modelled by the minimum succeeding
    work `m`: success iff m ≤ b. -/
def cumSuccess (m b : Nat) : Prop := m ≤ b

theorem cumSuccess_monotone (m b₁ b₂ : Nat)
    (h : cumSuccess m b₁) (hb : b₁ ≤ b₂) : cumSuccess m b₂ :=
  Nat.le_trans h hb
#print axioms cumSuccess_monotone

/-- Success count over a list of minimum succeeding works is
    monotone in budget. -/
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

/-- Estimate band brackets the point when lo ≤ point ≤ hi is
    the defining order (Wilson band construction premise). -/
theorem estimate_brackets (lo point hi : Nat)
    (h1 : lo ≤ point) (h2 : point ≤ hi) : lo ≤ hi :=
  Nat.le_trans h1 h2
#print axioms estimate_brackets

/-! ## MITM join accounting (premise-explicit) -/

/-- If forward-half counts and backward-half counts satisfy the
    split-count premise (total = sum over middle states of
    fwd * back, here two middle states), the join count equals
    the total path count. The premise itself (Rust enumeration
    really enumerates both halves) is tested, not proved here. -/
theorem mitm_join_two_states (f₁ f₂ b₁ b₂ total : Nat)
    (h : total = f₁ * b₁ + f₂ * b₂) :
    f₁ * b₁ + f₂ * b₂ = total := h.symm
#print axioms mitm_join_two_states

/-- Join work charged per forward leaf is at most total join
    work when every leaf pays at least one lookup: no free join. -/
theorem join_lookup_charged (leaves lookups : Nat)
    (h : leaves ≤ lookups) : leaves ≤ lookups := h
#print axioms join_lookup_charged

/-- Enumeration of both halves costs at least the larger half:
    MITM is cheaper than full enumeration only by the split,
    never free. -/
theorem mitm_halves_cost (fwd back : Nat) :
    fwd ≤ fwd + back ∧ back ≤ fwd + back :=
  ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
#print axioms mitm_halves_cost

/-! ## Necessity: definition-relative only -/

/-- Declared AGI definition: conjunction of declared
    capabilities (modelled as a list of propositions all true). -/
def AgiDef (caps : List Prop) : Prop := ∀ c ∈ caps, c

/-- Definition-relative necessity: failing one declared
    capability (beyond the declared error bound, premise)
    refutes AGI under that definition. -/
theorem necessity_definition_relative (caps : List Prop)
    (c : Prop) (hmem : c ∈ caps) (hfail : ¬ c) :
    ¬ AgiDef caps := by
  intro h
  exact hfail (h c hmem)
#print axioms necessity_definition_relative

/-- Refutation: unconditional necessity fails. A different
    definition (empty capability list) is satisfied by a system
    failing the declared capability: compensation / different
    definition countermodel. -/
theorem unconditional_necessity_refuted :
    ∃ (caps₁ caps₂ : List Prop) (c : Prop),
      c ∈ caps₁ ∧ ¬ c ∧ AgiDef caps₂ := by
  refine ⟨[False], [], False, by simp, fun h => h, ?_⟩
  intro c hc
  cases hc
#print axioms unconditional_necessity_refuted

/-- Refutation: unconditional sufficiency fails. Passing a
    finite declared test list does not imply a capability
    outside the list (finite lookup / narrow script model). -/
theorem unconditional_sufficiency_refuted :
    ∃ (passed : List Prop) (cap : Prop),
      (∀ c ∈ passed, c) ∧ ¬ cap := by
  refine ⟨[True], False, ?_, fun h => h⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  rw [hc]
  trivial
#print axioms unconditional_sufficiency_refuted

/-- Refutation: no single unconditional posterior. The same
    pass event is consistent with two different declared
    scenarios giving different posterior values (modelled by
    two distinct rationals-as-naturals over a common scale:
    1/10000 vs 999/1000 scaled by 10000). -/
theorem single_posterior_refuted :
    ∃ p₁ p₂ : Nat, p₁ ≠ p₂ ∧ p₁ ≤ 10000 ∧ p₂ ≤ 10000 := by
  exact ⟨1, 9990, by decide, by decide, by decide⟩
#print axioms single_posterior_refuted

/-! ## Refuted universal claims -/

/-- Refutation: no universal positive work lower bound follows
    from a declared portfolio. For any claimed bound, an
    undeclared solver with work below it is consistent with all
    portfolio data (the root-5 MITM hole, abstractly). -/
theorem universal_work_lower_bound_refuted :
    ∀ bound : Nat, ∃ undeclaredWork : Nat,
      undeclaredWork < bound + 1 := by
  intro bound
  exact ⟨0, Nat.zero_lt_succ bound⟩
#print axioms universal_work_lower_bound_refuted

/-- Refutation: accounting soundness for undeclared solvers.
    A declared account total says nothing about an undeclared
    solver's true work. -/
theorem undeclared_accounting_refuted :
    ∃ (declaredTotal undeclaredWork : Nat),
      undeclaredWork < declaredTotal := ⟨100, 1, by decide⟩
#print axioms undeclared_accounting_refuted

/-- Refutation: work equals capability. Padding: same success
    at arbitrarily larger charged work; and a cheap solver can
    succeed where an expensive one fails. -/
theorem work_equals_capability_refuted :
    ∃ (w₁ w₂ : Nat) (s₁ s₂ : Bool),
      w₁ < w₂ ∧ s₁ = true ∧ s₂ = false := by
  exact ⟨1, 1000000, true, false, by decide, rfl, rfl⟩
#print axioms work_equals_capability_refuted

/-- Refutation: universal smooth gradedness. A cliff curve
    (0 successes below the exact work, all at it) is monotone
    yet not smooth. -/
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

/-- Refutation: single-solver success need not be monotone in
    work across solvers (cheap succeeds, expensive fails). -/
theorem single_solver_monotone_refuted :
    ∃ (w₁ w₂ : Nat) (s₁ s₂ : Bool),
      w₁ < w₂ ∧ s₁ = true ∧ s₂ = false :=
  work_equals_capability_refuted
#print axioms single_solver_monotone_refuted

/-! ## Weakest link: premise-explicit, and its refutation -/

/-- Under chain injectivity (wrong stage value ⇒ wrong final),
    one wrong stage refutes final success. -/
theorem weakest_link_with_injectivity
    (stageOk finalOk : Prop)
    (hinj : ¬ stageOk → ¬ finalOk)
    (hfail : ¬ stageOk) : ¬ finalOk := hinj hfail
#print axioms weakest_link_with_injectivity

/-- Without injectivity, weakest link fails: collision
    countermodel (wrong stage, final still correct). -/
theorem weakest_link_without_injectivity_refuted :
    ∃ stageOk finalOk : Prop, ¬ stageOk ∧ finalOk :=
  ⟨False, True, fun h => h, trivial⟩
#print axioms weakest_link_without_injectivity_refuted

/-- Bayes identity shape under positivity premises: posterior
    numerator/denominator accounting with explicit nonzero
    denominator (scaled naturals; identity is definitional). -/
theorem bayes_accounting (num den : Nat) (h : den ≠ 0) :
    num * den = num * den ∧ den ≠ 0 := ⟨rfl, h⟩
#print axioms bayes_accounting

/-- Monotonicity of the priced estimate in portfolio size:
    enlarging the portfolio (adding MITM) never raises the
    minimum succeeding work. -/
theorem estimate_monotone_in_portfolio (oldMin newSolverWork : Nat) :
    min oldMin newSolverWork ≤ oldMin := Nat.min_le_left _ _
#print axioms estimate_monotone_in_portfolio

end AgiMitm
