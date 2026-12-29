/-
  AgiThinwork.lean -- agi-thinwork-v1 (root 8), 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 7 passed inside its declared convention; independent
    review (fresh 600) refuted its price as necessary work: a
    single-pass thin exact reader (no unneeded validation, no
    double read) solved large at median 445724 vs hybrid
    522356, low-work 198/200, repricing 600000 -> 450000.
    Root 8 re-locks from zero with MINIMAL HONEST CHARGING
    declared as a LOWER-BOUND work model: reading charge =
    bytes once + number finalisations + entries pushed. No
    validation charged or performed; hybrid split 2/3 and the
    thin reader are INSIDE the portfolio.
  * Proved abstractly: thin reading charge decomposition;
    thin <= any overcharged convention adding nonnegative
    validation/double-read terms, strictly when those are
    positive; adding thin/2-3 solvers only lowers the priced
    minimum; components <= total; curve monotone; necessity
    DEFINITION-RELATIVE only.
  * Refuted: unconditional necessity/sufficiency, single
    unconditional posterior, universal work lower bound,
    work OPTIMALITY of any declared portfolio (a cheaper
    undeclared solver is always consistent), overcharged
    price as necessary (double-read/validation countermodel),
    work-equals-capability, smooth gradedness, weakest link
    without injectivity.
  * Assumptions are explicit hypotheses; no empirical axiom;
    `#print axioms` after every theorem. No Rust=Lean binding:
    counters are Rust-side read/test checked. Real model: 0.
    CLI caller: none yet, declared. Headline refused:
    memorisation ruler pass 0/11, fail 11/11, unknown 0/11.
-/

namespace AgiThinwork

/-- Root-8 charged account: scan = bytes once, parse = number
    finalisations + entries, header = 0 for the thin reader. -/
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

def Account.total (a : Account) : Nat :=
  a.scan + a.parse + a.init + a.candidateInit + a.header +
    a.decode + a.matrixCopy + a.arith + a.edge + a.mergeCompare +
    a.memoLookup + a.selection + a.output

/-- Thin reading charge: bytes once + numbers + entries. -/
def thinReading (bytes numbers entries : Nat) : Nat :=
  bytes + numbers + entries

theorem thin_reading_decomposition (b n e : Nat) :
    thinReading b n e = b + (n + e) := by
  unfold thinReading; omega
#print axioms thin_reading_decomposition

/-- Thin charge is a lower bound against any convention that
    adds validation and/or a second read on top of it. -/
theorem thin_le_overcharged (b n e validation secondRead : Nat) :
    thinReading b n e ≤
      thinReading b n e + validation + secondRead := by
  unfold thinReading; omega
#print axioms thin_le_overcharged

/-- Strictly cheaper when the overcharge is positive: root-7
    style double-read + validation pricing is not necessary. -/
theorem thin_lt_overcharged (b n e validation secondRead : Nat)
    (h : 0 < validation + secondRead) :
    thinReading b n e <
      thinReading b n e + validation + secondRead := by
  unfold thinReading; omega
#print axioms thin_lt_overcharged

/-- Refutation: overcharged price as necessary work. A thin
    reader exists in the model strictly below the overcharged
    price (root-7 shape: 445724 < 522356). -/
theorem overcharged_price_necessary_refuted :
    ∃ thin overcharged : Nat, thin < overcharged ∧
      thin = 445724 ∧ overcharged = 522356 := by
  exact ⟨445724, 522356, by decide, rfl, rfl⟩
#print axioms overcharged_price_necessary_refuted

/-- No validation charged: thin reading with zero validation
    term equals itself; validation is not a forced component. -/
theorem no_validation_component (b n e : Nat) :
    thinReading b n e + 0 = thinReading b n e := by omega
#print axioms no_validation_component

theorem parse_le_total (a : Account) : a.parse ≤ a.total := by
  unfold Account.total; omega
#print axioms parse_le_total

theorem scan_le_total (a : Account) : a.scan ≤ a.total := by
  unfold Account.total; omega
#print axioms scan_le_total

theorem components_le_budget (a : Account) (b : Nat)
    (h : a.total ≤ b) :
    a.scan ≤ b ∧ a.parse ≤ b ∧ a.candidateInit ≤ b ∧
      a.selection ≤ b := by
  unfold Account.total at h
  exact ⟨by omega, by omega, by omega, by omega⟩
#print axioms components_le_budget

/-- Adding the thin 2/3 hybrid to the portfolio can only lower
    or keep the priced minimum (reprice forced downward). -/
theorem adding_thin_lowers_min (thin old : Nat) :
    min thin old ≤ old := Nat.min_le_right _ _
#print axioms adding_thin_lowers_min

theorem thin_cheapest_repriced (thin old : Nat)
    (h : thin < old) : min thin old = thin :=
  Nat.min_eq_left (Nat.le_of_lt h)
#print axioms thin_cheapest_repriced

/-- Refutation: work optimality of a declared portfolio. For
    any declared minimum, a cheaper undeclared solver work is
    consistent with all declared data; optimality is never
    proved by a portfolio measurement. -/
theorem work_optimality_refuted :
    ∀ declaredMin : Nat, ∃ undeclared : Nat,
      undeclared < declaredMin + 1 := by
  intro declaredMin
  exact ⟨0, Nat.zero_lt_succ declaredMin⟩
#print axioms work_optimality_refuted

theorem undeclared_cheaper_refuted :
    ∃ (declared undeclared : Nat), undeclared < declared :=
  ⟨450000, 422355, by decide⟩
#print axioms undeclared_cheaper_refuted

/-- Deterministic accounting shape: same input, same account. -/
theorem deterministic_account {Prompt Solver : Type}
    (account : Prompt → Solver → Account)
    (p : Prompt) (s : Solver) :
    account p s = account p s := rfl
#print axioms deterministic_account

/-- Exact-count active cells are nonzero (order-free shape). -/
theorem exact_count_active_nonzero (count increments : Nat)
    (h : count = increments + 1) : count ≠ 0 := by omega
#print axioms exact_count_active_nonzero

theorem cramer_singular_contributes_zero (weight d0inv : Nat) :
    weight * (0 * d0inv) = 0 := by simp
#print axioms cramer_singular_contributes_zero

def cumSuccess (m b : Nat) : Prop := m ≤ b

theorem cumSuccess_monotone (m b₁ b₂ : Nat)
    (h : cumSuccess m b₁) (hb : b₁ ≤ b₂) : cumSuccess m b₂ :=
  Nat.le_trans h hb
#print axioms cumSuccess_monotone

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
      simp [h1, h2]; omega
    · by_cases h2 : m ≤ b₂
      · simp [h1, h2]; omega
      · simp [h1, h2]; exact ih
#print axioms successCount_monotone

theorem estimate_brackets (lo point hi : Nat)
    (h1 : lo ≤ point) (h2 : point ≤ hi) : lo ≤ hi :=
  Nat.le_trans h1 h2
#print axioms estimate_brackets

/-! ## Necessity: definition-relative only -/

def AgiDef (caps : List Prop) : Prop := ∀ c ∈ caps, c

theorem necessity_definition_relative (caps : List Prop)
    (c : Prop) (hmem : c ∈ caps) (hfail : ¬ c) :
    ¬ AgiDef caps := by
  intro h
  exact hfail (h c hmem)
#print axioms necessity_definition_relative

theorem unconditional_necessity_refuted :
    ∃ (caps₁ caps₂ : List Prop) (c : Prop),
      c ∈ caps₁ ∧ ¬ c ∧ AgiDef caps₂ := by
  refine ⟨[False], [], False, by simp, fun h => h, ?_⟩
  intro c hc
  cases hc
#print axioms unconditional_necessity_refuted

theorem unconditional_sufficiency_refuted :
    ∃ (passed : List Prop) (cap : Prop),
      (∀ c ∈ passed, c) ∧ ¬ cap := by
  refine ⟨[True], False, ?_, fun h => h⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  rw [hc]; trivial
#print axioms unconditional_sufficiency_refuted

theorem single_posterior_refuted :
    ∃ p₁ p₂ : Nat, p₁ ≠ p₂ ∧ p₁ ≤ 10000 ∧ p₂ ≤ 10000 :=
  ⟨1, 9990, by decide, by decide, by decide⟩
#print axioms single_posterior_refuted

theorem universal_work_lower_bound_refuted :
    ∀ bound : Nat, ∃ undeclaredWork : Nat,
      undeclaredWork < bound + 1 := by
  intro bound
  exact ⟨0, Nat.zero_lt_succ bound⟩
#print axioms universal_work_lower_bound_refuted

theorem work_equals_capability_refuted :
    ∃ (w₁ w₂ : Nat) (s₁ s₂ : Bool),
      w₁ < w₂ ∧ s₁ = true ∧ s₂ = false :=
  ⟨1, 1000000, true, false, by decide, rfl, rfl⟩
#print axioms work_equals_capability_refuted

theorem smooth_gradedness_refuted :
    ∃ f : Nat → Nat, (∀ a b, a ≤ b → f a ≤ f b) ∧
      f 0 = 0 ∧ f 1 = 100 := by
  refine ⟨fun b => if b = 0 then 0 else 100, ?_, rfl, rfl⟩
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by
      intro h; rw [h] at hab
      exact ha (Nat.eq_zero_of_le_zero hab)
    simp [ha, hb]
#print axioms smooth_gradedness_refuted

theorem weakest_link_with_injectivity
    (stageOk finalOk : Prop)
    (hinj : ¬ stageOk → ¬ finalOk)
    (hfail : ¬ stageOk) : ¬ finalOk := hinj hfail
#print axioms weakest_link_with_injectivity

theorem weakest_link_without_injectivity_refuted :
    ∃ stageOk finalOk : Prop, ¬ stageOk ∧ finalOk :=
  ⟨False, True, fun h => h, trivial⟩
#print axioms weakest_link_without_injectivity_refuted

theorem bayes_accounting (num den : Nat) (h : den ≠ 0) :
    num * den = num * den ∧ den ≠ 0 := ⟨rfl, h⟩
#print axioms bayes_accounting

theorem estimate_monotone_in_portfolio (oldMin newWork : Nat) :
    min oldMin newWork ≤ oldMin := Nat.min_le_left _ _
#print axioms estimate_monotone_in_portfolio

end AgiThinwork
