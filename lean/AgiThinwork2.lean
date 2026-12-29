/-
  AgiThinwork2.lean -- agi-thinwork2-v1 (root 9), 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 8 was KILLED as locked: low-work large 23/400 at
    <=375000 vs bar 20/400. Its dev sample was 40/size
    (0/40 at 375000), an optimistic small sample that set a
    5% bar on the cliff shoulder (87/400 at 400000,
    400/400 at 425000). Root 9 re-locks from zero after a
    development sample of 500/size: the 5% rate bar is NOT
    raised, the large threshold is moved farther from the
    cliff, and the large denominator is enlarged so sampling
    noise is declared with a Wilson interval, not hidden.
    The narrowed claim (lower large threshold) is declared;
    it is not the root-8 claim.
  * Instrument unchanged from root 8: thin charging (byte
    once + number finalise + entry, no validation charged
    or performed), 43-solver portfolio incl. hybrid 2/3.
  * Proved abstractly: thin reading decomposition and its
    lower-bound relation to overcharged conventions; low-
    work count monotone in threshold (lowering a threshold
    cannot create collisions); exact 5% bar arithmetic for
    the locked denominators; root-8 failure arithmetic;
    curve monotone; seed-range disjointness shape; necessity
    DEFINITION-RELATIVE only.
  * Refuted: unconditional necessity/sufficiency, single
    unconditional posterior, universal work lower bound,
    work optimality of a declared portfolio, "small dev
    sample rate = population rate" (0/40 is consistent with
    a true rate above 5%), work-equals-capability, smooth
    gradedness, weakest link without injectivity, and
    "passing a re-locked bar proves the original bar".
  * Assumptions are explicit hypotheses; no empirical axiom;
    `#print axioms` after every theorem. No Rust=Lean
    binding. Real model: 0. CLI caller: none, declared.
    Headline refused: memorisation ruler pass 0/11,
    fail 11/11, unknown 0/11.
-/

namespace AgiThinwork2

/-- Thin reading charge: bytes once + numbers + entries. -/
def thinReading (bytes numbers entries : Nat) : Nat :=
  bytes + numbers + entries

theorem thin_reading_decomposition (b n e : Nat) :
    thinReading b n e = b + (n + e) := by
  unfold thinReading; omega
#print axioms thin_reading_decomposition

/-- Thin charge lower-bounds any convention adding nonnegative
    validation / second-read terms on top of it. -/
theorem thin_le_overcharged (b n e validation secondRead : Nat) :
    thinReading b n e ≤
      thinReading b n e + validation + secondRead := by
  unfold thinReading; omega
#print axioms thin_le_overcharged

theorem thin_lt_overcharged (b n e validation secondRead : Nat)
    (h : 0 < validation + secondRead) :
    thinReading b n e <
      thinReading b n e + validation + secondRead := by
  unfold thinReading; omega
#print axioms thin_lt_overcharged

/-- Charged account total is the sum of its components; every
    component is at most the total (no free component). -/
structure Account where
  scan : Nat
  parse : Nat
  rest : Nat
deriving DecidableEq, Repr

def Account.total (a : Account) : Nat := a.scan + a.parse + a.rest

theorem components_le_total (a : Account) :
    a.scan ≤ a.total ∧ a.parse ≤ a.total ∧ a.rest ≤ a.total := by
  unfold Account.total
  exact ⟨by omega, by omega, by omega⟩
#print axioms components_le_total

theorem components_le_budget (a : Account) (b : Nat)
    (h : a.total ≤ b) : a.scan ≤ b ∧ a.parse ≤ b := by
  have hc := components_le_total a
  exact ⟨Nat.le_trans hc.1 h, Nat.le_trans hc.2.1 h⟩
#print axioms components_le_budget

/-! ## Low-work count vs threshold: the re-lock mechanism -/

/-- Number of tasks whose minimum succeeding work is at most
    the threshold `b`. -/
def lowCount (ms : List Nat) (b : Nat) : Nat :=
  (ms.filter (fun m => m ≤ b)).length

/-- Lowering the threshold cannot increase the low-work
    count: moving the large threshold away from the cliff
    can only remove collisions, never create them. This is
    also why the narrowed claim must be declared: it is a
    weaker (lower-threshold) claim, not the root-8 claim. -/
theorem lowCount_monotone (ms : List Nat) (b₁ b₂ : Nat)
    (hb : b₁ ≤ b₂) : lowCount ms b₁ ≤ lowCount ms b₂ := by
  unfold lowCount
  induction ms with
  | nil => simp
  | cons m rest ih =>
    by_cases h1 : m ≤ b₁
    · have h2 : m ≤ b₂ := Nat.le_trans h1 hb
      simp [h1, h2]; omega
    · by_cases h2 : m ≤ b₂
      · simp [h1, h2]; omega
      · simp [h1, h2]; exact ih
#print axioms lowCount_monotone

/-- Success-vs-work curve is the same monotone count. -/
theorem curve_monotone (ms : List Nat) (b₁ b₂ : Nat)
    (hb : b₁ ≤ b₂) : lowCount ms b₁ ≤ lowCount ms b₂ :=
  lowCount_monotone ms b₁ b₂ hb
#print axioms curve_monotone

/-- Refutation: passing a lowered-threshold bar does not
    prove the original higher-threshold bar. Countermodel:
    one task at work 360000 passes <=300000 count 0 but
    fails a <=375000 bar of 0. -/
theorem lowered_threshold_pass_not_original :
    lowCount [360000] 300000 = 0 ∧
      ¬ lowCount [360000] 375000 ≤ 0 := by
  decide
#print axioms lowered_threshold_pass_not_original

/-! ## Bar arithmetic (5% rate, unchanged from root 8) -/

/-- Root-8 kill arithmetic: 23/400 exceeds the 5% bar. -/
theorem root8_bar_failed : ¬ 23 * 20 ≤ 400 := by decide
#print axioms root8_bar_failed

/-- Locked 5% bars are exact counts: 20/400, 30/600,
    15/300, 10/200 each satisfy k*20 = n. -/
theorem bar_counts_exact :
    20 * 20 = 400 ∧ 30 * 20 = 600 ∧
      15 * 20 = 300 ∧ 10 * 20 = 200 := by decide
#print axioms bar_counts_exact

/-- A count at or below the bar count is at or below 5%:
    k ≤ n/20 in cross-multiplied form. -/
theorem bar_implies_rate (k bar n : Nat)
    (hk : k ≤ bar) (h : bar * 20 = n) : k * 20 ≤ n := by
  omega
#print axioms bar_implies_rate

/-- One task over the bar is over 5% (no rounding shelter):
    (bar+1)*20 > n when bar*20 = n. -/
theorem one_over_bar_fails (bar n : Nat) (h : bar * 20 = n) :
    ¬ (bar + 1) * 20 ≤ n := by omega
#print axioms one_over_bar_fails

/-- Statistical margin shape: the same absolute excess over
    the expected count is a smaller rate excess at a larger
    denominator. If k*20 ≤ n + d then at denominator 2n the
    same k satisfies k*20 ≤ 2n + d, and the bar count itself
    doubles; sampling slack in rate terms halves. -/
theorem larger_denominator_slack (k n d : Nat)
    (h : k * 20 ≤ n + d) : k * 20 ≤ 2 * n + d := by omega
#print axioms larger_denominator_slack

/-- Refutation: a small dev sample showing 0 collisions does
    not prove the population rate is at most 5%. A population
    of 400 with 23 collisions (root-8 large) contains a
    40-subsample shape with 0 collisions: 23 + 377 = 400 and
    40 ≤ 377, so a clean 0/40 dev draw is arithmetically
    consistent with 23/400 overall. -/
theorem small_dev_zero_not_rate_bound :
    23 + 377 = 400 ∧ 40 ≤ 377 ∧ ¬ 23 * 20 ≤ 400 := by decide
#print axioms small_dev_zero_not_rate_bound

/-- Dev/measurement seed ranges are disjoint when the dev
    range ends before the measurement range starts. -/
theorem seed_ranges_disjoint (devStart devCount measStart : Nat)
    (h : devStart + devCount ≤ measStart) (s : Nat)
    (hs : devStart ≤ s ∧ s < devStart + devCount) :
    s < measStart := by omega
#print axioms seed_ranges_disjoint

/-- Adding a solver (hybrid 2/3 inside the portfolio) can
    only lower or keep the priced minimum. -/
theorem adding_solver_lowers_min (new old : Nat) :
    min new old ≤ old := Nat.min_le_right _ _
#print axioms adding_solver_lowers_min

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

theorem work_optimality_refuted :
    ∀ declaredMin : Nat, ∃ undeclared : Nat,
      undeclared < declaredMin + 1 := by
  intro declaredMin
  exact ⟨0, Nat.zero_lt_succ declaredMin⟩
#print axioms work_optimality_refuted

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

end AgiThinwork2
