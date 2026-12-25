/-
  AdversarialGateFortify2.lean — fortification of the empirical-only
  segments `crates/engine-complexity/tests/diversity_adversarial.rs`,
  `crates/engine-complexity/tests/shortcut_gate_adversarial.rs`, and
  `crates/engine-extensions/tests/correspondence.rs`, modelling the
  governing laws those adversarial suites assert: gate admission,
  batch accounting, variant re-proof, diversity metrics (similarity /
  HHI / duplicate rate / no-data), attack-plan status, and break-report
  thresholds.

  Honest scope: tasks/drawings are abstracted to the predicates the
  gates actually check (cheap-baseline exact solve, uniqueness claim,
  applicable/reproven flags, count distributions). This does NOT prove
  the compiled Rust generator/gate equals the model, and — refuted
  below — gate admission does not prove uniqueness against solvers
  outside the baseline set. Correspondence is by the Rust suites.
-/

namespace AdversarialGateFortify2

/-! ## Shortcut gate admission -/

/-- A task as the gate sees it: which cheap baselines solve it exactly,
    which satisfy all rules with a different drawing (uniqueness
    broken), and whether it is structurally corrupt. -/
structure GateTask where
  exactSolvers : List Nat      -- baseline ids solving exactly
  ruleSatisfiers : List Nat    -- baseline ids satisfying all rules
  corrupt : Bool
deriving Repr

/-- Gate verdict: admitted iff not corrupt and no cheap baseline
    solves exactly. Violations name the exact solvers. -/
def admitted (t : GateTask) : Bool :=
  !t.corrupt && t.exactSolvers.isEmpty

theorem admitted_iff (t : GateTask) :
    admitted t = true ↔ t.corrupt = false ∧ t.exactSolvers = [] := by
  unfold admitted
  simp [List.isEmpty_iff]

/-- Cheap exact solve ⇒ rejected, always
    (`gate_rejects_tasks_a_cheap_baseline_solves_exactly`). -/
theorem cheap_solve_rejected (t : GateTask) {b : Nat}
    (h : b ∈ t.exactSolvers) : admitted t = false := by
  unfold admitted
  have : t.exactSolvers.isEmpty = false := by
    cases hxs : t.exactSolvers with
    | nil => rw [hxs] at h; exact absurd h List.not_mem_nil
    | cons x xs => rfl
  rw [this]; exact Bool.and_false _

/-- Corrupt/degenerate tasks are rejected, never admitted
    (`gate_degenerate_inputs_rejected_not_admitted`). -/
theorem corrupt_rejected (t : GateTask) (h : t.corrupt = true) :
    admitted t = false := by
  unfold admitted; simp [h]

/-- The diversity gate is mandatory: the opt-out flag does not enter
    the admission function on the issuance path
    (`diversity_gate_is_mandatory_even_when_opt_out_requested`). -/
def admittedWithOptOut (_optOut : Bool) (t : GateTask) : Bool :=
  admitted t

theorem opt_out_cannot_admit (t : GateTask) {b : Nat}
    (h : b ∈ t.exactSolvers) :
    admittedWithOptOut true t = false ∧ admittedWithOptOut false t = false :=
  ⟨cheap_solve_rejected t h, cheap_solve_rejected t h⟩

/-- Uniqueness-broken detection: a baseline satisfying all rules with
    a drawing different from the ideal refutes the uniqueness claim,
    whether or not it solves exactly. -/
def uniquenessBroken (t : GateTask) (idealSolver : Nat) : Bool :=
  t.ruleSatisfiers.any (fun b => b != idealSolver)

theorem satisfier_breaks_uniqueness (t : GateTask) {b ideal : Nat}
    (h : b ∈ t.ruleSatisfiers) (hne : b ≠ ideal) :
    uniquenessBroken t ideal = true := by
  unfold uniquenessBroken
  rw [List.any_eq_true]
  exact ⟨b, h, by simp [hne]⟩

/-- Refutation: admission does NOT prove uniqueness. A task no cheap
    baseline solves can still have another rule-satisfying drawing
    (found by a solver outside the baseline set); the gate is a
    necessary filter, not a uniqueness proof. Uniqueness must come
    from the certificate, exactly as the Rust privilege gate requires
    `unique` + propagation separately. -/
theorem admitted_not_unique :
    admitted ⟨[], [], false⟩ = true ∧
    uniquenessBroken ⟨[], [7], false⟩ 0 = true := by decide

/-- Refutation: exact-solve and verdict can disagree on a degenerate
    (empty-ideal) task — content 1.0, verdict 0.0 — while the gate
    still rejects. Modelled: verdict requires a non-empty ideal. -/
def verdict (contentExact idealEmpty : Bool) : Nat :=
  if contentExact && !idealEmpty then 1 else 0

theorem degenerate_exact_verdict_zero :
    verdict true true = 0 ∧ verdict true false = 1 ∧ verdict false false = 0 := by
  decide

/-! ## Batch accounting -/

/-- Partition accounting: every attempted item lands in exactly one
    bucket (`attempted == issued + rejected + errors`,
    `admitted + rejected == n_tasks`,
    `applicable + inapplicable == attempted`). Modelled as counting a
    classification list. -/
def countWhere {α : Type} (p : α → Bool) (l : List α) : Nat :=
  (l.filter p).length

theorem accounting_partition {α : Type} (l : List α) (p : α → Bool) :
    countWhere p l + countWhere (fun x => !p x) l = l.length := by
  unfold countWhere
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : p x = true
    · simp [hp]; omega
    · have hp' : p x = false := by
        cases h : p x with
        | true => exact absurd h hp
        | false => rfl
      simp [hp']; omega

/-- Named violations sum to the per-baseline solve counts: counting
    (task, baseline) pairs by baseline partitions the total. -/
theorem violations_partition (pairs : List (Nat × Nat)) (b : Nat) :
    (pairs.filter (fun p => p.2 == b)).length +
    (pairs.filter (fun p => !(p.2 == b))).length = pairs.length := by
  have h := accounting_partition pairs (fun p => p.2 == b)
  unfold countWhere at h
  exact h

/-- Best-of is really the best: the maximum of a score list bounds
    every element, and is attained. Scores abstracted to Nat
    (per-mille) to keep the law exact. -/
def bestOf : List Nat → Nat
  | [] => 0
  | x :: xs => max x (bestOf xs)

theorem bestOf_bounds (l : List Nat) {x : Nat} (h : x ∈ l) :
    x ≤ bestOf l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    unfold bestOf
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem bestOf_mem (l : List Nat) (h : l ≠ []) : bestOf l ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons y ys ih =>
    unfold bestOf
    by_cases hys : ys = []
    · subst hys; simp [bestOf]
    · have hmem := ih hys
      by_cases hle : bestOf ys ≤ y
      · rw [Nat.max_eq_left hle]; simp
      · rw [Nat.max_eq_right (by omega)]; simp [hmem]

/-- Refutation: best-of over an empty batch is a convention (0), not a
    measurement — the Rust report marks empty batches `no_data` with
    NaN means instead of reading this 0 as a score. -/
theorem bestOf_empty_is_convention : bestOf [] = 0 := rfl

/-! ## Variant audit: re-prove or report, never inherit -/

structure VariantOutcome where
  applicable : Bool
  idealSatisfies : Bool
  reproven : Bool
  invalidReason : Bool   -- a named reason is present
deriving Repr

/-- The audit invariant per outcome: applicable ⇒ ideal satisfies all
    transformed rules; inapplicable ⇒ named reason and not reproven. -/
def outcomeOk (o : VariantOutcome) : Bool :=
  if o.applicable then o.idealSatisfies
  else o.invalidReason && !o.reproven

theorem applicable_ideal_satisfies (o : VariantOutcome)
    (h : outcomeOk o = true) (ha : o.applicable = true) :
    o.idealSatisfies = true := by
  unfold outcomeOk at h; rw [ha] at h; simpa using h

theorem inapplicable_has_reason (o : VariantOutcome)
    (h : outcomeOk o = true) (ha : o.applicable = false) :
    o.invalidReason = true ∧ o.reproven = false := by
  unfold outcomeOk at h; rw [ha] at h
  simp only [Bool.false_eq_true, if_false, Bool.and_eq_true] at h
  exact ⟨h.1, by cases hr : o.reproven with
    | false => rfl
    | true => rw [hr] at h; simp at h⟩

/-- Refutation: applicability does not inherit uniqueness — an
    applicable variant with satisfying ideal can still fail re-proof;
    the audit must report it, and `outcomeOk` alone does not forbid
    it. Re-proof is a separate measured count. -/
theorem applicable_not_reproven_possible :
    outcomeOk ⟨true, true, false, false⟩ = true := rfl

/-! ## Diversity metrics -/

/-- Jaccard similarity on finite sets (as duplicate-free lists),
    scaled by the union size to stay exact: `simNum / simDen`. -/
def interSize (a b : List Nat) : Nat :=
  (a.filter (fun x => x ∈ b)).length

def unionSize (a b : List Nat) : Nat :=
  a.length + b.length - interSize a b

theorem interSize_le_left (a b : List Nat) : interSize a b ≤ a.length := by
  unfold interSize
  exact List.length_filter_le _ _

theorem interSize_le_right (a b : List Nat) (ha : a.Nodup) :
    interSize a b ≤ b.length := by
  unfold interSize
  apply List.Nodup.length_le_of_subset (ha.filter _)
  intro x hx
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2

theorem interSize_le_union (a b : List Nat) (ha : a.Nodup) :
    interSize a b ≤ unionSize a b := by
  unfold unionSize
  have h1 := interSize_le_left a b
  have h2 := interSize_le_right a b ha
  omega

/-- Self-similarity is 1 (numerator = denominator), for duplicate-free
    lists (`similarity(task, task).combined == 1.0`). -/
theorem self_similarity (a : List Nat) (h : a.Nodup) :
    interSize a a = a.length ∧ unionSize a a = a.length := by
  have hinter : interSize a a = a.length := by
    unfold interSize
    rw [List.filter_eq_self.mpr]
    intro x hx
    simp [hx]
  constructor
  · exact hinter
  · unfold unionSize
    rw [hinter]
    omega

/-- Similarity bounds: 0 ≤ inter ≤ union, so the ratio lies in [0,1]
    whenever the union is non-empty. -/
theorem similarity_bounds (a b : List Nat) (ha : a.Nodup) :
    interSize a b ≤ unionSize a b ∧
    (unionSize a b = 0 → interSize a b = 0) := by
  constructor
  · exact interSize_le_union a b ha
  · intro h
    have := interSize_le_union a b ha
    omega

/-- Refutation: without duplicate-freeness the Jaccard bound breaks —
    duplicates inflate the intersection past the union. The Rust
    metric is over sets; feeding it multisets would be a bug. -/
theorem similarity_needs_nodup :
    interSize [1, 1] [1] = 2 ∧ unionSize [1, 1] [1] = 1 := by decide

/-- Refutation: similarity 1 does not imply identical lists — order
    is invisible to the metric. -/
theorem similarity_one_not_identical :
    interSize [1, 2] [2, 1] = unionSize [1, 2] [2, 1] ∧
    ([1, 2] : List Nat) ≠ [2, 1] := by decide

/-- HHI (sum of squared shares), scaled: for counts `cs` with total
    `T`, HHI = Σc² / T². Concentration: one bucket ⇒ HHI 1
    (`concentration_attack_is_detected_not_hidden`). -/
def hhiNum (cs : List Nat) : Nat := (cs.map (fun c => c * c)).sum

theorem hhi_concentrated (n : Nat) : hhiNum [n] = n * n := by
  unfold hhiNum; simp

theorem hhi_le_total_sq (cs : List Nat) :
    hhiNum cs ≤ cs.sum * cs.sum := by
  induction cs with
  | nil => simp [hhiNum]
  | cons c cs ih =>
    unfold hhiNum at *
    simp only [List.map_cons, List.sum_cons] at *
    have h1 : c * c ≤ c * (c + cs.sum) := by
      apply Nat.mul_le_mul_left; omega
    have h2 : cs.sum * cs.sum ≤ cs.sum * (c + cs.sum) := by
      apply Nat.mul_le_mul_left; omega
    have h3 : (c + cs.sum) * (c + cs.sum) =
        c * (c + cs.sum) + cs.sum * (c + cs.sum) := by
      rw [Nat.add_mul]
    omega

/-- Duplicate rate: copies of one item give rate (n-1)/n, i.e.
    `n_unique_exact = 1` of 50 ⇒ duplicate rate 49/50. -/
def duplicateRateNum (n unique : Nat) : Nat := n - unique

theorem concentration_duplicate_rate :
    duplicateRateNum 50 1 = 49 := rfl

/-- Empty batch is no-data, not zero: the mean is `none`, and a
    singleton's uncompared similarity is `none` too
    (`empty_and_singleton_reports_pinned`). -/
def meanOpt : List Nat → Option Nat
  | [] => none
  | l => some (l.sum / l.length)

theorem empty_mean_no_data : meanOpt [] = none := rfl

theorem singleton_mean (x : Nat) : meanOpt [x] = some x := by
  unfold meanOpt; simp

/-- Refutation: reading no-data as 0 would rank an empty batch below
    every measured batch and a singleton as maximally dissimilar to
    itself; the Option type makes that reading unrepresentable. -/
theorem no_data_not_zero : meanOpt [] ≠ some 0 := by decide

/-- Held-out partition never leaks: hash-partition by a predicate is
    disjoint by construction, and issued + held = total. -/
theorem partition_disjoint (l : List Nat) (p : Nat → Bool) {x : Nat}
    (h1 : x ∈ l.filter p) (h2 : x ∈ l.filter (fun y => !p y)) :
    False := by
  simp only [List.mem_filter] at h1 h2
  rw [h1.2] at h2
  simp at h2

/-! ## Correspondence segment: verdict shape, attack plans, break report -/

/-- Verdict shape: ideal passes with verdict exactly 1, any mutation
    fails with verdict exactly 0 — as a function of content equality
    with the proven ideal (abstract shape; Rust checks the grid). -/
def verdictOf (answer ideal : List Nat) : Nat :=
  if answer = ideal then 1 else 0

theorem ideal_passes (ideal : List Nat) : verdictOf ideal ideal = 1 := by
  unfold verdictOf; rw [if_pos rfl]

theorem mutation_fails {answer ideal : List Nat} (h : answer ≠ ideal) :
    verdictOf answer ideal = 0 := by
  unfold verdictOf; rw [if_neg h]

/-- Nested layers conjoin: a nested task passes iff every layer does;
    one failing layer fails the whole. -/
def nestedVerdict (layers : List Bool) : Bool := layers.all id

theorem nested_all_pass (layers : List Bool)
    (h : ∀ l ∈ layers, l = true) : nestedVerdict layers = true := by
  unfold nestedVerdict
  rw [List.all_eq_true]
  intro l hl; simp [h l hl]

theorem nested_one_fail (layers : List Bool) (h : false ∈ layers) :
    nestedVerdict layers = false := by
  unfold nestedVerdict
  rw [List.all_eq_false]
  exact ⟨false, h, by simp⟩

/-- Attack plans never enter the headline, whatever the outcomes. -/
def attackHeadline (_outcomes : List Bool) : Bool := false

theorem attack_never_headline (outcomes : List Bool) :
    attackHeadline outcomes = false := rfl

/-- Attack status trichotomy: flaw found (any failure) beats budget
    exhaustion; all-pass within budget continues. -/
inductive AttackStatus | flawFound | budgetExhausted | continue_
deriving DecidableEq, Repr

def attackStatus (budget : Nat) (outcomes : List Bool) : AttackStatus :=
  if outcomes.any (fun o => !o) then .flawFound
  else if outcomes.length ≥ budget then .budgetExhausted
  else .continue_

theorem flaw_beats_budget :
    attackStatus 3 [true, true, false] = .flawFound := by decide

theorem budget_exhausted_all_pass :
    attackStatus 3 [true, true, true] = .budgetExhausted := by decide

theorem continue_within_budget :
    attackStatus 50 [true, true] = .continue_ := by decide

theorem failures_count (outcomes : List Bool) :
    (outcomes.filter (fun o => !o)).length +
    (outcomes.filter id).length = outcomes.length := by
  have h := accounting_partition outcomes (fun o => !o)
  unfold countWhere at h
  have h2 : outcomes.filter (fun x => !(!x)) = outcomes.filter id := by
    apply List.filter_congr
    intro x _
    cases x <;> rfl
  rw [h2] at h
  exact h

/-- Break report: breaking level is the first failing level; all-pass
    is not broken within range; fail-at-floor breaks at the floor. -/
def breakingLevel : List (Nat × Bool) → Option Nat
  | [] => none
  | (level, ok) :: rest => if ok then breakingLevel rest else some level

theorem break_first_failure :
    breakingLevel [(0, true), (1, true), (2, false), (3, false)] = some 2 := by
  decide

theorem break_all_pass_none :
    breakingLevel [(0, true), (5, true), (10, true)] = none := by decide

theorem break_at_floor :
    breakingLevel [(2, false), (3, false)] = some 2 := by decide

/-- Refutation: breaking level is order-sensitive — an unsorted report
    names the first failure in list order, not the minimum failing
    level. Callers must sort by level (the Rust test feeds sorted
    levels); the function does not sort for them. -/
theorem breaking_level_order_sensitive :
    breakingLevel [(5, false), (2, false)] = some 5 := by decide

/-- Allocation covers exactly the requested count; degenerate ranges
    are empty/singleton, never panic (`break_allocation`). Modelled:
    round-robin over [lo, hi]. -/
def allocation (count lo hi : Nat) : List Nat :=
  if hi < lo then []
  else (List.range count).map (fun i => lo + i % (hi - lo + 1))

theorem allocation_length (count lo hi : Nat) (h : lo ≤ hi) :
    (allocation count lo hi).length = count := by
  unfold allocation
  rw [if_neg (by omega)]
  simp

theorem allocation_in_range (count lo hi : Nat) (h : lo ≤ hi)
    {x : Nat} (hx : x ∈ allocation count lo hi) : lo ≤ x ∧ x ≤ hi := by
  unfold allocation at hx
  rw [if_neg (by omega)] at hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  have hmod : i % (hi - lo + 1) < hi - lo + 1 :=
    Nat.mod_lt _ (by omega)
  omega

theorem allocation_degenerate :
    allocation 0 0 20 = [] ∧ allocation 5 10 3 = [] ∧
    allocation 7 4 4 = [4, 4, 4, 4, 4, 4, 4] := by decide

/-- Allocation spreads: with count ≥ range size every level appears
    (a constant allocation would fail the Rust assertion). -/
theorem allocation_covers (lo hi : Nat) (h : lo ≤ hi) {level : Nat}
    (hl : lo ≤ level ∧ level ≤ hi) :
    level ∈ allocation (hi - lo + 1) lo hi := by
  unfold allocation
  rw [if_neg (by omega)]
  simp only [List.mem_map, List.mem_range]
  refine ⟨level - lo, by omega, ?_⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end AdversarialGateFortify2

#print axioms AdversarialGateFortify2.admitted_iff
#print axioms AdversarialGateFortify2.cheap_solve_rejected
#print axioms AdversarialGateFortify2.corrupt_rejected
#print axioms AdversarialGateFortify2.opt_out_cannot_admit
#print axioms AdversarialGateFortify2.satisfier_breaks_uniqueness
#print axioms AdversarialGateFortify2.admitted_not_unique
#print axioms AdversarialGateFortify2.degenerate_exact_verdict_zero
#print axioms AdversarialGateFortify2.accounting_partition
#print axioms AdversarialGateFortify2.violations_partition
#print axioms AdversarialGateFortify2.bestOf_bounds
#print axioms AdversarialGateFortify2.bestOf_mem
#print axioms AdversarialGateFortify2.bestOf_empty_is_convention
#print axioms AdversarialGateFortify2.applicable_ideal_satisfies
#print axioms AdversarialGateFortify2.inapplicable_has_reason
#print axioms AdversarialGateFortify2.applicable_not_reproven_possible
#print axioms AdversarialGateFortify2.interSize_le_left
#print axioms AdversarialGateFortify2.interSize_le_right
#print axioms AdversarialGateFortify2.interSize_le_union
#print axioms AdversarialGateFortify2.similarity_needs_nodup
#print axioms AdversarialGateFortify2.self_similarity
#print axioms AdversarialGateFortify2.similarity_bounds
#print axioms AdversarialGateFortify2.similarity_one_not_identical
#print axioms AdversarialGateFortify2.hhi_concentrated
#print axioms AdversarialGateFortify2.hhi_le_total_sq
#print axioms AdversarialGateFortify2.concentration_duplicate_rate
#print axioms AdversarialGateFortify2.empty_mean_no_data
#print axioms AdversarialGateFortify2.singleton_mean
#print axioms AdversarialGateFortify2.no_data_not_zero
#print axioms AdversarialGateFortify2.partition_disjoint
#print axioms AdversarialGateFortify2.ideal_passes
#print axioms AdversarialGateFortify2.mutation_fails
#print axioms AdversarialGateFortify2.nested_all_pass
#print axioms AdversarialGateFortify2.nested_one_fail
#print axioms AdversarialGateFortify2.attack_never_headline
#print axioms AdversarialGateFortify2.flaw_beats_budget
#print axioms AdversarialGateFortify2.budget_exhausted_all_pass
#print axioms AdversarialGateFortify2.continue_within_budget
#print axioms AdversarialGateFortify2.failures_count
#print axioms AdversarialGateFortify2.break_first_failure
#print axioms AdversarialGateFortify2.break_all_pass_none
#print axioms AdversarialGateFortify2.break_at_floor
#print axioms AdversarialGateFortify2.breaking_level_order_sensitive
#print axioms AdversarialGateFortify2.allocation_length
#print axioms AdversarialGateFortify2.allocation_in_range
#print axioms AdversarialGateFortify2.allocation_degenerate
#print axioms AdversarialGateFortify2.allocation_covers
