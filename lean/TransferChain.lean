/-
  INTEGRATED INTO PRODUCT 2026-12-21 (heartbeat rung 23:16 Cairo, team A).
  Provenance: copied verbatim below this header from the isolated file
  ~/workspace/mizan-transfer-chain-20261221/lean/TransferChain.lean
  (source SHA-256 9efc39276f2516323e276f78fed9ab9f526f57da72bb408f48ada5cf71ad8e90).
  Reason: 9 cited theorems in proof-map/premise-registry.json.
  Integration proves only that this file is now in the product corpus
  and compiles there; it does not prove any premise true of a real
  model, and it does not prove Rust code equals this Lean model.
-/
/-
TransferChain.lean — Team A (Lean formalization), 2026-12-21.

Hypothesis under examination (Mohamed's transfer-chain hypothesis):
no single test measures general intelligence; capabilities transfer to
nearby capabilities; near task -> neighbour -> farther, a sequential
chain/graph so that all affect all; multi-executive-capability tasks plus
GRPO training force general improvement across domains, with no
growth-in-one / collapse-in-another, because far improvement requires
near improvements sequentially.

HONEST FRAMING.  Everything below is conditional mathematics about an
abstract capability vector `c : Nat -> Rat`, abstract task loadings, and
abstract per-edge transfer premises.  It does NOT prove that Mizan (or
any engine) measures general intelligence.  The following remain
empirical and are NOT established here:
  * that real capabilities form such a chain/graph with these loadings;
  * that real per-edge transfer strengths `a` are bounded away from 0,
    or that real negative transfer / leak `e` is small;
  * that real GRPO training obeys a min/floor aggregate rather than a
    compensating sum aggregate;
  * hH (held-out performance is general capability, not narrow skill or
    memorization), which stays an explicitly unproven premise.

Relation to prior work (read-only background, not edited here):
Identification / ConditionalIdentification prove conditional
identification with hH as an empirical premise; FinalTraining refutes
absolute no-side-effect training and leaves only a conditional boundary;
GeneralTrainingNecessity shows bounded narrow channels force general
gain; BundleJoint refutes an unconditional joint score and exhibits a
common shortcut blind spot.  The new content here is: path composition
of per-edge transfer bounds, identification from below by overlapping
min-loaded chain tasks, and aggregate-reward forcing vs refutation
(min/floor aggregates force; sum aggregates compensate).

Each premise is shown load-bearing by an explicit counterexample:
dropping min-loading (sum task compensates), dropping connectivity
(disconnected components do not propagate), dropping the per-edge lower
bound (one zero-strength directed edge breaks the chain), dropping the
no-negative-transfer bound (large leak kills the gain in one step),
dropping the min-aggregate (sum reward rises while a neighbour task
and a capability collapse), and decay: with strength 1/2 the far gain
after 10 steps is exactly 1/1024 in the equality model, so decay is
real, not proof weakness.

Lean 4.36 core only.  No Mathlib, no sorry/admit/native_decide, no
empirical axioms.  `#print axioms` for the main theorems is at the end.
-/

namespace TransferChain

/-! ## Definitions -/

/-- Chain task `i` loads capabilities `i` and `i+1` with a min gate:
both loaded capabilities are necessary (multi-capability necessary gate). -/
def chainTask (c : Nat -> Rat) (i : Nat) : Rat :=
  min (c i) (c (i + 1))

/-- Compensating (weighted-sum / average) loading of the same two
capabilities, for the refutation that sum-loading does not force each. -/
def sumTask (c : Nat -> Rat) (i : Nat) : Rat :=
  (c i + c (i + 1)) / 2

/-- Product loading of the same two capabilities. -/
def prodTask (c : Nat -> Rat) (i : Nat) : Rat :=
  c i * c (i + 1)

/-- A three-capability min-loaded task (multi-executive loading). -/
def task3 (c : Nat -> Rat) (i : Nat) : Rat :=
  min (c i) (min (c (i + 1)) (c (i + 2)))

/-- Min aggregate over chain tasks `0 .. n` (the `R_min` reward shape). -/
def taskMin (c : Nat -> Rat) : Nat -> Rat
  | 0 => chainTask c 0
  | n + 1 => min (taskMin c n) (chainTask c (n + 1))

/-- Sum aggregate over chain tasks `0 .. n` (the `R_sum` reward shape). -/
def taskSum (c : Nat -> Rat) : Nat -> Rat
  | 0 => chainTask c 0
  | n + 1 => taskSum c n + chainTask c (n + 1)

/-- Sum of `g 0 .. g n`. -/
def sumUpTo (g : Nat -> Rat) : Nat -> Rat
  | 0 => g 0
  | n + 1 => sumUpTo g n + g (n + 1)

/-- Geometric leak accumulator: `geom a n = 1 + a + ... + a^(n-1)`,
defined by the recurrence `geom a (n+1) = a * geom a n + 1`. -/
def geom (a : Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 => a * geom a n + 1

/-- Mixed reward `R_min + eps * R_sum` over tasks `0 .. n`. -/
def mixedReward (eps : Rat) (c : Nat -> Rat) (n : Nat) : Rat :=
  taskMin c n + eps * taskSum c n

/-! ## 1. Min-loaded chain tasks identify capabilities from below -/

/-- A min-loaded task succeeding at level `s` forces BOTH loaded
capabilities to be at least `s`.  This is the necessary gate. -/
theorem task_ge_forces_both {c : Nat -> Rat} {i : Nat} {s : Rat}
    (h : s <= chainTask c i) : s <= c i ∧ s <= c (i + 1) := by
  unfold chainTask at h
  constructor <;> grind

/-- Upper identification is exactly one-sided: a min-loaded task at
most `s` forces AT LEAST ONE loaded capability to be at most `s`.
(Not both — see `task_le_not_both`.) -/
theorem task_le_forces_one {c : Nat -> Rat} {i : Nat} {s : Rat}
    (h : chainTask c i <= s) : c i <= s ∨ c (i + 1) <= s := by
  unfold chainTask at h
  grind

/-- The upper statement cannot be strengthened to "both": task success
`0` is compatible with the second capability being `10`. -/
theorem task_le_not_both :
    ∃ c : Nat -> Rat, chainTask c 0 <= 0 ∧ ¬ (c 0 <= 0 ∧ c 1 <= 0) := by
  refine ⟨fun i => if i = 0 then 0 else 10, ?_, ?_⟩ <;>
    simp [chainTask] <;> grind

/-- Overlapping chain identification from below: if every chain task
`0 .. n` succeeds at level at least `s`, then EVERY capability
`0 .. n+1` is at least `s`.  Overlap is what propagates the floor
along the whole vector. -/
theorem chain_all_ge {c : Nat -> Rat} {s : Rat} :
    ∀ n : Nat, (∀ i : Nat, i <= n -> s <= chainTask c i) ->
      ∀ j : Nat, j <= n + 1 -> s <= c j := by
  intro n
  induction n with
  | zero =>
    intro h j hj
    have h0 := task_ge_forces_both (h 0 (Nat.le_refl 0))
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact h0.1
    · exact h0.2
  | succ n ih =>
    intro h j hj
    by_cases hj2 : j <= n + 1
    · exact ih (fun i hi => h i (by omega)) j hj2
    · have hjeq : j = n + 2 := by omega
      subst hjeq
      exact (task_ge_forces_both (h (n + 1) (Nat.le_refl (n + 1)))).2

/-- Tightness: the chain floor cannot be improved in general.  The
constant vector `s` has every task exactly `s` and every capability
exactly `s`, so no conclusion `s < c j` is available. -/
theorem chain_floor_tight (s : Rat) :
    ∃ c : Nat -> Rat,
      (∀ i : Nat, chainTask c i = s) ∧ (∀ j : Nat, c j = s) := by
  exact ⟨fun _ => s, fun _ => by unfold chainTask; grind, fun _ => rfl⟩

/-- One task does not identify far capabilities: task `0` at level `10`
is compatible with capability `5` being `0`.  Connectivity/overlap
along the whole path is load-bearing. -/
theorem single_task_not_far :
    ∃ c : Nat -> Rat, 10 <= chainTask c 0 ∧ c 5 = 0 ∧ ¬ (10 <= c 5) := by
  refine ⟨fun i => if i <= 1 then 10 else 0, ?_, ?_, ?_⟩ <;>
    simp [chainTask] <;> grind

/-- Three-capability min loading forces all three loaded capabilities. -/
theorem task3_ge_forces_all {c : Nat -> Rat} {i : Nat} {s : Rat}
    (h : s <= task3 c i) :
    s <= c i ∧ s <= c (i + 1) ∧ s <= c (i + 2) := by
  unfold task3 at h
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## 2. Sum loading compensates; product loading needs bounds -/

/-- Sum/average loading does NOT force each capability: average success
`10` is compatible with the second capability being exactly `0`
(the first compensates at `20`).  Min-style loading is load-bearing. -/
theorem sum_task_compensates :
    ∃ c : Nat -> Rat, 10 <= sumTask c 0 ∧ c 1 = 0 ∧ ¬ (10 <= c 1) := by
  refine ⟨fun i => if i = 1 then 0 else 20, ?_, ?_, ?_⟩ <;>
    simp [sumTask] <;> grind

/-- Even a whole overlapping chain of sum-loaded tasks does not force
each capability: tasks `0` and `1` both average `10`, yet capability
`1` is `0`.  Hence the universal claim "sum-chain success forces every
capability" is false. -/
theorem sum_chain_not_force :
    ¬ ∀ c : Nat -> Rat,
        (∀ i : Nat, i <= 1 -> 10 <= sumTask c i) -> 10 <= c 1 := by
  intro h
  have hc : ∀ i : Nat, i <= 1 ->
      10 <= sumTask (fun j => if j = 1 then (0 : Rat) else 20) i := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [sumTask] <;> grind
  have := h _ hc
  simp at this
  grind

/-- Product loading DOES force each capability, but only inside the
unit box: if `0 <= a <= 1`, `0 <= b <= 1` and `s <= a * b`, then
`s <= a` and `s <= b`. -/
theorem prod_task_forces_in_unit_box {c : Nat -> Rat} {i : Nat} {s : Rat}
    (ha0 : 0 <= c i) (ha1 : c i <= 1)
    (hb0 : 0 <= c (i + 1)) (hb1 : c (i + 1) <= 1)
    (h : s <= prodTask c i) : s <= c i ∧ s <= c (i + 1) := by
  unfold prodTask at h
  have h1 : c i * c (i + 1) <= c i := by
    have := Rat.mul_le_mul_of_nonneg_left hb1 ha0
    grind
  have h2 : c i * c (i + 1) <= c (i + 1) := by
    have := Rat.mul_le_mul_of_nonneg_right ha1 hb0
    grind
  constructor <;> grind

/-- Without the unit-box bounds, product loading compensates too:
product `10` is compatible with the second capability being `1/10`.
The bounds in `prod_task_forces_in_unit_box` are load-bearing. -/
theorem prod_task_compensates_without_bounds :
    ∃ c : Nat -> Rat,
      10 <= prodTask c 0 ∧ c 1 = 1 / 10 ∧ ¬ (10 <= c 1) := by
  refine ⟨fun i => if i = 1 then 1 / 10 else 100, ?_, ?_, ?_⟩ <;>
    simp [prodTask] <;> grind

/-! ## 3. Transfer propagation along a path, with decay and leak -/

theorem geom_nonneg {a : Rat} (ha : 0 <= a) : ∀ n : Nat, 0 <= geom a n := by
  intro n
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    show 0 <= a * geom a n + 1
    have := Rat.mul_nonneg ha ih
    grind

/-- For `0 <= a <= 1`, the geometric leak accumulator is at most `n`. -/
theorem geom_le {a : Rat} (ha0 : 0 <= a) (ha1 : a <= 1) :
    ∀ n : Nat, geom a n <= (n : Rat) := by
  intro n
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have hprod : a * geom a n <= geom a n := by
      have := Rat.mul_le_mul_of_nonneg_right ha1 (geom_nonneg ha0 n)
      grind
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    show geom a (n + 1) <= ((n + 1 : Nat) : Rat)
    rw [hcast]
    show a * geom a n + 1 <= (n : Rat) + 1
    grind

/-- Sharp path-composition bound.  Improvements `d`, per-edge premise
`d (i+1) >= a * d i - e` (transfer strength `a`, leak / negative
transfer `e`), `a >= 0`, `e >= 0`.  Then for every distance `n`,
`d n >= a^n * d 0 - e * geom a n`.  Far improvement is forced only
through the sequential composition of near edges, and it decays. -/
theorem transfer_decay_geom {d : Nat -> Rat} {a e : Rat}
    (ha : 0 <= a)
    (h : ∀ i : Nat, a * d i - e <= d (i + 1)) :
    ∀ n : Nat, a ^ n * d 0 - e * geom a n <= d n := by
  intro n
  induction n with
  | zero => simp [geom]; grind
  | succ n ih =>
    have hstep := h n
    have hmul : a * (a ^ n * d 0 - e * geom a n) <= a * d n :=
      Rat.mul_le_mul_of_nonneg_left ih ha
    have heq1 : a ^ (n + 1) * d 0 = a * (a ^ n * d 0) := by
      rw [Rat.pow_succ]; grind
    have heq2 : e * geom a (n + 1) = a * (e * geom a n) + e := by
      show e * (a * geom a n + 1) = a * (e * geom a n) + e
      grind
    rw [heq1, heq2]
    grind

/-- Loose explicit form (the suggested bound): for `0 <= a <= 1`,
`d n >= a^n * d 0 - e * n`. -/
theorem transfer_decay {d : Nat -> Rat} {a e : Rat}
    (ha0 : 0 <= a) (ha1 : a <= 1) (he : 0 <= e)
    (h : ∀ i : Nat, a * d i - e <= d (i + 1)) :
    ∀ n : Nat, a ^ n * d 0 - e * (n : Rat) <= d n := by
  intro n
  have hsharp := transfer_decay_geom ha0 h n
  have hle : e * geom a n <= e * (n : Rat) :=
    Rat.mul_le_mul_of_nonneg_left (geom_le ha0 ha1 n) he
  grind

/-- No leak (`e = 0`): `d n >= a^n * d 0` at every distance. -/
theorem transfer_no_leak {d : Nat -> Rat} {a : Rat}
    (ha : 0 <= a)
    (h : ∀ i : Nat, a * d i - 0 <= d (i + 1)) :
    ∀ n : Nat, a ^ n * d 0 <= d n := by
  intro n
  have := transfer_decay_geom ha h n
  simp at this ⊢
  grind

/-- Perfect transfer (`a = 1`, `e = 0`) propagates the full initial
improvement to every distance: `d 0 <= d n`.  This is the only regime
in which "all affect all" holds at full strength, and it is a premise,
not a conclusion. -/
theorem transfer_perfect {d : Nat -> Rat}
    (h : ∀ i : Nat, (1 : Rat) * d i - 0 <= d (i + 1)) :
    ∀ n : Nat, d 0 <= d n := by
  intro n
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have hstep := h n
    grind

/-- Path version: the same bound along any vertex sequence
`v 0, v 1, ..., v n` in a graph, provided the directed per-edge
premise holds along that path.  No path premise, no conclusion
(see the disconnected counterexample). -/
theorem transfer_along_path {d : Nat -> Rat} {v : Nat -> Nat} {a e : Rat}
    (ha0 : 0 <= a) (ha1 : a <= 1) (he : 0 <= e)
    (h : ∀ i : Nat, a * d (v i) - e <= d (v (i + 1))) :
    ∀ n : Nat, a ^ n * d (v 0) - e * (n : Rat) <= d (v n) :=
  transfer_decay ha0 ha1 he h

/-- Tightness of the no-leak bound: the equality model
`d i = a^i * d0` satisfies every per-edge premise with equality and
attains `d n = a^n * d 0`.  Decay is real, not proof weakness. -/
theorem transfer_bound_tight (a d0 : Rat) :
    ∃ d : Nat -> Rat,
      d 0 = d0 ∧ (∀ i : Nat, a * d i - 0 <= d (i + 1)) ∧
      ∀ n : Nat, d n = a ^ n * d0 := by
  refine ⟨fun i => a ^ i * d0, by simp, ?_, fun _ => rfl⟩
  intro i
  show a * (a ^ i * d0) - 0 <= a ^ (i + 1) * d0
  rw [Rat.pow_succ]
  grind

/-- Decay counterexample to unconditional far transfer: strength
`a = 1/2`, no leak, initial improvement `1`, every per-edge premise
holds, yet the improvement at distance `10` is exactly `1/1024`,
below the threshold `1/100`.  A long chain of weak edges does not
force a substantial far gain. -/
theorem decay_far_gain_small :
    ∃ d : Nat -> Rat,
      d 0 = 1 ∧ (∀ i : Nat, (1 / 2) * d i - 0 <= d (i + 1)) ∧
      d 10 = 1 / 1024 ∧ d 10 < 1 / 100 ∧ ¬ ((1 : Rat) / 100 <= d 10) := by
  refine ⟨fun i => (1 / 2) ^ i, by simp, ?_, by grind, by grind, by grind⟩
  intro i
  show (1 / 2) * (1 / 2) ^ i - 0 <= (1 / 2) ^ (i + 1)
  rw [Rat.pow_succ]
  grind

/-- Zero strength on the first edge kills propagation in one step,
despite a positive initial improvement.  A positive per-edge lower
bound is load-bearing. -/
theorem zero_strength_no_transfer :
    ∃ d : Nat -> Rat,
      0 < d 0 ∧ (0 : Rat) * d 0 - 0 <= d 1 ∧ d 1 <= 0 ∧ ¬ (d 0 <= d 1) := by
  refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_, ?_, ?_⟩ <;>
    simp <;> grind

/-- Large leak / negative transfer kills the gain in one step even at
full strength `a = 1`: `d 0 = 1`, `e = 10`, premise holds, `d 1 = 0`.
The no-negative-transfer bound is load-bearing. -/
theorem large_leak_no_transfer :
    ∃ d : Nat -> Rat,
      0 < d 0 ∧ (1 : Rat) * d 0 - 10 <= d 1 ∧ d 1 <= 0 ∧
      ¬ (d 0 <= d 1) := by
  refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_, ?_, ?_⟩ <;>
    simp <;> grind

/-- Disconnected graph refutation: perfect-transfer premises hold on
every edge from `1` onward, the improvement at vertex `0` is `1`, and
the improvement at vertex `5` is `0`.  The single missing edge
`0 -> 1` disconnects the components; without a path there is no
propagation.  Connectivity is load-bearing. -/
theorem disconnected_no_propagation :
    ∃ d : Nat -> Rat,
      d 0 = 1 ∧
      (∀ i : Nat, 1 <= i -> (1 : Rat) * d i - 0 <= d (i + 1)) ∧
      d 5 = 0 ∧ ¬ (d 0 <= d 5) ∧ ¬ ((1 : Rat) * d 0 - 0 <= d 1) := by
  refine ⟨fun i => if i = 0 then 1 else 0, by simp, ?_, by simp,
    by (simp; grind), by (simp; grind)⟩
  intro i hi
  have h1 : i ≠ 0 := by omega
  have h2 : i + 1 ≠ 0 := by omega
  simp [h1]
  grind

/-- Non-transitivity / asymmetry: directed edge strengths
`a01 = 1`, `a12 = 0`.  Both per-edge premises hold, `d 0 = d 1 = 1`,
yet `d 2 = 0`.  Premises must be per-edge and directed; "nearby
transfer" as an undirected, uniform slogan is false. -/
theorem asymmetric_edge_breaks_chain :
    ∃ d : Nat -> Rat,
      d 0 = 1 ∧ (1 : Rat) * d 0 - 0 <= d 1 ∧
      (0 : Rat) * d 1 - 0 <= d 2 ∧ d 2 = 0 ∧ ¬ (d 0 <= d 2) := by
  refine ⟨fun i => if i <= 1 then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp <;> grind

/-- Direction matters: forward perfect-transfer premises hold at every
edge, every capability from `1` onward improves by `10`, yet
capability `0` improves by `0`.  Forward propagation does not run
backward. -/
theorem forward_does_not_propagate_backward :
    ∃ d : Nat -> Rat,
      (∀ i : Nat, (1 : Rat) * d i - 0 <= d (i + 1)) ∧
      d 1 = 10 ∧ d 0 = 0 ∧ ¬ (d 1 <= d 0) := by
  refine ⟨fun i => if i = 0 then 0 else 10, ?_, by simp, by simp,
    by (simp; grind)⟩
  intro i
  by_cases hi : i = 0
  · subst hi; simp; grind
  · have h2 : i + 1 ≠ 0 := by omega
    simp [hi]
    grind

/-! ## 4. Aggregate reward: sum compensates, min/floor forces -/

/-- `s <= R_min` over tasks `0 .. n` iff every one of those tasks is
at least `s`. -/
theorem taskMin_ge_iff {c : Nat -> Rat} {s : Rat} :
    ∀ n : Nat, s <= taskMin c n ↔
      ∀ i : Nat, i <= n -> s <= chainTask c i := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro h i hi
      have : i = 0 := by omega
      subst this
      exact h
    · intro h
      exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    constructor
    · intro h i hi
      have hmin : s <= taskMin c n ∧ s <= chainTask c (n + 1) := by
        have h' : s <= min (taskMin c n) (chainTask c (n + 1)) := h
        constructor <;> grind
      by_cases hi2 : i <= n
      · exact ih.mp hmin.1 i hi2
      · have : i = n + 1 := by omega
        subst this
        exact hmin.2
    · intro h
      have h1 : s <= taskMin c n :=
        ih.mpr (fun i hi => h i (by omega))
      have h2 : s <= chainTask c (n + 1) := h (n + 1) (Nat.le_refl (n + 1))
      show s <= min (taskMin c n) (chainTask c (n + 1))
      grind

/-- The min aggregate is below every task it aggregates. -/
theorem taskMin_le_task {c : Nat -> Rat} {n i : Nat} (hi : i <= n) :
    taskMin c n <= chainTask c i :=
  (taskMin_ge_iff (c := c) (s := taskMin c n) n).mp Rat.le_refl i hi

/-- Positive forcing: `R_min >= s` over tasks `0 .. n` forces EVERY
capability `0 .. n+1` to be at least `s` (reuse of the chain theorem).
A min/floor aggregate cannot be bought by compensation elsewhere. -/
theorem rmin_forces_all_caps {c : Nat -> Rat} {s : Rat} {n : Nat}
    (h : s <= taskMin c n) :
    ∀ j : Nat, j <= n + 1 -> s <= c j :=
  chain_all_ge n ((taskMin_ge_iff (c := c) (s := s) n).mp h)

/-- If the min aggregate improves to at least `s + g`, then every
capability in the chain is at least `s + g`: the floor itself rose,
so no capability in the chain sits below the new floor.  (This does
not say every capability rose versus its own old value — see
`rmin_up_not_every_cap_up`.) -/
theorem rmin_improvement_raises_floor {c' : Nat -> Rat} {s g : Rat}
    {n : Nat} (h : s + g <= taskMin c' n) :
    ∀ j : Nat, j <= n + 1 -> s + g <= c' j :=
  rmin_forces_all_caps h

/-- Honest limit of the min aggregate: `R_min` can rise (from `0` to
`10`) while an individual capability falls (from `100` to `10`).
What is forced is the floor, not per-capability monotonicity. -/
theorem rmin_up_not_every_cap_up :
    ∃ c c' : Nat -> Rat,
      taskMin c 1 = 0 ∧ taskMin c' 1 = 10 ∧
      taskMin c 1 < taskMin c' 1 ∧ c' 0 < c 0 := by
  refine ⟨fun i => if i = 1 then 0 else 100, fun _ => 10,
    ?_, ?_, ?_, ?_⟩ <;> simp [taskMin, chainTask] <;> grind

/-- GRPO sum-reward refutation: the sum aggregate over tasks `0, 1`
rises by `19` (task `0` up `20`: `10 -> 30`; neighbour task `1` down
`1`: `10 -> 9`) while capability `2` collapses from `10` to `9`.
Sum-reward improvement is compatible with neighbour collapse —
reward hacking / compensation.  The min/floor aggregate is
load-bearing; a sum aggregate does not force general improvement. -/
theorem rsum_up_neighbour_collapses :
    ∃ c c' : Nat -> Rat,
      taskSum c 1 = 20 ∧ taskSum c' 1 = 39 ∧
      taskSum c 1 < taskSum c' 1 ∧
      chainTask c' 1 < chainTask c 1 ∧ c' 2 < c 2 ∧
      ¬ (∀ j : Nat, j <= 2 -> c j <= c' j) := by
  refine ⟨fun _ => 10, fun i => if i = 2 then 9 else 30,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [taskSum, chainTask]; grind
  · simp only [taskSum, chainTask]; grind
  · simp only [taskSum, chainTask]; grind
  · simp only [chainTask]; grind
  · simp only []; grind
  · intro hall
    have h2 := hall 2 (by omega)
    simp only [] at h2
    grind

/-- Universal form of the refutation: it is false that sum-aggregate
improvement forces every capability in the chain to not decrease. -/
theorem rsum_improvement_not_force_all :
    ¬ ∀ c c' : Nat -> Rat,
        taskSum c 1 < taskSum c' 1 ->
        ∀ j : Nat, j <= 2 -> c j <= c' j := by
  intro h
  obtain ⟨c, c', -, -, hsum, -, -, hnot⟩ := rsum_up_neighbour_collapses
  exact hnot (h c c' hsum)

/-- Even a mixed reward `R_min + eps * R_sum` with a small positive
`eps = 1/100` can rise while the min aggregate falls: sum compensation
at scale `1000` outweighs the floor drop `10 -> 9`.  Only the pure
floor (or an explicit no-collapse premise) forces the floor. -/
theorem mixed_reward_up_rmin_down :
    ∃ c c' : Nat -> Rat,
      mixedReward (1 / 100) c 1 < mixedReward (1 / 100) c' 1 ∧
      taskMin c' 1 < taskMin c 1 ∧ c' 2 < c 2 := by
  refine ⟨fun _ => 10, fun i => if i = 2 then 9 else 1000,
    ?_, ?_, ?_⟩ <;> simp [mixedReward, taskMin, taskSum, chainTask] <;>
    grind

/-- Sum-aggregate gain decomposes exactly into per-task gains. -/
theorem taskSum_gain_decomposes (c c' : Nat -> Rat) :
    ∀ n : Nat,
      taskSum c' n - taskSum c n =
        sumUpTo (fun i => chainTask c' i - chainTask c i) n := by
  intro n
  induction n with
  | zero => simp [taskSum, sumUpTo]
  | succ n ih =>
    show taskSum c' (n + 1) - taskSum c (n + 1) =
      sumUpTo (fun i => chainTask c' i - chainTask c i) (n + 1)
    show (taskSum c' n + chainTask c' (n + 1)) -
        (taskSum c n + chainTask c (n + 1)) =
      sumUpTo (fun i => chainTask c' i - chainTask c i) n +
        (chainTask c' (n + 1) - chainTask c (n + 1))
    grind

/-- If every gain is strictly below `t`, the total gain is strictly
below `(n+1) * t`. -/
theorem sumUpTo_lt_of_all_lt {g : Nat -> Rat} {t : Rat} :
    ∀ n : Nat, (∀ i : Nat, i <= n -> g i < t) ->
      sumUpTo g n < ((n : Rat) + 1) * t := by
  intro n
  induction n with
  | zero =>
    intro h
    have h0 := h 0 (Nat.le_refl 0)
    show g 0 < (((0 : Nat) : Rat) + 1) * t
    grind
  | succ n ih =>
    intro h
    have hsum := ih (fun i hi => h i (by omega))
    have hlast := h (n + 1) (Nat.le_refl (n + 1))
    have hcast : (((n + 1 : Nat) : Rat) + 1) = ((n : Rat) + 1) + 1 := by
      grind
    show sumUpTo g (n + 1) < (((n + 1 : Nat) : Rat) + 1) * t
    rw [hcast]
    show sumUpTo g n + g (n + 1) < (((n : Rat) + 1) + 1) * t
    grind

/-- What a total gain DOES force: at least one task gains at least the
average gain.  (Existence of one good task — not every task, not every
capability.  Each-capability forcing needs the floor premise.) -/
theorem exists_gain_ge_average (g : Nat -> Rat) (n : Nat) :
    ∃ i : Nat, i <= n ∧
      sumUpTo g n / ((n : Rat) + 1) <= g i := by
  by_cases h : ∃ i : Nat, i <= n ∧
      sumUpTo g n / ((n : Rat) + 1) <= g i
  · exact h
  exfalso
  have hall : ∀ i : Nat, i <= n ->
      g i < sumUpTo g n / ((n : Rat) + 1) := by
    intro i hi
    apply Rat.not_le.mp
    intro hge
    exact h ⟨i, hi, hge⟩
  have hlt := sumUpTo_lt_of_all_lt n hall
  have hpos : (0 : Rat) < (n : Rat) + 1 := by
    have := Rat.natCast_nonneg (a := n)
    grind
  have hcancel :
      ((n : Rat) + 1) * (sumUpTo g n / ((n : Rat) + 1)) = sumUpTo g n := by
    rw [Rat.mul_comm, Rat.div_mul_cancel (by grind : ((n : Rat) + 1) ≠ 0)]
  rw [hcancel] at hlt
  exact Rat.lt_irrefl hlt

/-- Bounded-collapse / floor-gain forcing, stated exactly: if every
chain task was at least `s` and every chain task gains at least `g`
(the no-collapse floor premise on gains), then every capability in
the chain ends at least `s + g`.  Without the per-task gain floor,
only the average statement above is available. -/
theorem floor_gain_forces_caps {c c' : Nat -> Rat} {s g : Rat} {n : Nat}
    (hold : ∀ i : Nat, i <= n -> s <= chainTask c i)
    (hgain : ∀ i : Nat, i <= n -> g <= chainTask c' i - chainTask c i) :
    ∀ j : Nat, j <= n + 1 -> s + g <= c' j := by
  apply chain_all_ge n
  intro i hi
  have h1 := hold i hi
  have h2 := hgain i hi
  grind

/-- Composition of the two halves: if capability improvements
`d i = c' i - c i` obey the no-leak per-edge transfer premise with
strength `a >= 0`, and the initial improvement is at least `g`,
then the far capability improves by at least `a^n * g`:
`c n + a^n * g <= c' n`.  Far improvement is forced exactly to the
extent the sequential near-edge premises and the initial gain force
it — no more (decay and leak counterexamples above). -/
theorem composed_chain_transfer {c c' : Nat -> Rat} {a g : Rat}
    (ha : 0 <= a)
    (hinit : g <= c' 0 - c 0)
    (h : ∀ i : Nat, a * (c' i - c i) - 0 <= c' (i + 1) - c (i + 1)) :
    ∀ n : Nat, c n + a ^ n * g <= c' n := by
  intro n
  have hfar := transfer_no_leak ha h n
  have hpow : (0 : Rat) <= a ^ n := Rat.pow_nonneg ha
  have hmul : a ^ n * g <= a ^ n * (c' 0 - c 0) :=
    Rat.mul_le_mul_of_nonneg_left hinit hpow
  grind

/-! ## Tier B binding closure (2026-12-24): general tightness, path geom form -/

/-- Path version in the sharp geometric form: along any vertex
sequence with the per-edge premise, the far value is at least
`a^n * d (v 0) - e * geom a n`.  This is `transfer_decay_geom`
applied to the composed sequence; the `e * n` form in
`transfer_along_path` is its weaker corollary for `a <= 1`
(since `geom a n <= n` there), and is not tight when `a < 1` and `e > 0`
-- the geometric form is the tight one. -/
theorem transfer_along_path_geom {d : Nat -> Rat} {v : Nat -> Nat}
    {a e : Rat} (ha : 0 <= a)
    (h : ∀ i : Nat, a * d (v i) - e <= d (v (i + 1))) :
    ∀ n : Nat, a ^ n * d (v 0) - e * geom a n <= d (v n) :=
  transfer_decay_geom ha h

/-- General tightness of the propagation bound (leaf 5.1.3): for
every strength `a`, leak `e`, and start `d0`, the equality model
`d i = a^i * d0 - e * geom a i` satisfies every per-edge premise
with equality and attains the bound `a^n * d0 - e * geom a n` at
every `n`.  This extends `transfer_bound_tight` (the `e = 0` case)
to arbitrary leak, so the bound cannot be improved in general. -/
theorem transfer_bound_tight_general (a e d0 : Rat) :
    ∃ d : Nat -> Rat,
      d 0 = d0 ∧ (∀ i : Nat, a * d i - e = d (i + 1)) ∧
      ∀ n : Nat, d n = a ^ n * d0 - e * geom a n := by
  refine ⟨fun i => a ^ i * d0 - e * geom a i, by simp only [geom]; grind, ?_,
    fun _ => rfl⟩
  intro i
  show a * (a ^ i * d0 - e * geom a i) - e
      = a ^ (i + 1) * d0 - e * geom a (i + 1)
  have hg : geom a (i + 1) = a * geom a i + 1 := rfl
  rw [hg, Rat.pow_succ]
  grind

#print axioms transfer_along_path_geom
#print axioms transfer_bound_tight_general

/-! ## Axiom audit for the main theorems -/

#print axioms task_ge_forces_both
#print axioms task_le_forces_one
#print axioms chain_all_ge
#print axioms sum_chain_not_force
#print axioms prod_task_forces_in_unit_box
#print axioms transfer_decay_geom
#print axioms transfer_decay
#print axioms transfer_no_leak
#print axioms transfer_along_path
#print axioms decay_far_gain_small
#print axioms disconnected_no_propagation
#print axioms asymmetric_edge_breaks_chain
#print axioms rmin_forces_all_caps
#print axioms rsum_up_neighbour_collapses
#print axioms rsum_improvement_not_force_all
#print axioms exists_gain_ge_average
#print axioms floor_gain_forces_caps
#print axioms composed_chain_transfer

end TransferChain
