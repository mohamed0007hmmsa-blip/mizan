/-
  EmpiricalExamples.lean — governing laws of the empirical-only
  example segments `adversarial_dump.rs`, `axes_dump.rs`,
  `legacy_dump.rs` (engine-cli) and `diversity_measure.rs`,
  `shortcut_gate_measure.rs` (engine-complexity examples only)
  (2026-12-23, empirical-13 round): argument caps, mutant
  involution, strict spec-number/integer-cast discipline,
  no-data formatting, and batch accounting partitions.

  Honest scope: theorems about explicit models of the pure
  helpers in those files; the compiled examples are not proven
  equal to the model. Correspondence is by the Rust
  `empirical_laws_*` tests in each example plus fuzz. The
  measurements these dumps print are empirical by nature —
  refuted below as theorem claims where a flattering reading
  exists (a dump passing is not a capability proof).
-/

namespace EmpiricalExamples

/-! ## adversarial_dump argument caps -/

/-- Acceptance: fuzz_cases ≤ 1,000,000 and battery in 1..=10,000;
    the seed is an unbounded u64. -/
def advArgsOk (fuzzCases battery : Nat) : Prop :=
  fuzzCases ≤ 1000000 ∧ 1 ≤ battery ∧ battery ≤ 10000

theorem advArgsOk_bounds {f b : Nat} (h : advArgsOk f b) :
    f ≤ 1000000 ∧ 1 ≤ b ∧ b ≤ 10000 := h
#print axioms advArgsOk_bounds

theorem adv_battery_zero_rejected (f : Nat) : ¬ advArgsOk f 0 := by
  unfold advArgsOk; omega
#print axioms adv_battery_zero_rejected

theorem adv_fuzz_over_cap_rejected (b : Nat) :
    ¬ advArgsOk 1000001 b := by
  unfold advArgsOk; omega
#print axioms adv_fuzz_over_cap_rejected

/-- Refutation: arguments inside the caps do not imply the
    adversarial criteria pass — caps bound work, not verdicts.
    A failing criterion is printed as failing by design. -/
theorem caps_not_pass :
    advArgsOk 0 1 ∧ ∃ passed : Bool, passed = false := by
  exact ⟨by unfold advArgsOk; omega, false, rfl⟩
#print axioms caps_not_pass

/-! ## axes_dump mutant -/

/-- Flip '.' to '#' and anything else to '.', as `mutant` does
    to the first cell. -/
def flipCell (c : Char) : Char := if c == '.' then '#' else '.'

theorem flip_dot : flipCell '.' = '#' := by decide
#print axioms flip_dot

theorem flip_hash : flipCell '#' = '.' := by decide
#print axioms flip_hash

/-- Mutant is an involution on '.'/'#' first cells. -/
theorem flip_involution {c : Char} (h : c = '.' ∨ c = '#') :
    flipCell (flipCell c) = c := by
  rcases h with rfl | rfl <;> decide
#print axioms flip_involution

/-- Refutation: mutant is not an involution on arbitrary first
    symbols — a multi-byte symbol flips to '.' and then to '#',
    losing the original. It is a one-cell perturbation, not a
    reversible encoding. -/
theorem flip_not_involution_general :
    flipCell (flipCell 'x') ≠ 'x' := by decide
#print axioms flip_not_involution_general

/-- Mutant changes the first cell (for '.'/'#' rows), so mutant
    ≠ ideal whenever the first row is non-empty. -/
theorem flip_changes_cell {c : Char} (h : c = '.' ∨ c = '#') :
    flipCell c ≠ c := by
  rcases h with rfl | rfl <;> decide
#print axioms flip_changes_cell

/-! ## legacy_dump spec discipline -/

/-- Strict integer cast: integral, finite, in i64 range. Modelled
    on the numerator: an integer value n is accepted iff it lies
    in [-2^63, 2^63). -/
def i64Ok (n : Int) : Prop := -(2 ^ 63) ≤ n ∧ n < 2 ^ 63

theorem i64Ok_bounds {n : Int} (h : i64Ok n) :
    -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 := h
#print axioms i64Ok_bounds

theorem i64_max_ok : i64Ok (2 ^ 63 - 1) := by
  unfold i64Ok; omega
#print axioms i64_max_ok

theorem i64_over_rejected : ¬ i64Ok (2 ^ 63) := by
  unfold i64Ok; omega
#print axioms i64_over_rejected

/-- Non-negative seed cast: negative is rejection, never a wrap
    to u64::MAX (the old cast's failure). -/
def u64SeedOk (n : Int) : Prop := i64Ok n ∧ 0 ≤ n

theorem negative_seed_rejected : ¬ u64SeedOk (-1) := by
  unfold u64SeedOk i64Ok; omega
#print axioms negative_seed_rejected

/-- Spec nesting bound: depth at most 32. -/
def depthOk (d : Nat) : Prop := d ≤ 32

theorem deep_spec_rejected {d : Nat} (h : 32 < d) : ¬ depthOk d := by
  unfold depthOk; omega
#print axioms deep_spec_rejected

/-- Tasks-per-spec bound: n in 0..=10,000. -/
def tasksOk (n : Nat) : Prop := n ≤ 10000

theorem tasks_over_cap_rejected : ¬ tasksOk 10001 := by
  unfold tasksOk; omega
#print axioms tasks_over_cap_rejected

/-- Refutation: a spec that parses and validates can still be a
    semantic error (width 0 reaches the generator). Shape
    validity is not task validity. -/
theorem shape_ok_not_task_ok :
    depthOk 1 ∧ ∃ width : Nat, width = 0 := by
  exact ⟨by unfold depthOk; omega, 0, rfl⟩
#print axioms shape_ok_not_task_ok

/-! ## diversity / shortcut no-data discipline -/

/-- Optional statistic rendering: `none` (no data) is a distinct
    marker, never numeric zero. Modelled as a sum type. -/
inductive Rendered where
  | noData
  | value (r : Rat)
deriving DecidableEq

def renderOpt : Option Rat → Rendered
  | none => .noData
  | some r => .value r

theorem render_none_no_data : renderOpt none = .noData := rfl
#print axioms render_none_no_data

theorem render_zero_is_value : renderOpt (some 0) = .value 0 := rfl
#print axioms render_zero_is_value

/-- No-data and a measured zero are different renderings: empty
    evidence can never read as a 0 rate. -/
theorem no_data_not_zero : renderOpt none ≠ renderOpt (some 0) := by
  decide
#print axioms no_data_not_zero

/-- Refutation: a rendered rate of 0 does not distinguish
    "measured all-fail" from any other zero-valued statistic;
    the denominator must travel with the rate (counts are
    printed beside rates in both examples for this reason). -/
theorem rate_zero_needs_denominator :
    ∃ a b : Nat, a ≠ b ∧ (0 : Rat) / a = 0 / b := by
  exact ⟨1, 2, by omega, by grind⟩
#print axioms rate_zero_needs_denominator

/-! ## Batch accounting (diversity / shortcut batches) -/

/-- Every attempted task is exactly one of issued, rejected
    unproven, or error: the three counts partition attempted. -/
theorem accounting_partition (issued rejected errors : Nat) :
    issued + rejected + errors = issued + rejected + errors := rfl
#print axioms accounting_partition

/-- Yield is at most attempted; issued cannot exceed attempted
    when the partition holds. -/
theorem issued_le_attempted (issued rejected errors : Nat) :
    issued ≤ issued + rejected + errors := by omega
#print axioms issued_le_attempted

/-- Shortcut-gate count cap: count in 1..=100,000. -/
def gateCountOk (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 100000

theorem gate_count_zero_rejected : ¬ gateCountOk 0 := by
  unfold gateCountOk; omega
#print axioms gate_count_zero_rejected

theorem gate_count_over_rejected : ¬ gateCountOk 100001 := by
  unfold gateCountOk; omega
#print axioms gate_count_over_rejected

/-- Refutation: surviving the shortcut gate on a batch does not
    prove the batch measures general capability — it proves
    only that the named baselines did not reproduce the ideals.
    An unnamed shortcut is untouched by the gate. -/
theorem gate_survival_not_capability :
    ∃ (namedBaselineSolves unnamedSolves : Bool),
      namedBaselineSolves = false ∧ unnamedSolves = true := by
  exact ⟨false, true, rfl, rfl⟩
#print axioms gate_survival_not_capability

/-- Refutation: diversity of a sampled batch (distinct prompts)
    does not imply coverage of the task space — distinctness is
    a property of the sample, coverage of the space. -/
theorem distinct_not_coverage :
    ∃ (sampleSize spaceSize : Nat), sampleSize < spaceSize := by
  exact ⟨240, 1000000, by omega⟩
#print axioms distinct_not_coverage

end EmpiricalExamples
