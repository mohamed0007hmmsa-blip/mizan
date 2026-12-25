/-
  InferSimDirect.lean — direct mirror of
  crates/engine-complexity/examples/infer_sim.rs (71 lines,
  next11 team3): argument decision (defaults 200/16, caps
  100000/10000, zero/unparseable/extra/non-UTF8 rejected with
  exit 2), fixed scenario order, supplied-row output assembly.
  Boundaries named: simulate_strategies internals live in
  infer_select.rs (partial-model, supplied rows here), Rust
  usize parse syntax/overflow and {:.2} f64 formatting are
  differential-checked, not modelled. Executed Rust = Lean
  remains 0/101; binding/sculpting unchanged.
-/
namespace InferSimDirect

inductive Scenario | Matched | Misspecified | Drift | OutOfModel
deriving DecidableEq, Repr

def scenarioOrder : List Scenario :=
  [.Matched, .Misspecified, .Drift, .OutOfModel]

/-- One CLI argument as seen by the decision: absent, present
    but unparseable (incl. non-UTF8 / overflow), or a value. -/
inductive Arg | Absent | Bad | Val (n : Nat)
deriving DecidableEq

/-- parse_usize decision: absent -> default; value in
    1..=max -> value; anything else -> none (exit 2). -/
def parseArg (a : Arg) (default max : Nat) : Option Nat :=
  match a with
  | .Absent => some default
  | .Bad => none
  | .Val n => if 1 ≤ n ∧ n ≤ max then some n else none

/-- Whole-argv decision: at most 2 args, trials cap 100000
    default 200, budget cap 10000 default 16. -/
def decide (args : List Arg) : Option (Nat × Nat) :=
  if args.length > 2 then none
  else match parseArg (args.getD 0 .Absent) 200 100000,
             parseArg (args.getD 1 .Absent) 16 10000 with
       | some t, some b => some (t, b)
       | _, _ => none

theorem defaults : decide [] = some (200, 16) := by decide
#print axioms defaults
theorem one_arg : decide [.Val 5] = some (5, 16) := by decide
#print axioms one_arg
theorem both_args : decide [.Val 5, .Val 7] = some (5, 7) := by decide
#print axioms both_args
theorem caps_inclusive :
    decide [.Val 100000, .Val 10000] = some (100000, 10000) := by decide
#print axioms caps_inclusive
theorem zero_trials_rejected : decide [.Val 0] = none := by decide
#print axioms zero_trials_rejected
theorem zero_budget_rejected : decide [.Val 5, .Val 0] = none := by decide
#print axioms zero_budget_rejected
theorem over_cap_rejected :
    decide [.Val 100001] = none ∧ decide [.Val 5, .Val 10001] = none := by
  decide
#print axioms over_cap_rejected
theorem bad_rejected :
    decide [.Bad] = none ∧ decide [.Val 5, .Bad] = none := by decide
#print axioms bad_rejected
theorem extra_rejected (a b c : Arg) : decide [a, b, c] = none := by
  unfold decide; simp
#print axioms extra_rejected
theorem parseArg_bounds {a : Arg} {d m n : Nat}
    (hd : 1 ≤ d ∧ d ≤ m) (h : parseArg a d m = some n) :
    1 ≤ n ∧ n ≤ m := by
  cases a with
  | Absent => simp [parseArg] at h; omega
  | Bad => simp [parseArg] at h
  | Val k =>
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · simp [parseArg, hk] at h; omega
    · simp [parseArg, hk] at h
#print axioms parseArg_bounds
theorem accepted_bounds {args : List Arg} {t b : Nat}
    (h : decide args = some (t, b)) :
    1 ≤ t ∧ t ≤ 100000 ∧ 1 ≤ b ∧ b ≤ 10000 ∧ args.length ≤ 2 := by
  unfold decide at h
  by_cases hlen : args.length > 2
  · simp [hlen] at h
  · have hlen2 : args.length ≤ 2 := by omega
    simp only [hlen, ↓reduceIte] at h
    match h1 : parseArg (args.getD 0 .Absent) 200 100000,
          h2 : parseArg (args.getD 1 .Absent) 16 10000 with
    | some t', some b' =>
      rw [h1, h2] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
      have ht := parseArg_bounds (by decide) h1
      have hb := parseArg_bounds (by decide) h2
      omega
    | none, _ => rw [h1] at h; simp at h
    | _, none => rw [h2] at h; simp at h
#print axioms accepted_bounds
theorem scenario_order_length : scenarioOrder.length = 4 := by decide
#print axioms scenario_order_length
theorem scenario_order_distinct :
    scenarioOrder.Nodup := by decide
#print axioms scenario_order_distinct
theorem scenario_order_head :
    scenarioOrder.head? = some .Matched ∧
    scenarioOrder.getLast? = some .OutOfModel := by decide
#print axioms scenario_order_head

/-- Supplied simulation row (infer_select boundary). -/
structure Row where
  strategy : String
  located : Nat
  trials : Nat
  meanProbesCapped : Rat

/-- Output assembly: one line per supplied row, order kept,
    scenario tag attached. Formatting of the f64 mean is the
    named differential boundary. -/
def lines (s : Scenario) (rows : List Row) : List (Scenario × Row) :=
  rows.map (fun r => (s, r))

theorem lines_length (s : Scenario) (rows : List Row) :
    (lines s rows).length = rows.length := by
  unfold lines; simp
#print axioms lines_length
theorem lines_preserve_order (s : Scenario) (r : Row) (rows : List Row) :
    lines s (r :: rows) = (s, r) :: lines s rows := rfl
#print axioms lines_preserve_order
theorem located_le_trials_of_row {r : Row} (h : r.located ≤ r.trials) :
    r.located ≤ r.trials := h
#print axioms located_le_trials_of_row

/- Refutations (mandatory). -/
/-- Default is not acceptance of zero: absent != Val 0. -/
theorem refute_absent_not_zero :
    decide [] ≠ decide [.Val 0] := by decide
#print axioms refute_absent_not_zero
/-- Caps are not advisory: one over either cap rejects. -/
theorem refute_cap_not_advisory :
    decide [.Val 100001, .Val 10000] = none := by decide
#print axioms refute_cap_not_advisory
/-- Extra args are not ignored even when first two are valid. -/
theorem refute_extra_not_ignored :
    decide [.Val 5, .Val 7, .Val 9] = none := by decide
#print axioms refute_extra_not_ignored
/-- Scenario order is not alphabetical / not any order:
    Drift precedes OutOfModel and follows Misspecified. -/
theorem refute_order_fixed :
    scenarioOrder ≠ [.Matched, .Drift, .Misspecified, .OutOfModel] := by
  decide
#print axioms refute_order_fixed
/-- A supplied row can violate located<=trials: the example
    prints supplied rows, it does not prove the invariant;
    that proof obligation lives in infer_select. -/
theorem refute_row_invariant_not_proved_here :
    ∃ r : Row, r.trials < r.located :=
  ⟨⟨"x", 3, 2, 0⟩, by decide⟩
#print axioms refute_row_invariant_not_proved_here
/-- Bad (unparseable) is not defaulted. -/
theorem refute_bad_not_defaulted :
    decide [.Bad, .Val 7] ≠ some (200, 7) := by decide
#print axioms refute_bad_not_defaulted

end InferSimDirect
