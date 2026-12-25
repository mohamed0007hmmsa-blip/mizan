/-
  InferKernelMeasureDirect.lean — direct mirror of
  crates/engine-complexity/examples/infer_kernel_measure.rs
  (173 lines, next15 team4): argument decision (defaults
  200/16, caps 100000/10000, optional exact "speed" third
  argument, zero/over-cap/unparseable/non-UTF8/extra rejected
  with exit 2), fixed misspecified order ([false, true], []
  in speed mode), supplied simulate_composite row assembly,
  speed-pool candidate construction (54-signature cycle =
  9 branches x 6 levels, branch/features/seed laws), pool
  sizes [10000, 100000, 1000000] with the uncompressed
  baseline run only at pool <= 100000, posterior prior
  weights, simulation seed constant.
  Boundaries named: infer_kernel internals (simulate_composite,
  standard_atoms, grammar_hypotheses, mdl_prior,
  KernelPosterior::new, select_kernel) are downstream and
  supplied here; Rust usize parse syntax/overflow, f64
  arithmetic and {:.2}/{:.4} formatting, and wall timings
  are differential-checked, not modelled. Decimal literals
  are mirrored as exact integer hundredths (30 = 0.30).
  Executed Rust = Lean remains 0/101; binding/sculpting
  unchanged (28/73).
-/
namespace InferKernelMeasureDirect

/-- One CLI argument as seen by the decision: absent, present
    but unparseable as usize (incl. non-UTF8 / overflow /
    negative), a parsed value, the exact token "speed", or
    any other token. -/
inductive Arg | Absent | Bad | Val (n : Nat) | Speed | Other
deriving DecidableEq

/-- parse_usize decision: absent -> default; value in
    1..=max -> value; anything else -> none (exit 2). -/
def parseArg (a : Arg) (default max : Nat) : Option Nat :=
  match a with
  | .Absent => some default
  | .Val n => if 1 ≤ n ∧ n ≤ max then some n else none
  | _ => none

/-- Third argument decision: absent -> false, exact "speed"
    -> true, anything else -> none (exit 2). -/
def speedFlag (a : Arg) : Option Bool :=
  match a with
  | .Absent => some false
  | .Speed => some true
  | _ => none

/-- Whole-argv decision: at most 3 args, trials cap 100000
    default 200, budget cap 10000 default 16, optional speed.
    (Rust checks the individual args before the length, so a
    bad early arg and an extra arg both exit 2; the accept/
    reject outcome modelled here is the same.) -/
def decide (args : List Arg) : Option (Nat × Nat × Bool) :=
  if args.length > 3 then none
  else match parseArg (args.getD 0 .Absent) 200 100000,
             parseArg (args.getD 1 .Absent) 16 10000,
             speedFlag (args.getD 2 .Absent) with
       | some t, some b, some s => some (t, b, s)
       | _, _, _ => none

theorem defaults : decide [] = some (200, 16, false) := by decide
#print axioms defaults
theorem one_arg : decide [.Val 5] = some (5, 16, false) := by decide
#print axioms one_arg
theorem both_args : decide [.Val 5, .Val 7] = some (5, 7, false) := by
  decide
#print axioms both_args
theorem speed_arg :
    decide [.Val 5, .Val 7, .Speed] = some (5, 7, true) := by decide
#print axioms speed_arg
theorem caps_inclusive :
    decide [.Val 100000, .Val 10000, .Speed] =
      some (100000, 10000, true) := by decide
#print axioms caps_inclusive
theorem zero_rejected :
    decide [.Val 0] = none ∧ decide [.Val 5, .Val 0] = none := by
  decide
#print axioms zero_rejected
theorem over_cap_rejected :
    decide [.Val 100001] = none ∧
    decide [.Val 5, .Val 10001] = none := by decide
#print axioms over_cap_rejected
theorem bad_rejected :
    decide [.Bad] = none ∧ decide [.Val 5, .Bad] = none ∧
    decide [.Val 5, .Val 7, .Bad] = none := by decide
#print axioms bad_rejected
theorem extra_rejected (a b c d : Arg) :
    decide [a, b, c, d] = none := by
  unfold decide; simp
#print axioms extra_rejected
theorem parseArg_bounds {a : Arg} {d m n : Nat}
    (hd : 1 ≤ d ∧ d ≤ m) (h : parseArg a d m = some n) :
    1 ≤ n ∧ n ≤ m := by
  cases a with
  | Absent => simp [parseArg] at h; omega
  | Val k =>
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · simp [parseArg, hk] at h; omega
    · simp [parseArg, hk] at h
  | Bad => simp [parseArg] at h
  | Speed => simp [parseArg] at h
  | Other => simp [parseArg] at h
#print axioms parseArg_bounds
theorem accepted_bounds {args : List Arg} {t b : Nat} {s : Bool}
    (h : decide args = some (t, b, s)) :
    1 ≤ t ∧ t ≤ 100000 ∧ 1 ≤ b ∧ b ≤ 10000 ∧ args.length ≤ 3 := by
  unfold decide at h
  by_cases hlen : args.length > 3
  · simp [hlen] at h
  · have hlen3 : args.length ≤ 3 := by omega
    simp only [hlen, ↓reduceIte] at h
    match h1 : parseArg (args.getD 0 .Absent) 200 100000,
          h2 : parseArg (args.getD 1 .Absent) 16 10000,
          h3 : speedFlag (args.getD 2 .Absent) with
    | some t', some b', some s' =>
      rw [h1, h2, h3] at h; simp at h
      obtain ⟨rfl, rfl, -⟩ := h
      have ht := parseArg_bounds (by decide) h1
      have hb := parseArg_bounds (by decide) h2
      omega
    | none, _, _ => rw [h1] at h; simp at h
    | _, none, _ => rw [h2] at h; simp at h
    | _, _, none => rw [h3] at h; simp at h
#print axioms accepted_bounds

/-- Misspecified scenario order: both, matched first, unless
    speed-only mode skips the simulation entirely. -/
def misspecifiedOrder (speedOnly : Bool) : List Bool :=
  if speedOnly then [] else [false, true]

theorem order_normal : misspecifiedOrder false = [false, true] := rfl
#print axioms order_normal
theorem order_speed_empty : misspecifiedOrder true = [] := rfl
#print axioms order_speed_empty
theorem order_length (s : Bool) :
    (misspecifiedOrder s).length = if s then 0 else 2 := by
  cases s <;> rfl
#print axioms order_length

/-- Supplied simulate_composite row (infer_kernel boundary).
    mean/heldout are integer hundredths/ten-thousandths of
    the printed f64 fields; formatting is the named
    differential boundary. -/
structure Row where
  strategy : String
  locatedExact : Nat
  trials : Nat
  locatedComponent : Nat
  meanProbesCapped100 : Nat
  heldoutLogLoss10000 : Nat

/-- Output assembly: one line per supplied row, order kept,
    misspecified tag attached. -/
def lines (m : Bool) (rows : List Row) : List (Bool × Row) :=
  rows.map (fun r => (m, r))

theorem lines_length (m : Bool) (rows : List Row) :
    (lines m rows).length = rows.length := by
  unfold lines; simp
#print axioms lines_length
theorem lines_preserve_order (m : Bool) (r : Row) (rows : List Row) :
    lines m (r :: rows) = (m, r) :: lines m rows := rfl
#print axioms lines_preserve_order

/-- Simulation seed constant 0xC0FFEE and posterior prior
    weights [0.30, 0.10, 0.20, 0.20, 0.05, 0.15] as exact
    integer hundredths. -/
def simSeed : Nat := 0xC0FFEE
def priorWeights100 : List Nat := [30, 10, 20, 20, 5, 15]

theorem sim_seed_value : simSeed = 12648430 := by decide
#print axioms sim_seed_value
theorem prior_weights_sum : priorWeights100.sum = 100 := by decide
#print axioms prior_weights_sum
theorem prior_weights_length : priorWeights100.length = 6 := rfl
#print axioms prior_weights_length

/-- Speed-pool candidate as constructed in the example:
    signature sig = i % 54, branch index sig % 9 (rendered
    "branch{sig % 9}"), features (sig % 10, 0.30 + 0.15 *
    (sig / 9)) and ((sig + 3) % 10, 0.45) in hundredths,
    twin_group 0, cost 0, shortcut_risk 0, seed 500000 + i. -/
structure Candidate where
  id : Nat
  sig : Nat
  branchIdx : Nat
  feat1Idx : Nat
  feat1Val100 : Nat
  feat2Idx : Nat
  feat2Val100 : Nat
  twinGroup : Nat
  cost100 : Nat
  shortcutRisk100 : Nat
  seed : Nat
deriving DecidableEq

def candidateOf (i : Nat) : Candidate :=
  let sig := i % 54
  { id := i, sig := sig, branchIdx := sig % 9,
    feat1Idx := sig % 10, feat1Val100 := 30 + 15 * (sig / 9),
    feat2Idx := (sig + 3) % 10, feat2Val100 := 45,
    twinGroup := 0, cost100 := 0, shortcutRisk100 := 0,
    seed := 500000 + i }

theorem sig_lt_54 (i : Nat) : (candidateOf i).sig < 54 := by
  unfold candidateOf; simp; omega
#print axioms sig_lt_54
theorem branch_lt_9 (i : Nat) : (candidateOf i).branchIdx < 9 := by
  unfold candidateOf; simp; omega
#print axioms branch_lt_9
theorem feat_idx_lt_10 (i : Nat) :
    (candidateOf i).feat1Idx < 10 ∧ (candidateOf i).feat2Idx < 10 := by
  unfold candidateOf; simp; omega
#print axioms feat_idx_lt_10
theorem candidate_id_seed (i : Nat) :
    (candidateOf i).id = i ∧ (candidateOf i).seed = 500000 + i := by
  unfold candidateOf; simp
#print axioms candidate_id_seed
theorem candidate_zero_fields (i : Nat) :
    (candidateOf i).twinGroup = 0 ∧ (candidateOf i).cost100 = 0 ∧
    (candidateOf i).shortcutRisk100 = 0 ∧
    (candidateOf i).feat2Val100 = 45 := by
  unfold candidateOf; simp
#print axioms candidate_zero_fields
/-- Signature, branch and features are 54-periodic in i;
    id and seed are not (see refutation below). -/
theorem signature_periodic (i : Nat) :
    (candidateOf (i + 54)).sig = (candidateOf i).sig ∧
    (candidateOf (i + 54)).branchIdx = (candidateOf i).branchIdx ∧
    (candidateOf (i + 54)).feat1Idx = (candidateOf i).feat1Idx ∧
    (candidateOf (i + 54)).feat1Val100 =
      (candidateOf i).feat1Val100 ∧
    (candidateOf (i + 54)).feat2Idx = (candidateOf i).feat2Idx := by
  unfold candidateOf; simp only []
  have h : (i + 54) % 54 = i % 54 := by omega
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
#print axioms signature_periodic
/-- Every signature 0..53 occurs (at i = sig itself), so a
    pool of n >= 54 has all 54 signatures; the inline Rust
    test's distinct-count law min(n, 54) rests on this plus
    sig < 54. -/
theorem signature_surjective {s : Nat} (hs : s < 54) :
    (candidateOf s).sig = s := by
  unfold candidateOf; simp; omega
#print axioms signature_surjective
theorem signature_count_law : 9 * 6 = 54 := by decide
#print axioms signature_count_law
/-- First feature value range over all signatures:
    sig / 9 <= 5, so 30 <= value <= 105 hundredths. -/
theorem feat1_val_bounds (i : Nat) :
    30 ≤ (candidateOf i).feat1Val100 ∧
    (candidateOf i).feat1Val100 ≤ 105 := by
  unfold candidateOf; simp only []
  have h1 : i % 54 < 54 := by omega
  have h2 : (i % 54) / 9 ≤ 5 := by omega
  omega
#print axioms feat1_val_bounds

/-- Pool plan: sizes in order, uncompressed baseline run
    only when pool_size <= 100000. -/
def poolPlan : List (Nat × Bool) :=
  [10000, 100000, 1000000].map (fun n => (n, n ≤ 100000))

theorem pool_plan_value :
    poolPlan = [(10000, true), (100000, true), (1000000, false)] := by
  decide
#print axioms pool_plan_value
theorem pool_plan_length : poolPlan.length = 3 := by decide
#print axioms pool_plan_length

/-- The example's assert: compressed and uncompressed
    selections must name the same candidate id. The equality
    itself is select_kernel's downstream obligation; here
    only the check is mirrored. -/
def argmaxCheck (compressedId rawId : Nat) : Bool :=
  compressedId == rawId

theorem argmax_check_iff (a b : Nat) :
    argmaxCheck a b = true ↔ a = b := by
  unfold argmaxCheck; simp
#print axioms argmax_check_iff

/- Refutations (mandatory). -/
/-- Default is not acceptance of zero: absent != Val 0. -/
theorem refute_absent_not_zero :
    decide [] ≠ decide [.Val 0] := by decide
#print axioms refute_absent_not_zero
/-- Caps are not advisory: one over either cap rejects. -/
theorem refute_cap_not_advisory :
    decide [.Val 100001, .Val 10000, .Speed] = none := by decide
#print axioms refute_cap_not_advisory
/-- Extra args are not ignored even when the first three
    are valid. -/
theorem refute_extra_not_ignored :
    decide [.Val 5, .Val 7, .Speed, .Val 9] = none := by decide
#print axioms refute_extra_not_ignored
/-- A non-"speed" third token is not treated as speed mode
    (nor ignored): it rejects. -/
theorem refute_other_not_speed :
    decide [.Val 5, .Val 7, .Other] = none ∧
    decide [.Val 5, .Val 7, .Val 1] = none := by decide
#print axioms refute_other_not_speed
/-- Speed mode does not merely reorder the simulation: it
    runs zero scenarios, normal mode runs two. -/
theorem refute_speed_not_reorder :
    misspecifiedOrder true ≠ misspecifiedOrder false := by decide
#print axioms refute_speed_not_reorder
/-- Candidate construction is not 54-periodic as a whole:
    signature repeats but id/seed advance, so pool entries
    i and i + 54 are distinct candidates. -/
theorem refute_candidate_not_periodic (i : Nat) :
    candidateOf (i + 54) ≠ candidateOf i := by
  intro h
  have hid : (candidateOf (i + 54)).id = (candidateOf i).id := by
    rw [h]
  simp [candidateOf] at hid
#print axioms refute_candidate_not_periodic
/-- Signature is not injective: 0 and 54 share signature 0,
    so distinct-signature count is not pool size. -/
theorem refute_signature_not_injective :
    (candidateOf 0).sig = (candidateOf 54).sig ∧ (0 : Nat) ≠ 54 := by
  decide
#print axioms refute_signature_not_injective
/-- The uncompressed baseline is not run at every pool size:
    the 1M pool has no raw comparison in this example. -/
theorem refute_raw_not_always :
    (1000000, true) ∉ poolPlan := by decide
#print axioms refute_raw_not_always
/-- A supplied row can violate located <= trials: the example
    prints supplied rows, it does not prove the invariant;
    that obligation lives in infer_kernel. -/
theorem refute_row_invariant_not_proved_here :
    ∃ r : Row, r.trials < r.locatedExact :=
  ⟨⟨"x", 3, 2, 0, 0, 0⟩, by decide⟩
#print axioms refute_row_invariant_not_proved_here
/-- The argmax assert can fail: unequal ids do not pass, so
    compression preserving the argmax is a real downstream
    obligation, not a tautology of this example. -/
theorem refute_argmax_check_not_tautology :
    argmaxCheck 1 2 = false := by decide
#print axioms refute_argmax_check_not_tautology

end InferKernelMeasureDirect
