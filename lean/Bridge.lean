/-
  Bridge.lean — Project 2, Proof Blue Team, LOOP ROUND 4
  (the engine↔Lean gain bridge; FLAG from Round 3).

  Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`,
  no `native_decide`. Every theorem carries exactly one
  `#print axioms` line. New file; does not touch any other
  team's file.

  THE FLAG (Round 3, verification): the engine gain (rules share,
  [0,1]) ≠ the Lean gain (max joint score, [0,9]) — no conversion
  given; the bridge was absent. This file supplies it.

  THE TWO GAINS (both grounded in the code / the Lean model):
  * ENGINE (engine/shortcut_audit.py: `audit_task`): for one task
    with n rules, the greedy baseline satisfies g rules and the
    template baseline satisfies t rules; `shortcut_gain` =
    max(g, t) / n, a rules share in [0,1]. The list form
    `bgEngGain ks n` (max over a list of baseline counts) absorbs
    any strengthened baseline set: strengthening the audit is
    adding list elements (`bgEngGain_mono`).
  * LEAN (lean/AuditConditional.lean, re-defined standalone here
    with a `bg` prefix): a baseline's joint score is the sum over
    the nine capabilities of its per-capability spec, in [0,9].

  THE CONVERSION (proved here, with conditions stated in full):
  * PER CAPABILITY, factor 1 — THE SAME QUANTITY:
    `bg_specOf_eq_engGain`: a baseline's per-capability Lean spec
    on a task (its rules share k/n) EQUALS the engine gain on
    that task. The Lean gain and the engine gain denote the same
    quantity per capability; the only difference is the sum over
    nine capabilities.
  * BUNDLE, factor 9 — the exact conversion: `bg_bundle_gain_nine` /
    `bg_conversion`: the bundle Lean gain (best baseline's total
    over the 9 capability-tasks) is at most 9 × the largest
    per-task engine gain, with equality when the per-task gains
    are uniform (`bg_bundle_gain_uniform`). The factor 9 is the
    number of capabilities, nothing else.
  * THE PIN IN ENGINE UNITS: `bg_pin_engine_units` /
    `bg_pin_from_engine_gain`: if every per-task engine gain is
    ≤ εe ∈ [0,1] (and the model's spec is covered by the bundle
    gain — the checkable premise X from AuditConditional §7,
    restated here as `hcover` on the bundle gain), then the joint
    score pins 9L within 9·εe, i.e. L within εe. The audit
    conditional restated entirely in the engine's [0,1] units.
  * SINGLE-TASK CONSISTENCY: `bg_bundle_gain_of_const`: when all
    nine capability-tasks are the SAME task, the bundle Lean gain
    IS the single-task audit gain — the two definitions agree
    where they overlap.

  CONDITIONS, stated plainly (nothing hidden): the conversion
  identifies a capability's Lean spec with the baseline's engine
  rules-share on the task measuring that capability
  (`hG`/`hT` in `bg_conversion`); the bundle bound needs nine
  capability-tasks; the pin needs the coverage premise
  (spec-sum ≤ bundle gain), which is exactly the checkable X of
  AuditConditional §7 transported into engine units. The engine
  gain formula used here is the Round 3 formula as coded
  (`bgEngGain_two` matches `audit_task` line for line); if the
  Round 4 engine work changes the FORMULA (not just the baseline
  set), this file must be re-checked against the new formula.
-/

/-!
  ROUND 5 ADDENDUM (2026-12-09, proof blue — §6 below).

  VERDICT ON THE ROUND 4 BRIDGE (manager's task 2): R25a
  CONFIRMED, R25b CONFIRMED, R25c CONFIRMED, R25d CONFIRMED —
  each reproduced in blue's own file on blue's own definitions
  (§6, `bg_identification_can_fail`, `bg_keystone_without_hcover_false`,
  `bg_single_vs_bundle_incomparable`, `bg_strengthening_widens_pin`).

  (a) THREE BASELINES, NOT TWO: the engine now has three
  (`engine/shortcut_audit.py: audit_task` — greedy, template,
  LOCAL SEARCH; `shortcut_gain = max(g, t, l) / n`). §6 adds the
  third baseline everywhere: `bgLocalState` / `bgLocalScore` /
  `bgLocalJoint`, `bgBundleGainOf3`, `bg_bundle_gain_of_le3`,
  `bg_conversion3`, `bg_pin_from_engine_gain_checked`.
  `bgEngGain_three` matches the coded three-baseline formula line
  for line. `bg_gain3_strictly_above_gain2` reproduces red's
  seed-302 numbers: three-baseline gain 8/9 > two-baseline 7/9.
  The §5 two-baseline keystone (`bg_pin_from_engine_gain`) is
  SUPERSEDED — it models the Round 3 two-baseline engine, which
  no longer exists — and is kept untouched for the record, not
  deleted. The deliverable keystone is §6's checked form.

  (b) R25a, FIXED BY RESTATEMENT: the spec=share identification
  (`gspec (T i) i = bgSpecOf (gk i) (nk i)`) is ASSUMED, not
  proved — stated plainly here and in every §6 theorem that uses
  it, where it appears as an explicit NAMED premise (hG/hT/hL).
  `bg_identification_can_fail` reproduces the failure (a baseline
  with Lean spec 1 per capability has `bgSpecOf 0 3 = 0`, so hG is
  false for it), and `bg_no_identification_no_bound` proves the
  identification is load-bearing: drop it and engine gains of 0
  coexist with a bundle gain of 9. What is proved is the
  CONDITIONAL conversion; what is assumed is the identification.
  No theorem presents the assumption as a theorem.

  (c) R25b, ANSWERED BY RESTATEMENT: the keystone WITHOUT hcover
  is FALSE (reproduced, three baselines: J = 900, 9L = 0, all
  other premises hold). The §6 keystone
  (`bg_pin_from_engine_gain_checked`) replaces hcover with the
  CHECKED premise: the measured checker output
  (`bgCheckX = true`, proved correct by `bgCheckX_iff`) PLUS the
  named bridge identifications hF/hH (the same factoring as
  AuditConditional R24g, now explicit in the Bridge too). The
  R25b witness fails the new keystone because hH fails
  (`bg_r25b_witness_fails_hH`), and the file says so.

  (d) R25d, ANSWERED: strengthening WIDENS the pin — confirmed
  (gain 0 → 1 when adding a baseline) — and the direction is
  CORRECT, proved three ways: the minimal width 9 × gain is
  monotone in the baseline set (`bg_min_width_mono`); widening
  preserves every true pin (`bg_widening_preserves_truth`); and
  when a new baseline captures real spec, the OLD pin's premise
  was FALSE (`bg_old_premise_false_when_new_captures`) — the
  stronger audit does not weaken a true conclusion, it corrects
  a false premise. The pin width is the audit's measured shortcut
  capture; finding more shortcut SHOULD widen the certificate.

  R25c, ANSWERED: the bundle gain and the single-task gain are
  INCOMPARABLE (`bg_single_vs_bundle_incomparable` — bundle 9 vs
  single 1, AND bundle 1 vs single 9). `bg_bundle_gain_of_const`
  is DEGENERATE (it needs all nine capability-tasks to be the
  SAME task) and is labelled as such; the operative conversion
  (`bg_conversion3`) uses nine per-task gains, never a
  single-task gain.
-/

/-!
  ROUND 6 ADDENDUM (2026-12-09, proof blue — §7 below).

  MANAGER'S DECISION ON hH (binding, recorded here): the
  definitional reading (L := held-out total) is REJECTED. Defining
  L as the held-out total makes the pin true by definition but
  changes what L means — Mohamed's L is general intelligence, not
  "score on held-out tasks". The claim stays conditional with hH
  as an EXPLICIT NAMED PREMISE, and whether held-out performance
  actually tracks general intelligence stays an EMPIRICAL question
  for the decisive transfer experiment, not something defined
  away. Do NOT close hH by redefinition. Do NOT define the
  goalpost away. Nothing in §7 defines L as a measured total:
  the measured totals are premises' INPUTS, and the latent pin
  still takes hH as a named premise.

  VERDICT ON THE ROUND 5 BRIDGE (manager's gate + verification
  §H2/§H3): the engine's X uses SUM-OF-MAXES
  (`engine/held_out.py:394`, `audit_gain_total` = SUM of the
  per-task audit gains; Lean `ac5FamGain`) while the §6 checked
  keystone's hX uses MAX-OF-SUMS (`bgBundleGainOf3`,
  Bridge.lean:1001). Witness: per-task gains (1,0)/(0,1) give
  sum-of-maxes 2, max-of-sums 1; a measured spec of 3/2 PASSES
  the engine's X while FAILING the Bridge keystone's hX. The two
  Round 5 deliverables do not plug into each other. THE ONE
  AGGREGATION IS SUM-OF-MAXES (coordinator's Round 6 decision,
  from the manager's brief): §7 restates the Bridge keystone
  (`bg7_pin_from_engine_gain_checked`) on sum-of-maxes
  (`bg7FamGain`), matching the engine's definition exactly
  (per-task gain = rules share in [0,1]; family gain = SUM over
  tasks of per-task gains), and re-checks the witness under the
  fixed keystone. No principled reason for max-of-sums was
  found: max-of-sums is the STRONGER threshold (it demands one
  baseline dominate the whole family), and the engine's audit
  never computes it — the engine computes, per task, the best
  baseline on THAT task, then sums. The §6 keystone
  (`bg_pin_from_engine_gain_checked`) is SUPERSEDED (its hX
  threshold is not the engine's X) and is kept untouched for the
  record. Nothing §0–§6 is deleted or changed except the FALSE
  docstring on `bgEngGain_three` (corrected below) and the
  SUPERSEDED marker on the §6 keystone.

  (b) SEVEN BASELINES, NOT THREE: the engine now has seven
  (`engine/shortcut_audit.py: BASELINE_NAMES` — greedy,
  template, local_search, lookahead, beam8, beam_repair,
  exhaustive; `shortcut_gain` = best over all seven). §7 adds
  the four new baselines everywhere (lookahead+repair,
  beam-8, beam-4+repair, exhaustive), with seven spec
  functions, seven identification assumptions named
  hG/hT/hL/hK/hB/hR/hE, and the seven-way family gain
  `bg7FamGain`. `bgEngGain_seven` matches the coded
  seven-baseline formula. The seed-317 numbers are reproduced
  (`bg7_strengthening_seed317`: 16/19 → 17/19).

  (c) R28a–e ANSWERED in §7 (each a Lean theorem, none prose):
  R28a identification still fails for the FOUR NEW baselines
  (`bg7_identification_fails_new`); R28b keystone without
  hcover still false with seven baselines
  (`bg7_keystone_without_hcover_false`), and the witness fails
  the new keystone exactly at hH (`bg7_witness_fails_hH`);
  R28c strengthening widens the pin — seed-317 numbers, and
  the direction stays correct (widening preserves truth, by
  `bg_widening_preserves_truth`); R28d the factor-9 bound fails
  without identification, seven baselines
  (`bg7_bound_fails_without_identification`); R28e the bridge
  converts the RAW rules share, not the contentful one
  (`bg7_raw_vs_contentful`) — a stated scope limit: the
  keystone bounds raw capture; the ranking tie-break uses
  contentful rules, a different quantity the keystone does not
  bound.

  (d) BEAM WIDTH — BOUNDARY STATED PLAINLY (see §7, "Beam
  width"): red's general beam-width theorem
  (`red5_beam_width_general_pow2`) is proved for powers of 2
  ONLY: for EVERY p, beam-(2^p) misses ([CountEq (p+2)], p+2)
  while brute force solves. ARBITRARY widths are OPEN: no
  theorem in this file claims beam-w misses for arbitrary w.
  The obstruction is named exactly: the beam-invariant
  induction (on CountEq-only tasks the beam is the first w lex
  prefixes) is proved by red only in the powers-of-2 counting;
  the general-w counting step is not proved here. Instances
  w = 1, 2, 4, 8, 16 are proved in red's file; nothing more is
  claimed.
-/

namespace BG

/-! ## §0. Division helpers (core Lean has no Rat div-order lemmas). -/

/-- Non-negativity of a quotient. -/
theorem bg_div_nonneg {x n : Rat} (hx : 0 ≤ x) (hn : 0 < n) : 0 ≤ x / n := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hn))
#print axioms bg_div_nonneg

/-- A quotient by a positive denominator is ≤ 1 when the numerator
    is at most the denominator. -/
theorem bg_div_le_one {x n : Rat} (hx : x ≤ n) (hn : 0 < n) : x / n ≤ 1 := by
  have hne : n ≠ 0 := Rat.ne_of_gt hn
  have h1 : x / n * n = x := Rat.div_mul_cancel hne
  have h2 : (x / n) * n ≤ 1 * n := by rw [h1]; grind
  exact Rat.le_of_mul_le_mul_right h2 hn
#print axioms bg_div_le_one

/-- Quotients by a common positive denominator preserve ≤. -/
theorem bg_div_le_div {a b n : Rat} (h : a ≤ b) (hn : 0 < n) : a / n ≤ b / n := by
  have hne : n ≠ 0 := Rat.ne_of_gt hn
  have h1 : a / n * n = a := Rat.div_mul_cancel hne
  have h2 : b / n * n = b := Rat.div_mul_cancel hne
  have h3 : (a / n) * n ≤ (b / n) * n := by rw [h1, h2]; exact h
  exact Rat.le_of_mul_le_mul_right h3 hn
#print axioms bg_div_le_div

/-! ## §1. The engine side: rules share. -/

/-- Max of a list of naturals (rule counts). -/
def bgListMaxNat : List Nat → Nat := List.foldr max 0

/-- The max is at least every element of its list. -/
theorem bgListMaxNat_ge_of_mem {k : Nat} {ks : List Nat} (hk : k ∈ ks) :
    k ≤ bgListMaxNat ks := by
  induction ks with
  | nil => exact absurd hk (by simp)
  | cons a ks ih =>
    rw [List.mem_cons] at hk
    show k ≤ max a (bgListMaxNat ks)
    rcases hk with h | h
    · rw [← h]; grind
    · have h2 := ih h; grind
#print axioms bgListMaxNat_ge_of_mem

/-- The max is at most any common upper bound. -/
theorem bgListMaxNat_le_of_all {m : Nat} {ks : List Nat}
    (h : ∀ k ∈ ks, k ≤ m) : bgListMaxNat ks ≤ m := by
  induction ks with
  | nil => simp [bgListMaxNat]
  | cons a ks ih =>
    have ha : a ≤ m := h a (by simp)
    have hr : ∀ k ∈ ks, k ≤ m := fun k hk => h k (by simp [hk])
    have ih2 := ih hr
    show max a (bgListMaxNat ks) ≤ m
    grind
#print axioms bgListMaxNat_le_of_all

/-- THE ENGINE GAIN, over a list of baseline rule-counts: the best
    baseline's share of the rules. With two baselines this is
    exactly the engine's formula `max(greedy, template) / n`
    (see `bgEngGain_two`). The list form absorbs any strengthened
    baseline set. `n = 0` (a task with no rules) gives gain 0,
    matching the engine's `0.0` fallback. -/
def bgEngGain (ks : List Nat) (n : Nat) : Rat :=
  if n = 0 then 0 else (bgListMaxNat ks : Rat) / (n : Rat)

/-- The engine gain, when the rule total is non-zero. -/
theorem bgEngGain_of_ne_zero {ks : List Nat} {n : Nat} (hn : n ≠ 0) :
    bgEngGain ks n = (bgListMaxNat ks : Rat) / (n : Rat) := by
  unfold bgEngGain; simp only [hn, ite_false]
#print axioms bgEngGain_of_ne_zero

/-- The engine gain of a rule-less task is 0. -/
theorem bgEngGain_of_zero (ks : List Nat) : bgEngGain ks 0 = 0 := by
  unfold bgEngGain; simp
#print axioms bgEngGain_of_zero

/-- RANGE, ENGINE GAIN: the engine gain is a share in [0,1]
    whenever every baseline count is within the rule total. -/
theorem bgEngGain_range (ks : List Nat) (n : Nat)
    (h : ∀ k ∈ ks, k ≤ n) :
    0 ≤ bgEngGain ks n ∧ bgEngGain ks n ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp only [bgEngGain_of_zero]; constructor <;> grind
  · rw [bgEngGain_of_ne_zero hn]
    have hnR : (0 : Rat) < (n : Rat) := by
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      exact_mod_cast hpos
    have hmax : bgListMaxNat ks ≤ n := bgListMaxNat_le_of_all h
    have hmaxR : (bgListMaxNat ks : Rat) ≤ (n : Rat) := by exact_mod_cast hmax
    have hnn : (0 : Rat) ≤ (bgListMaxNat ks : Rat) := by exact_mod_cast Nat.zero_le _
    exact ⟨bg_div_nonneg hnn hnR, bg_div_le_one hmaxR hnR⟩
#print axioms bgEngGain_range

/-- TWO BASELINES: the engine gain over [g, t] is exactly the
    engine's coded formula `max(g, t) / n`. -/
theorem bgEngGain_two (g t n : Nat) :
    bgEngGain [g, t] n =
      (if n = 0 then (0 : Rat) else ((max g t : Nat) : Rat) / (n : Rat)) := by
  have hmax : bgListMaxNat [g, t] = max g t := by
    show max g (max t 0) = max g t
    grind
  unfold bgEngGain
  rw [hmax]
#print axioms bgEngGain_two

/-- MONOTONICITY IN THE BASELINE SET: adding baselines can only
    increase the engine gain. Strengthening the audit (Round 4
    engine work) never lowers the gain — it can only raise the
    threshold, i.e. weaken the pin, never falsely tighten it. -/
theorem bgEngGain_mono {ks ks' : List Nat} (n : Nat)
    (h : ∀ k ∈ ks, k ∈ ks') : bgEngGain ks n ≤ bgEngGain ks' n := by
  by_cases hn : n = 0
  · subst hn; simp [bgEngGain_of_zero]
  · rw [bgEngGain_of_ne_zero hn, bgEngGain_of_ne_zero hn]
    have hle : bgListMaxNat ks ≤ bgListMaxNat ks' := by
      apply bgListMaxNat_le_of_all
      intro k hk
      exact bgListMaxNat_ge_of_mem (h k hk)
    have hleR : (bgListMaxNat ks : Rat) ≤ (bgListMaxNat ks' : Rat) := by
      exact_mod_cast hle
    have hnR : (0 : Rat) < (n : Rat) := by
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      exact_mod_cast hpos
    exact bg_div_le_div hleR hnR
#print axioms bgEngGain_mono

/-! ## §2. The Lean side: the joint object (re-proved standalone). -/

/-- A model's joint state: shared latent factor `L`, capability-specific
    factors `spec i`, loadings `load i`. -/
structure BGState where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat

/-- Performance in capability `i`. -/
def bgPerf (st : BGState) (i : Nat) : Rat := st.load i * st.L + st.spec i

/-- Joint score over a list of capability indices. -/
def bgScore (st : BGState) (idxs : List Nat) : Rat := (idxs.map (bgPerf st)).sum

/-- Total loading / total specific factor of a list. -/
def bgLoadSum (st : BGState) (idxs : List Nat) : Rat := (idxs.map st.load).sum
def bgSpecSum (st : BGState) (idxs : List Nat) : Rat := (idxs.map st.spec).sum

/-- The bundle: all nine capabilities together, ONE joint object. -/
def bgBundle : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The JOINT score. -/
def bgJ (st : BGState) : Rat := bgScore st bgBundle

/-- JOINT DECOMPOSITION: a joint score over any list is its total
    loading times L plus its total specific factor. -/
theorem bgScore_decomp (st : BGState) (idxs : List Nat) :
    bgScore st idxs = bgLoadSum st idxs * st.L + bgSpecSum st idxs := by
  induction idxs with
  | nil => simp only [bgScore, bgLoadSum, bgSpecSum, List.map_nil, List.sum_nil]; grind
  | cons i idxs ih =>
    simp only [bgScore, bgLoadSum, bgSpecSum, List.map_cons, List.sum_cons, bgPerf] at *
    rw [ih]
    grind
#print axioms bgScore_decomp

/-- The total loading of a list is 0 when every loading in it is 0. -/
theorem bgLoadSum_eq_zero (st : BGState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, st.load i = 0) :
    bgLoadSum st idxs = 0 := by
  induction idxs with
  | nil => simp [bgLoadSum]
  | cons i idxs ih =>
    simp only [bgLoadSum, List.map_cons, List.sum_cons] at *
    have hi : st.load i = 0 := h i (by simp)
    have hr : ∀ j ∈ idxs, st.load j = 0 := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    rw [hi, ih2]
    grind
#print axioms bgLoadSum_eq_zero

/-- If every loading in the list is 1, the total loading is the length. -/
theorem bgLoadSum_unit (st : BGState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, st.load i = 1) :
    bgLoadSum st idxs = (idxs.length : Rat) := by
  induction idxs with
  | nil => simp [bgLoadSum]
  | cons i idxs ih =>
    simp only [bgLoadSum, List.map_cons, List.sum_cons] at *
    have hi : st.load i = 1 := h i (by simp)
    have hr : ∀ j ∈ idxs, st.load j = 1 := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms bgLoadSum_unit

/-- The total specific factor of a list is non-negative when every
    specific factor in the list is. -/
theorem bgSpecSum_nonneg (st : BGState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 0 ≤ st.spec i) :
    0 ≤ bgSpecSum st idxs := by
  induction idxs with
  | nil => simp [bgSpecSum]
  | cons i idxs ih =>
    simp only [bgSpecSum, List.map_cons, List.sum_cons] at *
    have hi : 0 ≤ st.spec i := h i (by simp)
    have hr : ∀ j ∈ idxs, 0 ≤ st.spec j := fun j hj => h j (by simp [hj])
    grind
#print axioms bgSpecSum_nonneg

/-- The total specific factor of a list is at most length × ε when
    every specific factor in the list is at most ε. -/
theorem bgSpecSum_le (st : BGState) (idxs : List Nat) (ε : Rat)
    (h : ∀ i ∈ idxs, st.spec i ≤ ε) :
    bgSpecSum st idxs ≤ (idxs.length : Rat) * ε := by
  induction idxs with
  | nil => simp [bgSpecSum]
  | cons i idxs ih =>
    simp only [bgSpecSum, List.map_cons, List.sum_cons] at *
    have hi : st.spec i ≤ ε := h i (by simp)
    have hr : ∀ j ∈ idxs, st.spec j ≤ ε := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms bgSpecSum_le

/-- A sum of constant terms is length × the constant. -/
theorem bg_map_const_sum (f : Nat → Rat) (idxs : List Nat) (c : Rat)
    (h : ∀ i ∈ idxs, f i = c) :
    (idxs.map f).sum = (idxs.length : Rat) * c := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : f i = c := h i (by simp)
    have hr : ∀ j ∈ idxs, f j = c := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rw [hi, ih2]
    grind
#print axioms bg_map_const_sum

/-- The total specific factor of the bundle when every specific factor
    is the constant `c`. -/
theorem bgSpecSum_const_state (L c : Rat) (load : Nat → Rat) :
    bgSpecSum ⟨L, fun _ => c, load⟩ bgBundle = 9 * c := by
  have hh := bg_map_const_sum (fun _ : Nat => c) bgBundle c (fun i _ => rfl)
  have hlen : (bgBundle.length : Rat) = 9 := by simp [bgBundle]
  rw [hlen] at hh
  show (bgBundle.map (fun _ => c)).sum = 9 * c
  exact hh
#print axioms bgSpecSum_const_state

/-- JOINT DECOMPOSITION, UNIT LOADINGS: the workhorse — J = 9L + spec-sum. -/
theorem bgJ_decomp_unit (st : BGState)
    (hload : ∀ i ∈ bgBundle, st.load i = 1) :
    bgJ st = 9 * st.L + bgSpecSum st bgBundle := by
  have hd := bgScore_decomp st bgBundle
  have hW := bgLoadSum_unit st bgBundle hload
  have hlen : (bgBundle.length : Rat) = 9 := by simp [bgBundle]
  rw [hlen] at hW
  show bgScore st bgBundle = 9 * st.L + bgSpecSum st bgBundle
  rw [hd, hW]
#print axioms bgJ_decomp_unit

/-- SOUNDNESS, CORE: a shortcut (load-0) state's joint score is its
    total specific factor — no L term at all. -/
theorem bg_shortcut_J_eq_spec (st : BGState) (hload : ∀ i, st.load i = 0) :
    bgJ st = bgSpecSum st bgBundle := by
  have hdec := bgScore_decomp st bgBundle
  have hW := bgLoadSum_eq_zero st bgBundle (fun i _ => hload i)
  show bgScore st bgBundle = bgSpecSum st bgBundle
  rw [hdec, hW]
  grind
#print axioms bg_shortcut_J_eq_spec

/-! ## §3. Tasks, baselines, and the single-task audit gain. -/

/-- A task: its rule set and its ideal drawing. -/
structure BGTask where
  rules : List Nat
  ideal : List Nat

/-- The greedy-local baseline's state on a task. -/
def bgGreedyState (gspec : BGTask → Nat → Rat) (t : BGTask) : BGState :=
  ⟨0, gspec t, fun _ => 0⟩

/-- The template baseline's state. -/
def bgTemplateState (tspec : Nat → Rat) : BGState :=
  ⟨0, tspec, fun _ => 0⟩

/-- The greedy baseline's joint score on a task. -/
def bgGreedyScore (gspec : BGTask → Nat → Rat) (t : BGTask) : Rat :=
  bgJ (bgGreedyState gspec t)

/-- The template baseline's joint score. -/
def bgTemplateScore (tspec : Nat → Rat) : Rat :=
  bgJ (bgTemplateState tspec)

/-- THE LEAN AUDIT GAIN (single task): the best shortcut baseline's
    joint score — the larger of the greedy and template scores.
    (Mirror of `acAuditGain`; see `bg_bundle_gain_of_const` for
    how it meets the bundle gain.) -/
def bgAuditGain (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (t : BGTask) : Rat :=
  if bgTemplateScore tspec ≤ bgGreedyScore gspec t then bgGreedyScore gspec t
  else bgTemplateScore tspec

/-! ## §4. The conversion: per-capability identity, bundle factor 9. -/

/-- A baseline's per-capability spec from engine counts: on the task
    measuring a capability (n rules), the baseline satisfies k rules;
    its spec is the share k/n. This is the identification the whole
    conversion rests on, stated as a definition, not smuggled in. -/
def bgSpecOf (k n : Nat) : Rat := if n = 0 then 0 else (k : Rat) / (n : Rat)

/-- The per-capability spec, when the rule total is non-zero. -/
theorem bgSpecOf_of_ne_zero {k n : Nat} (hn : n ≠ 0) :
    bgSpecOf k n = (k : Rat) / (n : Rat) := by
  unfold bgSpecOf; simp only [hn, ite_false]
#print axioms bgSpecOf_of_ne_zero

/-- The per-capability spec of a rule-less task is 0. -/
theorem bgSpecOf_of_zero (k : Nat) : bgSpecOf k 0 = 0 := by
  unfold bgSpecOf; simp
#print axioms bgSpecOf_of_zero

/-- RANGE, PER-CAPABILITY SPEC: a share is in [0,1] whenever the
    count is within the total. -/
theorem bgSpecOf_range (k n : Nat) (h : k ≤ n) :
    0 ≤ bgSpecOf k n ∧ bgSpecOf k n ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp only [bgSpecOf_of_zero]; constructor <;> grind
  · rw [bgSpecOf_of_ne_zero hn]
    have hnR : (0 : Rat) < (n : Rat) := by
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      exact_mod_cast hpos
    have hkR : (k : Rat) ≤ (n : Rat) := by exact_mod_cast h
    have hk0 : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le _
    exact ⟨bg_div_nonneg hk0 hnR, bg_div_le_one hkR hnR⟩
#print axioms bgSpecOf_range

/-- CONVERSION, PER CAPABILITY (factor 1 — THE SAME QUANTITY): a
    baseline's per-capability Lean spec on a task EQUALS the engine
    gain on that task. The Lean gain and the engine gain denote the
    same quantity per capability; the factor 9 below comes only
    from summing nine capabilities. -/
theorem bg_specOf_eq_engGain (k n : Nat) :
    bgSpecOf k n = bgEngGain [k] n := by
  have hmax : bgListMaxNat [k] = k := by
    show max k 0 = k
    grind
  unfold bgSpecOf bgEngGain
  rw [hmax]
#print axioms bg_specOf_eq_engGain

/-- A sum is at most length × any common upper bound. -/
theorem bgSum_le_length_mul (ss : List Rat) (m : Rat)
    (h : ∀ x ∈ ss, x ≤ m) : ss.sum ≤ (ss.length : Rat) * m := by
  induction ss with
  | nil => simp
  | cons a ss ih =>
    have ha : a ≤ m := h a (by simp)
    have hr : ∀ x ∈ ss, x ≤ m := fun x hx => h x (by simp [hx])
    have ih2 := ih hr
    simp only [List.sum_cons, List.length_cons]
    push_cast
    grind
#print axioms bgSum_le_length_mul

/-- A sum of K copies of a constant is K × the constant. -/
theorem bgSum_replicate (c : Rat) (K : Nat) :
    (List.replicate K c).sum = (K : Rat) * c := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.replicate_succ, List.sum_cons, ih]; push_cast; grind
#print axioms bgSum_replicate

/-- The bundle gain from per-capability shares: their sum. -/
def bgBundleGain (ss : List Rat) : Rat := ss.sum

/-- BUNDLE BOUND (factor 9): nine per-capability shares, each at
    most m, sum to at most 9·m. -/
theorem bg_bundle_gain_nine (ss : List Rat) (m : Rat)
    (hlen : ss.length = 9) (h : ∀ x ∈ ss, x ≤ m) :
    bgBundleGain ss ≤ 9 * m := by
  have h1 := bgSum_le_length_mul ss m h
  have h2 : (ss.length : Rat) = 9 := by
    rw [hlen]
    simp
  rw [h2] at h1
  exact h1
#print axioms bg_bundle_gain_nine

/-- BUNDLE EQUALITY (factor 9, exact): nine uniform shares sum to
    exactly 9 × the share. The conversion factor 9 is exact, not
    an approximation. -/
theorem bg_bundle_gain_uniform (g : Rat) :
    bgBundleGain (List.replicate 9 g) = 9 * g := by
  show (List.replicate 9 g).sum = 9 * g
  rw [bgSum_replicate]
  simp
#print axioms bg_bundle_gain_uniform

/-- A bundle sum is at most 9 × any bound on its per-capability terms. -/
theorem bgBundleSum_le (f : Nat → Rat) (εe : Rat)
    (h : ∀ i ∈ bgBundle, f i ≤ εe) :
    (bgBundle.map f).sum ≤ 9 * εe := by
  have hmem : ∀ x ∈ bgBundle.map f, x ≤ εe := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h i hi
  have h1 := bgSum_le_length_mul (bgBundle.map f) εe hmem
  have hlen : ((bgBundle.map f).length : Rat) = 9 := by
    rw [List.length_map]
    simp [bgBundle]
  rw [hlen] at h1
  exact h1
#print axioms bgBundleSum_le

/-! ## §5. The bundle Lean gain and the pin in engine units. -/

/-- The greedy baseline's bundle total over the 9 capability-tasks. -/
def bgGreedyJoint (gspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i => gspec (T i) i)).sum

/-- The template baseline's bundle total. -/
def bgTemplateJoint (tspec : Nat → Rat) : Rat :=
  (bgBundle.map tspec).sum

/-- THE BUNDLE LEAN GAIN: the best baseline's total over the 9
    capability-tasks — the Lean gain in [0,9], as opposed to the
    engine's per-task gain in [0,1]. -/
def bgBundleGainOf (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (T : Nat → BGTask) : Rat :=
  max (bgGreedyJoint gspec T) (bgTemplateJoint tspec)

/-- BUNDLE GAIN BOUND: if every per-capability baseline spec is
    ≤ εe, the bundle Lean gain is ≤ 9·εe. -/
theorem bg_bundle_gain_of_le (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (T : Nat → BGTask) (εe : Rat)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i ≤ εe)
    (hT : ∀ i ∈ bgBundle, tspec i ≤ εe) :
    bgBundleGainOf gspec tspec T ≤ 9 * εe := by
  unfold bgBundleGainOf bgGreedyJoint bgTemplateJoint
  have h1 := bgBundleSum_le (fun i => gspec (T i) i) εe hG
  have h2 := bgBundleSum_le tspec εe hT
  grind
#print axioms bg_bundle_gain_of_le

/-- CONVERSION, BUNDLE (factor 9): under the identification of
    each capability's Lean spec with the baseline's engine
    rules-share on that capability's task, the bundle Lean gain
    is at most 9 × the largest per-task engine gain bound. -/
theorem bg_conversion (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (T : Nat → BGTask) (gk tk nk : Nat → Nat) (εe : Rat)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hε : ∀ i ∈ bgBundle, bgSpecOf (gk i) (nk i) ≤ εe ∧
      bgSpecOf (tk i) (nk i) ≤ εe) :
    bgBundleGainOf gspec tspec T ≤ 9 * εe := by
  apply bg_bundle_gain_of_le
  · intro i hi; rw [hG i hi]; exact (hε i hi).1
  · intro i hi; rw [hT i hi]; exact (hε i hi).2
#print axioms bg_conversion

/-- CONVERSION IN ENGINE UNITS: the same bound, with the
    per-capability shares written as the engine gains on the
    capability-tasks (via `bg_specOf_eq_engGain`). This is the
    form the engine actually outputs: nine per-task gains. -/
theorem bg_conversion_engine_units (gspec : BGTask → Nat → Rat)
    (tspec : Nat → Rat) (T : Nat → BGTask) (gk tk nk : Nat → Nat)
    (εe : Rat)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hε : ∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) ≤ εe ∧
      bgEngGain [tk i] (nk i) ≤ εe) :
    bgBundleGainOf gspec tspec T ≤ 9 * εe := by
  apply bg_conversion gspec tspec T gk tk nk εe hG hT
  intro i hi
  obtain ⟨h1, h2⟩ := hε i hi
  rw [← bg_specOf_eq_engGain] at h1 h2
  exact ⟨h1, h2⟩
#print axioms bg_conversion_engine_units

/-- THE PIN IN ENGINE UNITS: if every per-capability spec is ≤ εe
    (a [0,1] rules-share bound), the joint score pins 9L within
    9·εe — i.e. L within εe. The audit conditional restated
    entirely in the engine's units. -/
theorem bg_pin_engine_units (st : BGState) (εe : Rat)
    (hload : ∀ i ∈ bgBundle, st.load i = 1)
    (hspec0 : ∀ i ∈ bgBundle, 0 ≤ st.spec i)
    (hshare : ∀ i ∈ bgBundle, st.spec i ≤ εe) :
    bgJ st - 9 * εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st := by
  have hdec := bgJ_decomp_unit st hload
  have hS : bgSpecSum st bgBundle ≤ 9 * εe := by
    have h1 := bgSpecSum_le st bgBundle εe hshare
    have hlen : (bgBundle.length : Rat) = 9 := by simp [bgBundle]
    rw [hlen] at h1
    exact h1
  have hS0 := bgSpecSum_nonneg st bgBundle hspec0
  constructor <;> grind
#print axioms bg_pin_engine_units

/-- KEYSTONE — THE PIN FROM THE ENGINE GAIN: if every per-task
    engine gain is ≤ εe (the audit output, in [0,1] units) and
    the model's spec-sum is covered by the bundle gain (the
    checkable premise X of AuditConditional §7, transported into
    engine units), then the joint score pins 9L within 9·εe.
    This is the restated audit conditional with the engine's
    gain as the premise — the bridge the Round 3 flag asked for. -/
theorem bg_pin_from_engine_gain (st : BGState)
    (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (T : Nat → BGTask) (gk tk nk : Nat → Nat) (εe : Rat)
    (hload : ∀ i ∈ bgBundle, st.load i = 1)
    (hspec0 : ∀ i ∈ bgBundle, 0 ≤ st.spec i)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hε : ∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) ≤ εe ∧
      bgEngGain [tk i] (nk i) ≤ εe)
    (hcover : bgSpecSum st bgBundle ≤ bgBundleGainOf gspec tspec T) :
    bgJ st - 9 * εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st := by
  have hconv := bg_conversion_engine_units gspec tspec T gk tk nk εe hG hT hε
  have hdec := bgJ_decomp_unit st hload
  have hS0 := bgSpecSum_nonneg st bgBundle hspec0
  constructor <;> grind
#print axioms bg_pin_from_engine_gain

/-- SINGLE-TASK CONSISTENCY: when all nine capability-tasks are
    the SAME task, the bundle Lean gain IS the single-task audit
    gain. The two definitions agree where they overlap — the
    bundle gain is the audit gain summed over nine distinct
    tasks, not a different quantity. -/
theorem bg_bundle_gain_of_const (gspec : BGTask → Nat → Rat)
    (tspec : Nat → Rat) (t : BGTask) :
    bgBundleGainOf gspec tspec (fun _ => t) = bgAuditGain gspec tspec t := by
  have hG : bgGreedyJoint gspec (fun _ => t) = bgGreedyScore gspec t := by
    show (bgBundle.map (fun i => gspec t i)).sum = bgJ (bgGreedyState gspec t)
    have h := bg_shortcut_J_eq_spec (bgGreedyState gspec t) (fun _ => rfl)
    rw [h]
    rfl
  have hT : bgTemplateJoint tspec = bgTemplateScore tspec := by
    show (bgBundle.map tspec).sum = bgJ (bgTemplateState tspec)
    have h := bg_shortcut_J_eq_spec (bgTemplateState tspec) (fun _ => rfl)
    rw [h]
    rfl
  show max (bgGreedyJoint gspec (fun _ => t)) (bgTemplateJoint tspec) = _
  rw [hG, hT]
  unfold bgAuditGain
  split <;> grind
#print axioms bg_bundle_gain_of_const

/-! ## §6. ROUND 5 — three baselines + the identification named
    + the keystone checked (R25a–R25d).

    The §5 two-baseline keystone is SUPERSEDED (it models the
    Round 3 engine, which had two baselines; the Round 4 engine
    has three) and is kept untouched above for the record. The
    deliverable keystone is `bg_pin_from_engine_gain_checked`
    below: three baselines, the spec=share identification as an
    explicit NAMED premise (assumed, not proved — R25a), and the
    coverage premise replaced by the CHECKED premise (the measured
    checker output plus the named bridge identifications hF/hH —
    R25b). Strengthening widens the pin, and the direction is
    proved correct (R25d). The bundle gain and the single-task
    gain are incomparable (R25c).
-/

/-- The local-search baseline's state on a task (the THIRD
    baseline: S1 rule-maximising fill + repair, best with S2
    beam-4 — `engine/shortcut_audit.py: local_search_drawing`). -/
def bgLocalState (lspec : BGTask → Nat → Rat) (t : BGTask) : BGState :=
  ⟨0, lspec t, fun _ => 0⟩

/-- The local-search baseline's joint score on a task. -/
def bgLocalScore (lspec : BGTask → Nat → Rat) (t : BGTask) : Rat :=
  bgJ (bgLocalState lspec t)

/-- The local-search baseline's bundle total over the 9
    capability-tasks. -/
def bgLocalJoint (lspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i => lspec (T i) i)).sum

/-- THE BUNDLE LEAN GAIN, THREE BASELINES: the best baseline's
    total over the 9 capability-tasks — the Lean gain in [0,9],
    as opposed to the engine's per-task gain in [0,1]. -/
def bgBundleGainOf3 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  max (bgGreedyJoint gspec T) (max (bgTemplateJoint tspec) (bgLocalJoint lspec T))

/-- THREE BASELINES (ROUND 4 ENGINE ONLY — CORRECTED IN ROUND 6):
    the engine gain over [g, t, l] is `max(g, t, l) / n`. This
    matched the coded formula of the ROUND 4 engine
    (`engine/shortcut_audit.py: audit_task`, three baselines).
    It does NOT match the current engine: the Round 5 engine has
    SEVEN baselines, and `audit_task` now takes the max over
    seven (`BASELINE_NAMES`). The Round 5 docstring claiming
    this was "exactly the engine's coded formula" was FALSE for
    the current engine (verification §H3) and is corrected here,
    not deleted. The current formula is `bgEngGain_seven`
    (§7). This theorem is kept untouched as a true statement
    about the three-baseline list. -/
theorem bgEngGain_three (g t l n : Nat) :
    bgEngGain [g, t, l] n =
      (if n = 0 then (0 : Rat) else ((max g (max t l) : Nat) : Rat) / (n : Rat)) := by
  have hmax : bgListMaxNat [g, t, l] = max g (max t l) := by
    show max g (max t (max l 0)) = max g (max t l)
    grind
  unfold bgEngGain
  rw [hmax]
#print axioms bgEngGain_three

/-- THREE BASELINES DOMINATE TWO: adding the local-search baseline
    can only raise the bundle gain (never lower it). -/
theorem bg_gain3_ge_gain2 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec : BGTask → Nat → Rat) (T : Nat → BGTask) :
    bgBundleGainOf gspec tspec T ≤ bgBundleGainOf3 gspec tspec lspec T := by
  unfold bgBundleGainOf bgBundleGainOf3
  grind
#print axioms bg_gain3_ge_gain2

/-- SEED 302, REPRODUCED (red's `r4_gain3_strictly_above_gain2`):
    the three-baseline engine gain is 8/9 while the two-baseline
    gain is 7/9 — the local-search baseline captures 8/9 rules
    where greedy + template capture only 7/9. The strict gap is
    real, not a rounding artifact. -/
theorem bg_gain3_strictly_above_gain2 :
    bgEngGain [7, 0] 9 = 7 / 9 ∧ bgEngGain [7, 0, 8] 9 = 8 / 9 ∧
    (7 : Rat) / 9 < 8 / 9 := by
  refine ⟨?_, ?_, ?_⟩
  · show bgEngGain [7, 0] 9 = (7 : Rat) / 9
    simp [bgEngGain, bgListMaxNat]
  · show bgEngGain [7, 0, 8] 9 = (8 : Rat) / 9
    simp [bgEngGain, bgListMaxNat]
  · grind
#print axioms bg_gain3_strictly_above_gain2

/-- BUNDLE GAIN BOUND, THREE BASELINES: if every per-capability
    baseline spec is ≤ εe, the three-baseline bundle Lean gain is
    ≤ 9·εe. -/
theorem bg_bundle_gain_of_le3 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec : BGTask → Nat → Rat) (T : Nat → BGTask) (εe : Rat)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i ≤ εe)
    (hT : ∀ i ∈ bgBundle, tspec i ≤ εe)
    (hL : ∀ i ∈ bgBundle, lspec (T i) i ≤ εe) :
    bgBundleGainOf3 gspec tspec lspec T ≤ 9 * εe := by
  unfold bgBundleGainOf3 bgGreedyJoint bgTemplateJoint bgLocalJoint
  have h1 := bgBundleSum_le (fun i => gspec (T i) i) εe hG
  have h2 := bgBundleSum_le tspec εe hT
  have h3 := bgBundleSum_le (fun i => lspec (T i) i) εe hL
  grind
#print axioms bg_bundle_gain_of_le3

/-- CONVERSION, BUNDLE, THREE BASELINES (factor 9): under the
    identification of each capability's Lean spec with the
    baseline's engine rules-share on that capability's task — an
    ASSUMED, named premise (hG/hT/hL), not a theorem; see
    `bg_identification_can_fail` — the three-baseline bundle Lean
    gain is at most 9 × the largest per-task engine gain bound. -/
theorem bg_conversion3 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec : BGTask → Nat → Rat) (T : Nat → BGTask)
    (gk tk lk nk : Nat → Nat) (εe : Rat)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hε : ∀ i ∈ bgBundle, bgSpecOf (gk i) (nk i) ≤ εe ∧
      bgSpecOf (tk i) (nk i) ≤ εe ∧ bgSpecOf (lk i) (nk i) ≤ εe) :
    bgBundleGainOf3 gspec tspec lspec T ≤ 9 * εe := by
  apply bg_bundle_gain_of_le3
  · intro i hi; rw [hG i hi]; exact (hε i hi).1
  · intro i hi; rw [hT i hi]; exact (hε i hi).2.1
  · intro i hi; rw [hL i hi]; exact (hε i hi).2.2
#print axioms bg_conversion3

/-- CONVERSION IN ENGINE UNITS, THREE BASELINES: the same bound,
    with the per-capability shares written as the engine gains on
    the capability-tasks (via `bg_specOf_eq_engGain`). This is the
    form the engine actually outputs: nine per-task gains, three
    baselines each. -/
theorem bg_conversion3_engine_units (gspec : BGTask → Nat → Rat)
    (tspec : Nat → Rat) (lspec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk nk : Nat → Nat)
    (εe : Rat)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hε : ∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) ≤ εe ∧
      bgEngGain [tk i] (nk i) ≤ εe ∧ bgEngGain [lk i] (nk i) ≤ εe) :
    bgBundleGainOf3 gspec tspec lspec T ≤ 9 * εe := by
  apply bg_conversion3 gspec tspec lspec T gk tk lk nk εe hG hT hL
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hε i hi
  rw [← bg_specOf_eq_engGain] at h1 h2 h3
  exact ⟨h1, h2, h3⟩
#print axioms bg_conversion3_engine_units

/-- R25a, REPRODUCED (CONFIRMED): the IDENTIFICATION FAILS. A
    legitimate baseline with Lean spec 1 per capability has
    `bgSpecOf 0 3 = 0`, so premise hG is false for it. The
    identification is a stipulation, not a property: it holds only
    for baselines whose Lean spec already equals the engine's
    rules-share. A baseline that scores by a different channel (a
    rule the engine counts differently, a non-rule signal) breaks
    it. The §6 conversion theorems therefore take the
    identification as an explicit NAMED premise — assumed, never
    presented as proved. -/
theorem bg_identification_can_fail :
    ∃ gspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask, ∃ gk nk : Nat → Nat,
      (∀ i ∈ bgBundle, gspec (T i) i = 1) ∧
      (∀ i ∈ bgBundle, bgSpecOf (gk i) (nk i) = 0) := by
  refine ⟨fun _ _ => 1, fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 3, ?_, ?_⟩
  · intro i _; rfl
  · intro i _
    show bgSpecOf 0 3 = 0
    simp [bgSpecOf] <;> grind
#print axioms bg_identification_can_fail

/-- THE IDENTIFICATION IS LOAD-BEARING, FINAL: WITHOUT it, engine
    gains bound NOTHING. A baseline with Lean spec 1 per
    capability (bundle gain 9) has engine gains all 0 — the
    engine's counts (0 of 3 rules) do not see its Lean spec at
    all. The conversion's content lives in the identification
    premise; the engine gains alone determine nothing about the
    Lean gain. -/
theorem bg_no_identification_no_bound :
    ∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ lspec : BGTask → Nat → Rat,
    ∃ T : Nat → BGTask, ∃ gk tk lk nk : Nat → Nat,
      (∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) ≤ 0 ∧
        bgEngGain [tk i] (nk i) ≤ 0 ∧ bgEngGain [lk i] (nk i) ≤ 0) ∧
      bgBundleGainOf3 gspec tspec lspec T = 9 := by
  refine ⟨fun _ _ => 1, fun _ => 0, fun _ _ => 0, fun _ => ⟨[], []⟩,
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 3, ?_, ?_⟩
  · intro i _
    have hgain : bgEngGain [0] 3 = 0 := by simp [bgEngGain, bgListMaxNat] <;> grind
    show bgEngGain [0] 3 ≤ (0 : Rat) ∧ bgEngGain [0] 3 ≤ 0 ∧ bgEngGain [0] 3 ≤ 0
    rw [hgain]
    exact ⟨by grind, by grind, by grind⟩
  · have hG : bgGreedyJoint (fun _ _ => (1 : Rat)) (fun _ => ⟨[], []⟩) = 9 := by
      show (bgBundle.map (fun _ => (1 : Rat))).sum = 9
      simp [bgBundle] <;> grind
    have hT : bgTemplateJoint (fun _ => (0 : Rat)) = 0 := by
      show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
      simp [bgBundle] <;> grind
    have hL : bgLocalJoint (fun _ _ => (0 : Rat)) (fun _ => ⟨[], []⟩) = 0 := by
      show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
      simp [bgBundle] <;> grind
    show max (bgGreedyJoint (fun _ _ => (1 : Rat)) (fun _ => ⟨[], []⟩))
        (max (bgTemplateJoint (fun _ => (0 : Rat)))
          (bgLocalJoint (fun _ _ => (0 : Rat)) (fun _ => ⟨[], []⟩))) = 9
    rw [hG, hT, hL]
    grind
#print axioms bg_no_identification_no_bound

/-- R25b, REPRODUCED (CONFIRMED — THREE BASELINES): the keystone
    WITHOUT hcover is FALSE. With zero baselines, unit loads,
    specs ≥ 0, engine gains ≤ 0, and hG/hT/hL holding, the pin
    conclusion is false (J = 900, 9L = 0). The keystone's content
    is hcover, again — the same premise R18b flagged, now inside
    the bridge. The §6 keystone below replaces it with the
    CHECKED premise. -/
theorem bg_keystone_without_hcover_false :
    ∃ st : BGState, ∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ lspec : BGTask → Nat → Rat,
    ∃ T : Nat → BGTask, ∃ gk tk lk nk : Nat → Nat, ∃ εe : Rat,
    (∀ i ∈ bgBundle, st.load i = 1) ∧
    (∀ i ∈ bgBundle, 0 ≤ st.spec i) ∧
    (∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i)) ∧
    (∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i)) ∧
    (∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i)) ∧
    (∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) ≤ εe ∧
      bgEngGain [tk i] (nk i) ≤ εe ∧ bgEngGain [lk i] (nk i) ≤ εe) ∧
    ¬ (bgJ st - εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, fun _ _ => 0, fun _ => 0, fun _ _ => 0,
    fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 3, 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    have hgain : bgEngGain [0] 3 = 0 := by simp [bgEngGain, bgListMaxNat] <;> grind
    show bgEngGain [0] 3 ≤ (0 : Rat) ∧ bgEngGain [0] 3 ≤ 0 ∧ bgEngGain [0] 3 ≤ 0
    rw [hgain]
    exact ⟨by grind, by grind, by grind⟩
  · intro h
    obtain ⟨h1, _⟩ := h
    have hJ : bgJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
      simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
    rw [hJ] at h1
    grind
#print axioms bg_keystone_without_hcover_false

/-- Family score: a solver's total over a finite family of tasks. -/
def bgFamScore (σ : BGTask → Rat) (fam : List BGTask) : Rat := (fam.map σ).sum

/-- The MEASURED shortcut advantage: issued-family total minus
    held-out-family total. -/
def bgMeasuredSpec (σ : BGTask → Rat) (F Hf : List BGTask) : Rat :=
  bgFamScore σ F - bgFamScore σ Hf

/-- THE CHECKABLE PREMISE X, as a Bool: decide it from the two
    finite family scores and the bundle gain. -/
def bgCheckX (σ : BGTask → Rat) (F Hf : List BGTask) (g : Rat) : Bool :=
  decide (0 ≤ bgMeasuredSpec σ F Hf ∧ bgMeasuredSpec σ F Hf ≤ g)

/-- X IS CHECKABLE: the checker returns true exactly when X holds. -/
theorem bgCheckX_iff (σ : BGTask → Rat) (F Hf : List BGTask) (g : Rat) :
    bgCheckX σ F Hf g = true ↔
      0 ≤ bgMeasuredSpec σ F Hf ∧ bgMeasuredSpec σ F Hf ≤ g := by
  unfold bgCheckX
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; exact decide_eq_true h
#print axioms bgCheckX_iff

/-- Pointwise equality of functions gives equality of maps. -/
theorem bg_map_eq_of_pointwise (f g : Nat → Rat) (l : List Nat)
    (h : ∀ i ∈ l, f i = g i) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : f a = g a := h a (by simp)
    have hr : ∀ i ∈ l, f i = g i := fun i hi => h i (by simp [hi])
    simp only [List.map_cons, ha, ih hr]
#print axioms bg_map_eq_of_pointwise

/-- BRIDGE LEMMA: under hF/hH, the measured spec IS the model's
    spec-sum. This is the identity that transports the checkable
    premise X into the additive model. -/
theorem bg_measured_spec_eq_spec_sum (st : BGState) (F Hf : Nat → BGTask)
    (σ : BGTask → Rat)
    (hload : ∀ i ∈ bgBundle, st.load i = 1)
    (hF : ∀ i ∈ bgBundle, σ (F i) = bgPerf st i)
    (hH : ∀ i ∈ bgBundle, σ (Hf i) = st.L) :
    bgMeasuredSpec σ (bgBundle.map F) (bgBundle.map Hf) = bgSpecSum st bgBundle := by
  have hJF : bgFamScore σ (bgBundle.map F) = bgJ st := by
    show ((bgBundle.map F).map σ).sum = (bgBundle.map (bgPerf st)).sum
    have hmap : (bgBundle.map F).map σ = bgBundle.map (bgPerf st) := by
      rw [List.map_map]
      exact bg_map_eq_of_pointwise _ _ _ (fun i hi => hF i hi)
    rw [hmap]
  have hJH : bgFamScore σ (bgBundle.map Hf) = 9 * st.L := by
    show ((bgBundle.map Hf).map σ).sum = 9 * st.L
    have hmap : (bgBundle.map Hf).map σ = bgBundle.map (fun _ => st.L) := by
      rw [List.map_map]
      exact bg_map_eq_of_pointwise _ _ _ (fun i hi => hH i hi)
    rw [hmap]
    have hh := bg_map_const_sum (fun _ : Nat => st.L) bgBundle st.L (fun i _ => rfl)
    have hlen : (bgBundle.length : Rat) = 9 := by simp [bgBundle]
    rw [hlen] at hh
    exact hh
  have hdec := bgJ_decomp_unit st hload
  show bgFamScore σ (bgBundle.map F) - bgFamScore σ (bgBundle.map Hf) =
    bgSpecSum st bgBundle
  rw [hJF, hJH]
  grind
#print axioms bg_measured_spec_eq_spec_sum

/-- KEYSTONE, CHECKED FORM — SUPERSEDED IN ROUND 6 (kept
    untouched for the record; do not cite as the deliverable).
    REASON: its hX threshold is `bgBundleGainOf3`, the
    MAX-OF-SUMS bundle gain (best baseline's total over the
    family), while the engine's X uses SUM-OF-MAXES
    (`audit_gain_total`, `engine/held_out.py:394`). Witness
    (verification §H2): per-task gains (1,0)/(0,1) give
    sum-of-maxes 2 but max-of-sums 1, so a measured spec of 3/2
    passes the engine's X and fails this keystone's hX — the
    keystone does not take the engine's actual checker output as
    its premise. The deliverable keystone is §7's
    `bg7_pin_from_engine_gain_checked` (sum-of-maxes, seven
    baselines). What follows is the Round 5 statement, true as
    stated, about the wrong threshold: with three baselines, the
    spec=share identification as NAMED premises (hG/hT/hL —
    assumed, R25a), every per-task engine gain ≤ εe (the audit
    output, in [0,1] units), the bridge identifications hF/hH
    (NAMED — the uncheckable half, R24g), and the checker
    returning true (the CHECKED half — measured spec ≤ the bundle
    gain), the joint score pins 9L within 9·εe. NO hcover
    anywhere in the premises: its content is split into the
    measured checker output plus the named hH, exactly as in
    AuditConditional §11. -/
theorem bg_pin_from_engine_gain_checked (st : BGState)
    (F Hf : Nat → BGTask) (σ : BGTask → Rat)
    (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat) (lspec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk nk : Nat → Nat) (εe : Rat)
    (hload : ∀ i ∈ bgBundle, st.load i = 1)
    (hspec0 : ∀ i ∈ bgBundle, 0 ≤ st.spec i)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hε : ∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) ≤ εe ∧
      bgEngGain [tk i] (nk i) ≤ εe ∧ bgEngGain [lk i] (nk i) ≤ εe)
    (hF : ∀ i ∈ bgBundle, σ (F i) = bgPerf st i)
    (hH : ∀ i ∈ bgBundle, σ (Hf i) = st.L)
    (hX : bgCheckX σ (bgBundle.map F) (bgBundle.map Hf)
      (bgBundleGainOf3 gspec tspec lspec T) = true) :
    bgJ st - 9 * εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st := by
  have hconv := bg_conversion3_engine_units gspec tspec lspec T gk tk lk nk εe
    hG hT hL hε
  have hspec := bg_measured_spec_eq_spec_sum st F Hf σ hload hF hH
  have hX' := (bgCheckX_iff σ (bgBundle.map F) (bgBundle.map Hf)
    (bgBundleGainOf3 gspec tspec lspec T)).mp hX
  rw [hspec] at hX'
  have hdec := bgJ_decomp_unit st hload
  have hS0 := bgSpecSum_nonneg st bgBundle hspec0
  constructor <;> grind
#print axioms bg_pin_from_engine_gain_checked

/-- THE R25b WITNESS FAILS THE NEW KEYSTONE, FINAL: the witness
    solver (σ ≡ 100, L = 0) does NOT measure exactly L on
    held-out tasks — hH is false for it — so the checked keystone
    does not apply to it. The failure is located exactly: in hH,
    the named uncheckable premise, not in any checkable premise. -/
theorem bg_r25b_witness_fails_hH (Hf : Nat → BGTask) :
    ¬ (∀ i ∈ bgBundle, (fun _ : BGTask => (100 : Rat)) (Hf i) =
      (⟨0, fun _ => (100 : Rat), fun _ => 1⟩ : BGState).L) := by
  intro h
  have h0 := h 0 (by simp [bgBundle])
  change (100 : Rat) = 0 at h0
  exact absurd h0 (by decide)
#print axioms bg_r25b_witness_fails_hH

/-- R25d, REPRODUCED (CONFIRMED): STRENGTHENING WIDENS the pin.
    Adding a baseline to the audit (from [0] to [0, 3]) moves the
    engine gain from 0 to 1 — and the pin's width with it.
    `bgEngGain_mono` is true, and its gloss hides that a stronger
    audit WEAKENS the pin toward vacuity: the better the audit,
    the less the pin says. The three theorems after this one prove
    the direction is CORRECT. -/
theorem bg_strengthening_widens_pin :
    ∃ ks ks' : List Nat, ∃ n : Nat,
      (∀ k ∈ ks, k ∈ ks') ∧ bgEngGain ks n = 0 ∧ bgEngGain ks' n = 1 := by
  refine ⟨[0], [0, 3], 3, ?_, ?_, ?_⟩
  · intro k hk
    rw [List.mem_singleton] at hk
    rw [hk]
    simp
  · show bgEngGain [0] 3 = 0
    simp [bgEngGain, bgListMaxNat] <;> grind
  · show bgEngGain [0, 3] 3 = 1
    simp [bgEngGain, bgListMaxNat] <;> grind
#print axioms bg_strengthening_widens_pin

/-- THE MINIMAL WIDTH IS MONOTONE IN THE BASELINE SET, FINAL: the
    narrowest pin the audit can support — width 9 × gain — only
    grows as baselines are added. Strengthening never tightens
    the certificate; it can only make it more honest. -/
theorem bg_min_width_mono {ks ks' : List Nat} (n : Nat)
    (h : ∀ k ∈ ks, k ∈ ks') :
    9 * bgEngGain ks n ≤ 9 * bgEngGain ks' n := by
  have hle := bgEngGain_mono n h
  grind
#print axioms bg_min_width_mono

/-- WIDENING PRESERVES EVERY TRUE PIN, FINAL: a pin proved at
    width ε stays true at any larger width ε'. Strengthening the
    audit weakens the CONCLUSION (makes it easier to satisfy) —
    it never falsifies a pin that was true. -/
theorem bg_widening_preserves_truth (st : BGState) (ε ε' : Rat) (h : ε ≤ ε')
    (hpin : bgJ st - ε ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st) :
    bgJ st - ε' ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st := by
  grind
#print axioms bg_widening_preserves_truth

/-- THE OLD PIN'S PREMISE WAS FALSE, FINAL: when a new baseline
    captures real spec s above the old gain g₀, there is a model
    (L = 0, spec s/9 per capability) whose spec-sum is exactly s
    — so the old coverage premise (spec-sum ≤ g₀) is FALSE for
    it. The stronger audit does not weaken a true conclusion; it
    corrects a false premise. The widening is the price of
    honesty, not a defect. -/
theorem bg_old_premise_false_when_new_captures (g₀ s : Rat) (h0 : 0 ≤ s)
    (h : g₀ < s) :
    ∃ st : BGState, (∀ i ∈ bgBundle, st.load i = 1) ∧
      (∀ i ∈ bgBundle, 0 ≤ st.spec i) ∧
      bgSpecSum st bgBundle = s ∧ ¬ (bgSpecSum st bgBundle ≤ g₀) := by
  refine ⟨⟨0, fun _ => s / 9, fun _ => 1⟩, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; grind
  · show bgSpecSum ⟨0, fun _ => s / 9, fun _ => 1⟩ bgBundle = s
    rw [bgSpecSum_const_state]
    grind
  · intro hle
    have hs : bgSpecSum ⟨0, fun _ => s / 9, fun _ => 1⟩ bgBundle = s := by
      rw [bgSpecSum_const_state]
      grind
    rw [hs] at hle
    grind
#print axioms bg_old_premise_false_when_new_captures

/-- R25c, ANSWERED — THE TWO GAINS ARE INCOMPARABLE, FINAL: the
    bundle gain and the single-task gain bound NEITHER each other.
    First witness (red's): nine DISTINCT capability-tasks, bundle
    gain 9, single-task gain on T 0 is 1. Second witness (new):
    the same shape reversed — bundle gain 1, single-task gain 9.
    `bg_bundle_gain_of_const` is therefore DEGENERATE — it needs
    all nine capability-tasks to be the SAME task, and the
    program's nine capabilities are distinct tasks. The operative
    conversion (`bg_conversion3`) uses nine per-task gains, never
    a single-task gain. -/
theorem bg_single_vs_bundle_incomparable :
    (∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat,
      ∃ lspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask,
        bgBundleGainOf3 gspec tspec lspec T = 9 ∧
        bgAuditGain gspec tspec (T 0) = 1) ∧
    (∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat,
      ∃ lspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask,
        bgBundleGainOf3 gspec tspec lspec T = 1 ∧
        bgAuditGain gspec tspec (T 0) = 9) := by
  constructor
  · refine ⟨fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0,
      fun _ => 0, fun _ _ => 0, fun i : Nat => (⟨[i], []⟩ : BGTask), ?_, ?_⟩
    · have hG : bgGreedyJoint (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
          (fun i : Nat => (⟨[i], []⟩ : BGTask)) = 9 := by
        show (bgBundle.map (fun i => (if (⟨[i], []⟩ : BGTask).rules = [i] then (1 : Rat) else 0))).sum = 9
        simp [bgBundle] <;> grind
      have hT : bgTemplateJoint (fun _ => (0 : Rat)) = 0 := by
        show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
        simp [bgBundle] <;> grind
      have hL : bgLocalJoint (fun _ _ => (0 : Rat)) (fun i : Nat => (⟨[i], []⟩ : BGTask)) = 0 := by
        show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
        simp [bgBundle] <;> grind
      show max (bgGreedyJoint (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
          (fun i : Nat => (⟨[i], []⟩ : BGTask)))
        (max (bgTemplateJoint (fun _ => (0 : Rat)))
          (bgLocalJoint (fun _ _ => (0 : Rat)) (fun i : Nat => (⟨[i], []⟩ : BGTask)))) = 9
      rw [hG, hT, hL]
      grind
    · have hg : bgGreedyScore (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
          (⟨[0], []⟩ : BGTask) = 1 := by
        show bgJ ⟨0, (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0) (⟨[0], []⟩ : BGTask),
          fun _ => 0⟩ = 1
        simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
      have ht : bgTemplateScore (fun _ => (0 : Rat)) = 0 := by
        show bgJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
        simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
      show bgAuditGain (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
          (fun _ => (0 : Rat)) (⟨[0], []⟩ : BGTask) = 1
      unfold bgAuditGain
      rw [hg, ht]
      split <;> grind
  · refine ⟨fun t : BGTask => fun j : Nat => if t.rules = [0] then (1 : Rat) else 0,
      fun _ => 0, fun _ _ => 0, fun i : Nat => (⟨[i], []⟩ : BGTask), ?_, ?_⟩
    · have hG : bgGreedyJoint (fun t : BGTask => fun j : Nat => if t.rules = [0] then (1 : Rat) else 0)
          (fun i : Nat => (⟨[i], []⟩ : BGTask)) = 1 := by
        show (bgBundle.map (fun i => (if (⟨[i], []⟩ : BGTask).rules = [0] then (1 : Rat) else 0))).sum = 1
        simp [bgBundle] <;> grind
      have hT : bgTemplateJoint (fun _ => (0 : Rat)) = 0 := by
        show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
        simp [bgBundle] <;> grind
      have hL : bgLocalJoint (fun _ _ => (0 : Rat)) (fun i : Nat => (⟨[i], []⟩ : BGTask)) = 0 := by
        show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
        simp [bgBundle] <;> grind
      show max (bgGreedyJoint (fun t : BGTask => fun j : Nat => if t.rules = [0] then (1 : Rat) else 0)
          (fun i : Nat => (⟨[i], []⟩ : BGTask)))
        (max (bgTemplateJoint (fun _ => (0 : Rat)))
          (bgLocalJoint (fun _ _ => (0 : Rat)) (fun i : Nat => (⟨[i], []⟩ : BGTask)))) = 1
      rw [hG, hT, hL]
      grind
    · have hg : bgGreedyScore (fun t : BGTask => fun j : Nat => if t.rules = [0] then (1 : Rat) else 0)
          (⟨[0], []⟩ : BGTask) = 9 := by
        show bgJ ⟨0, (fun t : BGTask => fun j : Nat => if t.rules = [0] then (1 : Rat) else 0) (⟨[0], []⟩ : BGTask),
          fun _ => 0⟩ = 9
        simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
      have ht : bgTemplateScore (fun _ => (0 : Rat)) = 0 := by
        show bgJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
        simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
      show bgAuditGain (fun t : BGTask => fun j : Nat => if t.rules = [0] then (1 : Rat) else 0)
          (fun _ => (0 : Rat)) (⟨[0], []⟩ : BGTask) = 9
      unfold bgAuditGain
      rw [hg, ht]
      split <;> grind
#print axioms bg_single_vs_bundle_incomparable


/-! ## §7. ROUND 6 — ONE aggregation (sum-of-maxes) + SEVEN baselines.

    The §6 keystone is SUPERSEDED (see its marker): its hX
    threshold is max-of-sums, not the engine's X. This section
    restates the Bridge on the engine's ACTUAL aggregation.

    THE ONE AGGREGATION — SUM-OF-MAXES. The engine's held-out
    checker computes `audit_gain_total` as the SUM of the
    per-task audit gains (`engine/held_out.py:389,394`: each
    task's `shortcut_gain` is itself the max over the seven
    baselines, a rules share in [0,1]; the family total sums
    them). Lean `ac5FamGain` (`AuditConditional.lean:1689`) is
    the same sum. The Bridge's family gain `bg7FamGain` below
    is therefore defined as the SUM over the nine
    capability-tasks of the per-task max over the seven
    baselines — sum-of-maxes, matching the engine exactly.
    The old max-of-sums gain `bgBundleGainOf3`/`bg7BundleGainOf`
    (best baseline's total over the family) is kept only as the
    object the mismatch is measured against
    (`bg7_maxSum_le_sumMax`, `bg7_witness_mismatch`): it is
    NEVER the keystone's threshold any more, because the engine
    never computes it — no single baseline needs to dominate
    the whole family for the audit to report a large gain; a
    different baseline can win each task.

    WHY NOT MAX-OF-SUMS (the principled reason, stated, not
    silently switched): max-of-sums answers "how much does the
    best SINGLE strategy capture across the family", sum-of-maxes
    answers "how much does the audit's strategy CLASS capture
    task by task". The engine's audit is a per-task measurement
    (`audit_task` runs all seven baselines on ONE task and
    reports the best share); the held-out threshold sums those
    per-task reports. A Bridge threshold of max-of-sums would
    demand the engine compute a quantity it does not compute
    (one baseline's total over the family) and would be
    STRICTLY stronger than the engine's X
    (`bg7_maxSum_le_sumMax`), so the keystone would not take
    the engine's checker output as its premise. Sum-of-maxes
    is the aggregation the engine actually outputs; the Bridge
    follows the engine, not the other way round.

    SEVEN BASELINES (`engine/shortcut_audit.py: BASELINE_NAMES`):
    greedy, template, local_search, lookahead (+repair), beam-8,
    beam-4+repair, exhaustive (node budget 3000). Seven spec
    functions, seven identification assumptions named
    hG/hT/hL/hK/hB/hR/hE — ASSUMED, never proved (R28a,
    `bg7_identification_fails_new`); the factor-9 bound fails
    without them (R28d, `bg7_bound_fails_without_identification`).
    The new keystone is `bg7_pin_from_engine_gain_checked`;
    the §H2 witness is re-checked under it
    (`bg7_witness_consistent`).

    BEAM WIDTH — BOUNDARY STATED PLAINLY. Red's general
    beam-width theorem (`red5_beam_width_general_pow2`,
    `lean/RedCounterexamples.lean:6792`) is proved for POWERS
    OF 2 only: for EVERY p, beam-(2^p) misses
    ([CountEq (p+2)], p+2) while brute force solves it.
    ARBITRARY widths are OPEN in this file: no theorem here
    claims beam-w misses for arbitrary w, and none is implied
    by the powers-of-2 theorem, because beam width is
    NON-MONOTONE (red R29e: beam-1 SOLVES ([Has 2, CountEq 2], 4)
    while beam-2 MISSES it — "widen the beam" is not a monotone
    strengthening, so no reduction from 2^p to w exists). The
    obstruction, named exactly: the beam-invariant induction
    (on CountEq-only tasks the beam is the first w lex
    prefixes, so the all-true prefix, last in lex order, is
    pruned when w < 2^(n-1)) is proved by red only with the
    powers-of-2 counting; the general-w counting step is not
    proved here. Instances w = 1, 2, 4, 8, 16 are proved in
    red's file; nothing more is claimed. Any future extension
    must prove the general-w invariant; it cannot be got by
    quoting the powers-of-2 theorem.
-/

/-- Max distributes over division by a positive denominator:
    the max of two shares with a common denominator is the
    share of the max. The step that turns a per-capability max
    of spec-shares into one engine gain. -/
theorem bg7_max_div {a b n : Rat} (hn : 0 < n) :
    max (a / n) (b / n) = (max a b) / n := by
  by_cases h : a ≤ b
  · have h2 : a / n ≤ b / n := bg_div_le_div h hn
    grind
  · have hle : b ≤ a := by grind
    have h2 : b / n ≤ a / n := bg_div_le_div hle hn
    grind
#print axioms bg7_max_div

/-- Pointwise ≤ gives sum ≤ (for maps over a list of indices). -/
theorem bg7_map_sum_le (f g : Nat → Rat) (l : List Nat)
    (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : f a ≤ g a := h a (by simp)
    have hr : ∀ i ∈ l, f i ≤ g i := fun i hi => h i (by simp [hi])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons]
    grind
#print axioms bg7_map_sum_le

/-- The lookahead+repair baseline's bundle total over the 9
    capability-tasks (FOURTH baseline:
    `engine/shortcut_audit.py: lookahead`, 1-step lookahead
    fill + single-cell repair). -/
def bgLookJoint (kspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i => kspec (T i) i)).sum

/-- The beam-8 baseline's bundle total (FIFTH baseline:
    row-major beam search of width 8 by rules satisfied). -/
def bgBeam8Joint (bspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i => bspec (T i) i)).sum

/-- The beam-4+repair baseline's bundle total (SIXTH baseline:
    S2 beam-4 drawing repaired by single-cell repair). -/
def bgRepairJoint (rspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i => rspec (T i) i)).sum

/-- The exhaustive baseline's bundle total (SEVENTH baseline:
    width-free DFS within the 3000-node budget). -/
def bgExhJoint (espec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i => espec (T i) i)).sum

/-- THE PER-TASK GAIN, SEVEN BASELINES: on one capability-task,
    the best of the seven baselines' specs — the max over the
    baseline class, exactly the engine's per-task
    `shortcut_gain` (best baseline's rules share). -/
def bg7PerCapGain (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (i : Nat) : Rat :=
  max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i)
    (max (bspec (T i) i) (max (rspec (T i) i) (espec (T i) i))))))

/-- THE FAMILY GAIN, SEVEN BASELINES — SUM-OF-MAXES, THE ONE
    AGGREGATION: the sum over the nine capability-tasks of the
    per-task best-baseline gain. This is the engine's
    `audit_gain_total` (`engine/held_out.py:389,394`) and Lean
    `ac5FamGain`, transported into the Bridge: per-task gain =
    rules share in [0,1]; family gain = SUM over tasks of
    per-task gains. In [0,9] for a nine-task family. -/
def bg7FamGain (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i =>
    bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum

/-- THE MAX-OF-SUMS GAIN, SEVEN BASELINES: the best baseline's
    total over the 9 capability-tasks. Kept ONLY as the object
    the aggregation mismatch is measured against — it is NOT
    the keystone's threshold (the engine never computes it). -/
def bg7BundleGainOf (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) : Rat :=
  max (bgGreedyJoint gspec T) (max (bgTemplateJoint tspec)
    (max (bgLocalJoint lspec T) (max (bgLookJoint kspec T)
      (max (bgBeam8Joint bspec T) (max (bgRepairJoint rspec T)
        (bgExhJoint espec T))))))

/-- SEVEN BASELINES: the engine gain over
    [g, t, l, k, b, r, e] is exactly the engine's coded formula
    `max(g, t, l, k, b, r, e) / n`
    (`engine/shortcut_audit.py: audit_task`, max over
    `BASELINE_NAMES`, seven baselines). This is the current
    formula; `bgEngGain_three` is the Round 4 three-baseline
    form, corrected in its docstring. -/
theorem bgEngGain_seven (g t l k b r e n : Nat) :
    bgEngGain [g, t, l, k, b, r, e] n =
      (if n = 0 then (0 : Rat) else
        ((max g (max t (max l (max k (max b (max r e))))) : Nat) : Rat) /
          (n : Rat)) := by
  have hmax : bgListMaxNat [g, t, l, k, b, r, e] =
      max g (max t (max l (max k (max b (max r e))))) := by
    show max g (max t (max l (max k (max b (max r (max e 0)))))) =
      max g (max t (max l (max k (max b (max r e)))))
    grind
  unfold bgEngGain
  rw [hmax]
#print axioms bgEngGain_seven

/-- SEVEN BASELINES DOMINATE THREE: adding the four Round 5
    baselines can only raise the engine gain (never lower it).
    The §H3 staleness is monotone: the three-baseline Bridge
    UNDER-measured the current engine, never over-measured it. -/
theorem bg7_gain7_ge_gain3 (g t l m b r e n : Nat) :
    bgEngGain [g, t, l] n ≤ bgEngGain [g, t, l, m, b, r, e] n := by
  apply bgEngGain_mono n
  intro k hk
  have hk' : k = g ∨ k = t ∨ k = l := by simpa using hk
  rcases hk' with rfl | rfl | rfl <;> simp
#print axioms bg7_gain7_ge_gain3

/-- A sum of non-negative rationals is non-negative. -/
theorem bg7_list_sum_nonneg (ss : List Rat) (h : ∀ x ∈ ss, 0 ≤ x) :
    0 ≤ ss.sum := by
  induction ss with
  | nil => simp
  | cons a ss ih =>
    have ha : 0 ≤ a := h a (by simp)
    have hr : ∀ x ∈ ss, 0 ≤ x := fun x hx => h x (by simp [hx])
    have ih2 := ih hr
    simp only [List.sum_cons]
    grind
#print axioms bg7_list_sum_nonneg

/-- RANGE, FAMILY GAIN (SUM-OF-MAXES): the family gain is in
    [0,9] whenever every per-task best-baseline gain is in
    [0,1] — the family total of nine per-task shares. -/
theorem bg7_famGain_range (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask)
    (h : ∀ i ∈ bgBundle,
      0 ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i ∧
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i ≤ 1) :
    0 ≤ bg7FamGain gspec tspec lspec kspec bspec rspec espec T ∧
    bg7FamGain gspec tspec lspec kspec bspec rspec espec T ≤ 9 := by
  have hnonneg : ∀ x ∈ bgBundle.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i),
      0 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (h i hi).1
  have hle : ∀ x ∈ bgBundle.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i),
      x ≤ 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (h i hi).2
  have hsum0 : 0 ≤ (bgBundle.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum :=
    bg7_list_sum_nonneg _ hnonneg
  constructor
  · exact hsum0
  · have h1 := bgSum_le_length_mul (bgBundle.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)) 1 hle
    have hlen : ((bgBundle.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).length : Rat) = 9 := by
      rw [List.length_map]
      simp [bgBundle]
    rw [hlen] at h1
    show (bgBundle.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum ≤ 9
    have h2 : (9 : Rat) * 1 = 9 := by grind
    rw [h2] at h1
    exact h1
#print axioms bg7_famGain_range

/-- AGGREGATION LEMMA (§H2, general): max-of-sums never exceeds
    sum-of-maxes. The best SINGLE baseline's total over the
    family is at most the sum over tasks of the per-task best
    baseline — because each baseline's per-task spec is at most
    the per-task max, and sums preserve the inequality. The old
    keystone's threshold was therefore the STRONGER (smaller)
    one; the engine's X is looser, and a spec can pass the
    engine's X while failing the old hX. -/
theorem bg7_maxSum_le_sumMax (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) :
    bg7BundleGainOf gspec tspec lspec kspec bspec rspec espec T ≤
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := by
  have hG : bgGreedyJoint gspec T ≤
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := by
    show (bgBundle.map (fun i => gspec (T i) i)).sum ≤
      (bgBundle.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show gspec (T i) i ≤
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hT : bgTemplateJoint tspec ≤
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := by
    show (bgBundle.map tspec).sum ≤
      (bgBundle.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show tspec i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hL : bgLocalJoint lspec T ≤
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := by
    show (bgBundle.map (fun i => lspec (T i) i)).sum ≤
      (bgBundle.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show lspec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hK : bgLookJoint kspec T ≤
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := by
    show (bgBundle.map (fun i => kspec (T i) i)).sum ≤
      (bgBundle.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show kspec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hB : bgBeam8Joint bspec T ≤
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := by
    show (bgBundle.map (fun i => bspec (T i) i)).sum ≤
      (bgBundle.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show bspec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hR : bgRepairJoint rspec T ≤
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := by
    show (bgBundle.map (fun i => rspec (T i) i)).sum ≤
      (bgBundle.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show rspec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hE : bgExhJoint espec T ≤
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := by
    show (bgBundle.map (fun i => espec (T i) i)).sum ≤
      (bgBundle.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show espec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  unfold bg7BundleGainOf
  grind
#print axioms bg7_maxSum_le_sumMax

/-- THE §H2 WITNESS, ABSTRACT (verification §H2, `r5_engine_X_not_bridge_hX`
    in the Bridge's own terms): with per-task gains (1,0) for
    baseline A and (0,1) for baseline B, sum-of-maxes is 2 while
    max-of-sums is 1, so a measured spec of 3/2 passes the
    sum-of-maxes threshold and fails the max-of-sums threshold. -/
theorem bg7_agg_mismatch_abstract :
    ∃ (a1 a2 b1 b2 spec : Rat),
      (0 ≤ spec ∧ spec ≤ max a1 b1 + max a2 b2) ∧
      ¬ (spec ≤ max (a1 + a2) (b1 + b2)) := by
  have hm1 : max (1 : Rat) 0 = 1 := by grind
  have hm2 : max (0 : Rat) 1 = 1 := by grind
  have hm3 : max ((1 : Rat) + 0) (0 + 1) = 1 := by grind
  refine ⟨1, 0, 0, 1, 3 / 2, ⟨by grind, ?_⟩, ?_⟩
  · rw [hm1, hm2]; grind
  · intro h
    rw [hm3] at h
    grind
#print axioms bg7_agg_mismatch_abstract

/-- The §H2 witness baselines: greedy captures task 0 only,
    local search captures task 1 only, every other baseline
    captures nothing; the capability-tasks are ⟨[i], []⟩. -/
def bg7WitG : BGTask → Nat → Rat := fun t _ => if t.rules = [0] then 1 else 0
def bg7WitT : Nat → Rat := fun _ => 0
def bg7WitL : BGTask → Nat → Rat := fun t _ => if t.rules = [1] then 1 else 0
def bg7Wit0 : BGTask → Nat → Rat := fun _ _ => 0
def bg7WitTsk : Nat → BGTask := fun i => ⟨[i], []⟩

/-- The witness per-capability gain: 1 on tasks 0 and 1, 0
    elsewhere — the per-task best baseline, task by task. -/
theorem bg7_witness_percap (i : Nat) :
    bg7PerCapGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk i =
      if i = 0 then (1 : Rat) else if i = 1 then (1 : Rat) else 0 := by
  simp only [bg7PerCapGain, bg7WitG, bg7WitT, bg7WitL, bg7Wit0, bg7WitTsk]
  by_cases h0 : i = 0
  · subst h0; simp <;> grind
  · by_cases h1 : i = 1
    · subst h1; simp <;> grind
    · have hi0 : ([i] : List Nat) ≠ [0] := by simp [h0]
      have hi1 : ([i] : List Nat) ≠ [1] := by simp [h1]
      simp [hi0, hi1, h0, h1] <;> grind
#print axioms bg7_witness_percap

/-- An indicator sum over the bundle is 1 (the indicated
    capability is in the bundle). -/
theorem bg7_indicator_sum (c : Nat) (hc : c ∈ bgBundle) :
    (bgBundle.map (fun i => if i = c then (1 : Rat) else 0)).sum = 1 := by
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨
      c = 7 ∨ c = 8 := by
    simpa [bgBundle] using hc
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bgBundle] <;> grind
#print axioms bg7_indicator_sum

/-- The witness family gain (SUM-OF-MAXES) is 2: task 0 gives 1
    (greedy), task 1 gives 1 (local search), the rest 0. -/
theorem bg7_witness_famGain :
    bg7FamGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk = 2 := by
  have hmap : bgBundle.map (fun i =>
      bg7PerCapGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk i)
      = bgBundle.map (fun i =>
        if i = 0 then (1 : Rat) else if i = 1 then (1 : Rat) else 0) :=
    bg_map_eq_of_pointwise _ _ _ (fun i _ => bg7_witness_percap i)
  show (bgBundle.map (fun i =>
      bg7PerCapGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk i)).sum = 2
  rw [hmap]
  simp [bgBundle] <;> grind
#print axioms bg7_witness_famGain

/-- The witness max-of-sums gain is 1: no single baseline
    captures more than one task (greedy 1, local search 1,
    the rest 0), so the best baseline's total is 1. -/
theorem bg7_witness_bundleGain :
    bg7BundleGainOf bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk = 1 := by
  have hG : bgGreedyJoint bg7WitG bg7WitTsk = 1 := by
    have hmap : bgBundle.map (fun i => bg7WitG (bg7WitTsk i) i)
        = bgBundle.map (fun i => if i = 0 then (1 : Rat) else 0) := by
      apply bg_map_eq_of_pointwise
      intro i _
      show (if ([i] : List Nat) = [0] then (1 : Rat) else 0) =
        (if i = 0 then (1 : Rat) else 0)
      by_cases h : i = 0
      · subst h; simp
      · have hne : ([i] : List Nat) ≠ [0] := by simp [h]
        simp [h, hne]
    show (bgBundle.map (fun i => bg7WitG (bg7WitTsk i) i)).sum = 1
    rw [hmap]
    exact bg7_indicator_sum 0 (by simp [bgBundle])
  have hT : bgTemplateJoint bg7WitT = 0 := by
    show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
    simp [bgBundle] <;> grind
  have hL : bgLocalJoint bg7WitL bg7WitTsk = 1 := by
    have hmap : bgBundle.map (fun i => bg7WitL (bg7WitTsk i) i)
        = bgBundle.map (fun i => if i = 1 then (1 : Rat) else 0) := by
      apply bg_map_eq_of_pointwise
      intro i _
      show (if ([i] : List Nat) = [1] then (1 : Rat) else 0) =
        (if i = 1 then (1 : Rat) else 0)
      by_cases h : i = 1
      · subst h; simp
      · have hne : ([i] : List Nat) ≠ [1] := by simp [h]
        simp [h, hne]
    show (bgBundle.map (fun i => bg7WitL (bg7WitTsk i) i)).sum = 1
    rw [hmap]
    exact bg7_indicator_sum 1 (by simp [bgBundle])
  have hK : bgLookJoint bg7Wit0 bg7WitTsk = 0 := by
    show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
    simp [bgBundle] <;> grind
  have hB : bgBeam8Joint bg7Wit0 bg7WitTsk = 0 := by
    show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
    simp [bgBundle] <;> grind
  have hR : bgRepairJoint bg7Wit0 bg7WitTsk = 0 := by
    show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
    simp [bgBundle] <;> grind
  have hE : bgExhJoint bg7Wit0 bg7WitTsk = 0 := by
    show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
    simp [bgBundle] <;> grind
  show max (bgGreedyJoint bg7WitG bg7WitTsk)
      (max (bgTemplateJoint bg7WitT)
        (max (bgLocalJoint bg7WitL bg7WitTsk)
          (max (bgLookJoint bg7Wit0 bg7WitTsk)
            (max (bgBeam8Joint bg7Wit0 bg7WitTsk)
              (max (bgRepairJoint bg7Wit0 bg7WitTsk)
                (bgExhJoint bg7Wit0 bg7WitTsk)))))) = 1
  rw [hG, hT, hL, hK, hB, hR, hE]
  grind
#print axioms bg7_witness_bundleGain

/-- THE §H2 WITNESS, RE-CHECKED (the fix): on the witness
    baselines the engine's threshold (sum-of-maxes) is 2 and
    the Bridge's NEW threshold (sum-of-maxes) is the SAME 2,
    while the OLD threshold (max-of-sums) is 1. A measured spec
    of 3/2 PASSES the engine's X and PASSES the new Bridge hX
    consistently, and FAILS the old hX. The two Round 5
    deliverables now plug into each other: the Bridge takes the
    engine's actual checker output as its premise. -/
theorem bg7_witness_consistent :
    bg7FamGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk = 2 ∧
    bg7BundleGainOf bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk = 1 ∧
    (0 ≤ (3 : Rat) / 2 ∧ (3 : Rat) / 2 ≤
      bg7FamGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk) ∧
    ¬ ((3 : Rat) / 2 ≤
      bg7BundleGainOf bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk) := by
  refine ⟨bg7_witness_famGain, bg7_witness_bundleGain, ⟨by grind, ?_⟩, ?_⟩
  · rw [bg7_witness_famGain]; grind
  · rw [bg7_witness_bundleGain]; grind
#print axioms bg7_witness_consistent

/-- Cast of a Nat max is the max of the casts. The step that
    aligns the engine gain's Nat-max (cast to Rat) with the
    per-capability max of Rat shares. -/
theorem bg7_cast_max (a b : Nat) :
    ((max a b : Nat) : Rat) = max (a : Rat) (b : Rat) := by
  by_cases h : a ≤ b
  · have h1 : max a b = b := by grind
    have h2 : (a : Rat) ≤ (b : Rat) := by exact_mod_cast h
    rw [h1]
    grind
  · have hle : b ≤ a := by grind
    have h1 : max a b = a := by grind
    have h2 : (b : Rat) ≤ (a : Rat) := by exact_mod_cast hle
    rw [h1]
    grind
#print axioms bg7_cast_max

/-- PER-CAPABILITY IDENTITY, SEVEN BASELINES: under the seven
    identification premises (hG/hT/hL/hK/hB/hR/hE — ASSUMED,
    R28a), the per-task best-baseline gain EQUALS the engine's
    per-task gain over the seven baseline counts. This is the
    exact match with the engine's definition: the Bridge's
    per-task gain and the engine's `shortcut_gain` are the same
    quantity, per task. -/
theorem bg7_percap_eq_engGain (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk bk rk ek nk : Nat → Nat) (i : Nat)
    (hG : gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : tspec i = bgSpecOf (tk i) (nk i))
    (hL : lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB : bspec (T i) i = bgSpecOf (bk i) (nk i))
    (hR : rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : espec (T i) i = bgSpecOf (ek i) (nk i)) :
    bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i =
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i) := by
  show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i)
      (max (kspec (T i) i) (max (bspec (T i) i)
        (max (rspec (T i) i) (espec (T i) i)))))) =
    bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i)
  rw [hG, hT, hL, hK, hB, hR, hE]
  by_cases hn : nk i = 0
  · simp [hn, bgSpecOf_of_zero, bgEngGain_of_zero] <;> grind
  · have hspec : ∀ k : Nat, bgSpecOf k (nk i) = (k : Rat) / (nk i : Rat) :=
      fun k => bgSpecOf_of_ne_zero hn
    simp only [hspec]
    rw [bgEngGain_of_ne_zero hn]
    have hmax : bgListMaxNat [gk i, tk i, lk i, kk i, bk i, rk i, ek i] =
        max (gk i) (max (tk i) (max (lk i) (max (kk i)
          (max (bk i) (max (rk i) (ek i)))))) := by
      show max (gk i) (max (tk i) (max (lk i) (max (kk i)
          (max (bk i) (max (rk i) (max (ek i) 0)))))) = _
      grind
    rw [hmax]
    have hnR : (0 : Rat) < (nk i : Rat) := by
      have hpos : 0 < nk i := Nat.pos_of_ne_zero hn
      exact_mod_cast hpos
    simp only [bg7_max_div hnR, bg7_cast_max]
#print axioms bg7_percap_eq_engGain

/-- FAMILY-GAIN EQUALITY, SEVEN BASELINES: under the seven
    identifications, the Bridge's sum-of-maxes family gain IS
    the engine's family gain — the SUM over the family of the
    per-task seven-baseline engine gains. This is the theorem
    that makes the Bridge plug into the engine's held-out
    checker: `bg7FamGain` and `audit_gain_total`
    (`engine/held_out.py:389,394`) denote the same sum. -/
theorem bg7_famGain_eq_engine_sum (gspec : BGTask → Nat → Rat)
    (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk bk rk ek nk : Nat → Nat)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : ∀ i ∈ bgBundle, kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB : ∀ i ∈ bgBundle, bspec (T i) i = bgSpecOf (bk i) (nk i))
    (hR : ∀ i ∈ bgBundle, rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : ∀ i ∈ bgBundle, espec (T i) i = bgSpecOf (ek i) (nk i)) :
    bg7FamGain gspec tspec lspec kspec bspec rspec espec T =
      (bgBundle.map (fun i =>
        bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i))).sum := by
  show (bgBundle.map (fun i =>
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum =
    (bgBundle.map (fun i =>
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i))).sum
  rw [bg_map_eq_of_pointwise _ _ _
    (fun i hi => bg7_percap_eq_engGain gspec tspec lspec kspec bspec rspec
      espec T gk tk lk kk bk rk ek nk i
      (hG i hi) (hT i hi) (hL i hi) (hK i hi) (hB i hi) (hR i hi) (hE i hi))]
#print axioms bg7_famGain_eq_engine_sum

/-- CONVERSION, FAMILY GAIN, SEVEN BASELINES (factor 9): under
    the seven identifications and per-task engine gains ≤ εe,
    the sum-of-maxes family gain is at most 9·εe. The factor 9
    is the number of capability-tasks, nothing else. -/
theorem bg7_conversion7 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk bk rk ek nk : Nat → Nat) (εe : Rat)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : ∀ i ∈ bgBundle, kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB : ∀ i ∈ bgBundle, bspec (T i) i = bgSpecOf (bk i) (nk i))
    (hR : ∀ i ∈ bgBundle, rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : ∀ i ∈ bgBundle, espec (T i) i = bgSpecOf (ek i) (nk i))
    (hε : ∀ i ∈ bgBundle,
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i) ≤ εe) :
    bg7FamGain gspec tspec lspec kspec bspec rspec espec T ≤ 9 * εe := by
  rw [bg7_famGain_eq_engine_sum gspec tspec lspec kspec bspec rspec espec T
    gk tk lk kk bk rk ek nk hG hT hL hK hB hR hE]
  have hmem : ∀ x ∈ bgBundle.map (fun i =>
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i)),
      x ≤ εe := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hε i hi
  have h1 := bgSum_le_length_mul (bgBundle.map (fun i =>
    bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i))) εe hmem
  have hlen : ((bgBundle.map (fun i =>
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i))).length : Rat)
      = 9 := by
    rw [List.length_map]
    simp [bgBundle]
  rw [hlen] at h1
  exact h1
#print axioms bg7_conversion7

/-- KEYSTONE, CHECKED FORM, SUM-OF-MAXES — THE ROUND 6
    DELIVERABLE, replacing `bg_pin_from_engine_gain_checked`
    (§6, SUPERSEDED): with seven baselines, the spec=share
    identification as NAMED premises (hG/hT/hL/hK/hB/hR/hE —
    assumed, R28a), every per-task engine gain ≤ εe (the audit
    output, in [0,1] units), the bridge identifications hF/hH
    (NAMED — the uncheckable half, R24g; hH stays an explicit
    named premise per the manager's Round 6 decision, NOT
    defined away), and the checker returning true with the
    SUM-OF-MAXES family gain as its threshold (the CHECKED
    half — measured spec ≤ the engine's `audit_gain_total`,
    `bg7_famGain_eq_engine_sum`), the joint score pins 9L
    within 9·εe. NO hcover anywhere in the premises: its
    content is split into the measured checker output plus the
    named hH, exactly as in AuditConditional §11. The §H2
    witness passes this keystone's hX exactly when it passes
    the engine's X (`bg7_witness_consistent`). -/
theorem bg7_pin_from_engine_gain_checked (st : BGState)
    (F Hf : Nat → BGTask) (σ : BGTask → Rat)
    (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk bk rk ek nk : Nat → Nat) (εe : Rat)
    (hload : ∀ i ∈ bgBundle, st.load i = 1)
    (hspec0 : ∀ i ∈ bgBundle, 0 ≤ st.spec i)
    (hG : ∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : ∀ i ∈ bgBundle, kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB : ∀ i ∈ bgBundle, bspec (T i) i = bgSpecOf (bk i) (nk i))
    (hR : ∀ i ∈ bgBundle, rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : ∀ i ∈ bgBundle, espec (T i) i = bgSpecOf (ek i) (nk i))
    (hε : ∀ i ∈ bgBundle,
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i) ≤ εe)
    (hF : ∀ i ∈ bgBundle, σ (F i) = bgPerf st i)
    (hH : ∀ i ∈ bgBundle, σ (Hf i) = st.L)
    (hX : bgCheckX σ (bgBundle.map F) (bgBundle.map Hf)
      (bg7FamGain gspec tspec lspec kspec bspec rspec espec T) = true) :
    bgJ st - 9 * εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st := by
  have hconv := bg7_conversion7 gspec tspec lspec kspec bspec rspec espec T
    gk tk lk kk bk rk ek nk εe hG hT hL hK hB hR hE hε
  have hspec := bg_measured_spec_eq_spec_sum st F Hf σ hload hF hH
  have hX' := (bgCheckX_iff σ (bgBundle.map F) (bgBundle.map Hf)
    (bg7FamGain gspec tspec lspec kspec bspec rspec espec T)).mp hX
  rw [hspec] at hX'
  have hdec := bgJ_decomp_unit st hload
  have hS0 := bgSpecSum_nonneg st bgBundle hspec0
  constructor <;> grind
#print axioms bg7_pin_from_engine_gain_checked

/-- R28a, REPRODUCED (CONFIRMED) — THE IDENTIFICATION STILL
    FAILS, FOR THE FOUR NEW BASELINES: a legitimate
    lookahead+repair / beam-8 / beam-4+repair / exhaustive
    baseline with Lean spec 1 per capability has
    `bgSpecOf 0 3 = 0`, so its identification premise is false.
    Adding baselines adds identification premises to fail; it
    does not repair the stipulation. The §7 conversion
    theorems therefore take all seven identifications as
    explicit NAMED premises — assumed, never presented as
    proved. -/
theorem bg7_identification_fails_new :
    (∃ kspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask, ∃ kk nk : Nat → Nat,
      (∀ i ∈ bgBundle, kspec (T i) i = 1) ∧
      (∀ i ∈ bgBundle, bgSpecOf (kk i) (nk i) = 0)) ∧
    (∃ bspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask, ∃ bk nk : Nat → Nat,
      (∀ i ∈ bgBundle, bspec (T i) i = 1) ∧
      (∀ i ∈ bgBundle, bgSpecOf (bk i) (nk i) = 0)) ∧
    (∃ rspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask, ∃ rk nk : Nat → Nat,
      (∀ i ∈ bgBundle, rspec (T i) i = 1) ∧
      (∀ i ∈ bgBundle, bgSpecOf (rk i) (nk i) = 0)) ∧
    (∃ espec : BGTask → Nat → Rat, ∃ T : Nat → BGTask, ∃ ek nk : Nat → Nat,
      (∀ i ∈ bgBundle, espec (T i) i = 1) ∧
      (∀ i ∈ bgBundle, bgSpecOf (ek i) (nk i) = 0)) := by
  refine ⟨⟨fun _ _ => 1, fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 3, ?_, ?_⟩,
    ⟨fun _ _ => 1, fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 3, ?_, ?_⟩,
    ⟨fun _ _ => 1, fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 3, ?_, ?_⟩,
    ⟨fun _ _ => 1, fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 3, ?_, ?_⟩⟩
  · intro i _; rfl
  · intro i _
    show bgSpecOf 0 3 = 0
    simp [bgSpecOf] <;> grind
  · intro i _; rfl
  · intro i _
    show bgSpecOf 0 3 = 0
    simp [bgSpecOf] <;> grind
  · intro i _; rfl
  · intro i _
    show bgSpecOf 0 3 = 0
    simp [bgSpecOf] <;> grind
  · intro i _; rfl
  · intro i _
    show bgSpecOf 0 3 = 0
    simp [bgSpecOf] <;> grind
#print axioms bg7_identification_fails_new

/-- R28b, REPRODUCED (CONFIRMED — SEVEN BASELINES): the
    keystone WITHOUT hcover is STILL FALSE. With all seven
    baselines zero, unit loads, specs ≥ 0, all seven
    identifications holding, all engine gains ≤ 0, the pin
    conclusion is false (J = 900, 9L = 0). The four new
    baselines change nothing: the keystone's content is hcover,
    and hcover is still the premise doing the work. The §7
    keystone replaces it with the CHECKED premise + named hH. -/
theorem bg7_keystone_without_hcover_false :
    ∃ st : BGState, ∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ lspec kspec bspec rspec espec : BGTask → Nat → Rat,
    ∃ T : Nat → BGTask, ∃ gk tk lk kk bk rk ek nk : Nat → Nat, ∃ εe : Rat,
    (∀ i ∈ bgBundle, st.load i = 1) ∧
    (∀ i ∈ bgBundle, 0 ≤ st.spec i) ∧
    (∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i)) ∧
    (∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i)) ∧
    (∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i)) ∧
    (∀ i ∈ bgBundle, kspec (T i) i = bgSpecOf (kk i) (nk i)) ∧
    (∀ i ∈ bgBundle, bspec (T i) i = bgSpecOf (bk i) (nk i)) ∧
    (∀ i ∈ bgBundle, rspec (T i) i = bgSpecOf (rk i) (nk i)) ∧
    (∀ i ∈ bgBundle, espec (T i) i = bgSpecOf (ek i) (nk i)) ∧
    (∀ i ∈ bgBundle,
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i) ≤ εe) ∧
    ¬ (bgJ st - εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, fun _ _ => 0, fun _ => 0,
    fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 3, 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    have hgain : bgEngGain [0, 0, 0, 0, 0, 0, 0] 3 = 0 := by
      simp [bgEngGain, bgListMaxNat] <;> grind
    show bgEngGain [0, 0, 0, 0, 0, 0, 0] 3 ≤ (0 : Rat)
    rw [hgain]
    grind
  · intro h
    obtain ⟨h1, _⟩ := h
    have hJ : bgJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
      simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
    rw [hJ] at h1
    grind
#print axioms bg7_keystone_without_hcover_false

/-- THE R28b WITNESS FAILS THE NEW KEYSTONE AT hH: the witness
    solver (σ ≡ 100, L = 0) does NOT measure exactly L on
    held-out tasks — hH is false for it — so the §7 checked
    keystone does not apply to it. Same failure location as
    `bg_r25b_witness_fails_hH` (reused here: the failure is in
    hH, independent of how many baselines the audit has). -/
theorem bg7_witness_fails_hH (Hf : Nat → BGTask) :
    ¬ (∀ i ∈ bgBundle, (fun _ : BGTask => (100 : Rat)) (Hf i) =
      (⟨0, fun _ => (100 : Rat), fun _ => 1⟩ : BGState).L) :=
  bg_r25b_witness_fails_hH Hf
#print axioms bg7_witness_fails_hH

/-- R28c, REPRODUCED (CONFIRMED) — SEED 317 NUMBERS:
    the three-baseline engine gain is 16/19 (local search),
    the seven-baseline engine gain is 17/19 (lookahead+repair),
    and the pin width 9·gain grows with it. Strengthening
    widens the pin toward vacuity — and the direction is
    CORRECT: widening preserves every true pin
    (`bg_widening_preserves_truth`), so the stronger audit
    corrects a false premise, it does not weaken a true
    conclusion. -/
theorem bg7_strengthening_seed317 :
    bgEngGain [13, 10, 16] 19 = 16 / 19 ∧
    bgEngGain [13, 10, 16, 17, 16, 16, 15] 19 = 17 / 19 ∧
    (16 : Rat) / 19 < 17 / 19 ∧
    9 * bgEngGain [13, 10, 16] 19 <
      9 * bgEngGain [13, 10, 16, 17, 16, 16, 15] 19 := by
  have h1 : bgEngGain [13, 10, 16] 19 = (16 : Rat) / 19 := by
    simp [bgEngGain, bgListMaxNat]
  have h2 : bgEngGain [13, 10, 16, 17, 16, 16, 15] 19 = (17 : Rat) / 19 := by
    simp [bgEngGain, bgListMaxNat]
  refine ⟨h1, h2, by grind, by rw [h1, h2]; grind⟩
#print axioms bg7_strengthening_seed317

/-- R28d, REPRODUCED (CONFIRMED — SEVEN BASELINES): the
    factor-9 conversion bound FAILS without the identification.
    A baseline with family gain 9 (spec 1 per capability) has
    every per-task engine gain 0 — so the bound "family gain
    ≤ 9 · max engine gain" is false (9 ≤ 0 fails) the moment
    the identification premise is dropped. The bound IS the
    premise, restated, for all seven baselines. -/
theorem bg7_bound_fails_without_identification :
    ∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ lspec kspec bspec rspec espec : BGTask → Nat → Rat,
    ∃ T : Nat → BGTask, ∃ gk tk lk kk bk rk ek nk : Nat → Nat,
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T = 9 ∧
      (∀ i ∈ bgBundle,
        bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i) = 0) := by
  refine ⟨fun t j => if t.rules = [j] then (1 : Rat) else 0, fun _ => 0,
    fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    fun i => (⟨[i], []⟩ : BGTask),
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 3, ?_, ?_⟩
  · have hmap : bgBundle.map (fun i =>
        bg7PerCapGain (fun t : BGTask => fun j : Nat =>
            if t.rules = [j] then (1 : Rat) else 0)
          (fun _ => (0 : Rat)) (fun _ _ => (0 : Rat)) (fun _ _ => (0 : Rat))
          (fun _ _ => (0 : Rat)) (fun _ _ => (0 : Rat)) (fun _ _ => (0 : Rat))
          (fun j => (⟨[j], []⟩ : BGTask)) i)
        = bgBundle.map (fun _ => (1 : Rat)) := by
      apply bg_map_eq_of_pointwise
      intro i _
      show max (if ([i] : List Nat) = [i] then (1 : Rat) else 0)
          (max 0 (max 0 (max 0 (max 0 (max 0 0))))) = 1
      simp <;> grind
    unfold bg7FamGain
    rw [hmap]
    simp [bgBundle] <;> grind
  · intro i _
    show bgEngGain [0, 0, 0, 0, 0, 0, 0] 3 = 0
    simp [bgEngGain, bgListMaxNat] <;> grind
#print axioms bg7_bound_fails_without_identification

/-- A baseline's per-capability CONTENTFUL spec: the share of
    CONTENTFUL rules it satisfies (rules with a witness — see
    `engine/rules.py: rule_is_contentful`). A vacuously
    satisfied rule (e.g. CountLe 5 on the empty drawing: count
    0 ≤ 5, no witness cell) counts 0 here and 1 in the raw
    share. This is the quantity the RANKING tie-break uses;
    the Bridge's `bgSpecOf` is the RAW share. -/
def bgContentSpecOf (kc nc : Nat) : Rat :=
  if nc = 0 then 0 else (kc : Rat) / (nc : Rat)

/-- CONTENTFUL ≤ RAW (same rule total): the contentful share
    never exceeds the raw share, so the raw-based audit
    threshold is the LOOSER one — the pin never claims more
    than the raw capture allows, and the raw gain is an upper
    bound on the contentful gain. -/
theorem bg7_contentful_le_raw {kc k n : Nat} (h : kc ≤ k) :
    bgContentSpecOf kc n ≤ bgSpecOf k n := by
  by_cases hn : n = 0
  · subst hn
    simp [bgContentSpecOf, bgSpecOf]
  · have hc : bgContentSpecOf kc n = (kc : Rat) / (n : Rat) := by
      unfold bgContentSpecOf
      simp only [hn, ite_false]
    rw [hc, bgSpecOf_of_ne_zero hn]
    exact bg_div_le_div (by exact_mod_cast h)
      (by exact_mod_cast Nat.pos_of_ne_zero hn)
#print axioms bg7_contentful_le_raw

/-- R28e, REPRODUCED (CONFIRMED): the bridge converts the RAW
    rules share, not the contentful one — and the two disagree
    on vacuous satisfaction. On a one-rule task the raw share
    is 1 (the rule is satisfied) while the contentful share is
    0 (no witness cell: the CountLe-5-on-empty-drawing case,
    red `red5_vacuous_rule_raw_vs_contentful`). The §7
    keystone's εe therefore bounds RAW capture only; the
    ranking tie-break uses CONTENTFUL rules, a different
    quantity the keystone does not bound. SCOPE LIMIT, stated
    plainly: a pin certified at raw width εe says nothing
    about contentful capture — a model can pass the pin while
    capturing nothing contentfully. -/
theorem bg7_raw_vs_contentful :
    ∃ k n kc nc : Nat,
      bgSpecOf k n = 1 ∧ bgContentSpecOf kc nc = 0 ∧
      bgEngGain [k] n = 1 ∧ k = 1 ∧ n = 1 ∧ kc = 0 ∧ nc = 1 := by
  refine ⟨1, 1, 0, 1, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · show bgSpecOf 1 1 = 1
    simp [bgSpecOf] <;> grind
  · show bgContentSpecOf 0 1 = 0
    simp [bgContentSpecOf] <;> grind
  · show bgEngGain [1] 1 = 1
    simp [bgEngGain, bgListMaxNat] <;> grind
#print axioms bg7_raw_vs_contentful

/-- The witness count functions for the keystone application:
    greedy captures task 0, local search captures task 1, every
    other baseline captures nothing; every task has 1 rule. -/
def bg7WitGk : Nat → Nat := fun i => if i = 0 then 1 else 0
def bg7WitLk : Nat → Nat := fun i => if i = 1 then 1 else 0
def bg7Wit0k : Nat → Nat := fun _ => 0
def bg7WitNk : Nat → Nat := fun _ => 1

theorem bg7WitGk_le (i : Nat) : bg7WitGk i ≤ 1 := by
  unfold bg7WitGk
  by_cases h : i = 0 <;> simp [h] <;> grind
#print axioms bg7WitGk_le

theorem bg7WitLk_le (i : Nat) : bg7WitLk i ≤ 1 := by
  unfold bg7WitLk
  by_cases h : i = 1 <;> simp [h] <;> grind
#print axioms bg7WitLk_le

theorem bg7Wit0k_le (i : Nat) : bg7Wit0k i ≤ 1 := by
  unfold bg7Wit0k
  simp
#print axioms bg7Wit0k_le

/-- THE §H2 WITNESS UNDER THE FIXED KEYSTONE — THE KEYSTONE
    APPLIES: a model whose measured spec is 3/2 (spec 1/6 per
    capability, L = 0), measured on the witness baselines
    (family gain 2, every per-task gain ≤ 1), passes the new
    keystone's hX (measured spec 3/2 ≤ family gain 2) — the
    same threshold the engine's X uses — and the pin
    conclusion holds. The OLD keystone's hX (max-of-sums 1)
    would have REJECTED this model (3/2 > 1) while the
    engine's X accepted it (`bg7_witness_consistent`); the
    fixed keystone accepts it exactly when the engine does. -/
theorem bg7_witness_keystone_applies :
    ∃ st : BGState, ∃ F Hf : Nat → BGTask, ∃ σ : BGTask → Rat, ∃ εe : Rat,
      (∀ i ∈ bgBundle, st.load i = 1) ∧
      (∀ i ∈ bgBundle, 0 ≤ st.spec i) ∧
      (∀ i ∈ bgBundle, bg7WitG (bg7WitTsk i) i =
        bgSpecOf (bg7WitGk i) (bg7WitNk i)) ∧
      (∀ i ∈ bgBundle, bg7WitT i = bgSpecOf (bg7Wit0k i) (bg7WitNk i)) ∧
      (∀ i ∈ bgBundle, bg7WitL (bg7WitTsk i) i =
        bgSpecOf (bg7WitLk i) (bg7WitNk i)) ∧
      (∀ i ∈ bgBundle, bg7Wit0 (bg7WitTsk i) i =
        bgSpecOf (bg7Wit0k i) (bg7WitNk i)) ∧
      (∀ i ∈ bgBundle, bg7Wit0 (bg7WitTsk i) i =
        bgSpecOf (bg7Wit0k i) (bg7WitNk i)) ∧
      (∀ i ∈ bgBundle, bg7Wit0 (bg7WitTsk i) i =
        bgSpecOf (bg7Wit0k i) (bg7WitNk i)) ∧
      (∀ i ∈ bgBundle, bg7Wit0 (bg7WitTsk i) i =
        bgSpecOf (bg7Wit0k i) (bg7WitNk i)) ∧
      (∀ i ∈ bgBundle,
        bgEngGain [bg7WitGk i, bg7Wit0k i, bg7WitLk i, bg7Wit0k i,
          bg7Wit0k i, bg7Wit0k i, bg7Wit0k i] (bg7WitNk i) ≤ εe) ∧
      (∀ i ∈ bgBundle, σ (F i) = bgPerf st i) ∧
      (∀ i ∈ bgBundle, σ (Hf i) = st.L) ∧
      bgCheckX σ (bgBundle.map F) (bgBundle.map Hf)
        (bg7FamGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
          bg7WitTsk) = true ∧
      bgJ st - 9 * εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st := by
  have hst_load : ∀ i ∈ bgBundle,
      (⟨0, fun _ => (1 : Rat) / 6, fun _ => 1⟩ : BGState).load i = 1 :=
    fun i _ => rfl
  have hst_spec0 : ∀ i ∈ bgBundle,
      0 ≤ (⟨0, fun _ => (1 : Rat) / 6, fun _ => 1⟩ : BGState).spec i := by
    intro i _
    show (0 : Rat) ≤ 1 / 6
    grind
  have hG : ∀ i ∈ bgBundle, bg7WitG (bg7WitTsk i) i =
      bgSpecOf (bg7WitGk i) (bg7WitNk i) := by
    intro i _
    show (if ([i] : List Nat) = [0] then (1 : Rat) else 0) =
      bgSpecOf (if i = 0 then 1 else 0) 1
    by_cases h : i = 0
    · subst h; simp [bgSpecOf] <;> grind
    · have hne : ([i] : List Nat) ≠ [0] := by simp [h]
      simp [bgSpecOf, h, hne] <;> grind
  have hT : ∀ i ∈ bgBundle, bg7WitT i = bgSpecOf (bg7Wit0k i) (bg7WitNk i) := by
    intro i _
    show (0 : Rat) = bgSpecOf 0 1
    simp [bgSpecOf] <;> grind
  have hL : ∀ i ∈ bgBundle, bg7WitL (bg7WitTsk i) i =
      bgSpecOf (bg7WitLk i) (bg7WitNk i) := by
    intro i _
    show (if ([i] : List Nat) = [1] then (1 : Rat) else 0) =
      bgSpecOf (if i = 1 then 1 else 0) 1
    by_cases h : i = 1
    · subst h; simp [bgSpecOf] <;> grind
    · have hne : ([i] : List Nat) ≠ [1] := by simp [h]
      simp [bgSpecOf, h, hne] <;> grind
  have h0 : ∀ i ∈ bgBundle, bg7Wit0 (bg7WitTsk i) i =
      bgSpecOf (bg7Wit0k i) (bg7WitNk i) := by
    intro i _
    show (0 : Rat) = bgSpecOf 0 1
    simp [bgSpecOf] <;> grind
  have hε : ∀ i ∈ bgBundle,
      bgEngGain [bg7WitGk i, bg7Wit0k i, bg7WitLk i, bg7Wit0k i,
        bg7Wit0k i, bg7Wit0k i, bg7Wit0k i] (bg7WitNk i) ≤ 1 := by
    intro i _
    have hle : ∀ k ∈ [bg7WitGk i, bg7Wit0k i, bg7WitLk i, bg7Wit0k i,
        bg7Wit0k i, bg7Wit0k i, bg7Wit0k i], k ≤ bg7WitNk i := by
      intro k hk
      have hk' : k = bg7WitGk i ∨ k = bg7Wit0k i ∨ k = bg7WitLk i ∨
          k = bg7Wit0k i := by
        simpa using hk
      rcases hk' with rfl | rfl | rfl | rfl
      · show bg7WitGk i ≤ bg7WitNk i
        show bg7WitGk i ≤ 1
        exact bg7WitGk_le i
      · show bg7Wit0k i ≤ bg7WitNk i
        show bg7Wit0k i ≤ 1
        exact bg7Wit0k_le i
      · show bg7WitLk i ≤ bg7WitNk i
        show bg7WitLk i ≤ 1
        exact bg7WitLk_le i
      · show bg7Wit0k i ≤ bg7WitNk i
        show bg7Wit0k i ≤ 1
        exact bg7Wit0k_le i
    exact (bgEngGain_range [bg7WitGk i, bg7Wit0k i, bg7WitLk i, bg7Wit0k i,
      bg7Wit0k i, bg7Wit0k i, bg7Wit0k i] (bg7WitNk i) hle).2
  have hF : ∀ i ∈ bgBundle,
      (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
        ((fun _ => (⟨[], []⟩ : BGTask)) i) =
      bgPerf ⟨0, fun _ => (1 : Rat) / 6, fun _ => 1⟩ i := by
    intro i _
    show (if ([] : List Nat) = [] then (1 : Rat) / 6 else 0) =
      (1 : Rat) * 0 + 1 / 6
    simp <;> grind
  have hH : ∀ i ∈ bgBundle,
      (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
        ((fun _ => (⟨[0], []⟩ : BGTask)) i) =
      (⟨0, fun _ => (1 : Rat) / 6, fun _ => 1⟩ : BGState).L := by
    intro i _
    show (if ([0] : List Nat) = [] then (1 : Rat) / 6 else 0) = 0
    simp
  have hF9 : bgFamScore
      (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
      (bgBundle.map (fun _ => (⟨[], []⟩ : BGTask))) = 3 / 2 := by
    have hmap : (bgBundle.map (fun _ => (⟨[], []⟩ : BGTask))).map
        (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
        = bgBundle.map (fun _ => (1 : Rat) / 6) := by
      rw [List.map_map]
      apply bg_map_eq_of_pointwise
      intro i _
      show (if ((⟨[], []⟩ : BGTask)).rules = [] then (1 : Rat) / 6 else 0) =
        1 / 6
      simp
    show ((bgBundle.map (fun _ => (⟨[], []⟩ : BGTask))).map
      (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)).sum = 3 / 2
    rw [hmap]
    simp [bgBundle] <;> grind
  have hH0 : bgFamScore
      (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
      (bgBundle.map (fun _ => (⟨[0], []⟩ : BGTask))) = 0 := by
    have hmap : (bgBundle.map (fun _ => (⟨[0], []⟩ : BGTask))).map
        (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
        = bgBundle.map (fun _ => (0 : Rat)) := by
      rw [List.map_map]
      apply bg_map_eq_of_pointwise
      intro i _
      show (if ((⟨[0], []⟩ : BGTask)).rules = [] then (1 : Rat) / 6 else 0) =
        0
      simp
    show ((bgBundle.map (fun _ => (⟨[0], []⟩ : BGTask))).map
      (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)).sum = 0
    rw [hmap]
    simp [bgBundle] <;> grind
  have hX : bgCheckX
      (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
      (bgBundle.map (fun _ => (⟨[], []⟩ : BGTask)))
      (bgBundle.map (fun _ => (⟨[0], []⟩ : BGTask)))
      (bg7FamGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk) = true := by
    rw [bgCheckX_iff, bg7_witness_famGain]
    show 0 ≤ bgFamScore
        (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
        (bgBundle.map (fun _ => (⟨[], []⟩ : BGTask))) -
      bgFamScore
        (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
        (bgBundle.map (fun _ => (⟨[0], []⟩ : BGTask))) ∧
      bgFamScore
        (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
        (bgBundle.map (fun _ => (⟨[], []⟩ : BGTask))) -
      bgFamScore
        (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
        (bgBundle.map (fun _ => (⟨[0], []⟩ : BGTask))) ≤ 2
    rw [hF9, hH0]
    constructor <;> grind
  refine ⟨⟨0, fun _ => (1 : Rat) / 6, fun _ => 1⟩,
    fun _ => (⟨[], []⟩ : BGTask), fun _ => (⟨[0], []⟩ : BGTask),
    fun t => if t.rules = [] then (1 : Rat) / 6 else 0, 1,
    hst_load, hst_spec0, hG, hT, hL, h0, h0, h0, h0, hε, hF, hH, hX, ?_⟩
  exact bg7_pin_from_engine_gain_checked
    ⟨0, fun _ => (1 : Rat) / 6, fun _ => 1⟩
    (fun _ => (⟨[], []⟩ : BGTask)) (fun _ => (⟨[0], []⟩ : BGTask))
    (fun t => if t.rules = [] then (1 : Rat) / 6 else 0)
    bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0 bg7WitTsk
    bg7WitGk bg7Wit0k bg7WitLk bg7Wit0k bg7Wit0k bg7Wit0k bg7Wit0k bg7WitNk
    1 hst_load hst_spec0 hG hT hL h0 h0 h0 h0 hε hF hH hX
#print axioms bg7_witness_keystone_applies

/-! ## §8. ROUND 7 — THE ONE AGGREGATION, QUANTIFIED + THE KEYSTONE GENERALISED.

    ROUND 7 ADDENDUM (2026-12-09, proof blue). Answers red §R31
    (the sum-of-maxes fix loosens unboundedly) and §R32 (the §7
    keystone's family is the 9-bundle, not the engine's arbitrary
    held-out family). Nothing §0–§7 deleted or changed; the §7
    keystone stands as the fam = bgBundle special case of the
    generalised keystone below (`bg8_bundle_case_conclusion`).

    THE DECISION (coordinator's, binding, Round 7): KEEP
    sum-of-maxes as the ONE aggregation everywhere. This section
    states, in Lean, exactly what that decision costs and what
    it does not cost.

    WHAT SUM-OF-MAXES MEANS, PLAINLY. The family gain is the sum
    over tasks of the per-task best baseline. It credits the best
    baseline PER TASK, not a single strategy: a family gain of 2K
    can be the work of two baselines that each total K
    (`bg8_sumMax_frankenstein`, `bg8_witness_loosens_fam`). The
    credited gain is the gain of the baseline CLASS, task by
    task — it is NOT "what a shortcut procedure achieves", and
    it is NOT the gain of any one procedure. Any reading of the
    audit gain as one procedure's achievement is FALSE on the
    witness. What the pin certifies, therefore, is measured spec
    against the CLASS gain in sum-of-maxes units — nothing more.

    THE PIN IN SUM-OF-MAXES UNITS IS STILL A VALID PIN. The
    generalised keystone `bg8_pin_from_engine_gain_checked_fam`
    takes εe in sum-of-maxes units (the per-task engine gains
    in [0,1], the family threshold their sum) and pins the
    family total within (family length) × εe. The pin width is
    stated in the same units as the threshold — that is what
    makes the aggregation honest: the ε in the pin is the ε the
    engine's checker actually bounds.

    THE LOOSENING, QUANTIFIED (`bg8_fix_loosens_unbounded`,
    `bg8_sumMax_frankenstein`): for EVERY K ≥ 1 there is a
    measured spec K + 1/2 that PASSES the sum-of-maxes threshold
    2K and FAILS the max-of-sums threshold K. The gap 2K − K = K
    grows without bound in the family size. The §H2 witness
    (K = 1, spec 3/2) is the smallest case.

    THE EXACT BOUNDARY (`bg8_fix_boundary_iff`): sum-of-maxes
    EQUALS max-of-sums if and only if ONE baseline dominates
    pointwise — its per-task gain is ≥ the other's on EVERY
    task. The fix is free exactly when the audit's per-task
    winner never varies; the moment the winner varies across
    tasks, the two aggregations separate and the fix loosens
    the check. The two-baseline boundary in the Bridge's own
    family model is `bg8_fix_boundary_fam`. ROUND 8 (§9 below)
    extends the boundary to N baselines
    (`bg8_fix_boundary_iffN`), to three baselines
    (`bg8_fix_boundary_iff3`), and into the family model for
    three (`bg8_fix_boundary_fam3`) and seven
    (`bg8_fix_boundary_fam7`) baselines.

    THE KEYSTONE, GENERALISED TO ARBITRARY FAMILIES (§R32).
    The §7 keystone sums over the 9-bundle (`bgBundle`);
    the engine's held-out checker sums over the issued family
    F — an arbitrary family, 3 tasks by default, 2 held-out in
    the verification pair. The generalised keystone takes the
    family `fam : List Nat` as a PARAMETER: the family gain
    `bg8FamGainFam`, the conversion `bg8_conversion_fam`, and
    the pin `bg8_pin_from_engine_gain_checked_fam` are all
    stated for that family, with the 9-bundle as the special
    case fam = bgBundle. The pin width is (fam.length) × εe:
    a 1-task family pins within εe, a 9-task family within
    9·εe — the threshold and the width scale with the family
    actually run, not with the bundle.

    WHICH IDENTIFICATION THE KEYSTONE NEEDS, AND WHERE IT
    COMES FROM. The plug between the Lean threshold and the
    engine's checker output is EXACTLY the seven
    identifications hG/hT/hL/hK/hB/hR/hE — one per baseline,
    per family index (`∀ i ∈ fam`, Lean spec = engine
    rules-share on that task). They are NAMED premises of the
    generalised keystone, ASSUMED, never proved — and
    `bg8_identification_load_bearing_fam` shows the plug is
    exact: a single failed identification at one family index
    already breaks the family-gain equality, so the keystone
    takes the engine's output ONLY through them. Without them
    the Lean and engine thresholds are independent and disagree
    in both directions (red §R32c, confirmed, not re-proved
    here). Where the identifications come from is NOT a Lean
    question: each one asserts that the engine's coded
    baseline, run on the task measuring capability i, satisfies
    exactly the rules share the Lean spec function assigns —
    a claim about the engine code, checkable only by running
    the engine's audit on that task and comparing. Until that
    check is run, the keystone is conditional on them.

    hH STAYS AN EXPLICIT NAMED PREMISE everywhere in this
    section (manager's binding decision, Round 5). Nothing
    here redefines L, and nothing here closes hH.
-/

/-- Sum-of-maxes over per-task baseline pairs (the two-baseline
    abstraction of the family gain: per-task best, then sum). -/
def bg8SumMax (gains : List (Rat × Rat)) : Rat :=
  (gains.map (fun p => max p.1 p.2)).sum

/-- Max-of-sums over per-task baseline pairs (the best SINGLE
    baseline's total over the family). -/
def bg8MaxSum (gains : List (Rat × Rat)) : Rat :=
  max (gains.map Prod.fst).sum (gains.map Prod.snd).sum

theorem bg8_fstSum_le_sumMax (gains : List (Rat × Rat)) :
    (gains.map Prod.fst).sum ≤ bg8SumMax gains := by
  induction gains with
  | nil => simp [bg8SumMax]
  | cons p gains ih =>
    show p.1 + (gains.map Prod.fst).sum ≤ max p.1 p.2 + bg8SumMax gains
    grind
#print axioms bg8_fstSum_le_sumMax

theorem bg8_sndSum_le_sumMax (gains : List (Rat × Rat)) :
    (gains.map Prod.snd).sum ≤ bg8SumMax gains := by
  induction gains with
  | nil => simp [bg8SumMax]
  | cons p gains ih =>
    show p.2 + (gains.map Prod.snd).sum ≤ max p.1 p.2 + bg8SumMax gains
    grind
#print axioms bg8_sndSum_le_sumMax

/-- Max-of-sums never exceeds sum-of-maxes (the §7 lemma
    `bg7_maxSum_le_sumMax`, in the pair model). -/
theorem bg8_maxSum_le_sumMax (gains : List (Rat × Rat)) :
    bg8MaxSum gains ≤ bg8SumMax gains := by
  show max (gains.map Prod.fst).sum (gains.map Prod.snd).sum ≤ bg8SumMax gains
  grind [bg8_fstSum_le_sumMax gains, bg8_sndSum_le_sumMax gains]
#print axioms bg8_maxSum_le_sumMax

/-- The §H2 witness pattern, repeated K times: A wins the odd
    tasks, B wins the even tasks. -/
def bg8Witness : Nat → List (Rat × Rat)
  | 0 => []
  | k + 1 => (1, 0) :: (0, 1) :: bg8Witness k

theorem bg8Witness_fstSum (K : Nat) :
    ((bg8Witness K).map Prod.fst).sum = (K : Rat) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hcast : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := by simp
    rw [hcast]
    show (1 : Rat) + ((0 : Rat) + ((bg8Witness K).map Prod.fst).sum) = (K : Rat) + 1
    rw [ih]
    grind
#print axioms bg8Witness_fstSum

theorem bg8Witness_sndSum (K : Nat) :
    ((bg8Witness K).map Prod.snd).sum = (K : Rat) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hcast : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := by simp
    rw [hcast]
    show (0 : Rat) + ((1 : Rat) + ((bg8Witness K).map Prod.snd).sum) = (K : Rat) + 1
    rw [ih]
    grind
#print axioms bg8Witness_sndSum

theorem bg8Witness_sumMax (K : Nat) :
    bg8SumMax (bg8Witness K) = 2 * (K : Rat) := by
  induction K with
  | zero => simp [bg8SumMax, bg8Witness]
  | succ K ih =>
    have hcast : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := by simp
    rw [hcast]
    show (1 : Rat) + (1 + bg8SumMax (bg8Witness K)) = 2 * ((K : Rat) + 1)
    rw [ih]
    grind
#print axioms bg8Witness_sumMax

theorem bg8Witness_maxSum (K : Nat) :
    bg8MaxSum (bg8Witness K) = (K : Rat) := by
  show max (((bg8Witness K).map Prod.fst).sum) (((bg8Witness K).map Prod.snd).sum) = (K : Rat)
  rw [bg8Witness_fstSum, bg8Witness_sndSum]
  grind
#print axioms bg8Witness_maxSum

/-- R31a, ANSWERED AND QUANTIFIED (red `red6_fix_loosens_unbounded`,
    re-proved here in the Bridge's own pair model): THE FIX
    LOOSENS WITHOUT BOUND. For every K ≥ 1 there is a measured
    spec (K + 1/2) that PASSES the sum-of-maxes X (threshold 2K)
    and FAILS the max-of-sums hX (threshold K). The §H2 witness
    (K = 1, spec 3/2) is the smallest case; the gap 2K − K = K
    grows with the family. The fixed keystone therefore certifies
    solvers the old keystone caught — that loosening is the
    price of using the aggregation the engine actually computes,
    and it is stated here, not hidden. -/
theorem bg8_fix_loosens_unbounded (K : Nat) (hK : 1 ≤ K) :
    ∃ spec : Rat, 0 ≤ spec ∧ spec ≤ bg8SumMax (bg8Witness K) ∧
      ¬ spec ≤ bg8MaxSum (bg8Witness K) := by
  refine ⟨(K : Rat) + 1 / 2, ?_, ?_, ?_⟩
  · have h0 : (0 : Rat) ≤ (K : Rat) := by exact_mod_cast Nat.zero_le K
    grind
  · rw [bg8Witness_sumMax]
    have hK' : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
    grind
  · rw [bg8Witness_maxSum]
    grind
#print axioms bg8_fix_loosens_unbounded

/-- R31b, ANSWERED (red `red6_sumMax_frankenstein`, re-proved
    here): SUM-OF-MAXES CREDITS A PATCHWORK. On the witness,
    each baseline's total is K while the credited family gain
    is 2K: NO single baseline achieves what the audit reports.
    The credited gain is the gain of a committee that exists
    only task by task, never as one procedure. -/
theorem bg8_sumMax_frankenstein (K : Nat) (hK : 1 ≤ K) :
    ((bg8Witness K).map Prod.fst).sum = (K : Rat) ∧
    ((bg8Witness K).map Prod.snd).sum = (K : Rat) ∧
    bg8SumMax (bg8Witness K) = 2 * (K : Rat) ∧
    (K : Rat) < bg8SumMax (bg8Witness K) := by
  refine ⟨bg8Witness_fstSum K, bg8Witness_sndSum K, bg8Witness_sumMax K, ?_⟩
  rw [bg8Witness_sumMax]
  have hK' : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
  grind
#print axioms bg8_sumMax_frankenstein

/-- A sum of non-negative rationals is non-negative.
    (Alias of `bg7_list_sum_nonneg` above — identical statement,
    deduplicated 2026-12-18; name kept for §8 references.) -/
theorem bg8_list_sum_nonneg (ss : List Rat) (h : ∀ x ∈ ss, 0 ≤ x) :
    0 ≤ ss.sum :=
  bg7_list_sum_nonneg ss h
#print axioms bg8_list_sum_nonneg

/-- A sum of non-negative rationals is zero only if every term
    is zero. The step the reverse direction of the boundary
    needs: a zero total spread over non-negative per-task gaps
    forces every gap to zero. -/
theorem bg8_sum_eq_zero_of_nonneg (ss : List Rat) (h : ∀ x ∈ ss, 0 ≤ x)
    (hsum : ss.sum = 0) : ∀ x ∈ ss, x = 0 := by
  induction ss with
  | nil => intro x hx; simp at hx
  | cons a ss ih =>
    have ha : 0 ≤ a := h a (by simp)
    have hr : ∀ x ∈ ss, 0 ≤ x := fun x hx => h x (by simp [hx])
    have hnn : 0 ≤ ss.sum := bg8_list_sum_nonneg ss hr
    have hsum' : a + ss.sum = 0 := hsum
    have ha0 : a = 0 := by grind
    have hs0 : ss.sum = 0 := by grind
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha0
    · exact ih hr hs0 x hx
#print axioms bg8_sum_eq_zero_of_nonneg

/-- Sum-of-maxes minus the first sum is the sum of the
    positive parts (the per-task gaps where the second
    baseline wins). -/
theorem bg8_sumMax_sub_fst (gains : List (Rat × Rat)) :
    bg8SumMax gains - (gains.map Prod.fst).sum =
      (gains.map (fun p => max p.1 p.2 - p.1)).sum := by
  induction gains with
  | nil => simp only [bg8SumMax, List.map_nil, List.sum_nil]; grind
  | cons p gains ih =>
    show max p.1 p.2 + bg8SumMax gains - (p.1 + (gains.map Prod.fst).sum) =
      (max p.1 p.2 - p.1) + (gains.map (fun q => max q.1 q.2 - q.1)).sum
    grind
#print axioms bg8_sumMax_sub_fst

/-- Reverse, first baseline: sum-of-maxes = first sum forces
    the second baseline to be dominated pointwise. -/
theorem bg8_sumMax_eq_fstSum_of (gains : List (Rat × Rat))
    (h : bg8SumMax gains = (gains.map Prod.fst).sum) :
    ∀ p ∈ gains, p.2 ≤ p.1 := by
  have hdiff : (gains.map (fun p => max p.1 p.2 - p.1)).sum = 0 := by
    have h2 := bg8_sumMax_sub_fst gains
    rw [h] at h2
    grind
  have hnn : ∀ x ∈ gains.map (fun p => max p.1 p.2 - p.1), 0 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    grind
  have hall := bg8_sum_eq_zero_of_nonneg _ hnn hdiff
  intro p hp
  have h0 := hall (max p.1 p.2 - p.1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  grind
#print axioms bg8_sumMax_eq_fstSum_of

/-- Sum-of-maxes minus the second sum is the sum of the
    positive parts the other way. -/
theorem bg8_sumMax_sub_snd (gains : List (Rat × Rat)) :
    bg8SumMax gains - (gains.map Prod.snd).sum =
      (gains.map (fun p => max p.1 p.2 - p.2)).sum := by
  induction gains with
  | nil => simp only [bg8SumMax, List.map_nil, List.sum_nil]; grind
  | cons p gains ih =>
    show max p.1 p.2 + bg8SumMax gains - (p.2 + (gains.map Prod.snd).sum) =
      (max p.1 p.2 - p.2) + (gains.map (fun q => max q.1 q.2 - q.2)).sum
    grind
#print axioms bg8_sumMax_sub_snd

/-- Reverse, second baseline: sum-of-maxes = second sum forces
    the first baseline to be dominated pointwise. -/
theorem bg8_sumMax_eq_sndSum_of (gains : List (Rat × Rat))
    (h : bg8SumMax gains = (gains.map Prod.snd).sum) :
    ∀ p ∈ gains, p.1 ≤ p.2 := by
  have hdiff : (gains.map (fun p => max p.1 p.2 - p.2)).sum = 0 := by
    have h2 := bg8_sumMax_sub_snd gains
    rw [h] at h2
    grind
  have hnn : ∀ x ∈ gains.map (fun p => max p.1 p.2 - p.2), 0 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    grind
  have hall := bg8_sum_eq_zero_of_nonneg _ hnn hdiff
  intro p hp
  have h0 := hall (max p.1 p.2 - p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  grind
#print axioms bg8_sumMax_eq_sndSum_of

/-- Forward, first baseline: pointwise domination makes
    sum-of-maxes equal the first sum (red `red6_fix_boundary`,
    re-proved here). -/
theorem bg8_sumMax_eq_fst_of_dom (gains : List (Rat × Rat))
    (h : ∀ p ∈ gains, p.2 ≤ p.1) :
    bg8SumMax gains = (gains.map Prod.fst).sum := by
  induction gains with
  | nil => rfl
  | cons p gains ih =>
    show max p.1 p.2 + bg8SumMax gains = p.1 + (gains.map Prod.fst).sum
    rw [ih (fun q hq => h q (by simp [hq]))]
    have hp : max p.1 p.2 = p.1 := by grind [h p (by simp)]
    rw [hp]
#print axioms bg8_sumMax_eq_fst_of_dom

/-- The second baseline's sum is below the first's under
    pointwise domination. -/
theorem bg8_sndSum_le_fstSum_of_dom (gains : List (Rat × Rat))
    (h : ∀ p ∈ gains, p.2 ≤ p.1) :
    (gains.map Prod.snd).sum ≤ (gains.map Prod.fst).sum := by
  induction gains with
  | nil => simp
  | cons p gains ih =>
    show p.2 + (gains.map Prod.snd).sum ≤ p.1 + (gains.map Prod.fst).sum
    have hp : p.2 ≤ p.1 := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    grind
#print axioms bg8_sndSum_le_fstSum_of_dom

/-- Forward, second baseline: pointwise domination the other
    way makes sum-of-maxes equal the second sum. -/
theorem bg8_sumMax_eq_snd_of_dom (gains : List (Rat × Rat))
    (h : ∀ p ∈ gains, p.1 ≤ p.2) :
    bg8SumMax gains = (gains.map Prod.snd).sum := by
  induction gains with
  | nil => rfl
  | cons p gains ih =>
    show max p.1 p.2 + bg8SumMax gains = p.2 + (gains.map Prod.snd).sum
    rw [ih (fun q hq => h q (by simp [hq]))]
    have hp : max p.1 p.2 = p.2 := by grind [h p (by simp)]
    rw [hp]
#print axioms bg8_sumMax_eq_snd_of_dom

/-- The first baseline's sum is below the second's under
    pointwise domination the other way. -/
theorem bg8_fstSum_le_sndSum_of_dom (gains : List (Rat × Rat))
    (h : ∀ p ∈ gains, p.1 ≤ p.2) :
    (gains.map Prod.fst).sum ≤ (gains.map Prod.snd).sum := by
  induction gains with
  | nil => simp
  | cons p gains ih =>
    show p.1 + (gains.map Prod.fst).sum ≤ p.2 + (gains.map Prod.snd).sum
    have hp : p.1 ≤ p.2 := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    grind
#print axioms bg8_fstSum_le_sndSum_of_dom

/-- R31c, THE EXACT BOUNDARY, IFF FORM (red proved the forward
    direction as `red6_fix_boundary`; the reverse direction is
    new here): sum-of-maxes EQUALS max-of-sums if and only if
    ONE baseline dominates pointwise. The fix is free exactly
    when the audit's per-task winner never varies; the moment
    the winner varies across tasks, the two aggregations
    separate (R31a) and the fix loosens the check. -/
theorem bg8_fix_boundary_iff (gains : List (Rat × Rat)) :
    bg8SumMax gains = bg8MaxSum gains ↔
      (∀ p ∈ gains, p.2 ≤ p.1) ∨ (∀ p ∈ gains, p.1 ≤ p.2) := by
  constructor
  · intro h
    have hmax : bg8MaxSum gains =
        max (gains.map Prod.fst).sum (gains.map Prod.snd).sum := rfl
    rw [hmax] at h
    by_cases hle : (gains.map Prod.fst).sum ≤ (gains.map Prod.snd).sum
    · right
      have h2 : bg8SumMax gains = (gains.map Prod.snd).sum := by
        have hm : max (gains.map Prod.fst).sum (gains.map Prod.snd).sum =
            (gains.map Prod.snd).sum := by grind
        rw [hm] at h
        exact h
      exact bg8_sumMax_eq_sndSum_of gains h2
    · left
      have hge : (gains.map Prod.snd).sum ≤ (gains.map Prod.fst).sum := by grind
      have h2 : bg8SumMax gains = (gains.map Prod.fst).sum := by
        have hm : max (gains.map Prod.fst).sum (gains.map Prod.snd).sum =
            (gains.map Prod.fst).sum := by grind
        rw [hm] at h
        exact h
      exact bg8_sumMax_eq_fstSum_of gains h2
  · intro h
    rcases h with h | h
    · rw [bg8_sumMax_eq_fst_of_dom gains h]
      show (gains.map Prod.fst).sum =
        max (gains.map Prod.fst).sum (gains.map Prod.snd).sum
      grind [bg8_sndSum_le_fstSum_of_dom gains h]
    · rw [bg8_sumMax_eq_snd_of_dom gains h]
      show (gains.map Prod.snd).sum =
        max (gains.map Prod.fst).sum (gains.map Prod.snd).sum
      grind [bg8_fstSum_le_sndSum_of_dom gains h]
#print axioms bg8_fix_boundary_iff

/-- A sum of K copies of a constant is K × the constant
    (mapped form, for replicate families). -/
theorem bg8_sum_map_replicate (f : Nat → Rat) (c : Nat) (K : Nat) :
    ((List.replicate K c).map f).sum = (K : Rat) * f c := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.replicate_succ]
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    rw [Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms bg8_sum_map_replicate

/-- A sum of zeros is zero (mapped form). -/
theorem bg8_sum_map_zero (l : List Nat) :
    (l.map (fun _ => (0 : Rat))).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show (0 : Rat) + (l.map (fun _ => (0 : Rat))).sum = 0
    rw [ih]
    grind
#print axioms bg8_sum_map_zero

/-- THE FAMILY GAIN, SEVEN BASELINES, ARBITRARY FAMILY —
    SUM-OF-MAXES, THE ONE AGGREGATION: the sum over the given
    family `fam` (a list of capability indices) of the per-task
    best-baseline gain. This is `bg7FamGain` with the family as
    a parameter: the engine's `audit_gain_total` over whatever
    family the run actually issued, not only over the 9-bundle.
    In [0, fam.length] for per-task gains in [0,1]. -/
def bg8FamGainFam (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) : Rat :=
  (fam.map (fun i =>
    bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum

/-- THE MAX-OF-SUMS GAIN, SEVEN BASELINES, ARBITRARY FAMILY:
    the best baseline's total over the given family. Kept ONLY
    as the object the aggregation mismatch is measured against
    — it is NOT the keystone's threshold (the engine never
    computes it). -/
def bg8BundleGainOfFam (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) : Rat :=
  max ((fam.map (fun i => gspec (T i) i)).sum)
    (max ((fam.map tspec).sum)
      (max ((fam.map (fun i => lspec (T i) i)).sum)
        (max ((fam.map (fun i => kspec (T i) i)).sum)
          (max ((fam.map (fun i => bspec (T i) i)).sum)
            (max ((fam.map (fun i => rspec (T i) i)).sum)
              ((fam.map (fun i => espec (T i) i)).sum))))))

/-- The family gain over the 9-bundle IS the §7 family gain. -/
theorem bg8_famGainFam_bundle (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) :
    bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T bgBundle =
      bg7FamGain gspec tspec lspec kspec bspec rspec espec T := rfl
#print axioms bg8_famGainFam_bundle

/-- The max-of-sums gain over the 9-bundle IS the §7
    max-of-sums gain. -/
theorem bg8_bundleGainOfFam_bundle (gspec : BGTask → Nat → Rat)
    (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) :
    bg8BundleGainOfFam gspec tspec lspec kspec bspec rspec espec T bgBundle =
      bg7BundleGainOf gspec tspec lspec kspec bspec rspec espec T := rfl
#print axioms bg8_bundleGainOfFam_bundle

/-- A seven-way max is bounded by any common upper bound
    (atomic form — `grind` proves this directly; the
    family-gain version below applies it to the map-sums,
    which `grind` would otherwise unfold and compare as
    functions). -/
theorem bg8_max7_le {a b c d e f g h : Rat}
    (ha : a ≤ h) (hb : b ≤ h) (hc : c ≤ h) (hd : d ≤ h)
    (he : e ≤ h) (hf : f ≤ h) (hg : g ≤ h) :
    max a (max b (max c (max d (max e (max f g))))) ≤ h := by grind
#print axioms bg8_max7_le

/-- AGGREGATION LEMMA, ARBITRARY FAMILY: max-of-sums never
    exceeds sum-of-maxes, for ANY family — the best SINGLE
    baseline's total over the family is at most the sum over
    tasks of the per-task best baseline. The old keystone's
    threshold was therefore the STRONGER (smaller) one on
    every family, not only on the bundle. -/
theorem bg8_maxSum_le_sumMax_fam (gspec : BGTask → Nat → Rat)
    (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) :
    bg8BundleGainOfFam gspec tspec lspec kspec bspec rspec espec T fam ≤
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
  have hG : (fam.map (fun i => gspec (T i) i)).sum ≤
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show (fam.map (fun i => gspec (T i) i)).sum ≤
      (fam.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show gspec (T i) i ≤
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hT : (fam.map tspec).sum ≤
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show (fam.map tspec).sum ≤
      (fam.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show tspec i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hL : (fam.map (fun i => lspec (T i) i)).sum ≤
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show (fam.map (fun i => lspec (T i) i)).sum ≤
      (fam.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show lspec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hK : (fam.map (fun i => kspec (T i) i)).sum ≤
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show (fam.map (fun i => kspec (T i) i)).sum ≤
      (fam.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show kspec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hB : (fam.map (fun i => bspec (T i) i)).sum ≤
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show (fam.map (fun i => bspec (T i) i)).sum ≤
      (fam.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show bspec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hR : (fam.map (fun i => rspec (T i) i)).sum ≤
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show (fam.map (fun i => rspec (T i) i)).sum ≤
      (fam.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show rspec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hE : (fam.map (fun i => espec (T i) i)).sum ≤
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show (fam.map (fun i => espec (T i) i)).sum ≤
      (fam.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    apply bg7_map_sum_le
    intro i _
    show espec (T i) i ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i
    unfold bg7PerCapGain
    grind
  have hle := bg8_max7_le
    (a := (fam.map (fun i => gspec (T i) i)).sum)
    (b := (fam.map tspec).sum)
    (c := (fam.map (fun i => lspec (T i) i)).sum)
    (d := (fam.map (fun i => kspec (T i) i)).sum)
    (e := (fam.map (fun i => bspec (T i) i)).sum)
    (f := (fam.map (fun i => rspec (T i) i)).sum)
    (g := (fam.map (fun i => espec (T i) i)).sum)
    (h := bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam)
    hG hT hL hK hB hR hE
  exact hle
#print axioms bg8_maxSum_le_sumMax_fam

/-- RANGE, FAMILY GAIN, ARBITRARY FAMILY: the family gain is
    in [0, fam.length] whenever every per-task best-baseline
    gain is in [0,1]. -/
theorem bg8_famGain_range (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (h : ∀ i ∈ fam,
      0 ≤ bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i ∧
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i ≤ 1) :
    0 ≤ bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam ∧
    bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam ≤
      (fam.length : Rat) := by
  have hnonneg : ∀ x ∈ fam.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i),
      0 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (h i hi).1
  have hle : ∀ x ∈ fam.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i),
      x ≤ 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (h i hi).2
  have hsum0 : 0 ≤ (fam.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum :=
    bg7_list_sum_nonneg _ hnonneg
  constructor
  · exact hsum0
  · have h1 := bgSum_le_length_mul (fam.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)) 1 hle
    have hlen : ((fam.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).length : Rat)
        = (fam.length : Rat) := by
      rw [List.length_map]
    rw [hlen] at h1
    show (fam.map
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum ≤
      (fam.length : Rat)
    have h2 : (fam.length : Rat) * 1 = (fam.length : Rat) := by grind
    rw [h2] at h1
    exact h1
#print axioms bg8_famGain_range

/-- FAMILY-GAIN EQUALITY, SEVEN BASELINES, ARBITRARY FAMILY:
    under the seven identifications (one per baseline, per
    family index — ASSUMED, R28a/R32c), the Bridge's
    sum-of-maxes family gain IS the engine's family gain —
    the SUM over the family of the per-task seven-baseline
    engine gains. This is the theorem that makes the Bridge
    plug into the engine's held-out checker on ANY family the
    engine runs, not only on the 9-bundle. -/
theorem bg8_famGain_eq_engine_sum_fam (gspec : BGTask → Nat → Rat)
    (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk bk rk ek nk : Nat → Nat)
    (fam : List Nat)
    (hG : ∀ i ∈ fam, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ fam, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ fam, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : ∀ i ∈ fam, kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB : ∀ i ∈ fam, bspec (T i) i = bgSpecOf (bk i) (nk i))
    (hR : ∀ i ∈ fam, rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : ∀ i ∈ fam, espec (T i) i = bgSpecOf (ek i) (nk i)) :
    bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam =
      (fam.map (fun i =>
        bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i))).sum := by
  show (fam.map (fun i =>
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum =
    (fam.map (fun i =>
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i))).sum
  rw [bg_map_eq_of_pointwise _ _ _
    (fun i hi => bg7_percap_eq_engGain gspec tspec lspec kspec bspec rspec
      espec T gk tk lk kk bk rk ek nk i
      (hG i hi) (hT i hi) (hL i hi) (hK i hi) (hB i hi) (hR i hi) (hE i hi))]
#print axioms bg8_famGain_eq_engine_sum_fam

/-- CONVERSION, FAMILY GAIN, SEVEN BASELINES, ARBITRARY FAMILY
    (factor = family length): under the seven identifications
    and per-task engine gains ≤ εe, the sum-of-maxes family
    gain is at most (fam.length) × εe. The factor is the number
    of tasks in the family actually run — 9 for the bundle,
    1 for a 1-task family — nothing else. -/
theorem bg8_conversion_fam (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk bk rk ek nk : Nat → Nat)
    (fam : List Nat) (εe : Rat)
    (hG : ∀ i ∈ fam, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ fam, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ fam, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : ∀ i ∈ fam, kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB : ∀ i ∈ fam, bspec (T i) i = bgSpecOf (bk i) (nk i))
    (hR : ∀ i ∈ fam, rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : ∀ i ∈ fam, espec (T i) i = bgSpecOf (ek i) (nk i))
    (hε : ∀ i ∈ fam,
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i) ≤ εe) :
    bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam ≤
      (fam.length : Rat) * εe := by
  rw [bg8_famGain_eq_engine_sum_fam gspec tspec lspec kspec bspec rspec espec T
    gk tk lk kk bk rk ek nk fam hG hT hL hK hB hR hE]
  have hmem : ∀ x ∈ fam.map (fun i =>
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i)),
      x ≤ εe := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hε i hi
  have h1 := bgSum_le_length_mul (fam.map (fun i =>
    bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i))) εe hmem
  have hlen : ((fam.map (fun i =>
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i))).length : Rat)
      = (fam.length : Rat) := by
    rw [List.length_map]
  rw [hlen] at h1
  exact h1
#print axioms bg8_conversion_fam

/-- R32c, ANSWERED — THE PLUG IS EXACTLY THE SEVEN
    IDENTIFICATIONS: a SINGLE failed identification at ONE
    family index already breaks the family-gain equality.
    With a baseline whose Lean spec is 1 on every family task
    while its engine share is 0, the Bridge's family gain is
    the family length (≥ 1 on a non-empty family) while the
    engine's sum is 0. The keystone therefore takes the
    engine's checker output ONLY through the seven
    identifications — there is no other route from the Lean
    threshold to the engine's numbers. -/
theorem bg8_identification_load_bearing_fam (fam : List Nat) (hfam : fam ≠ []) :
    ∃ gspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask, ∃ gk nk : Nat → Nat,
      (∀ i ∈ fam, gspec (T i) i = 1) ∧
      (∀ i ∈ fam, bgSpecOf (gk i) (nk i) = 0) ∧
      bg8FamGainFam gspec (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)
          (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) T fam ≠
        (fam.map (fun i => bgEngGain [gk i, 0, 0, 0, 0, 0, 0] (nk i))).sum := by
  refine ⟨fun _ _ => 1, fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 3, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _
    show bgSpecOf 0 3 = 0
    simp [bgSpecOf] <;> grind
  · have hgain : bg8FamGainFam (fun _ _ => (1 : Rat)) (fun _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ => (⟨[], []⟩ : BGTask)) fam = (fam.length : Rat) := by
      show (fam.map (fun i => bg7PerCapGain (fun _ _ => (1 : Rat)) (fun _ => 0)
          (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
          (fun _ _ => 0) (fun _ => (⟨[], []⟩ : BGTask)) i)).sum = (fam.length : Rat)
      have hmap : fam.map (fun i => bg7PerCapGain (fun _ _ => (1 : Rat)) (fun _ => 0)
          (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
          (fun _ _ => 0) (fun _ => (⟨[], []⟩ : BGTask)) i)
          = fam.map (fun _ => (1 : Rat)) := by
        apply bg_map_eq_of_pointwise
        intro i _
        show max (1 : Rat) (max 0 (max 0 (max 0 (max 0 (max 0 0))))) = 1
        grind
      rw [hmap]
      have h1 := bg_map_const_sum (fun _ : Nat => (1 : Rat)) fam 1 (fun i _ => rfl)
      rw [h1]
      grind
    have heng : (fam.map (fun i => bgEngGain [0, 0, 0, 0, 0, 0, 0] 3)).sum = 0 := by
      have hmap : fam.map (fun i => bgEngGain [0, 0, 0, 0, 0, 0, 0] 3)
          = fam.map (fun _ => (0 : Rat)) := by
        apply bg_map_eq_of_pointwise
        intro i _
        show bgEngGain [0, 0, 0, 0, 0, 0, 0] 3 = 0
        simp [bgEngGain, bgListMaxNat] <;> grind
      rw [hmap]
      exact bg8_sum_map_zero fam
    rw [hgain, heng]
    have hpos : 0 < (fam.length : Rat) := by
      cases fam with
      | nil => exact absurd rfl hfam
      | cons a fam =>
        simp only [List.length_cons]
        push_cast
        grind
    grind
#print axioms bg8_identification_load_bearing_fam

/-- A family's score over its issued tasks is the joint score
    over the family, under hF. -/
theorem bg8_famScore_eq_bgScore_fam (st : BGState) (fam : List Nat)
    (F : Nat → BGTask) (σ : BGTask → Rat)
    (hF : ∀ i ∈ fam, σ (F i) = bgPerf st i) :
    bgFamScore σ (fam.map F) = bgScore st fam := by
  show ((fam.map F).map σ).sum = (fam.map (bgPerf st)).sum
  have hmap : (fam.map F).map σ = fam.map (bgPerf st) := by
    rw [List.map_map]
    exact bg_map_eq_of_pointwise _ _ _ (fun i hi => hF i hi)
  rw [hmap]
#print axioms bg8_famScore_eq_bgScore_fam

/-- A family's score over its held-out tasks is length × L,
    under hH. -/
theorem bg8_famScore_heldout_fam (st : BGState) (fam : List Nat)
    (Hf : Nat → BGTask) (σ : BGTask → Rat)
    (hH : ∀ i ∈ fam, σ (Hf i) = st.L) :
    bgFamScore σ (fam.map Hf) = (fam.length : Rat) * st.L := by
  show ((fam.map Hf).map σ).sum = (fam.length : Rat) * st.L
  have hmap : (fam.map Hf).map σ = fam.map (fun _ => st.L) := by
    rw [List.map_map]
    exact bg_map_eq_of_pointwise _ _ _ (fun i hi => hH i hi)
  rw [hmap]
  exact bg_map_const_sum (fun _ : Nat => st.L) fam st.L (fun i _ => rfl)
#print axioms bg8_famScore_heldout_fam

/-- BRIDGE LEMMA, ARBITRARY FAMILY: under hF/hH over the
    family, the measured spec IS the model's spec-sum over
    that family. The identity that transports the checkable
    premise X into the additive model, for whatever family
    the run actually used. -/
theorem bg8_measured_spec_eq_spec_sum_fam (st : BGState) (fam : List Nat)
    (F Hf : Nat → BGTask) (σ : BGTask → Rat)
    (hload : ∀ i ∈ fam, st.load i = 1)
    (hF : ∀ i ∈ fam, σ (F i) = bgPerf st i)
    (hH : ∀ i ∈ fam, σ (Hf i) = st.L) :
    bgMeasuredSpec σ (fam.map F) (fam.map Hf) = bgSpecSum st fam := by
  have hJF := bg8_famScore_eq_bgScore_fam st fam F σ hF
  have hJH := bg8_famScore_heldout_fam st fam Hf σ hH
  have hdec := bgScore_decomp st fam
  have hW := bgLoadSum_unit st fam hload
  show bgFamScore σ (fam.map F) - bgFamScore σ (fam.map Hf) = bgSpecSum st fam
  rw [hJF, hJH]
  grind
#print axioms bg8_measured_spec_eq_spec_sum_fam

/-- KEYSTONE, CHECKED FORM, SUM-OF-MAXES, ARBITRARY FAMILY —
    THE ROUND 7 DELIVERABLE, generalising
    `bg7_pin_from_engine_gain_checked` (§7): the family is a
    PARAMETER, the εe is in sum-of-maxes units (the per-task
    engine gains in [0,1], the family threshold their sum),
    and the pin width is (fam.length) × εe — the threshold and
    the width scale with the family actually run. With seven
    baselines, the spec=share identifications as NAMED premises
    (hG/hT/hL/hK/hB/hR/hE over the family — assumed, R28a/R32c),
    every per-task engine gain ≤ εe (the audit output), the
    bridge identifications hF/hH (NAMED — the uncheckable half,
    R24g; hH stays an explicit named premise per the manager's
    Round 6 decision, NOT defined away), and the checker
    returning true with the SUM-OF-MAXES family gain as its
    threshold (the CHECKED half — measured spec ≤ the engine's
    `audit_gain_total` over this family), the family total pins
    (fam.length) × L within (fam.length) × εe. NO hcover
    anywhere in the premises: its content is split into the
    measured checker output plus the named hH, exactly as in
    AuditConditional §11. -/
theorem bg8_pin_from_engine_gain_checked_fam (st : BGState) (fam : List Nat)
    (F Hf : Nat → BGTask) (σ : BGTask → Rat)
    (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk bk rk ek nk : Nat → Nat) (εe : Rat)
    (hload : ∀ i ∈ fam, st.load i = 1)
    (hspec0 : ∀ i ∈ fam, 0 ≤ st.spec i)
    (hG : ∀ i ∈ fam, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ fam, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ fam, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : ∀ i ∈ fam, kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB : ∀ i ∈ fam, bspec (T i) i = bgSpecOf (bk i) (nk i))
    (hR : ∀ i ∈ fam, rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : ∀ i ∈ fam, espec (T i) i = bgSpecOf (ek i) (nk i))
    (hε : ∀ i ∈ fam,
      bgEngGain [gk i, tk i, lk i, kk i, bk i, rk i, ek i] (nk i) ≤ εe)
    (hF : ∀ i ∈ fam, σ (F i) = bgPerf st i)
    (hH : ∀ i ∈ fam, σ (Hf i) = st.L)
    (hX : bgCheckX σ (fam.map F) (fam.map Hf)
      (bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam) = true) :
    bgFamScore σ (fam.map F) - (fam.length : Rat) * εe ≤ (fam.length : Rat) * st.L ∧
    (fam.length : Rat) * st.L ≤ bgFamScore σ (fam.map F) := by
  have hconv := bg8_conversion_fam gspec tspec lspec kspec bspec rspec espec T
    gk tk lk kk bk rk ek nk fam εe hG hT hL hK hB hR hE hε
  have hspec := bg8_measured_spec_eq_spec_sum_fam st fam F Hf σ hload hF hH
  have hX' := (bgCheckX_iff σ (fam.map F) (fam.map Hf)
    (bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam)).mp hX
  rw [hspec] at hX'
  have hJF := bg8_famScore_eq_bgScore_fam st fam F σ hF
  have hdec := bgScore_decomp st fam
  have hW := bgLoadSum_unit st fam hload
  have hS0 := bgSpecSum_nonneg st fam hspec0
  constructor <;> grind
#print axioms bg8_pin_from_engine_gain_checked_fam

/-- The family score over the 9-bundle IS the joint score. -/
theorem bg8_famScore_bundle_eq_bgJ (st : BGState)
    (F : Nat → BGTask) (σ : BGTask → Rat)
    (hF : ∀ i ∈ bgBundle, σ (F i) = bgPerf st i) :
    bgFamScore σ (bgBundle.map F) = bgJ st :=
  bg8_famScore_eq_bgScore_fam st bgBundle F σ hF
#print axioms bg8_famScore_bundle_eq_bgJ

/-- THE §7 KEYSTONE IS THE fam = bgBundle CASE: the
    generalised keystone's conclusion over the 9-bundle is
    exactly the §7 keystone's conclusion (J pins 9L within
    9·εe). The generalisation covers the §7 statement; it
    does not replace it with something weaker. -/
theorem bg8_bundle_case_conclusion (st : BGState)
    (F : Nat → BGTask) (σ : BGTask → Rat) (εe : Rat)
    (hF : ∀ i ∈ bgBundle, σ (F i) = bgPerf st i)
    (h : bgFamScore σ (bgBundle.map F) - (bgBundle.length : Rat) * εe ≤
        (bgBundle.length : Rat) * st.L ∧
      (bgBundle.length : Rat) * st.L ≤ bgFamScore σ (bgBundle.map F)) :
    bgJ st - 9 * εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st := by
  have hJ := bg8_famScore_bundle_eq_bgJ st F σ hF
  have hlen : (bgBundle.length : Rat) = 9 := by simp [bgBundle]
  rw [hJ, hlen] at h
  exact h
#print axioms bg8_bundle_case_conclusion

/-- The witness greedy spec on an index: 1 on 0, 0 elsewhere. -/
theorem bg8_witG_apply (i : Nat) :
    bg7WitG (bg7WitTsk i) i = if i = 0 then (1 : Rat) else 0 := by
  show (if ([i] : List Nat) = [0] then (1 : Rat) else 0) =
    (if i = 0 then (1 : Rat) else 0)
  by_cases h : i = 0
  · subst h; simp
  · have hne : ([i] : List Nat) ≠ [0] := by simp [h]
    simp [h, hne]
#print axioms bg8_witG_apply

/-- The witness local-search spec on an index: 1 on 1, 0 elsewhere. -/
theorem bg8_witL_apply (i : Nat) :
    bg7WitL (bg7WitTsk i) i = if i = 1 then (1 : Rat) else 0 := by
  show (if ([i] : List Nat) = [1] then (1 : Rat) else 0) =
    (if i = 1 then (1 : Rat) else 0)
  by_cases h : i = 1
  · subst h; simp
  · have hne : ([i] : List Nat) ≠ [1] := by simp [h]
    simp [h, hne]
#print axioms bg8_witL_apply

/-- THE §H2 WITNESS, IN THE FAMILY MODEL: on the 2K-task
    family (K tasks of kind 0, K of kind 1) the sum-of-maxes
    family gain is 2K — greedy takes the K zeros, local search
    takes the K ones, per-task best 1 everywhere. -/
theorem bg8_witness_famGain (K : Nat) :
    bg8FamGainFam bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk (List.replicate K 0 ++ List.replicate K 1) = 2 * (K : Rat) := by
  show ((List.replicate K 0 ++ List.replicate K 1).map (fun i =>
      bg7PerCapGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk i)).sum = 2 * (K : Rat)
  have hmap : (List.replicate K 0 ++ List.replicate K 1).map (fun i =>
      bg7PerCapGain bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk i)
      = (List.replicate K 0 ++ List.replicate K 1).map (fun i =>
        if i = 0 then (1 : Rat) else if i = 1 then (1 : Rat) else 0) :=
    bg_map_eq_of_pointwise _ _ _ (fun i _ => bg7_witness_percap i)
  rw [hmap, List.map_append, List.sum_append]
  have h0 : ((List.replicate K 0).map (fun i =>
      if i = 0 then (1 : Rat) else if i = 1 then (1 : Rat) else 0)).sum = (K : Rat) := by
    rw [bg8_sum_map_replicate]
    simp
  have h1 : ((List.replicate K 1).map (fun i =>
      if i = 0 then (1 : Rat) else if i = 1 then (1 : Rat) else 0)).sum = (K : Rat) := by
    rw [bg8_sum_map_replicate]
    simp
  rw [h0, h1]
  grind
#print axioms bg8_witness_famGain

/-- THE §H2 WITNESS, MAX-OF-SUMS, IN THE FAMILY MODEL: on the
    same 2K-task family no single baseline totals more than K
    (greedy K, local search K, the rest 0), so the best
    baseline's total is K. -/
theorem bg8_witness_bundleGain (K : Nat) :
    bg8BundleGainOfFam bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk (List.replicate K 0 ++ List.replicate K 1) = (K : Rat) := by
  have hG : ((List.replicate K 0 ++ List.replicate K 1).map
      (fun i => bg7WitG (bg7WitTsk i) i)).sum = (K : Rat) := by
    have hmap : (List.replicate K 0 ++ List.replicate K 1).map
        (fun i => bg7WitG (bg7WitTsk i) i)
        = (List.replicate K 0 ++ List.replicate K 1).map
          (fun i => if i = 0 then (1 : Rat) else 0) :=
      bg_map_eq_of_pointwise _ _ _ (fun i _ => bg8_witG_apply i)
    rw [hmap, List.map_append, List.sum_append]
    have h0 : ((List.replicate K 0).map
        (fun i => if i = 0 then (1 : Rat) else 0)).sum = (K : Rat) := by
      rw [bg8_sum_map_replicate]
      simp
    have h1 : ((List.replicate K 1).map
        (fun i => if i = 0 then (1 : Rat) else 0)).sum = 0 := by
      rw [bg8_sum_map_replicate]
      simp
    rw [h0, h1]
    grind
  have hT : ((List.replicate K 0 ++ List.replicate K 1).map bg7WitT).sum = 0 := by
    show ((List.replicate K 0 ++ List.replicate K 1).map
      (fun _ => (0 : Rat))).sum = 0
    exact bg8_sum_map_zero _
  have hL : ((List.replicate K 0 ++ List.replicate K 1).map
      (fun i => bg7WitL (bg7WitTsk i) i)).sum = (K : Rat) := by
    have hmap : (List.replicate K 0 ++ List.replicate K 1).map
        (fun i => bg7WitL (bg7WitTsk i) i)
        = (List.replicate K 0 ++ List.replicate K 1).map
          (fun i => if i = 1 then (1 : Rat) else 0) :=
      bg_map_eq_of_pointwise _ _ _ (fun i _ => bg8_witL_apply i)
    rw [hmap, List.map_append, List.sum_append]
    have h0 : ((List.replicate K 0).map
        (fun i => if i = 1 then (1 : Rat) else 0)).sum = 0 := by
      rw [bg8_sum_map_replicate]
      simp
    have h1 : ((List.replicate K 1).map
        (fun i => if i = 1 then (1 : Rat) else 0)).sum = (K : Rat) := by
      rw [bg8_sum_map_replicate]
      simp
    rw [h0, h1]
    grind
  have hK : ((List.replicate K 0 ++ List.replicate K 1).map
      (fun i => bg7Wit0 (bg7WitTsk i) i)).sum = 0 := by
    show ((List.replicate K 0 ++ List.replicate K 1).map
      (fun _ => (0 : Rat))).sum = 0
    exact bg8_sum_map_zero _
  have hB : ((List.replicate K 0 ++ List.replicate K 1).map
      (fun i => bg7Wit0 (bg7WitTsk i) i)).sum = 0 := hK
  have hR : ((List.replicate K 0 ++ List.replicate K 1).map
      (fun i => bg7Wit0 (bg7WitTsk i) i)).sum = 0 := hK
  have hE : ((List.replicate K 0 ++ List.replicate K 1).map
      (fun i => bg7Wit0 (bg7WitTsk i) i)).sum = 0 := hK
  unfold bg8BundleGainOfFam
  rw [hG, hT, hL, hK]
  grind
#print axioms bg8_witness_bundleGain

/-- R31, IN THE FAMILY MODEL: the loosening is a fact about
    the Bridge's own family gain, not only about the abstract
    pair model — for every K ≥ 1, on the 2K-task family, a
    measured spec of K + 1/2 passes the sum-of-maxes family
    gain 2K and fails the max-of-sums gain K. -/
theorem bg8_witness_loosens_fam (K : Nat) (hK : 1 ≤ K) :
    ∃ spec : Rat, 0 ≤ spec ∧
      spec ≤ bg8FamGainFam bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0 bg7Wit0 bg7Wit0
        bg7WitTsk (List.replicate K 0 ++ List.replicate K 1) ∧
      ¬ spec ≤ bg8BundleGainOfFam bg7WitG bg7WitT bg7WitL bg7Wit0 bg7Wit0
        bg7Wit0 bg7Wit0 bg7WitTsk (List.replicate K 0 ++ List.replicate K 1) := by
  refine ⟨(K : Rat) + 1 / 2, ?_, ?_, ?_⟩
  · have h0 : (0 : Rat) ≤ (K : Rat) := by exact_mod_cast Nat.zero_le K
    grind
  · rw [bg8_witness_famGain]
    have hK' : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
    grind
  · rw [bg8_witness_bundleGain]
    grind
#print axioms bg8_witness_loosens_fam

/-- THE TWO-BASELINE FAMILY GAIN IS THE PAIR SUM-OF-MAXES:
    with five baselines zero and two baselines non-negative,
    the family gain is the pair model's sum-of-maxes over the
    family's per-task gain pairs. -/
theorem bg8_famGain_two_eq_sumMax (gspec lspec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hG : ∀ i ∈ fam, 0 ≤ gspec (T i) i)
    (hL : ∀ i ∈ fam, 0 ≤ lspec (T i) i) :
    bg8FamGainFam gspec (fun _ => 0) lspec (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) T fam =
      bg8SumMax (fam.map (fun i => (gspec (T i) i, lspec (T i) i))) := by
  show (fam.map (fun i => bg7PerCapGain gspec (fun _ => 0) lspec
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) T i)).sum =
    ((fam.map (fun i => (gspec (T i) i, lspec (T i) i))).map
      (fun p => max p.1 p.2)).sum
  have hmap : fam.map (fun i => bg7PerCapGain gspec (fun _ => 0) lspec
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) T i)
      = fam.map (fun i => max (gspec (T i) i) (lspec (T i) i)) := by
    apply bg_map_eq_of_pointwise
    intro i hi
    show max (gspec (T i) i) (max 0 (max (lspec (T i) i)
      (max 0 (max 0 (max 0 0))))) = max (gspec (T i) i) (lspec (T i) i)
    have h1 := hG i hi
    have h2 := hL i hi
    grind
  rw [hmap, List.map_map]
  rfl
#print axioms bg8_famGain_two_eq_sumMax

/-- THE TWO-BASELINE MAX-OF-SUMS GAIN IS THE PAIR
    MAX-OF-SUMS: with five baselines zero and two baselines
    non-negative, the best baseline's total over the family is
    the pair model's max-of-sums. -/
theorem bg8_bundleGain_two_eq_maxSum (gspec lspec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hG : ∀ i ∈ fam, 0 ≤ gspec (T i) i)
    (hL : ∀ i ∈ fam, 0 ≤ lspec (T i) i) :
    bg8BundleGainOfFam gspec (fun _ => 0) lspec (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) T fam =
      bg8MaxSum (fam.map (fun i => (gspec (T i) i, lspec (T i) i))) := by
  have hGsum : 0 ≤ (fam.map (fun i => gspec (T i) i)).sum := by
    apply bg7_list_sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hG i hi
  have hLsum : 0 ≤ (fam.map (fun i => lspec (T i) i)).sum := by
    apply bg7_list_sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hL i hi
  have hT : (fam.map (fun _ => (0 : Rat))).sum = 0 := bg8_sum_map_zero fam
  have hfst : ((fam.map (fun i => (gspec (T i) i, lspec (T i) i))).map Prod.fst).sum =
      (fam.map (fun i => gspec (T i) i)).sum := by
    rw [List.map_map]
    rfl
  have hsnd : ((fam.map (fun i => (gspec (T i) i, lspec (T i) i))).map Prod.snd).sum =
      (fam.map (fun i => lspec (T i) i)).sum := by
    rw [List.map_map]
    rfl
  show max ((fam.map (fun i => gspec (T i) i)).sum)
      (max ((fam.map (fun _ => (0 : Rat))).sum)
        (max ((fam.map (fun i => lspec (T i) i)).sum)
          (max ((fam.map (fun _ => (0 : Rat))).sum)
            (max ((fam.map (fun _ => (0 : Rat))).sum)
              (max ((fam.map (fun _ => (0 : Rat))).sum)
                ((fam.map (fun _ => (0 : Rat))).sum)))))) =
    max ((fam.map (fun i => (gspec (T i) i, lspec (T i) i))).map Prod.fst).sum
      (((fam.map (fun i => (gspec (T i) i, lspec (T i) i))).map Prod.snd).sum)
  rw [hT, hfst, hsnd]
  grind
#print axioms bg8_bundleGain_two_eq_maxSum

/-- THE EXACT BOUNDARY, IN THE BRIDGE'S OWN FAMILY MODEL
    (two baselines, non-negative per-task gains): the
    sum-of-maxes family gain EQUALS the max-of-sums family
    gain if and only if one baseline dominates pointwise on
    the family. The pair-model boundary
    (`bg8_fix_boundary_iff`) transported into the family
    gain — the boundary is a fact about the Bridge's gain,
    not only about an abstract pair list. -/
theorem bg8_fix_boundary_fam (gspec lspec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hG : ∀ i ∈ fam, 0 ≤ gspec (T i) i)
    (hL : ∀ i ∈ fam, 0 ≤ lspec (T i) i) :
    bg8FamGainFam gspec (fun _ => 0) lspec (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) T fam =
      bg8BundleGainOfFam gspec (fun _ => 0) lspec (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) T fam ↔
      (∀ i ∈ fam, lspec (T i) i ≤ gspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ lspec (T i) i) := by
  rw [bg8_famGain_two_eq_sumMax gspec lspec T fam hG hL,
    bg8_bundleGain_two_eq_maxSum gspec lspec T fam hG hL,
    bg8_fix_boundary_iff]
  constructor
  · intro h
    rcases h with h | h
    · left
      intro i hi
      exact h (gspec (T i) i, lspec (T i) i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
    · right
      intro i hi
      exact h (gspec (T i) i, lspec (T i) i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro h
    rcases h with h | h
    · left
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact h i hi
    · right
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact h i hi
#print axioms bg8_fix_boundary_fam


/-! ## §9. ROUND 8 — THE N-BASELINE BOUNDARY, AND THE FAMILY TRANSPORT.

    ROUND 8 ADDENDUM (2026-12-09, proof blue). Closes the
    Round 7 open item: the 2-baseline iff (`bg8_fix_boundary_iff`)
    is proved, but the N-baseline iff (N ≥ 3) was open, and the
    3+-baseline family transport in §8 was unproved (red proved
    only the 3-baseline dominance direction, R37l). Nothing
    §0–§8 deleted or changed.

    THE N-BASELINE BOUNDARY (`bg8_fix_boundary_iffN`): for ANY
    number N ≥ 1 of baselines, sum-of-maxes equals max-of-sums
    iff ONE baseline dominates pointwise — its per-task gain is
    ≥ every other baseline's on EVERY task. The model is rows
    of per-task gains (`bg8SumMaxN` / `bg8MaxSumN` over
    `List (List Rat)`); the 2-baseline iff is the N = 2 case
    in spirit (the pair model of §8 is kept as-is; this
    section proves the general form independently).
    THE 3-BASELINE BOUNDARY (`bg8_fix_boundary_iff3`) is the
    N = 3 corollary, in the triple model, with the strict gap
    witnessed (`bg8_fix_gap3_witness`: sum 3 vs max 1 on the
    cyclic triple) — red's R37l dominance direction plus the
    reverse, which red left open.

    THE FAMILY TRANSPORT: the boundary is transported into the
    Bridge's own family model for THREE baselines
    (`bg8_fix_boundary_fam3`: three non-zero baselines, the
    other four zero) and for SEVEN baselines
    (`bg8_fix_boundary_fam7`: the full §7 family gain, as a
    7-way disjunction over which baseline dominates). The
    family model is the §7/§8 model with seven baselines; the
    engine now has NINE baselines (beam-16/20 landed in Round
    7) — the 9-baseline family model was NOT built in this
    section (it is built in §10 below,
    `bg8_fix_boundary_fam9`), and
    the keystone's identification plug for a family `fam` is
    7·|fam| equations (63 for the 9-bundle), not "seven": seven
    identification families, one equation per baseline per
    family index. That count is stated exactly wherever the
    plug is named in this section.

    THE LOOSENING SURVIVES (stated plainly, not closed): the
    §8 unbounded loosening (`bg8_fix_loosens_unbounded`) and
    the 3-baseline cyclic witness here (`bg8_fix_gap3_witness`)
    are both instances of the same fact — the pin is honest
    about UNITS (εe in sum-of-maxes units, width scaling with
    fam.length), not about strength. Nothing in this section
    presents the boundary as closing the loosening.

    hH STAYS AN EXPLICIT NAMED PREMISE everywhere in this
    section (manager's binding decision, Round 5). Nothing
    here redefines L, and nothing here closes hH. -/

/-- Row max: best baseline on one task (foldr max, 0 default;
    gains are non-negative in the application, so 0 is a safe
    floor). -/
def bg8RowMax : List Rat → Rat := fun r => r.foldr max 0

/-- Sum-of-maxes over N baselines: per-task best, then sum. -/
def bg8SumMaxN (rows : List (List Rat)) : Rat := (rows.map bg8RowMax).sum

/-- Column sum: one baseline's total over the family. -/
def bg8ColSum (rows : List (List Rat)) (j : Nat) : Rat :=
  (rows.map (fun r => r.getD j 0)).sum

/-- Max-of-sums over N baselines: best single baseline's total. -/
def bg8MaxSumN (rows : List (List Rat)) (N : Nat) : Rat :=
  ((List.range N).map (bg8ColSum rows)).foldr max 0

/-- Row max is non-negative. -/
theorem bg8_rowMax_nonneg (r : List Rat) : 0 ≤ bg8RowMax r := by
  induction r with
  | nil => simp [bg8RowMax]
  | cons a r ih =>
    show (0 : Rat) ≤ max a (bg8RowMax r)
    grind
#print axioms bg8_rowMax_nonneg

/-- Every element of a row is at most the row max. -/
theorem bg8_mem_le_rowMax {x : Rat} {r : List Rat} (h : x ∈ r) :
    x ≤ bg8RowMax r := by
  induction r with
  | nil => simp at h
  | cons a r ih =>
    rw [List.mem_cons] at h
    show x ≤ max a (bg8RowMax r)
    rcases h with rfl | h
    · grind
    · have := ih h
      grind
#print axioms bg8_mem_le_rowMax

/-- getD is at most the row max, for every index. -/
theorem bg8_getD_le_rowMax (r : List Rat) (k : Nat) :
    r.getD k 0 ≤ bg8RowMax r := by
  induction r generalizing k with
  | nil =>
    show (List.getD [] k (0 : Rat)) ≤ bg8RowMax []
    simp [bg8RowMax, List.getD]
  | cons a r ih =>
    cases k with
    | zero =>
      show a ≤ max a (bg8RowMax r)
      grind
    | succ k =>
      show (List.getD r k (0 : Rat)) ≤ max a (bg8RowMax r)
      have := ih k
      grind
#print axioms bg8_getD_le_rowMax

/-- getD is non-negative when every entry is. -/
theorem bg8_getD_nonneg {r : List Rat} (h : ∀ x ∈ r, 0 ≤ x) (k : Nat) :
    0 ≤ r.getD k 0 := by
  induction r generalizing k with
  | nil => simp [List.getD]
  | cons a r ih =>
    cases k with
    | zero =>
      show (0 : Rat) ≤ a
      exact h a (by simp)
    | succ k =>
      show (0 : Rat) ≤ List.getD r k 0
      exact ih (fun x hx => h x (by simp [hx])) k
#print axioms bg8_getD_nonneg

/-- Row max is at most c when every getD entry is at most c and 0 ≤ c. -/
theorem bg8_rowMax_le_of_getD {r : List Rat} {c : Rat}
    (h : ∀ k, r.getD k 0 ≤ c) (hc : 0 ≤ c) : bg8RowMax r ≤ c := by
  induction r with
  | nil => show (0 : Rat) ≤ c; exact hc
  | cons a r ih =>
    show max a (bg8RowMax r) ≤ c
    have ha : a ≤ c := by
      have := h 0
      simpa [List.getD] using this
    have ihr : bg8RowMax r ≤ c := by
      apply ih
      intro k
      have := h (k + 1)
      simpa [List.getD] using this
    grind
#print axioms bg8_rowMax_le_of_getD

/-- Every column sum is at most the sum-of-maxes. -/
theorem bg8_colSum_le_sumMaxN (rows : List (List Rat)) (j : Nat) :
    bg8ColSum rows j ≤ bg8SumMaxN rows := by
  induction rows with
  | nil => simp [bg8ColSum, bg8SumMaxN]
  | cons r rows ih =>
    show (r.getD j 0) + bg8ColSum rows j ≤ bg8RowMax r + bg8SumMaxN rows
    have h1 : r.getD j 0 ≤ bg8RowMax r := bg8_getD_le_rowMax r j
    grind
#print axioms bg8_colSum_le_sumMaxN

/-- foldr max of a list is at most any common upper bound (with 0 ≤ bound). -/
theorem bg8_foldr_max_le (xs : List Rat) (b : Rat)
    (h : ∀ x ∈ xs, x ≤ b) (hb : 0 ≤ b) : xs.foldr max 0 ≤ b := by
  induction xs with
  | nil => simp; exact hb
  | cons a xs ih =>
    show max a (xs.foldr max 0) ≤ b
    have ha : a ≤ b := h a (by simp)
    have ihr : xs.foldr max 0 ≤ b :=
      ih (fun x hx => h x (by simp [hx]))
    grind
#print axioms bg8_foldr_max_le

/-- A member of a list is at most its foldr max. -/
theorem bg8_mem_le_foldr_max {x : Rat} {xs : List Rat} (h : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.mem_cons] at h
    show x ≤ max a (xs.foldr max 0)
    rcases h with rfl | h
    · grind
    · have := ih h
      grind
#print axioms bg8_mem_le_foldr_max

/-- Sum-of-maxes is non-negative (row maxes are). -/
theorem bg8_sumMaxN_nonneg (rows : List (List Rat)) :
    0 ≤ bg8SumMaxN rows := by
  apply bg8_list_sum_nonneg
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact bg8_rowMax_nonneg r
#print axioms bg8_sumMaxN_nonneg

/-- Column sums are non-negative when every entry is. -/
theorem bg8_colSum_nonneg (rows : List (List Rat))
    (hnn : ∀ r ∈ rows, ∀ x ∈ r, 0 ≤ x) (j : Nat) :
    0 ≤ bg8ColSum rows j := by
  apply bg8_list_sum_nonneg
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact bg8_getD_nonneg (hnn r hr) j
#print axioms bg8_colSum_nonneg

/-- Max-of-sums never exceeds sum-of-maxes. -/
theorem bg8_maxSumN_le_sumMaxN (rows : List (List Rat)) (N : Nat) :
    bg8MaxSumN rows N ≤ bg8SumMaxN rows := by
  show ((List.range N).map (bg8ColSum rows)).foldr max 0 ≤ bg8SumMaxN rows
  apply bg8_foldr_max_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact bg8_colSum_le_sumMaxN rows j
  · exact bg8_sumMaxN_nonneg rows
#print axioms bg8_maxSumN_le_sumMaxN

/-- A non-empty list has a maximal element. -/
theorem bg8_list_max_attained (xs : List Rat) (hne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, y ≤ x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    by_cases hxs : xs = []
    · subst hxs
      refine ⟨a, by simp, ?_⟩
      intro y hy
      simp at hy
      rw [hy]
      exact Rat.le_refl
    · obtain ⟨m, hm, hmax⟩ := ih hxs
      by_cases h : a ≤ m
      · refine ⟨m, by simp [hm], ?_⟩
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact h
        · exact hmax y hy
      · refine ⟨a, by simp, ?_⟩
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Rat.le_refl
        · exact Rat.le_trans (hmax y hy) (Rat.le_of_lt (Rat.not_le.mp h))
#print axioms bg8_list_max_attained

/-- The argmax baseline exists: some j < N attains the
    max-of-sums, when N ≥ 1 and every entry is non-negative. -/
theorem bg8_maxSumN_attained (rows : List (List Rat)) (N : Nat) (hN : 1 ≤ N)
    (hnn : ∀ r ∈ rows, ∀ x ∈ r, 0 ≤ x) :
    ∃ j, j < N ∧ bg8MaxSumN rows N = bg8ColSum rows j ∧
      ∀ k, k < N → bg8ColSum rows k ≤ bg8ColSum rows j := by
  have hne : (List.range N).map (bg8ColSum rows) ≠ [] := by
    cases N with
    | zero => omega
    | succ N => simp [List.range_succ]
  obtain ⟨x, hx, hmax⟩ := bg8_list_max_attained _ hne
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hjN : j < N := List.mem_range.mp hj
  refine ⟨j, hjN, ?_, ?_⟩
  · show ((List.range N).map (bg8ColSum rows)).foldr max 0 = bg8ColSum rows j
    have hle1 : ((List.range N).map (bg8ColSum rows)).foldr max 0 ≤
        bg8ColSum rows j := by
      apply bg8_foldr_max_le
      · intro y hy
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
        exact hmax _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
      · exact bg8_colSum_nonneg rows hnn j
    have hle2 : bg8ColSum rows j ≤
        ((List.range N).map (bg8ColSum rows)).foldr max 0 :=
      bg8_mem_le_foldr_max (List.mem_map.mpr ⟨j, hj, rfl⟩)
    exact Rat.le_antisymm hle1 hle2
  · intro k hk
    exact hmax _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
#print axioms bg8_maxSumN_attained

/-- Sum-of-maxes minus a column sum is the sum of the per-task gaps. -/
theorem bg8_sumMaxN_sub_colSum (rows : List (List Rat)) (j : Nat) :
    bg8SumMaxN rows - bg8ColSum rows j =
      (rows.map (fun r => bg8RowMax r - r.getD j 0)).sum := by
  induction rows with
  | nil => show (0 : Rat) - 0 = 0; grind
  | cons r rows ih =>
    show bg8RowMax r + bg8SumMaxN rows - (r.getD j 0 + bg8ColSum rows j) =
      (bg8RowMax r - r.getD j 0) +
        (rows.map (fun r => bg8RowMax r - r.getD j 0)).sum
    rw [← ih]
    grind
#print axioms bg8_sumMaxN_sub_colSum

/-- If every row's max is attained at column j, the
    sum-of-maxes is that column's sum. -/
theorem bg8_sumMaxN_eq_colSum (j : Nat) : ∀ rows : List (List Rat),
    (∀ r ∈ rows, bg8RowMax r = r.getD j 0) → bg8SumMaxN rows = bg8ColSum rows j
  | [], _ => rfl
  | r :: rows, h => by
    show bg8RowMax r + bg8SumMaxN rows = r.getD j 0 + bg8ColSum rows j
    rw [h r (by simp),
      bg8_sumMaxN_eq_colSum j rows (fun s hs => h s (by simp [hs]))]
#print axioms bg8_sumMaxN_eq_colSum

/-- THE N-BASELINE BOUNDARY, IFF FORM: sum-of-maxes equals
    max-of-sums iff ONE baseline dominates pointwise (every
    entry of every task, at every index). -/
theorem bg8_fix_boundary_iffN (rows : List (List Rat)) (N : Nat) (hN : 1 ≤ N)
    (hnn : ∀ r ∈ rows, ∀ x ∈ r, 0 ≤ x) :
    bg8SumMaxN rows = bg8MaxSumN rows N ↔
      ∃ j, j < N ∧ ∀ r ∈ rows, ∀ k, r.getD k 0 ≤ r.getD j 0 := by
  constructor
  · intro h
    obtain ⟨j, hjN, hmax, _⟩ := bg8_maxSumN_attained rows N hN hnn
    refine ⟨j, hjN, ?_⟩
    have hdiff : (rows.map (fun r => bg8RowMax r - r.getD j 0)).sum = 0 := by
      have h2 := bg8_sumMaxN_sub_colSum rows j
      rw [h, hmax] at h2
      grind
    have hnn2 : ∀ x ∈ rows.map (fun r => bg8RowMax r - r.getD j 0), 0 ≤ x := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have := bg8_getD_le_rowMax r j
      grind
    have hall := bg8_sum_eq_zero_of_nonneg _ hnn2 hdiff
    intro r hr k
    have h0 := hall (bg8RowMax r - r.getD j 0)
      (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have hrow : bg8RowMax r = r.getD j 0 := by grind
    rw [← hrow]
    exact bg8_getD_le_rowMax r k
  · intro h
    obtain ⟨j, hjN, hdom⟩ := h
    have hrow : ∀ r ∈ rows, bg8RowMax r = r.getD j 0 := by
      intro r hr
      apply Rat.le_antisymm
      · apply bg8_rowMax_le_of_getD
        · intro k
          exact hdom r hr k
        · exact bg8_getD_nonneg (hnn r hr) j
      · exact bg8_getD_le_rowMax r j
    have hsum : bg8SumMaxN rows = bg8ColSum rows j :=
      bg8_sumMaxN_eq_colSum j rows hrow
    rw [hsum]
    obtain ⟨j', hj'N, hmax, hle⟩ := bg8_maxSumN_attained rows N hN hnn
    apply Rat.le_antisymm
    · rw [hmax]
      exact hle j hjN
    · rw [hmax]
      have h2 := bg8_colSum_le_sumMaxN rows j'
      rw [hsum] at h2
      exact h2
#print axioms bg8_fix_boundary_iffN

/-- Triple model: per-task gains of three baselines. -/
def bg8SumMax3 (gains : List (Rat × Rat × Rat)) : Rat :=
  (gains.map (fun p => max p.1 (max p.2.1 p.2.2))).sum

def bg8MaxSum3 (gains : List (Rat × Rat × Rat)) : Rat :=
  max (gains.map (fun p => p.1)).sum
    (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum)

def bg8TripleList (p : Rat × Rat × Rat) : List Rat := [p.1, p.2.1, p.2.2]

theorem bg8_rowMax_triple {p : Rat × Rat × Rat} (h : 0 ≤ p.2.2) :
    bg8RowMax (bg8TripleList p) = max p.1 (max p.2.1 p.2.2) := by
  show max p.1 (max p.2.1 (max p.2.2 0)) = max p.1 (max p.2.1 p.2.2)
  have : max p.2.2 (0 : Rat) = p.2.2 := by grind
  rw [this]
#print axioms bg8_rowMax_triple

theorem bg8_sumMaxN_triple (gains : List (Rat × Rat × Rat))
    (hnn : ∀ p ∈ gains, 0 ≤ p.2.2) :
    bg8SumMaxN (gains.map bg8TripleList) = bg8SumMax3 gains := by
  induction gains with
  | nil => rfl
  | cons p gains ih =>
    show bg8RowMax (bg8TripleList p) + bg8SumMaxN (gains.map bg8TripleList) =
      max p.1 (max p.2.1 p.2.2) + bg8SumMax3 gains
    rw [bg8_rowMax_triple (hnn p (by simp)),
      ih (fun q hq => hnn q (by simp [hq]))]
#print axioms bg8_sumMaxN_triple

theorem bg8_colSum_triple0 : ∀ gains : List (Rat × Rat × Rat),
    bg8ColSum (gains.map bg8TripleList) 0 = (gains.map (fun p => p.1)).sum
  | [] => rfl
  | p :: gains => by
    show (bg8TripleList p).getD 0 0 + bg8ColSum (gains.map bg8TripleList) 0 =
      p.1 + (gains.map (fun p => p.1)).sum
    have hg : (bg8TripleList p).getD 0 0 = p.1 := by simp [bg8TripleList, List.getD]
    rw [hg, bg8_colSum_triple0 gains]
#print axioms bg8_colSum_triple0

theorem bg8_colSum_triple1 : ∀ gains : List (Rat × Rat × Rat),
    bg8ColSum (gains.map bg8TripleList) 1 = (gains.map (fun p => p.2.1)).sum
  | [] => rfl
  | p :: gains => by
    show (bg8TripleList p).getD 1 0 + bg8ColSum (gains.map bg8TripleList) 1 =
      p.2.1 + (gains.map (fun p => p.2.1)).sum
    have hg : (bg8TripleList p).getD 1 0 = p.2.1 := by simp [bg8TripleList, List.getD]
    rw [hg, bg8_colSum_triple1 gains]
#print axioms bg8_colSum_triple1

theorem bg8_colSum_triple2 : ∀ gains : List (Rat × Rat × Rat),
    bg8ColSum (gains.map bg8TripleList) 2 = (gains.map (fun p => p.2.2)).sum
  | [] => rfl
  | p :: gains => by
    show (bg8TripleList p).getD 2 0 + bg8ColSum (gains.map bg8TripleList) 2 =
      p.2.2 + (gains.map (fun p => p.2.2)).sum
    have hg : (bg8TripleList p).getD 2 0 = p.2.2 := by simp [bg8TripleList, List.getD]
    rw [hg, bg8_colSum_triple2 gains]
#print axioms bg8_colSum_triple2

theorem bg8_maxSumN_triple (gains : List (Rat × Rat × Rat))
    (hnn : ∀ p ∈ gains, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    bg8MaxSumN (gains.map bg8TripleList) 3 = bg8MaxSum3 gains := by
  have h0 := bg8_colSum_triple0 gains
  have h1 := bg8_colSum_triple1 gains
  have h2 := bg8_colSum_triple2 gains
  show ((List.range 3).map (bg8ColSum (gains.map bg8TripleList))).foldr max 0 =
    max (gains.map (fun p => p.1)).sum
      (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum)
  have hr : (List.range 3) = [0, 1, 2] := by decide
  rw [hr]
  show max (bg8ColSum (gains.map bg8TripleList) 0)
      (max (bg8ColSum (gains.map bg8TripleList) 1)
        (max (bg8ColSum (gains.map bg8TripleList) 2) 0)) = _
  rw [h0, h1, h2]
  have hnn2 : 0 ≤ (gains.map (fun p => p.2.2)).sum := by
    apply bg8_list_sum_nonneg
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hnn p hp).2.2
  grind
#print axioms bg8_maxSumN_triple

/-- getD of a triple list at any index. -/
theorem bg8_getD_triple (p : Rat × Rat × Rat) (k : Nat) :
    (bg8TripleList p).getD k 0 =
      if k = 0 then p.1 else if k = 1 then p.2.1 else if k = 2 then p.2.2 else 0 := by
  cases k with
  | zero => simp [bg8TripleList, List.getD]
  | succ k =>
    cases k with
    | zero => simp [bg8TripleList, List.getD]
    | succ k =>
      cases k with
      | zero => simp [bg8TripleList, List.getD]
      | succ k => simp [bg8TripleList, List.getD]
#print axioms bg8_getD_triple

/-- THE 3-BASELINE BOUNDARY, IFF FORM: sum-of-maxes equals
    max-of-sums iff ONE of the three baselines dominates
    pointwise. The reverse direction is new here — red proved
    only the dominance direction (R37l). -/
theorem bg8_fix_boundary_iff3 (gains : List (Rat × Rat × Rat))
    (hnn : ∀ p ∈ gains, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    bg8SumMax3 gains = bg8MaxSum3 gains ↔
      (∀ p ∈ gains, p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1) ∨
      (∀ p ∈ gains, p.1 ≤ p.2.1 ∧ p.2.2 ≤ p.2.1) ∨
      (∀ p ∈ gains, p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2) := by
  have hrows : ∀ r ∈ gains.map bg8TripleList, ∀ x ∈ r, 0 ≤ x := by
    intro r hr x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    simp only [bg8TripleList] at hx
    rcases (List.mem_cons.mp hx) with h1 | hx
    · rw [h1]; exact (hnn p hp).1
    · rcases (List.mem_cons.mp hx) with h2 | hx
      · rw [h2]; exact (hnn p hp).2.1
      · rw [List.mem_singleton] at hx; rw [hx]; exact (hnn p hp).2.2
  rw [← bg8_sumMaxN_triple gains (fun p hp => (hnn p hp).2.2),
    ← bg8_maxSumN_triple gains hnn,
    bg8_fix_boundary_iffN _ 3 (by decide) hrows]
  constructor
  · intro h
    obtain ⟨j, hj, hdom⟩ := h
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl
    · left
      intro p hp
      have h1 := hdom (bg8TripleList p) (List.mem_map.mpr ⟨p, hp, rfl⟩) 1
      have h2 := hdom (bg8TripleList p) (List.mem_map.mpr ⟨p, hp, rfl⟩) 2
      rw [bg8_getD_triple, bg8_getD_triple] at h1 h2
      simp at h1 h2
      exact ⟨h1, h2⟩
    · right; left
      intro p hp
      have h1 := hdom (bg8TripleList p) (List.mem_map.mpr ⟨p, hp, rfl⟩) 0
      have h2 := hdom (bg8TripleList p) (List.mem_map.mpr ⟨p, hp, rfl⟩) 2
      rw [bg8_getD_triple, bg8_getD_triple] at h1 h2
      simp at h1 h2
      exact ⟨h1, h2⟩
    · right; right
      intro p hp
      have h1 := hdom (bg8TripleList p) (List.mem_map.mpr ⟨p, hp, rfl⟩) 0
      have h2 := hdom (bg8TripleList p) (List.mem_map.mpr ⟨p, hp, rfl⟩) 1
      rw [bg8_getD_triple, bg8_getD_triple] at h1 h2
      simp at h1 h2
      exact ⟨h1, h2⟩
  · intro h
    rcases h with h | h | h
    · refine ⟨0, by decide, ?_⟩
      intro r hr k
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_triple, bg8_getD_triple]
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hk1 : k = 1
        · simp [hk1]; exact (h p hp).1
        · by_cases hk2 : k = 2
          · simp [hk2]; exact (h p hp).2
          · simp [hk0, hk1, hk2]; exact (hnn p hp).1
    · refine ⟨1, by decide, ?_⟩
      intro r hr k
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_triple, bg8_getD_triple]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h p hp).1
      · by_cases hk1 : k = 1
        · simp [hk1]
        · by_cases hk2 : k = 2
          · simp [hk2]; exact (h p hp).2
          · simp [hk0, hk1, hk2]; exact (hnn p hp).2.1
    · refine ⟨2, by decide, ?_⟩
      intro r hr k
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_triple, bg8_getD_triple]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h p hp).1
      · by_cases hk1 : k = 1
        · simp [hk1]; exact (h p hp).2
        · by_cases hk2 : k = 2
          · simp [hk2]
          · simp [hk0, hk1, hk2]; exact (hnn p hp).2.2
#print axioms bg8_fix_boundary_iff3

/-- THE 3-BASELINE STRICT GAP, WITNESSED (red's `red7_sumMax3_witness`,
    re-proved here): on the cyclic triple, sum-of-maxes is 3
    while max-of-sums is 1 — no single baseline achieves what
    the audit reports. The loosening survives the restatement. -/
theorem bg8_fix_gap3_witness :
    bg8SumMax3 [(1, 0, 0), (0, 1, 0), (0, 0, 1)] = 3 ∧
    bg8MaxSum3 [(1, 0, 0), (0, 1, 0), (0, 0, 1)] = 1 := by
  constructor <;> simp [bg8SumMax3, bg8MaxSum3] <;> grind
#print axioms bg8_fix_gap3_witness


/-- A max with a zero on the left, when the first branch is
    non-negative: the zero is absorbed. (Proved here in
    abstract form because `grind` does not close the nested
    max equality on the concrete sum terms directly.) -/
theorem bg8_max_zero_left {a b : Rat} (ha : 0 ≤ a) :
    max (0 : Rat) (max a b) = max a b := by
  have h : (0 : Rat) ≤ max a b := by grind
  apply Rat.le_antisymm <;> grind
#print axioms bg8_max_zero_left

/-- THE THREE-BASELINE FAMILY GAIN IS THE TRIPLE SUM-OF-MAXES:
    with four baselines zero and three baselines non-negative,
    the family gain is the triple model's sum-of-maxes over the
    family's per-task gain triples. -/
theorem bg8_famGain_three_eq_sumMax3 (gspec lspec kspec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hG : ∀ i ∈ fam, 0 ≤ gspec (T i) i)
    (hL : ∀ i ∈ fam, 0 ≤ lspec (T i) i)
    (hK : ∀ i ∈ fam, 0 ≤ kspec (T i) i) :
    bg8FamGainFam gspec (fun _ => 0) lspec kspec (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) T fam =
      bg8SumMax3 (fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))) := by
  show (fam.map (fun i => bg7PerCapGain gspec (fun _ => 0) lspec kspec
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) T i)).sum =
    ((fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))).map
      (fun p => max p.1 (max p.2.1 p.2.2))).sum
  have hmap : fam.map (fun i => bg7PerCapGain gspec (fun _ => 0) lspec kspec
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) T i)
      = fam.map (fun i => max (gspec (T i) i)
        (max (lspec (T i) i) (kspec (T i) i))) := by
    apply bg_map_eq_of_pointwise
    intro i hi
    show max (gspec (T i) i) (max 0 (max (lspec (T i) i)
      (max (kspec (T i) i) (max 0 (max 0 0))))) =
      max (gspec (T i) i) (max (lspec (T i) i) (kspec (T i) i))
    have h1 := hG i hi
    have h2 := hL i hi
    have h3 := hK i hi
    grind
  rw [hmap, List.map_map]
  rfl
#print axioms bg8_famGain_three_eq_sumMax3

/-- THE THREE-BASELINE MAX-OF-SUMS GAIN IS THE TRIPLE
    MAX-OF-SUMS: with four baselines zero and three baselines
    non-negative, the best baseline's total over the family is
    the triple model's max-of-sums. -/
theorem bg8_bundleGain_three_eq_maxSum3 (gspec lspec kspec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hG : ∀ i ∈ fam, 0 ≤ gspec (T i) i)
    (hL : ∀ i ∈ fam, 0 ≤ lspec (T i) i)
    (hK : ∀ i ∈ fam, 0 ≤ kspec (T i) i) :
    bg8BundleGainOfFam gspec (fun _ => 0) lspec kspec (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) T fam =
      bg8MaxSum3 (fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))) := by
  have hGsum : 0 ≤ (fam.map (fun i => gspec (T i) i)).sum := by
    apply bg7_list_sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hG i hi
  have hLsum : 0 ≤ (fam.map (fun i => lspec (T i) i)).sum := by
    apply bg7_list_sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hL i hi
  have hKsum : 0 ≤ (fam.map (fun i => kspec (T i) i)).sum := by
    apply bg7_list_sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hK i hi
  have hT : (fam.map (fun _ => (0 : Rat))).sum = 0 := bg8_sum_map_zero fam
  have hfst : ((fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))).map (fun p => p.1)).sum =
      (fam.map (fun i => gspec (T i) i)).sum := by
    rw [List.map_map]
    rfl
  have hsnd1 : ((fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))).map (fun p => p.2.1)).sum =
      (fam.map (fun i => lspec (T i) i)).sum := by
    rw [List.map_map]
    rfl
  have hsnd2 : ((fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))).map (fun p => p.2.2)).sum =
      (fam.map (fun i => kspec (T i) i)).sum := by
    rw [List.map_map]
    rfl
  show max ((fam.map (fun i => gspec (T i) i)).sum)
      (max ((fam.map (fun _ => (0 : Rat))).sum)
        (max ((fam.map (fun i => lspec (T i) i)).sum)
          (max ((fam.map (fun i => kspec (T i) i)).sum)
            (max ((fam.map (fun _ => (0 : Rat))).sum)
              (max ((fam.map (fun _ => (0 : Rat))).sum)
                ((fam.map (fun _ => (0 : Rat))).sum)))))) =
    max ((fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))).map (fun p => p.1)).sum
      (max ((fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))).map (fun p => p.2.1)).sum
        ((fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i))).map (fun p => p.2.2)).sum)
  rw [hT, hfst, hsnd1, hsnd2]
  have e0 : max (0 : Rat) (max (0 : Rat) (0 : Rat)) = 0 := by grind
  have e1 : max ((fam.map (fun i => kspec (T i) i)).sum) (0 : Rat) =
      (fam.map (fun i => kspec (T i) i)).sum := by grind
  have e2 : max (0 : Rat) (max ((fam.map (fun i => lspec (T i) i)).sum)
      ((fam.map (fun i => kspec (T i) i)).sum)) =
      max ((fam.map (fun i => lspec (T i) i)).sum)
        ((fam.map (fun i => kspec (T i) i)).sum) :=
    bg8_max_zero_left hLsum
  rw [e0, e1, e2]
#print axioms bg8_bundleGain_three_eq_maxSum3

/-- THE EXACT BOUNDARY, IN THE BRIDGE'S OWN FAMILY MODEL
    (three baselines, non-negative per-task gains): the
    sum-of-maxes family gain EQUALS the max-of-sums family
    gain if and only if one of the three baselines dominates
    pointwise on the family. The triple-model boundary
    (`bg8_fix_boundary_iff3`) transported into the family
    gain. -/
theorem bg8_fix_boundary_fam3 (gspec lspec kspec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hG : ∀ i ∈ fam, 0 ≤ gspec (T i) i)
    (hL : ∀ i ∈ fam, 0 ≤ lspec (T i) i)
    (hK : ∀ i ∈ fam, 0 ≤ kspec (T i) i) :
    bg8FamGainFam gspec (fun _ => 0) lspec kspec (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) T fam =
      bg8BundleGainOfFam gspec (fun _ => 0) lspec kspec (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) T fam ↔
      (∀ i ∈ fam, lspec (T i) i ≤ gspec (T i) i ∧ kspec (T i) i ≤ gspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ lspec (T i) i ∧ kspec (T i) i ≤ lspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ kspec (T i) i ∧ lspec (T i) i ≤ kspec (T i) i) := by
  have hnn : ∀ p ∈ fam.map (fun i => (gspec (T i) i, lspec (T i) i, kspec (T i) i)),
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact ⟨hG i hi, hL i hi, hK i hi⟩
  rw [bg8_famGain_three_eq_sumMax3 gspec lspec kspec T fam hG hL hK,
    bg8_bundleGain_three_eq_maxSum3 gspec lspec kspec T fam hG hL hK,
    bg8_fix_boundary_iff3 _ hnn]
  constructor
  · intro h
    rcases h with h | h | h
    · left
      intro i hi
      exact h (gspec (T i) i, lspec (T i) i, kspec (T i) i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩)
    · right; left
      intro i hi
      exact h (gspec (T i) i, lspec (T i) i, kspec (T i) i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩)
    · right; right
      intro i hi
      exact h (gspec (T i) i, lspec (T i) i, kspec (T i) i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro h
    rcases h with h | h | h
    · left
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact h i hi
    · right; left
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact h i hi
    · right; right
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact h i hi
#print axioms bg8_fix_boundary_fam3

/-- The seven-baseline row: one task's per-baseline gains, in
    baseline order (greedy, template, local, lookahead, beam-8,
    repair, exhaustive). -/
def bg8SevenRow (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (i : Nat) : List Rat :=
  [gspec (T i) i, tspec i, lspec (T i) i, kspec (T i) i, bspec (T i) i,
   rspec (T i) i, espec (T i) i]

/-- The row max of a seven-baseline row IS the per-task gain. -/
theorem bg8_rowMax_seven (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (i : Nat) (hE : 0 ≤ espec (T i) i) :
    bg8RowMax (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i) =
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i := by
  show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i)
      (max (kspec (T i) i) (max (bspec (T i) i)
        (max (rspec (T i) i) (max (espec (T i) i) 0)))))) =
    max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i)
      (max (bspec (T i) i) (max (rspec (T i) i) (espec (T i) i))))))
  have : max (espec (T i) i) (0 : Rat) = espec (T i) i := by grind
  rw [this]
#print axioms bg8_rowMax_seven

/-- THE SEVEN-BASELINE FAMILY GAIN IS THE N-MODEL
    SUM-OF-MAXES: the family gain over any family is the
    sum-of-maxes of the seven-baseline rows. -/
theorem bg8_famGain_eq_sumMaxN7 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hE : ∀ i ∈ fam, 0 ≤ espec (T i) i) :
    bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam =
      bg8SumMaxN (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) := by
  show (fam.map (fun i =>
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum =
    ((fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)).map
      bg8RowMax).sum
  have hmap : fam.map (fun i =>
      bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)
      = fam.map (fun i => bg8RowMax
        (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)) := by
    apply bg_map_eq_of_pointwise
    intro i hi
    exact (bg8_rowMax_seven gspec tspec lspec kspec bspec rspec espec T i
      (hE i hi)).symm
  rw [hmap, List.map_map]
  rfl
#print axioms bg8_famGain_eq_sumMaxN7

/-- getD of a seven-baseline row at any index. -/
theorem bg8_getD_seven (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (i k : Nat) :
    (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i).getD k 0 =
      if k = 0 then gspec (T i) i else if k = 1 then tspec i
      else if k = 2 then lspec (T i) i else if k = 3 then kspec (T i) i
      else if k = 4 then bspec (T i) i else if k = 5 then rspec (T i) i
      else if k = 6 then espec (T i) i else 0 := by
  cases k with
  | zero => simp [bg8SevenRow, List.getD]
  | succ k =>
    cases k with
    | zero => simp [bg8SevenRow, List.getD]
    | succ k =>
      cases k with
      | zero => simp [bg8SevenRow, List.getD]
      | succ k =>
        cases k with
        | zero => simp [bg8SevenRow, List.getD]
        | succ k =>
          cases k with
          | zero => simp [bg8SevenRow, List.getD]
          | succ k =>
            cases k with
            | zero => simp [bg8SevenRow, List.getD]
            | succ k =>
              cases k with
              | zero => simp [bg8SevenRow, List.getD]
              | succ k => simp [bg8SevenRow, List.getD]
#print axioms bg8_getD_seven

/-- Column sums of seven-baseline rows, one per baseline. -/
theorem bg8_colSum_seven (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) :
    bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 0 =
      (fam.map (fun i => gspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 1 =
      (fam.map tspec).sum ∧
    bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 2 =
      (fam.map (fun i => lspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 3 =
      (fam.map (fun i => kspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 4 =
      (fam.map (fun i => bspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 5 =
      (fam.map (fun i => rspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 6 =
      (fam.map (fun i => espec (T i) i)).sum := by
  have key : ∀ (j : Nat) (f : Nat → Rat),
      (∀ i, (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i).getD j 0 = f i) →
      bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) j =
        (fam.map f).sum := by
    intro j f hf
    show ((fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)).map
      (fun r => r.getD j 0)).sum = (fam.map f).sum
    rw [List.map_map]
    have hmap : fam.map ((fun r => r.getD j 0) ∘
        bg8SevenRow gspec tspec lspec kspec bspec rspec espec T) =
        fam.map f := by
      apply bg_map_eq_of_pointwise
      intro i _
      exact hf i
    rw [hmap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply key 0
    intro i
    rw [bg8_getD_seven]
    simp
  · apply key 1
    intro i
    rw [bg8_getD_seven]
    simp
  · apply key 2
    intro i
    rw [bg8_getD_seven]
    simp
  · apply key 3
    intro i
    rw [bg8_getD_seven]
    simp
  · apply key 4
    intro i
    rw [bg8_getD_seven]
    simp
  · apply key 5
    intro i
    rw [bg8_getD_seven]
    simp
  · apply key 6
    intro i
    rw [bg8_getD_seven]
    simp
#print axioms bg8_colSum_seven

/-- THE SEVEN-BASELINE MAX-OF-SUMS GAIN IS THE N-MODEL
    MAX-OF-SUMS: the best baseline's total over the family is
    the max-of-sums of the seven-baseline rows at N = 7. -/
theorem bg8_maxSumN_seven (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hE : ∀ i ∈ fam, 0 ≤ espec (T i) i) :
    bg8MaxSumN (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 7 =
      bg8BundleGainOfFam gspec tspec lspec kspec bspec rspec espec T fam := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ :=
    bg8_colSum_seven gspec tspec lspec kspec bspec rspec espec T fam
  have hEsum : 0 ≤ (fam.map (fun i => espec (T i) i)).sum := by
    apply bg7_list_sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hE i hi
  show ((List.range 7).map (bg8ColSum
      (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)))).foldr max 0 =
    max ((fam.map (fun i => gspec (T i) i)).sum)
      (max ((fam.map tspec).sum)
        (max ((fam.map (fun i => lspec (T i) i)).sum)
          (max ((fam.map (fun i => kspec (T i) i)).sum)
            (max ((fam.map (fun i => bspec (T i) i)).sum)
              (max ((fam.map (fun i => rspec (T i) i)).sum)
                ((fam.map (fun i => espec (T i) i)).sum))))))
  have hr : (List.range 7) = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [hr]
  show max (bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 0)
      (max (bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 1)
        (max (bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 2)
          (max (bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 3)
            (max (bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 4)
              (max (bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 5)
                (max (bg8ColSum (fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T)) 6) 0)))))) = _
  rw [h0, h1, h2, h3, h4, h5, h6]
  have e1 : max ((fam.map (fun i => espec (T i) i)).sum) (0 : Rat) =
      (fam.map (fun i => espec (T i) i)).sum := by grind
  rw [e1]
#print axioms bg8_maxSumN_seven


/-- THE EXACT BOUNDARY, IN THE BRIDGE'S OWN FAMILY MODEL
    (seven baselines, non-negative per-task gains): the
    sum-of-maxes family gain EQUALS the max-of-sums family
    gain if and only if ONE of the seven baselines dominates
    pointwise on the family. The N-model boundary
    (`bg8_fix_boundary_iffN` at N = 7) transported into the
    full §7 family gain — the 3+-baseline transport, in its
    seven-baseline form. -/
theorem bg8_fix_boundary_fam7 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hG : ∀ i ∈ fam, 0 ≤ gspec (T i) i)
    (hT : ∀ i ∈ fam, 0 ≤ tspec i)
    (hL : ∀ i ∈ fam, 0 ≤ lspec (T i) i)
    (hK : ∀ i ∈ fam, 0 ≤ kspec (T i) i)
    (hB : ∀ i ∈ fam, 0 ≤ bspec (T i) i)
    (hR : ∀ i ∈ fam, 0 ≤ rspec (T i) i)
    (hE : ∀ i ∈ fam, 0 ≤ espec (T i) i) :
    bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam =
      bg8BundleGainOfFam gspec tspec lspec kspec bspec rspec espec T fam ↔
      (∀ i ∈ fam, tspec i ≤ gspec (T i) i ∧ lspec (T i) i ≤ gspec (T i) i ∧
        kspec (T i) i ≤ gspec (T i) i ∧ bspec (T i) i ≤ gspec (T i) i ∧
        rspec (T i) i ≤ gspec (T i) i ∧ espec (T i) i ≤ gspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ tspec i ∧ lspec (T i) i ≤ tspec i ∧
        kspec (T i) i ≤ tspec i ∧ bspec (T i) i ≤ tspec i ∧
        rspec (T i) i ≤ tspec i ∧ espec (T i) i ≤ tspec i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ lspec (T i) i ∧ tspec i ≤ lspec (T i) i ∧
        kspec (T i) i ≤ lspec (T i) i ∧ bspec (T i) i ≤ lspec (T i) i ∧
        rspec (T i) i ≤ lspec (T i) i ∧ espec (T i) i ≤ lspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ kspec (T i) i ∧ tspec i ≤ kspec (T i) i ∧
        lspec (T i) i ≤ kspec (T i) i ∧ bspec (T i) i ≤ kspec (T i) i ∧
        rspec (T i) i ≤ kspec (T i) i ∧ espec (T i) i ≤ kspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ bspec (T i) i ∧ tspec i ≤ bspec (T i) i ∧
        lspec (T i) i ≤ bspec (T i) i ∧ kspec (T i) i ≤ bspec (T i) i ∧
        rspec (T i) i ≤ bspec (T i) i ∧ espec (T i) i ≤ bspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ rspec (T i) i ∧ tspec i ≤ rspec (T i) i ∧
        lspec (T i) i ≤ rspec (T i) i ∧ kspec (T i) i ≤ rspec (T i) i ∧
        bspec (T i) i ≤ rspec (T i) i ∧ espec (T i) i ≤ rspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ espec (T i) i ∧ tspec i ≤ espec (T i) i ∧
        lspec (T i) i ≤ espec (T i) i ∧ kspec (T i) i ≤ espec (T i) i ∧
        bspec (T i) i ≤ espec (T i) i ∧ rspec (T i) i ≤ espec (T i) i) := by
  have hrows : ∀ r ∈ fam.map (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T),
      ∀ x ∈ r, 0 ≤ x := by
    intro r hr x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    simp only [bg8SevenRow] at hx
    rcases (List.mem_cons.mp hx) with h1 | hx
    · rw [h1]; exact hG i hi
    · rcases (List.mem_cons.mp hx) with h2 | hx
      · rw [h2]; exact hT i hi
      · rcases (List.mem_cons.mp hx) with h3 | hx
        · rw [h3]; exact hL i hi
        · rcases (List.mem_cons.mp hx) with h4 | hx
          · rw [h4]; exact hK i hi
          · rcases (List.mem_cons.mp hx) with h5 | hx
            · rw [h5]; exact hB i hi
            · rcases (List.mem_cons.mp hx) with h6 | hx
              · rw [h6]; exact hR i hi
              · rw [List.mem_singleton] at hx; rw [hx]; exact hE i hi
  rw [bg8_famGain_eq_sumMaxN7 gspec tspec lspec kspec bspec rspec espec T fam hE,
    ← bg8_maxSumN_seven gspec tspec lspec kspec bspec rspec espec T fam hE,
    bg8_fix_boundary_iffN _ 7 (by decide) hrows]
  constructor
  · intro h
    obtain ⟨j, hj, hdom⟩ := h
    have hj7 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hj7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left
      intro i hi
      have h1 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      rw [bg8_getD_seven, bg8_getD_seven] at h1 h2 h3 h4 h5 h6
      simp at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · right; left
      intro i hi
      have h0 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h2 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      rw [bg8_getD_seven, bg8_getD_seven] at h0 h2 h3 h4 h5 h6
      simp at h0 h2 h3 h4 h5 h6
      exact ⟨h0, h2, h3, h4, h5, h6⟩
    · right; right; left
      intro i hi
      have h0 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h3 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      rw [bg8_getD_seven, bg8_getD_seven] at h0 h1 h3 h4 h5 h6
      simp at h0 h1 h3 h4 h5 h6
      exact ⟨h0, h1, h3, h4, h5, h6⟩
    · right; right; right; left
      intro i hi
      have h0 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h4 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      rw [bg8_getD_seven, bg8_getD_seven] at h0 h1 h2 h4 h5 h6
      simp at h0 h1 h2 h4 h5 h6
      exact ⟨h0, h1, h2, h4, h5, h6⟩
    · right; right; right; right; left
      intro i hi
      have h0 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h5 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      rw [bg8_getD_seven, bg8_getD_seven] at h0 h1 h2 h3 h5 h6
      simp at h0 h1 h2 h3 h5 h6
      exact ⟨h0, h1, h2, h3, h5, h6⟩
    · right; right; right; right; right; left
      intro i hi
      have h0 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h6 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      rw [bg8_getD_seven, bg8_getD_seven] at h0 h1 h2 h3 h4 h6
      simp at h0 h1 h2 h3 h4 h6
      exact ⟨h0, h1, h2, h3, h4, h6⟩
    · right; right; right; right; right; right
      intro i hi
      have h0 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg8SevenRow gspec tspec lspec kspec bspec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      rw [bg8_getD_seven, bg8_getD_seven] at h0 h1 h2 h3 h4 h5
      simp at h0 h1 h2 h3 h4 h5
      exact ⟨h0, h1, h2, h3, h4, h5⟩
  · intro h
    rcases h with h | h | h | h | h | h | h
    · refine ⟨0, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_seven, bg8_getD_seven]
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).1
        · by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.1
          · by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.1
            · by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.1
              · by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                · by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2
                  · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6]; exact hG i hi
    · refine ⟨1, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_seven, bg8_getD_seven]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      · by_cases hk1 : k = 1
        · simp [hk1]
        · by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.1
          · by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.1
            · by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.1
              · by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                · by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2
                  · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6]; exact hT i hi
    · refine ⟨2, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_seven, bg8_getD_seven]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      · by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        · by_cases hk2 : k = 2
          · simp [hk2]
          · by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.1
            · by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.1
              · by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                · by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2
                  · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6]; exact hL i hi
    · refine ⟨3, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_seven, bg8_getD_seven]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      · by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        · by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          · by_cases hk3 : k = 3
            · simp [hk3]
            · by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.1
              · by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                · by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2
                  · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6]; exact hK i hi
    · refine ⟨4, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_seven, bg8_getD_seven]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      · by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        · by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          · by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.2.1
            · by_cases hk4 : k = 4
              · simp [hk4]
              · by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                · by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2
                  · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6]; exact hB i hi
    · refine ⟨5, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_seven, bg8_getD_seven]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      · by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        · by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          · by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.2.1
            · by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.2.1
              · by_cases hk5 : k = 5
                · simp [hk5]
                · by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2
                  · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6]; exact hR i hi
    · refine ⟨6, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg8_getD_seven, bg8_getD_seven]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      · by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        · by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          · by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.2.1
            · by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.2.1
              · by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.2
                · by_cases hk6 : k = 6
                  · simp [hk6]
                  · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6]; exact hE i hi
#print axioms bg8_fix_boundary_fam7


/-! ## §10. THE NINE-BASELINE FAMILY MODEL (fam9) — THE ENGINE PLUG.

    §9 built the boundary transport for three and seven
    baselines and stated plainly that the 9-baseline family
    model was NOT built, while the engine has NINE baselines
    (`engine/shortcut_audit.py:296-306`, `BASELINE_NAMES`:
    greedy, template, local_search, lookahead, beam8, beam16,
    beam20, beam_repair, exhaustive). This section closes that
    gap. Nothing §0–§9 is deleted or changed, except the §9
    prose sentence recording fam9 as unbuilt, corrected to
    point here.

    WHAT IS BUILT. The nine-baseline family model
    (`bg9PerCapGain` / `bg9FamGainFam` / `bg9BundleGainOfFam`,
    baselines in engine order), the engine-gain formula at
    nine counts (`bgEngGain_nine`), the per-task and family
    identification identities (`bg9_percap_eq_engGain`,
    `bg9_famGain_eq_engine_sum_fam` — nine identifications,
    one per baseline per family index, ASSUMED as named
    premises exactly as in §7/§8, never proved), the row
    transport (`bg9_famGain_eq_sumMaxN9`, `bg9_maxSumN_nine`),
    and the exact boundary in the family model
    (`bg8_fix_boundary_fam9`: `bg8_fix_boundary_iffN` at
    N = 9 transported into the nine-baseline family gain, a
    9-way disjunction over which baseline dominates, mirroring
    `bg8_fix_boundary_fam7`).

    THE PLUG, STATED EXACTLY. The identification plug for a
    family `fam` is nine identification families, one equation
    per baseline per family index: 9·|fam| equations
    (`bg9_plug_count_fam`), which is 81 for the 9-bundle
    (`bg9_plug_count_bundle`), not 63. The count is tied to
    the named baseline list (`bg9BaselineNames`, length 9 by
    `bg9_baseline_names_length`), not asserted in prose alone.
    That the two new baselines are genuinely part of the plug
    is proved, not assumed: a single failed beam16
    identification already breaks the family-gain equality
    (`bg9_identification_load_bearing_new`), and the
    seven-baseline gain differs from the nine-baseline gain
    on concrete witnesses where beam16 or beam20 alone
    captures the task (`bg9_fam7_gain_ne_fam9_gain`), so fam7
    genuinely cannot serve as the engine plug. The
    seven-baseline model under-measures, never over-measures
    (`bg9_famGain_ge_fam7`).

    THE NONNEG HYPOTHESES, DETERMINED HONESTLY. The project
    record says fam7's seven nonneg hypotheses are
    load-bearing while fam3's are artifacts. That is true of
    the TRANSPORT ROUTE and false of the family statement,
    and fam9 separates the two. (i) The route through
    `bg8_fix_boundary_iffN` needs nonnegativity: the N-model
    floors row maxes and column maxes at 0, and at N = 9 the
    hnn-free iff is FALSE even on full-length rows
    (`bg9_iffN_needs_nonneg`: two all-negative 9-rows,
    sum-of-maxes = max-of-sums = 0, no column dominates).
    So `bg8_fix_boundary_fam9`, proved by that transport,
    carries nine nonneg hypotheses, mirroring fam7.
    (ii) The family statement itself has no 0-floor —
    `bg9PerCapGain` and `bg9BundleGainOfFam` are pure max
    chains — and needs NO nonneg hypothesis at all:
    `bg8_fix_boundary_fam9_no_nonneg` proves the same iff
    with all nine dropped. The nine hypotheses are therefore
    artifacts of the iffN route, not load-bearing for fam9;
    the presumption that fam9 needs nine load-bearing nonneg
    hypotheses is REFUTED by that theorem. The same holds
    retroactively for fam7 (`bg8_fix_boundary_fam7_no_nonneg`,
    by duplicating the exhaustive spec into the beam16/beam20
    slots): fam7's seven hypotheses are likewise artifacts
    of the route, and the record's "load-bearing" phrasing
    is correct only about `bg8_fix_boundary_iffN` itself.
    In the application the specs are rules shares in [0,1],
    so nonnegativity holds anyway; the point is which
    theorem needs it, stated exactly.

    hH STAYS AN EXPLICIT NAMED PREMISE in the keystone
    theorems that use it (§7/§8, untouched). Nothing in this
    section redefines L, closes hH, or presents the boundary
    as closing the sum-of-maxes loosening: the boundary says
    exactly when the two aggregations agree (one baseline
    dominates pointwise), and the strict gap when none does
    is already witnessed in §8/§9. -/

/-- The engine's nine baselines, in engine order
    (`engine/shortcut_audit.py:296-306`, `BASELINE_NAMES`). -/
def bg9BaselineNames : List String :=
  ["greedy", "template", "local_search", "lookahead", "beam8",
   "beam16", "beam20", "beam_repair", "exhaustive"]

/-- There are nine named baselines. -/
theorem bg9_baseline_names_length : bg9BaselineNames.length = 9 := by
  decide
#print axioms bg9_baseline_names_length

/-- The identification plug count for a family: one equation
    per named baseline per family index. -/
def bg9PlugCount (fam : List Nat) : Nat :=
  bg9BaselineNames.length * fam.length

/-- THE PLUG COUNT, ANY FAMILY: 9·|fam| identification
    equations — nine identification families, one per
    baseline, one equation per family index. -/
theorem bg9_plug_count_fam (fam : List Nat) :
    bg9PlugCount fam = 9 * fam.length := by
  unfold bg9PlugCount
  rw [bg9_baseline_names_length]
#print axioms bg9_plug_count_fam

/-- THE PLUG VALUE FOR THE 9-BUNDLE: 81 identification
    equations (9 baselines × 9 capability-tasks). This is
    the plug for the actual nine-baseline engine; the
    seven-baseline plug was 63 and does not cover beam16 or
    beam20. -/
theorem bg9_plug_count_bundle : bg9PlugCount bgBundle = 81 := by
  decide
#print axioms bg9_plug_count_bundle

/-- THE PER-TASK GAIN, NINE BASELINES: on one capability-task,
    the best of the nine baselines' specs, in engine order
    (greedy, template, local_search, lookahead, beam8,
    beam16, beam20, beam_repair, exhaustive) — the max over
    the engine's full baseline class. No 0-floor: a pure max
    chain, like `bg7PerCapGain`. -/
def bg9PerCapGain (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (i : Nat) : Rat :=
  max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i)
    (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i)
      (max (b20spec (T i) i) (max (rspec (T i) i) (espec (T i) i))))))))

/-- THE FAMILY GAIN, NINE BASELINES, ARBITRARY FAMILY —
    SUM-OF-MAXES: the sum over the given family of the
    per-task nine-baseline gain. The engine's
    `audit_gain_total` over whatever family the run issued,
    with the engine's full nine-baseline class. -/
def bg9FamGainFam (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) : Rat :=
  (fam.map (fun i =>
    bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec
      T i)).sum

/-- THE MAX-OF-SUMS GAIN, NINE BASELINES, ARBITRARY FAMILY:
    the best single baseline's total over the given family.
    Kept ONLY as the object the aggregation mismatch is
    measured against — the engine never computes it. No
    0-floor, like `bg8BundleGainOfFam`. -/
def bg9BundleGainOfFam (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) : Rat :=
  max ((fam.map (fun i => gspec (T i) i)).sum)
    (max ((fam.map tspec).sum)
      (max ((fam.map (fun i => lspec (T i) i)).sum)
        (max ((fam.map (fun i => kspec (T i) i)).sum)
          (max ((fam.map (fun i => b8spec (T i) i)).sum)
            (max ((fam.map (fun i => b16spec (T i) i)).sum)
              (max ((fam.map (fun i => b20spec (T i) i)).sum)
                (max ((fam.map (fun i => rspec (T i) i)).sum)
                  ((fam.map (fun i => espec (T i) i)).sum))))))))

/-- NINE BASELINES: the engine gain over the nine baseline
    counts is exactly the engine's coded formula
    `max(g, t, l, k, b8, b16, b20, r, e) / n`
    (`engine/shortcut_audit.py: audit_task`, max over
    `BASELINE_NAMES`, nine baselines). -/
theorem bgEngGain_nine (g t l k b8 b16 b20 r e n : Nat) :
    bgEngGain [g, t, l, k, b8, b16, b20, r, e] n =
      (if n = 0 then (0 : Rat) else
        ((max g (max t (max l (max k (max b8 (max b16
          (max b20 (max r e))))))) : Nat) : Rat) / (n : Rat)) := by
  have hmax : bgListMaxNat [g, t, l, k, b8, b16, b20, r, e] =
      max g (max t (max l (max k (max b8 (max b16 (max b20 (max r e))))))) := by
    show max g (max t (max l (max k (max b8 (max b16
        (max b20 (max r (max e 0)))))))) = _
    grind
  unfold bgEngGain
  rw [hmax]
#print axioms bgEngGain_nine


/-- PER-CAPABILITY IDENTITY, NINE BASELINES: under the nine
    identification premises (hG/hT/hL/hK/hB8/hB16/hB20/hR/hE
    — ASSUMED, as in §7), the per-task nine-baseline gain
    EQUALS the engine's per-task gain over the nine baseline
    counts. -/
theorem bg9_percap_eq_engGain (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk b8k b16k b20k rk ek nk : Nat → Nat) (i : Nat)
    (hG : gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : tspec i = bgSpecOf (tk i) (nk i))
    (hL : lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB8 : b8spec (T i) i = bgSpecOf (b8k i) (nk i))
    (hB16 : b16spec (T i) i = bgSpecOf (b16k i) (nk i))
    (hB20 : b20spec (T i) i = bgSpecOf (b20k i) (nk i))
    (hR : rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : espec (T i) i = bgSpecOf (ek i) (nk i)) :
    bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
      bgEngGain [gk i, tk i, lk i, kk i, b8k i, b16k i, b20k i, rk i, ek i]
        (nk i) := by
  show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) =
    bgEngGain [gk i, tk i, lk i, kk i, b8k i, b16k i, b20k i, rk i, ek i] (nk i)
  rw [hG, hT, hL, hK, hB8, hB16, hB20, hR, hE]
  by_cases hn : nk i = 0
  · simp [hn, bgSpecOf_of_zero, bgEngGain_of_zero] <;> grind
  · have hspec : ∀ k : Nat, bgSpecOf k (nk i) = (k : Rat) / (nk i : Rat) :=
      fun k => bgSpecOf_of_ne_zero hn
    simp only [hspec]
    rw [bgEngGain_of_ne_zero hn]
    have hmax : bgListMaxNat [gk i, tk i, lk i, kk i, b8k i, b16k i, b20k i,
        rk i, ek i] =
        max (gk i) (max (tk i) (max (lk i) (max (kk i) (max (b8k i)
          (max (b16k i) (max (b20k i) (max (rk i) (ek i)))))))) := by
      show max (gk i) (max (tk i) (max (lk i) (max (kk i) (max (b8k i)
          (max (b16k i) (max (b20k i) (max (rk i) (max (ek i) 0)))))))) = _
      grind
    rw [hmax]
    have hnR : (0 : Rat) < (nk i : Rat) := by
      have hpos : 0 < nk i := Nat.pos_of_ne_zero hn
      exact_mod_cast hpos
    simp only [bg7_max_div hnR, bg7_cast_max]
#print axioms bg9_percap_eq_engGain


/-- FAMILY-GAIN EQUALITY, NINE BASELINES, ARBITRARY FAMILY:
    under the nine identifications (one per baseline, per
    family index — 9·|fam| equations, ASSUMED), the
    nine-baseline sum-of-maxes family gain IS the engine's
    family gain, the SUM over the family of the per-task
    nine-baseline engine gains. This is the theorem that
    makes the Bridge plug into the actual nine-baseline
    engine's held-out checker on any family it runs. -/
theorem bg9_famGain_eq_engine_sum_fam (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (gk tk lk kk b8k b16k b20k rk ek nk : Nat → Nat)
    (fam : List Nat)
    (hG : ∀ i ∈ fam, gspec (T i) i = bgSpecOf (gk i) (nk i))
    (hT : ∀ i ∈ fam, tspec i = bgSpecOf (tk i) (nk i))
    (hL : ∀ i ∈ fam, lspec (T i) i = bgSpecOf (lk i) (nk i))
    (hK : ∀ i ∈ fam, kspec (T i) i = bgSpecOf (kk i) (nk i))
    (hB8 : ∀ i ∈ fam, b8spec (T i) i = bgSpecOf (b8k i) (nk i))
    (hB16 : ∀ i ∈ fam, b16spec (T i) i = bgSpecOf (b16k i) (nk i))
    (hB20 : ∀ i ∈ fam, b20spec (T i) i = bgSpecOf (b20k i) (nk i))
    (hR : ∀ i ∈ fam, rspec (T i) i = bgSpecOf (rk i) (nk i))
    (hE : ∀ i ∈ fam, espec (T i) i = bgSpecOf (ek i) (nk i)) :
    bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
      (fam.map (fun i =>
        bgEngGain [gk i, tk i, lk i, kk i, b8k i, b16k i, b20k i, rk i, ek i]
          (nk i))).sum := by
  show (fam.map (fun i =>
      bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
    (fam.map (fun i =>
      bgEngGain [gk i, tk i, lk i, kk i, b8k i, b16k i, b20k i, rk i, ek i]
        (nk i))).sum
  rw [bg_map_eq_of_pointwise _ _ _
    (fun i hi => bg9_percap_eq_engGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T gk tk lk kk b8k b16k b20k rk ek nk i
      (hG i hi) (hT i hi) (hL i hi) (hK i hi) (hB8 i hi) (hB16 i hi) (hB20 i hi) (hR i hi) (hE i hi))]
#print axioms bg9_famGain_eq_engine_sum_fam

/-- The nine-baseline row: one task's per-baseline gains, in
    engine order (greedy, template, local_search, lookahead,
    beam8, beam16, beam20, beam_repair, exhaustive). -/
def bg9NineRow (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (i : Nat) : List Rat :=
  [gspec (T i) i, tspec i, lspec (T i) i, kspec (T i) i, b8spec (T i) i,
   b16spec (T i) i, b20spec (T i) i, rspec (T i) i, espec (T i) i]

/-- The row max of a nine-baseline row IS the per-task gain,
    when the exhaustive spec is non-negative (the row max's
    0-floor is absorbed exactly then). -/
theorem bg9_rowMax_nine (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (i : Nat) (hE : 0 ≤ espec (T i) i) :
    bg8RowMax (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i) =
      bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i := by
  show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((max (espec (T i) i) 0))))))))) =
    max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
  have : max (espec (T i) i) (0 : Rat) = espec (T i) i := by grind
  rw [this]
#print axioms bg9_rowMax_nine

/-- THE NINE-BASELINE FAMILY GAIN IS THE N-MODEL
    SUM-OF-MAXES: the family gain over any family is the
    sum-of-maxes of the nine-baseline rows. -/
theorem bg9_famGain_eq_sumMaxN9 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hE : ∀ i ∈ fam, 0 ≤ espec (T i) i) :
    bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
      bg8SumMaxN (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) := by
  show (fam.map (fun i =>
      bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
    ((fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)).map bg8RowMax).sum
  have hmap : fam.map (fun i =>
      bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
      = fam.map (fun i => bg8RowMax
        (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)) := by
    apply bg_map_eq_of_pointwise
    intro i hi
    exact (bg9_rowMax_nine gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i (hE i hi)).symm
  rw [hmap, List.map_map]
  rfl
#print axioms bg9_famGain_eq_sumMaxN9


/-- getD of a nine-baseline row at any index. -/
theorem bg9_getD_nine (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (i k : Nat) :
    (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i).getD k 0 =
      if k = 0 then gspec (T i) i else if k = 1 then tspec i else if k = 2 then lspec (T i) i else if k = 3 then kspec (T i) i else if k = 4 then b8spec (T i) i else if k = 5 then b16spec (T i) i else if k = 6 then b20spec (T i) i else if k = 7 then rspec (T i) i else if k = 8 then espec (T i) i else 0 := by
  cases k with
  | zero => simp [bg9NineRow, List.getD]
  | succ k =>
    cases k with
    | zero => simp [bg9NineRow, List.getD]
    | succ k =>
      cases k with
      | zero => simp [bg9NineRow, List.getD]
      | succ k =>
        cases k with
        | zero => simp [bg9NineRow, List.getD]
        | succ k =>
          cases k with
          | zero => simp [bg9NineRow, List.getD]
          | succ k =>
            cases k with
            | zero => simp [bg9NineRow, List.getD]
            | succ k =>
              cases k with
              | zero => simp [bg9NineRow, List.getD]
              | succ k =>
                cases k with
                | zero => simp [bg9NineRow, List.getD]
                | succ k =>
                  cases k with
                  | zero => simp [bg9NineRow, List.getD]
                  | succ k => simp [bg9NineRow, List.getD]
#print axioms bg9_getD_nine


/-- Column sums of nine-baseline rows, one per baseline. -/
theorem bg9_colSum_nine (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) :
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 0 =
      (fam.map (fun i => gspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 1 =
      (fam.map tspec).sum ∧
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 2 =
      (fam.map (fun i => lspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 3 =
      (fam.map (fun i => kspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 4 =
      (fam.map (fun i => b8spec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 5 =
      (fam.map (fun i => b16spec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 6 =
      (fam.map (fun i => b20spec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 7 =
      (fam.map (fun i => rspec (T i) i)).sum ∧
    bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 8 =
      (fam.map (fun i => espec (T i) i)).sum := by
  have key : ∀ (j : Nat) (f : Nat → Rat),
      (∀ i, (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i).getD j 0 = f i) →
      bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) j =
        (fam.map f).sum := by
    intro j f hf
    show ((fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)).map
      (fun r => r.getD j 0)).sum = (fam.map f).sum
    rw [List.map_map]
    have hmap : fam.map ((fun r => r.getD j 0) ∘
        bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T) =
        fam.map f := by
      apply bg_map_eq_of_pointwise
      intro i _
      exact hf i
    rw [hmap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply key 0
    intro i
    rw [bg9_getD_nine]
    simp
  · apply key 1
    intro i
    rw [bg9_getD_nine]
    simp
  · apply key 2
    intro i
    rw [bg9_getD_nine]
    simp
  · apply key 3
    intro i
    rw [bg9_getD_nine]
    simp
  · apply key 4
    intro i
    rw [bg9_getD_nine]
    simp
  · apply key 5
    intro i
    rw [bg9_getD_nine]
    simp
  · apply key 6
    intro i
    rw [bg9_getD_nine]
    simp
  · apply key 7
    intro i
    rw [bg9_getD_nine]
    simp
  · apply key 8
    intro i
    rw [bg9_getD_nine]
    simp
#print axioms bg9_colSum_nine


/-- THE NINE-BASELINE MAX-OF-SUMS GAIN IS THE N-MODEL
    MAX-OF-SUMS: the best baseline's total over the family is
    the max-of-sums of the nine-baseline rows at N = 9. -/
theorem bg9_maxSumN_nine (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hE : ∀ i ∈ fam, 0 ≤ espec (T i) i) :
    bg8MaxSumN (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 9 =
      bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    bg9_colSum_nine gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
  have hEsum : 0 ≤ (fam.map (fun i => espec (T i) i)).sum := by
    apply bg7_list_sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hE i hi
  show ((List.range 9).map (bg8ColSum
      (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)))).foldr max 0 =
    max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
  have hr : (List.range 9) = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [hr]
  show max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 0) (max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 1) (max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 2) (max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 3) (max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 4) (max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 5) (max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 6) (max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 7) (max (bg8ColSum (fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T)) 8) ((0 : Rat)))))))))) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  have e1 : max ((fam.map (fun i => espec (T i) i)).sum) (0 : Rat) =
      (fam.map (fun i => espec (T i) i)).sum := by grind
  rw [e1]
#print axioms bg9_maxSumN_nine


/-- THE EXACT BOUNDARY, IN THE BRIDGE'S OWN FAMILY MODEL
    (nine baselines, non-negative per-task gains): the
    sum-of-maxes family gain EQUALS the max-of-sums family
    gain if and only if ONE of the nine baselines dominates
    pointwise on the family. The N-model boundary
    (`bg8_fix_boundary_iffN` at N = 9) transported into the
    nine-baseline family gain — the fam7 transport at the
    engine's actual baseline count. The nine nonneg
    hypotheses are what this transport route needs (the
    N-model's 0-floor); `bg8_fix_boundary_fam9_no_nonneg`
    below proves the same iff with all nine dropped, so
    they are artifacts of the route, not of the statement. -/
theorem bg8_fix_boundary_fam9 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat)
    (hG : ∀ i ∈ fam, 0 ≤ gspec (T i) i)
    (hT : ∀ i ∈ fam, 0 ≤ tspec i)
    (hL : ∀ i ∈ fam, 0 ≤ lspec (T i) i)
    (hK : ∀ i ∈ fam, 0 ≤ kspec (T i) i)
    (hB8 : ∀ i ∈ fam, 0 ≤ b8spec (T i) i)
    (hB16 : ∀ i ∈ fam, 0 ≤ b16spec (T i) i)
    (hB20 : ∀ i ∈ fam, 0 ≤ b20spec (T i) i)
    (hR : ∀ i ∈ fam, 0 ≤ rspec (T i) i)
    (hE : ∀ i ∈ fam, 0 ≤ espec (T i) i) :
    bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
      bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam ↔
      (∀ i ∈ fam, tspec i ≤ gspec (T i) i ∧
        lspec (T i) i ≤ gspec (T i) i ∧
        kspec (T i) i ≤ gspec (T i) i ∧
        b8spec (T i) i ≤ gspec (T i) i ∧
        b16spec (T i) i ≤ gspec (T i) i ∧
        b20spec (T i) i ≤ gspec (T i) i ∧
        rspec (T i) i ≤ gspec (T i) i ∧
        espec (T i) i ≤ gspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ tspec i ∧
        lspec (T i) i ≤ tspec i ∧
        kspec (T i) i ≤ tspec i ∧
        b8spec (T i) i ≤ tspec i ∧
        b16spec (T i) i ≤ tspec i ∧
        b20spec (T i) i ≤ tspec i ∧
        rspec (T i) i ≤ tspec i ∧
        espec (T i) i ≤ tspec i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ lspec (T i) i ∧
        tspec i ≤ lspec (T i) i ∧
        kspec (T i) i ≤ lspec (T i) i ∧
        b8spec (T i) i ≤ lspec (T i) i ∧
        b16spec (T i) i ≤ lspec (T i) i ∧
        b20spec (T i) i ≤ lspec (T i) i ∧
        rspec (T i) i ≤ lspec (T i) i ∧
        espec (T i) i ≤ lspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ kspec (T i) i ∧
        tspec i ≤ kspec (T i) i ∧
        lspec (T i) i ≤ kspec (T i) i ∧
        b8spec (T i) i ≤ kspec (T i) i ∧
        b16spec (T i) i ≤ kspec (T i) i ∧
        b20spec (T i) i ≤ kspec (T i) i ∧
        rspec (T i) i ≤ kspec (T i) i ∧
        espec (T i) i ≤ kspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ b8spec (T i) i ∧
        tspec i ≤ b8spec (T i) i ∧
        lspec (T i) i ≤ b8spec (T i) i ∧
        kspec (T i) i ≤ b8spec (T i) i ∧
        b16spec (T i) i ≤ b8spec (T i) i ∧
        b20spec (T i) i ≤ b8spec (T i) i ∧
        rspec (T i) i ≤ b8spec (T i) i ∧
        espec (T i) i ≤ b8spec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ b16spec (T i) i ∧
        tspec i ≤ b16spec (T i) i ∧
        lspec (T i) i ≤ b16spec (T i) i ∧
        kspec (T i) i ≤ b16spec (T i) i ∧
        b8spec (T i) i ≤ b16spec (T i) i ∧
        b20spec (T i) i ≤ b16spec (T i) i ∧
        rspec (T i) i ≤ b16spec (T i) i ∧
        espec (T i) i ≤ b16spec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ b20spec (T i) i ∧
        tspec i ≤ b20spec (T i) i ∧
        lspec (T i) i ≤ b20spec (T i) i ∧
        kspec (T i) i ≤ b20spec (T i) i ∧
        b8spec (T i) i ≤ b20spec (T i) i ∧
        b16spec (T i) i ≤ b20spec (T i) i ∧
        rspec (T i) i ≤ b20spec (T i) i ∧
        espec (T i) i ≤ b20spec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ rspec (T i) i ∧
        tspec i ≤ rspec (T i) i ∧
        lspec (T i) i ≤ rspec (T i) i ∧
        kspec (T i) i ≤ rspec (T i) i ∧
        b8spec (T i) i ≤ rspec (T i) i ∧
        b16spec (T i) i ≤ rspec (T i) i ∧
        b20spec (T i) i ≤ rspec (T i) i ∧
        espec (T i) i ≤ rspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ espec (T i) i ∧
        tspec i ≤ espec (T i) i ∧
        lspec (T i) i ≤ espec (T i) i ∧
        kspec (T i) i ≤ espec (T i) i ∧
        b8spec (T i) i ≤ espec (T i) i ∧
        b16spec (T i) i ≤ espec (T i) i ∧
        b20spec (T i) i ≤ espec (T i) i ∧
        rspec (T i) i ≤ espec (T i) i) := by
  have hrows : ∀ r ∈ fam.map (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T),
      ∀ x ∈ r, 0 ≤ x := by
    intro r hr x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    simp only [bg9NineRow, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hG i hi
    · exact hT i hi
    · exact hL i hi
    · exact hK i hi
    · exact hB8 i hi
    · exact hB16 i hi
    · exact hB20 i hi
    · exact hR i hi
    · exact hE i hi
  rw [bg9_famGain_eq_sumMaxN9 gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam hE,
    ← bg9_maxSumN_nine gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam hE,
    bg8_fix_boundary_iffN _ 9 (by decide) hrows]
  constructor
  · intro h
    obtain ⟨j, hj, hdom⟩ := h
    have hj9 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
        j = 7 ∨ j = 8 := by omega
    rcases hj9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left
      intro i hi
      have h1 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      have h7 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 7
      have h8 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 8
      rw [bg9_getD_nine, bg9_getD_nine] at h1 h2 h3 h4 h5 h6 h7 h8
      simp at h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · right; left
      intro i hi
      have h0 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h2 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      have h7 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 7
      have h8 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 8
      rw [bg9_getD_nine, bg9_getD_nine] at h0 h2 h3 h4 h5 h6 h7 h8
      simp at h0 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h0, h2, h3, h4, h5, h6, h7, h8⟩
    · right; right; left
      intro i hi
      have h0 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h3 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      have h7 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 7
      have h8 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 8
      rw [bg9_getD_nine, bg9_getD_nine] at h0 h1 h3 h4 h5 h6 h7 h8
      simp at h0 h1 h3 h4 h5 h6 h7 h8
      exact ⟨h0, h1, h3, h4, h5, h6, h7, h8⟩
    · right; right; right; left
      intro i hi
      have h0 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h4 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      have h7 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 7
      have h8 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 8
      rw [bg9_getD_nine, bg9_getD_nine] at h0 h1 h2 h4 h5 h6 h7 h8
      simp at h0 h1 h2 h4 h5 h6 h7 h8
      exact ⟨h0, h1, h2, h4, h5, h6, h7, h8⟩
    · right; right; right; right; left
      intro i hi
      have h0 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h5 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      have h7 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 7
      have h8 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 8
      rw [bg9_getD_nine, bg9_getD_nine] at h0 h1 h2 h3 h5 h6 h7 h8
      simp at h0 h1 h2 h3 h5 h6 h7 h8
      exact ⟨h0, h1, h2, h3, h5, h6, h7, h8⟩
    · right; right; right; right; right; left
      intro i hi
      have h0 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h6 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      have h7 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 7
      have h8 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 8
      rw [bg9_getD_nine, bg9_getD_nine] at h0 h1 h2 h3 h4 h6 h7 h8
      simp at h0 h1 h2 h3 h4 h6 h7 h8
      exact ⟨h0, h1, h2, h3, h4, h6, h7, h8⟩
    · right; right; right; right; right; right; left
      intro i hi
      have h0 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h7 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 7
      have h8 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 8
      rw [bg9_getD_nine, bg9_getD_nine] at h0 h1 h2 h3 h4 h5 h7 h8
      simp at h0 h1 h2 h3 h4 h5 h7 h8
      exact ⟨h0, h1, h2, h3, h4, h5, h7, h8⟩
    · right; right; right; right; right; right; right; left
      intro i hi
      have h0 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      have h8 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 8
      rw [bg9_getD_nine, bg9_getD_nine] at h0 h1 h2 h3 h4 h5 h6 h8
      simp at h0 h1 h2 h3 h4 h5 h6 h8
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩
    · right; right; right; right; right; right; right; right
      intro i hi
      have h0 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 0
      have h1 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 1
      have h2 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 2
      have h3 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 3
      have h4 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 4
      have h5 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 5
      have h6 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 6
      have h7 := hdom (bg9NineRow gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩) 7
      rw [bg9_getD_nine, bg9_getD_nine] at h0 h1 h2 h3 h4 h5 h6 h7
      simp at h0 h1 h2 h3 h4 h5 h6 h7
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h
    · refine ⟨0, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]
      ·
        by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).1
        ·
          by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.1
          ·
            by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.1
            ·
              by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.1
              ·
                by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2.1
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]; exact (h i hi).2.2.2.2.2.2.1
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]; exact (h i hi).2.2.2.2.2.2.2
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hG i hi
    · refine ⟨1, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      ·
        by_cases hk1 : k = 1
        · simp [hk1]
        ·
          by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.1
          ·
            by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.1
            ·
              by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.1
              ·
                by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2.1
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]; exact (h i hi).2.2.2.2.2.2.1
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]; exact (h i hi).2.2.2.2.2.2.2
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hT i hi
    · refine ⟨2, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      ·
        by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        ·
          by_cases hk2 : k = 2
          · simp [hk2]
          ·
            by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.1
            ·
              by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.1
              ·
                by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2.1
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]; exact (h i hi).2.2.2.2.2.2.1
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]; exact (h i hi).2.2.2.2.2.2.2
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hL i hi
    · refine ⟨3, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      ·
        by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        ·
          by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          ·
            by_cases hk3 : k = 3
            · simp [hk3]
            ·
              by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.1
              ·
                by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2.1
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]; exact (h i hi).2.2.2.2.2.2.1
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]; exact (h i hi).2.2.2.2.2.2.2
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hK i hi
    · refine ⟨4, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      ·
        by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        ·
          by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          ·
            by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.2.1
            ·
              by_cases hk4 : k = 4
              · simp [hk4]
              ·
                by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.1
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2.1
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]; exact (h i hi).2.2.2.2.2.2.1
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]; exact (h i hi).2.2.2.2.2.2.2
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hB8 i hi
    · refine ⟨5, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      ·
        by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        ·
          by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          ·
            by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.2.1
            ·
              by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.2.1
              ·
                by_cases hk5 : k = 5
                · simp [hk5]
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2.1
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]; exact (h i hi).2.2.2.2.2.2.1
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]; exact (h i hi).2.2.2.2.2.2.2
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hB16 i hi
    · refine ⟨6, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      ·
        by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        ·
          by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          ·
            by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.2.1
            ·
              by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.2.1
              ·
                by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.2.1
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]; exact (h i hi).2.2.2.2.2.2.1
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]; exact (h i hi).2.2.2.2.2.2.2
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hB20 i hi
    · refine ⟨7, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      ·
        by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        ·
          by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          ·
            by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.2.1
            ·
              by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.2.1
              ·
                by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.2.1
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2.2.1
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]; exact (h i hi).2.2.2.2.2.2.2
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hR i hi
    · refine ⟨8, by decide, ?_⟩
      intro r hr k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rw [bg9_getD_nine, bg9_getD_nine]
      by_cases hk0 : k = 0
      · simp [hk0]; exact (h i hi).1
      ·
        by_cases hk1 : k = 1
        · simp [hk1]; exact (h i hi).2.1
        ·
          by_cases hk2 : k = 2
          · simp [hk2]; exact (h i hi).2.2.1
          ·
            by_cases hk3 : k = 3
            · simp [hk3]; exact (h i hi).2.2.2.1
            ·
              by_cases hk4 : k = 4
              · simp [hk4]; exact (h i hi).2.2.2.2.1
              ·
                by_cases hk5 : k = 5
                · simp [hk5]; exact (h i hi).2.2.2.2.2.1
                ·
                  by_cases hk6 : k = 6
                  · simp [hk6]; exact (h i hi).2.2.2.2.2.2.1
                  ·
                    by_cases hk7 : k = 7
                    · simp [hk7]; exact (h i hi).2.2.2.2.2.2.2
                    ·
                      by_cases hk8 : k = 8
                      · simp [hk8]
                      · simp [hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]; exact hE i hi
#print axioms bg8_fix_boundary_fam9


/-- A mapped difference sum is the difference of the mapped
    sums. -/
theorem bg9_map_sub_sum (f g : Nat → Rat) (l : List Nat) :
    (l.map (fun i => f i - g i)).sum =
      (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a l ih =>
    show (f a - g a) + (l.map (fun i => f i - g i)).sum =
      (f a + (l.map f).sum) - (g a + (l.map g).sum)
    rw [ih]
    grind
#print axioms bg9_map_sub_sum

/-- If the family gain equals one baseline's column total,
    that baseline attains the per-task gain on every family
    task: the per-task gaps are non-negative and sum to
    zero. No nonnegativity of the specs is used. -/
theorem bg9_perCap_eq_of_famGain_eq_colSum (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) (f : Nat → Rat)
    (hcol : ∀ i ∈ fam, f i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)
    (heq : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map f).sum)
    (i : Nat) (hi : i ∈ fam) :
    bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = f i := by
  have hdiff : (fam.map (fun i =>
      bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i - f i)).sum = 0 := by
    rw [bg9_map_sub_sum]
    show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam - (fam.map f).sum = 0
    rw [heq]
    grind
  have hnn : ∀ x ∈ fam.map (fun i =>
      bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i - f i), 0 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := hcol i hi
    grind
  have hall := bg8_sum_eq_zero_of_nonneg _ hnn hdiff
  have h0 := hall (bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i - f i)
    (List.mem_map.mpr ⟨i, hi, rfl⟩)
  grind
#print axioms bg9_perCap_eq_of_famGain_eq_colSum


/-- A nine-way max is attained by one of its arguments. -/
theorem bg9_max9_attained (a b c d e f g h i : Rat) :
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = a ∨
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = b ∨
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = c ∨
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = d ∨
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = e ∨
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = f ∨
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = g ∨
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = h ∨
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) = i := by
  grind
#print axioms bg9_max9_attained

/-- A nine-way max bounds each of its arguments. -/
theorem bg9_max9_ge (a b c d e f g h i : Rat) :
    a ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) ∧
    b ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) ∧
    c ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) ∧
    d ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) ∧
    e ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) ∧
    f ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) ∧
    g ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) ∧
    h ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) ∧
    i ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
#print axioms bg9_max9_ge

/-- A nine-way max is bounded by any common upper bound. -/
theorem bg9_max9_le {a b c d e f g h i m : Rat}
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (he : e ≤ m)
    (hf : f ≤ m) (hg : g ≤ m) (hh : h ≤ m) (hi : i ≤ m) :
    max a (max b (max c (max d (max e (max f (max g (max h i))))))) ≤ m := by
  grind
#print axioms bg9_max9_le

/-- Duplicating an argument of a max chain (the exhaustive
    spec in the beam16/beam20 slots) changes nothing. -/
theorem bg9_max9_dup (a b c d e f g : Rat) :
    max a (max b (max c (max d (max e (max f (max f (max g f))))))) =
      max a (max b (max c (max d (max e (max g f))))) := by
  grind
#print axioms bg9_max9_dup


/-- THE EXACT BOUNDARY, NINE BASELINES, NO NONNEG HYPOTHESES
    — THE REFUTATION OF THE LOAD-BEARING PRESUMPTION: the
    same iff as `bg8_fix_boundary_fam9`, with all nine
    nonneg hypotheses dropped. The family model has no
    0-floor, so the boundary is pure max algebra: if the
    aggregations agree, the attaining baseline's per-task
    gaps are non-negative and sum to zero, hence it
    dominates; if one dominates, both aggregations are its
    column total. The nine hypotheses in
    `bg8_fix_boundary_fam9` are therefore artifacts of the
    `bg8_fix_boundary_iffN` transport route (whose 0-floor
    genuinely needs them, `bg9_iffN_needs_nonneg`), not
    load-bearing for the family statement. -/
theorem bg8_fix_boundary_fam9_no_nonneg (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) :
    bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
      bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam ↔
      (∀ i ∈ fam, tspec i ≤ gspec (T i) i ∧
        lspec (T i) i ≤ gspec (T i) i ∧
        kspec (T i) i ≤ gspec (T i) i ∧
        b8spec (T i) i ≤ gspec (T i) i ∧
        b16spec (T i) i ≤ gspec (T i) i ∧
        b20spec (T i) i ≤ gspec (T i) i ∧
        rspec (T i) i ≤ gspec (T i) i ∧
        espec (T i) i ≤ gspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ tspec i ∧
        lspec (T i) i ≤ tspec i ∧
        kspec (T i) i ≤ tspec i ∧
        b8spec (T i) i ≤ tspec i ∧
        b16spec (T i) i ≤ tspec i ∧
        b20spec (T i) i ≤ tspec i ∧
        rspec (T i) i ≤ tspec i ∧
        espec (T i) i ≤ tspec i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ lspec (T i) i ∧
        tspec i ≤ lspec (T i) i ∧
        kspec (T i) i ≤ lspec (T i) i ∧
        b8spec (T i) i ≤ lspec (T i) i ∧
        b16spec (T i) i ≤ lspec (T i) i ∧
        b20spec (T i) i ≤ lspec (T i) i ∧
        rspec (T i) i ≤ lspec (T i) i ∧
        espec (T i) i ≤ lspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ kspec (T i) i ∧
        tspec i ≤ kspec (T i) i ∧
        lspec (T i) i ≤ kspec (T i) i ∧
        b8spec (T i) i ≤ kspec (T i) i ∧
        b16spec (T i) i ≤ kspec (T i) i ∧
        b20spec (T i) i ≤ kspec (T i) i ∧
        rspec (T i) i ≤ kspec (T i) i ∧
        espec (T i) i ≤ kspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ b8spec (T i) i ∧
        tspec i ≤ b8spec (T i) i ∧
        lspec (T i) i ≤ b8spec (T i) i ∧
        kspec (T i) i ≤ b8spec (T i) i ∧
        b16spec (T i) i ≤ b8spec (T i) i ∧
        b20spec (T i) i ≤ b8spec (T i) i ∧
        rspec (T i) i ≤ b8spec (T i) i ∧
        espec (T i) i ≤ b8spec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ b16spec (T i) i ∧
        tspec i ≤ b16spec (T i) i ∧
        lspec (T i) i ≤ b16spec (T i) i ∧
        kspec (T i) i ≤ b16spec (T i) i ∧
        b8spec (T i) i ≤ b16spec (T i) i ∧
        b20spec (T i) i ≤ b16spec (T i) i ∧
        rspec (T i) i ≤ b16spec (T i) i ∧
        espec (T i) i ≤ b16spec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ b20spec (T i) i ∧
        tspec i ≤ b20spec (T i) i ∧
        lspec (T i) i ≤ b20spec (T i) i ∧
        kspec (T i) i ≤ b20spec (T i) i ∧
        b8spec (T i) i ≤ b20spec (T i) i ∧
        b16spec (T i) i ≤ b20spec (T i) i ∧
        rspec (T i) i ≤ b20spec (T i) i ∧
        espec (T i) i ≤ b20spec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ rspec (T i) i ∧
        tspec i ≤ rspec (T i) i ∧
        lspec (T i) i ≤ rspec (T i) i ∧
        kspec (T i) i ≤ rspec (T i) i ∧
        b8spec (T i) i ≤ rspec (T i) i ∧
        b16spec (T i) i ≤ rspec (T i) i ∧
        b20spec (T i) i ≤ rspec (T i) i ∧
        espec (T i) i ≤ rspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ espec (T i) i ∧
        tspec i ≤ espec (T i) i ∧
        lspec (T i) i ≤ espec (T i) i ∧
        kspec (T i) i ≤ espec (T i) i ∧
        b8spec (T i) i ≤ espec (T i) i ∧
        b16spec (T i) i ≤ espec (T i) i ∧
        b20spec (T i) i ≤ espec (T i) i ∧
        rspec (T i) i ≤ espec (T i) i) := by
  constructor
  · intro heq
    have hatt : bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => gspec (T i) i)).sum ∨
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map tspec).sum ∨
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => lspec (T i) i)).sum ∨
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => kspec (T i) i)).sum ∨
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => b8spec (T i) i)).sum ∨
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => b16spec (T i) i)).sum ∨
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => b20spec (T i) i)).sum ∨
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => rspec (T i) i)).sum ∨
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => espec (T i) i)).sum := by
      show max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map (fun i => gspec (T i) i)).sum ∨
        max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map tspec).sum ∨ max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map (fun i => lspec (T i) i)).sum ∨ max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map (fun i => kspec (T i) i)).sum ∨ max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map (fun i => b8spec (T i) i)).sum ∨ max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map (fun i => b16spec (T i) i)).sum ∨ max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map (fun i => b20spec (T i) i)).sum ∨ max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map (fun i => rspec (T i) i)).sum ∨ max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) = (fam.map (fun i => espec (T i) i)).sum
      exact bg9_max9_attained _ _ _ _ _ _ _ _ _
    rcases hatt with hatt | hatt | hatt | hatt | hatt | hatt | hatt | hatt | hatt
    · left
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = gspec (T i) i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam (fun i => gspec (T i) i)
          (by
            intro i _
            show gspec (T i) i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle1 : tspec i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hle2 : lspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hle3 : kspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hle4 : b8spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hle5 : b16spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hle6 : b20spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hle7 : rspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      have hle8 : espec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      rw [hper] at hle1 hle2 hle3 hle4 hle5 hle6 hle7 hle8
      exact ⟨hle1, hle2, hle3, hle4, hle5, hle6, hle7, hle8⟩
    · right; left
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = tspec i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam tspec
          (by
            intro i _
            show tspec i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle0 : gspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hle2 : lspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hle3 : kspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hle4 : b8spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hle5 : b16spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hle6 : b20spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hle7 : rspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      have hle8 : espec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      rw [hper] at hle0 hle2 hle3 hle4 hle5 hle6 hle7 hle8
      exact ⟨hle0, hle2, hle3, hle4, hle5, hle6, hle7, hle8⟩
    · right; right; left
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = lspec (T i) i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam (fun i => lspec (T i) i)
          (by
            intro i _
            show lspec (T i) i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle0 : gspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hle1 : tspec i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hle3 : kspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hle4 : b8spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hle5 : b16spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hle6 : b20spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hle7 : rspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      have hle8 : espec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      rw [hper] at hle0 hle1 hle3 hle4 hle5 hle6 hle7 hle8
      exact ⟨hle0, hle1, hle3, hle4, hle5, hle6, hle7, hle8⟩
    · right; right; right; left
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = kspec (T i) i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam (fun i => kspec (T i) i)
          (by
            intro i _
            show kspec (T i) i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle0 : gspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hle1 : tspec i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hle2 : lspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hle4 : b8spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hle5 : b16spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hle6 : b20spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hle7 : rspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      have hle8 : espec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      rw [hper] at hle0 hle1 hle2 hle4 hle5 hle6 hle7 hle8
      exact ⟨hle0, hle1, hle2, hle4, hle5, hle6, hle7, hle8⟩
    · right; right; right; right; left
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = b8spec (T i) i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam (fun i => b8spec (T i) i)
          (by
            intro i _
            show b8spec (T i) i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle0 : gspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hle1 : tspec i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hle2 : lspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hle3 : kspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hle5 : b16spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hle6 : b20spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hle7 : rspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      have hle8 : espec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      rw [hper] at hle0 hle1 hle2 hle3 hle5 hle6 hle7 hle8
      exact ⟨hle0, hle1, hle2, hle3, hle5, hle6, hle7, hle8⟩
    · right; right; right; right; right; left
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = b16spec (T i) i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam (fun i => b16spec (T i) i)
          (by
            intro i _
            show b16spec (T i) i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle0 : gspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hle1 : tspec i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hle2 : lspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hle3 : kspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hle4 : b8spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hle6 : b20spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hle7 : rspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      have hle8 : espec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      rw [hper] at hle0 hle1 hle2 hle3 hle4 hle6 hle7 hle8
      exact ⟨hle0, hle1, hle2, hle3, hle4, hle6, hle7, hle8⟩
    · right; right; right; right; right; right; left
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = b20spec (T i) i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam (fun i => b20spec (T i) i)
          (by
            intro i _
            show b20spec (T i) i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle0 : gspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hle1 : tspec i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hle2 : lspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hle3 : kspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hle4 : b8spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hle5 : b16spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hle7 : rspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      have hle8 : espec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      rw [hper] at hle0 hle1 hle2 hle3 hle4 hle5 hle7 hle8
      exact ⟨hle0, hle1, hle2, hle3, hle4, hle5, hle7, hle8⟩
    · right; right; right; right; right; right; right; left
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = rspec (T i) i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam (fun i => rspec (T i) i)
          (by
            intro i _
            show rspec (T i) i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle0 : gspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hle1 : tspec i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hle2 : lspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hle3 : kspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hle4 : b8spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hle5 : b16spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hle6 : b20spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hle8 : espec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      rw [hper] at hle0 hle1 hle2 hle3 hle4 hle5 hle6 hle8
      exact ⟨hle0, hle1, hle2, hle3, hle4, hle5, hle6, hle8⟩
    · right; right; right; right; right; right; right; right
      intro i hi
      have hper : bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i = espec (T i) i :=
        bg9_perCap_eq_of_famGain_eq_colSum gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam (fun i => espec (T i) i)
          (by
            intro i _
            show espec (T i) i ≤ max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
            grind)
          (by rw [heq]; exact hatt) i hi
      have hle0 : gspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hle1 : tspec i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hle2 : lspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hle3 : kspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hle4 : b8spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hle5 : b16spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hle6 : b20spec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hle7 : rspec (T i) i ≤ bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i :=
        (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      rw [hper] at hle0 hle1 hle2 hle3 hle4 hle5 hle6 hle7
      exact ⟨hle0, hle1, hle2, hle3, hle4, hle5, hle6, hle7⟩
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          gspec (T i) i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = gspec (T i) i
        exact Rat.le_antisymm (bg9_max9_le Rat.le_refl (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 (h i hi).2.2.2.1 (h i hi).2.2.2.2.1 (h i hi).2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.2)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => gspec (T i) i)).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map (fun i => gspec (T i) i)).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle1 : (fam.map tspec).sum ≤ (fam.map (fun i => gspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle2 : (fam.map (fun i => lspec (T i) i)).sum ≤ (fam.map (fun i => gspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle3 : (fam.map (fun i => kspec (T i) i)).sum ≤ (fam.map (fun i => gspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle4 : (fam.map (fun i => b8spec (T i) i)).sum ≤ (fam.map (fun i => gspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle5 : (fam.map (fun i => b16spec (T i) i)).sum ≤ (fam.map (fun i => gspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle6 : (fam.map (fun i => b20spec (T i) i)).sum ≤ (fam.map (fun i => gspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle7 : (fam.map (fun i => rspec (T i) i)).sum ≤ (fam.map (fun i => gspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle8 : (fam.map (fun i => espec (T i) i)).sum ≤ (fam.map (fun i => gspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map (fun i => gspec (T i) i)).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).1
        (bg9_max9_le Rat.le_refl hle1 hle2 hle3 hle4 hle5 hle6 hle7 hle8)
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          tspec i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = tspec i
        exact Rat.le_antisymm (bg9_max9_le (h i hi).1 Rat.le_refl (h i hi).2.1 (h i hi).2.2.1 (h i hi).2.2.2.1 (h i hi).2.2.2.2.1 (h i hi).2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.2)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map tspec).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map tspec).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle0 : (fam.map (fun i => gspec (T i) i)).sum ≤ (fam.map tspec).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle2 : (fam.map (fun i => lspec (T i) i)).sum ≤ (fam.map tspec).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle3 : (fam.map (fun i => kspec (T i) i)).sum ≤ (fam.map tspec).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle4 : (fam.map (fun i => b8spec (T i) i)).sum ≤ (fam.map tspec).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle5 : (fam.map (fun i => b16spec (T i) i)).sum ≤ (fam.map tspec).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle6 : (fam.map (fun i => b20spec (T i) i)).sum ≤ (fam.map tspec).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle7 : (fam.map (fun i => rspec (T i) i)).sum ≤ (fam.map tspec).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle8 : (fam.map (fun i => espec (T i) i)).sum ≤ (fam.map tspec).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map tspec).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.1
        (bg9_max9_le hle0 Rat.le_refl hle2 hle3 hle4 hle5 hle6 hle7 hle8)
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          lspec (T i) i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = lspec (T i) i
        exact Rat.le_antisymm (bg9_max9_le (h i hi).1 (h i hi).2.1 Rat.le_refl (h i hi).2.2.1 (h i hi).2.2.2.1 (h i hi).2.2.2.2.1 (h i hi).2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.2)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => lspec (T i) i)).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map (fun i => lspec (T i) i)).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle0 : (fam.map (fun i => gspec (T i) i)).sum ≤ (fam.map (fun i => lspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle1 : (fam.map tspec).sum ≤ (fam.map (fun i => lspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle3 : (fam.map (fun i => kspec (T i) i)).sum ≤ (fam.map (fun i => lspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle4 : (fam.map (fun i => b8spec (T i) i)).sum ≤ (fam.map (fun i => lspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle5 : (fam.map (fun i => b16spec (T i) i)).sum ≤ (fam.map (fun i => lspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle6 : (fam.map (fun i => b20spec (T i) i)).sum ≤ (fam.map (fun i => lspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle7 : (fam.map (fun i => rspec (T i) i)).sum ≤ (fam.map (fun i => lspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle8 : (fam.map (fun i => espec (T i) i)).sum ≤ (fam.map (fun i => lspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map (fun i => lspec (T i) i)).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.1
        (bg9_max9_le hle0 hle1 Rat.le_refl hle3 hle4 hle5 hle6 hle7 hle8)
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          kspec (T i) i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = kspec (T i) i
        exact Rat.le_antisymm (bg9_max9_le (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 Rat.le_refl (h i hi).2.2.2.1 (h i hi).2.2.2.2.1 (h i hi).2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.2)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => kspec (T i) i)).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map (fun i => kspec (T i) i)).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle0 : (fam.map (fun i => gspec (T i) i)).sum ≤ (fam.map (fun i => kspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle1 : (fam.map tspec).sum ≤ (fam.map (fun i => kspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle2 : (fam.map (fun i => lspec (T i) i)).sum ≤ (fam.map (fun i => kspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle4 : (fam.map (fun i => b8spec (T i) i)).sum ≤ (fam.map (fun i => kspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle5 : (fam.map (fun i => b16spec (T i) i)).sum ≤ (fam.map (fun i => kspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle6 : (fam.map (fun i => b20spec (T i) i)).sum ≤ (fam.map (fun i => kspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle7 : (fam.map (fun i => rspec (T i) i)).sum ≤ (fam.map (fun i => kspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle8 : (fam.map (fun i => espec (T i) i)).sum ≤ (fam.map (fun i => kspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map (fun i => kspec (T i) i)).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.1
        (bg9_max9_le hle0 hle1 hle2 Rat.le_refl hle4 hle5 hle6 hle7 hle8)
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          b8spec (T i) i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = b8spec (T i) i
        exact Rat.le_antisymm (bg9_max9_le (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 (h i hi).2.2.2.1 Rat.le_refl (h i hi).2.2.2.2.1 (h i hi).2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.2)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => b8spec (T i) i)).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map (fun i => b8spec (T i) i)).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle0 : (fam.map (fun i => gspec (T i) i)).sum ≤ (fam.map (fun i => b8spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle1 : (fam.map tspec).sum ≤ (fam.map (fun i => b8spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle2 : (fam.map (fun i => lspec (T i) i)).sum ≤ (fam.map (fun i => b8spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle3 : (fam.map (fun i => kspec (T i) i)).sum ≤ (fam.map (fun i => b8spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle5 : (fam.map (fun i => b16spec (T i) i)).sum ≤ (fam.map (fun i => b8spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle6 : (fam.map (fun i => b20spec (T i) i)).sum ≤ (fam.map (fun i => b8spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle7 : (fam.map (fun i => rspec (T i) i)).sum ≤ (fam.map (fun i => b8spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle8 : (fam.map (fun i => espec (T i) i)).sum ≤ (fam.map (fun i => b8spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map (fun i => b8spec (T i) i)).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.1
        (bg9_max9_le hle0 hle1 hle2 hle3 Rat.le_refl hle5 hle6 hle7 hle8)
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          b16spec (T i) i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = b16spec (T i) i
        exact Rat.le_antisymm (bg9_max9_le (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 (h i hi).2.2.2.1 (h i hi).2.2.2.2.1 Rat.le_refl (h i hi).2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.2)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => b16spec (T i) i)).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map (fun i => b16spec (T i) i)).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle0 : (fam.map (fun i => gspec (T i) i)).sum ≤ (fam.map (fun i => b16spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle1 : (fam.map tspec).sum ≤ (fam.map (fun i => b16spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle2 : (fam.map (fun i => lspec (T i) i)).sum ≤ (fam.map (fun i => b16spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle3 : (fam.map (fun i => kspec (T i) i)).sum ≤ (fam.map (fun i => b16spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle4 : (fam.map (fun i => b8spec (T i) i)).sum ≤ (fam.map (fun i => b16spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle6 : (fam.map (fun i => b20spec (T i) i)).sum ≤ (fam.map (fun i => b16spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle7 : (fam.map (fun i => rspec (T i) i)).sum ≤ (fam.map (fun i => b16spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle8 : (fam.map (fun i => espec (T i) i)).sum ≤ (fam.map (fun i => b16spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map (fun i => b16spec (T i) i)).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.1
        (bg9_max9_le hle0 hle1 hle2 hle3 hle4 Rat.le_refl hle6 hle7 hle8)
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          b20spec (T i) i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = b20spec (T i) i
        exact Rat.le_antisymm (bg9_max9_le (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 (h i hi).2.2.2.1 (h i hi).2.2.2.2.1 (h i hi).2.2.2.2.2.1 Rat.le_refl (h i hi).2.2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.2)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => b20spec (T i) i)).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map (fun i => b20spec (T i) i)).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle0 : (fam.map (fun i => gspec (T i) i)).sum ≤ (fam.map (fun i => b20spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle1 : (fam.map tspec).sum ≤ (fam.map (fun i => b20spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle2 : (fam.map (fun i => lspec (T i) i)).sum ≤ (fam.map (fun i => b20spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle3 : (fam.map (fun i => kspec (T i) i)).sum ≤ (fam.map (fun i => b20spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle4 : (fam.map (fun i => b8spec (T i) i)).sum ≤ (fam.map (fun i => b20spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle5 : (fam.map (fun i => b16spec (T i) i)).sum ≤ (fam.map (fun i => b20spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle7 : (fam.map (fun i => rspec (T i) i)).sum ≤ (fam.map (fun i => b20spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle8 : (fam.map (fun i => espec (T i) i)).sum ≤ (fam.map (fun i => b20spec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map (fun i => b20spec (T i) i)).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1
        (bg9_max9_le hle0 hle1 hle2 hle3 hle4 hle5 Rat.le_refl hle7 hle8)
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          rspec (T i) i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = rspec (T i) i
        exact Rat.le_antisymm (bg9_max9_le (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 (h i hi).2.2.2.1 (h i hi).2.2.2.2.1 (h i hi).2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.1 Rat.le_refl (h i hi).2.2.2.2.2.2.2)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => rspec (T i) i)).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map (fun i => rspec (T i) i)).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle0 : (fam.map (fun i => gspec (T i) i)).sum ≤ (fam.map (fun i => rspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle1 : (fam.map tspec).sum ≤ (fam.map (fun i => rspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle2 : (fam.map (fun i => lspec (T i) i)).sum ≤ (fam.map (fun i => rspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle3 : (fam.map (fun i => kspec (T i) i)).sum ≤ (fam.map (fun i => rspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle4 : (fam.map (fun i => b8spec (T i) i)).sum ≤ (fam.map (fun i => rspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle5 : (fam.map (fun i => b16spec (T i) i)).sum ≤ (fam.map (fun i => rspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle6 : (fam.map (fun i => b20spec (T i) i)).sum ≤ (fam.map (fun i => rspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle8 : (fam.map (fun i => espec (T i) i)).sum ≤ (fam.map (fun i => rspec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map (fun i => rspec (T i) i)).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1
        (bg9_max9_le hle0 hle1 hle2 hle3 hle4 hle5 hle6 Rat.le_refl hle8)
    ·
      have hper : ∀ i ∈ fam, bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i =
          espec (T i) i := by
        intro i hi
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) = espec (T i) i
        exact Rat.le_antisymm (bg9_max9_le (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 (h i hi).2.2.2.1 (h i hi).2.2.2.2.1 (h i hi).2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.1 (h i hi).2.2.2.2.2.2.2 Rat.le_refl)
          (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
      have hfam : bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam = (fam.map (fun i => espec (T i) i)).sum := by
        show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum =
          (fam.map (fun i => espec (T i) i)).sum
        rw [bg_map_eq_of_pointwise _ _ _ (fun i hi => hper i hi)]
      have hle0 : (fam.map (fun i => gspec (T i) i)).sum ≤ (fam.map (fun i => espec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).1
      have hle1 : (fam.map tspec).sum ≤ (fam.map (fun i => espec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.1
      have hle2 : (fam.map (fun i => lspec (T i) i)).sum ≤ (fam.map (fun i => espec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.1
      have hle3 : (fam.map (fun i => kspec (T i) i)).sum ≤ (fam.map (fun i => espec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.1
      have hle4 : (fam.map (fun i => b8spec (T i) i)).sum ≤ (fam.map (fun i => espec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.1
      have hle5 : (fam.map (fun i => b16spec (T i) i)).sum ≤ (fam.map (fun i => espec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.1
      have hle6 : (fam.map (fun i => b20spec (T i) i)).sum ≤ (fam.map (fun i => espec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.1
      have hle7 : (fam.map (fun i => rspec (T i) i)).sum ≤ (fam.map (fun i => espec (T i) i)).sum := by
        apply bg7_map_sum_le
        intro i hi
        exact (h i hi).2.2.2.2.2.2.2
      show bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam =
        bg9BundleGainOfFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam
      rw [hfam]
      show (fam.map (fun i => espec (T i) i)).sum = max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => b8spec (T i) i)).sum (max (fam.map (fun i => b16spec (T i) i)).sum (max (fam.map (fun i => b20spec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))))
      exact Rat.le_antisymm (bg9_max9_ge _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2
        (bg9_max9_le hle0 hle1 hle2 hle3 hle4 hle5 hle6 hle7 Rat.le_refl)
#print axioms bg8_fix_boundary_fam9_no_nonneg


/-- THE EXACT BOUNDARY, SEVEN BASELINES, NO NONNEG
    HYPOTHESES: `bg8_fix_boundary_fam7` with all seven
    nonneg hypotheses dropped, as a corollary of the
    nine-baseline no-nonneg boundary (the exhaustive spec
    duplicated into the beam16/beam20 slots changes neither
    aggregation). So fam7's seven hypotheses are artifacts
    of the iffN transport route too — the project record's
    "fam7's are load-bearing, fam3's are artifacts" holds
    only for `bg8_fix_boundary_iffN` itself, whose 0-floor
    needs nonnegativity; neither family statement does. -/
theorem bg8_fix_boundary_fam7_no_nonneg
    (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec bspec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) :
    bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam =
      bg8BundleGainOfFam gspec tspec lspec kspec bspec rspec espec T fam ↔
      (∀ i ∈ fam, tspec i ≤ gspec (T i) i ∧
        lspec (T i) i ≤ gspec (T i) i ∧
        kspec (T i) i ≤ gspec (T i) i ∧
        bspec (T i) i ≤ gspec (T i) i ∧
        rspec (T i) i ≤ gspec (T i) i ∧
        espec (T i) i ≤ gspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ tspec i ∧
        lspec (T i) i ≤ tspec i ∧
        kspec (T i) i ≤ tspec i ∧
        bspec (T i) i ≤ tspec i ∧
        rspec (T i) i ≤ tspec i ∧
        espec (T i) i ≤ tspec i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ lspec (T i) i ∧
        tspec i ≤ lspec (T i) i ∧
        kspec (T i) i ≤ lspec (T i) i ∧
        bspec (T i) i ≤ lspec (T i) i ∧
        rspec (T i) i ≤ lspec (T i) i ∧
        espec (T i) i ≤ lspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ kspec (T i) i ∧
        tspec i ≤ kspec (T i) i ∧
        lspec (T i) i ≤ kspec (T i) i ∧
        bspec (T i) i ≤ kspec (T i) i ∧
        rspec (T i) i ≤ kspec (T i) i ∧
        espec (T i) i ≤ kspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ bspec (T i) i ∧
        tspec i ≤ bspec (T i) i ∧
        lspec (T i) i ≤ bspec (T i) i ∧
        kspec (T i) i ≤ bspec (T i) i ∧
        rspec (T i) i ≤ bspec (T i) i ∧
        espec (T i) i ≤ bspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ rspec (T i) i ∧
        tspec i ≤ rspec (T i) i ∧
        lspec (T i) i ≤ rspec (T i) i ∧
        kspec (T i) i ≤ rspec (T i) i ∧
        bspec (T i) i ≤ rspec (T i) i ∧
        espec (T i) i ≤ rspec (T i) i) ∨
      (∀ i ∈ fam, gspec (T i) i ≤ espec (T i) i ∧
        tspec i ≤ espec (T i) i ∧
        lspec (T i) i ≤ espec (T i) i ∧
        kspec (T i) i ≤ espec (T i) i ∧
        bspec (T i) i ≤ espec (T i) i ∧
        rspec (T i) i ≤ espec (T i) i) := by
  have h9 := bg8_fix_boundary_fam9_no_nonneg gspec tspec lspec kspec bspec
    espec espec rspec espec T fam
  have hL : bg9FamGainFam gspec tspec lspec kspec bspec espec espec rspec
        espec T fam =
      bg8FamGainFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show (fam.map (fun i => bg9PerCapGain gspec tspec lspec kspec bspec
        espec espec rspec espec T i)).sum =
      (fam.map (fun i =>
        bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)).sum
    have hmap := bg_map_eq_of_pointwise
      (fun i => bg9PerCapGain gspec tspec lspec kspec bspec espec espec rspec
        espec T i)
      (fun i => bg7PerCapGain gspec tspec lspec kspec bspec rspec espec T i)
      fam (by
        intro i _
        show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (bspec (T i) i) (max (espec (T i) i) (max (espec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))))) =
          max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (bspec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))
        exact bg9_max9_dup _ _ _ _ _ _ _)
    rw [hmap]
  have hR : bg9BundleGainOfFam gspec tspec lspec kspec bspec espec espec
        rspec espec T fam =
      bg8BundleGainOfFam gspec tspec lspec kspec bspec rspec espec T fam := by
    show max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => bspec (T i) i)).sum (max (fam.map (fun i => espec (T i) i)).sum (max (fam.map (fun i => espec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum)))))))) =
      max (fam.map (fun i => gspec (T i) i)).sum (max (fam.map tspec).sum (max (fam.map (fun i => lspec (T i) i)).sum (max (fam.map (fun i => kspec (T i) i)).sum (max (fam.map (fun i => bspec (T i) i)).sum (max (fam.map (fun i => rspec (T i) i)).sum ((fam.map (fun i => espec (T i) i)).sum))))))
    exact bg9_max9_dup _ _ _ _ _ _ _
  rw [hL, hR] at h9
  constructor
  · intro heq
    have h := h9.mp heq
    rcases h with h | h | h | h | h | h | h | h | h
    · left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2.2.1, (h i hi).2.2.2.2.1⟩
    · right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2.2.1, (h i hi).2.2.2.2.1⟩
    · right; right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2.2.1, (h i hi).2.2.2.2.1⟩
    · right; right; right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2.2.1, (h i hi).2.2.2.2.1⟩
    · right; right; right; right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2.2.1, (h i hi).2.2.2.2.1⟩
    · right; right; right; right; right; right
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2.2.1⟩
    · right; right; right; right; right; right
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2.2.1⟩
    · right; right; right; right; right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2.1⟩
    · right; right; right; right; right; right
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2.2.2⟩
  · intro h
    apply h9.mpr
    rcases h with h | h | h | h | h | h | h
    · left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2⟩
    · right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2⟩
    · right; right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2⟩
    · right; right; right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2⟩
    · right; right; right; right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2⟩
    · right; right; right; right; right; right; right; left
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.2, (h i hi).2.2.2.2.2⟩
    · right; right; right; right; right; right; right; right
      intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1, Rat.le_refl, Rat.le_refl, (h i hi).2.2.2.2.2⟩
#print axioms bg8_fix_boundary_fam7_no_nonneg

/-- NINE BASELINES DOMINATE SEVEN: adding beam16 and beam20
    can only raise the family gain. The seven-baseline
    Bridge UNDER-measures the nine-baseline engine, never
    over-measures it. -/
theorem bg9_famGain_ge_fam7 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec kspec b8spec b16spec b20spec rspec espec : BGTask → Nat → Rat)
    (T : Nat → BGTask) (fam : List Nat) :
    bg8FamGainFam gspec tspec lspec kspec b8spec rspec espec T fam ≤
      bg9FamGainFam gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T fam := by
  show (fam.map (fun i =>
      bg7PerCapGain gspec tspec lspec kspec b8spec rspec espec T i)).sum ≤
    (fam.map (fun i =>
      bg9PerCapGain gspec tspec lspec kspec b8spec b16spec b20spec rspec espec T i)).sum
  apply bg7_map_sum_le
  intro i _
  show max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (rspec (T i) i) ((espec (T i) i))))))) ≤
    max (gspec (T i) i) (max (tspec i) (max (lspec (T i) i) (max (kspec (T i) i) (max (b8spec (T i) i) (max (b16spec (T i) i) (max (b20spec (T i) i) (max (rspec (T i) i) ((espec (T i) i)))))))))
  grind
#print axioms bg9_famGain_ge_fam7

/-- REFUTATION — fam7 CANNOT SERVE AS THE ENGINE PLUG: on a
    one-task family where every seven-baseline spec is 0 and
    beam16 alone captures the task, the seven-baseline
    family gain is 0 while the nine-baseline gain is 1;
    likewise with beam20 alone. The gains genuinely differ,
    so no seven-baseline theorem about the family gain
    transfers to the nine-baseline engine. -/
theorem bg9_fam7_gain_ne_fam9_gain :
    bg8FamGainFam (fun _ _ => (0 : Rat)) (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
        (fun _ => (⟨[], []⟩ : BGTask)) [0] = 0 ∧
    bg9FamGainFam (fun _ _ => (0 : Rat)) (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0)
        (fun _ => (⟨[], []⟩ : BGTask)) [0] = 1 ∧
    bg9FamGainFam (fun _ _ => (0 : Rat)) (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1)
        (fun _ _ => 0) (fun _ _ => 0)
        (fun _ => (⟨[], []⟩ : BGTask)) [0] = 1 ∧
    bg8FamGainFam (fun _ _ => (0 : Rat)) (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
        (fun _ => (⟨[], []⟩ : BGTask)) [0] ≠
      bg9FamGainFam (fun _ _ => (0 : Rat)) (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0)
        (fun _ => (⟨[], []⟩ : BGTask)) [0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [bg8FamGainFam, bg7PerCapGain, bg9FamGainFam, bg9PerCapGain] <;> grind
#print axioms bg9_fam7_gain_ne_fam9_gain

/-- REFUTATION — THE PLUG IS EXACTLY THE NINE
    IDENTIFICATIONS, NEW BASELINES INCLUDED: a single failed
    beam16 identification (Lean spec 1, engine share 0)
    already breaks the family-gain equality — the
    nine-baseline family gain is 1 while the engine's sum
    over all-zero counts is 0. The 81-equation plug cannot
    be shrunk to the old 63. -/
theorem bg9_identification_load_bearing_new :
    (1 : Rat) ≠ bgSpecOf 0 3 ∧
    bg9FamGainFam (fun _ _ => (0 : Rat)) (fun _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0)
        (fun _ => (⟨[], []⟩ : BGTask)) [0] ≠
      ([0].map (fun _ =>
        bgEngGain [0, 0, 0, 0, 0, 0, 0, 0, 0] 3)).sum := by
  constructor
  · simp [bgSpecOf] <;> grind
  · simp [bg9FamGainFam, bg9PerCapGain, bgEngGain, bgListMaxNat] <;> grind
#print axioms bg9_identification_load_bearing_new


/-- REFUTATION — THE N-MODEL BOUNDARY NEEDS NONNEG AT N = 9:
    the hnn-free `bg8_fix_boundary_iffN` is FALSE at N = 9
    even on FULL-LENGTH rows. Two tasks, nine baselines, all
    gains negative: sum-of-maxes = max-of-sums = 0 (both
    floored at 0) while NO column dominates — every j fails
    within the rows. The need comes from the foldr-max-0
    floor alone, not getD padding. This is exactly why the
    transport route to `bg8_fix_boundary_fam9` carries nine
    nonneg hypotheses, and it does NOT make them
    load-bearing for the family statement, which has no
    floor (`bg8_fix_boundary_fam9_no_nonneg`). -/
theorem bg9_iffN_needs_nonneg :
    bg8SumMaxN [[(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2], [(-1 : Rat), -5, -2, -2, -2, -2, -2, -2, -2]] = 0 ∧
    bg8MaxSumN [[(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2], [(-1 : Rat), -5, -2, -2, -2, -2, -2, -2, -2]] 9 = 0 ∧
    ¬ ∃ j, j < 9 ∧ ∀ r ∈ ([[(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2], [(-1 : Rat), -5, -2, -2, -2, -2, -2, -2, -2]] : List (List Rat)),
      ∀ k, r.getD k 0 ≤ r.getD j 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bg8SumMaxN, bg8RowMax] <;> grind
  · have hr : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
    show ((List.range 9).map (bg8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2], [(-1 : Rat), -5, -2, -2, -2, -2, -2, -2, -2]])).foldr max 0 = 0
    rw [hr]
    simp [bg8ColSum, List.getD] <;> grind
  · intro h
    obtain ⟨j, hj, hdom⟩ := h
    have hj9 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
        j = 7 ∨ j = 8 := by omega
    rcases hj9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := hdom [(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2] (by simp) 1
      have h' : (-1 : Rat) ≤ -5 := h
      exact absurd h' (by decide)
    · have h := hdom [(-1 : Rat), -5, -2, -2, -2, -2, -2, -2, -2] (by simp) 0
      have h' : (-1 : Rat) ≤ -5 := h
      exact absurd h' (by decide)
    · have h := hdom [(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2] (by simp) 1
      have h' : (-1 : Rat) ≤ -2 := h
      exact absurd h' (by decide)
    · have h := hdom [(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2] (by simp) 1
      have h' : (-1 : Rat) ≤ -2 := h
      exact absurd h' (by decide)
    · have h := hdom [(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2] (by simp) 1
      have h' : (-1 : Rat) ≤ -2 := h
      exact absurd h' (by decide)
    · have h := hdom [(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2] (by simp) 1
      have h' : (-1 : Rat) ≤ -2 := h
      exact absurd h' (by decide)
    · have h := hdom [(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2] (by simp) 1
      have h' : (-1 : Rat) ≤ -2 := h
      exact absurd h' (by decide)
    · have h := hdom [(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2] (by simp) 1
      have h' : (-1 : Rat) ≤ -2 := h
      exact absurd h' (by decide)
    · have h := hdom [(-5 : Rat), -1, -2, -2, -2, -2, -2, -2, -2] (by simp) 1
      have h' : (-1 : Rat) ≤ -2 := h
      exact absurd h' (by decide)
#print axioms bg9_iffN_needs_nonneg


end BG
