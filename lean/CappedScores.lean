/-
  CappedScores.lean — Project 2, Proof Blue Team, LOOP ROUND 3.
  Target: THE CAPPED-SCORES GAP (red R14i).

  Fresh file, written from zero in this round. Standalone Lean 4.36.0,
  no Mathlib, no imports, no `sorry`, no `native_decide`.
  Every theorem carries exactly one `#print axioms` line.
  Does NOT edit BundleJoint.lean (v3 frozen) or any other file.

  THE GAP (verification-bundle.md §1.4, red R14i):
  blue's `bjJ` in BundleJoint.lean is an UNCAPPED sum over Rat, while
  the program reports scores in [0,1]. Red proved
  `red2_bj_capped_loaded_joint_ties`: capped joint ties 9 = 9 for
  L = 0 vs 5. No theorem bridged the joint ranking to the capped
  [0,1] scores. This file closes that gap — in BOTH directions.

  THE MODEL (faithful to red / G1, and to the program):
  * The latent model is blue's additive one, copied here standalone:
    perf i = load i * L + spec i, bundle [0..8], uncapped joint J.
  * The program's reporting step is EXACTLY red's / G1's cap
    (`gtCap`, `bqCap`, `jqCap`): `csCap x = if 1 ≤ x then 1 else x`
    — cap each capability at 1, then sum. The program's per-item
    scores are in [0,1] by construction (economy ratio ≤ 1, else 0,
    engine/verify.py); the cap models the reporting of a latent
    performance as a [0,1] score. The capped joint is the sum over
    the nine capabilities (range [0,9]); the capped average is
    Jcap / 9 (range [0,1], the program's scale).
  * The literal "[0,1]" reading is ALSO formalised (§8): the
    two-sided clamp `csClamp` (floor at 0 as well as cap at 1).
    The one-sided cap and the two-sided clamp differ exactly at
    the floor, and the file proves where each one breaks.

  VERDICTS (each is a Lean theorem in this file):
  * BELOW THE CAP — PROVEN, FINAL (`cs_capped_bound_unit`,
    `cs_capped_ranking_below_cap`): if every bundle performance is
    ≤ 1, the capped joint EQUALS the uncapped joint, so blue's
    conditional bound (J pins 9L within 9ε) and ranking transfer
    verbatim. The premise is "≤ 1", non-strict: cap(1) = 1.
  * GAP RANKING WITHOUT BELOW-CAP — PROVEN, FINAL
    (`cs_capped_ranking_gap`): the capped ranking survives capping
    with the SAME 9ε threshold — a capped gap strictly above 9ε
    ranks L correctly under unit loads + specs in [0,ε], with NO
    below-cap premise at all. Capping is monotone and 1-Lipschitz
    (`cs_cap_mono`, `cs_cap_sub_le`), so it can shrink a gap but
    never reverse one larger than 9ε. This is the surprise: the
    ranking is sturdier than the bound.
  * BOUND / LEVEL — REFUTED for capped scores, FINAL
    (`cs_capped_lower_bound`, `cs_capped_no_upper_bound`,
    `cs_capped_ties_arbitrary_gap`, `cs_capped_max_any_L`,
    `cs_capped_perfect_zero_L`, `cs_cap_breaks_upper_bound_arbitrarily_close`):
    capping preserves ONLY the lower pin (Jcap − 9ε ≤ 9L). There is
    NO finite upper bound: a capped joint of 9 (perfect) is
    compatible with ANY L ≥ 1, and with L = 0; behind one capped
    score the hidden L-gap can be ANY non-negative rational. The
    capped score gives a floor on L, never a ceiling.
  * RESOLUTION — PROVEN EXACT, FINAL (`cs_capped_resolution_tight`,
    `cs_capped_reversal_in_spec_bound`,
    `cs_capped_gap_any_below_nine`): below the 9ε threshold the
    capped ranking CAN reverse — for EVERY gap 9u with u < ε (and
    u < 1) there are models inside the conditional premises whose
    capped scores differ by exactly 9u while L reverses; and a
    capped gap of ANY size d < 9 can reverse (with ε = 1). The 9ε
    threshold is exactly tight for capped scores too.
  * BOUNDARY TIGHT AT THE CAP — PROVEN, FINAL (`cs_cap_eq_iff`,
    `cs_cap_breaks_upper_bound_arbitrarily_close`): cap(x) = x
    iff x ≤ 1 — that is the exact boundary. Perfs exceeding the
    cap by an arbitrarily small δ/2 already break the upper bound
    (L = 1 + δ/2, spec 0: Jcap = 9 < 9L). Below-cap cannot be
    weakened at all.
  * AVERAGE — PROVEN (`cs_capped_avg_range`,
    `cs_capped_avg_ties`, `cs_capped_avg_ranking_gap`): the capped
    average lives in [0,1], ties 1 = 1 for L = 0 vs 5, and ranks
    correctly on a gap above ε — the average is the sum scaled.
  * PER-TEST CAPPED SCORES — PROVEN (`cs_capped_partition`,
    `cs_capped_test_ties`): the capped joint is the sum of the
    three capped test scores, and each capped test ties 3 = 3 for
    L = 0 vs 5. The cap destroys the ranking test by test, not
    only jointly.
  * TWO-SIDED CLAMP — PROVEN + REFUTED (`cs_clamp_eq_iff`,
    `cs_clamp_eq_cap_of_nonneg`, `cs_clamped_eq_capped_of_nonneg`,
    `cs_clamp_ranking`, `cs_clamp_floor_ties`): clamp(x) = x iff
    0 ≤ x ≤ 1. Above 0 the clamp IS the cap, so all cap results
    transfer; below 0 the floor destroys a second channel — for
    EVERY δ > 0, models with perfs ≥ −δ tie at clamped joint 0
    with L differing by δ. The clamp needs BOTH bounds; the cap
    needs only the upper one.
  * RED R14i REPRODUCED (`cs_capped_ties`): capped joint 9 = 9,
    L 0 vs 5 — red's counterexample, re-proved in this file's own
    model. It stands, and it is now bounded by the theorems above:
    the tie is a below-threshold phenomenon (gap 0 < 9ε), not a
    refutation of capped ranking above 9ε.

  HONESTY: as in BundleJoint.lean, the additive model is a
  DEFINITION of the model class, not an empirical finding. Whether
  real models and the real program fit it — unit loads, ε-bounded
  specs, perfs below the cap — is EMPIRICAL (§9, axioms used by NO
  theorem). No theorem here mentions a real model. In particular
  the program's per-item scores are ALREADY in [0,1] by
  construction, so the cap in this file models the latent→reported
  step, not a second capping inside the program; the correspondence
  of the Lean capped joint (sum over 9 capabilities) to the
  program's aggregation over items is OPEN, as is every empirical
  premise.
-/

namespace CS

/-! ## §0. The capped model: blue's joint object + the program's cap. -/

/-- A model's joint state (same as blue's `BJState`, standalone here). -/
structure CSState where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat

/-- Performance in capability `i`: loading times shared factor plus
    the capability-specific factor. -/
def csPerf (st : CSState) (i : Nat) : Rat := st.load i * st.L + st.spec i

/-- Uncapped score over a list of capability indices. -/
def csScore (st : CSState) (idxs : List Nat) : Rat := (idxs.map (csPerf st)).sum

/-- Total loading / total specific factor of a list. -/
def csLoadSum (st : CSState) (idxs : List Nat) : Rat := (idxs.map st.load).sum
def csSpecSum (st : CSState) (idxs : List Nat) : Rat := (idxs.map st.spec).sum

/-- The bundle: all nine capabilities together, ONE joint object. -/
def csBundle : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The three program tests, partitioning the bundle. -/
def csDrawIdx : List Nat := [0, 1, 2]
def csRuleIdx : List Nat := [3, 4, 5]
def csRevIdx : List Nat := [6, 7, 8]

/-- The UNCAPPED joint score (blue's `bjJ`). -/
def csJ (st : CSState) : Rat := csScore st csBundle

/-- The program's cap (exactly `gtCap` / `bqCap` / `jqCap`):
    scores are capped at 1. One-sided: no floor at 0. -/
def csCap (x : Rat) : Rat := if 1 ≤ x then 1 else x

/-- Capped sum over a list: cap each performance at 1, then sum. -/
def csCappedSum (st : CSState) (idxs : List Nat) : Rat :=
  (idxs.map (fun i => csCap (csPerf st i))).sum

/-- The CAPPED joint score: cap each of the nine, then sum (range [0,9]
    when performances are non-negative). -/
def csJCapped (st : CSState) : Rat := csCappedSum st csBundle

/-- The three capped test scores (each a sum of three capped
    performances, range [0,3] when non-negative). -/
def csDrawCap (st : CSState) : Rat := csCappedSum st csDrawIdx
def csRuleCap (st : CSState) : Rat := csCappedSum st csRuleIdx
def csRevCap (st : CSState) : Rat := csCappedSum st csRevIdx

/-- The capped joint AVERAGE: the program's [0,1] scale. -/
def csJAvgCapped (st : CSState) : Rat := csJCapped st / 9

/-- The two-sided clamp: the literal "[0,1]" reporting step —
    floor at 0 as well as cap at 1. -/
def csClamp (x : Rat) : Rat := if x ≤ 0 then 0 else if 1 ≤ x then 1 else x

/-- Clamped sum over a list, and the clamped joint score. -/
def csClampedSum (st : CSState) (idxs : List Nat) : Rat :=
  (idxs.map (fun i => csClamp (csPerf st i))).sum

def csJClamped (st : CSState) : Rat := csClampedSum st csBundle

/-! ## §1. Cap lemmas + list-sum helpers (steps inside the proofs). -/

/-- The cap is the identity at and above the cap value... in the
    form used below: at 1 and above it returns 1. -/
theorem cs_cap_of_ge_one (x : Rat) (h : 1 ≤ x) : csCap x = 1 := by
  unfold csCap
  rw [ite_eq_left h]
#print axioms cs_cap_of_ge_one

/-- Below the cap the cap does nothing. -/
theorem cs_cap_of_lt_one (x : Rat) (h : x < 1) : csCap x = x := by
  unfold csCap
  rw [ite_eq_right (by grind : ¬ 1 ≤ x)]
#print axioms cs_cap_of_lt_one

/-- The cap is the identity exactly up to 1 (non-strict: cap 1 = 1). -/
theorem cs_cap_eq_of_le_one (x : Rat) (h : x ≤ 1) : csCap x = x := by
  unfold csCap
  split
  · grind
  · rfl
#print axioms cs_cap_eq_of_le_one

/-- BOUNDARY, EXACT: cap(x) = x iff x ≤ 1. The below-cap premise
    cannot be weakened past 1: just above 1 the cap bites. -/
theorem cs_cap_eq_iff (x : Rat) : csCap x = x ↔ x ≤ 1 := by
  constructor
  · intro h
    by_cases h1 : 1 ≤ x
    · have h2 := cs_cap_of_ge_one x h1
      rw [h2] at h
      grind
    · grind
  · intro h
    exact cs_cap_eq_of_le_one x h
#print axioms cs_cap_eq_iff

/-- Capping never increases a score. -/
theorem cs_cap_le (x : Rat) : csCap x ≤ x := by
  unfold csCap
  split <;> grind
#print axioms cs_cap_le

/-- A capped score is at most 1. -/
theorem cs_cap_le_one (x : Rat) : csCap x ≤ 1 := by
  unfold csCap
  split <;> grind
#print axioms cs_cap_le_one

/-- Capping a non-negative score stays non-negative. -/
theorem cs_cap_nonneg_of_nonneg (x : Rat) (h : 0 ≤ x) : 0 ≤ csCap x := by
  unfold csCap
  by_cases h1 : 1 ≤ x
  · rw [ite_eq_left h1]
    grind
  · rw [ite_eq_right h1]
    exact h
#print axioms cs_cap_nonneg_of_nonneg

/-- The cap is monotone non-decreasing. -/
theorem cs_cap_mono (a b : Rat) (h : a ≤ b) : csCap a ≤ csCap b := by
  unfold csCap
  split <;> split <;> grind
#print axioms cs_cap_mono

/-- The cap is 1-Lipschitz: it shrinks differences, never grows them.
    This is the lemma the capped gap ranking is proved from. -/
theorem cs_cap_sub_le (a b : Rat) (h : b ≤ a) : csCap a - csCap b ≤ a - b := by
  unfold csCap
  split <;> split <;> grind
#print axioms cs_cap_sub_le

/-- Pointwise-equal lists have equal sums. -/
theorem cs_map_sum_congr (f g : Nat → Rat) (idxs : List Nat)
    (h : ∀ i ∈ idxs, f i = g i) :
    (idxs.map f).sum = (idxs.map g).sum := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : f i = g i := h i (by simp)
    have hr : ∀ j ∈ idxs, f j = g j := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons]
    rw [hi, ih2]
#print axioms cs_map_sum_congr

/-- Pointwise ≤ gives sum ≤. -/
theorem cs_map_sum_le_map (f g : Nat → Rat) (idxs : List Nat)
    (h : ∀ i ∈ idxs, f i ≤ g i) :
    (idxs.map f).sum ≤ (idxs.map g).sum := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : f i ≤ g i := h i (by simp)
    have hr : ∀ j ∈ idxs, f j ≤ g j := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons]
    grind
#print axioms cs_map_sum_le_map

/-- The difference of two sums is at most length × ε when every
    pointwise difference is at most ε. -/
theorem cs_map_sum_sub_le (f g : Nat → Rat) (idxs : List Nat) (ε : Rat)
    (h : ∀ i ∈ idxs, f i - g i ≤ ε) :
    (idxs.map f).sum - (idxs.map g).sum ≤ (idxs.length : Rat) * ε := by
  induction idxs with
  | nil =>
    show (0 : Rat) - 0 ≤ 0 * ε
    grind
  | cons i idxs ih =>
    have hi : f i - g i ≤ ε := h i (by simp)
    have hr : ∀ j ∈ idxs, f j - g j ≤ ε := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    grind
#print axioms cs_map_sum_sub_le

/-- A sum of terms each ≤ c is at most length × c. -/
theorem cs_map_sum_le_const (f : Nat → Rat) (idxs : List Nat) (c : Rat)
    (h : ∀ i ∈ idxs, f i ≤ c) :
    (idxs.map f).sum ≤ (idxs.length : Rat) * c := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : f i ≤ c := h i (by simp)
    have hr : ∀ j ∈ idxs, f j ≤ c := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    grind
#print axioms cs_map_sum_le_const

/-- A sum of non-negative terms is non-negative. -/
theorem cs_map_sum_nonneg (f : Nat → Rat) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 0 ≤ f i) :
    0 ≤ (idxs.map f).sum := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : 0 ≤ f i := h i (by simp)
    have hr : ∀ j ∈ idxs, 0 ≤ f j := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons]
    grind
#print axioms cs_map_sum_nonneg

/-- A sum of constant terms is length × the constant. -/
theorem cs_map_const_sum (f : Nat → Rat) (idxs : List Nat) (c : Rat)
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
#print axioms cs_map_const_sum

/-- A capped sum of constant capped value is length × that value. -/
theorem cs_capped_sum_const (st : CSState) (idxs : List Nat) (d : Rat)
    (h : ∀ i ∈ idxs, csCap (csPerf st i) = d) :
    csCappedSum st idxs = (idxs.length : Rat) * d := by
  exact cs_map_const_sum _ _ _ h
#print axioms cs_capped_sum_const

/-- A clamped sum of constant clamped value is length × that value. -/
theorem cs_clamped_sum_const (st : CSState) (idxs : List Nat) (d : Rat)
    (h : ∀ i ∈ idxs, csClamp (csPerf st i) = d) :
    csClampedSum st idxs = (idxs.length : Rat) * d := by
  exact cs_map_const_sum _ _ _ h
#print axioms cs_clamped_sum_const

/-- Capped sum when every performance in the list equals one constant. -/
theorem cs_capped_sum_of_const_perf (st : CSState) (idxs : List Nat) (c d : Rat)
    (hperf : ∀ i ∈ idxs, csPerf st i = c) (hcap : csCap c = d) :
    csCappedSum st idxs = (idxs.length : Rat) * d :=
  cs_capped_sum_const st idxs d (fun i hi => by rw [hperf i hi]; exact hcap)
#print axioms cs_capped_sum_of_const_perf

/-- Clamped sum when every performance in the list equals one constant. -/
theorem cs_clamped_sum_of_const_perf (st : CSState) (idxs : List Nat) (c d : Rat)
    (hperf : ∀ i ∈ idxs, csPerf st i = c) (hclamp : csClamp c = d) :
    csClampedSum st idxs = (idxs.length : Rat) * d :=
  cs_clamped_sum_const st idxs d (fun i hi => by rw [hperf i hi]; exact hclamp)
#print axioms cs_clamped_sum_of_const_perf

/-- Capped joint score when every bundle performance equals one constant. -/
theorem cs_capped_of_const_perf (st : CSState) (c d : Rat)
    (hperf : ∀ i, csPerf st i = c) (hcap : csCap c = d) :
    csJCapped st = 9 * d := by
  have h1 := cs_capped_sum_const st csBundle d (fun i _ => by rw [hperf i]; exact hcap)
  have hlen : (csBundle.length : Rat) = 9 := by simp [csBundle]
  rw [hlen] at h1
  show csCappedSum st csBundle = 9 * d
  exact h1
#print axioms cs_capped_of_const_perf

/-- Clamped joint score when every bundle performance equals one constant. -/
theorem cs_clamped_of_const_perf (st : CSState) (c d : Rat)
    (hperf : ∀ i, csPerf st i = c) (hclamp : csClamp c = d) :
    csJClamped st = 9 * d := by
  have h1 := cs_clamped_sum_const st csBundle d (fun i _ => by rw [hperf i]; exact hclamp)
  have hlen : (csBundle.length : Rat) = 9 := by simp [csBundle]
  rw [hlen] at h1
  show csClampedSum st csBundle = 9 * d
  exact h1
#print axioms cs_clamped_of_const_perf

/-! ## §2. The uncapped joint bound, re-proved standalone (the base
    the capped transfer is proved from; same shape as BundleJoint.lean,
    every proof compiled in THIS file). -/

/-- JOINT DECOMPOSITION: a joint score over any list is its total
    loading times L plus its total specific factor. -/
theorem csScore_decomp (st : CSState) (idxs : List Nat) :
    csScore st idxs = csLoadSum st idxs * st.L + csSpecSum st idxs := by
  induction idxs with
  | nil => simp only [csScore, csLoadSum, csSpecSum, List.map_nil, List.sum_nil]; grind
  | cons i idxs ih =>
    simp only [csScore, csLoadSum, csSpecSum, List.map_cons, List.sum_cons, csPerf] at *
    rw [ih]
    grind
#print axioms csScore_decomp

/-- The total specific factor of a list is non-negative when every
    specific factor in the list is. -/
theorem csSpecSum_nonneg (st : CSState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 0 ≤ st.spec i) :
    0 ≤ csSpecSum st idxs := by
  induction idxs with
  | nil => simp [csSpecSum]
  | cons i idxs ih =>
    simp only [csSpecSum, List.map_cons, List.sum_cons] at *
    have hi : 0 ≤ st.spec i := h i (by simp)
    have hr : ∀ j ∈ idxs, 0 ≤ st.spec j := fun j hj => h j (by simp [hj])
    grind
#print axioms csSpecSum_nonneg

/-- The total specific factor of a list is at most length × ε when
    every specific factor in the list is at most ε. -/
theorem csSpecSum_le (st : CSState) (idxs : List Nat) (ε : Rat)
    (h : ∀ i ∈ idxs, st.spec i ≤ ε) :
    csSpecSum st idxs ≤ (idxs.length : Rat) * ε := by
  induction idxs with
  | nil => simp [csSpecSum]
  | cons i idxs ih =>
    simp only [csSpecSum, List.map_cons, List.sum_cons] at *
    have hi : st.spec i ≤ ε := h i (by simp)
    have hr : ∀ j ∈ idxs, st.spec j ≤ ε := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms csSpecSum_le

/-- If every loading in the list is 1, the total loading is the length. -/
theorem csLoadSum_unit (st : CSState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, st.load i = 1) :
    csLoadSum st idxs = (idxs.length : Rat) := by
  induction idxs with
  | nil => simp [csLoadSum]
  | cons i idxs ih =>
    simp only [csLoadSum, List.map_cons, List.sum_cons] at *
    have hi : st.load i = 1 := h i (by simp)
    have hr : ∀ j ∈ idxs, st.load j = 1 := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms csLoadSum_unit

/-- JOINT BOUND, GENERAL: the (uncapped) joint score pins the LOADED
    latent factor `W * L` within 9·ε. Division-free. -/
theorem cs_joint_bound_general (st : CSState) (ε : Rat)
    (hspec : ∀ i ∈ csBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    csJ st - 9 * ε ≤ csLoadSum st csBundle * st.L ∧
    csLoadSum st csBundle * st.L ≤ csJ st := by
  have hdec : csJ st = csLoadSum st csBundle * st.L + csSpecSum st csBundle :=
    csScore_decomp st csBundle
  have hS0 := csSpecSum_nonneg st csBundle (fun i hi => (hspec i hi).1)
  have hS9 := csSpecSum_le st csBundle ε (fun i hi => (hspec i hi).2)
  have hlenR : (csBundle.length : Rat) = 9 := by simp [csBundle]
  rw [hlenR] at hS9
  grind
#print axioms cs_joint_bound_general

/-- JOINT BOUND, UNIT LOADINGS: if every bundle loading is 1 and every
    bundle specific factor lies in [0, ε], the (uncapped) joint score
    pins 9·L within 9·ε. -/
theorem cs_joint_bound_unit (st : CSState) (ε : Rat)
    (hload : ∀ i ∈ csBundle, st.load i = 1)
    (hspec : ∀ i ∈ csBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    csJ st - 9 * ε ≤ 9 * st.L ∧ 9 * st.L ≤ csJ st := by
  have hgen := cs_joint_bound_general st ε hspec
  have _hW := csLoadSum_unit st csBundle hload
  have hlenR : (csBundle.length : Rat) = 9 := by simp [csBundle]
  rw [hlenR] at _hW
  grind
#print axioms cs_joint_bound_unit

/-! ## §3. Below the cap: the capped joint IS the uncapped joint, so
    blue's conditional bound and ranking transfer verbatim. -/

/-- BELOW-CAP IDENTITY: if every bundle performance is ≤ 1, capping
    changes nothing — the capped joint equals the uncapped joint.
    The premise is "≤ 1", non-strict, because cap(1) = 1. -/
theorem cs_capped_eq_of_le_one (st : CSState)
    (h : ∀ i ∈ csBundle, csPerf st i ≤ 1) :
    csJCapped st = csJ st := by
  show (csBundle.map (fun i => csCap (csPerf st i))).sum =
    (csBundle.map (csPerf st)).sum
  exact cs_map_sum_congr _ _ _ (fun i hi => cs_cap_eq_of_le_one _ (h i hi))
#print axioms cs_capped_eq_of_le_one

/-- CAPPED BOUND, BELOW THE CAP, FINAL: under unit loads + specs in
    [0,ε] + every bundle performance ≤ 1, the CAPPED joint score pins
    9·L within 9·ε — the exact bridge from blue's ranking to the
    program's [0,1] numbers. The below-cap premise is load-bearing
    (see §5: without it the upper half fails). -/
theorem cs_capped_bound_unit (st : CSState) (ε : Rat)
    (hload : ∀ i ∈ csBundle, st.load i = 1)
    (hspec : ∀ i ∈ csBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε)
    (hcap : ∀ i ∈ csBundle, csPerf st i ≤ 1) :
    csJCapped st - 9 * ε ≤ 9 * st.L ∧ 9 * st.L ≤ csJCapped st := by
  rw [cs_capped_eq_of_le_one st hcap]
  exact cs_joint_bound_unit st ε hload hspec
#print axioms cs_capped_bound_unit

/-- CAPPED RANKING, BELOW THE CAP, FINAL: under the same premises for
    both models, a capped joint gap strictly above 9·ε ranks L
    correctly. -/
theorem cs_capped_ranking_below_cap (st₁ st₂ : CSState) (ε : Rat)
    (hload₁ : ∀ i ∈ csBundle, st₁.load i = 1)
    (hspec₁ : ∀ i ∈ csBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε)
    (hload₂ : ∀ i ∈ csBundle, st₂.load i = 1)
    (hspec₂ : ∀ i ∈ csBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε)
    (hcap₁ : ∀ i ∈ csBundle, csPerf st₁ i ≤ 1)
    (hcap₂ : ∀ i ∈ csBundle, csPerf st₂ i ≤ 1)
    (hgap : csJCapped st₂ + 9 * ε < csJCapped st₁) :
    st₂.L < st₁.L := by
  have hb₁ := cs_capped_bound_unit st₁ ε hload₁ hspec₁ hcap₁
  have hb₂ := cs_capped_bound_unit st₂ ε hload₂ hspec₂ hcap₂
  grind
#print axioms cs_capped_ranking_below_cap

/-! ## §4. Capping without below-cap: the ranking survives, the
    bound does not. The cap is monotone and 1-Lipschitz, so it can
    shrink a gap but never reverse one larger than 9ε. -/

/-- CAPPED LOWER BOUND ONLY, FINAL: under unit loads + specs in
    [0,ε], with NO below-cap premise, the capped joint still pins L
    from BELOW (Jcap − 9ε ≤ 9L). The upper half is what capping
    destroys — see `cs_capped_no_upper_bound` in §5. -/
theorem cs_capped_lower_bound (st : CSState) (ε : Rat)
    (hload : ∀ i ∈ csBundle, st.load i = 1)
    (hspec : ∀ i ∈ csBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    csJCapped st - 9 * ε ≤ 9 * st.L := by
  have hb := cs_joint_bound_unit st ε hload hspec
  have hle : csJCapped st ≤ csJ st := by
    show (csBundle.map (fun i => csCap (csPerf st i))).sum ≤
      (csBundle.map (csPerf st)).sum
    exact cs_map_sum_le_map _ _ _ (fun i _ => cs_cap_le _)
  grind
#print axioms cs_capped_lower_bound

/-- CAPPED RANKING, NO BELOW-CAP NEEDED, FINAL — the headline
    positive result: under unit loads + specs in [0,ε] for BOTH
    models, a capped joint gap strictly above 9·ε ranks L correctly,
    with no premise that scores sit below the cap. Proof: per
    capability, cap shrinks the difference by at most ε (monotone
    case, or the 1-Lipschitz case), so the capped difference is at
    most 9ε whenever L₁ ≤ L₂; contraposition gives the ranking. -/
theorem cs_capped_ranking_gap (st₁ st₂ : CSState) (ε : Rat) (hε : 0 ≤ ε)
    (hload₁ : ∀ i ∈ csBundle, st₁.load i = 1)
    (hspec₁ : ∀ i ∈ csBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε)
    (hload₂ : ∀ i ∈ csBundle, st₂.load i = 1)
    (hspec₂ : ∀ i ∈ csBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε)
    (hgap : csJCapped st₂ + 9 * ε < csJCapped st₁) :
    st₂.L < st₁.L := by
  apply Classical.byContradiction
  intro hlt
  have hle : st₁.L ≤ st₂.L := by grind
  have hcomp : ∀ i ∈ csBundle,
      csCap (csPerf st₁ i) - csCap (csPerf st₂ i) ≤ ε := by
    intro i hi
    have hl1 := hload₁ i hi
    have hs1 := hspec₁ i hi
    have hl2 := hload₂ i hi
    have hs2 := hspec₂ i hi
    by_cases hle : csPerf st₂ i ≤ csPerf st₁ i
    · have hperf : csPerf st₁ i - csPerf st₂ i ≤ ε := by
        simp only [csPerf, hl1, hl2]
        grind
      have hsub := cs_cap_sub_le (csPerf st₁ i) (csPerf st₂ i) hle
      grind
    · have hle' : csPerf st₁ i ≤ csPerf st₂ i := by grind
      have hmono := cs_cap_mono (csPerf st₁ i) (csPerf st₂ i) hle'
      grind
  have hsum := cs_map_sum_sub_le
    (fun i => csCap (csPerf st₁ i)) (fun i => csCap (csPerf st₂ i)) csBundle ε hcomp
  have hlen : (csBundle.length : Rat) = 9 := by simp [csBundle]
  rw [hlen] at hsum
  simp only [csJCapped, csCappedSum] at hgap hsum
  grind
#print axioms cs_capped_ranking_gap

/-! ## §5. Refutations: what capping destroys (the level / upper bound). -/

/-- Capped joint 9 for a model with all performances ≥ 1 and no
    specific factor — the workhorse for the refutations below. -/
theorem cs_capped_all_one (L : Rat) (hL : 1 ≤ L) :
    csJCapped ⟨L, fun _ => 0, fun _ => 1⟩ = 9 := by
  have hJ := cs_capped_of_const_perf ⟨L, fun _ => 0, fun _ => 1⟩ L 1
    (fun i => by simp [csPerf]; grind) (cs_cap_of_ge_one L hL)
  exact hJ.trans (by grind)
#print axioms cs_capped_all_one

/-- RED R14i REPRODUCED, FINAL: the capped joint score ties 9 = 9
    for L = 0 (spec 10) vs L = 5 (spec 0), unit loads. Red's
    counterexample stands in this file's own model. -/
theorem cs_capped_ties :
    csJCapped ⟨0, fun _ => 10, fun _ => 1⟩ = 9 ∧
    csJCapped ⟨5, fun _ => 0, fun _ => 1⟩ = 9 ∧
    (⟨0, fun _ => 10, fun _ => 1⟩ : CSState).L <
      (⟨5, fun _ => 0, fun _ => 1⟩ : CSState).L := by
  have hJ1 : csJCapped ⟨0, fun _ => 10, fun _ => 1⟩ = 9 * 1 :=
    cs_capped_of_const_perf _ 10 1 (fun i => by simp [csPerf]; grind)
      (cs_cap_of_ge_one 10 (by grind))
  have hJ2 : csJCapped ⟨5, fun _ => 0, fun _ => 1⟩ = 9 * 1 :=
    cs_capped_of_const_perf _ 5 1 (fun i => by simp [csPerf]; grind)
      (cs_cap_of_ge_one 5 (by grind))
  refine ⟨hJ1.trans (by grind), hJ2.trans (by grind), by show (0 : Rat) < 5; grind⟩
#print axioms cs_capped_ties

/-- TIES WITH ARBITRARY GAP, FINAL: for EVERY non-negative rational N,
    two models inside the conditional premises (unit loads, specs in
    [0,ε]) have IDENTICAL capped joint scores and differ in L by
    exactly N. Behind one capped score the hidden L-gap is unbounded. -/
theorem cs_capped_ties_arbitrary_gap (N : Rat) (hN : 0 ≤ N) (ε : Rat) (hε : 0 ≤ ε) :
    ∃ st₁ st₂ : CSState,
      (∀ i ∈ csBundle, st₁.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε) ∧
      (∀ i ∈ csBundle, st₂.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε) ∧
      csJCapped st₁ = csJCapped st₂ ∧ st₂.L - st₁.L = N := by
  refine ⟨⟨1, fun _ => 0, fun _ => 1⟩, ⟨1 + N, fun _ => 0, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨(by grind), hε⟩
  · intro i _; rfl
  · intro i _; exact ⟨(by grind), hε⟩
  · rw [cs_capped_all_one 1 ((by grind)), cs_capped_all_one (1 + N) (by grind)]
  · show (1 + N) - 1 = N; grind
#print axioms cs_capped_ties_arbitrary_gap

/-- PERFECT CAPPED SCORE, ANY LEVEL, FINAL: for EVERY L₀ ≥ 1 there is
    a model with that L, unit loads, specs 0, and capped joint 9.
    A perfect capped score certifies no level of L. -/
theorem cs_capped_max_any_L (L₀ : Rat) (hL₀ : 1 ≤ L₀) :
    ∃ st : CSState, st.L = L₀ ∧ (∀ i ∈ csBundle, st.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st.spec i ∧ st.spec i ≤ 1) ∧ csJCapped st = 9 := by
  refine ⟨⟨L₀, fun _ => 0, fun _ => 1⟩, rfl, ?_, ?_, cs_capped_all_one L₀ hL₀⟩
  · intro i _; rfl
  · intro i _; exact ⟨(by grind), by grind⟩
#print axioms cs_capped_max_any_L

/-- NO UPPER BOUND, FINAL: for EVERY K there is a model inside the
    conditional premises (unit loads, specs in [0,1]) whose capped
    joint is 9 while 9L exceeds it by more than K. The capped score
    gives NO finite upper bound on L whatsoever. -/
theorem cs_capped_no_upper_bound (K : Rat) :
    ∃ st : CSState, (∀ i ∈ csBundle, st.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st.spec i ∧ st.spec i ≤ 1) ∧
      csJCapped st = 9 ∧ 9 * st.L > csJCapped st + K := by
  by_cases hK : 0 ≤ K
  · obtain ⟨st, hL, hload, hspec, hJ⟩ := cs_capped_max_any_L (K + 2) (by grind)
    refine ⟨st, hload, hspec, hJ, ?_⟩
    rw [hJ, hL]
    grind
  · obtain ⟨st, hL, hload, hspec, hJ⟩ := cs_capped_max_any_L 1 ((by grind))
    refine ⟨st, hload, hspec, hJ, ?_⟩
    rw [hJ, hL]
    grind
#print axioms cs_capped_no_upper_bound

/-- PERFECT CAPPED SCORE WITH L = 0, FINAL: a model with zero general
    intelligence, unit loads, specs in [0,1], scores a perfect capped
    joint 9. The capped level claim is refuted in its strongest form. -/
theorem cs_capped_perfect_zero_L :
    ∃ st : CSState, (∀ i ∈ csBundle, st.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st.spec i ∧ st.spec i ≤ 1) ∧
      csJCapped st = 9 ∧ st.L = 0 := by
  refine ⟨⟨0, fun _ => 1, fun _ => 1⟩, ?_, ?_, ?_, rfl⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, (by grind)⟩
  · have hJ := cs_capped_of_const_perf ⟨0, fun _ => 1, fun _ => 1⟩ 1 1
      (fun i => by simp [csPerf]; grind) (cs_cap_eq_of_le_one 1 ((by grind)))
    exact hJ.trans (by grind)
#print axioms cs_capped_perfect_zero_L

/-- REVERSAL INSIDE THE CONDITIONAL PREMISES, FINAL: for every
    ε with 0 < ε ≤ 1 there are two models with unit loads and specs
    in [0,ε] whose capped joint STRICTLY reverses L (higher capped
    scorer has lower L). The [0,ε] + unit-load premises alone do NOT
    save the capped ranking — the gap must exceed 9ε (§4), and here
    it is 9ε/2. -/
theorem cs_capped_reversal_in_spec_bound (ε : Rat) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ st₁ st₂ : CSState,
      (∀ i ∈ csBundle, st₁.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε) ∧
      (∀ i ∈ csBundle, st₂.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε) ∧
      csJCapped st₂ < csJCapped st₁ ∧ st₁.L < st₂.L := by
  have hε0 : 0 ≤ ε := (by grind)
  refine ⟨⟨0, fun _ => ε, fun _ => 1⟩, ⟨ε / 2, fun _ => 0, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨hε0, (by grind)⟩
  · intro i _; rfl
  · intro i _; exact ⟨(by grind), hε0⟩
  · have hJ1 : csJCapped ⟨0, fun _ => ε, fun _ => 1⟩ = 9 * ε :=
      cs_capped_of_const_perf _ ε ε (fun i => by simp [csPerf]; grind)
        (cs_cap_eq_of_le_one ε hε1)
    have hJ2 : csJCapped ⟨ε / 2, fun _ => 0, fun _ => 1⟩ = 9 * (ε / 2) :=
      cs_capped_of_const_perf _ (ε / 2) (ε / 2) (fun i => by simp [csPerf]; grind)
        (cs_cap_eq_of_le_one (ε / 2) (by grind))
    rw [hJ1, hJ2]
    grind
  · show (0 : Rat) < ε / 2; grind
#print axioms cs_capped_reversal_in_spec_bound

/-- ANY CAPPED GAP BELOW 9 CAN REVERSE, FINAL: for every d with
    0 < d < 9 there are two models inside the conditional premises
    (unit loads, specs in [0,1]) whose capped scores differ by
    EXACTLY d while L reverses. No capped-gap threshold below 9
    ranks correctly; only a gap above 9ε (here 9) is safe (§4). -/
theorem cs_capped_gap_any_below_nine (d : Rat) (hd0 : 0 < d) (hd9 : d < 9) :
    ∃ st₁ st₂ : CSState,
      (∀ i ∈ csBundle, st₁.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ 1) ∧
      (∀ i ∈ csBundle, st₂.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ 1) ∧
      csJCapped st₁ = csJCapped st₂ + d ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => 1, fun _ => 1⟩, ⟨1 - d / 9, fun _ => 0, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, (by grind)⟩
  · intro i _; rfl
  · intro i _; exact ⟨(by grind), by grind⟩
  · have hJ1 : csJCapped ⟨0, fun _ => 1, fun _ => 1⟩ = 9 * 1 :=
      cs_capped_of_const_perf _ 1 1 (fun i => by simp [csPerf]; grind)
        (cs_cap_eq_of_le_one 1 ((by grind)))
    have hJ2 : csJCapped ⟨1 - d / 9, fun _ => 0, fun _ => 1⟩ = 9 * (1 - d / 9) :=
      cs_capped_of_const_perf _ (1 - d / 9) (1 - d / 9) (fun i => by simp [csPerf]; grind)
        (cs_cap_eq_of_le_one (1 - d / 9) (by grind))
    rw [hJ1, hJ2]
    grind
  · show (0 : Rat) < 1 - d / 9; grind
#print axioms cs_capped_gap_any_below_nine

/-- BOUNDARY TIGHT AT THE CAP, FINAL: for EVERY δ > 0 there is a model
    with unit loads, specs 0, and every performance exceeding the cap
    by at most δ/2 — arbitrarily close above the cap — whose 9L
    already exceeds its capped joint score. The upper half of the
    joint bound fails the moment any performance passes 1, however
    slightly. Below-cap cannot be weakened at all. -/
theorem cs_cap_breaks_upper_bound_arbitrarily_close (δ : Rat) (hδ : 0 < δ) :
    ∃ st : CSState, (∀ i ∈ csBundle, st.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st.spec i ∧ st.spec i ≤ 0) ∧
      (∀ i ∈ csBundle, csPerf st i ≤ 1 + δ) ∧
      9 * st.L > csJCapped st := by
  refine ⟨⟨1 + δ / 2, fun _ => 0, fun _ => 1⟩, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨(by grind), (by grind)⟩
  · intro i _
    show 1 * (1 + δ / 2) + 0 ≤ 1 + δ
    grind
  · have hJ : csJCapped ⟨1 + δ / 2, fun _ => 0, fun _ => 1⟩ = 9 :=
      cs_capped_all_one (1 + δ / 2) (by grind)
    rw [hJ]
    show 9 * (1 + δ / 2) > 9
    grind
#print axioms cs_cap_breaks_upper_bound_arbitrarily_close

/-! ## §6. Resolution: the 9ε capped threshold is exactly tight. -/

/-- CAPPED RESOLUTION IS EXACT, FINAL: for EVERY gap 9·u with
    0 ≤ u < ε and u < 1 there are two models, both with unit loads
    and specs in [0,ε], whose capped joint scores differ by exactly
    9·u while the ranking REVERSES. Below the 9ε threshold the capped
    ranking is not guaranteed — and this construction shows the
    threshold of `cs_capped_ranking_gap` cannot be improved. (Two
    cases: ε ≤ 1, where the construction lives below the cap; and
    ε > 1, where the higher model sits at the cap.) -/
theorem cs_capped_resolution_tight (ε u : Rat) (hu0 : 0 ≤ u) (hu : u < ε) (hu1 : u < 1) :
    ∃ st₁ st₂ : CSState,
      (∀ i ∈ csBundle, st₁.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε) ∧
      (∀ i ∈ csBundle, st₂.load i = 1) ∧
      (∀ i ∈ csBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε) ∧
      csJCapped st₁ = csJCapped st₂ + 9 * u ∧ st₁.L < st₂.L := by
  have hε0 : 0 ≤ ε := by grind
  by_cases hε1 : ε ≤ 1
  · refine ⟨⟨0, fun _ => ε, fun _ => 1⟩, ⟨ε - u, fun _ => 0, fun _ => 1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; rfl
    · intro i _; exact ⟨hε0, (by grind)⟩
    · intro i _; rfl
    · intro i _; exact ⟨(by grind), hε0⟩
    · have hJ1 : csJCapped ⟨0, fun _ => ε, fun _ => 1⟩ = 9 * ε :=
        cs_capped_of_const_perf _ ε ε (fun i => by simp [csPerf]; grind)
          (cs_cap_eq_of_le_one ε hε1)
      have hJ2 : csJCapped ⟨ε - u, fun _ => 0, fun _ => 1⟩ = 9 * (ε - u) :=
        cs_capped_of_const_perf _ (ε - u) (ε - u) (fun i => by simp [csPerf]; grind)
          (cs_cap_eq_of_le_one (ε - u) (by grind))
      rw [hJ1, hJ2]
      grind
    · show (0 : Rat) < ε - u; grind
  · refine ⟨⟨0, fun _ => ε, fun _ => 1⟩, ⟨1 - u, fun _ => 0, fun _ => 1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; rfl
    · intro i _; exact ⟨hε0, (by grind)⟩
    · intro i _; rfl
    · intro i _; exact ⟨(by grind), hε0⟩
    · have hJ1 : csJCapped ⟨0, fun _ => ε, fun _ => 1⟩ = 9 * 1 :=
        cs_capped_of_const_perf _ ε 1 (fun i => by simp [csPerf]; grind)
          (cs_cap_of_ge_one ε (by grind))
      have hJ2 : csJCapped ⟨1 - u, fun _ => 0, fun _ => 1⟩ = 9 * (1 - u) :=
        cs_capped_of_const_perf _ (1 - u) (1 - u) (fun i => by simp [csPerf]; grind)
          (cs_cap_eq_of_le_one (1 - u) (by grind))
      rw [hJ1, hJ2]
      grind
    · show (0 : Rat) < 1 - u; grind
#print axioms cs_capped_resolution_tight

/-! ## §7. The capped average: the program's [0,1] scale. -/

/-- The capped average lives in [0,1] when performances are
    non-negative — it is a genuine [0,1] program score. -/
theorem cs_capped_avg_range (st : CSState)
    (h : ∀ i ∈ csBundle, 0 ≤ csPerf st i) :
    0 ≤ csJAvgCapped st ∧ csJAvgCapped st ≤ 1 := by
  have hS0 : 0 ≤ csJCapped st := by
    show 0 ≤ (csBundle.map (fun i => csCap (csPerf st i))).sum
    exact cs_map_sum_nonneg _ _ (fun i hi => cs_cap_nonneg_of_nonneg _ (h i hi))
  have hS9 : csJCapped st ≤ 9 := by
    show (csBundle.map (fun i => csCap (csPerf st i))).sum ≤ 9
    have hh := cs_map_sum_le_const (fun i => csCap (csPerf st i)) csBundle 1
      (fun i _ => cs_cap_le_one _)
    have hlen : (csBundle.length : Rat) = 9 := by simp [csBundle]
    rw [hlen] at hh
    have h91 : (9 : Rat) * 1 = 9 := by grind
    rw [h91] at hh
    exact hh
  have key : ∀ S : Rat, 0 ≤ S → S ≤ 9 → 0 ≤ S / 9 ∧ S / 9 ≤ 1 := by
    intro S h0 h9
    constructor <;> grind
  simp only [csJAvgCapped]
  exact key _ hS0 hS9
#print axioms cs_capped_avg_range

/-- The capped average ties 1 = 1 for L = 0 vs 5 (red R14i on the
    program's [0,1] scale). -/
theorem cs_capped_avg_ties :
    csJAvgCapped ⟨0, fun _ => 10, fun _ => 1⟩ = 1 ∧
    csJAvgCapped ⟨5, fun _ => 0, fun _ => 1⟩ = 1 := by
  constructor
  · have hJ := cs_capped_ties.1
    simp only [csJAvgCapped]
    rw [hJ]
    grind
  · have hJ := cs_capped_ties.2.1
    simp only [csJAvgCapped]
    rw [hJ]
    grind
#print axioms cs_capped_avg_ties

/-- The capped average ranks correctly on a gap above ε — the
    average is the sum scaled by 1/9, so the 9ε sum threshold is
    an ε average threshold. -/
theorem cs_capped_avg_ranking_gap (st₁ st₂ : CSState) (ε : Rat) (hε : 0 ≤ ε)
    (hload₁ : ∀ i ∈ csBundle, st₁.load i = 1)
    (hspec₁ : ∀ i ∈ csBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε)
    (hload₂ : ∀ i ∈ csBundle, st₂.load i = 1)
    (hspec₂ : ∀ i ∈ csBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε)
    (hgap : csJAvgCapped st₂ + ε < csJAvgCapped st₁) :
    st₂.L < st₁.L := by
  apply cs_capped_ranking_gap st₁ st₂ ε hε hload₁ hspec₁ hload₂ hspec₂
  simp only [csJAvgCapped] at hgap
  grind
#print axioms cs_capped_avg_ranking_gap

/-! ## §8. Per-test capped scores: the cap destroys the ranking
    test by test, not only jointly. -/

/-- The capped joint score IS drawing + rule + reverse, together —
    the partition of the bundle into the three capped test scores. -/
theorem cs_capped_partition (st : CSState) :
    csJCapped st = csDrawCap st + csRuleCap st + csRevCap st := by
  simp [csJCapped, csDrawCap, csRuleCap, csRevCap, csCappedSum,
    csBundle, csDrawIdx, csRuleIdx, csRevIdx, csPerf]
  grind
#print axioms cs_capped_partition

/-- Each capped test ties 3 = 3 for L = 0 vs 5. No single capped
    test ranks L either — the cap destroys the ranking at every
    granularity of the program's reporting. -/
theorem cs_capped_test_ties :
    csDrawCap ⟨0, fun _ => 10, fun _ => 1⟩ = 3 ∧
    csRuleCap ⟨0, fun _ => 10, fun _ => 1⟩ = 3 ∧
    csRevCap ⟨0, fun _ => 10, fun _ => 1⟩ = 3 ∧
    csDrawCap ⟨5, fun _ => 0, fun _ => 1⟩ = 3 ∧
    csRuleCap ⟨5, fun _ => 0, fun _ => 1⟩ = 3 ∧
    csRevCap ⟨5, fun _ => 0, fun _ => 1⟩ = 3 ∧
    (⟨0, fun _ => 10, fun _ => 1⟩ : CSState).L <
      (⟨5, fun _ => 0, fun _ => 1⟩ : CSState).L := by
  have hA : ∀ idxs : List Nat, (idxs.length : Rat) = 3 →
      csCappedSum ⟨0, fun _ => 10, fun _ => 1⟩ idxs = 3 := by
    intro idxs hlen
    have hh := cs_capped_sum_of_const_perf ⟨0, fun _ => 10, fun _ => 1⟩ idxs 10 1
      (fun i _ => by simp [csPerf]; grind) (cs_cap_of_ge_one 10 (by grind))
    rw [hlen] at hh
    exact hh.trans (by grind)
  have hB : ∀ idxs : List Nat, (idxs.length : Rat) = 3 →
      csCappedSum ⟨5, fun _ => 0, fun _ => 1⟩ idxs = 3 := by
    intro idxs hlen
    have hh := cs_capped_sum_of_const_perf ⟨5, fun _ => 0, fun _ => 1⟩ idxs 5 1
      (fun i _ => by simp [csPerf]; grind) (cs_cap_of_ge_one 5 (by grind))
    rw [hlen] at hh
    exact hh.trans (by grind)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by show (0 : Rat) < 5; grind⟩
  · show csCappedSum ⟨0, fun _ => 10, fun _ => 1⟩ csDrawIdx = 3
    exact hA csDrawIdx (by simp [csDrawIdx])
  · show csCappedSum ⟨0, fun _ => 10, fun _ => 1⟩ csRuleIdx = 3
    exact hA csRuleIdx (by simp [csRuleIdx])
  · show csCappedSum ⟨0, fun _ => 10, fun _ => 1⟩ csRevIdx = 3
    exact hA csRevIdx (by simp [csRevIdx])
  · show csCappedSum ⟨5, fun _ => 0, fun _ => 1⟩ csDrawIdx = 3
    exact hB csDrawIdx (by simp [csDrawIdx])
  · show csCappedSum ⟨5, fun _ => 0, fun _ => 1⟩ csRuleIdx = 3
    exact hB csRuleIdx (by simp [csRuleIdx])
  · show csCappedSum ⟨5, fun _ => 0, fun _ => 1⟩ csRevIdx = 3
    exact hB csRevIdx (by simp [csRevIdx])
#print axioms cs_capped_test_ties

/-! ## §9. The two-sided clamp: the literal "[0,1]" reading. -/

/-- BOUNDARY, EXACT: clamp(x) = x iff 0 ≤ x ≤ 1. The clamp needs
    BOTH bounds; the one-sided cap needs only the upper one. -/
theorem cs_clamp_eq_iff (x : Rat) : csClamp x = x ↔ 0 ≤ x ∧ x ≤ 1 := by
  constructor
  · intro h
    unfold csClamp at h
    by_cases h0 : x ≤ 0
    · rw [ite_eq_left h0] at h
      constructor <;> grind
    · rw [ite_eq_right h0] at h
      by_cases h1 : 1 ≤ x
      · rw [ite_eq_left h1] at h
        constructor <;> grind
      · rw [ite_eq_right h1] at h
        constructor <;> grind
  · intro h
    unfold csClamp
    by_cases h0 : x ≤ 0
    · rw [ite_eq_left h0]
      grind
    · rw [ite_eq_right h0]
      by_cases h1 : 1 ≤ x
      · rw [ite_eq_left h1]
        grind
      · rw [ite_eq_right h1]
#print axioms cs_clamp_eq_iff

/-- Above 0 the clamp IS the cap. -/
theorem cs_clamp_eq_cap_of_nonneg (x : Rat) (h : 0 ≤ x) : csClamp x = csCap x := by
  unfold csClamp csCap
  by_cases h1 : 1 ≤ x
  · rw [ite_eq_left h1]
    by_cases h0 : x ≤ 0
    · rw [ite_eq_left h0]
      grind
    · rw [ite_eq_right h0]
  · rw [ite_eq_right h1]
    by_cases h0 : x ≤ 0
    · rw [ite_eq_left h0]
      grind
    · rw [ite_eq_right h0]
#print axioms cs_clamp_eq_cap_of_nonneg

/-- With non-negative performances the clamped joint equals the
    capped joint — every cap result transfers to the clamp. -/
theorem cs_clamped_eq_capped_of_nonneg (st : CSState)
    (h : ∀ i ∈ csBundle, 0 ≤ csPerf st i) : csJClamped st = csJCapped st := by
  show csClampedSum st csBundle = csCappedSum st csBundle
  show (csBundle.map (fun i => csClamp (csPerf st i))).sum =
    (csBundle.map (fun i => csCap (csPerf st i))).sum
  exact cs_map_sum_congr _ _ _ (fun i hi => cs_clamp_eq_cap_of_nonneg _ (h i hi))
#print axioms cs_clamped_eq_capped_of_nonneg

/-- THE FLOOR DESTROYS RANKING TOO, FINAL: for EVERY δ > 0 there are
    two models whose performances are all ≥ −δ (arbitrarily close
    above the floor) with IDENTICAL clamped joint scores 0 = 0 and
    L differing by δ. The clamp's lower bound is exactly tight at 0,
    just as the cap's upper bound is exactly tight at 1. -/
theorem cs_clamp_floor_ties (δ : Rat) (hδ : 0 < δ) :
    ∃ st₁ st₂ : CSState,
      (∀ i ∈ csBundle, -δ ≤ csPerf st₁ i) ∧
      (∀ i ∈ csBundle, -δ ≤ csPerf st₂ i) ∧
      csJClamped st₁ = csJClamped st₂ ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => -δ, fun _ => 1⟩, ⟨δ, fun _ => -δ, fun _ => 1⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i _
    show -δ ≤ 1 * 0 + -δ
    grind
  · intro i _
    show -δ ≤ 1 * δ + -δ
    grind
  · have h1 : csJClamped ⟨0, fun _ => -δ, fun _ => 1⟩ = 9 * 0 :=
      cs_clamped_of_const_perf _ (-δ) 0
        (fun i => by show (1 : Rat) * 0 + -δ = -δ; grind)
        (by unfold csClamp; rw [ite_eq_left (by grind : (-δ) ≤ 0)])
    have h2 : csJClamped ⟨δ, fun _ => -δ, fun _ => 1⟩ = 9 * 0 :=
      cs_clamped_of_const_perf _ 0 0
        (fun i => by show (1 : Rat) * δ + -δ = 0; grind)
        (by unfold csClamp; rw [ite_eq_left ((by grind))])
    rw [h1, h2]
  · show (0 : Rat) < δ; exact hδ
#print axioms cs_clamp_floor_ties

/-- CLAMP RANKING, FINAL: under unit loads + specs in [0,ε] + every
    bundle performance in [0,1] for both models, a clamped joint gap
    strictly above 9·ε ranks L correctly. (Via the cap: inside
    [0,1] the clamp is the cap is the performance.) -/
theorem cs_clamp_ranking (st₁ st₂ : CSState) (ε : Rat)
    (hload₁ : ∀ i ∈ csBundle, st₁.load i = 1)
    (hspec₁ : ∀ i ∈ csBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε)
    (hload₂ : ∀ i ∈ csBundle, st₂.load i = 1)
    (hspec₂ : ∀ i ∈ csBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε)
    (hlo₁ : ∀ i ∈ csBundle, 0 ≤ csPerf st₁ i)
    (hhi₁ : ∀ i ∈ csBundle, csPerf st₁ i ≤ 1)
    (hlo₂ : ∀ i ∈ csBundle, 0 ≤ csPerf st₂ i)
    (hhi₂ : ∀ i ∈ csBundle, csPerf st₂ i ≤ 1)
    (hgap : csJClamped st₂ + 9 * ε < csJClamped st₁) :
    st₂.L < st₁.L := by
  have e1 : csJClamped st₁ = csJCapped st₁ := cs_clamped_eq_capped_of_nonneg st₁ hlo₁
  have e2 : csJClamped st₂ = csJCapped st₂ := cs_clamped_eq_capped_of_nonneg st₂ hlo₂
  rw [e1, e2] at hgap
  exact cs_capped_ranking_below_cap st₁ st₂ ε hload₁ hspec₁ hload₂ hspec₂ hhi₁ hhi₂ hgap
#print axioms cs_clamp_ranking

/-! ## §10. Empirical status (axioms used by NO theorem). -/

/-- A real model's data: its latent state, its program scores, and
    the empirical quantities the conditional theorems would need:
    `eps` (the specific-factor bound on the bundle). -/
structure CSRealModel where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat
  perf : Nat → Rat
  eps : Rat

/-- Empirical premise (NOT proved, NOT an axiom): real performance decomposes additively
    with loadings into the shared factor plus specific factors.
    NOT used by any theorem. -/
def cs_emp1_additive : Prop := ∀ (m : CSRealModel) (i : Nat),
  m.perf i = m.load i * m.L + m.spec i

/-- Empirical premise (NOT proved, NOT an axiom): real specific factors on the bundle are
    ε-bounded. NOT used by any theorem. -/
def cs_emp2_spec_bounded : Prop := ∀ (m : CSRealModel),
  ∀ i ∈ csBundle, 0 ≤ m.spec i ∧ m.spec i ≤ m.eps

/-- Empirical premise (NOT proved, NOT an axiom): real loadings on the bundle are 1.
    NOT used by any theorem. -/
def cs_emp3_unit_loads : Prop := ∀ (m : CSRealModel),
  ∀ i ∈ csBundle, m.load i = 1

/-- Empirical premise (NOT proved, NOT an axiom): real bundle performances sit below the
    cap (≤ 1). NOT used by any theorem. -/
def cs_emp4_below_cap : Prop := ∀ (m : CSRealModel),
  ∀ i ∈ csBundle, m.perf i ≤ 1

/-- The ε-bound axiom has content: a model violating it exists
    (specific factor 100 on capability 0 while ε = 1). -/
theorem cs_emp2_has_content :
    ∃ (m : CSRealModel),
      ¬ (∀ i ∈ csBundle, 0 ≤ m.spec i ∧ m.spec i ≤ m.eps) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1, fun _ => 0, 1⟩, ?_⟩
  intro h
  have h0 := h 0 (by simp [csBundle])
  change 0 ≤ (100 : Rat) ∧ (100 : Rat) ≤ 1 at h0
  grind
#print axioms cs_emp2_has_content

/-- The below-cap axiom has content: a model violating it exists
    (performance 10 on capability 0). -/
theorem cs_emp4_has_content :
    ∃ (m : CSRealModel),
      ¬ (∀ i ∈ csBundle, m.perf i ≤ 1) := by
  refine ⟨⟨0, fun _ => 0, fun _ => 1, fun _ => 10, 1⟩, ?_⟩
  intro h
  have h0 := h 0 (by simp [csBundle])
  change (10 : Rat) ≤ 1 at h0
  grind
#print axioms cs_emp4_has_content

end CS
