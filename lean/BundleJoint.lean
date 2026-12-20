/-
  BundleJoint.lean — Project 2, Proof Blue Team, ROUND 2 OF THE LOOP
  (top priority: THE BUNDLE, JOINTLY — above G1/G2 as previously stated).

  Fresh file, written from zero in this round. Standalone Lean 4.36.0,
  no Mathlib, no imports, no `sorry`, no `native_decide`.
  Every theorem carries exactly one `#print axioms` line.
  Nothing copied from any other file without re-verifying it here:
  the decomposition / sum-bound induction patterns are the same
  *shape* as Round 1's GeneralTheorems.lean, but every proof below
  was compiled in THIS file, in this round.

  THE TARGET (Mohamed's direction, 2026-12-09):
  formalise the bundle of general capabilities JOINTLY — one joint
  object, not per-factor theorems — and prove what the program's
  JOINT score pins about the shared latent factor L, and what LEVEL
  of general intelligence the bundle is.

  The bundle (9 capabilities, indices 0–8):
    0 memory context        1 planning              2 execution
    3 verifying own planning 4 reasoning about a rule 5 creativity within a constraint
    6 reading + writing together  7 resisting misleading pressure / priming
    8 handling novel and irregular situations
  The program's three tests partition the bundle:
    DRAWING  = [0,1,2]  (memory, planning, execution)
    RULE     = [3,4,5]  (self-verification, rule reasoning, creativity in constraint)
    REVERSE  = [6,7,8]  (reading+writing, resisting priming, novel/irregular)
  The JOINT score J is the sum over all nine — drawing + rule +
  reverse inference TOGETHER. Per-factor lemmas below are steps
  INSIDE the joint proofs only; every delivered theorem is about
  the bundle / the joint score together.

  VERDICTS (each is a Lean theorem in this file):
  * JOINT UNCONDITIONAL — REFUTED, FINAL (`bj_joint_ref_unconditional`,
    `bj_joint_vs_single`): a model can outscore another on the WHOLE
    joint score while having lower L; a model can top the drawing test
    while ranking below on the joint score and on L. A joint score, by
    itself, does NOT measure general intelligence; the ranking can reverse.
  * JOINT BOUND — PROVEN, FINAL (`bj_joint_bound_unit`,
    `bj_joint_bound_general`, `bj_joint_load_range`): IF every bundle
    specific factor lies in [0, ε] (and, in the unit form, every bundle
    loading is 1), THEN the joint score pins 9·L within 9·ε — i.e. L
    within ε per capability. The conditions ARE the theorem.
  * JOINT RANKING + RESOLUTION — PROVEN, FINAL (`bj_joint_ranking_unit`,
    `bj_joint_ranking_loaded`, `bj_joint_resolution_boundary`): a joint
    gap strictly above 9·ε ranks correctly; and the resolution is EXACT —
    for every gap 9·u with u < ε there is a reversal inside the resolution.
  * JOINT COHERENCE / DIFFERENTIAL — PROVEN, FINAL
    (`bj_joint_coherence`, `bj_joint_differential_detects`): under the
    same conditions the three tests agree pairwise within 3·ε; a
    disagreement above 3·ε refutes the joint bounded-spec assumption.
  * JOINT BLIND SPOT — PROVEN, FINAL (`bj_joint_common_shortcut_blind`):
    a shortcut that inflates ALL nine capabilities equally is invisible
    to the joint score, to every single test, and to every capability:
    identical scores, different L. The joint score cannot separate L
    from a common shortcut. This is the exact boundary of the joint
    identification.
  * LEVEL / COVERAGE + RESIDUAL — PROVEN, FINAL (`bj_level_joint`,
    `bj_residual_perf_free`, `bj_outside_load_free`,
    `bj_bundle_not_all`): the bundle pins 9·L within 9·ε AND says
    NOTHING about any capability outside the bundle (index 9, e.g.
    linguistic): any outside spec value, any outside loading, any
    outside performance is compatible with the same joint score and
    the same L. So the bundle's level is: L up to resolution ε, and
    zero of the outside-specific part. The claim "the bundle IS all
    of general intelligence" is REFUTED (`bj_bundle_not_all`).
  * EXACTNESS AT ZERO — PROVEN, FINAL (`bj_joint_exact_zero_spec`,
    `bj_joint_score_nonneg_unit`): with ε = 0 the joint score IS 9·L.

  HONESTY (read before citing): the model class is additive with
  loadings — performance in capability i is `load i * L + spec i`,
  where L is the shared latent factor and `spec i` is the
  capability-specific factor (narrow skill / shortcut / memorisation).
  That decomposition is a DEFINITION of the model class, not an
  empirical finding. Whether real models and the real program fit it
  — whether real loadings are 1, whether real specific factors are
  ε-bounded — is EMPIRICAL (§4, axioms used by NO theorem) and needs
  the transfer / measurement tests. The unconditional forms are
  refuted as mathematics; the conditional forms are proven as
  mathematics; their applicability to real models is OPEN. No theorem
  here mentions a real model. "General intelligence" here is the
  shared factor L; the bundle's coverage of L is the theorem, and
  the outside-specific residual is the theorem's explicit limit.
-/

namespace BJ

/-! ## §0. The joint object: capability vector + shared latent factor L. -/

/-- A model's joint state: shared latent factor `L` (general
    intelligence), capability-specific factors `spec i`, and loadings
    `load i` (how strongly capability `i` loads on L). -/
structure BJState where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat

/-- Performance in capability `i`: loading times shared factor plus
    the capability-specific factor. -/
def bjPerf (st : BJState) (i : Nat) : Rat := st.load i * st.L + st.spec i

/-- Joint score over a list of capability indices: the sum of the
    performances, taken TOGETHER — one number for the whole list. -/
def bjScore (st : BJState) (idxs : List Nat) : Rat := (idxs.map (bjPerf st)).sum

/-- Total loading of a list of capabilities on L. -/
def bjLoadSum (st : BJState) (idxs : List Nat) : Rat := (idxs.map st.load).sum

/-- Total specific factor of a list of capabilities. -/
def bjSpecSum (st : BJState) (idxs : List Nat) : Rat := (idxs.map st.spec).sum

/-- The bundle: all nine capabilities together, ONE joint object. -/
def bjBundle : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The three program tests, partitioning the bundle. -/
def bjDrawIdx : List Nat := [0, 1, 2]
def bjRuleIdx : List Nat := [3, 4, 5]
def bjRevIdx : List Nat := [6, 7, 8]

/-- The JOINT score: drawing + rule + reverse inference together. -/
def bjJ (st : BJState) : Rat := bjScore st bjBundle

/-- The three test scores (parts of the joint score, not substitutes). -/
def bjDraw (st : BJState) : Rat := bjScore st bjDrawIdx
def bjRule (st : BJState) : Rat := bjScore st bjRuleIdx
def bjRev (st : BJState) : Rat := bjScore st bjRevIdx

/-! ## §1. Joint lemmas (steps INSIDE the joint proofs, not deliverables). -/

/-- JOINT DECOMPOSITION: a joint score over any list is its total
    loading times L plus its total specific factor. This is the one
    identity every joint theorem below is proved from. -/
theorem bjScore_decomp (st : BJState) (idxs : List Nat) :
    bjScore st idxs = bjLoadSum st idxs * st.L + bjSpecSum st idxs := by
  induction idxs with
  | nil => simp only [bjScore, bjLoadSum, bjSpecSum, List.map_nil, List.sum_nil]; grind
  | cons i idxs ih =>
    simp only [bjScore, bjLoadSum, bjSpecSum, List.map_cons, List.sum_cons, bjPerf] at *
    rw [ih]
    grind
#print axioms bjScore_decomp

/-- The total specific factor of a list is non-negative when every
    specific factor in the list is. -/
theorem bjSpecSum_nonneg (st : BJState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 0 ≤ st.spec i) :
    0 ≤ bjSpecSum st idxs := by
  induction idxs with
  | nil => simp [bjSpecSum]
  | cons i idxs ih =>
    simp only [bjSpecSum, List.map_cons, List.sum_cons] at *
    have hi : 0 ≤ st.spec i := h i (by simp)
    have hr : ∀ j ∈ idxs, 0 ≤ st.spec j := fun j hj => h j (by simp [hj])
    grind
#print axioms bjSpecSum_nonneg

/-- The total specific factor of a list is at most length × ε when
    every specific factor in the list is at most ε. -/
theorem bjSpecSum_le (st : BJState) (idxs : List Nat) (ε : Rat)
    (h : ∀ i ∈ idxs, st.spec i ≤ ε) :
    bjSpecSum st idxs ≤ (idxs.length : Rat) * ε := by
  induction idxs with
  | nil => simp [bjSpecSum]
  | cons i idxs ih =>
    simp only [bjSpecSum, List.map_cons, List.sum_cons] at *
    have hi : st.spec i ≤ ε := h i (by simp)
    have hr : ∀ j ∈ idxs, st.spec j ≤ ε := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms bjSpecSum_le

/-- If every loading in the list is 1, the total loading is the length. -/
theorem bjLoadSum_unit (st : BJState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, st.load i = 1) :
    bjLoadSum st idxs = (idxs.length : Rat) := by
  induction idxs with
  | nil => simp [bjLoadSum]
  | cons i idxs ih =>
    simp only [bjLoadSum, List.map_cons, List.sum_cons] at *
    have hi : st.load i = 1 := h i (by simp)
    have hr : ∀ j ∈ idxs, st.load j = 1 := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms bjLoadSum_unit

/-- If every loading in the list is at most `u`, the total loading is
    at most length × `u`. -/
theorem bjLoadSum_le (st : BJState) (idxs : List Nat) (u : Rat)
    (h : ∀ i ∈ idxs, st.load i ≤ u) :
    bjLoadSum st idxs ≤ (idxs.length : Rat) * u := by
  induction idxs with
  | nil => simp [bjLoadSum]
  | cons i idxs ih =>
    simp only [bjLoadSum, List.map_cons, List.sum_cons] at *
    have hi : st.load i ≤ u := h i (by simp)
    have hr : ∀ j ∈ idxs, st.load j ≤ u := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms bjLoadSum_le

/-- If every loading in the list is at least `l`, the total loading is
    at least length × `l`. -/
theorem bjLoadSum_ge (st : BJState) (idxs : List Nat) (l : Rat)
    (h : ∀ i ∈ idxs, l ≤ st.load i) :
    (idxs.length : Rat) * l ≤ bjLoadSum st idxs := by
  induction idxs with
  | nil => simp [bjLoadSum]
  | cons i idxs ih =>
    simp only [bjLoadSum, List.map_cons, List.sum_cons] at *
    have hi : l ≤ st.load i := h i (by simp)
    have hr : ∀ j ∈ idxs, l ≤ st.load j := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms bjLoadSum_ge

/-- The bundle has exactly nine capabilities. -/
theorem bjBundle_length : bjBundle.length = 9 := rfl
#print axioms bjBundle_length

/-- The joint score IS drawing + rule + reverse, together — the
    partition of the bundle into the three program tests. -/
theorem bjPartition (st : BJState) :
    bjJ st = bjDraw st + bjRule st + bjRev st := by
  simp [bjJ, bjDraw, bjRule, bjRev, bjScore, bjBundle, bjDrawIdx, bjRuleIdx, bjRevIdx, bjPerf]
  grind
#print axioms bjPartition

/-! ## §2. The joint identification: refutation, bound, ranking, resolution. -/

/-- REFUTATION, FINAL: the unconditional joint form is false. Model 1
    has shared factor 0 and a narrow skill of 10 on EVERY one of the
    nine capabilities; model 2 has shared factor 5 and no narrow
    skill. Model 1 outscores model 2 on the WHOLE joint score
    (90 > 45) while being less generally intelligent (0 < 5). High
    on the whole bundle does NOT mean high L. -/
theorem bj_joint_ref_unconditional :
    ∃ st₁ st₂ : BJState,
      bjJ st₁ > bjJ st₂ ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => 10, fun _ => 1⟩, ⟨5, fun _ => 0, fun _ => 1⟩, ?_, ?_⟩ <;>
    simp [bjJ, bjScore, bjBundle, bjPerf] <;> grind
#print axioms bj_joint_ref_unconditional

/-- REFUTATION (step toward the joint form): a single test alone is
    refuted the same way — model 1 tops the DRAWING test (30 > 15)
    while having lower L. This is why the deliverable is the joint
    score, not any one test. -/
theorem bj_single_test_refuted :
    ∃ st₁ st₂ : BJState,
      bjDraw st₁ > bjDraw st₂ ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => 10, fun _ => 1⟩, ⟨5, fun _ => 0, fun _ => 1⟩, ?_, ?_⟩ <;>
    simp [bjDraw, bjScore, bjDrawIdx, bjPerf] <;> grind
#print axioms bj_single_test_refuted

/-- JOINT BOUND, GENERAL, FINAL: with NO assumption on the loadings,
    the joint score pins the LOADED latent factor `W * L` (W = total
    bundle loading) within 9·ε: `J - 9ε ≤ W·L ≤ J`. Division-free. -/
theorem bj_joint_bound_general (st : BJState) (ε : Rat)
    (hspec : ∀ i ∈ bjBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    bjJ st - 9 * ε ≤ bjLoadSum st bjBundle * st.L ∧
    bjLoadSum st bjBundle * st.L ≤ bjJ st := by
  have hdec : bjJ st = bjLoadSum st bjBundle * st.L + bjSpecSum st bjBundle :=
    bjScore_decomp st bjBundle
  have hS0 := bjSpecSum_nonneg st bjBundle (fun i hi => (hspec i hi).1)
  have hS9 := bjSpecSum_le st bjBundle ε (fun i hi => (hspec i hi).2)
  have hlenR : (bjBundle.length : Rat) = 9 := by simp [bjBundle]
  rw [hlenR] at hS9
  grind
#print axioms bj_joint_bound_general

/-- JOINT BOUND, UNIT LOADINGS, FINAL — the core identification
    theorem: if every bundle loading is 1 and every bundle specific
    factor lies in [0, ε], then the joint score pins 9·L within 9·ε,
    i.e. L within ε per capability: `J - 9ε ≤ 9L ≤ J`. -/
theorem bj_joint_bound_unit (st : BJState) (ε : Rat)
    (hload : ∀ i ∈ bjBundle, st.load i = 1)
    (hspec : ∀ i ∈ bjBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    bjJ st - 9 * ε ≤ 9 * st.L ∧ 9 * st.L ≤ bjJ st := by
  have hgen := bj_joint_bound_general st ε hspec
  have _hW := bjLoadSum_unit st bjBundle hload
  have hlenR : (bjBundle.length : Rat) = 9 := by simp [bjBundle]
  rw [hlenR] at _hW
  grind
#print axioms bj_joint_bound_unit

/-- JOINT BOUND, LOAD RANGE, FINAL: if every bundle loading lies in
    [l, u] and every bundle specific factor lies in [0, ε], then the
    total loading W lies in [9l, 9u] AND the joint score pins W·L
    within 9·ε. The level of the bundle in load terms. -/
theorem bj_joint_load_range (st : BJState) (ε l u : Rat)
    (hload : ∀ i ∈ bjBundle, l ≤ st.load i ∧ st.load i ≤ u)
    (hspec : ∀ i ∈ bjBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    (9 * l ≤ bjLoadSum st bjBundle ∧ bjLoadSum st bjBundle ≤ 9 * u) ∧
    (bjJ st - 9 * ε ≤ bjLoadSum st bjBundle * st.L ∧
     bjLoadSum st bjBundle * st.L ≤ bjJ st) := by
  have hgen := bj_joint_bound_general st ε hspec
  have hWle := bjLoadSum_le st bjBundle u (fun i hi => (hload i hi).2)
  have hWge := bjLoadSum_ge st bjBundle l (fun i hi => (hload i hi).1)
  have hlenR : (bjBundle.length : Rat) = 9 := by simp [bjBundle]
  rw [hlenR] at hWle hWge
  grind
#print axioms bj_joint_load_range

/-- JOINT RANKING, UNIT LOADINGS, FINAL: if both models have unit
    bundle loadings and bundle specific factors in [0, ε], then a
    joint-score gap strictly above 9·ε ranks the models correctly
    by general intelligence. -/
theorem bj_joint_ranking_unit (st₁ st₂ : BJState) (ε : Rat)
    (hload₁ : ∀ i ∈ bjBundle, st₁.load i = 1)
    (hspec₁ : ∀ i ∈ bjBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε)
    (hload₂ : ∀ i ∈ bjBundle, st₂.load i = 1)
    (hspec₂ : ∀ i ∈ bjBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε)
    (hgap : bjJ st₂ + 9 * ε < bjJ st₁) :
    st₂.L < st₁.L := by
  have hb₁ := bj_joint_bound_unit st₁ ε hload₁ hspec₁
  have hb₂ := bj_joint_bound_unit st₂ ε hload₂ hspec₂
  grind
#print axioms bj_joint_ranking_unit

/-- JOINT RANKING, GENERAL LOADINGS, FINAL: if both models share the
    same total bundle loading W and have bundle specific factors in
    [0, ε], then a joint gap above 9·ε ranks their LOADED latent
    factors correctly: `W·L₂ < W·L₁`. (With unit loadings W = 9 and
    this is the L-ranking above; the general form needs no
    cancellation, so it is stated without dividing by W.) -/
theorem bj_joint_ranking_loaded (st₁ st₂ : BJState) (ε : Rat)
    (_hW : bjLoadSum st₁ bjBundle = bjLoadSum st₂ bjBundle)
    (hspec₁ : ∀ i ∈ bjBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε)
    (hspec₂ : ∀ i ∈ bjBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε)
    (hgap : bjJ st₂ + 9 * ε < bjJ st₁) :
    bjLoadSum st₂ bjBundle * st₂.L < bjLoadSum st₁ bjBundle * st₁.L := by
  have hb₁ := bj_joint_bound_general st₁ ε hspec₁
  have hb₂ := bj_joint_bound_general st₂ ε hspec₂
  grind
#print axioms bj_joint_ranking_loaded

/-- JOINT RESOLUTION IS EXACT, FINAL: the ranking resolution 9·ε is
    sharp. For EVERY gap 9·u with 0 ≤ u < ε there are two models,
    both with unit loadings and bundle specific factors in [0, ε],
    whose joint scores differ by exactly 9·u while the ranking
    REVERSES: the higher joint scorer has the LOWER L. Below the
    resolution the joint ranking is not guaranteed — and this
    construction shows it cannot be improved. -/
theorem bj_joint_resolution_boundary (ε u : Rat) (hε : 0 ≤ ε)
    (hu : u < ε) :
    ∃ st₁ st₂ : BJState,
      (∀ i ∈ bjBundle, st₁.load i = 1) ∧
      (∀ i ∈ bjBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ ε) ∧
      (∀ i ∈ bjBundle, st₂.load i = 1) ∧
      (∀ i ∈ bjBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ ε) ∧
      bjJ st₁ = bjJ st₂ + 9 * u ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => ε, fun _ => 1⟩, ⟨ε - u, fun _ => 0, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨hε, by grind⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, hε⟩
  · simp [bjJ, bjScore, bjBundle, bjPerf]
    grind
  · grind
#print axioms bj_joint_resolution_boundary

/-- JOINT EXACTNESS AT ZERO, FINAL: with ε = 0 (no specific factor
    at all on the bundle) the joint score IS 9·L exactly. -/
theorem bj_joint_exact_zero_spec (st : BJState)
    (hload : ∀ i ∈ bjBundle, st.load i = 1)
    (hspec : ∀ i ∈ bjBundle, 0 ≤ st.spec i ∧ st.spec i ≤ 0) :
    bjJ st = 9 * st.L := by
  have hb := bj_joint_bound_unit st 0 hload hspec
  grind
#print axioms bj_joint_exact_zero_spec

/-- JOINT SCORE NON-NEGATIVE, FINAL (unit loadings): with L ≥ 0 and
    non-negative bundle specific factors, the joint score is ≥ 0. -/
theorem bj_joint_score_nonneg_unit (st : BJState)
    (hL : 0 ≤ st.L)
    (hload : ∀ i ∈ bjBundle, st.load i = 1)
    (hspec : ∀ i ∈ bjBundle, 0 ≤ st.spec i) :
    0 ≤ bjJ st := by
  have hdec : bjJ st = bjLoadSum st bjBundle * st.L + bjSpecSum st bjBundle :=
    bjScore_decomp st bjBundle
  have hW := bjLoadSum_unit st bjBundle hload
  have hS0 := bjSpecSum_nonneg st bjBundle hspec
  have hlenR : (bjBundle.length : Rat) = 9 := by simp [bjBundle]
  rw [hlenR] at hW
  rw [hW] at hdec
  grind
#print axioms bj_joint_score_nonneg_unit

/-! ## §3. Joint coherence, the joint blind spot, and single-test vs joint. -/

/-- JOINT COHERENCE, FINAL: under unit loadings and bundle specific
    factors in [0, ε], the three tests agree with each other pairwise
    within 3·ε — the joint score is internally coherent, and each
    test is a 3-capability measurement of the SAME L. This is a
    JOINT statement: it constrains all three tests together, and it
    is proved from the joint decomposition of each test, not from
    any single capability. -/
theorem bj_joint_coherence (st : BJState) (ε : Rat)
    (hload : ∀ i ∈ bjBundle, st.load i = 1)
    (hspec : ∀ i ∈ bjBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    bjDraw st - bjRule st ≤ 3 * ε ∧ bjRule st - bjDraw st ≤ 3 * ε ∧
    bjDraw st - bjRev st ≤ 3 * ε ∧ bjRev st - bjDraw st ≤ 3 * ε ∧
    bjRule st - bjRev st ≤ 3 * ε ∧ bjRev st - bjRule st ≤ 3 * ε := by
  have hsub : ∀ idxs : List Nat, idxs ⊆ bjBundle →
      bjScore st idxs = (idxs.length : Rat) * st.L + bjSpecSum st idxs := by
    intro idxs hsub
    have hdec := bjScore_decomp st idxs
    have hW := bjLoadSum_unit st idxs (fun i hi => hload i (hsub hi))
    rw [hW] at hdec
    exact hdec
  have hD := hsub bjDrawIdx (by simp [bjDrawIdx, bjBundle])
  have hR := hsub bjRuleIdx (by simp [bjRuleIdx, bjBundle])
  have hV := hsub bjRevIdx (by simp [bjRevIdx, bjBundle])
  have hlenD : (bjDrawIdx.length : Rat) = 3 := by simp [bjDrawIdx]
  have hlenR : (bjRuleIdx.length : Rat) = 3 := by simp [bjRuleIdx]
  have hlenV : (bjRevIdx.length : Rat) = 3 := by simp [bjRevIdx]
  rw [hlenD] at hD
  rw [hlenR] at hR
  rw [hlenV] at hV
  have hmemD : ∀ i ∈ bjDrawIdx, i ∈ bjBundle := by
    intro i hi
    simp [bjDrawIdx] at hi
    simp [bjBundle]
    grind
  have hmemR : ∀ i ∈ bjRuleIdx, i ∈ bjBundle := by
    intro i hi
    simp [bjRuleIdx] at hi
    simp [bjBundle]
    grind
  have hmemV : ∀ i ∈ bjRevIdx, i ∈ bjBundle := by
    intro i hi
    simp [bjRevIdx] at hi
    simp [bjBundle]
    grind
  have hSD0 := bjSpecSum_nonneg st bjDrawIdx
    (fun i hi => (hspec i (hmemD i hi)).1)
  have hSD3 := bjSpecSum_le st bjDrawIdx ε
    (fun i hi => (hspec i (hmemD i hi)).2)
  have hSR0 := bjSpecSum_nonneg st bjRuleIdx
    (fun i hi => (hspec i (hmemR i hi)).1)
  have hSR3 := bjSpecSum_le st bjRuleIdx ε
    (fun i hi => (hspec i (hmemR i hi)).2)
  have hSV0 := bjSpecSum_nonneg st bjRevIdx
    (fun i hi => (hspec i (hmemV i hi)).1)
  have hSV3 := bjSpecSum_le st bjRevIdx ε
    (fun i hi => (hspec i (hmemV i hi)).2)
  rw [hlenD] at hSD3
  rw [hlenR] at hSR3
  rw [hlenV] at hSV3
  simp only [bjDraw, bjRule, bjRev] at hD hR hV ⊢
  grind
#print axioms bj_joint_coherence

/-- JOINT DIFFERENTIAL DETECTION, FINAL: under unit loadings, if two
    tests disagree by more than 3·ε, then the JOINT bounded-spec
    assumption is false — some bundle specific factor lies outside
    [0, ε]. A large disagreement is a joint diagnosis, not a fact
    about any one capability: the theorem says the assumption fails
    somewhere in the bundle, and does not name where. -/
theorem bj_joint_differential_detects (st : BJState) (ε : Rat)
    (hload : ∀ i ∈ bjBundle, st.load i = 1)
    (hdiff : bjDraw st - bjRule st > 3 * ε) :
    ¬ (∀ i ∈ bjBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) := by
  intro hspec
  have hcoh := bj_joint_coherence st ε hload hspec
  grind
#print axioms bj_joint_differential_detects

/-- JOINT BLIND SPOT, FINAL: a common shortcut is invisible to the
    JOINT score. For every s > 0 there are two models whose EVERY
    capability performance is identical, whose joint score is
    identical, whose three test scores are identical — yet whose L
    differs by s (0 vs s). The joint score cannot separate L from a
    shortcut that inflates all nine capabilities equally. This is the
    exact boundary of the joint identification: the conditional
    theorems need the spec bound precisely to rule this out. -/
theorem bj_joint_common_shortcut_blind (s : Rat) (hs : 0 < s) :
    ∃ st₁ st₂ : BJState,
      (∀ i, bjPerf st₁ i = bjPerf st₂ i) ∧
      bjJ st₁ = bjJ st₂ ∧
      bjDraw st₁ = bjDraw st₂ ∧ bjRule st₁ = bjRule st₂ ∧ bjRev st₁ = bjRev st₂ ∧
      st₁.L ≠ st₂.L := by
  refine ⟨⟨0, fun _ => s, fun _ => 1⟩, ⟨s, fun _ => 0, fun _ => 1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [bjPerf]
    grind
  · simp [bjJ, bjScore, bjBundle, bjPerf]
    grind
  · simp [bjDraw, bjScore, bjDrawIdx, bjPerf]
    grind
  · simp [bjRule, bjScore, bjRuleIdx, bjPerf]
    grind
  · simp [bjRev, bjScore, bjRevIdx, bjPerf]
    grind
  · intro h
    grind
#print axioms bj_joint_common_shortcut_blind

/-- JOINT vs SINGLE TEST, FINAL: the drawing test alone can rank
    OPPOSITE to the joint score and to L. Model 1 has drawing skill
    10 on the three drawing capabilities and nothing elsewhere
    (L = 0): it tops the drawing test (30 > 15) yet scores BELOW on
    the joint score (30 < 45) and has lower L (0 < 5). The joint
    score corrects the single test — this is what the bundle adds
    over any one of its tests. -/
theorem bj_joint_vs_single :
    ∃ st₁ st₂ : BJState,
      bjDraw st₁ > bjDraw st₂ ∧ bjJ st₁ < bjJ st₂ ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun i => if i < 3 then 10 else 0, fun _ => 1⟩,
          ⟨5, fun _ => 0, fun _ => 1⟩, ?_, ?_, ?_⟩
  · simp [bjDraw, bjScore, bjDrawIdx, bjPerf]
    grind
  · simp [bjJ, bjScore, bjBundle, bjPerf]
    grind
  · grind
#print axioms bj_joint_vs_single

/-! ## §4. The LEVEL: what the bundle captures, and what lies outside it. -/

/-- LEVEL, JOINT, FINAL — the delivered level theorem. Under unit
    loadings and bundle specific factors in [0, ε]:
    (a) COVERAGE: the joint score pins 9·L within 9·ε — the bundle
        captures the shared factor L up to resolution ε per capability;
    (b) RESIDUAL: the bundle says NOTHING about any capability
        outside it — for ANY value v there is a model with the same
        joint score, the same L, and outside specific factor (index 9)
        equal to v. The bundle's level is exactly this: L up to ε,
        and zero of the outside-specific part. -/
theorem bj_level_joint (st : BJState) (ε : Rat) (v : Rat)
    (hload : ∀ i ∈ bjBundle, st.load i = 1)
    (hspec : ∀ i ∈ bjBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    (bjJ st - 9 * ε ≤ 9 * st.L ∧ 9 * st.L ≤ bjJ st) ∧
    (∃ st' : BJState, bjJ st' = bjJ st ∧ st'.L = st.L ∧ st'.spec 9 = v) := by
  refine ⟨bj_joint_bound_unit st ε hload hspec, ?_⟩
  refine ⟨{ st with spec := fun i => if i = 9 then v else st.spec i }, ?_, rfl, ?_⟩
  · simp [bjJ, bjScore, bjBundle, bjPerf]
  · simp
#print axioms bj_level_joint

/-- RESIDUAL, PERFORMANCE, FINAL: for ANY outside performance value
    v (capability 9, e.g. linguistic), there is a model with the same
    joint score, the same L, and outside performance exactly v. The
    joint score does not even bound the outside performance: it is
    completely free given J and L. -/
theorem bj_residual_perf_free (st : BJState) (v : Rat) :
    ∃ st' : BJState,
      bjJ st' = bjJ st ∧ st'.L = st.L ∧ bjPerf st' 9 = v := by
  refine ⟨{ st with spec := fun i => if i = 9 then v - st.load 9 * st.L else st.spec i },
    ?_, rfl, ?_⟩
  · simp [bjJ, bjScore, bjBundle, bjPerf]
  · simp [bjPerf]
    grind
#print axioms bj_residual_perf_free

/-- RESIDUAL, LOADING, FINAL: for ANY outside loading w there is a
    model with the same joint score, the same L, and outside loading
    (index 9) equal to w. Changing how strongly an outside capability
    loads on L is invisible to the bundle. -/
theorem bj_outside_load_free (st : BJState) (w : Rat) :
    ∃ st' : BJState,
      bjJ st' = bjJ st ∧ st'.L = st.L ∧ st'.load 9 = w := by
  refine ⟨{ st with load := fun i => if i = 9 then w else st.load i }, ?_, rfl, ?_⟩
  · simp [bjJ, bjScore, bjBundle, bjPerf]
  · simp
#print axioms bj_outside_load_free

/-- REFUTATION, FINAL: the bundle is NOT all of general intelligence
    (if general intelligence includes an outside capability). It is
    FALSE that equal joint scores imply equal outside performance:
    two models with joint score 0 and L 0 differ on capability 9
    (10 vs 0). Any claim that the bundle captures everything is
    refuted by this joint counterexample. -/
theorem bj_bundle_not_all :
    ¬ ∀ st₁ st₂ : BJState, bjJ st₁ = bjJ st₂ → bjPerf st₁ 9 = bjPerf st₂ 9 := by
  intro h
  have hJ : bjJ ⟨0, fun i => if i = 9 then 10 else 0, fun _ => 1⟩ =
      bjJ ⟨0, fun _ => 0, fun _ => 1⟩ := by
    simp [bjJ, bjScore, bjBundle, bjPerf]
  have hperf := h _ _ hJ
  simp [bjPerf] at hperf
  grind
#print axioms bj_bundle_not_all

/-! ## §5. Empirical status (axioms used by NO theorem). -/

/-- A real model's data: its latent state, its program scores, and
    the empirical quantities the conditional theorems would need:
    `eps` (the specific-factor bound on the bundle). -/
structure BJRealModel where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat
  perf : Nat → Rat
  eps : Rat

/-- Empirical premise (NOT proved, NOT an axiom): real performance decomposes additively
    with loadings into the shared factor plus specific factors.
    NOT used by any theorem. -/
def bj_emp1_additive : Prop := ∀ (m : BJRealModel) (i : Nat),
  m.perf i = m.load i * m.L + m.spec i

/-- Empirical premise (NOT proved, NOT an axiom): real specific factors on the bundle are
    ε-bounded. NOT used by any theorem. -/
def bj_emp2_spec_bounded : Prop := ∀ (m : BJRealModel),
  ∀ i ∈ bjBundle, 0 ≤ m.spec i ∧ m.spec i ≤ m.eps

/-- Empirical premise (NOT proved, NOT an axiom): real loadings on the bundle are 1.
    NOT used by any theorem. -/
def bj_emp3_unit_loads : Prop := ∀ (m : BJRealModel),
  ∀ i ∈ bjBundle, m.load i = 1

/-- The additive-model axiom has content: a model violating it exists
    (performance 100 where the additive form gives 0). -/
theorem bj_emp1_has_content :
    ∃ (m : BJRealModel) (i : Nat), m.perf i ≠ m.load i * m.L + m.spec i := by
  refine ⟨⟨0, fun _ => 0, fun _ => 1, fun _ => 100, 1⟩, 0, ?_⟩
  show (100 : Rat) ≠ 1 * 0 + 0
  grind
#print axioms bj_emp1_has_content

/-- The ε-bound axiom has content: a model violating it exists
    (specific factor 100 on capability 0 while ε = 1). -/
theorem bj_emp2_has_content :
    ∃ (m : BJRealModel),
      ¬ (∀ i ∈ bjBundle, 0 ≤ m.spec i ∧ m.spec i ≤ m.eps) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1, fun _ => 0, 1⟩, ?_⟩
  intro h
  have h0 := h 0 (by simp [bjBundle])
  simp at h0
  grind
#print axioms bj_emp2_has_content

/-- The unit-loadings axiom has content: a model violating it exists
    (loading 2 on capability 0). -/
theorem bj_emp3_has_content :
    ∃ (m : BJRealModel),
      ¬ (∀ i ∈ bjBundle, m.load i = 1) := by
  refine ⟨⟨0, fun _ => 0, fun _ => 2, fun _ => 0, 1⟩, ?_⟩
  intro h
  have h0 := h 0 (by simp [bjBundle])
  simp at h0
#print axioms bj_emp3_has_content

end BJ
