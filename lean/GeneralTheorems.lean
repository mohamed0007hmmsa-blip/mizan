/-
  GeneralTheorems.lean — Project 2, Proof Blue Team, REBUILD FROM ZERO (Round 1 of the loop).

  Fresh file. Nothing copied from archive/rebuild-1/lean/ (used as reference
  only for lessons). Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`.
  Every theorem carries `#print axioms`.

  TOP PRIORITY — the most general theorems (Mohamed's direction):
  * G1: the program itself measures general intelligence.
  * G2: training on these tasks transfers to other domains.

  VERDICTS (each is a Lean theorem in this file):
  * G1 UNCONDITIONAL — REFUTED, FINAL (`g1_ref_unconditional`): two
    models, same program score, different general intelligence; the
    ranking can reverse. A program score, by itself, does NOT measure
    general intelligence.
  * G1 CONDITIONAL — PROVEN, FINAL (`g1_conditional`, `g1_ranking`,
    `g1_two_tests`, `g1_conditional_two_sided`, `g1_conditional_mul`,
    `g1_ranking_capped`, `g1_two_tests_detects_differential`): IF each
    domain's specific factor is bounded, THEN the score pins L within
    that bound and gaps above the bound rank correctly. The conditions
    ARE the theorem.
  * G2 UNCONDITIONAL — REFUTED, FINAL (`g2_ref_unconditional`,
    `g2_any_draw_gain_can_harm`, `g2_same_gain_three_transfers`,
    `g2_ceiling_destroys_ling`, `g2_three_domain_narrowing`): one step
    can raise the drawing score while lowering linguistic/strategic
    scores; the same drawing gain is compatible with transfer -1, 0, +1.
  * G2 CONDITIONAL — PROVEN, FINAL (`g2_transfer_linear`,
    `g2_transfer_linear_le`, `g2_transfer_monotone`, `g2_transfer_kl`,
    `g2_transfer_list`, `g2_transfer_list_le`, `g2_transfer_list_kl`,
    `g2_transfer_list_finite`): IF training raises L AND harms no
    specific factor (or harm is KL-bounded with k < 1), THEN every
    domain rises — one step and whole runs, with the exact bound.

  HONESTY (read before citing): the model class is additive —
  performance in domain i is `L + spec i`, where L is the shared
  latent factor (general intelligence) and `spec i` is the
  domain-specific factor (narrow skill / shortcut / memorisation).
  That decomposition is a DEFINITION of the model class, not an
  empirical finding. Whether real models and the real program fit it
  is EMPIRICAL (§3, axioms used by NO theorem) and needs the transfer
  test (spec req 23/42). The unconditional forms are refuted as
  mathematics; the conditional forms are proven as mathematics; their
  applicability to real models is OPEN. No theorem here mentions a
  real model. "General intelligence" here is the shared factor L
  (spec §2 item 22: whether the test targets one ability or
  intertwined general abilities is a question to prove — the bundle
  form is the model, the identification with real GI is open).
-/

namespace GT

/-! ## §0. The model: shared factor + domain-specific factors. -/

/-- A model's state: shared latent factor `L` (general intelligence)
    and domain-specific factors `spec i` (narrow skill / shortcut /
    memorised patterns in domain `i`). Domains: 0 = drawing,
    1 = rule understanding (the program's two tests, M128);
    2 = linguistic, 3 = strategic, and so on — any `Nat` is a domain,
    so "all capabilities" is the quantifier over `Nat`, stated, not smuggled. -/
structure GTState where
  L : Rat
  spec : Nat → Rat

/-- Performance in domain `i`. -/
def gtPerf (st : GTState) (i : Nat) : Rat := st.L + st.spec i

/-- General intelligence = the shared factor. -/
def gtIntel (st : GTState) : Rat := st.L

/-- A training step: gain `a` in L, and per-domain changes `d i` in the
    specific factors. Narrowing is `d i < 0`. -/
structure GTStep where
  a : Rat
  d : Nat → Rat

/-- Apply one training step. -/
def gtApply (st : GTState) (s : GTStep) : GTState :=
  { L := st.L + s.a, spec := fun i => st.spec i + s.d i }

/-- Apply a whole training run (a list of steps). -/
def gtApplyList (st : GTState) : List GTStep → GTState
  | [] => st
  | s :: ss => gtApplyList (gtApply st s) ss

/-- Total L gain over a run. -/
def gtSumA : List GTStep → Rat
  | [] => 0
  | s :: ss => s.a + gtSumA ss

/-- Total change of domain `i`'s specific factor over a run. -/
def gtSumD (i : Nat) : List GTStep → Rat
  | [] => 0
  | s :: ss => s.d i + gtSumD i ss

/-! ## §1. G1 — the program measures general intelligence. -/

/-- REFUTATION, FINAL: the unconditional form is false. Model 1 has
    shared factor 0 and a narrow drawing skill of 10; model 2 has
    shared factor 5 and no narrow skill. Model 1 outscores model 2
    on drawing (10 > 5) while being less generally intelligent (0 < 5). -/
theorem g1_ref_unconditional :
    ∃ st₁ st₂ : GTState,
      gtPerf st₁ 0 > gtPerf st₂ 0 ∧ gtIntel st₁ < gtIntel st₂ := by
  refine ⟨⟨0, fun _ => 10⟩, ⟨5, fun _ => 0⟩, ?_, ?_⟩ <;>
    simp only [gtPerf, gtIntel] <;> grind
#print axioms g1_ref_unconditional

/-- CONDITIONAL, FINAL: if the drawing specific factor lies in
    [0, ε] (no-shortcut condition), the drawing score determines L
    within ε: `score - ε ≤ L ≤ score`. -/
theorem g1_conditional (st : GTState) (ε : Rat)
    (h0 : 0 ≤ st.spec 0) (h0ε : st.spec 0 ≤ ε) :
    gtPerf st 0 - ε ≤ gtIntel st ∧ gtIntel st ≤ gtPerf st 0 := by
  simp only [gtPerf, gtIntel]
  constructor <;> grind
#print axioms g1_conditional

/-- CONDITIONAL, FINAL: ranking. If both models' drawing specific
    factors lie in [0, ε], then a drawing-score gap strictly above ε
    ranks the models correctly by general intelligence. Below that
    gap the ranking is not guaranteed — the resolution of the
    measurement is exactly ε. -/
theorem g1_ranking (st₁ st₂ : GTState) (ε : Rat)
    (_h1 : 0 ≤ st₁.spec 0) (_h1ε : st₁.spec 0 ≤ ε)
    (_h2 : 0 ≤ st₂.spec 0) (_h2ε : st₂.spec 0 ≤ ε)
    (hgap : gtPerf st₂ 0 + ε < gtPerf st₁ 0) :
    gtIntel st₂ < gtIntel st₁ := by
  simp only [gtPerf, gtIntel] at *
  grind
#print axioms g1_ranking

/-- CONDITIONAL, FINAL: the two-test measurement (M128: drawing +
    rule understanding). If both specific factors lie in [0, ε],
    then twice L is pinned by the sum of the two scores within 2ε,
    and the two scores agree with each other within ε. -/
theorem g1_two_tests (st : GTState) (ε : Rat)
    (h0 : 0 ≤ st.spec 0) (h0ε : st.spec 0 ≤ ε)
    (h1 : 0 ≤ st.spec 1) (h1ε : st.spec 1 ≤ ε) :
    gtPerf st 0 + gtPerf st 1 - 2 * ε ≤ 2 * gtIntel st ∧
    2 * gtIntel st ≤ gtPerf st 0 + gtPerf st 1 ∧
    gtPerf st 0 - gtPerf st 1 ≤ ε ∧
    gtPerf st 1 - gtPerf st 0 ≤ ε := by
  simp only [gtPerf, gtIntel]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
#print axioms g1_two_tests

/-- REFUTATION (exact boundary of `g1_ranking`): ranking can REVERSE
    for every score gap up to ε. Model 1 (L 0, shortcut 10) outscores
    model 2 (L 5, shortcut 0) by 5 — inside ε = 10 — while being
    less intelligent. -/
theorem g1_ranking_reverses_within_gap :
    ∃ (st₁ st₂ : GTState) (ε : Rat),
      0 ≤ st₁.spec 0 ∧ st₁.spec 0 ≤ ε ∧ 0 ≤ st₂.spec 0 ∧ st₂.spec 0 ≤ ε ∧
      gtPerf st₁ 0 > gtPerf st₂ 0 ∧ gtIntel st₁ < gtIntel st₂ ∧
      gtPerf st₁ 0 - gtPerf st₂ 0 ≤ ε := by
  refine ⟨⟨0, fun _ => 10⟩, ⟨5, fun _ => 0⟩, 10, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Rat) ≤ 10; grind
  · show (10 : Rat) ≤ 10; grind
  · show (0 : Rat) ≤ 0; grind
  · show (0 : Rat) ≤ 10; grind
  · simp only [gtPerf]; grind
  · simp only [gtIntel]; grind
  · simp only [gtPerf]; grind
#print axioms g1_ranking_reverses_within_gap

/-- CONDITIONAL, FINAL (two-sided): with the specific factor between
    -δ (a deficit) and ε (an advantage), the score pins L within
    `[score - ε, score + δ]`. The sign assumption of `g1_conditional`
    is replaced by an explicit deficit bound; δ = 0 recovers it. -/
theorem g1_conditional_two_sided (st : GTState) (ε δ : Rat)
    (hlo : -δ ≤ st.spec 0) (hhi : st.spec 0 ≤ ε) :
    gtPerf st 0 - ε ≤ gtIntel st ∧ gtIntel st ≤ gtPerf st 0 + δ := by
  simp only [gtPerf, gtIntel]
  constructor <;> grind
#print axioms g1_conditional_two_sided

/-- REFUTATION (sign assumption load-bearing): a model with a
    domain-specific DEFICIT (spec 0 = -3) has general intelligence 5
    while scoring 2: L EXCEEDS the score, breaking `g1_conditional`'s
    upper bound `L ≤ score`. -/
theorem gt_negative_spec_breaks_upper_bound :
    ∃ st : GTState, st.spec 0 < 0 ∧ gtIntel st > gtPerf st 0 := by
  refine ⟨⟨5, fun _ => -3⟩, ?_, ?_⟩
  · show (-3 : Rat) < 0; grind
  · simp only [gtIntel, gtPerf]; grind
#print axioms gt_negative_spec_breaks_upper_bound

/-- Multiplicative performance: `L * s` instead of `L + spec`. -/
def gtPerfMul (L s : Rat) : Rat := L * s

/-- REFUTATION (model-class scope): under a MULTIPLICATIVE model,
    two models have IDENTICAL drawing scores while their general
    intelligence differs by 6 — far beyond ε = 2 — even though both
    specific factors lie in [0, ε]. The ε-guarantee is a theorem OF
    the additive class. -/
theorem gt_mul_breaks_epsilon :
    ∃ (L₁ s₁ L₂ s₂ ε : Rat),
      gtPerfMul L₁ s₁ = gtPerfMul L₂ s₂ ∧ L₁ - L₂ > ε ∧
      0 ≤ s₁ ∧ s₁ ≤ ε ∧ 0 ≤ s₂ ∧ s₂ ≤ ε := by
  refine ⟨12, 1, 6, 2, 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gtPerfMul]; grind
  · grind
  · grind
  · grind
  · grind
  · grind
#print axioms gt_mul_breaks_epsilon

/-- CONDITIONAL, FINAL (multiplicative class, relative form): if
    performance is `L * s` with the specific factor between 1 and
    `1 + δ`, then L is pinned within the factor `1 + δ` of the score.
    No additive class needed — but the bound is relative, not absolute. -/
theorem g1_conditional_mul (L s δ : Rat) (hL : 0 ≤ L) (hs1 : 1 ≤ s)
    (hsδ : s ≤ 1 + δ) :
    L ≤ L * s ∧ L * s ≤ L * (1 + δ) := by
  constructor
  · have h1 := Rat.mul_le_mul_of_nonneg_left hs1 hL
    rwa [Rat.mul_one] at h1
  · exact Rat.mul_le_mul_of_nonneg_left hsδ hL
#print axioms g1_conditional_mul

/-- The program's scores are capped at 1. -/
def gtCap (x : Rat) : Rat := if 1 ≤ x then 1 else x

/-- REFUTATION (the cap destroys ranking): two models with capped
    drawing scores IDENTICAL (both 1) have general intelligence 0 vs 5. -/
theorem g1_capped_scores_destroy_ranking :
    ∃ st₁ st₂ : GTState,
      gtCap (gtPerf st₁ 0) = gtCap (gtPerf st₂ 0) ∧ gtIntel st₁ ≠ gtIntel st₂ := by
  refine ⟨⟨0, fun _ => 10⟩, ⟨5, fun _ => 0⟩, ?_, ?_⟩
  · simp only [gtCap, gtPerf]; grind
  · simp only [gtIntel]; grind
#print axioms g1_capped_scores_destroy_ranking

/-- CONDITIONAL, FINAL (below the cap, the capped ranking IS correct):
    the bridge premise "scores are below the cap" is now explicit. -/
theorem g1_ranking_capped (st₁ st₂ : GTState) (ε : Rat)
    (_h1 : 0 ≤ st₁.spec 0) (_h1ε : st₁.spec 0 ≤ ε)
    (_h2 : 0 ≤ st₂.spec 0) (_h2ε : st₂.spec 0 ≤ ε)
    (hcap1 : gtPerf st₁ 0 < 1) (hcap2 : gtPerf st₂ 0 < 1)
    (hgap : gtCap (gtPerf st₂ 0) + ε < gtCap (gtPerf st₁ 0)) :
    gtIntel st₂ < gtIntel st₁ := by
  have n1 : ¬ (1 : Rat) ≤ gtPerf st₁ 0 := by grind
  have n2 : ¬ (1 : Rat) ≤ gtPerf st₂ 0 := by grind
  have e1 : gtCap (gtPerf st₁ 0) = gtPerf st₁ 0 := by
    simp only [gtCap, n1, ite_false]
  have e2 : gtCap (gtPerf st₂ 0) = gtPerf st₂ 0 := by
    simp only [gtCap, n2, ite_false]
  rw [e1, e2] at hgap
  simp only [gtPerf, gtIntel] at *
  grind
#print axioms g1_ranking_capped

/-- REFUTATION (two-test check blind to COMMON shortcuts): both tests
    can agree EXACTLY while the shortcut is 100 and ε = 1. The
    consistency check detects only DIFFERENTIAL shortcuts. -/
theorem g1_two_tests_blind_to_common_shortcut :
    ∃ (st : GTState) (ε : Rat),
      gtPerf st 0 - gtPerf st 1 ≤ ε ∧ gtPerf st 1 - gtPerf st 0 ≤ ε ∧
      ¬ st.spec 0 ≤ ε := by
  refine ⟨⟨0, fun _ => 100⟩, 1, ?_, ?_, ?_⟩
  · simp only [gtPerf]; grind
  · simp only [gtPerf]; grind
  · show ¬ (100 : Rat) ≤ 1; grind
#print axioms g1_two_tests_blind_to_common_shortcut

/-- CONDITIONAL, FINAL (positive content of the check): a disagreement
    above ε DOES prove a specific factor exceeds ε (given the other
    is ≥ 0). -/
theorem g1_two_tests_detects_differential (st : GTState) (ε : Rat)
    (h1 : 0 ≤ st.spec 1) (hgap : ε < gtPerf st 0 - gtPerf st 1) :
    ε < st.spec 0 := by
  simp only [gtPerf] at hgap
  grind
#print axioms g1_two_tests_detects_differential

/-! ## §2. G2 — training transfers to other domains. -/

/-- Targeted per-sample gain beats generic (IF `g_t > g_g` — the
    empirical premise, §3 U-G1). The premise is the condition; the
    theorem is the exact consequence for the L gain. -/
theorem g2_targeted_beats_generic (B g_t g_g : Nat) (hB : 0 < B)
    (h : g_g < g_t) :
    B * g_g < B * g_t :=
  Nat.mul_lt_mul_of_pos_left h hB
#print axioms g2_targeted_beats_generic

/-- The targeted lemma proves the opposite too (its content IS the
    empirical premise): if the "targeted" gain is SMALLER, the
    inequality reverses. Nothing about training is proved here
    beyond the arithmetic. -/
theorem g2_targeted_lemma_proves_opposite (B g_t g_g : Nat) (hB : 0 < B)
    (h : g_t < g_g) :
    B * g_t < B * g_g :=
  Nat.mul_lt_mul_of_pos_left h hB
#print axioms g2_targeted_lemma_proves_opposite

/-- CONDITIONAL, FINAL (one step, non-strict): if a training step does
    not lower L and harms no specific factor, no domain's performance
    falls. -/
theorem g2_transfer_linear_le (st : GTState) (s : GTStep) (ha : 0 ≤ s.a)
    (hd : ∀ i, 0 ≤ s.d i) (i : Nat) :
    gtPerf st i ≤ gtPerf (gtApply st s) i := by
  have hdi := hd i
  show st.L + st.spec i ≤ (st.L + s.a) + (st.spec i + s.d i)
  grind
#print axioms g2_transfer_linear_le

/-- CONDITIONAL, FINAL (one step, strict): if a training step raises L
    and harms no specific factor, EVERY domain's performance rises. -/
theorem g2_transfer_linear (st : GTState) (s : GTStep) (ha : 0 < s.a)
    (hd : ∀ i, 0 ≤ s.d i) (i : Nat) :
    gtPerf st i < gtPerf (gtApply st s) i := by
  have hdi := hd i
  show st.L + st.spec i < (st.L + s.a) + (st.spec i + s.d i)
  grind
#print axioms g2_transfer_linear

/-- CONDITIONAL, FINAL (general monotone form): transfer does not need
    the additive form. If domain `i`'s performance is `f i L +
    spec i` with `f i` strictly increasing in L (the shared channel),
    then a step that raises L and harms no specific factor raises
    every domain — for ANY such `f`. -/
theorem g2_transfer_monotone (f : Nat → Rat → Rat)
    (hf : ∀ i L a, 0 < a → f i L < f i (L + a))
    (st : GTState) (s : GTStep) (ha : 0 < s.a)
    (hd : ∀ i, 0 ≤ s.d i) (i : Nat) :
    f i st.L + st.spec i < f i (gtApply st s).L + (gtApply st s).spec i := by
  have h1 := hf i st.L s.a ha
  have hdi := hd i
  show f i st.L + st.spec i < f i (st.L + s.a) + (st.spec i + s.d i)
  grind
#print axioms g2_transfer_monotone

/-- REFUTATION, FINAL: unconditional transfer is false. One training
    step with L gain 1 and a linguistic specific-factor change of -2
    raises the drawing score (0 → 1) while LOWERING the linguistic
    score (0 → -1). -/
theorem g2_ref_unconditional :
    ∃ (st : GTState) (s : GTStep),
      gtPerf (gtApply st s) 0 > gtPerf st 0 ∧
      gtPerf (gtApply st s) 2 < gtPerf st 2 := by
  refine ⟨⟨0, fun _ => 0⟩, ⟨1, fun i => -((i : Rat))⟩, ?_, ?_⟩
  · show (0 : Rat) + 1 + (0 + -((0 : Nat) : Rat)) > 0 + 0
    grind
  · show (0 : Rat) + 1 + (0 + -((2 : Nat) : Rat)) < 0 + 0
    grind
#print axioms g2_ref_unconditional

/-- CONDITIONAL, FINAL (one step, KL-bounded narrowing): if the harm
    to any specific factor is at most `k` times the L gain, with
    `k < 1`, then every domain still strictly rises, and the rise is
    at least `a - k·a` — the exact bound. -/
theorem g2_transfer_kl (st : GTState) (s : GTStep) (k : Rat)
    (hk1 : k < 1) (ha : 0 < s.a)
    (hd : ∀ i, -(k * s.a) ≤ s.d i) (i : Nat) :
    gtPerf st i < gtPerf (gtApply st s) i ∧
    s.a - k * s.a ≤ gtPerf (gtApply st s) i - gtPerf st i := by
  have hdi := hd i
  have hka : k * s.a < s.a := by
    have h1 := Rat.mul_lt_mul_of_pos_right hk1 ha
    rwa [Rat.one_mul] at h1
  constructor
  · show st.L + st.spec i < (st.L + s.a) + (st.spec i + s.d i)
    grind
  · show s.a - k * s.a ≤ ((st.L + s.a) + (st.spec i + s.d i)) - (st.L + st.spec i)
    grind
#print axioms g2_transfer_kl

/-! ### Run-level lemmas: sums over a training run. -/

theorem gtSumA_nonneg {steps : List GTStep} (h : ∀ s ∈ steps, 0 ≤ s.a) :
    0 ≤ gtSumA steps := by
  induction steps with
  | nil => show (0 : Rat) ≤ 0; exact Rat.le_refl
  | cons s ss ih =>
    have hs := h s (by simp)
    have ih' := ih (fun t ht => h t (by simp [ht]))
    show (0 : Rat) ≤ s.a + gtSumA ss
    exact Rat.add_nonneg hs ih'
#print axioms gtSumA_nonneg

theorem gtSumA_pos_of_exists {steps : List GTStep}
    (h : ∀ s ∈ steps, 0 ≤ s.a) (hex : ∃ s ∈ steps, 0 < s.a) :
    0 < gtSumA steps := by
  induction steps with
  | nil =>
    obtain ⟨s, hs, _⟩ := hex
    simp at hs
  | cons s ss ih =>
    by_cases hspos : 0 < s.a
    · have hrest : 0 ≤ gtSumA ss := gtSumA_nonneg (fun u hu => h u (by simp [hu]))
      show (0 : Rat) < s.a + gtSumA ss
      grind
    · obtain ⟨t, ht, hpos⟩ := hex
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact absurd hpos hspos
      · have ih' := ih (fun u hu => h u (by simp [hu])) ⟨t, ht, hpos⟩
        have hs := h s (by simp)
        show (0 : Rat) < s.a + gtSumA ss
        grind
#print axioms gtSumA_pos_of_exists

theorem gtSumD_nonneg (i : Nat) {steps : List GTStep}
    (h : ∀ s ∈ steps, ∀ j, 0 ≤ s.d j) :
    0 ≤ gtSumD i steps := by
  induction steps with
  | nil => show (0 : Rat) ≤ 0; exact Rat.le_refl
  | cons s ss ih =>
    have hs := h s (by simp) i
    have ih' := ih (fun t ht => h t (by simp [ht]))
    show (0 : Rat) ≤ s.d i + gtSumD i ss
    exact Rat.add_nonneg hs ih'
#print axioms gtSumD_nonneg

theorem gtSumD_ge_neg_kl (k : Rat) (i : Nat) {steps : List GTStep}
    (h : ∀ s ∈ steps, -(k * s.a) ≤ s.d i) :
    -(k * gtSumA steps) ≤ gtSumD i steps := by
  induction steps with
  | nil => show -(k * 0) ≤ 0; grind
  | cons s ss ih =>
    have hs := h s (by simp)
    have ih' := ih (fun t ht => h t (by simp [ht]))
    show -(k * (s.a + gtSumA ss)) ≤ s.d i + gtSumD i ss
    rw [Rat.mul_add]
    grind
#print axioms gtSumD_ge_neg_kl

theorem gtApplyList_L (st : GTState) (steps : List GTStep) :
    (gtApplyList st steps).L = st.L + gtSumA steps := by
  induction steps generalizing st with
  | nil => show st.L = st.L + 0; exact (Rat.add_zero st.L).symm
  | cons s ss ih =>
    have h1 := ih (gtApply st s)
    show (gtApplyList (gtApply st s) ss).L = st.L + (s.a + gtSumA ss)
    rw [h1]
    show (st.L + s.a) + gtSumA ss = st.L + (s.a + gtSumA ss)
    exact Rat.add_assoc _ _ _
#print axioms gtApplyList_L

theorem gtApplyList_spec (st : GTState) (steps : List GTStep) (i : Nat) :
    (gtApplyList st steps).spec i = st.spec i + gtSumD i steps := by
  induction steps generalizing st with
  | nil => show st.spec i = st.spec i + 0; exact (Rat.add_zero _).symm
  | cons s ss ih =>
    have h1 := ih (gtApply st s)
    show (gtApplyList (gtApply st s) ss).spec i = st.spec i + (s.d i + gtSumD i ss)
    rw [h1]
    show (st.spec i + s.d i) + gtSumD i ss = st.spec i + (s.d i + gtSumD i ss)
    exact Rat.add_assoc _ _ _
#print axioms gtApplyList_spec

/-! ### Run-level transfer theorems. -/

/-- CONDITIONAL, FINAL (whole run, non-strict): if no step lowers L
    and no step harms any specific factor, no domain's performance
    falls over the run. -/
theorem g2_transfer_list_le (st : GTState) (steps : List GTStep)
    (ha : ∀ s ∈ steps, 0 ≤ s.a) (hd : ∀ s ∈ steps, ∀ i, 0 ≤ s.d i) (i : Nat) :
    gtPerf st i ≤ gtPerf (gtApplyList st steps) i := by
  have hA := gtSumA_nonneg ha
  have hD := gtSumD_nonneg i hd
  show st.L + st.spec i ≤ (gtApplyList st steps).L + (gtApplyList st steps).spec i
  rw [gtApplyList_L, gtApplyList_spec]
  grind
#print axioms g2_transfer_list_le

/-- CONDITIONAL, FINAL (whole run, strict): if no step lowers L, no
    step harms any specific factor, and at least one step strictly
    raises L, then EVERY domain's performance strictly rises over the
    run. This is the transfer theorem in its run form. -/
theorem g2_transfer_list (st : GTState) (steps : List GTStep)
    (ha : ∀ s ∈ steps, 0 ≤ s.a) (hex : ∃ s ∈ steps, 0 < s.a)
    (hd : ∀ s ∈ steps, ∀ i, 0 ≤ s.d i) (i : Nat) :
    gtPerf st i < gtPerf (gtApplyList st steps) i := by
  have hA := gtSumA_pos_of_exists ha hex
  have hD := gtSumD_nonneg i hd
  show st.L + st.spec i < (gtApplyList st steps).L + (gtApplyList st steps).spec i
  rw [gtApplyList_L, gtApplyList_spec]
  grind
#print axioms g2_transfer_list

/-- CONDITIONAL, FINAL (whole run, KL-bounded narrowing): if every
    step's harm to any specific factor is at most `k` times its L
    gain, with `k < 1`, and at least one step strictly raises L, then
    every domain strictly rises over the run. -/
theorem g2_transfer_list_kl (st : GTState) (steps : List GTStep) (k : Rat)
    (hk1 : k < 1) (ha : ∀ s ∈ steps, 0 ≤ s.a) (hex : ∃ s ∈ steps, 0 < s.a)
    (hd : ∀ s ∈ steps, ∀ i, -(k * s.a) ≤ s.d i) (i : Nat) :
    gtPerf st i < gtPerf (gtApplyList st steps) i := by
  have hA := gtSumA_pos_of_exists ha hex
  have hD := gtSumD_ge_neg_kl k i (fun s hs => hd s hs i)
  have hka : k * gtSumA steps < gtSumA steps := by
    have h1 := Rat.mul_lt_mul_of_pos_right hk1 hA
    rwa [Rat.one_mul] at h1
  show st.L + st.spec i < (gtApplyList st steps).L + (gtApplyList st steps).spec i
  rw [gtApplyList_L, gtApplyList_spec]
  grind
#print axioms g2_transfer_list_kl

theorem gtSumD_nonneg_checked (i : Nat) (checked : List Nat) (hi : i ∈ checked)
    {steps : List GTStep}
    (h : ∀ s ∈ steps, ∀ j ∈ checked, 0 ≤ s.d j) :
    0 ≤ gtSumD i steps := by
  induction steps with
  | nil => show (0 : Rat) ≤ 0; exact Rat.le_refl
  | cons s ss ih =>
    have hs : 0 ≤ s.d i := h s (by simp) i hi
    have ih' : 0 ≤ gtSumD i ss := ih (fun t ht => h t (by simp [ht]))
    show (0 : Rat) ≤ s.d i + gtSumD i ss
    exact Rat.add_nonneg hs ih'
#print axioms gtSumD_nonneg_checked

/-- CONDITIONAL, FINAL (finite, checkable form): the conclusion is
    claimed only for the finitely many domains in `checked` — the
    no-harm premise is checkable only over finitely many domains,
    and this form says so explicitly. -/
theorem g2_transfer_list_finite (st : GTState) (steps : List GTStep)
    (checked : List Nat)
    (ha : ∀ s ∈ steps, 0 ≤ s.a) (hex : ∃ s ∈ steps, 0 < s.a)
    (hd : ∀ s ∈ steps, ∀ i ∈ checked, 0 ≤ s.d i) (i : Nat) (hi : i ∈ checked) :
    gtPerf st i < gtPerf (gtApplyList st steps) i := by
  have hA := gtSumA_pos_of_exists ha hex
  have hD : 0 ≤ gtSumD i steps := gtSumD_nonneg_checked i checked hi hd
  show st.L + st.spec i < (gtApplyList st steps).L + (gtApplyList st steps).spec i
  rw [gtApplyList_L, gtApplyList_spec]
  grind
#print axioms g2_transfer_list_finite

/-- REFUTATION (the no-harm premise is infinitary): checking no-harm
    on domains 0 and 1 only does NOT guarantee domain 2 — a step can
    harm no checked domain and still destroy an unchecked one. -/
theorem g2_no_harm_premise_infinitary :
    ∃ (st : GTState) (s : GTStep),
      (∀ i, i < 2 → 0 ≤ s.d i) ∧
      gtPerf (gtApply st s) 2 < gtPerf st 2 := by
  refine ⟨⟨0, fun _ => 0⟩, ⟨0, fun i => if i = 2 then (-1 : Rat) else 0⟩, ?_, ?_⟩
  · intro i hi
    by_cases h2 : i = 2
    · omega
    · simp [h2]
  · show (0 : Rat) + 0 + (0 + -1) < 0 + 0
    grind
#print axioms g2_no_harm_premise_infinitary

/-! ### G2 hardening: universal refutations. -/

/-- REFUTATION, FINAL (universal): for EVERY drawing gain a > 0 there
    is a training step with exactly that gain whose linguistic score
    FALLS. Drawing gain bounds nothing about the other domain. -/
theorem g2_any_draw_gain_can_harm {a : Rat} (_ha : 0 < a) :
    ∃ (st : GTState) (s : GTStep),
      gtPerf (gtApply st s) 0 = gtPerf st 0 + a ∧
      gtPerf (gtApply st s) 2 < gtPerf st 2 := by
  refine ⟨⟨0, fun _ => 0⟩, ⟨a, fun i => if i = 2 then -(a + 1) else 0⟩, ?_, ?_⟩
  · show (0 : Rat) + a + (0 + 0) = 0 + 0 + a
    grind
  · show (0 : Rat) + a + (0 + -(a + 1)) < 0 + 0
    grind
#print axioms g2_any_draw_gain_can_harm

/-- REFUTATION, FINAL: the SAME drawing gain (1, from 0) is compatible
    with linguistic transfer -1, 0, +1. The drawing gain does not
    determine the transfer at all. -/
theorem g2_same_gain_three_transfers :
    (∃ (st : GTState) (s : GTStep), gtPerf (gtApply st s) 0 = gtPerf st 0 + 1 ∧
      gtPerf (gtApply st s) 2 = gtPerf st 2 - 1) ∧
    (∃ (st : GTState) (s : GTStep), gtPerf (gtApply st s) 0 = gtPerf st 0 + 1 ∧
      gtPerf (gtApply st s) 2 = gtPerf st 2) ∧
    (∃ (st : GTState) (s : GTStep), gtPerf (gtApply st s) 0 = gtPerf st 0 + 1 ∧
      gtPerf (gtApply st s) 2 = gtPerf st 2 + 1) := by
  refine ⟨⟨⟨0, fun _ => 0⟩, ⟨1, fun i => if i = 2 then (-2 : Rat) else 0⟩, ?_, ?_⟩,
          ⟨⟨0, fun _ => 0⟩, ⟨1, fun i => if i = 2 then (-1 : Rat) else 0⟩, ?_, ?_⟩,
          ⟨⟨0, fun _ => 0⟩, ⟨1, fun i => if i = 2 then (0 : Rat) else 0⟩, ?_, ?_⟩⟩
  · show (0 : Rat) + 1 + (0 + 0) = 0 + 0 + 1
    grind
  · show (0 : Rat) + 1 + (0 + -2) = 0 + 0 - 1
    grind
  · show (0 : Rat) + 1 + (0 + 0) = 0 + 0 + 1
    grind
  · show (0 : Rat) + 1 + (0 + -1) = 0 + 0
    grind
  · show (0 : Rat) + 1 + (0 + 0) = 0 + 0 + 1
    grind
  · show (0 : Rat) + 1 + (0 + 0) = 0 + 0 + 1
    grind
#print axioms g2_same_gain_three_transfers

theorem gt_sumA_replicate (n : Nat) (s : GTStep) :
    gtSumA (List.replicate n s) = (n : Rat) * s.a := by
  induction n with
  | zero => simp [gtSumA]
  | succ n ih =>
    simp only [List.replicate_succ, gtSumA, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast, Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms gt_sumA_replicate

theorem gt_sumD_replicate (i : Nat) (n : Nat) (s : GTStep) :
    gtSumD i (List.replicate n s) = (n : Rat) * s.d i := by
  induction n with
  | zero => simp [gtSumD]
  | succ n ih =>
    simp only [List.replicate_succ, gtSumD, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast, Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms gt_sumD_replicate

/-- REFUTATION, FINAL (ceiling / saturation, M81): after ANY n ≥ 11
    saturated steps (L gain 0, linguistic loss 1/10 per step, drawing
    untouched), the drawing score is still at its ceiling (1) while
    the linguistic score is NEGATIVE. -/
theorem g2_ceiling_destroys_ling (n : Nat) (hn : 11 ≤ n) :
    gtPerf (gtApplyList ⟨1, fun _ => 0⟩ (List.replicate n ⟨0, fun i => if i = 2 then -(1 / 10 : Rat) else 0⟩)) 0 = 1 ∧
    gtPerf (gtApplyList ⟨1, fun _ => 0⟩ (List.replicate n ⟨0, fun i => if i = 2 then -(1 / 10 : Rat) else 0⟩)) 2 < 0 := by
  have hA : gtSumA (List.replicate n ⟨0, fun i => if i = 2 then -(1 / 10 : Rat) else 0⟩) = 0 := by
    rw [gt_sumA_replicate]
    show (n : Rat) * 0 = 0
    exact Rat.mul_zero _
  have hD0 : gtSumD 0 (List.replicate n ⟨0, fun i => if i = 2 then -(1 / 10 : Rat) else 0⟩) = 0 := by
    rw [gt_sumD_replicate]
    show (n : Rat) * 0 = 0
    exact Rat.mul_zero _
  have hD2 : gtSumD 2 (List.replicate n ⟨0, fun i => if i = 2 then -(1 / 10 : Rat) else 0⟩) = (n : Rat) * -(1 / 10 : Rat) := by
    rw [gt_sumD_replicate]
    rfl
  have hnR : (11 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
  constructor
  · simp only [gtPerf, gtApplyList_L, gtApplyList_spec, hA, hD0]
    grind
  · simp only [gtPerf, gtApplyList_L, gtApplyList_spec, hA, hD2]
    grind
#print axioms g2_ceiling_destroys_ling

/-- REFUTATION, FINAL: narrowing is not confined to one other domain.
    One step raises drawing 0 → 1 while BOTH linguistic and strategic
    scores fall 1 → 0. -/
theorem g2_three_domain_narrowing :
    ∃ (st : GTState) (s : GTStep),
      gtPerf (gtApply st s) 0 > gtPerf st 0 ∧
      gtPerf (gtApply st s) 2 < gtPerf st 2 ∧
      gtPerf (gtApply st s) 3 < gtPerf st 3 := by
  refine ⟨⟨0, fun _ => 0⟩, ⟨1, fun i => if i = 0 then 0 else -(2 : Rat)⟩, ?_, ?_, ?_⟩
  · show (0 : Rat) + 1 + (0 + 0) > 0 + 0
    grind
  · show (0 : Rat) + 1 + (0 + -2) < 0 + 0
    grind
  · show (0 : Rat) + 1 + (0 + -2) < 0 + 0
    grind
#print axioms g2_three_domain_narrowing

/-! ## §3. Empirical axioms — used by NO theorem.

    These state the empirical premises the conditional theorems need
    in order to apply to real models: the ε-bound on the program's
    specific factors, the KL bound on real training steps, and the
    additive decomposition of real performance. They are AXIOMS
    (empirical claims, not Lean theorems) and are deliberately used
    by nothing in this file — a theorem that used them would be
    resting on an unproven empirical claim. The `has_content`
    theorems below prove the axioms are non-vacuous: models violating
    each of them exist, so the axioms say something real. -/

/-- A real model's data: its latent state, its program scores, the
    training steps actually run on it, and the empirical quantities
    the conditional theorems would need: `eps` (the specific-factor
    bound), `k` (the KL bound), `gain_t` / `gain_g` (targeted vs
    generic L gains). -/
structure GTRealModel where
  L : Rat
  spec : Nat → Rat
  perf : Nat → Rat
  steps : List GTStep
  eps : Rat
  k : Rat
  gain_t : Rat
  gain_g : Rat

/-- U-G1 (empirical): targeted training gains more on L than generic
    training. NOT used by any theorem. -/
def gt_u1_targeted : Prop := ∀ (m : GTRealModel), m.gain_g < m.gain_t

/-- U-G2 (empirical): the program's specific factors are ε-bounded
    on real models (both program tests, 0 and 1). NOT used by any theorem. -/
def gt_u2_shortcut_bounded : Prop := ∀ (m : GTRealModel),
  0 ≤ m.spec 0 ∧ m.spec 0 ≤ m.eps ∧ 0 ≤ m.spec 1 ∧ m.spec 1 ≤ m.eps

/-- U-G3 (empirical): real training steps are KL-bounded in their
    narrowing. NOT used by any theorem. -/
def gt_u3_kl_bound : Prop := ∀ (m : GTRealModel),
  ∀ s ∈ m.steps, ∀ i, -(m.k * s.a) ≤ s.d i

/-- U-G4 (empirical): real performance decomposes additively into
    the shared factor plus domain-specific factors. NOT used by any
    theorem. -/
def gt_u4_additive_model : Prop := ∀ (m : GTRealModel) (i : Nat),
  m.perf i = m.L + m.spec i

/-- The targeted-gain axiom has content: a model violating it exists
    (generic gain 10, targeted gain 0). -/
theorem gt_u1_has_content :
    ∃ (m : GTRealModel), ¬ m.gain_g < m.gain_t := by
  refine ⟨⟨0, fun _ => 0, fun _ => 0, [], 1, 1, 0, 10⟩, ?_⟩
  show ¬ (10 : Rat) < 0
  grind
#print axioms gt_u1_has_content

/-- The ε-bound axiom has content: a model violating it exists
    (spec 0 = 100 while ε = 1). -/
theorem gt_u2_has_content :
    ∃ (m : GTRealModel), ¬ (0 ≤ m.spec 0 ∧ m.spec 0 ≤ m.eps) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 0, [], 1, 1, 0, 0⟩, ?_⟩
  show ¬ ((0 : Rat) ≤ 100 ∧ (100 : Rat) ≤ 1)
  grind
#print axioms gt_u2_has_content

/-- The KL-bound axiom has content: a step violating it exists. -/
theorem gt_u3_has_content :
    ∃ (m : GTRealModel),
      ¬ (∀ s ∈ m.steps, ∀ i, -(m.k * s.a) ≤ s.d i) := by
  refine ⟨⟨0, fun _ => 0, fun _ => 0, [⟨1, fun _ => -100⟩], 1, 1, 0, 0⟩, ?_⟩
  intro h
  have h1 := h ⟨1, fun _ => -100⟩ (by simp) 0
  simp at h1
  grind
#print axioms gt_u3_has_content

/-- The additive-model axiom has content: a model whose performance
    does NOT decompose additively exists. -/
theorem gt_u4_has_content :
    ∃ (m : GTRealModel) (i : Nat), m.perf i ≠ m.L + m.spec i := by
  refine ⟨⟨0, fun _ => 0, fun _ => 100, [], 1, 1, 0, 0⟩, 0, ?_⟩
  show (100 : Rat) ≠ 0 + 0
  grind
#print axioms gt_u4_has_content

end GT
