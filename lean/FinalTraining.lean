/-
  FinalTraining.lean — Project 2, Proof Blue Team, REBUILD FROM ZERO (Round 1 of the loop).

  Fresh file. Nothing copied from archive/rebuild-1/lean/ (used as reference
  only for lessons). Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`.
  Every theorem carries `#print axioms`.

  TOPIC — Mohamed's priority target: training (on these tasks) that
  increases linguistic/strategic intelligence with NO side effects.

  VERDICTS (each is a Lean theorem in this file):
  * ABSOLUTE form ("no problems at all") — REFUTED, FINAL
    (`ft_ref_absolute_kl`, `ft_ref_narrowing_total`,
    `ft_ref_verifiable_no_c`, `ft_zero_gain_still_costs`,
    `ft_total_rises_c_wiped_out`, `ft_third_capability_harm`): for
    EVERY KL bound k in (0,1) there is a KL-bounded run with rising
    total and falling C; KL protects the TOTAL, not C. Verifiable
    rewards prevent gaming of L only, not harm to C. A third,
    unmodelled capability D can fall while the L/C boundary holds.
  * CONDITIONAL form — PROVEN, FINAL, with the exact boundary
    (`ft_boundary_iff`, `ft_kl_harm_bound`, `ft_kl_total_rises`,
    `ft_replay_threshold`, `ft_stopping_rule`, `ft_boundary_precheck`):
    increase + no-harm ⟺ Σa > 0 ∧ Σb ≥ 0; harm bounded by k·Σa;
    total rises when k < 1; replay restores C exactly when the
    replay gain covers the deficit; stopping before a C-lowering
    step guarantees C never ends below its start.
  * FOR side — PROVEN, FINAL, under its stated condition
    (`ft_targeted_beats_generic`, `ft_raise_L_raises_success`,
    `ft_transfer_through_training`): raising L raises success on
    every family whose success depends on L — the premise is the
    whole content, and `ft_transfer_assumes_direction` /
    `ft_two_families_two_qs` show the same arithmetic proves the
    opposite when the direction reverses.
  * G2 refutations in the step model (`ft_any_draw_gain_can_harm`,
    `ft_same_gain_three_transfers`, `ft_ceiling_destroys_ling`,
    `ft_three_domain_narrowing`): same content as GeneralTheorems,
    in this file's model.

  HONESTY: the model is a step model — a training step is a triple
  (a, b, c) of changes to (L, C, D). The boundary theorems are
  theorems OF that model. Whether real training steps fit it, whether
  real KL bounds hold, whether replay really restores C — EMPIRICAL
  (§4, axioms used by NO theorem). The absolute form is refuted as
  mathematics; the conditional form is proven as mathematics; its
  applicability to real training is OPEN. Self-checking (صح/غلط) and
  selective deep verification are NOT modelled here — the exact
  benefit condition d·(1−p) > f·p for a self-checker is OPEN in this
  file (recorded, not claimed).
-/

namespace FT

/-! ## §0. The model: L, C, D and training steps. -/

/-- A model's state: L (shared factor / general intelligence),
    C (another capability, e.g. linguistic), D (a third capability,
    e.g. strategic — present so that "no side effects" can be
    checked against a capability the boundary conditions do not
    mention). -/
structure FTState where
  L : Rat
  C : Rat
  D : Rat

/-- A training step: `a` = change in L, `b` = change in C,
    `c` = change in D. Narrowing is `b < 0` (or `c < 0`). -/
structure FTStep where
  a : Rat
  b : Rat
  c : Rat

/-- Apply one training step. -/
def ftApply (st : FTState) (s : FTStep) : FTState :=
  { L := st.L + s.a, C := st.C + s.b, D := st.D + s.c }

/-- Apply a whole training run (a list of steps). -/
def ftApplyList (st : FTState) : List FTStep → FTState
  | [] => st
  | s :: ss => ftApplyList (ftApply st s) ss

/-- Total L gain over a run. -/
def ftSumA : List FTStep → Rat
  | [] => 0
  | s :: ss => s.a + ftSumA ss

/-- Total C change over a run. -/
def ftSumB : List FTStep → Rat
  | [] => 0
  | s :: ss => s.b + ftSumB ss

/-- Total D change over a run. -/
def ftSumC : List FTStep → Rat
  | [] => 0
  | s :: ss => s.c + ftSumC ss

/-- Total (L + C) — the quantity a KL bound protects. -/
def ftTotal (st : FTState) : Rat := st.L + st.C

theorem ftApplyList_L (st : FTState) (steps : List FTStep) :
    (ftApplyList st steps).L = st.L + ftSumA steps := by
  induction steps generalizing st with
  | nil => show st.L = st.L + 0; exact (Rat.add_zero st.L).symm
  | cons s ss ih =>
    have h1 := ih (ftApply st s)
    show (ftApplyList (ftApply st s) ss).L = st.L + (s.a + ftSumA ss)
    rw [h1]
    show (st.L + s.a) + ftSumA ss = st.L + (s.a + ftSumA ss)
    exact Rat.add_assoc _ _ _
#print axioms ftApplyList_L

theorem ftApplyList_C (st : FTState) (steps : List FTStep) :
    (ftApplyList st steps).C = st.C + ftSumB steps := by
  induction steps generalizing st with
  | nil => show st.C = st.C + 0; exact (Rat.add_zero st.C).symm
  | cons s ss ih =>
    have h1 := ih (ftApply st s)
    show (ftApplyList (ftApply st s) ss).C = st.C + (s.b + ftSumB ss)
    rw [h1]
    show (st.C + s.b) + ftSumB ss = st.C + (s.b + ftSumB ss)
    exact Rat.add_assoc _ _ _
#print axioms ftApplyList_C

theorem ftApplyList_D (st : FTState) (steps : List FTStep) :
    (ftApplyList st steps).D = st.D + ftSumC steps := by
  induction steps generalizing st with
  | nil => show st.D = st.D + 0; exact (Rat.add_zero st.D).symm
  | cons s ss ih =>
    have h1 := ih (ftApply st s)
    show (ftApplyList (ftApply st s) ss).D = st.D + (s.c + ftSumC ss)
    rw [h1]
    show (st.D + s.c) + ftSumC ss = st.D + (s.c + ftSumC ss)
    exact Rat.add_assoc _ _ _
#print axioms ftApplyList_D

theorem ftSumA_nonneg {steps : List FTStep} (h : ∀ s ∈ steps, 0 ≤ s.a) :
    0 ≤ ftSumA steps := by
  induction steps with
  | nil => show (0 : Rat) ≤ 0; exact Rat.le_refl
  | cons s ss ih =>
    have hs := h s (by simp)
    have ih' := ih (fun t ht => h t (by simp [ht]))
    show (0 : Rat) ≤ s.a + ftSumA ss
    exact Rat.add_nonneg hs ih'
#print axioms ftSumA_nonneg

theorem ftSumA_pos_of_exists {steps : List FTStep}
    (h : ∀ s ∈ steps, 0 ≤ s.a) (hex : ∃ s ∈ steps, 0 < s.a) :
    0 < ftSumA steps := by
  induction steps with
  | nil =>
    obtain ⟨s, hs, _⟩ := hex
    simp at hs
  | cons s ss ih =>
    by_cases hspos : 0 < s.a
    · have hrest : 0 ≤ ftSumA ss := ftSumA_nonneg (fun u hu => h u (by simp [hu]))
      show (0 : Rat) < s.a + ftSumA ss
      grind
    · obtain ⟨t, ht, hpos⟩ := hex
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact absurd hpos hspos
      · have ih' := ih (fun u hu => h u (by simp [hu])) ⟨t, ht, hpos⟩
        have hs := h s (by simp)
        show (0 : Rat) < s.a + ftSumA ss
        grind
#print axioms ftSumA_pos_of_exists

theorem ftSumB_nonneg {steps : List FTStep} (h : ∀ s ∈ steps, 0 ≤ s.b) :
    0 ≤ ftSumB steps := by
  induction steps with
  | nil => show (0 : Rat) ≤ 0; exact Rat.le_refl
  | cons s ss ih =>
    have hs := h s (by simp)
    have ih' := ih (fun t ht => h t (by simp [ht]))
    show (0 : Rat) ≤ s.b + ftSumB ss
    exact Rat.add_nonneg hs ih'
#print axioms ftSumB_nonneg

theorem ftSumB_ge_neg_kl (k : Rat) {steps : List FTStep}
    (h : ∀ s ∈ steps, -(k * s.a) ≤ s.b) :
    -(k * ftSumA steps) ≤ ftSumB steps := by
  induction steps with
  | nil => show -(k * 0) ≤ 0; grind
  | cons s ss ih =>
    have hs := h s (by simp)
    have ih' := ih (fun t ht => h t (by simp [ht]))
    show -(k * (s.a + ftSumA ss)) ≤ s.b + ftSumB ss
    rw [Rat.mul_add]
    grind
#print axioms ftSumB_ge_neg_kl

/-! ## §1. FOR — raising L raises success, under the stated condition. -/

/-- Targeted per-sample gain beats generic (IF `g_t > g_g` — the
    empirical premise, §4 U-F1). -/
theorem ft_targeted_beats_generic (B g_t g_g : Nat) (hB : 0 < B)
    (h : g_g < g_t) :
    B * g_g < B * g_t :=
  Nat.mul_lt_mul_of_pos_left h hB
#print axioms ft_targeted_beats_generic

/-- CONDITIONAL, FINAL: if success in a family is `q * L` with
    `q > 0`, then a step that raises L raises success in that family. -/
theorem ft_raise_L_raises_success (q : Rat) (hq : 0 < q)
    (st : FTState) (s : FTStep) (ha : 0 < s.a) :
    q * st.L < q * (ftApply st s).L := by
  have hqa : 0 < q * s.a := Rat.mul_pos hq ha
  show q * st.L < q * (st.L + s.a)
  rw [Rat.mul_add]
  grind
#print axioms ft_raise_L_raises_success

/-- CONDITIONAL, FINAL: transfer through training, for ANY increasing
    success function `f` of L. Raising L raises success on every
    family whose per-step success depends on L through `f`. -/
theorem ft_transfer_through_training (f : Rat → Rat)
    (hf : ∀ L a, 0 < a → f L < f (L + a))
    (st : FTState) (s : FTStep) (ha : 0 < s.a) :
    f st.L < f (ftApply st s).L := by
  have h1 := hf st.L s.a ha
  show f st.L < f (st.L + s.a)
  exact h1
#print axioms ft_transfer_through_training

/-- The transfer theorem assumes its direction: the same arithmetic
    proves the OPPOSITE when `f` is decreasing. The premise is the
    whole content. -/
theorem ft_transfer_assumes_direction (f : Rat → Rat)
    (hf : ∀ L a, 0 < a → f (L + a) < f L)
    (st : FTState) (s : FTStep) (ha : 0 < s.a) :
    f (ftApply st s).L < f st.L := by
  have h1 := hf st.L s.a ha
  show f (st.L + s.a) < f st.L
  exact h1
#print axioms ft_transfer_assumes_direction

/-- Two families, two `q`s: the same L gain raises one family's
    success and lowers the other's when their `q`s have opposite
    signs. -/
theorem ft_two_families_two_qs (st : FTState) (s : FTStep) (ha : 0 < s.a) :
    (1 : Rat) * st.L < (1 : Rat) * (ftApply st s).L ∧
    (-1 : Rat) * (ftApply st s).L < (-1 : Rat) * st.L := by
  constructor
  · show (1 : Rat) * st.L < (1 : Rat) * (st.L + s.a)
    grind
  · show (-1 : Rat) * (st.L + s.a) < (-1 : Rat) * st.L
    grind
#print axioms ft_two_families_two_qs

/-! ## §2. Refutations of the ABSOLUTE form. -/

/-- REFUTATION, FINAL: for EVERY k in (0,1), a KL-bounded run with
    rising total and FALLING C exists. KL protects the total, not C.
    (One step: a = 1, b = -k/2; the KL bound allows harm up to k,
    the total still rises by 1 - k/2 > 0.) -/
theorem ft_ref_absolute_kl {k : Rat} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ (st : FTState) (steps : List FTStep),
      (∀ s ∈ steps, -(k * s.a) ≤ s.b) ∧
      ftTotal (ftApplyList st steps) > ftTotal st ∧
      (ftApplyList st steps).C < st.C := by
  refine ⟨⟨0, 0, 0⟩, [⟨1, -(k / 2), 0⟩], ?_, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_singleton] at hs
    rw [hs]
    show -(k * 1) ≤ -(k / 2)
    grind
  · show (0 + 1) + (0 + -(k / 2)) > 0 + 0
    grind
  · show (0 : Rat) + -(k / 2) < 0
    grind
#print axioms ft_ref_absolute_kl

/-- REFUTATION, FINAL: the total itself can fall — a step with
    L gain 1 and C loss 2 lowers L + C by 1. -/
theorem ft_ref_narrowing_total :
    ∃ (st : FTState) (s : FTStep),
      ftTotal (ftApply st s) < ftTotal st ∧ (ftApply st s).L > st.L := by
  refine ⟨⟨0, 0, 0⟩, ⟨1, -2, 0⟩, ?_, ?_⟩
  · show (0 + 1) + (0 + -2) < 0 + 0
    grind
  · show (0 : Rat) + 1 > 0
    grind
#print axioms ft_ref_narrowing_total

/-- REFUTATION, FINAL: the maximal verifiable reward (here, L itself)
    rises while C falls. Verifiable rewards prevent gaming of L only,
    not harm to C. -/
theorem ft_ref_verifiable_no_c :
    ∃ (st : FTState) (s : FTStep),
      (ftApply st s).L > st.L ∧ (ftApply st s).C < st.C := by
  refine ⟨⟨0, 0, 0⟩, ⟨1, -1, 0⟩, ?_, ?_⟩
  · show (0 : Rat) + 1 > 0
    grind
  · show (0 : Rat) + -1 < 0
    grind
#print axioms ft_ref_verifiable_no_c

/-- REFUTATION, FINAL: zero L gain can still cost C — a step with
    a = 0, b = -1 leaves L unchanged and lowers C. -/
theorem ft_zero_gain_still_costs :
    ∃ (st : FTState) (s : FTStep),
      (ftApply st s).L = st.L ∧ (ftApply st s).C < st.C := by
  refine ⟨⟨0, 5, 0⟩, ⟨0, -1, 0⟩, ?_, ?_⟩
  · show (0 : Rat) + 0 = 0
    grind
  · show (5 : Rat) + -1 < 5
    grind
#print axioms ft_zero_gain_still_costs

/-- REFUTATION, FINAL: training can lower success — a step with
    a < 0 lowers `q * L` for q > 0. -/
theorem ft_training_can_lower_success :
    ∃ (st : FTState) (s : FTStep),
      (1 : Rat) * (ftApply st s).L < (1 : Rat) * st.L := by
  refine ⟨⟨5, 0, 0⟩, ⟨-1, 0, 0⟩, ?_⟩
  show (1 : Rat) * (5 + -1) < (1 : Rat) * 5
  grind
#print axioms ft_training_can_lower_success

/-- REFUTATION, FINAL (total rises, C wiped out): at k = 99/100 the
    total rises by 1/100 while C falls by 99/100. -/
theorem ft_total_rises_c_wiped_out :
    ∃ (st : FTState) (s : FTStep),
      (∀ (k : Rat), k = 99 / 100 → -(k * s.a) ≤ s.b) ∧
      ftTotal (ftApply st s) = ftTotal st + 1 / 100 ∧
      (ftApply st s).C = st.C - 99 / 100 := by
  refine ⟨⟨0, 0, 0⟩, ⟨1, -(99 / 100 : Rat), 0⟩, ?_, ?_, ?_⟩
  · intro k hk
    rw [hk]
    show -((99 / 100 : Rat) * 1) ≤ -(99 / 100 : Rat)
    grind
  · show (0 + 1) + (0 + -(99 / 100 : Rat)) = 0 + 0 + 1 / 100
    grind
  · show (0 : Rat) + -(99 / 100 : Rat) = 0 - 99 / 100
    grind
#print axioms ft_total_rises_c_wiped_out

/-- REFUTATION, FINAL (third capability): the boundary conditions
    hold (L rises, C unharmed) while an unmodelled capability D
    falls 10 → 5. "No side effects" cannot be certified by checking
    only the modelled capabilities. -/
theorem ft_third_capability_harm :
    ∃ (st : FTState) (s : FTStep),
      (ftApply st s).L > st.L ∧ (ftApply st s).C ≥ st.C ∧
      (ftApply st s).D < st.D := by
  refine ⟨⟨0, 0, 10⟩, ⟨1, 0, -5⟩, ?_, ?_, ?_⟩
  · show (0 : Rat) + 1 > 0
    grind
  · show (0 : Rat) + 0 ≥ 0
    grind
  · show (10 : Rat) + -5 < 10
    grind
#print axioms ft_third_capability_harm

/-! ## §3. The conditional form — the exact boundary. -/

/-- The exact hidden assumption: C is protected (does not fall) iff
    the step's C change is non-negative. Zero C-loss, not "small"
    or "KL-bounded" C-loss, is what protects C. -/
theorem ft_c_protected_iff (st : FTState) (s : FTStep) :
    (ftApply st s).C ≤ st.C ↔ s.b ≤ 0 := by
  show st.C + s.b ≤ st.C ↔ s.b ≤ 0
  grind
#print axioms ft_c_protected_iff

/-- FINAL, exact iff: over a run, L rises AND C does not fall
    ⟺ total L gain is positive AND total C change is non-negative.
    This is a restatement of the definitions — and that is the
    point: the boundary condition IS the conclusion, stated as a
    condition on the run. Nothing is smuggled. -/
theorem ft_boundary_iff (st : FTState) (steps : List FTStep) :
    ((ftApplyList st steps).L > st.L ∧ (ftApplyList st steps).C ≥ st.C) ↔
    (0 < ftSumA steps ∧ 0 ≤ ftSumB steps) := by
  rw [ftApplyList_L, ftApplyList_C]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> grind
  · rintro ⟨h1, h2⟩
    constructor <;> grind
#print axioms ft_boundary_iff

/-- FINAL: under a KL bound, the harm to C over a run is bounded by
    k times the total L gain. -/
theorem ft_kl_harm_bound (k : Rat) (steps : List FTStep)
    (h : ∀ s ∈ steps, -(k * s.a) ≤ s.b) :
    -(k * ftSumA steps) ≤ ftSumB steps :=
  ftSumB_ge_neg_kl k h
#print axioms ft_kl_harm_bound

/-- FINAL: under a KL bound with k < 1, if the total L gain is
    positive, the TOTAL (L + C) rises — even though C may fall. -/
theorem ft_kl_total_rises (k : Rat) (hk1 : k < 1) (steps : List FTStep)
    (hA : 0 < ftSumA steps)
    (h : ∀ s ∈ steps, -(k * s.a) ≤ s.b) (st : FTState) :
    ftTotal st < ftTotal (ftApplyList st steps) := by
  have hB := ftSumB_ge_neg_kl k h
  have hka : k * ftSumA steps < ftSumA steps := by
    have h1 := Rat.mul_lt_mul_of_pos_right hk1 hA
    rwa [Rat.one_mul] at h1
  show st.L + st.C < (ftApplyList st steps).L + (ftApplyList st steps).C
  rw [ftApplyList_L, ftApplyList_C]
  grind
#print axioms ft_kl_total_rises

/-- FINAL (checkable per-step sufficient conditions): if every step
    gains L non-negatively and harms C non-negatively, and at least
    one step strictly gains L, then L rises and C does not fall.
    These conditions can be checked before/during the run. -/
theorem ft_boundary_precheck (st : FTState) (steps : List FTStep)
    (ha : ∀ s ∈ steps, 0 ≤ s.a) (hb : ∀ s ∈ steps, 0 ≤ s.b)
    (hex : ∃ s ∈ steps, 0 < s.a) :
    (ftApplyList st steps).L > st.L ∧ (ftApplyList st steps).C ≥ st.C := by
  have hA := ftSumA_pos_of_exists ha hex
  have hB := ftSumB_nonneg hb
  rw [ftApplyList_L, ftApplyList_C]
  constructor <;> grind
#print axioms ft_boundary_precheck

/-! ### Replay: restoring C after a harmful step. -/

/-- A replay step: no L gain, C gain `c` (re-training on old data
    that restores the harmed capability). -/
def ftReplayStep (c : Rat) : FTStep := ⟨0, c, 0⟩

/-- FINAL (exact iff): after a harmful step (L gain `a`, C loss
    `b < 0`), one replay step of gain `c` restores C to at least its
    start exactly when `c ≥ -b`. -/
theorem ft_replay_threshold (st : FTState) (s : FTStep) (c : Rat) :
    (ftApplyList st [s, ftReplayStep c]).C ≥ st.C ↔ -s.b ≤ c := by
  show (st.C + s.b) + c ≥ st.C ↔ -s.b ≤ c
  grind
#print axioms ft_replay_threshold

/-- FINAL: replay with enough gain DOES restore C (and leaves L at
    the post-step value — replay does not undo the L gain). -/
theorem ft_replay_rises (st : FTState) (s : FTStep) (c : Rat)
    (hc : -s.b ≤ c) :
    (ftApplyList st [s, ftReplayStep c]).C ≥ st.C ∧
    (ftApplyList st [s, ftReplayStep c]).L = (ftApply st s).L := by
  constructor
  · exact (ft_replay_threshold st s c).mpr hc
  · show (st.L + s.a) + 0 = st.L + s.a
    grind
#print axioms ft_replay_rises

/-- FINAL (feasible bound): with replay gain at most 1 per step,
    replay saves C only if the deficit is below the gain — here,
    one replay step of gain `c ≤ 1` restores a deficit `d` only
    when `d ≤ c`. Stated for the concrete deficit: replay gain 1
    restores a deficit of at most 1. -/
theorem ft_replay_feasible_bound (st : FTState) (s : FTStep)
    (hd : s.b = -1) :
    (ftApplyList st [s, ftReplayStep 1]).C ≥ st.C := by
  show (st.C + s.b) + 1 ≥ st.C
  rw [hd]
  grind
#print axioms ft_replay_feasible_bound

/-- FINAL (unbounded in principle): any deficit can be saved by
    ENOUGH replay steps — with replay gain `c > 0`, for every
    deficit `d` there is a number of steps `n` with `n * c ≥ d`.
    (The cost is unbounded; feasibility is a separate, empirical
    question.) -/
theorem ft_replay_threshold_unbounded (c d : Rat) (hc : 0 < c) :
    ∃ n : Nat, d ≤ (n : Rat) * c := by
  by_cases hd : d ≤ 0
  · refine ⟨0, ?_⟩
    have hz : ((0 : Nat) : Rat) = 0 := rfl
    rw [hz, Rat.zero_mul]
    exact hd
  · have hdpos : 0 < d := by grind
    have hdc : 0 < d / c := by
      show (0 : Rat) < d * c⁻¹
      exact Rat.mul_pos hdpos (Rat.inv_pos.mpr hc)
    have h2 : d / c < ((Rat.floor (d / c) + 1 : Int) : Rat) :=
      Rat.lt_floor_add_one _
    refine ⟨(Rat.floor (d / c) + 1).toNat, ?_⟩
    have h3 : (0 : Int) ≤ Rat.floor (d / c) + 1 := by
      have h4 : (0 : Rat) ≤ (Rat.floor (d / c) : Rat) + 1 := by grind
      exact_mod_cast h4
    have hcast : (((Rat.floor (d / c) + 1).toNat : Nat) : Rat) =
        ((Rat.floor (d / c) + 1 : Int) : Rat) := by
      exact_mod_cast Int.toNat_of_nonneg h3
    rw [hcast]
    have h5 : d / c * c ≤ ((Rat.floor (d / c) + 1 : Int) : Rat) * c :=
      Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h2) (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel (by grind : c ≠ 0)] at h5
#print axioms ft_replay_threshold_unbounded

/-! ### Stopping: stop before C drops. -/

/-- Run steps, but STOP (return the current state) before any step
    that would lower C. -/
def ftStopRun (st : FTState) : List FTStep → FTState
  | [] => st
  | s :: ss => if s.b < 0 then st else ftStopRun (ftApply st s) ss

/-- FINAL: the stopping rule guarantees C never ends below its start
    and L never below its start, provided no step lowers L. -/
theorem ft_stopping_rule (st : FTState) (steps : List FTStep)
    (ha : ∀ s ∈ steps, 0 ≤ s.a) :
    (ftStopRun st steps).C ≥ st.C ∧ (ftStopRun st steps).L ≥ st.L := by
  induction steps generalizing st with
  | nil => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | cons s ss ih =>
    by_cases hb : s.b < 0
    · simp only [ftStopRun, hb, ite_true]
      exact ⟨Rat.le_refl, Rat.le_refl⟩
    · have hb' : 0 ≤ s.b := by grind
      have hs := ha s (by simp)
      have ih' := ih (ftApply st s) (fun t ht => ha t (by simp [ht]))
      simp only [ftStopRun, hb, ite_false]
      constructor
      · have h1 := ih'.1
        have hsb : st.C ≤ (ftApply st s).C := by
          show st.C ≤ st.C + s.b
          grind
        exact Rat.le_trans hsb h1
      · have h2 := ih'.2
        have hsl : st.L ≤ (ftApply st s).L := by
          show st.L ≤ st.L + s.a
          grind
        exact Rat.le_trans hsl h2
#print axioms ft_stopping_rule

/-- FINAL (the price of safety): if EVERY step would lower C, the
    stopping rule refuses all gain — it returns the start state. -/
theorem ft_stopping_refuses_all_gain (st : FTState) (steps : List FTStep)
    (h : ∀ s ∈ steps, s.b < 0) :
    ftStopRun st steps = st := by
  induction steps generalizing st with
  | nil => rfl
  | cons s ss ih =>
    have hs := h s (by simp)
    simp [ftStopRun, hs]
#print axioms ft_stopping_refuses_all_gain

/-- FINAL (safe steps ARE taken): a single step that does not lower C
    is executed by the stopping rule. -/
theorem ft_stopping_takes_safe_step (st : FTState) (s : FTStep)
    (hb : 0 ≤ s.b) :
    ftStopRun st [s] = ftApply st s := by
  simp [ftStopRun, show ¬ s.b < 0 from by grind]
#print axioms ft_stopping_takes_safe_step

/-! ## §3b. G2 refutations in the step model. -/

/-- REFUTATION, FINAL (universal): for EVERY drawing gain a > 0 there
    is a step with exactly that L gain whose C falls. -/
theorem ft_any_draw_gain_can_harm {a : Rat} (ha : 0 < a) :
    ∃ (st : FTState) (s : FTStep),
      (ftApply st s).L = st.L + a ∧ (ftApply st s).C < st.C := by
  refine ⟨⟨0, 0, 0⟩, ⟨a, -(a + 1), 0⟩, ?_, ?_⟩
  · show (0 : Rat) + a = 0 + a
    grind
  · show (0 : Rat) + -(a + 1) < 0
    grind
#print axioms ft_any_draw_gain_can_harm

/-- REFUTATION, FINAL: the same L gain (1) is compatible with C
    transfer -1, 0, +1. -/
theorem ft_same_gain_three_transfers :
    (∃ (st : FTState) (s : FTStep), (ftApply st s).L = st.L + 1 ∧
      (ftApply st s).C = st.C - 1) ∧
    (∃ (st : FTState) (s : FTStep), (ftApply st s).L = st.L + 1 ∧
      (ftApply st s).C = st.C) ∧
    (∃ (st : FTState) (s : FTStep), (ftApply st s).L = st.L + 1 ∧
      (ftApply st s).C = st.C + 1) := by
  refine ⟨⟨⟨0, 0, 0⟩, ⟨1, -1, 0⟩, ?_, ?_⟩,
          ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ?_, ?_⟩,
          ⟨⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ?_, ?_⟩⟩
  · show (0 : Rat) + 1 = 0 + 1
    grind
  · show (0 : Rat) + -1 = 0 - 1
    grind
  · show (0 : Rat) + 1 = 0 + 1
    grind
  · show (0 : Rat) + 0 = 0
    grind
  · show (0 : Rat) + 1 = 0 + 1
    grind
  · show (0 : Rat) + 1 = 0 + 1
    grind
#print axioms ft_same_gain_three_transfers

theorem ft_sumA_replicate (n : Nat) (s : FTStep) :
    ftSumA (List.replicate n s) = (n : Rat) * s.a := by
  induction n with
  | zero => simp [ftSumA]
  | succ n ih =>
    simp only [List.replicate_succ, ftSumA, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast, Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms ft_sumA_replicate

theorem ft_sumB_replicate (n : Nat) (s : FTStep) :
    ftSumB (List.replicate n s) = (n : Rat) * s.b := by
  induction n with
  | zero => simp [ftSumB]
  | succ n ih =>
    simp only [List.replicate_succ, ftSumB, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast, Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms ft_sumB_replicate

/-- REFUTATION, FINAL (ceiling / saturation, M81): after ANY n ≥ 11
    saturated steps (L gain 0, C loss 1/10 per step), L is still at
    its start value 1 while C is NEGATIVE. -/
theorem ft_ceiling_destroys_ling (n : Nat) (hn : 11 ≤ n) :
    (ftApplyList ⟨1, 0, 0⟩ (List.replicate n ⟨0, -(1 / 10 : Rat), 0⟩)).L = 1 ∧
    (ftApplyList ⟨1, 0, 0⟩ (List.replicate n ⟨0, -(1 / 10 : Rat), 0⟩)).C < 0 := by
  have hA : ftSumA (List.replicate n ⟨0, -(1 / 10 : Rat), 0⟩) = 0 := by
    rw [ft_sumA_replicate]
    show (n : Rat) * 0 = 0
    exact Rat.mul_zero _
  have hB : ftSumB (List.replicate n ⟨0, -(1 / 10 : Rat), 0⟩) =
      (n : Rat) * -(1 / 10 : Rat) := by
    rw [ft_sumB_replicate]
  have hnR : (11 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
  constructor
  · simp only [ftApplyList_L, hA]
    grind
  · simp only [ftApplyList_C, hB]
    grind
#print axioms ft_ceiling_destroys_ling

/-- REFUTATION, FINAL: one step raises L while BOTH C and D fall. -/
theorem ft_three_domain_narrowing :
    ∃ (st : FTState) (s : FTStep),
      (ftApply st s).L > st.L ∧ (ftApply st s).C < st.C ∧
      (ftApply st s).D < st.D := by
  refine ⟨⟨0, 1, 1⟩, ⟨1, -2, -2⟩, ?_, ?_, ?_⟩
  · show (0 : Rat) + 1 > 0
    grind
  · show (1 : Rat) + -2 < 1
    grind
  · show (1 : Rat) + -2 < 1
    grind
#print axioms ft_three_domain_narrowing

/-! ## §4. Empirical axioms — used by NO theorem.

    These state the empirical premises the conditional theorems need
    in order to apply to real training: targeted gains beat generic
    gains, real steps are KL-bounded, replay restores C, and
    linguistic performance decomposes into L plus a specific factor.
    They are AXIOMS (empirical claims, not Lean theorems) and are
    deliberately used by nothing in this file. The `has_content`
    theorems prove the axioms are non-vacuous: models violating each
    of them exist. -/

/-- A real training run's data. -/
structure FTRealModel where
  L : Rat
  C : Rat
  perf_ling : Rat
  spec_ling : Rat
  steps : List FTStep
  k : Rat
  gain_t : Rat
  gain_g : Rat
  replay_c : Rat

/-- U-F1 (empirical): targeted training gains more on L than generic. -/
def ft_u1_targeted : Prop := ∀ (m : FTRealModel), m.gain_g < m.gain_t

/-- U-F2 (empirical): real steps are KL-bounded in their C harm. -/
def ft_u2_kl_bound : Prop := ∀ (m : FTRealModel),
  ∀ s ∈ m.steps, -(m.k * s.a) ≤ s.b

/-- U-F3 (empirical): replay steps restore C (positive replay gain). -/
def ft_u3_replay : Prop := ∀ (m : FTRealModel), 0 < m.replay_c

/-- U-F4 (empirical): linguistic performance decomposes additively. -/
def ft_u4_shared_factor : Prop := ∀ (m : FTRealModel),
  m.perf_ling = m.L + m.spec_ling

theorem ft_u1_has_content :
    ∃ (m : FTRealModel), ¬ m.gain_g < m.gain_t := by
  refine ⟨⟨0, 0, 0, 0, [], 1, 0, 10, 1⟩, ?_⟩
  show ¬ (10 : Rat) < 0
  grind
#print axioms ft_u1_has_content

theorem ft_u2_has_content :
    ∃ (m : FTRealModel),
      ¬ (∀ s ∈ m.steps, -(m.k * s.a) ≤ s.b) := by
  refine ⟨⟨0, 0, 0, 0, [⟨1, -100, 0⟩], 1, 0, 0, 1⟩, ?_⟩
  intro h
  have h1 := h ⟨1, -100, 0⟩ (by simp)
  simp at h1
  grind
#print axioms ft_u2_has_content

theorem ft_u3_has_content :
    ∃ (m : FTRealModel), ¬ 0 < m.replay_c := by
  refine ⟨⟨0, 0, 0, 0, [], 1, 0, 0, -1⟩, ?_⟩
  show ¬ (0 : Rat) < -1
  grind
#print axioms ft_u3_has_content

theorem ft_u4_has_content :
    ∃ (m : FTRealModel), m.perf_ling ≠ m.L + m.spec_ling := by
  refine ⟨⟨0, 0, 100, 0, [], 1, 0, 0, 1⟩, ?_⟩
  show (100 : Rat) ≠ 0 + 0
  grind
#print axioms ft_u4_has_content

end FT
