/-
  ConfigurableScoring.lean — configurable evaluation criteria,
  2026-12-18, ordered by Mohamed.

  DESIGN (Mohamed, 2026-12-18): evaluation criteria are adjustable
  by users; the dispute is about the RELATIVE scoring points,
  while the tool deterministically measures right/wrong against
  the one explicit proven unique solution, which is fixed.
  The engine is dynamic in evaluation, fixed in proven solution.

  MODEL (abstract, standalone Lean 4.36.0, no Mathlib, no imports,
  no `sorry`, no `native_decide`; every theorem carries a
  `#print axioms` line at the end of the file):
  * A reply is summarised by violation counts against the proven
    unique ideal: cell mismatches `c`, rule violations `r`,
    form issues `f`, semantic-wrong count `s` (all `Nat`).
    The ideal reply is all zeros.
  * A scoring profile carries integer weights `(wc, wr, wf, ws)`
    and a `countForm` flag. When `countForm = false` the
    effective form weight is 0 whatever `wf` says.
    A profile is VALID iff all four weights are `≥ 0`.
  * `verdict p a` takes the profile as an argument (mirroring
    the engine API) but its definition never looks at it:
    verdict = 1 iff the reply is ideal. Invariance under
    profile choice therefore holds BY CONSTRUCTION of this
    model — the separation is the design. That the Python/Rust
    code preserves the separation is TESTED, not proven here.
  * `penalty p a` is the weighted sum of violation counts
    (effective form weight). The relative score is
        score p a = 1          if a is ideal,
        score p a = -penalty   otherwise.
    I.e. a non-ideal reply pays a fixed failure gap of 1 plus
    its penalty: `1 - (1 + penalty)`. This formulation is
    chosen deliberately over a cap such as
    `min (1 - penalty) (1 - eps)`: a cap collapses all
    sufficiently-small penalties to one value and breaks
    strict monotonicity, while the failure-gap form keeps
    the ideal the unique maximiser at exactly 1 and keeps
    every strict penalty increase strictly visible among
    non-ideal replies, even at zero weights. The price,
    stated honestly: the relative layer is unbounded below
    (large penalties give large negative scores); it is a
    relative-points layer, not a normalised [0,1] score.
    Any later normalisation is outside this model.

  PROVEN:
  * Verdict invariance for ARBITRARY profiles (valid or not):
    `verdict p a = verdict q a`, and verdict = 1 iff the
    reply equals the ideal reply.
  * Under any valid profile the ideal scores exactly 1 and
    every non-ideal reply scores `≤ 0 < 1` — strictly below
    the full grade even if all weights are zero or form is
    not counted. Score = 1 iff reply = ideal (unique
    maximiser). Mechanism: a penalty-0 non-ideal reply still
    scores exactly 0, never 1 (`penalty_zero_nonideal_score`).
  * Monotonicity under a valid profile: componentwise-more
    violations never raise the score; if a positively
    weighted component strictly increases (form counts only
    via its effective weight), the score strictly drops.
  * Form not counted (`countForm = false`): penalty is
    invariant under changing the form count and independent
    of `wf`; score is invariant under form changes between
    two non-ideal replies; but a form-only-flawed reply
    still has verdict 0 and score exactly 0 < 1 — the
    failure gap is not waived. Contrast: counted form with
    positive weight strictly lowers the score.

  REFUTED (explicit witnesses, as theorems):
  * Negative weights break monotonicity: a reply with more
    violations scores strictly higher, and a non-ideal reply
    can exceed the full grade (`negative_weight_breaks_...`).
    Non-negativity of weights is load-bearing, not cosmetic.
  * Zero weights collapse distinctions in the relative
    layer: two distinct non-ideal replies with different
    violation counts get equal score — but both stay `< 1`
    with verdict 0. The collapse is confined to relative
    points; right/wrong is untouched.
  * Profile choice flips relative ranking: two imperfect
    replies A, B and two VALID profiles p, q with
    `score p A > score p B` but `score q A < score q B`,
    verdicts 0 under both. This flip is exactly the
    legitimate dispute space Mohamed described; it cannot
    reach the verdict.

  LIMIT: this proves properties of the abstract scoring
  MODEL. Uniqueness of each generated task's solution is
  certified per task by the engine (propagation) and is
  represented here only by the fixed ideal reply; that the
  implementation computes these counts/verdict/score as
  modelled is tested, not proven.
-/

namespace ConfigurableScoring

/-- A reply summarised by violation counts against the proven
    unique ideal: cell mismatches, rule violations, form
    issues, semantic-wrong count. -/
structure Reply where
  c : Nat
  r : Nat
  f : Nat
  s : Nat
  deriving DecidableEq

/-- A user-adjustable scoring profile: integer weights per
    violation kind, plus whether form issues are counted. -/
structure Profile where
  wc : Int
  wr : Int
  wf : Int
  ws : Int
  countForm : Bool
  deriving DecidableEq

/-- The one explicit proven unique solution, as a reply:
    zero violations of every kind. Fixed; no profile
    parameter reaches it. -/
def idealReply : Reply := ⟨0, 0, 0, 0⟩

/-- A reply is ideal iff every violation count is zero. -/
def IsIdeal (a : Reply) : Prop :=
  a.c = 0 ∧ a.r = 0 ∧ a.f = 0 ∧ a.s = 0

instance (a : Reply) : Decidable (IsIdeal a) := by
  unfold IsIdeal; infer_instance

/-- A profile is valid iff all weights are non-negative.
    (The `countForm` flag needs no condition: switching form
    off only zeroes its effective weight.) -/
def Valid (p : Profile) : Prop :=
  0 ≤ p.wc ∧ 0 ≤ p.wr ∧ 0 ≤ p.wf ∧ 0 ≤ p.ws

instance (p : Profile) : Decidable (Valid p) := by
  unfold Valid; infer_instance

/-- Effective form weight: `wf` if form is counted, else 0. -/
def effWf (p : Profile) : Int :=
  if p.countForm then p.wf else 0

/-- Binary verdict. The profile argument mirrors the engine
    API; the definition deliberately never inspects it.
    Right/wrong is measured against the fixed ideal only. -/
def verdict (_p : Profile) (a : Reply) : Nat :=
  if IsIdeal a then 1 else 0

/-- Weighted violation total under a profile. -/
def penalty (p : Profile) (a : Reply) : Int :=
  p.wc * (a.c : Int) + p.wr * (a.r : Int)
    + effWf p * (a.f : Int) + p.ws * (a.s : Int)

/-- Relative score: full grade 1 for the ideal; otherwise
    the fixed failure gap plus penalty, `1 - (1 + penalty)`.
    See the header for why this form, not a cap. -/
def score (p : Profile) (a : Reply) : Int :=
  if IsIdeal a then 1 else -penalty p a

/-- Componentwise violation order: `a` has no more violations
    of any kind than `b`. -/
def ViolLe (a b : Reply) : Prop :=
  a.c ≤ b.c ∧ a.r ≤ b.r ∧ a.f ≤ b.f ∧ a.s ≤ b.s

instance (a b : Reply) : Decidable (ViolLe a b) := by
  unfold ViolLe; infer_instance

/-- A strict increase in at least one positively weighted
    component (form via its effective weight, so uncounted
    form can never trigger strictness). -/
def StrictIncrease (p : Profile) (a b : Reply) : Prop :=
  (0 < p.wc ∧ a.c < b.c) ∨ (0 < p.wr ∧ a.r < b.r)
    ∨ (0 < effWf p ∧ a.f < b.f) ∨ (0 < p.ws ∧ a.s < b.s)

/-! ## §1 Verdict: fixed, profile-invariant -/

theorem isIdeal_iff_eq_ideal (a : Reply) :
    IsIdeal a ↔ a = idealReply := by
  obtain ⟨c, r, f, s⟩ := a
  unfold IsIdeal idealReply
  simp only [Reply.mk.injEq]

theorem idealReply_isIdeal : IsIdeal idealReply :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Verdict = 1 iff the reply is ideal, for every profile,
    valid or not. -/
theorem verdict_eq_one_iff (p : Profile) (a : Reply) :
    verdict p a = 1 ↔ IsIdeal a := by
  unfold verdict
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun hv => absurd hv (by decide), fun hc => absurd hc h⟩

/-- Verdict = 1 iff the reply equals the one proven unique
    solution. -/
theorem verdict_eq_one_iff_eq_ideal (p : Profile) (a : Reply) :
    verdict p a = 1 ↔ a = idealReply := by
  rw [verdict_eq_one_iff, isIdeal_iff_eq_ideal]

/-- KEY: verdict invariance. No profile choice — valid,
    zero-weighted, form-blind, or even invalid — can move
    the right/wrong verdict. -/
theorem verdict_invariance (p q : Profile) (a : Reply) :
    verdict p a = verdict q a := rfl

theorem verdict_ideal (p : Profile) :
    verdict p idealReply = 1 := rfl

theorem verdict_nonideal (p : Profile) (a : Reply)
    (h : ¬ IsIdeal a) : verdict p a = 0 := by
  unfold verdict; rw [ite_eq_right h]

/-! ## §2 Penalty and score under a valid profile -/

theorem effWf_nonneg_of_valid (p : Profile) (hp : Valid p) :
    0 ≤ effWf p := by
  unfold effWf; split
  · exact hp.2.2.1
  · exact Int.le_refl 0

theorem effWf_eq_zero_of_not_countForm (p : Profile)
    (h : p.countForm = false) : effWf p = 0 := by
  unfold effWf; rw [ite_eq_right (by simp [h])]

theorem effWf_eq_of_countForm (p : Profile)
    (h : p.countForm = true) : effWf p = p.wf := by
  unfold effWf; rw [ite_eq_left (by simp [h])]

/-- One penalty term is monotone in its count when its
    weight is non-negative. -/
theorem term_le_of_nonneg {w : Int} {x y : Nat}
    (hw : 0 ≤ w) (h : x ≤ y) :
    w * (x : Int) ≤ w * (y : Int) :=
  Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) hw

/-- One penalty term is strictly monotone in its count when
    its weight is positive. -/
theorem term_lt_of_pos {w : Int} {x y : Nat}
    (hw : 0 < w) (h : x < y) :
    w * (x : Int) < w * (y : Int) :=
  Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr h) hw

theorem penalty_ideal_eq_zero (p : Profile) :
    penalty p idealReply = 0 := by
  unfold penalty idealReply; simp

theorem penalty_nonneg_of_valid (p : Profile) (hp : Valid p)
    (a : Reply) : 0 ≤ penalty p a := by
  unfold penalty
  have h1 : 0 ≤ p.wc * (a.c : Int) :=
    Int.mul_nonneg hp.1 (Int.natCast_nonneg a.c)
  have h2 : 0 ≤ p.wr * (a.r : Int) :=
    Int.mul_nonneg hp.2.1 (Int.natCast_nonneg a.r)
  have h3 : 0 ≤ effWf p * (a.f : Int) :=
    Int.mul_nonneg (effWf_nonneg_of_valid p hp)
      (Int.natCast_nonneg a.f)
  have h4 : 0 ≤ p.ws * (a.s : Int) :=
    Int.mul_nonneg hp.2.2.2 (Int.natCast_nonneg a.s)
  omega

theorem score_ideal (p : Profile) :
    score p idealReply = 1 := rfl

/-- Mechanism of the failure gap: a non-ideal reply whose
    penalty happens to be 0 (zero weights, or its only flaws
    uncounted) still scores exactly 0, never the full
    grade. Holds for arbitrary profiles. -/
theorem penalty_zero_nonideal_score (p : Profile) (a : Reply)
    (h : ¬ IsIdeal a) (hpen : penalty p a = 0) :
    score p a = 0 := by
  unfold score; rw [ite_eq_right h, hpen]; rfl

/-- Under a valid profile every non-ideal reply scores
    `≤ 0`, hence strictly below the full grade 1 — even
    with all weights zero or form uncounted, since validity
    is the only hypothesis. -/
theorem score_nonideal_le_zero_of_valid (p : Profile)
    (hp : Valid p) (a : Reply) (h : ¬ IsIdeal a) :
    score p a ≤ 0 := by
  unfold score; rw [ite_eq_right h]
  have := penalty_nonneg_of_valid p hp a
  omega

theorem score_nonideal_lt_one_of_valid (p : Profile)
    (hp : Valid p) (a : Reply) (h : ¬ IsIdeal a) :
    score p a < 1 := by
  have := score_nonideal_le_zero_of_valid p hp a h
  omega

theorem score_le_one_of_valid (p : Profile) (hp : Valid p)
    (a : Reply) : score p a ≤ 1 := by
  by_cases h : IsIdeal a
  · unfold score; rw [ite_eq_left h]; exact Int.le_refl 1
  · have := score_nonideal_le_zero_of_valid p hp a h
    omega

/-- Ideal maximal and unique: under any valid profile,
    score = 1 iff the reply IS the proven unique solution.
    No profile can promote an imperfect reply to full
    grade, and none can demote the ideal. -/
theorem score_eq_one_iff_eq_ideal_of_valid (p : Profile)
    (hp : Valid p) (a : Reply) :
    score p a = 1 ↔ a = idealReply := by
  constructor
  · intro hs
    by_cases hne : a = idealReply
    · exact hne
    · have hni : ¬ IsIdeal a := by
        rw [isIdeal_iff_eq_ideal]; exact hne
      have := score_nonideal_lt_one_of_valid p hp a hni
      omega
  · intro h; rw [h]; exact score_ideal p

/-- Verdict and full grade agree under a valid profile:
    the relative layer's top value is reached exactly on
    the verdict-1 reply. -/
theorem verdict_eq_one_iff_score_eq_one_of_valid
    (p : Profile) (hp : Valid p) (a : Reply) :
    verdict p a = 1 ↔ score p a = 1 := by
  rw [verdict_eq_one_iff_eq_ideal,
    score_eq_one_iff_eq_ideal_of_valid p hp]

/-! ## §3 Monotonicity under a valid profile -/

/-- Non-ideality propagates upward in the violation order:
    a reply with at least the violations of a non-ideal
    reply is non-ideal. -/
theorem nonideal_of_violLe (a b : Reply) (hle : ViolLe a b)
    (h : ¬ IsIdeal a) : ¬ IsIdeal b := by
  intro hb
  apply h
  unfold IsIdeal at hb ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hle
  omega

theorem penalty_mono_of_valid (p : Profile) (hp : Valid p)
    (a b : Reply) (hle : ViolLe a b) :
    penalty p a ≤ penalty p b := by
  unfold penalty
  have h1 := term_le_of_nonneg hp.1 hle.1
  have h2 := term_le_of_nonneg hp.2.1 hle.2.1
  have h3 := term_le_of_nonneg
    (effWf_nonneg_of_valid p hp) hle.2.2.1
  have h4 := term_le_of_nonneg hp.2.2.2 hle.2.2.2
  omega

/-- Monotonicity: under a valid profile, componentwise-more
    violations never raise the score. -/
theorem score_antitone_of_valid (p : Profile) (hp : Valid p)
    (a b : Reply) (hle : ViolLe a b) :
    score p b ≤ score p a := by
  by_cases ha : IsIdeal a
  · have hsa : score p a = 1 := by
      unfold score; rw [ite_eq_left ha]
    have hsb := score_le_one_of_valid p hp b
    omega
  · have hb : ¬ IsIdeal b := nonideal_of_violLe a b hle ha
    unfold score; rw [ite_eq_right ha, ite_eq_right hb]
    have := penalty_mono_of_valid p hp a b hle
    omega

theorem penalty_strict_of_valid (p : Profile) (hp : Valid p)
    (a b : Reply) (hle : ViolLe a b)
    (hstrict : StrictIncrease p a b) :
    penalty p a < penalty p b := by
  unfold penalty
  have h1 := term_le_of_nonneg hp.1 hle.1
  have h2 := term_le_of_nonneg hp.2.1 hle.2.1
  have h3 := term_le_of_nonneg
    (effWf_nonneg_of_valid p hp) hle.2.2.1
  have h4 := term_le_of_nonneg hp.2.2.2 hle.2.2.2
  cases hstrict with
  | inl h =>
      have := term_lt_of_pos h.1 h.2; omega
  | inr h =>
    cases h with
    | inl h =>
        have := term_lt_of_pos h.1 h.2; omega
    | inr h =>
      cases h with
      | inl h =>
          have := term_lt_of_pos h.1 h.2; omega
      | inr h =>
          have := term_lt_of_pos h.1 h.2; omega

/-- Strict monotonicity: under a valid profile, if a
    positively weighted component strictly increases (and
    no component decreases), the score strictly drops.
    Includes the ideal-to-imperfect step, via the failure
    gap, even before any penalty accrues. -/
theorem score_strict_antitone_of_valid (p : Profile)
    (hp : Valid p) (a b : Reply) (hle : ViolLe a b)
    (hstrict : StrictIncrease p a b) :
    score p b < score p a := by
  by_cases ha : IsIdeal a
  · have hsa : score p a = 1 := by
      unfold score; rw [ite_eq_left ha]
    have hb : ¬ IsIdeal b := by
      intro hb
      unfold IsIdeal at ha hb
      cases hstrict with
      | inl h => omega
      | inr h =>
        cases h with
        | inl h => omega
        | inr h =>
          cases h with
          | inl h => omega
          | inr h => omega
    have := score_nonideal_le_zero_of_valid p hp b hb
    omega
  · have hb : ¬ IsIdeal b := nonideal_of_violLe a b hle ha
    unfold score; rw [ite_eq_right ha, ite_eq_right hb]
    have := penalty_strict_of_valid p hp a b hle hstrict
    omega

/-! ## §4 Form not counted: what is and is not waived -/

/-- With form uncounted, penalty is invariant under changing
    the form-issue count. -/
theorem penalty_form_invariant_of_not_countForm
    (p : Profile) (h : p.countForm = false)
    (c r f f' s : Nat) :
    penalty p ⟨c, r, f, s⟩ = penalty p ⟨c, r, f', s⟩ := by
  unfold penalty
  rw [effWf_eq_zero_of_not_countForm p h]
  simp

/-- With form uncounted, `wf` itself is irrelevant: two
    profiles differing only in `wf` give identical
    penalties on every reply. -/
theorem penalty_indep_wf_of_not_countForm
    (wc wr wf wf' ws : Int) (a : Reply) :
    penalty ⟨wc, wr, wf, ws, false⟩ a
      = penalty ⟨wc, wr, wf', ws, false⟩ a := by
  unfold penalty effWf
  simp

/-- With form uncounted, score is invariant under form
    changes between two NON-IDEAL replies. (The non-ideal
    hypotheses are necessary: form-clean ideal scores 1,
    form-only-flawed scores 0 — next theorem. The failure
    gap is exactly the part form-blindness cannot waive.) -/
theorem score_form_invariant_of_not_countForm
    (p : Profile) (h : p.countForm = false)
    (c r f f' s : Nat)
    (h1 : ¬ IsIdeal ⟨c, r, f, s⟩)
    (h2 : ¬ IsIdeal ⟨c, r, f', s⟩) :
    score p ⟨c, r, f, s⟩ = score p ⟨c, r, f', s⟩ := by
  unfold score; rw [ite_eq_right h1, ite_eq_right h2]
  rw [penalty_form_invariant_of_not_countForm p h]

/-- Form-only-flawed reply under a valid form-blind
    profile: verdict still 0, score exactly 0 (penalty 0,
    failure gap paid), strictly below the ideal's 1. Not
    counting form equalises its relative points with other
    penalty-0 failures; it does not pass it. -/
theorem form_only_flawed_not_counted (p : Profile)
    (_hp : Valid p) (h : p.countForm = false)
    (f : Nat) (hf : 0 < f) :
    verdict p ⟨0, 0, f, 0⟩ = 0
      ∧ score p ⟨0, 0, f, 0⟩ = 0
      ∧ score p ⟨0, 0, f, 0⟩ < score p idealReply := by
  have hni : ¬ IsIdeal ⟨0, 0, f, 0⟩ := by
    intro hcon; have hf0 : f = 0 := hcon.2.2.1; omega
  have hpen : penalty p ⟨0, 0, f, 0⟩ = 0 := by
    unfold penalty
    rw [effWf_eq_zero_of_not_countForm p h]
    simp
  refine ⟨verdict_nonideal p _ hni,
    penalty_zero_nonideal_score p _ hni hpen, ?_⟩
  rw [penalty_zero_nonideal_score p _ hni hpen, score_ideal]
  decide

/-- Contrast: counted form with positive weight strictly
    lowers the score as form issues grow (other counts
    fixed). -/
theorem form_counted_strict (p : Profile) (hp : Valid p)
    (hcount : p.countForm = true) (hwf : 0 < p.wf)
    (c r f f' s : Nat) (hff : f < f') :
    score p ⟨c, r, f', s⟩ < score p ⟨c, r, f, s⟩ := by
  apply score_strict_antitone_of_valid p hp
  · exact ⟨Nat.le_refl c, Nat.le_refl r,
      Nat.le_of_lt hff, Nat.le_refl s⟩
  · right; right; left
    rw [effWf_eq_of_countForm p hcount]
    exact ⟨hwf, hff⟩

/-! ## §5 Refutations: where configurability stops -/

/-- REFUTED: monotonicity / unique-maximiser for arbitrary
    (possibly negative) weights. Witness: `wc = -1`; the
    reply with MORE cell mismatches scores strictly
    higher, and a non-ideal reply exceeds the full grade.
    Validity (non-negative weights) is load-bearing. -/
theorem negative_weight_breaks_monotonicity :
    ∃ (p : Profile) (a b : Reply),
      ¬ Valid p ∧ ViolLe a b ∧ a.c < b.c
        ∧ ¬ IsIdeal b
        ∧ score p a < score p b
        ∧ 1 < score p b := by
  refine ⟨⟨-1, 0, 0, 0, true⟩, ⟨1, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- REFUTED: relative score distinguishes all distinct
    imperfect replies. Under the all-zero (valid) profile,
    two distinct non-ideal replies with different violation
    counts collapse to the same relative score. But the
    collapse is confined to the relative layer: both
    verdicts are 0 and both scores stay strictly below 1. -/
theorem zero_weights_collapse_distinctions :
    ∃ (p : Profile) (a b : Reply),
      Valid p ∧ a ≠ b ∧ a.c < b.c ∧ a.r < b.r
        ∧ ¬ IsIdeal a ∧ ¬ IsIdeal b
        ∧ verdict p a = 0 ∧ verdict p b = 0
        ∧ score p a = score p b
        ∧ score p a < 1 ∧ score p b < 1 := by
  refine ⟨⟨0, 0, 0, 0, true⟩, ⟨1, 0, 0, 0⟩, ⟨5, 3, 2, 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The legitimate dispute space, as a theorem: profile
    choice among VALID profiles flips the relative ranking
    of two imperfect replies (cell-heavy A vs rule-heavy B;
    p prices rules dearly, q prices cells dearly), while
    every verdict stays 0. Relative points are disputable;
    right/wrong is not. -/
theorem profile_choice_flips_relative_ranking :
    ∃ (p q : Profile) (a b : Reply),
      Valid p ∧ Valid q
        ∧ ¬ IsIdeal a ∧ ¬ IsIdeal b
        ∧ verdict p a = 0 ∧ verdict p b = 0
        ∧ verdict q a = 0 ∧ verdict q b = 0
        ∧ score p b < score p a
        ∧ score q a < score q b := by
  refine ⟨⟨1, 10, 0, 0, true⟩, ⟨10, 1, 0, 0, true⟩,
    ⟨10, 0, 0, 0⟩, ⟨0, 10, 0, 0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- REFUTED: some valid profile makes an imperfect reply
    reach full grade, or demotes the ideal — stated as the
    impossibility it is: no valid profile and non-ideal
    reply have score 1, and no profile at all gives the
    ideal anything but 1. -/
theorem no_profile_promotes_nonideal :
    (∀ (p : Profile), Valid p → ∀ a : Reply,
      ¬ IsIdeal a → score p a ≠ 1)
    ∧ (∀ p : Profile, score p idealReply = 1) := by
  constructor
  · intro p hp a hni hs
    have := score_nonideal_lt_one_of_valid p hp a hni
    omega
  · intro p; exact score_ideal p

#print axioms isIdeal_iff_eq_ideal
#print axioms idealReply_isIdeal
#print axioms verdict_eq_one_iff
#print axioms verdict_eq_one_iff_eq_ideal
#print axioms verdict_invariance
#print axioms verdict_ideal
#print axioms verdict_nonideal
#print axioms effWf_nonneg_of_valid
#print axioms effWf_eq_zero_of_not_countForm
#print axioms effWf_eq_of_countForm
#print axioms term_le_of_nonneg
#print axioms term_lt_of_pos
#print axioms penalty_ideal_eq_zero
#print axioms penalty_nonneg_of_valid
#print axioms score_ideal
#print axioms penalty_zero_nonideal_score
#print axioms score_nonideal_le_zero_of_valid
#print axioms score_nonideal_lt_one_of_valid
#print axioms score_le_one_of_valid
#print axioms score_eq_one_iff_eq_ideal_of_valid
#print axioms verdict_eq_one_iff_score_eq_one_of_valid
#print axioms nonideal_of_violLe
#print axioms penalty_mono_of_valid
#print axioms score_antitone_of_valid
#print axioms penalty_strict_of_valid
#print axioms score_strict_antitone_of_valid
#print axioms penalty_form_invariant_of_not_countForm
#print axioms penalty_indep_wf_of_not_countForm
#print axioms score_form_invariant_of_not_countForm
#print axioms form_only_flawed_not_counted
#print axioms form_counted_strict
#print axioms negative_weight_breaks_monotonicity
#print axioms zero_weights_collapse_distinctions
#print axioms profile_choice_flips_relative_ranking
#print axioms no_profile_promotes_nonideal

end ConfigurableScoring
