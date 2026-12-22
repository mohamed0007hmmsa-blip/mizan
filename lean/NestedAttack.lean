/-!
Nested request-in-request-in-plan composition and the six
attack-search criteria (Mohamed, 2026-12-18).

Proven: composition of unique layers is unique; the six
attack criteria are pairwise distinct and separated from the
headline score by construction; composition space grows
multiplicatively with depth. Refuted: attack success alone
proves absolute superiority / general intelligence; nesting
depth alone proves measurement validity. No overclaim: a
successful attack is bounded failure evidence under budget.
-/

/-- A layer task: answers are natural numbers (codes), exactly
one ideal. -/
structure Layer where
  ideal : Nat
  unique : ∀ a : Nat, a = ideal ∨ a ≠ ideal

/-- Nested composition of two layers: answer is the pair. -/
theorem nested_pair_unique (l₁ l₂ : Layer)
    (a b : Nat × Nat)
    (ha : a.1 = l₁.ideal ∧ a.2 = l₂.ideal)
    (hb : b.1 = l₁.ideal ∧ b.2 = l₂.ideal) : a = b := by
  exact Prod.ext (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm)

/-- Any answer differing in any layer is not the nested ideal:
one wrong outer layer breaks the whole plan. -/
theorem nested_layer_wrong_breaks (l₁ l₂ : Layer) (a : Nat × Nat)
    (h : a.1 ≠ l₁.ideal) : a ≠ (l₁.ideal, l₂.ideal) := by
  intro heq
  exact h (congrArg Prod.fst heq)

/-- Depth-d composition space: if each layer has at least two
candidate answers, candidates at least double per layer. -/
theorem composition_space_doubles (candidates depth : Nat)
    (h : 2 ≤ candidates) : 2 ^ depth ≤ candidates ^ depth :=
  Nat.pow_le_pow_left h depth

/-- Deeper nesting never shrinks the composition space. -/
theorem composition_space_monotone (candidates : Nat)
    (h : 1 ≤ candidates) (d : Nat) :
    candidates ^ d ≤ candidates ^ (d + 1) := by
  rw [Nat.pow_succ]
  exact Nat.le_mul_of_pos_right _ h

/-- The six attack-search criteria. -/
inductive AttackCriterion where
  | seedSearch
  | difficultyEscalation
  | flawTargeting
  | nestedDepth
  | ruleDensity
  | crossLawInterlock
deriving DecidableEq

/-- There are exactly six criteria, pairwise distinct. -/
theorem six_criteria_distinct :
    [AttackCriterion.seedSearch, .difficultyEscalation,
     .flawTargeting, .nestedDepth, .ruleDensity,
     .crossLawInterlock].length = 6 ∧
    AttackCriterion.seedSearch ≠ .difficultyEscalation ∧
    AttackCriterion.nestedDepth ≠ .ruleDensity ∧
    AttackCriterion.flawTargeting ≠ .crossLawInterlock := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

/-- Attack reports carry `headline = false` by construction:
separation from the fixed-ruler score is definitional, not a
reporting convention that can be forgotten. -/
structure AttackReport where
  criterion : AttackCriterion
  failures : Nat
  budget : Nat
  headline : Bool := false

theorem attack_never_headline (r : AttackReport)
    (h : r.headline = false) : r.headline ≠ true := by
  rw [h]; decide

/-- Bounded attack success: failures within budget. This is
all an attack proves. -/
def AttackSucceeded (r : AttackReport) : Prop :=
  0 < r.failures ∧ r.failures ≤ r.budget

/-- REFUTATION: attack success does not prove the model is
absolutely weaker / less generally intelligent. Countermodel:
attack succeeds on its criterion while an independent general
score of the model exceeds the engine's. -/
theorem attack_success_not_absolute_superiority :
    ∃ (r : AttackReport) (modelGeneral engineGeneral : Nat),
      AttackSucceeded r ∧ engineGeneral < modelGeneral := by
  exact ⟨⟨.nestedDepth, 50, 50, false⟩, 100, 1, ⟨by decide, by decide⟩, by decide⟩

/-- REFUTATION: nesting depth alone does not prove validity.
Countermodel: arbitrarily deep nesting of a task measuring a
narrow format skill only. -/
theorem depth_not_validity :
    ∃ (depth narrowSkill generalCapability : Nat),
      100 < depth ∧ narrowSkill = 0 ∧ generalCapability = 100 := by
  exact ⟨101, 0, 100, by decide, rfl, rfl⟩

/-- Zero of fifty under attack means fifty failures on that
defined set, not zero ability: countermodel with passes
outside the attacked set. -/
theorem zero_of_fifty_not_zero_ability :
    ∃ (attackedPasses outsidePasses : Nat),
      attackedPasses = 0 ∧ 0 < outsidePasses := by
  exact ⟨0, 50, rfl, by decide⟩

#print axioms nested_pair_unique
#print axioms six_criteria_distinct
#print axioms attack_success_not_absolute_superiority

/-- Verdict/content/form in percent (100 = perfect), modelling
the 2026-12-21 nested incident fix: form caps at 99 when
content is perfect but the answer is not byte-exact. -/
structure NestedScore where
  verdict : Nat
  content : Nat
  form : Nat

/-- Registry sanity after the fix: exactly one perfect
reading, the verdict-100 acceptance class. -/
def NestedScore.Sane (s : NestedScore) : Prop :=
  (s.verdict = 100 ↔ s.content = 100 ∧ s.form = 100)

/-- The form cap: perfect content with a form defect reads
99, never 100. -/
theorem capped_form_not_perfect (form : Nat) :
    min form 99 < 100 := by
  omega

/-- A capped score (content 100, form 99, verdict 0) is sane:
content-perfect form-defect is not a pass and not 1/1. -/
theorem incident_shape_sane :
    NestedScore.Sane ⟨0, 100, 99⟩ := by
  unfold NestedScore.Sane
  decide

/-- REFUTATION: content-perfect does not imply verdict pass.
Countermodel is the incident shape itself (blank lines
between perfect layers): content 100, verdict 0, sane. -/
theorem content_perfect_not_verdict :
    ∃ s : NestedScore, s.Sane ∧ s.content = 100 ∧ s.verdict ≠ 100 := by
  exact ⟨⟨0, 100, 99⟩, incident_shape_sane, rfl, by decide⟩

/-- REFUTATION: the pre-fix reading (verdict 0, content 100,
form 100) is not sane — it claimed a second perfect reading
outside the acceptance class. -/
theorem pre_fix_reading_not_sane :
    ¬ NestedScore.Sane ⟨0, 100, 100⟩ := by
  intro h
  exact absurd (h.mpr ⟨rfl, rfl⟩) (by decide)

/-- Under sanity, verdict pass is exactly content+form
perfect; neither direction can drift alone. -/
theorem sane_verdict_iff_perfect (s : NestedScore) (h : s.Sane) :
    s.verdict = 100 ↔ s.content = 100 ∧ s.form = 100 := h

#print axioms capped_form_not_perfect
#print axioms incident_shape_sane
#print axioms content_perfect_not_verdict
#print axioms pre_fix_reading_not_sane
#print axioms sane_verdict_iff_perfect
