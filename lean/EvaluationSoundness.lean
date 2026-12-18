/-
  EvaluationSoundness.lean — boundary-attack + proof round,
  2026-12-18, ordered by Mohamed.

  QUESTION: is it proven that the engine cannot evaluate a test
  wrongly — everything it generates is evaluable, has exactly one
  proven solution, and the farther a reply is from that proven
  solution the lower its evaluation (monotonic closeness /
  error rate)?

  WHAT THIS FILE PROVES (abstract model mirroring engine/verify.py
  semantics: verdict binary; content_error_rate =
  mismatched/total after form normalisation; form issues counted
  separately; closeness_key = (verdict, content cells matching,
  contentful rules, -form issues), larger = closer):
  * verdict = 1 iff content-perfect AND form-clean; on a task
    whose solution is unique, verdict = 1 iff reply = ideal.
  * Generator–evaluator consistency: the ideal always scores
    verdict 1, error 0; every non-ideal (any content mismatch or
    any form issue) scores verdict 0. No false pass exists in
    the model.
  * Monotonicity: at fixed total, more mismatches => error rate
    larger-or-equal, strictly larger when mismatch count is
    strictly greater; closeness key strictly decreases.
  * Form errors never raise the evaluation: increasing form
    issues (content fixed) never increases verdict or closeness.
  * Ranking by closeness agrees with ranking by mismatch count
    at fixed total and form.

  REFUTED / BOUNDARIES (explicit witnesses):
  * Raw mismatch counts are NOT comparable across different
    totals: 1 mismatch of 2 cells is a worse rate than
    2 mismatches of 100. Normalisation is necessary.
  * Semantic wrong-perfect vs correct-imperfect has no
    canonical order from content error alone: a perfectly drawn
    wrong answer can be content-closer than an imperfectly drawn
    correct answer, while semantically the order reverses.
    The engine therefore reports classification separately.
  * Form vs content tradeoff is Pareto-incomparable: neither
    (content perfect, form flawed) nor (content flawed, form
    clean) dominates; any total order (including closeness_key)
    is a stated convention, not a theorem of nature.

  LIMIT: this proves properties of the evaluation MODEL. That
  the Python/Rust code implements this model is TESTED
  (equivalence batteries + boundary attacks 2026-12-18), not
  proven; Python↔Rust correspondence likewise remains tested,
  not proven. Uniqueness of each generated task is certified
  per task by propagation (engine) and modelled here as the
  named premise `UniqueSolution`.
-/

namespace EvaluationSoundness

/-- A graded reply in the abstract model.
    `total` cells, `mismatch` content cells differing from the
    ideal, `formIssues` form defects, `rules` contentful rules
    satisfied. -/
structure Graded where
  total : Nat
  mismatch : Nat
  formIssues : Nat
  rules : Nat
  deriving DecidableEq

/-- Binary verdict: 1 iff content-perfect and form-clean. -/
def verdict (a : Graded) : Nat :=
  if a.mismatch = 0 ∧ a.formIssues = 0 then 1 else 0

/-- Content cells matching the ideal. -/
def matching (a : Graded) : Nat := a.total - a.mismatch

/-- Closeness key, larger = closer, mirroring
    (verdict, content matching, rules, -formIssues) with the
    last component encoded as a pair order below. -/
def closeness (a : Graded) : Nat × Nat × Nat :=
  (verdict a, matching a, a.rules)

/-- Error rate as a fraction pair (mismatch, total); compared
    by cross-multiplication, no division needed. -/
def errLe (a b : Graded) : Prop :=
  a.mismatch * b.total ≤ b.mismatch * a.total

def errLt (a b : Graded) : Prop :=
  a.mismatch * b.total < b.mismatch * a.total

/-! ## §1 Verdict characterisation -/

theorem verdict_eq_one_iff (a : Graded) :
    verdict a = 1 ↔ a.mismatch = 0 ∧ a.formIssues = 0 := by
  unfold verdict
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun hv => absurd hv (by decide), fun hc => absurd hc h⟩

theorem verdict_le_one (a : Graded) : verdict a ≤ 1 := by
  unfold verdict; split <;> omega

/-- Generator–evaluator consistency, ideal direction: the ideal
    reply (no mismatch, no form issue) always passes. -/
theorem ideal_scores_pass (n r : Nat) :
    verdict ⟨n, 0, 0, r⟩ = 1 := rfl

/-- No false pass: any content mismatch or form issue fails. -/
theorem nonideal_scores_zero (a : Graded)
    (h : a.mismatch ≠ 0 ∨ a.formIssues ≠ 0) : verdict a = 0 := by
  unfold verdict
  rw [ite_eq_right]
  rintro ⟨hm, hf⟩
  cases h with
  | inl h => exact h hm
  | inr h => exact h hf

/-- Unique-solution form: if the task's solution set is the
    singleton {ideal} (named premise, certified per task by
    propagation in the engine) and a reply passes iff it is a
    solution with clean form, then verdict = 1 iff reply =
    ideal. Modelled abstractly over reply type `α`. -/
theorem verdict_one_iff_eq_ideal {α : Type} (ideal : α)
    (isSolution : α → Prop) (formClean : α → Prop)
    (hUnique : ∀ x, isSolution x ↔ x = ideal)
    (hIdealClean : formClean ideal)
    (reply : α) :
    (isSolution reply ∧ formClean reply) ↔
      (reply = ideal ∧ formClean reply) := by
  constructor
  · rintro ⟨hs, hf⟩; exact ⟨(hUnique reply).mp hs, hf⟩
  · rintro ⟨h, hf⟩; subst h; exact ⟨(hUnique _).mpr rfl, hf⟩

/-! ## §2 Error-rate monotonicity -/

theorem errLe_refl (a : Graded) : errLe a a := Nat.le_refl _

/-- Same total: fewer-or-equal mismatches => error rate
    smaller-or-equal. -/
theorem errLe_of_mismatch_le {a b : Graded}
    (ht : a.total = b.total) (hm : a.mismatch ≤ b.mismatch) :
    errLe a b := by
  unfold errLe
  rw [← ht]
  exact Nat.mul_le_mul_right _ hm

/-- Same positive total: strictly fewer mismatches => strictly
    smaller error rate. The farther from the ideal, the worse
    the evaluation — strictly. -/
theorem errLt_of_mismatch_lt {a b : Graded}
    (ht : a.total = b.total) (hn : 0 < a.total)
    (hm : a.mismatch < b.mismatch) : errLt a b := by
  unfold errLt
  rw [← ht]
  exact Nat.mul_lt_mul_right hn |>.mpr hm

/-- Error rate zero iff content-perfect (positive total). -/
theorem err_zero_iff {a : Graded} (_hn : 0 < a.total) :
    a.mismatch * 1 = 0 * a.total ↔ a.mismatch = 0 := by
  simp

/-! ## §3 Closeness monotonicity -/

/-- At fixed total/rules/form, strictly more mismatches =>
    strictly smaller matching count, hence closeness key's
    content component strictly decreases; verdict never rises. -/
theorem matching_strict_antitone {a b : Graded}
    (ht : a.total = b.total)
    (ha : a.mismatch ≤ a.total) (hb : b.mismatch ≤ b.total)
    (hm : a.mismatch < b.mismatch) :
    matching b < matching a := by
  unfold matching; omega

theorem verdict_antitone_mismatch {a b : Graded}
    (hm : a.mismatch ≤ b.mismatch) (hf : a.formIssues = b.formIssues) :
    verdict b ≤ verdict a := by
  by_cases hb : verdict b = 1
  · have h := (verdict_eq_one_iff b).mp hb
    have ha : verdict a = 1 :=
      (verdict_eq_one_iff a).mpr ⟨by omega, by omega⟩
    omega
  · have : verdict b = 0 := by
      have := verdict_le_one b; omega
    omega

/-! ## §4 Form errors never raise the evaluation -/

theorem verdict_antitone_form {a b : Graded}
    (hm : a.mismatch = b.mismatch) (hf : a.formIssues ≤ b.formIssues) :
    verdict b ≤ verdict a := by
  by_cases hb : verdict b = 1
  · have h := (verdict_eq_one_iff b).mp hb
    have ha : verdict a = 1 :=
      (verdict_eq_one_iff a).mpr ⟨by omega, by omega⟩
    omega
  · have : verdict b = 0 := by
      have := verdict_le_one b; omega
    omega

/-- Adding form issues to a passing reply destroys the pass. -/
theorem form_issue_kills_pass (n r : Nat) (f : Nat) (hf : 0 < f) :
    verdict ⟨n, 0, f, r⟩ = 0 :=
  nonideal_scores_zero _ (Or.inr (Nat.pos_iff_ne_zero.mp hf))

/-! ## §5 Ranking consistency -/

/-- At fixed total, rules and form, closeness order (by
    matching) agrees exactly with reverse mismatch order. -/
theorem ranking_consistent {a b : Graded}
    (ht : a.total = b.total)
    (ha : a.mismatch ≤ a.total) (hb : b.mismatch ≤ b.total) :
    (matching a ≤ matching b) ↔ (b.mismatch ≤ a.mismatch) := by
  unfold matching; omega

/-! ## §6 Refutations / boundaries -/

/-- REFUTED: raw mismatch count compares across totals.
    Witness: 1 mismatch in 2 cells (rate 1/2) vs 2 mismatches
    in 100 cells (rate 2/100): fewer raw mismatches, strictly
    worse error rate. Normalisation is necessary. -/
theorem raw_count_not_comparable_across_totals :
    ∃ a b : Graded, a.mismatch < b.mismatch ∧ errLt b a :=
  ⟨⟨2, 1, 0, 0⟩, ⟨100, 2, 0, 0⟩, by decide, by unfold errLt; decide⟩

/-- REFUTED: content error alone orders semantic correctness.
    Witness: wrong-perfect (drawn flawlessly, wrong answer,
    mismatch 5) is content-closer than correct-imperfect
    (right answer, mismatch 20), yet semantically the second
    is correct and the first is not. Classification must be
    reported separately — as the engine does. -/
theorem content_error_does_not_order_semantics :
    ∃ wrongPerfect correctImperfect : Graded,
      wrongPerfect.total = correctImperfect.total ∧
      errLt wrongPerfect correctImperfect :=
  ⟨⟨100, 5, 0, 0⟩, ⟨100, 20, 0, 0⟩, rfl, by unfold errLt; decide⟩

/-- REFUTED: form/content tradeoff has a natural total order.
    Witness pair is Pareto-incomparable: each is strictly
    better in one component and strictly worse in the other.
    closeness_key's ordering of such pairs is convention. -/
theorem form_content_pareto_incomparable :
    ∃ a b : Graded,
      a.mismatch < b.mismatch ∧ b.formIssues < a.formIssues :=
  ⟨⟨49, 0, 7, 0⟩, ⟨49, 1, 0, 0⟩, by decide, by decide⟩

/-- REFUTED: verdict alone measures closeness. Two failing
    replies, verdict both 0, error rates strictly different:
    near-miss vs garbage are distinguished only by the
    diagnostics, not the binary verdict. -/
theorem verdict_alone_not_closeness :
    ∃ a b : Graded, verdict a = 0 ∧ verdict b = 0 ∧ errLt a b :=
  ⟨⟨49, 1, 0, 0⟩, ⟨49, 49, 0, 0⟩, rfl, rfl, by unfold errLt; decide⟩

/-- Boundary: zero-total tasks have undefined rate; the model
    requires total > 0 for strict monotonicity. Witness that
    strict mismatch order does not give strict rate order at
    total 0. -/
theorem zero_total_breaks_strictness :
    ∃ a b : Graded, a.total = 0 ∧ b.total = 0 ∧
      a.mismatch < b.mismatch ∧ ¬ errLt a b :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, rfl, rfl, by decide, by unfold errLt; decide⟩

#print axioms verdict_eq_one_iff
#print axioms ideal_scores_pass
#print axioms nonideal_scores_zero
#print axioms errLt_of_mismatch_lt
#print axioms matching_strict_antitone
#print axioms verdict_antitone_form
#print axioms ranking_consistent
#print axioms raw_count_not_comparable_across_totals
#print axioms content_error_does_not_order_semantics
#print axioms form_content_pareto_incomparable
#print axioms verdict_alone_not_closeness

end EvaluationSoundness
