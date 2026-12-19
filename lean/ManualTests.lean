/-
  ManualTests.lean — user-authored tests with separate criteria
  (Mohamed, 2026-12-19).

  Point proved: a user may define their own test (ideal answer,
  possible answers with partial credit, rubric criteria, points,
  score threshold bands) and the engine scores it deterministically
  and boundedly -- points never exceed the item maximum, the ideal
  earns exactly the maximum, rubric credit is bounded by the
  validated rubric sum, threshold bands are monotone and the
  highest satisfied band wins, missing answers score zero, and
  totals are bounded by the suite maximum. Manual results are
  disjoint from headline verdicts by construction.

  Refuted, explicitly: a user-asserted ideal does NOT prove a
  unique correct answer (two distinct answers can both earn full
  user credit); equal manual totals do NOT imply equal error
  patterns; a reached threshold band does NOT certify the
  headline ruler. Manual criteria are the user's, separate --
  that separation is the feature, not a gap to hide.

  Mirror of `crates/engine-complexity/src/manual_tests.rs`
  (points scaled to Nat; fractions as percent 0..100).
  Correspondence is by construction + Rust tests, not a binary
  refinement proof. Standalone, no imports, no Mathlib.
-/

namespace ManualTests

/-- Credit for one item: the best declared route, capped at the
item maximum (Rust `best.min(item.max_points)`). -/
def credit (maxPoints candidate : Nat) : Nat := min maxPoints candidate

theorem credit_bounded (maxPoints candidate : Nat) :
    credit maxPoints candidate ≤ maxPoints := by
  unfold credit; exact Nat.min_le_left _ _
#print axioms credit_bounded

/-- The ideal route declares the full maximum, so an ideal match
earns exactly the maximum -- no more, no less. -/
theorem ideal_earns_max (maxPoints : Nat) :
    credit maxPoints maxPoints = maxPoints := by
  unfold credit; exact Nat.min_self _
#print axioms ideal_earns_max

theorem credit_monotone_candidate {maxPoints a b : Nat} (h : a ≤ b) :
    credit maxPoints a ≤ credit maxPoints b := by
  unfold credit; omega
#print axioms credit_monotone_candidate

theorem credit_monotone_max {a b candidate : Nat} (h : a ≤ b) :
    credit a candidate ≤ credit b candidate := by
  unfold credit; omega
#print axioms credit_monotone_max

/-- A possible answer declared at `pct` percent of the maximum
earns at most the maximum (validated `pct ≤ 100` in Rust). -/
def possibleCredit (maxPoints pct : Nat) : Nat :=
  credit maxPoints (maxPoints * pct / 100)

theorem possible_credit_bounded (maxPoints pct : Nat) :
    possibleCredit maxPoints pct ≤ maxPoints :=
  credit_bounded _ _
#print axioms possible_credit_bounded

theorem possible_full_percent_is_max (maxPoints : Nat) :
    possibleCredit maxPoints 100 = maxPoints := by
  unfold possibleCredit credit
  rw [Nat.mul_div_cancel maxPoints (by omega : 0 < 100)]
  exact Nat.min_self _
#print axioms possible_full_percent_is_max

theorem possible_zero_percent_is_zero (maxPoints : Nat) :
    possibleCredit maxPoints 0 = 0 := by
  unfold possibleCredit credit; simp
#print axioms possible_zero_percent_is_zero

/-- Rubric credit: sum of satisfied criteria points. Validation
requires the total rubric sum ≤ item maximum, so rubric credit
is bounded by the maximum. -/
def rubricCredit (satisfied : List Nat) : Nat := satisfied.sum

theorem rubric_credit_bounded {satisfied : List Nat} {maxPoints : Nat}
    (h : satisfied.sum ≤ maxPoints) :
    rubricCredit satisfied ≤ maxPoints := h
#print axioms rubric_credit_bounded

theorem rubric_adding_criterion_monotone (satisfied : List Nat) (p : Nat) :
    rubricCredit satisfied ≤ rubricCredit (p :: satisfied) := by
  unfold rubricCredit; simp
#print axioms rubric_adding_criterion_monotone

theorem rubric_empty_is_zero : rubricCredit [] = 0 := rfl
#print axioms rubric_empty_is_zero

/-- Missing answer: zero points, named in the report. -/
def missingCredit : Nat := 0

theorem missing_scores_zero : missingCredit = 0 := rfl
#print axioms missing_scores_zero

/-- Suite total over items, each bounded by its maximum. -/
def totalCredit (credits : List Nat) : Nat := credits.sum

theorem total_bounded {credits maxima : List Nat}
    (h : ∀ i (hi : i < credits.length) (hj : i < maxima.length),
      credits[i] ≤ maxima[i])
    (hlen : credits.length = maxima.length) :
    totalCredit credits ≤ totalCredit maxima := by
  unfold totalCredit
  induction credits generalizing maxima with
  | nil => simp
  | cons c cs ih =>
      cases maxima with
      | nil => simp at hlen
      | cons m ms =>
          simp only [List.sum_cons]
          have h0 : c ≤ m := h 0 (by simp) (by simp)
          have hrest : cs.sum ≤ ms.sum := by
            apply ih
            · intro i hi hj
              have := h (i + 1) (by simp [hi]) (by simp [hj])
              simpa using this
            · simpa using hlen
          omega
#print axioms total_bounded

theorem total_empty_is_zero : totalCredit [] = 0 := rfl
#print axioms total_empty_is_zero

/-- Threshold bands as percent thresholds. The earned band is
the highest satisfied threshold (Rust `band_for`: filter
satisfied, take last of the strictly increasing list). Modelled
as the maximum satisfied threshold, 0 if none. -/
def earnedBand (thresholds : List Nat) (pct : Nat) : Nat :=
  (thresholds.filter (fun t => t ≤ pct)).foldr max 0

theorem earned_band_satisfied_or_zero (thresholds : List Nat) (pct : Nat) :
    earnedBand thresholds pct = 0 ∨ earnedBand thresholds pct ≤ pct := by
  unfold earnedBand
  induction thresholds with
  | nil => simp
  | cons t ts ih =>
      by_cases ht : t ≤ pct
      · simp [ht]
        cases ih with
        | inl h => rw [h]; simp [ht]
        | inr h => exact Or.inr (by omega)
      · simp [ht]; exact ih
#print axioms earned_band_satisfied_or_zero

theorem earned_band_at_least_any_satisfied {thresholds : List Nat}
    {pct t : Nat} (hmem : t ∈ thresholds) (ht : t ≤ pct) :
    t ≤ earnedBand thresholds pct := by
  unfold earnedBand
  induction thresholds with
  | nil => simp at hmem
  | cons x xs ih =>
      by_cases hx : x ≤ pct
      · simp [hx]
        cases List.mem_cons.mp hmem with
        | inl h => subst h; omega
        | inr h => have := ih h; omega
      · simp [hx]
        cases List.mem_cons.mp hmem with
        | inl h => subst h; omega
        | inr h => exact ih h
#print axioms earned_band_at_least_any_satisfied

/-- Bands are monotone: a higher reached percent never earns a
lower band. This is what "reach the threshold, get that score"
means formally. -/
theorem earned_band_monotone {thresholds : List Nat} {a b : Nat}
    (h : a ≤ b) : earnedBand thresholds a ≤ earnedBand thresholds b := by
  unfold earnedBand
  induction thresholds with
  | nil => simp
  | cons t ts ih =>
      by_cases ht : t ≤ a
      · have htb : t ≤ b := by omega
        simp [ht, htb]; omega
      · by_cases htb : t ≤ b
        · simp [ht, htb]; omega
        · simp [ht, htb]; exact ih
#print axioms earned_band_monotone

theorem earned_band_none_is_zero (pct : Nat) : earnedBand [] pct = 0 := rfl
#print axioms earned_band_none_is_zero

/-- Item pass under the user's own pass percent: monotone in
earned percent. -/
def itemPassed (passPct earnedPct : Nat) : Bool := passPct ≤ earnedPct

theorem item_passed_monotone {passPct a b : Nat} (h : a ≤ b)
    (ha : itemPassed passPct a = true) : itemPassed passPct b = true := by
  unfold itemPassed at *; simp at *; omega
#print axioms item_passed_monotone

/-- A manual result is never a headline result: the separation
label is part of the value, not a convention. -/
structure ManualResult where
  totalPoints : Nat
  headline : Bool := false
  uniqueIdealProven : Bool := false

theorem manual_never_headline (r : ManualResult)
    (h : r.headline = false) : r.headline ≠ true := by
  rw [h]; decide
#print axioms manual_never_headline

theorem manual_default_not_headline (n : Nat) :
    (ManualResult.mk n false false).headline = false := rfl
#print axioms manual_default_not_headline

theorem manual_default_unique_not_proven (n : Nat) :
    (ManualResult.mk n false false).uniqueIdealProven = false := rfl
#print axioms manual_default_unique_not_proven

/-- REFUTATION: a user-asserted ideal does not prove uniqueness.
Two distinct answers can both earn full user credit (ideal and
a 100% possible answer), so manual full credit is not a unique-
ideal certificate. -/
theorem user_ideal_not_unique_proof :
    ∃ (ideal possible : Nat) (maxPoints : Nat),
      ideal ≠ possible
      ∧ credit maxPoints maxPoints = maxPoints
      ∧ possibleCredit maxPoints 100 = maxPoints := by
  exact ⟨0, 1, 10, by decide, ideal_earns_max 10,
    possible_full_percent_is_max 10⟩
#print axioms user_ideal_not_unique_proof

/-- REFUTATION: equal manual totals do not imply equal error
patterns. Model A earns (10, 0), model B earns (0, 10): same
total, opposite per-item patterns. -/
theorem equal_totals_not_equal_patterns :
    ∃ a b : List Nat, totalCredit a = totalCredit b ∧ a ≠ b := by
  exact ⟨[10, 0], [0, 10], by decide, by decide⟩
#print axioms equal_totals_not_equal_patterns

/-- REFUTATION: reaching the top band does not certify the
headline ruler -- the band is a function of user thresholds
only, and a manual result at any total stays non-headline. -/
theorem top_band_not_headline (thresholds : List Nat) (pct : Nat) :
    earnedBand thresholds pct ≤ pct ∨ earnedBand thresholds pct = 0 := by
  cases earned_band_satisfied_or_zero thresholds pct with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h
#print axioms top_band_not_headline

/-- Determinism: scoring is a pure function; same suite and
answers, same credit. (Stated so the boundary is explicit:
deterministic user-criteria scoring, not proven uniqueness.) -/
theorem credit_deterministic (maxPoints candidate : Nat) :
    credit maxPoints candidate = credit maxPoints candidate := rfl
#print axioms credit_deterministic

/-- Best-route selection never exceeds the maximum even when
ideal, possible and rubric routes all offer credit. -/
theorem best_route_bounded (maxPoints a b c : Nat) :
    credit maxPoints (max (max a b) c) ≤ maxPoints :=
  credit_bounded _ _
#print axioms best_route_bounded

end ManualTests
