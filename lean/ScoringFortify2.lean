/-
  ScoringFortify2.lean — fortification of the empirical-only segments
  `crates/engine-verify/src/kani_proofs.rs` (bounded Kani harnesses,
  several explicitly NOT re-verified) and
  `crates/engine-verify/tests/proptest_scoring.rs` (property tests),
  by modelling the governing laws of `crates/engine-verify/src/scoring.rs`
  they exercise: `Violations::validate`, `Violations::exact_ideal`,
  `score_violations` (penalty / relative score / NON_IDEAL_CAP /
  closeness key), `check_weight`, and per-kind weight fallback.

  Honest scope: this is a mathematical model over Nat counts and Rat
  weights. It does NOT prove the compiled Rust binary equals the model,
  does not model f64 rounding/overflow-to-inf (the Rust cap at f64::MAX
  and float dust clamp are abstracted away), JSON parsing, or Kani/CBMC
  execution. Correspondence is by the Rust test suites plus the checker
  script in the team work dir. Refutations are kept as theorems: claims
  a reader might flatteringly assume, shown false in the model exactly
  where the Rust code also rejects them.
-/

namespace ScoringFortify2

/-! ## Violations and the consistency contract (`validate`) -/

/-- Mirror of `Violations`: per-kind counts are lists (map values);
    kind *names* are abstracted to a `known` flag per entry, since
    `validate` only checks membership in RULE_KINDS / FORM_ISSUE_KINDS. -/
structure Violations where
  cellMismatches : Nat
  cellsTotal : Nat
  cellsMatching : Nat
  ruleCounts : List (Bool × Nat)   -- (known kind?, count)
  rulesTotal : Nat
  contentfulSatisfied : Nat
  formCounts : List (Bool × Nat)
  formIssueCount : Nat
  formDenominator : Nat
  semantic : Option Bool
deriving DecidableEq, Repr

def sumCounts (l : List (Bool × Nat)) : Nat := (l.map Prod.snd).sum

/-- `validate().is_ok()`, minus usize-overflow branches (model counts
    are unbounded Nat; overflow rejection is modelled separately
    below with an explicit bound). -/
def valid (v : Violations) : Bool :=
  v.ruleCounts.all Prod.fst &&
  v.formCounts.all Prod.fst &&
  (v.cellsMatching + v.cellMismatches == v.cellsTotal) &&
  (sumCounts v.formCounts == v.formIssueCount) &&
  (1 ≤ v.formDenominator) &&
  (v.contentfulSatisfied + sumCounts v.ruleCounts ≤ v.rulesTotal)

theorem valid_components (v : Violations) (h : valid v = true) :
    v.cellsMatching + v.cellMismatches = v.cellsTotal ∧
    sumCounts v.formCounts = v.formIssueCount ∧
    1 ≤ v.formDenominator ∧
    v.contentfulSatisfied + sumCounts v.ruleCounts ≤ v.rulesTotal := by
  unfold valid at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h3, h4, h5, h6⟩

theorem valid_cells (v : Violations) (h : valid v = true) :
    v.cellsMatching + v.cellMismatches = v.cellsTotal :=
  (valid_components v h).1

theorem valid_form_map (v : Violations) (h : valid v = true) :
    sumCounts v.formCounts = v.formIssueCount :=
  (valid_components v h).2.1

theorem valid_form_denominator (v : Violations) (h : valid v = true) :
    1 ≤ v.formDenominator :=
  (valid_components v h).2.2.1

theorem valid_rules_bound (v : Violations) (h : valid v = true) :
    v.contentfulSatisfied + sumCounts v.ruleCounts ≤ v.rulesTotal :=
  (valid_components v h).2.2.2

/-- Each part alone is bounded by `rulesTotal` (the doc comment's
    "this also bounds each part alone"). -/
theorem valid_rule_total_le (v : Violations) (h : valid v = true) :
    sumCounts v.ruleCounts ≤ v.rulesTotal :=
  Nat.le_trans (Nat.le_add_left _ _) (valid_rules_bound v h)

theorem valid_contentful_le (v : Violations) (h : valid v = true) :
    v.contentfulSatisfied ≤ v.rulesTotal :=
  Nat.le_trans (Nat.le_add_right _ _) (valid_rules_bound v h)

theorem valid_mismatches_le (v : Violations) (h : valid v = true) :
    v.cellMismatches ≤ v.cellsTotal := by
  have := valid_cells v h; omega

/-- Unknown kind anywhere ⇒ rejected, however clean the counts. -/
theorem unknown_rule_kind_rejected (v : Violations) (n : Nat)
    (h : (false, n) ∈ v.ruleCounts) : valid v = false := by
  unfold valid
  have : v.ruleCounts.all Prod.fst = false := by
    rw [List.all_eq_false]
    exact ⟨(false, n), h, by simp⟩
  simp [this]

theorem unknown_form_kind_rejected (v : Violations) (n : Nat)
    (h : (false, n) ∈ v.formCounts) : valid v = false := by
  unfold valid
  have : v.formCounts.all Prod.fst = false := by
    rw [List.all_eq_false]
    exact ⟨(false, n), h, by simp⟩
  simp [this]

/-- Overflow branch, abstracted: with a machine bound `B` (usize::MAX),
    a checked sum that would exceed `B` is rejected, never wrapped. -/
def checkedSum (B : Nat) (l : List Nat) : Option Nat :=
  l.foldl (fun acc n => acc.bind fun a => if a + n ≤ B then some (a + n) else none)
    (some 0)

theorem checkedSum_le (B : Nat) (l : List Nat) (s : Nat)
    (h : checkedSum B l = some s) : s ≤ B := by
  unfold checkedSum at h
  -- generalise the fold accumulator
  have key : ∀ (l : List Nat) (a s : Nat),
      l.foldl (fun acc n => acc.bind fun x => if x + n ≤ B then some (x + n) else none)
        (some a) = some s → a ≤ B → s ≤ B := by
    intro l
    induction l with
    | nil => intro a s h ha; simp at h; omega
    | cons n ns ih =>
      intro a s h ha
      simp only [List.foldl_cons, Option.bind_some] at h
      by_cases hle : a + n ≤ B
      · rw [if_pos hle] at h; exact ih (a + n) s h hle
      · rw [if_neg hle] at h
        have hnone : ∀ (l : List Nat),
            l.foldl (fun acc n => acc.bind fun x => if x + n ≤ B then some (x + n) else none)
              none = none := by
          intro l; induction l with
          | nil => rfl
          | cons n ns ih => simpa using ih
        rw [hnone] at h; exact absurd h (by simp)
  exact key l 0 s h (Nat.zero_le B)

/-- Refutation: a wrapped sum would read small; the checked sum refuses
    instead of returning the wrapped value. -/
theorem checkedSum_no_wrap : checkedSum 10 [7, 7] = none := by decide

/-! ## Exact ideal characterisation -/

/-- Mirror of `exact_ideal()`. -/
def exactIdeal (v : Violations) : Bool :=
  valid v &&
  (0 < v.cellsTotal) &&
  (v.cellMismatches == 0) &&
  v.ruleCounts.all (fun p => p.2 == 0) &&
  (v.formIssueCount == 0) &&
  v.formCounts.all (fun p => p.2 == 0) &&
  (v.semantic != some false)

theorem exactIdeal_components (v : Violations) (h : exactIdeal v = true) :
    valid v = true ∧ 0 < v.cellsTotal ∧ v.cellMismatches = 0 ∧
    v.formIssueCount = 0 ∧ v.semantic ≠ some false := by
  unfold exactIdeal at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, -⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h5, h7⟩

theorem exactIdeal_valid (v : Violations) (h : exactIdeal v = true) :
    valid v = true := (exactIdeal_components v h).1

/-- Inconsistent counts are never exact (kani `inconsistent_violations_rejected`,
    proptest `prop_raw_contradictory_never_exact_never_perfect`). -/
theorem inconsistent_never_exact (v : Violations) (h : valid v = false) :
    exactIdeal v = false := by
  unfold exactIdeal; simp [h]

/-- Refutation (2026-12-20 audit): all-zero counts over a zero-cell task
    are NOT the exact ideal — full grade for describing nothing. -/
theorem zero_cell_not_exact :
    exactIdeal ⟨0, 0, 0, [], 0, 0, [], 0, 1, none⟩ = false := by decide

/-- Refutation: every field exactness reads is zero, yet a hidden form
    map entry makes it inconsistent and therefore not exact (the old
    form-map asymmetry, pinned as rejected). -/
theorem hidden_form_map_not_exact :
    exactIdeal ⟨0, 4, 4, [], 0, 0, [(true, 1)], 0, 1, none⟩ = false := by decide

/-- Refutation: a form count with no per-kind breakdown is likewise a
    contradiction, not form dirt to be trusted. -/
theorem form_count_without_map_not_exact :
    exactIdeal ⟨0, 4, 4, [], 0, 0, [], 1, 1, none⟩ = false := by decide

/-- Semantic `none` (not applicable) does not block exactness;
    `some false` does. The distinction is load-bearing. -/
theorem semantic_none_can_be_exact :
    exactIdeal ⟨0, 4, 4, [], 0, 0, [], 0, 1, none⟩ = true := by decide

theorem semantic_false_not_exact :
    exactIdeal ⟨0, 4, 4, [], 0, 0, [], 0, 1, some false⟩ = false := by decide

theorem semantic_true_can_be_exact :
    exactIdeal ⟨0, 4, 4, [], 0, 0, [], 0, 1, some true⟩ = true := by decide

/-! ## Penalty and relative score (`score_violations`) -/

/-- `check_weight` Ok/Err logic: finite (automatic for Rat) and
    non-negative. Negative weights are rejected because they break
    monotonicity — refuted concretely below. -/
def weightOk (w : Rat) : Bool := decide (0 ≤ w)

theorem weightOk_iff (w : Rat) : weightOk w = true ↔ 0 ≤ w := by
  simp [weightOk]

/-- Per-kind weight fallback: a present override wins, an absent kind
    falls back to the default (`rule_weight_for` / kani
    `rule_weight_fallback_on_present_entry`). -/
def weightFor (default : Rat) (overrides : List (Nat × Rat)) (kind : Nat) : Rat :=
  match overrides.lookup kind with
  | some w => w
  | none => default

theorem weightFor_present (d w : Rat) (k : Nat) (rest : List (Nat × Rat)) :
    weightFor d ((k, w) :: rest) k = w := by
  unfold weightFor; simp [List.lookup]

theorem weightFor_absent (d : Rat) (k : Nat) :
    weightFor d [] k = d := rfl

/-- Rate: normalised count/total (0 when total is 0), else raw count. -/
def rate (normalize : Bool) (count total : Nat) : Rat :=
  if normalize then
    if total = 0 then 0 else (count : Rat) / total
  else count

theorem rate_nonneg (normalize : Bool) (count total : Nat) :
    0 ≤ rate normalize count total := by
  unfold rate
  split
  · split
    · exact Rat.le_refl
    · rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr (by
          have : (0 : Rat) < total := by
            rw [Rat.natCast_pos]; omega
          exact this)))
  · exact Rat.natCast_nonneg

theorem rate_mono_count (normalize : Bool) {a b : Nat} (h : a ≤ b)
    (total : Nat) : rate normalize a total ≤ rate normalize b total := by
  unfold rate
  split
  · split
    · exact Rat.le_refl
    · rw [Rat.div_def, Rat.div_def]
      apply Rat.mul_le_mul_of_nonneg_right _ _
      · exact Rat.natCast_le_natCast.mpr h
      · exact Rat.le_of_lt (Rat.inv_pos.mpr (by
          rw [Rat.natCast_pos]; omega))
  · exact Rat.natCast_le_natCast.mpr h

/-- Penalty as a sum of weighted rates plus the semantic term.
    `terms` abstracts cell+rule+form contributions; each term is
    `weight * rate` with a validated (non-negative) weight. -/
def penalty (terms : List (Rat × Rat)) (semanticWrong : Bool)
    (semanticWeight : Rat) : Rat :=
  (terms.map fun p => p.1 * p.2).sum + (if semanticWrong then semanticWeight else 0)

theorem penalty_nonneg (terms : List (Rat × Rat)) (sw : Rat)
    (hterms : ∀ p ∈ terms, 0 ≤ p.1 ∧ 0 ≤ p.2) (hsw : 0 ≤ sw)
    (wrong : Bool) : 0 ≤ penalty terms wrong sw := by
  unfold penalty
  apply Rat.add_nonneg
  · induction terms with
    | nil => simp only [List.map_nil, List.sum_nil]; exact Rat.le_refl
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      apply Rat.add_nonneg
      · exact Rat.mul_nonneg (hterms p (by simp)).1 (hterms p (by simp)).2
      · exact ih (fun q hq => hterms q (List.mem_cons_of_mem p hq))
  · split
    · exact hsw
    · exact Rat.le_refl

/-- Exact ideal ⇒ every count is 0 ⇒ every rate is 0 ⇒ penalty 0 under
    every profile, even with huge weights. -/
theorem penalty_zero_of_zero_rates (terms : List (Rat × Rat)) (sw : Rat)
    (hterms : ∀ p ∈ terms, p.2 = 0) :
    penalty terms false sw = 0 := by
  unfold penalty
  simp only [Bool.false_eq_true, if_false, Rat.add_zero]
  induction terms with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hterms p (by simp), Rat.mul_zero, Rat.zero_add]
    exact ih (fun q hq => hterms q (List.mem_cons_of_mem p hq))

/-- Refutation: penalty 0 does NOT imply exact ideal. All-zero weights
    make a non-ideal reply penalty-free; that is exactly why the cap
    below exists. -/
theorem penalty_zero_not_exact :
    penalty [(0, 1)] false 0 = 0 ∧
    exactIdeal ⟨1, 4, 3, [], 0, 0, [], 0, 1, none⟩ = false := by
  constructor
  · simp [penalty]; grind
  · decide

/-- `NON_IDEAL_CAP = 1 - 1e-9`, as the exact rational. -/
def nonIdealCap : Rat := 1 - 1 / 1000000000

theorem cap_lt_one : nonIdealCap < 1 := by unfold nonIdealCap; grind

theorem cap_nonneg : 0 ≤ nonIdealCap := by unfold nonIdealCap; grind

/-- Raw relative score before the exact/cap branch. -/
def rawRelative (normalize : Bool) (p : Rat) : Rat :=
  if normalize then min (max (1 - p) 0) 1 else 1 / (1 + p)

theorem rawRelative_nonneg (normalize : Bool) {p : Rat} (hp : 0 ≤ p) :
    0 ≤ rawRelative normalize p := by
  unfold rawRelative
  split
  · grind
  · rw [Rat.div_def]
    apply Rat.mul_nonneg (by grind)
    apply Rat.le_of_lt
    apply Rat.inv_pos.mpr
    grind

theorem rawRelative_le_one (normalize : Bool) {p : Rat} (hp : 0 ≤ p) :
    rawRelative normalize p ≤ 1 := by
  unfold rawRelative
  split
  · grind
  · rw [Rat.div_def, Rat.one_mul]
    by_cases hgt : (1 : Rat) < (1 + p)⁻¹
    · have hpos : (0 : Rat) < 1 + p := by grind
      have hmul := Rat.mul_lt_mul_of_pos_right hgt hpos
      rw [Rat.inv_mul_cancel (1 + p) (by grind), Rat.one_mul] at hmul
      grind
    · grind

/-- Inverse antitonicity on positives (needed for the unnormalised
    `1 / (1 + penalty)` branch monotonicity). -/
theorem inv_anti {a b : Rat} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  by_cases hgt : a⁻¹ < b⁻¹
  ·
    have hb : (0 : Rat) < b := by grind
    have h1 := Rat.mul_lt_mul_of_pos_right hgt hb
    rw [Rat.inv_mul_cancel b (by grind)] at h1
    have h2 := Rat.mul_lt_mul_of_pos_right h1 ha
    have heq : a⁻¹ * b * a = b := by
      rw [Rat.mul_assoc, Rat.mul_comm b a, ← Rat.mul_assoc,
        Rat.inv_mul_cancel a (by grind), Rat.one_mul]
    rw [heq, Rat.one_mul] at h2
    grind
  · grind

theorem rawRelative_anti (normalize : Bool) {p q : Rat}
    (hp : 0 ≤ p) (h : p ≤ q) :
    rawRelative normalize q ≤ rawRelative normalize p := by
  unfold rawRelative
  split
  · grind
  · rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    apply inv_anti (by grind)
    grind

/-- Final relative score: exact ideal takes 1.0, everything else is
    capped strictly below 1. -/
def relativeScore (exact : Bool) (normalize : Bool) (p : Rat) : Rat :=
  if exact then 1 else min (rawRelative normalize p) nonIdealCap

theorem relativeScore_exact (normalize : Bool) (p : Rat) :
    relativeScore true normalize p = 1 := rfl

theorem relativeScore_non_exact_le_cap (normalize : Bool) (p : Rat) :
    relativeScore false normalize p ≤ nonIdealCap := by
  unfold relativeScore
  simp only [Bool.false_eq_true, if_false]
  grind

theorem relativeScore_non_exact_lt_one (normalize : Bool) (p : Rat) :
    relativeScore false normalize p < 1 := by
  have h1 := relativeScore_non_exact_le_cap normalize p
  have h2 := cap_lt_one
  grind

theorem relativeScore_bounds (exact : Bool) (normalize : Bool)
    {p : Rat} (hp : 0 ≤ p) :
    0 ≤ relativeScore exact normalize p ∧
    relativeScore exact normalize p ≤ 1 := by
  unfold relativeScore
  split
  · constructor <;> grind
  · constructor
    · have h1 := rawRelative_nonneg normalize hp
      have h2 := cap_nonneg
      grind
    · have h1 := rawRelative_le_one normalize hp
      have h2 := cap_lt_one
      grind

/-- The full grade is reserved: relative = 1 iff exact (kani /
    proptest `(relative_score == 1.0) == exact_ideal`). -/
theorem relativeScore_eq_one_iff (exact : Bool) (normalize : Bool)
    {p : Rat} (hp : 0 ≤ p) :
    relativeScore exact normalize p = 1 ↔ exact = true := by
  cases exact with
  | true => simp [relativeScore]
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    intro hEq
    have hlt := relativeScore_non_exact_lt_one normalize p
    grind

/-- Penalty monotonicity in one worsened term (kani
    `score_monotone_in_cell_mismatches`, proptest
    `prop_monotonicity_worsening_never_helps`): raising one rate with
    a non-negative weight never lowers the penalty, hence never raises
    the relative score. -/
theorem penalty_mono_term (w r₁ r₂ rest : Rat)
    (hw : 0 ≤ w) (h : r₁ ≤ r₂) :
    w * r₁ + rest ≤ w * r₂ + rest := by
  have := Rat.mul_le_mul_of_nonneg_left h hw
  grind

theorem relativeScore_mono_penalty (normalize : Bool) {p q : Rat}
    (hp : 0 ≤ p) (h : p ≤ q) :
    relativeScore false normalize q ≤ relativeScore false normalize p := by
  unfold relativeScore
  simp only [Bool.false_eq_true, if_false]
  have := rawRelative_anti normalize hp h
  grind

/-- Refutation: a negative weight breaks monotonicity — worsening the
    count *raises* the score. This is why `check_weight` rejects it. -/
theorem negative_weight_breaks_monotonicity :
    (-1 : Rat) * 2 < (-1 : Rat) * 1 ∧ weightOk (-1) = false := by
  constructor
  · grind
  · decide

/-! ## Closeness key and saturation -/

/-- Saturating cast to i64 range, abstracted with bound `B = i64::MAX`. -/
def saturate (B n : Nat) : Nat := min n B

theorem saturate_le (B n : Nat) : saturate B n ≤ B := by
  unfold saturate; grind

theorem saturate_mono (B : Nat) {a b : Nat} (h : a ≤ b) :
    saturate B a ≤ saturate B b := by
  unfold saturate; grind

theorem saturate_id_of_le (B n : Nat) (h : n ≤ B) : saturate B n = n := by
  unfold saturate; grind

/-- Refutation: saturation ties distinct counts beyond the cap — it
    never inverts ordering, but it does lose discrimination there.
    The Rust comment claims exactly this and no more. -/
theorem saturate_ties_beyond_cap :
    saturate 10 11 = saturate 10 100 ∧ (11 : Nat) ≠ 100 := by decide

/-- Closeness key shape: verdict first, then the profile's leading
    component, then the other, then form. Verdict dominance
    (proptest `prop_closeness_verdict_first_dominance`): a verdict-1
    key beats every verdict-0 key lexicographically regardless of the
    remaining components. Modelled on Nat verdicts 0/1. -/
def keyLt (a b : Nat × Nat × Nat × Int) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
      (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

theorem verdict_dominates (x y : Nat × Nat × Int) :
    keyLt (0, x) (1, y) := by
  unfold keyLt; simp

theorem keyLt_irrefl (a : Nat × Nat × Nat × Int) : ¬ keyLt a a := by
  unfold keyLt; omega

/-- Refutation: closeness is not content alone — with equal verdict
    and cells, the form component decides; a form-dirtier reply with
    identical content ranks strictly below. -/
theorem form_decides_ties :
    keyLt (1, 10, 3, -2) (1, 10, 3, 0) := by
  unfold keyLt; simp

end ScoringFortify2

#print axioms ScoringFortify2.valid_components
#print axioms ScoringFortify2.valid_cells
#print axioms ScoringFortify2.valid_form_map
#print axioms ScoringFortify2.valid_form_denominator
#print axioms ScoringFortify2.valid_rules_bound
#print axioms ScoringFortify2.valid_rule_total_le
#print axioms ScoringFortify2.valid_contentful_le
#print axioms ScoringFortify2.valid_mismatches_le
#print axioms ScoringFortify2.unknown_rule_kind_rejected
#print axioms ScoringFortify2.unknown_form_kind_rejected
#print axioms ScoringFortify2.checkedSum_le
#print axioms ScoringFortify2.checkedSum_no_wrap
#print axioms ScoringFortify2.exactIdeal_components
#print axioms ScoringFortify2.exactIdeal_valid
#print axioms ScoringFortify2.inconsistent_never_exact
#print axioms ScoringFortify2.zero_cell_not_exact
#print axioms ScoringFortify2.hidden_form_map_not_exact
#print axioms ScoringFortify2.form_count_without_map_not_exact
#print axioms ScoringFortify2.semantic_none_can_be_exact
#print axioms ScoringFortify2.semantic_false_not_exact
#print axioms ScoringFortify2.semantic_true_can_be_exact
#print axioms ScoringFortify2.weightOk_iff
#print axioms ScoringFortify2.weightFor_present
#print axioms ScoringFortify2.weightFor_absent
#print axioms ScoringFortify2.rate_nonneg
#print axioms ScoringFortify2.rate_mono_count
#print axioms ScoringFortify2.penalty_nonneg
#print axioms ScoringFortify2.penalty_zero_of_zero_rates
#print axioms ScoringFortify2.penalty_zero_not_exact
#print axioms ScoringFortify2.cap_lt_one
#print axioms ScoringFortify2.cap_nonneg
#print axioms ScoringFortify2.rawRelative_nonneg
#print axioms ScoringFortify2.rawRelative_le_one
#print axioms ScoringFortify2.inv_anti
#print axioms ScoringFortify2.rawRelative_anti
#print axioms ScoringFortify2.relativeScore_exact
#print axioms ScoringFortify2.relativeScore_non_exact_le_cap
#print axioms ScoringFortify2.relativeScore_non_exact_lt_one
#print axioms ScoringFortify2.relativeScore_bounds
#print axioms ScoringFortify2.relativeScore_eq_one_iff
#print axioms ScoringFortify2.penalty_mono_term
#print axioms ScoringFortify2.relativeScore_mono_penalty
#print axioms ScoringFortify2.negative_weight_breaks_monotonicity
#print axioms ScoringFortify2.saturate_le
#print axioms ScoringFortify2.saturate_mono
#print axioms ScoringFortify2.saturate_id_of_le
#print axioms ScoringFortify2.saturate_ties_beyond_cap
#print axioms ScoringFortify2.verdict_dominates
#print axioms ScoringFortify2.keyLt_irrefl
#print axioms ScoringFortify2.form_decides_ties
