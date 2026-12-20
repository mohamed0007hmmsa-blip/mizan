/-
  RustCorrespondence.lean — executable Lean correspondence model
  for the Rust engine core, 2026-12-18.

  UNBOUNDED SIZES (Mohamed's requirement): every theorem below is
  quantified over ALL finite sizes — arbitrary grid dimensions
  `n`, arbitrary list lengths (cell lists, violation-entry lists,
  weight tables, constraint lists), and arbitrary Nat counts.
  There is NO size bound anywhere in any statement. Recursive
  structure is handled by induction (cell-list verdict, penalty
  sum over violation lists, propagation fixpoint iteration and
  its termination measure), not by bounded checking. "Unbounded"
  means all finite sizes; an actually infinite grid is not a
  Rust value and is not claimed.

  WHAT THIS IS: a step-for-step structural mirror, in executable
  Lean, of the Rust algorithms in
    rust/crates/engine-verify/src/scoring.rs
      (Violations, exact_ideal, score_violations, NON_IDEAL_CAP,
       closeness_key, ScoringProfile validation shape),
    rust/crates/engine-verify/src/verify.rs
      (verdict, content_error_rate, closeness_key,
       parse_answer_lines, parse_symbol_lines, format_drawing
       and the symbol-format rendering, at the token/cell
       level — see the AnswerParsing section boundaries),
    rust/crates/engine-uniqueness/src/propagate.rs
      (domain fixpoint iteration, proven/stalled/contradiction,
       prove_unique's reconstruction checks).
  Fold/sum/recursion shape follows the Rust loops: penalty is a
  left-to-right sum over per-kind entries in list order (Rust
  iterates a BTreeMap in key order; the model takes the entry
  list as given — order of summation is the one place where the
  Rat model is *more* well-behaved than f64, see float boundary),
  the fixpoint is tail iteration of one propagator step until
  stable, exactly like `Propagator::fixpoint`'s loop.

  WHAT THIS IS NOT: not a proof of the Rust binary, not a proof
  that the Rust code computes what this model computes. That
  correspondence is by construction/inspection plus the Rust
  test suite; no extraction or refinement proof exists. Model
  ≠ code. Every place where the model idealises the code is
  stated as an explicit boundary/refutation theorem below.

  FLOAT BOUNDARY (stated, load-bearing): Rust weights, penalty
  and scores are f64. The model uses Rat (exact rationals) for
  weights/penalty/score and Nat for counts. Consequences:
  * A Rat weight such as 1/3 or 1/10 has no exact f64 value;
    the model proves statements about the exact rational the
    user wrote, Rust computes with the nearest f64.
  * f64 addition is not associative and rounds: Rust's penalty
    sum can differ in the last ulp(s) from the Rat sum, and
    `1.0 - penalty` rounds to exactly 1.0 for penalty below
    ~2^-53. In the model `1 - penalty < 1` for every positive
    penalty, however small (`tiny_penalty_still_below_one`).
    The Rust cap `min(raw, NON_IDEAL_CAP)` is what saves the
    non-ideal < 1 invariant under that rounding; the model
    keeps the same cap, as the exact rational 1 - 1/10^9,
    whereas Rust's NON_IDEAL_CAP is the f64 nearest to it.
  * NaN/infinity weights: rejected by Rust `validate`; Rat has
    no such values, so validity here is just non-negativity.
    Negative weights are expressible in the model precisely so
    their failure can be refuted (`negative_weight_...`).
  * Rust clamps penalty with `.max(0.0)` against float dust;
    the model penalty is provably ≥ 0 under a valid profile
    (`penalty_nonneg`), so no clamp is needed or modelled.
  * JSON parsing, unknown-kind rejection, duplicate-key
    rejection, form-issue classification by substring, rule
    checking, and the per-rule-kind propagators are NOT
    modelled; they enter only through their outputs
    (violation counts, domains, a sound contracting step).
  * Answer parsing IS modelled (AnswerParsing section below,
    added 2026-12-19), with its own stated boundaries: string
    mechanics (line splitting, comma splitting, trimming,
    first-`=` split, Unicode segmentation) and the concrete
    `is_valid_token` character set enter only through their
    outcomes (classified tokens / an abstract validity
    predicate), issue message text and positions are not
    modelled, and the symbol formatter's no-code `Err` is a
    `'?'` sentinel the parser rejects. What is proven is the
    acceptance logic: in-vocabulary-only blocks, exactly one
    issue per rejection, issue-free iff shape-exact at the
    modelled level, format→parse round trips, and the
    content/form separation refutations.

  VERDICT BOUNDARY (important, from reading the code):
  `score_violations` does NOT compute the verdict; it passes
  through a verdict computed elsewhere (`verify.rs`). So
  "verdict = 1 iff exact ideal" is a property of the *caller*
  (and of this model's `verdictOf`), not of `score_violations`
  alone: `score_violations_passes_verdict_through` and the
  refutation `passed_verdict_one_nonideal` pin this down.
  Likewise `verify_drawing`'s verdict on a NON-unique task is
  1 for any rule-satisfying drawing, ideal or not; the
  exact-ideal verdict modelled here is the unique-task /
  scoring-layer notion (`Violations::exact_ideal`). The
  relative score's full grade, by contrast, is keyed to
  exact_ideal inside `score_violations` itself, and that part
  is proven unconditionally (`relativeScore_eq_one_iff`).

  CONSISTENCY BOUNDARY (updated 2026-12-20 audit): `Violations`
  fields are public in Rust and can be mutually inconsistent if
  constructed by hand (e.g. form_issue_count = 0 while
  form_violations is non-empty). Rust now rejects such values:
  `Violations::validate` runs inside both `exact_ideal` and
  `score_violations`, so a contradiction is never exact-ideal
  and never takes the full grade. The model mirrors that:
  `ValidViolations` is the validate predicate (minus unknown
  rule/form-kind rejection and usize-overflow rejection, which
  have no Nat-model counterpart), `exactIdealBool` requires it
  plus every form entry zero, and `scoreViolationsChecked`
  mirrors the `Result` rejection as `Option` (`none` = rejected;
  the error text is not modelled). Refutation kept:
  `inconsistent_never_exact` — the pre-fix witness (exact-ideal
  with positive penalty) is now rejected, while the raw
  `penalty` function on that witness is still positive.
  Two further 2026-12-20 Rust boundaries are stated, not hidden:
  closeness components saturate at `i64::MAX` in Rust while the
  model uses unbounded `Int` (`closenessKeySat` below mirrors
  the saturation; they agree below the cap), a penalty
  overflowing f64 caps at `f64::MAX` in Rust while the Rat
  penalty is exact, and `verify_drawing` never passes a
  degenerate task (no rules or empty ideal) — modelled by
  `verdictDrawing` / `degenerate_never_passes`, separate from
  the scoring-layer `verdictOf`.

  Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`,
  no `native_decide`. `#print axioms` for the main theorems at
  the end of the file.
-/

namespace RustCorrespondence

/-! ## Rat helpers (core Lean has few order lemmas for Rat) -/

theorem rat_zero_lt_one : (0 : Rat) < 1 := Rat.neg_lt_neg_iff.mp rfl

theorem rat_zero_le_one : (0 : Rat) ≤ 1 := Rat.le_of_lt rat_zero_lt_one

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) :
    a < c := by
  rw [← Rat.not_le] at hbc ⊢
  exact fun hca => hbc (Rat.le_trans hca hab)

theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) :
    a < c := by
  rw [← Rat.not_le] at hab ⊢
  exact fun hca => hab (Rat.le_trans hbc hca)

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) :
    a < c :=
  rat_lt_of_le_of_lt (Rat.le_of_lt hab) hbc

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right).mpr h1) ((Rat.add_le_add_left).mpr h2)

theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) :=
  Rat.natCast_nonneg

theorem rat_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) :=
  (Rat.natCast_pos).mpr h

theorem rat_natCast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) :=
  (Rat.natCast_le_natCast).mpr h

/-- Division by a positive rational, ≤ form (core has only the
    strict `Rat.div_lt_iff`). -/
theorem rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b)
    (h : a ≤ c * b) : a / b ≤ c := by
  rcases (Rat.le_iff_lt_or_eq).mp h with hlt | heq
  · exact Rat.le_of_lt ((Rat.div_lt_iff hb).mpr hlt)
  · rw [heq, Rat.mul_div_cancel (Rat.ne_of_gt hb)]; exact Rat.le_refl

/-- `a / b ≥ 0` for `a, b ≥ 0`, `b > 0` (via `a * b⁻¹`). -/
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt ((Rat.inv_pos).mpr hb))

/-- Rate monotonicity in the numerator, fixed positive
    denominator: the arithmetic heart of penalty monotonicity. -/
theorem rat_div_le_div_of_le {a b c : Rat} (h : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h
    (Rat.le_of_lt ((Rat.inv_pos).mpr hc))

theorem rat_one_sub_lt_one {e : Rat} (h : 0 < e) : 1 - e < 1 := by
  have h2 : -e < 0 := by
    have h3 := Rat.neg_lt_neg h
    rwa [Rat.neg_zero] at h3
  have h4 : (1 : Rat) + (-e) < 1 + 0 := (Rat.add_lt_add_left).mpr h2
  rw [Rat.add_zero] at h4
  rwa [Rat.sub_eq_add_neg]

theorem rat_le_one_sub_iff {a e : Rat} : a ≤ 1 - e ↔ a + e ≤ 1 := by
  constructor
  · intro h
    have h2 := (Rat.add_le_add_right (c := e)).mpr h
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel,
      Rat.add_zero] at h2
    exact h2
  · intro h
    have h2 := (Rat.add_le_add_right (c := -e)).mpr h
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
      ← Rat.sub_eq_add_neg] at h2
    exact h2

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha ((Rat.inv_pos).mpr hb)

theorem rat_one_le_one_add {pen : Rat} (h0 : 0 ≤ pen) :
    (1 : Rat) ≤ 1 + pen := by
  have h := (Rat.add_le_add_left (c := (1 : Rat))).mpr h0
  rwa [Rat.add_zero] at h

theorem rat_pos_one_add {pen : Rat} (h0 : 0 ≤ pen) :
    (0 : Rat) < 1 + pen :=
  rat_lt_of_lt_of_le rat_zero_lt_one (rat_one_le_one_add h0)

/-- Sum over a list of rationals, left-to-right recursion
    mirroring the Rust accumulation loop. -/
def sumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRat xs

theorem sumRat_append (l₁ l₂ : List Rat) :
    sumRat (l₁ ++ l₂) = sumRat l₁ + sumRat l₂ := by
  induction l₁ with
  | nil => simp [sumRat, Rat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, sumRat, ih, Rat.add_assoc]

/-- For lists of ANY length: a sum of non-negative terms is
    non-negative (induction on the list). -/
theorem sumRat_nonneg {l : List Rat} (h : ∀ x ∈ l, 0 ≤ x) :
    0 ≤ sumRat l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    exact Rat.add_nonneg (h x (by simp))
      (ih (fun y hy => h y (by simp [hy])))

/-- Pointwise ≤ on term lists (core Lean has no Forall₂). -/
inductive PointwiseLe : List Rat → List Rat → Prop where
  | nil : PointwiseLe [] []
  | cons {x y : Rat} {xs ys : List Rat} :
      x ≤ y → PointwiseLe xs ys → PointwiseLe (x :: xs) (y :: ys)

/-- For lists of ANY length: pointwise-≤ term lists have
    ≤ sums (induction on the pointwise relation). -/
theorem sumRat_mono {l₁ l₂ : List Rat}
    (h : PointwiseLe l₁ l₂) : sumRat l₁ ≤ sumRat l₂ := by
  induction h with
  | nil => exact Rat.le_refl
  | cons hxy _ ih => exact rat_add_le_add hxy ih

theorem sumRat_eq_zero_of_all_zero {l : List Rat}
    (h : ∀ x ∈ l, x = 0) : sumRat l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumRat, h x (by simp), Rat.zero_add]
    exact ih (fun y hy => h y (by simp [hy]))

/-! ## Scoring layer mirror (scoring.rs) -/

/-- Mirror of `scoring::Ordering`. -/
inductive Ordering where
  | cellFirst
  | ruleFirst
  deriving DecidableEq, Repr

/-- Mirror of `scoring::ScoringProfile`, with Rat weights and
    association lists for the per-kind weight maps (Rust:
    `BTreeMap<String, f64>`; lookup semantics identical,
    iteration order of the *table* is irrelevant because only
    lookup is modelled). -/
structure Profile where
  name : String
  cellWeight : Rat
  ruleWeight : Rat
  ruleKindWeights : List (String × Rat)
  formWeight : Rat
  formKindWeights : List (String × Rat)
  semanticWeight : Rat
  countForm : Bool
  ordering : Ordering
  normalize : Bool
  deriving Repr

/-- Mirror of `ScoringProfile::default`: historical behaviour. -/
def defaultProfile : Profile where
  name := "default"
  cellWeight := 1
  ruleWeight := 0
  ruleKindWeights := []
  formWeight := 0
  formKindWeights := []
  semanticWeight := 0
  countForm := true
  ordering := .cellFirst
  normalize := true

/-- Per-kind weight lookup with default, mirroring
    `rule_weight_for` / `form_weight_for` (first match wins;
    Rust maps have unique keys — duplicate keys in the model
    list are shadowed, a stated boundary). -/
def lookupWeight (default : Rat) : List (String × Rat) → String → Rat
  | [], _ => default
  | (k, w) :: rest, kind => if k = kind then w else lookupWeight default rest kind

/-- Mirror of `ScoringProfile::validate`, minus finiteness
    (Rat is always finite; NaN/∞ have no model counterpart)
    and minus unknown-kind rejection (not modelled). -/
def ValidProfile (p : Profile) : Prop :=
  0 ≤ p.cellWeight ∧ 0 ≤ p.ruleWeight ∧ 0 ≤ p.formWeight ∧
  0 ≤ p.semanticWeight ∧
  (∀ kv ∈ p.ruleKindWeights, 0 ≤ kv.2) ∧
  (∀ kv ∈ p.formKindWeights, 0 ≤ kv.2)

theorem lookupWeight_nonneg {default : Rat} {table : List (String × Rat)}
    (hdefault : 0 ≤ default) (htable : ∀ kv ∈ table, 0 ≤ kv.2)
    (kind : String) : 0 ≤ lookupWeight default table kind := by
  induction table with
  | nil => exact hdefault
  | cons kv rest ih =>
    obtain ⟨k, w⟩ := kv
    simp only [lookupWeight]
    by_cases hk : k = kind
    · rw [ite_eq_left hk]; exact htable (k, w) (by simp)
    · rw [ite_eq_right hk]
      exact ih (fun kv' hkv' => htable kv' (by simp [hkv']))

/-- Mirror of `scoring::Violations`. Per-kind counts are
    association lists (Rust: `BTreeMap<String, usize>`);
    `semanticCorrect` mirrors `Option<bool>`. -/
structure Violations where
  cellMismatches : Nat
  cellsTotal : Nat
  contentCellsMatching : Nat
  ruleViolations : List (String × Nat)
  rulesTotal : Nat
  contentfulRulesSatisfied : Nat
  formViolations : List (String × Nat)
  formIssueCount : Nat
  formDenominator : Nat
  semanticCorrect : Option Bool
  deriving Repr

/-- Convenience constructor for witnesses: only cell counts
    nonzero, everything else clean/absent. -/
def mkViolations (mismatches total matching : Nat) : Violations where
  cellMismatches := mismatches
  cellsTotal := total
  contentCellsMatching := matching
  ruleViolations := []
  rulesTotal := 0
  contentfulRulesSatisfied := 0
  formViolations := []
  formIssueCount := 0
  formDenominator := 1
  semanticCorrect := none

/-- Sum of per-kind counts, mirroring the checked map sums in
    `Violations::validate` (Nat here: no overflow counterpart). -/
def entrySum (l : List (String × Nat)) : Nat :=
  (l.map Prod.snd).foldr (· + ·) 0

/-- Mirror of `Violations::validate` (2026-12-20), minus
    unknown rule/form-kind rejection and usize-overflow
    rejection: matching + mismatches = total, the form map sums
    to the form count, the form denominator is at least 1, and
    contentful-satisfied + rule violations do not exceed the
    rule total. -/
def ValidViolations (v : Violations) : Prop :=
  v.contentCellsMatching + v.cellMismatches = v.cellsTotal ∧
  entrySum v.formViolations = v.formIssueCount ∧
  1 ≤ v.formDenominator ∧
  v.contentfulRulesSatisfied + entrySum v.ruleViolations ≤
    v.rulesTotal

/-- Boolean form of `ValidViolations`. -/
def validViolationsBool (v : Violations) : Bool :=
  (v.contentCellsMatching + v.cellMismatches == v.cellsTotal) &&
  (entrySum v.formViolations == v.formIssueCount) &&
  (1 <= v.formDenominator) &&
  (v.contentfulRulesSatisfied + entrySum v.ruleViolations <=
    v.rulesTotal)

theorem validViolationsBool_iff (v : Violations) :
    validViolationsBool v = true ↔ ValidViolations v := by
  unfold validViolationsBool ValidViolations
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Mirror of `Violations::exact_ideal` (2026-12-20 form):
    internally consistent counts, no cell mismatch, every
    per-kind rule count zero, no form issue in either the count
    or the per-kind map, not semantically wrong. -/
def exactIdealBool (v : Violations) : Bool :=
  validViolationsBool v &&
  v.cellMismatches == 0 &&
  v.ruleViolations.all (fun kv => kv.2 == 0) &&
  v.formIssueCount == 0 &&
  v.formViolations.all (fun kv => kv.2 == 0) &&
  v.semanticCorrect != some false

/-- Propositional form of exact-ideal. -/
def ExactIdeal (v : Violations) : Prop :=
  ValidViolations v ∧
  v.cellMismatches = 0 ∧
  (∀ kv ∈ v.ruleViolations, kv.2 = 0) ∧
  v.formIssueCount = 0 ∧
  (∀ kv ∈ v.formViolations, kv.2 = 0) ∧
  v.semanticCorrect ≠ some false

theorem exactIdealBool_iff (v : Violations) :
    exactIdealBool v = true ↔ ExactIdeal v := by
  unfold exactIdealBool ExactIdeal
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨(validViolationsBool_iff v).mp h0, h1,
      fun kv hkv => h2 kv hkv, h3, fun kv hkv => h4 kv hkv, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨⟨(validViolationsBool_iff v).mpr h0, h1⟩,
      fun kv hkv => h2 kv hkv⟩, h3⟩,
      fun kv hkv => h4 kv hkv⟩, h5⟩

/-- Exact-ideal implies internally consistent counts: the
    2026-12-20 validate gate is part of exactness itself. -/
theorem exactIdeal_valid {v : Violations} (h : ExactIdeal v) :
    ValidViolations v := h.1

/-- The fixed-core verdict as a function of violations:
    1.0 iff exact ideal, else 0.0. This is what the caller of
    `score_violations` is responsible for supplying (see the
    verdict boundary in the header). -/
def verdictOf (v : Violations) : Rat :=
  if exactIdealBool v then 1 else 0

/-- Mirror of the `rate` closure in `score_violations`:
    normalised count/total (0 when total is 0), or raw count. -/
def rate (normalize : Bool) (count total : Nat) : Rat :=
  if normalize then
    if total = 0 then 0 else (count : Rat) / (total : Rat)
  else
    (count : Rat)

theorem rate_nonneg (normalize : Bool) (count total : Nat) :
    0 ≤ rate normalize count total := by
  unfold rate
  by_cases hn : normalize = true
  · rw [ite_eq_left hn]
    by_cases ht : total = 0
    · rw [ite_eq_left ht]; exact Rat.le_refl
    · rw [ite_eq_right ht]
      exact rat_div_nonneg (rat_natCast_nonneg count)
        (rat_natCast_pos (Nat.pos_of_ne_zero ht))
  · rw [ite_eq_right hn]; exact rat_natCast_nonneg count

/-- Rate is monotone in the count at fixed total, for counts
    and totals of ANY size, in both normalisation modes. -/
theorem rate_mono_count (normalize : Bool) {c₁ c₂ total : Nat}
    (h : c₁ ≤ c₂) :
    rate normalize c₁ total ≤ rate normalize c₂ total := by
  unfold rate
  by_cases hn : normalize = true
  · rw [ite_eq_left hn, ite_eq_left hn]
    by_cases ht : total = 0
    · rw [ite_eq_left ht, ite_eq_left ht]; exact Rat.le_refl
    · rw [ite_eq_right ht, ite_eq_right ht]
      exact rat_div_le_div_of_le (rat_natCast_le h)
        (rat_natCast_pos (Nat.pos_of_ne_zero ht))
  · rw [ite_eq_right hn, ite_eq_right hn]; exact rat_natCast_le h

theorem rate_zero_count (normalize : Bool) (total : Nat) :
    rate normalize 0 total = 0 := by
  unfold rate
  by_cases hn : normalize = true
  · rw [ite_eq_left hn]
    by_cases ht : total = 0
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      simp [Rat.div_def, Rat.zero_mul]
  · rw [ite_eq_right hn]; rfl

/-- Mirror of the penalty accumulation in `score_violations`,
    term for term, in Rust's order: cell term, then the sum
    over per-kind rule entries, then (iff countForm) the sum
    over per-kind form entries, then the semantic term.
    The Rust `.max(0.0)` float-dust clamp is omitted: see
    `penalty_nonneg`. -/
def penalty (p : Profile) (v : Violations) : Rat :=
  p.cellWeight * rate p.normalize v.cellMismatches v.cellsTotal +
  sumRat (v.ruleViolations.map fun kv =>
    lookupWeight p.ruleWeight p.ruleKindWeights kv.1 *
      rate p.normalize kv.2 v.rulesTotal) +
  (if p.countForm then
    sumRat (v.formViolations.map fun kv =>
      lookupWeight p.formWeight p.formKindWeights kv.1 *
        rate p.normalize kv.2 v.formDenominator)
   else 0) +
  (if v.semanticCorrect = some false then p.semanticWeight else 0)

/-- Mirror of `NON_IDEAL_CAP = 1.0 - 1e-9`, as the exact
    rational (Rust holds the nearest f64; float boundary). -/
def nonIdealCap : Rat := 1 - 1 / ((1000000000 : Nat) : Rat)

theorem nonIdealCap_lt_one : nonIdealCap < 1 := by
  unfold nonIdealCap
  apply rat_one_sub_lt_one
  exact rat_div_pos rat_zero_lt_one
    (rat_natCast_pos (show 0 < 1000000000 by omega))

theorem nonIdealCap_nonneg : 0 ≤ nonIdealCap := by
  unfold nonIdealCap
  rw [rat_le_one_sub_iff]
  have h : (1 : Rat) / ((1000000000 : Nat) : Rat) ≤ 1 := by
    apply rat_div_le_of_le_mul (rat_natCast_pos (by omega))
    rw [Rat.one_mul]
    have : ((1 : Nat) : Rat) ≤ ((1000000000 : Nat) : Rat) :=
      rat_natCast_le (by omega)
    exact this
  calc (0 : Rat) + 1 / ((1000000000 : Nat) : Rat)
      = 1 / ((1000000000 : Nat) : Rat) := Rat.zero_add _
    _ ≤ 1 := h

/-- `min` for Rat, spelled out (core order lemmas for `min`
    are Mathlib's; the model proves what it needs). -/
def minRat (a b : Rat) : Rat := if a ≤ b then a else b

theorem minRat_le_left (a b : Rat) : minRat a b ≤ a := by
  unfold minRat
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Rat.le_refl
  · rw [ite_eq_right h]
    exact Rat.le_of_lt ((Rat.not_le).mp h)

theorem minRat_le_right (a b : Rat) : minRat a b ≤ b := by
  unfold minRat
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Rat.le_refl

theorem le_minRat {a b c : Rat} (hb : a ≤ b) (hc : a ≤ c) :
    a ≤ minRat b c := by
  unfold minRat
  by_cases h : b ≤ c
  · rw [ite_eq_left h]; exact hb
  · rw [ite_eq_right h]; exact hc

theorem minRat_mono {a₁ a₂ b : Rat} (h : a₁ ≤ a₂) :
    minRat a₁ b ≤ minRat a₂ b :=
  le_minRat (Rat.le_trans (minRat_le_left a₁ b) h) (minRat_le_right a₁ b)

theorem minRat_eq_right_of_le {a b : Rat} (h : b ≤ a) :
    minRat a b = b := by
  unfold minRat
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab]; exact Rat.le_antisymm hab h
  · rw [ite_eq_right hab]

/-- Mirror of `(1.0 - penalty).clamp(0.0, 1.0)`. -/
def clamp01 (x : Rat) : Rat :=
  if x < 0 then 0 else if 1 < x then 1 else x

theorem clamp01_nonneg (x : Rat) : 0 ≤ clamp01 x := by
  unfold clamp01
  by_cases h1 : x < 0
  · rw [ite_eq_left h1]; exact Rat.le_refl
  · rw [ite_eq_right h1]
    by_cases h2 : 1 < x
    · rw [ite_eq_left h2]; exact rat_zero_le_one
    · rw [ite_eq_right h2]; exact (Rat.not_lt).mp h1

theorem clamp01_le_one (x : Rat) : clamp01 x ≤ 1 := by
  unfold clamp01
  by_cases h1 : x < 0
  · rw [ite_eq_left h1]; exact rat_zero_le_one
  · rw [ite_eq_right h1]
    by_cases h2 : 1 < x
    · rw [ite_eq_left h2]; exact Rat.le_refl
    · rw [ite_eq_right h2]; exact (Rat.not_lt).mp h2

theorem clamp01_mono {x y : Rat} (h : x ≤ y) :
    clamp01 x ≤ clamp01 y := by
  unfold clamp01
  by_cases hx1 : x < 0
  · rw [ite_eq_left hx1]; exact clamp01_nonneg y
  · rw [ite_eq_right hx1]
    by_cases hy1 : y < 0
    · exact absurd (rat_lt_of_le_of_lt h hy1) hx1
    · rw [ite_eq_right hy1]
      by_cases hx2 : 1 < x
      · rw [ite_eq_left hx2]
        by_cases hy2 : 1 < y
        · rw [ite_eq_left hy2]; exact Rat.le_refl
        · exact absurd (rat_lt_of_lt_of_le hx2 h) hy2
      · rw [ite_eq_right hx2]
        by_cases hy2 : 1 < y
        · rw [ite_eq_left hy2]; exact (Rat.not_lt).mp hx2
        · rw [ite_eq_right hy2]; exact h

/-- Mirror of the `raw` score in `score_violations`:
    normalised clamp form, or `1 / (1 + penalty)`. -/
def rawScore (p : Profile) (pen : Rat) : Rat :=
  if p.normalize then clamp01 (1 - pen) else 1 / (1 + pen)

/-- Raw score is antitone in penalty (for penalty ≥ 0, which
    `penalty_nonneg` supplies under a valid profile). -/
theorem rawScore_antitone (p : Profile) {pen₁ pen₂ : Rat}
    (hpen : pen₁ ≤ pen₂) (h0 : 0 ≤ pen₁) :
    rawScore p pen₂ ≤ rawScore p pen₁ := by
  unfold rawScore
  by_cases hn : p.normalize = true
  · rw [ite_eq_left hn, ite_eq_left hn]
    apply clamp01_mono
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    exact (Rat.add_le_add_left).mpr (Rat.neg_le_neg hpen)
  · rw [ite_eq_right hn, ite_eq_right hn]
    have h1 : (0 : Rat) < 1 + pen₁ := rat_pos_one_add h0
    have h2 : (0 : Rat) < 1 + pen₂ :=
      rat_lt_of_lt_of_le h1 ((Rat.add_le_add_left).mpr hpen)
    apply rat_div_le_of_le_mul h2
    -- 1 ≤ (1 / (1 + pen₁)) * (1 + pen₂)
    have hinv : (0 : Rat) ≤ 1 / (1 + pen₁) :=
      rat_div_nonneg rat_zero_le_one h1
    have hmul := Rat.mul_le_mul_of_nonneg_left
      ((Rat.add_le_add_left).mpr hpen : (1:Rat) + pen₁ ≤ 1 + pen₂) hinv
    rw [Rat.div_def, Rat.one_mul] at hmul ⊢
    have hcancel : (1 + pen₁)⁻¹ * (1 + pen₁) = 1 :=
      Rat.inv_mul_cancel _ (Rat.ne_of_gt h1)
    rwa [hcancel] at hmul

theorem rawScore_nonneg (p : Profile) {pen : Rat} (h0 : 0 ≤ pen) :
    0 ≤ rawScore p pen := by
  unfold rawScore
  by_cases hn : p.normalize = true
  · rw [ite_eq_left hn]; exact clamp01_nonneg _
  · rw [ite_eq_right hn]
    exact rat_div_nonneg rat_zero_le_one (rat_pos_one_add h0)

theorem rawScore_le_one (p : Profile) {pen : Rat} (h0 : 0 ≤ pen) :
    rawScore p pen ≤ 1 := by
  unfold rawScore
  by_cases hn : p.normalize = true
  · rw [ite_eq_left hn]; exact clamp01_le_one _
  · rw [ite_eq_right hn]
    apply rat_div_le_of_le_mul (rat_pos_one_add h0)
    rw [Rat.one_mul]
    exact rat_one_le_one_add h0

/-- Mirror of the relative score: exactly 1 for the exact
    ideal, else raw capped at NON_IDEAL_CAP. -/
def relativeScore (p : Profile) (v : Violations) : Rat :=
  if exactIdealBool v then 1
  else minRat (rawScore p (penalty p v)) nonIdealCap

/-- Mirror of the closeness key tuple construction in
    `score_violations` (and `WriteResult::closeness_key`, which
    is the cellFirst / countForm case). Verdict first, then the
    ordering components, form component negated or zeroed. -/
def closenessKey (p : Profile) (verdict : Rat) (v : Violations) :
    Rat × Int × Int × Int :=
  let formComponent : Int :=
    if p.countForm then -(v.formIssueCount : Int) else 0
  match p.ordering with
  | .cellFirst =>
    (verdict, (v.contentCellsMatching : Int),
     (v.contentfulRulesSatisfied : Int), formComponent)
  | .ruleFirst =>
    (verdict, (v.contentfulRulesSatisfied : Int),
     (v.contentCellsMatching : Int), formComponent)

/-- Lexicographic `<` on closeness keys, larger = closer
    (Rust tuple `Ord`): verdict, then second, third, fourth. -/
def keyLt (a b : Rat × Int × Int × Int) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
      (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

def keyLe (a b : Rat × Int × Int × Int) : Prop := keyLt a b ∨ a = b

/-- Mirror of `scoring::ProfileScore`. -/
structure ProfileScore where
  verdict : Rat
  exactIdeal : Bool
  penalty : Rat
  relativeScore : Rat
  closenessKey : Rat × Int × Int × Int
  deriving Repr

/-- Mirror of `score_violations`: verdict passed through
    untouched, relative layer computed. (Rust also validates
    the profile and can error; the model takes validity as a
    hypothesis where needed — `ValidProfile`.) -/
def scoreViolations (verdict : Rat) (v : Violations) (p : Profile) :
    ProfileScore where
  verdict := verdict
  exactIdeal := exactIdealBool v
  penalty := penalty p v
  relativeScore := relativeScore p v
  closenessKey := closenessKey p verdict v

/-- Boolean form of `ValidProfile` (Rat order is decidable). -/
def validProfileBool (p : Profile) : Bool :=
  decide (0 ≤ p.cellWeight) && decide (0 ≤ p.ruleWeight) &&
  decide (0 ≤ p.formWeight) && decide (0 ≤ p.semanticWeight) &&
  p.ruleKindWeights.all (fun kv => decide (0 ≤ kv.2)) &&
  p.formKindWeights.all (fun kv => decide (0 ≤ kv.2))

theorem validProfileBool_iff (p : Profile) :
    validProfileBool p = true ↔ ValidProfile p := by
  unfold validProfileBool ValidProfile
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, fun kv hkv => h5 kv hkv,
      fun kv hkv => h6 kv hkv⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
      fun kv hkv => h5 kv hkv⟩, fun kv hkv => h6 kv hkv⟩

/-- Mirror of the `Result` rejection in Rust
    `score_violations` (2026-12-20): an invalid profile or
    internally inconsistent violations are rejected (`none`),
    never scored. The error text is not modelled. -/
def scoreViolationsChecked (verdict : Rat) (v : Violations)
    (p : Profile) : Option ProfileScore :=
  if validViolationsBool v && validProfileBool p then
    some (scoreViolations verdict v p)
  else
    none

theorem scoreViolationsChecked_none_of_invalid_violations
    (verdict : Rat) {v : Violations} (p : Profile)
    (h : ¬ ValidViolations v) :
    scoreViolationsChecked verdict v p = none := by
  unfold scoreViolationsChecked
  rw [ite_eq_right]
  simp only [Bool.and_eq_true]
  intro hboth
  exact h ((validViolationsBool_iff v).mp hboth.1)

theorem scoreViolationsChecked_some_of_valid
    (verdict : Rat) {v : Violations} {p : Profile}
    (hv : ValidViolations v) (hp : ValidProfile p) :
    scoreViolationsChecked verdict v p =
      some (scoreViolations verdict v p) := by
  unfold scoreViolationsChecked
  rw [ite_eq_left]
  simp only [Bool.and_eq_true]
  exact ⟨(validViolationsBool_iff v).mpr hv,
    (validProfileBool_iff p).mpr hp⟩

/-- Saturating closeness component, mirroring Rust's
    `n.min(i64::MAX as usize) as i64` (2026-12-20): counts
    above `i64::MAX` tie at the cap instead of wrapping. -/
def saturatingI64 (n : Nat) : Int :=
  (min n 9223372036854775807 : Nat)

theorem saturatingI64_eq_of_le {n : Nat}
    (h : n ≤ 9223372036854775807) :
    saturatingI64 n = (n : Int) := by
  unfold saturatingI64
  rw [Nat.min_eq_left h]

theorem saturatingI64_cap {n : Nat}
    (h : 9223372036854775807 ≤ n) :
    saturatingI64 n = 9223372036854775807 := by
  unfold saturatingI64
  rw [Nat.min_eq_right h]
  rfl

/-- Mirror of `verify_drawing`'s verdict shape (2026-12-20):
    a degenerate task (no rules, or an empty ideal) never
    passes, whatever the drawing; otherwise all rules must be
    satisfied, a unique task requires the ideal itself, and
    form must be clean. Booleans are the outcomes of the Rust
    checks, which are not themselves modelled here. -/
def verdictDrawing (rulesEmpty idealEmpty allSatisfied unique
    drawingEqIdeal formClean : Bool) : Rat :=
  if !rulesEmpty && !idealEmpty && allSatisfied &&
      (!unique || drawingEqIdeal) && formClean then 1 else 0

theorem degenerate_never_passes {idealEmpty allSatisfied unique
    drawingEqIdeal formClean : Bool} :
    verdictDrawing true idealEmpty allSatisfied unique
      drawingEqIdeal formClean = 0 := by
  unfold verdictDrawing
  rw [ite_eq_right]
  simp

theorem empty_ideal_never_passes {rulesEmpty allSatisfied unique
    drawingEqIdeal formClean : Bool} :
    verdictDrawing rulesEmpty true allSatisfied unique
      drawingEqIdeal formClean = 0 := by
  unfold verdictDrawing
  rw [ite_eq_right]
  simp

/-- Mirror of `WriteResult::content_error_rate`. -/
def contentErrorRate (matching total : Nat) : Rat :=
  if total = 0 then 0 else 1 - (matching : Rat) / (total : Rat)

/-! ## Verdict: = 1 iff exact ideal (all counts, any size) -/

theorem verdictOf_eq_one_iff (v : Violations) :
    verdictOf v = 1 ↔ ExactIdeal v := by
  unfold verdictOf
  by_cases h : exactIdealBool v = true
  · rw [ite_eq_left h]
    exact ⟨fun _ => (exactIdealBool_iff v).mp h, fun _ => rfl⟩
  · have hfalse : exactIdealBool v = false := by
      cases hb : exactIdealBool v with
      | false => rfl
      | true => exact absurd hb h
    rw [ite_eq_right (by simp [hfalse])]
    constructor
    · intro h01
      exact absurd h01 (by decide : ¬ ((0 : Rat) = 1))
    · intro hexact
      exact absurd ((exactIdealBool_iff v).mpr hexact) h

theorem verdictOf_eq_zero_of_not_exact {v : Violations}
    (h : ¬ ExactIdeal v) : verdictOf v = 0 := by
  unfold verdictOf
  have hfalse : exactIdealBool v = false := by
    cases hb : exactIdealBool v with
    | false => rfl
    | true => exact absurd ((exactIdealBool_iff v).mp hb) h
  rw [ite_eq_right (by simp [hfalse])]

theorem verdictOf_of_exact {v : Violations} (h : ExactIdeal v) :
    verdictOf v = 1 :=
  (verdictOf_eq_one_iff v).mpr h

/-! ## Penalty: non-negativity, exact-ideal, monotonicity.
    All quantified over arbitrary counts and arbitrary-length
    per-kind entry lists. -/

/-- The two consistency relations `from_write_result`
    guarantees, kept as a named subset of `ValidViolations`
    (which also bounds the rule counts and the form
    denominator). Exact-ideal now implies both, via
    `exactIdeal_valid`. -/
def Consistent (v : Violations) : Prop :=
  v.formIssueCount =
    (v.formViolations.map Prod.snd).foldr (· + ·) 0 ∧
  v.contentCellsMatching + v.cellMismatches = v.cellsTotal

theorem penalty_nonneg {p : Profile} (hp : ValidProfile p)
    (v : Violations) : 0 ≤ penalty p v := by
  obtain ⟨hc, hr, hf, hs, hrt, hft⟩ := hp
  unfold penalty
  apply Rat.add_nonneg
  · apply Rat.add_nonneg
    · apply Rat.add_nonneg
      · exact Rat.mul_nonneg hc (rate_nonneg _ _ _)
      · apply sumRat_nonneg
        intro x hx
        obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hx
        exact Rat.mul_nonneg
          (lookupWeight_nonneg hr hrt kv.1) (rate_nonneg _ _ _)
    · by_cases hcf : p.countForm = true
      · rw [ite_eq_left hcf]
        apply sumRat_nonneg
        intro x hx
        obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hx
        exact Rat.mul_nonneg
          (lookupWeight_nonneg hf hft kv.1) (rate_nonneg _ _ _)
      · rw [ite_eq_right hcf]; exact Rat.le_refl
  · by_cases hsem : v.semanticCorrect = some false
    · rw [ite_eq_left hsem]; exact hs
    · rw [ite_eq_right hsem]; exact Rat.le_refl

/-- Each entry count is zero when the entry-count sum is zero,
    for entry lists of any length (induction). -/
theorem entry_counts_eq_zero_of_foldr_eq_zero
    {l : List (String × Nat)}
    (h : (l.map Prod.snd).foldr (· + ·) 0 = 0) :
    ∀ kv ∈ l, kv.2 = 0 := by
  induction l with
  | nil => intro kv hkv; simp at hkv
  | cons kv rest ih =>
    intro kv' hkv'
    simp only [List.map_cons, List.foldr_cons] at h
    have hkv2 : kv.2 = 0 := by omega
    have hrest : (rest.map Prod.snd).foldr (· + ·) 0 = 0 := by omega
    simp only [List.mem_cons] at hkv'
    rcases hkv' with rfl | hmem
    · exact hkv2
    · exact ih hrest kv' hmem

/-- Exact ideal + consistency ⇒ penalty 0, under ANY profile
    (valid or not), any counts/list lengths. -/
theorem penalty_eq_zero_of_exact_consistent (p : Profile)
    {v : Violations} (hexact : ExactIdeal v)
    (_hcons : Consistent v) : penalty p v = 0 := by
  obtain ⟨_, hcell, hrule, _hform, hformEntries, hsem⟩ := hexact
  unfold penalty
  have hcellTerm : p.cellWeight *
      rate p.normalize v.cellMismatches v.cellsTotal = 0 := by
    rw [hcell, rate_zero_count, Rat.mul_zero]
  have hruleTerm : sumRat (v.ruleViolations.map fun kv =>
      lookupWeight p.ruleWeight p.ruleKindWeights kv.1 *
        rate p.normalize kv.2 v.rulesTotal) = 0 := by
    apply sumRat_eq_zero_of_all_zero
    intro x hx
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hx
    rw [hrule kv hkv, rate_zero_count, Rat.mul_zero]
  have hformTerm : (if p.countForm then
      sumRat (v.formViolations.map fun kv =>
        lookupWeight p.formWeight p.formKindWeights kv.1 *
          rate p.normalize kv.2 v.formDenominator) else 0) = 0 := by
    by_cases hcf : p.countForm = true
    · rw [ite_eq_left hcf]
      apply sumRat_eq_zero_of_all_zero
      intro x hx
      obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hx
      rw [hformEntries kv hkv, rate_zero_count, Rat.mul_zero]
    · rw [ite_eq_right hcf]
  have hsemTerm : (if v.semanticCorrect = some false then
      p.semanticWeight else 0) = 0 := by
    rw [ite_eq_right hsem]
  rw [hcellTerm, hruleTerm, hformTerm, hsemTerm]
  simp [Rat.add_zero]

/-- REFUTATION / boundary (2026-12-20 form): the pre-fix
    witness — form_issue_count = 0 with a form entry present —
    is NOT exact-ideal and is rejected by the checked scorer,
    even though the raw penalty function on it is positive.
    A contradiction can no longer read as exact or take the
    full grade; `relativeScore` on it is capped below 1. -/
theorem inconsistent_never_exact :
    ∃ (p : Profile) (v : Violations),
      ¬ ValidViolations v ∧ ¬ ExactIdeal v ∧
      0 < penalty p v ∧ relativeScore p v < 1 ∧
      scoreViolationsChecked 1 v p = none := by
  refine ⟨{ defaultProfile with formWeight := 1, normalize := false },
    { cellMismatches := 0, cellsTotal := 1, contentCellsMatching := 1,
      ruleViolations := [], rulesTotal := 0,
      contentfulRulesSatisfied := 0,
      formViolations := [("other", 1)], formIssueCount := 0,
      formDenominator := 1, semanticCorrect := none },
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd h.2.1 (by decide)
  · intro h
    exact absurd h.1.2.1 (by decide)
  · unfold penalty
    simp [defaultProfile, rate, sumRat, lookupWeight, Rat.zero_add,
      Rat.add_zero]
    exact rat_zero_lt_one
  · unfold relativeScore
    rw [ite_eq_right (by decide)]
    exact rat_lt_of_le_of_lt (minRat_le_right _ _) nonIdealCap_lt_one
  · apply scoreViolationsChecked_none_of_invalid_violations
    intro h
    exact absurd h.2.1 (by decide)

/-- Pointwise ≤ on per-kind entry lists: same kinds in the
    same order, counts ≤. Any length. -/
inductive EntriesLe : List (String × Nat) → List (String × Nat) → Prop where
  | nil : EntriesLe [] []
  | cons {k : String} {c₁ c₂ : Nat}
      {l₁ l₂ : List (String × Nat)} :
      c₁ ≤ c₂ → EntriesLe l₁ l₂ →
      EntriesLe ((k, c₁) :: l₁) ((k, c₂) :: l₂)

/-- The weighted term sum over an entry list is monotone in
    the entry counts, for lists of any length (induction),
    under non-negative weights. -/
theorem entry_term_sum_mono {default : Rat}
    {table : List (String × Rat)} (normalize : Bool) (total : Nat)
    (hdefault : 0 ≤ default) (htable : ∀ kv ∈ table, 0 ≤ kv.2)
    {l₁ l₂ : List (String × Nat)} (h : EntriesLe l₁ l₂) :
    sumRat (l₁.map fun kv =>
      lookupWeight default table kv.1 * rate normalize kv.2 total) ≤
    sumRat (l₂.map fun kv =>
      lookupWeight default table kv.1 * rate normalize kv.2 total) := by
  induction h with
  | nil => exact Rat.le_refl
  | cons hc _ ih =>
    simp only [List.map_cons, sumRat]
    exact rat_add_le_add
      (Rat.mul_le_mul_of_nonneg_left (rate_mono_count normalize hc)
        (lookupWeight_nonneg hdefault htable _)) ih

/-- Penalty monotonicity in cell mismatches: more mismatches,
    same totals/weights/everything else ⇒ penalty
    non-decreasing. Counts of any size. -/
theorem penalty_mono_cellMismatches {p : Profile}
    (hp : ValidProfile p) (v : Violations) {c : Nat}
    (h : v.cellMismatches ≤ c) :
    penalty p v ≤ penalty p { v with cellMismatches := c } := by
  unfold penalty
  dsimp only
  apply rat_add_le_add _ (Rat.le_refl)
  apply rat_add_le_add _ (Rat.le_refl)
  apply rat_add_le_add _ (Rat.le_refl)
  exact Rat.mul_le_mul_of_nonneg_left (rate_mono_count p.normalize h) hp.1

/-- Penalty monotonicity in per-kind rule counts, entry lists
    of any length. -/
theorem penalty_mono_ruleEntries {p : Profile}
    (hp : ValidProfile p) (v : Violations)
    {l₁ l₂ : List (String × Nat)} (h : EntriesLe l₁ l₂) :
    penalty p { v with ruleViolations := l₁ } ≤
    penalty p { v with ruleViolations := l₂ } := by
  obtain ⟨_, hr, _, _, hrt, _⟩ := hp
  unfold penalty
  dsimp only
  apply rat_add_le_add _ (Rat.le_refl)
  apply rat_add_le_add _ (Rat.le_refl)
  exact rat_add_le_add (Rat.le_refl)
    (entry_term_sum_mono p.normalize v.rulesTotal hr hrt h)

/-- Penalty monotonicity in per-kind form counts, entry lists
    of any length (vacuous when form is not counted). -/
theorem penalty_mono_formEntries {p : Profile}
    (hp : ValidProfile p) (v : Violations)
    {l₁ l₂ : List (String × Nat)} (h : EntriesLe l₁ l₂) :
    penalty p { v with formViolations := l₁ } ≤
    penalty p { v with formViolations := l₂ } := by
  obtain ⟨_, _, hf, _, _, hft⟩ := hp
  unfold penalty
  dsimp only
  apply rat_add_le_add _ (Rat.le_refl)
  apply rat_add_le_add (Rat.le_refl) _
  by_cases hcf : p.countForm = true
  · rw [ite_eq_left hcf, ite_eq_left hcf]
    exact entry_term_sum_mono p.normalize v.formDenominator hf hft h
  · rw [ite_eq_right hcf, ite_eq_right hcf]
    exact Rat.le_refl

/-- Penalty monotonicity in semantic correctness: becoming
    semantically wrong never lowers penalty (valid profile). -/
theorem penalty_mono_semantic {p : Profile} (hp : ValidProfile p)
    (v : Violations) :
    penalty p { v with semanticCorrect := some true } ≤
    penalty p { v with semanticCorrect := some false } := by
  unfold penalty
  dsimp only
  apply rat_add_le_add _ _
  · exact Rat.le_refl
  · rw [ite_eq_right (by simp), ite_eq_left rfl]
    exact hp.2.2.2.1

/-! ## Relative score: full grade only for the exact ideal,
    cap, bounds, monotonicity -/

/-- Full grade (relative score exactly 1) iff exact ideal.
    Holds for ANY profile, valid or not — the cap branch is
    inside `score_violations` itself, unlike the verdict. -/
theorem relativeScore_eq_one_iff (p : Profile) (v : Violations) :
    relativeScore p v = 1 ↔ ExactIdeal v := by
  unfold relativeScore
  by_cases h : exactIdealBool v = true
  · rw [ite_eq_left h]
    exact ⟨fun _ => (exactIdealBool_iff v).mp h, fun _ => rfl⟩
  · have hfalse : exactIdealBool v = false := by
      cases hb : exactIdealBool v with
      | false => rfl
      | true => exact absurd hb h
    rw [ite_eq_right (by simp [hfalse])]
    constructor
    · intro hscore
      have hle : minRat (rawScore p (penalty p v)) nonIdealCap ≤
          nonIdealCap := minRat_le_right _ _
      rw [hscore] at hle
      exact absurd (rat_lt_of_lt_of_le nonIdealCap_lt_one hle)
        (Rat.lt_irrefl)
    · intro hexact
      exact absurd ((exactIdealBool_iff v).mpr hexact) h

theorem relativeScore_lt_one_of_not_exact (p : Profile)
    {v : Violations} (h : ¬ ExactIdeal v) :
    relativeScore p v < 1 := by
  unfold relativeScore
  have hfalse : exactIdealBool v = false := by
    cases hb : exactIdealBool v with
    | false => rfl
    | true => exact absurd ((exactIdealBool_iff v).mp hb) h
  rw [ite_eq_right (by simp [hfalse])]
  exact rat_lt_of_le_of_lt (minRat_le_right _ _) nonIdealCap_lt_one

theorem relativeScore_le_one (p : Profile) (v : Violations) :
    relativeScore p v ≤ 1 := by
  by_cases h : ExactIdeal v
  · rw [(relativeScore_eq_one_iff p v).mpr h]; exact Rat.le_refl
  · exact Rat.le_of_lt (relativeScore_lt_one_of_not_exact p h)

theorem relativeScore_nonneg_of_valid {p : Profile}
    (hp : ValidProfile p) (v : Violations) :
    0 ≤ relativeScore p v := by
  unfold relativeScore
  by_cases h : exactIdealBool v = true
  · rw [ite_eq_left h]; exact rat_zero_le_one
  · have hfalse : exactIdealBool v = false := by
      cases hb : exactIdealBool v with
      | false => rfl
      | true => exact absurd hb h
    rw [ite_eq_right (by simp [hfalse])]
    exact le_minRat
      (rawScore_nonneg p (penalty_nonneg hp v)) nonIdealCap_nonneg

/-- Score antitonicity from penalty monotonicity, provided
    exactness can only be lost, not gained, going from v₁ to
    v₂. This is the reusable core: every "worsening" below
    feeds it a penalty inequality. -/
theorem relativeScore_antitone_of_penalty_le {p : Profile}
    (hp : ValidProfile p) {v₁ v₂ : Violations}
    (hpen : penalty p v₁ ≤ penalty p v₂)
    (hexact : ExactIdeal v₂ → ExactIdeal v₁) :
    relativeScore p v₂ ≤ relativeScore p v₁ := by
  by_cases h2 : ExactIdeal v₂
  · have h1 : ExactIdeal v₁ := hexact h2
    rw [(relativeScore_eq_one_iff p v₂).mpr h2,
      (relativeScore_eq_one_iff p v₁).mpr h1]
    exact Rat.le_refl
  · by_cases h1 : ExactIdeal v₁
    · rw [(relativeScore_eq_one_iff p v₁).mpr h1]
      exact relativeScore_le_one p v₂
    · unfold relativeScore
      have hf2 : exactIdealBool v₂ = false := by
        cases hb : exactIdealBool v₂ with
        | false => rfl
        | true => exact absurd ((exactIdealBool_iff v₂).mp hb) h2
      have hf1 : exactIdealBool v₁ = false := by
        cases hb : exactIdealBool v₁ with
        | false => rfl
        | true => exact absurd ((exactIdealBool_iff v₁).mp hb) h1
      rw [ite_eq_right (by simp [hf2]), ite_eq_right (by simp [hf1])]
      exact minRat_mono
        (rawScore_antitone p hpen (penalty_nonneg hp v₁))

/-- More cell mismatches (same totals/weights) ⇒ relative
    score non-increasing. Any counts. -/
theorem relativeScore_mono_cellMismatches {p : Profile}
    (hp : ValidProfile p) (v : Violations) {c : Nat}
    (h : v.cellMismatches ≤ c) :
    relativeScore p { v with cellMismatches := c } ≤
    relativeScore p v := by
  apply relativeScore_antitone_of_penalty_le hp
    (penalty_mono_cellMismatches hp v h)
  intro hexact
  obtain ⟨hvalid, hcell, hrule, hform, hformEntries, hsem⟩ := hexact
  dsimp only at hvalid hcell hrule hform hformEntries hsem
  have hcell0 : v.cellMismatches = 0 :=
    Nat.eq_zero_of_le_zero (hcell ▸ h)
  refine ⟨⟨?_, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2⟩,
    hcell0, hrule, hform, hformEntries, hsem⟩
  have hmatch := hvalid.1
  dsimp only at hmatch
  omega

/-! ## score_violations correspondence: pass-through verdict -/

theorem scoreViolations_passes_verdict_through
    (verdict : Rat) (v : Violations) (p : Profile) :
    (scoreViolations verdict v p).verdict = verdict := rfl

theorem scoreViolations_fields (verdict : Rat) (v : Violations)
    (p : Profile) :
    (scoreViolations verdict v p).exactIdeal = exactIdealBool v ∧
    (scoreViolations verdict v p).penalty = penalty p v ∧
    (scoreViolations verdict v p).relativeScore =
      relativeScore p v ∧
    (scoreViolations verdict v p).closenessKey =
      closenessKey p verdict v :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- With the correct caller-supplied verdict, the scored
    verdict is 1 iff exact ideal. -/
theorem scoreViolations_verdictOf_eq_one_iff (v : Violations)
    (p : Profile) :
    (scoreViolations (verdictOf v) v p).verdict = 1 ↔ ExactIdeal v :=
  verdictOf_eq_one_iff v

/-- REFUTATION / boundary: `score_violations` alone does not
    enforce verdict = 1 iff exact ideal — a caller passing
    verdict 1 for a non-ideal reply gets verdict 1 back
    (relative score still capped below 1). The invariant
    lives in the caller (`verify.rs`), not this function. -/
theorem passed_verdict_one_nonideal :
    ∃ (v : Violations) (p : Profile),
      ¬ ExactIdeal v ∧
      (scoreViolations 1 v p).verdict = 1 ∧
      (scoreViolations 1 v p).relativeScore < 1 := by
  refine ⟨mkViolations 1 1 0, defaultProfile, ?_, rfl, ?_⟩
  · intro h; exact absurd h.2.1 (by simp [mkViolations])
  · exact relativeScore_lt_one_of_not_exact defaultProfile
      (fun h => absurd h.2.1 (by simp [mkViolations]))

/-! ## Default profile and countForm -/

theorem defaultProfile_valid : ValidProfile defaultProfile := by
  refine ⟨rat_zero_le_one, Rat.le_refl, Rat.le_refl, Rat.le_refl,
    ?_, ?_⟩ <;> simp [defaultProfile]

/-- Default profile penalty is exactly the cell mismatch
    rate (historical behaviour), for any violations. -/
theorem penalty_defaultProfile (v : Violations) :
    penalty defaultProfile v =
      rate true v.cellMismatches v.cellsTotal := by
  unfold penalty defaultProfile
  simp only [Rat.one_mul]
  have hrule : sumRat (v.ruleViolations.map fun kv =>
      lookupWeight 0 [] kv.1 * rate true kv.2 v.rulesTotal) = 0 := by
    apply sumRat_eq_zero_of_all_zero
    intro x hx
    obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hx
    simp [lookupWeight, Rat.zero_mul]
  have hform : sumRat (v.formViolations.map fun kv =>
      lookupWeight 0 [] kv.1 * rate true kv.2 v.formDenominator) = 0 := by
    apply sumRat_eq_zero_of_all_zero
    intro x hx
    obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hx
    simp [lookupWeight, Rat.zero_mul]
  rw [hrule, hform]
  by_cases hsem : v.semanticCorrect = some false
  · rw [ite_eq_left hsem]; simp [Rat.add_zero]
  · rw [ite_eq_right hsem]; simp [Rat.add_zero]

/-- countForm = false: penalty is invariant under any change
    to the form entries (any list length). The verdict and
    exact-ideal still see formIssueCount — fixed core. -/
theorem penalty_countForm_false_indep {p : Profile}
    (hcf : p.countForm = false) (v : Violations)
    (l : List (String × Nat)) :
    penalty p { v with formViolations := l } = penalty p v := by
  unfold penalty
  dsimp only
  simp [hcf]

/-! ## Refutations: zero weights, cap collapse, negative
    weights, float-boundary witness -/

/-- All-zero weights profile (valid in Rust). -/
def zeroProfile : Profile where
  name := "zero"
  cellWeight := 0
  ruleWeight := 0
  ruleKindWeights := []
  formWeight := 0
  formKindWeights := []
  semanticWeight := 0
  countForm := true
  ordering := .cellFirst
  normalize := true

theorem penalty_zeroProfile (v : Violations) :
    penalty zeroProfile v = 0 := by
  unfold penalty zeroProfile
  have hrule : sumRat (v.ruleViolations.map fun kv =>
      lookupWeight 0 [] kv.1 * rate true kv.2 v.rulesTotal) = 0 := by
    apply sumRat_eq_zero_of_all_zero
    intro x hx
    obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hx
    simp [lookupWeight, Rat.zero_mul]
  have hform : sumRat (v.formViolations.map fun kv =>
      lookupWeight 0 [] kv.1 * rate true kv.2 v.formDenominator) = 0 := by
    apply sumRat_eq_zero_of_all_zero
    intro x hx
    obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hx
    simp [lookupWeight, Rat.zero_mul]
  rw [hrule, hform]
  by_cases hsem : v.semanticCorrect = some false
  · rw [ite_eq_left hsem]; simp [Rat.zero_mul, Rat.add_zero]
  · rw [ite_eq_right hsem]; simp [Rat.zero_mul, Rat.add_zero]

/-- REFUTATION: zero weights collapse relative distinctions.
    Two distinct non-ideal replies with different mismatch
    counts get identical penalty and identical relative score
    (the cap), while both verdicts stay 0. The collapse is
    confined to the relative layer. -/
theorem zero_weights_collapse_relative :
    ∃ v₁ v₂ : Violations,
      v₁.cellMismatches ≠ v₂.cellMismatches ∧
      ¬ ExactIdeal v₁ ∧ ¬ ExactIdeal v₂ ∧
      penalty zeroProfile v₁ = penalty zeroProfile v₂ ∧
      relativeScore zeroProfile v₁ = relativeScore zeroProfile v₂ ∧
      verdictOf v₁ = 0 ∧ verdictOf v₂ = 0 := by
  have hne1 : ¬ ExactIdeal (mkViolations 1 10 9) :=
    fun h => absurd h.2.1 (by simp [mkViolations])
  have hne2 : ¬ ExactIdeal (mkViolations 9 10 1) :=
    fun h => absurd h.2.1 (by simp [mkViolations])
  refine ⟨mkViolations 1 10 9, mkViolations 9 10 1, by simp [mkViolations],
    hne1, hne2,
    by rw [penalty_zeroProfile, penalty_zeroProfile], ?_,
    verdictOf_eq_zero_of_not_exact hne1,
    verdictOf_eq_zero_of_not_exact hne2⟩
  unfold relativeScore
  rw [ite_eq_right (by decide), ite_eq_right (by decide),
    penalty_zeroProfile, penalty_zeroProfile]

/-- REFUTATION: the cap itself collapses distinctions —
    any two non-ideal replies whose raw scores both reach the
    cap get exactly the cap, however different their raw
    scores. (This is the price of reserving 1.0 for the
    ideal; ConfigurableScoring.lean's failure-gap form avoids
    it by leaving [0,1].) -/
theorem cap_collapses_raw_distinctions {p : Profile}
    {v₁ v₂ : Violations}
    (h₁ : ¬ ExactIdeal v₁) (h₂ : ¬ ExactIdeal v₂)
    (hraw₁ : nonIdealCap ≤ rawScore p (penalty p v₁))
    (hraw₂ : nonIdealCap ≤ rawScore p (penalty p v₂)) :
    relativeScore p v₁ = nonIdealCap ∧
    relativeScore p v₂ = nonIdealCap := by
  have key : ∀ v : Violations, ¬ ExactIdeal v →
      nonIdealCap ≤ rawScore p (penalty p v) →
      relativeScore p v = nonIdealCap := by
    intro v hv hraw
    unfold relativeScore
    have hf : exactIdealBool v = false := by
      cases hb : exactIdealBool v with
      | false => rfl
      | true => exact absurd ((exactIdealBool_iff v).mp hb) hv
    rw [ite_eq_right (by simp [hf])]
    exact minRat_eq_right_of_le hraw
  exact ⟨key v₁ h₁ hraw₁, key v₂ h₂ hraw₂⟩

/-- Profile shape for the negative-weight refutation: cell
    weight `w`, semantic weight `base`, unnormalised, form
    not counted. Rust `validate` rejects `w < 0`; the model
    allows it precisely to refute it. -/
def negCellProfile (w base : Rat) : Profile where
  name := "neg"
  cellWeight := w
  ruleWeight := 0
  ruleKindWeights := []
  formWeight := 0
  formKindWeights := []
  semanticWeight := base
  countForm := false
  ordering := .cellFirst
  normalize := false

theorem penalty_negCellProfile (w base : Rat) (c : Nat) :
    penalty (negCellProfile w base)
      { mkViolations c 10 (10 - c) with
        semanticCorrect := some false } =
      w * (c : Rat) + base := by
  unfold penalty negCellProfile mkViolations
  simp [rate, sumRat, Rat.add_zero]

/-- REFUTATION: negative cell weight breaks penalty
    monotonicity — more mismatches, strictly less penalty.
    Non-negativity in Rust `validate` is load-bearing.
    (The cap can mask this in the relative score when both
    raw scores reach it; penalty itself is already broken.) -/
theorem negative_weight_breaks_penalty_monotonicity
    {w : Rat} (hw : w < 0) (base : Rat) :
    penalty (negCellProfile w base)
        { mkViolations 2 10 8 with semanticCorrect := some false } <
      penalty (negCellProfile w base)
        { mkViolations 1 10 9 with semanticCorrect := some false } := by
  rw [penalty_negCellProfile, penalty_negCellProfile]
  have h2 : w * ((2 : Nat) : Rat) = w + w := by
    have hcast : ((2 : Nat) : Rat) = 1 + 1 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, Rat.natCast_add]
      rfl
    rw [hcast, Rat.mul_add, Rat.mul_one]
  have h1 : w * ((1 : Nat) : Rat) = w := by
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one]
  rw [h2, h1]
  exact (Rat.add_lt_add_right).mpr
    (by have := (Rat.add_lt_add_left (c := w)).mpr hw
        rwa [Rat.add_zero] at this)

/-- FLOAT-BOUNDARY WITNESS: in the Rat model every positive
    penalty, however tiny, makes `1 - penalty` strictly below
    1. In Rust f64, `1.0 - penalty` rounds to exactly 1.0 for
    penalty below ~2^-53 (e.g. 10^-17); only the subsequent
    `min(raw, NON_IDEAL_CAP)` keeps the non-ideal score below
    1 there. The rounding itself is stated, not modelled. -/
theorem tiny_penalty_still_below_one :
    (0 : Rat) < 1 / ((10 ^ 17 : Nat) : Rat) ∧
    1 - 1 / ((10 ^ 17 : Nat) : Rat) < 1 :=
  ⟨rat_div_pos rat_zero_lt_one
     (rat_natCast_pos (Nat.pow_pos (show 0 < 10 by omega) : 0 < 10 ^ 17)),
   rat_one_sub_lt_one (rat_div_pos rat_zero_lt_one
     (rat_natCast_pos (Nat.pow_pos (show 0 < 10 by omega) : 0 < 10 ^ 17)))⟩

/-! ## Closeness ordering: verdict-first dominance -/

theorem keyLt_verdict_dominates {a b : Rat × Int × Int × Int}
    (h : a.1 < b.1) : keyLt a b :=
  Or.inl h

theorem keyLt_irrefl (a : Rat × Int × Int × Int) : ¬ keyLt a a := by
  unfold keyLt
  rintro (h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩)
  · exact Rat.lt_irrefl h
  · omega
  · omega
  · omega

/-- Verdict-first dominance for the actual closeness key:
    any reply with a higher verdict is strictly closer than
    any reply with a lower verdict, regardless of cells,
    rules, form, profile ordering, or counts of any size. -/
theorem closenessKey_verdict_dominates (p₁ p₂ : Profile)
    {verdict₁ verdict₂ : Rat} (h : verdict₁ < verdict₂)
    (v₁ v₂ : Violations) :
    keyLt (closenessKey p₁ verdict₁ v₁)
      (closenessKey p₂ verdict₂ v₂) := by
  apply keyLt_verdict_dominates
  unfold closenessKey
  cases p₁.ordering <;> cases p₂.ordering <;> exact h

/-- With equal verdicts, the second component decides:
    cellFirst ordering, more content cells matching is
    strictly closer. -/
theorem closenessKey_cellFirst_second_dominates {p : Profile}
    (ho : p.ordering = .cellFirst) (verdict : Rat)
    {v₁ v₂ : Violations}
    (h : (v₁.contentCellsMatching : Int) <
      (v₂.contentCellsMatching : Int)) :
    keyLt (closenessKey p verdict v₁) (closenessKey p verdict v₂) := by
  unfold closenessKey keyLt
  rw [ho]
  exact Or.inr ⟨rfl, Or.inl h⟩

/-- RuleFirst ordering: more contentful rules satisfied is
    strictly closer at equal verdict. -/
theorem closenessKey_ruleFirst_second_dominates {p : Profile}
    (ho : p.ordering = .ruleFirst) (verdict : Rat)
    {v₁ v₂ : Violations}
    (h : (v₁.contentfulRulesSatisfied : Int) <
      (v₂.contentfulRulesSatisfied : Int)) :
    keyLt (closenessKey p verdict v₁) (closenessKey p verdict v₂) := by
  unfold closenessKey keyLt
  rw [ho]
  exact Or.inr ⟨rfl, Or.inl h⟩

/-- countForm = false zeroes the form component of the key
    (Rust behaviour), for form counts of any size. -/
theorem closenessKey_countForm_false {p : Profile}
    (hcf : p.countForm = false) (verdict : Rat) (v : Violations) :
    (closenessKey p verdict v).2.2.2 = 0 := by
  unfold closenessKey
  cases p.ordering <;> simp [hcf]

/-- Aggregate ranking sums over a task list of ANY length
    (mirror of `rank_models` accumulation: solves, contentful
    rules, cells matching), by recursion on the list. -/
def aggregateRank : List (Nat × Nat × Nat) → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | (s, r, c) :: rest =>
    let (s', r', c') := aggregateRank rest
    (s + s', r + r', c + c')

theorem aggregateRank_append (l₁ l₂ : List (Nat × Nat × Nat)) :
    aggregateRank (l₁ ++ l₂) =
      let (a, b, c) := aggregateRank l₁
      let (d, e, f) := aggregateRank l₂
      (a + d, b + e, c + f) := by
  induction l₁ with
  | nil => simp [aggregateRank]
  | cons x xs ih =>
    obtain ⟨s, r, c⟩ := x
    simp only [List.cons_append, aggregateRank, ih]
    obtain ⟨a, b, cc⟩ := aggregateRank xs
    obtain ⟨d, e, f⟩ := aggregateRank l₂
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

/-! ## Verdict over arbitrary cell lists (induction):
    the drawing comparison itself, any grid size -/

/-- Count mismatched (answer, ideal) cell pairs, recursion
    mirroring the cell-by-cell comparison loop. Works for
    cell lists of ANY length — no grid-size bound. -/
def countMismatches {α : Type} [DecidableEq α] :
    List (α × α) → Nat
  | [] => 0
  | (a, b) :: rest => (if a = b then 0 else 1) + countMismatches rest

def countMatches {α : Type} [DecidableEq α] :
    List (α × α) → Nat
  | [] => 0
  | (a, b) :: rest => (if a = b then 1 else 0) + countMatches rest

theorem countMismatches_add_countMatches {α : Type} [DecidableEq α]
    (pairs : List (α × α)) :
    countMismatches pairs + countMatches pairs = pairs.length := by
  induction pairs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    simp only [countMismatches, countMatches, List.length_cons]
    by_cases h : a = b <;> simp [h] <;> omega

theorem countMismatches_eq_zero_iff {α : Type} [DecidableEq α]
    (pairs : List (α × α)) :
    countMismatches pairs = 0 ↔ ∀ p ∈ pairs, p.1 = p.2 := by
  induction pairs with
  | nil => simp [countMismatches]
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    simp only [countMismatches, List.mem_cons]
    by_cases h : a = b
    · rw [ite_eq_left h, Nat.zero_add, ih]
      constructor
      · intro hall p hp
        rcases hp with rfl | hp
        · exact h
        · exact hall p hp
      · intro hall p hp
        exact hall p (Or.inr hp)
    · rw [ite_eq_right h]
      constructor
      · intro hzero
        omega
      · intro hall
        exact absurd (hall (a, b) (Or.inl rfl)) h

theorem countMismatches_append {α : Type} [DecidableEq α]
    (l₁ l₂ : List (α × α)) :
    countMismatches (l₁ ++ l₂) =
      countMismatches l₁ + countMismatches l₂ := by
  induction l₁ with
  | nil => simp [countMismatches]
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.cons_append, countMismatches, ih]
    omega

/-- Violations built from a cell-pair list of any length,
    plus rule/form/semantic outcomes. -/
def violationsFromCells {α : Type} [DecidableEq α]
    (pairs : List (α × α))
    (ruleViolations : List (String × Nat))
    (formIssueCount : Nat) (semanticCorrect : Option Bool) :
    Violations where
  cellMismatches := countMismatches pairs
  cellsTotal := pairs.length
  contentCellsMatching := countMatches pairs
  ruleViolations := ruleViolations
  rulesTotal := entrySum ruleViolations
  contentfulRulesSatisfied := 0
  formViolations := [("other", formIssueCount)]
  formIssueCount := formIssueCount
  formDenominator := 1
  semanticCorrect := semanticCorrect

/-- Verdict = 1 iff every cell pair matches (any grid size),
    no rule violation, no form issue, not semantically
    wrong. -/
theorem verdictOf_violationsFromCells_eq_one_iff
    {α : Type} [DecidableEq α] (pairs : List (α × α))
    (ruleViolations : List (String × Nat))
    (formIssueCount : Nat) (semanticCorrect : Option Bool) :
    verdictOf (violationsFromCells pairs ruleViolations
        formIssueCount semanticCorrect) = 1 ↔
      (∀ p ∈ pairs, p.1 = p.2) ∧
      (∀ kv ∈ ruleViolations, kv.2 = 0) ∧
      formIssueCount = 0 ∧
      semanticCorrect ≠ some false := by
  rw [verdictOf_eq_one_iff]
  unfold ExactIdeal ValidViolations violationsFromCells entrySum
  simp only [List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, Nat.zero_add, Nat.add_zero]
  constructor
  · rintro ⟨⟨hmatch, -, -, -⟩, hcell, hrule, hform, -, hsem⟩
    exact ⟨(countMismatches_eq_zero_iff pairs).mp hcell,
      hrule, hform, hsem⟩
  · rintro ⟨hpairs, hrule, hform, hsem⟩
    have hcell : countMismatches pairs = 0 :=
      (countMismatches_eq_zero_iff pairs).mpr hpairs
    refine ⟨⟨?_, trivial, by omega, by omega⟩,
      hcell, hrule, hform, ?_, hsem⟩
    · have hadd := countMismatches_add_countMatches pairs
      omega
    · intro kv hkv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hkv
      rw [hkv]
      exact hform

/-! ## Content error rate (verify.rs) -/

theorem contentErrorRate_zero_total (matching : Nat) :
    contentErrorRate matching 0 = 0 := by
  unfold contentErrorRate
  rw [ite_eq_left rfl]

theorem contentErrorRate_nonneg {matching total : Nat}
    (h : matching ≤ total) : 0 ≤ contentErrorRate matching total := by
  unfold contentErrorRate
  by_cases ht : total = 0
  · rw [ite_eq_left ht]; exact Rat.le_refl
  · rw [ite_eq_right ht, rat_le_one_sub_iff, Rat.zero_add]
    apply rat_div_le_of_le_mul
      (rat_natCast_pos (Nat.pos_of_ne_zero ht))
    rw [Rat.one_mul]
    exact rat_natCast_le h

theorem contentErrorRate_le_one (matching total : Nat) :
    contentErrorRate matching total ≤ 1 := by
  unfold contentErrorRate
  by_cases ht : total = 0
  · rw [ite_eq_left ht]; exact rat_zero_le_one
  · rw [ite_eq_right ht]
    have hdiv : (0 : Rat) ≤ (matching : Rat) / (total : Rat) :=
      rat_div_nonneg (rat_natCast_nonneg matching)
        (rat_natCast_pos (Nat.pos_of_ne_zero ht))
    have h := (Rat.add_le_add_left (c := (1 : Rat))).mpr
      (Rat.neg_le_neg hdiv)
    rw [Rat.neg_zero, Rat.add_zero, ← Rat.sub_eq_add_neg] at h
    exact h

/-- Error rate 0 iff all cells match (positive total, any
    size). -/
theorem contentErrorRate_eq_zero_iff {matching total : Nat}
    (ht : 0 < total) (h : matching ≤ total) :
    contentErrorRate matching total = 0 ↔ matching = total := by
  unfold contentErrorRate
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp ht)]
  constructor
  · intro herr
    have hdiv : (matching : Rat) / (total : Rat) = 1 := by
      have h2 := congrArg (· + (matching : Rat) / (total : Rat)) herr
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel,
        Rat.add_zero, Rat.zero_add] at h2
      exact h2.symm
    have h3 := congrArg (· * (total : Rat)) hdiv
    rw [Rat.div_mul_cancel (by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp ht) :
      ((total : Rat)) ≠ 0), Rat.one_mul] at h3
    have hle : total ≤ matching :=
      (Rat.natCast_le_natCast).mp (by rw [h3]; exact Rat.le_refl)
    exact Nat.le_antisymm h hle
  · intro heq
    rw [heq]
    have hdiv : (total : Rat) / (total : Rat) = 1 := by
      have hb : ((total : Rat)) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp ht)
      have hcancel := Rat.mul_div_cancel (a := (1 : Rat)) hb
      rwa [Rat.one_mul] at hcancel
    rw [hdiv]
    exact Rat.sub_self

/-! ## Propagation uniqueness checker (propagate.rs)

    Abstracted honestly: the per-rule-kind propagators
    (position, symmetry, count, ...) are NOT modelled
    individually. What is modelled is the structure the
    soundness argument actually uses, step for step:
    per-cell domains, one pass = fold over the compiled
    propagator list, fixpoint = iterate passes until stable,
    proven = every domain singleton (certified reconstruction)
    AND reconstruction satisfies all rules AND (in
    `prove_unique`) equals the ideal. A propagator enters
    only through its spec: sound (never removes a value a
    satisfying drawing can hold — the Rust module doc's own
    words), contracting (domains only shrink, mask AND), and
    measure-strict (a changed domain has strictly smaller
    total popcount — Rust masks). Singleton-consistency
    probing is covered exactly insofar as a probe-removal
    pass satisfies the same spec; it is not modelled
    separately. Unpropagated rule kinds (percentage, mixed)
    are the identity step: sound, contracting, may stall —
    incompleteness is safe, and `stalled` proves nothing
    (`stalled_does_not_imply_unique`).

    All theorems quantified over ALL grid sizes `n`, all
    token types, all propagator/constraint list lengths. -/

section Propagation

variable {n : Nat} {Token : Type}

/-- A full assignment of tokens to the `n` cells. -/
abbrev Assignment (n : Nat) (Token : Type) := Fin n → Token

/-- Per-cell domains (Rust: bitmask per cell; model: list of
    still-possible tokens per cell). -/
abbrev Domain (n : Nat) (Token : Type) := Fin n → List Token

/-- Constraints as executable predicates on assignments
    (Rust: compiled rules + `check_rules`). -/
abbrev Constraints (n : Nat) (Token : Type) :=
  List (Assignment n Token → Bool)

def Satisfies (constraints : Constraints n Token)
    (a : Assignment n Token) : Prop :=
  ∀ f ∈ constraints, f a = true

def satisfiesBool (constraints : Constraints n Token)
    (a : Assignment n Token) : Bool :=
  constraints.all fun f => f a

theorem satisfiesBool_iff (constraints : Constraints n Token)
    (a : Assignment n Token) :
    satisfiesBool constraints a = true ↔
      Satisfies constraints a := by
  unfold satisfiesBool Satisfies
  exact List.all_eq_true

/-- A propagator step is SOUND if it never removes the value
    a satisfying assignment holds at any cell. This is the
    exact property each Rust propagator must have; proving it
    per rule kind is outside this model (boundary). -/
def SoundStep (constraints : Constraints n Token)
    (step : Domain n Token → Domain n Token) : Prop :=
  ∀ (D : Domain n Token) (sol : Assignment n Token),
    Satisfies constraints sol →
    (∀ c, sol c ∈ D c) →
    ∀ c, sol c ∈ step D c

/-- A step is CONTRACTING if domains only shrink
    (Rust: domain masks are only AND-ed). -/
def ContractingStep (step : Domain n Token → Domain n Token) :
    Prop :=
  ∀ (D : Domain n Token) (c : Fin n) (t : Token),
    t ∈ step D c → t ∈ D c

/-- Total domain size: sum of per-cell domain lengths
    (Rust: sum of mask popcounts). Any grid size. -/
def domainMeasure (D : Domain n Token) : Nat :=
  ((List.finRange n).map fun c => (D c).length).sum

/-- A step is MEASURE-STRICT if any change strictly reduces
    total domain size. For Rust masks this is popcount
    arithmetic; in the model it is part of the step spec,
    because list domains could otherwise grow duplicates or
    reorder forever (`contracting_alone_may_not_terminate`). -/
def MeasureStrictStep (step : Domain n Token → Domain n Token) :
    Prop :=
  ∀ D : Domain n Token, step D ≠ D →
    domainMeasure (step D) < domainMeasure D

/-- Full propagator spec. -/
def StepSpec (constraints : Constraints n Token)
    (step : Domain n Token → Domain n Token) : Prop :=
  SoundStep constraints step ∧ ContractingStep step ∧
  MeasureStrictStep step

/-- One pass over the compiled propagator list, mirroring
    `Propagator::fixpoint`'s inner `for` loop over
    `self.compiled`: fold the steps over the domains.
    Propagator lists of any length. -/
def onePass (steps : List (Domain n Token → Domain n Token))
    (D : Domain n Token) : Domain n Token :=
  steps.foldl (fun D step => step D) D

theorem onePass_sound {constraints : Constraints n Token}
    {steps : List (Domain n Token → Domain n Token)}
    (h : ∀ step ∈ steps, SoundStep constraints step) :
    SoundStep constraints (onePass steps) := by
  induction steps with
  | nil =>
    intro D sol _ hmem c
    exact hmem c
  | cons step rest ih =>
    intro D sol hsat hmem c
    have hstep : ∀ c, sol c ∈ step D c :=
      h step (by simp) D sol hsat hmem
    have hrest : SoundStep constraints (onePass rest) :=
      ih (fun s hs => h s (by simp [hs]))
    exact hrest (step D) sol hsat hstep c

theorem onePass_contracting
    {steps : List (Domain n Token → Domain n Token)}
    (h : ∀ step ∈ steps, ContractingStep step) :
    ContractingStep (onePass steps) := by
  induction steps with
  | nil => intro D c t ht; exact ht
  | cons step rest ih =>
    intro D c t ht
    have hrest : ContractingStep (onePass rest) :=
      ih (fun s hs => h s (by simp [hs]))
    exact h step (by simp) D c t (hrest (step D) c t ht)

theorem measure_le_of_measureStrict
    {step : Domain n Token → Domain n Token}
    (h : MeasureStrictStep step) (D : Domain n Token) :
    domainMeasure (step D) ≤ domainMeasure D := by
  by_cases heq : step D = D
  · rw [heq]; exact Nat.le_refl _
  · exact Nat.le_of_lt (h D heq)

theorem onePass_measure_le
    {steps : List (Domain n Token → Domain n Token)}
    (h : ∀ step ∈ steps, MeasureStrictStep step)
    (D : Domain n Token) :
    domainMeasure (onePass steps D) ≤ domainMeasure D := by
  induction steps generalizing D with
  | nil => exact Nat.le_refl _
  | cons step rest ih =>
    exact Nat.le_trans
      (ih (fun s hs => h s (by simp [hs])) (step D))
      (measure_le_of_measureStrict (h step (by simp)) D)

theorem onePass_measureStrict
    {steps : List (Domain n Token → Domain n Token)}
    (h : ∀ step ∈ steps, MeasureStrictStep step) :
    MeasureStrictStep (onePass steps) := by
  induction steps with
  | nil =>
    intro D hne
    exact absurd rfl hne
  | cons step rest ih =>
    intro D hne
    have hrest : MeasureStrictStep (onePass rest) :=
      ih (fun s hs => h s (by simp [hs]))
    have hle1 : domainMeasure (onePass rest (step D)) ≤
        domainMeasure (step D) :=
      onePass_measure_le (fun s hs => h s (by simp [hs])) (step D)
    have hle2 : domainMeasure (step D) ≤ domainMeasure D :=
      measure_le_of_measureStrict (h step (by simp)) D
    have hpass : onePass (step :: rest) D =
        onePass rest (step D) := rfl
    rw [hpass] at hne ⊢
    by_cases hstep : step D = D
    · rw [hstep] at hne ⊢
      exact hrest D hne
    · have hlt : domainMeasure (step D) < domainMeasure D :=
        h step (by simp) D hstep
      omega

/-- Fixpoint iteration with fuel, tail recursion mirroring
    `Propagator::fixpoint`'s loop: apply the step, repeat.
    Termination is proven below with fuel = measure + 1,
    for grids of any size — the Rust loop's termination is
    the same measure argument on mask popcounts. -/
def iterateStep (step : Domain n Token → Domain n Token) :
    Nat → Domain n Token → Domain n Token
  | 0, D => D
  | k + 1, D => iterateStep step k (step D)

/-- Soundness of iteration: a satisfying assignment present
    in the initial domains survives every iterate, any fuel,
    any grid size (induction on fuel). -/
theorem iterateStep_preserves_solution
    {constraints : Constraints n Token}
    {step : Domain n Token → Domain n Token}
    (hsound : SoundStep constraints step)
    {sol : Assignment n Token} (hsat : Satisfies constraints sol) :
    ∀ (k : Nat) (D : Domain n Token),
      (∀ c, sol c ∈ D c) →
      ∀ c, sol c ∈ iterateStep step k D c := by
  intro k
  induction k with
  | zero => intro D hmem c; exact hmem c
  | succ k ih =>
    intro D hmem c
    exact ih (step D) (hsound D sol hsat hmem) c

theorem iterateStep_contracting
    {step : Domain n Token → Domain n Token}
    (hcontr : ContractingStep step) :
    ∀ (k : Nat) (D : Domain n Token) (c : Fin n) (t : Token),
      t ∈ iterateStep step k D c → t ∈ D c := by
  intro k
  induction k with
  | zero => intro D c t ht; exact ht
  | succ k ih =>
    intro D c t ht
    exact hcontr D c t (ih (step D) c t ht)

theorem iterateStep_eq_of_step_eq
    {step : Domain n Token → Domain n Token}
    {D : Domain n Token} (h : step D = D) :
    ∀ k : Nat, iterateStep step k D = D := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterateStep, h]
    exact ih

theorem iterateStep_succ' (step : Domain n Token → Domain n Token) :
    ∀ (k : Nat) (D : Domain n Token),
      iterateStep step (k + 1) D = step (iterateStep step k D) := by
  intro k
  induction k with
  | zero => intro D; rfl
  | succ k ih =>
    intro D
    show iterateStep step (k + 1) (step D) =
      step (iterateStep step (k + 1) D)
    rw [ih (step D)]
    rfl

/-- TERMINATION, unbounded: with fuel exceeding the initial
    domain measure, iteration reaches a stable domain
    (step D = D), for any grid size and any measure-strict
    step (induction on fuel; measure strictly drops while
    the domain keeps changing). -/
theorem iterateStep_stable_of_fuel_gt_measure
    {step : Domain n Token → Domain n Token}
    (hstrict : MeasureStrictStep step) :
    ∀ (k : Nat) (D : Domain n Token),
      domainMeasure D < k →
      step (iterateStep step k D) = iterateStep step k D := by
  intro k
  induction k with
  | zero =>
    intro D hlt
    omega
  | succ k ih =>
    intro D hlt
    by_cases heq : step D = D
    · rw [iterateStep_eq_of_step_eq heq (k + 1)]
      exact heq
    · have hmeasure : domainMeasure (step D) < domainMeasure D :=
        hstrict D heq
      have hfuel : domainMeasure (step D) < k := by omega
      exact ih (step D) hfuel

/-- The fixpoint: iterate measure+1 times. Mirrors the Rust
    loop running until no domain changes. -/
def fixpointOf (step : Domain n Token → Domain n Token)
    (D : Domain n Token) : Domain n Token :=
  iterateStep step (domainMeasure D + 1) D

theorem fixpointOf_stable
    {step : Domain n Token → Domain n Token}
    (hstrict : MeasureStrictStep step) (D : Domain n Token) :
    step (fixpointOf step D) = fixpointOf step D :=
  iterateStep_stable_of_fuel_gt_measure hstrict
    (domainMeasure D + 1) D (Nat.lt_succ_self _)

theorem fixpointOf_preserves_solution
    {constraints : Constraints n Token}
    {step : Domain n Token → Domain n Token}
    (hsound : SoundStep constraints step)
    {sol : Assignment n Token} (hsat : Satisfies constraints sol)
    (D : Domain n Token) (hmem : ∀ c, sol c ∈ D c) :
    ∀ c, sol c ∈ fixpointOf step D c :=
  iterateStep_preserves_solution hsound hsat _ D hmem

/-- Certified reconstruction: every domain is contained in
    the singleton {a c} (Rust: every domain popcount = 1 and
    reconstruction = a; the model allows empty domains here
    and separates that case — see contradiction soundness —
    while `certifyBool` below is the executable check). -/
def Certified (D : Domain n Token) (a : Assignment n Token) :
    Prop :=
  ∀ c t, t ∈ D c → t = a c

/-- Executable certification check over all cells. -/
def certifyBool [DecidableEq Token] (D : Domain n Token) (a : Assignment n Token) :
    Bool :=
  (List.finRange n).all fun c => (D c).all fun t => t == a c

theorem certifyBool_iff [DecidableEq Token] (D : Domain n Token)
    (a : Assignment n Token) :
    certifyBool D a = true ↔ Certified D a := by
  unfold certifyBool Certified
  rw [List.all_eq_true]
  constructor
  · intro h c t ht
    have hc := h c (List.mem_finRange c)
    rw [List.all_eq_true] at hc
    have := hc t ht
    simpa using this
  · intro h c _
    rw [List.all_eq_true]
    intro t ht
    simp [h c t ht]

def emptyDomainBool (D : Domain n Token) : Bool :=
  (List.finRange n).any fun c => (D c).isEmpty

/-- Mirror of `PropagationResult.status`. -/
inductive PropStatus where
  | proven
  | stalled
  | contradiction
  deriving DecidableEq, Repr

/-- Mirror of `prove_unique`: proven ONLY if the fixpoint
    certifies the reconstruction `a` (the ideal) AND `a`
    satisfies all constraints; contradiction if some domain
    emptied; otherwise stalled. -/
def proveUniqueModel [DecidableEq Token] (step : Domain n Token → Domain n Token)
    (constraints : Constraints n Token)
    (D₀ : Domain n Token) (a : Assignment n Token) : PropStatus :=
  let D := fixpointOf step D₀
  if certifyBool D a && satisfiesBool constraints a then
    .proven
  else if emptyDomainBool D then
    .contradiction
  else
    .stalled

/-- PROPAGATION SOUNDNESS, unbounded: if a sound step's
    fixpoint certifies assignment `a`, then every satisfying
    assignment that was present in the initial (full) domains
    equals `a` — any grid size, any constraint list. -/
theorem propagation_soundness
    {constraints : Constraints n Token}
    {step : Domain n Token → Domain n Token}
    (hsound : SoundStep constraints step)
    (D₀ : Domain n Token) (a : Assignment n Token)
    (hcert : Certified (fixpointOf step D₀) a)
    {sol : Assignment n Token} (hsat : Satisfies constraints sol)
    (hmem : ∀ c, sol c ∈ D₀ c) :
    sol = a := by
  funext c
  exact hcert c (sol c)
    (fixpointOf_preserves_solution hsound hsat D₀ hmem c)

/-- Certified + reconstruction satisfies ⇒ EXACTLY ONE
    satisfying assignment (present in the initial domains),
    and it is `a`. This is `prove_unique`'s guarantee. -/
theorem propagation_exactly_one
    {constraints : Constraints n Token}
    {step : Domain n Token → Domain n Token}
    (hsound : SoundStep constraints step)
    (D₀ : Domain n Token) (a : Assignment n Token)
    (hcert : Certified (fixpointOf step D₀) a)
    (ha : Satisfies constraints a)
    (hmem : ∀ (sol : Assignment n Token),
      Satisfies constraints sol → ∀ c, sol c ∈ D₀ c) :
    ∃ sol : Assignment n Token,
      Satisfies constraints sol ∧ sol = a ∧
      ∀ sol' : Assignment n Token,
        Satisfies constraints sol' → sol' = a :=
  ⟨a, ha, rfl, fun sol' hsol' =>
    propagation_soundness hsound D₀ a hcert hsol' (hmem sol' hsol')⟩

/-- The executable checker is sound: `proven` implies the
    reconstruction satisfies all constraints and every
    satisfying assignment in the initial domains equals it. -/
theorem proveUniqueModel_proven_sound [DecidableEq Token]
    {constraints : Constraints n Token}
    {step : Domain n Token → Domain n Token}
    (hsound : SoundStep constraints step)
    (D₀ : Domain n Token) (a : Assignment n Token)
    (hstatus : proveUniqueModel step constraints D₀ a = .proven)
    {sol : Assignment n Token} (hsat : Satisfies constraints sol)
    (hmem : ∀ c, sol c ∈ D₀ c) :
    sol = a ∧ Satisfies constraints a := by
  unfold proveUniqueModel at hstatus
  dsimp only at hstatus
  by_cases hcheck :
      (certifyBool (fixpointOf step D₀) a &&
        satisfiesBool constraints a) = true
  · rw [ite_eq_left hcheck] at hstatus
    rw [Bool.and_eq_true] at hcheck
    exact ⟨propagation_soundness hsound D₀ a
        ((certifyBool_iff _ _).mp hcheck.1) hsat hmem,
      (satisfiesBool_iff constraints a).mp hcheck.2⟩
  · rw [ite_eq_right hcheck] at hstatus
    by_cases hempty : emptyDomainBool (fixpointOf step D₀) = true
    · rw [ite_eq_left hempty] at hstatus
      exact absurd hstatus (by simp)
    · rw [ite_eq_right hempty] at hstatus
      exact absurd hstatus (by simp)

/-- Contradiction soundness: an emptied domain at the
    fixpoint of a sound step means no satisfying assignment
    was present in the initial domains. -/
theorem propagation_contradiction_sound
    {constraints : Constraints n Token}
    {step : Domain n Token → Domain n Token}
    (hsound : SoundStep constraints step)
    (D₀ : Domain n Token) {c : Fin n}
    (hempty : fixpointOf step D₀ c = [])
    {sol : Assignment n Token} (hsat : Satisfies constraints sol)
    (hmem : ∀ c, sol c ∈ D₀ c) : False := by
  have h := fixpointOf_preserves_solution hsound hsat D₀ hmem c
  rw [hempty] at h
  simp at h

/-- Full pipeline, structural mirror: one pass = fold over
    the compiled propagator list (any length), fixpoint =
    iterate passes; if every propagator meets its spec and
    the fixpoint certifies `a` which satisfies all
    constraints, `a` is the unique solution, and the
    fixpoint is stable under another pass. Any grid size. -/
theorem propagation_pipeline_unique
    {constraints : Constraints n Token}
    {steps : List (Domain n Token → Domain n Token)}
    (hspec : ∀ step ∈ steps, StepSpec constraints step)
    (D₀ : Domain n Token) (a : Assignment n Token)
    (hcert : Certified (fixpointOf (onePass steps) D₀) a)
    (ha : Satisfies constraints a)
    (hmem : ∀ (sol : Assignment n Token),
      Satisfies constraints sol → ∀ c, sol c ∈ D₀ c) :
    (∃ sol : Assignment n Token,
      Satisfies constraints sol ∧ sol = a ∧
      ∀ sol' : Assignment n Token,
        Satisfies constraints sol' → sol' = a) ∧
    onePass steps (fixpointOf (onePass steps) D₀) =
      fixpointOf (onePass steps) D₀ :=
  ⟨propagation_exactly_one
      (onePass_sound (fun s hs => (hspec s hs).1)) D₀ a hcert ha hmem,
   fixpointOf_stable
     (onePass_measureStrict (fun s hs => (hspec s hs).2.2)) D₀⟩

/-! ### Propagation refutations / boundaries -/

/-- REFUTATION: `stalled` does not imply uniqueness (or
    non-uniqueness). Identity step, no constraints, one cell
    with two tokens: checker stalls, two solutions exist.
    Incompleteness is safe precisely because stalled tasks
    are excluded from headline measurement. -/
theorem stalled_does_not_imply_unique :
    proveUniqueModel (fun D : Domain 1 Bool => D) []
        (fun _ => [true, false]) (fun _ => true) = .stalled ∧
    Satisfies ([] : Constraints 1 Bool) (fun _ => true) ∧
    Satisfies ([] : Constraints 1 Bool) (fun _ => false) ∧
    (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
  refine ⟨by decide, by simp [Satisfies], by simp [Satisfies], ?_⟩
  intro h
  have := congrFun h 0
  simp at this

/-- REFUTATION: singleton certification WITHOUT the
    reconstruction-satisfies check does not give existence:
    domains certify `false`, the only constraint demands
    `true`, no solution exists. `prove_unique`'s extra
    `check_rules` on the reconstruction is load-bearing for
    "exactly one", not decoration. -/
theorem certified_without_satisfies_no_existence :
    Certified (fun _ : Fin 1 => [false]) (fun _ => false) ∧
    ¬ Satisfies [fun a : Assignment 1 Bool => a 0] (fun _ => false) ∧
    ¬ ∃ sol : Assignment 1 Bool,
      Satisfies [fun a : Assignment 1 Bool => a 0] sol ∧
        ∀ c, sol c ∈ (fun _ : Fin 1 => [false]) c := by
  refine ⟨?_, ?_, ?_⟩
  · intro c t ht
    simp at ht
    exact ht
  · intro h
    have := h (fun a : Assignment 1 Bool => a 0) (by simp)
    simp at this
  · rintro ⟨sol, hsat, hmem⟩
    have h0 := hmem 0
    simp at h0
    have hcon := hsat (fun a : Assignment 1 Bool => a 0) (by simp)
    simp [h0] at hcon

/-- REFUTATION: an UNSOUND step can certify a wrong
    assignment while a different solution exists. Soundness
    of each Rust propagator is the load-bearing premise;
    this model assumes it, it does not prove it per rule
    kind. -/
theorem unsound_step_certifies_wrong :
    ∃ (step : Domain 1 Bool → Domain 1 Bool)
      (constraints : Constraints 1 Bool)
      (D₀ : Domain 1 Bool) (a sol : Assignment 1 Bool),
      ContractingStep step ∧
      ¬ SoundStep constraints step ∧
      Certified (fixpointOf step D₀) a ∧
      Satisfies constraints sol ∧
      (∀ c, sol c ∈ D₀ c) ∧
      sol ≠ a := by
  refine ⟨fun D c => (D c).filter (fun t => t == false), [fun a : Assignment 1 Bool => a 0],
    fun _ => [true, false], fun _ => false, fun _ => true,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D c t ht
    exact (List.mem_filter.mp ht).1
  · intro hsound
    have h := hsound (fun _ => [true, false]) (fun _ => true)
      (by intro f hf; simp at hf; rw [hf]) (by intro c; simp) 0
    simp at h
  · intro c t ht
    have hgen : ∀ (k : Nat) (D : Domain 1 Bool) (t : Bool),
        t ∈ iterateStep
            (fun D c => (D c).filter (fun t => t == false))
            (k + 1) D c → t = false := by
      intro k
      induction k with
      | zero =>
        intro D t ht
        have h2 := (List.mem_filter.mp ht).2
        simpa using h2
      | succ k ih =>
        intro D t ht
        exact ih _ t ht
    exact hgen _ _ t ht
  · intro f hf
    simp at hf
    rw [hf]
  · intro c
    simp
  · intro h
    have := congrFun h 0
    simp at this

/-- REFUTATION: contracting + sound alone do not terminate
    the fixpoint loop in the list-domain model — a step that
    duplicates every domain is contracting (membership) and
    sound for empty constraints, yet never stabilises.
    Rust masks cannot duplicate, which is exactly the
    measure-strict spec component. -/
theorem contracting_alone_may_not_terminate :
    ∃ (step : Domain 1 Bool → Domain 1 Bool) (D : Domain 1 Bool),
      ContractingStep step ∧
      SoundStep ([] : Constraints 1 Bool) step ∧
      ∀ k : Nat, step (iterateStep step k D) ≠ iterateStep step k D := by
  refine ⟨fun D c => D c ++ D c, fun _ => [true], ?_, ?_, ?_⟩
  · intro D c t ht
    rw [List.mem_append] at ht
    rcases ht with h | h <;> exact h
  · intro D sol _ hmem c
    simp [hmem c]
  · intro k hstable
    have hlen : ∀ k : Nat,
        (iterateStep (fun D c => D c ++ D c) k
          (fun _ : Fin 1 => [true]) 0).length = 2 ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterateStep_succ']
        show ((iterateStep (fun D c => D c ++ D c) k
            (fun _ : Fin 1 => [true]) 0) ++
          (iterateStep (fun D c => D c ++ D c) k
            (fun _ : Fin 1 => [true]) 0)).length = 2 ^ (k + 1)
        rw [List.length_append, ih, Nat.pow_succ]
        omega
    have hlenstable := congrArg
      (fun D : Domain 1 Bool => (D 0).length) hstable
    simp only [] at hlenstable
    have hdouble :
        ((fun D c => D c ++ D c)
          (iterateStep (fun D c => D c ++ D c) k
            (fun _ : Fin 1 => [true])) 0).length =
        2 * 2 ^ k := by
      show ((iterateStep (fun D c => D c ++ D c) k
          (fun _ : Fin 1 => [true]) 0) ++
        (iterateStep (fun D c => D c ++ D c) k
          (fun _ : Fin 1 => [true]) 0)).length = 2 * 2 ^ k
      rw [List.length_append, hlen k]
      omega
    rw [hdouble, hlen k] at hlenstable
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    omega

end Propagation

/-! ## Answer parsing (verify.rs `parse_answer_lines` /
    `parse_symbol_lines`), modelled with stated boundaries

    MODELLED, step for step at the token/cell level:
    * word format: per-cell classification outcome (empty,
      malformed, `colour=symbol`), colour-membership rejection,
      alphabet rejection (constrained) / valid-token rejection
      (unconstrained), the final `Block::try_new` valid-token
      check on BOTH fields (a degenerate task vocabulary is a
      form issue, never a panic, never a block), line-count and
      per-line cell-count issues, missing lines/cells read as
      empty, cells/lines beyond the task shape counted in the
      count issues and not parsed, best-effort grid of exactly
      `height × width` whatever the input.
    * symbol format: 2-char pairs, `..` empty, the 8-entry
      colour-letter table (`COLOR_CODES_FALLBACK`), unknown
      letter / colour-not-in-task / symbol rejection in the
      Rust order, unconstrained `.` symbol rejection, the
      `try_new` check, exact `2*width` char-count issue with
      the trailing-period variant distinguished, first
      `width` pairs parsed best-effort, missing lines empty.

    BOUNDARIES (idealisation, stated not hidden):
    * String mechanics are NOT modelled: `py_splitlines`,
      splitting a line on `,`, trimming each cell, splitting a
      cell at the first `=`, the empty-line-is-zero-cells
      special case, and Unicode char segmentation enter only
      through their outcome — a word row is a list of already
      classified `WordTok`s (so `""` and `"."` after trim are
      both `.empty`, a token with no `=` is `.malformed`, a
      token `c=s` is `.pair c s` with `c`/`s` exactly the
      `split_once('=')` halves, extra `=`s included in `s`),
      and a symbol row is a list of `Char`s. A bug in the
      string mechanics themselves is outside this model; the
      Rust correspondence tests exercise the real strings.
    * `is_valid_token` is an abstract predicate parameter
      (`valid` / `validChar`), not its forbidden-character
      definition. Theorems are conditional on it exactly
      where Rust consults it.
    * Issue VALUES are kinds only: Rust's message text and
      `(y, x)` positions are not modelled; presence, kind and
      count per rejected cell (exactly one) are.
    * `formatSymbolGrid` is total with a `'?'` sentinel for a
      colour with no table code, where Rust
      `try_format_drawing_symbol` returns `Err`; the sentinel
      is then rejected by the parser as an unknown letter
      (refutation below), so no silent round-trip is claimed.
    * The model is total at width/height 0; Rust
      `Drawing::new` panics there (caller contract: positive
      task dimensions). Correspondence claims are for
      positive dimensions.
    * Model ≠ code, as everywhere in this file: no extraction
      or refinement proof; correspondence is by construction
      plus the Rust tests mirroring these theorems. -/

section AnswerParsing

/-- Form-issue kinds the two parsers can emit (message text and
    positions not modelled; see boundary above). -/
inductive ParseIssue where
  | lineCount
  | cellCount
  | charCount
  | trailingPeriod
  | malformedCell
  | colourNotAllowed
  | symbolNotAllowed
  | invalidBlock
  | unknownColourLetter
  deriving DecidableEq, Repr

/-- A word-format cell after the (unmodelled) string mechanics:
    trimmed `""`/`"."` is `.empty`, a token with no `=` is
    `.malformed`, `colour=symbol` is `.pair`. -/
inductive WordTok where
  | empty
  | malformed
  | pair (colour symbol : String)
  deriving DecidableEq, Repr

/-- Symbol acceptance in word format, mirroring the Rust branch:
    constrained = alphabet membership, unconstrained = valid
    token. -/
def wordSymbolOk (alphabet : Option (List String)) (valid : String → Bool)
    (symbol : String) : Prop :=
  match alphabet with
  | some a => symbol ∈ a
  | none => valid symbol = true

instance (alphabet : Option (List String)) (valid : String → Bool)
    (symbol : String) : Decidable (wordSymbolOk alphabet valid symbol) := by
  unfold wordSymbolOk
  cases alphabet <;> infer_instance

/-- One word-format cell, Rust order: empty, malformed, colour
    membership, symbol acceptance, `Block::try_new` valid-token
    check on both fields. Exactly one issue per rejection. -/
def parseWordCell (colours : List String)
    (alphabet : Option (List String)) (valid : String → Bool) :
    WordTok → Option (String × String) × List ParseIssue
  | .empty => (none, [])
  | .malformed => (none, [.malformedCell])
  | .pair colour symbol =>
    if colour ∉ colours then (none, [.colourNotAllowed])
    else if ¬ wordSymbolOk alphabet valid symbol then
      (none, [.symbolNotAllowed])
    else if valid colour && valid symbol then
      (some (colour, symbol), [])
    else (none, [.invalidBlock])

/-- One word-format row: cell-count issue iff the row does not
    have exactly `width` cells; first `width` cells parsed,
    missing cells empty, extra cells not parsed. -/
def parseWordRow (colours : List String)
    (alphabet : Option (List String)) (valid : String → Bool)
    (width : Nat) (cells : List WordTok) :
    List (Option (String × String)) × List ParseIssue :=
  let taken := (cells ++ List.replicate width WordTok.empty).take width
  (taken.map fun t => (parseWordCell colours alphabet valid t).1,
   (if cells.length = width then [] else [.cellCount]) ++
     taken.flatMap fun t => (parseWordCell colours alphabet valid t).2)

/-- `parse_answer_lines` at the token level: line-count issue
    iff not exactly `height` rows; first `height` rows parsed,
    missing rows empty (hence cell-count issues at positive
    width, as in Rust), extra rows not parsed. -/
def parseWordLines (colours : List String)
    (alphabet : Option (List String)) (valid : String → Bool)
    (width height : Nat) (rows : List (List WordTok)) :
    List (List (Option (String × String))) × List ParseIssue :=
  let taken := (rows ++ List.replicate height []).take height
  (taken.map fun r => (parseWordRow colours alphabet valid width r).1,
   (if rows.length = height then [] else [.lineCount]) ++
     taken.flatMap fun r => (parseWordRow colours alphabet valid width r).2)

/-- Canonical word format of a grid (`format_drawing` /
    `rows_as_text` at the token level: empty is `.empty`,
    standing for `"."`). -/
def formatWordCell : Option (String × String) → WordTok
  | none => .empty
  | some (colour, symbol) => .pair colour symbol

def formatWordGrid (grid : List (List (Option (String × String)))) :
    List (List WordTok) :=
  grid.map (List.map formatWordCell)

/-- The symbol-format colour-letter table, letter → colour
    (`COLOR_CODES_FALLBACK`, first match; letters distinct). -/
def colourOfLetter : Char → Option String
  | 'R' => some "red"
  | 'B' => some "blue"
  | 'G' => some "green"
  | 'Y' => some "yellow"
  | 'O' => some "orange"
  | 'P' => some "purple"
  | 'X' => some "black"
  | 'W' => some "white"
  | _ => none

/-- The same table, colour → letter. -/
def letterOfColour : String → Option Char
  | "red" => some 'R'
  | "blue" => some 'B'
  | "green" => some 'G'
  | "yellow" => some 'Y'
  | "orange" => some 'O'
  | "purple" => some 'P'
  | "black" => some 'X'
  | "white" => some 'W'
  | _ => none

/-- Colours that have a symbol-format code. -/
def tableColours : List String :=
  ["red", "blue", "green", "yellow", "orange", "purple", "black", "white"]

/-- Symbol acceptance in symbol format: constrained = alphabet
    membership (`.` allowed if listed, as in Rust),
    unconstrained = not `.` and a valid token character. -/
def symbolSymbolOk (symbols : Option (List Char))
    (validChar : Char → Bool) (symbol : Char) : Prop :=
  match symbols with
  | some a => symbol ∈ a
  | none => symbol ≠ '.' ∧ validChar symbol = true

instance (symbols : Option (List Char)) (validChar : Char → Bool)
    (symbol : Char) : Decidable (symbolSymbolOk symbols validChar symbol) := by
  unfold symbolSymbolOk
  cases symbols <;> infer_instance

/-- One symbol-format pair, Rust order: `..` empty, unknown
    letter, colour not in task colours, symbol acceptance,
    `Block::try_new` check (the table colour is always a valid
    token, so only the symbol side can fail it). -/
def parseSymbolPair (colours : List String)
    (symbols : Option (List Char)) (validChar : Char → Bool)
    (pair : Char × Char) :
    Option (String × Char) × List ParseIssue :=
  if pair = ('.', '.') then (none, [])
  else match colourOfLetter pair.1 with
    | none => (none, [.unknownColourLetter])
    | some colour =>
      if colour ∉ colours then (none, [.colourNotAllowed])
      else if ¬ symbolSymbolOk symbols validChar pair.2 then
        (none, [.symbolNotAllowed])
      else if validChar pair.2 then (some (colour, pair.2), [])
      else (none, [.invalidBlock])

/-- Split a char row into consecutive pairs; a trailing odd
    char is dropped from parsing (counted in the char-count
    issue), exactly Rust's `x < chars.len() / 2`. -/
def pairsOf : List Char → List (Char × Char)
  | a :: b :: rest => (a, b) :: pairsOf rest
  | _ => []

/-- One symbol-format row: char-count issue iff not exactly
    `2*width` chars (trailing-period variant distinguished, as
    in Rust); first `width` pairs parsed best-effort, missing
    cells empty. -/
def parseSymbolRow (colours : List String)
    (symbols : Option (List Char)) (validChar : Char → Bool)
    (width : Nat) (chars : List Char) :
    List (Option (String × Char)) × List ParseIssue :=
  let taken := (pairsOf chars).take width
  ((taken.map fun p => (parseSymbolPair colours symbols validChar p).1) ++
     List.replicate (width - taken.length) none,
   (if chars.length = 2 * width then []
    else if chars.length = 2 * width + 1 ∧ chars.getLast? = some '.' then
      [.trailingPeriod]
    else [.charCount]) ++
     taken.flatMap fun p => (parseSymbolPair colours symbols validChar p).2)

/-- `parse_symbol_lines` at the char level. -/
def parseSymbolLines (colours : List String)
    (symbols : Option (List Char)) (validChar : Char → Bool)
    (width height : Nat) (rows : List (List Char)) :
    List (List (Option (String × Char))) × List ParseIssue :=
  let taken := (rows ++ List.replicate height []).take height
  (taken.map fun r => (parseSymbolRow colours symbols validChar width r).1,
   (if rows.length = height then [] else [.lineCount]) ++
     taken.flatMap fun r => (parseSymbolRow colours symbols validChar width r).2)

/-- Symbol format of one cell; `'?'` sentinel for a colour with
    no table code (Rust returns `Err`; see boundary). -/
def symbolCellChars : Option (String × Char) → List Char
  | none => ['.', '.']
  | some (colour, symbol) => [(letterOfColour colour).getD '?', symbol]

def formatSymbolGrid (grid : List (List (Option (String × Char)))) :
    List (List Char) :=
  grid.map fun row => row.flatMap symbolCellChars

/-! ### Generic list helpers (any length) -/

theorem flatMap_eq_nil_forall {α β : Type} {f : α → List β}
    {l : List α} (h : l.flatMap f = []) :
    ∀ x ∈ l, f x = [] := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    cases hx with
    | head => exact h.1
    | tail _ hx => exact ih h.2 x hx

theorem flatMap_ne_nil_of_mem {α β : Type} {f : α → List β}
    {l : List α} {x : α} (hx : x ∈ l) (hf : f x ≠ []) :
    l.flatMap f ≠ [] := by
  intro h
  exact hf (flatMap_eq_nil_forall h x hx)

theorem flatMap_eq_nil_of_forall {α β : Type} {f : α → List β}
    {l : List α} (h : ∀ x ∈ l, f x = []) :
    l.flatMap f = [] := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.flatMap_cons, h y (by simp), List.nil_append]
    exact ih (fun x hx => h x (List.mem_cons_of_mem y hx))

theorem map_eq_self_of_forall {α : Type} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, h y (by simp),
      ih (fun x hx => h x (List.mem_cons_of_mem y hx))]

theorem take_pad_length {α : Type} (l : List α) (n : Nat) (a : α) :
    ((l ++ List.replicate n a).take n).length = n := by
  simp [List.length_take, List.length_append]

theorem take_pad_of_length {α : Type} {l : List α} {n : Nat} (a : α)
    (h : l.length = n) : (l ++ List.replicate n a).take n = l := by
  rw [List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

theorem mem_take_pad {α : Type} {l : List α} {n : Nat} {a x : α}
    (hx : x ∈ (l ++ List.replicate n a).take n) :
    x ∈ l ∨ x = a := by
  have h := List.mem_of_mem_take hx
  rw [List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_replicate.mp h).2

/-! ### Word cells: acceptance is exactly in-vocabulary -/

theorem parseWordCell_empty (colours : List String)
    (alphabet : Option (List String)) (valid : String → Bool) :
    parseWordCell colours alphabet valid .empty = (none, []) := rfl

theorem parseWordCell_malformed (colours : List String)
    (alphabet : Option (List String)) (valid : String → Bool) :
    parseWordCell colours alphabet valid .malformed =
      (none, [.malformedCell]) := rfl

theorem parseWordCell_colour_not_allowed {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {colour symbol : String} (h : colour ∉ colours) :
    parseWordCell colours alphabet valid (.pair colour symbol) =
      (none, [.colourNotAllowed]) := by
  simp [parseWordCell, h]

theorem parseWordCell_symbol_not_allowed {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {colour symbol : String} (hc : colour ∈ colours)
    (hs : ¬ wordSymbolOk alphabet valid symbol) :
    parseWordCell colours alphabet valid (.pair colour symbol) =
      (none, [.symbolNotAllowed]) := by
  simp [parseWordCell, hc, hs]

theorem parseWordCell_invalid_block {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {colour symbol : String} (hc : colour ∈ colours)
    (hs : wordSymbolOk alphabet valid symbol)
    (hv : ¬ (valid colour = true ∧ valid symbol = true)) :
    parseWordCell colours alphabet valid (.pair colour symbol) =
      (none, [.invalidBlock]) := by
  simp [parseWordCell, hc, hs, hv]

theorem parseWordCell_accepted {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {colour symbol : String} (hc : colour ∈ colours)
    (hs : wordSymbolOk alphabet valid symbol)
    (hvc : valid colour = true) (hvs : valid symbol = true) :
    parseWordCell colours alphabet valid (.pair colour symbol) =
      (some (colour, symbol), []) := by
  simp [parseWordCell, hc, hs, hvc, hvs]

/-- (a) word: a cell accepted as a block was an in-vocabulary
    `pair` — colour in task colours, symbol accepted
    (alphabet member constrained / valid token unconstrained),
    both valid tokens. The parser never silently accepts
    out-of-vocabulary content. -/
theorem parseWordCell_block_in_vocab {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {tok : WordTok} {colour symbol : String}
    (h : (parseWordCell colours alphabet valid tok).1 =
      some (colour, symbol)) :
    tok = .pair colour symbol ∧ colour ∈ colours ∧
      wordSymbolOk alphabet valid symbol ∧
      valid colour = true ∧ valid symbol = true := by
  cases tok with
  | empty => simp [parseWordCell] at h
  | malformed => simp [parseWordCell] at h
  | pair c s =>
    by_cases hc : c ∈ colours
    · by_cases hs : wordSymbolOk alphabet valid s
      · by_cases hv : valid c = true ∧ valid s = true
        · rw [parseWordCell_accepted hc hs hv.1 hv.2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, hc, hs, hv.1, hv.2⟩
        · rw [parseWordCell_invalid_block hc hs hv] at h
          simp at h
      · rw [parseWordCell_symbol_not_allowed hc hs] at h
        simp at h
    · rw [parseWordCell_colour_not_allowed hc] at h
      simp at h

theorem parseWordCell_block_no_issue {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {tok : WordTok} {block : String × String}
    (h : (parseWordCell colours alphabet valid tok).1 = some block) :
    (parseWordCell colours alphabet valid tok).2 = [] := by
  obtain ⟨colour, symbol⟩ := block
  obtain ⟨rfl, hc, hs, hvc, hvs⟩ := parseWordCell_block_in_vocab h
  rw [parseWordCell_accepted hc hs hvc hvs]

/-! ### Symbol pairs: acceptance is exactly in-vocabulary -/

theorem parseSymbolPair_dotdot (colours : List String)
    (symbols : Option (List Char)) (validChar : Char → Bool) :
    parseSymbolPair colours symbols validChar ('.', '.') =
      (none, []) := rfl

theorem parseSymbolPair_unknown_letter {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {letter symbol : Char} (hpair : (letter, symbol) ≠ ('.', '.'))
    (h : colourOfLetter letter = none) :
    parseSymbolPair colours symbols validChar (letter, symbol) =
      (none, [.unknownColourLetter]) := by
  simp [parseSymbolPair, hpair, h]

theorem parseSymbolPair_colour_not_allowed {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {letter symbol : Char} {colour : String}
    (hpair : (letter, symbol) ≠ ('.', '.'))
    (hletter : colourOfLetter letter = some colour)
    (hc : colour ∉ colours) :
    parseSymbolPair colours symbols validChar (letter, symbol) =
      (none, [.colourNotAllowed]) := by
  simp [parseSymbolPair, hpair, hletter, hc]

theorem parseSymbolPair_symbol_not_allowed {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {letter symbol : Char} {colour : String}
    (hpair : (letter, symbol) ≠ ('.', '.'))
    (hletter : colourOfLetter letter = some colour)
    (hc : colour ∈ colours)
    (hs : ¬ symbolSymbolOk symbols validChar symbol) :
    parseSymbolPair colours symbols validChar (letter, symbol) =
      (none, [.symbolNotAllowed]) := by
  simp [parseSymbolPair, hpair, hletter, hc, hs]

theorem parseSymbolPair_invalid_block {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {letter symbol : Char} {colour : String}
    (hpair : (letter, symbol) ≠ ('.', '.'))
    (hletter : colourOfLetter letter = some colour)
    (hc : colour ∈ colours)
    (hs : symbolSymbolOk symbols validChar symbol)
    (hv : validChar symbol = false) :
    parseSymbolPair colours symbols validChar (letter, symbol) =
      (none, [.invalidBlock]) := by
  simp [parseSymbolPair, hpair, hletter, hc, hs, hv]

theorem parseSymbolPair_accepted {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {letter symbol : Char} {colour : String}
    (hletter : colourOfLetter letter = some colour)
    (hc : colour ∈ colours)
    (hs : symbolSymbolOk symbols validChar symbol)
    (hv : validChar symbol = true) :
    parseSymbolPair colours symbols validChar (letter, symbol) =
      (some (colour, symbol), []) := by
  have hpair : (letter, symbol) ≠ ('.', '.') := by
    intro h
    have : letter = '.' := congrArg Prod.fst h
    rw [this] at hletter
    simp [colourOfLetter] at hletter
  simp [parseSymbolPair, hpair, hletter, hc, hs, hv]

/-- (a) symbol: a pair accepted as a block has a table letter
    whose colour is in the task colours, an accepted symbol
    (alphabet member constrained / non-`.` valid token
    unconstrained), and passes `try_new`. -/
theorem parseSymbolPair_block_in_vocab {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {pair : Char × Char} {colour : String} {symbol : Char}
    (h : (parseSymbolPair colours symbols validChar pair).1 =
      some (colour, symbol)) :
    (∃ letter, pair = (letter, symbol) ∧
      colourOfLetter letter = some colour) ∧
      colour ∈ colours ∧ symbolSymbolOk symbols validChar symbol ∧
      validChar symbol = true := by
  obtain ⟨letter, sym⟩ := pair
  by_cases hpair : (letter, sym) = ('.', '.')
  · simp [parseSymbolPair, hpair] at h
  · cases hletter : colourOfLetter letter with
    | none =>
      rw [parseSymbolPair_unknown_letter hpair hletter] at h
      simp at h
    | some c =>
      by_cases hc : c ∈ colours
      · by_cases hs : symbolSymbolOk symbols validChar sym
        · by_cases hv : validChar sym = true
          · rw [parseSymbolPair_accepted hletter hc hs hv] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨⟨letter, rfl, hletter⟩, hc, hs, hv⟩
          · have hvf : validChar sym = false := by
              cases hvc : validChar sym with
              | true => exact absurd hvc hv
              | false => rfl
            rw [parseSymbolPair_invalid_block hpair hletter hc hs hvf] at h
            simp at h
        · rw [parseSymbolPair_symbol_not_allowed hpair hletter hc hs] at h
          simp at h
      · rw [parseSymbolPair_colour_not_allowed hpair hletter hc] at h
        simp at h

theorem colourOfLetter_letterOfColour {colour : String}
    (h : colour ∈ tableColours) :
    ∃ letter, letterOfColour colour = some letter ∧
      colourOfLetter letter = some colour := by
  simp only [tableColours, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, rfl⟩

/-! ### Shape totality (f): grid is exactly height × width -/

theorem parseWordRow_length (colours : List String)
    (alphabet : Option (List String)) (valid : String → Bool)
    (width : Nat) (cells : List WordTok) :
    (parseWordRow colours alphabet valid width cells).1.length = width := by
  simp [parseWordRow]

theorem parseWordLines_shape (colours : List String)
    (alphabet : Option (List String)) (valid : String → Bool)
    (width height : Nat) (rows : List (List WordTok)) :
    (parseWordLines colours alphabet valid width height rows).1.length =
      height ∧
    ∀ row ∈ (parseWordLines colours alphabet valid width height rows).1,
      row.length = width := by
  constructor
  · simp [parseWordLines]
  · intro row hrow
    simp only [parseWordLines, List.mem_map] at hrow
    obtain ⟨r, -, rfl⟩ := hrow
    exact parseWordRow_length colours alphabet valid width r

theorem parseSymbolRow_length (colours : List String)
    (symbols : Option (List Char)) (validChar : Char → Bool)
    (width : Nat) (chars : List Char) :
    (parseSymbolRow colours symbols validChar width chars).1.length =
      width := by
  simp only [parseSymbolRow, List.length_append, List.length_map,
    List.length_replicate]
  have hle : ((pairsOf chars).take width).length ≤ width := by
    rw [List.length_take]
    exact Nat.min_le_left _ _
  omega

theorem parseSymbolLines_shape (colours : List String)
    (symbols : Option (List Char)) (validChar : Char → Bool)
    (width height : Nat) (rows : List (List Char)) :
    (parseSymbolLines colours symbols validChar width height rows).1.length =
      height ∧
    ∀ row ∈ (parseSymbolLines colours symbols validChar width height rows).1,
      row.length = width := by
  constructor
  · simp [parseSymbolLines]
  · intro row hrow
    simp only [parseSymbolLines, List.mem_map] at hrow
    obtain ⟨r, -, rfl⟩ := hrow
    exact parseSymbolRow_length colours symbols validChar width r

/-! ### Issue-free means shape-exact (d), and wrong counts issue -/

theorem parseWordRow_issue_free_length {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width : Nat} {cells : List WordTok}
    (h : (parseWordRow colours alphabet valid width cells).2 = []) :
    cells.length = width := by
  by_cases hne : cells.length = width
  · exact hne
  · simp [parseWordRow, hne] at h

theorem parseSymbolRow_issue_free_length {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width : Nat} {chars : List Char}
    (h : (parseSymbolRow colours symbols validChar width chars).2 = []) :
    chars.length = 2 * width := by
  by_cases hne : chars.length = 2 * width
  · exact hne
  · simp only [parseSymbolRow, List.append_eq_nil_iff] at h
    by_cases htrail : chars.length = 2 * width + 1 ∧
        chars.getLast? = some '.'
    · simp [htrail] at h
    · simp [hne, htrail] at h

theorem parseWordLines_issue_free_shape {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width height : Nat} {rows : List (List WordTok)}
    (h : (parseWordLines colours alphabet valid width height rows).2 = []) :
    rows.length = height ∧ ∀ row ∈ rows, row.length = width := by
  simp only [parseWordLines, List.append_eq_nil_iff] at h
  obtain ⟨hcount, hrows⟩ := h
  have hlen : rows.length = height := by
    by_cases hne : rows.length = height
    · exact hne
    · simp [hne] at hcount
  refine ⟨hlen, fun row hrow => ?_⟩
  have htaken : row ∈ (rows ++ List.replicate height []).take height := by
    rw [take_pad_of_length _ hlen]
    exact hrow
  exact parseWordRow_issue_free_length
    (flatMap_eq_nil_forall hrows row htaken)

theorem parseSymbolLines_issue_free_shape {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width height : Nat} {rows : List (List Char)}
    (h : (parseSymbolLines colours symbols validChar width height rows).2 =
      []) :
    rows.length = height ∧ ∀ row ∈ rows, row.length = 2 * width := by
  simp only [parseSymbolLines, List.append_eq_nil_iff] at h
  obtain ⟨hcount, hrows⟩ := h
  have hlen : rows.length = height := by
    by_cases hne : rows.length = height
    · exact hne
    · simp [hne] at hcount
  refine ⟨hlen, fun row hrow => ?_⟩
  have htaken : row ∈ (rows ++ List.replicate height []).take height := by
    rw [take_pad_of_length _ hlen]
    exact hrow
  exact parseSymbolRow_issue_free_length
    (flatMap_eq_nil_forall hrows row htaken)

theorem parseWordLines_wrong_line_count_issues {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width height : Nat} {rows : List (List WordTok)}
    (h : rows.length ≠ height) :
    (parseWordLines colours alphabet valid width height rows).2 ≠ [] := by
  simp [parseWordLines, h]

theorem parseSymbolLines_wrong_line_count_issues {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width height : Nat} {rows : List (List Char)}
    (h : rows.length ≠ height) :
    (parseSymbolLines colours symbols validChar width height rows).2 ≠ [] := by
  simp [parseSymbolLines, h]

theorem parseWordRow_wrong_cell_count_issues {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width : Nat} {cells : List WordTok}
    (h : cells.length ≠ width) :
    (parseWordRow colours alphabet valid width cells).2 ≠ [] := by
  simp [parseWordRow, h]

theorem parseSymbolRow_wrong_char_count_issues {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width : Nat} {chars : List Char}
    (h : chars.length ≠ 2 * width) :
    (parseSymbolRow colours symbols validChar width chars).2 ≠ [] := by
  intro hnil
  simp only [parseSymbolRow, List.append_eq_nil_iff] at hnil
  by_cases htrail : chars.length = 2 * width + 1 ∧
      chars.getLast? = some '.'
  · simp [htrail] at hnil
  · simp [h, htrail] at hnil

/-! ### Blocks in the parsed grid are in-vocabulary (a, top level) -/

theorem parseWordLines_block_in_vocab {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width height : Nat} {rows : List (List WordTok)}
    {row : List (Option (String × String))}
    (hrow : row ∈
      (parseWordLines colours alphabet valid width height rows).1)
    {cell : Option (String × String)} (hcell : cell ∈ row)
    {colour symbol : String} (hblock : cell = some (colour, symbol)) :
    colour ∈ colours ∧ wordSymbolOk alphabet valid symbol ∧
      valid colour = true ∧ valid symbol = true := by
  simp only [parseWordLines, List.mem_map] at hrow
  obtain ⟨r, -, rfl⟩ := hrow
  simp only [parseWordRow, List.mem_map] at hcell
  obtain ⟨tok, -, htok⟩ := hcell
  rw [hblock] at htok
  obtain ⟨-, hc, hs, hvc, hvs⟩ := parseWordCell_block_in_vocab htok
  exact ⟨hc, hs, hvc, hvs⟩

theorem parseSymbolLines_block_in_vocab {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width height : Nat} {rows : List (List Char)}
    {row : List (Option (String × Char))}
    (hrow : row ∈
      (parseSymbolLines colours symbols validChar width height rows).1)
    {cell : Option (String × Char)} (hcell : cell ∈ row)
    {colour : String} {symbol : Char}
    (hblock : cell = some (colour, symbol)) :
    colour ∈ colours ∧ symbolSymbolOk symbols validChar symbol ∧
      validChar symbol = true := by
  simp only [parseSymbolLines, List.mem_map] at hrow
  obtain ⟨r, -, rfl⟩ := hrow
  simp only [parseSymbolRow, List.mem_append, List.mem_map,
    List.mem_replicate] at hcell
  rcases hcell with ⟨pair, -, hpair⟩ | ⟨-, hnone⟩
  · rw [hblock] at hpair
    obtain ⟨-, hc, hs, hv⟩ := parseSymbolPair_block_in_vocab hpair
    exact ⟨hc, hs, hv⟩
  · rw [hblock] at hnone
    simp at hnone

/-! ### Format → parse round trip (e) -/

theorem parseWordRow_format_roundtrip {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width : Nat} {row : List (Option (String × String))}
    (hlen : row.length = width)
    (hok : ∀ cell ∈ row, ∀ colour symbol, cell = some (colour, symbol) →
      colour ∈ colours ∧ wordSymbolOk alphabet valid symbol ∧
        valid colour = true ∧ valid symbol = true) :
    parseWordRow colours alphabet valid width
        (row.map formatWordCell) = (row, []) := by
  have hcellEq : ∀ cell ∈ row,
      parseWordCell colours alphabet valid (formatWordCell cell) =
        (cell, []) := by
    intro cell hcell
    cases cell with
    | none => rfl
    | some block =>
      obtain ⟨colour, symbol⟩ := block
      obtain ⟨hc, hs, hvc, hvs⟩ := hok _ hcell colour symbol rfl
      exact parseWordCell_accepted hc hs hvc hvs
  have hmaplen : (row.map formatWordCell).length = width := by
    simp [hlen]
  unfold parseWordRow
  rw [take_pad_of_length _ hmaplen]
  simp only [hmaplen, ↓reduceIte, List.nil_append]
  refine Prod.ext ?_ ?_
  · rw [List.map_map]
    exact map_eq_self_of_forall (fun cell hcell => by
      simp only [Function.comp_apply]
      rw [hcellEq cell hcell])
  · rw [List.flatMap_map]
    exact flatMap_eq_nil_of_forall (fun cell hcellmem => by
      show (parseWordCell colours alphabet valid
        (formatWordCell cell)).2 = []
      rw [hcellEq cell hcellmem])

theorem parseWordLines_format_roundtrip {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width height : Nat}
    {grid : List (List (Option (String × String)))}
    (hheight : grid.length = height)
    (hwidth : ∀ row ∈ grid, row.length = width)
    (hok : ∀ row ∈ grid, ∀ cell ∈ row, ∀ colour symbol,
      cell = some (colour, symbol) →
      colour ∈ colours ∧ wordSymbolOk alphabet valid symbol ∧
        valid colour = true ∧ valid symbol = true) :
    parseWordLines colours alphabet valid width height
        (formatWordGrid grid) = (grid, []) := by
  have hrowEq : ∀ row ∈ grid,
      parseWordRow colours alphabet valid width
          (row.map formatWordCell) = (row, []) :=
    fun row hrow => parseWordRow_format_roundtrip (hwidth row hrow)
      (hok row hrow)
  have hfmtlen : (grid.map (List.map formatWordCell)).length = height := by
    simp [hheight]
  unfold parseWordLines formatWordGrid
  rw [take_pad_of_length _ hfmtlen]
  simp only [hfmtlen, ↓reduceIte, List.nil_append]
  refine Prod.ext ?_ ?_
  · rw [List.map_map]
    exact map_eq_self_of_forall (fun row hrow => by
      simp only [Function.comp_apply]
      rw [hrowEq row hrow])
  · rw [List.flatMap_map]
    exact flatMap_eq_nil_of_forall (fun row hrowmem => by
      show (parseWordRow colours alphabet valid width
        (row.map formatWordCell)).2 = []
      rw [hrowEq row hrowmem])

theorem symbolCellChars_length (cell : Option (String × Char)) :
    (symbolCellChars cell).length = 2 := by
  cases cell with
  | none => rfl
  | some block => obtain ⟨colour, symbol⟩ := block; rfl

theorem formatSymbolRow_length (row : List (Option (String × Char))) :
    (row.flatMap symbolCellChars).length = 2 * row.length := by
  induction row with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      symbolCellChars_length, ih]
    omega

theorem pairsOf_formatSymbolRow (row : List (Option (String × Char))) :
    pairsOf (row.flatMap symbolCellChars) =
      row.map fun cell => match cell with
        | none => ('.', '.')
        | some (colour, symbol) =>
          ((letterOfColour colour).getD '?', symbol) := by
  induction row with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | none =>
      simp only [List.flatMap_cons, List.map_cons]
      show ('.', '.') :: pairsOf (ys.flatMap symbolCellChars) = _
      rw [ih]
    | some block =>
      obtain ⟨colour, symbol⟩ := block
      simp only [List.flatMap_cons, List.map_cons]
      show ((letterOfColour colour).getD '?', symbol) ::
          pairsOf (ys.flatMap symbolCellChars) = _
      rw [ih]

theorem parseSymbolRow_format_roundtrip {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width : Nat} {row : List (Option (String × Char))}
    (hlen : row.length = width)
    (hok : ∀ cell ∈ row, ∀ colour symbol, cell = some (colour, symbol) →
      colour ∈ tableColours ∧ colour ∈ colours ∧
        symbolSymbolOk symbols validChar symbol ∧
        validChar symbol = true) :
    parseSymbolRow colours symbols validChar width
        (row.flatMap symbolCellChars) = (row, []) := by
  have hpairEq : ∀ cell ∈ row,
      parseSymbolPair colours symbols validChar
          (match cell with
           | none => ('.', '.')
           | some (colour, symbol) =>
             ((letterOfColour colour).getD '?', symbol)) = (cell, []) := by
    intro cell hcell
    cases cell with
    | none => rfl
    | some block =>
      obtain ⟨colour, symbol⟩ := block
      obtain ⟨htable, hc, hs, hv⟩ := hok _ hcell colour symbol rfl
      obtain ⟨letter, hletter, hcolour⟩ :=
        colourOfLetter_letterOfColour htable
      simp only [hletter, Option.getD_some]
      exact parseSymbolPair_accepted hcolour hc hs hv
  have hcharslen : (row.flatMap symbolCellChars).length = 2 * width := by
    rw [formatSymbolRow_length, hlen]
  have hpairslen :
      (pairsOf (row.flatMap symbolCellChars)).length = width := by
    rw [pairsOf_formatSymbolRow]
    simp [hlen]
  unfold parseSymbolRow
  rw [pairsOf_formatSymbolRow, List.take_of_length_le (by simp [hlen]),
    hcharslen]
  simp only [↓reduceIte, List.nil_append, List.length_map, hlen,
    Nat.sub_self, List.replicate_zero, List.append_nil]
  refine Prod.ext ?_ ?_
  · rw [List.map_map]
    exact map_eq_self_of_forall (fun cell hcell => by
      simp only [Function.comp_apply]
      rw [hpairEq cell hcell])
  · rw [List.flatMap_map]
    exact flatMap_eq_nil_of_forall (fun cell hcellmem =>
      congrArg Prod.snd (hpairEq cell hcellmem))

theorem parseSymbolLines_format_roundtrip {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width height : Nat}
    {grid : List (List (Option (String × Char)))}
    (hheight : grid.length = height)
    (hwidth : ∀ row ∈ grid, row.length = width)
    (hok : ∀ row ∈ grid, ∀ cell ∈ row, ∀ colour symbol,
      cell = some (colour, symbol) →
      colour ∈ tableColours ∧ colour ∈ colours ∧
        symbolSymbolOk symbols validChar symbol ∧
        validChar symbol = true) :
    parseSymbolLines colours symbols validChar width height
        (formatSymbolGrid grid) = (grid, []) := by
  have hrowEq : ∀ row ∈ grid,
      parseSymbolRow colours symbols validChar width
          (row.flatMap symbolCellChars) = (row, []) :=
    fun row hrow => parseSymbolRow_format_roundtrip (hwidth row hrow)
      (hok row hrow)
  have hfmtlen :
      (grid.map fun row => row.flatMap symbolCellChars).length = height := by
    simp [hheight]
  unfold parseSymbolLines formatSymbolGrid
  rw [take_pad_of_length _ hfmtlen]
  simp only [hfmtlen, ↓reduceIte, List.nil_append]
  refine Prod.ext ?_ ?_
  · rw [List.map_map]
    exact map_eq_self_of_forall (fun row hrow => by
      simp only [Function.comp_apply]
      rw [hrowEq row hrow])
  · rw [List.flatMap_map]
    exact flatMap_eq_nil_of_forall (fun row hrowmem => by
      show (parseSymbolRow colours symbols validChar width
        (row.flatMap symbolCellChars)).2 = []
      rw [hrowEq row hrowmem])


theorem mem_take_pad_of_mem_take {α : Type} {l : List α} {n m : Nat}
    {a x : α} (hx : x ∈ l.take n) (hm : n ≤ m) :
    x ∈ (l ++ List.replicate m a).take n := by
  induction l generalizing n m with
  | nil => simp at hx
  | cons y ys ih =>
    cases n with
    | zero => simp at hx
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [List.take_succ_cons, List.cons_append] at hx ⊢
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hx =>
          exact List.mem_cons_of_mem y (ih hx (by omega))

/-- (b, row level) a rejected cell inside the width makes the
    whole row's issue list non-empty, whatever the counts. -/
theorem parseWordRow_bad_cell_issues {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width : Nat} {cells : List WordTok} {tok : WordTok}
    (hmem : tok ∈ cells.take width)
    (hbad : (parseWordCell colours alphabet valid tok).2 ≠ []) :
    (parseWordRow colours alphabet valid width cells).2 ≠ [] := by
  intro hnil
  simp only [parseWordRow, List.append_eq_nil_iff] at hnil
  exact flatMap_ne_nil_of_mem (mem_take_pad_of_mem_take hmem (Nat.le_refl _)) hbad hnil.2

theorem parseSymbolRow_bad_pair_issues {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width : Nat} {chars : List Char} {pair : Char × Char}
    (hmem : pair ∈ (pairsOf chars).take width)
    (hbad : (parseSymbolPair colours symbols validChar pair).2 ≠ []) :
    (parseSymbolRow colours symbols validChar width chars).2 ≠ [] := by
  intro hnil
  simp only [parseSymbolRow, List.append_eq_nil_iff] at hnil
  exact flatMap_ne_nil_of_mem hmem hbad hnil.2

theorem parseWordLines_bad_row_issues {colours : List String}
    {alphabet : Option (List String)} {valid : String → Bool}
    {width height : Nat} {rows : List (List WordTok)}
    {row : List WordTok} (hmem : row ∈ rows.take height)
    (hbad : (parseWordRow colours alphabet valid width row).2 ≠ []) :
    (parseWordLines colours alphabet valid width height rows).2 ≠ [] := by
  intro hnil
  simp only [parseWordLines, List.append_eq_nil_iff] at hnil
  exact flatMap_ne_nil_of_mem (mem_take_pad_of_mem_take hmem (Nat.le_refl _)) hbad hnil.2

theorem parseSymbolLines_bad_row_issues {colours : List String}
    {symbols : Option (List Char)} {validChar : Char → Bool}
    {width height : Nat} {rows : List (List Char)}
    {row : List Char} (hmem : row ∈ rows.take height)
    (hbad : (parseSymbolRow colours symbols validChar width row).2 ≠ []) :
    (parseSymbolLines colours symbols validChar width height rows).2 ≠ [] := by
  intro hnil
  simp only [parseSymbolLines, List.append_eq_nil_iff] at hnil
  exact flatMap_ne_nil_of_mem (mem_take_pad_of_mem_take hmem (Nat.le_refl _)) hbad hnil.2

/-! ### Refutations / boundaries (g) -/

/-- REFUTATION: issue-free parse does NOT imply the drawing is
    the ideal (or satisfies any rule): a perfectly formed
    answer can be perfectly wrong. Form-clean is shape +
    vocabulary only; content correctness is the verifier's
    separate question. -/
theorem issue_free_does_not_imply_ideal :
    ∃ (colours : List String) (rows : List (List WordTok))
      (ideal : List (List (Option (String × String)))),
      parseWordLines colours (some ["*"]) (fun _ => true) 1 1 rows =
        ([[some ("blue", "*")]], []) ∧
      [[some ("blue", "*")]] ≠ ideal ∧
      ideal = [[some ("red", "*")]] := by
  refine ⟨["red", "blue"], [[.pair "blue" "*"]],
    [[some ("red", "*")]], ?_, by decide, rfl⟩
  decide

/-- REFUTATION (content/form separation): a best-effort parse
    can coincide with the ideal drawing while issues are
    non-empty — trailing period in symbol format. Content
    matching therefore never implies form-clean, and the
    verdict layer must (and in Rust does) zero it. -/
theorem best_effort_can_equal_ideal_with_issues :
    parseSymbolLines ["red"] (some ['*']) (fun _ => true) 1 1
        [['R', '*', '.']] =
      ([[some ("red", '*')]], [.trailingPeriod]) := by
  decide

/-- REFUTATION: extra cells beyond the width are not parsed,
    so a malformed extra cell does not poison the grid — but
    the cell-count issue still fires. Best-effort grid equal
    to the clean parse, issues non-empty. -/
theorem extra_malformed_cell_counted_not_parsed :
    parseWordLines ["red"] (some ["*"]) (fun _ => true) 1 1
        [[.pair "red" "*", .malformed]] =
      ([[some ("red", "*")]], [.cellCount]) := by
  decide

/-- Boundary made concrete: `R.` is accepted in constrained
    mode when `.` is in the alphabet (Rust checks membership
    only) and rejected unconstrained (`.` is not a valid
    unconstrained symbol). The two modes genuinely differ. -/
theorem dot_symbol_constrained_vs_unconstrained :
    parseSymbolPair ["red"] (some ['.']) (fun _ => true) ('R', '.') =
      (some ("red", '.'), []) ∧
    parseSymbolPair ["red"] none (fun _ => true) ('R', '.') =
      (none, [.symbolNotAllowed]) := by
  constructor <;> decide

/-- REFUTATION: a colour with no table code has no symbol
    format; the model's `'?'` sentinel (Rust: `Err`) parses
    back as an unknown letter, never as the original block.
    Symbol round-trip needs the table hypothesis. -/
theorem symbol_format_colour_without_code_fails :
    formatSymbolGrid [[some ("pink", '*')]] = [['?', '*']] ∧
    parseSymbolLines ["pink"] (some ['*']) (fun _ => true) 1 1
        (formatSymbolGrid [[some ("pink", '*')]]) =
      ([[none]], [.unknownColourLetter]) := by
  constructor <;> decide

/-- REFUTATION: in-vocabulary is not enough when the task
    vocabulary itself is degenerate — a listed colour that is
    not a valid token yields an issue and an empty cell
    (`Block::try_new`), not a block and not a panic. -/
theorem degenerate_vocabulary_is_issue_not_block :
    parseWordCell ["re d"] (some ["*"])
        (fun s => s != "re d") (.pair "re d" "*") =
      (none, [.invalidBlock]) := by
  decide

end AnswerParsing

#print axioms parseWordCell_block_in_vocab
#print axioms parseSymbolPair_block_in_vocab
#print axioms parseWordLines_shape
#print axioms parseSymbolLines_shape
#print axioms parseWordLines_issue_free_shape
#print axioms parseSymbolLines_issue_free_shape
#print axioms parseWordLines_block_in_vocab
#print axioms parseSymbolLines_block_in_vocab
#print axioms parseWordLines_format_roundtrip
#print axioms parseSymbolLines_format_roundtrip
#print axioms issue_free_does_not_imply_ideal
#print axioms best_effort_can_equal_ideal_with_issues
#print axioms symbol_format_colour_without_code_fails
#print axioms extra_malformed_cell_counted_not_parsed
#print axioms dot_symbol_constrained_vs_unconstrained
#print axioms degenerate_vocabulary_is_issue_not_block
#print axioms parseWordLines_bad_row_issues
#print axioms parseSymbolLines_bad_row_issues

/-! ## Executable examples (cheap; supplementary only —
    the theorems above are the unbounded statements) -/

#eval verdictOf (mkViolations 0 10 10)
-- expect 1

#eval (scoreViolations (verdictOf (mkViolations 1 10 9))
  (mkViolations 1 10 9) defaultProfile).relativeScore
-- expect 9/10

#eval countMismatches [(1, 1), (2, 3), (4, 4)]
-- expect 1

#eval parseWordLines ["red", "blue"] (some ["*", "#"]) (fun _ => true)
  2 1 [[.pair "red" "*", .empty]]
-- expect ([[some ("red", "*"), none]], [])

#eval parseSymbolLines ["red"] (some ['*']) (fun _ => true) 1 1
  [['R', '*', '.']]
-- expect ([[some ("red", '*')]], [ParseIssue.trailingPeriod])

#eval proveUniqueModel
  (fun D c => (D c).filter (fun t => t == true))
  [fun a : Assignment 1 Bool => a 0]
  (fun _ => [true, false]) (fun _ => true)
-- expect PropStatus.proven

#print axioms verdictOf_eq_one_iff
#print axioms validViolationsBool_iff
#print axioms exactIdeal_valid
#print axioms inconsistent_never_exact
#print axioms scoreViolationsChecked_none_of_invalid_violations
#print axioms scoreViolationsChecked_some_of_valid
#print axioms degenerate_never_passes
#print axioms saturatingI64_cap
#print axioms verdictOf_violationsFromCells_eq_one_iff
#print axioms penalty_nonneg
#print axioms penalty_eq_zero_of_exact_consistent
#print axioms penalty_mono_cellMismatches
#print axioms penalty_mono_ruleEntries
#print axioms relativeScore_eq_one_iff
#print axioms relativeScore_mono_cellMismatches
#print axioms closenessKey_verdict_dominates
#print axioms contentErrorRate_eq_zero_iff
#print axioms zero_weights_collapse_relative
#print axioms negative_weight_breaks_penalty_monotonicity
#print axioms iterateStep_stable_of_fuel_gt_measure
#print axioms propagation_soundness
#print axioms propagation_exactly_one
#print axioms proveUniqueModel_proven_sound
#print axioms propagation_pipeline_unique
#print axioms stalled_does_not_imply_unique
#print axioms unsound_step_certifies_wrong
#print axioms contracting_alone_may_not_terminate

end RustCorrespondence

/-- Small executable smoke test: `lean --run` this file. -/
def main : IO Unit := do
  IO.println s!"verdict ideal = {RustCorrespondence.verdictOf
    (RustCorrespondence.mkViolations 0 10 10)}"
  IO.println s!"relative score 1 mismatch/10 = {
    (RustCorrespondence.scoreViolations 0
      (RustCorrespondence.mkViolations 1 10 9)
      RustCorrespondence.defaultProfile).relativeScore}"
  IO.println s!"mismatches = {RustCorrespondence.countMismatches
    [(1, 1), (2, 3), (4, 4)]}"
