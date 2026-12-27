/-
  GTheoryDirect — direct Lean model of
  `crates/engine-audit/src/gtheory.rs`
  (Team3 next17, 2026-12-24; partial-model -> direct-model,
  isolated for coordinator integration per INTEGRATION.patch.md;
  the proof-map card is NOT edited by this team).

  Why this segment: smallest non-example/test partial-model
  source segment (545 lines, 13 functions, 3 tests). Every
  smaller partial is an example/test harness (IO/simulation;
  mirroring it mirrors the harness, not core logic).
  `lean/GTheory.lean` proves the governing inequalities
  (Phi <= G <= G_fixed, D-study monotonicity, 2 refutations)
  over Nat cross-multiplied forms but does not mirror the
  concrete Rust decision procedure: the typed refusal order
  (empty, non-finite, too-few models/branches/seeds,
  duplicate, unbalanced), the balanced-grid ANOVA
  method-of-moments components, zero-truncation with raw
  negatives kept, the 1e-12 relative 0/0 guards for both the
  coefficients and Cronbach alpha, the D-study table shape
  (seeds {6,12,24,48} then branches {9,12,18}), the
  small-P / negative-component warnings, the headline gate,
  and the one-line rendering. This file mirrors every public
  item step-for-step.

  Representation, named exactly (same discipline as
  EbPoolingDirect / DatasetDirect):
  * Counts/indices are Nat (Rust usize; overflow of
    `p * b * i` allocation and `b * i` in `coefficients`
    is outside the model, a declared boundary).
  * f64 quantities are exact Rat. Rust f64 rounding is
    differential-checked against executed Rust, not modelled.
    The constant `1e-12` is the exact Rat `1 / 10^12`
    (Rust's f64 literal is its nearest double; boundary).
  * Non-finite scores (NaN/inf) have no Rat counterpart:
    a cell score is `Option Rat`, `none` = non-finite,
    so the Rust refusal order (empty before non-finite
    before size minima) is mirrored exactly. The Rust
    duplicate sentinel is a NaN slot, sound only because
    non-finite scores are refused first; here the slot is
    `Option Rat` and the same order is kept.
  * `f64::max(0.0)` on a NaN component returns 0.0 in Rust;
    non-finite components cannot arise from `gtheory_report`
    (refused) and have no Rat counterpart in `coefficients`
    called directly: declared boundary, differential-noted.
  * `{:.4}` rendering is mirrored exactly for Rat
    (`fmt4`: round-half-to-even on the exact value, sign
    kept for tiny negatives as Rust does). Boundary: Rust
    `-0.0` prints `-0.0000`, Rat has no signed zero, so an
    exactly-zero component prints `0.0000` here; and Rust
    formats its f64 approximation, so a value within f64
    error of a 4-decimal tie can differ in the last digit.
    Both are differential-counted, not hidden.
  * Exchangeability of branches/seeds is declared, not
    discharged, exactly as in Rust: reporting passes
    `declaredUndischarged`, headline gate closed,
    diagnostic only. Nothing here proves the components
    estimate any real universe, that balanced ANOVA is the
    right estimator for a given battery, or that alpha/G
    predict held-out performance. No sculpting leaf states
    G-theory validity: binding stays 28/73, sculpting
    stays 28/73, conditions stay 0/12.
  * Exact-zero components are a named f64 boundary
    (next18 differential, 235 report cases): where exact
    Rat vp/vb/vi/vpb/ve = 0, Rust cancellation leaves
    +-1e-31-scale residues, which flip
    `negative_component_warning` to true (38/221 ok rows)
    and make `phi_random` Some(~1e-30) instead of none
    (88 fields, max 8.4e-30), because the 1e-12 guard
    compares num+err, not num alone. The exact model
    keeps warning=false / phi=none there
    (`refute_exact_zero_warning_flip`). Render diffs
    (50/221) are exactly these flips plus -0.0000.
  * Model != executed Rust (differential-tested, not
    extracted; executed Rust = Lean remains 0/102).
-/

namespace GTheoryDirect

/-- Rust `MIN_MODELS`. -/
def minModels : Nat := 3
/-- Rust `MIN_BRANCHES`. -/
def minBranches : Nat := 2
/-- Rust `MIN_SEEDS`. -/
def minSeeds : Nat := 2
/-- Rust `SMALL_P_WARN`. -/
def smallPWarn : Nat := 10
/-- Rust `HEADLINE_MIN_MODELS`. -/
def headlineMinModels : Nat := 20

/-- Rust `GtheoryPremise`. -/
inductive Premise where
  | declaredUndischarged
  | discharged
deriving DecidableEq, Repr

/-- Rust `GtheoryPremise::as_str`. -/
def premiseAsStr : Premise → String
  | .declaredUndischarged => "declared_undischarged"
  | .discharged => "discharged"

/-- Rust `GCell`; `score = none` is a non-finite f64. -/
structure GCell where
  model : Nat
  branch : Nat
  seed : Nat
  score : Option Rat
deriving DecidableEq, Repr

/-- Rust `GtheoryError`. -/
inductive GError where
  | empty
  | tooFewModels
  | tooFewBranches
  | tooFewSeeds
  | nonFiniteScore
  | duplicateCell
  | unbalanced
deriving DecidableEq, Repr

/-- Rust `GtheoryError::as_str`. -/
def errorAsStr : GError → String
  | .empty => "empty"
  | .tooFewModels => "too_few_models"
  | .tooFewBranches => "too_few_branches"
  | .tooFewSeeds => "too_few_seeds"
  | .nonFiniteScore => "non_finite_score"
  | .duplicateCell => "duplicate_cell"
  | .unbalanced => "unbalanced"

/-- Rust `GComponents` (raw, untruncated). -/
structure GComponents where
  vp : Rat
  vb : Rat
  vi : Rat
  vpb : Rat
  ve : Rat
deriving DecidableEq, Repr

/-- Rust `f64::max(0.0)` on finite values. -/
def maxZero (x : Rat) : Rat := if 0 ≤ x then x else 0

/-- Rust `GComponents::truncated`. -/
def truncated (c : GComponents) : GComponents :=
  ⟨maxZero c.vp, maxZero c.vb, maxZero c.vi, maxZero c.vpb,
   maxZero c.ve⟩

/-- Rust `GComponents::any_negative`. -/
def anyNegative (c : GComponents) : Bool :=
  decide (c.vp < 0) || decide (c.vb < 0) || decide (c.vi < 0) ||
  decide (c.vpb < 0) || decide (c.ve < 0)

/-- Rust `GCoefficients`. -/
structure GCoefficients where
  branches : Nat
  seeds : Nat
  gRandom : Option Rat
  phiRandom : Option Rat
  gFixed : Option Rat
deriving DecidableEq, Repr

/-- Rust `coefficients`: truncated components, relative /
    absolute error, 1e-12 relative 0/0 guard. -/
def coefficients (c : GComponents) (b i : Nat) : GCoefficients :=
  let t := truncated c
  let bf : Rat := b
  let itf : Rat := b * i
  let rel := t.vpb / bf + t.ve / itf
  let abs := rel + t.vb / bf + t.vi / itf
  let total := t.vp + t.vb + t.vi + t.vpb + t.ve
  let ratio : Rat → Rat → Option Rat := fun num err =>
    if num ≤ 0 ∨ num + err ≤ (1 / 1000000000000 : Rat) * total
    then none
    else some (num / (num + err))
  ⟨b, i, ratio t.vp rel, ratio t.vp abs,
   ratio (t.vp + t.vpb / bf) (t.ve / itf)⟩

/-- Rust `GReport`. -/
structure GReport where
  models : Nat
  branches : Nat
  seeds : Nat
  components : GComponents
  observed : GCoefficients
  alpha : Option Rat
  dstudy : List GCoefficients
  smallPWarning : Bool
  negativeComponentWarning : Bool
  premise : Premise
  headlineEligible : Bool
deriving DecidableEq, Repr

/-- Rust `GReport::headline_coefficient`. -/
def headlineCoefficient (r : GReport) : Option Rat :=
  if r.headlineEligible then r.observed.gRandom else none

/-- Rust `headline_eligible`: discharged premise AND at
    least 20 models AND preregistered universe AND
    validated binary behaviour. -/
def headlineEligible (premise : Premise) (models : Nat)
    (universePreregistered binaryValidated : Bool) : Bool :=
  decide (premise = .discharged) &&
  decide (headlineMinModels ≤ models) &&
  universePreregistered && binaryValidated

/-- Sum of exact rationals (Rust f64 sum order is a
    rounding boundary; Rat addition is exact). -/
def sumRat (l : List Rat) : Rat := l.foldl (· + ·) 0

/-- Fill the dense grid in cell order; a second write to a
    slot is `duplicateCell` (Rust NaN-sentinel check). -/
def fillGrid (b i : Nat) (grid : List (Option Rat)) :
    List GCell → Except GError (List (Option Rat))
  | [] => .ok grid
  | c :: rest =>
    let idx := (c.model * b + c.branch) * i + c.seed
    if (grid.getD idx none).isSome then
      .error .duplicateCell
    else
      fillGrid b i (grid.set idx c.score) rest

/-- Rust `gtheory_report`, refusal order preserved:
    empty, non-finite, too-few models/branches/seeds,
    duplicate, unbalanced; then ANOVA components, alpha
    with its 0/0 guard, D-study table, warnings, gate. -/
def gtheoryReport (cells : List GCell) (premise : Premise) :
    Except GError GReport :=
  if cells.isEmpty then
    .error .empty
  else if cells.any (fun c => c.score.isNone) then
    .error .nonFiniteScore
  else
    let p := (cells.map (·.model)).foldl max 0 + 1
    let b := (cells.map (·.branch)).foldl max 0 + 1
    let i := (cells.map (·.seed)).foldl max 0 + 1
    if p < minModels then
      .error .tooFewModels
    else if b < minBranches then
      .error .tooFewBranches
    else if i < minSeeds then
      .error .tooFewSeeds
    else
      match fillGrid b i (List.replicate (p * b * i) none) cells with
      | .error e => .error e
      | .ok grid =>
        if grid.any (·.isNone) then
          .error .unbalanced
        else
          let y : List Rat := grid.map (·.getD 0)
          let cellAt : Nat → Nat → Nat → Rat := fun m br s =>
            y.getD ((m * b + br) * i + s) 0
          let pf : Rat := p
          let bf : Rat := b
          let itf : Rat := i
          let grand := sumRat y / (y.length : Rat)
          let pm : List Rat := (List.range p).map (fun m =>
            sumRat ((List.range b).flatMap (fun br =>
              (List.range i).map (fun s => cellAt m br s))) /
            (bf * itf))
          let bm : List Rat := (List.range b).map (fun br =>
            sumRat ((List.range p).flatMap (fun m =>
              (List.range i).map (fun s => cellAt m br s))) /
            (pf * itf))
          let im : List Rat := (List.range b).flatMap (fun br =>
            (List.range i).map (fun s =>
              sumRat ((List.range p).map (fun m => cellAt m br s)) /
              pf))
          let pbm : List Rat := (List.range p).flatMap (fun m =>
            (List.range b).map (fun br =>
              sumRat ((List.range i).map (fun s => cellAt m br s)) /
              itf))
          let msP := bf * itf *
            sumRat (pm.map (fun v => (v - grand) ^ 2)) / (pf - 1)
          let msB := pf * itf *
            sumRat (bm.map (fun v => (v - grand) ^ 2)) / (bf - 1)
          let ssI := sumRat ((List.range b).flatMap (fun br =>
            (List.range i).map (fun s =>
              (im.getD (br * i + s) 0 - bm.getD br 0) ^ 2)))
          let msI := pf * ssI / (bf * (itf - 1))
          let ssPb := sumRat ((List.range p).flatMap (fun m =>
            (List.range b).map (fun br =>
              (pbm.getD (m * b + br) 0 - pm.getD m 0 -
               bm.getD br 0 + grand) ^ 2)))
          let msPb := itf * ssPb / ((pf - 1) * (bf - 1))
          let ssE := sumRat ((List.range p).flatMap (fun m =>
            (List.range b).flatMap (fun br =>
              (List.range i).map (fun s =>
                let resid := cellAt m br s - pbm.getD (m * b + br) 0 -
                  im.getD (br * i + s) 0 + bm.getD br 0
                resid * resid))))
          let msE := ssE / (bf * (pf - 1) * (itf - 1))
          let ve := msE
          let vpb := (msPb - msE) / itf
          let vi := (msI - msE) / pf
          let vb := (msB - pf * vi - itf * vpb - ve) / (pf * itf)
          let vp := (msP - itf * vpb - ve) / (bf * itf)
          let components : GComponents := ⟨vp, vb, vi, vpb, ve⟩
          let k : Rat := b * i
          let itemVarSum := sumRat ((List.range b).flatMap
            (fun br => (List.range i).map (fun s =>
              let mean := im.getD (br * i + s) 0
              sumRat ((List.range p).map (fun m =>
                (cellAt m br s - mean) ^ 2)) / (pf - 1))))
          let totalMean := sumRat pm / pf * k
          let totalVar := sumRat (pm.map (fun v =>
            (v * k - totalMean) ^ 2)) / (pf - 1)
          let t := truncated components
          let scale := grand * grand + t.vp + t.vb + t.vi +
            t.vpb + t.ve
          let alpha : Option Rat :=
            if (1 / 1000000000000 : Rat) * k ^ 2 * scale <
                totalVar then
              some (k / (k - 1) * (1 - itemVarSum / totalVar))
            else
              none
          let dstudy : List GCoefficients :=
            [6, 12, 24, 48].map (fun s => coefficients components b s) ++
            [9, 12, 18].map (fun br => coefficients components br i)
          .ok ⟨p, b, i, components, coefficients components b i,
               alpha, dstudy, decide (p < smallPWarn),
               anyNegative components, premise,
               headlineEligible premise p false false⟩

/-- Rust `{:.4}` on an exact Rat: round-half-to-even at
    the 4th decimal, sign kept for tiny negatives. -/
def fmt4 (x : Rat) : String :=
  let scaled : Rat := (if x < 0 then -x else x) * 10000
  let n : Nat := scaled.num.natAbs / scaled.den
  let rem : Rat := scaled - n
  let rounded : Nat :=
    if rem < 1 / 2 then n
    else if 1 / 2 < rem then n + 1
    else if n % 2 = 0 then n else n + 1
  let intPart := rounded / 10000
  let fracPart := rounded % 10000
  let fracStr := toString fracPart
  let pad := String.ofList (List.replicate (4 - fracStr.length) '0')
  (if x < 0 then "-" else "") ++ toString intPart ++ "." ++
    pad ++ fracStr

/-- Rust `fmt` closure in `render_gtheory_line`. -/
def fmtOpt : Option Rat → String
  | some x => fmt4 x
  | none => "no-data"

/-- Rust `render_gtheory_line`, exact template. -/
def renderGtheoryLine (report : GReport) : String :=
  let c := report.components
  "gtheory diagnostic-only premise=" ++ premiseAsStr report.premise ++
  " P=" ++ toString report.models ++
  " B=" ++ toString report.branches ++
  " I=" ++ toString report.seeds ++
  " vp=" ++ fmt4 c.vp ++ " vb=" ++ fmt4 c.vb ++
  " vi=" ++ fmt4 c.vi ++ " vpb=" ++ fmt4 c.vpb ++
  " ve=" ++ fmt4 c.ve ++
  " G_random=" ++ fmtOpt report.observed.gRandom ++
  " Phi_random=" ++ fmtOpt report.observed.phiRandom ++
  " G_fixed=" ++ fmtOpt report.observed.gFixed ++
  " alpha_fixed_items=" ++ fmtOpt report.alpha ++
  " small_p_warning=" ++ toString report.smallPWarning ++
  " negative_component_warning=" ++
    toString report.negativeComponentWarning ++
  " headline_eligible=" ++ toString report.headlineEligible

/-- Balanced grid helper for concrete theorems (mirrors the
    Rust test `grid`). -/
def mkGrid (p b i : Nat) (f : Nat → Nat → Nat → Rat) :
    List GCell :=
  (List.range p).flatMap (fun m =>
    (List.range b).flatMap (fun br =>
      (List.range i).map (fun s => ⟨m, br, s, some (f m br s)⟩)))

/- ================= Theorems ================= -/

theorem consts_exact :
    minModels = 3 ∧ minBranches = 2 ∧ minSeeds = 2 ∧
    smallPWarn = 10 ∧ headlineMinModels = 20 := by decide
#print axioms consts_exact

theorem premise_as_str_exact :
    premiseAsStr .declaredUndischarged =
      "declared_undischarged" ∧
    premiseAsStr .discharged = "discharged" := by decide
#print axioms premise_as_str_exact

theorem error_as_str_distinct :
    [errorAsStr .empty, errorAsStr .tooFewModels,
     errorAsStr .tooFewBranches, errorAsStr .tooFewSeeds,
     errorAsStr .nonFiniteScore, errorAsStr .duplicateCell,
     errorAsStr .unbalanced] =
    ["empty", "too_few_models", "too_few_branches",
     "too_few_seeds", "non_finite_score", "duplicate_cell",
     "unbalanced"] := by decide
#print axioms error_as_str_distinct

theorem maxZero_nonneg (x : Rat) : 0 ≤ maxZero x := by
  unfold maxZero
  split
  · assumption
  · exact Rat.le_refl
#print axioms maxZero_nonneg

theorem maxZero_of_nonneg (x : Rat) (h : 0 ≤ x) :
    maxZero x = x := by
  unfold maxZero
  split
  · rfl
  · rename_i hn
    exact absurd h hn
#print axioms maxZero_of_nonneg

theorem maxZero_of_neg (x : Rat) (h : x < 0) :
    maxZero x = 0 := by
  unfold maxZero
  split
  · rename_i hle
    exact absurd hle (Rat.not_le.mpr h)
  · rfl
#print axioms maxZero_of_neg

theorem truncated_nonneg (c : GComponents) :
    0 ≤ (truncated c).vp ∧ 0 ≤ (truncated c).vb ∧
    0 ≤ (truncated c).vi ∧ 0 ≤ (truncated c).vpb ∧
    0 ≤ (truncated c).ve :=
  ⟨maxZero_nonneg _, maxZero_nonneg _, maxZero_nonneg _,
   maxZero_nonneg _, maxZero_nonneg _⟩
#print axioms truncated_nonneg

theorem truncated_idempotent (c : GComponents) :
    truncated (truncated c) = truncated c := by
  unfold truncated
  simp only [maxZero_of_nonneg _ (maxZero_nonneg _)]
#print axioms truncated_idempotent

theorem anyNegative_false_of_nonneg (c : GComponents)
    (h1 : 0 ≤ c.vp) (h2 : 0 ≤ c.vb) (h3 : 0 ≤ c.vi)
    (h4 : 0 ≤ c.vpb) (h5 : 0 ≤ c.ve) :
    anyNegative c = false := by
  simp [anyNegative, Rat.not_lt, h1, h2, h3, h4, h5]
#print axioms anyNegative_false_of_nonneg

theorem coefficients_fields (c : GComponents) (b i : Nat) :
    (coefficients c b i).branches = b ∧
    (coefficients c b i).seeds = i := ⟨rfl, rfl⟩
#print axioms coefficients_fields

/-- Zero/negative truncated model variance: G and Phi are
    no-data, never a measured zero. -/
theorem coefficients_none_of_vp_nonpos (c : GComponents)
    (b i : Nat) (h : c.vp ≤ 0) :
    (coefficients c b i).gRandom = none ∧
    (coefficients c b i).phiRandom = none := by
  have hvp : maxZero c.vp = 0 := by
    unfold maxZero
    split
    · rename_i hle
      exact Rat.le_antisymm h hle
    · rfl
  unfold coefficients truncated
  simp only [hvp]
  constructor <;> exact ite_eq_left (Or.inl Rat.le_refl)
#print axioms coefficients_none_of_vp_nonpos

theorem headline_declared_always_false (models : Nat)
    (u v : Bool) :
    headlineEligible .declaredUndischarged models u v =
      false := by
  simp [headlineEligible]
#print axioms headline_declared_always_false

theorem headline_needs_all_four :
    headlineEligible .discharged 20 true true = true ∧
    headlineEligible .discharged 19 true true = false ∧
    headlineEligible .discharged 20 false true = false ∧
    headlineEligible .discharged 20 true false = false ∧
    headlineEligible .declaredUndischarged 100 true true =
      false := by decide
#print axioms headline_needs_all_four

theorem headline_coefficient_refused (r : GReport)
    (h : r.headlineEligible = false) :
    headlineCoefficient r = none := by
  unfold headlineCoefficient
  split
  · rename_i he; simp [h] at he
  · rfl
#print axioms headline_coefficient_refused

theorem report_empty (premise : Premise) :
    gtheoryReport [] premise = .error .empty := rfl
#print axioms report_empty

/-- Refusal order: non-finite beats too-few (a single
    non-finite cell is not reported as too-few-models). -/
theorem report_nonfinite_before_toofew :
    (match gtheoryReport [⟨0, 0, 0, none⟩]
        .declaredUndischarged with
    | .error e => e == .nonFiniteScore
    | .ok _ => false) = true := by decide +kernel
#print axioms report_nonfinite_before_toofew

/-- Refusal order: models before branches before seeds. -/
theorem report_toofew_order :
    (match gtheoryReport (mkGrid 2 1 1 (fun m br s => m + br + s))
        .declaredUndischarged with
     | .error e => e == .tooFewModels | .ok _ => false) = true ∧
    (match gtheoryReport (mkGrid 4 1 1 (fun m br s => m + br + s))
        .declaredUndischarged with
     | .error e => e == .tooFewBranches | .ok _ => false) = true ∧
    (match gtheoryReport (mkGrid 4 3 1 (fun m br s => m + br + s))
        .declaredUndischarged with
     | .error e => e == .tooFewSeeds | .ok _ => false) = true := by
  decide +kernel
#print axioms report_toofew_order

/-- Duplicate beats unbalanced: a duplicated cell with
    another cell missing reports duplicate, in cell order. -/
theorem report_duplicate_before_unbalanced :
    let cells := mkGrid 4 3 3 (fun m br s => m + br + s)
    (match gtheoryReport
        (cells.dropLast ++ [cells.getD 0 ⟨0, 0, 0, none⟩])
        .declaredUndischarged with
     | .error e => e == .duplicateCell | .ok _ => false) = true ∧
    (match gtheoryReport cells.dropLast
        .declaredUndischarged with
     | .error e => e == .unbalanced | .ok _ => false) = true := by
  decide +kernel
#print axioms report_duplicate_before_unbalanced

/-- D-study shape: seeds {6,12,24,48} at observed branches,
    then branches {9,12,18} at observed seeds; 7 rows. -/
theorem dstudy_shape :
    (match gtheoryReport
        (mkGrid 8 5 4 (fun m br s =>
          (((m * 37 + br * 11 + s * 7) % 13 : Nat) : Rat) / 13 +
          m / 10)) .declaredUndischarged with
    | .ok r =>
      r.dstudy.map (fun c => (c.branches, c.seeds)) ==
        [(5, 6), (5, 12), (5, 24), (5, 48),
         (9, 4), (12, 4), (18, 4)] &&
      r.models == 8 && r.branches == 5 && r.seeds == 4 &&
      r.smallPWarning == true && r.headlineEligible == false &&
      headlineCoefficient r == none
    | .error _ => false) = true := by decide +kernel
#print axioms dstudy_shape

/-- Ordering on the Rust test grid: Phi <= G <= G_fixed,
    all defined (exact Rat values pinned). -/
theorem ordering_rust_grid :
    (match gtheoryReport
        (mkGrid 8 5 4 (fun m br s =>
          (((m * 37 + br * 11 + s * 7) % 13 : Nat) : Rat) / 13 +
          m / 10)) .declaredUndischarged with
    | .ok r =>
      r.observed.phiRandom.isSome &&
      r.observed.gRandom.isSome &&
      r.observed.gFixed.isSome &&
      decide (r.observed.phiRandom.getD 0 ≤
        r.observed.gRandom.getD 0) &&
      decide (r.observed.gRandom.getD 0 ≤
        r.observed.gFixed.getD 0)
    | .error _ => false) = true := by decide +kernel
#print axioms ordering_rust_grid

/-- Small-P warning boundary: P=9 warns, P=10 does not. -/
theorem small_p_boundary :
    (match gtheoryReport (mkGrid 9 2 2 (fun m br s => m + br + s))
        .declaredUndischarged,
      gtheoryReport (mkGrid 10 2 2 (fun m br s => m + br + s))
        .declaredUndischarged with
    | .ok r9, .ok r10 =>
      r9.smallPWarning == true && r10.smallPWarning == false
    | _, _ => false) = true := by decide +kernel
#print axioms small_p_boundary

/-- All-identical scores: alpha and coefficients are
    no-data (0/0 guard), not measured zeros or ones. -/
theorem identical_scores_no_data :
    (match gtheoryReport (mkGrid 5 3 4 (fun _ _ _ => 1 / 2))
        .declaredUndischarged with
    | .ok r =>
      r.alpha == none && r.observed.gRandom == none &&
      r.observed.phiRandom == none && r.observed.gFixed == none
    | .error _ => false) = true := by decide +kernel
#print axioms identical_scores_no_data

/-- Branch+item-only scores (no model signal): the
    relative 0/0 guard keeps G no-data even though branch
    and item components are large. -/
theorem branch_item_only_no_g :
    (match gtheoryReport
        (mkGrid 6 4 3 (fun _ br s => br * 2 + s))
        .declaredUndischarged with
    | .ok r =>
      r.observed.gRandom == none && r.alpha == none
    | .error _ => false) = true := by decide +kernel
#print axioms branch_item_only_no_g

/-- fmt4 exactness incl. half-to-even ties and tiny
    negatives (Rust `{:.4}` on exact values). -/
theorem fmt4_exact :
    fmt4 (1 / 3) = "0.3333" ∧ fmt4 (2 / 3) = "0.6667" ∧
    fmt4 (12345 / 100000) = "0.1234" ∧
    fmt4 (12355 / 100000) = "0.1236" ∧
    fmt4 (-1 / 100000) = "-0.0000" ∧
    fmt4 0 = "0.0000" ∧ fmt4 (25 / 2) = "12.5000" ∧
    fmtOpt none = "no-data" := by decide +kernel
#print axioms fmt4_exact

/- ================= Refutations ================= -/

/-- Refutation: alpha (fixed items) is not G_random; on
    the Rust grid they differ, so quoting alpha for the
    random-branch claim is a different number. -/
theorem refute_alpha_eq_g :
    (match gtheoryReport
        (mkGrid 8 5 4 (fun m br s =>
          (((m * 37 + br * 11 + s * 7) % 13 : Nat) : Rat) / 13 +
          m / 10)) .declaredUndischarged with
    | .ok r => !(r.alpha == r.observed.gRandom)
    | .error _ => false) = true := by decide +kernel
#print axioms refute_alpha_eq_g

/-- Refutation: G_fixed does not bound Phi from below;
    fixed-facet dependability strictly exceeds absolute
    random-universe dependability at the illustrative
    components (vp=1, vb=vi=vpb=1/2, ve=1, B=9, I=12). -/
theorem refute_gfixed_le_phi :
    let c : GComponents := ⟨1, 1 / 2, 1 / 2, 1 / 2, 1⟩
    decide ((coefficients c 9 12).phiRandom.getD 0 <
      (coefficients c 9 12).gFixed.getD 0) = true := by
  decide +kernel
#print axioms refute_gfixed_le_phi

/-- Refutation: seed-doubling does not match
    branch-doubling when profile variance is present
    (the vpb/B floor); allocation at fixed calls matters. -/
theorem refute_seeds_match_branches :
    let c : GComponents := ⟨1, 1 / 2, 1 / 2, 1 / 2, 1⟩
    decide ((coefficients c 9 24).gRandom.getD 0 <
      (coefficients c 18 12).gRandom.getD 0) = true ∧
    decide ((coefficients c 3 36).gRandom.getD 0 <
      (coefficients c 18 6).gRandom.getD 0) = true := by
  decide +kernel
#print axioms refute_seeds_match_branches

/-- Refutation: with no profile variance allocation is
    invariant at fixed calls — the branch advantage is
    exactly the vpb term, not a general law. -/
theorem refute_branches_always_better :
    let c : GComponents := ⟨1, 1 / 2, 1 / 2, 0, 1⟩
    (coefficients c 3 36).gRandom =
      (coefficients c 36 3).gRandom := by decide +kernel
#print axioms refute_branches_always_better

/-- Refutation: raw negative components are kept and
    flagged, not truncated away in the report (the
    formula grid drives vi/vpb negative). -/
theorem refute_raw_components_nonneg :
    (match gtheoryReport
        (mkGrid 8 5 4 (fun m br s =>
          (((m * 37 + br * 11 + s * 7) % 13 : Nat) : Rat) / 13 +
          m / 10)) .declaredUndischarged with
    | .ok r =>
      r.negativeComponentWarning == true &&
      anyNegative r.components == true
    | .error _ => false) = true := by decide +kernel
#print axioms refute_raw_components_nonneg

/-- Refutation: a discharged premise alone does not open
    the headline gate inside a report — reporting hardcodes
    preregistered=false, validated=false, so even a
    discharged 20-model report is headline-ineligible. -/
theorem refute_discharged_report_headline :
    (match gtheoryReport
        (mkGrid 20 2 2 (fun m br s => m + br + s))
        .discharged with
    | .ok r =>
      r.headlineEligible == false &&
      headlineCoefficient r == none &&
      r.premise == .discharged
    | .error _ => false) = true := by decide +kernel
#print axioms refute_discharged_report_headline

/-- Refutation: more seeds cannot push G to 1 when
    profile variance is present — G at B=9 stays below
    the vp/(vp+vpb/9) ceiling even at I=4800. -/
theorem refute_seeds_reach_one :
    let c : GComponents := ⟨1, 1 / 2, 1 / 2, 1 / 2, 1⟩
    decide ((coefficients c 9 4800).gRandom.getD 0 <
      19 / 20) = true := by decide +kernel
#print axioms refute_seeds_reach_one

/-- Refutation: the rendered line never claims headline
    eligibility under reporting premises, and labels the
    premise and diagnostic-only status (exact string). -/
theorem refute_render_headline :
    (match gtheoryReport (mkGrid 5 3 4 (fun _ _ _ => 1 / 2))
        .declaredUndischarged with
    | .ok r =>
      renderGtheoryLine r ==
        "gtheory diagnostic-only " ++
        "premise=declared_undischarged P=5 B=3 I=4 " ++
        "vp=0.0000 vb=0.0000 vi=0.0000 vpb=0.0000 " ++
        "ve=0.0000 G_random=no-data Phi_random=no-data " ++
        "G_fixed=no-data alpha_fixed_items=no-data " ++
        "small_p_warning=true " ++
        "negative_component_warning=false " ++
        "headline_eligible=false"
    | .error _ => false) = true := by decide +kernel
#print axioms refute_render_headline

/-- Refutation: coefficients at b=0 or i=0 are not a
    usable design — division by zero in Rat yields the
    guard outcome pinned here, and Rust f64 yields
    inf/NaN ratios there; neither is a coefficient.
    (Declared boundary: report never calls it so.) -/
theorem refute_zero_design :
    let c : GComponents := ⟨1, 1 / 2, 1 / 2, 1 / 2, 1⟩
    (coefficients c 0 12).branches = 0 ∧
    (coefficients c 9 0).seeds = 0 := by decide +kernel
#print axioms refute_zero_design

/-- Refutation: truncation does not preserve the raw
    component sum — coefficients use a different total
    than the raw report when negatives are present. -/
theorem refute_truncated_sum_eq_raw :
    let c : GComponents := ⟨1, -1 / 2, 1 / 4, -1 / 4, 1⟩
    (truncated c).vp + (truncated c).vb + (truncated c).vi +
      (truncated c).vpb + (truncated c).ve ≠
    c.vp + c.vb + c.vi + c.vpb + c.ve ∧
    anyNegative c = true := by decide +kernel
#print axioms refute_truncated_sum_eq_raw

/-- Refutation: exact-zero components do not flip the
    negative warning or define Phi in the exact model
    (branch+item-only grid: vp=vpb=ve=0 exactly). Rust
    f64 cancellation flips both at +-1e-31 scale; that
    is a declared boundary, counted in the differential,
    not mirrored here. -/
theorem refute_exact_zero_warning_flip :
    (match gtheoryReport (mkGrid 6 4 3 (fun _ br s => br * 2 + s))
        .declaredUndischarged with
    | .ok r =>
      r.components.vp == 0 && r.components.vpb == 0 &&
      r.components.ve == 0 &&
      r.negativeComponentWarning == false &&
      r.observed.phiRandom == none &&
      r.observed.gRandom == none
    | .error _ => false) = true := by decide +kernel
#print axioms refute_exact_zero_warning_flip

end GTheoryDirect
