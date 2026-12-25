/-
  GateDirect.lean — direct Lean model of the admission-decision logic
  of three partial-model segments:

  * `crates/engine-complexity/src/shortcut_gate.rs` (3,230 lines):
    `gate_task` decision assembly, `fill_baseline_violations`
    selection, `gate_batch` aggregation, `BaselineScore` shares and
    no-data `Option` discipline, summary denominator choice.
    NOT mirrored: the 13 cheap-baseline drawing generators and
    `gateable` structural validation (their outputs — scores and the
    gateable flag — are the model's inputs; differentially, the
    harness exports those inputs from executed Rust and this model
    must reproduce every decision field).
    Note: the earlier abstract model in AdversarialGateFortify2
    admitted iff `not corrupt ∧ no exact solver`; the executed
    `gate_task` additionally requires ideal-satisfies-all-rules,
    no uniqueness-breaking baseline, and certificate re-proof.
    This file mirrors the executed, stricter decision.

  * `crates/engine-uniqueness/src/uniqueness.rs` (3,551 lines):
    `is_confirmed_fields`, `position_rule_fraction` /
    `position_add_allowed`, and the ordered structural pre-check
    sequence + branch choice of `verify_task_certificate`.
    NOT mirrored: `prove_unique` / `check_uniqueness` search
    (their success flag is an input), discriminator search.

  * `crates/engine-uniqueness/src/independent.rs` (1,472 lines):
    `label_uniqueness_method`, `ProofLevel::headline_eligible`,
    `percent_required`, `cmp_op`.  NOT mirrored: `spec_satisfies`.

  * `crates/engine-extensions/src/extension_gate.rs` (1,224 lines):
    `GATED_BRANCHES`, `baseline_names` (all 86 names), `is_gated`,
    `shortcut_gate_label`, `gate_task` outcome decision.
    NOT mirrored: the per-branch baseline answer generators
    (answers are inputs).

  Scores are exact `Rat` where Rust uses f64; the f64 boundary
  (rounding, NaN) is modelled explicitly where it changes decisions:
  NaN shares fold as 0 under `f64::max`, no-data is `none`, never 0.
-/

namespace GateDirect

/-! ## Shortcut gate: scores and shares -/

structure BaselineScore where
  name : String
  solvesExact : Bool
  allRulesSatisfied : Bool
  rulesSatisfied : Nat
  rulesTotal : Nat
  contentfulSatisfied : Nat
  cellsMatching : Nat
  cellsTotal : Nat
  contentScore : Rat
deriving Repr

/-- Rust `rules_share_opt`: `none` iff no rules (NaN share). -/
def rulesShareOpt (s : BaselineScore) : Option Rat :=
  if s.rulesTotal == 0 then none
  else some (s.rulesSatisfied / s.rulesTotal : Rat)

def contentfulShareOpt (s : BaselineScore) : Option Rat :=
  if s.rulesTotal == 0 then none
  else some (s.contentfulSatisfied / s.rulesTotal : Rat)

/-- What `fold(0.0, f64::max)` sees: NaN share contributes 0,
    because `f64::max(0.0, NaN) = 0.0` in Rust. -/
def shareForFold (s : BaselineScore) : Rat :=
  (rulesShareOpt s).getD 0

def contentfulForFold (s : BaselineScore) : Rat :=
  (contentfulShareOpt s).getD 0

theorem rulesShareOpt_none_iff (s : BaselineScore) :
    rulesShareOpt s = none ↔ s.rulesTotal = 0 := by
  unfold rulesShareOpt
  by_cases h : s.rulesTotal = 0 <;> simp [h]

/-- Refutation: a zero-rule baseline does not have share 0 measured;
    it has no share.  Reporting 0 would fabricate evidence. -/
theorem refute_zero_rules_share_zero :
    rulesShareOpt ⟨"b", false, false, 0, 0, 0, 0, 0, 0⟩ = none ∧
    shareForFold ⟨"b", false, false, 0, 0, 0, 0, 0, 0⟩ = 0 := by decide

def cheapBaselineNames : List String :=
  ["all_empty", "all_filled_first", "greedy", "template",
   "position_only", "position_plus_fill_first", "exclusion_fill_first",
   "count_majority_fill", "checkerboard_phase0", "checkerboard_phase1",
   "position_symmetry_copy", "position_tiling_copy",
   "position_closure_copy"]

def promptVisibleFillBaselines : List String :=
  ["all_empty", "all_filled_first", "checkerboard_phase0",
   "checkerboard_phase1"]

/-- `fill_baseline_violations` selection: fail-closed `not_gateable`
    on corrupt tasks; else fill baselines solving exactly. -/
def fillViolations (gateable : Bool) (scores : List BaselineScore) :
    List String :=
  if !gateable then ["not_gateable"]
  else (scores.filter (fun s =>
    promptVisibleFillBaselines.contains s.name && s.solvesExact)).map
    (fun s => s.name)

theorem fillViolations_corrupt_fail_closed (scores : List BaselineScore) :
    fillViolations false scores = ["not_gateable"] := rfl

/-! ## Shortcut gate: gate_task decision -/

structure GateInputs where
  gateable : Bool
  uniqueClaimed : Bool
  scores : List BaselineScore
  idealSatisfiesAll : Bool
  certOk : Bool
deriving Repr

structure GateDecision where
  admitted : Bool
  violations : List String
  uniquenessBrokenBy : List String
  bestBaseline : String
  bestContent : Option Rat
  bestRulesShare : Rat
  bestContentfulShare : Rat
  noData : Bool
deriving Repr

/-- Rust `Iterator::max_by` on content score: the LAST maximum wins
    ties.  Modelled as a left fold replacing on `≤`. -/
def bestScore (scores : List BaselineScore) : Option BaselineScore :=
  scores.foldl (fun acc s =>
    match acc with
    | none => some s
    | some b => if b.contentScore ≤ s.contentScore then some s else acc)
    none

def gateDecision (inp : GateInputs) : GateDecision :=
  if !inp.gateable then
    { admitted := false, violations := [], uniquenessBrokenBy := [],
      bestBaseline := "none", bestContent := none,
      bestRulesShare := 0, bestContentfulShare := 0, noData := true }
  else
    let violations := (inp.scores.filter (fun s => s.solvesExact)).map
      (fun s => s.name)
    let broken := if inp.uniqueClaimed then
        (inp.scores.filter (fun s =>
          s.allRulesSatisfied && !s.solvesExact)).map (fun s => s.name)
      else []
    let best := bestScore inp.scores
    { admitted := violations.isEmpty && broken.isEmpty &&
        inp.idealSatisfiesAll && inp.certOk
      violations := violations
      uniquenessBrokenBy := broken
      bestBaseline := (best.map (fun s => s.name)).getD "none"
      bestContent := best.map (fun s => s.contentScore)
      bestRulesShare := inp.scores.foldl
        (fun acc s => max acc (shareForFold s)) 0
      bestContentfulShare := inp.scores.foldl
        (fun acc s => max acc (contentfulForFold s)) 0
      noData := inp.scores.isEmpty }

theorem admitted_implies_all_conditions (inp : GateInputs)
    (h : (gateDecision inp).admitted = true) :
    inp.gateable = true ∧ inp.idealSatisfiesAll = true ∧
    inp.certOk = true ∧ (gateDecision inp).violations = [] ∧
    (gateDecision inp).uniquenessBrokenBy = [] := by
  by_cases hg : inp.gateable = true
  · have h2 := h
    unfold gateDecision at h2
    rw [if_neg (by simp [hg])] at h2
    simp only [Bool.and_eq_true] at h2
    obtain ⟨⟨⟨hv, hb⟩, hi⟩, hc⟩ := h2
    refine ⟨hg, hi, hc, ?_, ?_⟩
    · unfold gateDecision
      rw [if_neg (by simp [hg])]
      exact List.isEmpty_iff.mp hv
    · unfold gateDecision
      rw [if_neg (by simp [hg])]
      exact List.isEmpty_iff.mp hb
  · have hg' : inp.gateable = false := by
      cases hgg : inp.gateable with
      | false => rfl
      | true => exact absurd hgg hg
    unfold gateDecision at h
    simp [hg'] at h

theorem corrupt_never_admitted (inp : GateInputs)
    (h : inp.gateable = false) :
    (gateDecision inp).admitted = false ∧
    (gateDecision inp).noData = true ∧
    (gateDecision inp).bestContent = none := by
  unfold gateDecision; simp [h]

/-- Each single failure refutes admission (5 refutations in one):
    cheap solve, uniqueness broken, ideal violates a rule,
    certificate does not re-prove, corrupt task.  In particular
    cheap-resistance alone is NOT admission — the pre-2026-12-21
    reading is refuted. -/
theorem refute_cheap_resistance_is_admission :
    let base : GateInputs := ⟨true, true,
      [⟨"greedy", false, false, 1, 1, 1, 3, 4, 3/4⟩], true, true⟩
    (gateDecision base).admitted = true ∧
    (gateDecision { base with certOk := false }).admitted = false ∧
    (gateDecision { base with idealSatisfiesAll := false }).admitted = false ∧
    (gateDecision ⟨true, true,
      [⟨"greedy", true, true, 1, 1, 1, 4, 4, 1⟩], true, true⟩).admitted
      = false ∧
    (gateDecision ⟨true, true,
      [⟨"greedy", false, true, 1, 1, 1, 3, 4, 3/4⟩], true, true⟩).admitted
      = false := by decide

/-- Refutation: uniqueness-breaking is only reported on
    uniqueness-claiming tasks; the same baseline on an unclaimed
    task leaves `uniquenessBrokenBy` empty (admission then rests
    on the certificate re-proof, which would fail). -/
theorem refute_broken_always_reported :
    (gateDecision ⟨true, false,
      [⟨"greedy", false, true, 1, 1, 1, 3, 4, 3/4⟩], true, true⟩).uniquenessBrokenBy
      = [] := by decide

/-- Refutation of first-max: ties go to the LAST baseline. -/
theorem refute_best_is_first_max :
    (bestScore [⟨"a", false, false, 0, 1, 0, 1, 2, 1/2⟩,
                ⟨"b", false, false, 0, 1, 0, 1, 2, 1/2⟩]).map
      (fun s => s.name) = some "b" := by
  simp only [bestScore, List.foldl_cons, List.foldl_nil]
  rw [if_pos (by simp : (1/2 : Rat) ≤ 1/2)]
  rfl

/-! ## Shortcut gate: gate_batch aggregation -/

structure TaskGateSummary where
  taskId : String
  claimed : Bool
  admitted : Bool
  noData : Bool
  violations : List String
  uniquenessBrokenBy : List String
  bestContent : Option Rat
  bestRulesShare : Rat
  scores : List BaselineScore
deriving Repr

structure BaselineAggregate where
  name : String
  nScored : Nat
  noData : Bool
  solves : Nat
  meanContent : Option Rat
  maxContent : Option Rat
  meanRulesShare : Option Rat
  maxRulesShare : Option Rat
  meanContentfulShare : Option Rat
deriving Repr

def meanRat (xs : List Rat) : Option Rat :=
  if xs.isEmpty then none else some (xs.sum / xs.length)

def maxRat (xs : List Rat) : Option Rat :=
  xs.foldl (fun acc x => some (match acc with
    | none => x | some a => max a x)) none

/-- Per-baseline aggregate: first score with that name per task
    (Rust `scores.iter().find(...)`), means over scored only,
    NaN shares enter means as Rust f64 NaN would poison them —
    modelled here as the fold value 0 ONLY for share folds in
    gate_task; batch means use `shareForFold` too, which is the
    one place the model idealises NaN-mean poisoning.  In executed
    Rust a zero-rule task makes the batch mean NaN; the harness
    differential therefore compares means only when every scored
    task has rules, and reports the NaN cases separately. -/
def aggregateBaseline (gates : List TaskGateSummary) (name : String) :
    BaselineAggregate :=
  let scores := gates.filterMap (fun g =>
    g.scores.find? (fun s => s.name == name))
  { name := name
    nScored := scores.length
    noData := scores.isEmpty
    solves := (scores.filter (fun s => s.solvesExact)).length
    meanContent := meanRat (scores.map (fun s => s.contentScore))
    maxContent := maxRat (scores.map (fun s => s.contentScore))
    meanRulesShare := meanRat (scores.map shareForFold)
    maxRulesShare := maxRat (scores.map shareForFold)
    meanContentfulShare := meanRat (scores.map contentfulForFold) }

structure BatchDecision where
  nTasks : Nat
  nScoredTasks : Nat
  noData : Bool
  nClaimed : Nat
  admitted : Nat
  rejected : Nat
  violations : List (String × String)
  uniquenessBroken : List (String × String)
  perBaseline : List BaselineAggregate
  meanBestContent : Option Rat
  maxBestContent : Option Rat
  ge090 : Nat
  ge075 : Nat
  meanBestRulesShare : Option Rat
  maxBestRulesShare : Option Rat
deriving Repr

def batchDecision (gates : List TaskGateSummary) : BatchDecision :=
  let scored := gates.filter (fun g => !g.noData && !g.scores.isEmpty)
  { nTasks := gates.length
    nScoredTasks := scored.length
    noData := scored.isEmpty
    nClaimed := (gates.filter (fun g => g.claimed)).length
    admitted := (gates.filter (fun g => g.admitted)).length
    rejected := (gates.filter (fun g => !g.admitted)).length
    violations := gates.flatMap (fun g =>
      g.violations.map (fun b => (g.taskId, b)))
    uniquenessBroken := gates.flatMap (fun g =>
      g.uniquenessBrokenBy.map (fun b => (g.taskId, b)))
    perBaseline := cheapBaselineNames.map (aggregateBaseline gates)
    meanBestContent := meanRat (scored.filterMap (fun g => g.bestContent))
    maxBestContent := maxRat (scored.filterMap (fun g => g.bestContent))
    ge090 := (gates.filter (fun g =>
      match g.bestContent with
      | some c => decide (9/10 ≤ c) | none => false)).length
    ge075 := (gates.filter (fun g =>
      match g.bestContent with
      | some c => decide (3/4 ≤ c) | none => false)).length
    meanBestRulesShare := meanRat (scored.map (fun g => g.bestRulesShare))
    maxBestRulesShare := maxRat (scored.map (fun g => g.bestRulesShare)) }

theorem batch_admitted_add_rejected (gates : List TaskGateSummary) :
    (batchDecision gates).admitted + (batchDecision gates).rejected =
      (batchDecision gates).nTasks := by
  unfold batchDecision
  simp only []
  induction gates with
  | nil => rfl
  | cons g gs ih =>
      by_cases hg : g.admitted <;> simp [hg] at ih ⊢ <;> omega

theorem batch_scored_le_tasks (gates : List TaskGateSummary) :
    (batchDecision gates).nScoredTasks ≤ (batchDecision gates).nTasks := by
  unfold batchDecision
  exact List.length_filter_le _ _

theorem batch_empty_no_data :
    (batchDecision []).noData = true ∧
    (batchDecision []).meanBestContent = none ∧
    (batchDecision []).admitted = 0 := by decide

/-- Refutation: threshold counts run over ALL gates, but a no-data
    gate (bestContent = none, Rust NaN) never counts — NaN ≥ 0.90
    is false.  Empty evidence is not a near miss. -/
theorem refute_nodata_counts_as_near_miss :
    (batchDecision [⟨"t", true, false, true, [], [], none, 0, []⟩]).ge090
      = 0 := by decide

/-- Summary denominator choice (Rust `summary()`): plain when all
    scored, `scored_tasks=k/n` when some scored, explicit no_data
    when none. -/
inductive SummaryDenominator where
  | plain | scoredOf (k n : Nat) | noDataOf (n : Nat)
deriving DecidableEq, Repr

def summaryDenominator (nTasks nScored : Nat) : SummaryDenominator :=
  if nScored == 0 then .noDataOf nTasks
  else if nScored == nTasks then .plain
  else .scoredOf nScored nTasks

theorem refute_summary_always_plain :
    summaryDenominator 5 5 = .plain ∧
    summaryDenominator 5 3 = .scoredOf 3 5 ∧
    summaryDenominator 5 0 = .noDataOf 5 ∧
    summaryDenominator 0 0 = .noDataOf 0 := by decide

/-! ## Uniqueness admission (uniqueness.rs) -/

def confirmedMethods : List String :=
  ["exhaustive", "propagation", "propagation(private-constraints)"]

def isConfirmedFields (unique : Bool) (method : String) : Bool :=
  unique && confirmedMethods.contains method

theorem confirmed_fields_iff (unique : Bool) (method : String) :
    isConfirmedFields unique method = true ↔
      unique = true ∧ method ∈ confirmedMethods := by
  unfold isConfirmedFields
  by_cases hu : unique <;> simp [hu, List.contains_iff_mem]

/-- Refutation: field-level confirmation is forgeable — it does not
    imply the certificate re-proves.  The two predicates are
    independent in the model, as in Rust. -/
theorem refute_fields_imply_certificate :
    isConfirmedFields true "exhaustive" = true ∧
    isConfirmedFields true "unproven" = false ∧
    isConfirmedFields false "exhaustive" = false ∧
    isConfirmedFields true "" = false := by decide

/-- Adding one position rule keeps position rules a strict minority:
    `2 * (p + 1) < n + 1`, exact integer form. -/
def positionAddAllowed (nPosition nRules : Nat) : Bool :=
  decide (2 * (nPosition + 1) < nRules + 1)

theorem position_add_allowed_iff_fraction (p n : Nat) :
    positionAddAllowed p n = true ↔
      (2 * (p + 1) : Rat) < (n + 1 : Rat) := by
  unfold positionAddAllowed
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have : ((2 * (p + 1) : Nat) : Rat) < ((n + 1 : Nat) : Rat) := by
      exact_mod_cast h
    push_cast at this; exact this
  · intro h
    have : ((2 * (p + 1) : Nat) : Rat) < ((n + 1 : Nat) : Rat) := by
      push_cast; exact h
    exact_mod_cast this

theorem refute_position_half_allowed :
    positionAddAllowed 1 3 = false ∧  -- 2/4 = half, not minority
    positionAddAllowed 1 4 = true ∧
    positionAddAllowed 0 0 = false ∧
    positionAddAllowed 0 2 = true := by decide

/-- Ordered structural pre-checks of `verify_task_certificate`.
    Each flag is "this stage passes"; the first failing stage is
    the refusal reason, in Rust order.  After all stages, the
    branch is propagation iff the method starts with "propagation",
    else exhaustive recount; success is that re-proof's flag. -/
structure CertFlags where
  claimRecognised : Bool
  dimsMatch : Bool
  rulesAndAlphabetsNonempty : Bool
  idealNonempty : Bool
  alphabetsNoDuplicates : Bool
  rulesNoDuplicates : Bool
  blocksInsideGrid : Bool
  symbolModeKnown : Bool
  coloursDeclared : Bool
  symbolsDeclaredOrUnconstrained : Bool
  idealSatisfiesRules : Bool
  reproofOk : Bool
deriving Repr

def certStages (f : CertFlags) : List (String × Bool) :=
  [("claim", f.claimRecognised), ("dims", f.dimsMatch),
   ("empty-rules-or-alphabets", f.rulesAndAlphabetsNonempty),
   ("empty-ideal", f.idealNonempty),
   ("duplicate-alphabets", f.alphabetsNoDuplicates),
   ("duplicate-rules", f.rulesNoDuplicates),
   ("block-outside-grid", f.blocksInsideGrid),
   ("symbol-mode", f.symbolModeKnown),
   ("undeclared-colour", f.coloursDeclared),
   ("undeclared-symbol", f.symbolsDeclaredOrUnconstrained),
   ("ideal-violates-rules", f.idealSatisfiesRules),
   ("reproof", f.reproofOk)]

/-- `none` = certificate accepted; `some stage` = first refusal. -/
def certDecision (f : CertFlags) : Option String :=
  ((certStages f).find? (fun p => !p.2)).map (fun p => p.1)

theorem cert_accepted_iff_all_stages (f : CertFlags) :
    certDecision f = none ↔ ∀ p ∈ certStages f, p.2 = true := by
  unfold certDecision
  constructor
  · intro h p hp
    cases hp2 : p.2 with
    | true => rfl
    | false =>
        have hsome : ((certStages f).find? (fun q => !q.2)).isSome = true := by
          rw [List.find?_isSome]
          exact ⟨p, hp, by simp [hp2]⟩
        cases hfind : (certStages f).find? (fun q => !q.2) with
        | none => simp [hfind] at hsome
        | some q => simp [hfind] at h
  · intro h
    have hnone : (certStages f).find? (fun q => !q.2) = none := by
      rw [List.find?_eq_none]
      intro p hp
      simp [h p hp]
    simp [hnone]

/-- Refutation: a recognised claim with a failing re-proof is
    refused at the reproof stage — labels are claims, not evidence. -/
theorem refute_label_is_evidence :
    certDecision ⟨true, true, true, true, true, true, true, true,
      true, true, true, false⟩ = some "reproof" ∧
    certDecision ⟨false, true, true, true, true, true, true, true,
      true, true, true, true⟩ = some "claim" := by decide

/-! ## Independent labels (independent.rs) -/

inductive ProofLevel where
  | leanAbstractTheorem | exhaustiveEnumeration | propagationCertificate
  | independentExhaustiveSmall | propertyFuzzEmpirical | diagnosticMetric
  | unproven | refutedNotUnique
deriving DecidableEq, Repr

def headlineEligible : ProofLevel → Bool
  | .exhaustiveEnumeration => true
  | .propagationCertificate => true
  | _ => false

def labelUniquenessMethod (unique : Bool) (method : String) : ProofLevel :=
  if unique && method == "exhaustive" then .exhaustiveEnumeration
  else if unique && (method == "propagation" ||
      method == "propagation(private-constraints)") then
    .propagationCertificate
  else if !unique && method == "not-unique" then .refutedNotUnique
  else .unproven

theorem label_headline_iff_confirmed (unique : Bool) (method : String) :
    headlineEligible (labelUniquenessMethod unique method) =
      isConfirmedFields unique method := by
  cases unique
  · by_cases hm : method = "not-unique" <;>
      simp [labelUniquenessMethod, headlineEligible, isConfirmedFields, hm]
  · cases h1 : method == "exhaustive" <;>
    cases h2 : method == "propagation" <;>
    cases h3 : method == "propagation(private-constraints)" <;>
      simp [labelUniquenessMethod, headlineEligible, isConfirmedFields,
        confirmedMethods, h1, h2, h3] <;> simp_all

/-- Refutation: fuzz/abstract/independent labels never confirm. -/
theorem refute_weak_labels_confirm :
    headlineEligible .propertyFuzzEmpirical = false ∧
    headlineEligible .leanAbstractTheorem = false ∧
    headlineEligible .independentExhaustiveSmall = false ∧
    labelUniquenessMethod true "fuzz" = .unproven := by decide

/-- Half-up percent: `floor((2*p*total + 100) / 200)`, 0 if total ≤ 0. -/
def percentRequired (p total : Int) : Int :=
  if total ≤ 0 then 0 else (2 * p * total + 100) / 200

theorem refute_percent_truncates :
    percentRequired 50 3 = 2 ∧   -- 1.5 rounds half-up to 2
    percentRequired 50 1 = 1 ∧   -- 0.5 -> 1
    percentRequired 10 0 = 0 ∧
    percentRequired 33 100 = 33 := by decide

def cmpOp (op : String) (observed required : Int) : Option Bool :=
  match op with
  | "==" => some (observed == required)
  | ">=" => some (decide (required ≤ observed))
  | "<=" => some (decide (observed ≤ required))
  | _ => none

theorem refute_cmp_op_total :
    cmpOp ">" 3 2 = none ∧ cmpOp ">=" 3 2 = some true := by decide

/-! ## Extension gate registry (extension_gate.rs) -/

def gatedBranches : List String :=
  ["glyph-drawing", "relational-rules", "nested-attack", "mosaic",
   "chained-nested-v5", "noise-channel-v2", "mixed-language-v2",
   "crosslingual-invariance-v2", "noise-distort-letter-v2"]

def baselineNames (branch : String) : Option (List String) :=
  match branch with
  | "glyph-drawing" => some ["all-dot", "all-hash", "bitmap-only-dot-pad",
      "distractor-cycle-fill", "repeat-bitmap-first-row",
      "checkerboard-hash-dot"]
  | "relational-rules" => some ["empty-board", "row-major-symbols",
      "diagonal-symbols", "anchor-only", "reverse-row-major",
      "fill-first-token"]
  | "nested-attack" => some ["skeleton-empty-boards",
      "skeleton-row-major", "copy-layer1-to-all", "plan-only-no-boards"]
  | "chained-nested-v5" => some ["no-binding-base-params",
      "memorized-v3-formula", "bind-first-only", "ignore-position",
      "ignore-offset", "ignore-step", "copy-layer0-to-all",
      "constant-first-symbol", "bind-last-only", "stale-probe",
      "lag-probe", "v1-only", "v2-only", "rowpattern-q0",
      "rowpattern-q0-perm-aware", "perm-ignoring", "template-separable",
      "row-arith", "col-arith", "row-arith-wrapaware",
      "col-arith-wrapaware", "row-poly2-wrapaware"]
  | "mosaic" => some ["fill-palette0-phrase0", "checkerboard-palette",
      "row-cycle-palette", "phrase-repeat-glyphs", "column-cycle-palette"]
  | "noise-channel-v2" => some ["decode-copy", "surface-rule",
      "priming-follow", "rotate-only", "shift-only", "constant",
      "ignore-ending", "ignore-rotate", "nearest-example", "wrong-code"]
  | "mixed-language-v2" => some ["extraction-copy", "old-dictionary",
      "position-pattern-usual-meanings", "copy-template-first-token",
      "priming-follow", "single-language", "template-memorizer-fixed-values",
      "literal-sentence", "ignore-legend", "precedence",
      "no-separator-restart", "wrong-target-language", "reverse-operators",
      "value-off-by-one"]
  | "crosslingual-invariance-v2" => some ["arithmetic-only-ignore-ending",
      "translation-only", "canonical-dictionary-memorizer", "literal-copy",
      "priming-follow", "single-language-only", "only-ending",
      "ignore-rotate", "ignore-shift", "wrong-target-language"]
  | "noise-distort-letter-v2" => some ["reverse-copy", "literal-copy",
      "memorizer-fixed-params", "dictionary-nearest", "ignore-glyph",
      "ignore-shift", "ignore-symbol", "copy-nearest-example",
      "reverse-example"]
  | _ => none

def isGated (branch : String) : Bool := (baselineNames branch).isSome

def shortcutGateLabel (branch : String) : String :=
  match baselineNames branch with
  | some names => "full:" ++ toString names.length ++
      "-prompt-visible-cheap-baselines:" ++ branch
  | none => "not-gated:no-cheap-baseline-class-defined-for-this-branch;" ++
      "redesign-pending-do-not-read-as-shortcut-gated"

theorem gated_branches_exactly_nine :
    gatedBranches.length = 9 ∧
    ∀ b ∈ gatedBranches, isGated b = true := by decide

theorem baseline_counts :
    (gatedBranches.map (fun b =>
      (baselineNames b).map List.length)) =
      [some 6, some 6, some 4, some 5, some 22, some 10, some 14,
       some 10, some 9] := by decide

/-- Refutation: ungated branches are labelled not-gated, never
    silently treated as gated. -/
theorem refute_ungated_is_gated :
    isGated "noise-channel" = false ∧
    shortcutGateLabel "noise-channel" =
      "not-gated:no-cheap-baseline-class-defined-for-this-branch;redesign-pending-do-not-read-as-shortcut-gated" ∧
    shortcutGateLabel "mosaic" =
      "full:5-prompt-visible-cheap-baselines:mosaic" := by decide

inductive ExtGateOutcome where
  | notGated | admitted | cheapSolved (solvers : List String)
  | unparseable
deriving DecidableEq, Repr

/-- `gate_task` outcome decision: answers are inputs (generators not
    mirrored); zip names with answers, solvers are exact matches;
    parse failure is fail-closed `unparseable`, never admitted. -/
def extGateDecision (branch : String) (ideal : String)
    (answers : Option (List String)) : ExtGateOutcome :=
  match baselineNames branch with
  | none => .notGated
  | some names =>
      match answers with
      | none => .unparseable
      | some ans =>
          let solvers := (names.zip ans).filterMap (fun p =>
            if p.2 == ideal then some p.1 else none)
          if solvers.isEmpty then .admitted else .cheapSolved solvers

theorem ext_gate_unparseable_never_admitted (branch ideal : String)
    (h : isGated branch = true) :
    extGateDecision branch ideal none = .unparseable := by
  unfold extGateDecision isGated at *
  match hb : baselineNames branch with
  | none => simp [hb] at h
  | some names => simp [hb]

theorem refute_ext_gate_admits_solver :
    extGateDecision "mosaic" "IDEAL"
        (some ["x", "IDEAL", "y", "z", "w"]) =
      .cheapSolved ["checkerboard-palette"] ∧
    extGateDecision "unknown-branch" "IDEAL" (some []) = .notGated := by
  decide

end GateDirect

#print axioms GateDirect.admitted_implies_all_conditions
#print axioms GateDirect.batch_admitted_add_rejected
#print axioms GateDirect.cert_accepted_iff_all_stages
#print axioms GateDirect.label_headline_iff_confirmed
#print axioms GateDirect.position_add_allowed_iff_fraction
#print axioms GateDirect.ext_gate_unparseable_never_admitted

-- full axiom audit (every theorem)
#print axioms GateDirect.rulesShareOpt_none_iff
#print axioms GateDirect.refute_zero_rules_share_zero
#print axioms GateDirect.fillViolations_corrupt_fail_closed
#print axioms GateDirect.corrupt_never_admitted
#print axioms GateDirect.refute_cheap_resistance_is_admission
#print axioms GateDirect.refute_broken_always_reported
#print axioms GateDirect.refute_best_is_first_max
#print axioms GateDirect.batch_scored_le_tasks
#print axioms GateDirect.batch_empty_no_data
#print axioms GateDirect.refute_nodata_counts_as_near_miss
#print axioms GateDirect.refute_summary_always_plain
#print axioms GateDirect.confirmed_fields_iff
#print axioms GateDirect.refute_fields_imply_certificate
#print axioms GateDirect.refute_position_half_allowed
#print axioms GateDirect.refute_label_is_evidence
#print axioms GateDirect.refute_weak_labels_confirm
#print axioms GateDirect.refute_percent_truncates
#print axioms GateDirect.refute_cmp_op_total
#print axioms GateDirect.gated_branches_exactly_nine
#print axioms GateDirect.baseline_counts
#print axioms GateDirect.refute_ungated_is_gated
#print axioms GateDirect.refute_ext_gate_admits_solver
