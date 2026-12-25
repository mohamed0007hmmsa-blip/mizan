/-
  AdversarialDirect — direct Lean model of
  `crates/engine-complexity/src/adversarial.rs`
  (Team3 next5, 2026-12-24; partial -> direct upgrade).

  Step-for-step mirror of this file's own logic: default config
  constants, battery options (3x2, red/blue, */#, mode string),
  `task_corruption` check order, the mutant-attack counting
  (variants per cell, current-cell skip, novel-symbol extension
  and whole-symbol swap counting), the six criterion pass
  formulas in `run_adversarial_suite` order, audited/skipped
  budget partition, gap-label deduplication, `fmt_opt`
  no-data rendering, report `passed` (empty criteria never
  pass), and the JSON key order.

  Declared boundaries, named exactly:
  * Sub-mechanisms are inputs, not re-modelled here:
    `fuzz_audit`, `audit_small`, `check_correspondence`,
    `mutate_prompt_attack`, `spec_satisfies_all`,
    `measure_stereotypy`, `generate_tasks` enter as the
    counts/verdicts they return. This file mirrors every
    pass/fail decision adversarial.rs itself makes around
    them — the layer where the historical vacuous-pass bugs
    lived (empty battery passing 6/6, spec errors swallowed
    as "does not satisfy", NaN detail instead of no_data).
  * Detail-string wording is not modelled; the denominators
    and pass formulas are. The differential set parses the
    executed Rust detail strings for the modelled counts.
  * `domain_states = 10^(log10 state space)` is modelled by
    its only use: the budget comparison `states > max`
    (equality audits). The f64 value itself is an input.
  * Model != executed Rust (correspondence is
    differential-tested, not extracted; executed Rust = Lean
    remains 0 segments). A green suite is empirical evidence
    within budgets, never a proof upgrade. No sculpting leaf
    moves; nothing here measures a real model.
-/

import Foundation

namespace AdversarialDirect

/-- Default config: seed 0x5EED, fuzz 44, mutations 400,
    max audit states 60000. -/
def defaultSeed : Nat := 0x5EED
def defaultFuzzCases : Nat := 44
def defaultPromptMutations : Nat := 400
def defaultMaxAuditStates : Nat := 60000

/-- Battery options both modes share: 3 wide, 2 high,
    colours red/blue, symbols */#. Mode is the only difference
    between `small_battery` and `unconstrained_battery`. -/
def batteryWidth : Nat := 3
def batteryHeight : Nat := 2
def batteryColors : List String := ["red", "blue"]
def batterySymbols : List String := ["*", "#"]

/-- `task_corruption` kinds in Rust check order. -/
inductive CorruptionKind where
  | sound | dims | ragged | palette | specError
deriving DecidableEq, Repr

/-- Corruption check order: stated-vs-ideal dims, ragged grid,
    empty palette, spec error on the ideal. First hit wins. -/
def corruptionKind (dimsOk ragged paletteEmpty specErr : Bool) :
    CorruptionKind :=
  if !dimsOk then .dims
  else if ragged then .ragged
  else if paletteEmpty then .palette
  else if specErr then .specError
  else .sound

/-- Mutant variants per cell: empty cell plus every
    colour x symbol pair (symbols already extended with the
    novel symbol in unconstrained mode). -/
def variantsPerCell (colors symbols : Nat) : Nat :=
  1 + colors * symbols

/-- One-cell mutants checked over a w x h grid: every variant
    of every cell except the current content, which is skipped
    exactly once per cell when it is among the variants
    (`currentInVariants` counts those cells). -/
def oneCellMutants (w h colors symbols currentInVariants : Nat) : Nat :=
  w * h * variantsPerCell colors symbols - currentInVariants

/-- Novel symbol is appended iff unconstrained and not already
    in the palette. -/
def extendedSymbols (unconstrained novelPresent : Bool)
    (symbols : Nat) : Nat :=
  if unconstrained && !novelPresent then symbols + 1 else symbols

/-- Whole-symbol novel swaps checked: one per allowed symbol
    actually present in the ideal, unconstrained mode only. -/
def novelSwaps (unconstrained : Bool) (presentSymbols : Nat) : Nat :=
  if unconstrained then presentSymbols else 0

/-- Criterion 1: independent fuzz. Zero cases is no evidence. -/
def critFuzz (fuzzCases : Nat) (fuzzPassed : Bool) : Bool :=
  decide (fuzzCases > 0) && fuzzPassed

/-- Criterion 2: exhaustive audit. Needs audited > 0, no
    mismatches, no corrupt tasks. Skipped-by-budget tasks do
    not fail it, but are counted in the detail. -/
def critAudit (mismatches audited corrupt : Nat) : Bool :=
  decide (mismatches = 0 ∧ audited > 0 ∧ corrupt = 0)

/-- Criterion 3: prompt correspondence on every sound task. -/
def critCorrespondence (failures sound corrupt : Nat) : Bool :=
  decide (failures = 0 ∧ sound > 0 ∧ corrupt = 0)

/-- Criterion 4: prompt mutation on the first sound task.
    No sound task or zero mutations configured never passes. -/
def critMutation (sound mutations : Nat)
    (reportPassed : Bool) : Bool :=
  decide (sound > 0 ∧ mutations > 0) && reportPassed

/-- Criterion 5+6: mutant / domain-extension attack on unique
    tasks. Needs at least one unique task, no counterexamples
    (spec errors on mutants count as counterexamples), no
    corrupt tasks. -/
def critMutant (counterexamples unique corrupt : Nat) : Bool :=
  decide (counterexamples = 0 ∧ unique > 0 ∧ corrupt = 0)

/-- Criterion 7: stereotypy diagnostics. Only a measured
    duplicate rate of exactly 0 over at least 2 sound tasks
    passes; `none` (no data) never passes. -/
def critStereotypy (dupRate : Option Rat) (sound corrupt : Nat) :
    Bool :=
  decide (dupRate = some 0 ∧ sound ≥ 2 ∧ corrupt = 0)

/-- The six criteria in suite order. -/
def criteria (fuzzCases : Nat) (fuzzPassed : Bool)
    (auditMismatches audited : Nat)
    (corrFailures : Nat) (mutations : Nat) (mutationPassed : Bool)
    (counterexamples unique : Nat)
    (dupRate : Option Rat) (sound corrupt : Nat) : List Bool :=
  [critFuzz fuzzCases fuzzPassed,
   critAudit auditMismatches audited corrupt,
   critCorrespondence corrFailures sound corrupt,
   critMutation sound mutations mutationPassed,
   critMutant counterexamples unique corrupt,
   critStereotypy dupRate sound corrupt]

/-- Report `passed`: nonempty criteria, all passed. -/
def reportPassed (cs : List Bool) : Bool :=
  !cs.isEmpty && cs.all id

/-- Budget partition step: a sound task is skipped iff its
    domain states exceed the budget; equality audits. -/
def auditedStep (states maxStates : Nat) : Bool :=
  decide (states ≤ maxStates)

/-- Gap-label deduplication: append only if absent. -/
def addGapLabel (labels : List String) (label : String) :
    List String :=
  if labels.contains label then labels else labels ++ [label]

/-- `fmt_opt`: no data renders `no_data`, never NaN. The
    measured-value formatting itself is Rust float Display,
    an input here; only the none branch is modelled. -/
def fmtOpt (value : Option String) : String :=
  value.getD "no_data"

/-- JSON top-level key order of `to_json`. -/
def jsonKeys : List String :=
  ["passed", "battery_tasks", "audited_tasks", "skipped_tasks",
   "criteria", "fuzz", "stereotypy"]

/-- Criterion names in suite order. -/
def criterionNames : List String :=
  ["independent-semantics-uniqueness-fuzz",
   "generated-tasks-independent-exhaustive",
   "prompt-ast-correspondence",
   "prompt-mutation-attack",
   "one-cell-mutant-and-domain-extension",
   "stereotypy-distribution-diagnostics"]

theorem default_config_anchors :
    defaultSeed = 24301 ∧ defaultFuzzCases = 44 ∧
    defaultPromptMutations = 400 ∧
    defaultMaxAuditStates = 60000 := by decide
#print axioms default_config_anchors

theorem battery_anchors :
    batteryWidth * batteryHeight = 6 ∧
    batteryColors.length = 2 ∧ batterySymbols.length = 2 := by decide
#print axioms battery_anchors

/-- Corruption order: dims masks ragged/palette/spec. -/
theorem corruption_order :
    corruptionKind false true true true = .dims ∧
    corruptionKind true true true true = .ragged ∧
    corruptionKind true false true true = .palette ∧
    corruptionKind true false false true = .specError ∧
    corruptionKind true false false false = .sound := by decide
#print axioms corruption_order

/-- Small battery mutant count: 3x2 grid, 2 colours, 2 symbols,
    current content always among variants: 6*(1+4)-6 = 24. -/
theorem mutant_count_small :
    oneCellMutants 3 2 2 2 6 = 24 ∧
    oneCellMutants 3 2 2 (extendedSymbols true false 2) 6 = 36 ∧
    novelSwaps true 2 = 2 ∧ novelSwaps false 2 = 0 := by decide
#print axioms mutant_count_small

/-- Refutation: unconstrained extension does not double-count
    the novel symbol when it is already in the palette. -/
theorem refute_novel_double_count :
    extendedSymbols true true 3 = 3 ∧
    extendedSymbols false false 2 = 2 := by decide
#print axioms refute_novel_double_count

/-- Empty battery (sound=0, corrupt=0, audited=0, unique=0,
    zero fuzz cases): every criterion fails. This is the
    2026-12-20 vacuous-pass regression, as a theorem. -/
theorem empty_battery_all_fail (mutationPassed : Bool) :
    criteria 0 false 0 0 0 10 mutationPassed 0 0 none 0 0 =
      [false, false, false, false, false, false] := by
  cases mutationPassed <;> decide
#print axioms empty_battery_all_fail

/-- Refutation: criterion 1 alone CAN pass on an empty battery
    when fuzz cases run and pass — the suite as a whole still
    fails because criteria 2,3,5,6 need sound tasks. Fuzz
    evidence is about the semantics, not the battery. -/
theorem refute_fuzz_alone_passes_suite :
    critFuzz 44 true = true ∧
    reportPassed (criteria 44 true 0 0 0 10 true 0 0 (some 0) 0 0) =
      false := by decide
#print axioms refute_fuzz_alone_passes_suite

/-- Zero fuzz cases / zero mutations are no evidence even with
    a passing sub-report. -/
theorem zero_budget_no_evidence :
    critFuzz 0 true = false ∧ critMutation 4 0 true = false ∧
    critMutation 0 400 true = false := by decide
#print axioms zero_budget_no_evidence

/-- Any corrupt task fails criteria 2, 3, 5 and 7 outright,
    however clean the sound remainder is. -/
theorem corrupt_fails_criteria (dup : Option Rat) :
    critAudit 0 4 1 = false ∧ critCorrespondence 0 4 1 = false ∧
    critMutant 0 4 1 = false ∧ critStereotypy dup 4 1 = false := by
  simp [critAudit, critCorrespondence, critMutant, critStereotypy]
#print axioms corrupt_fails_criteria

/-- Stereotypy: no-data never passes; measured zero needs
    at least 2 sound tasks; one task is not a denominator. -/
theorem stereotypy_no_data :
    critStereotypy none 10 0 = false ∧
    critStereotypy (some 0) 1 0 = false ∧
    critStereotypy (some 0) 2 0 = true ∧
    critStereotypy (some 1) 10 0 = false := by decide
#print axioms stereotypy_no_data

/-- Empty criterion list never passes; all-true passes;
    one false fails the report. -/
theorem report_passed_anchors :
    reportPassed [] = false ∧
    reportPassed [true, true] = true ∧
    reportPassed [true, false] = false := by decide
#print axioms report_passed_anchors

/-- Budget boundary: states equal to the cap audit, one above
    skips (counted, never silently dropped). -/
theorem budget_boundary :
    auditedStep 60000 60000 = true ∧
    auditedStep 60001 60000 = false := by decide
#print axioms budget_boundary

/-- Audited + skipped partitions the sound tasks. -/
theorem audit_partition (states : List Nat) (maxStates : Nat) :
    (states.filter (fun s => auditedStep s maxStates)).length +
    (states.filter (fun s => !auditedStep s maxStates)).length =
      states.length := by
  induction states with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : auditedStep s maxStates = true <;>
      simp [h] <;> omega
#print axioms audit_partition

/-- Gap labels stay duplicate-free under repeated adds. -/
theorem gap_label_dedup :
    addGapLabel (addGapLabel [] "a") "a" = ["a"] ∧
    addGapLabel ["a"] "b" = ["a", "b"] := by decide
#print axioms gap_label_dedup

theorem fmt_opt_no_data :
    fmtOpt none = "no_data" ∧ fmtOpt (some "0.50") = "0.50" := by
  decide
#print axioms fmt_opt_no_data

/-- Refutation: a spec error on a mutant is a counterexample,
    not a pass — critMutant with one counterexample fails even
    with unique tasks present and no corrupt tasks. (The old
    `unwrap_or(false)` swallowed exactly this.) -/
theorem refute_spec_error_swallowed :
    critMutant 1 4 0 = false ∧ critMutant 0 0 0 = false := by decide
#print axioms refute_spec_error_swallowed

theorem suite_shape :
    criterionNames.length = 6 ∧ jsonKeys.length = 7 ∧
    (criteria 44 true 0 4 0 400 true 0 4 (some 0) 4 0).length = 6 := by
  decide
#print axioms suite_shape

/-- All-clean inputs pass the whole suite (the formula layer
    does not block a genuinely clean battery). -/
theorem clean_suite_passes :
    reportPassed (criteria 44 true 0 4 0 400 true 0 4 (some 0) 4 0) =
      true := by decide
#print axioms clean_suite_passes

end AdversarialDirect
