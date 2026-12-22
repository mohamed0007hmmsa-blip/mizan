import Foundation
import AdaptiveDifficulty
import BayesSelect
import AuditConditional
import AxesCardinality
import Bridge
import BundleJoint
import CappedScores
import CodeCertificate
import ComplexityMechanisms
import ConfigurableScoring
import CustomQuestions
import DescriptionDSL
import DescriptionEconomy
import DiverseGeneration
import Dominance
import EngineVerification
import ErrorPatternAttack
import EvaluationSoundness
import FinalTraining
import Fluctuation
import GeneralTheorems
import GeneralWitnessKernel
import GeneralTrainingNecessity
import Identification
import ConditionalIdentification
import InferKernel
import Infinitude
import Leaderboard
import LetterDistortion
import MeasurementAnalysis
import ManualTests
import MemorizationCollapse
import ThinkingTrace
import MixedLanguage
import MosaicExplosion
import NecessaryGate
import NestedAttack
import NoiseChannel
import Propagation
import RelationalRules
import RedCounterexamples
import RustCorrespondence
import SeedCoverage
import SeedDistinctness
import SemanticDrawing
import SymbolLanguage
import UnboundedEngine
import UniqueAdmission
import Uniqueness
import AttackBounds
import SyndromeWitness
import DualCycleWitness
import UnifiedDeviationWitness
import RowMerge
import FairnessArchitecture
import GrandProof
import DifficultyLadder
import BridgeTheory
import TransferChain
import TransformerProcessor
import ReasoningVsMemorization
import ExplosionCascade

/-
  Master.lean — the unified Mizan proof (2026-12-18).

  This module imports 63 of the 65 other proof files, including
  AttackBounds, SyndromeWitness, DualCycleWitness,
  UnifiedDeviationWitness, ConditionalIdentification, RowMerge,
  FairnessArchitecture and the theory files integrated 2026-12-21
  (GrandProof, DifficultyLadder, BridgeTheory, TransferChain,
  TransformerProcessor, ReasoningVsMemorization, ExplosionCascade),
  and composes
  their strongest results into ONE master theorem, so the whole
  theory is checked as a single linked structure instead of
  as isolated files. Shared helpers live once in Foundation.lean;
  each family file proves its own point once; this file only
  composes — it proves no point a second time.

  Honest scope, unchanged by composition: the components are
  theorems about explicit mathematical models of the engine and
  of measurement. The master theorem keeps every premise visible
  (derived rules, propagator soundness/contracting, certification,
  channel bounds, and the hH core `Idn.hHCore`). In particular it
  does NOT prove that engine performance IS general intelligence:
  the boundary component proves no finite in-engine evidence
  package eliminates that premise. Composition strengthens
  linkage and checkability, not the claim.

  The two remaining modules sit ABOVE this one and are compiled
  after it by build.sh: GeneralizedProof imports Master (composing
  it with the integrated theory files), and DefinitionsIntegrated
  imports GeneralizedProof. Master must not import them back
  (that would be a cycle).

  Build: ./build.sh in this directory (Foundation first, then
  every module with LEAN_PATH, Master, then GeneralizedProof and
  DefinitionsIntegrated last; fails on any sorryAx in any output).
-/

namespace MizanMaster

/-- THE MASTER THEOREM. One conjunction, eight components:

1. Engine correctness at every size: the generated ideal
   satisfies every rule derived from it, for all w, h.
2. Certified uniqueness at every size: a sound, contracting
   propagator whose loop certifies singletons forces exactly
   one solution (the ideal).
3. Verdict exactness: verdict = 1 iff reply = ideal and the
   form is clean.
4. Infinite task space: any finite list of tasks misses a
   generated family member; no uniform size bound exists.
5. Strict distinctness: strict acceptance emits a pairwise
   distinct battery from any candidate stream.
6. Conditional identification: with shortcut, memorization and
   noise channels bounded and the hH core assumed, the score
   pins the latent factor L within the exact channel sum.
7. The hH boundary: for any channel bounds and any gap D,
   two models agree on every channel observation and the score
   yet differ in L by D — no finite evidence package inside
   the model class eliminates hH.
8. Necessary gate: failing far below threshold forces low L
   or a very negative specific component, while passing alone
   does not certify L (necessary, not sufficient). -/
theorem mizan_master :
    (∀ (w h : Nat) (ideal : UnboundedEngine.Drawing)
        (rules : List UnboundedEngine.Rule),
        ideal.length = w * h →
        (∀ r ∈ rules, UnboundedEngine.Derived ideal r) →
        ∀ r ∈ rules, UnboundedEngine.Satisfies r ideal)
    ∧ (∀ (w h : Nat) {P : UnboundedEngine.Step}
          {Sat : UnboundedEngine.Asg → Prop}
          {ideal c : UnboundedEngine.Asg} {D0 : UnboundedEngine.Dom},
          UnboundedEngine.Sound (w * h) P Sat →
          UnboundedEngine.MeasureContracting (w * h) P →
          Sat ideal →
          UnboundedEngine.Certified (w * h)
            (UnboundedEngine.runLoop P
              (UnboundedEngine.measure (w * h) D0 + 1) D0) c →
          Sat c →
          (∀ i, i < w * h → c i = ideal i) →
          Sat ideal ∧ ∀ b, Sat b →
            UnboundedEngine.Mem (w * h) b D0 →
            ∀ i, i < w * h → b i = ideal i)
    ∧ (∀ (reply ideal : UnboundedEngine.Drawing) (formIssues : Nat),
          UnboundedEngine.verdict reply ideal formIssues = 1 ↔
            reply = ideal ∧ formIssues = 0)
    ∧ ((∀ tasks : List Inf.CTask, ∃ n : Nat, Inf.family n ∉ tasks)
        ∧ ¬ ∃ B, ∀ t : UnboundedEngine.GeneratedTask,
            t.w * t.h ≤ B)
    ∧ (∀ {α : Type} [DecidableEq α] (candidates : List α),
          (SeedDistinctness.strictBuild [] candidates).Nodup)
    ∧ (∀ (x : Idn.Model) (ε1 ε2 ε3 : Rat),
          0 ≤ x.a → x.a ≤ ε1 →
          0 ≤ x.m → x.m ≤ ε2 →
          -ε3 ≤ x.n → x.n ≤ ε3 →
          Idn.hHCore x →
          Idn.score x - (ε1 + ε2 + ε3) ≤ x.L ∧
            x.L ≤ Idn.score x + ε3)
    ∧ (∀ (ε1 ε2 ε3 D : Rat), 0 ≤ ε1 → 0 ≤ ε2 → 0 ≤ ε3 →
          ∃ x y : Idn.Model,
            0 ≤ x.a ∧ x.a ≤ ε1 ∧ 0 ≤ x.m ∧ x.m ≤ ε2 ∧
            -ε3 ≤ x.n ∧ x.n ≤ ε3 ∧
            0 ≤ y.a ∧ y.a ≤ ε1 ∧ 0 ≤ y.m ∧ y.m ≤ ε2 ∧
            -ε3 ≤ y.n ∧ y.n ≤ ε3 ∧
            Idn.score x = Idn.score y ∧ y.L - x.L = D ∧
            ¬ Idn.hHCore x)
    ∧ (∀ (T d : Rat),
          (∀ x : Gate.Model, Gate.score x < T - d →
            x.L < T ∨ x.spec < -d) ∧
          (∃ x : Gate.Model, x.L = 0 ∧ T ≤ Gate.score x)) :=
  ⟨UnboundedEngine.generator_ideal_correct_all_sizes,
   fun w h {_P} {_Sat} {_ideal} {_c} {_D0} hs hc hideal hcert hcSat hcIdeal =>
     UnboundedEngine.certified_exactly_one_all_sizes w h
       hs hc hideal hcert hcSat hcIdeal,
   UnboundedEngine.verdict_eq_one_iff,
   ⟨Inf.task_space_infinite, UnboundedEngine.no_uniform_size_bound⟩,
   SeedDistinctness.strict_battery_pairwise_distinct,
   Idn.combined_identification,
   Idn.boundary_no_finite_package_eliminates_hH,
   Gate.necessary_not_sufficient⟩
#print axioms mizan_master

/-- The gate's cost face, composed: faking a pass across a
breadth of families costs total specific component at least
c per family — breadth is priced, in the same units as the
identification pin above. -/
theorem mizan_master_gate_cost :
    ∀ (L T c B : Rat) (specs : List Rat),
      0 < c → L ≤ T - c →
      (∀ s ∈ specs, T ≤ L + s) →
      Gate.sumRat specs ≤ B →
      c * specs.length ≤ B :=
  Gate.combined_separation
#print axioms mizan_master_gate_cost

/-- Freshness face, composed: a strict battery longer than
everything seen before must contain an unseen task — instance
memorization cannot cover a fresh battery. -/
theorem mizan_master_freshness :
    ∀ {α : Type} [DecidableEq α] (tasks seen : List α),
      tasks.Nodup → seen.length < tasks.length →
      ∃ t ∈ tasks, t ∉ seen :=
  Gate.freshness_beyond_memory
#print axioms mizan_master_freshness

/-- Mosaic explosion/resource face, composed: at 100×100
binary the family exceeds `10^3000` distinct witnesses,
every task has exactly one lawful solution, a table of at
most `10^3000` templates misses a task, the schema solver
solves every task at thinking cost `100 * 100`, and
enumeration covering needs time above `10^3000` under
one-candidate-per-unit accounting.  Resource premises and
refutations (no unconditional hardness, no intelligence
claim) are in MosaicExplosion.lean §7–§11. -/
theorem mizan_master_mosaic_resource (x : Nat) :
    10 ^ 3000
      < (MosaicExplosion.mosaicWitnesses x (100 * 100) 2).length ∧
    (∀ ds ∈ MosaicExplosion.allChoices (100 * 100) 2,
      MosaicExplosion.ExactlyOne
        (fun ys => MosaicExplosion.LawfulDyn 0 x ds ys)) ∧
    (∀ seen : List (List Nat), seen.length ≤ 10 ^ 3000 →
      ∃ ds ∈ MosaicExplosion.allChoices (100 * 100) 2,
        MosaicExplosion.buildDyn 0 x ds ∉ seen) ∧
    (∃ solver : List Nat → List Nat,
      ∀ ds ∈ MosaicExplosion.allChoices (100 * 100) 2,
        MosaicExplosion.LawfulDyn 0 x ds (solver ds) ∧
        MosaicExplosion.schemaCost ds = 100 * 100) ∧
    (∀ checked : List (List Nat), ∀ time : Nat,
      (∀ ds ∈ MosaicExplosion.allChoices (100 * 100) 2,
        MosaicExplosion.buildDyn 0 x ds ∈ checked) →
      checked.length ≤ time →
      10 ^ 3000 < time) := by
  obtain ⟨hgt, -, huniq, hbudget, -, hschema, henum⟩ :=
    MosaicExplosion.mosaic_resource_master x
  exact ⟨hgt, huniq, hbudget, hschema, henum⟩
#print axioms mizan_master_mosaic_resource

/-- Executable certificate-checking bridge, composed: the
concrete checker accepts iff reconstruction equals the ideal and
the prompt encodes the recipe; acceptance gives recipe/ideal
uniqueness for a prompt and mutated recipes are rejected.  The
boundaries are composed too: acceptance without injective
encoding does not prove prompt uniqueness, agreement on any
finite test list does not prove an implementation (e.g. a Rust
binary) matches the abstract checker, and a duplicate-free
sample does not prove a sampler non-stereotyped.  Full model,
premises, and refutations are in CodeCertificate.lean. -/
theorem mizan_master_code_certificate :
    (∀ r ideal prompt : List Nat,
      CodeCert.checkCert r ideal prompt = true ↔
        CodeCert.buildGrid r = ideal ∧
          CodeCert.encodeRecipe r = prompt) ∧
    (∀ r r' ideal ideal' prompt : List Nat,
      CodeCert.checkCert r ideal prompt = true →
      CodeCert.checkCert r' ideal' prompt = true →
      r = r' ∧ ideal = ideal') ∧
    (∀ (r r' : List Nat) (ideal : List Nat), r' ≠ r →
      CodeCert.checkCert r' ideal (CodeCert.encodeRecipe r) =
        false) ∧
    ¬ (∀ {R G P : Type} (S : CodeCert.System R G P)
        [DecidableEq G] [DecidableEq P] (r₁ r₂ : R)
        (g₁ g₂ : G) (prompt : P),
        CodeCert.check S r₁ g₁ prompt = true →
        CodeCert.check S r₂ g₂ prompt = true → r₁ = r₂) ∧
    (∀ tests : List (List Nat × List Nat × List Nat),
      ∃ impl : (List Nat × List Nat × List Nat) → Bool,
        (∀ t ∈ tests,
          impl t = CodeCert.checkCert t.1 t.2.1 t.2.2) ∧
        ∃ t, impl t ≠ CodeCert.checkCert t.1 t.2.1 t.2.2) ∧
    (∀ sample : List Nat, sample.Nodup →
      ∃ sampler : Nat → Nat,
        (sample.map sampler).Nodup ∧
        (∀ n, n ∉ sample → sampler n = sample.sum + 1) ∧
        ¬ CodeCert.Inj sampler) := by
  obtain ⟨hiff, huniq, hmut, -, hnoinj, htests, hsample⟩ :=
    CodeCert.code_certificate_master
  exact ⟨hiff, huniq, hmut, hnoinj, htests, hsample⟩
#print axioms mizan_master_code_certificate

/-- Unique-ideal admission gate, composed: every admitted task
in any battery has exactly one rule-passing answer (no
exceptions) under cert soundness + injective prompt encoding +
coverage, verdict 1 against the admitted ideal is exactly
rule-pass, and the boundaries are composed too — the uniqueness
flag alone proves nothing, a verified certificate without
injectivity does not prove uniqueness, and a non-unique task
makes some rule-satisfying answer score verdict 0 against every
choice of ideal.  Full model, premises, and refutations are in
UniqueAdmission.lean. -/
theorem mizan_master_unique_admission :
    (∀ {C P A : Type} (G : UniqueAdmission.Gate C P A),
        UniqueAdmission.CertSound G →
        UniqueAdmission.Inj G.promptOf →
        ∀ (tasks : List (C × P × A)),
        (∀ t ∈ tasks,
          UniqueAdmission.Admitted G t.1 t.2.1 t.2.2 ∧
            UniqueAdmission.CoverageAt G t.2.1) →
        ∀ t ∈ tasks,
          UniqueAdmission.ExactlyOne
            (fun a => UniqueAdmission.Pass G t.2.1 a 0)) ∧
    (∀ {C P A : Type} [DecidableEq A]
        (G : UniqueAdmission.Gate C P A),
        UniqueAdmission.CertSound G →
        UniqueAdmission.Inj G.promptOf → ∀ (c : C) (p : P)
        (ideal : A), UniqueAdmission.Admitted G c p ideal →
        UniqueAdmission.CoverageAt G p →
        ∀ (a : A) (formIssues : Nat),
          UniqueAdmission.verdictAgainst ideal a formIssues = 1 ↔
            UniqueAdmission.Pass G p a formIssues) ∧
    ¬ (∀ {C P A : Type} (G : UniqueAdmission.Gate C P A)
        (c : C) (p : P) (a : A),
        G.claimedUnique c = true → G.satisfies p a →
        ∀ b, G.satisfies p b → b = a) ∧
    ¬ (∀ {C P A : Type} (G : UniqueAdmission.Gate C P A)
        (c : C) (p : P) (ideal : A),
        UniqueAdmission.CertSound G →
        UniqueAdmission.CoverageAt G p →
        UniqueAdmission.Admitted G c p ideal →
        ∀ b, G.satisfies p b → b = ideal) ∧
    (∀ {C P A : Type} [DecidableEq A]
        (G : UniqueAdmission.Gate C P A) (p : P) {a b : A},
        a ≠ b → G.satisfies p a → G.satisfies p b →
        ∀ ideal : A,
        ∃ x, G.satisfies p x ∧ UniqueAdmission.Pass G p x 0 ∧
          UniqueAdmission.verdictAgainst ideal x 0 = 0) :=
  UniqueAdmission.unique_admission_master
#print axioms mizan_master_unique_admission

/-- General witness-first kernel, composed: a certified task in
any modality has exactly one acceptance class, certified
components compose, composed checking cost stays linear, and
the boundaries are composed too — witness alone, fingerprint,
many-to-one rendering, similarity threshold and cheap
generation alone prove none of it.  Full model and refutations
are in GeneralWitnessKernel.lean. -/
theorem mizan_master_general_kernel :
    (∀ {PromptTask Answer : Type}
        (satisfies : PromptTask → Answer → Prop)
        (equiv : Answer → Answer → Prop)
        (task : PromptTask) (witness answer : Answer),
        GeneralKernel.Certified satisfies equiv task witness →
        satisfies task answer → equiv answer witness) ∧
    (∀ (k slack size₁ size₂ steps₁ steps₂ : Nat),
        steps₁ ≤ k * size₁ + slack →
        steps₂ ≤ k * size₂ + slack →
        steps₁ + steps₂ ≤ k * (size₁ + size₂) + 2 * slack) ∧
    (¬ ∀ {PromptTask Answer : Type}
        (satisfies : PromptTask → Answer → Prop)
        (equiv : Answer → Answer → Prop)
        (task : PromptTask) (witness : Answer),
        satisfies task witness →
        GeneralKernel.Certified satisfies equiv task witness) ∧
    (∃ (render : Bool → Unit) (equiv : Bool → Bool → Prop),
        render false = render true ∧ ¬ equiv false true) :=
  ⟨fun _satisfies _equiv _task _witness answer hcert hsat =>
      GeneralKernel.certified_unique_class hcert answer hsat,
   GeneralKernel.compose_cost_linear,
   GeneralKernel.witness_alone_not_uniqueness,
   GeneralKernel.many_to_one_renderer_destroys_uniqueness⟩
#print axioms mizan_master_general_kernel

/-- Error-pattern attack + open-ended escalation, composed:
finite 100% does not locate a ceiling, escalation is unbounded,
pattern counts partition observations, fresh probe seeds are
distinct, and equal scores do not imply equal patterns.  Full
model and refutations are in ErrorPatternAttack.lean. -/
theorem mizan_master_error_pattern_attack :
    (∀ bound : Nat, ∃ level, bound < ErrorPatternAttack.escSize level
      ∧ bound < ErrorPatternAttack.escRules level
      ∧ bound < ErrorPatternAttack.escLength level) ∧
    (∀ n : Nat, ∃ c₁ c₂ : Nat, c₁ ≠ c₂
      ∧ (∀ level ≤ n, ErrorPatternAttack.thresholdPass c₁ level = true)
      ∧ (∀ level ≤ n, ErrorPatternAttack.thresholdPass c₂ level = true)) ∧
    (∀ {α : Type} (p : α → Bool) (xs : List α),
      (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length) ∧
    (∀ (base : Nat) (i j : Nat),
      ErrorPatternAttack.freshSeed base i
        = ErrorPatternAttack.freshSeed base j → i = j) :=
  ⟨ErrorPatternAttack.escalation_unbounded,
   ErrorPatternAttack.finite_perfect_not_ceiling,
   fun p xs => ErrorPatternAttack.pattern_partition p xs,
   fun base i j h => ErrorPatternAttack.freshSeed_injective base i j h⟩
#print axioms mizan_master_error_pattern_attack

/-- Manual user tests with separate criteria, composed: credit
is bounded by the item maximum, the ideal earns exactly the
maximum, threshold bands are monotone with the highest satisfied
band winning, and the boundaries are composed too -- a
user-asserted ideal does not prove uniqueness and equal manual
totals do not imply equal error patterns. Manual results stay
disjoint from headline. Full model and refutations are in
ManualTests.lean. -/
theorem mizan_master_manual_tests :
    (∀ maxPoints candidate : Nat,
      ManualTests.credit maxPoints candidate ≤ maxPoints) ∧
    (∀ maxPoints : Nat,
      ManualTests.credit maxPoints maxPoints = maxPoints) ∧
    (∀ (thresholds : List Nat) {a b : Nat}, a ≤ b →
      ManualTests.earnedBand thresholds a
        ≤ ManualTests.earnedBand thresholds b) ∧
    (∃ (ideal possible maxPoints : Nat), ideal ≠ possible
      ∧ ManualTests.credit maxPoints maxPoints = maxPoints
      ∧ ManualTests.possibleCredit maxPoints 100 = maxPoints) ∧
    (∃ a b : List Nat,
      ManualTests.totalCredit a = ManualTests.totalCredit b ∧ a ≠ b) :=
  ⟨ManualTests.credit_bounded, ManualTests.ideal_earns_max,
   fun thresholds _a _b h => @ManualTests.earned_band_monotone thresholds _ _ h,
   ManualTests.user_ideal_not_unique_proof,
   ManualTests.equal_totals_not_equal_patterns⟩
#print axioms mizan_master_manual_tests

/-- Thinking-pattern tracking and possibility-space checking,
composed: the effective-path slice never exceeds the trace, the
no-good-cut criterion is exactly uniqueness, the triangular
witness chain pins every variable at any size (solution produced
directly with the puzzle), and the boundaries are composed too --
incomplete search and no-ideal consistency do not prove
uniqueness. Full model and refutations in ThinkingTrace.lean. -/
theorem mizan_master_thinking_trace :
    (∀ (keep : Nat → Bool) (steps : List Nat),
      (steps.filter keep).length ≤ steps.length) ∧
    (∀ {α : Type} (P : α → Prop) (w : α),
      (P w ∧ ¬ ∃ x, P x ∧ x ≠ w) ↔ (ThinkingTrace.Unique P ∧ P w)) ∧
    (∀ (w x : Nat → Int), x 0 = w 0 →
      (∀ i, x (i + 1) - x i = w (i + 1) - w i) → ∀ n, x n = w n) ∧
    (∃ P : Nat → Prop, P 0 ∧ ¬ ThinkingTrace.Unique P) ∧
    (∃ (passes : Nat → Prop) (a b : Nat),
      a ≠ b ∧ passes a ∧ passes b) :=
  ⟨ThinkingTrace.slice_length_le, ThinkingTrace.nogood_iff_unique,
   ThinkingTrace.triangular_chain_pins,
   ThinkingTrace.incomplete_search_not_unique,
   ThinkingTrace.no_ideal_consistency_not_unique⟩
#print axioms mizan_master_thinking_trace

/-- Conditional identification, composed (2026-12-21 wiring):
the five-condition pin (certified uniqueness, shortcut +
memorization bounds, diversity cancellation, transfer
similarity, measured hH remainder as explicit unproven
premise) together with its boundaries -- no proper subset of
the five conditions suffices, unconditional identification is
refuted, and conditions (1)-(4) plus equal engine scores do
not pin the target (hH remainder not eliminated). Full model,
tightness and necessity counterexamples are in
ConditionalIdentification.lean. This composition proves none
of the five conditions empirically and does not prove general
capabilities outright. -/
theorem mizan_master_conditional_identification :
    (∀ (x : CondIdn.Model) (εs εm ε3 ε4 ε5 : Rat),
      CondIdn.CertifiedUnique x →
      CondIdn.ShortcutMemBound x εs εm →
      CondIdn.DiversityCancellation x ε3 →
      CondIdn.TransferSimilarity x ε4 →
      CondIdn.MeasuredHHRemainder x ε5 →
      -(εs + εm + ε3 + ε4 + ε5)
        ≤ CondIdn.engineScore x - CondIdn.targetScore x ∧
      CondIdn.engineScore x - CondIdn.targetScore x
        ≤ εs + εm + ε3 + ε4 + ε5) ∧
    (∃ x : CondIdn.Model, ¬ CondIdn.CertifiedUnique x ∧
      CondIdn.ShortcutMemBound x 0 0 ∧
      CondIdn.DiversityCancellation x 0 ∧
      CondIdn.TransferSimilarity x 0 ∧
      CondIdn.MeasuredHHRemainder x 0 ∧
      CondIdn.engineScore x - CondIdn.targetScore x = 10) ∧
    ¬ (∀ x : CondIdn.Model,
      CondIdn.engineScore x = CondIdn.targetScore x) ∧
    (∀ D : Rat, ∃ x y : CondIdn.Model,
      CondIdn.CertifiedUnique x ∧ CondIdn.ShortcutMemBound x 0 0 ∧
      CondIdn.DiversityCancellation x 0 ∧
      CondIdn.TransferSimilarity x 0 ∧
      CondIdn.CertifiedUnique y ∧ CondIdn.ShortcutMemBound y 0 0 ∧
      CondIdn.DiversityCancellation y 0 ∧
      CondIdn.TransferSimilarity y 0 ∧
      CondIdn.engineScore x = CondIdn.engineScore y ∧
      CondIdn.targetScore y - CondIdn.targetScore x = D) :=
  ⟨CondIdn.unified_conditional_identification,
   CondIdn.necessity_certified_uniqueness,
   CondIdn.unconditional_identification_refuted,
   CondIdn.hH_remainder_not_eliminated⟩
#print axioms mizan_master_conditional_identification

/-- Exact row merging, composed (2026-12-21 wiring): merging
candidates by a key through which the penalized score factors
(row vector + cost + shortcut risk, not the row alone), with
lowest-id representatives covering the pool, preserves the
maximum score and some representative is optimal in the whole
pool including tie-break; composed with the boundaries --
row-only keys and near-identical merging are refuted. Full
statements in RowMerge.lean. The Rust canonical key implying
identical rows in floating point is tested, not proven here;
no speedup ratio is a theorem. -/
theorem mizan_master_row_merge :
    (∀ {α : Type} (pool reps : List α) (score key id : α → Nat),
      (∀ a b, key a = key b → score a = score b) →
      (∀ a ∈ pool, ∃ r ∈ reps, key r = key a ∧ id r ≤ id a) →
      (∀ r ∈ reps, r ∈ pool) →
      RowMerge.maxScore (reps.map score)
        = RowMerge.maxScore (pool.map score)) ∧
    (∀ {α : Type} (pool reps : List α) (score key id : α → Nat),
      (∀ a b, key a = key b → score a = score b) →
      (∀ a ∈ pool, ∃ r ∈ reps, key r = key a ∧ id r ≤ id a) →
      (∀ r ∈ reps, r ∈ pool) →
      ∀ {a : α}, RowMerge.Optimal pool score id a →
      ∃ r ∈ reps, RowMerge.Optimal pool score id r) ∧
    (∃ (row score : Nat → Nat) (a b : Nat),
      row a = row b ∧ score a ≠ score b) ∧
    (∃ (row score : Nat → Nat) (a b : Nat),
      row a + 1 = row b ∧ score a ≠ score b) :=
  ⟨fun pool reps score key id hfactor hcover hsub =>
     RowMerge.row_merge_preserves_max pool reps score key id
       hfactor hcover hsub,
   fun {α} pool reps score key id hfactor hcover hsub {a} ha =>
     @RowMerge.exists_optimal_representative α pool reps score key id
       hfactor hcover hsub a ha,
   RowMerge.refute_row_only_key,
   RowMerge.refute_near_identical_merge⟩
#print axioms mizan_master_row_merge

end MizanMaster
