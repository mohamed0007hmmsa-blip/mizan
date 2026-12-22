/-
  INTEGRATED INTO PRODUCT 2026-12-21 (heartbeat rung 23:16 Cairo, team A).
  Provenance: copied verbatim below this header from the isolated file
  ~/workspace/mizan-continuous-20261221/teamA-definitions/lean/DefinitionsIntegrated.lean
  (source SHA-256 cb36f2aa0dbfb61da3f2ac35cd25efd4701e4564d3ec1f2014092abaced75c30).
  Reason: 22 cited theorems in proof-map/premise-registry.json.
  Integration proves only that this file is now in the product corpus
  and compiles there; it does not prove any premise true of a real
  model, and it does not prove Rust code equals this Lean model.
-/
/-
DefinitionsIntegrated.lean — دمج تعريفات الذكاء الأحد عشر في البرهان المعمم
(Mohamed, 2026-12-21 17:53 Cairo; teamA-definitions).

Imports the actual generalized proof (GeneralizedProof.generalized_proof,
eight conditions C1..C8 incl. hH as explicit unproven premise C8) and
integrates the 11 definitions of intelligence as threshold predicates
over a capability profile.

HONEST CORE RESULT (and honest kill):
  * The unconditional slogan "covered floor >= t  =>  intelligent under
    every definition" is REFUTED here: a profile with arbitrarily high
    covered floor and zero social component satisfies Mohamed's bundle
    yet fails Gardner at every height (theorem
    covered_floor_not_gardner). Likewise practical/creative/goal/
    rational gaps each kill specific definitions.
  * What survives, proven: floor F reaching t + G, PLUS an explicit
    per-component coverage-gap bound (every definition component
    >= F - G), implies intelligence under EACH of the 11 definitions
    at threshold t (theorem definitions_master), composed with the
    generalized proof's conclusion (theorem integrated_master).
  * The gap bound is exactly where the new empirical leaves live:
    social/practical/creative coverage, interactive-environment goal
    achievement, decision under uncertainty, priors/experience
    measurement (Chollet denominator), Legg-Hutter finite approximation.
    None of those is discharged by this file; they are named, bounded,
    and counted in the sculpting recount (reports/synthesis.md).
  * Implication graph between the 11 definitions is characterized
    completely: 7 positive implications proven; every other ordered
    pair refuted by one of 11 explicit witness profiles, each
    satisfying its own definition (plus exactly its implied ones)
    and failing all the rest. No two definitions are equivalent;
    there is no consensus definition to hide behind (Gottfredson
    statement: 52 signed, 48 refused, of 131 asked — a historical
    fact recorded in the report, not a Lean claim).
  * hH (C8) remains an explicit unproven premise throughout.
-/
import GeneralizedProof

namespace DefsIntegrated

/-- Capability profile, integer-scaled component scores.
    Components are the union of what the 11 definitions demand. -/
structure Profile where
  fluid : Int        -- Gf novel reasoning (Spearman/CHC/Gottfredson/Mutualism/Mohamed)
  crystallized : Int -- Gc knowledge (Spearman/CHC)
  analytical : Int   -- Sternberg/Gottfredson/Mohamed
  creative : Int     -- Sternberg/Mohamed
  practical : Int    -- Sternberg/Gottfredson/Mohamed
  linguistic : Int   -- Spearman/Gardner
  spatial : Int      -- Spearman/CHC/Gardner/Mohamed
  social : Int       -- Gardner only: the classic uncovered gap
  adaptation : Int   -- Piaget/Mohamed
  goal : Int         -- Legg-Hutter universal goal achievement
  efficiency : Int   -- Chollet skill-acquisition efficiency
  rational : Int     -- Russell-Norvig expected-utility rationality
  coupling : Int     -- mutualism / process-overlap bridge coupling
deriving DecidableEq

variable (p : Profile) (t : Int)

/-! ## The 11 definitions as threshold predicates -/

/-- 1. Spearman g: common factor in every task, formalized as a floor
    over fluid/crystallized/spatial/linguistic performance. -/
def Spearman : Prop :=
  t ≤ p.fluid ∧ t ≤ p.crystallized ∧ t ≤ p.spatial ∧ t ≤ p.linguistic
/-- 2. Cattell-Horn-Carroll: broad abilities Gf/Gc/visual-spatial. -/
def CHC : Prop := t ≤ p.fluid ∧ t ≤ p.crystallized ∧ t ≤ p.spatial
/-- 3. Gottfredson et al. 1994 (52 signatories): reason, plan, solve,
    think abstractly, learn quickly/from experience. -/
def Gottfredson : Prop :=
  t ≤ p.fluid ∧ t ≤ p.analytical ∧ t ≤ p.practical ∧ t ≤ p.efficiency
/-- 4. Sternberg triarchic: analytical, creative, practical. -/
def Sternberg : Prop :=
  t ≤ p.analytical ∧ t ≤ p.creative ∧ t ≤ p.practical
/-- 5. Gardner multiple intelligences (linguistic/spatial/social
    slice formalized; musical/bodily/naturalist are further gaps). -/
def Gardner : Prop :=
  t ≤ p.linguistic ∧ t ≤ p.spatial ∧ t ≤ p.social
/-- 6. Piaget: adaptation (assimilation/accommodation balance). -/
def Piaget : Prop := t ≤ p.adaptation
/-- 7. Legg-Hutter: weighted goal achievement over all environments. -/
def LeggHutter : Prop := t ≤ p.goal
/-- 8. Chollet: skill-acquisition efficiency. -/
def Chollet : Prop := t ≤ p.efficiency
/-- 9. Russell-Norvig: rational agent, expected performance measure. -/
def Russell : Prop := t ≤ p.rational
/-- 10. Mutualism / process overlap: coupled processes, no latent g. -/
def Mutualism : Prop := t ≤ p.coupling ∧ t ≤ p.fluid
/-- 11. Mohamed: bundle + meta-thinking + bridges + learning-to-learn,
    weakest-link floor over the bundle. -/
def Mohamed : Prop :=
  t ≤ p.fluid ∧ t ≤ p.analytical ∧ t ≤ p.creative ∧ t ≤ p.adaptation ∧
  t ≤ p.efficiency ∧ t ≤ p.coupling ∧ t ≤ p.practical ∧ t ≤ p.spatial

/-- All eleven at once. -/
def AllDefs : Prop :=
  Spearman p t ∧ CHC p t ∧ Gottfredson p t ∧ Sternberg p t ∧
  Gardner p t ∧ Piaget p t ∧ LeggHutter p t ∧ Chollet p t ∧
  Russell p t ∧ Mutualism p t ∧ Mohamed p t

/-! ## Coverage-gap bound: the named price of each definition

`GapBound p F G`: every component any definition demands is at least
F - G, where F is the covered floor the engine certifies and G >= 0 is
the worst uncovered-component gap. Components NOT covered by the nine
branches (social, practical, creative, interactive goal, uncertainty
decision, efficiency denominator) are exactly where G can be large;
bounding G is empirical work, listed leaf by leaf in the report. -/
def GapBound (F G : Int) : Prop :=
  F - G ≤ p.fluid ∧ F - G ≤ p.crystallized ∧ F - G ≤ p.analytical ∧
  F - G ≤ p.creative ∧ F - G ≤ p.practical ∧ F - G ≤ p.linguistic ∧
  F - G ≤ p.spatial ∧ F - G ≤ p.social ∧ F - G ≤ p.adaptation ∧
  F - G ≤ p.goal ∧ F - G ≤ p.efficiency ∧ F - G ≤ p.rational ∧
  F - G ≤ p.coupling

/-- Definitions master theorem: covered floor reaching t + G, with
    coverage gap at most G, gives intelligence under EACH of the 11
    definitions at threshold t. The bound is explicit: the floor must
    clear the threshold by the whole gap. -/
theorem definitions_master {F G : Int}
    (hgap : GapBound p F G) (hfloor : t + G ≤ F) : AllDefs p t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hgap
  unfold AllDefs Spearman CHC Gottfredson Sternberg Gardner Piaget
    LeggHutter Chollet Russell Mutualism Mohamed
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega

/-- Tightness: the margin G cannot be shaved. If the floor clears t by
    less than the gap, a profile exists meeting the gap bound exactly
    that fails Gardner (social component sits at F - G < t). -/
theorem gap_margin_tight {F G : Int} (hG : 0 ≤ G) (h : F - G < t) :
    ∃ q : Profile, GapBound q F G ∧ ¬ Gardner q t := by
  refine ⟨⟨F, F, F, F, F, F, F, F - G, F, F, F, F, F⟩, ?_, ?_⟩
  · unfold GapBound; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · intro hg; unfold Gardner at hg; have h2 := hg.2.2; dsimp only at h2; omega

/-! ## Integration with the generalized proof

The generalized proof's eight conditions give its conclusion
(identification bound eps1+eps2+eps3+epsH with hH explicit, floor
rises, net benefit, learning time). Composing: if in addition the
certified floor-after reaches t + G (as an integer floor F below it)
and the coverage gap is at most G, then the agent is intelligent
under every one of the 11 definitions at t — modulo exactly C1..C8
and the named gap leaves. Nothing here discharges C8/hH. -/
theorem integrated_master {w : GrandProof.World}
    (hcond : GrandProof.Conditions w)
    {F G : Int} (_hF : (F : Rat) ≤ GrandProof.floorAfter w)
    (hgap : GapBound p F G) (hfloor : t + G ≤ F) :
    GrandProof.Conclusion w ∧ AllDefs p t :=
  ⟨GeneralizedProof.generalized_proof hcond,
   definitions_master p t hgap hfloor⟩

/-- The unconditional form is refuted even with the generalized proof
    in hand: its conclusion alone, without a gap bound, does not
    imply all-definitions intelligence (witness below, independent of
    w). Stated as: AllDefs is not a consequence of floor height. -/
theorem floor_height_alone_not_alldefs :
    ∀ n : Int, 0 < n → ∃ q : Profile,
      Mohamed q n ∧ ¬ Gardner q n ∧ ¬ LeggHutter q n ∧ ¬ Russell q n := by
  intro n hn
  exact ⟨⟨n, 0, n, n, n, 0, n, 0, n, 0, n, 0, n⟩, by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [Gardner, LeggHutter, Russell] <;> omega⟩

/-! ## Positive implications (complete list: 7) -/

theorem spearman_chc (h : Spearman p t) : CHC p t :=
  ⟨h.1, h.2.1, h.2.2.1⟩
theorem gottfredson_chollet (h : Gottfredson p t) : Chollet p t := h.2.2.2
theorem mohamed_gottfredson (h : Mohamed p t) : Gottfredson p t :=
  ⟨h.1, h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.1⟩
theorem mohamed_sternberg (h : Mohamed p t) : Sternberg p t :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.2.1⟩
theorem mohamed_chollet (h : Mohamed p t) : Chollet p t := h.2.2.2.2.1
theorem mohamed_piaget (h : Mohamed p t) : Piaget p t := h.2.2.2.1
theorem mohamed_mutualism (h : Mohamed p t) : Mutualism p t :=
  ⟨h.2.2.2.2.2.1, h.1⟩

/-! ## Separations: 11 witnesses refute every other ordered pair

Each witness scores 10 exactly on its own definition's components
(0 elsewhere), satisfies its definition and precisely the definitions
implied above, and fails all remaining ones. Together with the 7
implications this characterizes the implication graph completely:
7 of 110 ordered pairs hold; 103 are refuted. In particular no two
definitions are equivalent, and Mohamed's bundle — the strongest —
still does not imply Spearman, CHC, Gardner, Legg-Hutter, or Russell
(crystallized/linguistic/social/goal/rational are real gaps). -/

/-- Spearman witness: implies CHC only. -/
def wSpearman : Profile := ⟨10, 10, 0, 0, 0, 10, 10, 0, 0, 0, 0, 0, 0⟩
theorem wSpearman_sep : Spearman wSpearman 10 ∧ CHC wSpearman 10 ∧
    ¬ Gottfredson wSpearman 10 ∧ ¬ Sternberg wSpearman 10 ∧
    ¬ Gardner wSpearman 10 ∧ ¬ Piaget wSpearman 10 ∧
    ¬ LeggHutter wSpearman 10 ∧ ¬ Chollet wSpearman 10 ∧
    ¬ Russell wSpearman 10 ∧ ¬ Mutualism wSpearman 10 ∧
    ¬ Mohamed wSpearman 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wSpearman]

/-- CHC witness: implies nothing else (linguistic gap kills Spearman). -/
def wCHC : Profile := ⟨10, 10, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0⟩
theorem wCHC_sep : CHC wCHC 10 ∧
    ¬ Spearman wCHC 10 ∧ ¬ Gottfredson wCHC 10 ∧ ¬ Sternberg wCHC 10 ∧
    ¬ Gardner wCHC 10 ∧ ¬ Piaget wCHC 10 ∧ ¬ LeggHutter wCHC 10 ∧
    ¬ Chollet wCHC 10 ∧ ¬ Russell wCHC 10 ∧ ¬ Mutualism wCHC 10 ∧
    ¬ Mohamed wCHC 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wCHC]

/-- Gottfredson witness: implies Chollet only. -/
def wGottfredson : Profile := ⟨10, 0, 10, 0, 10, 0, 0, 0, 0, 0, 10, 0, 0⟩
theorem wGottfredson_sep : Gottfredson wGottfredson 10 ∧
    Chollet wGottfredson 10 ∧
    ¬ Spearman wGottfredson 10 ∧ ¬ CHC wGottfredson 10 ∧
    ¬ Sternberg wGottfredson 10 ∧ ¬ Gardner wGottfredson 10 ∧
    ¬ Piaget wGottfredson 10 ∧ ¬ LeggHutter wGottfredson 10 ∧
    ¬ Russell wGottfredson 10 ∧ ¬ Mutualism wGottfredson 10 ∧
    ¬ Mohamed wGottfredson 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wGottfredson]

/-- Sternberg witness: implies nothing else. -/
def wSternberg : Profile := ⟨0, 0, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem wSternberg_sep : Sternberg wSternberg 10 ∧
    ¬ Spearman wSternberg 10 ∧ ¬ CHC wSternberg 10 ∧
    ¬ Gottfredson wSternberg 10 ∧ ¬ Gardner wSternberg 10 ∧
    ¬ Piaget wSternberg 10 ∧ ¬ LeggHutter wSternberg 10 ∧
    ¬ Chollet wSternberg 10 ∧ ¬ Russell wSternberg 10 ∧
    ¬ Mutualism wSternberg 10 ∧ ¬ Mohamed wSternberg 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wSternberg]

/-- Gardner witness: implies nothing else. -/
def wGardner : Profile := ⟨0, 0, 0, 0, 0, 10, 10, 10, 0, 0, 0, 0, 0⟩
theorem wGardner_sep : Gardner wGardner 10 ∧
    ¬ Spearman wGardner 10 ∧ ¬ CHC wGardner 10 ∧
    ¬ Gottfredson wGardner 10 ∧ ¬ Sternberg wGardner 10 ∧
    ¬ Piaget wGardner 10 ∧ ¬ LeggHutter wGardner 10 ∧
    ¬ Chollet wGardner 10 ∧ ¬ Russell wGardner 10 ∧
    ¬ Mutualism wGardner 10 ∧ ¬ Mohamed wGardner 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wGardner]

/-- Piaget witness: implies nothing else. -/
def wPiaget : Profile := ⟨0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0⟩
theorem wPiaget_sep : Piaget wPiaget 10 ∧
    ¬ Spearman wPiaget 10 ∧ ¬ CHC wPiaget 10 ∧
    ¬ Gottfredson wPiaget 10 ∧ ¬ Sternberg wPiaget 10 ∧
    ¬ Gardner wPiaget 10 ∧ ¬ LeggHutter wPiaget 10 ∧
    ¬ Chollet wPiaget 10 ∧ ¬ Russell wPiaget 10 ∧
    ¬ Mutualism wPiaget 10 ∧ ¬ Mohamed wPiaget 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wPiaget]

/-- Legg-Hutter witness: implies nothing else. -/
def wLegg : Profile := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0⟩
theorem wLegg_sep : LeggHutter wLegg 10 ∧
    ¬ Spearman wLegg 10 ∧ ¬ CHC wLegg 10 ∧ ¬ Gottfredson wLegg 10 ∧
    ¬ Sternberg wLegg 10 ∧ ¬ Gardner wLegg 10 ∧ ¬ Piaget wLegg 10 ∧
    ¬ Chollet wLegg 10 ∧ ¬ Russell wLegg 10 ∧ ¬ Mutualism wLegg 10 ∧
    ¬ Mohamed wLegg 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wLegg]

/-- Chollet witness: implies nothing else. -/
def wChollet : Profile := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0⟩
theorem wChollet_sep : Chollet wChollet 10 ∧
    ¬ Spearman wChollet 10 ∧ ¬ CHC wChollet 10 ∧
    ¬ Gottfredson wChollet 10 ∧ ¬ Sternberg wChollet 10 ∧
    ¬ Gardner wChollet 10 ∧ ¬ Piaget wChollet 10 ∧
    ¬ LeggHutter wChollet 10 ∧ ¬ Russell wChollet 10 ∧
    ¬ Mutualism wChollet 10 ∧ ¬ Mohamed wChollet 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wChollet]

/-- Russell witness: implies nothing else. -/
def wRussell : Profile := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0⟩
theorem wRussell_sep : Russell wRussell 10 ∧
    ¬ Spearman wRussell 10 ∧ ¬ CHC wRussell 10 ∧
    ¬ Gottfredson wRussell 10 ∧ ¬ Sternberg wRussell 10 ∧
    ¬ Gardner wRussell 10 ∧ ¬ Piaget wRussell 10 ∧
    ¬ LeggHutter wRussell 10 ∧ ¬ Chollet wRussell 10 ∧
    ¬ Mutualism wRussell 10 ∧ ¬ Mohamed wRussell 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wRussell]

/-- Mutualism witness: implies nothing else. -/
def wMutualism : Profile := ⟨10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10⟩
theorem wMutualism_sep : Mutualism wMutualism 10 ∧
    ¬ Spearman wMutualism 10 ∧ ¬ CHC wMutualism 10 ∧
    ¬ Gottfredson wMutualism 10 ∧ ¬ Sternberg wMutualism 10 ∧
    ¬ Gardner wMutualism 10 ∧ ¬ Piaget wMutualism 10 ∧
    ¬ LeggHutter wMutualism 10 ∧ ¬ Chollet wMutualism 10 ∧
    ¬ Russell wMutualism 10 ∧ ¬ Mohamed wMutualism 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wMutualism]

/-- Mohamed witness: implies Gottfredson, Sternberg, Chollet, Piaget,
    Mutualism — and fails Spearman, CHC, Gardner, Legg-Hutter, Russell.
    The bundle is strongest but not complete: crystallized, linguistic,
    social, goal, rational components are outside it. -/
def wMohamed : Profile := ⟨10, 0, 10, 10, 10, 0, 10, 0, 10, 0, 10, 0, 10⟩
theorem wMohamed_sep : Mohamed wMohamed 10 ∧
    Gottfredson wMohamed 10 ∧ Sternberg wMohamed 10 ∧
    Chollet wMohamed 10 ∧ Piaget wMohamed 10 ∧ Mutualism wMohamed 10 ∧
    ¬ Spearman wMohamed 10 ∧ ¬ CHC wMohamed 10 ∧
    ¬ Gardner wMohamed 10 ∧ ¬ LeggHutter wMohamed 10 ∧
    ¬ Russell wMohamed 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Spearman, CHC, Gottfredson, Sternberg, Gardner, Piaget,
      LeggHutter, Chollet, Russell, Mutualism, Mohamed, wMohamed]

/-! ## Named gaps, formalized as separations

Each new empirical leaf corresponds to a component the nine branches
do not measure, or a denominator/tail they do not observe. -/

/-- Social/practical/creative coverage gap: Spearman+CHC at any height
    with creative = practical = social = 0 fails Sternberg and Gardner.
    Language/spatial branches cannot substitute. -/
theorem covered_not_creative_practical_social (n : Int) (hn : 0 < n) :
    ∃ q : Profile, Spearman q n ∧ CHC q n ∧
      ¬ Sternberg q n ∧ ¬ Gardner q n ∧ ¬ Mohamed q n := by
  exact ⟨⟨n, n, 0, 0, 0, n, n, 0, 0, 0, 0, 0, 0⟩, by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [Sternberg, Gardner, Mohamed] <;> omega⟩

/-- Chollet denominator gap: same acquired skill, different
    priors+experience, different efficiency. Skill alone (what a task
    score sees) does not determine Chollet intelligence; priors and
    experience must be measured. eff = skill*100/(priors+experience). -/
def cholletEff (skill priors experience : Int) : Int :=
  skill * 100 / (priors + experience)
theorem chollet_skill_not_efficiency :
    cholletEff 10 1 1 = 500 ∧ cholletEff 10 50 50 = 10 ∧
    ¬ (100 ≤ cholletEff 10 50 50) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Russell measure gap: rationality is relative to a declared
    performance measure. Same policy, two measures, opposite verdicts;
    an undeclared measure makes the Russell component unmeasurable. -/
theorem russell_measure_dependence :
    ∃ (policyScoreA policyScoreB : Int),
      10 ≤ policyScoreA ∧ ¬ (10 ≤ policyScoreB) :=
  ⟨10, 0, by decide, by decide⟩

/-- Legg-Hutter approximation gap: perfect score on a finite tested
    half of the environment weight, zero on the untested half, gives
    universal score 5 < 10. Finite approximation implies the universal
    definition only with an explicit tail bound. -/
theorem legg_hutter_finite_not_universal :
    (10 + 0) / 2 = 5 ∧ ¬ (10 ≤ (10 + 0) / 2) := by
  constructor <;> decide

/-- With a tail bound it does imply: tested part a, tail part b,
    weights equal, b >= 2t - a  =>  universal (a+b)/2 >= t. -/
theorem legg_hutter_tail_bound {a b : Int} (h : 2 * t - a ≤ b) :
    t ≤ (a + b) / 2 := by omega

/-- Sum hides collapse (floor vs sum, restated for the bundle):
    high sum, failed floor definition. -/
theorem sum_hides_collapse :
    wSternberg.analytical + wSternberg.creative + wSternberg.practical
      = 30 ∧ ¬ Spearman wSternberg 10 := by
  constructor <;> simp [Spearman, wSternberg]

/-! ## Sculpting recount, encoded (no metric gaming)

Before (generalized proof, teamB-conditions): 67 leaves =
20 PROVEN + 4 CODE-TEST + 40 EMPIRICAL + 3 IRREDUCIBLE.
S = (20 + 0.5*4)/67 = 22/67 = 32.8%.

After definitions integration: +1 PROVEN leaf (this file:
definitions_master + integrated_master + complete implication graph,
composition section) and +5 EMPIRICAL leaves the definitions expose:
  D1 social/practical/creative coverage,
  D2 interactive-environment goal achievement,
  D3 decision under uncertainty (declared performance measure),
  D4 priors/experience measurement (Chollet denominator),
  D5 Legg-Hutter finite-approximation tail bound.
Leaf 8.1.3 (definition of the target) is NARROWED — target is now 11
named definitions with explicit gaps, not one stipulation — but per
the strict rules an irreducible leaf never discharges, so it stays.
Total 73 = 21 + 4 + 45 + 3. S = 23/73 = 31.5%: the metric FALLS.
That fall is the honest result: definitions integration exposed
more open empirical surface than it discharged. -/
theorem recount_before : 20 + 4 + 40 + 3 = 67 := by decide
theorem recount_after : 21 + 4 + 45 + 3 = 73 := by decide
/-- Discharged rate falls: 25/73 < 24/67 (cross-multiplied). -/
theorem discharged_rate_falls : 25 * 67 < 24 * 73 := by decide
/-- Weighted S falls: 23/73 < 22/67 (cross-multiplied). -/
theorem weighted_S_falls : 23 * 67 < 22 * 73 := by decide
/-- Irreducibles unchanged at 3; empirical surface grows by 5. -/
theorem irreducible_unchanged_empirical_grows :
    (3 : Nat) = 3 ∧ 45 - 40 = 5 := by decide

#print axioms definitions_master
#print axioms integrated_master
#print axioms floor_height_alone_not_alldefs
#print axioms wMohamed_sep
#print axioms gap_margin_tight

end DefsIntegrated
