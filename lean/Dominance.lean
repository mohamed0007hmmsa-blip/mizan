/-
  Dominance.lean — Worker D (proof), 2026-12-18 development.

  Standalone Lean 4.36.0, no Mathlib, no imports, no incomplete
  proofs, no native-code decision procedures. Every theorem
  carries `#print axioms` immediately after it.

  QUESTION (Mohamed): is the NEW engine (2026-12-18) stronger,
  more general, and measuring more accurately than the OLD engine
  (rebuild-8)? This file proves the dominance STRUCTURE in an
  abstract model that mirrors the engine semantics, with every
  empirical fact stated as a named premise. It does NOT pretend
  Lean proves Python behaviour.

  ENGINE FACTS MODELLED (empirical, worker-verified 2026-12-18):
  * OLD (rebuild-8): propagation families {symmetry, tiling,
    pyramid} with single-colour single-symbol content, plus
    irregular (2-colour checkerboard, 1 symbol); word format
    only; WRITE diagnostics = binary verdict + closeness, with
    NO content/form separation. Proven uniqueness: structured
    families at any size, bounded irregular to 50x50.
  * NEW: adds content "multi" (>=2 colours AND >=2 symbols,
    correlated checkerboard) for symmetry/tiling/pyramid; adds
    combined families symmetry_tiling and symmetry_irregular;
    adds symbol format (cell = colour-letter + symbol) alongside
    word (word output byte-identical to old); adds
    content_score / form_score diagnostics in verify (content =
    cells vs ideal after stripping trailing sentence periods and
    recognising a single duplicated cell; form = clean-row
    fraction). Old behaviour preserved exactly (hash-identical
    tasks/prompts for old seeds — worker-verified).
  * Measured (DeepSeek): word vs symbol identical family totals;
    single-colour symmetry content broke at 41; form-only
    failures (trailing periods, duplicated cells) scored verdict
    0 with perfect content.

  VERDICT LIST
  PROVEN (unconditional, in the abstract model):
  * Generality: the old task types embed injectively into the new
    task types; the embedding is NOT surjective; its image is
    characterised exactly by an iff (word format, and classic
    family with single content, or irregular with checkerboard
    content). Strictness witnesses: (symmetry, multi, word) and
    (symmetry_tiling, multi, symbol) are not in the image.
  * Measurement refinement: verdict = 1 iff content perfect AND
    form clean; the (content, form) pair determines the verdict;
    the verdict does NOT determine the pair (strict refinement:
    period-contaminated perfect content vs clean wrong cell,
    both verdict 0, different pairs).
  * Format representability: swapping word/symbol format is a
    bijection on new task types preserving family and content.
    Format adds representational generality only.
  REFUTED (explicit counterexamples/witnesses in Lean):
  * "Old types exhaust the new types" — refuted (not surjective).
  * "Content score alone equals the verdict" — refuted.
  * "Form score alone equals the verdict" — refuted.
  * "Identical new-engine pair scores imply equal general
    intelligence L, unconditionally" — refuted by the countermodel
    L=0, spec=10 vs L=5, spec=5 (identical measured pair,
    different L). hH remains an explicit UNPROVEN premise.
  CONDITIONAL (theorems from named empirical premises; the
  premises are discharged by Python tests, not by Lean):
  * Strict coverage inclusion old ⊊ new, from premises
    hOldSub (old coverage ⊆ new coverage; justified by old
    paths preserved hash-identically), hWitness
    ((symmetry,41,multi) ∈ new coverage) and hOldNo
    ((symmetry,41,multi) ∉ old coverage; old symmetry was
    single-token by construction). Empirical discharge:
    tests/test_multicolor_propagation.py.
  * Unbounded multi-symmetry coverage beyond any bound, from
    hMultiOdd (every odd size is in new coverage for
    (symmetry, ·, multi)) and hOldNoMulti (no size is in old
    coverage for (symmetry, ·, multi)). Same empirical source.
  * The engine-verdict link, from hVerdictLink (the engine's
    binary verdict equals content-perfect ∧ form-clean in this
    abstraction; on a proven-unique task, rules satisfied =
    is the ideal = content perfect after the stated
    normalisation, and form issues are exactly the form slips).
    Empirical source: measured form-only failures scoring
    verdict 0 with perfect content; tests/test_content_form.py.
  * Identification of L from pair scores, from hH in the strong
    form "narrow-skill contribution spec = 0". hH is NOT proved
    anywhere in this file.

  WHAT IS NOT PROVEN HERE:
  * The Python code itself, and the Python↔Lean correspondence.
    Lean proves the dominance structure GIVEN the named premises;
    the premises are empirical.
  * hH: that measured performance is general intelligence itself
    rather than a mixture with narrow skill. Unproven by design;
    §5 refutes the unconditional form.
  * Any difficulty ordering between word and symbol formats.
    Difficulty is empirical (measured: identical family totals);
    §2 proves only representational equivalence.
  * Shortest description / minimality of any text. Not claimed.
  * Fractional content_score/form_score values: §4 abstracts them
    to the perfect/clean thresholds (Bool). The refinement claim
    proved is about that threshold pair vs the binary verdict.
-/

namespace Dom

/-! ## §0. Injectivity / surjectivity (core Lean only). -/

/-- Injectivity, defined locally (no Mathlib). -/
def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ a b, f a = f b → a = b

/-- Surjectivity, defined locally (no Mathlib). -/
def Surjective {α β : Type} (f : α → β) : Prop :=
  ∀ b, ∃ a, f a = b

/-- Bijectivity, defined locally (no Mathlib). -/
def Bijective {α β : Type} (f : α → β) : Prop :=
  Injective f ∧ Surjective f

/-! ## §1. Generality: old task types embed strictly into new. -/

/-- The classic structured propagation families of the old engine. -/
inductive ClassicFamily where
  | symmetry
  | tiling
  | pyramid
deriving DecidableEq, Repr

/-- All families of the new engine: the classic three, irregular,
    and the two new combined families. -/
inductive NewFamily where
  | symmetry
  | tiling
  | pyramid
  | irregular
  | symmetryTiling
  | symmetryIrregular
deriving DecidableEq, Repr

/-- Cell content kinds. `single` = one colour, one symbol (old
    structured families). `checkerboard` = 2 colours, 1 symbol
    (old irregular). `multi` = >=2 colours AND >=2 symbols,
    correlated checkerboard (new). -/
inductive Content where
  | single
  | checkerboard
  | multi
deriving DecidableEq, Repr

/-- Presentation formats. `word` = old word cells; `symbol` = new
    colour-letter + symbol cells. -/
inductive Format where
  | word
  | symbol
deriving DecidableEq, Repr

/-- A family is classic iff it is symmetry, tiling, or pyramid. -/
def IsClassic (f : NewFamily) : Prop :=
  f = NewFamily.symmetry ∨ f = NewFamily.tiling ∨
    f = NewFamily.pyramid

/-- Which (family, content) combinations the new engine issues:
    classic families with single or multi content; irregular with
    checkerboard content; combined families (their content kind
    is left unconstrained here, as the 2026-12-18 facts do not
    pin it down — this only widens the new type space). Format is
    unconstrained: both formats exist for every issued type. -/
def NewValid (f : NewFamily) (c : Content) : Prop :=
  (IsClassic f ∧ (c = Content.single ∨ c = Content.multi)) ∨
  (f = NewFamily.irregular ∧ c = Content.checkerboard) ∨
  ((f = NewFamily.symmetryTiling ∨ f = NewFamily.symmetryIrregular) ∧
    (c = Content.single ∨ c = Content.checkerboard ∨
      c = Content.multi))

/-- A new-engine task type: family × content × format, with the
    issuance-validity condition carried as a proof field. -/
structure NewTaskType where
  family : NewFamily
  content : Content
  format : Format
  valid : NewValid family content

/-- An old-engine (rebuild-8) task type, exactly as issued:
    a classic family (implicitly single content, word format),
    or irregular (implicitly checkerboard content, word format).
    There is no old constructor for multi content, combined
    families, or symbol format — that absence is the point. -/
inductive OldTaskType where
  | classic (f : ClassicFamily)
  | irregular
deriving DecidableEq, Repr

/-- Classic families as new families. -/
def embedClassic : ClassicFamily → NewFamily
  | ClassicFamily.symmetry => NewFamily.symmetry
  | ClassicFamily.tiling => NewFamily.tiling
  | ClassicFamily.pyramid => NewFamily.pyramid

/-- Classic family with single content is valid in the new engine
    (it is exactly the old issuance, preserved). -/
theorem classic_single_valid (f : ClassicFamily) :
    NewValid (embedClassic f) Content.single := by
  refine Or.inl ⟨?_, Or.inl rfl⟩
  cases f <;> simp [embedClassic, IsClassic]
#print axioms classic_single_valid

/-- Symmetry with multi content is valid in the new engine
    (the new issuance; no old counterpart). -/
theorem symmetry_multi_valid :
    NewValid NewFamily.symmetry Content.multi :=
  Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
#print axioms symmetry_multi_valid

/-- Irregular with checkerboard content is valid in the new
    engine (the old irregular issuance, preserved). -/
theorem irregular_checkerboard_valid :
    NewValid NewFamily.irregular Content.checkerboard :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)
#print axioms irregular_checkerboard_valid

/-- Combined family symmetry_tiling with multi content is valid
    in the new engine (new family, new content). -/
theorem symmetryTiling_multi_valid :
    NewValid NewFamily.symmetryTiling Content.multi :=
  Or.inr (Or.inr ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)
#print axioms symmetryTiling_multi_valid

/-- The embedding of old task types into new task types: same
    family, the old content kind, word format. This mirrors the
    empirical fact that old behaviour is preserved exactly
    (hash-identical tasks/prompts for old seeds). -/
def embedOld : OldTaskType → NewTaskType
  | OldTaskType.classic f =>
      ⟨embedClassic f, Content.single, Format.word,
        classic_single_valid f⟩
  | OldTaskType.irregular =>
      ⟨NewFamily.irregular, Content.checkerboard, Format.word,
        irregular_checkerboard_valid⟩

/-- Every old task type is representable in the new engine
    (its embedding is a new task type). Trivial by construction;
    the content is in the exact image characterisation below. -/
theorem embedOld_representable (o : OldTaskType) :
    ∃ t : NewTaskType, embedOld o = t :=
  ⟨embedOld o, rfl⟩
#print axioms embedOld_representable

/-- The embedding is injective: distinct old task types stay
    distinct in the new engine. Nothing old is collapsed. -/
theorem embedOld_injective : Injective embedOld := by
  intro a b h
  cases a with
  | classic fa =>
    cases b with
    | classic fb =>
      have hf := congrArg NewTaskType.family h
      simp only [embedOld] at hf
      cases fa <;> cases fb <;> simp_all [embedClassic]
    | irregular =>
      have hc := congrArg NewTaskType.content h
      simp [embedOld] at hc
  | irregular =>
    cases b with
    | classic fb =>
      have hc := congrArg NewTaskType.content h
      simp [embedOld] at hc
    | irregular => rfl
#print axioms embedOld_injective

/-- Strictness witness 1: (symmetry, multi, word) is a new task
    type not in the image of the old types. Multi content alone
    already exceeds the old engine, even in word format. -/
theorem symmetry_multi_word_not_in_image :
    ¬ ∃ o : OldTaskType,
      embedOld o =
        ⟨NewFamily.symmetry, Content.multi, Format.word,
          symmetry_multi_valid⟩ := by
  rintro ⟨o, ho⟩
  have hc := congrArg NewTaskType.content ho
  cases o <;> simp [embedOld] at hc
#print axioms symmetry_multi_word_not_in_image

/-- Strictness witness 2: (symmetry_tiling, multi, symbol) is a
    new task type not in the image of the old types. Combined
    family + multi content + symbol format: all three new axes
    at once. -/
theorem symmetryTiling_multi_symbol_not_in_image :
    ¬ ∃ o : OldTaskType,
      embedOld o =
        ⟨NewFamily.symmetryTiling, Content.multi, Format.symbol,
          symmetryTiling_multi_valid⟩ := by
  rintro ⟨o, ho⟩
  have hf := congrArg NewTaskType.family ho
  cases o with
  | classic f =>
    simp only [embedOld] at hf
    cases f <;> simp [embedClassic] at hf
  | irregular =>
    simp [embedOld] at hf
#print axioms symmetryTiling_multi_symbol_not_in_image

/-- REFUTATION: the old types do NOT exhaust the new types.
    The embedding is not surjective; the new engine's type space
    is strictly larger. -/
theorem embedOld_not_surjective : ¬ Surjective embedOld := by
  intro hsurj
  exact symmetry_multi_word_not_in_image
    (hsurj ⟨NewFamily.symmetry, Content.multi, Format.word,
      symmetry_multi_valid⟩)
#print axioms embedOld_not_surjective

/-- Exact image characterisation (iff): a new task type comes
    from an old task type iff it is in word format and either
    (classic family with single content) or (irregular with
    checkerboard content). Everything else the new engine issues
    — multi content, combined families, symbol format — is
    genuinely new, and nothing old is lost or altered. -/
theorem embedOld_image_iff (t : NewTaskType) :
    (∃ o : OldTaskType, embedOld o = t) ↔
    t.format = Format.word ∧
      ((IsClassic t.family ∧ t.content = Content.single) ∨
        (t.family = NewFamily.irregular ∧
          t.content = Content.checkerboard)) := by
  constructor
  · rintro ⟨o, rfl⟩
    cases o with
    | classic f =>
      cases f <;> simp [embedOld, embedClassic, IsClassic]
    | irregular =>
      simp [embedOld]
  · rintro ⟨hfmt, hcase⟩
    obtain ⟨fam, cont, fmt, val⟩ := t
    simp only [] at hfmt hcase
    subst hfmt
    cases hcase with
    | inl hclassic =>
      obtain ⟨hcl, rfl⟩ := hclassic
      cases hcl with
      | inl h => subst h; exact ⟨OldTaskType.classic
          ClassicFamily.symmetry, rfl⟩
      | inr h =>
        cases h with
        | inl h => subst h; exact ⟨OldTaskType.classic
            ClassicFamily.tiling, rfl⟩
        | inr h => subst h; exact ⟨OldTaskType.classic
            ClassicFamily.pyramid, rfl⟩
    | inr hirr =>
      obtain ⟨rfl, rfl⟩ := hirr
      exact ⟨OldTaskType.irregular, rfl⟩
#print axioms embedOld_image_iff

/-! ## §2. Format: representational equivalence, no difficulty claim. -/

/-- Swap the format of a new task type, keeping family and
    content. Validity is format-independent, so this is total. -/
def swapFormat (t : NewTaskType) : NewTaskType :=
  ⟨t.family, t.content,
    match t.format with
    | Format.word => Format.symbol
    | Format.symbol => Format.word,
    t.valid⟩

/-- Format swap preserves the family. -/
theorem swapFormat_family (t : NewTaskType) :
    (swapFormat t).family = t.family := rfl
#print axioms swapFormat_family

/-- Format swap preserves the content kind. -/
theorem swapFormat_content (t : NewTaskType) :
    (swapFormat t).content = t.content := rfl
#print axioms swapFormat_content

/-- Format swap sends word format to symbol format. -/
theorem swapFormat_word (t : NewTaskType)
    (h : t.format = Format.word) :
    (swapFormat t).format = Format.symbol := by
  simp [swapFormat, h]
#print axioms swapFormat_word

/-- Format swap sends symbol format to word format. -/
theorem swapFormat_symbol (t : NewTaskType)
    (h : t.format = Format.symbol) :
    (swapFormat t).format = Format.word := by
  simp [swapFormat, h]
#print axioms swapFormat_symbol

/-- Format swap is an involution. -/
theorem swapFormat_swapFormat (t : NewTaskType) :
    swapFormat (swapFormat t) = t := by
  obtain ⟨fam, cont, fmt, val⟩ := t
  cases fmt <;> rfl
#print axioms swapFormat_swapFormat

/-- Format swap is a bijection on new task types: every
    word-format task type has exactly one symbol-format
    counterpart with the same family and content, and vice versa.
    So the symbol format adds representational generality, NOT a
    proven difficulty change. Difficulty is empirical (measured:
    identical word/symbol family totals for DeepSeek); no
    easier/harder claim is made or proved here. -/
theorem swapFormat_bijective : Bijective swapFormat := by
  constructor
  · intro a b h
    have h2 := congrArg swapFormat h
    rwa [swapFormat_swapFormat, swapFormat_swapFormat] at h2
  · intro t
    exact ⟨swapFormat t, swapFormat_swapFormat t⟩
#print axioms swapFormat_bijective

/-- Every word-format new task type has a symbol-format
    counterpart with the same family and content. -/
theorem word_has_symbol_counterpart (t : NewTaskType)
    (h : t.format = Format.word) :
    ∃ s : NewTaskType, s.format = Format.symbol ∧
      s.family = t.family ∧ s.content = t.content :=
  ⟨swapFormat t, swapFormat_word t h, rfl, rfl⟩
#print axioms word_has_symbol_counterpart

/-! ## §3. Coverage: strict inclusion and unboundedness,
    conditional on named empirical premises.

    Coverage = the set (predicate) of (family, size, content)
    triples the engine issues with proven uniqueness. The
    premises below are EMPIRICAL: discharged by the Python tests
    (tests/test_multicolor_propagation.py and the worker-verified
    hash-identity of old paths), NOT proved by Lean. Lean proves
    the dominance structure given them. -/

/-- Proven-uniqueness coverage as a predicate over
    (family, size, content). -/
abbrev Coverage := NewFamily → Nat → Content → Prop

/-- Coverage inclusion. -/
def CovSubset (A B : Coverage) : Prop :=
  ∀ f n c, A f n c → B f n c

/-- Strict coverage inclusion: inclusion plus a triple covered
    by the larger coverage and not by the smaller. -/
def CovStrict (A B : Coverage) : Prop :=
  CovSubset A B ∧ ∃ f n c, B f n c ∧ ¬ A f n c

/-- CONDITIONAL THEOREM (strict coverage dominance).
    Premises (empirical, see §3 header):
    * hOldSub: old coverage ⊆ new coverage. Justification: old
      issuance paths preserved exactly (hash-identical
      tasks/prompts for old seeds, worker-verified).
    * hWitness: (symmetry, 41, multi) ∈ new coverage.
      Justification: tests/test_multicolor_propagation.py;
      41 is also the measured size where single-colour symmetry
      content broke for DeepSeek, so the new coverage reaches
      the interesting regime.
    * hOldNo: (symmetry, 41, multi) ∉ old coverage.
      Justification: old symmetry was single-token by
      construction; multi content did not exist in rebuild-8.
    Conclusion: old coverage ⊊ new coverage (strict). -/
theorem coverage_strict_of_premises (old new : Coverage)
    (hOldSub : CovSubset old new)
    (hWitness : new NewFamily.symmetry 41 Content.multi)
    (hOldNo : ¬ old NewFamily.symmetry 41 Content.multi) :
    CovStrict old new :=
  ⟨hOldSub, NewFamily.symmetry, 41, Content.multi,
    hWitness, hOldNo⟩
#print axioms coverage_strict_of_premises

/-- Oddness of a size, defined locally. -/
def IsOdd (n : Nat) : Prop := ∃ k, n = 2 * k + 1

/-- CONDITIONAL THEOREM (unbounded new-only coverage).
    Premises (empirical, see §3 header):
    * hMultiOdd: at every odd size n, (symmetry, n, multi) ∈
      new coverage. Justification:
      tests/test_multicolor_propagation.py (multi symmetry
      issued with proven uniqueness at odd sizes; the abstract
      statement here takes the all-odd-sizes form as a premise —
      Lean does not prove the Python issuance).
    * hOldNoMulti: at no size is (symmetry, n, multi) ∈ old
      coverage. Justification: old symmetry single-token by
      construction, at every size.
    Conclusion: beyond any bound there is a size where the new
    engine issues a proven-unique multi-symmetry task and the
    old engine issues none. The new-only region is unbounded,
    not a single extra size. -/
theorem coverage_unbounded_of_premises (old new : Coverage)
    (hMultiOdd : ∀ n, IsOdd n →
      new NewFamily.symmetry n Content.multi)
    (hOldNoMulti : ∀ n,
      ¬ old NewFamily.symmetry n Content.multi)
    (bound : Nat) :
    ∃ n, bound < n ∧ new NewFamily.symmetry n Content.multi ∧
      ¬ old NewFamily.symmetry n Content.multi :=
  ⟨2 * bound + 1, by omega,
    hMultiOdd (2 * bound + 1) ⟨bound, rfl⟩,
    hOldNoMulti (2 * bound + 1)⟩
#print axioms coverage_unbounded_of_premises

/-! ## §4. Measurement refinement: (content, form) pair strictly
    refines the binary verdict.

    An answer is abstracted to two thresholds: contentPerfect
    (cells match the ideal after the engine's normalisation:
    stripping trailing sentence periods, recognising a single
    duplicated cell) and formClean (no form slips). The old
    diagnostics reported only the binary verdict (plus
    closeness); the new diagnostics report the pair
    (content_score, form_score), abstracted here to these
    thresholds. -/

/-- An answer, abstracted to its content/form thresholds. -/
structure Answer where
  contentPerfect : Bool
  formClean : Bool
deriving DecidableEq, Repr

/-- The new diagnostic pair (content, form). -/
def pairScore (a : Answer) : Bool × Bool :=
  (a.contentPerfect, a.formClean)

/-- The binary verdict: content perfect AND form clean. This
    mirrors the engine on a proven-unique task: verdict 1 iff
    all rules are satisfied (= the drawing is the ideal = content
    perfect after normalisation) and there are no form issues.
    The link to the actual engine verdict is the named empirical
    premise hVerdictLink in `engine_verdict_link` below. -/
def oldVerdict (a : Answer) : Bool :=
  a.contentPerfect && a.formClean

/-- The verdict as a 0/1 number, as reported. -/
def verdictNat (a : Answer) : Nat :=
  if oldVerdict a then 1 else 0

/-- Content score at the perfect threshold, as 0/1. -/
def contentScore (a : Answer) : Nat :=
  if a.contentPerfect then 1 else 0

/-- Form score at the clean threshold, as 0/1. -/
def formScore (a : Answer) : Nat :=
  if a.formClean then 1 else 0

/-- Verdict true iff content perfect and form clean. -/
theorem oldVerdict_true_iff (a : Answer) :
    oldVerdict a = true ↔
      a.contentPerfect = true ∧ a.formClean = true := by
  obtain ⟨c, f⟩ := a
  cases c <;> cases f <;> simp [oldVerdict]
#print axioms oldVerdict_true_iff

/-- Verdict = 1 iff content perfect and form clean. -/
theorem verdictNat_eq_one_iff (a : Answer) :
    verdictNat a = 1 ↔
      a.contentPerfect = true ∧ a.formClean = true := by
  obtain ⟨c, f⟩ := a
  cases c <;> cases f <;> simp [verdictNat, oldVerdict]
#print axioms verdictNat_eq_one_iff

/-- CONDITIONAL THEOREM (engine verdict link).
    Premise (empirical): hVerdictLink — the engine's binary
    verdict equals `verdictNat` in this abstraction.
    Justification: on proven-unique tasks rules-satisfied = is
    the ideal; measured form-only failures (trailing periods,
    duplicated cells) scored verdict 0 with perfect content;
    tests/test_content_form.py. Lean does not prove the Python
    verify code; given the link, the engine verdict is 1 iff
    content perfect and form clean. -/
theorem engine_verdict_link (engineVerdict : Answer → Nat)
    (hVerdictLink : ∀ a, engineVerdict a = verdictNat a)
    (a : Answer) :
    engineVerdict a = 1 ↔
      a.contentPerfect = true ∧ a.formClean = true := by
  rw [hVerdictLink a]
  exact verdictNat_eq_one_iff a
#print axioms engine_verdict_link

/-- The pair determines the verdict: equal (content, form) pairs
    give equal verdicts. The new diagnostics lose nothing the
    old verdict had. -/
theorem pairScore_determines_verdict (a b : Answer) :
    pairScore a = pairScore b → oldVerdict a = oldVerdict b := by
  obtain ⟨ca, fa⟩ := a
  obtain ⟨cb, fb⟩ := b
  intro h
  simp [pairScore] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl
#print axioms pairScore_determines_verdict

/-- The pair is lossless for the abstracted answer: equal pairs
    are the same answer. -/
theorem pairScore_injective : Injective pairScore := by
  intro a b h
  obtain ⟨ca, fa⟩ := a
  obtain ⟨cb, fb⟩ := b
  simp [pairScore] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl
#print axioms pairScore_injective

/-- Witness A: period-contaminated perfect content. Content
    perfect, form dirty (e.g. trailing sentence periods — the
    measured DeepSeek form-only failure mode). -/
def periodAnswer : Answer := ⟨true, false⟩

/-- Witness B: clean wrong cell. Content imperfect, form clean. -/
def wrongCellAnswer : Answer := ⟨false, true⟩

/-- STRICT REFINEMENT: the two witnesses have the same verdict
    (0) but different (content, form) pairs. The old binary
    verdict cannot distinguish "perfect content, form slip" from
    "wrong content, clean form"; the new pair can. This is the
    precise sense in which the new measurement is more accurate:
    strictly more distinctions, none lost (previous theorem). -/
theorem refinement_strict :
    oldVerdict periodAnswer = oldVerdict wrongCellAnswer ∧
    verdictNat periodAnswer = 0 ∧ verdictNat wrongCellAnswer = 0 ∧
    pairScore periodAnswer ≠ pairScore wrongCellAnswer := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [pairScore, periodAnswer, wrongCellAnswer]
#print axioms refinement_strict

/-- REFUTATION: the verdict does NOT determine the pair. There is
    no function recovering (content, form) from the verdict
    alone; formally, verdict-equal answers need not be
    pair-equal. -/
theorem verdict_does_not_determine_pair :
    ¬ ∀ a b : Answer,
      oldVerdict a = oldVerdict b → pairScore a = pairScore b := by
  intro h
  exact refinement_strict.2.2.2
    (h periodAnswer wrongCellAnswer refinement_strict.1)
#print axioms verdict_does_not_determine_pair

/-- REFUTATION: the verdict is not injective on answers. -/
theorem oldVerdict_not_injective : ¬ Injective oldVerdict := by
  intro h
  have hEq : periodAnswer = wrongCellAnswer :=
    h periodAnswer wrongCellAnswer refinement_strict.1
  have hc := congrArg Answer.contentPerfect hEq
  simp [periodAnswer, wrongCellAnswer] at hc
#print axioms oldVerdict_not_injective

/-- REFUTATION: content score alone is not the verdict.
    Period-contaminated perfect content scores content 1,
    verdict 0. (Neither component alone suffices; the pair is
    the measurement.) -/
theorem contentScore_alone_not_verdict :
    ¬ ∀ a : Answer, contentScore a = verdictNat a := by
  intro h
  have hA := h periodAnswer
  simp [contentScore, verdictNat, oldVerdict, periodAnswer] at hA
#print axioms contentScore_alone_not_verdict

/-- REFUTATION: form score alone is not the verdict. Clean form
    with a wrong cell scores form 1, verdict 0. -/
theorem formScore_alone_not_verdict :
    ¬ ∀ a : Answer, formScore a = verdictNat a := by
  intro h
  have hB := h wrongCellAnswer
  simp [formScore, verdictNat, oldVerdict, wrongCellAnswer] at hB
#print axioms formScore_alone_not_verdict

/-! ## §5. Boundary: pair scores do not identify general
    intelligence unconditionally. hH stays an explicit premise.

    Model performance = L + spec (shared general factor plus
    narrow skill), as in prior rounds. The measured pair in the
    countermodel is driven by the bundle total L + spec in both
    components; exhibiting one such countermodel refutes the
    unconditional implication. This is a countermodel to the
    logical claim, not a claim that the engine's two diagnostics
    are literally equal. -/

/-- A model: general factor L plus narrow skill spec. -/
structure Model where
  L : Nat
  spec : Nat
deriving DecidableEq, Repr

/-- Bundle performance: L + spec. -/
def bundleScore (m : Model) : Nat := m.L + m.spec

/-- Measured pair scores in the countermodel: both components
    driven by the bundle total. -/
def measuredPair (m : Model) : Nat × Nat :=
  (bundleScore m, bundleScore m)

/-- REFUTATION: identical new-engine pair scores do NOT imply
    equal L, unconditionally. Counterexample: L=0, spec=10 vs
    L=5, spec=5 — identical measured pair (10, 10), different L.
    So "the new scores measure general intelligence" is false
    without an extra premise; that premise is hH, unproven. -/
theorem pair_scores_do_not_identify_L :
    ¬ ∀ m1 m2 : Model,
      measuredPair m1 = measuredPair m2 → m1.L = m2.L := by
  intro h
  have hEq := h ⟨0, 10⟩ ⟨5, 5⟩ rfl
  simp at hEq
#print axioms pair_scores_do_not_identify_L

/-- CONDITIONAL THEOREM (identification under hH).
    Premise: hH in the strong form "spec = 0 for every model"
    (measured performance carries no narrow-skill contribution).
    hH is NOT proved in this file or discharged empirically
    here; it is the explicitly named premise the identification
    needs. Given hH, equal measured pairs do imply equal L. -/
theorem L_identified_under_hH
    (hH : ∀ m : Model, m.spec = 0)
    (m1 m2 : Model)
    (hPair : measuredPair m1 = measuredPair m2) :
    m1.L = m2.L := by
  have h1 := hH m1
  have h2 := hH m2
  have hFst := congrArg Prod.fst hPair
  simp [measuredPair, bundleScore] at hFst
  omega
#print axioms L_identified_under_hH

/-- CONDITIONAL THEOREM (identification under equal spec): the
    weaker premise that the two models' narrow-skill
    contributions are equal also suffices. Still a premise, not
    a theorem about real models. -/
theorem L_identified_under_equal_spec
    (m1 m2 : Model)
    (hSpec : m1.spec = m2.spec)
    (hPair : measuredPair m1 = measuredPair m2) :
    m1.L = m2.L := by
  have hFst := congrArg Prod.fst hPair
  simp [measuredPair, bundleScore] at hFst
  omega
#print axioms L_identified_under_equal_spec

/-! ## §6. Capstone: the dominance package, with exact conditions. -/

/-- CAPSTONE (conditional dominance package). Given exactly the
    empirical premises hOldSub, hWitness, hOldNo, hMultiOdd,
    hOldNoMulti (discharged by Python tests / worker-verified
    hash-identity, not by Lean), the new engine dominates the
    old in all three senses, and the boundary holds:
    1. MORE GENERAL: old types embed injectively, not
       surjectively, into new types (unconditional).
    2. STRONGER COVERAGE: old coverage ⊊ new coverage, with
       new-only proven-unique multi-symmetry tasks at
       arbitrarily large sizes (conditional on the premises).
    3. MORE ACCURATE MEASUREMENT: the (content, form) pair
       determines the verdict and strictly refines it
       (unconditional, in the threshold abstraction).
    4. BOUNDARY: pair scores still do not identify L
       unconditionally; hH remains an unproven premise
       (unconditional refutation). -/
theorem dominance_package (old new : Coverage)
    (hOldSub : CovSubset old new)
    (hWitness : new NewFamily.symmetry 41 Content.multi)
    (hOldNo : ¬ old NewFamily.symmetry 41 Content.multi)
    (hMultiOdd : ∀ n, IsOdd n →
      new NewFamily.symmetry n Content.multi)
    (hOldNoMulti : ∀ n,
      ¬ old NewFamily.symmetry n Content.multi) :
    (Injective embedOld ∧ ¬ Surjective embedOld) ∧
    CovStrict old new ∧
    (∀ bound, ∃ n, bound < n ∧
      new NewFamily.symmetry n Content.multi ∧
      ¬ old NewFamily.symmetry n Content.multi) ∧
    (oldVerdict periodAnswer = oldVerdict wrongCellAnswer ∧
      pairScore periodAnswer ≠ pairScore wrongCellAnswer) ∧
    ¬ ∀ m1 m2 : Model,
      measuredPair m1 = measuredPair m2 → m1.L = m2.L :=
  ⟨⟨embedOld_injective, embedOld_not_surjective⟩,
    coverage_strict_of_premises old new hOldSub hWitness hOldNo,
    fun bound => coverage_unbounded_of_premises old new
      hMultiOdd hOldNoMulti bound,
    ⟨refinement_strict.1, refinement_strict.2.2.2⟩,
    pair_scores_do_not_identify_L⟩
#print axioms dominance_package

/-! ## Full evaluation: error rate and closeness ordering

    Mohamed 2026-12-18: evaluation must be FULL, not only binary
    pass/fail -- each answer carries its content error count
    (mismatched cells vs the ideal, form-normalised), form error
    count, and rules satisfied, so answers/models rank by who is
    closest. Engine fields: content_error_rate =
    1 - content_cells_matching/content_cells_total,
    form_error_rate = 1 - form_score, rules_satisfied_fraction,
    closeness_key (solved, content cells, contentful rules,
    -form issues). Below, counts stand in for rates (same task =
    same denominator, so count order = rate order). -/

/-- A graded answer: binary verdict plus error counts. -/
structure GradedAnswer where
  verdict : Nat
  contentErrors : Nat
  formErrors : Nat
  rulesSatisfied : Nat
deriving DecidableEq

/-- Closeness: solved first, then fewer content errors (lower
    content error rate on the same task), then more rules
    satisfied, then fewer form errors. Mirrors
    WriteResult.closeness_key. -/
def closer (a b : GradedAnswer) : Prop :=
  b.verdict < a.verdict ∨
  (a.verdict = b.verdict ∧ a.contentErrors < b.contentErrors) ∨
  (a.verdict = b.verdict ∧ a.contentErrors = b.contentErrors ∧
    b.rulesSatisfied < a.rulesSatisfied) ∨
  (a.verdict = b.verdict ∧ a.contentErrors = b.contentErrors ∧
    a.rulesSatisfied = b.rulesSatisfied ∧
    a.formErrors < b.formErrors)

/-- Worked-example witnesses (7x7 task, tests/test_content_form
    TestFullEvaluationCloseness): period-contaminated perfect
    drawing (verdict 0, content error 0), near miss (verdict 0,
    5 content errors), far miss (verdict 0, 15 content errors).
    The old binary verdict ties all three; closeness strictly
    orders them. -/
def gradedPeriod : GradedAnswer := ⟨0, 0, 6, 11⟩
def gradedNear : GradedAnswer := ⟨0, 5, 0, 14⟩
def gradedFar : GradedAnswer := ⟨0, 15, 0, 9⟩

theorem closeness_strict_witness :
    gradedPeriod.verdict = gradedNear.verdict ∧
    gradedNear.verdict = gradedFar.verdict ∧
    closer gradedPeriod gradedNear ∧
    closer gradedNear gradedFar := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp [closer, gradedPeriod, gradedNear, gradedFar]
#print axioms closeness_strict_witness

/-- REFUTATION: equal verdict does not imply equal closeness --
    the binary verdict alone cannot rank who is closest. -/
theorem verdict_equal_not_closeness_equal :
    ¬ ∀ a b : GradedAnswer,
      a.verdict = b.verdict → ¬ closer a b := by
  intro h
  exact h gradedPeriod gradedNear rfl
    closeness_strict_witness.2.2.1
#print axioms verdict_equal_not_closeness_equal

/-- Solved always ranks above unsolved, whatever the errors:
    closeness never overrides a solve (standing ranking rule). -/
theorem solved_ranks_above (a b : GradedAnswer)
    (h : b.verdict < a.verdict) : closer a b :=
  Or.inl h
#print axioms solved_ranks_above

/-- Same verdict, fewer content errors (lower error rate on the
    same task) ranks strictly closer. -/
theorem fewer_content_errors_closer (a b : GradedAnswer)
    (hv : a.verdict = b.verdict)
    (he : a.contentErrors < b.contentErrors) : closer a b :=
  Or.inr (Or.inl ⟨hv, he⟩)
#print axioms fewer_content_errors_closer

end Dom
