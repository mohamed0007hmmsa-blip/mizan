/-
  ConditionalIdentification.lean — Mizan local loop, 2026-12-21 (Team C).

  Question: can the five conditions that a conditional identification
  claim needs be stated in ONE theorem, with each condition shown
  necessary by an explicit counterexample, and the unconditional form
  refuted?

    (1) certified uniqueness of the ideal answer,
    (2) a shortcut/memorization bound,
    (3) a diversity-cancellation bound (family biases nearly cancel
        in the average, rather than pointing the same way),
    (4) transfer similarity (engine-domain specific component close
        to target-domain specific component),
    (5) a measured hH remainder bound.

  HONEST FRAMING (binding): this file does NOT prove that engine
  performance IS general intelligence / قدرات عامة, and it does NOT
  prove condition (5).  Condition (5) is an explicit premise: the
  residual component `u` not covered by conditions (1)-(4) is ASSUMED
  bounded by ε5.  Calling it "measured" names how the premise would
  have to be discharged empirically; no theorem here measures `u`.
  Identification.lean's exact hH core (`u = 0`) is the ε5 = 0 special
  case (theorem `hH_exact_special_case` below), and its boundary
  theorem says no finite in-engine evidence package eliminates that
  premise; `hH_remainder_not_eliminated` below is the same point in
  this file's model class.

  WHAT THE MAIN THEOREM IS: conditional arithmetic inside an explicit
  decomposition model.  The engine score is DEFINED as latent factor
  plus named components, so `unified_conditional_identification` is
  not an empirical discovery; its content is (a) each premise is
  stated on a component that is defined independently of the
  conclusion (uniqueness is a property of the acceptance predicate,
  cancellation is a property of the pair of family biases, transfer
  similarity is a property of the DIFFERENCE of two domain-specific
  components, neither of which need be small), and (b) every premise
  is load-bearing: dropping any one admits a concrete model
  satisfying the other four at ε = 0 whose engine score misses the
  target by 10 (`necessity_*` theorems).  The empirical work —
  showing real tasks/models satisfy (1)-(5) with small ε — is
  outside this file, exactly as in Identification.lean §7.

  Relation to existing files (checked 2026-12-21): Identification.lean
  has shortcut/memorization/noise channel bounds plus the exact hH
  core and a cross-domain agreement lemma, but no certified-uniqueness
  condition, no diversity-cancellation condition, no transfer-
  similarity condition, and no bounded (rather than zero) hH
  remainder in one unified theorem.  Uniqueness theorems exist in
  Uniqueness.lean / UniqueAdmission.lean / GeneralWitnessKernel.lean
  but are not composed into an identification theorem there.  This
  file is self-contained (core Lean only, no imports, no Mathlib) so
  it compiles standalone; it does not import or modify those files.

  Standalone Lean 4.36.0, no sorry, no admit, no native_decide, no
  empirical axioms.  `#print axioms` for the main theorems at the end.
-/

namespace CondIdn

/-! ## §0. The model.

  `L`       latent factor (the shared capability the engine aims at;
            identifying L with real general capability is hH,
            empirical, NOT proven here).
  `s`, `m`  shortcut gain and memorization gain in the engine score.
  `b1`,`b2` family-specific biases of two task families; the score
            averages the families, so what enters the score is the
            mean bias `(b1 + b2) / 2`.  Diversity helps only if the
            biases nearly cancel; equal same-sign biases do not
            cancel at all (`equal_biases_do_not_cancel`).
  `e`, `t`  engine-domain specific component and target-domain
            specific component.  Transfer needs them CLOSE to each
            other, not small (`transfer_similarity_not_smallness`).
  `u`       residual specific component covered by no other
            condition: the hH remainder.
  `bonus`   credit available for an accepted non-ideal answer.
  `ideal`, `answer`, `accepted`: the task's ideal answer, the
            model's answer, and the acceptance predicate (as a Bool
            function).  Ambiguity credit is earned only by an
            accepted answer different from the ideal. -/

structure Model where
  L : Rat
  s : Rat
  m : Rat
  b1 : Rat
  b2 : Rat
  e : Rat
  t : Rat
  u : Rat
  bonus : Rat
  ideal : Nat
  answer : Nat
  accepted : Nat → Bool

/-- Ambiguity credit: nonzero only via an accepted non-ideal answer. -/
def amb (x : Model) : Rat :=
  if x.accepted x.answer && x.answer != x.ideal then x.bonus else 0

/-- Residual family bias after averaging two families. -/
def divRes (x : Model) : Rat := (x.b1 + x.b2) / 2

def engineScore (x : Model) : Rat :=
  x.L + amb x + x.s + x.m + divRes x + x.e + x.u

/-- Target-domain performance: same latent factor, its own specific
    component.  The identification target is this, not L directly;
    pinning L itself needs the extra premise `t = 0`
    (`pins_latent_of_target_is_latent`). -/
def targetScore (x : Model) : Rat := x.L + x.t

/-! ## §1. The five conditions.  Each is a property of named
    components, stated two-sided (the Identification.lean style),
    none of them defined as "the conclusion holds". -/

/-- (1) Certified uniqueness: every accepted answer IS the ideal. -/
def CertifiedUnique (x : Model) : Prop :=
  ∀ y : Nat, x.accepted y = true → y = x.ideal

/-- (2) Shortcut/memorization bound: both gains bounded. -/
def ShortcutMemBound (x : Model) (εs εm : Rat) : Prop :=
  (-εs ≤ x.s ∧ x.s ≤ εs) ∧ (-εm ≤ x.m ∧ x.m ≤ εm)

/-- (3) Diversity-cancellation bound: the two family biases nearly
    cancel, `|b1 + b2| ≤ 2ε3`, so the mean bias is within ε3.
    Note this does NOT bound either bias individually. -/
def DiversityCancellation (x : Model) (ε3 : Rat) : Prop :=
  -(2 * ε3) ≤ x.b1 + x.b2 ∧ x.b1 + x.b2 ≤ 2 * ε3

/-- (4) Transfer similarity: engine-specific and target-specific
    components differ by at most ε4.  Neither need be small. -/
def TransferSimilarity (x : Model) (ε4 : Rat) : Prop :=
  -ε4 ≤ x.e - x.t ∧ x.e - x.t ≤ ε4

/-- (5) Measured hH remainder: the residual component is bounded by
    ε5.  EXPLICIT PREMISE, not proven here; "measured" is the name
    of the empirical obligation, not a theorem of this file. -/
def MeasuredHHRemainder (x : Model) (ε5 : Rat) : Prop :=
  -ε5 ≤ x.u ∧ x.u ≤ ε5

/-! ## §2. Component lemmas: each condition controls exactly its
    own term of the decomposition, and nothing else is assumed. -/

/-- The decomposition, stated once: score gap = sum of the five
    controlled terms.  This identity is by definition of the model;
    the theorems below are about which premises bound which terms. -/
theorem gap_decomposition (x : Model) :
    engineScore x - targetScore x
      = amb x + x.s + x.m + divRes x + (x.e - x.t) + x.u := by
  simp only [engineScore, targetScore, divRes]; grind

/-- (1) controls the ambiguity term exactly, for ANY bonus size:
    under certified uniqueness ambiguity credit is 0, however large
    the credit for a wrong-but-accepted answer would have been. -/
theorem amb_eq_zero_of_certified (x : Model)
    (h1 : CertifiedUnique x) : amb x = 0 := by
  unfold amb
  by_cases ha : x.accepted x.answer = true
  · have hEq : x.answer = x.ideal := h1 x.answer ha
    simp [hEq]
  · have : x.accepted x.answer = false := by
      cases h : x.accepted x.answer with
      | false => rfl
      | true => exact absurd h ha
    simp [this]

/-- (3) controls the mean-bias term, without bounding either bias. -/
theorem divRes_bound_of_cancellation (x : Model) (ε3 : Rat)
    (h3 : DiversityCancellation x ε3) :
    -ε3 ≤ divRes x ∧ divRes x ≤ ε3 := by
  obtain ⟨hlo, hhi⟩ := h3
  unfold divRes; constructor <;> grind

/-- Diversity in COUNT is not cancellation: equal biases pass
    through the average unchanged, however many families share them
    (here: two).  This is why (3) is a cancellation premise, not a
    "many families" premise. -/
theorem equal_biases_do_not_cancel (x : Model) (b : Rat)
    (h1 : x.b1 = b) (h2 : x.b2 = b) : divRes x = b := by
  unfold divRes; grind

/-- Cancellation does not require small biases: opposite biases of
    any size cancel exactly. -/
theorem opposite_biases_cancel (x : Model) (b : Rat)
    (h1 : x.b1 = b) (h2 : x.b2 = -b) : divRes x = 0 := by
  unfold divRes; grind

/-- Transfer similarity is closeness, not smallness: if the two
    domain-specific components are equal, the transfer term is 0
    however large both are. -/
theorem transfer_similarity_not_smallness (x : Model)
    (h : x.e = x.t) : x.e - x.t = 0 := by grind

/-! ## §3. The unified conditional theorem. -/

/-- THE UNIFIED CONDITIONAL IDENTIFICATION THEOREM.
    IF (1) certified uniqueness, (2) shortcut/memorization bounded
    by εs, εm, (3) diversity cancellation within ε3, (4) transfer
    similarity within ε4, and (5) hH remainder bounded by ε5
    (explicit unproven premise), THEN the engine score pins the
    target-domain score within εs + εm + ε3 + ε4 + ε5.
    It does NOT prove any of (1)-(5) for a real engine or model,
    and it does NOT identify L with general capability. -/
theorem unified_conditional_identification (x : Model)
    (εs εm ε3 ε4 ε5 : Rat)
    (h1 : CertifiedUnique x)
    (h2 : ShortcutMemBound x εs εm)
    (h3 : DiversityCancellation x ε3)
    (h4 : TransferSimilarity x ε4)
    (h5 : MeasuredHHRemainder x ε5) :
    -(εs + εm + ε3 + ε4 + ε5) ≤ engineScore x - targetScore x ∧
    engineScore x - targetScore x ≤ εs + εm + ε3 + ε4 + ε5 := by
  have hamb : amb x = 0 := amb_eq_zero_of_certified x h1
  have hdiv := divRes_bound_of_cancellation x ε3 h3
  obtain ⟨⟨hslo, hshi⟩, ⟨hmlo, hmhi⟩⟩ := h2
  obtain ⟨h4lo, h4hi⟩ := h4
  obtain ⟨h5lo, h5hi⟩ := h5
  rw [gap_decomposition]
  constructor <;> grind

/-- Zero-ε corollary: all five conditions exact ⇒ score = target. -/
theorem zero_eps_exact (x : Model)
    (h1 : CertifiedUnique x)
    (h2 : ShortcutMemBound x 0 0)
    (h3 : DiversityCancellation x 0)
    (h4 : TransferSimilarity x 0)
    (h5 : MeasuredHHRemainder x 0) :
    engineScore x = targetScore x := by
  have h := unified_conditional_identification x 0 0 0 0 0 h1 h2 h3 h4 h5
  grind

/-- Identification.lean's exact hH core is the ε5 = 0 special case
    of condition (5): `u = 0` gives the remainder bound at 0, and
    the bound at 0 gives `u = 0`.  The measured-remainder form is
    strictly the more general premise shape; neither is proven. -/
theorem hH_exact_special_case (x : Model) :
    MeasuredHHRemainder x 0 ↔ x.u = 0 := by
  unfold MeasuredHHRemainder; constructor <;> intro h <;> grind

/-- Pinning L itself (not just the target score) needs one more
    premise beyond the five: the target domain has no specific
    component of its own (`t = 0`).  Stated so the main theorem is
    never silently read as pinning L. -/
theorem pins_latent_of_target_is_latent (x : Model)
    (εs εm ε3 ε4 ε5 : Rat)
    (h1 : CertifiedUnique x)
    (h2 : ShortcutMemBound x εs εm)
    (h3 : DiversityCancellation x ε3)
    (h4 : TransferSimilarity x ε4)
    (h5 : MeasuredHHRemainder x ε5)
    (ht : x.t = 0) :
    -(εs + εm + ε3 + ε4 + ε5) ≤ engineScore x - x.L ∧
    engineScore x - x.L ≤ εs + εm + ε3 + ε4 + ε5 := by
  have h := unified_conditional_identification x εs εm ε3 ε4 ε5
    h1 h2 h3 h4 h5
  unfold targetScore at h
  grind

/-- Monotonicity: weakening any ε weakens the conclusion bound;
    the theorem never claims more than the premises bought. -/
theorem unified_monotone (x : Model)
    (εs εm ε3 ε4 ε5 δ : Rat)
    (h1 : CertifiedUnique x)
    (h2 : ShortcutMemBound x εs εm)
    (h3 : DiversityCancellation x ε3)
    (h4 : TransferSimilarity x ε4)
    (h5 : MeasuredHHRemainder x ε5)
    (hδ : 0 ≤ δ) :
    -((εs + εm + ε3 + ε4 + ε5) + δ)
        ≤ engineScore x - targetScore x ∧
    engineScore x - targetScore x
        ≤ (εs + εm + ε3 + ε4 + ε5) + δ := by
  have h := unified_conditional_identification x εs εm ε3 ε4 ε5
    h1 h2 h3 h4 h5
  constructor <;> grind

/-! ## §4. Tightness: the bound is attained, on both sides, so no
    smaller function of the five ε's works in this model class. -/

/-- The all-zero model: satisfies every condition at ε = 0.  The
    necessity counterexamples perturb exactly one component of it. -/
def zeroModel : Model where
  L := 0
  s := 0
  m := 0
  b1 := 0
  b2 := 0
  e := 0
  t := 0
  u := 0
  bonus := 0
  ideal := 0
  answer := 0
  accepted := fun _ => false

theorem zeroModel_satisfies_all :
    CertifiedUnique zeroModel ∧ ShortcutMemBound zeroModel 0 0 ∧
    DiversityCancellation zeroModel 0 ∧
    TransferSimilarity zeroModel 0 ∧
    MeasuredHHRemainder zeroModel 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder] <;> grind

/-- Upper tightness: for any nonnegative ε's there is a model
    satisfying all five conditions whose gap EQUALS the bound. -/
theorem unified_tight_upper (εs εm ε3 ε4 ε5 : Rat)
    (hεs : 0 ≤ εs) (hεm : 0 ≤ εm) (hε3 : 0 ≤ ε3)
    (hε4 : 0 ≤ ε4) (hε5 : 0 ≤ ε5) :
    ∃ x : Model,
      CertifiedUnique x ∧ ShortcutMemBound x εs εm ∧
      DiversityCancellation x ε3 ∧ TransferSimilarity x ε4 ∧
      MeasuredHHRemainder x ε5 ∧
      engineScore x - targetScore x = εs + εm + ε3 + ε4 + ε5 := by
  refine ⟨{ zeroModel with
              s := εs, m := εm, b1 := ε3, b2 := ε3,
              e := ε4, u := ε5 }, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;>
    grind

/-- Lower tightness: the negative bound is also attained. -/
theorem unified_tight_lower (εs εm ε3 ε4 ε5 : Rat)
    (hεs : 0 ≤ εs) (hεm : 0 ≤ εm) (hε3 : 0 ≤ ε3)
    (hε4 : 0 ≤ ε4) (hε5 : 0 ≤ ε5) :
    ∃ x : Model,
      CertifiedUnique x ∧ ShortcutMemBound x εs εm ∧
      DiversityCancellation x ε3 ∧ TransferSimilarity x ε4 ∧
      MeasuredHHRemainder x ε5 ∧
      engineScore x - targetScore x = -(εs + εm + ε3 + ε4 + ε5) := by
  refine ⟨{ zeroModel with
              s := -εs, m := -εm, b1 := -ε3, b2 := -ε3,
              e := -ε4, u := -ε5 }, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;>
    grind

/-! ## §5. Necessity: each condition is load-bearing.  Every
    counterexample satisfies the other four conditions at ε = 0,
    violates the dropped one, and has gap exactly 10, so the
    conclusion at bound 0 fails.  These are genuine models of the
    decomposition, not definitional tricks: each perturbs one named
    component of `zeroModel` (for (1): the acceptance predicate,
    answer, and bonus). -/

/-- (1) is necessary: without certified uniqueness, an accepted
    non-ideal answer earns ambiguity credit; all other conditions
    exact, gap = 10. -/
theorem necessity_certified_uniqueness :
    ∃ x : Model,
      ¬ CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧
      engineScore x - targetScore x = 10 := by
  refine ⟨{ zeroModel with
              bonus := 10, answer := 1,
              accepted := fun _ => true }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : Nat) = 0 := h 1 rfl
    exact absurd h1 (by decide)
  all_goals
    simp [zeroModel, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;>
    grind

/-- (2) is necessary, shortcut half: unbounded shortcut gain alone
    breaks identification with everything else exact. -/
theorem necessity_shortcut_bound :
    ∃ x : Model,
      CertifiedUnique x ∧ ¬ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧
      engineScore x - targetScore x = 10 := by
  refine ⟨{ zeroModel with s := 10 }, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;> grind

/-- (2) is necessary, memorization half: same for memorization
    gain; bounding only one of the two gains is not enough.
    Statement isolates the memorization half (shortcut half
    exact), unlike necessity_shortcut_bound whose combined
    ShortcutMemBound negation it previously duplicated
    textually (duplicate review 2026-12-21). -/
theorem necessity_memorization_bound :
    ∃ x : Model,
      CertifiedUnique x ∧ (-0 ≤ x.s ∧ x.s ≤ 0) ∧
      ¬ (-0 ≤ x.m ∧ x.m ≤ 0) ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧
      engineScore x - targetScore x = 10 := by
  refine ⟨{ zeroModel with m := 10 }, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;> grind

/-- (3) is necessary: same-sign family biases do not cancel; the
    mean bias passes into the score whole, gap = 10, everything
    else exact. -/
theorem necessity_diversity_cancellation :
    ∃ x : Model,
      CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      ¬ DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧
      engineScore x - targetScore x = 10 := by
  refine ⟨{ zeroModel with b1 := 10, b2 := 10 },
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;> grind

/-- (4) is necessary: engine-specific component far from the
    target-specific one breaks transfer, everything else exact. -/
theorem necessity_transfer_similarity :
    ∃ x : Model,
      CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ ¬ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧
      engineScore x - targetScore x = 10 := by
  refine ⟨{ zeroModel with e := 10 }, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;> grind

/-- (5) is necessary: an unbounded hH remainder breaks
    identification even with (1)-(4) exact.  This is the formal
    reason condition (5) cannot be dropped or proved away inside
    the model class. -/
theorem necessity_hH_remainder :
    ∃ x : Model,
      CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      ¬ MeasuredHHRemainder x 0 ∧
      engineScore x - targetScore x = 10 := by
  refine ⟨{ zeroModel with u := 10 }, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;> grind

/-- All five necessity counterexamples packaged: no proper subset
    of the five conditions (at ε = 0) implies gap = 0, because for
    each dropped condition there is a model of the other four with
    gap 10.  (Any smaller subset is weaker still.) -/
theorem no_proper_subset_suffices :
    (∃ x : Model, ¬ CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧ engineScore x - targetScore x = 10) ∧
    (∃ x : Model, CertifiedUnique x ∧ ¬ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧ engineScore x - targetScore x = 10) ∧
    (∃ x : Model, CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      ¬ DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧ engineScore x - targetScore x = 10) ∧
    (∃ x : Model, CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ ¬ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 0 ∧ engineScore x - targetScore x = 10) ∧
    (∃ x : Model, CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      ¬ MeasuredHHRemainder x 0 ∧ engineScore x - targetScore x = 10) :=
  ⟨necessity_certified_uniqueness, necessity_shortcut_bound,
   necessity_diversity_cancellation, necessity_transfer_similarity,
   necessity_hH_remainder⟩

/-! ## §6. Refutations: unconditional identification, and the
    hH boundary in this model class. -/

/-- REFUTATION, unconditional form: it is false that every model's
    engine score equals its target score. -/
theorem unconditional_identification_refuted :
    ¬ ∀ x : Model, engineScore x = targetScore x := by
  intro h
  obtain ⟨x, _, _, _, _, _, hgap⟩ := necessity_hH_remainder
  have := h x
  grind

/-- REFUTATION, strong form: without the conditions the gap is not
    merely nonzero, it is arbitrary — for every D some model (with
    (1)-(4) exact, only the hH remainder free) has gap D.  Hence no
    condition-free bound exists. -/
theorem arbitrary_gap_without_hH_bound (D : Rat) :
    ∃ x : Model,
      CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      engineScore x - targetScore x = D := by
  refine ⟨{ zeroModel with u := D }, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      engineScore, targetScore, amb, divRes] <;> grind

/-- The hH boundary, this model class: conditions (1)-(4) exact and
    EQUAL engine scores do not pin the target score — two models
    agree on the engine, satisfy (1)-(4) at ε = 0, and differ in
    target by any D, differing only in the remainder `u` (and
    compensating latent factor).  No evidence package consisting of
    (1)-(4) plus the engine score eliminates condition (5). -/
theorem hH_remainder_not_eliminated (D : Rat) :
    ∃ x y : Model,
      CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      CertifiedUnique y ∧ ShortcutMemBound y 0 0 ∧
      DiversityCancellation y 0 ∧ TransferSimilarity y 0 ∧
      engineScore x = engineScore y ∧
      targetScore y - targetScore x = D := by
  refine ⟨{ zeroModel with u := D },
          { zeroModel with L := D }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      engineScore, targetScore, amb, divRes] <;> grind

/-! ## §7. Ranking consequence: gaps above the combined bound rank
    target scores correctly, and the threshold is tight. -/

/-- Two models, same ε's, all five conditions each: an engine-score
    gap above twice the combined bound forces the target order. -/
theorem ranking_pair (x y : Model) (εs εm ε3 ε4 ε5 : Rat)
    (hx1 : CertifiedUnique x) (hx2 : ShortcutMemBound x εs εm)
    (hx3 : DiversityCancellation x ε3)
    (hx4 : TransferSimilarity x ε4)
    (hx5 : MeasuredHHRemainder x ε5)
    (hy1 : CertifiedUnique y) (hy2 : ShortcutMemBound y εs εm)
    (hy3 : DiversityCancellation y ε3)
    (hy4 : TransferSimilarity y ε4)
    (hy5 : MeasuredHHRemainder y ε5)
    (hgap : 2 * (εs + εm + ε3 + ε4 + ε5)
        < engineScore y - engineScore x) :
    targetScore x < targetScore y := by
  have hx := unified_conditional_identification x εs εm ε3 ε4 ε5
    hx1 hx2 hx3 hx4 hx5
  have hy := unified_conditional_identification y εs εm ε3 ε4 ε5
    hy1 hy2 hy3 hy4 hy5
  grind

/-- Ranking threshold tight: at gap exactly twice the bound (here
    bound 5 from ε5 = 5 alone, gap 10) target scores can be EQUAL,
    so `>` in `ranking_pair` cannot be relaxed to `≥`. -/
theorem ranking_threshold_tight :
    ∃ x y : Model,
      CertifiedUnique x ∧ ShortcutMemBound x 0 0 ∧
      DiversityCancellation x 0 ∧ TransferSimilarity x 0 ∧
      MeasuredHHRemainder x 5 ∧
      CertifiedUnique y ∧ ShortcutMemBound y 0 0 ∧
      DiversityCancellation y 0 ∧ TransferSimilarity y 0 ∧
      MeasuredHHRemainder y 5 ∧
      engineScore y - engineScore x = 10 ∧
      targetScore y = targetScore x := by
  refine ⟨{ zeroModel with u := -5 }, { zeroModel with u := 5 },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroModel, CertifiedUnique, ShortcutMemBound,
      DiversityCancellation, TransferSimilarity,
      MeasuredHHRemainder, engineScore, targetScore, amb, divRes] <;> grind

/-! ## §8. Axiom audit for the main theorems. -/

#print axioms gap_decomposition
#print axioms amb_eq_zero_of_certified
#print axioms divRes_bound_of_cancellation
#print axioms equal_biases_do_not_cancel
#print axioms opposite_biases_cancel
#print axioms transfer_similarity_not_smallness
#print axioms unified_conditional_identification
#print axioms zero_eps_exact
#print axioms hH_exact_special_case
#print axioms pins_latent_of_target_is_latent
#print axioms unified_monotone
#print axioms zeroModel_satisfies_all
#print axioms unified_tight_upper
#print axioms unified_tight_lower
#print axioms necessity_certified_uniqueness
#print axioms necessity_shortcut_bound
#print axioms necessity_memorization_bound
#print axioms necessity_diversity_cancellation
#print axioms necessity_transfer_similarity
#print axioms necessity_hH_remainder
#print axioms no_proper_subset_suffices
#print axioms unconditional_identification_refuted
#print axioms arbitrary_gap_without_hH_bound
#print axioms hH_remainder_not_eliminated
#print axioms ranking_pair
#print axioms ranking_threshold_tight

end CondIdn
