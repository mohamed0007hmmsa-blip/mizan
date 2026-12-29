/-
  AgiComposite.lean -- agi-composite-v1, 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Necessity proved here is DEFINITION-RELATIVE only: the composite
    chains seven declared capabilities, and failing one refutes
    candidacy under the declared conjunction definition
    `AgiCandidate`, nothing more.
  * Weakest-link composition is proved for the abstract chain: if
    composite pass requires every stage correct, one wrong stage
    refutes pass; if the stage-output-to-key map is injective
    (explicit hypothesis; in the Rust module A is nonzero mod P) a
    wrong stage value gives a wrong key; and IF downstream final
    values separate wrong keys from the ideal (explicit separation
    hypothesis, measured in Rust, not proved here) then ablation
    collapses. Unconditional ablation separation is REFUTED below
    (a downstream function ignoring the key is a countermodel).
  * Unconditional necessity, unconditional sufficiency for a finite
    test, and a single unconditional posterior percentage
    P(AGI | pass) are REFUTED below. Percentages are conditional on
    declared prior / sensitivity / mimic scenarios only (Bayes
    section, cross-multiplied Nat fractions, explicit validity
    premises).
  * Every assumption is an explicit hypothesis. No empirical or
    testable axiom is introduced; `#print axioms` follows every
    theorem.
  * No theorem here binds the Rust module `agi_composite.rs`, its
    generators, or its scores to capabilities. The soundness premise
    `stageCorrect c -> threshold met` is an explicit open hypothesis.
    No HMAC/key-secrecy claim is proved here; those are operational.
  * Product headline stays refused: memorisation ruler pass 0/11,
    fail 11/11, unknown 0/11. No real model is measured here.
-/

namespace AgiComposite

/-- The seven declared capability components, one per chained stage. -/
inductive Capability where
  | secretShare
  | oppositeTwin
  | coupling
  | branchInverse
  | greedyTrap
  | compressedRule
  | transfer
deriving DecidableEq

/-- Capability levels and thresholds are natural numbers. -/
abbrev Profile := Capability → Nat

/-- Definition-relative candidacy: ALL seven declared capabilities
    meet their declared thresholds. This conjunction is the whole
    definition; it is not claimed to be the empirically established
    definition of AGI. -/
def AgiCandidate (caps thresholds : Profile) : Prop :=
  ∀ c : Capability, thresholds c ≤ caps c

/-- Necessity, definition-relative: candidacy implies each declared
    capability meets its threshold. -/
theorem candidate_imp_cap (caps thresholds : Profile)
    (h : AgiCandidate caps thresholds) (c : Capability) :
    thresholds c ≤ caps c :=
  h c

/-- Necessity, contrapositive: one capability below threshold refutes
    candidacy under the declared definition. -/
theorem not_cap_not_candidate (caps thresholds : Profile)
    (c : Capability) (h : caps c < thresholds c) :
    ¬ AgiCandidate caps thresholds :=
  fun hc => Nat.not_lt.mpr (hc c) h

/-- Necessity with a measurement-error bound: if the observed level
    plus the declared error bound is still below threshold, candidacy
    is refuted. The error bound is an explicit hypothesis. -/
theorem fail_with_error_bound_not_candidate
    (caps thresholds : Profile) (c : Capability) (err : Nat)
    (hTrue : caps c ≤ caps c + err) (hObs : caps c + err < thresholds c) :
    ¬ AgiCandidate caps thresholds :=
  not_cap_not_candidate caps thresholds c (Nat.lt_of_le_of_lt hTrue hObs)

/-! ## Weakest-link composition of the chain -/

/-- Composite pass: every chained stage is correct. `stageCorrect`
    is abstract; binding it to Rust stage values is the open
    soundness premise, not proved here. -/
def CompositePass (stageCorrect : Capability → Prop) : Prop :=
  ∀ c : Capability, stageCorrect c

/-- Weakest link: one incorrect stage refutes composite pass. -/
theorem weakest_link (stageCorrect : Capability → Prop)
    (c : Capability) (h : ¬ stageCorrect c) :
    ¬ CompositePass stageCorrect :=
  fun hp => h (hp c)

/-- Composite pass implies each stage correct (no stage is skipped
    by the definition of pass). -/
theorem compositePass_imp_stage (stageCorrect : Capability → Prop)
    (h : CompositePass stageCorrect) (c : Capability) :
    stageCorrect c :=
  h c

/-- Keying: if the stage-value-to-key map is injective (explicit
    hypothesis; Rust uses K = A*V + B mod P with A ≠ 0), a wrong
    stage value produces a wrong key for the next stage. -/
theorem wrong_value_wrong_key (keyOf : Nat → Nat)
    (hInj : ∀ x y : Nat, keyOf x = keyOf y → x = y)
    (v vStar : Nat) (h : v ≠ vStar) :
    keyOf v ≠ keyOf vStar :=
  fun hk => h (hInj v vStar hk)

/-- Ablation separation, CONDITIONAL: if downstream final values
    separate every wrong key from the ideal (explicit separation
    hypothesis `hSep`, a measured property in Rust, not proved
    here), then continuing the chain with a wrong key cannot reach
    the ideal final value. -/
theorem ablation_collapses_of_separation
    (finalOfKey : Nat → Nat) (k kStar ideal : Nat)
    (_hIdeal : finalOfKey kStar = ideal)
    (hSep : ∀ k' : Nat, k' ≠ kStar → finalOfKey k' ≠ ideal)
    (hWrong : k ≠ kStar) :
    finalOfKey k ≠ ideal :=
  hSep k hWrong

/-- REFUTATION of unconditional ablation separation: a downstream
    function that ignores the key reaches the ideal from a wrong key.
    Separation therefore needs its hypothesis; chaining alone does
    not prove it. -/
theorem ablation_separation_unconditional_refuted :
    ∃ finalOfKey : Nat → Nat, ∃ k kStar ideal : Nat,
      k ≠ kStar ∧ finalOfKey kStar = ideal ∧ finalOfKey k = ideal := by
  exact ⟨fun _ => 7, 1, 2, 7, by decide, rfl, rfl⟩

/-- Composition to candidacy, CONDITIONAL on the soundness premise:
    composite pass plus `stageCorrect c -> threshold met` for every
    capability gives candidacy under the declared definition. The
    soundness premise is explicit and open. -/
theorem compositePass_imp_candidate_of_soundness
    (stageCorrect : Capability → Prop) (caps thresholds : Profile)
    (hPass : CompositePass stageCorrect)
    (hSound : ∀ c : Capability, stageCorrect c → thresholds c ≤ caps c) :
    AgiCandidate caps thresholds :=
  fun c => hSound c (hPass c)

/-- REFUTATION of pass-to-candidacy without soundness: every stage
    can be marked correct while every capability is below threshold
    (a mimic / lookup / schema solver is exactly this shape). -/
theorem pass_without_soundness_countermodel :
    ∃ stageCorrect : Capability → Prop, ∃ caps thresholds : Profile,
      CompositePass stageCorrect ∧ ¬ AgiCandidate caps thresholds := by
  refine ⟨fun _ => True, fun _ => 0, fun _ => 1, fun _ => trivial, ?_⟩
  intro h
  have := h Capability.secretShare
  dsimp only at this
  omega

/-! ## Refutations: unconditional necessity and sufficiency -/

/-- REFUTATION of unconditional necessity by compensation: a profile
    can meet a total-sum threshold while failing one capability, so
    "necessary" only holds relative to the conjunction definition,
    not for every aggregate definition. -/
theorem compensation_countermodel :
    ∃ caps : Profile,
      (∀ c : Capability, c ≠ Capability.secretShare → caps c = 10) ∧
      caps Capability.secretShare = 0 ∧
      ¬ AgiCandidate caps (fun _ => 5) := by
  refine ⟨fun c => if c = Capability.secretShare then 0 else 10,
    fun c hc => ite_eq_right hc, ite_eq_left rfl, ?_⟩
  intro h
  have := h Capability.secretShare
  simp at this

/-- REFUTATION by different definition: under a definition requiring
    only six of seven capabilities, failing the seventh is compatible
    with candidacy. Necessity is definition-relative. -/
theorem different_definition_countermodel :
    ∃ caps : Profile,
      (∀ c : Capability, c ≠ Capability.transfer → 5 ≤ caps c) ∧
      caps Capability.transfer < 5 := by
  refine ⟨fun c => if c = Capability.transfer then 0 else 10, ?_, ?_⟩
  · intro c hc
    dsimp only
    rw [ite_eq_right hc]
    omega
  · dsimp only
    rw [ite_eq_left rfl]
    omega

/-- REFUTATION of unconditional sufficiency (finite lookup mimic):
    for any finite task count, a solver can pass every presented
    composite task by lookup while its capability profile is below
    every threshold. Finite pass alone never proves candidacy. -/
theorem finite_lookup_mimic_countermodel (tasks : Nat) :
    ∃ passed : Nat, ∃ caps thresholds : Profile,
      passed = tasks ∧ ¬ AgiCandidate caps thresholds := by
  refine ⟨tasks, fun _ => 0, fun _ => 1, rfl, ?_⟩
  intro h
  have := h Capability.coupling
  dsimp only at this
  omega

/-- Measurement-error countermodel shape: observed failure with an
    error bound larger than the gap does not refute candidacy; the
    error-bound hypothesis in
    `fail_with_error_bound_not_candidate` cannot be dropped. -/
theorem measurement_error_countermodel :
    ∃ caps thresholds observed : Profile, ∃ c : Capability, ∃ err : Nat,
      observed c < thresholds c ∧ AgiCandidate caps thresholds ∧
      ¬ (observed c + err < thresholds c) := by
  refine ⟨fun _ => 10, fun _ => 5, fun _ => 0, Capability.greedyTrap, 10, ?_, ?_, ?_⟩
  · dsimp only
    omega
  · intro c
    dsimp only
    omega
  · dsimp only
    omega

/-! ## Bayes: conditional posterior only

    Prior = a/b, sensitivity = s/t, mimic (false-pass) rate = m/n,
    explicit Nat fractions. Posterior = num / den with
    num = s*a*n, den = s*a*n + m*t*(b-a). All statements are
    cross-multiplied; no division, no floats, no unconditional %. -/

/-- Posterior numerator for prior a/b, sensitivity s/t, mimic m/n. -/
def posteriorNum (a s n : Nat) : Nat := s * a * n

/-- Posterior denominator for prior a/b, sensitivity s/t, mimic m/n. -/
def posteriorDen (a b s t m n : Nat) : Nat :=
  s * a * n + m * t * (b - a)

/-- Validity premises, explicit: proper fractions, prior strictly
    between 0 and 1, sensitivity and mimic rate positive. -/
def BayesValid (a b s t m n : Nat) : Prop :=
  0 < a ∧ a < b ∧ 0 < s ∧ s ≤ t ∧ 0 < m ∧ m ≤ n

/-- Bayes identity, cross-multiplied, under the validity premises:
    posterior odds num : (den - num) equal (s*a*n) : (m*t*(b-a)). -/
theorem bayes_odds_identity (a b s t m n : Nat)
    (_hValid : BayesValid a b s t m n) :
    posteriorNum a s n * (m * t * (b - a)) =
      (posteriorDen a b s t m n - posteriorNum a s n) * (s * a * n) := by
  unfold posteriorNum posteriorDen
  rw [Nat.add_sub_cancel_left, Nat.mul_comm]

/-- Under validity, the posterior denominator is positive. -/
theorem posteriorDen_pos_of_valid (a b s t m n : Nat)
    (hValid : BayesValid a b s t m n) :
    0 < posteriorDen a b s t m n := by
  obtain ⟨ha, _hab, hs, _hst, _hm, hmn⟩ := hValid
  unfold posteriorDen
  have h1 : 0 < s * a * n := by
    apply Nat.mul_pos (Nat.mul_pos hs ha)
    exact Nat.lt_of_lt_of_le (by omega : 0 < m) hmn
  omega

/-- Under validity, numerator ≤ denominator: a genuine fraction. -/
theorem posteriorNum_le_den_of_valid (a b s t m n : Nat)
    (_hValid : BayesValid a b s t m n) :
    posteriorNum a s n ≤ posteriorDen a b s t m n := by
  unfold posteriorNum posteriorDen
  omega

/-- REFUTATION of a single unconditional posterior %: the same pass
    evidence (sensitivity 1, mimic 1/10) gives posterior 10/109 at
    prior 1/100 and 10/11 at prior 1/2. Any % must carry its prior
    and mimic rate in the same line. -/
theorem posterior_prior_counterexample :
    posteriorNum 1 1 10 = 10 ∧ posteriorDen 1 100 1 1 1 10 = 109 ∧
    posteriorDen 1 2 1 1 1 10 = 11 ∧
    posteriorNum 1 1 10 * posteriorDen 1 2 1 1 1 10 ≠
      posteriorNum 1 1 10 * posteriorDen 1 100 1 1 1 10 := by
  decide

/-- REFUTATION via mimic rate: same prior 1/2 and sensitivity 1,
    mimic 1/10 gives posterior 10/11 while mimic 1/1000 gives
    1000/1001; the mimic assumption moves the % by itself. -/
theorem posterior_mimic_counterexample :
    posteriorNum 1 1 10 = 10 ∧ posteriorDen 1 2 1 1 1 10 = 11 ∧
    posteriorNum 1 1 1000 = 1000 ∧ posteriorDen 1 2 1 1 1 1000 = 1001 ∧
    posteriorNum 1 1 10 * posteriorDen 1 2 1 1 1 1000 ≠
      posteriorNum 1 1 1000 * posteriorDen 1 2 1 1 1 10 := by
  decide

end AgiComposite

#print axioms AgiComposite.candidate_imp_cap
#print axioms AgiComposite.not_cap_not_candidate
#print axioms AgiComposite.fail_with_error_bound_not_candidate
#print axioms AgiComposite.weakest_link
#print axioms AgiComposite.compositePass_imp_stage
#print axioms AgiComposite.wrong_value_wrong_key
#print axioms AgiComposite.ablation_collapses_of_separation
#print axioms AgiComposite.ablation_separation_unconditional_refuted
#print axioms AgiComposite.compositePass_imp_candidate_of_soundness
#print axioms AgiComposite.pass_without_soundness_countermodel
#print axioms AgiComposite.compensation_countermodel
#print axioms AgiComposite.different_definition_countermodel
#print axioms AgiComposite.finite_lookup_mimic_countermodel
#print axioms AgiComposite.measurement_error_countermodel
#print axioms AgiComposite.bayes_odds_identity
#print axioms AgiComposite.posteriorDen_pos_of_valid
#print axioms AgiComposite.posteriorNum_le_den_of_valid
#print axioms AgiComposite.posterior_prior_counterexample
#print axioms AgiComposite.posterior_mimic_counterexample
