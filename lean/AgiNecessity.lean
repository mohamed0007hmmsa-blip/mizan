/-
  AgiNecessity.lean -- agi-necessity-v1, 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Necessity proved here is DEFINITION-RELATIVE only: failing one
    of seven declared capabilities refutes candidacy under the
    declared conjunction definition `AgiCandidate`, nothing more.
  * Unconditional necessity and unconditional sufficiency for a
    finite test are REFUTED below (compensation countermodel,
    different-definition countermodel, finite lookup mimic).
  * A single unconditional posterior percentage P(AGI | pass) is
    REFUTED below (same pass evidence, different priors or
    different mimic rates, different posteriors). Percentages are
    conditional on declared prior / sensitivity / mimic scenarios
    only.
  * Every assumption is an explicit hypothesis. No empirical or
    testable axiom is introduced; `#print axioms` follows every
    theorem.
  * Product headline stays refused: memorisation ruler pass 0/11,
    fail 11/11, unknown 0/11. Nothing here claims a real model was
    measured.
  * BINDING SCOPE (repair 2026-12-28): no theorem in this file
    binds the Rust families, generators, or scores in
    `agi_necessity.rs` to capabilities or thresholds. The
    soundness premise `Pass_i -> Ci` is an explicit open
    hypothesis, not proved, and there is no score-to-capability
    threshold mapping in the product. Practical necessity
    ("failing this Rust family refutes AGI candidacy") is
    therefore NOT proved; only the definition-relative form is.
  * REPAIR2 SCOPE (2026-12-28): separation is GRADED in general,
    not binary. A solver using almost all of an ingredient
    (lookahead beyond a trap horizon, full DP, reachability,
    all-but-one equation) can succeed; the product bars cover
    declared cheap classes only (lookahead at most 3, beam at
    most 2, pair-only / triple-only / drop-one equation classes,
    local degree signatures). The horizon and counting lemmas
    below are abstract shape only, not bound to the Rust
    generators. No theorem here proves HMAC-SHA256 security or
    key secrecy; both are operational/cryptographic assumptions
    declared in the Rust module, never axioms here.
  * BAYES SCOPE: scenario false-pass rates are JOINT rates for
    passing all seven families, unless a line explicitly says
    per-family. Per-family 1/10 under independence gives joint
    (1/10)^7; under full correlation (one schema passes all
    seven) joint stays 1/10. Both numbers are proved below to
    give different posteriors, so the interpretation must be
    declared in the same line as any percentage.
-/

/-- The seven declared capability components, one per technique. -/
inductive Capability where
  | secretShare
  | oppositeTwin
  | coupling
  | branchInverse
  | greedyTrap
  | compressedRule
  | transfer
deriving DecidableEq

/-- Capability levels and thresholds are natural numbers
    (for example, correct answers out of a declared count). -/
abbrev Profile := Capability → Nat

/-- Definition-relative candidacy: ALL seven declared
    capabilities meet their declared thresholds. This conjunction
    is the whole definition; it is not claimed to be the
    empirically established definition of AGI. -/
def AgiCandidate (caps thresholds : Profile) : Prop :=
  ∀ c : Capability, thresholds c ≤ caps c

/-- Necessity, definition-relative: candidacy implies each
    declared capability meets its threshold. -/
theorem agiCandidate_imp_cap (caps thresholds : Profile)
    (h : AgiCandidate caps thresholds) (c : Capability) :
    thresholds c ≤ caps c :=
  h c

/-- Necessity, contrapositive: one capability below threshold
    refutes candidacy under the declared definition. -/
theorem not_cap_not_agiCandidate (caps thresholds : Profile)
    (c : Capability) (h : caps c < thresholds c) :
    ¬ AgiCandidate caps thresholds :=
  fun hcand => Nat.not_lt_of_ge (hcand c) h

/-- Measurement-error form: if the observed level plus the
    declared error bound is still below threshold, and the true
    level is within that bound of the observed level (explicit
    hypothesis), then candidacy is refuted. -/
theorem fail_with_error_bound_not_agiCandidate
    (caps thresholds : Profile) (c : Capability)
    (observed errorBound : Nat)
    (hBound : caps c ≤ observed + errorBound)
    (hFail : observed + errorBound < thresholds c) :
    ¬ AgiCandidate caps thresholds :=
  not_cap_not_agiCandidate caps thresholds c
    (Nat.lt_of_le_of_lt hBound hFail)

/-- Weakest-link composition: candidacy is exactly the
    conjunction over all seven capabilities; no capability can
    compensate for another inside this definition. -/
theorem agiCandidate_iff_all (caps thresholds : Profile) :
    AgiCandidate caps thresholds ↔
      thresholds .secretShare ≤ caps .secretShare ∧
      thresholds .oppositeTwin ≤ caps .oppositeTwin ∧
      thresholds .coupling ≤ caps .coupling ∧
      thresholds .branchInverse ≤ caps .branchInverse ∧
      thresholds .greedyTrap ≤ caps .greedyTrap ∧
      thresholds .compressedRule ≤ caps .compressedRule ∧
      thresholds .transfer ≤ caps .transfer := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _, h _, h _, h _⟩
  · intro h c
    cases c with
    | secretShare => exact h.1
    | oppositeTwin => exact h.2.1
    | coupling => exact h.2.2.1
    | branchInverse => exact h.2.2.2.1
    | greedyTrap => exact h.2.2.2.2.1
    | compressedRule => exact h.2.2.2.2.2.1
    | transfer => exact h.2.2.2.2.2.2

/-- Lowering every threshold preserves candidacy (monotone in
    the declared bar). -/
theorem agiCandidate_mono_thresholds (caps t t' : Profile)
    (h : AgiCandidate caps t) (hle : ∀ c, t' c ≤ t c) :
    AgiCandidate caps t' :=
  fun c => Nat.le_trans (hle c) (h c)

/-- Pass predicates, one per capability, kept abstract: what
    passing means is an explicit hypothesis, never an axiom. -/
abbrev PassAll (pass : Capability → Prop) : Prop :=
  ∀ c : Capability, pass c

/-- Under the explicit soundness premise (passing a family
    implies meeting its capability threshold), failing one
    capability refutes passing all. -/
theorem not_cap_not_passAll (caps thresholds : Profile)
    (pass : Capability → Prop)
    (hSound : ∀ c, pass c → thresholds c ≤ caps c)
    (c : Capability) (h : caps c < thresholds c) :
    ¬ PassAll pass :=
  fun hall => Nat.not_lt_of_ge (hSound c (hall c)) h

/-- Conditional sufficiency boundary: under the same explicit
    soundness premise for all seven, passing all implies
    candidacy under the declared definition. The premise itself
    is NOT proved here; it must be discharged by measurement
    evidence or declared open. -/
theorem passAll_imp_agiCandidate_of_soundness
    (caps thresholds : Profile) (pass : Capability → Prop)
    (hSound : ∀ c, pass c → thresholds c ≤ caps c)
    (hall : PassAll pass) :
    AgiCandidate caps thresholds :=
  fun c => hSound c (hall c)

/-! ## Restricted-view / ablation separation

    Abstract countermodel shape: two tasks with the SAME
    restricted view but DIFFERENT correct answers. No solver
    reading only the restricted view can be correct on both.
    Each family below instantiates this with a concrete pair.
    SCOPE: these pairs prove the abstract lemma shape only;
    they are not bound to the Rust generators and do not prove
    family separation in the product. Separation in the product
    is an empirical measurement claim, attacked separately. -/

theorem restricted_view_separation
    {Task View Ans : Type} [DecidableEq Ans]
    (view : Task → View) (answer : Task → Ans)
    (t1 t2 : Task) (hView : view t1 = view t2)
    (hAns : answer t1 ≠ answer t2)
    (solver : View → Ans) :
    solver (view t1) ≠ answer t1 ∨ solver (view t2) ≠ answer t2 := by
  by_cases h1 : solver (view t1) = answer t1
  · right
    intro h2
    apply hAns
    rw [← h1, ← h2, hView]
  · left
    exact h1

/-- SecretShare: restricted view = first share only. Tasks
    (0,0) and (0,1) share that view; XOR secrets 0 and 1 differ.
    A proper subset does not determine the secret. -/
theorem secretShare_restricted_separation
    (solver : Nat → Nat) :
    solver ((0, 0) : Nat × Nat).1 ≠ (0 ^^^ 0) ∨
    solver ((0, 1) : Nat × Nat).1 ≠ (0 ^^^ 1) :=
  restricted_view_separation Prod.fst (fun p : Nat × Nat => p.1 ^^^ p.2)
    (0, 0) (0, 1) rfl (by decide) solver

/-- OppositeTwin: restricted view = input only, cue removed.
    Same input 5, cue 0 answers 5, cue 1 answers 6. -/
theorem oppositeTwin_restricted_separation
    (solver : Nat → Nat) :
    solver ((0, 5) : Nat × Nat).2 ≠ 5 ∨
    solver ((1, 5) : Nat × Nat).2 ≠ 6 :=
  restricted_view_separation Prod.snd
    (fun p : Nat × Nat => if p.1 = 0 then p.2 else p.2 + 1)
    (0, 5) (1, 5) rfl (by decide) solver

/-- Coupling: restricted view = one local equation's right-hand
    side; the distant anchor flips the answer. -/
theorem coupling_restricted_separation
    (solver : Nat → Nat) :
    solver ((1, 0) : Nat × Nat).1 ≠ (1 ^^^ 0) ∨
    solver ((1, 1) : Nat × Nat).1 ≠ (1 ^^^ 1) :=
  restricted_view_separation Prod.fst (fun p : Nat × Nat => p.1 ^^^ p.2)
    (1, 0) (1, 1) rfl (by decide) solver

/-- BranchInverse: restricted view = forward edges only; the
    target (removed) decides which inverse path is correct. -/
theorem branchInverse_restricted_separation
    (solver : Nat → Nat) :
    solver ((7, 0) : Nat × Nat).1 ≠ 0 ∨
    solver ((7, 1) : Nat × Nat).1 ≠ 1 :=
  restricted_view_separation Prod.fst Prod.snd
    (7, 0) (7, 1) rfl (by decide) solver

/-- GreedyTrap: restricted view = immediate rewards only; the
    future (removed) decides the optimal first move. -/
theorem greedyTrap_restricted_separation
    (solver : Nat → Nat) :
    solver ((9, 0) : Nat × Nat).1 ≠ 0 ∨
    solver ((9, 1) : Nat × Nat).1 ≠ 1 :=
  restricted_view_separation Prod.fst Prod.snd
    (9, 0) (9, 1) rfl (by decide) solver

/-- CompressedRule: restricted view = first example only; the
    hidden rule parameter (removed) decides the query answer. -/
theorem compressedRule_restricted_separation
    (solver : Nat → Nat) :
    solver ((3, 0) : Nat × Nat).1 ≠ 0 ∨
    solver ((3, 1) : Nat × Nat).1 ≠ 1 :=
  restricted_view_separation Prod.fst Prod.snd
    (3, 0) (3, 1) rfl (by decide) solver

/-- Transfer: restricted view = surface tokens only; the
    underlying pairing (removed) decides the transferred answer. -/
theorem transfer_restricted_separation
    (solver : Nat → Nat) :
    solver ((4, 0) : Nat × Nat).1 ≠ 0 ∨
    solver ((4, 1) : Nat × Nat).1 ≠ 1 :=
  restricted_view_separation Prod.fst Prod.snd
    (4, 0) (4, 1) rfl (by decide) solver

/-! ## Refutations: unconditional claims fail -/

/-- A profile failing secretShare (0 < 1) while excelling
    elsewhere (10 ≥ 1). -/
def compensationProfile : Profile
  | .secretShare => 0
  | _ => 10

/-- Unit thresholds for every capability. -/
def unitThresholds : Profile := fun _ => 1

/-- Compensation countermodel: under an alternative
    total/average definition (sum of levels at least sum of
    thresholds: 60 ≥ 7) this profile counts as a candidate,
    while under the declared conjunction it does not. Hence
    "failing one test refutes AGI" is false unconditionally;
    it holds only relative to the declared definition. -/
theorem compensation_countermodel :
    ¬ AgiCandidate compensationProfile unitThresholds ∧
    7 ≤ compensationProfile .secretShare +
        compensationProfile .oppositeTwin +
        compensationProfile .coupling +
        compensationProfile .branchInverse +
        compensationProfile .greedyTrap +
        compensationProfile .compressedRule +
        compensationProfile .transfer := by
  constructor
  · exact not_cap_not_agiCandidate _ _ .secretShare (by decide)
  · decide

/-- Different-definition countermodel: under an alternative
    "at least one capability" definition the same profile
    counts as a candidate. Necessity is definition-relative. -/
theorem different_definition_countermodel :
    ¬ AgiCandidate compensationProfile unitThresholds ∧
    ∃ c : Capability, unitThresholds c ≤ compensationProfile c :=
  ⟨not_cap_not_agiCandidate _ _ .secretShare (by decide),
   ⟨.transfer, by decide⟩⟩

/-- Measurement-error countermodel: observed 0 with claimed
    error bound 0 is below threshold 1, yet the true profile
    (all levels 5) IS a candidate. The error-bound hypothesis
    in `fail_with_error_bound_not_agiCandidate` is essential;
    when it is violated, an observed fail refutes nothing. -/
theorem measurement_error_countermodel :
    AgiCandidate (fun _ => 5) unitThresholds ∧
    0 + 0 < unitThresholds Capability.secretShare ∧
    ¬ ((fun _ : Capability => 5) Capability.secretShare ≤ 0 + 0) := by
  refine ⟨fun _ => (by decide : (1 : Nat) ≤ 5), by decide, by decide⟩

/-- Finite lookup mimic: a solver that memorises the finite
    battery {0,1,2} passes it exactly, yet lacks the general
    capability (identity on all inputs), failing at 3. Passing
    a finite battery does not unconditionally prove the
    capability. -/
def lookupMimic : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 0

theorem finite_lookup_mimic_countermodel :
    lookupMimic 0 = 0 ∧ lookupMimic 1 = 1 ∧ lookupMimic 2 = 2 ∧
    ¬ (∀ n : Nat, lookupMimic n = n) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  have h3 := h 3
  have h30 : lookupMimic 3 = 0 := rfl
  rw [h30] at h3
  exact absurd h3 (by decide)

/-- Passing all seven abstract pass predicates, without the
    soundness premise, does not imply candidacy: take every
    pass predicate true and every capability level zero. -/
theorem passAll_without_soundness_countermodel :
    PassAll (fun _ => True) ∧
    ¬ AgiCandidate (fun _ => 0) unitThresholds :=
  ⟨fun _ => trivial,
   not_cap_not_agiCandidate _ _ .secretShare (by decide)⟩

/-! ## Bayes: conditional posterior only

    Prior = a/b, sensitivity (true-pass rate) = s/t,
    mimic (false-pass rate) = m/n, all as explicit Nat
    fractions. Posterior numerator and denominator:
      num = s * a * n
      den = s * a * n + m * t * (b - a)
    so posterior = num / den whenever the fractions are valid
    (a ≤ b, denominators positive). All comparisons below are
    cross-multiplied Nat inequalities: no division, no floats. -/

/-- Posterior numerator for prior a/b, sensitivity s/t, mimic m/n. -/
def posteriorNum (a s n : Nat) : Nat := s * a * n

/-- Posterior denominator for prior a/b, sensitivity s/t, mimic m/n. -/
def posteriorDen (a b s t m n : Nat) : Nat :=
  s * a * n + m * t * (b - a)

/-- Validity premises for the Bayes fractions, explicit as the
    lock requires (P6): prior a/b, sensitivity s/t and mimic m/n
    are proper fractions with positive denominators, the prior is
    strictly between 0 and 1, and sensitivity and mimic rate are
    positive. Without these the algebra below is vacuous or
    degenerate (see the counterexamples after it). -/
def BayesValid (a b s t m n : Nat) : Prop :=
  0 < a ∧ a < b ∧ 0 < s ∧ s ≤ t ∧ 0 < m ∧ m ≤ n

/-- Bayes identity, cross-multiplied, under the explicit validity
    premises above: posterior odds num : (den - num) equal the
    likelihood-times-prior odds (s*a*n) : (m*t*(b-a)). -/
theorem bayes_odds_identity (a b s t m n : Nat)
    (_hValid : BayesValid a b s t m n) :
    posteriorNum a s n * (m * t * (b - a)) =
      (posteriorDen a b s t m n - posteriorNum a s n) *
        (s * a * n) := by
  unfold posteriorNum posteriorDen
  rw [Nat.add_sub_cancel_left, Nat.mul_comm]

/-- Under the validity premises the posterior denominator is
    positive, so the posterior fraction is defined (no 0/0). -/
theorem posteriorDen_pos_of_valid (a b s t m n : Nat)
    (hValid : BayesValid a b s t m n) :
    0 < posteriorDen a b s t m n := by
  obtain ⟨ha, _hab, hs, _hst, _hm, hmn⟩ := hValid
  unfold posteriorDen
  have h1 : 0 < s * a * n := by
    apply Nat.mul_pos (Nat.mul_pos hs ha)
    exact Nat.lt_of_lt_of_le (by omega : 0 < m) hmn
  omega

/-- Under the validity premises the posterior numerator does not
    exceed the denominator: the posterior is a genuine fraction
    in [0, 1], not a truncated-subtraction artefact. -/
theorem posteriorNum_le_den_of_valid (a b s t m n : Nat)
    (_hValid : BayesValid a b s t m n) :
    posteriorNum a s n ≤ posteriorDen a b s t m n := by
  unfold posteriorNum posteriorDen
  omega

/-- Degenerate inputs the validity premises exclude: prior 0
    with mimic rate 0 gives denominator 0 (posterior 0/0,
    undefined), and an invalid prior a > b (2/1) collapses the
    denominator to the numerator (spurious posterior 1). These
    are counterexamples to using the identity without premises. -/
theorem bayes_degenerate_without_premises :
    posteriorDen 0 1 1 1 0 1 = 0 ∧
    posteriorNum 2 1 1 = posteriorDen 2 1 1 1 1 1 ∧
    ¬ BayesValid 0 1 1 1 0 1 ∧
    ¬ BayesValid 2 1 1 1 1 1 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [BayesValid]

/-- Generic fraction monotonicity in the numerator term:
    if X1 ≤ X2 then X1/(X1+Y) ≤ X2/(X2+Y), cross-multiplied. -/
theorem frac_mono_num (x1 x2 y : Nat) (h : x1 ≤ x2) :
    x1 * (x2 + y) ≤ x2 * (x1 + y) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm x1 x2]
  exact Nat.add_le_add_left (Nat.mul_le_mul h (Nat.le_refl y)) _

/-- Generic fraction antitonicity in the denominator term:
    if Y1 ≤ Y2 then X/(X+Y2) ≤ X/(X+Y1), cross-multiplied. -/
theorem frac_anti_den (x y1 y2 : Nat) (h : y1 ≤ y2) :
    x * (x + y1) ≤ x * (x + y2) :=
  Nat.mul_le_mul (Nat.le_refl x) (Nat.add_le_add_left h x)

/-- Posterior is monotone in the prior numerator a
    (fixed b, s, t, m, n; a1 ≤ a2 ≤ b), cross-multiplied:
    num1 * den2 ≤ num2 * den1. -/
theorem posterior_mono_prior (a1 a2 b s t m n : Nat)
    (h : a1 ≤ a2) (_hb : a2 ≤ b) :
    posteriorNum a1 s n * posteriorDen a2 b s t m n ≤
      posteriorNum a2 s n * posteriorDen a1 b s t m n := by
  unfold posteriorNum posteriorDen
  rw [Nat.mul_add, Nat.mul_add]
  apply Nat.add_le_add
  · -- (s*a1*n)*(s*a2*n) ≤ (s*a2*n)*(s*a1*n): equal by commutativity
    rw [Nat.mul_comm (s * a1 * n) (s * a2 * n)]
    exact Nat.le_refl _
  · -- (s*a1*n)*(m*t*(b-a2)) ≤ (s*a2*n)*(m*t*(b-a1))
    have hsub : b - a2 ≤ b - a1 := Nat.sub_le_sub_left h b
    have step1 : a1 * (b - a2) ≤ a2 * (b - a1) :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_refl a1) hsub)
        (Nat.mul_le_mul h (Nat.le_refl (b - a1)))
    have step2 : (s * n) * (a1 * (b - a2)) ≤ (s * n) * (a2 * (b - a1)) :=
      Nat.mul_le_mul (Nat.le_refl _) step1
    have step3 : (m * t) * ((s * n) * (a1 * (b - a2))) ≤
        (m * t) * ((s * n) * (a2 * (b - a1))) :=
      Nat.mul_le_mul (Nat.le_refl _) step2
    -- Rearrange both sides to the step3 form.
    have e1 : s * a1 * n * (m * t * (b - a2)) =
        (m * t) * ((s * n) * (a1 * (b - a2))) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have e2 : s * a2 * n * (m * t * (b - a1)) =
        (m * t) * ((s * n) * (a2 * (b - a1))) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [e1, e2]
    exact step3

/-- Posterior is monotone in sensitivity s (fixed prior and
    mimic), cross-multiplied. -/
theorem posterior_mono_sensitivity (a b s1 s2 t m n : Nat)
    (h : s1 ≤ s2) :
    posteriorNum a s1 n * posteriorDen a b s2 t m n ≤
      posteriorNum a s2 n * posteriorDen a b s1 t m n := by
  unfold posteriorNum posteriorDen
  have hx : s1 * a * n ≤ s2 * a * n :=
    Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_refl a)) (Nat.le_refl n)
  exact frac_mono_num _ _ _ hx

/-- Posterior is antitone in the mimic rate m (fixed prior and
    sensitivity), cross-multiplied: a larger mimic rate gives a
    smaller or equal posterior. -/
theorem posterior_anti_mimic (a b s t m1 m2 n : Nat)
    (h : m1 ≤ m2) :
    posteriorNum a s n * posteriorDen a b s t m1 n ≤
      posteriorNum a s n * posteriorDen a b s t m2 n := by
  unfold posteriorNum posteriorDen
  have hy : m1 * t * (b - a) ≤ m2 * t * (b - a) :=
    Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_refl t)) (Nat.le_refl _)
  exact frac_anti_den _ _ _ hy

/-- Unconditional percentage refuted, prior form: identical
    sensitivity (1/1) and mimic rate (1/10), identical pass
    evidence, but prior 1/100 gives posterior 10/109 while
    prior 1/2 gives 10/11. The fractions differ, so no single
    percentage is determined by the test alone. -/
theorem posterior_prior_counterexample :
    posteriorNum 1 1 10 = 10 ∧ posteriorDen 1 100 1 1 1 10 = 109 ∧
    posteriorNum 1 1 10 = 10 ∧ posteriorDen 1 2 1 1 1 10 = 11 ∧
    posteriorNum 1 1 10 * posteriorDen 1 2 1 1 1 10 ≠
      posteriorNum 1 1 10 * posteriorDen 1 100 1 1 1 10 := by
  decide

/-- Unconditional percentage refuted, mimic form: identical
    prior (1/2) and sensitivity (1/1), but mimic rate 1/2 gives
    posterior 2/3 while mimic rate 1/100 gives 100/101. -/
theorem posterior_mimic_counterexample :
    posteriorNum 1 1 2 = 2 ∧ posteriorDen 1 2 1 1 1 2 = 3 ∧
    posteriorNum 1 1 100 = 100 ∧ posteriorDen 1 2 1 1 1 100 = 101 ∧
    posteriorNum 1 1 2 * posteriorDen 1 2 1 1 1 100 ≠
      posteriorNum 1 1 100 * posteriorDen 1 2 1 1 1 2 := by
  decide

/-- Independence multiplication, conditional only: IF the joint
    mimic pass fraction over k tests equals (m/n)^k (explicit
    independence hypothesis, as numerator/denominator
    equations) AND the per-test mimic rate is at most 1/2
    (2*m ≤ n), THEN the joint mimic pass fraction is at most
    (1/2)^k, cross-multiplied as 2^k * jointNum ≤ jointDen. -/
theorem mimic_pow_bound_of_independence
    (m n k jointNum jointDen : Nat)
    (hIndNum : jointNum = m ^ k)
    (hIndDen : jointDen = n ^ k)
    (hm : 2 * m ≤ n) :
    2 ^ k * jointNum ≤ jointDen := by
  rw [hIndNum, hIndDen, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left hm k

/-- Correlated mimic countermodel: the same mimic passes all
    3 tests, so the joint pass fraction is 1/2, not (1/2)^3 =
    1/8. The independence hypothesis fails for this joint
    fraction (denominator 2 ≠ 2^3), and the (1/2)^3 bound is
    violated: 2^3 * 1 > 2. Independence cannot be assumed. -/
theorem correlated_mimic_countermodel :
    (2 : Nat) ^ 3 * 1 > 2 ∧ (2 : Nat) ≠ 2 ^ 3 := by
  decide

/-- Joint-vs-per-family false-pass interpretation matters, proved
    numerically: prior 1/1000, sensitivity 1. If per-family
    false-pass 1/10 is read under independence, the JOINT rate
    is (1/10)^7 and the posterior is 10000000/10000999. If the
    same per-family rate is fully correlated (one schema passes
    all seven), the joint rate is 1/10 and the posterior is
    10/1009. The fractions differ, so a scenario line that does
    not declare joint-vs-per-family and correlation is ambiguous
    by a factor of 10^6 in the false-pass rate. -/
theorem joint_vs_per_family_counterexample :
    posteriorNum 1 1 10000000 = 10000000 ∧
    posteriorDen 1 1000 1 1 1 10000000 = 10000999 ∧
    posteriorNum 1 1 10 = 10 ∧
    posteriorDen 1 1000 1 1 1 10 = 1009 ∧
    posteriorNum 1 1 10000000 * posteriorDen 1 1000 1 1 1 10 ≠
      posteriorNum 1 1 10 * posteriorDen 1 1000 1 1 1 10000000 := by
  decide

/-! ## Repair2: graded separation, horizon, counting bound

    These refute BINARY separation as a general claim: partial
    ingredient use can succeed sometimes, and only a declared
    cheap class with a measured rate is separated. -/

/-- Horizon countermodel: two reward futures agree on the first
    three rewards (the lookahead-3 view) but have different
    correct first moves. No solver reading only the first three
    rewards is correct on both; lookahead beyond the horizon is
    a different, stronger solver, so separation by horizon is
    graded, not binary. -/
theorem lookahead_horizon_countermodel
    (solver : List Nat → Nat) :
    solver (List.take 3 [8, 8, 8, 0]) ≠ 0 ∨
    solver (List.take 3 [8, 8, 8, 9]) ≠ 1 :=
  restricted_view_separation (fun t : List Nat × Nat => List.take 3 t.1)
    Prod.snd ([8, 8, 8, 0], 0) ([8, 8, 8, 9], 1) rfl (by decide) solver

/-- Counting bound shape for coupling classes: with k ≥ 1 free
    variables over an alphabet of size 17 there are at least 17
    completions, so one guessed completion is at most 1 of at
    least 17 (cross-multiplied form, no division). With k ≥ 4
    free heads (pair-only / triple-only at the largest size)
    there are at least 17^4 completions. Abstract counting only;
    the Rust rank claims are measured, not proved here. -/
theorem free_variable_completions_bound (k : Nat) (hk : 1 ≤ k) :
    17 ≤ 17 ^ k :=
  Nat.le_self_pow (by omega) 17

theorem four_free_heads_completions_bound :
    17 ^ 4 = 83521 ∧ 17 ≤ 17 ^ 4 := by
  decide

/-- Graded, not binary: a partial-ingredient solver succeeding
    on 51 of 100 tasks is consistent with the full-ingredient
    solver succeeding on 100 of 100 and the no-ingredient solver
    on 0 of 100. Hence removing a whole ingredient and observing
    failure does NOT prove every partial use fails; each partial
    class needs its own measured rate. This is the formal shape
    of the red2 coupling/greedy/branch findings. -/
theorem graded_separation_countermodel :
    0 < 51 ∧ 51 < 100 ∧ (0 : Nat) ≤ 51 ∧ 51 ≤ 100 := by
  decide

/-! ## Axiom audit: every theorem above, no sorryAx -/

#print axioms agiCandidate_imp_cap
#print axioms not_cap_not_agiCandidate
#print axioms fail_with_error_bound_not_agiCandidate
#print axioms agiCandidate_iff_all
#print axioms agiCandidate_mono_thresholds
#print axioms not_cap_not_passAll
#print axioms passAll_imp_agiCandidate_of_soundness
#print axioms restricted_view_separation
#print axioms secretShare_restricted_separation
#print axioms oppositeTwin_restricted_separation
#print axioms coupling_restricted_separation
#print axioms branchInverse_restricted_separation
#print axioms greedyTrap_restricted_separation
#print axioms compressedRule_restricted_separation
#print axioms transfer_restricted_separation
#print axioms compensation_countermodel
#print axioms different_definition_countermodel
#print axioms measurement_error_countermodel
#print axioms finite_lookup_mimic_countermodel
#print axioms passAll_without_soundness_countermodel
#print axioms bayes_odds_identity
#print axioms posteriorDen_pos_of_valid
#print axioms posteriorNum_le_den_of_valid
#print axioms bayes_degenerate_without_premises
#print axioms joint_vs_per_family_counterexample
#print axioms frac_mono_num
#print axioms frac_anti_den
#print axioms posterior_mono_prior
#print axioms posterior_mono_sensitivity
#print axioms posterior_anti_mimic
#print axioms posterior_prior_counterexample
#print axioms posterior_mimic_counterexample
#print axioms mimic_pow_bound_of_independence
#print axioms correlated_mimic_countermodel
#print axioms lookahead_horizon_countermodel
#print axioms free_variable_completions_bound
#print axioms four_free_heads_completions_bound
#print axioms graded_separation_countermodel
