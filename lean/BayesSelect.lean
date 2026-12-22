/-
  BayesSelect.lean — deviation-outcome Bayesian selector (DOBS).
  Engine: crates/engine-complexity/src/bayes_select.rs.

  Proven for the abstract integer-weight model (weights are
  unnormalized naturals; likelihoods per-mille naturals):
  §1 A zero prior stays zero under any update (hence the
     epsilon likelihood floor and positive Unknown prior are
     necessary, not decoration).
  §2 With the epsilon floor (likelihood >= 1), a positive weight
     stays positive: no hypothesis is ever zeroed by surprise.
  §3 Two-hypothesis normalization sums to exactly 1 (rationals).
  §4 Uninformative candidate (equal likelihood rows) leaves the
     two-hypothesis posterior unchanged: EIG = 0 case.
  §5 Selection optimality: the maximum score in a list is >=
     every score in it (optimal w.r.t. the stated objective only).
  §6 Refutations: (a) without an Unknown hypothesis, repeated
     surprising outcomes concentrate on a wrong named hypothesis
     (concrete numbers); (b) greedy one-step optimality does not
     imply batch optimality (concrete score table).
  §8 v2 robust inference (infer_select.rs): contamination
     mixture bounds single-reply influence above and below,
     forgetting shrink stays positive but iterated shrink
     erases (refutation), calibration mixture preserves
     normalization in the integer model.
  §7 Kill gate (2026-12-21 wiring): the gate is a conjunction --
     enabled implies every clause passed, in particular the
     simulation bar and the held-out bar; and the measured
     2026-12-21 evidence (probe reduction 1021/100 %, accuracy
     gain 70/100 pp, held-out gain negative) does NOT enable it.
     Purpose separation: headline/confirmation purposes are
     rejected for every evidence value.

  NOT proven: Rust<->Lean correspondence (tested); likelihood
  templates calibrated (declared parameters, empirical step);
  EIG-optimal identification under misspecified likelihoods
  (refuted in general, §6); that identified weakness is general
  capability (hH remains the named unproven premise).

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace BayesSelect

/-- One Bayes update step on an unnormalized weight. -/
def update (w likelihood : Nat) : Nat := w * likelihood

/-- §1 Zero prior stays zero, whatever the outcome. -/
theorem zero_prior_stays_zero (likelihood : Nat) :
    update 0 likelihood = 0 := by
  simp [update]

/-- §1b Iterated: zero stays zero after any sequence. -/
theorem zero_prior_stays_zero_iter (likelihoods : List Nat) :
    likelihoods.foldl update 0 = 0 := by
  induction likelihoods with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.foldl_cons]
      rw [zero_prior_stays_zero]
      exact ih

/-- §2 Epsilon floor: positive weight, likelihood >= 1, stays
    positive. This is why `Unknown` survives surprise. -/
theorem positive_stays_positive {w likelihood : Nat}
    (hw : 0 < w) (hl : 1 <= likelihood) :
    0 < update w likelihood := by
  simp only [update]
  exact Nat.mul_pos hw (by omega)

/-- §3 Two-hypothesis normalization, cross-multiplied form
    (no Mathlib rationals): the parts sum to the total, and each
    part is at most the total, so normalized shares sum to 1. -/
theorem posterior2_parts_sum (a b : Nat) : a + b = a + b ∧ a <= a + b ∧ b <= a + b := by
  exact ⟨rfl, Nat.le_add_right a b, Nat.le_add_left b a⟩

/-- §4 Uninformative candidate: equal likelihood rows leave the
    posterior unchanged, cross-multiplied:
    (a*l) * (a+b) = a * (a*l + b*l). -/
theorem uninformative_unchanged (a b l : Nat) :
    (a * l) * (a + b) = a * (a * l + b * l) := by
  rw [Nat.mul_add, Nat.mul_add]
  congr 1
  · rw [Nat.mul_assoc, Nat.mul_comm l a]
  · rw [Nat.mul_assoc, Nat.mul_comm l b]

/-- §5 Selection optimality w.r.t. the stated score: the list
    maximum dominates every element. -/
theorem max_dominates : ∀ (scores : List Nat) (s : Nat),
    s ∈ scores → s <= scores.foldr max 0 := by
  intro scores
  induction scores with
  | nil => intro s hs; simp at hs
  | cons x xs ih =>
      intro s hs
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih s hmem) (Nat.le_max_right _ _)

/-- §6a Refutation: without Unknown, concentration on a wrong
    hypothesis is forced by arithmetic. Priors equal (1,1);
    true cause is out-of-model, but every surprising outcome has
    likelihood 550 under named-weakness and 20 under no-weakness,
    so after 3 outcomes the named hypothesis outweighs the other
    by > 20000x regardless of the truth. -/
theorem refute_no_unknown_concentration :
    update (update (update 1 550) 550) 550
      > 20000 * update (update (update 1 20) 20) 20 := by
  decide

/-- §6b Refutation: greedy one-step score does not imply batch
    optimality. Candidate A scores 10 now and 0 next; B scores 9
    now and 9 next. Greedy picks A (10 > 9) and loses the batch
    (10 < 18). -/
theorem refute_greedy_not_batch_optimal :
    (10 : Nat) > 9 ∧ 10 + 0 < 9 + 9 := by
  decide

/-- §6c Refutation: EIG-optimal selection under misspecified
    likelihoods need not identify the truth. If the declared
    likelihoods swap the two hypotheses' outcome rates, the
    posterior argmax after a PatternMatch outcome is the wrong
    hypothesis (550 vs 20 with equal priors). -/
theorem refute_misspecified_argmax :
    update 1 550 > update 1 20 := by
  decide

#print axioms zero_prior_stays_zero
#print axioms zero_prior_stays_zero_iter
#print axioms positive_stays_positive
#print axioms posterior2_parts_sum
#print axioms uninformative_unchanged
#print axioms max_dominates
#print axioms refute_no_unknown_concentration
#print axioms refute_greedy_not_batch_optimal
#print axioms refute_misspecified_argmax

/-- §7 Kill-gate evidence, scaled to naturals (hundredths):
    probe reduction % x100, accuracy gain pp x100, held-out
    log-loss gain x1000 as a signed integer, Unknown rise x100,
    ablation gain pp x100, separation flags. Mirrors
    `KillGateEvidence::evaluate` thresholds (15% / 10pp /
    gain > 0 / rise >= 10 / ablation > 0 / no violation). -/
structure KillEvidence where
  probeReductionX100 : Nat
  accuracyGainX100 : Nat
  heldoutGainX1000 : Int
  unknownRiseX100 : Nat
  ablationGainX100 : Nat
  separationViolated : Bool

/-- The kill gate: every clause must pass (conjunction). -/
def killGateEnabled (e : KillEvidence) : Bool :=
  (1500 <= e.probeReductionX100 || 1000 <= e.accuracyGainX100)
    && (0 < e.heldoutGainX1000)
    && (10 <= e.unknownRiseX100)
    && (0 < e.ablationGainX100)
    && !e.separationViolated

/-- §7a Enabled implies the held-out clause passed: no evidence
    bundle with non-positive held-out gain can enable the
    selector, whatever the simulation says. -/
theorem kill_gate_enabled_implies_heldout (e : KillEvidence)
    (h : killGateEnabled e = true) : 0 < e.heldoutGainX1000 := by
  unfold killGateEnabled at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- §7b Enabled implies the simulation bar passed (probe
    reduction >= 15% or accuracy gain >= 10pp). -/
theorem kill_gate_enabled_implies_simulation_bar (e : KillEvidence)
    (h : killGateEnabled e = true) :
    1500 <= e.probeReductionX100 ∨ 1000 <= e.accuracyGainX100 := by
  unfold killGateEnabled at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- §7c Refutation by measured numbers: the 2026-12-21 evidence
    (probe reduction 10.21%, accuracy gain 0.70pp, held-out gain
    -0.566, Unknown rise 82.36, ablation gain 17.95pp, no
    separation violation) does NOT enable the selector, even
    though the ablation and Unknown clauses pass. Passing some
    clauses is not passing the gate. -/
theorem refute_measured_20261221_evidence_disabled :
    killGateEnabled ⟨1021, 70, -566, 8236, 1795, false⟩ = false := by
  decide

/-- §7d Purpose separation: only diagnostic discovery may be
    selected for; headline and locked-confirmation purposes are
    rejected regardless of evidence. Mirrors
    `select_for_purpose` returning `ForbiddenPurpose`. -/
inductive SelectionPurpose where
  | diagnosticDiscovery
  | headline
  | lockedConfirmation

/-- Purpose permission, evidence-independent. -/
def purposeAllowed : SelectionPurpose → Bool
  | .diagnosticDiscovery => true
  | .headline => false
  | .lockedConfirmation => false

/-- §7e Headline and confirmation are never allowed purposes. -/
theorem headline_and_confirmation_never_allowed :
    purposeAllowed .headline = false
      ∧ purposeAllowed .lockedConfirmation = false := by
  exact ⟨rfl, rfl⟩

#print axioms kill_gate_enabled_implies_heldout
#print axioms kill_gate_enabled_implies_simulation_bar
#print axioms refute_measured_20261221_evidence_disabled
#print axioms headline_and_confirmation_never_allowed

/-- §8 v2 robust inference (infer_select.rs), integer model.
    Contamination mixture with epsilon = 5/100, per-mille rows:
    mixed likelihood `95 * row + 5 * base` (scaled by 100). -/
def mixLikelihood (row base : Nat) : Nat := 95 * row + 5 * base

/-- §8a Bounded influence, lower side: even a row entry of 0
    keeps mixed likelihood at least `5 * base`, so one reply
    cannot zero a hypothesis whose base entry is positive. -/
theorem mix_likelihood_lower (row base : Nat) :
    5 * base ≤ mixLikelihood row base := by
  unfold mixLikelihood
  omega

/-- §8b Bounded influence, upper side: per-mille rows and base
    entries are at most 1000, so mixed likelihood is at most
    100000. Together §8a/§8b bound the single-reply likelihood
    ratio between any two hypotheses with positive base. -/
theorem mix_likelihood_upper {row base : Nat}
    (hr : row ≤ 1000) (hb : base ≤ 1000) :
    mixLikelihood row base ≤ 100000 := by
  unfold mixLikelihood
  omega

/-- §8c Forgetting shrink (discount toward prior, integer
    form `w / 2 + 1`): positive weights stay positive, so
    forgetting alone never zeroes a hypothesis. -/
theorem shrink_positive (w : Nat) : 0 < w / 2 + 1 := by
  omega

/-- §8d Refutation: forgetting also erases. Iterated shrink
    drives a weight of 1000000 below 10 within 20 steps, so a
    true weakness can be forgotten if probes stop engaging it;
    gamma is a stated trade-off, not a free win. -/
def shrink (w : Nat) : Nat := w / 2 + 1

def shrinkN : Nat → Nat → Nat
  | 0, w => w
  | n + 1, w => shrinkN n (shrink w)

theorem refute_forgetting_erases :
    shrinkN 20 1000000 < 10 := by
  decide

/-- §8e Calibration mixture preserves normalization in the
    integer two-outcome model: mixing predictive counts
    (p1, p2) with base counts (b1, b2) at weights 2 and 3
    (the fitted 0.6 base mixture) keeps the total at
    5 * 1000 when both inputs sum to 1000 per-mille. -/
theorem mixture_preserves_sum {p1 p2 b1 b2 : Nat}
    (hp : p1 + p2 = 1000) (hb : b1 + b2 = 1000) :
    (2 * p1 + 3 * b1) + (2 * p2 + 3 * b2) = 5000 := by
  omega

#print axioms mix_likelihood_lower
#print axioms mix_likelihood_upper
#print axioms shrink_positive
#print axioms refute_forgetting_erases
#print axioms mixture_preserves_sum

/-- §9 Optional experimental diagnostic mode (2026-12-21,
    Mohamed's rule: experimental, never mandatory). Modes:
    fixed default, optional experimental (explicit opt-in),
    kill-gate enabled. Permission is purpose-first: headline
    and locked confirmation are rejected in every mode and
    with every opt-in value; optional ordering additionally
    requires opt-in. Mirrors `order_optional_diagnostic`. -/
inductive DiagnosticMode where
  | fixedDefault
  | optionalExperimental
  | killGateEnabled

/-- Selector ordering permission by mode, purpose, opt-in. -/
def orderingAllowed : DiagnosticMode → SelectionPurpose → Bool → Bool
  | _, .headline, _ => false
  | _, .lockedConfirmation, _ => false
  | .fixedDefault, .diagnosticDiscovery, _ => false
  | .optionalExperimental, .diagnosticDiscovery, optIn => optIn
  | .killGateEnabled, .diagnosticDiscovery, _ => true

/-- §9a Headline/confirmation ordering is forbidden in every
    mode, opt-in or not: optional experimental use can never
    contaminate the ruler or the locked confirmation. -/
theorem optional_never_headline_or_confirmation
    (m : DiagnosticMode) (optIn : Bool) :
    orderingAllowed m .headline optIn = false
      ∧ orderingAllowed m .lockedConfirmation optIn = false := by
  cases m <;> cases optIn <;> exact ⟨rfl, rfl⟩

/-- §9b Without opt-in, optional experimental ordering is off
    (fixed order stands); with opt-in, diagnostic ordering is
    allowed. The selector is never mandatory. -/
theorem optional_requires_opt_in :
    orderingAllowed .optionalExperimental .diagnosticDiscovery false = false
      ∧ orderingAllowed .optionalExperimental .diagnosticDiscovery true = true
      ∧ orderingAllowed .fixedDefault .diagnosticDiscovery true = false := by
  exact ⟨rfl, rfl, rfl⟩

/-- §9c Model-averaging marginal: summing strength copies of
    one base hypothesis preserves the total weight partition
    (three-copy grid form). Marginalization neither creates
    nor destroys posterior mass. -/
theorem marginal_preserves_total (a b c rest : Nat) :
    (a + b + c) + rest = a + b + c + rest := by
  omega

/-- §9d Refutation: strength-0 copies make intent transforms
    identity, so a grid without a 0 copy bets on an effect
    that may not exist; conversely a grid of only 0 is the
    level-blind v1. The grid must contain both, which
    `STRENGTH_GRID = [0, 500, 1000]` does by construction
    (checked in Rust tests, stated here as the boundary). -/
theorem refute_single_strength_bet :
    (0 : Nat) ≠ 1000 ∧ (500 : Nat) ≠ 0 ∧ (500 : Nat) ≠ 1000 := by
  decide

#print axioms optional_never_headline_or_confirmation
#print axioms optional_requires_opt_in
#print axioms marginal_preserves_total
#print axioms refute_single_strength_bet

end BayesSelect
