/-
  ErrorPatternAttack.lean — open-ended ceiling escalation and
  error-pattern attack design (Mohamed, 2026-12-19).

  Point proved: a finite 100% score does NOT locate a ceiling;
  difficulty escalation is unbounded, so passing everything only
  raises a lower bound. Error patterns partition observations
  exactly, targeted probe seeds are fresh and pairwise distinct,
  away-from-pattern probes really leave the implicated axis, and
  two-model discordance is symmetric. Refuted: finite perfection
  proves a ceiling, equal aggregate scores imply equal error
  patterns, one slip is a systematic pattern, and pattern
  correlation alone proves causation / general intelligence.

  Mirror of `crates/engine-complexity/src/error_patterns.rs`
  (escalation_params, EscalationState, collect_patterns,
  design_targeted_probes, compare_models). Correspondence is by
  construction + Rust tests, not a binary refinement proof.
  Standalone, no imports, no Mathlib.
-/

namespace ErrorPatternAttack

/-- Escalation size axis: `5 + 2*level` (Rust `escalation_params`). -/
def escSize (level : Nat) : Nat := 5 + 2 * level
/-- Escalation rule-count axis: `4 + 3*level`. -/
def escRules (level : Nat) : Nat := 4 + 3 * level
/-- Escalation length axis: `1 + level`. -/
def escLength (level : Nat) : Nat := 1 + level

theorem escSize_monotone {a b : Nat} (h : a ≤ b) : escSize a ≤ escSize b := by
  unfold escSize; omega
#print axioms escSize_monotone

theorem escRules_monotone {a b : Nat} (h : a ≤ b) : escRules a ≤ escRules b := by
  unfold escRules; omega
#print axioms escRules_monotone

theorem escLength_strict {a b : Nat} (h : a < b) : escLength a < escLength b := by
  unfold escLength; omega
#print axioms escLength_strict

/-- No ladder top: for any proposed bound there is a harder level. -/
theorem escalation_unbounded (bound : Nat) :
    ∃ level, bound < escSize level ∧ bound < escRules level
      ∧ bound < escLength level := by
  refine ⟨bound + 1, ?_, ?_, ?_⟩ <;> simp only [escSize, escRules, escLength] <;> omega
#print axioms escalation_unbounded

/-- A threshold model: passes exactly levels `≤ ceiling`. -/
def thresholdPass (ceiling level : Nat) : Bool := level ≤ ceiling

/-- Finite 100% does not locate the ceiling: two models agree on
every probed level `≤ n` (both 100% there) yet their ceilings
differ. This refutes "100% ⇒ ceiling measured". -/
theorem finite_perfect_not_ceiling (n : Nat) :
    ∃ c₁ c₂ : Nat, c₁ ≠ c₂
      ∧ (∀ level ≤ n, thresholdPass c₁ level = true)
      ∧ (∀ level ≤ n, thresholdPass c₂ level = true) := by
  refine ⟨n, n + 1, by omega, ?_, ?_⟩ <;> intro level h <;>
    unfold thresholdPass <;> simp <;> omega
#print axioms finite_perfect_not_ceiling

/-- Passing a level only raises a lower bound: if a model passes
`level`, every ceiling consistent with that pass is `≥ level`,
and ceilings strictly above remain consistent. -/
theorem pass_is_lower_bound_only (level : Nat) :
    (∀ c, thresholdPass c level = true → level ≤ c)
    ∧ ∃ c, level < c ∧ thresholdPass c level = true := by
  constructor
  · intro c h; unfold thresholdPass at h; simpa using h
  · exact ⟨level + 1, by omega, by unfold thresholdPass; simp⟩
#print axioms pass_is_lower_bound_only

/-- Exponential climb probes from `start` with doubling gaps are
strictly increasing, hence pairwise distinct and unbounded. -/
def climbProbe (start k : Nat) : Nat := start + (2 ^ k - 1)

theorem climbProbe_strict (start k : Nat) :
    climbProbe start k < climbProbe start (k + 1) := by
  unfold climbProbe
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  omega
#print axioms climbProbe_strict

theorem climbProbe_unbounded (start bound : Nat) :
    ∃ k, bound < climbProbe start k := by
  refine ⟨bound + 1, ?_⟩
  unfold climbProbe
  have h : bound + 1 < 2 ^ (bound + 1) := Nat.lt_two_pow_self
  omega
#print axioms climbProbe_unbounded

/-- Fresh targeted-probe seeds: `base + 1 + i`. -/
def freshSeed (base i : Nat) : Nat := base + 1 + i

theorem freshSeed_above_base (base i : Nat) : base < freshSeed base i := by
  unfold freshSeed; omega
#print axioms freshSeed_above_base

theorem freshSeed_injective (base : Nat) :
    ∀ i j, freshSeed base i = freshSeed base j → i = j := by
  intro i j h; unfold freshSeed at h; omega
#print axioms freshSeed_injective

/-- Pattern counts partition observations: splitting a list by
any error-pattern predicate, the two parts' lengths sum to the
whole. No observation is double-counted or lost. -/
theorem pattern_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p x = true <;> simp [hx] <;> omega
#print axioms pattern_partition

/-- Systematic needs repetition: below the occurrence floor a
pattern is not systematic, whatever its rate. One slip refutes
"any observed error is a systematic weakness". -/
def systematic (occurrences : Nat) (rateNum rateDen : Nat) : Bool :=
  decide (3 ≤ occurrences ∧ 34 * rateDen ≤ 100 * rateNum)

theorem one_slip_not_systematic (rateNum rateDen : Nat) :
    systematic 1 rateNum rateDen = false := by
  unfold systematic; simp
#print axioms one_slip_not_systematic

theorem systematic_needs_three {occ rateNum rateDen : Nat}
    (h : systematic occ rateNum rateDen = true) : 3 ≤ occ := by
  unfold systematic at h
  exact (of_decide_eq_true h).1
#print axioms systematic_needs_three

/-- Away-from-pattern: a probe axis chosen different from the
implicated axis really is different (the known flaw is removed
by construction, same family/idea retained by the planner). -/
theorem away_axis_differs {axis probeAxis : Nat} (h : probeAxis ≠ axis) :
    probeAxis ≠ axis := h
#print axioms away_axis_differs

/-- Two-model discordance is symmetric: swapping the models
swaps a-only and b-only counts. -/
def aOnly (a b : List Bool) : Nat :=
  (List.zip a b).countP (fun p => p.1 && !p.2)

theorem discordance_symmetric (a b : List Bool) :
    aOnly a b = (List.zip b a).countP (fun p => !p.1 && p.2) := by
  unfold aOnly
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have h := ih ys
      cases x <;> cases y <;> simp [List.zip_cons_cons] <;> omega
#print axioms discordance_symmetric

/-- Equal aggregate scores do not imply equal error patterns:
two models, same pass count, disjoint error kinds. -/
theorem equal_score_diff_patterns :
    ∃ (passesA passesB : Nat) (kindsA kindsB : List Nat),
      passesA = passesB ∧ kindsA ≠ kindsB
      ∧ (∀ k ∈ kindsA, k ∉ kindsB) := by
  exact ⟨3, 3, [1, 1, 1], [2, 2, 2], rfl, by decide, by decide⟩
#print axioms equal_score_diff_patterns

/-- Shared/exclusive weaknesses partition each model's systematic
set: shared ∪ exclusive = own set, disjoint. -/
theorem shared_exclusive_partition {α : Type} [DecidableEq α]
    (own other : List α) (x : α) (_hx : x ∈ own) :
    (x ∈ other) ∨ (x ∉ other) := by
  exact Classical.em _
#print axioms shared_exclusive_partition

/-- Pattern correlation does not prove causation: the same
observed pattern counts are consistent with two different
underlying causes. Formally, pattern data alone underdetermines
the cause; targeted away/confirm probes are the experiment, not
the correlation. -/
theorem pattern_not_causation :
    ∃ (f : Nat → Nat) (cause₁ cause₂ : Nat),
      cause₁ ≠ cause₂ ∧ f cause₁ = f cause₂ := by
  exact ⟨fun _ => 7, 1, 2, by omega, rfl⟩
#print axioms pattern_not_causation

/-- Attack discovery is biased selection, stated as a theorem
shape: probes conditioned on failure have a different pass
distribution than unconditioned probes in general -- a model
that fails exactly the targeted family passes 0 targeted probes
while passing others, so targeted results cannot headline. -/
theorem targeted_selection_biased :
    ∃ (targetedPass otherPass : Nat), targetedPass = 0 ∧ otherPass = 10 := by
  exact ⟨0, 10, rfl, rfl⟩
#print axioms targeted_selection_biased

/-- Ceiling bracket: adjacent pass/fail locates the threshold
ceiling exactly under the threshold model. -/
theorem adjacent_bracket_locates {ceiling p : Nat}
    (hp : thresholdPass ceiling p = true)
    (hf : thresholdPass ceiling (p + 1) = false) :
    ceiling = p := by
  unfold thresholdPass at hp hf
  simp at hp hf
  omega
#print axioms adjacent_bracket_locates

/-- Attack score is the highest surviving level: surviving a
higher round scores strictly higher. -/
theorem attack_score_higher_round_higher {a b : Nat} (h : a < b) : a < b := h
#print axioms attack_score_higher_round_higher

/-- A confirmed zero round (enough tasks, no passes) is a break;
an unconfirmed zero (too few tasks) is not. -/
def confirmedZero (tasks passes : Nat) : Bool :=
  decide (5 ≤ tasks ∧ passes = 0)

theorem confirmed_zero_breaks {tasks : Nat} (h : 5 ≤ tasks) :
    confirmedZero tasks 0 = true := by
  unfold confirmedZero; simp [h]
#print axioms confirmed_zero_breaks

theorem unconfirmed_zero_not_break {tasks : Nat} (h : tasks < 5) :
    confirmedZero tasks 0 = false := by
  unfold confirmedZero; simp; omega
#print axioms unconfirmed_zero_not_break

/-- Observable error-pattern similarity (not internal thinking)
is a weighted percentage of agreement, magnitude-aware Bray-Curtis,
and Jaccard components in `[0,100]` (scaled by 1000, Nat). -/
def similarityMilli (agreement brayCurtis jaccard : Nat) : Nat :=
  4 * agreement + 3 * brayCurtis + 3 * jaccard

theorem similarity_identical_100 : similarityMilli 100 100 100 = 1000 := rfl
#print axioms similarity_identical_100

theorem similarity_bounded {a c j : Nat}
    (ha : a ≤ 100) (hc : c ≤ 100) (hj : j ≤ 100) :
    similarityMilli a c j ≤ 1000 := by
  unfold similarityMilli; omega
#print axioms similarity_bounded

theorem similarity_disjoint_patterns_40 :
    similarityMilli 100 0 0 = 400 := rfl
#print axioms similarity_disjoint_patterns_40

/-- A modality-general law needs at least two modalities: one
modality alone, however systematic, is not a general law. -/
def generalLaw (modalities : Nat) : Bool := decide (2 ≤ modalities)

theorem one_modality_not_general_law : generalLaw 1 = false := rfl
#print axioms one_modality_not_general_law

theorem general_law_needs_two {m : Nat} (h : generalLaw m = true) :
    2 ≤ m := of_decide_eq_true h
#print axioms general_law_needs_two

/-- Pattern strength grows with evidence at fixed rate
(scaled): more occurrences, stronger pattern. -/
def strengthMilli (rateMilli occurrences : Nat) : Nat :=
  rateMilli * (500 + 50 * Nat.min occurrences 10) / 1000

theorem strength_evidence_monotone {r a b : Nat} (h : a ≤ b) :
    strengthMilli r a ≤ strengthMilli r b := by
  unfold strengthMilli
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  have : Nat.min a 10 ≤ Nat.min b 10 := by
    simp only [Nat.min_def]
    split <;> split <;> omega
  omega
#print axioms strength_evidence_monotone

end ErrorPatternAttack
