/-
  AgiGraded.lean -- agi-graded-v1, 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * This root replaces binary separation (killed twice: beam solvers
    succeed graded by width) with a graded score: success as a function
    of search budget, capability estimate = smallest budget reaching a
    declared threshold.
  * Monotonicity is proved ONLY for stage correctness under the
    cumulative/nested budget (candidate set grows with budget). Plain
    beam success is REFUTED as monotone in general below, and
    final-answer equality is REFUTED as monotone even cumulatively
    (downstream collision luck: a wrong stage value can collide to
    the ideal final, and a wider budget can lose that luck; observed
    in Rust dev seeds). In Rust both are measured, not assumed.
  * Necessity is DEFINITION-RELATIVE with graded thresholds only:
    below a declared per-capability budget threshold refutes candidacy
    under that declared definition, nothing more. Unconditional
    necessity, unconditional sufficiency for a finite test, and a
    single unconditional posterior P(AGI | pass) are REFUTED below.
    Posteriors are conditional on declared prior / sensitivity /
    false-pass-at-budget, and graded evidence (lower false-pass at
    higher budget) raises the posterior only under those declarations.
  * Every assumption is an explicit hypothesis. No empirical or
    testable axiom is introduced; `#print axioms` follows every
    theorem.
  * No theorem here binds the Rust module `agi_graded.rs`, its beam
    solver, or its curve to capabilities. The soundness premise
    `budget-needed -> capability level` is an explicit open
    hypothesis. No real model is measured here.
  * Product headline stays refused: memorisation ruler pass 0/11,
    fail 11/11, unknown 0/11.
-/

namespace AgiGraded

/-- Success of one solver/task as a function of search budget. -/
abbrev Success := Nat → Bool

/-- Budget monotonicity: success at a smaller budget persists. -/
def Monotone (s : Success) : Prop :=
  ∀ a b : Nat, a ≤ b → s a = true → s b = true

/-- Cumulative budget success: some plain width `≤ b` succeeds.
    This is the Rust `cumulative = true` mode (widths swept `≤ B`),
    applied to greedy-stage correctness. -/
def Cumulative (plain : Success) : Success :=
  fun b => decide (∃ w : Nat, w ≤ b ∧ plain w = true)

/-- Cumulative stage success is monotone: the candidate set is nested. -/
theorem cumulative_monotone (plain : Success) :
    Monotone (Cumulative plain) := by
  intro a b hab ha
  simp only [Cumulative, decide_eq_true_eq] at ha ⊢
  obtain ⟨w, hw, hsucc⟩ := ha
  exact ⟨w, Nat.le_trans hw hab, hsucc⟩
#print axioms cumulative_monotone

/-- Plain (non-nested) success need NOT be monotone: refutation of
    any unconditional plain-beam monotonicity claim. -/
theorem plain_not_monotone_in_general :
    ¬ ∀ s : Success, Monotone s := by
  intro h
  have h12 := h (fun n => decide (n = 1)) 1 2 (by omega) rfl
  simp at h12
#print axioms plain_not_monotone_in_general

/-- Final-answer equality need NOT be monotone even when stage
    correctness is: collision luck countermodel. Stage value is wrong
    at budget 1 but collides to the ideal final; at budget 2 it is a
    different wrong value. Abstract refutation of the naive claim. -/
theorem final_not_monotone_in_general :
    ∃ finalSucc : Success, ¬ Monotone finalSucc := by
  refine ⟨fun n => decide (n = 1), ?_⟩
  intro h
  have h12 := h 1 2 (by omega) rfl
  simp at h12
#print axioms final_not_monotone_in_general

/-- Number of tasks (success functions) succeeding at budget `b`. -/
def countSucc (ss : List Success) (b : Nat) : Nat :=
  (ss.filter fun s => s b).length

/-- The success curve is monotone if every task's success is. -/
theorem curve_monotone (ss : List Success)
    (h : ∀ s ∈ ss, Monotone s) :
    ∀ a b : Nat, a ≤ b → countSucc ss a ≤ countSucc ss b := by
  intro a b hab
  induction ss with
  | nil => simp [countSucc]
  | cons s rest ih =>
    have hs : Monotone s := h s (by simp)
    have hrest : ∀ x ∈ rest, Monotone x :=
      fun x hx => h x (List.mem_cons_of_mem s hx)
    have ih' := ih hrest
    simp only [countSucc, List.filter_cons] at ih' ⊢
    by_cases ha : s a = true
    · have hb : s b = true := hs a b hab ha
      simp [ha, hb]
      omega
    · have ha' : s a = false := by
        cases hsa : s a with
        | false => rfl
        | true => exact absurd hsa ha
      simp [ha']
      by_cases hb : s b = true
      · simp [hb]; omega
      · have hb' : s b = false := by
          cases hsb : s b with
          | false => rfl
          | true => exact absurd hsb hb
        simp [hb']; exact ih'
#print axioms curve_monotone

/-- Threshold crossing: first budget at which success holds. This is
    the per-task capability estimate (minimal width). -/
def Crossing (s : Success) (b : Nat) : Prop :=
  s b = true ∧ ∀ c : Nat, c < b → s c = false

/-- The crossing budget is unique when it exists: the capability
    estimate is well-defined, not a choice. -/
theorem crossing_unique (s : Success) {b₁ b₂ : Nat}
    (h₁ : Crossing s b₁) (h₂ : Crossing s b₂) : b₁ = b₂ := by
  rcases Nat.lt_trichotomy b₁ b₂ with h | h | h
  · have hlt := h₂.2 b₁ h
    rw [h₁.1] at hlt
    exact absurd hlt (by simp)
  · exact h
  · have hlt := h₁.2 b₂ h
    rw [h₂.1] at hlt
    exact absurd hlt (by simp)
#print axioms crossing_unique

/-- A crossing exists whenever success holds somewhere: the estimate
    is attained at or below any successful budget. Constructive:
    bounded search over `List.range`. -/
theorem crossing_exists (s : Success) (B : Nat) (hB : s B = true) :
    ∃ b : Nat, b ≤ B ∧ Crossing s b := by
  have key : ∀ n b : Nat, b ≤ n → s b = true →
      ∃ b' : Nat, b' ≤ b ∧ Crossing s b' := by
    intro n
    induction n with
    | zero =>
      intro b hb hsb
      have hb0 : b = 0 := by omega
      subst hb0
      exact ⟨0, Nat.le_refl 0, hsb,
        fun c hc => absurd hc (Nat.not_lt_zero c)⟩
    | succ n ih =>
      intro b hb hsb
      by_cases hbn : b ≤ n
      · exact ih b hbn hsb
      · have hbeq : b = n + 1 := by omega
        subst hbeq
        by_cases hsearch : (List.range (n + 1)).any s = true
        · obtain ⟨b', hbmem, hbs⟩ := List.any_eq_true.mp hsearch
          have hb' : b' ≤ n := by
            have hlt := List.mem_range.mp hbmem
            omega
          obtain ⟨b'', hb'', hcross⟩ := ih b' hb' hbs
          exact ⟨b'', by omega, hcross⟩
        · have hnone : ∀ c : Nat, c < n + 1 → s c = false := by
            intro c hc
            cases hsc : s c with
            | false => rfl
            | true =>
              have hmem : c ∈ List.range (n + 1) :=
                List.mem_range.mpr hc
              have hany : (List.range (n + 1)).any s = true :=
                List.any_eq_true.mpr ⟨c, hmem, hsc⟩
              exact absurd hany hsearch
          exact ⟨n + 1, Nat.le_refl _, hsb, hnone⟩
  exact key B B (Nat.le_refl B) hB
#print axioms crossing_exists

/-- The crossing is at or below every successful budget: the estimate
    never overstates the budget a successful solver used. -/
theorem crossing_le_success (s : Success) {b B : Nat}
    (hcross : Crossing s b) (hB : s B = true) : b ≤ B := by
  by_cases h : b ≤ B
  · exact h
  · have hlt : B < b := by omega
    have hfalse := hcross.2 B hlt
    rw [hB] at hfalse
    exact absurd hfalse (by simp)
#print axioms crossing_le_success

/-- Curve-level threshold predicate: at least `num/den` of the tasks
    succeed at budget `b` (exact integer form, as in Rust). -/
def ThresholdMet (ss : List Success) (num den b : Nat) : Prop :=
  num * ss.length ≤ den * countSucc ss b

/-- If every task is monotone, the threshold predicate is monotone in
    budget, so `budget_for_threshold` crosses at most once upward. -/
theorem threshold_met_monotone (ss : List Success)
    (h : ∀ s ∈ ss, Monotone s) (num den : Nat) :
    ∀ a b : Nat, a ≤ b → ThresholdMet ss num den a →
      ThresholdMet ss num den b := by
  intro a b hab ha
  unfold ThresholdMet at ha ⊢
  exact Nat.le_trans ha
    (Nat.mul_le_mul_left den (curve_monotone ss h a b hab))
#print axioms threshold_met_monotone

/-- Composite (two chained stages) success at budget `b` requires
    both stages: weakest link, graded form. Hypothesis form: the
    composition law is declared, not derived from Rust. -/
theorem composite_weakest_link (s₁ s₂ comp : Success)
    (hcomp : ∀ b : Nat, comp b = (s₁ b && s₂ b)) (b : Nat)
    (hfail : s₁ b = false) : comp b = false := by
  rw [hcomp b, hfail]
  rfl
#print axioms composite_weakest_link

/-- Composite crossing is the max of stage crossings: the composite
    capability estimate is set by the hardest stage. -/
theorem composite_crossing_max (s₁ s₂ comp : Success)
    (hcomp : ∀ b : Nat, comp b = (s₁ b && s₂ b))
    (hm₁ : Monotone s₁) (hm₂ : Monotone s₂)
    {b₁ b₂ : Nat} (hc₁ : Crossing s₁ b₁) (hc₂ : Crossing s₂ b₂) :
    Crossing comp (max b₁ b₂) := by
  constructor
  · rw [hcomp]
    have h1 : s₁ (max b₁ b₂) = true :=
      hm₁ b₁ (max b₁ b₂) (Nat.le_max_left b₁ b₂) hc₁.1
    have h2 : s₂ (max b₁ b₂) = true :=
      hm₂ b₂ (max b₁ b₂) (Nat.le_max_right b₁ b₂) hc₂.1
    rw [h1, h2]
    rfl
  · intro c hc
    rw [hcomp]
    have hcases : c < b₁ ∨ c < b₂ := by omega
    rcases hcases with h | h
    · rw [hc₁.2 c h]; rfl
    · rw [hc₂.2 c h]
      cases s₁ c <;> rfl
#print axioms composite_crossing_max

/-- Graded candidate under a declared definition: every capability
    level meets its declared budget threshold. `Cap` is abstract;
    levels and thresholds are declared, never derived here. -/
def Candidate {Cap : Type} (threshold level : Cap → Nat) : Prop :=
  ∀ c : Cap, threshold c ≤ level c

/-- Graded necessity, definition-relative: below threshold on one
    capability refutes candidacy under that declared definition. -/
theorem graded_necessity {Cap : Type} (threshold level : Cap → Nat)
    (c : Cap) (h : level c < threshold c) :
    ¬ Candidate threshold level := by
  intro hcand
  have := hcand c
  omega
#print axioms graded_necessity

/-- Weakest link: candidacy implies every capability meets threshold. -/
theorem candidate_weakest_link {Cap : Type}
    (threshold level : Cap → Nat) (h : Candidate threshold level)
    (c : Cap) : threshold c ≤ level c :=
  h c
#print axioms candidate_weakest_link

/-- Unconditional necessity is REFUTED: the same levels are a
    candidate under one declared definition and not under another.
    Necessity without a declared definition is meaningless. -/
theorem unconditional_necessity_refuted :
    ∃ (threshold₁ threshold₂ level : Nat → Nat),
      Candidate threshold₁ level ∧ ¬ Candidate threshold₂ level := by
  refine ⟨fun _ => 0, fun _ => 1, fun _ => 0, ?_, ?_⟩
  · intro _c; exact Nat.zero_le _
  · intro h
    have := h 0
    simp at this
#print axioms unconditional_necessity_refuted

/-- Compensation countermodel: an average-grade definition passes
    levels (10, 0) against thresholds (5, 5) while the weakest-link
    definition fails them. Which one is "AGI" is a definition choice,
    not a theorem. -/
theorem compensation_countermodel :
    (10 + 0 ≥ 5 + 5) ∧ ¬ Candidate (fun _c : Bool => 5)
      (fun c : Bool => if c then 10 else 0) := by
  constructor
  · omega
  · intro h
    have := h false
    simp at this
#print axioms compensation_countermodel

/-- Unconditional sufficiency for a finite test is REFUTED: a lookup
    solver passes the finite test with capability level 0, below any
    positive threshold. Pass does not imply candidacy. -/
theorem unconditional_sufficiency_refuted :
    ∃ (pass : Prop) (threshold level : Nat → Nat),
      pass ∧ ¬ Candidate threshold level := by
  refine ⟨True, fun _ => 1, fun _ => 0, trivial, ?_⟩
  intro h
  have := h 0
  simp at this
#print axioms unconditional_sufficiency_refuted

/-- Bayes numerator/denominator in per-mille integers:
    posterior = prior*sens / (prior*sens + (1000-prior)*fpr).
    `fpr` is the false-pass rate AT the declared budget: graded
    evidence enters through `fpr`, declared, not measured here. -/
def postNum (prior sens : Nat) : Nat := prior * sens

/-- Bayes denominator, per-mille integers. -/
def postDen (prior sens fpr : Nat) : Nat :=
  prior * sens + (1000 - prior) * fpr

/-- Graded evidence: at fixed declared prior/sensitivity, a lower
    false-pass rate (higher budget, harder to fake) gives a posterior
    at least as high, in exact cross-multiplied form. -/
theorem posterior_monotone_in_evidence (prior sens fpr₁ fpr₂ : Nat)
    (_hprior : prior ≤ 1000) (h : fpr₁ ≤ fpr₂) :
    postNum prior sens * postDen prior sens fpr₂ ≥
      postNum prior sens * postDen prior sens fpr₁ := by
  unfold postDen
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left (1000 - prior) h) _
#print axioms posterior_monotone_in_evidence

/-- A single unconditional posterior percentage is REFUTED: the same
    pass gives ≈0.99% under (prior 1‰, sens 1000‰, fpr 100‰) and
    ≈99.9% under (prior 500‰, sens 1000‰, fpr 1‰); cross-multiplied
    fractions differ. Any quoted percentage must carry its declared
    prior/sensitivity/false-pass scenario. -/
theorem unconditional_posterior_refuted :
    postNum 1 1000 * postDen 500 1000 1 ≠
      postNum 500 1000 * postDen 1 1000 100 := by
  decide
#print axioms unconditional_posterior_refuted

/-- Posterior is strictly between 0 and 1 in cross-multiplied form
    under declared positivity: pass is evidence, never certainty. -/
theorem posterior_not_certain (prior sens fpr : Nat)
    (hprior : prior < 1000) (hfpr : 0 < fpr) :
    postNum prior sens < postDen prior sens fpr := by
  unfold postNum postDen
  have hpos : 0 < (1000 - prior) * fpr :=
    Nat.mul_pos (by omega) hfpr
  omega
#print axioms posterior_not_certain

/-- Budget-form graded necessity: if the crossing (minimal solving
    budget) is above the declared threshold, success at the threshold
    budget is false. A party that cannot solve within the declared
    budget is not a candidate under that graded definition. -/
theorem crossing_above_threshold_fails (s : Success) {b threshold : Nat}
    (hcross : Crossing s b) (h : threshold < b) :
    s threshold = false :=
  hcross.2 threshold h
#print axioms crossing_above_threshold_fails

/-- Declared graded candidacy in budget form: budget-needed at or
    below the declared threshold on every capability. Whether
    budget-needed measures capability is the open soundness premise:
    NOT proved here, NOT measured on any real model. -/
def CandidateBudget {Cap : Type} (threshold budgetNeeded : Cap → Nat) :
    Prop :=
  ∀ c : Cap, budgetNeeded c ≤ threshold c

/-- Budget-form graded necessity, definition-relative: one capability
    needing more than the declared threshold refutes candidacy under
    that definition. Supplying the soundness premise above is where
    the empirical work must go; this theorem does not supply it. -/
theorem budget_necessity {Cap : Type}
    (threshold budgetNeeded : Cap → Nat)
    (c : Cap) (h : threshold c < budgetNeeded c) :
    ¬ CandidateBudget threshold budgetNeeded := by
  intro hcand
  have h1 := hcand c
  omega
#print axioms budget_necessity

end AgiGraded
