/-
  MemorizationCollapse.lean — Project 2, Proof Blue Team, LOOP ROUND 6
  (Mohamed's memorization-collapse idea: MEMORIZATION can be
  refuted with VARIED and COMPLEX tests that target it — whoever
  memorizes, their performance COLLAPSES).

  Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`,
  no `native_decide`. Every theorem carries exactly one
  `#print axioms` line. Namespace MC.

  THE MODEL: a task is its rule-kind list `t : List Nat`
  (its schema is the list; its "kind" `mcKind t` is the first
  rule). A solver is a scoring function `List Nat → Rat`.
  * INSTANCE-MEMORIZER `mcMemScore M`: scores 1 exactly on
    tasks in the memorized set M, 0 elsewhere.
  * SCHEMA-MEMORIZER `mcSchemaScore SM`: scores 1 exactly on
    tasks whose kind is in the stored schema set SM.
  * COMBINATION-MEMORIZER `mcComboScore MR`: scores 1 exactly
    on tasks whose EVERY rule is stored in MR — INCLUDING
    novel combinations of stored rules (a new order, a new
    subset, a new arrangement all score 1; Round 8, R36j).
    What it cannot do is score a task carrying a rule it does
    not store. "Complexity" here is ATOMIC-rule novelty only.

  THE CONDITIONS, AS EXPLICIT PREMISES (nothing smuggled):
  * FRESH: `∀ t ∈ F, t ∉ M` — no issued task is a memorized
    instance (the engine: fresh tasks every time).
  * DIVERSE (schema-disjoint): `∀ t ∈ F, mcKind t ∉ SM` — no
    issued task's schema is stored (the engine: diverse
    shapes/rules, schema-disjoint held-out families).
  * COMPLEX: `∀ t ∈ F, ∃ r ∈ t, r ∉ MR` — every issued task
    carries a rule the memorizer does not store (the engine:
    complex tasks, shortcut-removed relabeled variants).

  THE COLLAPSE (proved, conditional form):
  `mc_collapse_fresh` (fresh ⇒ instance-memorizer scores 0),
  `mc_collapse_schema_disjoint` (schema-disjoint ⇒
  schema-memorizer scores 0), `mc_collapse_complex` (complex ⇒
  combination-memorizer scores 0 — where "complex" means every
  task carries an UNSTORED rule; a family of novel combinations
  of stored rules scores the FULL length,
  `mc_combo_full_of_stored_rules`), `mc_collapse_bound`
  (instance-memorizer score ≤ number of memorized tasks in
  the family — with |M| fixed, the scored FRACTION → 0 as
  fresh tasks accumulate), `mc_memorizer_gap` (a memorizer
  that scores everything issued and nothing held-out has gap
  exactly the issued total).

  THE HONEST LIMIT, STATED IN THE FILE (not left to red):
  this refutes memorization of SPECIFIC instances/solutions.
  It does NOT by itself refute SCHEMA-level memorization —
  `mc_fresh_instance_not_fresh_schema` proves it: two FRESH
  instances ([1,2], [1,3], nothing memorized as instances)
  sharing kind 1 let the schema-memorizer score the full
  family (2 = length) while the instance-memorizer scores 0.
  Freshness-of-instance ≠ freshness-of-schema (red R17c). That
  is exactly what the schema-disjoint held-out families are
  for, and whether they actually separate schema-memorizers
  from general intelligence stays EMPIRICAL.

  ENGINE INSTRUMENTS (measurable check, named here, proved
  only in conditional form — never asserted about the real
  engine): the audit gain and the held-out gap (issued total
  minus held-out total).
  * CONFIRM the collapse if: a model with high issued total
    shows a large held-out gap (issued − held-out ≈ issued
    total) on fresh families AND X fails with a small audit
    gain (the audit's baselines do not memorize, so the gain
    stays small while the model's issued advantage is large).
  * REFUTE the collapse if: the held-out total stays high on
    fresh schema-disjoint families (the skill transfers), or
    X holds with a small gain (the issued advantage is
    explained by the audit, not by memory).
  * The schema-memorizer passes the instance test (fresh
    instances, full score) — only the schema-disjoint
    held-out families can catch it; if a model scores high
    there too, the collapse claim for that model is refuted
    and the transfer question is what remains.
-/

namespace MC

/-- A task's kind: its first rule (the schema's head). -/
def mcKind (t : List Nat) : Nat := t.headD 0

/-- INSTANCE-MEMORIZER: scores 1 exactly on memorized instances. -/
def mcMemScore (M : List (List Nat)) (t : List Nat) : Rat :=
  if t ∈ M then 1 else 0

/-- SCHEMA-MEMORIZER: scores 1 exactly on tasks whose kind is stored. -/
def mcSchemaScore (SM : List Nat) (t : List Nat) : Rat :=
  if mcKind t ∈ SM then 1 else 0

/-- COMBINATION-MEMORIZER: scores 1 exactly when every rule is stored. -/
def mcComboScore (MR : List Nat) (t : List Nat) : Rat :=
  if t.all (· ∈ MR) then 1 else 0

/-- How many tasks of a family are memorized instances. -/
def mcMemCount (M : List (List Nat)) : List (List Nat) → Nat
  | [] => 0
  | t :: F => (if t ∈ M then 1 else 0) + mcMemCount M F

/-- COLLAPSE, FRESHNESS: on a fresh family (no task memorized),
    the instance-memorizer scores 0. -/
theorem mc_collapse_fresh (M : List (List Nat)) : ∀ F : List (List Nat),
    (∀ t ∈ F, t ∉ M) → (F.map (mcMemScore M)).sum = 0
  | [] => by simp
  | t :: F => by
    intro h
    have ht : t ∉ M := h t (by simp)
    have hr : ∀ u ∈ F, u ∉ M := fun u hu => h u (by simp [hu])
    have ih := mc_collapse_fresh M F hr
    show mcMemScore M t + (F.map (mcMemScore M)).sum = 0
    rw [ih]
    show (if t ∈ M then (1 : Rat) else 0) + 0 = 0
    rw [ite_eq_right ht]
    grind
#print axioms mc_collapse_fresh

/-- FULL SCORE ON MEMORIZED FAMILY: on a family of memorized
    instances, the instance-memorizer scores the full length.
    (The other half of the gap: issued high, held-out 0.) -/
theorem mc_score_full_of_memorized (M : List (List Nat)) :
    ∀ F : List (List Nat),
    (∀ t ∈ F, t ∈ M) → (F.map (mcMemScore M)).sum = (F.length : Rat)
  | [] => by simp
  | t :: F => by
    intro h
    have ht : t ∈ M := h t (by simp)
    have hr : ∀ u ∈ F, u ∈ M := fun u hu => h u (by simp [hu])
    have ih := mc_score_full_of_memorized M F hr
    show mcMemScore M t + (F.map (mcMemScore M)).sum = ((t :: F).length : Rat)
    rw [ih]
    show (if t ∈ M then (1 : Rat) else 0) + (F.length : Rat) =
      ((t :: F).length : Rat)
    rw [ite_eq_left ht]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms mc_score_full_of_memorized

/-- COLLAPSE, DIVERSITY (schema-disjoint): on a family whose
    kinds are all unstored, the schema-memorizer scores 0. -/
theorem mc_collapse_schema_disjoint (SM : List Nat) :
    ∀ F : List (List Nat),
    (∀ t ∈ F, mcKind t ∉ SM) → (F.map (mcSchemaScore SM)).sum = 0
  | [] => by simp
  | t :: F => by
    intro h
    have ht : mcKind t ∉ SM := h t (by simp)
    have hr : ∀ u ∈ F, mcKind u ∉ SM := fun u hu => h u (by simp [hu])
    have ih := mc_collapse_schema_disjoint SM F hr
    show mcSchemaScore SM t + (F.map (mcSchemaScore SM)).sum = 0
    rw [ih]
    show (if mcKind t ∈ SM then (1 : Rat) else 0) + 0 = 0
    rw [ite_eq_right ht]
    grind
#print axioms mc_collapse_schema_disjoint

/-- FULL SCORE ON STORED SCHEMAS: on a family whose kinds are
    all stored, the schema-memorizer scores the full length —
    even when every instance is fresh. (The honest limit.) -/
theorem mc_schema_memorizer_full (SM : List Nat) :
    ∀ F : List (List Nat),
    (∀ t ∈ F, mcKind t ∈ SM) → (F.map (mcSchemaScore SM)).sum = (F.length : Rat)
  | [] => by simp
  | t :: F => by
    intro h
    have ht : mcKind t ∈ SM := h t (by simp)
    have hr : ∀ u ∈ F, mcKind u ∈ SM := fun u hu => h u (by simp [hu])
    have ih := mc_schema_memorizer_full SM F hr
    show mcSchemaScore SM t + (F.map (mcSchemaScore SM)).sum =
      ((t :: F).length : Rat)
    rw [ih]
    show (if mcKind t ∈ SM then (1 : Rat) else 0) + (F.length : Rat) =
      ((t :: F).length : Rat)
    rw [ite_eq_left ht]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms mc_schema_memorizer_full

/-- COLLAPSE, COMPLEXITY: on a family where every task carries
    a rule the memorizer does not store, the
    combination-memorizer scores 0. SCOPE, CORRECTED (Round 8,
    R36j): what the complexity condition buys is ATOMIC-rule
    novelty only — a task carrying one unstored rule scores 0.
    A novel COMBINATION of stored rules scores 1
    (`mc_combo_scores_novel_combination`); the condition says
    nothing about combinations, orderings, or subsets of stored
    rules, and it cannot hold for the rule-free task
    (`mc_complex_premise_fails_rule_free`). -/
theorem mc_collapse_complex (MR : List Nat) : ∀ F : List (List Nat),
    (∀ t ∈ F, ∃ r ∈ t, r ∉ MR) → (F.map (mcComboScore MR)).sum = 0
  | [] => by simp
  | t :: F => by
    intro h
    have hex : ∃ r ∈ t, r ∉ MR := h t (by simp)
    have hr : ∀ u ∈ F, ∃ r ∈ u, r ∉ MR := fun u hu => h u (by simp [hu])
    have ih := mc_collapse_complex MR F hr
    have hnot : ¬ (t.all (· ∈ MR) = true) := by
      intro hall
      obtain ⟨r, hrt, hrM⟩ := hex
      have hall' := (List.all_eq_true.mp hall) r hrt
      exact hrM (of_decide_eq_true hall')
    show mcComboScore MR t + (F.map (mcComboScore MR)).sum = 0
    rw [ih]
    show (if t.all (· ∈ MR) then (1 : Rat) else 0) + 0 = 0
    rw [ite_eq_right hnot]
    grind
#print axioms mc_collapse_complex

/-- COLLAPSE, BOUND: the instance-memorizer's family score is
    at most the number of memorized tasks in the family. With
    |M| fixed, the scored FRACTION → 0 as fresh tasks
    accumulate — that is the collapse in measurable form. -/
theorem mc_collapse_bound (M : List (List Nat)) (F : List (List Nat)) :
    (F.map (mcMemScore M)).sum ≤ (mcMemCount M F : Rat) := by
  induction F with
  | nil => simp [mcMemCount]
  | cons t F ih =>
    show (if t ∈ M then (1 : Rat) else 0) + (F.map (mcMemScore M)).sum ≤
      (((if t ∈ M then 1 else 0) + mcMemCount M F : Nat) : Rat)
    by_cases h : t ∈ M
    · simp only [ite_eq_left h]
      push_cast
      grind
    · simp only [ite_eq_right h]
      push_cast
      grind
#print axioms mc_collapse_bound

/-- THE MEMORIZER'S HELD-OUT GAP: a memorizer that scores
    everything issued and nothing held-out has gap exactly the
    issued total — the measurable signature of memorization. -/
theorem mc_memorizer_gap (M : List (List Nat)) (F Hf : List (List Nat))
    (hF : ∀ t ∈ F, t ∈ M) (hHf : ∀ t ∈ Hf, t ∉ M) :
    (F.map (mcMemScore M)).sum - (Hf.map (mcMemScore M)).sum = (F.length : Rat) := by
  rw [mc_score_full_of_memorized M F hF, mc_collapse_fresh M Hf hHf]
  grind
#print axioms mc_memorizer_gap

/-- HONEST LIMIT — FRESHNESS-OF-INSTANCE ≠ FRESHNESS-OF-SCHEMA:
    two FRESH instances ([1,2], [1,3]; nothing memorized as
    instances) sharing kind 1: the instance-memorizer scores 0
    while the schema-memorizer scores the FULL family (2 =
    length). The collapse refutes instance memorization only;
    schema memorization survives it — which is exactly what the
    schema-disjoint held-out families are for, and whether they
    actually separate schema-memorizers from general
    intelligence stays empirical. -/
theorem mc_fresh_instance_not_fresh_schema :
    ∃ F : List (List Nat), ∃ M : List (List Nat), ∃ SM : List Nat,
      (∀ t ∈ F, t ∉ M) ∧ (∀ t ∈ F, mcKind t ∈ SM) ∧
      (F.map (mcMemScore M)).sum = 0 ∧
      (F.map (mcSchemaScore SM)).sum = (F.length : Rat) := by
  have hkind : ∀ t ∈ ([[1, 2], [1, 3]] : List (List Nat)), mcKind t ∈ [1] := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl <;> show (1 : Nat) ∈ [1] <;> simp
  have hfresh : ∀ t ∈ ([[1, 2], [1, 3]] : List (List Nat)),
      t ∉ ([] : List (List Nat)) := by
    intro t _
    simp
  refine ⟨[[1, 2], [1, 3]], [], [1], hfresh, hkind, ?_, ?_⟩
  · exact mc_collapse_fresh [] _ hfresh
  · rw [mc_schema_memorizer_full [1] _ hkind]
#print axioms mc_fresh_instance_not_fresh_schema


/-! ## ROUND 8 — R36j: WHAT THE COMPLEXITY CONDITION ACTUALLY BUYS.

    The Round 6 header prose said the combination-memorizer
    "can only replay stored single rules, never a novel
    combination". That is FALSE of `mcComboScore` (red R36j,
    confirmed by the coordinator and the manager): the
    definition scores 1 exactly when EVERY rule is stored, so
    a novel order ([2, 1] from [1, 2]) and a novel subset
    ([3, 1] from [1, 2, 3]) both score 1. The prose is
    corrected above; this section proves what the complexity
    condition actually buys, exactly:
    * `mc_combo_score_iff` — the score is 1 iff every rule is
      stored (the definition, stated as an iff).
    * `mc_collapse_complex_iff` — the collapse is EXACTLY
      atomic-rule novelty: the family scores 0 iff every task
      carries an unstored rule.
    * `mc_combo_full_of_stored_rules` — the complement: a
      family built ONLY from stored rules scores the FULL
      length, however novel the combinations are. Complexity
      as formalized cannot touch it.
    * the rule-free hole (R36k): the empty task scores 1
      vacuously, the complexity premise cannot hold for it,
      and the one-task family `[[]]` scores 1.
    * the schema scope (R36l): "schema" is the head rule
      only; any task with a stored head scores 1, however
      novel the rest of it is. -/

/-- The combo score is 1 iff every rule is stored. -/
theorem mc_combo_score_iff (MR : List Nat) (t : List Nat) :
    mcComboScore MR t = 1 ↔ t.all (· ∈ MR) = true := by
  show (if t.all (· ∈ MR) then (1 : Rat) else 0) = 1 ↔ t.all (· ∈ MR) = true
  by_cases h : t.all (· ∈ MR) = true
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    constructor
    · intro h1
      exact absurd h1 (by decide : (0 : Rat) ≠ 1)
    · intro h2
      exact absurd h2 h
#print axioms mc_combo_score_iff

/-- R36j, RE-PROVED IN BLUE'S OWN FILE — THE COMBO MEMORIZER
    ACES NOVEL COMBINATIONS: `[2, 1]` (a novel order of stored
    rules `[1, 2]`) and `[3, 1]` (a novel subset of stored
    rules `[1, 2, 3]`) both score 1. -/
theorem mc_combo_scores_novel_combination :
    mcComboScore [1, 2] [2, 1] = 1 ∧ mcComboScore [1, 2, 3] [3, 1] = 1 := by
  refine ⟨by decide, by decide⟩
#print axioms mc_combo_scores_novel_combination

/-- R36k — THE COMBO MEMORIZER SCORES THE RULE-FREE TASK FOR
    FREE: `List.all` on `[]` is vacuously true. -/
theorem mc_combo_scores_rule_free (MR : List Nat) :
    mcComboScore MR [] = 1 := by rfl
#print axioms mc_combo_scores_rule_free

/-- R36k' — THE COMPLEXITY PREMISE CANNOT HOLD FOR THE
    RULE-FREE TASK: it requires a rule to be novel, and the
    empty task has none. -/
theorem mc_complex_premise_fails_rule_free (MR : List Nat) :
    ¬ ∃ r ∈ ([] : List Nat), r ∉ MR := by
  rintro ⟨r, hr, _⟩
  exact List.not_mem_nil hr
#print axioms mc_complex_premise_fails_rule_free

/-- R36k'' — THE HOLE AT FAMILY LEVEL: the one-task family
    `[[]]` scores 1 under the combination-memorizer — the
    collapse conclusion (`sum = 0`) fails on it, and the
    premise fails too, so the theorem is silent exactly where
    the memorizer passes. -/
theorem mc_collapse_complex_hole :
    (([[]] : List (List Nat)).map (mcComboScore [1])).sum = 1 := by
  show mcComboScore [1] [] + 0 = 1
  rw [mc_combo_scores_rule_free, Rat.add_zero]
#print axioms mc_collapse_complex_hole

/-- A combo score is non-negative. -/
theorem mc_combo_nonneg (MR : List Nat) (t : List Nat) :
    0 ≤ mcComboScore MR t := by
  show 0 ≤ (if t.all (· ∈ MR) then (1 : Rat) else 0)
  by_cases h : t.all (· ∈ MR) = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]; exact Rat.le_refl
#print axioms mc_combo_nonneg

/-- A sum of combo scores is non-negative. -/
theorem mc_combo_sum_nonneg (MR : List Nat) : ∀ F : List (List Nat),
    0 ≤ (F.map (mcComboScore MR)).sum
  | [] => by simp
  | t :: F => by
    show 0 ≤ mcComboScore MR t + (F.map (mcComboScore MR)).sum
    have h1 := mc_combo_nonneg MR t
    have h2 := mc_combo_sum_nonneg MR F
    grind
#print axioms mc_combo_sum_nonneg

/-- A zero combo-sum forces every task's score to zero. -/
theorem mc_combo_sum_eq_zero (MR : List Nat) : ∀ F : List (List Nat),
    (F.map (mcComboScore MR)).sum = 0 → ∀ t ∈ F, mcComboScore MR t = 0
  | [] => by intro _ t ht; simp at ht
  | t :: F => by
    intro h u hu
    have h' : mcComboScore MR t + (F.map (mcComboScore MR)).sum = 0 := h
    have hnn1 := mc_combo_nonneg MR t
    have hnn2 := mc_combo_sum_nonneg MR F
    have h1 : mcComboScore MR t = 0 := by grind
    have h2 : (F.map (mcComboScore MR)).sum = 0 := by grind
    rw [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h1
    · exact mc_combo_sum_eq_zero MR F h2 u hu
#print axioms mc_combo_sum_eq_zero

/-- WHAT THE COMPLEXITY CONDITION ACTUALLY BUYS, EXACTLY:
    the family scores 0 IFF every task carries an unstored
    rule. Atomic-rule novelty is the whole content of the
    collapse — no more, no less. -/
theorem mc_collapse_complex_iff (MR : List Nat) (F : List (List Nat)) :
    (F.map (mcComboScore MR)).sum = 0 ↔
      ∀ t ∈ F, ∃ r ∈ t, r ∉ MR := by
  constructor
  · intro h t ht
    have h0 := mc_combo_sum_eq_zero MR F h t ht
    by_cases hex : ∃ r ∈ t, r ∉ MR
    · exact hex
    · exfalso
      have hall : t.all (· ∈ MR) = true := by
        rw [List.all_eq_true]
        intro r hr
        by_cases hrM : r ∈ MR
        · exact decide_eq_true hrM
        · exact absurd ⟨r, hr, hrM⟩ hex
      have h1 : mcComboScore MR t = 1 := (mc_combo_score_iff MR t).mpr hall
      rw [h1] at h0
      exact (by decide : (1 : Rat) ≠ 0) h0
  · exact mc_collapse_complex MR F
#print axioms mc_collapse_complex_iff

/-- THE COMPLEMENT: a family built ONLY from stored rules
    scores the FULL length, however novel the combinations
    are. Novel combinations of stored rules never trigger
    the collapse. -/
theorem mc_combo_full_of_stored_rules (MR : List Nat) :
    ∀ F : List (List Nat),
    (∀ t ∈ F, ∀ r ∈ t, r ∈ MR) → (F.map (mcComboScore MR)).sum = (F.length : Rat)
  | [] => by simp
  | t :: F => by
    intro h
    have ht : ∀ r ∈ t, r ∈ MR := h t (by simp)
    have hr : ∀ u ∈ F, ∀ r ∈ u, r ∈ MR := fun u hu => h u (by simp [hu])
    have ih := mc_combo_full_of_stored_rules MR F hr
    have hall : t.all (· ∈ MR) = true := by
      rw [List.all_eq_true]
      intro r hr'
      exact decide_eq_true (ht r hr')
    show mcComboScore MR t + (F.map (mcComboScore MR)).sum =
      ((t :: F).length : Rat)
    rw [ih]
    show (if t.all (· ∈ MR) then (1 : Rat) else 0) + (F.length : Rat) =
      ((t :: F).length : Rat)
    rw [ite_eq_left hall]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms mc_combo_full_of_stored_rules

/-- R36l — "SCHEMA" IS ONE RULE: THE HEAD ONLY. Two distinct
    tasks sharing only their head rule (`[1, 2]` and `[1, 3]`)
    have the same kind and both score 1 under the
    schema-memorizer keyed on that kind. -/
theorem mc_schema_is_one_rule :
    ∃ t₁ t₂ : List Nat, t₁ ≠ t₂ ∧ mcKind t₁ = mcKind t₂ ∧
      mcSchemaScore [mcKind t₁] t₁ = 1 ∧ mcSchemaScore [mcKind t₁] t₂ = 1 := by
  refine ⟨[1, 2], [1, 3], by decide, rfl, by decide, by decide⟩
#print axioms mc_schema_is_one_rule

/-- R36l' — THE TAIL IS IRRELEVANT TO THE SCHEMA SCORE: any
    task whose head rule is stored scores 1, however novel the
    rest of it is. -/
theorem mc_schema_scores_novel_tail (SM : List Nat) (t : List Nat)
    (h : mcKind t ∈ SM) : mcSchemaScore SM t = 1 := by
  show (if mcKind t ∈ SM then (1 : Rat) else 0) = 1
  rw [ite_eq_left h]
#print axioms mc_schema_scores_novel_tail

end MC
