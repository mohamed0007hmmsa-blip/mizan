/-
  RedCounterexamples.lean — PROOF RED TEAM, Project 2, REBUILD Round 1
  (Loop Round 1; the loop has no fixed round count and ends only when
  the manager's own measurement confirms alignment).

  Fresh file. Nothing copied from archive/rebuild-1/lean/RedCounterexamples.lean:
  every attack below is re-derived against the REBUILT blue file
  `lean/Uniqueness.lean` (418 lines, mtime 2026-12-09 00:32:46 UTC) and
  against the rebuilt mechanism as specified in MEMORY.md (engineered-rules
  uniqueness: generate ideal → rule set → exhaustive check → add a
  discriminating rule → repeat until unique or label non-unique; NO
  trivial pinning; small grids only by exhaustive check).

  BLUE FILE STATE — VERIFIED BY MY OWN COMPILES AT DELIVERY TIME
  (2026-12-09 ~00:44 UTC; blue repaired files repeatedly during
  this round, so earlier snapshots differ — the history is in
  `research/proof-red/attacks.md`, REBUILD section):
  * `lean/Uniqueness.lean` → exit 0, 0 errors, 0 `sorryAx`,
    27 theorems. CLEAN.
  * `lean/GeneralTheorems.lean` → exit 0, 0 errors, 0 `sorryAx`,
    42 theorems, no theorem uses the empirical axioms. CLEAN.
  * `lean/FinalTraining.lean` → exit 0, 0 errors, 0 `sorryAx`,
    41 theorems. CLEAN (repaired during this round).
  * `lean/EngineVerification.lean` → exit 1, 28 error lines, 39 of
    73 theorems depend on `sorryAx`, 0 `native_decide`, 0 axioms.
    (Snapshot ~00:44; blue was still editing it at delivery,
    mtime 00:47:38 — the gate must recompile it.)
    BROKEN — the open front for the next round (its 39 broken
    theorems are listed in attacks.md; central claims
    `ev_fair_in_scope_S`, `ev_result_exact`, `ev_no_false_accept`,
    `ev_no_false_reject`, `ev_solver_aces_generated` are unproven
    as delivered).
  * `engine/` partially landed (`blocks.py`, `program.py`,
    `rules.py`); no `textgen.py` / `verify.py` / `drawing.py` /
    `inference.py` yet at delivery time — red builds no program
    and does not review the engine (the manager's full code
    review covers it).

  HISTORY THAT MATTERS (verified at 00:32, before blue's repairs):
  `Uniqueness.lean` then exited 1 with 22 error lines and 12
  theorems on `sorryAx`; its four §2 main theorems (`uq_sound`,
  `uq_complete`, `uq_checker_iff`, `uq_interaction_unique_solution`)
  did NOT exist as constants, because their statements use `∃!`,
  which is not valid syntax in this toolchain (Lean 4.36.0, no
  Mathlib, no imports — verified: `#check (∃! n : Nat, n = 1)`
  fails with "unexpected token '!'"), and
  `uq_empty_rules_checker_false` used `by_contra`, also an unknown
  tactic here. `List.sum_replicate`, `List.Nodup.flatMap`,
  `List.Nodup.filter`, `List.filter_sublist_filter`,
  `List.length_eq_zero.mp` are likewise unknown constants in this
  toolchain. Blue's repair (defining `UqOne` to replace `∃!`,
  fixing the enumeration lemmas with their own helpers) is why the
  file is clean now. `GeneralTheorems.lean` at 00:37 exited 1 with
  2 theorems on `sorryAx` (`g2_transfer_list_finite`,
  `gt_u3_has_content`); `FinalTraining.lean` at 00:39 exited 1
  with 4 on `sorryAx` (`ft_raise_L_raises_success` — wrong argument
  order to `Rat.mul_lt_mul_of_pos_left`; `ft_replay_threshold_unbounded`
  — unknown `exists_nat_gt`; `ft_stopping_rule` — failing
  `grind`/`show`; `ft_ceiling_destroys_ling` — redundant tactic).
  Red re-proves all six of those statements below (§§R10f, R11a,
  R11f, R11g, R11h) — they stand; only blue's proofs were broken.

  RULE (Mohamed, Lean-only arms race): every counterexample below is a
  compiled Lean theorem; a prose claim of falsity does not count. A
  refutation stands only if it compiles with no `sorryAx`. Standalone
  Lean 4.36.0, no Mathlib, no imports, no `sorry`, no `∃!`, no
  `by_contra`. Every theorem carries `#print axioms`.

  METHOD: blue's §1 model (drawings as `List Bool`, the four-rule
  family, the enumerator, the solution list, the checker) is copied
  VERBATIM from `Uniqueness.lean` (lines 58–97) and prefixed `bq`.
  Blue's file is the authority and is NOT edited. A counterexample
  proved about this verbatim core is a counterexample about blue's
  own definitions.
-/

namespace Red1

/-! ## §0. Verbatim core (copied from lean/Uniqueness.lean, §1). -/

/-- A drawing of `n` cells: one Bool per cell. `true` = occupied. -/
abbrev BqDrawing := List Bool

/-- A rule in the checker's rule family. `Has i` / `NotHas i` are
    single-cell rules; `CountEq k` / `CountLe k` are loose GLOBAL
    rules (they constrain the whole drawing, not one cell). -/
inductive BqRule where
  | Has (i : Nat)
  | NotHas (i : Nat)
  | CountEq (k : Nat)
  | CountLe (k : Nat)
deriving DecidableEq, Repr

/-- Evaluate one rule on one drawing. Out-of-range `Has`/`NotHas`
    is false (the cell does not exist, so it cannot be occupied /
    cannot be empty-and-present). -/
def bqEval : BqRule → BqDrawing → Bool
  | .Has i, d => (d[i]? == some true)
  | .NotHas i, d => (d[i]? == some false)
  | .CountEq k, d => (d.filter id).length == k
  | .CountLe k, d => (d.filter id).length ≤ k

/-- A drawing satisfies a rule set iff it satisfies every rule. -/
def bqSatisfies (rs : List BqRule) (d : BqDrawing) : Prop :=
  ∀ r ∈ rs, bqEval r d = true

/-- Decidable version, for the checker. -/
def bqSatisfiesB (rs : List BqRule) (d : BqDrawing) : Bool :=
  rs.all (fun r => bqEval r d)

/-- All drawings of exactly `n` cells, by exhaustive enumeration. -/
def bqAll : Nat → List BqDrawing
  | 0 => [[]]
  | n + 1 => (bqAll n).flatMap (fun d => [false :: d, true :: d])

/-- The solution list: every enumerated drawing satisfying the rules. -/
def bqSolutions (rs : List BqRule) (n : Nat) : List BqDrawing :=
  (bqAll n).filter (bqSatisfiesB rs)

/-- The uniqueness checker: true iff exactly one solution. -/
def bqUnique (rs : List BqRule) (n : Nat) : Bool :=
  (bqSolutions rs n).length == 1

/-! ## §R1. The Bool model vs the real engine: checker-unique ≠ unique.

    Blue's honesty section admits the correspondence between `UqRule`
    and the Python engine's rule language is NOT proved in the file.
    These theorems make the gap concrete: a drawing in the real engine
    has a colour (and a symbol) per cell, not one bit. The Bool
    projection forgets colour, so two genuinely different drawings
    collapse to one Bool drawing — and the checker certifies "unique"
    while the real space has two solutions. The checker-correctness
    theorems (§2, unproven in blue's file in any case) are theorems
    ABOUT THE PROJECTION, not about the engine's drawings.
-/

/-- A coloured drawing: one (occupied?, colour) pair per cell. -/
abbrev CqDrawing := List (Bool × Nat)

/-- The Bool projection: forget the colour. -/
def cqProj : CqDrawing → BqDrawing := List.map Prod.fst

/-- All coloured drawings of `n` cells, 2 colours per cell. -/
def cqOpts (d : CqDrawing) : List CqDrawing :=
  [(false, 0) :: d, (false, 1) :: d, (true, 0) :: d, (true, 1) :: d]

def cqAllC : Nat → List CqDrawing
  | 0 => [[]]
  | n + 1 => (cqAllC n).flatMap cqOpts

theorem cq_opts_length (d : CqDrawing) : (cqOpts d).length = 4 := rfl
#print axioms cq_opts_length

theorem cq_sum_map_four {α : Type} (l : List α) :
    (l.map (fun _ => 4)).sum = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega
#print axioms cq_sum_map_four

/-- R1a: the coloured space is 4^n, not 2^n — the Bool enumeration
    counts a strictly smaller universe, exponentially smaller. -/
theorem cq_allC_length (n : Nat) : (cqAllC n).length = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cqAllC, List.length_flatMap, cq_opts_length, cq_sum_map_four, ih,
      Nat.pow_succ]
    omega
#print axioms cq_allC_length

/-- R1b (the killer for §2's transfer): the checker says UNIQUE
    (`Has 0` + `CountEq 1` on 1 cell pins `[true]`), while TWO
    distinct coloured drawings both satisfy the same rules under the
    projection. "Exactly one solution" in blue's model is compatible
    with two solutions in the engine's space. -/
theorem red1_bool_unique_colored_two :
    bqUnique [.Has 0, .CountEq 1] 1 = true ∧
    ∃ d₁ d₂ : CqDrawing,
      d₁ ≠ d₂ ∧ d₁.length = 1 ∧ d₂.length = 1 ∧
      bqSatisfiesB [.Has 0, .CountEq 1] (cqProj d₁) = true ∧
      bqSatisfiesB [.Has 0, .CountEq 1] (cqProj d₂) = true := by
  refine ⟨by decide, [(true, 1)], [(true, 2)], by decide, rfl, rfl, by decide, by decide⟩
#print axioms red1_bool_unique_colored_two

/-- R1c: the coloured universe is strictly larger already at n = 1
    (4 coloured drawings vs 2 Bool drawings). -/
theorem red1_colored_space_bigger :
    (cqAllC 1).length = 4 ∧ (bqAll 1).length = 2 ∧
    (cqAllC 1).length > (bqAll 1).length := by
  refine ⟨by decide, by decide, by decide⟩
#print axioms red1_colored_space_bigger

/-! ## §R2. The checker conflates "infeasible" with "non-unique",
    and out-of-range rules fail silently.

    `bqUnique` returns one Bool for two opposite reasons: zero
    solutions (the task cannot be satisfied at all — an engine bug)
    and many solutions (the task is under-constrained). A checker
    that cannot tell them apart cannot certify a task as good: an
    infeasible task and a 4-solution task get the same verdict.
    Separately, a rule naming a cell that does not exist is silently
    false — never an error — so an engine emitting `Has 5` on a
    2-cell grid produces an infeasible task the checker reports as
    merely "not unique".
-/

/-- R2a: same verdict (false) for ZERO solutions and for FOUR. -/
theorem red1_checker_conflates_zero_and_many :
    bqUnique [.Has 5] 2 = false ∧ bqSolutions [.Has 5] 2 = [] ∧
    bqUnique [] 2 = false ∧ (bqSolutions [] 2).length = 4 := by
  refine ⟨by decide, by decide, by decide, by decide⟩
#print axioms red1_checker_conflates_zero_and_many

/-- R2b: out-of-range single-cell rules are silently false. -/
theorem red1_out_of_range_silent :
    bqEval (.Has 5) [true, true] = false ∧
    bqEval (.NotHas 5) [true, true] = false := by
  exact ⟨by decide, by decide⟩
#print axioms red1_out_of_range_silent

/-! ## §R3. Loose global rules can NEVER separate the count pair —
    so the ADD RULE loop must use trivial pinning (or loop forever).

    This is the sharpest attack on the GENERATE → CHECK → ADD RULE
    loop as formalised in blue's own rule family. Take the two
    drawings `[true, false]` and `[false, true]`: same popcount, both
    satisfy `CountEq 1`. NO rule built only from the loose global
    kinds (`CountEq`, `CountLe`) — and NO RULE SET built only from
    them — can distinguish the two drawings. The loop's "add a
    discriminating rule" step, if it obeys Mohamed's requirement
    (pin through the INTERACTION of loose global constraints, no
    trivial pinning), can never separate this pair: it either loops
    forever adding loose rules that change nothing, or it uses a
    `Has`/`NotHas` rule — which IS a per-cell rule, i.e. trivial
    pinning, the thing Mohamed forbade. Note blue's own §5
    discriminator (`uq_discriminating_rule_exists`, itself on
    `sorryAx` in blue's file) only ever produces a `Has`/`NotHas`
    rule in the differing-cell case: the existence proof is a proof
    that separation in this family IS pinning.
-/

/-- A rule is loose/global iff it is `CountEq` or `CountLe`. -/
def bqLoose : BqRule → Bool
  | .CountEq _ => true
  | .CountLe _ => true
  | _ => false

/-- R3a: one loose rule evaluates identically on the count pair. -/
theorem red1_loose_eval_same (r : BqRule) (h : bqLoose r = true) :
    bqEval r [true, false] = bqEval r [false, true] := by
  cases r with
  | Has i => simp [bqLoose] at h
  | NotHas i => simp [bqLoose] at h
  | CountEq k => simp [bqEval]
  | CountLe k => simp [bqEval]
#print axioms red1_loose_eval_same

theorem bqSatisfiesB_cons (r : BqRule) (rs : List BqRule) (d : BqDrawing) :
    bqSatisfiesB (r :: rs) d = (bqEval r d && bqSatisfiesB rs d) := rfl
#print axioms bqSatisfiesB_cons

/-- R3b: a whole rule set of loose rules evaluates identically. -/
theorem red1_loose_set_same (rs : List BqRule)
    (h : ∀ r ∈ rs, bqLoose r = true) :
    bqSatisfiesB rs [true, false] = bqSatisfiesB rs [false, true] := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr : bqLoose r = true := h r (by simp)
    have ih' : bqSatisfiesB rs [true, false] = bqSatisfiesB rs [false, true] :=
      ih (fun r' hr' => h r' (by simp [hr']))
    rw [bqSatisfiesB_cons, bqSatisfiesB_cons, red1_loose_eval_same r hr, ih']
#print axioms red1_loose_set_same

/-- R3c: adding one more loose rule changes nothing — the loop
    cannot progress on this pair without a per-cell rule. -/
theorem red1_loose_never_separates (rs : List BqRule)
    (h : ∀ r ∈ rs, bqLoose r = true) (r : BqRule) (hr : bqLoose r = true) :
    bqSatisfiesB (rs ++ [r]) [true, false] =
      bqSatisfiesB (rs ++ [r]) [false, true] := by
  apply red1_loose_set_same
  intro r' hr'
  simp only [List.mem_append, List.mem_singleton] at hr'
  rcases hr' with hr' | hr'
  · exact h r' hr'
  · rw [hr']; exact hr
#print axioms red1_loose_never_separates

/-- R3d: the count pair itself — both satisfy `CountEq 1`, distinct. -/
theorem red1_count_pair :
    bqSatisfiesB [.CountEq 1] [true, false] = true ∧
    bqSatisfiesB [.CountEq 1] [false, true] = true ∧
    ([true, false] : BqDrawing) ≠ [false, true] := by
  exact ⟨by decide, by decide, by decide⟩
#print axioms red1_count_pair

/-! ## §R4. Trivial pinning is already in the family — and the
    transcription solver aces it.

    Blue's §4 interaction examples are genuine (they compile clean),
    but the family's `Has`/`NotHas` rules ARE per-cell position
    rules. The pinning construction (`uq_pinning_example`, clean)
    pins `[true, false, true]` — and a solver that does nothing but
    copy the `Has`/`NotHas` rules into a drawing aces it with zero
    planning. Uniqueness-by-pinning is transcription, exactly as
    Mohamed's no-trivial-pinning rule says it must not be.
-/

/-- The transcription solver: read each `Has`/`NotHas` rule, set
    that cell; ignore every other rule kind. Pure copying. -/
def bqSolveN : Nat → List BqRule → BqDrawing
  | n, [] => List.replicate n false
  | n, .Has i :: rs => (bqSolveN n rs).set i true
  | n, .NotHas i :: rs => (bqSolveN n rs).set i false
  | n, _ :: rs => bqSolveN n rs

/-- R4a: the pinning construction is unique (re-derived by red). -/
theorem red1_pinning_unique :
    bqUnique [.Has 0, .NotHas 1, .Has 2] 3 = true := by decide
#print axioms red1_pinning_unique

/-- R4b: the transcription solver reproduces the pinned drawing. -/
theorem red1_solve_pinning :
    bqSolveN 3 [.Has 0, .NotHas 1, .Has 2] = [true, false, true] ∧
    bqSatisfiesB [.Has 0, .NotHas 1, .Has 2]
      (bqSolveN 3 [.Has 0, .NotHas 1, .Has 2]) = true := by
  exact ⟨by decide, by decide⟩
#print axioms red1_solve_pinning

/-- R4c: the same solver fails a one-rule count task (it ignores
    `CountEq`, returns all-false). Pinning success ≠ rule success. -/
theorem red1_solve_fails_count :
    bqSatisfiesB [.CountEq 1] (bqSolveN 3 [.CountEq 1]) = false := by decide
#print axioms red1_solve_fails_count

/-- The count-filling solver: fill the first k cells, ignore the
    rest. Also pure procedure, no planning. -/
def bqFirstK : Nat → List BqRule → BqDrawing
  | n, [] => List.replicate n false
  | n, .CountEq k :: _ => (List.replicate k true) ++ (List.replicate (n - k) false)
  | n, _ :: rs => bqFirstK n rs

/-- R4d: the count-filler aces the count task and fails pinning —
    the mirror image of R4b/R4c. -/
theorem red1_firstk_aces_count_fails_pinning :
    bqSatisfiesB [.CountEq 1] (bqFirstK 3 [.CountEq 1]) = true ∧
    bqSatisfiesB [.Has 0, .NotHas 1, .Has 2]
      (bqFirstK 3 [.Has 0, .NotHas 1, .Has 2]) = false := by
  exact ⟨by decide, by decide⟩
#print axioms red1_firstk_aces_count_fails_pinning

/-! ## §R5. G1 (unconditional): success without general intelligence.

    General intelligence is formalised here, concretely, as success
    on TWO task families at once: the pinning family and the count
    family. Each cheap solver aces one family and fails the other —
    so acing either family alone evidences nothing general, and no
    solver exhibited here has both. The unconditional "drawing
    success = general intelligence" is refuted in this model; what
    survives is only a conditional form (see §R6's shared-factor
    pattern): IF the two families measured one shared factor, THEN
    success would transfer — and that shared factor is the premise,
    not a consequence.
-/

/-- Two-family general intelligence (concrete): succeed on the
    pinning task AND on the count task. -/
def red1GI (solve : Nat → List BqRule → BqDrawing) : Prop :=
  bqSatisfiesB [.Has 0, .NotHas 1, .Has 2] (solve 3 [.Has 0, .NotHas 1, .Has 2]) = true ∧
  bqSatisfiesB [.CountEq 1] (solve 3 [.CountEq 1]) = true

/-- R5a: the transcription solver is not generally intelligent. -/
theorem red1_g1_transcription_not_gi : ¬ red1GI bqSolveN := by
  intro h
  exact absurd h.2 (by decide)
#print axioms red1_g1_transcription_not_gi

/-- R5b: the count-filler is not generally intelligent either. -/
theorem red1_g1_firstk_not_gi : ¬ red1GI bqFirstK := by
  intro h
  exact absurd h.1 (by decide)
#print axioms red1_g1_firstk_not_gi

/-- R5c: success on the pinning family without general intelligence. -/
theorem red1_g1_success_without_gi :
    bqSatisfiesB [.Has 0, .NotHas 1, .Has 2]
      (bqSolveN 3 [.Has 0, .NotHas 1, .Has 2]) = true ∧
    ¬ red1GI bqSolveN :=
  ⟨by decide, red1_g1_transcription_not_gi⟩
#print axioms red1_g1_success_without_gi

/-! ## §R6. G2 (unconditional): training can raise the drawing score
    while lowering the other score — refuted; conditional form proved.

    One training step moves two scores independently: drawing gain
    `a`, linguistic gain `g`. The absolute "training raises the
    drawing score with NO side effects" is refuted by closed
    counterexamples. KL-constraining the step does not protect the
    other capability either: for EVERY k in (0, 1) there is a
    KL-legal step that raises drawing and lowers linguistic score.
    What is PROVED is only the conditional: the other capability is
    protected iff its per-step loss is zero (R6c), and transfer
    follows iff the scores share one factor (R6d) — both are the
    premise restated, not results of training.
-/

/-- One training step: drawing gain `a`, linguistic gain `g`. -/
def red1Step (a g : Rat) (d l : Rat) : Rat × Rat := (d + a, l + g)

/-- R6a: a step raising drawing 0 → 1 while dropping linguistic
    1 → 0 exists. Absolute "no side effects" — REFUTED. -/
theorem red1_g2_unconditional_refuted :
    ∃ a g : Rat, (red1Step a g 0 1).1 = 1 ∧ (red1Step a g 0 1).2 = 0 := by
  exact ⟨1, -1, by simp only [red1Step]; grind, by simp only [red1Step]; grind⟩
#print axioms red1_g2_unconditional_refuted

/-- R6b: for EVERY k in (0, 1) there is a KL-legal step (linguistic
    loss = k · drawing gain) that raises drawing and lowers
    linguistic score. KL bounds the SIZE of the loss, never its sign. -/
theorem red1_g2_kl_legal_harms {k : Rat} (hk0 : 0 < k) (_hk1 : k < 1) :
    ∃ a g : Rat, 0 < a ∧ g < 0 ∧ -g ≤ k * a ∧
      (red1Step a g 0 1).1 > 0 ∧ (red1Step a g 0 1).2 < 1 := by
  refine ⟨2, -(k * 2), by grind, ?_, ?_, ?_, ?_⟩
  · have hpos : (0 : Rat) < k * 2 := Rat.mul_pos hk0 (by grind)
    grind
  · have hpos : (0 : Rat) < k * 2 := Rat.mul_pos hk0 (by grind)
    grind
  · simp only [red1Step]; grind
  · simp only [red1Step]
    have hpos : (0 : Rat) < k * 2 := Rat.mul_pos hk0 (by grind)
    grind
#print axioms red1_g2_kl_legal_harms

/-- R6c: the other capability is protected iff its per-step loss is
    ZERO — not "small", not "KL-bounded". The exact hidden condition. -/
theorem red1_g2_c_protected_iff {C b : Rat} : C ≤ C - b ↔ b ≤ 0 := by grind
#print axioms red1_g2_c_protected_iff

/-- R6d (the CONDITIONAL form, PROVED — this is what blue must
    assume): IF drawing and linguistic scores are the SAME shared
    factor L, THEN raising L raises both. Transfer is a theorem of
    the shared-factor assumption, not of training. -/
theorem red1_g2_shared_factor {L a : Rat} (ha : 0 < a) : L + a > L := by grind
#print axioms red1_g2_shared_factor

/-- Iterated training: drawing saturates at 1 after the first step
    and stays there; linguistic score loses 1/10 per step. -/
def red1DrawAfter : Nat → Rat
  | 0 => 0
  | _ + 1 => 1

def red1LingAfter : Nat → Rat
  | 0 => 1
  | n + 1 => red1LingAfter n - 1 / 10

theorem red1_ling_after (n : Nat) : red1LingAfter n = 1 - (n : Rat) / 10 := by
  induction n with
  | zero => simp only [red1LingAfter]; grind
  | succ n ih =>
    simp only [red1LingAfter, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast]
    grind
#print axioms red1_ling_after

/-- R6e: after 11 steps the drawing score is still at its ceiling
    (1) while the linguistic score is NEGATIVE (-1/10) — the model
    kept "improving" on the trained task long after it had nothing
    left to gain there, and paid for it entirely out of the other
    domain. Saturated training does not merely fail to transfer:
    it destroys. -/
theorem red1_g2_ceiling_destroys_ling :
    red1DrawAfter 11 = 1 ∧ red1LingAfter 11 = -1 / 10 ∧ red1LingAfter 11 < 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [red1_ling_after]; grind
  · rw [red1_ling_after]; grind
#print axioms red1_g2_ceiling_destroys_ling

/-! ## §R7. A memorised finite set is aced; a novel task fails.

    The checker and the score see only the issued tasks. A solver
    that memorised a finite set of (task, drawing) pairs scores 1 on
    every memorised task and 0 on the first novel one — with no
    reasoning at all. Any claim of the form "high score on the
    issued tasks evidences intelligence" must exclude memorisation;
    nothing in blue's file does.
-/

/-- Lookup solver: return the memorised drawing for a known task,
    the empty drawing otherwise. -/
def bqMemSolve (mem : List (List BqRule × BqDrawing)) (rs : List BqRule) : BqDrawing :=
  match mem.find? (fun p => p.1 == rs) with
  | some (_, d) => d
  | none => []

/-- R7: memorised task aced, novel task failed, same solver. -/
theorem red1_memorized_aced_novel_failed :
    bqSatisfiesB [.CountEq 1]
        (bqMemSolve [([.CountEq 1], [true, false, false])] [.CountEq 1]) = true ∧
    bqSatisfiesB [.CountEq 2]
        (bqMemSolve [([.CountEq 1], [true, false, false])] [.CountEq 2]) = false := by
  exact ⟨by decide, by decide⟩
#print axioms red1_memorized_aced_novel_failed

/-! ## §R8. THE TENSION (proven, not hidden): with a unique solution,
    "creativity" collapses to finding THE solution.

    If the solution list is exactly `[D]`, then EVERY drawing that
    satisfies the rules IS `D`. There is no second valid drawing to
    be "creative" with — no alternative shape, no different-but-valid
    answer. Uniqueness and "creativity inside the rule" cannot both
    be measured by the same 1.0 score: under uniqueness, a 1.0 score
    means "found THE solution", full stop. If blue's design doc
    presents uniqueness AND creativity as jointly measured by one
    score, this theorem is the contradiction to resolve.
-/

/-- R8: under uniqueness, no distinct drawing can satisfy the rules. -/
theorem red1_unique_kills_alternatives {rs : List BqRule} {n : Nat} {D : BqDrawing}
    (h : bqSolutions rs n = [D]) :
    ∀ d ∈ bqAll n, bqSatisfiesB rs d = true → d = D := by
  intro d hd hsat
  have hmem : d ∈ bqSolutions rs n := by
    simp only [bqSolutions, List.mem_filter]
    exact ⟨hd, hsat⟩
  rw [h] at hmem
  simp at hmem
  exact hmem
#print axioms red1_unique_kills_alternatives

/-! ## §R9. What red could NOT break — and what red proved instead.

    Blue's §2 soundness/completeness STATEMENTS are true in the Bool
    model. When this round started, blue's file did not even declare
    them (`∃!` does not parse in this toolchain); blue repaired the
    file during this round (defined `UqOne` to replace `∃!`, fixed
    the enumeration lemmas with their own helpers) and the file now
    compiles clean — see the header for the verified state. Red
    independently re-proves soundness below (`bq_sound`) and the
    enumeration lemmas (`bq_mem_all`, `bq_all_length`): the
    statements stand, red cannot break them, and the attack remains
    on SCOPE (§§R1–R3), not on the statements. Completeness is OPEN
    in red's file (red did not re-derive enumeration nodup from
    scratch) but is PROVEN in blue's current file. The
    sum-of-a-constant-map helper is the fix for the missing
    `List.sum_replicate`: blue independently derived the same shape
    of fix (`uq_flatMap_length`).
-/

theorem bq_sum_map_two {α : Type} (l : List α) :
    (l.map (fun _ => 2)).sum = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega
#print axioms bq_sum_map_two

/-- R9b: the enumeration has 2^n drawings (blue's `uq_all_length`,
    whose proof failed on unknown `List.sum_replicate`). -/
theorem bq_all_length (n : Nat) : (bqAll n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bqAll, List.length_flatMap, List.length_cons, List.length_nil,
      bq_sum_map_two, ih, Nat.pow_succ]
    omega
#print axioms bq_all_length

/-- R9a: enumeration is complete — a drawing is enumerated iff it
    has length n (blue's `uq_mem_all`, whose proof failed at
    `List.length_eq_zero.mp` and at a `subst` on a disjunction). -/
theorem bq_mem_all {n : Nat} {d : BqDrawing} :
    d ∈ bqAll n ↔ d.length = n := by
  induction n generalizing d with
  | zero =>
    constructor
    · intro h
      simp only [bqAll, List.mem_singleton] at h
      rw [h]; rfl
    · intro h
      have hd : d = [] := by
        cases d with
        | nil => rfl
        | cons _ _ => simp at h
      rw [hd]; simp [bqAll]
  | succ n ih =>
    constructor
    · intro h
      simp only [bqAll, List.mem_flatMap] at h
      obtain ⟨d', hd', hmem⟩ := h
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hnil
      · simp [ih.mp hd']
      · simp [ih.mp hd']
      · simp at hnil
    · intro h
      simp only [bqAll, List.mem_flatMap]
      cases d with
      | nil => simp at h
      | cons b d' =>
        have hd' : d'.length = n := by
          simp only [List.length_cons] at h; omega
        refine ⟨d', ih.mpr hd', ?_⟩
        cases b <;> simp
#print axioms bq_mem_all

/-- Membership in the solution list, via R9a. -/
theorem bq_mem_solutions {rs : List BqRule} {n : Nat} {d : BqDrawing} :
    d ∈ bqSolutions rs n ↔ d.length = n ∧ bqSatisfies rs d := by
  simp only [bqSolutions, List.mem_filter, bq_mem_all, List.all_eq_true,
    bqSatisfiesB, bqSatisfies]
#print axioms bq_mem_solutions

/-- R9c: SOUNDNESS, proved by red (blue's `uq_sound` statement,
    restated without `∃!`, which does not parse in this toolchain):
    if the checker says exactly one solution, there is exactly one
    satisfying drawing of length n. The statement stands; blue's
    proof does not exist. -/
theorem bq_sound (rs : List BqRule) (n : Nat) (h : bqUnique rs n = true) :
    ∃ d : BqDrawing, d.length = n ∧ bqSatisfies rs d ∧
      ∀ d' : BqDrawing, d'.length = n → bqSatisfies rs d' → d' = d := by
  have hlen : (bqSolutions rs n).length = 1 := by
    simp only [bqUnique, beq_iff_eq] at h
    exact h
  have h1 : ∃ d, bqSolutions rs n = [d] := by
    cases hlist : bqSolutions rs n with
    | nil => rw [hlist] at hlen; simp at hlen
    | cons d ds =>
      cases ds with
      | nil => exact ⟨d, rfl⟩
      | cons _ _ => rw [hlist] at hlen; simp at hlen
  obtain ⟨d, hd⟩ := h1
  have hmem : d ∈ bqSolutions rs n := by rw [hd]; simp
  have hdprop : d.length = n ∧ bqSatisfies rs d := bq_mem_solutions.mp hmem
  refine ⟨d, hdprop.1, hdprop.2, ?_⟩
  intro d' hd' hsat'
  have hmem' : d' ∈ bqSolutions rs n := bq_mem_solutions.mpr ⟨hd', hsat'⟩
  rw [hd] at hmem'
  simp at hmem'
  exact hmem'
#print axioms bq_sound

/-! ## §R10. G1/G2 in blue's GeneralTheorems model — new attacks on
    the CONDITIONAL forms' premises and model class.

    Blue's `GeneralTheorems.lean` now compiles clean (verified this
    round: exit 0, 42 theorems, 0 `sorryAx`, no theorem uses the
    empirical axioms) and — to blue's credit — it already contains
    as its own theorems the round-2b red attacks (multiplicative
    class, negative specific factor, ranking reversal, capped
    scores, common-shortcut blindness, infinitary no-harm premise,
    any-gain-can-harm, ceiling, three-domain narrowing). Red agrees
    with those; they are not re-attacked here. What follows attacks
    what blue did NOT close: (R10a) the multiplicative conditional's
    premise `1 ≤ s` excludes specific DEFICITS, and at `s = 0` the
    score carries zero information about L; (R10b) the monotone
    transfer theorem's premise IS its content — a decreasing channel
    reverses transfer; (R10c) ε is unbounded a priori — for every
    bound B there is a model whose ε must exceed B, so the
    ε-guarantee has no usable resolution until ε is measured;
    (R10d) the KL bound is TIGHT — the worst case its premises
    allow actually occurs, so at k close to 1 the conditional
    permits near-total wipeout of the other domain; (R10e) a
    zero-gain harmful step breaks run-level transfer while total L
    gain stays positive; (R10f) the finite/checkable transfer form
    is PROVED here by red (blue's own proof of it was broken when
    this round started; blue has since repaired it — this is an
    independent confirmation, not a refutation).

    METHOD: blue's GT model is copied VERBATIM from
    `GeneralTheorems.lean` (§0 and the run-level lemmas) and
    prefixed `gq`. Blue's file is the authority and is NOT edited.
-/

/-- A model's state: shared latent factor `L` (general intelligence)
    and domain-specific factors `spec i`. -/
structure GqState where
  L : Rat
  spec : Nat → Rat

/-- Performance in domain `i`. -/
def gqPerf (st : GqState) (i : Nat) : Rat := st.L + st.spec i

/-- General intelligence = the shared factor. -/
def gqIntel (st : GqState) : Rat := st.L

/-- A training step: gain `a` in L, and per-domain changes `d i`. -/
structure GqStep where
  a : Rat
  d : Nat → Rat

/-- Apply one training step. -/
def gqApply (st : GqState) (s : GqStep) : GqState :=
  { L := st.L + s.a, spec := fun i => st.spec i + s.d i }

/-- Apply a whole training run (a list of steps). -/
def gqApplyList (st : GqState) : List GqStep → GqState
  | [] => st
  | s :: ss => gqApplyList (gqApply st s) ss

/-- Total L gain over a run. -/
def gqSumA : List GqStep → Rat
  | [] => 0
  | s :: ss => s.a + gqSumA ss

/-- Total change of domain `i`'s specific factor over a run. -/
def gqSumD (i : Nat) : List GqStep → Rat
  | [] => 0
  | s :: ss => s.d i + gqSumD i ss

/-- Multiplicative performance: `L * s` instead of `L + spec`. -/
def gqPerfMul (L s : Rat) : Rat := L * s

theorem gqSumA_nonneg {steps : List GqStep} (h : ∀ s ∈ steps, 0 ≤ s.a) :
    0 ≤ gqSumA steps := by
  induction steps with
  | nil => show (0 : Rat) ≤ 0; exact Rat.le_refl
  | cons s ss ih =>
    have hs := h s (by simp)
    have ih' := ih (fun t ht => h t (by simp [ht]))
    show (0 : Rat) ≤ s.a + gqSumA ss
    exact Rat.add_nonneg hs ih'
#print axioms gqSumA_nonneg

theorem gqSumA_pos_of_exists {steps : List GqStep}
    (h : ∀ s ∈ steps, 0 ≤ s.a) (hex : ∃ s ∈ steps, 0 < s.a) :
    0 < gqSumA steps := by
  induction steps with
  | nil =>
    obtain ⟨s, hs, _⟩ := hex
    simp at hs
  | cons s ss ih =>
    by_cases hspos : 0 < s.a
    · have hrest : 0 ≤ gqSumA ss := gqSumA_nonneg (fun u hu => h u (by simp [hu]))
      show (0 : Rat) < s.a + gqSumA ss
      grind
    · obtain ⟨t, ht, hpos⟩ := hex
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact absurd hpos hspos
      · have ih' := ih (fun u hu => h u (by simp [hu])) ⟨t, ht, hpos⟩
        have hs := h s (by simp)
        show (0 : Rat) < s.a + gqSumA ss
        grind
#print axioms gqSumA_pos_of_exists

theorem gqSumD_nonneg_checked (i : Nat) (checked : List Nat) (hi : i ∈ checked)
    {steps : List GqStep}
    (h : ∀ s ∈ steps, ∀ j ∈ checked, 0 ≤ s.d j) :
    0 ≤ gqSumD i steps := by
  induction steps with
  | nil => show (0 : Rat) ≤ 0; exact Rat.le_refl
  | cons s ss ih =>
    have hs : 0 ≤ s.d i := h s (by simp) i hi
    have ih' : 0 ≤ gqSumD i ss := ih (fun t ht => h t (by simp [ht]))
    show (0 : Rat) ≤ s.d i + gqSumD i ss
    exact Rat.add_nonneg hs ih'
#print axioms gqSumD_nonneg_checked

theorem gqApplyList_L (st : GqState) (steps : List GqStep) :
    (gqApplyList st steps).L = st.L + gqSumA steps := by
  induction steps generalizing st with
  | nil => show st.L = st.L + 0; exact (Rat.add_zero st.L).symm
  | cons s ss ih =>
    have h1 := ih (gqApply st s)
    show (gqApplyList (gqApply st s) ss).L = st.L + (s.a + gqSumA ss)
    rw [h1]
    show (st.L + s.a) + gqSumA ss = st.L + (s.a + gqSumA ss)
    exact Rat.add_assoc _ _ _
#print axioms gqApplyList_L

theorem gqApplyList_spec (st : GqState) (steps : List GqStep) (i : Nat) :
    (gqApplyList st steps).spec i = st.spec i + gqSumD i steps := by
  induction steps generalizing st with
  | nil => show st.spec i = st.spec i + 0; exact (Rat.add_zero _).symm
  | cons s ss ih =>
    have h1 := ih (gqApply st s)
    show (gqApplyList (gqApply st s) ss).spec i = st.spec i + (s.d i + gqSumD i ss)
    rw [h1]
    show (st.spec i + s.d i) + gqSumD i ss = st.spec i + (s.d i + gqSumD i ss)
    exact Rat.add_assoc _ _ _
#print axioms gqApplyList_spec

/-- R10a: in the multiplicative class, a specific factor of ZERO
    erases all information about L — EVERY L gives the same score
    (0). Blue's `g1_conditional_mul` needs `1 ≤ s`; the deficit
    case `s < 1` (here `s = 0`) is outside it and unmeasured. -/
theorem red1_gq_mul_deficit_zero :
    ∀ L₁ L₂ : Rat, gqPerfMul L₁ 0 = gqPerfMul L₂ 0 := by
  intro L₁ L₂
  simp [gqPerfMul]
#print axioms red1_gq_mul_deficit_zero

/-- R10b: the monotone transfer theorem's premise IS its content.
    With a DECREASING channel `f i L = -L`, a step that raises L
    (and harms no specific factor) LOWERS performance — the same
    premises minus `hf` prove the opposite conclusion. -/
theorem red1_gq_monotone_premise_is_content :
    ∃ (f : Nat → Rat → Rat) (st : GqState) (s : GqStep),
      0 < s.a ∧ (∀ i, 0 ≤ s.d i) ∧
      f 0 st.L + st.spec 0 > f 0 (gqApply st s).L + (gqApply st s).spec 0 := by
  refine ⟨fun _ L => -L, ⟨0, fun _ => 0⟩, ⟨1, fun _ => 0⟩, by grind,
    fun _ => by grind, ?_⟩
  simp only [gqApply]
  grind
#print axioms red1_gq_monotone_premise_is_content

/-- R10c: ε is unbounded a priori. For EVERY bound B there is a
    model whose specific factor — and hence the ε its
    `g1_conditional` needs — exceeds B. The ε-guarantee has no
    usable resolution until ε is measured on real models; the file's
    ε-axiom asserts a bound exists but no theorem bounds it. -/
theorem red1_gq_eps_unbounded (B : Rat) :
    ∃ (st : GqState) (ε : Rat),
      B < ε ∧ 0 ≤ st.spec 0 ∧ st.spec 0 ≤ ε ∧
      gqPerf st 0 - gqIntel st = ε := by
  by_cases hB : 0 ≤ B
  · refine ⟨⟨0, fun _ => B + 1⟩, B + 1, by grind, by grind, by grind, ?_⟩
    simp only [gqPerf, gqIntel]
    grind
  · refine ⟨⟨0, fun _ => 1⟩, 1, by grind, by grind, by grind, ?_⟩
    simp only [gqPerf, gqIntel]
    grind
#print axioms red1_gq_eps_unbounded

/-- R10d: the KL bound is TIGHT — the worst case its premises allow
    actually occurs. At k = 99/100 a KL-legal step raises the domain
    score by only 1/100 while the specific factor falls by 99/100.
    The conditional "every domain rises" is compatible with the
    other domain being nearly wiped out. -/
theorem red1_gq_kl_tight :
    ∃ (st : GqState) (s : GqStep) (k : Rat),
      k < 1 ∧ 0 < s.a ∧ (∀ i, -(k * s.a) ≤ s.d i) ∧
      gqPerf (gqApply st s) 0 - gqPerf st 0 = 1 / 100 ∧
      (gqApply st s).spec 0 - st.spec 0 = -(99 / 100) := by
  refine ⟨⟨0, fun _ => 0⟩, ⟨1, fun _ => -(99 / 100 : Rat)⟩, 99 / 100,
    by grind, by grind, fun _ => by grind, ?_, ?_⟩
  · simp only [gqPerf, gqApply]
    grind
  · simp only [gqApply]
    grind
#print axioms red1_gq_kl_tight

/-- R10e: a zero-gain HARMFUL step breaks run-level transfer while
    total L gain stays positive. The run [gain 1, then (gain 0,
    harm -1 on domain 2)] has total L gain 1 but domain 2 does not
    rise at all — the run theorems' per-step no-harm premise is
    doing all the work, and a single zero-gain step evades the
    "total gain" summary entirely. -/
theorem red1_gq_zero_gain_step_breaks_run :
    ∃ (st : GqState) (steps : List GqStep),
      0 < gqSumA steps ∧
      gqPerf (gqApplyList st steps) 2 ≤ gqPerf st 2 := by
  refine ⟨⟨0, fun _ => 0⟩,
    [⟨1, fun _ => 0⟩, ⟨0, fun i => if i = 2 then (-1 : Rat) else 0⟩],
    by simp [gqSumA]; grind, ?_⟩
  simp only [gqApplyList, gqApply, gqPerf]
  grind
#print axioms red1_gq_zero_gain_step_breaks_run

/-- R10f (CONFIRMATION, proved by red): the finite/checkable
    transfer form — the conclusion is claimed only for the finitely
    many domains in `checked`. When this round started, blue's own
    proof of this statement was broken; blue has since repaired it.
    This is an independent proof of the same statement: it stands,
    red cannot break it. -/
theorem red1_gq_finite_transfer (st : GqState) (steps : List GqStep)
    (checked : List Nat)
    (ha : ∀ s ∈ steps, 0 ≤ s.a) (hex : ∃ s ∈ steps, 0 < s.a)
    (hd : ∀ s ∈ steps, ∀ i ∈ checked, 0 ≤ s.d i) (i : Nat) (hi : i ∈ checked) :
    gqPerf st i < gqPerf (gqApplyList st steps) i := by
  have hA := gqSumA_pos_of_exists ha hex
  have hD : 0 ≤ gqSumD i steps := gqSumD_nonneg_checked i checked hi hd
  show st.L + st.spec i < (gqApplyList st steps).L + (gqApplyList st steps).spec i
  rw [gqApplyList_L, gqApplyList_spec]
  grind
#print axioms red1_gq_finite_transfer

/-! ## §R11. G2 in blue's FinalTraining model — new attacks on the
    boundary, replay, and stopping rule, plus re-proofs of blue's
    broken theorems.

    Blue's `FinalTraining.lean` did NOT compile when §R11 was
    written (exit 1; 4 theorems on `sorryAx`):
    `ft_raise_L_raises_success` (wrong argument order to
    `Rat.mul_lt_mul_of_pos_left`), `ft_replay_threshold_unbounded`
    (unknown `exists_nat_gt`), `ft_stopping_rule` (failing
    `grind`/`show`), and `ft_ceiling_destroys_ling` (redundant
    tactic after the goal closed). Blue repaired the file during
    this round; it compiles clean at delivery time. Red re-proves
    all four below (R11a, R11f, R11g, R11h) — independent
    confirmations; the STATEMENTS stand. New attacks: (R11b) the
    boundary precheck's premises are
    sufficient, not necessary — the boundary can hold while the
    precheck refuses; (R11c) the "feasible" replay bound is a
    single point (deficit 1, gain 1), not a bound — gain 1 does not
    restore deficit 2; (R11d) the stopping RULE as implemented takes
    L-lowering steps — it checks only `b`, never `a`; only the
    theorem's premise protects L, the rule itself does not;
    (R11e) replay restores C and says nothing about D — a harmful
    step's D loss is never repaired; (R11i) blue's
    `ft_c_protected_iff` states the ≤-dual of what its docstring
    claims — the protection condition is the ≥ form, proved here.

    METHOD: blue's FT model is copied VERBATIM from
    `FinalTraining.lean` (§0, replay/stopping definitions, run
    lemmas) and prefixed `fq`. Blue's file is the authority and is
    NOT edited.
-/

/-- A model's state: L (shared factor), C (another capability),
    D (a third capability). -/
structure FqState where
  L : Rat
  C : Rat
  D : Rat

/-- A training step: `a` = change in L, `b` = change in C,
    `c` = change in D. -/
structure FqStep where
  a : Rat
  b : Rat
  c : Rat

/-- Apply one training step. -/
def fqApply (st : FqState) (s : FqStep) : FqState :=
  { L := st.L + s.a, C := st.C + s.b, D := st.D + s.c }

/-- Apply a whole training run (a list of steps). -/
def fqApplyList (st : FqState) : List FqStep → FqState
  | [] => st
  | s :: ss => fqApplyList (fqApply st s) ss

/-- Total L gain over a run. -/
def fqSumA : List FqStep → Rat
  | [] => 0
  | s :: ss => s.a + fqSumA ss

/-- Total C change over a run. -/
def fqSumB : List FqStep → Rat
  | [] => 0
  | s :: ss => s.b + fqSumB ss

/-- Total (L + C). -/
def fqTotal (st : FqState) : Rat := st.L + st.C

/-- A replay step: no L gain, C gain `c`. -/
def fqReplayStep (c : Rat) : FqStep := ⟨0, c, 0⟩

/-- Run steps, but STOP before any step that would lower C. -/
def fqStopRun (st : FqState) : List FqStep → FqState
  | [] => st
  | s :: ss => if s.b < 0 then st else fqStopRun (fqApply st s) ss

theorem fqSumA_nonneg {steps : List FqStep} (h : ∀ s ∈ steps, 0 ≤ s.a) :
    0 ≤ fqSumA steps := by
  induction steps with
  | nil => show (0 : Rat) ≤ 0; exact Rat.le_refl
  | cons s ss ih =>
    have hs := h s (by simp)
    have ih' := ih (fun t ht => h t (by simp [ht]))
    show (0 : Rat) ≤ s.a + fqSumA ss
    exact Rat.add_nonneg hs ih'
#print axioms fqSumA_nonneg

theorem fqSumA_pos_of_exists {steps : List FqStep}
    (h : ∀ s ∈ steps, 0 ≤ s.a) (hex : ∃ s ∈ steps, 0 < s.a) :
    0 < fqSumA steps := by
  induction steps with
  | nil =>
    obtain ⟨s, hs, _⟩ := hex
    simp at hs
  | cons s ss ih =>
    by_cases hspos : 0 < s.a
    · have hrest : 0 ≤ fqSumA ss := fqSumA_nonneg (fun u hu => h u (by simp [hu]))
      show (0 : Rat) < s.a + fqSumA ss
      grind
    · obtain ⟨t, ht, hpos⟩ := hex
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact absurd hpos hspos
      · have ih' := ih (fun u hu => h u (by simp [hu])) ⟨t, ht, hpos⟩
        have hs := h s (by simp)
        show (0 : Rat) < s.a + fqSumA ss
        grind
#print axioms fqSumA_pos_of_exists

theorem fqApplyList_L (st : FqState) (steps : List FqStep) :
    (fqApplyList st steps).L = st.L + fqSumA steps := by
  induction steps generalizing st with
  | nil => show st.L = st.L + 0; exact (Rat.add_zero st.L).symm
  | cons s ss ih =>
    have h1 := ih (fqApply st s)
    show (fqApplyList (fqApply st s) ss).L = st.L + (s.a + fqSumA ss)
    rw [h1]
    show (st.L + s.a) + fqSumA ss = st.L + (s.a + fqSumA ss)
    exact Rat.add_assoc _ _ _
#print axioms fqApplyList_L

theorem fqApplyList_C (st : FqState) (steps : List FqStep) :
    (fqApplyList st steps).C = st.C + fqSumB steps := by
  induction steps generalizing st with
  | nil => show st.C = st.C + 0; exact (Rat.add_zero st.C).symm
  | cons s ss ih =>
    have h1 := ih (fqApply st s)
    show (fqApplyList (fqApply st s) ss).C = st.C + (s.b + fqSumB ss)
    rw [h1]
    show (st.C + s.b) + fqSumB ss = st.C + (s.b + fqSumB ss)
    exact Rat.add_assoc _ _ _
#print axioms fqApplyList_C

theorem fqSumA_replicate (n : Nat) (s : FqStep) :
    fqSumA (List.replicate n s) = (n : Rat) * s.a := by
  induction n with
  | zero => simp [fqSumA]
  | succ n ih =>
    simp only [List.replicate_succ, fqSumA, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast, Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms fqSumA_replicate

theorem fqSumB_replicate (n : Nat) (s : FqStep) :
    fqSumB (List.replicate n s) = (n : Rat) * s.b := by
  induction n with
  | zero => simp [fqSumB]
  | succ n ih =>
    simp only [List.replicate_succ, fqSumB, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast, Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms fqSumB_replicate

/-- R11a (CONFIRMATION, proved by red): raising L raises `q * L`
    for `q > 0` — blue's `ft_raise_L_raises_success`, whose proof
    fails on argument order to `Rat.mul_lt_mul_of_pos_left`
    (its signature is `a < b → 0 < c → c * a < c * b`; blue passed
    the positivity proof as the inequality). The statement stands. -/
theorem red1_fq_raise_L_proved (q : Rat) (hq : 0 < q)
    (st : FqState) (s : FqStep) (ha : 0 < s.a) :
    q * st.L < q * (fqApply st s).L := by
  have h1 : st.L < st.L + s.a := by grind
  have h2 := Rat.mul_lt_mul_of_pos_left h1 hq
  show q * st.L < q * (st.L + s.a)
  exact h2
#print axioms red1_fq_raise_L_proved

/-- R11b: the boundary precheck's premises are sufficient, NOT
    necessary. The run [gain 1 with C loss 1, then C gain 2]
    VIOLATES the precheck (a step harms C) while the boundary
    conclusion still holds (L rises, C ends higher). A precheck
    that refuses such runs is conservative, not exact. -/
theorem red1_fq_precheck_not_necessary :
    ∃ (st : FqState) (steps : List FqStep),
      (¬ ∀ s ∈ steps, 0 ≤ s.b) ∧
      (fqApplyList st steps).L > st.L ∧
      (fqApplyList st steps).C ≥ st.C := by
  refine ⟨⟨0, 0, 0⟩, [⟨1, -1, 0⟩, ⟨0, 2, 0⟩], ?_, ?_, ?_⟩
  · intro h
    have h1 := h ⟨1, -1, 0⟩ (by simp)
    exact (by grind : ¬ (0 : Rat) ≤ -1) h1
  · simp only [fqApplyList, fqApply]
    grind
  · simp only [fqApplyList, fqApply]
    grind
#print axioms red1_fq_precheck_not_necessary

/-- R11c: the "feasible" replay bound is a single point, not a
    bound. Replay gain 1 restores deficit 1 (blue's theorem) but
    does NOT restore deficit 2 — C ends below its start. -/
theorem red1_fq_replay_feasible_narrow :
    ∃ (st : FqState) (s : FqStep),
      s.b = -2 ∧ (fqApplyList st [s, fqReplayStep 1]).C < st.C := by
  refine ⟨⟨0, 0, 0⟩, ⟨1, -2, 0⟩, rfl, ?_⟩
  simp only [fqApplyList, fqApply, fqReplayStep]
  grind
#print axioms red1_fq_replay_feasible_narrow

/-- Helper: the stopping rule takes a step whose `b` is not
    negative — whatever its `a` is. -/
theorem fq_stop_takes_nonneg_b (st : FqState) (s : FqStep) (hb : ¬ s.b < 0) :
    fqStopRun st [s] = fqApply st s := by
  show (if s.b < 0 then st else fqStopRun (fqApply st s) []) = fqApply st s
  simp only [hb, ite_false]
  rfl
#print axioms fq_stop_takes_nonneg_b

/-- R11d: the stopping RULE as implemented does not protect L. A
    step with `a = -1` (lowers L) and `b = 0` (does not lower C) is
    TAKEN by the rule, and L ends below its start. Only the
    stopping theorem's premise (`0 ≤ s.a` for every step) protects
    L — the rule itself never looks at `a`. -/
theorem red1_fq_stop_takes_L_lowering_step :
    ∃ (st : FqState) (s : FqStep),
      s.b = 0 ∧ s.a < 0 ∧ fqStopRun st [s] = fqApply st s ∧
      (fqStopRun st [s]).L < st.L := by
  refine ⟨⟨0, 0, 0⟩, ⟨-1, 0, 0⟩, rfl, by grind,
    fq_stop_takes_nonneg_b _ _ (by grind), ?_⟩
  rw [fq_stop_takes_nonneg_b _ _ (by grind : ¬ (0 : Rat) < 0)]
  show (0 : Rat) + -1 < 0
  grind
#print axioms red1_fq_stop_takes_L_lowering_step

/-- R11e: replay restores C and says nothing about D. A step that
    harms C by 1 and D by 5, followed by replay gain 1, ends with
    C restored and D still down by 5. -/
theorem red1_fq_replay_restores_C_not_D :
    ∃ (st : FqState) (s : FqStep) (c : Rat),
      (fqApplyList st [s, fqReplayStep c]).C ≥ st.C ∧
      (fqApplyList st [s, fqReplayStep c]).D < st.D := by
  refine ⟨⟨0, 0, 10⟩, ⟨1, -1, -5⟩, 1, ?_, ?_⟩
  · simp only [fqApplyList, fqApply, fqReplayStep]
    grind
  · simp only [fqApplyList, fqApply, fqReplayStep]
    grind
#print axioms red1_fq_replay_restores_C_not_D

/-- R11f (CONFIRMATION, proved by red): with replay gain `c > 0`,
    for every deficit `d` there is a number of steps `n` with
    `n * c ≥ d` — blue's `ft_replay_threshold_unbounded`, whose
    proof fails on unknown `exists_nat_gt` (a Mathlib name, absent
    in this toolchain). Proved here from `Rat.ceil` /
    `Rat.le_ceil` instead. The statement stands. -/
theorem red1_fq_replay_unbounded_proved (c d : Rat) (hc : 0 < c) :
    ∃ n : Nat, d ≤ (n : Rat) * c := by
  by_cases hd : d ≤ 0
  · refine ⟨0, ?_⟩
    have h0 : ((0 : Nat) : Rat) = 0 := by simp
    rw [h0, Rat.zero_mul]
    exact hd
  · refine ⟨(Rat.ceil (d / c)).natAbs, ?_⟩
    have hceil : d / c ≤ (((Rat.ceil (d / c)).natAbs : Nat) : Rat) := by
      have h1 : d / c ≤ (Rat.ceil (d / c) : Rat) := Rat.le_ceil
      have h2 : ((Rat.ceil (d / c) : Int) : Rat) ≤
          (((Rat.ceil (d / c)).natAbs : Int) : Rat) := by
        exact_mod_cast Int.le_natAbs
      have h3 : (((Rat.ceil (d / c)).natAbs : Int) : Rat) =
          (((Rat.ceil (d / c)).natAbs : Nat) : Rat) := rfl
      rw [h3] at h2
      grind
    have h4 : d / c * c ≤ (((Rat.ceil (d / c)).natAbs : Nat) : Rat) * c :=
      Rat.mul_le_mul_of_nonneg_right hceil (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel (by grind : c ≠ 0)] at h4
#print axioms red1_fq_replay_unbounded_proved

/-- R11g (CONFIRMATION, proved by red): the stopping rule
    guarantees C and L never end below their start, provided no
    step lowers L — blue's `ft_stopping_rule`, whose proof fails on
    `grind`/`show` after unfolding the `if`. The statement stands. -/
theorem red1_fq_stopping_rule_proved (st : FqState) (steps : List FqStep)
    (ha : ∀ s ∈ steps, 0 ≤ s.a) :
    (fqStopRun st steps).C ≥ st.C ∧ (fqStopRun st steps).L ≥ st.L := by
  induction steps generalizing st with
  | nil =>
    show st.C ≥ st.C ∧ st.L ≥ st.L
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  | cons s ss ih =>
    by_cases hb : s.b < 0
    · show (if s.b < 0 then st else fqStopRun (fqApply st s) ss).C ≥ st.C ∧
           (if s.b < 0 then st else fqStopRun (fqApply st s) ss).L ≥ st.L
      simp only [hb, ite_true]
      exact ⟨Rat.le_refl, Rat.le_refl⟩
    · have hb' : 0 ≤ s.b := by grind
      have hs := ha s (by simp)
      have ih' := ih (fqApply st s) (fun t ht => ha t (by simp [ht]))
      show (if s.b < 0 then st else fqStopRun (fqApply st s) ss).C ≥ st.C ∧
             (if s.b < 0 then st else fqStopRun (fqApply st s) ss).L ≥ st.L
      simp only [hb, ite_false]
      have hC1 : (fqApply st s).C ≥ st.C := by show st.C + s.b ≥ st.C; grind
      have hL1 : (fqApply st s).L ≥ st.L := by show st.L + s.a ≥ st.L; grind
      constructor <;> grind
#print axioms red1_fq_stopping_rule_proved

/-- R11h (CONFIRMATION, proved by red): after ANY n ≥ 11 saturated
    steps (L gain 0, C loss 1/10 per step), L is still at its start
    value 1 while C is NEGATIVE — blue's
    `ft_ceiling_destroys_ling`, whose proof fails on a redundant
    tactic after the goal already closed. The statement stands. -/
theorem red1_fq_ceiling_proved (n : Nat) (hn : 11 ≤ n) :
    (fqApplyList ⟨1, 0, 0⟩ (List.replicate n ⟨0, -(1 / 10 : Rat), 0⟩)).L = 1 ∧
    (fqApplyList ⟨1, 0, 0⟩ (List.replicate n ⟨0, -(1 / 10 : Rat), 0⟩)).C < 0 := by
  have hA : fqSumA (List.replicate n ⟨0, -(1 / 10 : Rat), 0⟩) = 0 := by
    rw [fqSumA_replicate]
    show (n : Rat) * 0 = 0
    exact Rat.mul_zero _
  have hB : fqSumB (List.replicate n ⟨0, -(1 / 10 : Rat), 0⟩) =
      (n : Rat) * -(1 / 10 : Rat) := by
    rw [fqSumB_replicate]
  have hnR : (11 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
  constructor
  · rw [fqApplyList_L, hA]
    show (1 : Rat) + 0 = 1
    exact Rat.add_zero 1
  · rw [fqApplyList_C, hB]
    grind
#print axioms red1_fq_ceiling_proved

/-- R11i: the protection condition, stated the right way round.
    Blue's `ft_c_protected_iff` proves `(ftApply st s).C ≤ st.C ↔
    s.b ≤ 0` — TRUE arithmetic, but it is the statement that C does
    not RISE iff `b ≤ 0`, while its docstring claims it is the
    statement that C is PROTECTED (does not fall) iff the step's
    change is non-negative. The protection condition is the ≥ form
    proved here. Citing blue's theorem as "the protection
    condition" inverts it. -/
theorem red1_fq_c_protected_correct_iff (st : FqState) (s : FqStep) :
    (fqApply st s).C ≥ st.C ↔ 0 ≤ s.b := by
  show st.C + s.b ≥ st.C ↔ 0 ≤ s.b
  grind
#print axioms red1_fq_c_protected_correct_iff

/-! ## §R12. THE BUNDLE, JOINTLY (Round 2, top priority).

    STATUS OF THE TARGET (verified by red this round, 2026-12-09):
    when this section was first written (~01:00–01:04 EET) there was
    NO blue Bundle file — `lean/` held only Uniqueness (29 theorems),
    GeneralTheorems (42), FinalTraining (41), EngineVerification (76),
    all recompiled by red, exit 0, 0 `sorryAx`, 0 `native_decide`.
    DURING this round, at 01:08 UTC, blue landed `lean/BundleJoint.lean`
    (30,033 bytes) — verified by red: exit 0, 0 errors, 0 `sorryAx`,
    0 `native_decide`, 29 theorems. The nearest joint theorems blue
    HAD before that were the TWO-component joints: `g1_two_tests`
    (drawing + rule understanding pin 2L within 2ε) and EV §2
    (`evTestA`/`evTestB` split, A/B independence,
    `ev_split_blind_pos_within`). This §R12 is red's OWN formalisation
    of Mohamed's 9-capability bundle claim (the bundle: memory context,
    planning, executing, verifying one's own planning, reasoning about
    a rule, creativity within a constraint, reading and writing together,
    resisting misleading pressure/priming, handling novel and irregular
    situations, scored JOINTLY — drawing + rule understanding + reverse
    inference together). Its attacks refute the UNCONDITIONAL joint form
    as Mohamed stated it. Blue's `BundleJoint.lean` in fact already
    contains, as its OWN theorems, most of R12's content (joint
    refutation 90 vs 45, common-shortcut blindness, residual freedom,
    exact 9ε resolution) — see §R14, which attacks the actual blue
    file, for the per-theorem accounting. Nothing in §R12 is presented
    as a refutation of a blue bundle theorem.

    MODEL (red's, `BqBundleState`): the GT additive model extended
    to 9 bundle capabilities (indices 0..8) plus a second latent
    factor `M` — general ability OUTSIDE the bundle (index 9).
    `bqPerf st i = L + spec i` on bundle capabilities;
    `bqPerfOut st = M + spec 9` outside it; total GI `= L + M`.
    The joint score is the SUM over the 9 (and the average = sum/9);
    the capped joint score caps each component at 1 first.
    A capability that does not load on L is `bqPerfNL` (index 8
    is `spec` alone); a capability whose channel DECREASES in L is
    `bqPerfDec` (index 8 is `-L + spec`).
-/

/-- A model's bundle state: shared factor `L`, per-capability
    specific factors `spec i` (0..8 = the bundle, 9 = outside),
    and a second latent factor `M` for general ability the bundle
    does not load on. -/
structure BqBundleState where
  L : Rat
  spec : Nat → Rat
  M : Rat

/-- Performance on bundle capability `i`. -/
def bqPerf (st : BqBundleState) (i : Nat) : Rat := st.L + st.spec i

/-- The JOINT score: the sum over all 9 bundle capabilities. -/
def bqJointSum (st : BqBundleState) : Rat :=
  9 * st.L + (st.spec 0 + st.spec 1 + st.spec 2 + st.spec 3 + st.spec 4 +
    st.spec 5 + st.spec 6 + st.spec 7 + st.spec 8)

/-- The joint average (sum / 9). -/
def bqJointAvg (st : BqBundleState) : Rat := bqJointSum st / 9

/-- Total general intelligence, if it has an outside-bundle part:
    `L + M`. -/
def bqJointTotal (st : BqBundleState) : Rat := st.L + st.M

/-- Performance OUTSIDE the bundle (capability 9). -/
def bqPerfOut (st : BqBundleState) : Rat := st.M + st.spec 9

/-- The conjunctive reading of the bundle: EVERY capability at
    least `th` (all nine together, no compensation). -/
def bqAllPass (st : BqBundleState) (th : Rat) : Prop :=
  ∀ i, i < 9 → th ≤ bqPerf st i

/-- The program's cap (scores capped at 1, cf. `gtCap`). -/
def bqCap (x : Rat) : Rat := if 1 ≤ x then 1 else x

/-- The capped joint score: cap each component at 1, then sum. -/
def bqJointSumCapped (st : BqBundleState) : Rat :=
  bqCap (bqPerf st 0) + bqCap (bqPerf st 1) + bqCap (bqPerf st 2) +
  bqCap (bqPerf st 3) + bqCap (bqPerf st 4) + bqCap (bqPerf st 5) +
  bqCap (bqPerf st 6) + bqCap (bqPerf st 7) + bqCap (bqPerf st 8)

/-- Performance when capability 8 does NOT load on L. -/
def bqPerfNL (st : BqBundleState) (i : Nat) : Rat :=
  if i = 8 then st.spec i else st.L + st.spec i

/-- Joint sum under the non-loading model (8 loading + 1 not). -/
def bqJointSumNL (st : BqBundleState) : Rat :=
  8 * st.L + (st.spec 0 + st.spec 1 + st.spec 2 + st.spec 3 + st.spec 4 +
    st.spec 5 + st.spec 6 + st.spec 7 + st.spec 8)

/-- Performance when capability 8's channel DECREASES in L. -/
def bqPerfDec (st : BqBundleState) (i : Nat) : Rat :=
  if i = 8 then -st.L + st.spec i else st.L + st.spec i

/-- Joint sum under the decreasing-channel model (7 net L). -/
def bqJointSumDec (st : BqBundleState) : Rat :=
  7 * st.L + (st.spec 0 + st.spec 1 + st.spec 2 + st.spec 3 + st.spec 4 +
    st.spec 5 + st.spec 6 + st.spec 7 + st.spec 8)

/-- R12a (THE SHARPEST ATTACK — JOINT counterexample): a model
    with L = 0 and a specific factor of 10 on EVERY bundle
    capability has joint sum 90; a model with L = 5 and no
    specific factors has joint sum 45. The high-joint model is
    the LESS generally intelligent one. The UNCONDITIONAL joint
    form — "high joint bundle score = high L" — is REFUTED, for
    the whole bundle at once, not per factor. -/
theorem red2_bundle_joint_reversal :
    ∃ st₁ st₂ : BqBundleState,
      bqJointSum st₁ > bqJointSum st₂ ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => 10, 0⟩, ⟨5, fun _ => 0, 0⟩, ?_, ?_⟩
  · simp [bqJointSum]; grind
  · show (0 : Rat) < 5; grind
#print axioms red2_bundle_joint_reversal

/-- R12b: the same reversal for the joint AVERAGE (10 vs 5). The
    aggregation (sum vs mean) does not save the unconditional
    joint claim. -/
theorem red2_bundle_joint_avg_reversal :
    ∃ st₁ st₂ : BqBundleState,
      bqJointAvg st₁ > bqJointAvg st₂ ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => 10, 0⟩, ⟨5, fun _ => 0, 0⟩, ?_, ?_⟩
  · simp [bqJointAvg, bqJointSum]; grind
  · show (0 : Rat) < 5; grind
#print axioms red2_bundle_joint_avg_reversal

/-- R12c: the capped joint score TIES (9 = 9) the L = 0 model
    (per-component 10, capped to 1) and the L = 5 model
    (per-component 5, capped to 1). On the program's capped
    numbers the two models are indistinguishable — joint ranking
    destroyed by the cap, in the 9-component form of
    `g1_capped_scores_destroy_ranking`. -/
theorem red2_bundle_capped_joint_ties :
    bqJointSumCapped ⟨0, fun _ => 10, 0⟩ = 9 ∧
    bqJointSumCapped ⟨5, fun _ => 0, 0⟩ = 9 ∧
    (⟨0, fun _ => 10, 0⟩ : BqBundleState).L <
      (⟨5, fun _ => 0, 0⟩ : BqBundleState).L := by
  refine ⟨?_, ?_, by show (0 : Rat) < 5; grind⟩
  · simp [bqJointSumCapped, bqCap, bqPerf]; grind
  · simp [bqJointSumCapped, bqCap, bqPerf]; grind
#print axioms red2_bundle_capped_joint_ties

/-- R12d: the joint score HIDES a failing capability. Eight
    capabilities score 10, one scores 0 — joint sum 80, joint
    average above 8 — while capability 8 is at ZERO. A high joint
    score certifies NO individual capability of the bundle. -/
theorem red2_bundle_joint_hides_failing :
    bqJointSum ⟨0, fun i => if i = 8 then (0 : Rat) else 10, 0⟩ = 80 ∧
    bqPerf ⟨0, fun i => if i = 8 then (0 : Rat) else 10, 0⟩ 8 = 0 ∧
    bqJointAvg ⟨0, fun i => if i = 8 then (0 : Rat) else 10, 0⟩ > 8 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bqJointSum]; grind
  · show (0 : Rat) + (if (8 : Nat) = 8 then (0 : Rat) else 10) = 0; simp; grind
  · simp [bqJointAvg, bqJointSum]; grind
#print axioms red2_bundle_joint_hides_failing

/-- R12e: the sum is COMPENSATORY, the bundle is CONJUNCTIVE.
    The same model passes the sum threshold (80 ≥ 72) while
    FAILING the all-pass reading at threshold 1 (capability 8
    scores 0). If Mohamed's bundle means the nine capabilities
    working TOGETHER — all of them needed — then the sum/average
    joint score mismeasures it: high scores in eight capabilities
    buy out a zero in the ninth. -/
theorem red2_bundle_sum_not_conjunctive :
    bqJointSum ⟨0, fun i => if i = 8 then (0 : Rat) else 10, 0⟩ ≥ 72 ∧
    ¬ bqAllPass ⟨0, fun i => if i = 8 then (0 : Rat) else 10, 0⟩ 1 := by
  refine ⟨?_, ?_⟩
  · simp [bqJointSum]; grind
  · intro h
    have h8 := h 8 (by omega)
    simp [bqPerf] at h8
    grind
#print axioms red2_bundle_sum_not_conjunctive

/-- R12f: ONE non-loading capability kills joint identification.
    Capability 8 does not load on L at all. Model A (L = 0,
    spec 8 = 40) and model B (L = 5, all specs 0) have IDENTICAL
    joint sums (40 = 40) while L differs by 5. The joint score
    hides a capability that does not load — the shared-factor
    loading premise fails on one of nine, and the whole joint
    identification fails with it. -/
theorem red2_bundle_nonloading_same_joint :
    bqJointSumNL ⟨0, fun i => if i = 8 then (40 : Rat) else 0, 0⟩ =
      bqJointSumNL ⟨5, fun _ => 0, 0⟩ ∧
    (⟨0, fun i => if i = 8 then (40 : Rat) else 0, 0⟩ : BqBundleState).L ≠
      (⟨5, fun _ => 0, 0⟩ : BqBundleState).L := by
  refine ⟨?_, ?_⟩
  · simp [bqJointSumNL]; grind
  · simp
#print axioms red2_bundle_nonloading_same_joint

/-- R12g: the joint consistency check is blind to a COMMON
    shortcut across ALL NINE components (the 9-way form of
    `g1_two_tests_blind_to_common_shortcut`). All nine
    capabilities agree EXACTLY (pairwise differences 0), the
    joint sum is 900 — and L = 0 with a specific factor of 100
    on every component. Agreement among the bundle's components
    proves nothing about a shortcut shared by all of them. -/
theorem red2_bundle_common_shortcut :
    (∀ i j : Nat, i < 9 → j < 9 →
      bqPerf ⟨0, fun _ => 100, 0⟩ i = bqPerf ⟨0, fun _ => 100, 0⟩ j) ∧
    bqJointSum ⟨0, fun _ => 100, 0⟩ = 900 ∧
    (⟨0, fun _ => 100, 0⟩ : BqBundleState).L = 0 ∧
    ¬ (⟨0, fun _ => 100, 0⟩ : BqBundleState).spec 0 ≤ 1 := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro i j _ _
    simp [bqPerf]
  · simp [bqJointSum]; grind
  · show ¬ (100 : Rat) ≤ 1; grind
#print axioms red2_bundle_common_shortcut

/-- R12h (LEVEL — the residual, total form): two models with
    IDENTICAL joint sums (45) have total GI `L + M` differing
    by 100 (5 vs 105). The bundle score pins L (conditionally)
    and says NOTHING about M. -/
theorem red2_bundle_residual_total :
    bqJointSum ⟨5, fun _ => 0, 0⟩ = bqJointSum ⟨5, fun _ => 0, 100⟩ ∧
    bqJointTotal ⟨5, fun _ => 0, 100⟩ -
      bqJointTotal ⟨5, fun _ => 0, 0⟩ = 100 := by
  refine ⟨rfl, ?_⟩
  simp [bqJointTotal]; grind
#print axioms red2_bundle_residual_total

/-- R12i (LEVEL — the residual, outside-capability form): the
    outside capability's performance differs by 100 between two
    models with identical joint bundle sums. The bundle captures
    ZERO of the outside capability. -/
theorem red2_bundle_outside_perf_unpinned :
    ∃ st₁ st₂ : BqBundleState,
      bqJointSum st₁ = bqJointSum st₂ ∧
      bqPerfOut st₂ - bqPerfOut st₁ = 100 := by
  refine ⟨⟨5, fun _ => 0, 0⟩, ⟨5, fun _ => 0, 100⟩, rfl, ?_⟩
  simp [bqPerfOut]; grind
#print axioms red2_bundle_outside_perf_unpinned

/-- R12j: the joint score is INVARIANT under the outside factor:
    changing M alone never moves the joint sum. The bundle cannot
    even in principle detect the residual — it is blind to M by
    construction, not by measurement noise. -/
theorem red2_bundle_joint_invariant_under_M (st : BqBundleState) (M' : Rat) :
    bqJointSum { st with M := M' } = bqJointSum st := rfl
#print axioms red2_bundle_joint_invariant_under_M

/-- R12k: joint improvement HIDES a collapsing capability. With
    capability 8's channel decreasing in L, raising L from 0 to 1
    raises the joint sum (0 → 7) while capability 8's own
    performance FALLS (0 → -1). "The joint score went up" is
    compatible with one bundle capability collapsing. -/
theorem red2_bundle_joint_rises_hides_fall :
    bqJointSumDec ⟨1, fun _ => 0, 0⟩ > bqJointSumDec ⟨0, fun _ => 0, 0⟩ ∧
    bqPerfDec ⟨1, fun _ => 0, 0⟩ 8 < bqPerfDec ⟨0, fun _ => 0, 0⟩ 8 := by
  refine ⟨?_, ?_⟩
  · simp [bqJointSumDec]; grind
  · simp [bqPerfDec]; grind
#print axioms red2_bundle_joint_rises_hides_fall

/-- R12l: the two-test pin does NOT generalise to nine tests.
    `g1_two_tests` pins 2L within 2ε; the corresponding claim
    for the 9-sum — 9L pinned within 2ε — is FALSE: with L = 0,
    spec 10 on all nine, ε = 10, the sum is 90 and 90 - 20 = 70
    is not ≤ 9L = 0. The 2ε width belongs to n = 2; the 9-sum
    needs 9ε. -/
theorem red2_bundle_two_eps_pin_false :
    ¬ (bqJointSum ⟨0, fun _ => 10, 0⟩ - 2 * 10 ≤
        9 * (⟨0, fun _ => 10, 0⟩ : BqBundleState).L ∧
      9 * (⟨0, fun _ => 10, 0⟩ : BqBundleState).L ≤
        bqJointSum ⟨0, fun _ => 10, 0⟩) := by
  intro h
  have hs : bqJointSum ⟨0, fun _ => 10, 0⟩ = 90 := by
    simp [bqJointSum]; grind
  rw [hs] at h
  grind
#print axioms red2_bundle_two_eps_pin_false

/-- R12m (CONFIRMATION, proved by red): the CONDITIONAL joint
    bound — IF every bundle specific factor lies in [0, ε], THEN
    the joint sum pins 9L within 9ε. This is the exact conditional
    joint form; the 9ε width (not 2ε, not ε) is its content. -/
theorem red2_bundle_joint_bound_proved (st : BqBundleState) (eps : Rat)
    (h : ∀ i, i < 9 → 0 ≤ st.spec i ∧ st.spec i ≤ eps) :
    bqJointSum st - 9 * eps ≤ 9 * st.L ∧ 9 * st.L ≤ bqJointSum st := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  have h8 := h 8 (by omega)
  simp only [bqJointSum]
  constructor <;> grind
#print axioms red2_bundle_joint_bound_proved

/-- R12n: the 9ε joint bound is TIGHT — it is ATTAINED. With
    spec = ε on all nine capabilities, the joint sum is exactly
    9L + 9ε. The resolution loss (ε → 9ε) is not slack in the
    proof; the worst case the premises allow actually occurs. -/
theorem red2_bundle_joint_bound_tight (eps : Rat) :
    bqJointSum ⟨0, fun _ => eps, 0⟩ = 9 * (0 : Rat) + 9 * eps := by
  simp [bqJointSum]; grind
#print axioms red2_bundle_joint_bound_tight

/-- R12o (CONFIRMATION, proved by red): the CONDITIONAL joint
    ranking — IF both models' bundle specific factors lie in
    [0, ε] and the joint-sum gap exceeds 9ε, THEN L ranks
    correctly. The resolution of the joint measurement is exactly
    9ε: nine times the single-test resolution. -/
theorem red2_bundle_joint_ranking_proved (st₁ st₂ : BqBundleState) (eps : Rat)
    (h1 : ∀ i, i < 9 → 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps)
    (h2 : ∀ i, i < 9 → 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps)
    (hgap : bqJointSum st₂ + 9 * eps < bqJointSum st₁) :
    st₂.L < st₁.L := by
  have b1 := red2_bundle_joint_bound_proved st₁ eps h1
  have b2 := red2_bundle_joint_bound_proved st₂ eps h2
  simp only [bqJointSum] at *
  grind
#print axioms red2_bundle_joint_ranking_proved

/-- R12p: ranking REVERSES for every joint gap up to 9ε — the
    exact boundary of R12o. Models (L 0, shortcut 10) and (L 5,
    shortcut 0) have joint sums 90 vs 45: a gap of 45, inside
    9ε = 90, with the ranking reversed. The 9-component form of
    `g1_ranking_reverses_within_gap`; the reversal zone is nine
    times wider than the single-test zone. -/
theorem red2_bundle_reversal_within_9eps :
    ∃ (st₁ st₂ : BqBundleState) (eps : Rat),
      (∀ i, i < 9 → 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps) ∧
      (∀ i, i < 9 → 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps) ∧
      bqJointSum st₁ > bqJointSum st₂ ∧ st₁.L < st₂.L ∧
      bqJointSum st₁ - bqJointSum st₂ ≤ 9 * eps := by
  refine ⟨⟨0, fun _ => 10, 0⟩, ⟨5, fun _ => 0, 0⟩, 10, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    constructor <;> simp <;> grind
  · intro i _
    constructor <;> simp <;> grind
  · simp [bqJointSum]; grind
  · show (0 : Rat) < 5; grind
  · simp [bqJointSum]; grind
#print axioms red2_bundle_reversal_within_9eps

/-- R12q: the joint ε is unbounded a priori (the 9-component
    form of R10c). For EVERY bound B there is a model whose joint
    slack — sum minus 9L — exceeds B. The 9ε-guarantee has no
    usable resolution until ε is measured on real models. -/
theorem red2_bundle_eps_unbounded (B : Rat) :
    ∃ (st : BqBundleState),
      bqJointSum st - 9 * st.L > B := by
  by_cases hB : 0 ≤ B
  · refine ⟨⟨0, fun _ => B + 1, 0⟩, ?_⟩
    simp [bqJointSum]; grind
  · refine ⟨⟨0, fun _ => 1, 0⟩, ?_⟩
    simp [bqJointSum]; grind
#print axioms red2_bundle_eps_unbounded

/-- R12r: joint improvement is NOT total-GI improvement. A step
    raising L 0 → 1 (joint sum 0 → 9) while lowering the outside
    factor M 10 → 0 leaves total GI `L + M` FALLING 10 → 1. The
    bundle's joint score rises while general intelligence, in the
    total sense, falls — the joint form of the G2 refutation, with
    the harm outside the bundle instead of in another bundle
    capability. -/
theorem red2_bundle_joint_rises_total_falls :
    ∃ (st st' : BqBundleState),
      bqJointSum st' > bqJointSum st ∧ bqJointTotal st' < bqJointTotal st := by
  refine ⟨⟨0, fun _ => 0, 10⟩, ⟨1, fun _ => 0, 0⟩, ?_, ?_⟩
  · simp [bqJointSum]; grind
  · simp [bqJointTotal]; grind
#print axioms red2_bundle_joint_rises_total_falls

/-! ## §R13. The joint score in blue's EV model — A = 1 and B = 1
    do not pin the drawing.

    Blue's EV §2 splits the score into Test A (drawing, Pos rules)
    and Test B (rule understanding, the rest) and proves them
    independent (`ev_tests_independent`: each side can pass while
    the other fails) and blind within a side
    (`ev_split_blind_pos_within`). What blue does NOT prove is
    that the JOINT (A = 1 AND B = 1) pins anything more than each
    side alone: the joint 1.0 is compatible with two different
    drawings, one of them carrying a junk block INSIDE the grid
    bounds. The EV fragment (`RqBlock`/`RqRule`/`rqCheck`/
    `rqVerify`/`rqScore`/`rqKindA`/`rqTestA`/`rqTestB`) is copied
    VERBATIM from `EngineVerification.lean` (§§0–2) and prefixed
    `rq`. Blue's file is the authority and is NOT edited.
-/

/-- The score ratio (verbatim from EV). -/
def rqRatio (num den : Nat) : Rat :=
  if den = 0 then 0 else (num : Rat) / (den : Rat)

/-- A block: position (x, y) and a symbol (a Nat code). -/
structure RqBlock where
  x : Nat
  y : Nat
  sym : Nat
deriving DecidableEq, Repr

/-- A drawing: a list of blocks. -/
abbrev RqDrawing := List RqBlock

/-- A rule. -/
inductive RqRule where
  | Pos (x y sym : Nat)
  | CountEq (sym n : Nat)
  | CountLe (sym n : Nat)
  | Forbidden (sym : Nat)
  | Within (w h : Nat)
deriving DecidableEq, Repr

/-- Check one rule against one drawing. -/
def rqCheck : RqRule → RqDrawing → Bool
  | .Pos x y sym, d => d.any (fun b => b.x == x && b.y == y && b.sym == sym)
  | .CountEq sym n, d => (d.filter (fun b => b.sym == sym)).length == n
  | .CountLe sym n, d => (d.filter (fun b => b.sym == sym)).length ≤ n
  | .Forbidden sym, d => !(d.any (fun b => b.sym == sym))
  | .Within w h, d => d.all (fun b => b.x < w && b.y < h)

/-- The verifier: every rule must hold. -/
def rqVerify (rs : List RqRule) (d : RqDrawing) : Bool :=
  rs.all (fun r => rqCheck r d)

/-- The score: fraction of rules satisfied. -/
def rqScore (rs : List RqRule) (d : RqDrawing) : Rat :=
  rqRatio (rs.filter (fun r => rqCheck r d)).length rs.length

/-- Test A = Pos rules; Test B = the rest. -/
def rqKindA : RqRule → Bool
  | .Pos _ _ _ => true
  | _ => false

def rqTestA (rs : List RqRule) (d : RqDrawing) : Rat :=
  rqScore (rs.filter (fun r => rqKindA r)) d

def rqTestB (rs : List RqRule) (d : RqDrawing) : Rat :=
  rqScore (rs.filter (fun r => !rqKindA r)) d

/-- Helper (re-derived by red from blue's `ev_ratio_eq_one` proof
    shape): ratio 1 iff numerator = denominator. -/
theorem rq_ratio_eq_one (num den : Nat) (hden : 0 < den) :
    rqRatio num den = 1 ↔ num = den := by
  have hne : den ≠ 0 := by omega
  simp only [rqRatio, hne, ite_false]
  constructor
  · intro h
    have hneR : (den : Rat) ≠ 0 := by
      have h0 : den ≠ 0 := Nat.pos_iff_ne_zero.mp hden
      exact_mod_cast h0
    have h3 : (num : Rat) = (den : Rat) := by
      have h4 := congrArg (fun x => x * (den : Rat)) h
      rw [Rat.div_mul_cancel hneR, Rat.one_mul] at h4
      exact h4
    exact_mod_cast h3
  · intro h
    rw [h]
    have hneR : (den : Rat) ≠ 0 := by
      have h0 : den ≠ 0 := Nat.pos_iff_ne_zero.mp hden
      exact_mod_cast h0
    rw [Rat.div_def, Rat.mul_inv_cancel _ hneR]
#print axioms rq_ratio_eq_one

/-- Helper: a verified rule set scores 1 (red's re-derivation of
    blue's `ev_result_exact` direction). -/
theorem rq_score_eq_one_of_verify (rs : List RqRule) (d : RqDrawing)
    (h : rqVerify rs d = true) (hne : rs.length ≠ 0) :
    rqScore rs d = 1 := by
  have hlen : 0 < rs.length := Nat.pos_of_ne_zero hne
  have hall : ∀ r ∈ rs, rqCheck r d = true := by
    simp only [rqVerify, List.all_eq_true] at h
    exact h
  have hfilter : rs.filter (fun r => rqCheck r d) = rs := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact hall r hr
  simp only [rqScore, hfilter]
  exact (rq_ratio_eq_one _ _ hlen).mpr rfl
#print axioms rq_score_eq_one_of_verify

/-- R13: the JOINT A = 1 AND B = 1 does not pin the drawing.
    On rules `[Pos 0 0 1, CountEq 1 1, Within 10 10]` the ideal
    drawing `[⟨0,0,1⟩]` and the junk drawing
    `[⟨0,0,1⟩, ⟨9,9,9⟩]` (extra block INSIDE the 10×10 bounds,
    different symbol so the count still holds) BOTH score 1 on
    Test A and 1 on Test B — while being different drawings.
    The joint score's 1.0 is compatible with junk the rules do
    not forbid; uniqueness must come from the rules, and these
    rules do not give it. -/
theorem red2_ev_joint_scores_one_two_drawings :
    rqTestA [.Pos 0 0 1, .CountEq 1 1, .Within 10 10] [⟨0, 0, 1⟩] = 1 ∧
    rqTestB [.Pos 0 0 1, .CountEq 1 1, .Within 10 10] [⟨0, 0, 1⟩] = 1 ∧
    rqTestA [.Pos 0 0 1, .CountEq 1 1, .Within 10 10] [⟨0, 0, 1⟩, ⟨9, 9, 9⟩] = 1 ∧
    rqTestB [.Pos 0 0 1, .CountEq 1 1, .Within 10 10] [⟨0, 0, 1⟩, ⟨9, 9, 9⟩] = 1 ∧
    ([⟨0, 0, 1⟩] : RqDrawing) ≠ [⟨0, 0, 1⟩, ⟨9, 9, 9⟩] := by
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · show rqScore [.Pos 0 0 1] [⟨0, 0, 1⟩] = 1
    exact rq_score_eq_one_of_verify _ _ (by decide) (by decide)
  · show rqScore [.CountEq 1 1, .Within 10 10] [⟨0, 0, 1⟩] = 1
    exact rq_score_eq_one_of_verify _ _ (by decide) (by decide)
  · show rqScore [.Pos 0 0 1] [⟨0, 0, 1⟩, ⟨9, 9, 9⟩] = 1
    exact rq_score_eq_one_of_verify _ _ (by decide) (by decide)
  · show rqScore [.CountEq 1 1, .Within 10 10] [⟨0, 0, 1⟩, ⟨9, 9, 9⟩] = 1
    exact rq_score_eq_one_of_verify _ _ (by decide) (by decide)
#print axioms red2_ev_joint_scores_one_two_drawings

/-! ## §R14. Attacks on blue's ACTUAL Bundle file (`BundleJoint.lean`).

    Blue's `BundleJoint.lean` landed during this round (01:08 UTC,
    30,033 bytes; re-verified by red: exit 0, 0 errors, 0 `sorryAx`,
    0 `native_decide`, 29 theorems) and is strong: it already
    contains, as its own theorems, most of §R12 — the joint
    refutation (`bj_joint_ref_unconditional`, same numbers 90 vs 45
    as R12a), the common-shortcut blind spot
    (`bj_joint_common_shortcut_blind`, R12g), the residual
    (`bj_residual_perf_free`, `bj_outside_load_free`,
    `bj_bundle_not_all`, R12h/R12i), the exact 9ε resolution
    (`bj_joint_resolution_boundary`, R12p), the 9ε bound and ranking
    (`bj_joint_bound_unit`, `bj_joint_ranking_unit`, R12m/R12o),
    and the joint-vs-single correction (`bj_joint_vs_single`).
    Red agrees with all of those; they are not re-attacked here.
    What follows attacks what blue did NOT close — and every attack
    is about blue's OWN definitions, copied VERBATIM from
    `BundleJoint.lean` (§0) and prefixed `jq`. The load-bearing
    premise in every conditional theorem is UNIT LOADINGS (load = 1
    on all nine) plus the sign premise (spec ≥ 0). The attacks below
    show what happens the moment either premise is relaxed:
    loadings are the joint identification's hidden coordinate.

    METHOD: `JqState`/`jqPerf`/`jqScore`/`jqLoadSum`/`jqSpecSum`/
    `jqBundle`/`jqDrawIdx`/`jqRuleIdx`/`jqRevIdx`/`jqJ`/`jqDraw`/
    `jqRule`/`jqRev` are blue's §0 definitions verbatim. Blue's
    file is the authority and is NOT edited.
-/

/-- A model's joint state (verbatim from `BundleJoint.lean` §0). -/
structure JqState where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat

/-- Performance in capability `i`. -/
def jqPerf (st : JqState) (i : Nat) : Rat := st.load i * st.L + st.spec i

/-- Joint score over a list of capability indices. -/
def jqScore (st : JqState) (idxs : List Nat) : Rat := (idxs.map (jqPerf st)).sum

/-- Total loading of a list of capabilities on L. -/
def jqLoadSum (st : JqState) (idxs : List Nat) : Rat := (idxs.map st.load).sum

/-- Total specific factor of a list of capabilities. -/
def jqSpecSum (st : JqState) (idxs : List Nat) : Rat := (idxs.map st.spec).sum

/-- The bundle: all nine capabilities together. -/
def jqBundle : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The three program tests, partitioning the bundle. -/
def jqDrawIdx : List Nat := [0, 1, 2]
def jqRuleIdx : List Nat := [3, 4, 5]
def jqRevIdx : List Nat := [6, 7, 8]

/-- The JOINT score. -/
def jqJ (st : JqState) : Rat := jqScore st jqBundle

/-- The three test scores. -/
def jqDraw (st : JqState) : Rat := jqScore st jqDrawIdx
def jqRule (st : JqState) : Rat := jqScore st jqRuleIdx
def jqRev (st : JqState) : Rat := jqScore st jqRevIdx

/-- R14a: total loading W = 0 by CANCELLATION. Loads are +1 on four
    capabilities, -1 on four, 0 on one: EVERY capability loads on L
    (eight of them strongly), yet the total loading is 0 and the
    joint score is IDENTICAL for L = 0 and L = 5. Blue's general
    bound pins `W·L` — here `W·L = 0` for every L, so the joint
    score carries ZERO information about L although no capability
    is load-free. "Loads on L" per capability does not imply "the
    joint score loads on L". -/
theorem red2_bj_w_zero_cancel :
    jqJ ⟨0, fun _ => 0, fun i => if i < 4 then (1 : Rat) else if i < 8 then -1 else 0⟩ =
    jqJ ⟨5, fun _ => 0, fun i => if i < 4 then (1 : Rat) else if i < 8 then -1 else 0⟩ := by
  simp [jqJ, jqScore, jqBundle, jqPerf]; grind
#print axioms red2_bj_w_zero_cancel

/-- R14b: NEGATIVE loadings reverse the ranking ABOVE the
    resolution. Loads -1 on all nine, specs in [0, 10]: model A
    (L = 0, spec 10) scores J = 90; model B (L = 5, spec 0) scores
    J = -45. The gap is 135, strictly above 9ε = 90 — and the
    ranking is reversed. `bj_joint_ranking_unit`'s unit-load
    premise is load-bearing: with negative loads the same spec
    bounds and a gap above the resolution prove the OPPOSITE
    ranking. -/
theorem red2_bj_neg_loads_reverse :
    ∃ st₁ st₂ : JqState,
      (∀ i ∈ jqBundle, st₁.load i = -1) ∧
      (∀ i ∈ jqBundle, st₂.load i = -1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ 10) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ 10) ∧
      jqJ st₁ > jqJ st₂ + 9 * 10 ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => 10, fun _ => -1⟩, ⟨5, fun _ => 0, fun _ => -1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i _; exact ⟨by grind, by grind⟩
  · intro i _; exact ⟨by grind, by grind⟩
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · show (0 : Rat) < 5; grind
#print axioms red2_bj_neg_loads_reverse

/-- R14c: DIFFERENT total loadings reverse the ranking ABOVE the
    resolution. Model A (unit loads, L = 4, spec 10) scores
    J = 126; model B (loads 1/9, so W = 1, L = 5, spec 0) scores
    J = 5. The gap is 121 > 9ε = 90, yet L_A = 4 < L_B = 5.
    Blue's loaded ranking (`bj_joint_ranking_loaded`) ranks W·L
    (36 > 5 here — it holds) and does NOT rank L; any reading of
    it as an L-ranking is refuted by this joint counterexample.
    The equal-total-loading premise `_hW` is doing all the work. -/
theorem red2_bj_diff_W_reverse :
    ∃ st₁ st₂ : JqState,
      (∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ 10) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ 10) ∧
      jqJ st₁ > jqJ st₂ + 9 * 10 ∧ st₁.L < st₂.L := by
  refine ⟨⟨4, fun _ => 10, fun _ => 1⟩, ⟨5, fun _ => 0, fun _ => 1 / 9⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i _; exact ⟨by grind, by grind⟩
  · intro i _; exact ⟨by grind, by grind⟩
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · show (4 : Rat) < 5; grind
#print axioms red2_bj_diff_W_reverse

/-- R14d: SMALL loadings blow up the L-resolution. Loads 1/10,
    ε = 10: L = 0 (spec 10) and L = 100 (spec 0) have IDENTICAL
    joint scores (90). The 9ε resolution is a resolution on W·L,
    not on L: in L terms it is 9ε/W = 900 here. -/
theorem red2_bj_small_loads_100 :
    jqJ ⟨0, fun _ => 10, fun _ => 1 / 10⟩ =
    jqJ ⟨100, fun _ => 0, fun _ => 1 / 10⟩ := by
  simp [jqJ, jqScore, jqBundle, jqPerf]; grind
#print axioms red2_bj_small_loads_100

/-- R14e: the parametric form of R14d — for EVERY loading c > 0,
    load c makes L = 0 and L = 10/c indistinguishable by the joint
    score (both J = 90, ε = 10). The L-gap the joint score cannot
    resolve, 10/c, is UNBOUNDED as c → 0. The joint bound's
    resolution in L is 9ε/W, and W is unbounded below a priori —
    the same unboundedness as R10c/R12q, now in the loading
    coordinate blue's unit-load theorems assume away. -/
theorem red2_bj_small_loads_param (c : Rat) (hc : 0 < c) :
    ∃ st₁ st₂ : JqState,
      (∀ i ∈ jqBundle, st₁.load i = c) ∧
      (∀ i ∈ jqBundle, st₂.load i = c) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ 10) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ 10) ∧
      jqJ st₁ = jqJ st₂ ∧ st₂.L - st₁.L = 10 / c := by
  refine ⟨⟨0, fun _ => 10, fun _ => c⟩, ⟨10 / c, fun _ => 0, fun _ => c⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i _; exact ⟨by grind, by grind⟩
  · intro i _; exact ⟨by grind, by grind⟩
  · have hne : c ≠ 0 := by grind
    have hJ : jqJ ⟨10 / c, fun _ => 0, fun _ => c⟩ = 90 := by
      have h1 : (9 : Rat) * (c * (10 / c)) = 90 := by
        have h2 : c * (10 / c) = 10 := by grind
        rw [h2]; grind
      simp [jqJ, jqScore, jqBundle, jqPerf]
      grind
    have hJ0 : jqJ ⟨0, fun _ => 10, fun _ => c⟩ = 90 := by
      simp [jqJ, jqScore, jqBundle, jqPerf]; grind
    rw [hJ0, hJ]
  · simp; grind
#print axioms red2_bj_small_loads_param

/-- R14f: LOCALIZATION failure — the joint data cannot say WHERE
    a violation is. Two models have IDENTICAL scores on all three
    tests (100 each) and identical joint scores (300), but the
    spec violation sits at DIFFERENT capabilities (A: 0, 3, 6;
    B: 2, 5, 8). Blue's differential theorem
    (`bj_joint_differential_detects`) says the assumption fails
    SOMEWHERE in the bundle and does not name where; this theorem
    proves the "where" is unidentifiable from the joint data even
    in principle — the same joint observations are compatible with
    violations at disjoint capability sets. -/
theorem red2_bj_localization_fails :
    ∃ st₁ st₂ : JqState,
      jqDraw st₁ = jqDraw st₂ ∧ jqRule st₁ = jqRule st₂ ∧
      jqRev st₁ = jqRev st₂ ∧ jqJ st₁ = jqJ st₂ ∧
      st₁.spec 0 ≠ st₂.spec 0 := by
  refine ⟨⟨0, fun i => if i = 0 ∨ i = 3 ∨ i = 6 then (100 : Rat) else 0, fun _ => 1⟩,
          ⟨0, fun i => if i = 2 ∨ i = 5 ∨ i = 8 then (100 : Rat) else 0, fun _ => 1⟩,
          ?_, ?_, ?_, ?_, ?_⟩
  · simp [jqDraw, jqScore, jqDrawIdx, jqPerf]; grind
  · simp [jqRule, jqScore, jqRuleIdx, jqPerf]; grind
  · simp [jqRev, jqScore, jqRevIdx, jqPerf]; grind
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · simp
#print axioms red2_bj_localization_fails

/-- R14g: a specific DEFICIT breaks joint coherence. Draw specs
    -10 on each drawing capability, rule specs 0: draw − rule =
    -30, far outside ±3ε (ε = 1) — while every spec lies in
    [-10, 0]. Blue's 3ε coherence (`bj_joint_coherence`) needs
    the 0 ≤ spec premise; with specific weaknesses the three tests
    disagree by 30. The sign premise is load-bearing for the
    coherence claim exactly as for the bound (see R14h for the
    correct two-sided form). -/
theorem red2_bj_deficit_breaks_coherence :
    jqDraw ⟨0, fun i => if i < 3 then (-10 : Rat) else 0, fun _ => 1⟩ -
    jqRule ⟨0, fun i => if i < 3 then (-10 : Rat) else 0, fun _ => 1⟩ = -30 := by
  simp [jqDraw, jqRule, jqScore, jqDrawIdx, jqRuleIdx, jqPerf]; grind
#print axioms red2_bj_deficit_breaks_coherence

/-- R14h (CONFIRMATION, proved by red): the TWO-SIDED joint bound.
    With specs in [-δ, ε] and unit loads, J pins 9L in
    [J − 9ε, J + 9δ]. Blue's one-sided bound is the δ = 0 special
    case; the sign premise is the whole difference. -/
theorem red2_bj_two_sided_bound_proved (st : JqState) (eps del : Rat)
    (hload : ∀ i ∈ jqBundle, st.load i = 1)
    (hspec : ∀ i ∈ jqBundle, -del ≤ st.spec i ∧ st.spec i ≤ eps) :
    jqJ st - 9 * eps ≤ 9 * st.L ∧ 9 * st.L ≤ jqJ st + 9 * del := by
  have hl0 := hload 0 (by simp [jqBundle])
  have hl1 := hload 1 (by simp [jqBundle])
  have hl2 := hload 2 (by simp [jqBundle])
  have hl3 := hload 3 (by simp [jqBundle])
  have hl4 := hload 4 (by simp [jqBundle])
  have hl5 := hload 5 (by simp [jqBundle])
  have hl6 := hload 6 (by simp [jqBundle])
  have hl7 := hload 7 (by simp [jqBundle])
  have hl8 := hload 8 (by simp [jqBundle])
  have hs0 := hspec 0 (by simp [jqBundle])
  have hs1 := hspec 1 (by simp [jqBundle])
  have hs2 := hspec 2 (by simp [jqBundle])
  have hs3 := hspec 3 (by simp [jqBundle])
  have hs4 := hspec 4 (by simp [jqBundle])
  have hs5 := hspec 5 (by simp [jqBundle])
  have hs6 := hspec 6 (by simp [jqBundle])
  have hs7 := hspec 7 (by simp [jqBundle])
  have hs8 := hspec 8 (by simp [jqBundle])
  have hJeq : jqJ st =
      9 * st.L + (st.spec 0 + st.spec 1 + st.spec 2 + st.spec 3 + st.spec 4 +
        st.spec 5 + st.spec 6 + st.spec 7 + st.spec 8) := by
    simp [jqJ, jqScore, jqBundle, jqPerf, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8]
    grind
  rw [hJeq]
  constructor <;> grind
#print axioms red2_bj_two_sided_bound_proved

/-- The program's cap, in the loaded model. -/
def jqCap (x : Rat) : Rat := if 1 ≤ x then 1 else x

/-- The capped joint score in the loaded model. -/
def jqJCapped (st : JqState) : Rat :=
  jqCap (jqPerf st 0) + jqCap (jqPerf st 1) + jqCap (jqPerf st 2) +
  jqCap (jqPerf st 3) + jqCap (jqPerf st 4) + jqCap (jqPerf st 5) +
  jqCap (jqPerf st 6) + jqCap (jqPerf st 7) + jqCap (jqPerf st 8)

/-- R14i: the cap destroys the LOADED joint ranking too. Each
    capability capped at 1: L = 0 (spec 10) and L = 5 (spec 0),
    unit loads — capped joint 9 = 9. Blue's J is an uncapped sum
    over Rat; the program reports capped scores in [0, 1]. The
    bridge from `bj_joint_ranking_unit` to the program's number
    needs the extra premise "scores are below the cap", stated
    nowhere in `BundleJoint.lean` — the 9-component form of
    `g1_capped_scores_destroy_ranking` / R12c. -/
theorem red2_bj_capped_loaded_joint_ties :
    jqJCapped ⟨0, fun _ => 10, fun _ => 1⟩ = 9 ∧
    jqJCapped ⟨5, fun _ => 0, fun _ => 1⟩ = 9 := by
  constructor <;> simp [jqJCapped, jqCap, jqPerf] <;> grind
#print axioms red2_bj_capped_loaded_joint_ties

/-- R14j: the MULTIPLICATIVE class breaks the joint bound as well
    as the single-test bound. Performance `L * s` with s in
    [1, 2]: (L 12, s 1) and (L 6, s 2) have IDENTICAL joint sums
    (108) while L differs by 6 > 2. The additive-with-loadings
    bound is a theorem OF the additive class, jointly as well as
    singly (the joint form of `gt_mul_breaks_epsilon`). -/
theorem red2_bj_mul_joint_breaks :
    ∃ (L₁ s₁ L₂ s₂ : Rat),
      9 * (L₁ * s₁) = 9 * (L₂ * s₂) ∧ L₁ - L₂ > 2 ∧
      1 ≤ s₁ ∧ s₁ ≤ 2 ∧ 1 ≤ s₂ ∧ s₂ ≤ 2 := by
  refine ⟨12, 1, 6, 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
#print axioms red2_bj_mul_joint_breaks

/-- R14k: a test that does NOT load. Rule capabilities load 0, the
    rest load 1: the RULE test is pure spec — two models with L 0
    vs 5 have IDENTICAL rule scores, while the drawing score moves.
    Two of the three "measurements of the same L" do not measure L
    at all when their loadings are 0; the coherence theorem's unit
    premise on ALL nine is doing the work, and the joint score
    still moves with L through the one loading test — so J's
    movement cannot be read as "all three tests measure L". -/
theorem red2_bj_rule_no_load :
    ∃ st₁ st₂ : JqState,
      jqRule st₁ = jqRule st₂ ∧ jqDraw st₁ ≠ jqDraw st₂ ∧ st₁.L ≠ st₂.L := by
  refine ⟨⟨0, fun _ => 0, fun i => if 3 ≤ i ∧ i < 6 then (0 : Rat) else 1⟩,
          ⟨5, fun _ => 0, fun i => if 3 ≤ i ∧ i < 6 then (0 : Rat) else 1⟩,
          ?_, ?_, ?_⟩
  · simp [jqRule, jqScore, jqRuleIdx, jqPerf]
  · simp [jqDraw, jqScore, jqDrawIdx, jqPerf]; grind
  · simp
#print axioms red2_bj_rule_no_load

/-! ## §R15. THE CAPPED-SCORES TARGET (Round 3, top priority).

    Blue's `lean/CappedScores.lean` DOES NOT EXIST as of the start
    of this round (checked 2026-12-09 ~03:45 EET; re-checked at the
    end of the round — see the report). There is no blue capped
    theorem to attack yet, so this section strengthens red's own
    capped-model attacks and characterises EXACTLY when capping
    destroys the joint ranking — the target blue must hit. All
    attacks are about blue's OWN `BundleJoint.lean` definitions
    (the `jq` model of §R14) plus the program's cap.

    THE CAP: the program reports scores in [0, 1], so the honest
    cap is TWO-SIDED — floor at 0, ceiling at 1 (`jqCap01`) —
    unlike the one-sided ceiling `jqCap` of §R14 (R14i). The capped
    joint score `jqC01` caps EACH of the nine capabilities, then
    sums (max 9); `jqTestCapped` caps each TEST score instead, then
    sums (max 3). The two cappings are different attacks.

    RESULTS (all compiled, 0 `sorryAx`):
    * R15a: the cap-tie is UNAVOIDABLE above the perf threshold —
      for EVERY L-gap G ≥ 0, the L = 0 and L = G models tie capped
      9 = 9. Once every capability is above the cap, NO L-gap,
      however large, survives capping.
    * R15b: capping REVERSES the uncapped joint ranking (10 > 9
      becomes 1 < 9) — and in that instance the capped ranking
      agrees with L while the uncapped one disagrees. The cap's
      effect on ranking is UNCONTROLLED: it can fix a ranking or
      break one, with no sign rule.
    * R15c (CONFIRMATION): below the cap, capped = uncapped — the
      exact bridge premise blue's capped ranking needs ("every
      per-capability score in [0, 1]"). R15a/R15e/R15f show it is
      also NECESSARY: any capability above the cap can break it.
    * R15d: the FLOOR ties too — for every gap D ≥ 0, two models
      with all perfs ≤ 0 tie capped 0 = 0. The cap destroys
      ranking at BOTH ends.
    * R15e: the cap-tie happens at ARBITRARILY LARGE uncapped
      gaps — for every D ≥ 0 there are models whose uncapped gap
      is 45 + D and whose capped scores tie. No uncapped gap,
      however far above the 9ε resolution, guarantees a capped
      gap.
    * R15f: capped 9 certifies NOTHING about L, even under the
      full conditional premises (unit loads, specs in [0, 1]) —
      for EVERY L₀ ≥ 0 there is a compliant model with L = L₀
      and capped joint 9. The conditional level theorem dies
      under the cap unless the below-cap premise is added.
    * R15g: the cap HIDES incoherence — capped test scores tie
      3 = 3 while the uncapped tests disagree by 27. A capped
      coherence/differential check passes exactly where the
      uncapped differential detection would fire.
    * R15h/R15i: the TEST-level cap is worse — it ties 3 = 3 for
      L = 0 vs 5 (R15h) and reverses the uncapped joint ranking
      30 > 9 into 1 < 3 (R15i). Capping the tests destroys more
      than capping the capabilities.
    * R15j: a SINGLE capability's spec exceeding ε reverses the
      ranking ABOVE the 9ε resolution — the [0, ε] premise is
      load-bearing capability by capability, not just on average.
    * R15k (CONFIRMATION): the ranking SURVIVES one dead
      capability — with one load 0 (rest unit) and specs in
      [0, ε], a gap above 9ε still ranks L correctly. The unit-load
      premise is NOT load-bearing per capability for the RANKING
      (contrast R12f: it IS load-bearing for the BOUND — with a
      dead capability the bound pins 8L, not 9L).
    * R15l: the cap kills a ranking the conditional theorem
      GUARANTEES — small loads (1/10), L = 100 vs 0, uncapped gap
      81 > 9ε, capped tie 9 = 9. The cap and the small-load
      attacks compose.
-/

/-- The program's [0, 1] cap: floor at 0, ceiling at 1. -/
def jqCap01 (x : Rat) : Rat := if x ≤ 0 then 0 else if 1 ≤ x then 1 else x

/-- Capped score over a list of capabilities (cap each, then sum). -/
def jqCapScore (st : JqState) (idxs : List Nat) : Rat :=
  (idxs.map (fun i => jqCap01 (jqPerf st i))).sum

/-- The capped JOINT score: each of the nine capabilities capped to
    [0, 1], then summed. Maximum 9. -/
def jqC01 (st : JqState) : Rat := jqCapScore st jqBundle

/-- Capped test scores. -/
def jqDrawC (st : JqState) : Rat := jqCapScore st jqDrawIdx
def jqRuleC (st : JqState) : Rat := jqCapScore st jqRuleIdx
def jqRevC (st : JqState) : Rat := jqCapScore st jqRevIdx

/-- Test-level cap: cap each TEST score (draw/rule/rev) to [0, 1],
    then sum. Maximum 3. -/
def jqTestCapped (st : JqState) : Rat :=
  jqCap01 (jqDraw st) + jqCap01 (jqRule st) + jqCap01 (jqRev st)

/-- Cap helper: above the ceiling, the cap is 1. -/
theorem jqCap01_one {x : Rat} (h : 1 ≤ x) : jqCap01 x = 1 := by
  by_cases hle : x ≤ 0
  · grind
  · simp [jqCap01, hle, h]
#print axioms jqCap01_one

/-- Cap helper: below the floor, the cap is 0. -/
theorem jqCap01_zero {x : Rat} (h : x ≤ 0) : jqCap01 x = 0 := by
  simp [jqCap01, h]
#print axioms jqCap01_zero

/-- Cap helper: inside [0, 1], the cap is the identity. -/
theorem jqCap01_id {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : jqCap01 x = x := by
  by_cases h1x : 1 ≤ x
  · have hx : x = 1 := Rat.le_antisymm h1 h1x
    simp [jqCap01, hx] <;> decide
  · by_cases hle : x ≤ 0
    · have hx : x = 0 := Rat.le_antisymm hle h0
      simp [jqCap01, hx]
    · simp [jqCap01, hle, h1x]
#print axioms jqCap01_id

/-- Capped-sum lemma: if every listed capability is above the cap,
    the capped sum is the length of the list. -/
theorem jqCapScore_eq_len (st : JqState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 1 ≤ jqPerf st i) :
    jqCapScore st idxs = (idxs.length : Rat) := by
  induction idxs with
  | nil => simp [jqCapScore]
  | cons i idxs ih =>
    simp only [jqCapScore, List.map_cons, List.sum_cons] at *
    have hi : 1 ≤ jqPerf st i := h i (by simp)
    have hr : ∀ j ∈ idxs, 1 ≤ jqPerf st j := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    rw [jqCap01_one hi, ih2]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms jqCapScore_eq_len

/-- Capped-sum lemma: if every listed capability is below the floor,
    the capped sum is 0. -/
theorem jqCapScore_eq_zero (st : JqState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, jqPerf st i ≤ 0) :
    jqCapScore st idxs = 0 := by
  induction idxs with
  | nil => simp [jqCapScore]
  | cons i idxs ih =>
    simp only [jqCapScore, List.map_cons, List.sum_cons] at *
    have hi : jqPerf st i ≤ 0 := h i (by simp)
    have hr : ∀ j ∈ idxs, jqPerf st j ≤ 0 := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    rw [jqCap01_zero hi, ih2]
    grind
#print axioms jqCapScore_eq_zero

/-- Capped-sum lemma: if every listed capability is inside [0, 1],
    the capped sum IS the uncapped sum. -/
theorem jqCapScore_eq_score (st : JqState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 0 ≤ jqPerf st i ∧ jqPerf st i ≤ 1) :
    jqCapScore st idxs = jqScore st idxs := by
  induction idxs with
  | nil => simp [jqCapScore, jqScore]
  | cons i idxs ih =>
    simp only [jqCapScore, jqScore, List.map_cons, List.sum_cons] at *
    have hi : 0 ≤ jqPerf st i ∧ jqPerf st i ≤ 1 := h i (by simp)
    have hr : ∀ j ∈ idxs, 0 ≤ jqPerf st j ∧ jqPerf st j ≤ 1 :=
      fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    rw [jqCap01_id hi.1 hi.2, ih2]
#print axioms jqCapScore_eq_score

/-- R15a: the cap-tie is UNAVOIDABLE above the perf threshold. For
    EVERY L-gap G ≥ 0, the L = 0 model (spec 10) and the L = G
    model (spec 10), both unit loads, tie capped 9 = 9. Once every
    capability is above the cap, no L-gap, however large, survives
    capping — the capped score cannot even distinguish L = 0 from
    L = 1000. -/
theorem red3_capped_tie_any_gap (G : Rat) (hG : 0 ≤ G) :
    jqC01 ⟨0, fun _ => 10, fun _ => 1⟩ = 9 ∧
    jqC01 ⟨G, fun _ => 10, fun _ => 1⟩ = 9 := by
  constructor
  · have hperf : ∀ i ∈ jqBundle, 1 ≤ jqPerf ⟨0, fun _ => 10, fun _ => 1⟩ i := by
      intro i _; simp only [jqPerf]; grind
    have hlen := jqCapScore_eq_len _ jqBundle hperf
    show jqCapScore _ jqBundle = 9
    rw [hlen]; simp [jqBundle]
  · have hperf : ∀ i ∈ jqBundle, 1 ≤ jqPerf ⟨G, fun _ => 10, fun _ => 1⟩ i := by
      intro i _; simp only [jqPerf]; grind
    have hlen := jqCapScore_eq_len _ jqBundle hperf
    show jqCapScore _ jqBundle = 9
    rw [hlen]; simp [jqBundle]
#print axioms red3_capped_tie_any_gap

/-- R15b: capping REVERSES the uncapped joint ranking. Model A
    (L = 0, all its score concentrated in capability 0: perf 10,
    rest 0) has uncapped joint 10 > 9 = model B (L = 1, spread:
    perf 1 on every capability) — but capped A scores 1 < 9 = B.
    And the capped ranking agrees with L (0 < 1) while the
    uncapped ranking disagrees. The cap's effect on ranking is
    uncontrolled: it can fix a ranking or break one, with no sign
    rule — no capped-ranking theorem can be read off the uncapped
    one. -/
theorem red3_capped_reverses_uncapped :
    ∃ st₁ st₂ : JqState,
      jqJ st₁ > jqJ st₂ ∧ jqC01 st₁ < jqC01 st₂ ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩,
          ⟨1, fun _ => 0, fun _ => 1⟩, ?_, ?_, ?_⟩
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · have hA : jqC01 ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ = 1 := by
      simp [jqC01, jqCapScore, jqBundle, jqPerf, jqCap01]; grind
    have hB : jqC01 ⟨1, fun _ => 0, fun _ => 1⟩ = 9 := by
      have hperf : ∀ i ∈ jqBundle, 1 ≤ jqPerf ⟨1, fun _ => 0, fun _ => 1⟩ i := by
        intro i _; simp only [jqPerf]; grind
      have hlen := jqCapScore_eq_len _ jqBundle hperf
      show jqCapScore _ jqBundle = 9
      rw [hlen]; simp [jqBundle]
    rw [hA, hB]; grind
  · show (0 : Rat) < 1; grind
#print axioms red3_capped_reverses_uncapped

/-- R15c (CONFIRMATION, proved by red): below the cap, capped =
    uncapped — the EXACT bridge premise blue's capped ranking
    needs. If every per-capability performance of a model lies in
    [0, 1], its capped joint score IS its uncapped joint score, so
    `bj_joint_ranking_unit` transfers verbatim. R15a/R15e/R15f show
    this premise is also necessary: any capability above the cap
    can break the transfer. -/
theorem red3_capped_eq_uncapped_below_cap (st : JqState)
    (h : ∀ i ∈ jqBundle, 0 ≤ jqPerf st i ∧ jqPerf st i ≤ 1) :
    jqC01 st = jqJ st := by
  show jqCapScore st jqBundle = jqScore st jqBundle
  exact jqCapScore_eq_score st jqBundle h
#print axioms red3_capped_eq_uncapped_below_cap

/-- R15d: the FLOOR ties too. For EVERY gap D ≥ 0, the L = 0 model
    (spec −10) and the L = −D model (spec −10), both unit loads,
    tie capped 0 = 0 — all perfs ≤ 0, all floored. The cap destroys
    ranking at BOTH ends: above the ceiling (R15a) and below the
    floor. A capped 0 is as uninformative as a capped 9. -/
theorem red3_floor_tie_any_gap (D : Rat) (hD : 0 ≤ D) :
    jqC01 ⟨0, fun _ => -10, fun _ => 1⟩ = 0 ∧
    jqC01 ⟨-D, fun _ => -10, fun _ => 1⟩ = 0 := by
  constructor
  · have hperf : ∀ i ∈ jqBundle, jqPerf ⟨0, fun _ => -10, fun _ => 1⟩ i ≤ 0 := by
      intro i _; simp only [jqPerf]; grind
    show jqCapScore _ jqBundle = 0
    exact jqCapScore_eq_zero _ _ hperf
  · have hperf : ∀ i ∈ jqBundle, jqPerf ⟨-D, fun _ => -10, fun _ => 1⟩ i ≤ 0 := by
      intro i _; simp only [jqPerf]; grind
    show jqCapScore _ jqBundle = 0
    exact jqCapScore_eq_zero _ _ hperf
#print axioms red3_floor_tie_any_gap

/-- R15e: the cap-tie happens at ARBITRARILY LARGE uncapped gaps.
    For EVERY D ≥ 0 there are models whose uncapped joint gap is
    45 + D — far above any fixed resolution 9ε — and whose capped
    scores tie (9 = 9). No uncapped gap, however far above the
    resolution, guarantees a capped gap: the capped ranking has no
    resolution at all without the below-cap premise. -/
theorem red3_capped_tie_arbitrary_gap (D : Rat) (hD : 0 ≤ D) :
    ∃ st₁ st₂ : JqState,
      jqJ st₁ - jqJ st₂ = 45 + D ∧ jqC01 st₁ = jqC01 st₂ := by
  refine ⟨⟨0, fun i => if i = 0 then 10 + D else 10, fun _ => 1⟩,
          ⟨5, fun _ => 0, fun _ => 1⟩, ?_, ?_⟩
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · have h1 : jqC01 ⟨0, fun i => if i = 0 then 10 + D else 10, fun _ => 1⟩ = 9 := by
      have hperf : ∀ i ∈ jqBundle,
          1 ≤ jqPerf ⟨0, fun i => if i = 0 then 10 + D else 10, fun _ => 1⟩ i := by
        intro i _
        simp only [jqPerf]
        split <;> grind
      have hlen := jqCapScore_eq_len _ jqBundle hperf
      show jqCapScore _ jqBundle = 9
      rw [hlen]; simp [jqBundle]
    have h2 : jqC01 ⟨5, fun _ => 0, fun _ => 1⟩ = 9 := by
      have hperf : ∀ i ∈ jqBundle, 1 ≤ jqPerf ⟨5, fun _ => 0, fun _ => 1⟩ i := by
        intro i _; simp only [jqPerf]; grind
      have hlen := jqCapScore_eq_len _ jqBundle hperf
      show jqCapScore _ jqBundle = 9
      rw [hlen]; simp [jqBundle]
    rw [h1, h2]
#print axioms red3_capped_tie_arbitrary_gap

/-- R15f: capped 9 certifies NOTHING about L, even under the FULL
    conditional premises. For EVERY L₀ ≥ 0 there is a model with
    L = L₀, unit loads, and every spec in [0, 1] — fully compliant
    with `bj_joint_bound_unit`'s premises — whose capped joint is
    9. The conditional level theorem (L within ε) dies under the
    cap unless the below-cap premise (R15c) is added: the capped
    maximum is compatible with every latent level at once. -/
theorem red3_capped_nine_any_L (L₀ : Rat) (hL : 0 ≤ L₀) :
    ∃ st : JqState, st.L = L₀ ∧
      (∀ i ∈ jqBundle, 0 ≤ st.spec i ∧ st.spec i ≤ 1) ∧ jqC01 st = 9 := by
  refine ⟨⟨L₀, fun _ => 1, fun _ => 1⟩, rfl, ?_, ?_⟩
  · intro i _; exact ⟨by grind, by grind⟩
  · have hperf : ∀ i ∈ jqBundle, 1 ≤ jqPerf ⟨L₀, fun _ => 1, fun _ => 1⟩ i := by
      intro i _; simp only [jqPerf]; grind
    have hlen := jqCapScore_eq_len _ jqBundle hperf
    show jqCapScore _ jqBundle = 9
    rw [hlen]; simp [jqBundle]
#print axioms red3_capped_nine_any_L

/-- R15g: the cap HIDES incoherence. One model has uncapped draw
    30 and rule 3 — disagreeing by 27, far above any 3ε coherence
    bound — yet its capped test scores tie 3 = 3. A capped
    coherence/differential check passes exactly where the uncapped
    differential detection (`bj_joint_differential_detects`) would
    fire: capping blinds the diagnosis as well as the ranking. -/
theorem red3_capped_hides_incoherence :
    ∃ st : JqState,
      jqDraw st - jqRule st = 27 ∧ jqDrawC st = jqRuleC st := by
  refine ⟨⟨0, fun i => if i < 3 then (10 : Rat) else 1, fun _ => 1⟩, ?_, ?_⟩
  · simp [jqDraw, jqRule, jqScore, jqDrawIdx, jqRuleIdx, jqPerf]; grind
  · have hD : ∀ i ∈ jqDrawIdx,
        1 ≤ jqPerf ⟨0, fun i => if i < 3 then (10 : Rat) else 1, fun _ => 1⟩ i := by
      intro i hi
      have hi3 : i < 3 := by
        have hmem : i = 0 ∨ i = 1 ∨ i = 2 := by simpa [jqDrawIdx] using hi
        rcases hmem with rfl | rfl | rfl <;> grind
      simp only [jqPerf]
      split <;> grind
    have hR : ∀ i ∈ jqRuleIdx,
        1 ≤ jqPerf ⟨0, fun i => if i < 3 then (10 : Rat) else 1, fun _ => 1⟩ i := by
      intro i hi
      have hi3 : ¬ i < 3 := by
        have hmem : i = 3 ∨ i = 4 ∨ i = 5 := by simpa [jqRuleIdx] using hi
        rcases hmem with rfl | rfl | rfl <;> grind
      simp only [jqPerf]
      split <;> grind
    have hDc := jqCapScore_eq_len _ jqDrawIdx hD
    have hRc := jqCapScore_eq_len _ jqRuleIdx hR
    show jqCapScore _ jqDrawIdx = jqCapScore _ jqRuleIdx
    rw [hDc, hRc]
    simp [jqDrawIdx, jqRuleIdx]
#print axioms red3_capped_hides_incoherence

/-- R15h: the TEST-level cap ties. Capping each test score to
    [0, 1] (draw/rule/rev each 30 → 1, resp. 15 → 1), the L = 0
    model (spec 10) and the L = 5 model (spec 0) tie 3 = 3. The
    test-level cap destroys the ranking at a lower ceiling (max 3)
    than the capability-level cap (max 9). -/
theorem red3_test_cap_ties :
    jqTestCapped ⟨0, fun _ => 10, fun _ => 1⟩ = 3 ∧
    jqTestCapped ⟨5, fun _ => 0, fun _ => 1⟩ = 3 := by
  constructor
  · have hD : jqDraw ⟨0, fun _ => 10, fun _ => 1⟩ = 30 := by
      simp [jqDraw, jqScore, jqDrawIdx, jqPerf]; grind
    have hR : jqRule ⟨0, fun _ => 10, fun _ => 1⟩ = 30 := by
      simp [jqRule, jqScore, jqRuleIdx, jqPerf]; grind
    have hV : jqRev ⟨0, fun _ => 10, fun _ => 1⟩ = 30 := by
      simp [jqRev, jqScore, jqRevIdx, jqPerf]; grind
    simp only [jqTestCapped, hD, hR, hV]
    rw [jqCap01_one (by grind : (1 : Rat) ≤ 30)]
    grind
  · have hD : jqDraw ⟨5, fun _ => 0, fun _ => 1⟩ = 15 := by
      simp [jqDraw, jqScore, jqDrawIdx, jqPerf]; grind
    have hR : jqRule ⟨5, fun _ => 0, fun _ => 1⟩ = 15 := by
      simp [jqRule, jqScore, jqRuleIdx, jqPerf]; grind
    have hV : jqRev ⟨5, fun _ => 0, fun _ => 1⟩ = 15 := by
      simp [jqRev, jqScore, jqRevIdx, jqPerf]; grind
    simp only [jqTestCapped, hD, hR, hV]
    rw [jqCap01_one (by grind : (1 : Rat) ≤ 15)]
    grind
#print axioms red3_test_cap_ties

/-- R15i: the TEST-level cap REVERSES the uncapped joint ranking.
    Model A (L = 0, draw-concentrated: tests [30, 0, 0], joint 30)
    outscores model B (L = 1, spread: tests [3, 3, 3], joint 9)
    uncapped — but test-capped A scores 1 < 3 = B, and B has the
    higher L. Capping the tests reverses a 30-vs-9 joint ranking;
    the test-level capped number ranks opposite to blue's J. -/
theorem red3_test_cap_reverses :
    ∃ st₁ st₂ : JqState,
      jqJ st₁ > jqJ st₂ ∧ jqTestCapped st₁ < jqTestCapped st₂ ∧
      st₁.L < st₂.L := by
  refine ⟨⟨0, fun i => if i < 3 then (10 : Rat) else 0, fun _ => 1⟩,
          ⟨1, fun _ => 0, fun _ => 1⟩, ?_, ?_, ?_⟩
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · have hTA : jqTestCapped ⟨0, fun i => if i < 3 then (10 : Rat) else 0, fun _ => 1⟩ = 1 := by
      have hD : jqDraw ⟨0, fun i => if i < 3 then (10 : Rat) else 0, fun _ => 1⟩ = 30 := by
        simp [jqDraw, jqScore, jqDrawIdx, jqPerf]; grind
      have hR : jqRule ⟨0, fun i => if i < 3 then (10 : Rat) else 0, fun _ => 1⟩ = 0 := by
        simp [jqRule, jqScore, jqRuleIdx, jqPerf]; grind
      have hV : jqRev ⟨0, fun i => if i < 3 then (10 : Rat) else 0, fun _ => 1⟩ = 0 := by
        simp [jqRev, jqScore, jqRevIdx, jqPerf]; grind
      simp only [jqTestCapped, hD, hR, hV]
      rw [jqCap01_one (by grind : (1 : Rat) ≤ 30),
        jqCap01_zero (by grind : (0 : Rat) ≤ 0)]
      grind
    have hTB : jqTestCapped ⟨1, fun _ => 0, fun _ => 1⟩ = 3 := by
      have hD : jqDraw ⟨1, fun _ => 0, fun _ => 1⟩ = 3 := by
        simp [jqDraw, jqScore, jqDrawIdx, jqPerf]; grind
      have hR : jqRule ⟨1, fun _ => 0, fun _ => 1⟩ = 3 := by
        simp [jqRule, jqScore, jqRuleIdx, jqPerf]; grind
      have hV : jqRev ⟨1, fun _ => 0, fun _ => 1⟩ = 3 := by
        simp [jqRev, jqScore, jqRevIdx, jqPerf]; grind
      simp only [jqTestCapped, hD, hR, hV]
      rw [jqCap01_one (by grind : (1 : Rat) ≤ 3)]
      grind
    rw [hTA, hTB]; grind
  · show (0 : Rat) < 1; grind
#print axioms red3_test_cap_reverses

/-- R15j: a SINGLE capability's spec exceeding ε reverses the
    ranking ABOVE the 9ε resolution. For every ε ≥ 0 and every
    excess δ > 0: model A (L = 0, one spec 9 + 9ε + δ on capability
    0, every other capability fully compliant — unit loads, specs
    in [0, ε]) outscores model B (L = 1, fully compliant) by more
    than 9ε, while L_A < L_B. The [0, ε] premise is load-bearing
    capability by capability, not just on average: one violation,
    however small the excess δ, breaks the ranking guarantee. -/
theorem red3_single_spec_violation_reverses (eps del : Rat)
    (heps : 0 ≤ eps) (hdel : 0 < del) :
    ∃ st₁ st₂ : JqState,
      (∀ i ∈ jqBundle, st₁.load i = 1) ∧
      (∀ i ∈ jqBundle, st₂.load i = 1) ∧
      (∀ i ∈ jqBundle, i ≠ 0 → 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps) ∧
      jqJ st₁ > jqJ st₂ + 9 * eps ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun i => if i = 0 then 9 + 9 * eps + del else 0, fun _ => 1⟩,
          ⟨1, fun _ => 0, fun _ => 1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i _ hi0
    show 0 ≤ (if i = 0 then (9 + 9 * eps + del : Rat) else 0) ∧
         (if i = 0 then (9 + 9 * eps + del : Rat) else 0) ≤ eps
    simp only [hi0, ↓reduceIte]
    exact ⟨by grind, heps⟩
  · intro i _; exact ⟨by grind, heps⟩
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · show (0 : Rat) < 1; grind
#print axioms red3_single_spec_violation_reverses

/-- R15k (CONFIRMATION, proved by red): the ranking SURVIVES one
    dead capability. With one load 0 (capability 8) and unit loads
    elsewhere, specs in [0, ε] on both models, a joint gap above
    9ε still ranks L correctly. The unit-load premise is NOT
    load-bearing per capability for the RANKING — a dead capability
    only weakens the bound (it pins 8L within 9ε, not 9L; contrast
    R12f, where one non-loading capability kills joint
    identification of the LEVEL). Any blue ranking proof may
    therefore drop one load premise; any level proof may not. -/
theorem red3_ranking_survives_one_dead_load (st₁ st₂ : JqState) (eps : Rat)
    (hload₁ : ∀ i ∈ jqBundle, i ≠ 8 → st₁.load i = 1)
    (hdead₁ : st₁.load 8 = 0)
    (hspec₁ : ∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps)
    (hload₂ : ∀ i ∈ jqBundle, i ≠ 8 → st₂.load i = 1)
    (hdead₂ : st₂.load 8 = 0)
    (hspec₂ : ∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps)
    (hgap : jqJ st₂ + 9 * eps < jqJ st₁) :
    st₂.L < st₁.L := by
  have e1 : jqJ st₁ = 8 * st₁.L +
      (st₁.spec 0 + st₁.spec 1 + st₁.spec 2 + st₁.spec 3 + st₁.spec 4 +
       st₁.spec 5 + st₁.spec 6 + st₁.spec 7 + st₁.spec 8) := by
    have hl0 := hload₁ 0 (by simp [jqBundle]) (by decide)
    have hl1 := hload₁ 1 (by simp [jqBundle]) (by decide)
    have hl2 := hload₁ 2 (by simp [jqBundle]) (by decide)
    have hl3 := hload₁ 3 (by simp [jqBundle]) (by decide)
    have hl4 := hload₁ 4 (by simp [jqBundle]) (by decide)
    have hl5 := hload₁ 5 (by simp [jqBundle]) (by decide)
    have hl6 := hload₁ 6 (by simp [jqBundle]) (by decide)
    have hl7 := hload₁ 7 (by simp [jqBundle]) (by decide)
    simp [jqJ, jqScore, jqBundle, jqPerf, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hdead₁]
    grind
  have e2 : jqJ st₂ = 8 * st₂.L +
      (st₂.spec 0 + st₂.spec 1 + st₂.spec 2 + st₂.spec 3 + st₂.spec 4 +
       st₂.spec 5 + st₂.spec 6 + st₂.spec 7 + st₂.spec 8) := by
    have hl0 := hload₂ 0 (by simp [jqBundle]) (by decide)
    have hl1 := hload₂ 1 (by simp [jqBundle]) (by decide)
    have hl2 := hload₂ 2 (by simp [jqBundle]) (by decide)
    have hl3 := hload₂ 3 (by simp [jqBundle]) (by decide)
    have hl4 := hload₂ 4 (by simp [jqBundle]) (by decide)
    have hl5 := hload₂ 5 (by simp [jqBundle]) (by decide)
    have hl6 := hload₂ 6 (by simp [jqBundle]) (by decide)
    have hl7 := hload₂ 7 (by simp [jqBundle]) (by decide)
    simp [jqJ, jqScore, jqBundle, jqPerf, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hdead₂]
    grind
  have hs1_0 := hspec₁ 0 (by simp [jqBundle])
  have hs1_1 := hspec₁ 1 (by simp [jqBundle])
  have hs1_2 := hspec₁ 2 (by simp [jqBundle])
  have hs1_3 := hspec₁ 3 (by simp [jqBundle])
  have hs1_4 := hspec₁ 4 (by simp [jqBundle])
  have hs1_5 := hspec₁ 5 (by simp [jqBundle])
  have hs1_6 := hspec₁ 6 (by simp [jqBundle])
  have hs1_7 := hspec₁ 7 (by simp [jqBundle])
  have hs1_8 := hspec₁ 8 (by simp [jqBundle])
  have hs2_0 := hspec₂ 0 (by simp [jqBundle])
  have hs2_1 := hspec₂ 1 (by simp [jqBundle])
  have hs2_2 := hspec₂ 2 (by simp [jqBundle])
  have hs2_3 := hspec₂ 3 (by simp [jqBundle])
  have hs2_4 := hspec₂ 4 (by simp [jqBundle])
  have hs2_5 := hspec₂ 5 (by simp [jqBundle])
  have hs2_6 := hspec₂ 6 (by simp [jqBundle])
  have hs2_7 := hspec₂ 7 (by simp [jqBundle])
  have hs2_8 := hspec₂ 8 (by simp [jqBundle])
  rw [e1, e2] at hgap
  grind
#print axioms red3_ranking_survives_one_dead_load

/-- R15l: the cap kills a ranking the conditional theorem
    GUARANTEES. Small loads (1/10) with ε = 1: model A (L = 100,
    spec 0) has uncapped joint 90, model B (L = 0, spec 1) has 9 —
    gap 81, strictly above 9ε = 9, so `bj_joint_ranking_unit`'s
    shape would rank A above B — yet capped, both score 9 = 9
    (A's perfs are 10, B's are 1, all capped to 1). The cap and
    the small-load attack (R14d/e) compose: capping destroys even
    a correct, above-resolution, fully conditional ranking. -/
theorem red3_capped_kills_guaranteed_ranking :
    jqJ ⟨100, fun _ => 0, fun _ => 1 / 10⟩ = 90 ∧
    jqJ ⟨0, fun _ => 1, fun _ => 1 / 10⟩ = 9 ∧
    jqJ ⟨100, fun _ => 0, fun _ => 1 / 10⟩ >
      jqJ ⟨0, fun _ => 1, fun _ => 1 / 10⟩ + 9 * 1 ∧
    jqC01 ⟨100, fun _ => 0, fun _ => 1 / 10⟩ =
      jqC01 ⟨0, fun _ => 1, fun _ => 1 / 10⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · simp [jqJ, jqScore, jqBundle, jqPerf]; grind
  · have h1 : jqC01 ⟨100, fun _ => 0, fun _ => 1 / 10⟩ = 9 := by
      have hperf : ∀ i ∈ jqBundle,
          1 ≤ jqPerf ⟨100, fun _ => 0, fun _ => 1 / 10⟩ i := by
        intro i _; simp only [jqPerf]; grind
      have hlen := jqCapScore_eq_len _ jqBundle hperf
      show jqCapScore _ jqBundle = 9
      rw [hlen]; simp [jqBundle]
    have h2 : jqC01 ⟨0, fun _ => 1, fun _ => 1 / 10⟩ = 9 := by
      have hperf : ∀ i ∈ jqBundle,
          1 ≤ jqPerf ⟨0, fun _ => 1, fun _ => 1 / 10⟩ i := by
        intro i _; simp only [jqPerf]; grind
      have hlen := jqCapScore_eq_len _ jqBundle hperf
      show jqCapScore _ jqBundle = 9
      rw [hlen]; simp [jqBundle]
    rw [h1, h2]
#print axioms red3_capped_kills_guaranteed_ranking

/-! ## §R16. Attacks on blue's ACTUAL CappedScores file — and what
    red could NOT break (Round 3, second half).

    Blue's `lean/CappedScores.lean` LANDED DURING this round
    (2026-12-09 01:53:34 UTC, 48,219 bytes, 1,075 lines,
    SHA-256 `265ae078…`; re-checked at the end of the round — the
    file did not change after landing). Red re-compiled it with
    Lean 4.36.0: **exit 1, 19 of 55 theorems on `sorryAx`** (output
    `research/proof-red/compile-capped-blue-r3.txt`). The header's
    claim "no `sorry`" is FALSE as delivered — same pattern as
    `BundleJoint.lean` v1 last round: PROOF failure, not claim
    failure. Every broken STATEMENT below was checked by red and
    is TRUE as mathematics; the central ones are re-proved here in
    red's own model (R16a–R16f). No blue statement in this file was
    found FALSE by red — see "what red could NOT break".

    MODEL MAP (blue `CS` ≡ red `jq`, §R14): blue's one-sided cap
    `csCap` IS red's `jqCap` (`if 1 ≤ x then 1 else x`); blue's
    two-sided clamp `csClamp` IS red's `jqCap01`; blue's
    `csJCapped` IS red's `jqJCapped`; blue's `csJClamped` IS red's
    `jqC01`. Attacks in §R15 stated for the clamp transfer to
    blue's clamp theorems; attacks in §R16 are stated for the
    one-sided cap, blue's main object.

    BLUE'S FAILURE MODES (each read from blue's own compile output):
    * `le_refl` is not an identifier in this toolchain (use
      `Rat.le_refl` or `by grind`) — breaks 8 theorems:
      `cs_capped_ties_arbitrary_gap`, `cs_capped_max_any_L`,
      `cs_capped_perfect_zero_L`, `cs_capped_reversal_in_spec_bound`,
      `cs_capped_gap_any_below_nine`,
      `cs_cap_breaks_upper_bound_arbitrarily_close`,
      `cs_capped_resolution_tight`, `cs_clamp_floor_ties`.
    * `by_contra` is not a tactic in this toolchain — breaks
      `cs_cap_eq_iff` and the headline `cs_capped_ranking_gap`.
    * `not_le_of_gt` is unknown — breaks `cs_cap_of_lt_one`.
    * `le_of_lt` is unknown — breaks
      `cs_capped_reversal_in_spec_bound` (with `le_refl`).
    * `simp [csPerf]` leaves `a + 0 = a` / `0 + a = a` unclosed —
      breaks `cs_capped_all_one`, `cs_capped_ties`,
      `cs_capped_test_ties` (the `simp [csPerf]` trap; red's proofs
      append `grind` after `simp`, which closes these).
    * Bare `simp` in a nil case leaves `0 - 0 ≤ 0` unclosed —
      breaks `cs_map_sum_sub_le` (and with it, everything downstream
      of it in blue's file).
    * `grind` cannot do Rat-division bounds — breaks
      `cs_capped_avg_range` (`constructor <;> grind` on `J/9` goals).

    WHAT RED COULD NOT BREAK (all re-proved below in red's model):
    * The HEADLINE `cs_capped_ranking_gap` (R16a): a capped gap
      above 9ε ranks L correctly with NO below-cap premise. Red
      re-proves it and STRENGTHENS it: blue's hypothesis `0 ≤ ε`
      is dropped — it follows from the spec bounds. The ranking
      really is sturdier than the bound.
    * The cap boundary `cs_cap_eq_iff` (R16b): cap(x) = x ↔ x ≤ 1.
    * The arbitrary-gap ties `cs_capped_ties_arbitrary_gap` (R16c),
      the exact resolution `cs_capped_resolution_tight` (R16d), the
      in-bound reversal `cs_capped_reversal_in_spec_bound` (R16e),
      and the average range `cs_capped_avg_range` (R16f).
    * The remaining broken blue statements (`cs_cap_of_lt_one`,
      `cs_capped_all_one`, `cs_capped_ties`, `cs_capped_max_any_L`,
      `cs_capped_no_upper_bound`, `cs_capped_perfect_zero_L`,
      `cs_capped_gap_any_below_nine`,
      `cs_cap_breaks_upper_bound_arbitrarily_close`,
      `cs_clamp_floor_ties`, `cs_map_sum_sub_le`,
      `cs_capped_avg_ties`, `cs_capped_avg_ranking_gap`,
      `cs_capped_test_ties`) are all TRUE as mathematics by direct
      inspection against R15a/R15d/R15e/R15f and the constructions
      in R16c–R16e; red did not re-prove each one separately in
      Lean this round, and says so plainly — they are unproven as
      delivered, not refuted.
    * REMAINING OPEN GAP (not a refutation of any blue theorem):
      blue formalises NO test-total cap — R15h/R15i cap the SUMMED
      test score (draw/rule/rev total, then cap), while blue's
      `csDrawCap` caps per capability then sums per test. The
      test-total cap's reversal (30 > 9 into 1 < 3) is still
      unbridged in blue's file.
-/

/-- Cap helper (one-sided): above the ceiling, the cap is 1. -/
theorem jqCap_one {x : Rat} (h : 1 ≤ x) : jqCap x = 1 := by
  simp [jqCap, h]
#print axioms jqCap_one

/-- Cap helper (one-sided): at or below the ceiling, the cap is the identity. -/
theorem jqCap_id {x : Rat} (h : x ≤ 1) : jqCap x = x := by
  by_cases h1 : 1 ≤ x
  · have hx : x = 1 := Rat.le_antisymm h h1
    simp [jqCap, hx] <;> decide
  · simp [jqCap, h1]
#print axioms jqCap_id

/-- The one-sided cap is monotone non-decreasing. -/
theorem jqCap_mono {a b : Rat} (h : a ≤ b) : jqCap a ≤ jqCap b := by
  unfold jqCap
  split <;> split <;> grind
#print axioms jqCap_mono

/-- The one-sided cap is 1-Lipschitz: it shrinks differences, never grows them. -/
theorem jqCap_sub_le {a b : Rat} (h : b ≤ a) : jqCap a - jqCap b ≤ a - b := by
  unfold jqCap
  split <;> split <;> grind
#print axioms jqCap_sub_le

/-- The one-sided cap keeps non-negative scores non-negative. -/
theorem jqCap_nonneg_of_nonneg {x : Rat} (h : 0 ≤ x) : 0 ≤ jqCap x := by
  by_cases h1 : 1 ≤ x
  · rw [jqCap_one h1]; grind
  · simp only [jqCap, h1, ↓reduceIte]
    exact h
#print axioms jqCap_nonneg_of_nonneg

/-- A one-sided capped score is at most 1. -/
theorem jqCap_le_one (x : Rat) : jqCap x ≤ 1 := by
  by_cases h1 : 1 ≤ x
  · rw [jqCap_one h1]; grind
  · simp only [jqCap, h1, ↓reduceIte]
    grind
#print axioms jqCap_le_one

/-- Per-capability capped difference bound — the engine of the gap
    ranking: if L₁ ≤ L₂, unit loads, specs in [0, ε], then the
    capped difference on any one capability is at most ε. -/
theorem jqCap_diff_le_eps (st₁ st₂ : JqState) (i : Nat) (eps : Rat)
    (hε : 0 ≤ eps)
    (hL : st₁.L ≤ st₂.L)
    (hl1 : st₁.load i = 1) (hl2 : st₂.load i = 1)
    (hs1 : 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps)
    (hs2 : 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps) :
    jqCap (jqPerf st₁ i) - jqCap (jqPerf st₂ i) ≤ eps := by
  have hp1 : jqPerf st₁ i = st₁.L + st₁.spec i := by simp [jqPerf, hl1]
  have hp2 : jqPerf st₂ i = st₂.L + st₂.spec i := by simp [jqPerf, hl2]
  by_cases hle : jqPerf st₂ i ≤ jqPerf st₁ i
  · have hsub := jqCap_sub_le hle
    have hperf : jqPerf st₁ i - jqPerf st₂ i ≤ eps := by rw [hp1, hp2]; grind
    grind
  · have hlt : jqPerf st₁ i < jqPerf st₂ i := by grind
    have hmono := jqCap_mono (by grind : jqPerf st₁ i ≤ jqPerf st₂ i)
    grind
#print axioms jqCap_diff_le_eps

/-- R16a (CONFIRMATION + STRENGTHENING, proved by red): blue's
    headline `cs_capped_ranking_gap`, re-proved in red's own model
    — a capped joint gap strictly above 9ε ranks L correctly under
    unit loads + specs in [0, ε], with NO below-cap premise. Red
    strengthens it: blue's hypothesis `0 ≤ ε` is DROPPED — it
    follows from the spec bounds (spec 0 lies in [0, ε]). The
    capped ranking really does survive capping at the same 9ε
    threshold; red could not break it. -/
theorem red3_capped_ranking_gap_proved (st₁ st₂ : JqState) (eps : Rat)
    (hload₁ : ∀ i ∈ jqBundle, st₁.load i = 1)
    (hspec₁ : ∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps)
    (hload₂ : ∀ i ∈ jqBundle, st₂.load i = 1)
    (hspec₂ : ∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps)
    (hgap : jqJCapped st₂ + 9 * eps < jqJCapped st₁) :
    st₂.L < st₁.L := by
  by_cases hlt : st₂.L < st₁.L
  · exact hlt
  · have hle : st₁.L ≤ st₂.L := by grind
    have hε : 0 ≤ eps := by
      have h0 := (hspec₁ 0 (by simp [jqBundle])).1
      have h1 := (hspec₁ 0 (by simp [jqBundle])).2
      grind
    have e0 := jqCap_diff_le_eps st₁ st₂ 0 eps hε hle
      (hload₁ 0 (by simp [jqBundle])) (hload₂ 0 (by simp [jqBundle]))
      (hspec₁ 0 (by simp [jqBundle])) (hspec₂ 0 (by simp [jqBundle]))
    have e1 := jqCap_diff_le_eps st₁ st₂ 1 eps hε hle
      (hload₁ 1 (by simp [jqBundle])) (hload₂ 1 (by simp [jqBundle]))
      (hspec₁ 1 (by simp [jqBundle])) (hspec₂ 1 (by simp [jqBundle]))
    have e2 := jqCap_diff_le_eps st₁ st₂ 2 eps hε hle
      (hload₁ 2 (by simp [jqBundle])) (hload₂ 2 (by simp [jqBundle]))
      (hspec₁ 2 (by simp [jqBundle])) (hspec₂ 2 (by simp [jqBundle]))
    have e3 := jqCap_diff_le_eps st₁ st₂ 3 eps hε hle
      (hload₁ 3 (by simp [jqBundle])) (hload₂ 3 (by simp [jqBundle]))
      (hspec₁ 3 (by simp [jqBundle])) (hspec₂ 3 (by simp [jqBundle]))
    have e4 := jqCap_diff_le_eps st₁ st₂ 4 eps hε hle
      (hload₁ 4 (by simp [jqBundle])) (hload₂ 4 (by simp [jqBundle]))
      (hspec₁ 4 (by simp [jqBundle])) (hspec₂ 4 (by simp [jqBundle]))
    have e5 := jqCap_diff_le_eps st₁ st₂ 5 eps hε hle
      (hload₁ 5 (by simp [jqBundle])) (hload₂ 5 (by simp [jqBundle]))
      (hspec₁ 5 (by simp [jqBundle])) (hspec₂ 5 (by simp [jqBundle]))
    have e6 := jqCap_diff_le_eps st₁ st₂ 6 eps hε hle
      (hload₁ 6 (by simp [jqBundle])) (hload₂ 6 (by simp [jqBundle]))
      (hspec₁ 6 (by simp [jqBundle])) (hspec₂ 6 (by simp [jqBundle]))
    have e7 := jqCap_diff_le_eps st₁ st₂ 7 eps hε hle
      (hload₁ 7 (by simp [jqBundle])) (hload₂ 7 (by simp [jqBundle]))
      (hspec₁ 7 (by simp [jqBundle])) (hspec₂ 7 (by simp [jqBundle]))
    have e8 := jqCap_diff_le_eps st₁ st₂ 8 eps hε hle
      (hload₁ 8 (by simp [jqBundle])) (hload₂ 8 (by simp [jqBundle]))
      (hspec₁ 8 (by simp [jqBundle])) (hspec₂ 8 (by simp [jqBundle]))
    have hsum : jqJCapped st₁ - jqJCapped st₂ ≤ 9 * eps := by
      simp only [jqJCapped]
      grind
    exfalso
    grind
#print axioms red3_capped_ranking_gap_proved

/-- R16b (CONFIRMATION, proved by red): blue's `cs_cap_eq_iff` —
    the one-sided cap is the identity exactly up to 1. Blue's proof
    breaks on unknown `by_contra`; the statement stands. -/
theorem red3_cap_eq_iff_proved (x : Rat) : jqCap x = x ↔ x ≤ 1 := by
  constructor
  · intro h
    by_cases h1 : 1 ≤ x
    · rw [jqCap_one h1] at h
      rw [← h]
      exact Rat.le_refl
    · exact by grind
  · intro h
    exact jqCap_id h
#print axioms red3_cap_eq_iff_proved

/-- Helper: capped joint of a model whose every capped perf is one constant. -/
theorem jqJCapped_of_const_cap (st : JqState) (d : Rat)
    (h : ∀ i, jqCap (jqPerf st i) = d) : jqJCapped st = 9 * d := by
  simp only [jqJCapped]
  rw [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8]
  grind
#print axioms jqJCapped_of_const_cap

/-- R16c (CONFIRMATION, proved by red): blue's
    `cs_capped_ties_arbitrary_gap`, spec-0 form — for every N ≥ 0,
    two models inside the conditional premises (unit loads, specs
    in [0, ε]) have identical capped joint scores and differ in L
    by exactly N. Behind one capped score the hidden L-gap is
    unbounded. Blue's proof breaks on unknown `le_refl`; the
    statement stands. (Red's R15a is the spec-10 form of the same
    attack.) -/
theorem red3_capped_ties_arbitrary_gap_proved (N : Rat) (hN : 0 ≤ N)
    (eps : Rat) (hε : 0 ≤ eps) :
    ∃ st₁ st₂ : JqState,
      (∀ i ∈ jqBundle, st₁.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps) ∧
      (∀ i ∈ jqBundle, st₂.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps) ∧
      jqJCapped st₁ = jqJCapped st₂ ∧ st₂.L - st₁.L = N := by
  refine ⟨⟨1, fun _ => 0, fun _ => 1⟩, ⟨1 + N, fun _ => 0, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, hε⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, hε⟩
  · have h1 : jqJCapped ⟨1, fun _ => 0, fun _ => 1⟩ = 9 * 1 :=
      jqJCapped_of_const_cap _ 1 (fun i => by
        have hp : jqPerf ⟨1, fun _ => 0, fun _ => 1⟩ i = 1 := by
          simp [jqPerf]; grind
        rw [hp]; exact jqCap_one (by grind : (1 : Rat) ≤ 1))
    have h2 : jqJCapped ⟨1 + N, fun _ => 0, fun _ => 1⟩ = 9 * 1 :=
      jqJCapped_of_const_cap _ 1 (fun i => by
        have hge : 1 ≤ jqPerf ⟨1 + N, fun _ => 0, fun _ => 1⟩ i := by
          simp only [jqPerf]; grind
        exact jqCap_one hge)
    rw [h1, h2]
  · show (1 + N) - 1 = N; grind
#print axioms red3_capped_ties_arbitrary_gap_proved

/-- R16d (CONFIRMATION, proved by red): blue's
    `cs_capped_resolution_tight` — the 9ε capped threshold is
    exactly tight. For every gap 9u with 0 ≤ u < ε and u < 1 there
    are two models, both with unit loads and specs in [0, ε], whose
    capped joint scores differ by exactly 9u while the ranking
    reverses. Two cases: ε ≤ 1 (the construction lives below the
    cap) and ε > 1 (the higher model sits at the cap). Blue's proof
    breaks on unknown `le_refl`; the statement stands. -/
theorem red3_capped_resolution_tight_proved (eps u : Rat)
    (hu0 : 0 ≤ u) (hu : u < eps) (hu1 : u < 1) :
    ∃ st₁ st₂ : JqState,
      (∀ i ∈ jqBundle, st₁.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps) ∧
      (∀ i ∈ jqBundle, st₂.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps) ∧
      jqJCapped st₁ = jqJCapped st₂ + 9 * u ∧ st₁.L < st₂.L := by
  have hε0 : 0 ≤ eps := by grind
  by_cases hε1 : eps ≤ 1
  · refine ⟨⟨0, fun _ => eps, fun _ => 1⟩, ⟨eps - u, fun _ => 0, fun _ => 1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; rfl
    · intro i _; exact ⟨hε0, by grind⟩
    · intro i _; rfl
    · intro i _; exact ⟨by grind, hε0⟩
    · have hJ1 : jqJCapped ⟨0, fun _ => eps, fun _ => 1⟩ = 9 * eps :=
        jqJCapped_of_const_cap _ eps (fun i => by
          have hp : jqPerf ⟨0, fun _ => eps, fun _ => 1⟩ i = eps := by
            simp [jqPerf]; grind
          rw [hp]; exact jqCap_id hε1)
      have hJ2 : jqJCapped ⟨eps - u, fun _ => 0, fun _ => 1⟩ = 9 * (eps - u) :=
        jqJCapped_of_const_cap _ (eps - u) (fun i => by
          have hp : jqPerf ⟨eps - u, fun _ => 0, fun _ => 1⟩ i = eps - u := by
            simp [jqPerf]; grind
          rw [hp]; exact jqCap_id (by grind : eps - u ≤ 1))
      rw [hJ1, hJ2]
      grind
    · show (0 : Rat) < eps - u; grind
  · refine ⟨⟨0, fun _ => eps, fun _ => 1⟩, ⟨1 - u, fun _ => 0, fun _ => 1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; rfl
    · intro i _; exact ⟨hε0, by grind⟩
    · intro i _; rfl
    · intro i _; exact ⟨by grind, hε0⟩
    · have hJ1 : jqJCapped ⟨0, fun _ => eps, fun _ => 1⟩ = 9 * 1 :=
        jqJCapped_of_const_cap _ 1 (fun i => by
          have hge : 1 ≤ jqPerf ⟨0, fun _ => eps, fun _ => 1⟩ i := by
            simp only [jqPerf]; grind
          exact jqCap_one hge)
      have hJ2 : jqJCapped ⟨1 - u, fun _ => 0, fun _ => 1⟩ = 9 * (1 - u) :=
        jqJCapped_of_const_cap _ (1 - u) (fun i => by
          have hp : jqPerf ⟨1 - u, fun _ => 0, fun _ => 1⟩ i = 1 - u := by
            simp [jqPerf]; grind
          rw [hp]; exact jqCap_id (by grind : 1 - u ≤ 1))
      have hdiff : (9 : Rat) * 1 = 9 * (1 - u) + 9 * u := by grind
      rw [hJ1, hJ2, hdiff]
    · show (0 : Rat) < 1 - u; grind
#print axioms red3_capped_resolution_tight_proved

/-- R16e (CONFIRMATION, proved by red): blue's
    `cs_capped_reversal_in_spec_bound` — for every ε in (0, 1]
    there are two models with unit loads and specs in [0, ε] whose
    capped joint strictly reverses L (higher capped scorer has
    lower L). The [0, ε] + unit-load premises alone do not save the
    capped ranking; the gap must exceed 9ε (R16a), and here it is
    9ε/2. Blue's proof breaks on unknown `le_of_lt`/`le_refl`; the
    statement stands. -/
theorem red3_capped_reversal_in_spec_bound_proved (eps : Rat)
    (hε : 0 < eps) (hε1 : eps ≤ 1) :
    ∃ st₁ st₂ : JqState,
      (∀ i ∈ jqBundle, st₁.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ eps) ∧
      (∀ i ∈ jqBundle, st₂.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ eps) ∧
      jqJCapped st₂ < jqJCapped st₁ ∧ st₁.L < st₂.L := by
  have hε0 : 0 ≤ eps := by grind
  refine ⟨⟨0, fun _ => eps, fun _ => 1⟩, ⟨eps / 2, fun _ => 0, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨hε0, by grind⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, hε0⟩
  · have hJ1 : jqJCapped ⟨0, fun _ => eps, fun _ => 1⟩ = 9 * eps :=
      jqJCapped_of_const_cap _ eps (fun i => by
        have hp : jqPerf ⟨0, fun _ => eps, fun _ => 1⟩ i = eps := by
          simp [jqPerf]; grind
        rw [hp]; exact jqCap_id hε1)
    have hJ2 : jqJCapped ⟨eps / 2, fun _ => 0, fun _ => 1⟩ = 9 * (eps / 2) :=
      jqJCapped_of_const_cap _ (eps / 2) (fun i => by
        have hp : jqPerf ⟨eps / 2, fun _ => 0, fun _ => 1⟩ i = eps / 2 := by
          simp [jqPerf]; grind
        rw [hp]; exact jqCap_id (by grind : eps / 2 ≤ 1))
    rw [hJ1, hJ2]
    grind
  · show (0 : Rat) < eps / 2; grind
#print axioms red3_capped_reversal_in_spec_bound_proved

/-- R16f (CONFIRMATION, proved by red): blue's
    `cs_capped_avg_range` — the capped average (capped joint / 9)
    lives in [0, 1] when performances are non-negative. Blue's
    proof breaks because `grind` cannot do Rat-division bounds
    (`constructor <;> grind` on `J/9` goals); the fix is to rewrite
    the division as multiplication by the inverse (`x / 9` is
    definitionally `x * 9⁻¹`) and use `Rat.mul_nonneg` /
    `Rat.mul_le_mul_of_nonneg_right`. -/
theorem red3_capped_avg_range_proved (st : JqState)
    (h : ∀ i ∈ jqBundle, 0 ≤ jqPerf st i) :
    0 ≤ jqJCapped st / 9 ∧ jqJCapped st / 9 ≤ 1 := by
  have hS0 : 0 ≤ jqJCapped st := by
    simp only [jqJCapped]
    have e0 := jqCap_nonneg_of_nonneg (h 0 (by simp [jqBundle]))
    have e1 := jqCap_nonneg_of_nonneg (h 1 (by simp [jqBundle]))
    have e2 := jqCap_nonneg_of_nonneg (h 2 (by simp [jqBundle]))
    have e3 := jqCap_nonneg_of_nonneg (h 3 (by simp [jqBundle]))
    have e4 := jqCap_nonneg_of_nonneg (h 4 (by simp [jqBundle]))
    have e5 := jqCap_nonneg_of_nonneg (h 5 (by simp [jqBundle]))
    have e6 := jqCap_nonneg_of_nonneg (h 6 (by simp [jqBundle]))
    have e7 := jqCap_nonneg_of_nonneg (h 7 (by simp [jqBundle]))
    have e8 := jqCap_nonneg_of_nonneg (h 8 (by simp [jqBundle]))
    grind
  have hS9 : jqJCapped st ≤ 9 := by
    simp only [jqJCapped]
    have e0 := jqCap_le_one (jqPerf st 0)
    have e1 := jqCap_le_one (jqPerf st 1)
    have e2 := jqCap_le_one (jqPerf st 2)
    have e3 := jqCap_le_one (jqPerf st 3)
    have e4 := jqCap_le_one (jqPerf st 4)
    have e5 := jqCap_le_one (jqPerf st 5)
    have e6 := jqCap_le_one (jqPerf st 6)
    have e7 := jqCap_le_one (jqPerf st 7)
    have e8 := jqCap_le_one (jqPerf st 8)
    grind
  have hdiv : jqJCapped st / 9 = jqJCapped st * (9 : Rat)⁻¹ := by grind
  constructor
  · rw [hdiv]
    exact Rat.mul_nonneg hS0 (by grind : (0 : Rat) ≤ (9 : Rat)⁻¹)
  · rw [hdiv]
    calc jqJCapped st * (9 : Rat)⁻¹ ≤ 9 * (9 : Rat)⁻¹ :=
          Rat.mul_le_mul_of_nonneg_right hS9 (by grind : (0 : Rat) ≤ (9 : Rat)⁻¹)
      _ = 1 := by grind
#print axioms red3_capped_avg_range_proved

/-! ## §R17. The SHORTCUT AUDIT and the revised conditional (Round 3,
    manager-directed target).

    Blue's `lean/AuditConditional.lean` did NOT exist when this
    round's §R17 was written (checked ~04:03 EET), so red
    formalised the audit itself — from the manager's description
    (greedy-local baseline + memorised-pattern/template baseline per
    task; shortcut gain = best baseline score; shortcut-removed
    variants with shuffled labels) — and attacks THAT in §R17. Blue's
    file LANDED mid-round (2026-12-09 02:11 UTC = 04:11 EET, 34,158
    bytes, SHA-256 `967f287e…`); §R18 below attacks it directly,
    using blue's own definitions verbatim. The interpretation
    choices for §R17 are recorded in `research/loop-log.md`
    (red's entry, this round).

    THE FORMALISATION (Bool task model of §§R1/R4/R7, reused verbatim):
    * A task is a rule set + grid size; a solver is a function
      `Nat → List BqRule → BqDrawing`; its score on a task is 1 if
      it satisfies the rules, else 0; its family score is the number
      of tasks solved (all in Rat).
    * L(σ) := the solver's score on the HELD-OUT family (general
      ability, measured where it cannot have memorised); spec(σ) :=
      issued-family score − held-out score (shortcut advantage on
      the issued tasks). This is the G1/G2 shared-factor
      formalisation, made concrete.
    * The audit's baselines are the audit's own: greedy-local =
      transcription (`bqSolveN`, copy Has/NotHas) and first-K filler
      (`bqFirstK`), template = fixed memorised instances
      (`aqMemBase`, §R7's mem); audit gain = the BEST baseline's
      family score (max). Freshness = the task is not in the
      memorised instance set.
    * The revised conditional's hidden bridge premise is:
      auditGain(F) ≤ ε ⟹ spec ≤ ε. Every attack below is aimed at
      that bridge, at the baselines, or at freshness.

    RESULTS (all compiled, 0 `sorryAx`):
    * R17a: the audit MISSES a shortcut. On task T₀ (CountEq 1 +
      NotHas 0, n = 3) every audit baseline scores 0 — transcription
      ignores the count, first-K violates NotHas 0, the memorised
      template has no match — while `bqLastK` (fill the LAST k
      cells: a pure procedure, no L) scores 1. Audit gain 0,
      shortcut advantage 1. The baseline set is incomplete by
      construction: any fixed finite baseline set misses the
      procedures outside it.
    * R17b: audit gain 0, UNBOUNDED L-gap. For EVERY K: on the
      issued family (K copies of the fresh task T₀ — fresh because
      T₀ is not in the memorised set) the audit gain is 0, the
      L = 0 solver (LastK) and the L = K solver (brute force) have
      EQUAL issued scores (K each), but their L differs by exactly
      K. "Fresh + audit gain ≤ 0 ⟹ pins L" is REFUTED in this
      model: behind one joint score and a zero audit, the hidden
      L-gap is any natural number.
    * R17c: freshness-of-instance ≠ freshness-of-schema. The fresh
      task T_new (CountEq 1 + NotHas 1) is NOT in the memorised
      instance set, and the instance-template baseline FAILS it —
      yet the schema solver (`bqSchema`: first allowed cell — one
      rule covering the whole CountEq-1 + one-NotHas family) solves
      it, and solves T₀ and T₁ too. Memorising the schema defeats
      instance freshness: the task is fresh, the family is not.
    * R17d: a baseline LOADS on L. The schema baseline's held-out
      score EQUALS the brute-force (general) solver's held-out score
      on both families (K each), and is positive. The audit's
      premise "a baseline's score does not load on L" — formalised
      as: the baseline scores 0 on fresh tasks — is FALSE: the
      baseline scores exactly what the general solver scores, so
      subtracting the baseline subtracts signal, not just shortcut.
    * R17f: the audit measures the TASK, not the method. The same
      general solver (brute force) scores 1 on the easy task
      (CountEq 1 alone) and 1 on T₀, yet the audit gain is 1 on the
      easy task and 0 on T₀. Same solver, same method, same score —
      different audit. Audit gain is a property of how gameable the
      task is, not of how the model solved it; a high audit gain
      does not show the model cheated, and a zero gain does not
      show it did not.
    * R17g: shuffling removes the positional shortcut, not the
      schema. Swapping cells 0 ↔ 2 turns T₀ into T₁; LastK fails
      the shuffled variant, but the schema solver still solves it.
      Shortcut-removal by shuffling is baseline-relative: it removes
      the shortcut it was designed for and leaves the schema
      shortcut standing.

    CORRECTION TO §R16's RECORD (blue repaired CappedScores):
    §R16 states blue's `CappedScores.lean` v1 failed the gate
    (exit 1, 19/54 on `sorryAx`) and "did not change after landing".
    Blue REPAIRED the file during this round (v2, 2026-12-09 01:59
    UTC, 48,717 bytes, SHA-256 `f78b2fb7…`): red re-compiled v2 —
    **exit 0, 0 errors, 0 `sorryAx`, 54 theorems** (output
    `research/proof-red/compile-capped-blue-r3v2.txt`). The 19
    statements are UNCHANGED (spot-checked: headline ranking-gap,
    cap-iff, resolution-tight and all 19 previously-broken theorem
    statements identical); only the proofs were fixed. Red's R16a–f
    are now INDEPENDENT CONFIRMATIONS of blue's compiled theorems,
    not repairs of a broken file. Red could not break any of
    CappedScores v2's 54 theorems; the capped-scores target is
    CLOSED on the blue side as delivered, and the remaining open
    item is the test-total cap (R15h/R15i), which blue still does
    not formalise.
-/

/-- The MISSED shortcut: fill the LAST k cells for CountEq k.
    A pure procedure — a fixed closed function, no L involved. -/
def bqLastK : Nat → List BqRule → BqDrawing
  | n, [] => List.replicate n false
  | n, .CountEq k :: _ => (List.replicate (n - k) false) ++ (List.replicate k true)
  | n, _ :: rs => bqLastK n rs

/-- Brute force: first enumerated solution (the general solver —
    genuine search, solves every satisfiable task). -/
def bqBrute (n : Nat) (rs : List BqRule) : BqDrawing :=
  match bqSolutions rs n with
  | [] => List.replicate n false
  | d :: _ => d

/-- First cell not forbidden by a NotHas rule (the schema rule). -/
def aqFirstAllowed (rs : List BqRule) (n : Nat) : Nat :=
  match (List.range n).find? (fun i => !rs.any (fun r => match r with | .NotHas j => j == i | _ => false)) with
  | some i => i
  | none => 0

/-- The SCHEMA solver: put the single true cell at the first allowed
    cell. One fixed rule covering the whole CountEq-1 + one-NotHas
    family — schema knowledge, not instance memory. -/
def bqSchema (n : Nat) (rs : List BqRule) : BqDrawing :=
  (List.range n).map (fun i => i == aqFirstAllowed rs n)

/-- A task: rule set + grid size. -/
abbrev AqTask := List BqRule × Nat

/-- Score of a solver on a task: 1 if it satisfies the rules, else 0. -/
def aqScore (s : Nat → List BqRule → BqDrawing) (t : AqTask) : Rat :=
  if bqSatisfiesB t.1 (s t.2 t.1) = true then 1 else 0

/-- Score of a solver on a family: number of tasks solved. -/
def aqFamScore (s : Nat → List BqRule → BqDrawing) (fam : List AqTask) : Rat :=
  (fam.map (aqScore s)).sum

/-- The memorised instance set for the template baseline (§R7's mem). -/
def aqMem0 : List (List BqRule × BqDrawing) :=
  [([.CountEq 1], [true, false, false])]

/-- The template baseline as a solver (fixed memorised instances). -/
def aqMemBase : Nat → List BqRule → BqDrawing := fun _ rs => bqMemSolve aqMem0 rs

/-- The audit gain on a family: the best baseline's family score. -/
def aqAuditGain (fam : List AqTask) : Rat :=
  max (aqFamScore bqSolveN fam)
    (max (aqFamScore bqFirstK fam) (aqFamScore aqMemBase fam))

/-- Issued task T₀: CountEq 1 + NotHas 0, n = 3. Fresh: not in any mem. -/
def aqT0 : AqTask := ([.CountEq 1, .NotHas 0], 3)

/-- Held-out task T₁: CountEq 1 + NotHas 2, n = 3. -/
def aqT1 : AqTask := ([.CountEq 1, .NotHas 2], 3)

/-- Fresh task T_new: CountEq 1 + NotHas 1, n = 3. -/
def aqTnew : AqTask := ([.CountEq 1, .NotHas 1], 3)

/-- Memorised instances (rule sets only). -/
def aqMemInst : List (List BqRule) :=
  [[.CountEq 1, .NotHas 0], [.CountEq 1, .NotHas 2]]

/-- Template baseline with the two memorised instances' answers. -/
def aqMem1 : List (List BqRule × BqDrawing) :=
  [([.CountEq 1, .NotHas 0], [false, false, true]),
   ([.CountEq 1, .NotHas 2], [true, false, false])]

/-- The instance-template baseline as a solver. -/
def aqMemBase1 : Nat → List BqRule → BqDrawing := fun _ rs => bqMemSolve aqMem1 rs

/-- Family score over K copies of one task. -/
theorem aqFamScore_replicate (s : Nat → List BqRule → BqDrawing)
    (t : AqTask) (K : Nat) :
    aqFamScore s (List.replicate K t) = (K : Rat) * aqScore s t := by
  induction K with
  | zero => simp [aqFamScore]
  | succ K ih =>
    have h1 : aqFamScore s (List.replicate (K + 1) t) =
        aqScore s t + aqFamScore s (List.replicate K t) := by
      simp [aqFamScore, List.replicate_succ]
    rw [h1, ih]
    have hcast : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := by simp
    rw [hcast]
    grind
#print axioms aqFamScore_replicate

/-- R17a: the audit MISSES a shortcut. On T₀ every audit baseline
    scores 0 — transcription ignores the count, first-K violates
    NotHas 0, the memorised template has no match — while LastK
    (fill the last k cells) scores 1. The baseline set is
    incomplete by construction: any fixed finite baseline set
    misses the procedures outside it. -/
theorem red3_audit_misses_shortcut :
    aqScore bqSolveN aqT0 = 0 ∧ aqScore bqFirstK aqT0 = 0 ∧
    aqScore aqMemBase aqT0 = 0 ∧ aqScore bqLastK aqT0 = 1 := by
  exact ⟨by decide, by decide, by decide, by decide⟩
#print axioms red3_audit_misses_shortcut

/-- R17a′: the audit-gain form — audit gain 0 on [T₀], shortcut
    advantage 1. The bridge premise "audit gain ≤ ε ⟹ spec ≤ ε"
    fails at ε = 0 on a single task. -/
theorem red3_audit_gain_zero_shortcut_one :
    aqAuditGain [aqT0] = 0 ∧ aqScore bqLastK aqT0 = 1 := by
  have v1 : aqScore bqSolveN aqT0 = 0 := by decide
  have v2 : aqScore bqFirstK aqT0 = 0 := by decide
  have v3 : aqScore aqMemBase aqT0 = 0 := by decide
  have e1 : aqFamScore bqSolveN [aqT0] = 0 := by simp [aqFamScore, v1] <;> grind
  have e2 : aqFamScore bqFirstK [aqT0] = 0 := by simp [aqFamScore, v2] <;> grind
  have e3 : aqFamScore aqMemBase [aqT0] = 0 := by simp [aqFamScore, v3] <;> grind
  refine ⟨?_, by decide⟩
  show max (aqFamScore bqSolveN [aqT0])
      (max (aqFamScore bqFirstK [aqT0]) (aqFamScore aqMemBase [aqT0])) = 0
  rw [e1, e2, e3] <;> grind
#print axioms red3_audit_gain_zero_shortcut_one

/-- R17b: audit gain 0, UNBOUNDED L-gap. For EVERY K: on the issued
    family (K copies of the fresh task T₀) the audit gain is 0, the
    L = 0 solver (LastK: held-out score 0) and the L = K solver
    (brute force: held-out score K) have EQUAL issued scores (K
    each), but their L differs by exactly K. With L(σ) := held-out
    score and spec(σ) := issued − held-out, the L = 0 solver has
    spec K behind audit gain 0. "Fresh + audit gain ≤ 0 ⟹ pins L"
    is REFUTED in this model: behind one joint score and a zero
    audit, the hidden L-gap is any natural number. -/
theorem red3_audit_gain_zero_unbounded_Lgap (K : Nat) :
    aqAuditGain (List.replicate K aqT0) = 0 ∧
    aqFamScore bqLastK (List.replicate K aqT0) = (K : Rat) ∧
    aqFamScore bqBrute (List.replicate K aqT0) = (K : Rat) ∧
    aqFamScore bqLastK (List.replicate K aqT1) = 0 ∧
    aqFamScore bqBrute (List.replicate K aqT1) = (K : Rat) ∧
    aqFamScore bqBrute (List.replicate K aqT1) -
      aqFamScore bqLastK (List.replicate K aqT1) = (K : Rat) := by
  have vLast0 : aqScore bqLastK aqT0 = 1 := by decide
  have vLast1 : aqScore bqLastK aqT1 = 0 := by decide
  have vBrute0 : aqScore bqBrute aqT0 = 1 := by decide
  have vBrute1 : aqScore bqBrute aqT1 = 1 := by decide
  have vSol0 : aqScore bqSolveN aqT0 = 0 := by decide
  have vFirst0 : aqScore bqFirstK aqT0 = 0 := by decide
  have vMem0 : aqScore aqMemBase aqT0 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : aqFamScore bqSolveN (List.replicate K aqT0) = 0 := by
      rw [aqFamScore_replicate, vSol0]; grind
    have e2 : aqFamScore bqFirstK (List.replicate K aqT0) = 0 := by
      rw [aqFamScore_replicate, vFirst0]; grind
    have e3 : aqFamScore aqMemBase (List.replicate K aqT0) = 0 := by
      rw [aqFamScore_replicate, vMem0]; grind
    show max (aqFamScore bqSolveN (List.replicate K aqT0))
        (max (aqFamScore bqFirstK (List.replicate K aqT0))
          (aqFamScore aqMemBase (List.replicate K aqT0))) = 0
    rw [e1, e2, e3] <;> grind
  · rw [aqFamScore_replicate, vLast0]; grind
  · rw [aqFamScore_replicate, vBrute0]; grind
  · rw [aqFamScore_replicate, vLast1]; grind
  · rw [aqFamScore_replicate, vBrute1]; grind
  · rw [aqFamScore_replicate, vBrute1, aqFamScore_replicate, vLast1]; grind
#print axioms red3_audit_gain_zero_unbounded_Lgap

/-- R17c: freshness-of-instance ≠ freshness-of-schema. The fresh
    task T_new (CountEq 1 + NotHas 1) is NOT in the memorised
    instance set, and the instance-template baseline FAILS it — yet
    the schema solver (first allowed cell: one rule covering the
    whole CountEq-1 + one-NotHas family) solves it, and solves T₀
    and T₁ too. Memorising the schema defeats instance freshness:
    the task is fresh, the family is not. -/
theorem red3_fresh_instance_schema_solves :
    aqTnew.1 ∉ aqMemInst ∧
    aqScore aqMemBase1 aqTnew = 0 ∧
    aqScore bqSchema aqTnew = 1 ∧
    aqScore bqSchema aqT0 = 1 ∧
    aqScore bqSchema aqT1 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
#print axioms red3_fresh_instance_schema_solves

/-- R17d: a baseline LOADS on L. The schema baseline's held-out
    score EQUALS the brute-force (general) solver's held-out score
    on both families (m+1 each), and is positive. The audit's
    premise "a baseline's score does not load on L" — formalised
    as: the baseline scores 0 on fresh tasks — is FALSE: the
    baseline scores exactly what the general solver scores, so
    subtracting the baseline subtracts signal, not just shortcut. -/
theorem red3_baseline_loads_on_L (m : Nat) :
    aqFamScore bqSchema (List.replicate (m + 1) aqT1) = ((m + 1 : Nat) : Rat) ∧
    aqFamScore bqBrute (List.replicate (m + 1) aqT1) = ((m + 1 : Nat) : Rat) ∧
    aqFamScore bqSchema (List.replicate (m + 1) aqT0) = ((m + 1 : Nat) : Rat) ∧
    aqFamScore bqBrute (List.replicate (m + 1) aqT0) = ((m + 1 : Nat) : Rat) ∧
    0 < aqFamScore bqSchema (List.replicate (m + 1) aqT1) := by
  have vSch0 : aqScore bqSchema aqT0 = 1 := by decide
  have vSch1 : aqScore bqSchema aqT1 = 1 := by decide
  have vBr0 : aqScore bqBrute aqT0 = 1 := by decide
  have vBr1 : aqScore bqBrute aqT1 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [aqFamScore_replicate, vSch1]; grind
  · rw [aqFamScore_replicate, vBr1]; grind
  · rw [aqFamScore_replicate, vSch0]; grind
  · rw [aqFamScore_replicate, vBr0]; grind
  · rw [aqFamScore_replicate, vSch1]
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp
    rw [hcast]; grind
#print axioms red3_baseline_loads_on_L

/-- R17f: the audit measures the TASK, not the method. The same
    general solver (brute force) scores 1 on the easy task (CountEq
    1 alone) and 1 on T₀, yet the audit gain is 1 on the easy task
    and 0 on T₀. Same solver, same method, same score — different
    audit. Audit gain is a property of how gameable the task is,
    not of how the model solved it; a high audit gain does not show
    the model cheated, and a zero gain does not show it did not. -/
theorem red3_audit_measures_task_not_method :
    aqAuditGain [([.CountEq 1], 3)] = 1 ∧ aqAuditGain [aqT0] = 0 ∧
    aqScore bqBrute ([.CountEq 1], 3) = aqScore bqBrute aqT0 := by
  have v1 : aqScore bqSolveN ([.CountEq 1], 3) = 0 := by decide
  have v2 : aqScore bqFirstK ([.CountEq 1], 3) = 1 := by decide
  have v3 : aqScore aqMemBase ([.CountEq 1], 3) = 1 := by decide
  have w1 : aqScore bqSolveN aqT0 = 0 := by decide
  have w2 : aqScore bqFirstK aqT0 = 0 := by decide
  have w3 : aqScore aqMemBase aqT0 = 0 := by decide
  refine ⟨?_, ?_, by decide⟩
  · have e1 : aqFamScore bqSolveN [([.CountEq 1], 3)] = 0 := by
      simp [aqFamScore, v1] <;> grind
    have e2 : aqFamScore bqFirstK [([.CountEq 1], 3)] = 1 := by
      simp [aqFamScore, v2] <;> grind
    have e3 : aqFamScore aqMemBase [([.CountEq 1], 3)] = 1 := by
      simp [aqFamScore, v3] <;> grind
    show max (aqFamScore bqSolveN [([.CountEq 1], 3)])
        (max (aqFamScore bqFirstK [([.CountEq 1], 3)])
          (aqFamScore aqMemBase [([.CountEq 1], 3)])) = 1
    rw [e1, e2, e3] <;> grind
  · have e1 : aqFamScore bqSolveN [aqT0] = 0 := by simp [aqFamScore, w1] <;> grind
    have e2 : aqFamScore bqFirstK [aqT0] = 0 := by simp [aqFamScore, w2] <;> grind
    have e3 : aqFamScore aqMemBase [aqT0] = 0 := by simp [aqFamScore, w3] <;> grind
    show max (aqFamScore bqSolveN [aqT0])
        (max (aqFamScore bqFirstK [aqT0]) (aqFamScore aqMemBase [aqT0])) = 0
    rw [e1, e2, e3] <;> grind
#print axioms red3_audit_measures_task_not_method

/-- Swap cells 0 and 2 (a label shuffle). -/
def aqSwap02Rule : BqRule → BqRule
  | .Has i => .Has (if i = 0 then 2 else if i = 2 then 0 else i)
  | .NotHas i => .NotHas (if i = 0 then 2 else if i = 2 then 0 else i)
  | .CountEq k => .CountEq k
  | .CountLe k => .CountLe k

/-- A label shuffle: apply the 0↔2 swap to every rule. -/
def aqSwap02 (rs : List BqRule) : List BqRule := rs.map aqSwap02Rule

/-- R17g: shuffling removes the positional shortcut, not the schema.
    Swapping cells 0 ↔ 2 turns T₀ into T₁; LastK fails the shuffled
    variant, but the schema solver still solves it.
    Shortcut-removal by shuffling is baseline-relative: it removes
    the shortcut it was designed for and leaves the schema shortcut
    standing. -/
theorem red3_shuffle_removes_positional_not_schema :
    aqSwap02 aqT0.1 = aqT1.1 ∧
    aqScore bqSchema aqT1 = 1 ∧ aqScore bqLastK aqT1 = 0 := by
  refine ⟨by decide, by decide, by decide⟩
#print axioms red3_shuffle_removes_positional_not_schema

/-! ## §R18. Attacks on blue's `AuditConditional.lean` (landed
    mid-round, 2026-12-09 02:11 UTC, 34,158 bytes, SHA-256
    `967f287e…`).

    Red's independent compile of blue's file (output
    `research/proof-red/compile-audit-blue-r3.txt`): **exit 0, 0
    errors, 0 `sorryAx`, 33 theorems** (31 "depends on axioms"
    lines; the other two, `ac_fresh_ne` and `ac_fresh_fields`,
    depend on no axioms at all). Blue's file passes
    the gate as delivered; unlike CappedScores v1, there is no
    proof failure to repair. The attack below is therefore on the
    CLAIMS and the MODEL, not on the proofs — and it is sharpest
    exactly where blue is most honest.

    Blue's file is candid: its header concedes that
    audit-completeness (`ac_emp2_audit_complete`) is an empirical
    axiom used by NO theorem, that the greedy baseline's locality
    is NOT proved, and that whether the engine's concrete audit
    satisfies the premises is a verification question. Red's §R18
    turns those concessions into Lean theorems: the concessions
    are LOAD-BEARING, and without them the revised conditional
    fails in blue's own model.

    The model below is blue's own, copied verbatim (definitions
    from §§0–2 of `AuditConditional.lean`; the computation lemmas
    re-proved standalone, proofs mirroring blue's). Red's
    theorems are stated about BLUE's `acAuditGain`, `acFresh`,
    `acJ`, `acBundle` — not about a red re-formalisation — so
    blue cannot answer "that is not our audit".

    RESULTS (all compiled, 0 `sorryAx`):
    * R18a: the audit gain is a FREE PARAMETER. For every G ≥ 0
      there are baselines and a task with gain exactly G. The gain
      is a function of the baselines' spec-vectors only; it takes
      no model argument, so it carries no information about any
      model. It can report any number regardless of the task or
      the model.
    * R18b (FLAGSHIP): the audit output ALONE does not pin L.
      There is a model with unit loads, non-negative specs, a
      FRESH task, and audit gain 0 ≤ ε = 0 — every CHECKABLE
      premise of the revised conditional — for which the pin
      conclusion `J − ε ≤ 9L ≤ J` is FALSE (J = 900, 9L = 0).
      This REFUTES the manager's stated target as a claim about
      audit output — "IF tasks fresh AND audit gain ≤ ε THEN
      joint pins L", with "the audit output IS the premise". Blue's
      theorem `ac_audit_conditional` is NOT refuted: it is true,
      conditional on `hcover` (Fresh → spec-sum ≤ gain). What
      R18b proves is that `hcover` is not supplied by the audit:
      the premise that does the work is an additional assumption
      about the model's unmeasured spec, and the engine cannot
      "enforce" it by running the audit. The revised proof target
      is NOT met by blue's file as stated — the audit output is
      not the premise; the premise is the audit output PLUS an
      uncheckable completeness assumption.
    * R18c: dominance is circular. There is a load-0 strategy
      (spec 100 per capability) whose joint score (900) is far
      above the audit gain (0). Blue's dominance theorems
      (`ac_audit_gain_dominates_greedy/template`) are true, but
      only for strategies ALREADY bounded by the baselines' specs
      — the audit dominates exactly what it measures, nothing
      more. A shortcut outside the baselines is not dominated.
    * R18d: the "greedy-local" baseline may READ THE IDEAL.
      Blue's `gspec` is an arbitrary function of the task — it
      takes the task, including its ideal drawing, as an argument.
      There is a `gspec` that scores a perfect 9 on a FRESH task
      by reading the task's ideal (`if u.ideal = [4,5,6] then 1
      else 0`). Locality is not in the model: nothing in blue's
      file distinguishes a local greedy baseline from an
      ideal-reading one. Blue's soundness theorems
      (`ac_greedy_score_indep_L` etc.) are true but vacuous as a
      soundness claim — they prove a load-0 state does not load
      on L, which is true of ANY load-0 state, including one that
      encodes the ideal.

    WHAT RED COULD NOT BREAK (stated plainly):
    * `ac_audit_conditional` itself: true, conditional on
      `hcover`. Red cannot refute a theorem whose premise is the
      conclusion's content. The attack is on the premise, not
      the implication.
    * `ac_audit_ranking`, `ac_audit_resolution_tight`,
      `ac_shortcut_mimics_high_L`, `ac_flag_low_L`,
      `ac_audit_conditional_spec`: all true as stated; the
      resolution-tightness construction is correct, and the
      necessity theorem is a correct statement that unbounded
      gain breaks the pin (it is the contrapositive direction
      of R18b's point, not a refutation of it).
    * `ac_fresh_ne`, `ac_fresh_fields`: true and trivial. Red's
      freshness-of-schema attack (R17c) has NO HOOK in blue's
      model: blue's `ACTask` has no solving relation (no
      evaluator), so "a schema solves a fresh task" cannot even
      be stated there. The model is too abstract to capture the
      attack — a model-incompleteness finding, not a refutation
      of a blue theorem.
    * Blue's dominance and soundness theorems as stated: true;
      their premises (`hle`, load-0) do the work, and red's
      attacks exhibit the premises failing, not the theorems.
-/

/-- Blue's latent state (copied verbatim from `AuditConditional.lean`). -/
structure ACState where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat

/-- Performance in capability `i` (blue, verbatim). -/
def acPerf (st : ACState) (i : Nat) : Rat := st.load i * st.L + st.spec i

/-- Joint score over a list of capability indices (blue, verbatim). -/
def acScore (st : ACState) (idxs : List Nat) : Rat := (idxs.map (acPerf st)).sum

/-- Total loading / total specific factor of a list (blue, verbatim). -/
def acLoadSum (st : ACState) (idxs : List Nat) : Rat := (idxs.map st.load).sum
def acSpecSum (st : ACState) (idxs : List Nat) : Rat := (idxs.map st.spec).sum

/-- The bundle: all nine capabilities together (blue, verbatim). -/
def acBundle : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The JOINT score (blue, verbatim). -/
def acJ (st : ACState) : Rat := acScore st acBundle

/-- A task: its rule set and its ideal drawing (blue, verbatim). -/
structure ACTask where
  rules : List Nat
  ideal : List Nat

/-- FRESH: the task is not a member of the memorized set (blue, verbatim). -/
def acFresh (t : ACTask) (M : List ACTask) : Prop := t ∉ M

/-- The greedy-local baseline's state (blue, verbatim). -/
def acGreedyState (gspec : ACTask → Nat → Rat) (t : ACTask) : ACState :=
  ⟨0, gspec t, fun _ => 0⟩

/-- The template baseline's state (blue, verbatim). -/
def acTemplateState (tspec : Nat → Rat) : ACState :=
  ⟨0, tspec, fun _ => 0⟩

/-- The greedy baseline's joint score on a task (blue, verbatim). -/
def acGreedyScore (gspec : ACTask → Nat → Rat) (t : ACTask) : Rat :=
  acJ (acGreedyState gspec t)

/-- The template baseline's joint score (blue, verbatim). -/
def acTemplateScore (tspec : Nat → Rat) : Rat :=
  acJ (acTemplateState tspec)

/-- THE AUDIT GAIN (blue, verbatim). -/
def acAuditGain (gspec : ACTask → Nat → Rat) (tspec : Nat → Rat)
    (t : ACTask) : Rat :=
  if acTemplateScore tspec ≤ acGreedyScore gspec t then acGreedyScore gspec t
  else acTemplateScore tspec

/-- Joint decomposition (re-proved standalone; proof mirrors blue's). -/
theorem acScore_decomp (st : ACState) (idxs : List Nat) :
    acScore st idxs = acLoadSum st idxs * st.L + acSpecSum st idxs := by
  induction idxs with
  | nil => simp only [acScore, acLoadSum, acSpecSum, List.map_nil, List.sum_nil]; grind
  | cons i idxs ih =>
    simp only [acScore, acLoadSum, acSpecSum, List.map_cons, List.sum_cons, acPerf] at *
    rw [ih]
    grind
#print axioms acScore_decomp

/-- Total loading is 0 when every loading is 0 (re-proved; mirrors blue's). -/
theorem acLoadSum_eq_zero (st : ACState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, st.load i = 0) :
    acLoadSum st idxs = 0 := by
  induction idxs with
  | nil => simp [acLoadSum]
  | cons i idxs ih =>
    simp only [acLoadSum, List.map_cons, List.sum_cons] at *
    have hi : st.load i = 0 := h i (by simp)
    have hr : ∀ j ∈ idxs, st.load j = 0 := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    rw [hi, ih2]
    grind
#print axioms acLoadSum_eq_zero

/-- Total loading is the length under unit loadings (re-proved; mirrors blue's). -/
theorem acLoadSum_unit (st : ACState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, st.load i = 1) :
    acLoadSum st idxs = (idxs.length : Rat) := by
  induction idxs with
  | nil => simp [acLoadSum]
  | cons i idxs ih =>
    simp only [acLoadSum, List.map_cons, List.sum_cons] at *
    have hi : st.load i = 1 := h i (by simp)
    have hr : ∀ j ∈ idxs, st.load j = 1 := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms acLoadSum_unit

/-- A sum of constant terms is length × the constant (re-proved; mirrors blue's). -/
theorem ac_map_const_sum (f : Nat → Rat) (idxs : List Nat) (c : Rat)
    (h : ∀ i ∈ idxs, f i = c) :
    (idxs.map f).sum = (idxs.length : Rat) * c := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : f i = c := h i (by simp)
    have hr : ∀ j ∈ idxs, f j = c := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rw [hi, ih2]
    grind
#print axioms ac_map_const_sum

/-- Total specific factor of the bundle with constant spec (re-proved; mirrors blue's). -/
theorem acSpecSum_const_state (L c : Rat) (load : Nat → Rat) :
    acSpecSum ⟨L, fun _ => c, load⟩ acBundle = 9 * c := by
  have hh := ac_map_const_sum (fun _ : Nat => c) acBundle c (fun i _ => rfl)
  have hlen : (acBundle.length : Rat) = 9 := by simp [acBundle]
  rw [hlen] at hh
  show (acBundle.map (fun _ => c)).sum = 9 * c
  exact hh
#print axioms acSpecSum_const_state

/-- Joint score of a unit-loaded model with constant spec (re-proved; mirrors blue's). -/
theorem acJ_const_load_one (L c : Rat) :
    acJ ⟨L, fun _ => c, fun _ => 1⟩ = 9 * L + 9 * c := by
  have hd := acScore_decomp ⟨L, fun _ => c, fun _ => 1⟩ acBundle
  have hW := acLoadSum_unit ⟨L, fun _ => c, fun _ => 1⟩ acBundle (fun i _ => rfl)
  have hS := acSpecSum_const_state L c (fun _ => 1)
  have hlen : (acBundle.length : Rat) = 9 := by simp [acBundle]
  rw [hlen] at hW
  show acScore ⟨L, fun _ => c, fun _ => 1⟩ acBundle = 9 * L + 9 * c
  rw [hd, hW, hS]
#print axioms acJ_const_load_one

/-- Joint score of a shortcut (load-0) state with constant spec (re-proved; mirrors blue's). -/
theorem acJ_const_load_zero (L c : Rat) :
    acJ ⟨L, fun _ => c, fun _ => 0⟩ = 9 * c := by
  have hd := acScore_decomp ⟨L, fun _ => c, fun _ => 0⟩ acBundle
  have hW := acLoadSum_eq_zero ⟨L, fun _ => c, fun _ => 0⟩ acBundle (fun i _ => rfl)
  have hS := acSpecSum_const_state L c (fun _ => 0)
  show acScore ⟨L, fun _ => c, fun _ => 0⟩ acBundle = 9 * c
  rw [hd, hW, hS]
  grind
#print axioms acJ_const_load_zero

/-- Shared helper: the zero-baseline audit gain is 0. -/
theorem acAuditGain_zero_zero :
    acAuditGain (fun _ _ => (0 : Rat)) (fun _ => 0) ⟨[], []⟩ = 0 := by
  have hgr : acGreedyScore (fun _ _ => (0 : Rat)) ⟨[], []⟩ = 0 := by
    show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
    rw [acJ_const_load_zero]; grind
  have htp : acTemplateScore (fun _ => (0 : Rat)) = 0 := by
    show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
    rw [acJ_const_load_zero]; grind
  unfold acAuditGain; rw [hgr, htp]; split <;> grind
#print axioms acAuditGain_zero_zero

/-- R18a: the audit gain is a FREE PARAMETER. For every G ≥ 0
    there are baselines and a task with gain exactly G. The gain
    is a function of the baselines' spec-vectors only; it takes no
    model argument, so it carries no information about any model. -/
theorem red3_audit_gain_is_free_parameter (G : Rat) (hG : 0 ≤ G) :
    ∃ gspec : ACTask → Nat → Rat, ∃ tspec : Nat → Rat, ∃ t : ACTask,
      acAuditGain gspec tspec t = G := by
  refine ⟨fun _ _ => G / 9, fun _ => 0, ⟨[], []⟩, ?_⟩
  have hg : acGreedyScore (fun _ _ => G / 9) ⟨[], []⟩ = G := by
    show acJ ⟨0, fun _ => G / 9, fun _ => 0⟩ = G
    rw [acJ_const_load_zero]
    grind
  have ht : acTemplateScore (fun _ => 0) = 0 := by
    show acJ ⟨0, fun _ => 0, fun _ => 0⟩ = 0
    rw [acJ_const_load_zero]
    grind
  unfold acAuditGain
  rw [hg, ht]
  split <;> grind
#print axioms red3_audit_gain_is_free_parameter

/-- R18b (FLAGSHIP): the audit output ALONE does not pin L. A model
    with unit loads, non-negative specs, a FRESH task, and audit
    gain 0 ≤ ε = 0 — every CHECKABLE premise of the revised
    conditional — has J = 900 while 9L = 0, so the pin conclusion
    `J − ε ≤ 9L ≤ J` is FALSE. This REFUTES the manager's stated
    target as a claim about audit output ("the audit output IS the
    premise"). Blue's theorem `ac_audit_conditional` is NOT refuted:
    it is true, conditional on `hcover` (Fresh → spec-sum ≤ gain).
    What this proves is that `hcover` is not supplied by the audit:
    the premise that does the work is an additional assumption about
    the model's unmeasured spec, and the engine cannot "enforce" it
    by running the audit. -/
theorem red3_audit_output_does_not_pin_L :
    ∃ st : ACState, ∃ gspec : ACTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ t : ACTask, ∃ M : List ACTask, ∃ ε : Rat,
    (∀ i ∈ acBundle, st.load i = 1) ∧
    acFresh t M ∧
    acAuditGain gspec tspec t ≤ ε ∧
    (∀ i ∈ acBundle, 0 ≤ st.spec i) ∧
    ¬ (acJ st - ε ≤ 9 * st.L ∧ 9 * st.L ≤ acJ st) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, fun _ _ => 0, fun _ => 0,
    ⟨[], []⟩, [], 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · simp [acFresh]
  · rw [acAuditGain_zero_zero] <;> grind
  · intro i _; grind
  · intro h
    obtain ⟨h1, _⟩ := h
    have hJ : acJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
      rw [acJ_const_load_one]; grind
    rw [hJ] at h1
    grind
#print axioms red3_audit_output_does_not_pin_L

/-- R18c: dominance is circular. A load-0 strategy (spec 100 per
    capability) scores 900, far above the audit gain (0). Blue's
    dominance theorems are true only for strategies ALREADY bounded
    by the baselines' specs — the audit dominates exactly what it
    measures, nothing more. -/
theorem red3_audit_dominates_only_what_it_measures :
    ∃ s : ACState, ∃ gspec : ACTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ t : ACTask,
    (∀ i, s.load i = 0) ∧ acAuditGain gspec tspec t < acJ s := by
  refine ⟨⟨0, fun _ => 100, fun _ => 0⟩, fun _ _ => 0, fun _ => 0, ⟨[], []⟩, ?_, ?_⟩
  · intro i; rfl
  · have hJ : acJ ⟨0, fun _ => (100 : Rat), fun _ => 0⟩ = 900 := by
      rw [acJ_const_load_zero]; grind
    rw [acAuditGain_zero_zero, hJ]; grind
#print axioms red3_audit_dominates_only_what_it_measures

/-- R18d: the "greedy-local" baseline may READ THE IDEAL. Blue's
    `gspec` is an arbitrary function of the task — it takes the
    task, including its ideal drawing, as an argument. This `gspec`
    scores a perfect 9 on a FRESH task by reading the task's ideal.
    Locality is not in the model: nothing in blue's file
    distinguishes a local greedy baseline from an ideal-reading
    one. -/
theorem red3_greedy_baseline_may_read_the_ideal :
    ∃ gspec : ACTask → Nat → Rat, ∃ t : ACTask,
      acFresh t [] ∧ t.ideal = [4, 5, 6] ∧ acGreedyScore gspec t = 9 := by
  refine ⟨fun (u : ACTask) (_ : Nat) => if u.ideal = [4, 5, 6] then (1 : Rat) else 0,
    ⟨[1, 2, 3], [4, 5, 6]⟩, ?_, rfl, ?_⟩
  · simp [acFresh]
  · have hspec : (fun (u : ACTask) (_ : Nat) => if u.ideal = [4, 5, 6] then (1 : Rat) else 0)
        ⟨[1, 2, 3], [4, 5, 6]⟩ = fun _ => (1 : Rat) := by
      funext i
      simp
    show acJ ⟨0, (fun (u : ACTask) (_ : Nat) => if u.ideal = [4, 5, 6] then (1 : Rat) else 0)
        ⟨[1, 2, 3], [4, 5, 6]⟩, fun _ => 0⟩ = 9
    rw [hspec, acJ_const_load_zero]
    grind
#print axioms red3_greedy_baseline_may_read_the_ideal



/-! ## §R19. The R18b RESTATEMENT DILEMMA (Round 4, manager-directed
    target 1).

    STATUS (CORRECTED MID-ROUND): blue's Round 4 restatement LANDED
    while §R19–§R23 were being written — `lean/AuditConditional.lean`
    §7 (mtime 2026-12-09 02:52 UTC, 68,092 bytes; red's own compile:
    exit 0, 0 errors, 0 sorryAx, 59 theorems). The paragraph below
    was written when the restatement had NOT landed; it is kept as
    the record of the attack on the restatement SPACE, and the
    restatement ITSELF is now attacked directly in §R24 (R24a–R24i),
    using blue's own §7/§9 definitions copied verbatim. §R19's
    meta-theorems still apply to it — §R24 shows how.
    whatever checkable premise blue supplies next — any premise that
    is a function of checkable observables only — faces the same
    dilemma, proved below as theorems about blue's OWN definitions
    (`acAuditGain`, `acFresh`, `acJ`, `acBundle`, copied verbatim
    in §R18).

    THE DILEMMA, INFORMALLY: the audit gain is computed from the
    baselines alone; the joint score is computed from the model
    alone; freshness is a property of the task alone. Two models
    can agree on ALL THREE observables and differ in L by 100
    (R19a). So any restated conditional whose extra premise P is a
    function of (gain, J) — or of (gain, J, any task observable) —
    or of (gain, J on issued tasks, J on held-out tasks) — is either
    FALSE (R19b/R19d/R19e: P holds at (0, 900) and the pin fails
    on the L = 0 witness) or VACUOUS at exactly the cases it must
    certify (R19c: P fails at (0, 900), so the genuine L = 100
    model, which satisfies every other premise, is not certified
    either). There is no third option: a premise that cannot see
    spec cannot separate the two models, and a premise that CAN see
    spec (like `hcover`, spec-sum ≤ gain) is not checkable — it is
    R18b again.

    RESULTS (all compiled, 0 `sorryAx`):
    * R19a: same observables, different L — L = 0 vs L = 100, same
      J = 900, same audit gain 0, same fresh task, unit loads,
      specs ≥ 0.
    * R19b (META): for ANY predicate P on (gain, J), if the
      restated conditional with premise P held universally, then
      ¬ P 0 900. The pin cannot be restored by any checkable
      premise of this form.
    * R19c: the genuine L = 100 model satisfies every premise of
      the restatement EXCEPT P — so under ¬ P 0 900 it is not
      certified either. False or vacuous; nothing in between.
    * R19d (META): the same dilemma for P on (gain, J_issued,
      J_heldout) — the held-out-score escape is closed: both
      models score 900 on EVERY family (their specs/loads are
      constant), so no premise built from any family of model
      scores can separate them.
    * R19e (META): the same dilemma for P on (gain, J, any task
      observable) — the global-planning-flag escape is closed:
      both models face the SAME task, so any task-derived
      observable agrees.
    * R19f (CONFIRMATION, could not break): the FLAG direction
      stands — if J ≤ g then 9L ≤ g under unit loads + specs ≥ 0.
      Red re-proves blue's `ac_flag_low_L` in red's model. The
      flag is sound; only the PIN is impossible from checkable
      premises. This is the exact step where the attack stops:
      the pin needs spec, the flag does not.

    WHAT RED COULD NOT BREAK (stated plainly):
    * `ac_audit_conditional` itself (true conditional on `hcover`),
      and the flag direction (R19f). The restatement dilemma is
      about what a CHECKABLE premise can do, not about blue's
      implication.
    * No restatement exists to break directly; if blue lands one
      whose premise is NOT a function of (baselines, task, model
      scores) — i.e. a premise that reads the model's spec, or a
      premise about the engine's code rather than its output —
      §R19 does not cover it, and red will attack it on its own
      terms next round.
-/

/-- Helper: the total specific factor of a list is non-negative when
    every specific factor in the list is (re-proved; mirrors blue's
    `acSpecSum_nonneg`). -/
theorem red4_acSpecSum_nonneg (st : ACState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 0 ≤ st.spec i) :
    0 ≤ acSpecSum st idxs := by
  induction idxs with
  | nil => simp [acSpecSum]
  | cons i idxs ih =>
    simp only [acSpecSum, List.map_cons, List.sum_cons] at *
    have hi : 0 ≤ st.spec i := h i (by simp)
    have hr : ∀ j ∈ idxs, 0 ≤ st.spec j := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    grind
#print axioms red4_acSpecSum_nonneg

/-- Helper: joint decomposition under unit loadings (re-proved;
    mirrors blue's `acJ_decomp_unit`). -/
theorem red4_acJ_decomp_unit (st : ACState)
    (hload : ∀ i ∈ acBundle, st.load i = 1) :
    acJ st = 9 * st.L + acSpecSum st acBundle := by
  have hd := acScore_decomp st acBundle
  have hW := acLoadSum_unit st acBundle hload
  have hlen : (acBundle.length : Rat) = 9 := by simp [acBundle]
  rw [hlen] at hW
  show acScore st acBundle = 9 * st.L + acSpecSum st acBundle
  rw [hd, hW]
#print axioms red4_acJ_decomp_unit

/-- R19a: SAME observables, DIFFERENT L. Two models — L = 0 with
    spec 100 per capability, L = 100 with spec 0 — have the same
    joint score 900, the same audit gain 0 (same zero baselines),
    the same fresh task, unit loads, specs ≥ 0. Every observable
    the audit or the score can report agrees; L differs by 100. -/
theorem red4_same_observables_different_L :
    ∃ st₀ st₁ : ACState, ∃ gspec : ACTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ t : ACTask, ∃ M : List ACTask,
    (∀ i ∈ acBundle, st₀.load i = 1) ∧
    (∀ i ∈ acBundle, st₁.load i = 1) ∧
    (∀ i ∈ acBundle, 0 ≤ st₀.spec i) ∧
    (∀ i ∈ acBundle, 0 ≤ st₁.spec i) ∧
    acFresh t M ∧
    acAuditGain gspec tspec t = 0 ∧
    acJ st₀ = acJ st₁ ∧ acJ st₀ = 900 ∧
    st₁.L - st₀.L = 100 := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, ⟨100, fun _ => 0, fun _ => 1⟩,
    fun _ _ => 0, fun _ => 0, ⟨[], []⟩, [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i _; grind
  · intro i _; grind
  · simp [acFresh]
  · exact acAuditGain_zero_zero
  · rw [acJ_const_load_one, acJ_const_load_one]; grind
  · rw [acJ_const_load_one]; grind
  · show (100 : Rat) - 0 = 100; grind
#print axioms red4_same_observables_different_L

/-- R19b (META, the restatement dilemma): for ANY predicate P on
    (audit gain, joint score), if the restated conditional — unit
    loads + specs ≥ 0 + fresh + gain ≤ ε + P(gain, J) ⟹ the pin —
    held universally, then ¬ P 0 900. Proof: apply the restatement
    to the L = 0 witness (gain 0, J 900, ε = 0); P 0 900 would give
    900 ≤ 0. So no checkable premise of this form can restore the
    pin: either P holds at (0, 900) and the restatement is FALSE,
    or P fails there and the restatement is VACUOUS at (0, 900)
    (see R19c). -/
theorem red4_checkable_premise_cannot_hold (P : Rat → Rat → Prop)
    (H : ∀ st : ACState, ∀ gspec : ACTask → Nat → Rat, ∀ tspec : Nat → Rat,
      ∀ t : ACTask, ∀ M : List ACTask, ∀ ε : Rat,
      (∀ i ∈ acBundle, st.load i = 1) →
      (∀ i ∈ acBundle, 0 ≤ st.spec i) →
      acFresh t M →
      acAuditGain gspec tspec t ≤ ε →
      P (acAuditGain gspec tspec t) (acJ st) →
      (acJ st - ε ≤ 9 * st.L ∧ 9 * st.L ≤ acJ st))
    (hP : P 0 900) : False := by
  have h := H ⟨0, fun _ => 100, fun _ => 1⟩ (fun _ _ => 0) (fun _ => 0)
    ⟨[], []⟩ [] 0
    (fun i _ => rfl) (fun i _ => by grind) (by simp [acFresh])
    (by rw [acAuditGain_zero_zero]; grind)
    (by
      have hG : acAuditGain (fun _ _ => (0 : Rat)) (fun _ => 0) ⟨[], []⟩ = 0 :=
        acAuditGain_zero_zero
      have hJ : acJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
        rw [acJ_const_load_one]; grind
      rw [hG, hJ]
      exact hP)
  obtain ⟨h1, _⟩ := h
  have hJ : acJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
    rw [acJ_const_load_one]; grind
  rw [hJ] at h1
  grind
#print axioms red4_checkable_premise_cannot_hold

/-- R19c: the genuine L = 100 model satisfies EVERY premise of the
    restatement EXCEPT P — unit loads, specs ≥ 0, fresh task, gain
    0 ≤ 0 — while P fails on it (its gain and J are 0 and 900, the
    same numbers P already rejects). So under ¬ P 0 900 the
    restatement certifies nothing about the genuine model either:
    the dilemma's vacuous horn, exhibited. -/
theorem red4_genuine_model_all_but_P (P : Rat → Rat → Prop) (hP : ¬ P 0 900) :
    (∀ i ∈ acBundle, (⟨100, fun _ => (0 : Rat), fun _ => 1⟩ : ACState).load i = 1) ∧
    (∀ i ∈ acBundle, 0 ≤ (⟨100, fun _ => (0 : Rat), fun _ => 1⟩ : ACState).spec i) ∧
    acFresh (⟨[], []⟩ : ACTask) [] ∧
    acAuditGain (fun _ _ => (0 : Rat)) (fun _ => 0) ⟨[], []⟩ ≤ 0 ∧
    ¬ P (acAuditGain (fun _ _ => (0 : Rat)) (fun _ => 0) ⟨[], []⟩)
        (acJ ⟨100, fun _ => (0 : Rat), fun _ => 1⟩) := by
  refine ⟨fun i _ => rfl, fun i _ => by grind, by simp [acFresh], ?_, ?_⟩
  · rw [acAuditGain_zero_zero]; grind
  · rw [acAuditGain_zero_zero]
    have hJ : acJ ⟨100, fun _ => (0 : Rat), fun _ => 1⟩ = 900 := by
      rw [acJ_const_load_one]; grind
    rw [hJ]
    exact hP
#print axioms red4_genuine_model_all_but_P

/-- R19d (META): the held-out-score escape is closed. For ANY
    predicate P on (gain, J on the issued task, J on a held-out
    task), if the restated conditional held universally, then
    ¬ P 0 900 900. Both witnesses score 900 on EVERY family — the
    joint score does not take a task argument, and their specs and
    loads are constant — so no premise built from any family of
    model scores can separate them either. -/
theorem red4_checkable_premise_three_obs_cannot_hold (P : Rat → Rat → Rat → Prop)
    (H : ∀ st : ACState, ∀ gspec : ACTask → Nat → Rat, ∀ tspec : Nat → Rat,
      ∀ t : ACTask, ∀ M : List ACTask, ∀ ε : Rat,
      (∀ i ∈ acBundle, st.load i = 1) →
      (∀ i ∈ acBundle, 0 ≤ st.spec i) →
      acFresh t M →
      acAuditGain gspec tspec t ≤ ε →
      P (acAuditGain gspec tspec t) (acJ st) (acJ st) →
      (acJ st - ε ≤ 9 * st.L ∧ 9 * st.L ≤ acJ st))
    (hP : P 0 900 900) : False := by
  have h := H ⟨0, fun _ => 100, fun _ => 1⟩ (fun _ _ => 0) (fun _ => 0)
    ⟨[], []⟩ [] 0
    (fun i _ => rfl) (fun i _ => by grind) (by simp [acFresh])
    (by rw [acAuditGain_zero_zero]; grind)
    (by
      have hG : acAuditGain (fun _ _ => (0 : Rat)) (fun _ => 0) ⟨[], []⟩ = 0 :=
        acAuditGain_zero_zero
      have hJ : acJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
        rw [acJ_const_load_one]; grind
      rw [hG, hJ]
      exact hP)
  obtain ⟨h1, _⟩ := h
  have hJ : acJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
    rw [acJ_const_load_one]; grind
  rw [hJ] at h1
  grind
#print axioms red4_checkable_premise_three_obs_cannot_hold

/-- R19e (META): the task-observable escape is closed. For ANY task
    observable `obs` (the global-planning flag, the rule count, the
    task id — any function of the task) and ANY predicate P on
    (gain, J, obs), if the restated conditional held universally,
    then ¬ P 0 900 (obs ⟨[], []⟩). Both models face the SAME task,
    so every task-derived observable agrees on them; adding one to
    the premise cannot separate them. -/
theorem red4_checkable_premise_task_obs_cannot_hold (P : Rat → Rat → Bool → Prop)
    (obs : ACTask → Bool)
    (H : ∀ st : ACState, ∀ gspec : ACTask → Nat → Rat, ∀ tspec : Nat → Rat,
      ∀ t : ACTask, ∀ M : List ACTask, ∀ ε : Rat,
      (∀ i ∈ acBundle, st.load i = 1) →
      (∀ i ∈ acBundle, 0 ≤ st.spec i) →
      acFresh t M →
      acAuditGain gspec tspec t ≤ ε →
      P (acAuditGain gspec tspec t) (acJ st) (obs t) →
      (acJ st - ε ≤ 9 * st.L ∧ 9 * st.L ≤ acJ st))
    (hP : P 0 900 (obs ⟨[], []⟩)) : False := by
  have h := H ⟨0, fun _ => 100, fun _ => 1⟩ (fun _ _ => 0) (fun _ => 0)
    ⟨[], []⟩ [] 0
    (fun i _ => rfl) (fun i _ => by grind) (by simp [acFresh])
    (by rw [acAuditGain_zero_zero]; grind)
    (by
      have hG : acAuditGain (fun _ _ => (0 : Rat)) (fun _ => 0) ⟨[], []⟩ = 0 :=
        acAuditGain_zero_zero
      have hJ : acJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
        rw [acJ_const_load_one]; grind
      rw [hG, hJ]
      exact hP)
  obtain ⟨h1, _⟩ := h
  have hJ : acJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
    rw [acJ_const_load_one]; grind
  rw [hJ] at h1
  grind
#print axioms red4_checkable_premise_task_obs_cannot_hold

/-- R19f (CONFIRMATION, proved by red — could not break): the FLAG
    direction stands. If a unit-loaded model with non-negative
    specs scores at or below g, then 9L ≤ g. This is blue's
    `ac_flag_low_L`, re-proved in red's model. The flag is sound;
    only the PIN is impossible from checkable premises. This is the
    exact step where the attack stops: the pin needs the unmeasured
    spec, the flag does not. -/
theorem red4_flag_direction_proved (st : ACState) (g : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hspec0 : ∀ i ∈ acBundle, 0 ≤ st.spec i)
    (hJ : acJ st ≤ g) :
    9 * st.L ≤ g := by
  have hdec := red4_acJ_decomp_unit st hload
  have hS0 := red4_acSpecSum_nonneg st acBundle hspec0
  grind
#print axioms red4_flag_direction_proved


/-! ## §R20. The LEAN BRIDGE, refuted (Round 4, manager-directed
    target 2; loop-log Round 3 FLAG: "engine gain (rules share,
    [0,1]) ≠ Lean gain (max joint score, [0,9]) — no conversion
    given; the bridge is absent").

    STATUS (CORRECTED MID-ROUND): blue's `lean/Bridge.lean` LANDED
    while §R19–§R23 were being written (mtime 2026-12-09 02:54 UTC,
    26,187 bytes; red's own compile: exit 0, 0 errors, 0 sorryAx,
    34 theorems). It is attacked directly in §R25 (R25a–R25d).
    R20a is NOT contradicted by it — the bridge is not a function
    of engine gain alone; it assumes the identification + hcover
    as premises (§R25). SECOND CORRECTION: R20d is SUPERSEDED by
    the Round 4 engine change — `engine/verify.py` now CAPS the
    economy at 1.0 (`min(1.0, ...)` at lines 687 and 810, mtime
    02:47 UTC). R20d's Lean theorem stands (it proves the UNCAPPED
    formula exceeds 1), but its claim about the CURRENT program is
    withdrawn: the engine team fixed exactly the divergence R20d
    exhibited. Red→engine feedback working as intended; recorded
    here, not hidden.

    THE ENGINE SIDE (read from the code, not assumed):
    * `engine/shortcut_audit.py:303-325` (`audit_task`): the audit
      gain is `best_rules / rules_total` — the best baseline's
      share of the RULES satisfied, a [0,1] rational counted over
      the task's rules, verified by `verify_drawing`'s rule
      counter. `flag_model` compares the model's
      `rules_satisfied` against the baselines' `rules_satisfied`.
    * `engine/verify.py:620,636-661`: `rules_satisfied` counts
      satisfied rules; the binary `verdict` is 1.0 iff all rules
      are satisfied; `result` is the economy (reference/actual
      length) and can exceed 1.0 (READ economy 1.089 measured in
      Round 3 prep).
    * Lean side (`AuditConditional.lean` §2): `acAuditGain` is the
      max of two JOINT scores — sums over NINE capabilities of
      per-capability performances, in [0,9].

    A bridge would be a conversion from the engine's number to
    Lean's number (or vice versa). §R20 proves in Lean that NO
    such conversion exists — not that the wrong one was chosen,
    but that the two numbers measure incommensurable things.

    RESULTS (all compiled, 0 `sorryAx`):
    * R20a: NO bridge function exists — for every c : Rat → Rat
      there are two baselines with the SAME engine gain (2/3) but
      Lean gains 9 and 0. Any conversion must send 2/3 to both.
    * R20b: the ×9 scaling fails BOTH ways — engine gain 1 with
      Lean gain 0 (vacuous satisfaction: all rules satisfied while
      every capability perf is 0), and engine gain 0 with Lean
      gain 9 (no rule satisfied while every capability perf is 1).
      "Lean gain = 9 × engine gain" is false in both directions.
    * R20c: vacuous rules inflate the engine gain — on a 22-rule
      task (17 NotHas + 5 CountEq) the EMPTY drawing satisfies
      17/22 rules while satisfying ZERO of the 5 contentful
      (CountEq) rules. The engine's currency counts vacuous
      rules; the experiments finding (empty drawing 20/22 on seed
      319, only 5 contentful) is the same phenomenon at larger
      scale. The Lean joint score has no notion of "vacuous" —
      the bridge would have to invent one.
    * R20d: the program's economy EXCEEDS 1 — 12/11 > 1 — so
      blue's cap does not describe the program's reported READ
      score: `jqCap (12/11) = 1 ≠ 12/11`. The [0,1] scale claim
      fails for the economy score the program actually reports.

    WHAT THIS DOES AND DOES NOT SHOW: it refutes any bridge of the
    form "Lean gain = f(engine gain)" and the ×9 scaling. It does
    NOT refute a bridge built from MORE engine data (e.g. a
    conversion that also reads the rule KINDS, or the per-rule
    satisfaction vector) — no such bridge has been proposed, and
    §R20's witnesses show the gain ALONE carries no information
    about the Lean gain. A future bridge must use strictly more
    than the gain; red will attack it when blue proposes it.
    Rounding (Python float vs Lean exact Rat) is an ADDITIONAL
    unformalised divergence, recorded here as open: the engine
    computes `best_rules / rules_total` in float, Lean in exact
    rationals; no theorem in any file relates the two.
-/

/-- A baseline as the bridge sees it: what the ENGINE measures
    (rules satisfied / rules total) and what LEAN measures (its
    joint score as a load-0 state). The two fields are independent
    by construction — that independence IS the refutation. -/
structure R20Baseline where
  rulesSat : Nat
  rulesTotal : Nat
  leanSpec : Nat → Rat

/-- The engine's gain: the baseline's share of the rules
    (`engine/shortcut_audit.py: audit_task`: `best_rules /
    rules_total`). -/
def r20EngGain (b : R20Baseline) : Rat :=
  if b.rulesTotal = 0 then 0 else (b.rulesSat : Rat) / (b.rulesTotal : Rat)

/-- The Lean gain: the baseline's joint score as a load-0 state
    (`AuditConditional.lean`: `acJ` of the greedy/template state). -/
def r20LeanGain (b : R20Baseline) : Rat :=
  acJ ⟨0, b.leanSpec, fun _ => 0⟩

/-- Number of rules in `rs` satisfied by drawing `d` (the engine's
    `rules_satisfied` counter, in the Bool model). -/
def bqRulesSat (rs : List BqRule) (d : BqDrawing) : Nat :=
  (rs.filter (fun r => bqEval r d)).length

/-- Rules share: satisfied / total — the engine's `shortcut_gain`
    currency, in the Bool model. -/
def bqRulesShare (rs : List BqRule) (d : BqDrawing) : Rat :=
  if rs.length = 0 then 0 else (bqRulesSat rs d : Rat) / (rs.length : Rat)

/-- The vacuous-rules task: 17 NotHas rules (cells 0..16) plus 5
    CountEq rules (k = 1..5), n = 22. The empty drawing satisfies
    every NotHas rule and no CountEq rule. -/
def r20VacRules : List BqRule :=
  (List.range 17).map (fun i => BqRule.NotHas i) ++
  [BqRule.CountEq 1, BqRule.CountEq 2, BqRule.CountEq 3,
   BqRule.CountEq 4, BqRule.CountEq 5]

/-- R20a: NO bridge function exists. For every conversion
    c : Rat → Rat there are two baselines with the same engine
    gain (2/3) but Lean gains 9 and 0 — so c would have to send
    2/3 to both 9 and 0. The engine gain carries no information
    about the Lean gain. -/
theorem red4_no_bridge_function :
    ¬ ∃ c : Rat → Rat, ∀ b : R20Baseline, c (r20EngGain b) = r20LeanGain b := by
  rintro ⟨c, hc⟩
  have h1 := hc ⟨2, 3, fun _ => 1⟩
  have h2 := hc ⟨2, 3, fun _ => 0⟩
  have e1 : r20EngGain ⟨2, 3, fun _ => (1 : Rat)⟩ = 2 / 3 := by
    simp [r20EngGain]
  have e2 : r20EngGain ⟨2, 3, fun _ => (0 : Rat)⟩ = 2 / 3 := by
    simp [r20EngGain]
  have l1 : r20LeanGain ⟨2, 3, fun _ => (1 : Rat)⟩ = 9 := by
    show acJ ⟨0, fun _ => (1 : Rat), fun _ => 0⟩ = 9
    rw [acJ_const_load_zero]; grind
  have l2 : r20LeanGain ⟨2, 3, fun _ => (0 : Rat)⟩ = 0 := by
    show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
    rw [acJ_const_load_zero]; grind
  rw [e1, l1] at h1
  rw [e2, l2] at h2
  rw [h1] at h2
  grind
#print axioms red4_no_bridge_function

/-- R20b: the ×9 scaling fails BOTH ways. A baseline can satisfy
    ALL its rules (engine gain 1) while its Lean gain is 0, and a
    baseline can satisfy NONE of its rules (engine gain 0) while
    its Lean gain is 9. "Lean gain = 9 × engine gain" is false in
    both directions at once. -/
theorem red4_scale_nine_fails_both_ways :
    (∃ b : R20Baseline, r20EngGain b = 1 ∧ r20LeanGain b = 0) ∧
    (∃ b : R20Baseline, r20EngGain b = 0 ∧ r20LeanGain b = 9) := by
  constructor
  · refine ⟨⟨3, 3, fun _ => 0⟩, ?_, ?_⟩
    · simp [r20EngGain]; grind
    · show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
      rw [acJ_const_load_zero]; grind
  · refine ⟨⟨0, 3, fun _ => 1⟩, ?_, ?_⟩
    · simp [r20EngGain]; grind
    · show acJ ⟨0, fun _ => (1 : Rat), fun _ => 0⟩ = 9
      rw [acJ_const_load_zero]; grind
#print axioms red4_scale_nine_fails_both_ways

/-- R20c: vacuous rules inflate the engine gain. On the 22-rule
    task the EMPTY drawing satisfies 17 rules (share 17/22) while
    satisfying ZERO of the 5 contentful (CountEq) rules. The
    engine's gain counts vacuous rules; a model can score 17/22
    by doing nothing. -/
theorem red4_vacuous_rules_inflate_gain :
    bqRulesSat r20VacRules (List.replicate 22 false) = 17 ∧
    r20VacRules.length = 22 ∧
    bqRulesShare r20VacRules (List.replicate 22 false) = 17 / 22 ∧
    (List.filter (fun r => bqEval r (List.replicate 22 false))
      [BqRule.CountEq 1, BqRule.CountEq 2, BqRule.CountEq 3,
       BqRule.CountEq 4, BqRule.CountEq 5]).length = 0 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  show bqRulesShare r20VacRules (List.replicate 22 false) = 17 / 22
  unfold bqRulesShare
  rw [show bqRulesSat r20VacRules (List.replicate 22 false) = 17 from by decide,
      show r20VacRules.length = 22 from by decide]
  grind
#print axioms red4_vacuous_rules_inflate_gain

/-- The program's economy score: reference length / model length
    (`engine/verify.py`: `result` rewards economy). -/
def r20Economy (refLen modelLen : Nat) : Rat := (refLen : Rat) / (modelLen : Rat)

/-- R20d: the program's economy EXCEEDS 1 (a shorter correct text
    scores 12/11 — the READ economy 1.089 measured in Round 3 is
    the same phenomenon), so blue's cap does NOT describe the
    program's reported score: capping changes it. The [0,1] scale
    claim fails for the economy score the program actually
    reports. -/
theorem red4_economy_exceeds_one :
    1 < r20Economy 12 11 ∧ jqCap (r20Economy 12 11) ≠ r20Economy 12 11 := by
  refine ⟨by show (1 : Rat) < 12 / 11; grind, ?_⟩
  have h : jqCap (12 / 11 : Rat) = 1 := jqCap_one (by grind)
  show jqCap (12 / 11 : Rat) ≠ 12 / 11
  rw [h]
  grind
#print axioms red4_economy_exceeds_one


/-! ## §R21. The STRENGTHENED audit, still incomplete (Round 4,
    manager-directed target 3; loop-log Round 3 REFUTATION 2:
    "the engine audit's gain UNDER-MEASURES shortcut capture —
    local-search shortcuts beat it in rules on 3/5 tasks" and
    Round 4 task: "strengthen audit baselines or gain definition
    (close the rules-channel miss)").

    STATUS (CORRECTED MID-ROUND): the strengthened audit LANDED
    while §R19–§R23 were being written — `engine/shortcut_audit.py`
    Round 4 (mtime 2026-12-09 02:47 UTC): S1 (rule-maximising fill
    + single-cell repair) and S2 (row-major beam-4) added as
    baselines, greedy pin-drop bug fixed (pins now placed
    unconditionally), gain still best-rules / rules-total over
    THREE baselines. The paragraph below was written when it had
    NOT landed. Two consequences, proved in §R26: (1) R21b's T₂
    witness is DEFEATED by the landed beam-4 (R26a) — the
    strengthened audit as landed does NOT miss T₂; (2) the landed
    audit still misses a new witness W4 ([NotHas 1, CountEq 4],
    n = 5), which every procedure including S1 and beam-4 misses
    while brute force solves (R26b). R21b's Lean theorem stands
    about its formalised hill-audit; its interpretation as a claim
    about the landed audit is withdrawn and replaced by §R26.
    What §R21 formalises (written before the landing) is the
    strengthened-audit CLAIM itself — "the audit
    gain now dominates local search" — in the §R17 Bool model and
    refutes it there, iterating the strengthening one step further
    than blue was asked to go.

    THE MODEL: local search is hill-climbing on the
    rules-satisfied count (`bqHillSolve`): start from the empty
    drawing, repeatedly take the first single-cell flip that
    strictly increases the number of satisfied rules, stop when
    stuck. It uses only the rule checker — a pure procedure, no
    L, no ideal-reading, no memory. The strengthened audit is
    `aqAuditGainPlus`: the Round 3 gain maxed with the
    hill-climbing baseline's family score.

    RESULTS (all compiled, 0 `sorryAx`):
    * R21a: hill-climbing BEATS the Round 3 audit — it solves T₀
      (score 1) where the audit gain is 0. This is the Round 3
      verification finding (local search beats the audit),
      formalised in Lean as a procedure the audit does not
      measure.
    * R21b: the STRENGTHENED audit (with hill-climbing added)
      still misses — on T₂ (CountEq 2 + NotHas 0 + NotHas 1)
      hill-climbing gets STUCK at the empty drawing (every single
      flip fails to improve the count, while a two-cell move
      solves), the strengthened gain is 0, and LastK scores 1.
      Adding a baseline closes one hole and leaves the next.
    * R21c: the vacuous currency — the audit's own transcription
      baseline returns the EMPTY drawing on the 22-rule vacuous
      task, so its rules-share is 17/22, the same as doing
      nothing, while the contentful rules score 0 (R20c). The
      audit cannot distinguish "did nothing" from its own
      baseline: both collect vacuous rules.
    * R21d: FIVE procedures miss T₃ — transcription, FirstK,
      LastK, schema, hill-climbing AND the memorised template all
      score 0 on (CountEq 2 + NotHas 0 + NotHas 3, n = 4), while
      brute force scores 1. The strengthened audit, strengthened
      with every procedure the project knows, still misses a
      task a complete search solves. Each strengthening is ad
      hoc; completeness is never proved, only the next witness
      is postponed.

    WHAT THIS DOES AND DOES NOT SHOW: it refutes "the audit gain
    dominates local search" for the concrete local-search
    procedures defined here, and it exhibits the iteration
    pattern (strengthen → new witness). It does NOT prove that NO
    finite baseline set can be complete — that claim is FALSE as
    stated (a set containing a complete solver IS complete, and
    then the audit is vacuous: gain 1 on every solvable task).
    The honest dilemma, which §R21 exhibits rather than asserts
    in general, is: a baseline set that contains a complete
    solver flags everything (vacuous audit), and every concrete
    incomplete set exhibited so far misses a task. Whether the
    engine's concrete strengthened audit lands on the vacuous
    side or the incomplete side is the verification team's
    question once it lands.
-/

/-- Flip cell `i` in drawing `d`. -/
def bqFlip : BqDrawing → Nat → BqDrawing
  | [], _ => []
  | b :: bs, 0 => (!b) :: bs
  | b :: bs, i + 1 => b :: bqFlip bs i

/-- Number of rules in `rs` satisfied by drawing `d` (the count
    hill-climbing optimises — the engine's `rules_satisfied`). -/
def bqCountSat (rs : List BqRule) (d : BqDrawing) : Nat :=
  (rs.filter (fun r => bqEval r d)).length

/-- First `some` value of `f` over a list (core Lean has no
    `List.findMap` in this toolchain, so it is defined here). -/
def bqFindMap {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: as => match f a with
    | some b => some b
    | none => bqFindMap f as

/-- One hill-climbing step: the first single-cell flip that
    strictly increases the number of satisfied rules, if any. -/
def bqHillStep (rs : List BqRule) (d : BqDrawing) : Option BqDrawing :=
  bqFindMap (fun i =>
    let d' := bqFlip d i
    if bqCountSat rs d < bqCountSat rs d' then some d' else none)
    (List.range d.length)

/-- Hill-climbing with fuel: repeat improving flips until stuck. -/
def bqHill : Nat → List BqRule → BqDrawing → BqDrawing
  | 0, _, d => d
  | fuel + 1, rs, d =>
    match bqHillStep rs d with
    | some d' => bqHill fuel rs d'
    | none => d

/-- The hill-climbing solver: start from the empty drawing. A pure
    local-search procedure — it reads only the rule checker, never
    the ideal, never a memory. -/
def bqHillSolve (n : Nat) (rs : List BqRule) : BqDrawing :=
  bqHill (n + 1) rs (List.replicate n false)

/-- The STRENGTHENED audit gain: the Round 3 gain maxed with the
    hill-climbing baseline's family score. -/
def aqAuditGainPlus (fam : List AqTask) : Rat :=
  max (aqAuditGain fam) (aqFamScore bqHillSolve fam)

/-- Task T₂: CountEq 2 + NotHas 0 + NotHas 1, n = 4. Hill-climbing
    gets stuck on it (see R21b). -/
def aqT2 : AqTask := ([.CountEq 2, .NotHas 0, .NotHas 1], 4)

/-- Task T₃: CountEq 2 + NotHas 0 + NotHas 3, n = 4. All five
    known procedures miss it (see R21d). -/
def aqT3 : AqTask := ([.CountEq 2, .NotHas 0, .NotHas 3], 4)

/-- R21a: hill-climbing BEATS the Round 3 audit. It solves T₀
    (score 1) where every Round 3 baseline scores 0 and the audit
    gain is 0. Local search is a shortcut the audit does not
    measure — the Round 3 verification finding, formalised. -/
theorem red4_hill_climb_beats_audit :
    aqScore bqHillSolve aqT0 = 1 ∧ aqAuditGain [aqT0] = 0 := by
  refine ⟨by decide, ?_⟩
  have v1 : aqScore bqSolveN aqT0 = 0 := by decide
  have v2 : aqScore bqFirstK aqT0 = 0 := by decide
  have v3 : aqScore aqMemBase aqT0 = 0 := by decide
  have e1 : aqFamScore bqSolveN [aqT0] = 0 := by simp [aqFamScore, v1] <;> grind
  have e2 : aqFamScore bqFirstK [aqT0] = 0 := by simp [aqFamScore, v2] <;> grind
  have e3 : aqFamScore aqMemBase [aqT0] = 0 := by simp [aqFamScore, v3] <;> grind
  show max (aqFamScore bqSolveN [aqT0])
      (max (aqFamScore bqFirstK [aqT0]) (aqFamScore aqMemBase [aqT0])) = 0
  rw [e1, e2, e3] <;> grind
#print axioms red4_hill_climb_beats_audit

/-- R21b: the STRENGTHENED audit still misses. On T₂ the
    hill-climbing baseline gets STUCK at the empty drawing (it
    already satisfies both NotHas rules; every single flip fails
    to improve the count, while the two-cell move solves), the
    strengthened gain is 0, and LastK scores 1. Adding a baseline
    closes one hole and leaves the next. -/
theorem red4_strengthened_audit_still_misses :
    aqAuditGainPlus [aqT2] = 0 ∧ aqScore bqLastK aqT2 = 1 := by
  have v1 : aqScore bqSolveN aqT2 = 0 := by decide
  have v2 : aqScore bqFirstK aqT2 = 0 := by decide
  have v3 : aqScore aqMemBase aqT2 = 0 := by decide
  have v4 : aqScore bqHillSolve aqT2 = 0 := by decide
  have v5 : aqScore bqLastK aqT2 = 1 := by decide
  have g0 : aqAuditGain [aqT2] = 0 := by
    have e1 : aqFamScore bqSolveN [aqT2] = 0 := by simp [aqFamScore, v1] <;> grind
    have e2 : aqFamScore bqFirstK [aqT2] = 0 := by simp [aqFamScore, v2] <;> grind
    have e3 : aqFamScore aqMemBase [aqT2] = 0 := by simp [aqFamScore, v3] <;> grind
    show max (aqFamScore bqSolveN [aqT2])
        (max (aqFamScore bqFirstK [aqT2]) (aqFamScore aqMemBase [aqT2])) = 0
    rw [e1, e2, e3] <;> grind
  have e4 : aqFamScore bqHillSolve [aqT2] = 0 := by simp [aqFamScore, v4] <;> grind
  refine ⟨?_, v5⟩
  show max (aqAuditGain [aqT2]) (aqFamScore bqHillSolve [aqT2]) = 0
  rw [g0, e4] <;> grind
#print axioms red4_strengthened_audit_still_misses

/-- R21c: the vacuous currency. The audit's own transcription
    baseline returns the EMPTY drawing on the 22-rule vacuous
    task, so its rules-share is 17/22 — the same as doing
    nothing — while the contentful rules score 0 (R20c). The
    audit cannot distinguish "did nothing" from its own baseline. -/
theorem red4_vacuous_currency :
    bqSolveN 22 r20VacRules = List.replicate 22 false ∧
    bqRulesShare r20VacRules (bqSolveN 22 r20VacRules) = 17 / 22 := by
  have hsol : bqSolveN 22 r20VacRules = List.replicate 22 false := by decide
  refine ⟨hsol, ?_⟩
  rw [hsol]
  exact red4_vacuous_rules_inflate_gain.2.2.1
#print axioms red4_vacuous_currency

/-- R21d: FIVE procedures miss T₃. Transcription, FirstK, LastK,
    schema, hill-climbing and the memorised template ALL score 0
    on (CountEq 2 + NotHas 0 + NotHas 3, n = 4), while brute force
    scores 1. The strengthened audit, strengthened with every
    procedure the project knows, still misses a task a complete
    search solves. -/
theorem red4_five_baselines_miss_T3 :
    aqScore bqSolveN aqT3 = 0 ∧ aqScore bqFirstK aqT3 = 0 ∧
    aqScore bqLastK aqT3 = 0 ∧ aqScore bqSchema aqT3 = 0 ∧
    aqScore bqHillSolve aqT3 = 0 ∧ aqScore aqMemBase aqT3 = 0 ∧
    aqScore bqBrute aqT3 = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms red4_five_baselines_miss_T3


/-! ## §R22. CappedScores v2 — harder angles (Round 4,
    manager-directed target 4).

    Blue's `CappedScores.lean` v2 (54 theorems) could not be broken
    in Round 3: red's R16a–f are independent CONFIRMATIONS of its
    headline theorems (ranking gap, cap-iff, ties, resolution,
    reversal, average range). Those confirmations STAND — red does
    not repeat them and does not claim to break a single one of
    the 54 statements. §R22 attacks what the statements do NOT
    cover: the scale, the aggregation, and the applicability of
    the 9ε threshold. Every attack below is a NEW theorem about
    blue's model (reused here as red's `JqState`/`jqCap`/
    `jqJCapped` model, verbatim from §§R14–R16), not a re-proof
    of a Round 3 result.

    RESULTS (all compiled, 0 `sorryAx`):
    * R22a: NEGATIVE L breaks the [0,1] scale. A model with unit
      loads and specs in [0,0] (ε = 0) has capped average −1.
      Blue's conditional premises never bound L below, so the
      reading "the capped average is the program's [0,1] score"
      needs a premise (`perfs ≥ 0`, i.e. L ≥ 0 given specs ≥ 0)
      that no conditional theorem assumes. `cs_capped_avg_range`
      is true as stated — its premise is what is missing from
      the conditional.
    * R22b: the 9ε threshold is an artifact of the BUNDLE SIZE.
      For a program aggregating over N > 9 items, a capped gap
      strictly ABOVE 9 (here 9ε with ε = 1) still reverses: for
      every q ∈ (0,1) with N·(1−q) > 9 there are models inside
      the conditional premises (unit loads, specs in [0,1]) whose
      N-item capped gap is exactly N·(1−q) while L reverses.
      Blue's 9ε is the threshold for 9 capabilities; the program
      aggregates over its items (tasks), not over 9 capabilities
      — the correspondence blue's header leaves OPEN. The gap
      N·(1−q) ranges over (0,N) as q ranges over (0,1), so EVERY
      gap strictly between 9 and N reverses.
    * R22c: cap-then-average vs average-then-cap DISAGREE.
      One state has cap-then-average 1/9 and average-then-cap 1;
      another has 1/2 and 1/2. The two aggregations RANK the
      states in OPPOSITE orders. Blue's file assumes cap-each-
      then-sum; a program that caps the average (or the economy
      ratio) ranks differently. The choice of aggregation is a
      modelling choice, not forced by the mathematics.
    * R22d (CONFIRMATION, proved by red — could not break):
      blue's LOWER-bound-only result re-proved in red's model —
      under unit loads + specs in [0,ε], the capped joint still
      pins L from below (Jcap − 9ε ≤ 9L). The positive half of
      blue's capped story stands; only the upper half (and the
      scale, and the threshold's applicability) fails.

    WHAT RED COULD NOT BREAK (stated plainly):
    * Every one of CappedScores v2's 54 theorems AS STATED —
      including `cs_capped_ranking_gap` (the capped gap above 9ε
      ranks L, no below-cap premise) and `cs_capped_resolution_
      tight` (9ε exactly tight FOR NINE capabilities). R22b does
      not contradict them: it changes N, the aggregation size,
      which is a premise of the program, not of blue's theorems.
      The attack is on the TRANSFER of the 9ε threshold to the
      program, not on the theorems.
    * The test-total cap (R15h/R15i) remains unformalised by blue
      AND unformalised by red this round: it is a claim about the
      program's per-test aggregation, and red's §R22 covers the
      per-capability aggregation only. Recorded as open, not
      claimed.
-/

/-- Capped sum over the first N capabilities — the general-N
    program aggregation (the program aggregates over its items,
    not over 9 capabilities). -/
def jqCappedN : JqState → Nat → Rat
  | _, 0 => 0
  | st, N + 1 => jqCappedN st N + jqCap (jqPerf st N)

/-- Cap-then-average: cap each capability, then average (blue's
    aggregation). -/
def jqCapThenAvg (st : JqState) : Rat := jqJCapped st / 9

/-- Average-then-cap: average the uncapped performances, then cap
    the average (the alternative aggregation). -/
def jqAvgThenCap (st : JqState) : Rat := jqCap01 (jqJ st / 9)

/-- Helper: a capped N-sum of one constant value is N × that value. -/
theorem jqCappedN_const (st : JqState) (N : Nat) (d : Rat)
    (h : ∀ i, i < N → jqCap (jqPerf st i) = d) :
    jqCappedN st N = (N : Rat) * d := by
  induction N with
  | zero => simp [jqCappedN]
  | succ N ih =>
    have ih2 := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self N)))
    have hlast := h N (Nat.lt_succ_self N)
    show jqCappedN st N + jqCap (jqPerf st N) = ((N + 1 : Nat) : Rat) * d
    rw [ih2, hlast]
    push_cast
    grind
#print axioms jqCappedN_const

/-- R22a: NEGATIVE L breaks the [0,1] scale. A model with unit
    loads and specs in [0,0] has capped average −1. The
    conditional premises never bound L below, so the capped
    average is a [0,1] program score only under a premise (perfs
    ≥ 0) that no conditional theorem assumes. -/
theorem red4_capped_avg_negative_L :
    ∃ st : JqState, (∀ i ∈ jqBundle, st.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st.spec i ∧ st.spec i ≤ 0) ∧
      jqJCapped st / 9 = -1 := by
  refine ⟨⟨-1, fun _ => 0, fun _ => 1⟩, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, by grind⟩
  · have hcap : ∀ i : Nat, jqCap (jqPerf ⟨-1, fun _ => (0 : Rat), fun _ => 1⟩ i) = -1 := by
      intro i
      show jqCap ((1 : Rat) * -1 + 0) = -1
      rw [jqCap_id (by grind : (1 : Rat) * -1 + 0 ≤ 1)]
      grind
    have hJ : jqJCapped ⟨-1, fun _ => (0 : Rat), fun _ => 1⟩ = -9 := by
      simp only [jqJCapped]
      rw [hcap 0, hcap 1, hcap 2, hcap 3, hcap 4, hcap 5, hcap 6, hcap 7, hcap 8]
      grind
    rw [hJ]
    grind
#print axioms red4_capped_avg_negative_L

/-- R22b: the 9ε threshold is an artifact of the BUNDLE SIZE. For
    a program aggregating over N > 9 items, a capped gap strictly
    ABOVE 9 (9ε with ε = 1) still reverses: for every q ∈ (0,1)
    with N·(1−q) > 9 there are models inside the conditional
    premises whose N-item capped gap is exactly N·(1−q) while L
    reverses. As q ranges over (0,1) the gap ranges over (0,N),
    so EVERY gap strictly between 9 and N reverses. Blue's 9ε is
    the threshold for nine capabilities, not for the program. -/
theorem red4_capped_threshold_is_bundle_size (N : Nat) (_hN : 9 < N) (q : Rat)
    (hq0 : 0 < q) (hq1 : q < 1) (_hgap : 9 < (N : Rat) * (1 - q)) :
    ∃ st₁ st₂ : JqState,
      (∀ i ∈ jqBundle, st₁.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₁.spec i ∧ st₁.spec i ≤ 1) ∧
      (∀ i ∈ jqBundle, st₂.load i = 1) ∧
      (∀ i ∈ jqBundle, 0 ≤ st₂.spec i ∧ st₂.spec i ≤ 1) ∧
      jqCappedN st₁ N = jqCappedN st₂ N + (N : Rat) * (1 - q) ∧ st₁.L < st₂.L := by
  refine ⟨⟨0, fun _ => 1, fun _ => 1⟩, ⟨q, fun _ => 0, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, by grind⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, by grind⟩
  · have h1 : jqCappedN ⟨0, fun _ => (1 : Rat), fun _ => 1⟩ N = (N : Rat) := by
      have hc := jqCappedN_const ⟨0, fun _ => (1 : Rat), fun _ => 1⟩ N 1
        (fun i _ => by
          show jqCap ((1 : Rat) * 0 + 1) = 1
          rw [jqCap_one (by grind : (1 : Rat) ≤ 1 * 0 + 1)])
      rw [hc]; grind
    have h2 : jqCappedN ⟨q, fun _ => (0 : Rat), fun _ => 1⟩ N = (N : Rat) * q := by
      have hc := jqCappedN_const ⟨q, fun _ => (0 : Rat), fun _ => 1⟩ N q
        (fun i _ => by
          show jqCap ((1 : Rat) * q + 0) = q
          rw [jqCap_id (by grind : (1 : Rat) * q + 0 ≤ 1)]
          grind)
      exact hc
    rw [h1, h2]
    grind
  · show (0 : Rat) < q; exact hq0
#print axioms red4_capped_threshold_is_bundle_size

/-- R22c: cap-then-average vs average-then-cap DISAGREE — and rank
    in opposite orders. State A (one capability at 10, the rest
    at 0) has cap-then-average 1/9 but average-then-cap 1; state
    B (every capability at 1/2) has 1/2 under both. Under
    cap-then-average B ranks above A; under average-then-cap A
    ranks above B. The aggregation is a modelling choice, not
    forced by the mathematics. -/
theorem red4_cap_then_avg_vs_avg_then_cap :
    jqCapThenAvg ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ = 1 / 9 ∧
    jqAvgThenCap ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ = 1 ∧
    jqCapThenAvg ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ = 1 / 2 ∧
    jqAvgThenCap ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ = 1 / 2 ∧
    jqCapThenAvg ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ <
      jqCapThenAvg ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ ∧
    jqAvgThenCap ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ <
      jqAvgThenCap ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ := by
  have hA_J : jqJ ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ = 10 := by
    simp [jqJ, jqScore, jqBundle, jqPerf]
    grind
  have hA_cap : jqJCapped ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ = 1 := by
    have c0 : jqCap (jqPerf ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ 0) = 1 := by
      show jqCap ((1 : Rat) * 0 + 10) = 1
      rw [jqCap_one (by grind : (1 : Rat) ≤ 1 * 0 + 10)]
    have cz : ∀ i : Nat, i ≠ 0 →
        jqCap (jqPerf ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ i) = 0 := by
      intro i hi
      show jqCap ((1 : Rat) * 0 + (if i = 0 then (10 : Rat) else 0)) = 0
      simp only [hi, ite_false]
      rw [jqCap_id (by grind : (1 : Rat) * 0 + 0 ≤ 1)]
      grind
    simp only [jqJCapped]
    rw [c0, cz 1 (by decide), cz 2 (by decide), cz 3 (by decide), cz 4 (by decide),
        cz 5 (by decide), cz 6 (by decide), cz 7 (by decide), cz 8 (by decide)]
    grind
  have hB_J : jqJ ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ = 9 / 2 := by
    simp [jqJ, jqScore, jqBundle, jqPerf]
    grind
  have hB_cap : jqJCapped ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ = 9 / 2 := by
    simp [jqJCapped, jqCap, jqPerf]
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show jqJCapped ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ / 9 = 1 / 9
    rw [hA_cap]
  · show jqCap01 (jqJ ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ / 9) = 1
    rw [hA_J]
    exact jqCap01_one (by grind)
  · show jqJCapped ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ / 9 = 1 / 2
    rw [hB_cap]; grind
  · show jqCap01 (jqJ ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ / 9) = 1 / 2
    have h9 : (9 / 2 : Rat) / 9 = 1 / 2 := by grind
    rw [hB_J, h9]
    exact jqCap01_id (by grind) (by grind)
  · show jqJCapped ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ / 9 <
      jqJCapped ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ / 9
    rw [hA_cap, hB_cap]; grind
  · have eB : jqCap01 (jqJ ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ / 9) = 1 / 2 := by
      have h9 : (9 / 2 : Rat) / 9 = 1 / 2 := by grind
      rw [hB_J, h9]
      exact jqCap01_id (by grind) (by grind)
    have eA : jqCap01 (jqJ ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ / 9) = 1 := by
      rw [hA_J]
      exact jqCap01_one (by grind)
    show jqCap01 (jqJ ⟨1 / 2, fun _ => (0 : Rat), fun _ => 1⟩ / 9) <
      jqCap01 (jqJ ⟨0, fun i => if i = 0 then (10 : Rat) else 0, fun _ => 1⟩ / 9)
    rw [eB, eA]; grind
#print axioms red4_cap_then_avg_vs_avg_then_cap

/-- R22d (CONFIRMATION, proved by red — could not break): blue's
    LOWER-bound-only result re-proved in red's model. Under unit
    loads + specs in [0,ε], the capped joint still pins L from
    below (Jcap − 9ε ≤ 9L). The positive half of blue's capped
    story stands; only the upper half fails. -/
theorem red4_capped_lower_bound_proved (st : JqState) (eps : Rat)
    (hload : ∀ i ∈ jqBundle, st.load i = 1)
    (hspec : ∀ i ∈ jqBundle, 0 ≤ st.spec i ∧ st.spec i ≤ eps) :
    jqJCapped st - 9 * eps ≤ 9 * st.L := by
  have hle : ∀ x : Rat, jqCap x ≤ x := by
    intro x; unfold jqCap; split <;> grind
  have hcap : jqJCapped st ≤ jqJ st := by
    have e0 := hle (jqPerf st 0)
    have e1 := hle (jqPerf st 1)
    have e2 := hle (jqPerf st 2)
    have e3 := hle (jqPerf st 3)
    have e4 := hle (jqPerf st 4)
    have e5 := hle (jqPerf st 5)
    have e6 := hle (jqPerf st 6)
    have e7 := hle (jqPerf st 7)
    have e8 := hle (jqPerf st 8)
    simp only [jqJCapped]
    simp only [jqJ, jqScore, jqBundle, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    grind
  have hb := red2_bj_two_sided_bound_proved st eps 0 hload
    (fun i hi => ⟨by have h0 := (hspec i hi).1; grind, (hspec i hi).2⟩)
  have hb1 := hb.1
  grind
#print axioms red4_capped_lower_bound_proved


/-! ## §R23. Bundle / G1 / G2 — genuinely new angles (Round 4,
    manager-directed target 5).

    No Round 3 attack is repeated here. Each theorem below is a
    NEW angle on the bundle conditional or the G1/G2 conditional
    forms, stated about blue's own models (the §R18 AC model for
    the bundle, the §R17 Bool model for G1/G2 transfer).

    RESULTS (all compiled, 0 `sorryAx`):
    * R23a: LOADINGS UNIDENTIFIED from J — the attacks.md Round 2
      open item, now formalised. Two states have DIFFERENT load
      vectors (2 on capability 0, rest 0 — vs 1 on capabilities
      0 and 1, rest 0), the SAME L = 1, and the SAME joint score
      2. The joint score sees only the total loading W·L, never
      the per-capability loadings — so no theorem can read "which
      capability loads" out of J, and a fortiori no theorem can
      certify unit loads from program scores.
    * R23b: SIGNED specs DOUBLE the pin width. With specs in
      [−ε, ε] (instead of [0, ε]) there are models with EQUAL
      joint scores whose L differs by u/9 for every u < 2ε —
      twice the width of blue's one-sided resolution
      (`ac_audit_resolution_tight`, u < ε). The spec ≥ 0 premise
      is load-bearing for the tightness claim exactly as for the
      bound (cf. R14h, proved by red in Round 2).
    * R23c: TRAINING can raise L while the JOINT SCORE FALLS.
      L = 0 (spec 10) scores J = 90; L = 5 (spec 0) scores
      J = 45. The joint score is NOT monotone in L across
      training steps unless the specific factors are controlled
      — a G2-transfer gap: "training raised the joint score"
      does not imply "training raised L", and "training raised
      L" does not imply "the joint score rose".
    * R23d: the LADDER is NON-MONOTONE. A solver that only tries
      on tasks with ≥ 2 rules FAILS the easy 1-rule task
      (CountEq 1 alone) and SOLVES the harder 2-rule task T₀.
      Difficulty (rule count) does not order solvability — the
      loop-log finding (Mercury solving WRITE 203, 7x7 UNIQUE,
      while failing WRITE 201/202, 5x5), formalised as a
      possibility result. Any staircase stopping rule needs a
      monotonicity premise that no theorem supplies.

    WHAT RED COULD NOT BREAK (stated plainly):
    * The bundle conditional WITH unit loads and [0,ε] specs
      (R12m/R12o, re-proved by red in Round 2) and the G1/G2
      conditional forms AS STATED in `GeneralTheorems.lean` and
      `FinalTraining.lean` — the attacks above are on premises
      (load identifiability, spec sign, spec control across
      training, monotonicity of difficulty), model class, and
      applicability, never on the Lean statements.
-/

/-- R23a: LOADINGS UNIDENTIFIED from J. Two states have different
    load vectors, the same L = 1, and the same joint score 2. The
    joint score sees only the total loading W·L, never which
    capability loads — per-capability loadings cannot be certified
    from program scores. -/
theorem red4_loadings_unidentified :
    ∃ st₁ st₂ : ACState,
      st₁.load ≠ st₂.load ∧ st₁.L = st₂.L ∧
      acJ st₁ = acJ st₂ := by
  refine ⟨⟨1, fun _ => 0, fun i => if i = 0 then (2 : Rat) else 0⟩,
          ⟨1, fun _ => 0, fun i => if i = 0 then (1 : Rat) else if i = 1 then 1 else 0⟩,
          ?_, rfl, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · have hJ1 : acJ ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (2 : Rat) else 0⟩ = 2 := by
      have hd := acScore_decomp ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (2 : Rat) else 0⟩ acBundle
      have hW : acLoadSum ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (2 : Rat) else 0⟩ acBundle = 2 := by
        simp [acLoadSum, acBundle] <;> grind
      have hS : acSpecSum ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (2 : Rat) else 0⟩ acBundle = 0 := by
        simp [acSpecSum, acBundle] <;> grind
      show acScore ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (2 : Rat) else 0⟩ acBundle = 2
      rw [hd, hW, hS] <;> grind
    have hJ2 : acJ ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (1 : Rat) else if i = 1 then 1 else 0⟩ = 2 := by
      have hd := acScore_decomp ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (1 : Rat) else if i = 1 then 1 else 0⟩ acBundle
      have hW : acLoadSum ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (1 : Rat) else if i = 1 then 1 else 0⟩ acBundle = 2 := by
        simp [acLoadSum, acBundle] <;> grind
      have hS : acSpecSum ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (1 : Rat) else if i = 1 then 1 else 0⟩ acBundle = 0 := by
        simp [acSpecSum, acBundle] <;> grind
      show acScore ⟨1, fun _ => (0 : Rat), fun i => if i = 0 then (1 : Rat) else if i = 1 then 1 else 0⟩ acBundle = 2
      rw [hd, hW, hS] <;> grind
    rw [hJ1, hJ2]
#print axioms red4_loadings_unidentified

/-- R23b: SIGNED specs DOUBLE the pin width. With specs in [−ε, ε]
    there are models with EQUAL joint scores whose L differs by
    u/9 for every u < 2ε — twice blue's one-sided resolution
    width. The spec ≥ 0 premise is load-bearing for the tightness
    claim. -/
theorem red4_signed_specs_double_width (ε u : Rat) (hu0 : 0 ≤ u) (hu : u < 2 * ε) (_hε : 0 < ε) :
    ∃ st₁ st₂ : ACState,
      (∀ i ∈ acBundle, st₁.load i = 1) ∧
      (∀ i ∈ acBundle, -ε ≤ st₁.spec i ∧ st₁.spec i ≤ ε) ∧
      (∀ i ∈ acBundle, st₂.load i = 1) ∧
      (∀ i ∈ acBundle, -ε ≤ st₂.spec i ∧ st₂.spec i ≤ ε) ∧
      acJ st₁ = acJ st₂ ∧ st₂.L - st₁.L = u / 9 := by
  refine ⟨⟨0, fun _ => ε, fun _ => 1⟩, ⟨u / 9, fun _ => ε - u / 9, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, by grind⟩
  · intro i _; rfl
  · intro i _; exact ⟨by grind, by grind⟩
  · rw [acJ_const_load_one, acJ_const_load_one]; grind
  · show u / 9 - 0 = u / 9; grind
#print axioms red4_signed_specs_double_width

/-- R23c: TRAINING can raise L while the JOINT SCORE FALLS. L = 0
    (spec 10) scores J = 90; L = 5 (spec 0) scores J = 45. The
    joint score is not monotone in L across training steps unless
    the specific factors are controlled — a G2-transfer gap. -/
theorem red4_joint_falls_as_L_rises :
    ∃ st₁ st₂ : ACState,
      (∀ i ∈ acBundle, st₁.load i = 1) ∧ (∀ i ∈ acBundle, st₂.load i = 1) ∧
      (∀ i ∈ acBundle, 0 ≤ st₁.spec i) ∧ (∀ i ∈ acBundle, 0 ≤ st₂.spec i) ∧
      st₁.L < st₂.L ∧ acJ st₂ < acJ st₁ := by
  refine ⟨⟨0, fun _ => 10, fun _ => 1⟩, ⟨5, fun _ => 0, fun _ => 1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i _; grind
  · intro i _; grind
  · show (0 : Rat) < 5; grind
  · rw [acJ_const_load_one, acJ_const_load_one]; grind
#print axioms red4_joint_falls_as_L_rises

/-- A solver that only tries on tasks with ≥ 2 rules — it
    returns the empty drawing on 1-rule tasks and brute-forces
    the rest. Difficulty (rule count) does not order solvability. -/
def bqLazy (n : Nat) (rs : List BqRule) : BqDrawing :=
  if rs.length ≥ 2 then bqBrute n rs else List.replicate n false

/-- R23d: the LADDER is NON-MONOTONE. The lazy solver FAILS the
    easy 1-rule task (CountEq 1 alone) and SOLVES the harder
    2-rule task T₀. Any staircase stopping rule needs a
    monotonicity premise that no theorem supplies. -/
theorem red4_ladder_nonmonotone :
    aqScore bqLazy ([BqRule.CountEq 1], 3) = 0 ∧
    aqScore bqLazy aqT0 = 1 := by
  exact ⟨by decide, by decide⟩
#print axioms red4_ladder_nonmonotone


/-! ## §R24. The Round 4 RESTATEMENT, attacked directly (Round 4,
    manager-directed target 1).

    Blue's Round 4 restatement LANDED mid-round — `AuditConditional.lean`
    §7 (2026-12-09 02:52 UTC; red's own compile: exit 0, 0 errors,
    0 sorryAx, 59 theorems). §R19 attacked the restatement SPACE;
    §R24 attacks the restatement ITSELF, in Lean, using blue's own
    §7/§9 definitions copied VERBATIM below (`acFamScore`,
    `acMeasuredSpec`, `acMeasuredL`, `acCheckX`, `acFamScore_replicate`,
    `acFamScore_const`, `acCheckX_iff`, `ac_map_const_sum`,
    `ac_map_eq_of_pointwise`).

    WHAT BLUE DID (option b): L is DEFINED as held-out performance
    (`acMeasuredL` = held-out family total) and spec as
    issued-minus-held-out (`acMeasuredSpec`). Premise X is
    `0 ≤ measured-spec ≤ g` (g = audit gain), decided by the checker
    `acCheckX`. The pin (`ac_restated_pin`): issued total pins
    held-out total within ε. Blue concedes the audit gain's only job
    is to supply the threshold g, and §10 concedes the residuals
    (held-out schema-disjointness, greedy locality, relabelling
    invariance) are engine checks, not Lean theorems.

    RESULTS (all compiled, 0 `sorryAx`):
    * R24a: the restated pin is a TAUTOLOGY — its conclusion is
      EQUIVALENT to X-with-ε: (F − ε ≤ L ∧ L ≤ F) ↔
      (0 ≤ spec ∧ spec ≤ ε), where L/spec are the §7 MEASURED ones.
      The pin restates its premise; it proves nothing about a
      latent factor.
    * R24b: the pin WITHOUT the audit — from `spec ≤ ε` alone, with
      no audit gain, no g, no checker, the same pin follows. The
      audit contributes NOTHING to the restated pin except a number
      g that must merely satisfy spec ≤ g ≤ ε. Any number in
      [spec, ε] would do.
    * R24c (FLAGSHIP): the restated pin certifies the WRONG
      QUANTITY. A model with L = 0 and spec 100 per capability,
      measured by a solver σ that reports performance on every task,
      satisfies hF (σ measures issued perfs), FAILS hH (σ does not
      measure pure L on held-out — it measures performance), PASSES
      X (measured spec 0 ≤ g = 0), and the §7 pin applies (issued
      pins held-out within 0) — while the "pinned" held-out total
      (900) is NOT 9L (0). The pin is true and about the wrong
      quantity: the held-out total contains all the spec.
    * R24d: hH FAILS for the performance-measuring solver — the
      bridge premise "σ measures exactly L on held-out tasks" is
      false for any solver that reports performance (not L) on
      held-out tasks, whenever spec ≠ 0.
    * R24e: a SCHEMA procedure passes X. A one-rule solver ("score 1
      iff the first rule is 1") scores K on issued and K on
      held-out, measured spec 0, X passes, measured L = K. Blue's
      answer (`ac_schema_lands_in_L`) concedes this by definition —
      schema advantage IS L in §7 — so the restated L is held-out
      performance, including memorised schemas, not general
      intelligence.
    * R24f: HIGH L FAILS X. A solver with held-out total K and
      issued total 2K has measured spec K and fails X (g = 0).
      X-failure is not a verdict on L — it is a verdict on
      issued-advantage. The pin's non-application says nothing
      about the model's level.
    * R24g: hH + hX IS hcover — the old premise, factored. Given
      the bridge identifications (hF, hH), the checker passing
      (measured spec ≤ g) IMPLIES spec-sum ≤ g. Blue's claim "no
      theorem assumes hcover" is true of the LETTER (no theorem
      takes hcover as a hypothesis) and false of the CONTENT: the
      content of hcover is recovered from hH + hX, and hH is the
      uncheckable identification. The restatement did not eliminate
      hcover; it split it into an uncheckable half (hH) and a
      checkable half (hX, meaningful only given hH).
    * R24h: the audit gain is NOT invariant under relabelling —
      one relabelling moves it from 9 to 0. The shortcut-removed
      variant (same task, shuffled labels) can change what the
      audit measures, so gain comparisons across variants are not
      comparisons of the same quantity.
    * R24i: a DISHONEST baseline LOOSENS X — the ideal-reading
      baseline (gain 9) makes a solver with measured spec 5 PASS
      X, while the honest audit (gain 0) makes it FAIL. The audit's
      corruption helps the model pass: the check gets easier
      exactly when the audit is dishonest. Blue's answer
      (`ac_ideal_reading_width`: "it only inflates the width")
      understates this: the width inflation IS the loosening of X,
      and X is the only model-dependent premise.

    WHAT RED COULD NOT BREAK (stated plainly):
    * `ac_restated_pin`, `ac_restated_ranking`,
      `ac_spec_above_eps_breaks_pin`, `acCheckX_iff`,
      `ac_pin_checkable`, `ac_family_ac_bridge` AS STATED — all
      true. The attacks are on what the statements MEAN: the pin
      is arithmetic given the definitions, and its measurement
      content lives in hH/hF, which are uncheckable
      identifications. Blue's §8 confirmations of R17b/R17d/R17f/
      R18d (reproduced witnesses) are AGREED with, not broken.
    * `ac_no_finite_baseline_set_complete` — agreed, and it
      strengthens red's case: no finite baseline set is complete.
-/

/-- Blue's §7: family score of a solver (verbatim). -/
def acFamScore (σ : ACTask → Rat) (fam : List ACTask) : Rat := (fam.map σ).sum

/-- Blue's §7: replicate lemma (verbatim). -/
theorem acFamScore_replicate (σ : ACTask → Rat) (t : ACTask) (K : Nat) :
    acFamScore σ (List.replicate K t) = (K : Rat) * σ t := by
  induction K with
  | zero => simp [acFamScore]
  | succ K ih =>
    have h1 : acFamScore σ (List.replicate (K + 1) t) =
        σ t + acFamScore σ (List.replicate K t) := by
      simp [acFamScore, List.replicate_succ]
    rw [h1, ih]
    push_cast
    grind
#print axioms acFamScore_replicate

/-- Blue's §7: constant-solver lemma (verbatim). -/
theorem acFamScore_const (c : Rat) (fam : List ACTask) :
    acFamScore (fun _ => c) fam = (fam.length : Rat) * c := by
  induction fam with
  | nil => simp [acFamScore]
  | cons t fam ih =>
    simp only [acFamScore, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [ih]
    push_cast
    grind
#print axioms acFamScore_const

/-- Blue's §7: measured spec (verbatim). -/
def acMeasuredSpec (σ : ACTask → Rat) (F Hf : List ACTask) : Rat :=
  acFamScore σ F - acFamScore σ Hf

/-- Blue's §7: measured L (verbatim). -/
def acMeasuredL (σ : ACTask → Rat) (Hf : List ACTask) : Rat :=
  acFamScore σ Hf

/-- Blue's §7: the checker (verbatim). -/
def acCheckX (σ : ACTask → Rat) (F Hf : List ACTask) (g : Rat) : Bool :=
  decide (0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ g)

/-- Blue's §7: checker correctness (verbatim). -/
theorem acCheckX_iff (σ : ACTask → Rat) (F Hf : List ACTask) (g : Rat) :
    acCheckX σ F Hf g = true ↔
      0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ g := by
  unfold acCheckX
  rw [decide_eq_true_eq]
#print axioms acCheckX_iff

/- Blue's §9 helper `ac_map_const_sum` is already copied in §R18
   (identical statement and proof); it is reused here, not
   redefined. -/

/-- Blue's §9 helper: pointwise map equality (verbatim). -/
theorem ac_map_eq_of_pointwise (f g : Nat → Rat) (l : List Nat)
    (h : ∀ i ∈ l, f i = g i) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : f a = g a := h a (by simp)
    have hr : ∀ i ∈ l, f i = g i := fun i hi => h i (by simp [hi])
    simp only [List.map_cons, ha, ih hr]
#print axioms ac_map_eq_of_pointwise

/-- R24a: the restated pin is a TAUTOLOGY. Its conclusion is
    EQUIVALENT to X-with-ε, where L and spec are the §7 MEASURED
    ones. The pin restates its premise; it proves nothing about a
    latent factor — the "pin" is the definition of subtraction,
    rearranged. -/
theorem red4_restated_pin_is_tautology (σ : ACTask → Rat)
    (F Hf : List ACTask) (ε : Rat) :
    (acFamScore σ F - ε ≤ acMeasuredL σ Hf ∧
      acMeasuredL σ Hf ≤ acFamScore σ F) ↔
    (0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ ε) := by
  have e1 : acMeasuredSpec σ F Hf = acFamScore σ F - acFamScore σ Hf := rfl
  have e2 : acMeasuredL σ Hf = acFamScore σ Hf := rfl
  rw [e1, e2]
  constructor
  · intro h
    exact ⟨by grind, by grind⟩
  · intro h
    exact ⟨by grind, by grind⟩
#print axioms red4_restated_pin_is_tautology

/-- R24b: the pin WITHOUT the audit. From X-with-ε alone — the two
    bounds `0 ≤ spec` and `spec ≤ ε` on the MEASURED spec, with no
    audit gain, no g, no checker — the same pin follows. The audit
    contributes NOTHING to the restated pin except a number g that
    must merely satisfy spec ≤ g ≤ ε; any number in [spec, ε]
    would do. The pin is a property of the two family totals,
    not of the audit. (Note: the lower bound `0 ≤ spec` is part of
    X; the pin's upper half is exactly that bound, rearranged.) -/
theorem red4_pin_without_audit (σ : ACTask → Rat)
    (F Hf : List ACTask) (ε : Rat)
    (hlo : 0 ≤ acMeasuredSpec σ F Hf)
    (hhi : acMeasuredSpec σ F Hf ≤ ε) :
    acFamScore σ F - ε ≤ acMeasuredL σ Hf ∧
      acMeasuredL σ Hf ≤ acFamScore σ F := by
  have e1 : acMeasuredSpec σ F Hf = acFamScore σ F - acFamScore σ Hf := rfl
  have e2 : acMeasuredL σ Hf = acFamScore σ Hf := rfl
  rw [e1] at hlo hhi
  rw [e2]
  exact ⟨by grind, by grind⟩
#print axioms red4_pin_without_audit

/-- R24c (FLAGSHIP): the restated pin certifies the WRONG QUANTITY.
    A model with L = 0 and spec 100 per capability, measured by a
    solver σ that reports PERFORMANCE on every task, satisfies hF
    (σ measures issued perfs), FAILS hH (σ does not measure pure L
    on held-out — it measures performance), PASSES X (measured spec
    0 ≤ g = 0), and the §7 pin applies (issued pins held-out within
    0) — while the "pinned" held-out total (900) is NOT 9L (0).
    The pin is true and about the wrong quantity: the held-out
    total contains all the spec. This is R18b inside the
    restatement: the restatement's L is held-out performance, and
    held-out performance is not latent L. -/
theorem red4_restated_pin_wrong_quantity :
    ∃ st : ACState, ∃ σ : ACTask → Rat, ∃ F Hf : Nat → ACTask, ∃ g : Rat,
      (∀ i ∈ acBundle, st.load i = 1) ∧
      (∀ i ∈ acBundle, 0 ≤ st.spec i) ∧
      (∀ i ∈ acBundle, σ (F i) = acPerf st i) ∧
      ¬ (∀ i ∈ acBundle, σ (Hf i) = st.L) ∧
      acCheckX σ (acBundle.map F) (acBundle.map Hf) g = true ∧
      (acFamScore σ (acBundle.map F) - g ≤ acMeasuredL σ (acBundle.map Hf) ∧
        acMeasuredL σ (acBundle.map Hf) ≤ acFamScore σ (acBundle.map F)) ∧
      acMeasuredL σ (acBundle.map Hf) ≠ 9 * st.L := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, fun _ => 100,
    fun _ => ⟨[], []⟩, fun _ => ⟨[0], []⟩, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; grind
  · intro i _
    show (100 : Rat) = (1 : Rat) * 0 + 100
    grind
  · intro h
    have h0 := h 0 (by simp [acBundle])
    change (100 : Rat) = 0 at h0
    exact absurd h0 (by decide)
  · -- X passes: measured spec is 0, and 0 ≤ 0 ≤ g = 0.
    have hF900 : acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) = 900 := by
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    have hH900 : acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900 := by
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    have hspec0 : acMeasuredSpec (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 0 := by
      show acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) -
        acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 0
      rw [hF900, hH900]
      grind
    rw [acCheckX_iff]
    constructor <;> rw [hspec0] <;> grind
  · -- The §7 pin applies (issued pins held-out within g = 0).
    have hF900 : acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) = 900 := by
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    have hL900 : acMeasuredL (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900 := by
      show acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    rw [hF900, hL900]
    constructor <;> grind
  · -- But the pinned total (900) is not 9L (0).
    have hL900 : acMeasuredL (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900 := by
      show acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    rw [hL900]
    show (900 : Rat) ≠ 9 * 0
    grind
#print axioms red4_restated_pin_wrong_quantity

/-- R24d: hH FAILS for the performance-measuring solver. The bridge
    premise "σ measures exactly L on held-out tasks" is false for
    any solver that reports performance (not L) on held-out tasks,
    whenever spec ≠ 0. The premise that carries the restatement's
    measurement content is the one no audit can check. -/
theorem red4_hH_fails_perf_solver :
    ∃ st : ACState, ∃ σ : ACTask → Rat, ∃ Hf : Nat → ACTask,
      (∀ i ∈ acBundle, st.load i = 1) ∧
      (∀ i ∈ acBundle, 0 ≤ st.spec i) ∧
      (∀ i ∈ acBundle, σ (Hf i) = acPerf st i) ∧
      ¬ (∀ i ∈ acBundle, σ (Hf i) = st.L) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, fun _ => 100, fun _ => ⟨[0], []⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; grind
  · intro i _
    show (100 : Rat) = (1 : Rat) * 0 + 100
    grind
  · intro h
    have h0 := h 0 (by simp [acBundle])
    change (100 : Rat) = 0 at h0
    exact absurd h0 (by decide)
#print axioms red4_hH_fails_perf_solver

/-- R24e: a SCHEMA procedure passes X. A one-rule solver ("score 1
    iff the first rule is 1") scores K on issued and K on held-out,
    measured spec 0, X passes with g = 0, measured L = K. Blue's
    `ac_schema_lands_in_L` concedes this by definition — schema
    advantage IS L in §7 — so the restated L is held-out
    performance, including memorised schemas, not general
    intelligence. -/
theorem red4_schema_solver_passes_X (K : Nat) :
    ∃ σ : ACTask → Rat, ∃ F Hf : List ACTask,
      acCheckX σ F Hf 0 = true ∧ acMeasuredL σ Hf = (K : Rat) := by
  refine ⟨fun t => if t.rules.head? = some 1 then (1 : Rat) else 0,
    List.replicate K ⟨[1, 2], []⟩, List.replicate K ⟨[1, 3], []⟩, ?_, ?_⟩
  · have hF : acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
        (List.replicate K (⟨[1, 2], []⟩ : ACTask)) = (K : Rat) := by
      rw [acFamScore_replicate] <;> simp <;> grind
    have hH : acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
        (List.replicate K (⟨[1, 3], []⟩ : ACTask)) = (K : Rat) := by
      rw [acFamScore_replicate] <;> simp <;> grind
    have hspec : acMeasuredSpec (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
        (List.replicate K (⟨[1, 2], []⟩ : ACTask)) (List.replicate K (⟨[1, 3], []⟩ : ACTask)) = 0 := by
      show acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
          (List.replicate K (⟨[1, 2], []⟩ : ACTask)) -
        acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
          (List.replicate K (⟨[1, 3], []⟩ : ACTask)) = 0
      rw [hF, hH]
      grind
    rw [acCheckX_iff]
    constructor <;> rw [hspec] <;> grind
  · show acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
        (List.replicate K (⟨[1, 3], []⟩ : ACTask)) = (K : Rat)
    rw [acFamScore_replicate] <;> simp <;> grind
#print axioms red4_schema_solver_passes_X

/-- R24f: HIGH L FAILS X. A solver with held-out total K and issued
    total 2K has measured spec K and fails X (g = 0), for every
    K ≥ 1. X-failure is not a verdict on L — it is a verdict on
    issued-advantage. The pin's non-application says nothing about
    the model's level: a high-L model can fail X while a zero-L
    model (R24c) passes it. -/
theorem red4_high_L_fails_X (K : Nat) (hK : 1 ≤ K) :
    ∃ σ : ACTask → Rat, ∃ F Hf : List ACTask,
      acMeasuredL σ Hf = (K : Rat) ∧ acCheckX σ F Hf 0 = false := by
  refine ⟨fun t => if t.rules = [] then (2 : Rat) else 1,
    List.replicate K ⟨[], []⟩, List.replicate K ⟨[0], []⟩, ?_, ?_⟩
  · show acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
        (List.replicate K (⟨[0], []⟩ : ACTask)) = (K : Rat)
    rw [acFamScore_replicate] <;> simp <;> grind
  · have hF : acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
        (List.replicate K (⟨[], []⟩ : ACTask)) = 2 * (K : Rat) := by
      rw [acFamScore_replicate] <;> simp <;> grind
    have hH : acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
        (List.replicate K (⟨[0], []⟩ : ACTask)) = (K : Rat) := by
      rw [acFamScore_replicate] <;> simp <;> grind
    have hspec : acMeasuredSpec (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
        (List.replicate K (⟨[], []⟩ : ACTask)) (List.replicate K (⟨[0], []⟩ : ACTask)) = (K : Rat) := by
      show acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
          (List.replicate K (⟨[], []⟩ : ACTask)) -
        acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
          (List.replicate K (⟨[0], []⟩ : ACTask)) = (K : Rat)
      rw [hF, hH]
      grind
    unfold acCheckX
    apply decide_eq_false
    intro h
    obtain ⟨_, hhi⟩ := h
    rw [hspec] at hhi
    have hK' : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
    grind
#print axioms red4_high_L_fails_X

/-- Bridge helper: map congruence. (Alias of
    `ac_map_eq_of_pointwise` above in this file — identical
    statement, deduplicated 2026-12-18; name kept.) -/
theorem red4_map_congr (f g : Nat → Rat) (l : List Nat)
    (h : ∀ i ∈ l, f i = g i) : l.map f = l.map g :=
  ac_map_eq_of_pointwise f g l h
#print axioms red4_map_congr

/-- Bridge helper: under hF/hH, the §7 measured spec IS the
    additive-model spec-sum (the §9 bridge identity, re-proved
    minimally in red's model). -/
theorem red4_measured_spec_eq_spec_sum (st : ACState) (F Hf : Nat → ACTask)
    (σ : ACTask → Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hF : ∀ i ∈ acBundle, σ (F i) = acPerf st i)
    (hH : ∀ i ∈ acBundle, σ (Hf i) = st.L) :
    acMeasuredSpec σ (acBundle.map F) (acBundle.map Hf) = acSpecSum st acBundle := by
  have hJF : acFamScore σ (acBundle.map F) = acJ st := by
    show ((acBundle.map F).map σ).sum = (acBundle.map (acPerf st)).sum
    have hmap : (acBundle.map F).map σ = acBundle.map (acPerf st) := by
      rw [List.map_map]
      exact red4_map_congr _ _ _ (fun i hi => hF i hi)
    rw [hmap]
  have hJH : acFamScore σ (acBundle.map Hf) = 9 * st.L := by
    show ((acBundle.map Hf).map σ).sum = 9 * st.L
    have hmap : (acBundle.map Hf).map σ = acBundle.map (fun _ => st.L) := by
      rw [List.map_map]
      exact red4_map_congr _ _ _ (fun i hi => hH i hi)
    rw [hmap]
    have hh := ac_map_const_sum (fun _ : Nat => st.L) acBundle st.L (fun i _ => rfl)
    have hlen : (acBundle.length : Rat) = 9 := by simp [acBundle]
    rw [hlen] at hh
    exact hh
  have hdec := red4_acJ_decomp_unit st hload
  show acFamScore σ (acBundle.map F) - acFamScore σ (acBundle.map Hf)
    = acSpecSum st acBundle
  rw [hJF, hJH]
  grind
#print axioms red4_measured_spec_eq_spec_sum

/-- R24g: hH + hX IS hcover — the old premise, factored. Given the
    bridge identifications (hF, hH), the checker passing (measured
    spec ≤ g) IMPLIES spec-sum ≤ g. Blue's claim "no theorem
    assumes hcover" is true of the LETTER and false of the CONTENT:
    the content of hcover is recovered from hH + hX, and hH is the
    uncheckable identification. The restatement did not eliminate
    hcover; it split it into an uncheckable half (hH) and a
    checkable half (hX, meaningful only given hH). -/
theorem red4_hH_plus_hX_is_hcover (st : ACState) (F Hf : Nat → ACTask)
    (σ : ACTask → Rat) (g : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hF : ∀ i ∈ acBundle, σ (F i) = acPerf st i)
    (hH : ∀ i ∈ acBundle, σ (Hf i) = st.L)
    (hX : acCheckX σ (acBundle.map F) (acBundle.map Hf) g = true) :
    acSpecSum st acBundle ≤ g := by
  have hspec := red4_measured_spec_eq_spec_sum st F Hf σ hload hF hH
  have hX' := (acCheckX_iff σ (acBundle.map F) (acBundle.map Hf) g).mp hX
  rw [hspec] at hX'
  exact hX'.2
#print axioms red4_hH_plus_hX_is_hcover

/-- R24h: the audit gain is NOT invariant under relabelling. One
    relabelling moves the gain from 9 to 0: the gain measures the
    TASK's surface labels as much as the procedure. The
    shortcut-removed variant (same task, shuffled labels) can
    change what the audit measures, so gain comparisons across
    variants are not comparisons of the same quantity. (Blue §10
    concedes relabelling invariance is an engine verification
    check, not a Lean theorem — this is why it matters.) -/
theorem red4_gain_not_invariant_under_relabelling :
    ∃ gspec : ACTask → Nat → Rat, ∃ tspec : Nat → Rat, ∃ t : ACTask,
    ∃ π : ACTask → ACTask,
      acAuditGain gspec tspec t = 9 ∧ acAuditGain gspec tspec (π t) = 0 := by
  refine ⟨fun u _ => if u.rules = [] then (1 : Rat) else 0, fun _ => 0, (⟨[], []⟩ : ACTask),
    fun t => if t.rules = [] then (⟨[0], []⟩ : ACTask) else (⟨[], []⟩ : ACTask), ?_, ?_⟩
  · have hspec : (fun (u : ACTask) (_ : Nat) => if u.rules = [] then (1 : Rat) else 0)
        (⟨[], []⟩ : ACTask) = fun _ => (1 : Rat) := by
      funext i
      simp
    have hg : acGreedyScore (fun u _ => if u.rules = [] then (1 : Rat) else 0)
        (⟨[], []⟩ : ACTask) = 9 := by
      show acJ ⟨0, (fun (u : ACTask) (_ : Nat) => if u.rules = [] then (1 : Rat) else 0)
          (⟨[], []⟩ : ACTask), fun _ => 0⟩ = 9
      rw [hspec, acJ_const_load_zero]
      grind
    have ht : acTemplateScore (fun _ => (0 : Rat)) = 0 := by
      show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
      rw [acJ_const_load_zero]
      grind
    unfold acAuditGain
    rw [hg, ht]
    split <;> grind
  · have hπ : (fun t : ACTask => if t.rules = [] then (⟨[0], []⟩ : ACTask) else (⟨[], []⟩ : ACTask))
        (⟨[], []⟩ : ACTask) = (⟨[0], []⟩ : ACTask) := by
      simp
    have hspec : (fun (u : ACTask) (_ : Nat) => if u.rules = [] then (1 : Rat) else 0)
        (⟨[0], []⟩ : ACTask) = fun _ => (0 : Rat) := by
      funext i
      simp
    have hg : acGreedyScore (fun u _ => if u.rules = [] then (1 : Rat) else 0)
        (⟨[0], []⟩ : ACTask) = 0 := by
      show acJ ⟨0, (fun (u : ACTask) (_ : Nat) => if u.rules = [] then (1 : Rat) else 0)
          (⟨[0], []⟩ : ACTask), fun _ => 0⟩ = 0
      rw [hspec, acJ_const_load_zero]
      grind
    have ht : acTemplateScore (fun _ => (0 : Rat)) = 0 := by
      show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
      rw [acJ_const_load_zero]
      grind
    show acAuditGain (fun u _ => if u.rules = [] then (1 : Rat) else 0)
        (fun _ => (0 : Rat))
        ((fun t : ACTask => if t.rules = [] then (⟨[0], []⟩ : ACTask) else (⟨[], []⟩ : ACTask))
          (⟨[], []⟩ : ACTask)) = 0
    rw [hπ]
    unfold acAuditGain
    rw [hg, ht]
    split <;> grind
#print axioms red4_gain_not_invariant_under_relabelling

/-- R24i: a DISHONEST baseline LOOSENS X. The ideal-reading baseline
    (gain 9) makes a solver with measured spec 5 PASS X, while the
    honest audit (gain 0) makes it FAIL. The audit's corruption
    helps the model pass: the check gets easier exactly when the
    audit is dishonest. Blue's `ac_ideal_reading_width` ("it only
    inflates the width") understates this: the width inflation IS
    the loosening of X, and X is the only model-dependent premise. -/
theorem red4_dishonest_baseline_loosens_X :
    ∃ σ : ACTask → Rat, ∃ F Hf : List ACTask,
      acCheckX σ F Hf 9 = true ∧ acCheckX σ F Hf 0 = false := by
  have hspec : acMeasuredSpec (fun t => if t.rules = [] then (1 : Rat) else 0)
      (List.replicate 5 ⟨[], []⟩) (List.replicate 5 ⟨[0], []⟩) = 5 := by
    show acFamScore (fun t => if t.rules = [] then (1 : Rat) else 0)
        (List.replicate 5 ⟨[], []⟩) -
      acFamScore (fun t => if t.rules = [] then (1 : Rat) else 0)
        (List.replicate 5 ⟨[0], []⟩) = 5
    rw [acFamScore_replicate, acFamScore_replicate]
    simp <;> grind
  refine ⟨fun t => if t.rules = [] then (1 : Rat) else 0,
    List.replicate 5 ⟨[], []⟩, List.replicate 5 ⟨[0], []⟩, ?_, ?_⟩
  · rw [acCheckX_iff]
    constructor <;> rw [hspec] <;> grind
  · unfold acCheckX
    apply decide_eq_false
    intro h
    obtain ⟨_, hhi⟩ := h
    rw [hspec] at hhi
    grind
#print axioms red4_dishonest_baseline_loosens_X


/-! ## §R25. The BRIDGE, attacked directly (Round 4,
    manager-directed target 2).

    Blue's `lean/Bridge.lean` LANDED mid-round (2026-12-09 02:54 UTC;
    red's own compile: exit 0, 0 errors, 0 sorryAx, 34 theorems).
    §R20 proved no bridge FUNCTION exists (engine gain alone does
    not determine Lean gain); §R25 attacks the bridge blue BUILT,
    in Lean, using blue's own BG definitions copied VERBATIM below
    (`BGState`, `bgPerf`, `bgScore`, `bgBundle`, `bgJ`, `BGTask`,
    `bgGreedyState`, `bgTemplateState`, `bgGreedyScore`,
    `bgTemplateScore`, `bgAuditGain`, `bgSpecOf`, `bgListMaxNat`,
    `bgEngGain`, `bgGreedyJoint`, `bgTemplateJoint`,
    `bgBundleGainOf`).

    WHAT BLUE DID: the conversion rests on the identification
    `bgSpecOf k n = k/n` (a DEFINITION) plus the premises `hG`/`hT`
    (`gspec (T i) i = bgSpecOf (gk i) (nk i)` — the baseline's Lean
    spec IS the engine's rules-share) and, for the keystone
    `bg_pin_from_engine_gain`, the premise `hcover:
    bgSpecSum ≤ bgBundleGainOf`.

    RESULTS (all compiled, 0 `sorryAx`):
    * R25a: the IDENTIFICATION FAILS — a legitimate baseline with
      Lean spec 1 per capability has `bgSpecOf 0 3 = 0`, so premise
      hG is false for it. The identification is a stipulation, not
      a property: it holds only for baselines whose Lean spec
      already equals the engine's rules-share. A baseline that
      scores by a different channel (a rule the engine counts
      differently, a non-rule signal) breaks it.
    * R25b: the keystone WITHOUT hcover is FALSE. With zero
      baselines, unit loads, specs ≥ 0, engine gains ≤ 0, and
      hG/hT holding, the pin conclusion is false (J = 900,
      9L = 0). The keystone's content is hcover, again — the same
      premise R18b flagged, now inside the bridge.
    * R25c: bundle gain ≠ single-task gain (non-constant T). With
      nine DISTINCT capability-tasks, the bundle gain is 9 while
      the single-task audit gain on T 0 is 1. `bg_bundle_gain_of_
      const` is true but DEGENERATE — it needs all nine
      capability-tasks to be the SAME task, and the program's nine
      capabilities are distinct tasks. The bundle gain measures
      nine tasks; the audit gain measures one.
    * R25d: STRENGTHENING WIDENS the pin. Adding a baseline to the
      audit (from [0] to [0, 3]) moves the engine gain from 0 to 1
      — and the pin's width with it. `bgEngGain_mono` ("adding
      baselines only raises gain") is true, and its gloss hides
      that a stronger audit WEAKENS the pin toward vacuity: the
      better the audit, the less the pin says. Strengthening the
      audit and strengthening the conclusion pull in opposite
      directions.

    WHAT RED COULD NOT BREAK (stated plainly):
    * R20a is NOT contradicted by Bridge.lean: the bridge is not a
      function of engine gain alone; it assumes the identification
      + hcover as premises. R25a–R25b attack those premises, not
      the theorems that assume them.
    * `bg_conversion`, `bg_pin_engine_units`,
      `bg_pin_from_engine_gain`, `bg_bundle_gain_nine`,
      `bg_bundle_gain_uniform`, `bg_bundle_gain_of_const` AS
      STATED — all true. The attacks are on the premises they
      need: the identification (R25a) and hcover (R25b), and on
      the transfer of the const-case lemma to distinct tasks
      (R25c) and the direction of strengthening (R25d).
    * The Python-float vs exact-Rat rounding divergence (noted as
      open in §R20) remains unformalised — open, not claimed.
-/

/-- Blue's Bridge state (verbatim). -/
structure BGState where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat

/-- Blue's Bridge performance (verbatim). -/
def bgPerf (st : BGState) (i : Nat) : Rat := st.load i * st.L + st.spec i

/-- Blue's Bridge joint score (verbatim). -/
def bgScore (st : BGState) (idxs : List Nat) : Rat := (idxs.map (bgPerf st)).sum

/-- Blue's Bridge bundle (verbatim). -/
def bgBundle : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- Blue's Bridge joint score (verbatim). -/
def bgJ (st : BGState) : Rat := bgScore st bgBundle

/-- Blue's Bridge task (verbatim). -/
structure BGTask where
  rules : List Nat
  ideal : List Nat

/-- Blue's Bridge greedy state (verbatim). -/
def bgGreedyState (gspec : BGTask → Nat → Rat) (t : BGTask) : BGState :=
  ⟨0, gspec t, fun _ => 0⟩

/-- Blue's Bridge template state (verbatim). -/
def bgTemplateState (tspec : Nat → Rat) : BGState :=
  ⟨0, tspec, fun _ => 0⟩

/-- Blue's Bridge greedy score (verbatim). -/
def bgGreedyScore (gspec : BGTask → Nat → Rat) (t : BGTask) : Rat :=
  bgJ (bgGreedyState gspec t)

/-- Blue's Bridge template score (verbatim). -/
def bgTemplateScore (tspec : Nat → Rat) : Rat :=
  bgJ (bgTemplateState tspec)

/-- Blue's Bridge single-task audit gain (verbatim). -/
def bgAuditGain (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (t : BGTask) : Rat :=
  if bgTemplateScore tspec ≤ bgGreedyScore gspec t then bgGreedyScore gspec t
  else bgTemplateScore tspec

/-- Blue's Bridge per-capability spec identification (verbatim). -/
def bgSpecOf (k n : Nat) : Rat := if n = 0 then 0 else (k : Rat) / (n : Rat)

/-- Blue's Bridge list max (verbatim). -/
def bgListMaxNat : List Nat → Nat := List.foldr max 0

/-- Blue's Bridge engine gain (verbatim). -/
def bgEngGain (ks : List Nat) (n : Nat) : Rat :=
  if n = 0 then 0 else (bgListMaxNat ks : Rat) / (n : Rat)

/-- Blue's Bridge greedy bundle total (verbatim). -/
def bgGreedyJoint (gspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i => gspec (T i) i)).sum

/-- Blue's Bridge template bundle total (verbatim). -/
def bgTemplateJoint (tspec : Nat → Rat) : Rat :=
  (bgBundle.map tspec).sum

/-- Blue's Bridge bundle gain (verbatim). -/
def bgBundleGainOf (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (T : Nat → BGTask) : Rat :=
  max (bgGreedyJoint gspec T) (bgTemplateJoint tspec)

/-- R25a: the IDENTIFICATION FAILS. A legitimate baseline with Lean
    spec 1 per capability has `bgSpecOf 0 3 = 0`, so premise hG is
    false for it. The identification is a stipulation, not a
    property: it holds only for baselines whose Lean spec already
    equals the engine's rules-share. -/
theorem red4_bridge_identification_fails :
    ∃ gspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask, ∃ gk nk : Nat → Nat,
      (∀ i ∈ bgBundle, gspec (T i) i = 1) ∧
      (∀ i ∈ bgBundle, bgSpecOf (gk i) (nk i) = 0) := by
  refine ⟨fun _ _ => 1, fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 3, ?_, ?_⟩
  · intro i _; rfl
  · intro i _
    show bgSpecOf 0 3 = 0
    simp [bgSpecOf] <;> grind
#print axioms red4_bridge_identification_fails

/-- R25b: the keystone WITHOUT hcover is FALSE. With zero baselines,
    unit loads, specs ≥ 0, engine gains ≤ 0, and hG/hT holding, the
    pin conclusion is false (J = 900, 9L = 0). The keystone's
    content is hcover, again — the same premise R18b flagged, now
    inside the bridge. -/
theorem red4_bridge_pin_without_hcover_false :
    ∃ st : BGState, ∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ T : Nat → BGTask, ∃ gk tk nk : Nat → Nat, ∃ εe : Rat,
    (∀ i ∈ bgBundle, st.load i = 1) ∧
    (∀ i ∈ bgBundle, 0 ≤ st.spec i) ∧
    (∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i)) ∧
    (∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i)) ∧
    (∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) ≤ εe ∧
      bgEngGain [tk i] (nk i) ≤ εe) ∧
    ¬ (bgJ st - εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, fun _ _ => 0, fun _ => 0,
    fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 0, fun _ => 3, 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    have hgain : bgEngGain [0] 3 = 0 := by simp [bgEngGain, bgListMaxNat] <;> grind
    show bgEngGain [0] 3 ≤ (0 : Rat) ∧ bgEngGain [0] 3 ≤ 0
    rw [hgain]
    constructor <;> grind
  · intro h
    obtain ⟨h1, _⟩ := h
    have hJ : bgJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
      simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
    rw [hJ] at h1
    grind
#print axioms red4_bridge_pin_without_hcover_false

/-- R25c: bundle gain ≠ single-task gain (non-constant T). With nine
    DISTINCT capability-tasks, the bundle gain is 9 while the
    single-task audit gain on T 0 is 1. `bg_bundle_gain_of_const`
    is true but DEGENERATE — it needs all nine capability-tasks to
    be the SAME task, and the program's nine capabilities are
    distinct tasks. -/
theorem red4_bundle_gain_not_single_task :
    ∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat, ∃ T : Nat → BGTask,
      bgBundleGainOf gspec tspec T = 9 ∧ bgAuditGain gspec tspec (T 0) = 1 := by
  refine ⟨fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0, fun _ => 0,
    fun i : Nat => (⟨[i], []⟩ : BGTask), ?_, ?_⟩
  · have hG : bgGreedyJoint (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
        (fun i : Nat => (⟨[i], []⟩ : BGTask)) = 9 := by
      show (bgBundle.map (fun i => (if (⟨[i], []⟩ : BGTask).rules = [i] then (1 : Rat) else 0))).sum = 9
      simp [bgBundle] <;> grind
    have hT : bgTemplateJoint (fun _ => (0 : Rat)) = 0 := by
      show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
      simp [bgBundle] <;> grind
    show max (bgGreedyJoint (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
        (fun i : Nat => (⟨[i], []⟩ : BGTask))) (bgTemplateJoint (fun _ => (0 : Rat))) = 9
    rw [hG, hT]
    grind
  · have hg : bgGreedyScore (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
        (⟨[0], []⟩ : BGTask) = 1 := by
      show bgJ ⟨0, (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0) (⟨[0], []⟩ : BGTask),
        fun _ => 0⟩ = 1
      simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
    have ht : bgTemplateScore (fun _ => (0 : Rat)) = 0 := by
      show bgJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
      simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
    show bgAuditGain (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
        (fun _ => (0 : Rat)) (⟨[0], []⟩ : BGTask) = 1
    unfold bgAuditGain
    rw [hg, ht]
    split <;> grind
#print axioms red4_bundle_gain_not_single_task

/-- R25d: STRENGTHENING WIDENS the pin. Adding a baseline to the
    audit (from [0] to [0, 3]) moves the engine gain from 0 to 1 —
    and the pin's width with it. `bgEngGain_mono` is true, and its
    gloss hides that a stronger audit WEAKENS the pin toward
    vacuity: the better the audit, the less the pin says. -/
theorem red4_strengthening_widens_pin :
    ∃ ks ks' : List Nat, ∃ n : Nat,
      (∀ k ∈ ks, k ∈ ks') ∧ bgEngGain ks n = 0 ∧ bgEngGain ks' n = 1 := by
  refine ⟨[0], [0, 3], 3, ?_, ?_, ?_⟩
  · intro k hk
    rw [List.mem_singleton] at hk
    rw [hk]
    simp
  · show bgEngGain [0] 3 = 0
    simp [bgEngGain, bgListMaxNat] <;> grind
  · show bgEngGain [0, 3] 3 = 1
    simp [bgEngGain, bgListMaxNat] <;> grind
#print axioms red4_strengthening_widens_pin


/-! ## §R26. The LANDED strengthened audit, attacked (Round 4,
    manager-directed target 3).

    The strengthened audit LANDED mid-round — `engine/shortcut_audit.py`
    Round 4 (2026-12-09 02:47 UTC): S1 (rule-maximising fill +
    single-cell repair) and S2 (row-major beam-4) added as baselines,
    greedy pin-drop bug fixed, gain still best-rules / rules-total
    over THREE baselines. §R21 formalised the strengthening CLAIM
    before it landed; §R26 formalises the LANDED baselines
    themselves — S1 (`bqS1`: one-pass rule-maximising fill, then
    hill-climbing repair) and S2 (`bqBeamSolve`: beam-4, stable sort
    by rules satisfied, width 4) — in the §R17 Bool model, with the
    engine's exact semantics (candidates [empty, filled] in that
    order, first-best wins ties in the fill, strict improvement
    only in repair, stable sort keeping beam-then-candidate order
    in the beam).

    RESULTS (all compiled, 0 `sorryAx`):
    * R26a (DISCLOSURE — red's witnesses defeated): beam-4 SOLVES
      T₂ AND T₃. R21b's witness (CountEq 2 + NotHas 0 + NotHas 1)
      and R21d's witness (CountEq 2 + NotHas 0 + NotHas 3) both
      fall to the landed beam-4: the beam keeps the one-true partial
      drawing alive through the tie (it is never worse than empty)
      and the second true completes the count. R21b's interpretation
      as a claim about the landed audit is WITHDRAWN (its Lean
      theorem stands about its formalised hill-audit); R21d's
      witness is likewise defeated as a claim about the landed
      audit. The landed audit is genuinely stronger than §R21
      assumed — recorded, not hidden.
    * R26b (MAIN): the LANDED audit still misses W4 — ([NotHas 1,
      CountEq 4], n = 5), solution [true, false, true, true, true]
      — while brute force solves it. EVERY baseline in the landed
      audit scores 0 on W4: transcription, FirstK, memorised
      template, hill-climbing, S1 (fill+repair), and beam-4. The
      mechanism is the beam's tie-breaking: at every step all
      prefixes tie at 1 rule (only NotHas 1 is satisfiable early,
      by the prefixes with cell 1 false), and the stable sort
      keeps the four `[false, false, …]` prefixes ahead of the
      solution prefix `[true, false, true, true]`, which is pruned
      at cell 3 — after which no surviving prefix can reach count
      4. The audit's strength is a width parameter, not a
      principle: see R26c.
    * R26c: WIDTH-dependence. Beam-8 SOLVES W4 (same task, wider
      beam). The miss is a parameter choice: width 4 prunes the
      solution prefix, width 8 keeps it. Every width has its own
      witness (the same construction with more cells pushes the
      solution prefix further down the tie order) — the general
      "for every width w there is a task beam-w misses" is OPEN,
      not proved here; only the width-4 miss and the width-8
      solve are proved.

    WHAT THIS DOES AND DOES NOT SHOW: it refutes "the landed audit
    gain dominates local search" for the concrete local-search
    procedures defined here (S1, beam-4, hill), and it exhibits the
    iteration pattern one step further (strengthen → new witness
    W4). It does NOT prove that NO finite baseline set can be
    complete — that claim is FALSE as stated (see §R21). The
    honest dilemma stands: a baseline set containing a complete
    solver flags everything (vacuous audit), and every concrete
    incomplete set exhibited so far misses a task.
-/

/-- Stable insertion of a drawing into a list sorted DESCENDING by
    rules satisfied: the new drawing goes AFTER all drawings with
    score ≥ its score (ties keep their existing order — the
    engine's stable sort). -/
def bqInsertByScore (rs : List BqRule) (d : BqDrawing) : List BqDrawing → List BqDrawing
  | [] => [d]
  | e :: es => if bqCountSat rs d ≤ bqCountSat rs e then e :: bqInsertByScore rs d es
               else d :: e :: es

/-- Stable sort descending by rules satisfied (insertion sort,
    left fold — preserves the original order among ties). -/
def bqSortByScore (rs : List BqRule) (ds : List BqDrawing) : List BqDrawing :=
  ds.foldl (fun acc d => bqInsertByScore rs d acc) []

/-- One beam step of width `w`: extend every beam drawing with both
    candidates, sort stably by rules satisfied, keep the first `w`. -/
def bqBeamStepW (w : Nat) (rs : List BqRule) (beam : List BqDrawing) : List BqDrawing :=
  (bqSortByScore rs (beam.flatMap (fun d => [d ++ [false], d ++ [true]]))).take w

/-- Beam search of width `w`: `n` steps from the single empty
    partial drawing. -/
def bqBeamW (w : Nat) (rs : List BqRule) (n : Nat) : List BqDrawing :=
  (List.range n).foldl (fun beam _ => bqBeamStepW w rs beam) [[]]

/-- The beam solver of width `w`: best final drawing (first of the
    beam), or the empty drawing if the beam is empty. -/
def bqBeamSolveW (w : Nat) (n : Nat) (rs : List BqRule) : BqDrawing :=
  match bqBeamW w rs n with
  | [] => List.replicate n false
  | d :: _ => d

/-- The LANDED S2 baseline: beam-4 (the engine's `width = 4`). -/
def bqBeamSolve : Nat → List BqRule → BqDrawing := bqBeamSolveW 4

/-- One fill step (engine S1's first half): at the next cell keep
    the FIRST candidate maximising rules satisfied on the partial
    drawing — ties keep `false` (empty is the first candidate). -/
def bqFillStep (rs : List BqRule) (d : BqDrawing) : BqDrawing :=
  if bqCountSat rs (d ++ [true]) > bqCountSat rs (d ++ [false]) then d ++ [true]
  else d ++ [false]

/-- One-pass rule-maximising fill, row-major (engine S1's fill). -/
def bqFill (rs : List BqRule) (n : Nat) : BqDrawing :=
  (List.range n).foldl (fun d _ => bqFillStep rs d) []

/-- The LANDED S1 baseline: rule-maximising fill, then
    hill-climbing repair (strict improvement only). -/
def bqS1 (n : Nat) (rs : List BqRule) : BqDrawing :=
  bqHill (n + 1) rs (bqFill rs n)

/-- The LANDED strengthened audit gain (Round 4 engine): the Round 3
    gain maxed with the hill-climbing baseline, S1, and beam-4. -/
def aqAuditGainLanded (fam : List AqTask) : Rat :=
  max (aqAuditGain fam)
    (max (aqFamScore bqHillSolve fam)
      (max (aqFamScore bqS1 fam) (aqFamScore bqBeamSolve fam)))

/-- Witness W4: NotHas 1 + CountEq 4, n = 5. Solution
    [true, false, true, true, true]. Found by exhaustive search
    over rule sets (Python model of the exact S1/S2 semantics):
    the minimal n (no witness exists at n = 4) where every
    procedure misses but brute force solves. -/
def aqW4 : AqTask := ([.NotHas 1, .CountEq 4], 5)

/-- R26a (DISCLOSURE): beam-4 SOLVES T₂ and T₃ — red's §R21
    witnesses are defeated by the landed beam-4. The beam keeps
    the one-true partial drawing alive through the tie and the
    second true completes the count. R21b's and R21d's
    interpretations as claims about the LANDED audit are
    withdrawn; their Lean theorems stand about the formalised
    hill-audit only. -/
theorem red4_beam_solves_T2_T3 :
    aqScore bqBeamSolve aqT2 = 1 ∧ aqScore bqBeamSolve aqT3 = 1 := by
  exact ⟨by decide, by decide⟩
#print axioms red4_beam_solves_T2_T3

/-- R26b (MAIN): the LANDED audit still misses W4. Transcription,
    FirstK, memorised template, hill-climbing, S1, and beam-4 ALL
    score 0 on ([NotHas 1, CountEq 4], 5), while brute force
    scores 1. The strengthened audit, strengthened with the
    landed local-search baselines, still misses a task a complete
    search solves. -/
theorem red4_landed_audit_misses_W4 :
    aqAuditGainLanded [aqW4] = 0 ∧ aqScore bqBrute aqW4 = 1 := by
  have v1 : aqScore bqSolveN aqW4 = 0 := by decide
  have v2 : aqScore bqFirstK aqW4 = 0 := by decide
  have v3 : aqScore aqMemBase aqW4 = 0 := by decide
  have v4 : aqScore bqHillSolve aqW4 = 0 := by decide
  have v5 : aqScore bqS1 aqW4 = 0 := by decide
  have v6 : aqScore bqBeamSolve aqW4 = 0 := by decide
  have vb : aqScore bqBrute aqW4 = 1 := by decide
  have e1 : aqFamScore bqSolveN [aqW4] = 0 := by simp [aqFamScore, v1] <;> grind
  have e2 : aqFamScore bqFirstK [aqW4] = 0 := by simp [aqFamScore, v2] <;> grind
  have e3 : aqFamScore aqMemBase [aqW4] = 0 := by simp [aqFamScore, v3] <;> grind
  have e4 : aqFamScore bqHillSolve [aqW4] = 0 := by simp [aqFamScore, v4] <;> grind
  have e5 : aqFamScore bqS1 [aqW4] = 0 := by simp [aqFamScore, v5] <;> grind
  have e6 : aqFamScore bqBeamSolve [aqW4] = 0 := by simp [aqFamScore, v6] <;> grind
  refine ⟨?_, vb⟩
  show max (max (aqFamScore bqSolveN [aqW4])
      (max (aqFamScore bqFirstK [aqW4]) (aqFamScore aqMemBase [aqW4])))
    (max (aqFamScore bqHillSolve [aqW4])
      (max (aqFamScore bqS1 [aqW4]) (aqFamScore bqBeamSolve [aqW4]))) = 0
  rw [e1, e2, e3, e4, e5, e6] <;> grind
#print axioms red4_landed_audit_misses_W4

/-- R26c: WIDTH-dependence. Beam-8 SOLVES W4 — the same task the
    width-4 beam misses. The miss is a parameter choice, not a
    principle: widening the beam is another ad-hoc strengthening,
    and every width has its own witness (open in general; only
    the width-4 miss and width-8 solve are proved here). -/
theorem red4_beam_width_eight_solves_W4 :
    aqScore (bqBeamSolveW 8) aqW4 = 1 := by decide
#print axioms red4_beam_width_eight_solves_W4


/-! ## §R27. hH — the held-out premise, attacked on BOTH options (Round 5,
    manager-directed target 1).

    NOTE (added at delivery): blue's Round 5 work HAS since landed —
    `lean/AuditConditional.lean` is now 89 theorems, `lean/Bridge.lean`
    53, and the engine HAS held-out measurement (`engine/held_out.py`).
    §R27 was written against the Round 4 restatement AS IT STOOD when
    red checked it (before blue's landing, ~03:51 UTC), on both
    branches of the Round 5 task — and the new blue work CONFIRMS the
    core charges rather than refuting them (manager-verified 06:27 EET:
    the Round 4 pin is circular; `ac5_latent_not_identified` /
    `ac5_hH_load_bearing` prove no measurable premise can replace hH).
    A fresh red pass on the NEW blue statements is still required;
    nothing here assumes them.

    (a) HELD-OUT FORMALISATION: no held-out family is measured by
    the engine, and any formalisation purely in measured totals is
    blind to latent L (R27b); list-disjointness of families is not
    schema-disjointness (R27a); hH fails on the solver's VALUES
    even for schema-disjoint families (R27f); with an EMPTY
    held-out family (the engine's actual state) X collapses to
    "issued total ≤ g" and the pin certifies L = 0 (R27e).
    (b) RESTATED PIN WITH hH NAMED: the tautology charge is pressed
    to a BICONDITIONAL (R27c: hH + hX ↔ hcover given hF — the
    factorisation is exact, not a paraphrase); X ranks L BACKWARDS
    (R27d: the zero-L solver passes X with measured L 900 while a
    positive-L solver fails it). R24a/R24b/R24c/R24f/R24g/R24i are
    thereby strengthened, not merely repeated.

    WHAT RED COULD NOT BREAK (stated plainly): `ac_restated_pin`,
    `ac_restated_ranking`, `ac_pin_checkable`, `ac_family_ac_bridge`,
    `acCheckX_iff` AS STATED — all true. The attacks are on what the
    statements MEAN and on the premises they need (hH), exactly as
    in Round 4. If blue lands a Round 5 restatement, §R27 must be
    re-checked against it; nothing here assumes it.
-/


/-- Helper: a spec-sum is non-negative when every spec is.
    (Alias of `red4_acSpecSum_nonneg` above in this file —
    identical statement, deduplicated 2026-12-18; name kept.) -/
theorem red5_specSum_nonneg (st : ACState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 0 ≤ st.spec i) :
    0 ≤ acSpecSum st idxs :=
  red4_acSpecSum_nonneg st idxs h
#print axioms red5_specSum_nonneg

/-- R27b: hH is the SOLE distinguisher. Two states — L = 0 with
    spec 100 per capability, and L = 100 with spec 0 — have
    IDENTICAL performance (100) on every task, so the SAME solver
    σ ≡ 100 measures both of them on the issued family (hF holds
    for both), passes X with g = 0 for both, and satisfies hH for
    the L = 100 state while FAILING hH for the L = 0 state. Every
    premise stated in measured quantities is identical for the two
    states; only the uncheckable hH separates them. -/
theorem red5_hH_sole_distinguisher :
    ∃ st₀ st₁ : ACState, ∃ σ : ACTask → Rat, ∃ F Hf : Nat → ACTask, ∃ g : Rat,
      st₀.L = 0 ∧ st₁.L = 100 ∧
      (∀ i ∈ acBundle, st₀.load i = 1) ∧
      (∀ i ∈ acBundle, st₁.load i = 1) ∧
      (∀ i ∈ acBundle, σ (F i) = acPerf st₀ i) ∧
      (∀ i ∈ acBundle, σ (F i) = acPerf st₁ i) ∧
      acCheckX σ (acBundle.map F) (acBundle.map Hf) g = true ∧
      (∀ i ∈ acBundle, σ (Hf i) = st₁.L) ∧
      ¬ (∀ i ∈ acBundle, σ (Hf i) = st₀.L) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, ⟨100, fun _ => 0, fun _ => 1⟩,
    fun _ => 100, fun _ => ⟨[], []⟩, fun _ => ⟨[0], []⟩, 0,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i _
    show (100 : Rat) = (1 : Rat) * 0 + 100
    grind
  · intro i _
    show (100 : Rat) = (1 : Rat) * 100 + 0
    grind
  · have hF900 : acFamScore (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) = 900 := by
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    have hH900 : acFamScore (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900 := by
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    have hspec0 : acMeasuredSpec (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask)))
        (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 0 := by
      show acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) -
        acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 0
      rw [hF900, hH900]
      grind
    rw [acCheckX_iff]
    constructor <;> rw [hspec0] <;> grind
  · intro i _
    show (100 : Rat) = 100
    grind
  · intro h
    have h0 := h 0 (by simp [acBundle])
    change (100 : Rat) = 0 at h0
    exact absurd h0 (by decide)
#print axioms red5_hH_sole_distinguisher

/-- R27c: hH + hX IS hcover — the BICONDITIONAL. Given the bridge
    identifications (hF, hH) and non-negative specs, the checker
    passing is EQUIVALENT to spec-sum ≤ g. The restatement did not
    eliminate hcover; it factored it, and the factorisation is
    exact: hX is hcover in measured clothing. -/
theorem red5_hH_plus_hX_iff_hcover (st : ACState) (F Hf : Nat → ACTask)
    (σ : ACTask → Rat) (g : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hF : ∀ i ∈ acBundle, σ (F i) = acPerf st i)
    (hH : ∀ i ∈ acBundle, σ (Hf i) = st.L)
    (hspec0 : ∀ i ∈ acBundle, 0 ≤ st.spec i) :
    (acCheckX σ (acBundle.map F) (acBundle.map Hf) g = true) ↔
      acSpecSum st acBundle ≤ g := by
  have hspec := red4_measured_spec_eq_spec_sum st F Hf σ hload hF hH
  have hS0 := red5_specSum_nonneg st acBundle hspec0
  rw [acCheckX_iff, hspec]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨hS0, h⟩
#print axioms red5_hH_plus_hX_iff_hcover

/-- R27d: X ranks L BACKWARDS. The zero-L performance solver
    (R24c) passes X with g = 0 while its measured L is 900, and a
    solver with measured L 1 fails X with g = 0. X's verdict is
    anti-correlated with L: it passes the model with no latent
    ability and fails one with positive measured ability. -/
theorem red5_X_ranks_L_backwards :
    ∃ σlo σhi : ACTask → Rat, ∃ Flo Hflo Fhi Hfhi : List ACTask,
      acCheckX σlo Flo Hflo 0 = true ∧ acCheckX σhi Fhi Hfhi 0 = false ∧
      acMeasuredL σlo Hflo = 900 ∧ acMeasuredL σhi Hfhi = 1 := by
  refine ⟨fun _ => 100, fun t => if t.rules = [] then (2 : Rat) else 1,
    acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask)),
    acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask)),
    List.replicate 1 ⟨[], []⟩, List.replicate 1 ⟨[0], []⟩, ?_, ?_, ?_, ?_⟩
  · have hF900 : acFamScore (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) = 900 := by
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    have hH900 : acFamScore (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900 := by
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    have hspec0 : acMeasuredSpec (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask)))
        (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 0 := by
      show acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) -
        acFamScore (fun _ : ACTask => (100 : Rat)) (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 0
      rw [hF900, hH900]
      grind
    rw [acCheckX_iff]
    constructor <;> rw [hspec0] <;> grind
  · have hF : acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
        (List.replicate 1 ⟨[], []⟩) = 2 := by
      rw [acFamScore_replicate] <;> simp <;> grind
    have hH : acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
        (List.replicate 1 ⟨[0], []⟩) = 1 := by
      rw [acFamScore_replicate] <;> simp <;> grind
    have hspec : acMeasuredSpec (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
        (List.replicate 1 ⟨[], []⟩) (List.replicate 1 ⟨[0], []⟩) = 1 := by
      show acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
          (List.replicate 1 ⟨[], []⟩) -
        acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
          (List.replicate 1 ⟨[0], []⟩) = 1
      rw [hF, hH]
      grind
    unfold acCheckX
    apply decide_eq_false
    intro h
    obtain ⟨_, hhi⟩ := h
    rw [hspec] at hhi
    grind
  · show acFamScore (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900
    rw [acFamScore_const]
    have hlen : (((acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
      simp [acBundle]
    rw [hlen]
    grind
  · show acFamScore (fun t : ACTask => if t.rules = [] then (2 : Rat) else 1)
        (List.replicate 1 ⟨[0], []⟩) = 1
    rw [acFamScore_replicate] <;> simp <;> grind
#print axioms red5_X_ranks_L_backwards

/-- R27e: with NO held-out measurement (Hf = [], as in the engine,
    which performs none), the measured L is 0, the measured spec
    is the issued total, and X is just "issued total ≤ g". The
    restated pin then "pins" the held-out total at 0 whatever the
    model: the premise X is vacuous-in-form and the conclusion is
    about an empty family. -/
theorem red5_empty_heldout (σ : ACTask → Rat) (F : List ACTask) (g ε : Rat) :
    acMeasuredL σ [] = 0 ∧ acMeasuredSpec σ F [] = acFamScore σ F ∧
    (acCheckX σ F [] g = true ↔
      0 ≤ acFamScore σ F ∧ acFamScore σ F ≤ g) ∧
    (acFamScore σ F - ε ≤ acMeasuredL σ [] ∧
      acMeasuredL σ [] ≤ acFamScore σ F ↔
      acFamScore σ F ≤ ε ∧ 0 ≤ acFamScore σ F) := by
  have hL : acMeasuredL σ [] = 0 := by simp [acMeasuredL, acFamScore]
  have hS : acMeasuredSpec σ F [] = acFamScore σ F := by
    show acFamScore σ F - acFamScore σ [] = acFamScore σ F
    simp [acFamScore] <;> grind
  refine ⟨hL, hS, ?_, ?_⟩
  · rw [acCheckX_iff, hS]
  · rw [hL]
    constructor
    · intro h; exact ⟨by grind, by grind⟩
    · intro h; exact ⟨by grind, by grind⟩
#print axioms red5_empty_heldout

/-- R27a: SCHEMA LEAK across LIST-DISJOINT families. The issued
    family (K copies of ⟨[1,2],[]⟩) and the held-out family (K
    copies of ⟨[1,3],[]⟩) share NO task — every issued task is
    absent from the held-out family — yet they share the schema
    (first rule 1), and the one-rule schema solver scores K on
    both, passes X with g = 0, and reads measured L = K. List
    disjointness is not schema disjointness: the formalisation
    that checks "no shared task" cannot see the shared schema. -/
theorem red5_schema_leak_list_disjoint (K : Nat) :
    ∃ σ : ACTask → Rat, ∃ F Hf : List ACTask,
      (∀ t ∈ F, t ∉ Hf) ∧
      acCheckX σ F Hf 0 = true ∧ acMeasuredL σ Hf = (K : Rat) := by
  refine ⟨fun t => if t.rules.head? = some 1 then (1 : Rat) else 0,
    List.replicate K ⟨[1, 2], []⟩, List.replicate K ⟨[1, 3], []⟩, ?_, ?_, ?_⟩
  · intro t ht
    rw [List.mem_replicate] at ht
    obtain ⟨hK, rfl⟩ := ht
    rw [List.mem_replicate]
    intro h
    obtain ⟨_, heq⟩ := h
    have hne : ([1, 2] : List Nat) ≠ [1, 3] := by decide
    exact hne (congrArg ACTask.rules heq)
  · have hF : acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
        (List.replicate K (⟨[1, 2], []⟩ : ACTask)) = (K : Rat) := by
      rw [acFamScore_replicate] <;> simp <;> grind
    have hH : acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
        (List.replicate K (⟨[1, 3], []⟩ : ACTask)) = (K : Rat) := by
      rw [acFamScore_replicate] <;> simp <;> grind
    have hspec : acMeasuredSpec (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
        (List.replicate K (⟨[1, 2], []⟩ : ACTask)) (List.replicate K (⟨[1, 3], []⟩ : ACTask)) = 0 := by
      show acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
          (List.replicate K (⟨[1, 2], []⟩ : ACTask)) -
        acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
          (List.replicate K (⟨[1, 3], []⟩ : ACTask)) = 0
      rw [hF, hH]
      grind
    rw [acCheckX_iff]
    constructor <;> rw [hspec] <;> grind
  · show acFamScore (fun t : ACTask => if t.rules.head? = some 1 then (1 : Rat) else 0)
        (List.replicate K (⟨[1, 3], []⟩ : ACTask)) = (K : Rat)
    rw [acFamScore_replicate] <;> simp <;> grind
#print axioms red5_schema_leak_list_disjoint

/-- R27f: hH FAILS for the performance solver EVEN WITH
    schema-disjoint families. The issued tasks (⟨[],[]⟩) and the
    held-out tasks (⟨[0],[]⟩) differ in every rule, yet the solver
    that reports performance (100) on held-out tasks does not
    measure pure L (0) there. Schema disjointness — however it is
    formalised — cannot rescue hH, because hH fails on the
    solver's VALUES, not on the families' overlap. -/
theorem red5_hH_fails_disjoint_families :
    ∃ st : ACState, ∃ σ : ACTask → Rat, ∃ F Hf : Nat → ACTask,
      (∀ i ∈ acBundle, (F i).rules ≠ (Hf i).rules) ∧
      (∀ i ∈ acBundle, st.load i = 1) ∧
      (∀ i ∈ acBundle, 0 ≤ st.spec i) ∧
      (∀ i ∈ acBundle, σ (F i) = acPerf st i) ∧
      ¬ (∀ i ∈ acBundle, σ (Hf i) = st.L) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, fun _ => 100,
    fun _ => ⟨[], []⟩, fun _ => ⟨[0], []⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    show ([] : List Nat) ≠ [0]
    simp
  · intro i _; rfl
  · intro i _; grind
  · intro i _
    show (100 : Rat) = (1 : Rat) * 0 + 100
    grind
  · intro h
    have h0 := h 0 (by simp [acBundle])
    change (100 : Rat) = 0 at h0
    exact absurd h0 (by decide)
#print axioms red5_hH_fails_disjoint_families

/-! ## §R28. The BRIDGE with three baselines (Round 5,
    manager-directed target 2).

    NOTE (added at delivery): blue's Round 5 Bridge HAS since landed
    (`lean/Bridge.lean`, 53 theorems) and — as §R28 demanded — it
    names the spec=share identification as an ASSUMPTION (hG/hT/hL)
    instead of smuggling it in. §R28 was written against the Round 4
    two-baseline file as it stood at check time, and attacks the
    three-baseline bridge blue OWED, using blue's own BG definitions
    plus the third baseline (`bgBundleGainOf3`) as the Round 4 engine
    defines it (greedy + template + local search,
    `engine/shortcut_audit.py: audit_task`). Results:

    * R28a: the identification STILL FAILS for the third baseline
      (same witness shape as R25a — a legitimate baseline with Lean
      spec 1 per capability has `bgSpecOf 0 3 = 0`).
    * R28b: the keystone WITHOUT hcover is STILL FALSE with three
      baselines (J = 900, 9L = 0, all identifications holding,
      all engine gains ≤ 0).
    * R28c: strengthening WIDENS the pin — seed-302 numbers
      (gain 7/9 → 8/9, pin width 7 → 8).
    * R28d: the factor-9 conversion bound FAILS without the
      identification (bundle gain 9, every engine gain 0).
    * R28e: the bridge converts the RAW rules share, but the
      ranking uses CONTENTFUL rules — and the two disagree on
      vacuous satisfaction (CountLe 5 on the empty drawing: raw
      gain 1, contentful gain 0).

    WHAT RED COULD NOT BREAK: `bg_conversion`,
    `bg_pin_engine_units`, `bg_pin_from_engine_gain`,
    `bg_bundle_gain_of_const` AS STATED — all true, conditional on
    the identification + hcover, as in Round 4.
-/


/-- The local-search baseline's bundle total (the THIRD baseline:
    engine Round 4 `local_search_drawing`). -/
def bgLocalJoint (lspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  (bgBundle.map (fun i => lspec (T i) i)).sum

/-- The THREE-baseline bundle gain: the best of greedy, template,
    and local search over the nine capability-tasks. -/
def bgBundleGainOf3 (gspec : BGTask → Nat → Rat) (tspec : Nat → Rat)
    (lspec : BGTask → Nat → Rat) (T : Nat → BGTask) : Rat :=
  max (bgGreedyJoint gspec T) (max (bgTemplateJoint tspec) (bgLocalJoint lspec T))

/-- R28a: the identification STILL FAILS with three baselines. A
    legitimate local-search baseline with Lean spec 1 per
    capability has `bgSpecOf 0 3 = 0`, so the identification
    premise for the third baseline is false for it. Adding a
    baseline adds another identification premise to fail; it does
    not repair the stipulation. -/
theorem red5_bridge3_identification_fails :
    ∃ lspec : BGTask → Nat → Rat, ∃ T : Nat → BGTask, ∃ lk nk : Nat → Nat,
      (∀ i ∈ bgBundle, lspec (T i) i = 1) ∧
      (∀ i ∈ bgBundle, bgSpecOf (lk i) (nk i) = 0) := by
  refine ⟨fun _ _ => 1, fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 3, ?_, ?_⟩
  · intro i _; rfl
  · intro i _
    show bgSpecOf 0 3 = 0
    simp [bgSpecOf] <;> grind
#print axioms red5_bridge3_identification_fails

/-- R28b: the keystone WITHOUT hcover is STILL FALSE with three
    baselines. All three baselines zero, unit loads, specs ≥ 0,
    all three identifications holding, all engine gains ≤ 0 — and
    the pin conclusion is false (J = 900, 9L = 0). The third
    baseline changes nothing: the keystone's content is hcover,
    and hcover is still the premise doing the work. -/
theorem red5_bridge3_pin_without_hcover_false :
    ∃ st : BGState, ∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat,
    ∃ lspec : BGTask → Nat → Rat,
    ∃ T : Nat → BGTask, ∃ gk tk lk nk : Nat → Nat, ∃ εe : Rat,
    (∀ i ∈ bgBundle, st.load i = 1) ∧
    (∀ i ∈ bgBundle, 0 ≤ st.spec i) ∧
    (∀ i ∈ bgBundle, gspec (T i) i = bgSpecOf (gk i) (nk i)) ∧
    (∀ i ∈ bgBundle, tspec i = bgSpecOf (tk i) (nk i)) ∧
    (∀ i ∈ bgBundle, lspec (T i) i = bgSpecOf (lk i) (nk i)) ∧
    (∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) ≤ εe ∧
      bgEngGain [tk i] (nk i) ≤ εe ∧ bgEngGain [lk i] (nk i) ≤ εe) ∧
    ¬ (bgJ st - εe ≤ 9 * st.L ∧ 9 * st.L ≤ bgJ st) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1⟩, fun _ _ => 0, fun _ => 0, fun _ _ => 0,
    fun _ => ⟨[], []⟩, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 3, 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    show (0 : Rat) = bgSpecOf 0 3
    simp [bgSpecOf] <;> grind
  · intro i _
    have hgain : bgEngGain [0] 3 = 0 := by simp [bgEngGain, bgListMaxNat] <;> grind
    show bgEngGain [0] 3 ≤ (0 : Rat) ∧ bgEngGain [0] 3 ≤ 0 ∧ bgEngGain [0] 3 ≤ 0
    rw [hgain]
    exact ⟨by grind, by grind, by grind⟩
  · intro h
    obtain ⟨h1, _⟩ := h
    have hJ : bgJ ⟨0, fun _ => (100 : Rat), fun _ => 1⟩ = 900 := by
      simp [bgJ, bgScore, bgBundle, bgPerf] <;> grind
    rw [hJ] at h1
    grind
#print axioms red5_bridge3_pin_without_hcover_false

/-- R28c: STRENGTHENING WIDENS the pin — seed-302 numbers. The
    Round 3 audit gain on seed 302 was 7/9 (greedy); the Round 4
    local search reaches 8/9. The pin width 9·εe grows 7 → 8.
    Strengthening the audit weakens the pin toward vacuity, in
    the engine's own measured numbers. -/
theorem red5_strengthening_seed302 :
    bgEngGain [7] 9 = 7 / 9 ∧ bgEngGain [7, 8] 9 = 8 / 9 ∧
    9 * bgEngGain [7] 9 < 9 * bgEngGain [7, 8] 9 := by
  have h1 : bgEngGain [7] 9 = 7 / 9 := by
    simp [bgEngGain, bgListMaxNat] <;> grind
  have h2 : bgEngGain [7, 8] 9 = 8 / 9 := by
    simp [bgEngGain, bgListMaxNat] <;> grind
  exact ⟨h1, h2, by rw [h1, h2]; grind⟩
#print axioms red5_strengthening_seed302

/-- R28d: the conversion FAILS without the identification. A
    baseline with bundle joint 9 (spec 1 per capability) has
    every per-task engine gain 0 — so the factor-9 bound
    `bundle gain ≤ 9 · max engine gain` is false (9 ≤ 0 fails)
    the moment the identification premise is dropped. The bound
    is the premise, restated. -/
theorem red5_bridge_bound_fails_without_identification :
    ∃ gspec : BGTask → Nat → Rat, ∃ tspec : Nat → Rat, ∃ T : Nat → BGTask,
    ∃ gk tk nk : Nat → Nat,
      bgBundleGainOf gspec tspec T = 9 ∧
      (∀ i ∈ bgBundle, bgEngGain [gk i] (nk i) = 0 ∧
        bgEngGain [tk i] (nk i) = 0) := by
  refine ⟨fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0,
    fun _ => 0, fun i : Nat => (⟨[i], []⟩ : BGTask),
    fun _ => 0, fun _ => 0, fun _ => 3, ?_, ?_⟩
  · have hG : bgGreedyJoint (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
        (fun i : Nat => (⟨[i], []⟩ : BGTask)) = 9 := by
      show (bgBundle.map (fun i => (if (⟨[i], []⟩ : BGTask).rules = [i] then (1 : Rat) else 0))).sum = 9
      simp [bgBundle] <;> grind
    have hT : bgTemplateJoint (fun _ => (0 : Rat)) = 0 := by
      show (bgBundle.map (fun _ => (0 : Rat))).sum = 0
      simp [bgBundle] <;> grind
    show max (bgGreedyJoint (fun t : BGTask => fun j : Nat => if t.rules = [j] then (1 : Rat) else 0)
        (fun i : Nat => (⟨[i], []⟩ : BGTask))) (bgTemplateJoint (fun _ => (0 : Rat))) = 9
    rw [hG, hT]
    grind
  · intro i _
    have hgain : bgEngGain [0] 3 = 0 := by simp [bgEngGain, bgListMaxNat] <;> grind
    show bgEngGain [0] 3 = 0 ∧ bgEngGain [0] 3 = 0
    rw [hgain]
    constructor <;> grind
#print axioms red5_bridge_bound_fails_without_identification

/-- A rule is CONTENTFULLY satisfied (engine §13.3, Bool model):
    Has/NotHas as evaluated; a global count rule counts only if
    the drawing has a witness cell (a true cell) — the empty
    drawing satisfies CountEq 0 / CountLe k vacuously, with no
    witness, and that satisfaction is not contentful. -/
def bqContentfulEval : BqRule → BqDrawing → Bool
  | .Has i, d => bqEval (.Has i) d
  | .NotHas i, d => bqEval (.NotHas i) d
  | .CountEq k, d => bqEval (.CountEq k) d && (d.any id)
  | .CountLe k, d => bqEval (.CountLe k) d && (d.any id)

/-- Contentful rules satisfied (the ranking tie-break's count). -/
def bqContentSatC (rs : List BqRule) (d : BqDrawing) : Nat :=
  (rs.filter (fun r => bqContentfulEval r d)).length

/-- Decidable contentful satisfaction of a whole rule set. -/
def bqSatisfiesC (rs : List BqRule) (d : BqDrawing) : Bool :=
  rs.all (fun r => bqContentfulEval r d)

/-- Contentful score of a solver on a task. -/
def aqScoreC (s : Nat → List BqRule → BqDrawing) (t : AqTask) : Rat :=
  if bqSatisfiesC t.1 (s t.2 t.1) = true then 1 else 0

/-- Contentful family score. -/
def aqFamScoreC (s : Nat → List BqRule → BqDrawing) (fam : List AqTask) : Rat :=
  (fam.map (aqScoreC s)).sum

/-- The LANDED audit gain, recomputed in CONTENTFUL rules. -/
def aqAuditGainLandedC (fam : List AqTask) : Rat :=
  max (aqFamScoreC bqSolveN fam)
    (max (aqFamScoreC bqFirstK fam)
      (max (aqFamScoreC aqMemBase fam)
        (max (aqFamScoreC bqHillSolve fam)
          (max (aqFamScoreC bqS1 fam) (aqFamScoreC bqBeamSolve fam)))))

/-- R28e: the bridge identifies Lean spec with the RAW rules
    share, but the ranking uses CONTENTFUL rules — and the two
    disagree on vacuous satisfaction. On ([CountLe 5], 3) the
    transcription baseline's all-false drawing satisfies the rule
    (count 0 ≤ 5) with NO witness cell: raw score 1, contentful
    score 0. The landed audit gain is 1 in raw units and 0 in
    contentful units. The bridge's per-capability identity
    (spec = raw share) certifies shortcut capture of 1 for a
    rule no shortcut contentfully captured — the quantity the
    bridge converts is not the quantity the ranking uses. -/
theorem red5_vacuous_rule_raw_vs_contentful :
    aqScore bqSolveN ([.CountLe 5], 3) = 1 ∧
    aqScoreC bqSolveN ([.CountLe 5], 3) = 0 ∧
    bqCountSat [.CountLe 5] (bqSolveN 3 [.CountLe 5]) = 1 ∧
    bqContentSatC [.CountLe 5] (bqSolveN 3 [.CountLe 5]) = 0 ∧
    aqAuditGainLanded [([.CountLe 5], 3)] = 1 ∧
    aqAuditGainLandedC [([.CountLe 5], 3)] = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have v1 : aqScore bqSolveN ([.CountLe 5], 3) = 1 := by decide
    have v2 : aqScore bqFirstK ([.CountLe 5], 3) = 1 := by decide
    have v3 : aqScore aqMemBase ([.CountLe 5], 3) = 1 := by decide
    have v4 : aqScore bqHillSolve ([.CountLe 5], 3) = 1 := by decide
    have v5 : aqScore bqS1 ([.CountLe 5], 3) = 1 := by decide
    have v6 : aqScore bqBeamSolve ([.CountLe 5], 3) = 1 := by decide
    have e1 : aqFamScore bqSolveN [([.CountLe 5], 3)] = 1 := by simp [aqFamScore, v1] <;> grind
    have e2 : aqFamScore bqFirstK [([.CountLe 5], 3)] = 1 := by simp [aqFamScore, v2] <;> grind
    have e3 : aqFamScore aqMemBase [([.CountLe 5], 3)] = 1 := by simp [aqFamScore, v3] <;> grind
    have e4 : aqFamScore bqHillSolve [([.CountLe 5], 3)] = 1 := by simp [aqFamScore, v4] <;> grind
    have e5 : aqFamScore bqS1 [([.CountLe 5], 3)] = 1 := by simp [aqFamScore, v5] <;> grind
    have e6 : aqFamScore bqBeamSolve [([.CountLe 5], 3)] = 1 := by simp [aqFamScore, v6] <;> grind
    show max (max (aqFamScore bqSolveN [([.CountLe 5], 3)])
        (max (aqFamScore bqFirstK [([.CountLe 5], 3)]) (aqFamScore aqMemBase [([.CountLe 5], 3)])))
      (max (aqFamScore bqHillSolve [([.CountLe 5], 3)])
        (max (aqFamScore bqS1 [([.CountLe 5], 3)]) (aqFamScore bqBeamSolve [([.CountLe 5], 3)]))) = 1
    rw [e1, e2, e3, e4, e5, e6] <;> grind
  · have w1 : aqScoreC bqSolveN ([.CountLe 5], 3) = 0 := by decide
    have w2 : aqScoreC bqFirstK ([.CountLe 5], 3) = 0 := by decide
    have w3 : aqScoreC aqMemBase ([.CountLe 5], 3) = 0 := by decide
    have w4 : aqScoreC bqHillSolve ([.CountLe 5], 3) = 0 := by decide
    have w5 : aqScoreC bqS1 ([.CountLe 5], 3) = 0 := by decide
    have w6 : aqScoreC bqBeamSolve ([.CountLe 5], 3) = 0 := by decide
    have f1 : aqFamScoreC bqSolveN [([.CountLe 5], 3)] = 0 := by simp [aqFamScoreC, w1] <;> grind
    have f2 : aqFamScoreC bqFirstK [([.CountLe 5], 3)] = 0 := by simp [aqFamScoreC, w2] <;> grind
    have f3 : aqFamScoreC aqMemBase [([.CountLe 5], 3)] = 0 := by simp [aqFamScoreC, w3] <;> grind
    have f4 : aqFamScoreC bqHillSolve [([.CountLe 5], 3)] = 0 := by simp [aqFamScoreC, w4] <;> grind
    have f5 : aqFamScoreC bqS1 [([.CountLe 5], 3)] = 0 := by simp [aqFamScoreC, w5] <;> grind
    have f6 : aqFamScoreC bqBeamSolve [([.CountLe 5], 3)] = 0 := by simp [aqFamScoreC, w6] <;> grind
    show max (aqFamScoreC bqSolveN [([.CountLe 5], 3)])
        (max (aqFamScoreC bqFirstK [([.CountLe 5], 3)])
          (max (aqFamScoreC aqMemBase [([.CountLe 5], 3)])
            (max (aqFamScoreC bqHillSolve [([.CountLe 5], 3)])
              (max (aqFamScoreC bqS1 [([.CountLe 5], 3)])
                (aqFamScoreC bqBeamSolve [([.CountLe 5], 3)]))))) = 0
    rw [f1, f2, f3, f4, f5, f6] <;> grind
#print axioms red5_vacuous_rule_raw_vs_contentful

/-! ## §R29. The AUDIT GAIN and the beam-width question (Round 5,
    manager-directed target 3).

    NOTE (added at delivery): the engine team HAS since closed the
    seed-317 and W4 misses (lookahead+repair, beam-8, beam-4+repair,
    exhaustive-3000). §R29 was written when `engine/shortcut_audit.py`
    still had S1 + beam-4 only — but R29b/R29c already anticipate
    the fixes: lookahead+repair ITSELF misses, and the UNION audit
    absorbing both fixes still misses. §R29 formalises the
    verification team's X2/X3 strategies
    (`bqLookRepair`, `bqBeam4Repair`, mirroring
    `research/proof-verification/probe-round4-extra.py` S3 + repair
    exactly: top-3 candidates by current score, 1-step lookahead
    key, strict-> first-wins ties, last cell by current score) and
    proves:

    * R29a: lookahead+repair SOLVES ([Has 4, CountEq 3], 7) while
      the LANDED audit gain is 0 — the seed-317 miss, in the Bool
      model, with a solving witness (stronger than 17/19 vs 16/19).
    * R29b: lookahead+repair ITSELF misses ([CountEq 3], 3) while
      brute force solves — the proposed fix is itself incomplete.
    * R29c: the UNION audit (landed + lookahead+repair + beam-8 +
      beam-4+repair) still misses ([Has 4, CountEq 3], 5) while
      brute force solves — absorbing both Round 5 fixes does not
      close the audit.
    * R29d: beam-8 misses W8 = ([NotHas 0, CountEq 5], 6); beam
      widths 1, 2, 4, 16 have witnesses in the same family
      ([NotHas 0, CountEq k], n), n = ⌊log₂ w⌋ + 3.
    * R29e: beam width is NON-MONOTONE — beam-1 SOLVES
      ([Has 2, CountEq 2], 4) while beam-2 MISSES it. "Widen the
      beam" is not a monotone strengthening: a wider beam can LOSE
      a task a narrower beam solves.
    * R29f (PROVED for powers of 2): `red5_beam_width_general_pow2`
      — for EVERY p, beam-(2^p) misses ([CountEq (p+2)], p+2)
      while brute force solves it. The beam invariant
      (`bqBeamW_eq_take_lex`) is that on a CountEq-only task the
      beam is exactly the first 2^p lex prefixes, and the all-true
      prefix is the last one (rank 2^(p+1) - 1), pruned before the
      final cell. The instances above (w = 1, 2, 4, 8, 16) are
      subsumed. Arbitrary widths (not powers of 2) are still open.
-/


/-- 1-step lookahead value of placing `cand` next: the best rules
    satisfied after also filling the following cell either way. -/
def bqLookNext (rs : List BqRule) (d : BqDrawing) (cand : Bool) : Nat :=
  max (bqCountSat rs (d ++ [cand, false])) (bqCountSat rs (d ++ [cand, true]))

/-- The S3 candidates in probe order: [false, true] sorted descending
    by current rules satisfied, stable (ties keep [false, true]). -/
def bqLookOrder (rs : List BqRule) (d : BqDrawing) : List Bool :=
  if bqCountSat rs (d ++ [true]) > bqCountSat rs (d ++ [false]) then [true, false]
  else [false, true]

/-- One S3 lookahead step: the first candidate in probe order with
    maximal lookahead value (last cell: first in probe order, i.e.
    maximal current score). -/
def bqLookStep (rs : List BqRule) (n : Nat) (d : BqDrawing) : BqDrawing :=
  let cs := bqLookOrder rs d
  let pick : Bool :=
    if d.length + 1 = n then cs.head!
    else match cs with
      | [] => false
      | [c] => c
      | c1 :: c2 :: _ => if bqLookNext rs d c2 > bqLookNext rs d c1 then c2 else c1
  d ++ [pick]

/-- S3 lookahead fill: one pass, row-major. -/
def bqLookFill (rs : List BqRule) (n : Nat) : BqDrawing :=
  (List.range n).foldl (fun d _ => bqLookStep rs n d) []

/-- X2: S3 lookahead + single-cell repair (the seed-317 strategy). -/
def bqLookRepair (n : Nat) (rs : List BqRule) : BqDrawing :=
  bqHill (n + 1) rs (bqLookFill rs n)

/-- X3: beam-4 + single-cell repair. -/
def bqBeam4Repair (n : Nat) (rs : List BqRule) : BqDrawing :=
  bqHill (n + 1) rs (bqBeamSolveW 4 n rs)

theorem red5_lookahead_beats_landed_audit :
    aqScore bqLookRepair ([.Has 4, .CountEq 3], 7) = 1 := by decide
#print axioms red5_lookahead_beats_landed_audit

theorem red5_lookahead_misses_count :
    aqScore bqLookRepair ([.CountEq 3], 3) = 0 ∧
    aqScore bqBrute ([.CountEq 3], 3) = 1 := by
  exact ⟨by decide, by decide⟩
#print axioms red5_lookahead_misses_count

theorem red5_union_audit_misses :
    aqScore bqSolveN ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore bqFirstK ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore aqMemBase ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore bqHillSolve ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore bqS1 ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore bqBeamSolve ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore bqLookRepair ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore (bqBeamSolveW 8) ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore bqBeam4Repair ([.Has 4, .CountEq 3], 5) = 0 ∧
    aqScore bqBrute ([.Has 4, .CountEq 3], 5) = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
#print axioms red5_union_audit_misses

theorem red5_beam8_misses_W8 :
    aqScore (bqBeamSolveW 8) ([.NotHas 0, .CountEq 5], 6) = 0 ∧
    aqScore bqBrute ([.NotHas 0, .CountEq 5], 6) = 1 := by
  exact ⟨by decide, by decide⟩
#print axioms red5_beam8_misses_W8

theorem red5_beam_width_nonmonotone :
    aqScore (bqBeamSolveW 1) ([.Has 2, .CountEq 2], 4) = 1 ∧
    aqScore (bqBeamSolveW 2) ([.Has 2, .CountEq 2], 4) = 0 := by
  exact ⟨by decide, by decide⟩
#print axioms red5_beam_width_nonmonotone




theorem red5_landed_gain_zero_X2 :
    aqAuditGainLanded [([.Has 4, .CountEq 3], 7)] = 0 := by
  have v1 : aqScore bqSolveN ([.Has 4, .CountEq 3], 7) = 0 := by decide
  have v2 : aqScore bqFirstK ([.Has 4, .CountEq 3], 7) = 0 := by decide
  have v3 : aqScore aqMemBase ([.Has 4, .CountEq 3], 7) = 0 := by decide
  have v4 : aqScore bqHillSolve ([.Has 4, .CountEq 3], 7) = 0 := by decide
  have v5 : aqScore bqS1 ([.Has 4, .CountEq 3], 7) = 0 := by decide
  have v6 : aqScore bqBeamSolve ([.Has 4, .CountEq 3], 7) = 0 := by decide
  have e1 : aqFamScore bqSolveN [([.Has 4, .CountEq 3], 7)] = 0 := by simp [aqFamScore, v1] <;> grind
  have e2 : aqFamScore bqFirstK [([.Has 4, .CountEq 3], 7)] = 0 := by simp [aqFamScore, v2] <;> grind
  have e3 : aqFamScore aqMemBase [([.Has 4, .CountEq 3], 7)] = 0 := by simp [aqFamScore, v3] <;> grind
  have e4 : aqFamScore bqHillSolve [([.Has 4, .CountEq 3], 7)] = 0 := by simp [aqFamScore, v4] <;> grind
  have e5 : aqFamScore bqS1 [([.Has 4, .CountEq 3], 7)] = 0 := by simp [aqFamScore, v5] <;> grind
  have e6 : aqFamScore bqBeamSolve [([.Has 4, .CountEq 3], 7)] = 0 := by simp [aqFamScore, v6] <;> grind
  show max (max (aqFamScore bqSolveN [([.Has 4, .CountEq 3], 7)])
      (max (aqFamScore bqFirstK [([.Has 4, .CountEq 3], 7)]) (aqFamScore aqMemBase [([.Has 4, .CountEq 3], 7)])))
    (max (aqFamScore bqHillSolve [([.Has 4, .CountEq 3], 7)])
      (max (aqFamScore bqS1 [([.Has 4, .CountEq 3], 7)]) (aqFamScore bqBeamSolve [([.Has 4, .CountEq 3], 7)]))) = 0
  rw [e1, e2, e3, e4, e5, e6] <;> grind
#print axioms red5_landed_gain_zero_X2

/-- R29d (instances): beam widths 1, 2, 4, 16 have witnesses in the
    family ([NotHas 0, CountEq k], n) with n = ⌊log₂ w⌋ + 3 and
    k = n - 1, solution [false, true, …, true]. -/
theorem red5_beam_width_witness_one :
    aqScore (bqBeamSolveW 1) ([.NotHas 0, .CountEq 2], 3) = 0 ∧
    aqScore bqBrute ([.NotHas 0, .CountEq 2], 3) = 1 := by
  exact ⟨by decide, by decide⟩
#print axioms red5_beam_width_witness_one

theorem red5_beam_width_witness_two :
    aqScore (bqBeamSolveW 2) ([.NotHas 0, .CountEq 3], 4) = 0 ∧
    aqScore bqBrute ([.NotHas 0, .CountEq 3], 4) = 1 := by
  exact ⟨by decide, by decide⟩
#print axioms red5_beam_width_witness_two

theorem red5_beam_width_witness_four :
    aqScore (bqBeamSolveW 4) ([.NotHas 0, .CountEq 4], 5) = 0 ∧
    aqScore bqBrute ([.NotHas 0, .CountEq 4], 5) = 1 := by
  exact ⟨by decide, by decide⟩
#print axioms red5_beam_width_witness_four

theorem red5_beam_width_witness_sixteen :
    aqScore (bqBeamSolveW 16) ([.NotHas 0, .CountEq 6], 7) = 0 ∧
    aqScore bqBrute ([.NotHas 0, .CountEq 6], 7) = 1 := by
  exact ⟨by decide, by decide⟩
#print axioms red5_beam_width_witness_sixteen

/-- R29f (mechanism lemma for the general beam-width claim): on a
    CountEq-only task, every prefix SHORTER than the target scores
    0 — the count rule cannot be satisfied early, so at every step
    before the last the beam orders its candidates purely by the
    stable tie order (beam-then-candidate order), never by score.
    This is WHY the solution prefix (last in tie order) is the one
    pruned. The general induction is now proved for powers of 2
    (`bqBeamW_eq_take_lex`, `red5_beam_width_general_pow2`);
    arbitrary widths remain open. -/
theorem red5_countEq_prefix_score_zero (n : Nat) (d : BqDrawing)
    (hm : d.length < n) :
    bqCountSat [.CountEq n] d = 0 := by
  have hle : (d.filter id).length ≤ d.length := List.length_filter_le _ _
  have hne : (d.filter id).length ≠ n := by grind
  have hbe : ((d.filter id).length == n) = false := by
    simp only [Bool.eq_false_iff]
    intro h
    exact hne (beq_iff_eq.mp h)
  simp [bqCountSat, bqEval, hbe]
#print axioms red5_countEq_prefix_score_zero



/-! ## §R29f. General beam-width theorem for powers of 2. -/

/-- Lex-order enumeration of length-m Bool prefixes (false before
    true at each cell). -/
def bqLex : Nat → List BqDrawing
  | 0 => [[]]
  | m + 1 => (bqLex m).flatMap (fun d => [d ++ [false], d ++ [true]])

/-- Every lex prefix has the right length. -/
theorem bqLex_mem_length (m : Nat) (d : BqDrawing) (h : d ∈ bqLex m) :
    d.length = m := by
  induction m generalizing d with
  | zero =>
    simp only [bqLex, List.mem_singleton] at h
    subst h
    rfl
  | succ m ih =>
    have hmem : d ∈ (bqLex m).flatMap (fun e => [e ++ [false], e ++ [true]]) := h
    rw [List.mem_flatMap] at hmem
    obtain ⟨e, he, hd⟩ := hmem
    rw [List.mem_cons] at hd
    rcases hd with hd | hd
    · rw [hd]; simp [List.length_append, ih e he]
    · rw [List.mem_singleton] at hd
      rw [hd]; simp [List.length_append, ih e he]
#print axioms bqLex_mem_length

/-- Lex lists are never empty. -/
theorem bqLex_ne_nil (m : Nat) : bqLex m ≠ [] := by
  induction m with
  | zero => simp [bqLex]
  | succ m ih =>
    show (bqLex m).flatMap (fun d => [d ++ [false], d ++ [true]]) ≠ []
    cases h : bqLex m with
    | nil => exact absurd h ih
    | cons a l =>
      simp
#print axioms bqLex_ne_nil

/-- Insert appends at the end when the new drawing's score is at
    most every score already in the list (stable-sort insertion). -/
theorem bqInsertByScore_append (rs : List BqRule) (d : BqDrawing)
    (acc : List BqDrawing)
    (h : ∀ e ∈ acc, bqCountSat rs d ≤ bqCountSat rs e) :
    bqInsertByScore rs d acc = acc ++ [d] := by
  induction acc with
  | nil => rfl
  | cons e es ih =>
    have he : bqCountSat rs d ≤ bqCountSat rs e := h e (by simp)
    have hr : ∀ x ∈ es, bqCountSat rs d ≤ bqCountSat rs x :=
      fun x hx => h x (by simp [hx])
    show (if bqCountSat rs d ≤ bqCountSat rs e then e :: bqInsertByScore rs d es
      else d :: e :: es) = e :: (es ++ [d])
    rw [ite_eq_left he, ih hr]
#print axioms bqInsertByScore_append

/-- Fold-insertion over a constant-score list appends it. -/
theorem bqSortFoldl_append (rs : List BqRule) (acc ds : List BqDrawing) (c : Nat)
    (hacc : ∀ d ∈ acc, bqCountSat rs d = c)
    (hds : ∀ d ∈ ds, bqCountSat rs d = c) :
    ds.foldl (fun a d => bqInsertByScore rs d a) acc = acc ++ ds := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have hd : bqCountSat rs d = c := hds d (by simp)
    have hins : bqInsertByScore rs d acc = acc ++ [d] := by
      apply bqInsertByScore_append
      intro e he
      simp [hd, hacc e he]
    have hacc' : ∀ x ∈ bqInsertByScore rs d acc, bqCountSat rs x = c := by
      rw [hins]
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hacc x hx
      · rw [List.mem_singleton] at hx; rw [hx]; exact hd
    have hds' : ∀ x ∈ ds, bqCountSat rs x = c := fun x hx => hds x (by simp [hx])
    rw [ih _ hacc' hds', hins]
    simp [List.append_assoc]
#print axioms bqSortFoldl_append

/-- Stable sort by score is the identity on a constant-score list. -/
theorem bqSortByScore_eq_of_const (rs : List BqRule) (ds : List BqDrawing) (c : Nat)
    (h : ∀ d ∈ ds, bqCountSat rs d = c) :
    bqSortByScore rs ds = ds := by
  have hh := bqSortFoldl_append rs [] ds c (fun d hd => absurd hd (by simp)) h
  simpa [bqSortByScore] using hh
#print axioms bqSortByScore_eq_of_const

/-- Doubling take/flatMap: taking 2k elements of the flatMap needs
    only the first k elements of the source list. -/
theorem bqTake_two_mul_flatMap (k : Nat) (l : List BqDrawing) :
    ((l.flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 * k)) =
    ((l.take k).flatMap (fun d => [d ++ [false], d ++ [true]])) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have e1 : ((a :: l).flatMap (fun d => [d ++ [false], d ++ [true]])) =
          [a ++ [false], a ++ [true]] ++
            l.flatMap (fun d => [d ++ [false], d ++ [true]]) := rfl
      rw [e1]
      have e2 : ((a :: l).take (k + 1)).flatMap (fun d => [d ++ [false], d ++ [true]]) =
          [a ++ [false], a ++ [true]] ++
            (l.take k).flatMap (fun d => [d ++ [false], d ++ [true]]) := by
        show ((a :: l.take k).flatMap (fun d => [d ++ [false], d ++ [true]])) = _
        rfl
      rw [e2]
      have htake : (([a ++ [false], a ++ [true]] ++
          l.flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 * (k + 1))) =
        [a ++ [false], a ++ [true]] ++
          (l.flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 * k) := by
        rw [List.take_append]
        have h1 : ([a ++ [false], a ++ [true]] : List BqDrawing).take (2 * (k + 1)) =
            [a ++ [false], a ++ [true]] := by
          apply List.take_of_length_le
          show (2 : Nat) ≤ 2 * (k + 1)
          omega
        have h2 : 2 * (k + 1) - 2 = 2 * k := by omega
        simp only [List.length_cons, List.length_nil]
        rw [h1, h2]
      rw [htake, ih]
#print axioms bqTake_two_mul_flatMap

/-- The all-true prefix is NOT among the first 2^p lex prefixes
    when p < m: it is the last prefix in lex order, and there are
    2^m of them. Proved by induction on m (doubling take lemma in
    the successor case). -/
theorem bqAllTrue_not_mem_take_pow (m p : Nat) (h : p < m) :
    List.replicate m true ∉ (bqLex m).take (2 ^ p) := by
  induction m generalizing p with
  | zero => exact absurd h (by simp)
  | succ m ih =>
    cases p with
    | zero =>
      -- take 1 of the lex list: its first element ends in false.
      have hne : bqLex m ≠ [] := bqLex_ne_nil m
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
      have hflat : bqLex (m + 1) =
          [a ++ [false], a ++ [true]] ++
            l.flatMap (fun d => [d ++ [false], d ++ [true]]) := by
        show (bqLex m).flatMap (fun d => [d ++ [false], d ++ [true]]) = _
        rw [hl]
        rfl
      rw [hflat]
      have htake : (([a ++ [false], a ++ [true]] ++
          l.flatMap (fun d => [d ++ [false], d ++ [true]])).take 1) =
        [a ++ [false]] := by
        rw [List.take_append]
        simp
      rw [htake]
      simp only [List.mem_singleton]
      intro heq
      have hlen : a.length = m := bqLex_mem_length m a (by rw [hl]; simp)
      have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
        List.replicate_succ'
      rw [hrep] at heq
      have happ := List.append_inj heq (by rw [hlen]; simp)
      simp at happ
    | succ p =>
      have hlt : p < m := by omega
      have hih := ih p hlt
      have hdouble : ((bqLex (m + 1)).take (2 ^ (p + 1))) =
          ((bqLex m).take (2 ^ p)).flatMap (fun d => [d ++ [false], d ++ [true]]) := by
        show ((bqLex m).flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 ^ (p + 1)) = _
        have hpow : (2 : Nat) ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ]; grind
        rw [hpow, bqTake_two_mul_flatMap]
      rw [hdouble]
      rw [List.mem_flatMap]
      intro hmem
      obtain ⟨d, hd, hdmem⟩ := hmem
      rw [List.mem_cons] at hdmem
      rcases hdmem with hdmem | hdmem
      · -- d ++ [false] = replicate (m+1) true: impossible (ends false).
        have hlen : d.length = m := bqLex_mem_length m d (by
          exact List.mem_of_mem_take hd)
        have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
          List.replicate_succ'
        rw [hrep] at hdmem
        have happ := List.append_inj hdmem (by rw [hlen]; simp)
        simp at happ
      · -- d ++ [true] = replicate (m+1) true: d is the all-true prefix.
        rw [List.mem_singleton] at hdmem
        have hlen : d.length = m := bqLex_mem_length m d (by
          exact List.mem_of_mem_take hd)
        have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
          List.replicate_succ'
        rw [hrep] at hdmem
        have happ := List.append_inj hdmem (by rw [hlen]; simp)
        exact hih (by rw [happ.1]; exact hd)
#print axioms bqAllTrue_not_mem_take_pow



/-- One beam step unfolds the range fold. -/
theorem bqBeamW_step (w : Nat) (rs : List BqRule) (k : Nat) :
    bqBeamW w rs (k + 1) = bqBeamStepW w rs (bqBeamW w rs k) := by
  show ((List.range (k + 1)).foldl (fun beam _ => bqBeamStepW w rs beam) [[]]) = _
  rw [List.range_succ, List.foldl_append]
  simp [bqBeamW]
#print axioms bqBeamW_step

/-- Insertion preserves membership (as a disjunction). -/
theorem bqInsertByScore_mem_iff (rs : List BqRule) (e : BqDrawing)
    (acc : List BqDrawing) (d : BqDrawing) :
    d ∈ bqInsertByScore rs e acc ↔ d = e ∨ d ∈ acc := by
  induction acc with
  | nil => simp [bqInsertByScore]
  | cons a as ih =>
    by_cases hle : bqCountSat rs e ≤ bqCountSat rs a
    · have hunf : bqInsertByScore rs e (a :: as) = a :: bqInsertByScore rs e as := by
        show (if bqCountSat rs e ≤ bqCountSat rs a then a :: bqInsertByScore rs e as
          else e :: a :: as) = _
        rw [ite_eq_left hle]
      rw [hunf]
      simp only [List.mem_cons, ih]
      grind
    · have hunf : bqInsertByScore rs e (a :: as) = e :: a :: as := by
        show (if bqCountSat rs e ≤ bqCountSat rs a then a :: bqInsertByScore rs e as
          else e :: a :: as) = _
        rw [ite_eq_right hle]
      rw [hunf]
      simp only [List.mem_cons]
#print axioms bqInsertByScore_mem_iff

/-- Fold-insertion preserves membership. -/
theorem bqSortFoldl_mem_iff (rs : List BqRule) (acc ds : List BqDrawing) (d : BqDrawing) :
    d ∈ ds.foldl (fun a e => bqInsertByScore rs e a) acc ↔ d ∈ acc ∨ d ∈ ds := by
  induction ds generalizing acc with
  | nil => simp
  | cons e ds ih =>
    simp only [List.foldl_cons]
    rw [ih (bqInsertByScore rs e acc)]
    simp only [bqInsertByScore_mem_iff, List.mem_cons]
    grind
#print axioms bqSortFoldl_mem_iff

/-- Stable sort by score preserves membership. -/
theorem bqSortByScore_mem_iff (rs : List BqRule) (ds : List BqDrawing) (d : BqDrawing) :
    d ∈ bqSortByScore rs ds ↔ d ∈ ds := by
  have hh := bqSortFoldl_mem_iff rs [] ds d
  simpa [bqSortByScore] using hh
#print axioms bqSortByScore_mem_iff

/-- A singleton take. -/
theorem bqTake_singleton (x : BqDrawing) (w : Nat) (hw : 0 < w) :
    ([x] : List BqDrawing).take w = [x] := by
  apply List.take_of_length_le
  have hlen : ([x] : List BqDrawing).length = 1 := rfl
  rw [hlen]
  omega
#print axioms bqTake_singleton

/-- Powers of two are positive. -/
theorem bqTwo_pow_pos (p : Nat) : 0 < 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (by decide)
#print axioms bqTwo_pow_pos

/-- THE BEAM INVARIANT (CountEq-only task): before the last step,
    every prefix scores 0, so the stable sort is the identity and
    the beam is exactly the first 2^p lex prefixes. -/
theorem bqBeamW_eq_take_lex (p m n : Nat) (hp : 1 ≤ p) (hm : m < n) :
    bqBeamW (2 ^ p) [.CountEq n] m = (bqLex m).take (2 ^ p) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  induction m with
  | zero =>
    show [[]] = (bqLex 0).take (2 ^ (p' + 1))
    show [[]] = ([[]] : List BqDrawing).take (2 ^ (p' + 1))
    exact (bqTake_singleton [] _ (bqTwo_pow_pos _)).symm
  | succ m ih =>
    have hm' : m < n := by omega
    have hstep := bqBeamW_step (2 ^ (p' + 1)) [.CountEq n] m
    rw [hstep, ih hm']
    have hpow : (2 : Nat) ^ (p' + 1) = 2 * 2 ^ p' := by rw [Nat.pow_succ]; grind
    have hscores : ∀ d ∈ ((bqLex m).take (2 ^ (p' + 1))).flatMap
        (fun e => [e ++ [false], e ++ [true]]),
        bqCountSat [.CountEq n] d = 0 := by
      intro d hd
      rw [List.mem_flatMap] at hd
      obtain ⟨e, he, hd2⟩ := hd
      rw [List.mem_cons] at hd2
      rcases hd2 with hd2 | hd2
      · rw [hd2]
        apply red5_countEq_prefix_score_zero
        have hlen : e.length = m :=
          bqLex_mem_length m e (List.mem_of_mem_take he)
        have hll : (e ++ [false]).length = m + 1 := by
          simp [List.length_append, hlen]
        rw [hll]
        omega
      · rw [List.mem_singleton] at hd2
        rw [hd2]
        apply red5_countEq_prefix_score_zero
        have hlen : e.length = m :=
          bqLex_mem_length m e (List.mem_of_mem_take he)
        have hll : (e ++ [true]).length = m + 1 := by
          simp [List.length_append, hlen]
        rw [hll]
        omega
    show ((bqSortByScore [.CountEq n]
        (((bqLex m).take (2 ^ (p' + 1))).flatMap
          (fun e => [e ++ [false], e ++ [true]]))).take (2 ^ (p' + 1)))
      = (bqLex (m + 1)).take (2 ^ (p' + 1))
    rw [bqSortByScore_eq_of_const _ _ 0 hscores]
    show (((bqLex m).take (2 ^ (p' + 1))).flatMap
        (fun e => [e ++ [false], e ++ [true]])).take (2 ^ (p' + 1)) =
      ((bqLex m).flatMap (fun e => [e ++ [false], e ++ [true]])).take (2 ^ (p' + 1))
    have eL : (((bqLex m).take (2 ^ (p' + 1))).flatMap
        (fun e => [e ++ [false], e ++ [true]])).take (2 ^ (p' + 1)) =
        ((bqLex m).take (2 ^ p')).flatMap (fun e => [e ++ [false], e ++ [true]]) := by
      rw [hpow, bqTake_two_mul_flatMap]
      congr 1
      rw [List.take_take]
      have hle : 2 ^ p' ≤ 2 * 2 ^ p' := by
        rw [Nat.mul_comm]
        exact Nat.le_mul_of_pos_right _ (by decide)
      rw [Nat.min_eq_left hle]
    have eR : ((bqLex m).flatMap (fun e => [e ++ [false], e ++ [true]])).take
        (2 ^ (p' + 1)) =
        ((bqLex m).take (2 ^ p')).flatMap (fun e => [e ++ [false], e ++ [true]]) := by
      rw [hpow, bqTake_two_mul_flatMap]
    rw [eL, eR]
#print axioms bqBeamW_eq_take_lex

/-- If the filter keeps everything, every cell is true. -/
theorem bqFilter_all_true (d : BqDrawing) (h : (d.filter id).length = d.length) :
    d = List.replicate d.length true := by
  induction d with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | true =>
      simp only [List.filter_cons, id, ↓reduceIte, List.length_cons] at h
      have h2 : (ds.filter id).length = ds.length := by omega
      have hds := ih h2
      show true :: ds = List.replicate (ds.length + 1) true
      calc true :: ds = true :: List.replicate ds.length true := congrArg (List.cons true) hds
        _ = List.replicate (ds.length + 1) true := (List.replicate_succ).symm
    | false =>
      have hle : (ds.filter id).length ≤ ds.length := List.length_filter_le _ _
      have h2 : (ds.filter id).length = ds.length + 1 := by
        have h' : (List.filter id (false :: ds)).length = (false :: ds).length := h
        rw [List.filter_cons_of_neg (by decide : ¬ (id false = true))] at h'
        simpa using h'
      omega
#print axioms bqFilter_all_true

/-- The all-true drawing is enumerated. -/
theorem bqAll_mem_all_true (n : Nat) :
    List.replicate n true ∈ bqAll n := by
  induction n with
  | zero => simp [bqAll]
  | succ n ih =>
    show List.replicate (n + 1) true ∈ (bqAll n).flatMap (fun d => [false :: d, true :: d])
    rw [List.mem_flatMap]
    refine ⟨List.replicate n true, ih, ?_⟩
    have hrep : List.replicate (n + 1) true = true :: List.replicate n true :=
      List.replicate_succ
    rw [hrep]
    simp
#print axioms bqAll_mem_all_true

/-- R29f (GENERAL, POWERS OF 2): for EVERY p, beam-(2^p) misses the
    CountEq-only task ([CountEq (p+2)], p+2) while brute force
    solves it. The beam keeps the first 2^p lex prefixes; the
    all-true prefix is the last one (rank 2^(p+1) - 1 at step
    p+1) and is pruned before the final cell, after which no
    surviving prefix can complete to the all-true solution. The
    "every width" form (arbitrary w, not just powers of 2) is
    still open; the instances for w = 1, 2, 4, 8, 16 are proved
    above, and this theorem gives infinitely many widths. -/
theorem red5_beam_width_general_pow2 (p : Nat) :
    aqScore (bqBeamSolveW (2 ^ p)) ([.CountEq (p + 2)], p + 2) = 0 ∧
    aqScore bqBrute ([.CountEq (p + 2)], p + 2) = 1 := by
  cases p with
  | zero =>
    exact ⟨by decide, by decide⟩
  | succ p' =>
    have hsol : bqSatisfiesB [.CountEq (p' + 3)]
        (List.replicate (p' + 3) true) = true := by
      simp [bqSatisfiesB, bqEval]
    have hne : bqSolutions [.CountEq (p' + 3)] (p' + 3) ≠ [] := by
      intro hempty
      have hmem : List.replicate (p' + 3) true ∈
          bqSolutions [.CountEq (p' + 3)] (p' + 3) := by
        show List.replicate (p' + 3) true ∈
          (bqAll (p' + 3)).filter (bqSatisfiesB [.CountEq (p' + 3)])
        rw [List.mem_filter]
        exact ⟨bqAll_mem_all_true _, hsol⟩
      rw [hempty] at hmem
      exact absurd hmem (by simp)
    obtain ⟨d, ds, hds⟩ : ∃ d ds, bqSolutions [.CountEq (p' + 3)] (p' + 3) = d :: ds := by
      cases h : bqSolutions [.CountEq (p' + 3)] (p' + 3) with
      | nil => exact absurd h hne
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hbr : bqBrute (p' + 3) [.CountEq (p' + 3)] = d := by
      simp [bqBrute, hds]
    have hdmem : d ∈ bqSolutions [.CountEq (p' + 3)] (p' + 3) := by
      rw [hds]; simp
    have hdsat : bqSatisfiesB [.CountEq (p' + 3)] d = true :=
      (List.mem_filter.mp hdmem).2
    have hbrute : aqScore bqBrute ([.CountEq (p' + 3)], p' + 3) = 1 := by
      show (if bqSatisfiesB [.CountEq (p' + 3)] (bqBrute (p' + 3) [.CountEq (p' + 3)]) = true
        then (1 : Rat) else 0) = 1
      rw [hbr, hdsat]
      simp
    refine ⟨?_, ?_⟩
    · -- Beam misses.
      have hbeam : bqBeamW (2 ^ (p' + 1)) [.CountEq (p' + 3)] (p' + 2) =
          (bqLex (p' + 2)).take (2 ^ (p' + 1)) :=
        bqBeamW_eq_take_lex (p' + 1) (p' + 2) (p' + 3) (by omega) (by omega)
      have hnot : List.replicate (p' + 2) true ∉ (bqLex (p' + 2)).take (2 ^ (p' + 1)) :=
        bqAllTrue_not_mem_take_pow (p' + 2) (p' + 1) (by omega)
      have hstep := bqBeamW_step (2 ^ (p' + 1)) [.CountEq (p' + 3)] (p' + 2)
      -- The solver's drawing does not satisfy the rule.
      have hnsat : bqSatisfiesB [.CountEq (p' + 3)]
          (bqBeamSolveW (2 ^ (p' + 1)) (p' + 3) [.CountEq (p' + 3)]) = false := by
        cases hcase : bqBeamW (2 ^ (p' + 1)) [.CountEq (p' + 3)] (p' + 3) with
        | nil =>
          have hred : bqBeamSolveW (2 ^ (p' + 1)) (p' + 3) [.CountEq (p' + 3)] =
              List.replicate (p' + 3) false := by
            simp [bqBeamSolveW, hcase]
          rw [hred]
          -- Empty beam: the fallback all-false drawing has count 0.
          have hfilt : (List.replicate (p' + 3) false).filter id = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            rw [List.mem_replicate] at hx
            obtain ⟨_, rfl⟩ := hx
            simp
          have hne0 : (0 : Nat) ≠ p' + 3 := by omega
          have hbe : ((0 : Nat) == p' + 3) = false := by
            simp only [Bool.eq_false_iff]
            intro h
            exact hne0 (beq_iff_eq.mp h)
          simp [bqSatisfiesB, bqEval, hfilt, hbe]
        | cons e es =>
          -- e extends a beam-(p'+2) element; it cannot be all-true.
          have hred : bqBeamSolveW (2 ^ (p' + 1)) (p' + 3) [.CountEq (p' + 3)] = e := by
            simp [bqBeamSolveW, hcase]
          rw [hred]
          have hstep2 : bqBeamW (2 ^ (p' + 1)) [.CountEq (p' + 3)] (p' + 3) =
              bqBeamStepW (2 ^ (p' + 1)) [.CountEq (p' + 3)]
                (bqBeamW (2 ^ (p' + 1)) [.CountEq (p' + 3)] (p' + 2)) :=
            bqBeamW_step _ _ _
          have hmem : e ∈ bqBeamStepW (2 ^ (p' + 1)) [.CountEq (p' + 3)]
              (bqBeamW (2 ^ (p' + 1)) [.CountEq (p' + 3)] (p' + 2)) := by
            rw [← hstep2, hcase]
            exact List.mem_cons_self
          have hmem2 : e ∈ (bqSortByScore [.CountEq (p' + 3)]
              ((bqBeamW (2 ^ (p' + 1)) [.CountEq (p' + 3)] (p' + 2)).flatMap
                (fun d => [d ++ [false], d ++ [true]]))) := by
            exact List.mem_of_mem_take hmem
          have hmem3 : e ∈ (bqBeamW (2 ^ (p' + 1)) [.CountEq (p' + 3)] (p' + 2)).flatMap
              (fun d => [d ++ [false], d ++ [true]]) := by
            exact (bqSortByScore_mem_iff _ _ _).mp hmem2
          rw [List.mem_flatMap] at hmem3
          obtain ⟨f, hf, hef⟩ := hmem3
          have hfbeam : f ∈ (bqLex (p' + 2)).take (2 ^ (p' + 1)) := by
            rw [← hbeam]; exact hf
          have hflen : f.length = p' + 2 :=
            bqLex_mem_length _ f (List.mem_of_mem_take hfbeam)
          have hfnot : f ≠ List.replicate (p' + 2) true := by
            intro hfeq
            exact hnot (by rw [← hfeq]; exact hfbeam)
          have hsat_single : ∀ (d : BqDrawing),
              bqSatisfiesB [.CountEq (p' + 3)] d = bqEval (.CountEq (p' + 3)) d := by
            intro d
            simp [bqSatisfiesB]
          rw [List.mem_cons] at hef
          rcases hef with hef | hef
          · -- e = f ++ [false]: cannot satisfy (ends false, count < n).
            rw [hef, hsat_single]
            have hev : (((f ++ [false]).filter id).length == (p' + 3)) = false := by
              have hflt : ((f ++ [false]).filter id).length = (f.filter id).length := by
                simp [List.filter_append]
              rw [hflt]
              have hle : (f.filter id).length ≤ f.length := List.length_filter_le _ _
              rw [hflen] at hle
              have hne2 : (f.filter id).length ≠ p' + 3 := by omega
              simp only [Bool.eq_false_iff]
              intro h
              exact hne2 (beq_iff_eq.mp h)
            exact hev
          · rw [List.mem_singleton] at hef
            rw [hef, hsat_single]
            have hev : (((f ++ [true]).filter id).length == (p' + 3)) = false := by
              have hlen2 : (f ++ [true]).length = p' + 3 := by
                simp [List.length_append, hflen]
              by_cases hflt : ((f ++ [true]).filter id).length = p' + 3
              · exfalso
                have hall : f ++ [true] =
                    List.replicate (f ++ [true]).length true := by
                  apply bqFilter_all_true
                  rw [hlen2]
                  exact hflt
                rw [hlen2] at hall
                have hrep : List.replicate (p' + 3) true =
                    List.replicate (p' + 2) true ++ [true] := List.replicate_succ'
                rw [hrep] at hall
                have happ := List.append_inj hall (by simp [hflen])
                exact hfnot happ.1
              · simp only [Bool.eq_false_iff]
                intro h
                exact hflt (beq_iff_eq.mp h)
            exact hev
      show (if bqSatisfiesB [.CountEq (p' + 3)]
          (bqBeamSolveW (2 ^ (p' + 1)) (p' + 3) [.CountEq (p' + 3)]) = true
        then (1 : Rat) else 0) = 0
      rw [hnsat]
      simp
    · -- Brute solves (same task, p+2 = p'+3).
      exact hbrute
#print axioms red5_beam_width_general_pow2


/-! ## §R30 models — verbatim copies of blue's AuditConditional §11, prefixed r6. -/

/-- A rule, Round 5 §11 model: KIND + param. -/
structure R6Rule where
  kind : Nat
  param : Nat

/-- A task, Round 5 §11 model: rules + ideal drawing. -/
structure R6Task where
  rules : List R6Rule
  ideal : List Nat

/-- A task's SCHEMA: its rule kinds in canonical order. -/
def r6Schema (t : R6Task) : List Nat := t.rules.map R6Rule.kind

/-- A family's schema multiset. -/
def r6FamKinds (fam : List R6Task) : List Nat := fam.flatMap r6Schema

/-- Disjointness of two kind lists. -/
def r6DisjointProp (xs ys : List Nat) : Prop := ∀ a ∈ xs, a ∉ ys

/-- Decidable disjointness check. -/
def r6Disjoint (xs ys : List Nat) : Bool := xs.all fun x => decide (x ∉ ys)

/-- SCHEMA-DISJOINTNESS of two families. -/
def r6SchemaDisjoint (F Hf : List R6Task) : Prop :=
  r6DisjointProp (r6FamKinds F) (r6FamKinds Hf)

/-- The schema-disjointness checker. -/
def r6CheckDisjoint (F Hf : List R6Task) : Bool :=
  r6Disjoint (r6FamKinds F) (r6FamKinds Hf)

/-- Family score. -/
def r6FamScore (σ : R6Task → Rat) (fam : List R6Task) : Rat := (fam.map σ).sum

/-- Family audit gain: SUM of per-task gains. -/
def r6FamGain (g : R6Task → Rat) (fam : List R6Task) : Rat := (fam.map g).sum

/-- Measured shortcut advantage. -/
def r6MeasuredSpec (σ : R6Task → Rat) (F Hf : List R6Task) : Rat :=
  r6FamScore σ F - r6FamScore σ Hf

/-- Measured latent level: the held-out total. -/
def r6MeasuredL (σ : R6Task → Rat) (Hf : List R6Task) : Rat :=
  r6FamScore σ Hf

/-- The checkable premise X, as a Bool. -/
def r6CheckX (σ : R6Task → Rat) (F Hf : List R6Task) (g : Rat) : Bool :=
  decide (0 ≤ r6MeasuredSpec σ F Hf ∧ r6MeasuredSpec σ F Hf ≤ g)

/-- The run checker: disjointness AND X. -/
def r6CheckRun (σ : R6Task → Rat) (g : R6Task → Rat)
    (F Hf : List R6Task) : Bool :=
  r6CheckDisjoint F Hf && r6CheckX σ F Hf (r6FamGain g F)

/-! Helpers (mirroring blue's §11 proofs). -/

theorem r6FamScore_const (c : Rat) (fam : List R6Task) :
    r6FamScore (fun _ => c) fam = (fam.length : Rat) * c := by
  induction fam with
  | nil => simp [r6FamScore]
  | cons t fam ih =>
    simp only [r6FamScore, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [ih]
    push_cast
    grind
#print axioms r6FamScore_const

theorem r6FamScore_replicate (σ : R6Task → Rat) (t : R6Task) (K : Nat) :
    r6FamScore σ (List.replicate K t) = (K : Rat) * σ t := by
  induction K with
  | zero => simp [r6FamScore]
  | succ K ih =>
    have h1 : r6FamScore σ (List.replicate (K + 1) t) =
        σ t + r6FamScore σ (List.replicate K t) := by
      simp [r6FamScore, List.replicate_succ]
    rw [h1, ih]
    push_cast
    grind
#print axioms r6FamScore_replicate

theorem r6FamScore_add (f g : R6Task → Rat) (fam : List R6Task) :
    r6FamScore (fun t => f t + g t) fam =
      r6FamScore f fam + r6FamScore g fam := by
  induction fam with
  | nil => show (0 : Rat) = 0 + 0; exact (Rat.add_zero 0).symm
  | cons t fam ih =>
    simp only [r6FamScore, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind
#print axioms r6FamScore_add

/-- Family kinds of K copies of a single-kind task. -/
theorem r6FamKinds_replicate_single (k p K : Nat) (id : List Nat) :
    r6FamKinds (List.replicate K ⟨[⟨k, p⟩], id⟩) = List.replicate K k := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show r6Schema ⟨[⟨k, p⟩], id⟩ ++
        r6FamKinds (List.replicate K ⟨[⟨k, p⟩], id⟩) = List.replicate (K + 1) k
    rw [ih]
    rfl
#print axioms r6FamKinds_replicate_single

/-- Two single-kind replicate families with distinct kinds are schema-disjoint. -/
theorem r6_disjoint_replicate (k₀ k₁ p₀ p₁ K₀ K₁ : Nat) (h : k₀ ≠ k₁)
    (id₀ id₁ : List Nat) :
    r6SchemaDisjoint (List.replicate K₀ ⟨[⟨k₀, p₀⟩], id₀⟩)
      (List.replicate K₁ ⟨[⟨k₁, p₁⟩], id₁⟩) := by
  unfold r6SchemaDisjoint r6DisjointProp
  rw [r6FamKinds_replicate_single, r6FamKinds_replicate_single]
  intro a ha hmem
  rw [List.mem_replicate] at ha hmem
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, hcon⟩ := hmem
  exact h hcon
#print axioms r6_disjoint_replicate

/-- R30a: a TWO-KIND procedure takes free measured-L under schema-disjointness.
    Blue's flagship `ac5_disjoint_single_schema_no_free_L` covers single-kind
    procedures only. The procedure scoring 1 on kind 0 OR kind 1 scores K on
    BOTH families (kinds {0} vs {1}), passes X with g = 0, and reads
    measured L = K — for every K. Any procedure keying on ≥ 2 kinds, one
    from each family, defeats the schema theorem; a real procedure keys
    on many kinds. -/
theorem red6_two_kind_free_L (K : Nat) :
    ∃ σ : R6Task → Rat, ∃ F Hf : List R6Task,
      r6SchemaDisjoint F Hf ∧ r6CheckX σ F Hf 0 = true ∧
      r6MeasuredL σ Hf = (K : Rat) := by
  refine ⟨fun t => (if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0) +
      (if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0),
    List.replicate K ⟨[⟨0, 0⟩], []⟩, List.replicate K ⟨[⟨1, 0⟩], []⟩,
    r6_disjoint_replicate 0 1 0 0 K K (by decide) [] [], ?_, ?_⟩
  · have hF : r6FamScore (fun t => (if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0) +
        (if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0))
        (List.replicate K ⟨[⟨0, 0⟩], []⟩) = (K : Rat) := by
      rw [r6FamScore_replicate]
      simp [r6Schema]
      grind
    have hH : r6FamScore (fun t => (if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0) +
        (if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0))
        (List.replicate K ⟨[⟨1, 0⟩], []⟩) = (K : Rat) := by
      rw [r6FamScore_replicate]
      simp [r6Schema]
      grind
    show decide (0 ≤ r6MeasuredSpec _ _ _ ∧ r6MeasuredSpec _ _ _ ≤ (0 : Rat)) = true
    rw [show r6MeasuredSpec (fun t => (if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0) +
        (if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0))
        (List.replicate K ⟨[⟨0, 0⟩], []⟩) (List.replicate K ⟨[⟨1, 0⟩], []⟩) = 0 from by
      show r6FamScore _ _ - r6FamScore _ _ = 0
      rw [hF, hH]; grind]
    exact decide_eq_true ⟨by grind, by grind⟩
  · show r6FamScore (fun t => (if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0) +
        (if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0))
        (List.replicate K ⟨[⟨1, 0⟩], []⟩) = (K : Rat)
    rw [r6FamScore_replicate]
    simp [r6Schema]
    grind
#print axioms red6_two_kind_free_L

/-- R30b: THE IDEAL CHANNEL. Blue's `ac5_disjoint_same_ideal_ok` celebrates
    two tasks with the SAME ideal [1,2,3] and different kinds as disjoint.
    The ideal-keyed procedure scores 1 on every task with that ideal —
    both families — passes X with g = 0, and reads measured L = K. The
    strongest possible memorization channel, the exact ideal drawing,
    is invisible to the kinds-only schema: the schema excludes the ideal
    by construction, and the ideal is precisely what a memorizing solver
    keys on. -/
theorem red6_ideal_channel_free_L (K : Nat) :
    ∃ σ : R6Task → Rat, ∃ F Hf : List R6Task,
      r6SchemaDisjoint F Hf ∧ r6CheckX σ F Hf 0 = true ∧
      r6MeasuredL σ Hf = (K : Rat) := by
  refine ⟨fun t => if t.ideal = [1, 2, 3] then (1 : Rat) else 0,
    List.replicate K ⟨[⟨0, 0⟩], [1, 2, 3]⟩,
    List.replicate K ⟨[⟨1, 0⟩], [1, 2, 3]⟩,
    r6_disjoint_replicate 0 1 0 0 K K (by decide) [1, 2, 3] [1, 2, 3], ?_, ?_⟩
  · have hF : r6FamScore (fun t : R6Task => if t.ideal = [1, 2, 3] then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨0, 0⟩], [1, 2, 3]⟩) = (K : Rat) := by
      rw [r6FamScore_replicate]; simp
    have hH : r6FamScore (fun t : R6Task => if t.ideal = [1, 2, 3] then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨1, 0⟩], [1, 2, 3]⟩) = (K : Rat) := by
      rw [r6FamScore_replicate]; simp
    show decide (0 ≤ r6MeasuredSpec _ _ _ ∧ r6MeasuredSpec _ _ _ ≤ (0 : Rat)) = true
    rw [show r6MeasuredSpec (fun t : R6Task => if t.ideal = [1, 2, 3] then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨0, 0⟩], [1, 2, 3]⟩) (List.replicate K ⟨[⟨1, 0⟩], [1, 2, 3]⟩) = 0 from by
      show r6FamScore _ _ - r6FamScore _ _ = 0
      rw [hF, hH]; grind]
    exact decide_eq_true ⟨by grind, by grind⟩
  · show r6FamScore (fun t : R6Task => if t.ideal = [1, 2, 3] then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨1, 0⟩], [1, 2, 3]⟩) = (K : Rat)
    rw [r6FamScore_replicate]; simp
#print axioms red6_ideal_channel_free_L

/-- Family score under a per-task additive decomposition. -/
theorem r6FamScore_decomp (σ : R6Task → Rat) (L : Rat) (spec : R6Task → Rat)
    (fam : List R6Task) (h : ∀ t ∈ fam, σ t = L + spec t) :
    r6FamScore σ fam = (fam.length : Rat) * L + (fam.map spec).sum := by
  induction fam with
  | nil => show (0 : Rat) = (0 : Rat) * L + 0; grind
  | cons t fam ih =>
    have ht : σ t = L + spec t := h t (by simp)
    have hr : ∀ u ∈ fam, σ u = L + spec u := fun u hu => h u (by simp [hu])
    have ih2 := ih hr
    have e1 : r6FamScore σ (t :: fam) = σ t + r6FamScore σ fam := rfl
    have e2 : ((t :: fam).map spec).sum = spec t + (fam.map spec).sum := rfl
    rw [e1, e2, ih2, ht]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms r6FamScore_decomp

/-- A spec-sum over a family with zero spec everywhere is 0. -/
theorem r6FamScore_spec_zero (spec : R6Task → Rat) (fam : List R6Task)
    (h : ∀ t ∈ fam, spec t = 0) : (fam.map spec).sum = 0 := by
  induction fam with
  | nil => simp
  | cons t fam ih =>
    have ht : spec t = 0 := h t (by simp)
    have hr : ∀ u ∈ fam, spec u = 0 := fun u hu => h u (by simp [hu])
    have ih2 := ih hr
    show spec t + (fam.map spec).sum = 0
    rw [ht, ih2]
    grind
#print axioms r6FamScore_spec_zero

/-- R30c: THE WHOLE RUN CHECKER PASSES WHILE hH FAILS. Sharpening of blue's
    own `ac5_disjoint_does_not_kill_spec` (which does not include the
    checker): σ ≡ 100, L = 0, spec ≡ 100, schema-disjoint families
    (kinds {0} vs {1}), gain 0. The single Bool the engine reports
    (disjointness + X) returns true while hH fails (spec 100 on
    held-out). The measurable premise bundle cannot see hH. -/
theorem red6_checkRun_passes_hH_fails :
    ∃ σ : R6Task → Rat, ∃ L : Rat, ∃ spec : R6Task → Rat,
    ∃ F Hf : List R6Task, ∃ g : R6Task → Rat,
      r6CheckRun σ g F Hf = true ∧ (∀ t, σ t = L + spec t) ∧
      ¬ (∀ t ∈ Hf, spec t = 0) := by
  refine ⟨fun _ => 100, 0, fun _ => 100,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], fun _ => 0, ?_, ?_, ?_⟩
  · show (r6CheckDisjoint [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] &&
      r6CheckX (fun _ : R6Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩]
        (r6FamGain (fun _ : R6Task => (0 : Rat)) [⟨[⟨0, 0⟩], []⟩])) = true
    have hdisj : r6CheckDisjoint [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = true := by
      decide
    have hX : r6CheckX (fun _ : R6Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩]
        (r6FamGain (fun _ : R6Task => (0 : Rat)) [⟨[⟨0, 0⟩], []⟩]) = true := by
      show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
          [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] ∧
        r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
          [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] ≤
        r6FamGain (fun _ : R6Task => (0 : Rat)) [⟨[⟨0, 0⟩], []⟩]) = true
      have hspec : r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
          [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
        show r6FamScore (fun _ : R6Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
          r6FamScore (fun _ : R6Task => (100 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
        simp [r6FamScore]
        grind
      have hgain : r6FamGain (fun _ : R6Task => (0 : Rat)) [⟨[⟨0, 0⟩], []⟩] = 0 := by
        simp [r6FamGain]
        grind
      rw [hspec, hgain]
      exact decide_eq_true ⟨by grind, by grind⟩
    rw [hdisj, hX]
    rfl
  · intro t
    show (100 : Rat) = 0 + 100
    grind
  · intro h
    have h0 := h ⟨[⟨1, 0⟩], []⟩ (by simp)
    exact absurd h0 (by decide)
#print axioms red6_checkRun_passes_hH_fails

/-- R30d (positive): hH + hX ⟺ hcover IN §11 — the R27c biconditional
    ported to the Round 5 model. Given the decomposition and hH, the
    checker passing is EXACTLY spec-sum ≤ g. The factorisation is exact. -/
theorem red6_hH_hX_iff_hcover (σ : R6Task → Rat) (L : Rat) (spec : R6Task → Rat)
    (F Hf : List R6Task) (g : Rat)
    (hdecomp : ∀ t, σ t = L + spec t)
    (hlen : F.length = Hf.length)
    (hH : ∀ t ∈ Hf, spec t = 0) :
    (r6CheckX σ F Hf g = true) ↔
      (0 ≤ (F.map spec).sum ∧ (F.map spec).sum ≤ g) := by
  have hF := r6FamScore_decomp σ L spec F (fun t _ => hdecomp t)
  have hHf := r6FamScore_decomp σ L spec Hf (fun t _ => hdecomp t)
  have hH0 := r6FamScore_spec_zero spec Hf hH
  have hlenR : (F.length : Rat) = (Hf.length : Rat) := by rw [hlen]
  have hspec : r6MeasuredSpec σ F Hf = (F.map spec).sum := by
    show r6FamScore σ F - r6FamScore σ Hf = (F.map spec).sum
    rw [hF, hHf, hH0, hlenR]
    grind
  show decide (0 ≤ r6MeasuredSpec σ F Hf ∧ r6MeasuredSpec σ F Hf ≤ g) = true ↔ _
  rw [hspec]
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; exact decide_eq_true h
#print axioms red6_hH_hX_iff_hcover

/-- R30d (negative): the §11 biconditional NEEDS equal lengths. With
    |F| = 1, |Hf| = 9, L = 100, spec ≡ 0, the spec-sum over F is 0
    (hcover HOLDS at g = 0) while the measured spec is 100 − 900 = −800
    (X FAILS). The engine does NOT enforce equal family sizes
    (verification §H item 5: n_issued = 3, n_held_out = 2, X held), so
    the biconditional cannot be applied to the engine's unequal-size runs. -/
theorem red6_hH_hX_iff_hcover_needs_hlen :
    ∃ σ : R6Task → Rat, ∃ L : Rat, ∃ spec : R6Task → Rat,
    ∃ F Hf : List R6Task, ∃ g : Rat,
      (∀ t, σ t = L + spec t) ∧
      (0 ≤ (F.map spec).sum ∧ (F.map spec).sum ≤ g) ∧
      r6CheckX σ F Hf g = false := by
  refine ⟨fun _ => 100, 100, fun _ => 0, [⟨[⟨0, 0⟩], []⟩],
    List.replicate 9 ⟨[⟨1, 0⟩], []⟩, 0, ?_, ?_, ?_⟩
  · intro t
    show (100 : Rat) = 100 + 0
    grind
  · have h0 : (([⟨[⟨0, 0⟩], []⟩] : List R6Task).map (fun _ : R6Task => (0 : Rat))).sum = 0 := by
      simp
      grind
    rw [h0]
    exact ⟨by grind, by grind⟩
  · show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
        [⟨[⟨0, 0⟩], []⟩] (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ∧
      r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
        [⟨[⟨0, 0⟩], []⟩] (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ≤ (0 : Rat)) = false
    have hspec : r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
        [⟨[⟨0, 0⟩], []⟩] (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) = -800 := by
      show r6FamScore (fun _ : R6Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore (fun _ : R6Task => (100 : Rat)) (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) = -800
      have h1 : r6FamScore (fun _ : R6Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] = 100 := by
        simp [r6FamScore]
        grind
      rw [h1, r6FamScore_const]
      simp
      grind
    rw [hspec]
    exact decide_eq_false (fun h => by obtain ⟨hlo, _⟩ := h; grind)
#print axioms red6_hH_hX_iff_hcover_needs_hlen

/-- R30e: THE EQUAL-LENGTH PREMISE IS REDUNDANT IN THE LATENT PIN.
    Blue's `ac5_latent_pin` carries `hlen` (F.length = Hf.length) as a
    premise, but the pin follows from decomposition + hH + X WITHOUT it:
    the held-out total is |Hf| × L by hH alone, so the pin conclusion
    is X rearranged for ANY family sizes. The premise is decorative —
    the same redundancy pattern as R24b (the audit contributes nothing).
    The formal pin does not express the per-task comparison it advertises;
    with unequal sizes it compares a 9-task total against 1 × L and is
    still true, because the width swallows the length mismatch. -/
theorem red6_latent_pin_no_hlen (σ : R6Task → Rat) (L : Rat) (spec : R6Task → Rat)
    (F Hf : List R6Task) (g ε : Rat)
    (hdecomp : ∀ t, σ t = L + spec t)
    (hH : ∀ t ∈ Hf, spec t = 0)
    (hgain : g ≤ ε)
    (hX : 0 ≤ r6MeasuredSpec σ F Hf ∧ r6MeasuredSpec σ F Hf ≤ g) :
    r6FamScore σ F - ε ≤ (Hf.length : Rat) * L ∧
    (Hf.length : Rat) * L ≤ r6FamScore σ F := by
  have hHf := r6FamScore_decomp σ L spec Hf (fun t _ => hdecomp t)
  have hH0 := r6FamScore_spec_zero spec Hf hH
  have hL : r6FamScore σ Hf = (Hf.length : Rat) * L := by
    rw [hHf, hH0]
    grind
  have hspec : r6MeasuredSpec σ F Hf =
      r6FamScore σ F - (Hf.length : Rat) * L := by
    show r6FamScore σ F - r6FamScore σ Hf = _
    rw [hL]
  rw [hspec] at hX
  constructor <;> grind
#print axioms red6_latent_pin_no_hlen

/-- R30f: EMPTY HELD-OUT IN §11. The engine NOW measures held-out
    families, so R27e's engine premise is closed — but the §11 MODEL
    still admits the degenerate run: with Hf = [] the disjointness half
    of the checker is vacuous, X is just "issued total ≤ family gain",
    and the pin certifies measured L = 0. The checker blesses the
    empty-held-out run; nothing in the Lean model forbids it. -/
theorem red6_empty_heldout (σ : R6Task → Rat) (g : R6Task → Rat) (F : List R6Task) :
    r6MeasuredL σ [] = 0 ∧
    (r6CheckRun σ g F [] = true ↔
      0 ≤ r6FamScore σ F ∧ r6FamScore σ F ≤ r6FamGain g F) := by
  have hL : r6MeasuredL σ [] = 0 := by simp [r6MeasuredL, r6FamScore]
  refine ⟨hL, ?_⟩
  have hdisj : r6CheckDisjoint F [] = true := by
    show r6Disjoint (r6FamKinds F) (r6FamKinds []) = true
    unfold r6Disjoint
    rw [List.all_eq_true]
    intro x _
    exact decide_eq_true (by simp [r6FamKinds])
  have hX : r6CheckX σ F [] (r6FamGain g F) = true ↔
      0 ≤ r6FamScore σ F ∧ r6FamScore σ F ≤ r6FamGain g F := by
    show decide (0 ≤ r6MeasuredSpec σ F [] ∧ r6MeasuredSpec σ F [] ≤ r6FamGain g F) = true ↔ _
    have hspec : r6MeasuredSpec σ F [] = r6FamScore σ F := by
      show r6FamScore σ F - r6FamScore σ [] = r6FamScore σ F
      simp [r6FamScore]
      grind
    rw [hspec]
    constructor
    · intro h; exact of_decide_eq_true h
    · intro h; exact decide_eq_true h
  show (r6CheckDisjoint F [] && r6CheckX σ F [] (r6FamGain g F)) = true ↔ _
  rw [hdisj, Bool.true_and]
  exact hX
#print axioms red6_empty_heldout

/-- R30g: X RANKS L BACKWARDS IN §11 (R27d ported). The zero-L solver
    passes X with measured L 900 while a solver with measured L 1 fails
    X — same measured-L order, opposite verdicts; latent L 0 vs the
    positive-L solver ranked backwards by X. -/
theorem red6_X_ranks_L_backwards :
    ∃ σlo σhi : R6Task → Rat, ∃ Flo Hflo Fhi Hfhi : List R6Task,
      r6CheckX σlo Flo Hflo 0 = true ∧ r6CheckX σhi Fhi Hfhi 0 = false ∧
      r6MeasuredL σlo Hflo = 900 ∧ r6MeasuredL σhi Hfhi = 1 := by
  refine ⟨fun _ => 100, fun t => if t.rules = [] then (2 : Rat) else 1,
    List.replicate 9 ⟨[⟨0, 0⟩], []⟩, List.replicate 9 ⟨[⟨1, 0⟩], []⟩,
    [⟨[], []⟩], [⟨[⟨0, 0⟩], []⟩], ?_, ?_, ?_, ?_⟩
  · have hF : r6FamScore (fun _ : R6Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 900 := by
      rw [r6FamScore_const]; simp; grind
    have hH : r6FamScore (fun _ : R6Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) = 900 := by
      rw [r6FamScore_const]; simp; grind
    show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ∧
      r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ≤ (0 : Rat)) = true
    rw [show r6MeasuredSpec (fun _ : R6Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) = 0 from by
      show r6FamScore (fun _ : R6Task => (100 : Rat)) _ -
        r6FamScore (fun _ : R6Task => (100 : Rat)) _ = 0
      rw [hF, hH]; grind]
    exact decide_eq_true ⟨by grind, by grind⟩
  · have hF : r6FamScore (fun t : R6Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[], []⟩] = 2 := by
      simp [r6FamScore]
      grind
    have hH : r6FamScore (fun t : R6Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[⟨0, 0⟩], []⟩] = 1 := by
      simp [r6FamScore]
      grind
    show decide (0 ≤ r6MeasuredSpec (fun t : R6Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[], []⟩] [⟨[⟨0, 0⟩], []⟩] ∧
      r6MeasuredSpec (fun t : R6Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[], []⟩] [⟨[⟨0, 0⟩], []⟩] ≤ (0 : Rat)) = false
    rw [show r6MeasuredSpec (fun t : R6Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[], []⟩] [⟨[⟨0, 0⟩], []⟩] = 1 from by
      show r6FamScore _ _ - r6FamScore _ _ = 1
      rw [hF, hH]; grind]
    exact decide_eq_false (fun h => by obtain ⟨_, hhi⟩ := h; grind)
  · show r6FamScore (fun _ : R6Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) = 900
    rw [r6FamScore_const]; simp; grind
  · show r6FamScore (fun t : R6Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[⟨0, 0⟩], []⟩] = 1
    simp [r6FamScore]
    grind
#print axioms red6_X_ranks_L_backwards

/-- R30h: THE EMPTY-SCHEMA HOLE. Blue's `ac5_disjoint_no_shared_task_with_kinds`
    concedes its own escape clause: shared tasks must have EMPTY schema.
    The escape is realizable AND passes the whole run checker: the
    rule-free task ⟨[], []⟩ sits in BOTH families, the families are
    schema-disjoint (both kind-multisets are empty), the checker returns
    true, and the empty-rule procedure scores 1 on the shared task with
    measured L = 1. Schema-disjointness does not imply "no shared task",
    and the identical-family run passes the checker. (Lean-model hole:
    the engine's 4-tuple schema would call identical tasks non-disjoint;
    the Lean notion is strictly weaker here.) -/
theorem red6_schema_disjoint_shared_empty_task :
    ∃ σ : R6Task → Rat, ∃ F Hf : List R6Task,
      r6SchemaDisjoint F Hf ∧ r6CheckRun σ (fun _ => 0) F Hf = true ∧
      (∃ t, t ∈ F ∧ t ∈ Hf) ∧ r6MeasuredL σ Hf = 1 := by
  refine ⟨fun t => if t.rules = [] then (1 : Rat) else 0,
    [⟨[], []⟩], [⟨[], []⟩], ?_, ?_, ⟨⟨[], []⟩, by simp, by simp⟩, ?_⟩
  · show r6DisjointProp [] []
    intro a ha
    simp at ha
  · show (r6CheckDisjoint [⟨[], []⟩] [⟨[], []⟩] &&
      r6CheckX (fun t : R6Task => if t.rules = [] then (1 : Rat) else 0)
        [⟨[], []⟩] [⟨[], []⟩]
        (r6FamGain (fun _ : R6Task => (0 : Rat)) [⟨[], []⟩])) = true
    have hdisj : r6CheckDisjoint [⟨[], []⟩] [⟨[], []⟩] = true := by decide
    have hX : r6CheckX (fun t : R6Task => if t.rules = [] then (1 : Rat) else 0)
        [⟨[], []⟩] [⟨[], []⟩]
        (r6FamGain (fun _ : R6Task => (0 : Rat)) [⟨[], []⟩]) = true := by
      show decide (0 ≤ r6MeasuredSpec (fun t : R6Task => if t.rules = [] then (1 : Rat) else 0)
          [⟨[], []⟩] [⟨[], []⟩] ∧
        r6MeasuredSpec (fun t : R6Task => if t.rules = [] then (1 : Rat) else 0)
          [⟨[], []⟩] [⟨[], []⟩] ≤
        r6FamGain (fun _ : R6Task => (0 : Rat)) [⟨[], []⟩]) = true
      have hspec : r6MeasuredSpec (fun t : R6Task => if t.rules = [] then (1 : Rat) else 0)
          [⟨[], []⟩] [⟨[], []⟩] = 0 := by
        show r6FamScore (fun t : R6Task => if t.rules = [] then (1 : Rat) else 0) [⟨[], []⟩] -
          r6FamScore (fun t : R6Task => if t.rules = [] then (1 : Rat) else 0) [⟨[], []⟩] = 0
        simp [r6FamScore]
        grind
      have hgain : r6FamGain (fun _ : R6Task => (0 : Rat)) [⟨[], []⟩] = 0 := by
        simp [r6FamGain]
        grind
      rw [hspec, hgain]
      exact decide_eq_true ⟨by grind, by grind⟩
    rw [hdisj, hX]
    rfl
  · show r6FamScore (fun t : R6Task => if t.rules = [] then (1 : Rat) else 0)
        [⟨[], []⟩] = 1
    simp [r6FamScore]
    grind
#print axioms red6_schema_disjoint_shared_empty_task

/-! ## §R31. The aggregation fix, attacked as LANDED (Bridge §7).

    Blue's §7 restates the keystone on sum-of-maxes and ADMITS the
    old max-of-sums threshold was the STRONGER one ("the old
    keystone's threshold was therefore the STRONGER (smaller) one;
    the engine's X is looser"). The fix is therefore a WEAKENING,
    not a tightening — and blue's `bg7_witness_consistent`
    celebrates the witness spec 3/2 PASSING the new keystone.
    These theorems quantify exactly what the fix costs, in a
    two-baseline pair model (A-task-gain, B-task-gain per task):
    the loosening is UNBOUNDED in family size (R31a), the credited
    gain is a patchwork no single baseline achieves (R31b), and
    the exact boundary where the fix is free is pointwise
    domination (R31c). -/

/-- Sum-of-maxes over per-task baseline pairs. -/
def r6SumMax (gains : List (Rat × Rat)) : Rat :=
  (gains.map (fun p => max p.1 p.2)).sum

/-- Max-of-sums over per-task baseline pairs. -/
def r6MaxSum (gains : List (Rat × Rat)) : Rat :=
  max (gains.map Prod.fst).sum (gains.map Prod.snd).sum

theorem r6fstSum_le_sumMax (gains : List (Rat × Rat)) :
    (gains.map Prod.fst).sum ≤ r6SumMax gains := by
  induction gains with
  | nil => simp [r6SumMax]
  | cons p gains ih =>
    show p.1 + (gains.map Prod.fst).sum ≤ max p.1 p.2 + r6SumMax gains
    grind
#print axioms r6fstSum_le_sumMax

theorem r6sndSum_le_sumMax (gains : List (Rat × Rat)) :
    (gains.map Prod.snd).sum ≤ r6SumMax gains := by
  induction gains with
  | nil => simp [r6SumMax]
  | cons p gains ih =>
    show p.2 + (gains.map Prod.snd).sum ≤ max p.1 p.2 + r6SumMax gains
    grind
#print axioms r6sndSum_le_sumMax

/-- Max-of-sums never exceeds sum-of-maxes (blue's
    `bg7_maxSum_le_sumMax`, re-proved here in the pair model). -/
theorem r6_maxSum_le_sumMax (gains : List (Rat × Rat)) :
    r6MaxSum gains ≤ r6SumMax gains := by
  show max (gains.map Prod.fst).sum (gains.map Prod.snd).sum ≤ r6SumMax gains
  grind [r6fstSum_le_sumMax gains, r6sndSum_le_sumMax gains]
#print axioms r6_maxSum_le_sumMax

/-- The §H2 witness pattern, repeated K times: A wins the odd
    tasks, B wins the even tasks. -/
def r6Witness : Nat → List (Rat × Rat)
  | 0 => []
  | k + 1 => (1, 0) :: (0, 1) :: r6Witness k

theorem r6Witness_fstSum (K : Nat) :
    ((r6Witness K).map Prod.fst).sum = (K : Rat) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hcast : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := by simp
    rw [hcast]
    show (1 : Rat) + ((0 : Rat) + ((r6Witness K).map Prod.fst).sum) = (K : Rat) + 1
    rw [ih]
    grind
#print axioms r6Witness_fstSum

theorem r6Witness_sndSum (K : Nat) :
    ((r6Witness K).map Prod.snd).sum = (K : Rat) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hcast : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := by simp
    rw [hcast]
    show (0 : Rat) + ((1 : Rat) + ((r6Witness K).map Prod.snd).sum) = (K : Rat) + 1
    rw [ih]
    grind
#print axioms r6Witness_sndSum

theorem r6Witness_sumMax (K : Nat) :
    r6SumMax (r6Witness K) = 2 * (K : Rat) := by
  induction K with
  | zero => simp [r6SumMax, r6Witness]
  | succ K ih =>
    have hcast : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := by simp
    rw [hcast]
    show (1 : Rat) + (1 + r6SumMax (r6Witness K)) = 2 * ((K : Rat) + 1)
    rw [ih]
    grind
#print axioms r6Witness_sumMax

theorem r6Witness_maxSum (K : Nat) :
    r6MaxSum (r6Witness K) = (K : Rat) := by
  show max (((r6Witness K).map Prod.fst).sum) (((r6Witness K).map Prod.snd).sum) = (K : Rat)
  rw [r6Witness_fstSum, r6Witness_sndSum]
  grind
#print axioms r6Witness_maxSum

/-- R31a: THE FIX LOOSENS WITHOUT BOUND. For every K ≥ 1 there is a
    measured spec (K + 1/2) that PASSES the sum-of-maxes X
    (threshold 2K) and FAILS the max-of-sums hX (threshold K).
    The §H2 witness (K = 1, spec 3/2) is the smallest case; the
    gap 2K − K = K grows with the family. Blue's
    `bg7_witness_consistent` shows the witness passing the new
    keystone — that passing IS the loosening: the fixed keystone
    certifies solvers the old keystone caught. -/
theorem red6_fix_loosens_unbounded (K : Nat) (hK : 1 ≤ K) :
    ∃ spec : Rat, 0 ≤ spec ∧ spec ≤ r6SumMax (r6Witness K) ∧
      ¬ spec ≤ r6MaxSum (r6Witness K) := by
  refine ⟨(K : Rat) + 1 / 2, ?_, ?_, ?_⟩
  · have h0 : (0 : Rat) ≤ (K : Rat) := by exact_mod_cast Nat.zero_le K
    grind
  · rw [r6Witness_sumMax]
    have hK' : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
    grind
  · rw [r6Witness_maxSum]
    grind
#print axioms red6_fix_loosens_unbounded

/-- R31b: SUM-OF-MAXES CREDITS A PATCHWORK — the FRANKENSTEIN gain.
    On the witness, each baseline's total is K while the credited
    family gain is 2K: NO single baseline achieves what the audit
    reports. Blue's §7 says it plainly ("no single baseline needs
    to dominate the whole family for the audit to report a large
    gain; a different baseline can win each task") — the credited
    gain is the gain of a committee that exists only task by task,
    never as one procedure. The audit gain thereby ceases to be
    "what a shortcut procedure achieves". -/
theorem red6_sumMax_frankenstein (K : Nat) (hK : 1 ≤ K) :
    ((r6Witness K).map Prod.fst).sum = (K : Rat) ∧
    ((r6Witness K).map Prod.snd).sum = (K : Rat) ∧
    r6SumMax (r6Witness K) = 2 * (K : Rat) ∧
    (K : Rat) < r6SumMax (r6Witness K) := by
  refine ⟨r6Witness_fstSum K, r6Witness_sndSum K, r6Witness_sumMax K, ?_⟩
  rw [r6Witness_sumMax]
  have hK' : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
  grind
#print axioms red6_sumMax_frankenstein

/-- Sum-of-maxes equals the first baseline's sum under pointwise
    domination (the winner never varies). -/
theorem r6SumMax_eq_fst_of_dom (gains : List (Rat × Rat))
    (h : ∀ p ∈ gains, p.2 ≤ p.1) :
    r6SumMax gains = (gains.map Prod.fst).sum := by
  induction gains with
  | nil => rfl
  | cons p gains ih =>
    show max p.1 p.2 + r6SumMax gains = p.1 + (gains.map Prod.fst).sum
    rw [ih (fun q hq => h q (by simp [hq]))]
    have hp : max p.1 p.2 = p.1 := by grind [h p (by simp)]
    rw [hp]
#print axioms r6SumMax_eq_fst_of_dom

/-- The second baseline's sum is below the first's under pointwise
    domination. -/
theorem r6sndSum_le_fstSum_of_dom (gains : List (Rat × Rat))
    (h : ∀ p ∈ gains, p.2 ≤ p.1) :
    (gains.map Prod.snd).sum ≤ (gains.map Prod.fst).sum := by
  induction gains with
  | nil => simp
  | cons p gains ih =>
    show p.2 + (gains.map Prod.snd).sum ≤ p.1 + (gains.map Prod.fst).sum
    have hp : p.2 ≤ p.1 := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    grind
#print axioms r6sndSum_le_fstSum_of_dom

/-- R31c: THE EXACT BOUNDARY WHERE THE FIX IS FREE. If one baseline
    dominates pointwise (its per-task gain is ≥ the other's on
    EVERY task), sum-of-maxes EQUALS max-of-sums — the fix costs
    nothing. The fix is free exactly when the audit's per-task
    winner never varies; the moment the winner varies across
    tasks, the two aggregations separate (R31a) and the fix
    loosens the check. -/
theorem red6_fix_boundary (gains : List (Rat × Rat))
    (h : ∀ p ∈ gains, p.2 ≤ p.1) :
    r6SumMax gains = r6MaxSum gains := by
  rw [r6SumMax_eq_fst_of_dom gains h]
  show (gains.map Prod.fst).sum =
    max (gains.map Prod.fst).sum (gains.map Prod.snd).sum
  grind [r6sndSum_le_fstSum_of_dom gains h]
#print axioms red6_fix_boundary

/-- R31d: THE §H2 WITNESS, CONCRETE (blue's `bg7_witness_consistent`
    reproduced in the pair model): per-task gains (1,0)/(0,1),
    spec 3/2 passes sum-of-maxes (2) and fails max-of-sums (1).
    CONFIRMED as stated by blue — and the sting stands: under the
    FIXED keystone this solver PASSES. -/
theorem red6_engine_X_not_bridge_hX :
    ∃ spec : Rat, 0 ≤ spec ∧ spec ≤ r6SumMax [(1, 0), (0, 1)] ∧
      ¬ spec ≤ r6MaxSum [(1, 0), (0, 1)] := by
  refine ⟨3 / 2, by grind, ?_, ?_⟩
  · simp only [r6SumMax, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    grind
  · simp only [r6MaxSum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    grind
#print axioms red6_engine_X_not_bridge_hX

/-! ## §R32. The 7-baseline Bridge (Bridge §7), attacked as LANDED.

    Blue's §7 restates the Bridge on sum-of-maxes with seven
    baselines and answers R28a–e itself (`bg7_identification_fails_new`,
    `bg7_keystone_without_hcover_false`, `bg7_bound_fails_without_identification`,
    `bg7_raw_vs_contentful` — all reproduced CONFIRMED by blue).
    What remains for red: (R32a) the seed-317 widening, confirmed
    as arithmetic; (R32b) the corrected §6 docstring — CLOSED by
    blue, no theorem; (R32c) the plug between the §7 keystone and
    the engine's checker is EXACTLY the seven identifications —
    without them the two thresholds are independent and disagree
    in BOTH directions; (R32d) the §7 keystone's family is the
    9-bundle while the engine's held-out family is an arbitrary
    issued family — the thresholds differ across families, so the
    keystone does not cover the engine's actual held-out runs. -/

/-- Verbatim copy of blue's `bgListMaxNat`. -/
def r6ListMaxNat : List Nat → Nat := List.foldr max 0

/-- Verbatim copy of blue's `bgEngGain`. -/
def r6EngGain (ks : List Nat) (n : Nat) : Rat :=
  if n = 0 then 0 else (r6ListMaxNat ks : Rat) / (n : Rat)

/-- R32a: SEED-317 WIDENING, CONFIRMED as arithmetic (blue's
    `bg7_strengthening_seed317`, re-proved with red's copies):
    3-baseline gain 16/19, 7-baseline gain 17/19, pin width
    9·gain grows with it. The widening is real and its direction
    is correct (widening preserves true pins) — but the numbers
    [13, 10, 16] are blue's CLAIMED seed-317 baseline counts;
    no engine run file I can cite establishes greedy = 13 and
    template = 10 on seed 317 (verification establishes only
    local-search 16/19 and lookahead 17/19 there). The
    attribution is UNVERIFIED, not a Lean refutation — flagged
    for the verification team's engine check. -/
theorem red6_gain7_above_gain3_seed317 :
    r6EngGain [13, 10, 16] 19 = 16 / 19 ∧
    r6EngGain [13, 10, 16, 17, 16, 16, 15] 19 = 17 / 19 ∧
    (16 : Rat) / 19 < 17 / 19 ∧
    9 * r6EngGain [13, 10, 16] 19 <
      9 * r6EngGain [13, 10, 16, 17, 16, 16, 15] 19 := by
  have h1 : r6EngGain [13, 10, 16] 19 = (16 : Rat) / 19 := by
    simp [r6EngGain, r6ListMaxNat]
  have h2 : r6EngGain [13, 10, 16, 17, 16, 16, 15] 19 = (17 : Rat) / 19 := by
    simp [r6EngGain, r6ListMaxNat]
  refine ⟨h1, h2, by grind, by rw [h1, h2]; grind⟩
#print axioms red6_gain7_above_gain3_seed317

/-- Per-task best of seven baseline shares. -/
def r6TaskMax (bs : List Rat) : Rat := bs.foldr max 0

/-- Family gain from the LEAN specs: per-task best over the seven
    baselines' Lean spec shares. -/
def r6LeanGain (tasks : List (List Rat × List Rat)) : Rat :=
  (tasks.map (fun p => r6TaskMax p.1)).sum

/-- Family gain from the ENGINE shares: per-task best over the seven
    baselines' coded rule-count shares. -/
def r6EngGain7 (tasks : List (List Rat × List Rat)) : Rat :=
  (tasks.map (fun p => r6TaskMax p.2)).sum

theorem r6sum_map_replicate (f : α → Rat) (t : α) (n : Nat) :
    ((List.replicate n t).map f).sum = (n : Rat) * f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    rw [Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms r6sum_map_replicate

theorem r6TaskMax_ones_zero : r6TaskMax [1, 0, 0, 0, 0, 0, 0] = 1 := by
  decide
#print axioms r6TaskMax_ones_zero

theorem r6TaskMax_all_zero : r6TaskMax [0, 0, 0, 0, 0, 0, 0] = 0 := by
  decide
#print axioms r6TaskMax_all_zero

theorem r6TaskMax_zero_one : r6TaskMax [0, 1, 0, 0, 0, 0, 0] = 1 := by
  decide
#print axioms r6TaskMax_zero_one

/-- R32c: THE §7 PLUG IS EXACTLY THE SEVEN IDENTIFICATIONS.
    Without them, the Lean threshold (`r6LeanGain`, from the
    baselines' Lean spec functions) and the engine threshold
    (`r6EngGain7`, from the coded rule-count shares) are
    INDEPENDENT and disagree in BOTH directions: a solver with
    measured spec 5 passes the keystone's hX (Lean threshold 9)
    while failing the engine's X (engine threshold 0), and a
    solver with measured spec 5 passes the engine's X (threshold
    9) while failing the keystone's hX (threshold 0). The §7
    keystone takes the engine's checker output ONLY through
    `bg7_famGain_eq_engine_sum`, whose seven premises are the
    identifications — assumed, never proved, and failing for
    the four new baselines by blue's own
    `bg7_identification_fails_new`. -/
theorem red6_thresholds_independent_without_identification :
    (∃ tasks : List (List Rat × List Rat), ∃ spec : Rat,
      0 ≤ spec ∧ spec ≤ r6LeanGain tasks ∧ ¬ spec ≤ r6EngGain7 tasks) ∧
    (∃ tasks : List (List Rat × List Rat), ∃ spec : Rat,
      0 ≤ spec ∧ spec ≤ r6EngGain7 tasks ∧ ¬ spec ≤ r6LeanGain tasks) := by
  constructor
  · refine ⟨List.replicate 9 ([1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]),
      5, by grind, ?_, ?_⟩
    · show (5 : Rat) ≤ r6LeanGain
        (List.replicate 9 ([1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]))
      show (5 : Rat) ≤
        ((List.replicate 9 ([1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0])).map
          (fun p => r6TaskMax p.1)).sum
      rw [r6sum_map_replicate, r6TaskMax_ones_zero]
      grind
    · show ¬ (5 : Rat) ≤ r6EngGain7
        (List.replicate 9 ([1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]))
      show ¬ (5 : Rat) ≤
        ((List.replicate 9 ([1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0])).map
          (fun p => r6TaskMax p.2)).sum
      rw [r6sum_map_replicate, r6TaskMax_all_zero]
      grind
  · refine ⟨List.replicate 9 ([0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]),
      5, by grind, ?_, ?_⟩
    · show (5 : Rat) ≤ r6EngGain7
        (List.replicate 9 ([0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]))
      show (5 : Rat) ≤
        ((List.replicate 9 ([0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0])).map
          (fun p => r6TaskMax p.2)).sum
      rw [r6sum_map_replicate, r6TaskMax_ones_zero]
      grind
    · show ¬ (5 : Rat) ≤ r6LeanGain
        (List.replicate 9 ([0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]))
      show ¬ (5 : Rat) ≤
        ((List.replicate 9 ([0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0])).map
          (fun p => r6TaskMax p.1)).sum
      rw [r6sum_map_replicate, r6TaskMax_all_zero]
      grind
#print axioms red6_thresholds_independent_without_identification

/-- Family gain over an arbitrary family of tasks (per-task best
    of seven baseline shares). -/
def r6FamGainTasks (tasks : List (List Rat)) : Rat :=
  (tasks.map r6TaskMax).sum

/-- R32d: THE §7 KEYSTONE'S FAMILY IS NOT THE ENGINE'S FAMILY.
    The §7 keystone sums over the 9-bundle of capability-tasks
    (`bgBundle`); the engine's held-out checker sums over the
    issued family F (3 tasks by default, 2 held-out in the
    verification pair). On the §H2 witness per-task gains the
    9-bundle threshold is 2 while a 1-task family's threshold
    is 1: the keystone's threshold is NOT the engine's threshold
    for a run on that family. The §7 plug
    (`bg7_famGain_eq_engine_sum`) holds only when the run's
    family IS the bundle; the §7 keystone therefore does not
    cover the engine's actual held-out runs, and no theorem in
    §7 bridges the family gap. -/
theorem red6_keystone_family_mismatch :
    ∃ (bundle fam : List (List Rat)),
      r6FamGainTasks bundle = 2 ∧ r6FamGainTasks fam = 1 ∧
      bundle.length = 9 ∧ fam.length = 1 := by
  refine ⟨[[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0]],
    [[1, 0, 0, 0, 0, 0, 0]], ?_, ?_, rfl, rfl⟩
  · show (r6FamGainTasks [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0]]) = 2
    simp only [r6FamGainTasks, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, r6TaskMax_ones_zero, r6TaskMax_zero_one, r6TaskMax_all_zero]
    grind
  · show (r6FamGainTasks [[1, 0, 0, 0, 0, 0, 0]]) = 1
    simp only [r6FamGainTasks, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, r6TaskMax_ones_zero]
    grind
#print axioms red6_keystone_family_mismatch


/-! ## §R33. Beam width for ARBITRARY widths (generalizing R29f).

    Round 5 left this open: `red5_beam_width_general_pow2` covered
    only widths 2^p, and Bridge §7 states the boundary plainly
    ("powers of 2 only, arbitrary widths OPEN, obstruction named
    exactly: beam-invariant induction proved by red only with
    powers-of-2 counting; general-w counting step not proved; no
    reduction from 2^p to w because beam is non-monotone, R29e").
    This section closes it. The obstruction was real — the
    doubling take lemma (`bqTake_two_mul_flatMap`) only handles
    even takes — but it dissolves into two lemmas: a general
    take/flatMap lemma for w ≤ 2k (R33a), and an odd-take lemma
    (R33b) whose "extra element ends in false" handles the parity
    boundary w = 2^(m+1) − 1, the exact place where the even
    argument fails. From these: a general rank lemma (R33c), a
    general beam invariant (R33d), and the general width theorem
    (R33e): for EVERY w ≥ 1 and EVERY n ≥ 2 with w < 2^(n−1),
    beam-w misses ([CountEq n], n) while brute force solves it.
    The boundary is exact for the rank lemma (R33f): at
    w = 2^(n−1) the all-true prefix IS in the take. -/

/-- R33a: GENERAL take/flatMap. Taking w elements of the flatMap
    needs only the first k elements of the source list, whenever
    w ≤ 2k (each source element contributes 2). The doubling
    lemma is the case w = 2k. -/
theorem r6Take_flatMap_le (w k : Nat) (l : List BqDrawing) (h : w ≤ 2 * k) :
    ((l.flatMap (fun d => [d ++ [false], d ++ [true]])).take w) =
    (((l.take k).flatMap (fun d => [d ++ [false], d ++ [true]])).take w) := by
  induction l generalizing k w with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero =>
      have hw : w = 0 := by omega
      simp [hw]
    | succ k =>
      have e1 : ((a :: l).flatMap (fun d => [d ++ [false], d ++ [true]])) =
          [a ++ [false], a ++ [true]] ++
            l.flatMap (fun d => [d ++ [false], d ++ [true]]) := rfl
      have e2 : ((a :: l).take (k + 1)).flatMap (fun d => [d ++ [false], d ++ [true]]) =
          [a ++ [false], a ++ [true]] ++
            (l.take k).flatMap (fun d => [d ++ [false], d ++ [true]]) := by
        show ((a :: l.take k).flatMap (fun d => [d ++ [false], d ++ [true]])) = _
        rfl
      rw [e1, e2, List.take_append, List.take_append]
      simp only [List.length_cons, List.length_nil]
      by_cases hw2 : w ≤ 2
      · have hz : w - 2 = 0 := by omega
        rw [hz]
        simp
      · have h1 : ([a ++ [false], a ++ [true]] : List BqDrawing).take w =
            [a ++ [false], a ++ [true]] := by
          apply List.take_of_length_le
          show (2 : Nat) ≤ w
          omega
        rw [h1]
        congr 1
        exact ih (w - 2) k (by omega)
#print axioms r6Take_flatMap_le

/-- R33b: ODD take/flatMap — the parity boundary. Taking 2k+1
    elements of the flatMap is the flatMap of the first k source
    elements, PLUS the first element of the flatMap of the rest —
    which is always a FALSE-branch element (d ++ [false]).
    This is the lemma the even-only argument cannot supply: at
    w = 2^(m+1) − 1 the extra element is the false branch of the
    all-true prefix, never the all-true prefix itself. -/
theorem r6Take_flatMap_odd (k : Nat) (l : List BqDrawing) :
    ((l.flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 * k + 1)) =
    ((l.take k).flatMap (fun d => [d ++ [false], d ++ [true]])) ++
      (((l.drop k).flatMap (fun d => [d ++ [false]])).take 1) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hih := ih k
      have e1 : ((a :: l).flatMap (fun d => [d ++ [false], d ++ [true]])) =
          [a ++ [false], a ++ [true]] ++
            l.flatMap (fun d => [d ++ [false], d ++ [true]]) := rfl
      have e2 : ((a :: l).take (k + 1)).flatMap (fun d => [d ++ [false], d ++ [true]]) =
          [a ++ [false], a ++ [true]] ++
            (l.take k).flatMap (fun d => [d ++ [false], d ++ [true]]) := by
        show ((a :: l.take k).flatMap (fun d => [d ++ [false], d ++ [true]])) = _
        rfl
      have e3 : ((a :: l).drop (k + 1)).flatMap (fun d => [d ++ [false]]) =
          (l.drop k).flatMap (fun d => [d ++ [false]]) := by
        show ((l.drop k).flatMap (fun d => [d ++ [false]])) = _
        rfl
      rw [e1, e2, e3]
      have htake : (([a ++ [false], a ++ [true]] ++
          l.flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 * (k + 1) + 1)) =
        [a ++ [false], a ++ [true]] ++
          (l.flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 * k + 1) := by
        rw [List.take_append]
        have h1 : ([a ++ [false], a ++ [true]] : List BqDrawing).take (2 * (k + 1) + 1) =
            [a ++ [false], a ++ [true]] := by
          apply List.take_of_length_le
          show (2 : Nat) ≤ 2 * (k + 1) + 1
          omega
        have h2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
        simp only [List.length_cons, List.length_nil]
        rw [h1, h2]
      rw [htake, hih, List.append_assoc]
#print axioms r6Take_flatMap_odd

/-- R33c: GENERAL rank lemma. The all-true prefix is NOT among the
    first w lex prefixes, for EVERY w < 2^m — not just powers of
    2. Even w reuses the doubling lemma; odd w uses R33b, and the
    extra element ends in false. -/
theorem r6AllTrue_not_mem_take (m w : Nat) (h : w < 2 ^ m) :
    List.replicate m true ∉ (bqLex m).take w := by
  induction m generalizing w with
  | zero =>
    have hw : w = 0 := by
      have h1 : w < 1 := by simpa using h
      omega
    simp [hw, bqLex]
  | succ m ih =>
    obtain ⟨k, hk⟩ : ∃ k, w = 2 * k ∨ w = 2 * k + 1 := ⟨w / 2, by omega⟩
    rcases hk with rfl | rfl
    · -- Even: w = 2k.
      have hkm : k < 2 ^ m := by
        have hpow : (2 : Nat) ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; grind
        omega
      have hdouble : ((bqLex (m + 1)).take (2 * k)) =
          ((bqLex m).take k).flatMap (fun d => [d ++ [false], d ++ [true]]) := by
        show ((bqLex m).flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 * k) = _
        rw [bqTake_two_mul_flatMap]
      rw [hdouble]
      rw [List.mem_flatMap]
      intro hmem
      obtain ⟨d, hd, hdmem⟩ := hmem
      rw [List.mem_cons] at hdmem
      rcases hdmem with hdmem | hdmem
      · have hlen : d.length = m := bqLex_mem_length m d (by exact List.mem_of_mem_take hd)
        have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
          List.replicate_succ'
        rw [hrep] at hdmem
        have happ := List.append_inj hdmem (by rw [hlen]; simp)
        simp at happ
      · rw [List.mem_singleton] at hdmem
        have hlen : d.length = m := bqLex_mem_length m d (by exact List.mem_of_mem_take hd)
        have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
          List.replicate_succ'
        rw [hrep] at hdmem
        have happ := List.append_inj hdmem (by rw [hlen]; simp)
        exact ih k hkm (by rw [happ.1]; exact hd)
    · -- Odd: w = 2k+1.
      have hkm : k < 2 ^ m := by
        have hpow : (2 : Nat) ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; grind
        omega
      have hodd : ((bqLex (m + 1)).take (2 * k + 1)) =
          ((bqLex m).take k).flatMap (fun d => [d ++ [false], d ++ [true]]) ++
            (((bqLex m).drop k).flatMap (fun d => [d ++ [false]])).take 1 := by
        show ((bqLex m).flatMap (fun d => [d ++ [false], d ++ [true]])).take (2 * k + 1) = _
        rw [r6Take_flatMap_odd]
      rw [hodd, List.mem_append]
      intro hmem
      rcases hmem with hmem | hmem
      · rw [List.mem_flatMap] at hmem
        obtain ⟨d, hd, hdmem⟩ := hmem
        rw [List.mem_cons] at hdmem
        rcases hdmem with hdmem | hdmem
        · have hlen : d.length = m := bqLex_mem_length m d (by exact List.mem_of_mem_take hd)
          have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
            List.replicate_succ'
          rw [hrep] at hdmem
          have happ := List.append_inj hdmem (by rw [hlen]; simp)
          simp at happ
        · rw [List.mem_singleton] at hdmem
          have hlen : d.length = m := bqLex_mem_length m d (by exact List.mem_of_mem_take hd)
          have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
            List.replicate_succ'
          rw [hrep] at hdmem
          have happ := List.append_inj hdmem (by rw [hlen]; simp)
          exact ih k hkm (by rw [happ.1]; exact hd)
      · -- The extra element ends in false.
        have hmem1 : List.replicate (m + 1) true ∈
            ((bqLex m).drop k).flatMap (fun d => [d ++ [false]]) :=
          List.mem_of_mem_take hmem
        rw [List.mem_flatMap] at hmem1
        obtain ⟨d, hd, hdmem⟩ := hmem1
        rw [List.mem_singleton] at hdmem
        have hlen : d.length = m := bqLex_mem_length m d (by
          exact List.mem_of_mem_drop hd)
        have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
          List.replicate_succ'
        rw [hrep] at hdmem
        have happ := List.append_inj hdmem (by rw [hlen]; simp)
        simp at happ
#print axioms r6AllTrue_not_mem_take

/-- R33d: THE BEAM INVARIANT, GENERAL WIDTH. Before the last step,
    every prefix scores 0, so the stable sort is the identity and
    the beam is exactly the first w lex prefixes — for EVERY w,
    not just powers of 2. The step uses R33a (w ≤ 2w) where the
    pow2 proof used the doubling lemma. -/
theorem r6BeamW_eq_take_lex (w m n : Nat) (hw : 1 ≤ w) (hm : m < n) :
    bqBeamW w [.CountEq n] m = (bqLex m).take w := by
  induction m with
  | zero =>
    show [[]] = (bqLex 0).take w
    show [[]] = ([[]] : List BqDrawing).take w
    exact (bqTake_singleton [] _ hw).symm
  | succ m ih =>
    have hm' : m < n := by omega
    have hstep := bqBeamW_step w [.CountEq n] m
    rw [hstep, ih hm']
    have hscores : ∀ d ∈ ((bqLex m).take w).flatMap
        (fun e => [e ++ [false], e ++ [true]]),
        bqCountSat [.CountEq n] d = 0 := by
      intro d hd
      rw [List.mem_flatMap] at hd
      obtain ⟨e, he, hd2⟩ := hd
      rw [List.mem_cons] at hd2
      rcases hd2 with hd2 | hd2
      · rw [hd2]
        apply red5_countEq_prefix_score_zero
        have hlen : e.length = m :=
          bqLex_mem_length m e (List.mem_of_mem_take he)
        have hll : (e ++ [false]).length = m + 1 := by
          simp [List.length_append, hlen]
        rw [hll]
        omega
      · rw [List.mem_singleton] at hd2
        rw [hd2]
        apply red5_countEq_prefix_score_zero
        have hlen : e.length = m :=
          bqLex_mem_length m e (List.mem_of_mem_take he)
        have hll : (e ++ [true]).length = m + 1 := by
          simp [List.length_append, hlen]
        rw [hll]
        omega
    show ((bqSortByScore [.CountEq n]
        (((bqLex m).take w).flatMap
          (fun e => [e ++ [false], e ++ [true]]))).take w)
      = (bqLex (m + 1)).take w
    rw [bqSortByScore_eq_of_const _ _ 0 hscores]
    show (((bqLex m).take w).flatMap
        (fun e => [e ++ [false], e ++ [true]])).take w =
      ((bqLex m).flatMap (fun e => [e ++ [false], e ++ [true]])).take w
    exact (r6Take_flatMap_le w w (bqLex m) (by omega)).symm
#print axioms r6BeamW_eq_take_lex

/-- R33e: THE GENERAL BEAM-WIDTH THEOREM. For EVERY width w ≥ 1
    and EVERY size m ≥ 1 with w < 2^m, beam-w misses the
    CountEq-only task ([CountEq (m+1)], m+1) while brute force
    solves it. The beam keeps the first w lex prefixes; the
    all-true prefix (rank 2^m − 1) is pruned before the final
    cell, after which no surviving prefix can complete to the
    all-true solution. This closes the Round 5 open problem
    (arbitrary widths) and the boundary Bridge §7 names as open. -/
theorem red6_beam_width_general (w m : Nat) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (hlt : w < 2 ^ m) :
    aqScore (bqBeamSolveW w) ([.CountEq (m + 1)], m + 1) = 0 ∧
    aqScore bqBrute ([.CountEq (m + 1)], m + 1) = 1 := by
  have hsol : bqSatisfiesB [.CountEq (m + 1)]
      (List.replicate (m + 1) true) = true := by
    simp [bqSatisfiesB, bqEval]
  have hne : bqSolutions [.CountEq (m + 1)] (m + 1) ≠ [] := by
    intro hempty
    have hmem : List.replicate (m + 1) true ∈
        bqSolutions [.CountEq (m + 1)] (m + 1) := by
      show List.replicate (m + 1) true ∈
        (bqAll (m + 1)).filter (bqSatisfiesB [.CountEq (m + 1)])
      rw [List.mem_filter]
      exact ⟨bqAll_mem_all_true _, hsol⟩
    rw [hempty] at hmem
    exact absurd hmem (by simp)
  obtain ⟨d, ds, hds⟩ : ∃ d ds, bqSolutions [.CountEq (m + 1)] (m + 1) = d :: ds := by
    cases h : bqSolutions [.CountEq (m + 1)] (m + 1) with
    | nil => exact absurd h hne
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hbr : bqBrute (m + 1) [.CountEq (m + 1)] = d := by
    simp [bqBrute, hds]
  have hdmem : d ∈ bqSolutions [.CountEq (m + 1)] (m + 1) := by
    rw [hds]; simp
  have hdsat : bqSatisfiesB [.CountEq (m + 1)] d = true :=
    (List.mem_filter.mp hdmem).2
  have hbrute : aqScore bqBrute ([.CountEq (m + 1)], m + 1) = 1 := by
    show (if bqSatisfiesB [.CountEq (m + 1)] (bqBrute (m + 1) [.CountEq (m + 1)]) = true
      then (1 : Rat) else 0) = 1
    rw [hbr, hdsat]
    simp
  refine ⟨?_, ?_⟩
  · -- Beam misses.
    have hbeam : bqBeamW w [.CountEq (m + 1)] m =
        (bqLex m).take w :=
      r6BeamW_eq_take_lex w m (m + 1) hw (by omega)
    have hnot : List.replicate m true ∉ (bqLex m).take w :=
      r6AllTrue_not_mem_take m w hlt
    have hnsat : bqSatisfiesB [.CountEq (m + 1)]
        (bqBeamSolveW w (m + 1) [.CountEq (m + 1)]) = false := by
      cases hcase : bqBeamW w [.CountEq (m + 1)] (m + 1) with
      | nil =>
        have hred : bqBeamSolveW w (m + 1) [.CountEq (m + 1)] =
            List.replicate (m + 1) false := by
          simp [bqBeamSolveW, hcase]
        rw [hred]
        have hfilt : (List.replicate (m + 1) false).filter id = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rw [List.mem_replicate] at hx
          obtain ⟨_, rfl⟩ := hx
          simp
        have hne0 : (0 : Nat) ≠ m + 1 := by omega
        have hbe : ((0 : Nat) == m + 1) = false := by
          simp only [Bool.eq_false_iff]
          intro h
          exact hne0 (beq_iff_eq.mp h)
        simp [bqSatisfiesB, bqEval, hfilt, hbe]
      | cons e es =>
        have hred : bqBeamSolveW w (m + 1) [.CountEq (m + 1)] = e := by
          simp [bqBeamSolveW, hcase]
        rw [hred]
        have hstep2 : bqBeamW w [.CountEq (m + 1)] (m + 1) =
            bqBeamStepW w [.CountEq (m + 1)]
              (bqBeamW w [.CountEq (m + 1)] m) :=
          bqBeamW_step _ _ _
        have hmem : e ∈ bqBeamStepW w [.CountEq (m + 1)]
            (bqBeamW w [.CountEq (m + 1)] m) := by
          rw [← hstep2, hcase]
          exact List.mem_cons_self
        have hmem2 : e ∈ (bqSortByScore [.CountEq (m + 1)]
            ((bqBeamW w [.CountEq (m + 1)] m).flatMap
              (fun d => [d ++ [false], d ++ [true]]))) := by
          exact List.mem_of_mem_take hmem
        have hmem3 : e ∈ (bqBeamW w [.CountEq (m + 1)] m).flatMap
            (fun d => [d ++ [false], d ++ [true]]) := by
          exact (bqSortByScore_mem_iff _ _ _).mp hmem2
        rw [List.mem_flatMap] at hmem3
        obtain ⟨f, hf, hef⟩ := hmem3
        have hfbeam : f ∈ (bqLex m).take w := by
          rw [← hbeam]; exact hf
        have hflen : f.length = m :=
          bqLex_mem_length _ f (List.mem_of_mem_take hfbeam)
        have hfnot : f ≠ List.replicate m true := by
          intro hfeq
          exact hnot (by rw [← hfeq]; exact hfbeam)
        have hsat_single : ∀ (d : BqDrawing),
            bqSatisfiesB [.CountEq (m + 1)] d = bqEval (.CountEq (m + 1)) d := by
          intro d
          simp [bqSatisfiesB]
        rw [List.mem_cons] at hef
        rcases hef with hef | hef
        · rw [hef, hsat_single]
          have hev : (((f ++ [false]).filter id).length == (m + 1)) = false := by
            have hflt : ((f ++ [false]).filter id).length = (f.filter id).length := by
              simp [List.filter_append]
            rw [hflt]
            have hle : (f.filter id).length ≤ f.length := List.length_filter_le _ _
            rw [hflen] at hle
            have hne2 : (f.filter id).length ≠ m + 1 := by omega
            simp only [Bool.eq_false_iff]
            intro h
            exact hne2 (beq_iff_eq.mp h)
          exact hev
        · rw [List.mem_singleton] at hef
          rw [hef, hsat_single]
          have hev : (((f ++ [true]).filter id).length == (m + 1)) = false := by
            have hlen2 : (f ++ [true]).length = m + 1 := by
              simp [List.length_append, hflen]
            by_cases hflt : ((f ++ [true]).filter id).length = m + 1
            · exfalso
              have hall : f ++ [true] =
                  List.replicate (f ++ [true]).length true := by
                apply bqFilter_all_true
                rw [hlen2]
                exact hflt
              rw [hlen2] at hall
              have hrep : List.replicate (m + 1) true =
                  List.replicate m true ++ [true] := List.replicate_succ'
              rw [hrep] at hall
              have happ := List.append_inj hall (by simp [hflen])
              exact hfnot happ.1
            · simp only [Bool.eq_false_iff]
              intro h
              exact hflt (beq_iff_eq.mp h)
          exact hev
    show (if bqSatisfiesB [.CountEq (m + 1)]
        (bqBeamSolveW w (m + 1) [.CountEq (m + 1)]) = true
      then (1 : Rat) else 0) = 0
    rw [hnsat]
    simp
  · exact hbrute
#print axioms red6_beam_width_general

/-- R33 (n-form): for EVERY width w ≥ 1 and EVERY size n ≥ 2 with
    w < 2^(n−1), beam-w misses ([CountEq n], n) while brute force
    solves it. The powers-of-2 form is a special case. -/
theorem red6_beam_width_general_n (w n : Nat) (hw : 1 ≤ w) (hn : 2 ≤ n)
    (hlt : w < 2 ^ (n - 1)) :
    aqScore (bqBeamSolveW w) ([.CountEq n], n) = 0 ∧
    aqScore bqBrute ([.CountEq n], n) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hlt' : w < 2 ^ m := by
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hlt
    exact hlt
  exact red6_beam_width_general w m hw hm hlt'
#print axioms red6_beam_width_general_n

/-- FlatMap length: each source element contributes 2. -/
theorem r6flatMap_len (l : List BqDrawing) :
    (l.flatMap (fun d => [d ++ [false], d ++ [true]])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show (([a ++ [false], a ++ [true]] ++
        l.flatMap (fun d => [d ++ [false], d ++ [true]])).length) = 2 * (l.length + 1)
    simp [ih]
    omega
#print axioms r6flatMap_len

/-- Lex lists have 2^m elements. -/
theorem bqLex_length (m : Nat) : (bqLex m).length = 2 ^ m := by
  induction m with
  | zero => simp [bqLex]
  | succ m ih =>
    show ((bqLex m).flatMap (fun d => [d ++ [false], d ++ [true]])).length = 2 ^ (m + 1)
    rw [r6flatMap_len, ih, Nat.pow_succ]
    grind
#print axioms bqLex_length

/-- The all-true prefix is enumerated. -/
theorem bqAllTrue_mem_lex (m : Nat) :
    List.replicate m true ∈ bqLex m := by
  induction m with
  | zero => simp [bqLex]
  | succ m ih =>
    show List.replicate (m + 1) true ∈
      (bqLex m).flatMap (fun d => [d ++ [false], d ++ [true]])
    rw [List.mem_flatMap]
    refine ⟨List.replicate m true, ih, ?_⟩
    have hrep : List.replicate (m + 1) true = List.replicate m true ++ [true] :=
      List.replicate_succ'
    rw [hrep]
    simp
#print axioms bqAllTrue_mem_lex

/-- R33f: THE BOUNDARY IS EXACT for the rank lemma. At w = 2^m the
    all-true prefix IS among the first w lex prefixes (it is the
    last one, index 2^m − 1) — so the miss argument of R33e cannot
    extend past w < 2^m. Whether beam-(2^m) actually SOLVES the
    task (the unique-score-1 argument: only the all-true drawing
    scores 1 at the final step, so the stable sort puts it first)
    is NOT proved here — open, one lemma away. -/
theorem r6AllTrue_mem_take_boundary (m : Nat) :
    List.replicate m true ∈ (bqLex m).take (2 ^ m) := by
  rw [List.take_of_length_le (by simp [bqLex_length])]
  exact bqAllTrue_mem_lex m
#print axioms r6AllTrue_mem_take_boundary


/-! ## §R34. Fluctuation (Mohamed's idea, Addition 1) — attacked in Lean.

    Mohamed's words: "general intelligence can be measured with
    SEVERAL exams plus measuring FLUCTUATION — if fluctuation is
    stable (low) together with high performance, then it is NOT
    luck, it is pure intelligence."

    NO blue formalization of this exists in either blue file
    (grep-confirmed 2026-12-09) — the targets below are formalized
    here from Mohamed's words + the manager's framing + the old
    project's `FluctuationAccuracy.lean` (Round 10), whose
    finite-population Chebyshev machinery is re-proved here with
    `r6` prefixes (the old file's verdict already: the thesis
    SURVIVES conditionally — exactly when bias is zero — and FAILS
    in its absolute form: zero fluctuation does NOT imply accuracy).

    What red proves: the luck half is REAL (Chebyshev holds,
    R34b–c; the bound falls in σ and in n, R34d) AND it is
    EXACTLY the luck half — stability is precision, NOT accuracy
    (R34e flagship: constant-100 exams, var 0, mean 100, compatible
    with L = 0 AND L = 100); the bound can hold while the mean is
    100 away from L (R34f); no uniform variance cap bounds the
    Chebyshev term (R34g — the variance assumption is load-bearing);
    fresh exams with disjoint kinds smuggle nothing (R34h — the
    same witness passes under disjointness); saturation's anchor
    is hH itself (R34i); variance growing with n kills the 1/√n
    decay (R34j); n = 1 is vacuous (R34k). -/

/-- A square is the product with itself. -/
theorem r6_sq_eq (a : Rat) : a ^ 2 = a * a := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
#print axioms r6_sq_eq

/-- Squares are non-negative. -/
theorem r6_sq_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have h3 : (0 : Rat) ≤ -a := Rat.neg_le_neg h2
    have h4 : 0 ≤ (-a) * (-a) := Rat.mul_nonneg h3 h3
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h4
    exact h4
#print axioms r6_sq_nonneg

/-- Zero squared is zero. -/
theorem r6_zero_sq : (0 : Rat) ^ 2 = 0 := by
  rw [r6_sq_eq]
  exact Rat.zero_mul 0
#print axioms r6_zero_sq

/-- Square of a sum (cross term kept as a sum, since core Lean has no
    `ring`). -/
theorem r6_sq_add (a b : Rat) : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by
  have e1 : (a + b) ^ 2 = (a * a + a * b) + (a * b + b * b) := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  have e2 : (a * a + a * b) + (a * b + b * b)
      = a ^ 2 + b ^ 2 + (a * b + a * b) := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    rw [Rat.add_assoc, Rat.add_comm (a * b) (b * b),
      Rat.add_comm (a * b) (b * b + a * b),
      Rat.add_assoc (b * b) (a * b) (a * b),
      ← Rat.add_assoc (a * a) (b * b) (a * b + a * b)]
  exact e1.trans e2
#print axioms r6_sq_add

/-- A positive rational is non-zero. -/
theorem r6_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 :=
  fun h0 => Rat.ne_of_lt h h0.symm
#print axioms r6_ne_of_pos

/-- A non-zero rational has a positive square. -/
theorem r6_sq_pos {a : Rat} (h : a ≠ 0) : 0 < a ^ 2 := by
  rcases (Rat.le_iff_lt_or_eq.mp (r6_sq_nonneg a)) with h1 | h1
  · exact h1
  · exfalso
    apply h
    have h2 : a * a = 0 := by rw [← r6_sq_eq]; exact h1.symm
    exact (Rat.mul_eq_zero.mp h2).elim id id
#print axioms r6_sq_pos

/-- A product of non-zero rationals is non-zero. -/
theorem r6_ne_zero_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rw [Rat.mul_eq_zero] at h
  rcases h with h1 | h2
  · exact ha h1
  · exact hb h2
#print axioms r6_ne_zero_mul

/-- Inversion reverses order (for positives). -/
theorem r6_inv_le_inv {c d : Rat} (hc : 0 < c) (hd : 0 < d) (h : c ≤ d) :
    d⁻¹ ≤ c⁻¹ := by
  have e1 : d⁻¹ * (c * d) = c := by
    rw [← Rat.mul_assoc, Rat.mul_comm d⁻¹ c, Rat.mul_assoc,
      Rat.inv_mul_cancel d (r6_ne_of_pos hd), Rat.mul_one]
  have e2 : c⁻¹ * (c * d) = d := by
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel c (r6_ne_of_pos hc), Rat.one_mul]
  have hle : d⁻¹ * (c * d) ≤ c⁻¹ * (c * d) := by rw [e1, e2]; exact h
  exact Rat.le_of_mul_le_mul_right hle (Rat.mul_pos hc hd)
#print axioms r6_inv_le_inv

/-- Division is antitone in the denominator (for non-negative numerators). -/
theorem r6_div_le_div_left {a c d : Rat} (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d)
    (h : c ≤ d) : a / d ≤ a / c := by
  show a * d⁻¹ ≤ a * c⁻¹
  exact Rat.mul_le_mul_of_nonneg_left (r6_inv_le_inv hc hd h) ha
#print axioms r6_div_le_div_left

/-- Division is monotone in the numerator. -/
theorem r6_div_le_div_right {a b c : Rat} (hc : 0 < c) (h : a ≤ b) :
    a / c ≤ b / c := by
  show a * c⁻¹ ≤ b * c⁻¹
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
#print axioms r6_div_le_div_right

/-- Cross-multiplication form: a/c ≤ b/d iff a*d ≤ b*c (positive denominators). -/
theorem r6_div_le_div {a b c d : Rat} (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) : a / c ≤ b / d := by
  have e1 : a / c * (c * d) = a * d := by
    show a * c⁻¹ * (c * d) = a * d
    rw [← Rat.mul_assoc (a * c⁻¹) c d, Rat.mul_assoc a c⁻¹ c,
      Rat.inv_mul_cancel c (r6_ne_of_pos hc), Rat.mul_one]
  have e2 : b / d * (c * d) = b * c := by
    show b * d⁻¹ * (c * d) = b * c
    rw [← Rat.mul_assoc (b * d⁻¹) c d, Rat.mul_assoc b d⁻¹ c,
      Rat.mul_comm d⁻¹ c, Rat.mul_assoc b (c * d⁻¹) d, Rat.mul_assoc c d⁻¹ d,
      Rat.inv_mul_cancel d (r6_ne_of_pos hd), Rat.mul_one]
  exact Rat.le_of_mul_le_mul_right (by rw [e1, e2]; exact h) (Rat.mul_pos hc hd)
#print axioms r6_div_le_div

/-- One inverted is one. -/
theorem r6_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h10 : (1 : Rat) ≠ 0 := (Rat.ne_of_lt (by decide : (0 : Rat) < 1)).symm
  have h := Rat.mul_inv_cancel (1 : Rat) h10
  rwa [Rat.one_mul] at h
#print axioms r6_inv_one

/-- Rat-valued length of a list. -/
def r6Len : List Rat → Rat
  | [] => 0
  | _ :: xs => 1 + r6Len xs

/-- Sum of a list. -/
def r6Sum : List Rat → Rat
  | [] => 0
  | x :: xs => x + r6Sum xs

/-- Sample mean. -/
def r6Mean (xs : List Rat) : Rat := r6Sum xs / r6Len xs

/-- Sum of squared deviations from a fixed centre m. -/
def r6SqDev (m : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - m) ^ 2 + r6SqDev m xs

/-- Population variance: mean squared deviation from the mean. -/
def r6Var (xs : List Rat) : Rat := r6SqDev (r6Mean xs) xs / r6Len xs

/-- Number of trials whose squared deviation from m reaches δ². -/
def r6Bad (m δ : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (if δ ^ 2 ≤ (x - m) ^ 2 then 1 else 0) + r6Bad m δ xs

theorem r6Len_nonneg : ∀ xs : List Rat, 0 ≤ r6Len xs
  | [] => Rat.le_refl
  | _ :: xs => by
    show (0 : Rat) ≤ 1 + r6Len xs
    have h1 : (0 : Rat) ≤ (1 : Rat) := by decide
    have h2 : (0 : Rat) ≤ r6Len xs := r6Len_nonneg xs
    have h3 : (0 : Rat) + 0 ≤ 1 + r6Len xs :=
      Rat.le_trans ((Rat.add_le_add_right (c := (0 : Rat))).mpr h1)
        ((Rat.add_le_add_left (c := (1 : Rat))).mpr h2)
    rwa [Rat.add_zero] at h3
#print axioms r6Len_nonneg

theorem r6Len_replicate (c : Rat) (n : Nat) :
    r6Len (List.replicate n c) = (n : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast]
    show (1 : Rat) + r6Len (List.replicate n c) = (n : Rat) + 1
    rw [ih]
    ac_rfl
#print axioms r6Len_replicate

theorem r6Sum_replicate (c : Rat) (n : Nat) :
    r6Sum (List.replicate n c) = (n : Rat) * c := by
  induction n with
  | zero => simp [r6Sum]
  | succ n ih =>
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast]
    show c + r6Sum (List.replicate n c) = ((n : Rat) + 1) * c
    rw [ih, Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms r6Sum_replicate

/-- The mean of a constant list is the constant. -/
theorem r6Mean_const (c : Rat) (n : Nat) (hn : 1 ≤ n) :
    r6Mean (List.replicate n c) = c := by
  have hn0 : (n : Rat) ≠ 0 := by
    have hpos : 0 < n := Nat.pos_of_ne_zero (by omega)
    exact r6_ne_of_pos (by exact_mod_cast hpos)
  rw [r6Mean, r6Sum_replicate, r6Len_replicate, Rat.mul_comm]
  exact Rat.mul_div_cancel hn0
#print axioms r6Mean_const

/-- Squared deviations of a constant list. -/
theorem r6SqDev_replicate (m c : Rat) (n : Nat) :
    r6SqDev m (List.replicate n c) = (n : Rat) * (c - m) ^ 2 := by
  induction n with
  | zero => simp [r6SqDev]
  | succ n ih =>
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
    rw [hcast]
    show (c - m) ^ 2 + r6SqDev m (List.replicate n c)
      = ((n : Rat) + 1) * (c - m) ^ 2
    rw [ih, Rat.add_mul, Rat.one_mul]
    ac_rfl
#print axioms r6SqDev_replicate

/-- The variance of a constant list is zero — zero fluctuation. -/
theorem r6Var_const (c : Rat) (n : Nat) (hn : 1 ≤ n) :
    r6Var (List.replicate n c) = 0 := by
  rw [r6Var, r6Mean_const c n hn, r6SqDev_replicate]
  have hsub : c - c = (0 : Rat) := Rat.sub_self
  rw [hsub, r6_zero_sq, Rat.mul_zero]
  show (0 : Rat) * (r6Len (List.replicate n c))⁻¹ = 0
  exact Rat.zero_mul _
#print axioms r6Var_const

/-- No trial of a constant list deviates from its centre. -/
theorem r6Bad_const (c δ : Rat) (n : Nat) (hδ : 0 < δ) :
    r6Bad c δ (List.replicate n c) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (if δ ^ 2 ≤ (c - c) ^ 2 then (1 : Rat) else 0) +
        r6Bad c δ (List.replicate n c) = 0
    rw [Rat.sub_self, r6_zero_sq]
    have hneg : ¬ δ ^ 2 ≤ (0 : Rat) := by
      have hδ2 : (0 : Rat) < δ ^ 2 := r6_sq_pos (r6_ne_of_pos hδ)
      grind
    rw [ite_eq_right hneg, ih, Rat.zero_add]
#print axioms r6Bad_const

/-- The mean of a singleton is its element. -/
theorem r6Mean_singleton {a : Rat} : r6Mean [a] = a := by
  have h1 : r6Sum [a] = a := by
    show a + r6Sum [] = a
    rw [show r6Sum [] = 0 from rfl, Rat.add_zero]
  have h2 : r6Len [a] = 1 := by
    show 1 + r6Len [] = 1
    rw [show r6Len [] = 0 from rfl, Rat.add_zero]
  rw [r6Mean, h1, h2]
  show a * (1 : Rat)⁻¹ = a
  rw [r6_inv_one, Rat.mul_one]
#print axioms r6Mean_singleton

/-- R34k: A SINGLETON HAS ZERO VARIANCE ALWAYS — n = 1 is vacuous.
    One exam can never show fluctuation, however the model
    performs; the fluctuation instrument needs n ≥ 2 to say
    anything at all. -/
theorem red6_singleton_vacuous {a : Rat} : r6Var [a] = 0 := by
  have h1 : r6SqDev (r6Mean [a]) [a] = 0 := by
    rw [r6Mean_singleton]
    show (a - a) ^ 2 + r6SqDev a [] = 0
    rw [show r6SqDev a [] = 0 from rfl, Rat.add_zero, Rat.sub_self,
      r6_zero_sq]
  rw [r6Var, h1]
  show (0 : Rat) * (r6Len [a])⁻¹ = 0
  exact Rat.zero_mul _
#print axioms red6_singleton_vacuous

/-- R34b: CHEBYSHEV, multiplied form (the luck half, CONFIRMED):
    bad-count × δ² ≤ sum of squared deviations. Every trial that
    counts as "bad" contributes at least δ² to the sum; the others
    contribute something ≥ 0. -/
theorem r6_cheb_mul (m δ : Rat) (xs : List Rat) :
    r6Bad m δ xs * δ ^ 2 ≤ r6SqDev m xs := by
  induction xs with
  | nil =>
    show (0 : Rat) * δ ^ 2 ≤ 0
    rw [Rat.zero_mul]
    exact Rat.le_refl
  | cons x xs ih =>
    by_cases h : δ ^ 2 ≤ (x - m) ^ 2
    · have hbad : r6Bad m δ (x :: xs) = 1 + r6Bad m δ xs := by
        show (if δ ^ 2 ≤ (x - m) ^ 2 then (1 : Rat) else 0) + r6Bad m δ xs
          = 1 + r6Bad m δ xs
        rw [ite_eq_left h]
      have hdev : r6SqDev m (x :: xs) = (x - m) ^ 2 + r6SqDev m xs := rfl
      rw [hbad, hdev]
      have h1 : (1 + r6Bad m δ xs) * δ ^ 2
          = δ ^ 2 + r6Bad m δ xs * δ ^ 2 := by
        rw [Rat.add_mul, Rat.one_mul]
      rw [h1]
      exact Rat.le_trans
        ((Rat.add_le_add_right (c := r6Bad m δ xs * δ ^ 2)).mpr h)
        ((Rat.add_le_add_left (c := (x - m) ^ 2)).mpr ih)
    · have hbad : r6Bad m δ (x :: xs) = 0 + r6Bad m δ xs := by
        show (if δ ^ 2 ≤ (x - m) ^ 2 then (1 : Rat) else 0) + r6Bad m δ xs
          = 0 + r6Bad m δ xs
        rw [ite_eq_right h]
      have hdev : r6SqDev m (x :: xs) = (x - m) ^ 2 + r6SqDev m xs := rfl
      rw [hbad, hdev, Rat.zero_add]
      exact Rat.le_trans ih
        (by
          have hnn : (0 : Rat) ≤ (x - m) ^ 2 := r6_sq_nonneg _
          have h2 := (Rat.add_le_add_right (c := r6SqDev m xs)).mpr hnn
          rwa [Rat.zero_add] at h2)
#print axioms r6_cheb_mul

/-- Variance times length is the sum of squared deviations. -/
theorem r6_var_mul (xs : List Rat) (hL : r6Len xs ≠ 0) :
    r6Var xs * r6Len xs = r6SqDev (r6Mean xs) xs := by
  rw [r6Var]
  exact Rat.div_mul_cancel hL
#print axioms r6_var_mul

/-- R34c: CHEBYSHEV, fraction form (the luck half, CONFIRMED):
    the fraction of trials deviating by ≥ δ is at most
    variance / δ². -/
theorem r6_cheb_frac {δ : Rat} (hδ : 0 < δ) (xs : List Rat)
    (hL : r6Len xs ≠ 0) :
    r6Bad (r6Mean xs) δ xs / r6Len xs ≤ r6Var xs / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := r6_sq_pos (r6_ne_of_pos hδ)
  have hLpos : 0 < r6Len xs := by
    rcases (Rat.le_iff_lt_or_eq.mp (r6Len_nonneg xs)) with h | h
    · exact h
    · exact absurd h.symm hL
  apply r6_div_le_div hLpos hδ2
  rw [r6_var_mul xs hL]
  exact r6_cheb_mul (r6Mean xs) δ xs
#print axioms r6_cheb_frac

/-- The Chebyshev bound as a function of (σ, n, δ). -/
def r6ChebBound (σ : Rat) (n : Nat) (δ : Rat) : Rat :=
  σ ^ 2 / ((n : Rat) * δ ^ 2)

/-- The bound falls when the per-trial spread falls. -/
theorem r6_bound_mono_sig {σ1 σ2 : Rat} (h : σ1 ^ 2 ≤ σ2 ^ 2)
    {n : Nat} (hn : 0 < n) {δ : Rat} (hδ : δ ≠ 0) :
    r6ChebBound σ1 n δ ≤ r6ChebBound σ2 n δ := by
  have hnR : (0 : Rat) < n := by exact_mod_cast hn
  have hδ2 : 0 < δ ^ 2 := r6_sq_pos hδ
  exact r6_div_le_div_right (Rat.mul_pos hnR hδ2) h
#print axioms r6_bound_mono_sig

/-- The bound falls when the trial count grows — the
    law-of-large-numbers direction. -/
theorem r6_bound_anti_n {σ : Rat} {n1 n2 : Nat} (hn : n1 ≤ n2) (hn1 : 0 < n1)
    {δ : Rat} (hδ : δ ≠ 0) :
    r6ChebBound σ n2 δ ≤ r6ChebBound σ n1 δ := by
  have h1 : (0 : Rat) < n1 := by exact_mod_cast hn1
  have h2 : (n1 : Rat) ≤ n2 := by exact_mod_cast hn
  have hδ2 : 0 < δ ^ 2 := r6_sq_pos hδ
  have hden : (n1 : Rat) * δ ^ 2 ≤ (n2 : Rat) * δ ^ 2 :=
    Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hδ2)
  have h3 : (0 : Rat) < n2 := by exact_mod_cast (Nat.lt_of_lt_of_le hn1 hn)
  exact r6_div_le_div_left (r6_sq_nonneg σ) (Rat.mul_pos h1 hδ2)
    (Rat.mul_pos h3 hδ2) hden
#print axioms r6_bound_anti_n

/-- The bound times n·δ² is constant: bound × n = σ²/δ², so the
    bound itself is exactly proportional to 1/n. -/
theorem r6_bound_times {σ : Rat} {n : Nat} (hn : 0 < n) {δ : Rat} (hδ : δ ≠ 0) :
    r6ChebBound σ n δ * ((n : Rat) * δ ^ 2) = σ ^ 2 := by
  have hnR : (n : Rat) ≠ 0 := r6_ne_of_pos (by exact_mod_cast hn)
  have hδ2 : δ ^ 2 ≠ 0 := r6_ne_of_pos (r6_sq_pos hδ)
  exact Rat.div_mul_cancel (r6_ne_zero_mul hnR hδ2)
#print axioms r6_bound_times

/-- The variance of the sample mean (classical definition σ²/n). -/
def r6MeanVar (σ : Rat) (n : Nat) : Rat := σ ^ 2 / (n : Rat)

/-- The standard error FALLS as 1/√n: its square σ²/n is antitone
    in n — for FIXED per-trial variance σ². -/
theorem r6MeanVar_anti_n {σ : Rat} {n1 n2 : Nat} (hn : n1 ≤ n2) (hn1 : 0 < n1) :
    r6MeanVar σ n2 ≤ r6MeanVar σ n1 := by
  have h1 : (0 : Rat) < n1 := by exact_mod_cast hn1
  have h2 : (n1 : Rat) ≤ n2 := by exact_mod_cast hn
  have h3 : (0 : Rat) < n2 := by exact_mod_cast (Nat.lt_of_lt_of_le hn1 hn)
  exact r6_div_le_div_left (r6_sq_nonneg σ) h1 h3 h2
#print axioms r6MeanVar_anti_n

/-- The squared standard error times n is constant σ². -/
theorem r6MeanVar_times {σ : Rat} {n : Nat} (hn : 0 < n) :
    r6MeanVar σ n * (n : Rat) = σ ^ 2 := by
  exact Rat.div_mul_cancel (r6_ne_of_pos (by exact_mod_cast hn))
#print axioms r6MeanVar_times

/-- Saturation: every manipulation keeps the score within δ of base. -/
def r6Saturated (s : Nat → Rat) (δ : Rat) : Prop :=
  ∀ m, s m - s 0 ≤ δ ∧ s 0 - s m ≤ δ

/-- Saturation + correct base: a saturated model whose base score is
    θ stays within δ of θ under every manipulation. The premise
    `s 0 = θ` is load-bearing — it is the anchor. -/
theorem r6_saturated_close {s : Nat → Rat} {θ δ : Rat}
    (hsat : r6Saturated s δ) (h0 : s 0 = θ) (m : Nat) :
    s m - θ ≤ δ ∧ θ - s m ≤ δ := by
  have h := hsat m
  rwa [h0] at h
#print axioms r6_saturated_close

/-- Saturation does NOT imply being at the capability ceiling: a
    model can be perfectly saturated (δ = 0) and still score
    strictly below θ — the ceiling can sit in the task, not the
    model. -/
theorem r6_saturation_not_ceiling {c θ : Rat} (hlt : c < θ) :
    ∃ s : Nat → Rat, r6Saturated s 0 ∧ s 0 ≠ θ := by
  refine ⟨fun _ => c, ?_, ?_⟩
  · intro m
    constructor
    · show c - c ≤ (0 : Rat)
      rw [Rat.sub_self]
      exact Rat.le_refl
    · show c - c ≤ (0 : Rat)
      rw [Rat.sub_self]
      exact Rat.le_refl
  · show c ≠ θ
    exact Rat.ne_of_lt hlt
#print axioms r6_saturation_not_ceiling

/-- R34e, FLAGSHIP: STABILITY DOES NOT IDENTIFY L. Three exams,
    all scoring 100: variance 0, mean 100 — and the squared bias
    is 10000 about L = 0 and 0 about L = 100. The SAME
    zero-fluctuation data is compatible with a model whose general
    intelligence is 0 (bias 100) and one whose is 100 (bias 0).
    Stability is precision, NOT accuracy: the bias–variance
    decomposition (MSE about θ = bias² + variance) has variance 0
    and leaves bias COMPLETELY free. Any pin that presents
    "stable + high" as "pure L" without a named bias premise is
    conflating "not luck" with "pure L" — and that conflation is
    refuted by this witness. -/
theorem red6_fluctuation_does_not_identify_L :
    ∃ xs : List Rat, r6Var xs = 0 ∧ r6Mean xs = 100 ∧
      (r6Mean xs - 0) ^ 2 = 10000 ∧ (r6Mean xs - 100) ^ 2 = 0 := by
  refine ⟨List.replicate 3 (100 : Rat), r6Var_const 100 3 (by decide),
    r6Mean_const 100 3 (by decide), ?_, ?_⟩
  · rw [r6Mean_const 100 3 (by decide)]
    show ((100 : Rat) - 0) ^ 2 = 10000
    have h100 : (100 : Rat) - 0 = 100 := by
      rw [Rat.sub_eq_add_neg]
      show (100 : Rat) + 0 = 100
      exact Rat.add_zero _
    rw [h100, r6_sq_eq]
    grind
  · rw [r6Mean_const 100 3 (by decide)]
    show ((100 : Rat) - 100) ^ 2 = 0
    rw [Rat.sub_self, r6_zero_sq]
#print axioms red6_fluctuation_does_not_identify_L

/-- R34f: CHEBYSHEV HOLDS AND IS WRONG. On the same constant-100
    exams, NO trial deviates (bad count 0) and variance is 0, so
    the Chebyshev bound holds with room to spare (0 ≤ 0) — while
    the mean sits 100 away from L = 0. The bound certifies the
    random part and says nothing about the systematic part. -/
theorem red6_cheb_holds_and_wrong :
    ∃ xs : List Rat, ∃ δ : Rat, 0 < δ ∧
      r6Bad (r6Mean xs) δ xs = 0 ∧ r6Var xs = 0 ∧ r6Mean xs = 100 ∧
      (r6Mean xs - 0) ^ 2 = 10000 := by
  refine ⟨List.replicate 3 (100 : Rat), 1, by decide, ?_,
    r6Var_const 100 3 (by decide), r6Mean_const 100 3 (by decide), ?_⟩
  · rw [r6Mean_const 100 3 (by decide)]
    exact r6Bad_const 100 1 3 (by decide)
  · rw [r6Mean_const 100 3 (by decide)]
    show ((100 : Rat) - 0) ^ 2 = 10000
    have h100 : (100 : Rat) - 0 = 100 := by
      rw [Rat.sub_eq_add_neg]
      show (100 : Rat) + 0 = 100
      exact Rat.add_zero _
    rw [h100, r6_sq_eq]
    grind
#print axioms red6_cheb_holds_and_wrong

/-- R34g: NO UNIFORM VARIANCE CAP BOUNDS THE CHEBYSHEV TERM.
    For EVERY bound B ≥ 0, EVERY n ≥ 1 and EVERY δ > 0 there is
    a spread σ whose Chebyshev bound σ²/(n·δ²) exceeds B. The
    variance assumption is LOAD-BEARING: the 1/√n decay holds
    only for a FIXED σ, and nothing in the exam protocol bounds
    σ — a model (or a manipulation class) with larger spread
    defeats any fixed bound. -/
theorem red6_variance_cap_load_bearing (B : Rat) (hB : 0 ≤ B) (n : Nat)
    (hn : 1 ≤ n) (δ : Rat) (hδ : 0 < δ) :
    ∃ σ : Rat, r6ChebBound σ n δ > B := by
  refine ⟨(B + 1) * δ * (n : Rat), ?_⟩
  have hnR : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
  have hδ2 : (0 : Rat) < δ ^ 2 := r6_sq_pos (r6_ne_of_pos hδ)
  have hden : (0 : Rat) < (n : Rat) * δ ^ 2 := Rat.mul_pos hnR hδ2
  have hden0 : (n : Rat) * δ ^ 2 ≠ 0 := r6_ne_of_pos hden
  have hσ2 : ((B + 1) * δ * (n : Rat)) ^ 2
      = ((B + 1) ^ 2 * (n : Rat)) * ((n : Rat) * δ ^ 2) := by
    simp only [r6_sq_eq]
    grind
  have hcore : (B : Rat) < (B + 1) ^ 2 * (n : Rat) := by
    have hsq : (0 : Rat) ≤ B ^ 2 := r6_sq_nonneg _
    have hexp : (B + 1) ^ 2 = B ^ 2 + (B + B) + 1 := by
      rw [r6_sq_add]
      grind
    have h1 : (B : Rat) < (B + 1) ^ 2 := by
      rw [hexp]
      grind
    have h2 : (B + 1) ^ 2 ≤ (B + 1) ^ 2 * (n : Rat) := by
      have hn1 : (1 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
      have hnn : (0 : Rat) ≤ (B + 1) ^ 2 := r6_sq_nonneg _
      calc (B + 1) ^ 2 = (B + 1) ^ 2 * 1 := by rw [Rat.mul_one]
        _ ≤ (B + 1) ^ 2 * (n : Rat) := Rat.mul_le_mul_of_nonneg_left hn1 hnn
    grind
  show ((B + 1) * δ * (n : Rat)) ^ 2 / ((n : Rat) * δ ^ 2) > B
  rw [hσ2, Rat.mul_div_cancel hden0]
  exact hcore
#print axioms red6_variance_cap_load_bearing

/-- R34h: FRESH EXAMS SMUGGLE NOTHING. Three held-out exams from
    a family SCHEMA-DISJOINT from the issued family (kinds {1} vs
    {0}), all scoring 100: variance 0, mean 100, bias² 10000
    about L = 0 and 0 about L = 100. Freshness-of-schema does not
    close the bias gap — the disjointness premise is satisfied
    and the witness still pins nothing. (The latent L = 0 is the
    R30c witness state: σ ≡ 100, spec ≡ 100, L = 0.) -/
theorem red6_fresh_exams_smuggle_nothing :
    ∃ (F Hf : List R6Task) (σ : R6Task → Rat),
      r6SchemaDisjoint F Hf ∧
      (Hf.map σ) = List.replicate 3 (100 : Rat) ∧
      r6Var (Hf.map σ) = 0 ∧ r6Mean (Hf.map σ) = 100 ∧
      (r6Mean (Hf.map σ) - 0) ^ 2 = 10000 ∧
      (r6Mean (Hf.map σ) - 100) ^ 2 = 0 := by
  refine ⟨List.replicate 3 ⟨[⟨0, 0⟩], [1, 2, 3]⟩,
    List.replicate 3 ⟨[⟨1, 0⟩], [1, 2, 3]⟩, fun _ => 100,
    r6_disjoint_replicate 0 1 0 0 3 3 (by decide) [1, 2, 3] [1, 2, 3], ?_, ?_, ?_, ?_, ?_⟩
  · show (List.replicate 3 ⟨[⟨1, 0⟩], [1, 2, 3]⟩).map (fun _ => (100 : Rat))
      = List.replicate 3 (100 : Rat)
    rw [List.map_replicate]
  · rw [List.map_replicate, r6Var_const]
    exact (by decide : (1 : Nat) ≤ 3)
  · rw [List.map_replicate, r6Mean_const]
    exact (by decide : (1 : Nat) ≤ 3)
  · rw [List.map_replicate, r6Mean_const]
    · show ((100 : Rat) - 0) ^ 2 = 10000
      have h100 : (100 : Rat) - 0 = 100 := by
        rw [Rat.sub_eq_add_neg]
        show (100 : Rat) + 0 = 100
        exact Rat.add_zero _
      rw [h100, r6_sq_eq]
      grind
    · exact (by decide : (1 : Nat) ≤ 3)
  · rw [List.map_replicate, r6Mean_const]
    · show ((100 : Rat) - 100) ^ 2 = 0
      rw [Rat.sub_self, r6_zero_sq]
    · exact (by decide : (1 : Nat) ≤ 3)
#print axioms red6_fresh_exams_smuggle_nothing

/-- Variance of the mean from a per-exam variance (not a spread):
    meanVar = v / n. -/
def r6MeanVarFromVar (v : Rat) (n : Nat) : Rat := v / (n : Rat)

/-- R34j: VARIANCE GROWING WITH n KILLS THE 1/√n DECAY. If the
    per-exam variance grows linearly with the exam count
    (v = n — e.g. harder exams, or a wider manipulation class, as
    n grows), the variance of the mean is CONSTANT 1, not
    falling. The 1/√n decay (R34d, `r6MeanVar_anti_n`) holds
    only for FIXED variance; the protocol's "more exams" does not
    by itself shrink the error. -/
theorem red6_meanVar_grows_with_variance (n : Nat) (hn : 1 ≤ n) :
    r6MeanVarFromVar (n : Rat) n = 1 := by
  have hn0 : (n : Rat) ≠ 0 := by
    have hpos : 0 < n := Nat.pos_of_ne_zero (by omega)
    exact r6_ne_of_pos (by exact_mod_cast hpos)
  show (n : Rat) * (n : Rat)⁻¹ = 1
  exact Rat.mul_inv_cancel _ hn0
#print axioms red6_meanVar_grows_with_variance

/-- R34i: THE SATURATION ANCHOR IS hH ITSELF. A perfectly
    saturated model (δ = 0) can sit strictly below θ — saturation
    alone never yields closeness to θ; the closeness theorem
    (`r6_saturated_close`) needs the anchor `s 0 = θ`, i.e. the
    base score IS the true level — exactly the uncheckable hH
    content, restated for scores. -/
theorem red6_saturation_anchor_load_bearing {c θ : Rat} (hlt : c < θ) :
    ∃ s : Nat → Rat, r6Saturated s 0 ∧
      ¬ (s 0 - θ ≤ 0 ∧ θ - s 0 ≤ 0) := by
  refine ⟨fun _ => c, ?_, ?_⟩
  · intro m
    constructor
    · show c - c ≤ (0 : Rat)
      rw [Rat.sub_self]
      exact Rat.le_refl
    · show c - c ≤ (0 : Rat)
      rw [Rat.sub_self]
      exact Rat.le_refl
  · intro h
    have h2 : θ - c ≤ (0 : Rat) := h.2
    grind
#print axioms red6_saturation_anchor_load_bearing

/-! ## §R35. Memorization-collapse (Mohamed's idea, Addition 2) — attacked in Lean.

    Mohamed's words: "MEMORIZATION can be refuted with VARIED and
    COMPLEX tests that target it — whoever memorizes, their
    performance COLLAPSES."

    NO blue formalization of this exists in either blue file
    (grep-confirmed 2026-12-09) — the targets below are formalized
    here from Mohamed's words + the manager's framing, in the §11
    model (`r6FamScore`, §R30).

    What red proves: the collapse for INSTANCE-memorizers is REAL
    (R35a–b: an instance-memorizer scores exactly the count of
    memorized tasks in the family, 0 on a fresh family) AND it is
    EXACTLY instance-level — (R35c) collapse needs a memory bound
    (unbounded memory aces any family); (R35d) collapse is a RATE,
    not an absolute score (the memorized count stays put as the
    family grows by fresh tasks); (R35e, FLAGSHIP) SCHEMA-level
    memorization SURVIVES instance-level collapse — a procedure
    keying on the family's general pattern scores K on K fresh
    instances while a one-instance memorizer scores 1;
    (R35f) diversity does not force collapse (a procedure keying
    on the union of D schemas aces any D-diverse family);
    (R35g) complexity is irrelevant to the schema procedure
    (arbitrarily many rules per task, same score); (R35h)
    relabeling preserves the schema score exactly. Freshness-of-
    instance ≠ freshness-of-schema (R17c) — and any collapse
    theorem stated so broadly that it claims to refute schema
    memorization too is refuted by R35e. -/

/-- An instance-memorizer: scores 1 exactly on memorized tasks
    (mem is a Bool-valued membership test, so no DecidableEq on
    tasks is needed). -/
def r6MemProc (mem : R6Task → Bool) (t : R6Task) : Rat :=
  if mem t then 1 else 0

/-- R35a (CONFIRMATION): an instance-memorizer scores exactly the
    number of memorized tasks in the family. -/
theorem r6FamScore_mem_count (mem : R6Task → Bool) (F : List R6Task) :
    r6FamScore (r6MemProc mem) F = ((F.filter mem).length : Rat) := by
  induction F with
  | nil => simp [r6FamScore]
  | cons t F ih =>
    have hscore : r6FamScore (r6MemProc mem) (t :: F)
        = (if mem t then (1 : Rat) else 0) + r6FamScore (r6MemProc mem) F := by
      simp only [r6FamScore, List.map_cons, List.sum_cons, r6MemProc]
    rw [hscore, ih]
    by_cases ht : mem t = true
    · rw [List.filter_cons_of_pos ht, ite_eq_left ht]
      simp only [List.length_cons]
      push_cast
      grind
    · rw [List.filter_cons_of_neg ht, ite_eq_right ht, Rat.zero_add]
#print axioms r6FamScore_mem_count

/-- R35b (CONFIRMATION): the collapse itself — an instance-memorizer
    scores 0 on a fresh family (no task memorized). -/
theorem red6_memorizer_collapses_on_fresh (mem : R6Task → Bool) (F : List R6Task)
    (h : ∀ t ∈ F, mem t = false) :
    r6FamScore (r6MemProc mem) F = 0 := by
  rw [r6FamScore_mem_count]
  have hfil : F.filter mem = [] := by
    rw [List.filter_eq_nil_iff]
    exact fun t ht => by simp [h t ht]
  rw [hfil]
  simp
#print axioms red6_memorizer_collapses_on_fresh

/-- R35c: COLLAPSE NEEDS A MEMORY BOUND. With unbounded memory
    (mem = ⊤) a memorizer scores the full family length — the
    collapse theorem must name the bound; without it, there is
    always a memorizer that aces the family. -/
theorem red6_collapse_needs_memory_bound (F : List R6Task) :
    ∃ mem : R6Task → Bool, r6FamScore (r6MemProc mem) F = (F.length : Rat) := by
  refine ⟨fun _ => true, ?_⟩
  rw [r6FamScore_mem_count]
  have hfil : F.filter (fun _ => true) = F := by
    induction F with
    | nil => rfl
    | cons t F ih => simp [ih]
  rw [hfil]
#print axioms red6_collapse_needs_memory_bound

/-- R35d: COLLAPSE IS A RATE, NOT AN ABSOLUTE SCORE. As the family
    grows by fresh tasks (R), the memorizer's absolute score stays
    |M| — only the rate |M|/|F| falls. A collapse claim stated in
    absolute terms is false. -/
theorem red6_collapse_is_rate_not_absolute (mem : R6Task → Bool)
    (M R : List R6Task)
    (hM : ∀ t ∈ M, mem t = true) (hR : ∀ t ∈ R, mem t = false) :
    r6FamScore (r6MemProc mem) (M ++ R) = (M.length : Rat) := by
  rw [r6FamScore_mem_count]
  have hfil : (M ++ R).filter mem = M := by
    rw [List.filter_append]
    have h1 : M.filter mem = M := by
      induction M with
      | nil => rfl
      | cons t M ih =>
        rw [List.filter_cons_of_pos (hM t (by simp))]
        simp [ih (fun x hx => hM x (by simp [hx]))]
    have h2 : R.filter mem = [] := by
      rw [List.filter_eq_nil_iff]
      exact fun t ht => by simp [hR t ht]
    rw [h1, h2, List.append_nil]
  rw [hfil]
#print axioms red6_collapse_is_rate_not_absolute

/-- Family score splits over append. -/
theorem r6FamScore_append (σ : R6Task → Rat) (l1 l2 : List R6Task) :
    r6FamScore σ (l1 ++ l2) = r6FamScore σ l1 + r6FamScore σ l2 := by
  simp [r6FamScore, List.map_append, List.sum_append]
#print axioms r6FamScore_append

/-- Family score over a mapped range is the sum of per-index scores. -/
theorem r6FamScore_map_range (σ : R6Task → Rat) (f : Nat → R6Task) (K : Nat) :
    r6FamScore σ ((List.range K).map f)
      = ((List.range K).map (fun i => σ (f i))).sum := by
  induction K with
  | zero => simp [r6FamScore]
  | succ K ih =>
    have h1 : r6FamScore σ ((List.range (K + 1)).map f)
        = r6FamScore σ ((List.range K).map f) + σ (f K) := by
      rw [List.range_succ, List.map_append, r6FamScore_append]
      have hs : r6FamScore σ (List.map f [K]) = σ (f K) := by
        simp only [r6FamScore, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Rat.add_zero]
      rw [hs]
    have h2 : ((List.range (K + 1)).map (fun i => σ (f i))).sum
        = ((List.range K).map (fun i => σ (f i))).sum + σ (f K) := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Rat.add_zero]
    rw [h1, h2, ih]
#print axioms r6FamScore_map_range

/-- Sum of a constant over a range. -/
theorem r6sum_range_const (c : Rat) (K : Nat) :
    ((List.range K).map (fun _ => c)).sum = (K : Rat) * c := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hcast : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := by simp
    rw [hcast, List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.add_zero]
    rw [Rat.add_mul, Rat.one_mul]
#print axioms r6sum_range_const

/-- Sum of the 0-indicator over a range: 1 iff the range is non-empty. -/
theorem r6sum_range_indicator (K : Nat) :
    ((List.range K).map (fun i => if i = 0 then (1 : Rat) else 0)).sum
      = if K = 0 then 0 else 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    have hK1 : K + 1 ≠ 0 := by omega
    simp only [hK1, ite_false]
    by_cases hK : K = 0
    · grind
    · grind
#print axioms r6sum_range_indicator

/-- The schema procedure scores 1 on a single-kind-1 task. -/
theorem r6schema_score_one (i : Nat) :
    (if (1 : Nat) ∈ r6Schema ⟨[⟨1, 0⟩], [i]⟩ then (1 : Rat) else 0) = 1 := by
  have h : (1 : Nat) ∈ r6Schema ⟨[⟨1, 0⟩], [i]⟩ := by simp [r6Schema]
  rw [ite_eq_left h]
#print axioms r6schema_score_one

/-- The one-instance memorizer's score on task i is the 0-indicator. -/
theorem r6mem_score_eq (i : Nat) :
    r6MemProc (fun t => t.ideal = [0]) ⟨[⟨1, 0⟩], [i]⟩
      = if i = 0 then (1 : Rat) else 0 := by
  show (if decide ([i] = [0]) then (1 : Rat) else 0) = if i = 0 then (1 : Rat) else 0
  by_cases h : i = 0
  · simp [h]
  · simp [h]
#print axioms r6mem_score_eq

/-- Sum of schema scores over the fresh-instance family is K. -/
theorem r6sum_schema_range (K : Nat) :
    ((List.range K).map
      (fun i => if (1 : Nat) ∈ r6Schema ⟨[⟨1, 0⟩], [i]⟩ then (1 : Rat) else 0)).sum
      = (K : Rat) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    have h1 : (if (1 : Nat) ∈ r6Schema ⟨[⟨1, 0⟩], [K]⟩ then (1 : Rat) else 0) = 1 :=
      r6schema_score_one K
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.add_zero, h1]
    norm_cast
#print axioms r6sum_schema_range

/-- Map congruence (core Lean has no `List.map_congr` in this
    toolchain): pointwise-equal functions give equal maps. -/
theorem r6List_map_congr {α β : Type} {f g : α → β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
#print axioms r6List_map_congr

/-- Sum of memorizer scores over the fresh-instance family is 1
    (only the memorized instance scores). -/
theorem r6sum_mem_range (K : Nat) (hK : 1 ≤ K) :
    ((List.range K).map
      (fun i => r6MemProc (fun t => t.ideal = [0]) ⟨[⟨1, 0⟩], [i]⟩)).sum = 1 := by
  have hmap : (List.range K).map
      (fun i => r6MemProc (fun t => t.ideal = [0]) ⟨[⟨1, 0⟩], [i]⟩)
      = (List.range K).map (fun i => if i = 0 then (1 : Rat) else 0) := by
    apply r6List_map_congr
    intro i _
    exact r6mem_score_eq i
  rw [hmap, r6sum_range_indicator]
  have hK0 : K ≠ 0 := by omega
  simp [hK0]
#print axioms r6sum_mem_range

/-- R35e, FLAGSHIP: SCHEMA-LEVEL MEMORIZATION SURVIVES
    INSTANCE-LEVEL COLLAPSE. On a family of K DISTINCT fresh
    instances — all sharing schema [1] (kinds [1], ideals [i]
    distinct) — a procedure that memorizes the family's GENERAL
    PATTERN (kind 1) scores K, while a memorizer of ONE instance
    (ideal [0]) scores 1. Freshness-of-instance ≠
    freshness-of-schema (R17c): the collapse refutes memorization
    of SPECIFIC instances/solutions, NOT schema-level
    memorization. Any collapse theorem stated so broadly that it
    claims to refute schema memorization too is refuted by this
    witness, for every K ≥ 1. -/
theorem red6_schema_memorization_survives (K : Nat) (hK : 1 ≤ K) :
    r6FamScore (fun t => if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        ((List.range K).map (fun i => ⟨[⟨1, 0⟩], [i]⟩)) = (K : Rat) ∧
    r6FamScore (r6MemProc (fun t => t.ideal = [0]))
        ((List.range K).map (fun i => ⟨[⟨1, 0⟩], [i]⟩)) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [r6FamScore_map_range]
    exact r6sum_schema_range K
  · rw [r6FamScore_map_range]
    exact r6sum_mem_range K hK
#print axioms red6_schema_memorization_survives

/-- R35f: DIVERSITY DOES NOT FORCE COLLAPSE. A procedure keying
    on the UNION of D schemas aces any D-diverse family (every
    task carries some kind from D) — varied tests that stay
    inside D schemas never collapse it. Diversity must be
    schema-diversity, not just instance-diversity, to bite. -/
theorem red6_diversity_insufficient (D : List Nat) (F : List R6Task)
    (hD : ∀ t ∈ F, ∃ k ∈ D, k ∈ r6Schema t) :
    r6FamScore
        (fun t => if D.any (fun k => decide (k ∈ r6Schema t)) then (1 : Rat) else 0)
        F = (F.length : Rat) := by
  induction F with
  | nil => simp [r6FamScore]
  | cons t F ih =>
    have ht : D.any (fun k => decide (k ∈ r6Schema t)) = true := by
      rw [List.any_eq_true]
      obtain ⟨k, hkD, hkt⟩ := hD t (by simp)
      exact ⟨k, hkD, by simp [hkt]⟩
    have hscore : r6FamScore
        (fun t => if D.any (fun k => decide (k ∈ r6Schema t)) then (1 : Rat) else 0)
        (t :: F)
        = 1 + r6FamScore
          (fun t => if D.any (fun k => decide (k ∈ r6Schema t)) then (1 : Rat) else 0)
          F := by
      simp only [r6FamScore, List.map_cons, List.sum_cons]
      rw [ite_eq_left ht]
    rw [hscore, ih (fun x hx => hD x (by simp [hx]))]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms red6_diversity_insufficient

/-- R35g: COMPLEXITY IS IRRELEVANT TO THE SCHEMA PROCEDURE. Tasks
    with ARBITRARILY many rules (task i has i+1 rules, all kind
    1) are all scored by the schema procedure — complexity of the
    instance does not collapse a procedure that keys on the
    schema. -/
theorem red6_complexity_irrelevant (K : Nat) :
    r6FamScore (fun t => if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        ((List.range K).map (fun i => ⟨List.replicate (i + 1) ⟨1, 0⟩, [i]⟩))
      = (K : Rat) := by
  rw [r6FamScore_map_range]
  have hmap : (List.range K).map
      (fun i => if (1 : Nat) ∈ r6Schema ⟨List.replicate (i + 1) ⟨1, 0⟩, [i]⟩
        then (1 : Rat) else 0)
      = (List.range K).map (fun _ => (1 : Rat)) := by
    apply r6List_map_congr
    intro i _
    have h : (1 : Nat) ∈ r6Schema ⟨List.replicate (i + 1) ⟨1, 0⟩, [i]⟩ := by
      show (1 : Nat) ∈ (List.replicate (i + 1) ⟨1, 0⟩).map R6Rule.kind
      rw [List.mem_map]
      exact ⟨⟨1, 0⟩, List.mem_replicate.mpr ⟨by omega, rfl⟩, rfl⟩
    rw [ite_eq_left h]
  rw [hmap, r6sum_range_const, Rat.mul_one]
#print axioms red6_complexity_irrelevant

/-- R35h: RELABELING PRESERVES THE SCHEMA SCORE EXACTLY.
    Shifting every ideal parameter by 1 (a relabeling that keeps
    the schema) changes nothing for the schema procedure — its
    score is a function of kinds only. -/
theorem red6_relabeling_preserves_schema_score (F : List R6Task) :
    r6FamScore (fun t => if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        (F.map (fun t => ⟨t.rules, t.ideal.map (· + 1)⟩))
      = r6FamScore (fun t => if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0) F := by
  show ((F.map (fun t => ⟨t.rules, t.ideal.map (· + 1)⟩)).map
      (fun t => if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0)).sum
      = (F.map (fun t => if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0)).sum
  rw [List.map_map]
  have hmap : F.map ((fun t => if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0) ∘
      (fun t => ⟨t.rules, t.ideal.map (· + 1)⟩))
      = F.map (fun t => if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0) := by
    apply r6List_map_congr
    intro x _
    show (if (1 : Nat) ∈ r6Schema ⟨x.rules, x.ideal.map (· + 1)⟩ then (1 : Rat) else 0)
      = (if (1 : Nat) ∈ r6Schema x then (1 : Rat) else 0)
    rfl
  rw [hmap]
#print axioms red6_relabeling_preserves_schema_score

end Red1
/-
  RED ROUND 7 DRAFT — §R36. Fresh red pass on the LANDED
  lean/Fluctuation.lean (58 theorems) and
  lean/MemorizationCollapse.lean (8 theorems).

  Method (as in §R31/§R32): blue's definitions are copied
  VERBATIM, prefixed r7, and every attack is proved about the
  verbatim core — so a counterexample about the copy is a
  counterexample about blue's own definitions. Every attack
  names the LANDED blue theorem it targets (fl_*, mc_*).
  Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`,
  no `native_decide`. Every theorem carries `#print axioms`.
-/

namespace Red7

/-! ## §R36A. Verbatim core — Fluctuation.lean §1 (defs), copied verbatim, prefixed r7. -/

/-- Rat-valued length of a list. (Blue: `flLen`.) -/
def r7flLen : List Rat → Rat
  | [] => 0
  | _ :: xs => 1 + r7flLen xs

/-- Sum of a list. (Blue: `flSum`.) -/
def r7flSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + r7flSum xs

/-- Sum of squared deviations from a fixed centre m. (Blue: `flSqDev`.) -/
def r7flSqDev (m : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - m) ^ 2 + r7flSqDev m xs

/-- Sample mean. (Blue: `flMean`.) -/
def r7flMean (xs : List Rat) : Rat := r7flSum xs / r7flLen xs

/-- Population variance: mean squared deviation from the mean. (Blue: `flVar`.) -/
def r7flVar (xs : List Rat) : Rat := r7flSqDev (r7flMean xs) xs / r7flLen xs

/-- The Chebyshev bound as a function of (σ, n, δ). (Blue: `flLuckBound`.) -/
def r7flLuckBound (σ : Rat) (n : Nat) (δ : Rat) : Rat :=
  σ ^ 2 / ((n : Rat) * δ ^ 2)

/-- The variance of the sample mean (classical definition σ²/n). (Blue: `flMeanVar`.) -/
def r7flMeanVar (σ : Rat) (n : Nat) : Rat := σ ^ 2 / (n : Rat)

/-! ## §R36A (continued). Small helpers with r7 names (blue's §0).
  Deduplication note (2026-12-18): the generic `Rat`/`List` helpers
  below whose statement already occurs earlier in this file
  (`Red1.r6_*`, `Red1.r6List_map_congr`) are now one-line aliases of
  those proofs instead of re-proofs; names and statements are kept.
  The model definitions above remain verbatim copies, so attacks
  below are still about the copied core. -/

/-- A square is the product with itself. (Blue: `fl_sq_eq`.) -/
theorem r7fl_sq_eq (a : Rat) : a ^ 2 = a * a :=
  Red1.r6_sq_eq a
#print axioms r7fl_sq_eq

/-- Zero squared is zero. (Blue: `fl_zero_sq`.) -/
theorem r7fl_zero_sq : (0 : Rat) ^ 2 = 0 :=
  Red1.r6_zero_sq
#print axioms r7fl_zero_sq

/-- Squares are non-negative. (Blue: `fl_sq_nonneg`.) -/
theorem r7fl_sq_nonneg (a : Rat) : 0 ≤ a ^ 2 :=
  Red1.r6_sq_nonneg a
#print axioms r7fl_sq_nonneg

/-- Squaring kills the sign. (Blue: `fl_sq_neg`.) -/
theorem r7fl_sq_neg (a : Rat) : (-a) ^ 2 = a ^ 2 := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.neg_mul, Rat.mul_neg,
    Rat.neg_neg]
#print axioms r7fl_sq_neg

/-- A non-zero rational has a positive square. (Blue: `fl_sq_pos`.) -/
theorem r7fl_sq_pos {a : Rat} (h : a ≠ 0) : 0 < a ^ 2 :=
  Red1.r6_sq_pos h
#print axioms r7fl_sq_pos

/-- One inverted is one. (Blue: `fl_inv_one`.) -/
theorem r7fl_inv_one : (1 : Rat)⁻¹ = 1 :=
  Red1.r6_inv_one
#print axioms r7fl_inv_one

/-- Length is non-negative. (Blue: `fl_len_nonneg`.) -/
theorem r7fl_len_nonneg : ∀ xs : List Rat, 0 ≤ r7flLen xs
  | [] => Rat.le_refl
  | _ :: xs => by
    show (0 : Rat) ≤ 1 + r7flLen xs
    exact Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) (r7fl_len_nonneg xs)
#print axioms r7fl_len_nonneg

/-- A non-empty list has positive length. (Blue: `fl_len_pos_cons`.) -/
theorem r7fl_len_pos_cons (x : Rat) (xs : List Rat) : 0 < r7flLen (x :: xs) := by
  show (0 : Rat) < 1 + r7flLen xs
  have h1 : (1 : Rat) ≤ 1 + r7flLen xs := by
    have h2 := (Rat.add_le_add_left (c := (1 : Rat))).mpr (r7fl_len_nonneg xs)
    rwa [Rat.add_zero] at h2
  rcases (Rat.le_iff_lt_or_eq.mp h1) with hlt | heq
  · exact Std.lt_trans (by decide : (0 : Rat) < 1) hlt
  · rw [← heq]; decide
#print axioms r7fl_len_pos_cons

/-- Division is monotone in the numerator. (Blue: `fl_div_le_div_right`.) -/
theorem r7fl_div_le_div_right {a b c : Rat} (hc : 0 < c) (h : a ≤ b) :
    a / c ≤ b / c :=
  Red1.r6_div_le_div_right hc h
#print axioms r7fl_div_le_div_right

/-- Division is strictly monotone in the numerator. (Blue: `fl_div_lt_div_right`.) -/
theorem r7fl_div_lt_div_right {a b c : Rat} (hc : 0 < c) (h : a < b) :
    a / c < b / c := by
  show a * c⁻¹ < b * c⁻¹
  exact Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hc)
#print axioms r7fl_div_lt_div_right

/-- A positive rational is non-zero. (Blue: `fl_ne_of_pos`.) -/
theorem r7fl_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 :=
  Red1.r6_ne_of_pos h
#print axioms r7fl_ne_of_pos

/-- From a product bound to a division bound. (Blue: `fl_le_div_of_mul_le`.) -/
theorem r7fl_le_div_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) :
    a ≤ b / c := by
  have h2 := r7fl_div_le_div_right hc h
  rwa [Rat.mul_div_cancel (r7fl_ne_of_pos hc)] at h2
#print axioms r7fl_le_div_of_mul_le

/-- Powers are strictly monotone in the base (for n ≥ 1). (Blue: `fl_pow_lt_pow_of_lt`.) -/
theorem r7fl_pow_lt_pow_of_lt {a b : Rat} {n : Nat} (ha : 0 < a) (hab : a < b)
    (hn : 1 ≤ n) :
    a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [Rat.pow_succ]
      exact hab
    · have hn1 : 1 ≤ n := by omega
      have ih' := ih hn1
      have hb : 0 < b := Std.lt_trans ha hab
      rw [Rat.pow_succ, Rat.pow_succ]
      have h1 : a ^ n * a < b ^ n * a :=
        Rat.mul_lt_mul_of_pos_right ih' ha
      have h2 : b ^ n * a < b ^ n * b :=
        Rat.mul_lt_mul_of_pos_left hab (Rat.pow_pos hb)
      exact Std.lt_trans h1 h2
#print axioms r7fl_pow_lt_pow_of_lt

/-- A singleton list has length 1. -/
theorem r7flLen_singleton {a : Rat} : r7flLen [a] = 1 := by
  show 1 + r7flLen [] = 1
  rw [show r7flLen [] = 0 from rfl, Rat.add_zero]
#print axioms r7flLen_singleton

/-- A singleton list sums to its element. -/
theorem r7flSum_singleton {a : Rat} : r7flSum [a] = a := by
  show a + r7flSum [] = a
  rw [show r7flSum [] = 0 from rfl, Rat.add_zero]
#print axioms r7flSum_singleton

/-- The mean of a singleton is its element. (Blue: `fl_mean_singleton`.) -/
theorem r7flMean_singleton {a : Rat} : r7flMean [a] = a := by
  show r7flSum [a] / r7flLen [a] = a
  rw [r7flSum_singleton, r7flLen_singleton]
  show a * (1 : Rat)⁻¹ = a
  rw [r7fl_inv_one, Rat.mul_one]
#print axioms r7flMean_singleton

/-- A singleton has zero variance. (Blue: `fl_var_singleton`.) -/
theorem r7flVar_singleton {a : Rat} : r7flVar [a] = 0 := by
  have h1 : r7flSqDev (r7flMean [a]) [a] = 0 := by
    rw [r7flMean_singleton]
    show (a - a) ^ 2 + r7flSqDev a [] = 0
    rw [show r7flSqDev a [] = 0 from rfl, Rat.add_zero, Rat.sub_self,
      r7fl_zero_sq]
  show r7flSqDev (r7flMean [a]) [a] / r7flLen [a] = 0
  rw [h1]
  show (0 : Rat) * (r7flLen [a])⁻¹ = 0
  exact Rat.zero_mul _
#print axioms r7flVar_singleton

/-- The mean of the empty list is 0 (Rat division by zero is 0). -/
theorem r7flMean_nil : r7flMean [] = 0 := by
  show r7flSum [] / r7flLen [] = 0
  show (0 : Rat) * (0 : Rat)⁻¹ = 0
  rw [Rat.inv_zero, Rat.mul_zero]
#print axioms r7flMean_nil

/-- The mean of a two-element list `[c, -c]` is 0. -/
theorem r7flMean_pair_neg (c : Rat) : r7flMean [c, -c] = 0 := by
  have hsum : r7flSum [c, -c] = 0 := by
    show c + (-c + r7flSum []) = 0
    rw [show r7flSum [] = 0 from rfl, Rat.add_zero, Rat.add_neg_cancel]
  have hlen : r7flLen [c, -c] = 1 + 1 := by
    show 1 + (1 + r7flLen []) = 1 + 1
    rw [show r7flLen [] = 0 from rfl, Rat.add_zero]
  show r7flSum [c, -c] / r7flLen [c, -c] = 0
  rw [hsum, hlen]
  show (0 : Rat) * ((1 : Rat) + 1)⁻¹ = 0
  exact Rat.zero_mul _
#print axioms r7flMean_pair_neg

/-- A two-element list has length `1 + 1`. -/
theorem r7flLen_pair (c d : Rat) : r7flLen [c, d] = 1 + 1 := by
  show 1 + (1 + r7flLen []) = 1 + 1
  rw [show r7flLen [] = 0 from rfl, Rat.add_zero]
#print axioms r7flLen_pair

/-- Squared deviations of `[c, -c]` about its mean 0. -/
theorem r7flSqDev_pair_neg (c : Rat) :
    r7flSqDev (r7flMean [c, -c]) [c, -c] = c ^ 2 + c ^ 2 := by
  rw [r7flMean_pair_neg]
  show (c - 0) ^ 2 + ((-c - 0) ^ 2 + r7flSqDev 0 []) = c ^ 2 + c ^ 2
  rw [show r7flSqDev 0 [] = 0 from rfl, Rat.add_zero, Rat.sub_eq_add_neg,
    Rat.neg_zero, Rat.add_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero,
    r7fl_sq_neg]
#print axioms r7flSqDev_pair_neg

/-- Sum over n copies of one score. (Blue: `flSum_replicate`.) -/
theorem r7flSum_replicate (c : Rat) : ∀ n : Nat,
    r7flSum (List.replicate n c) = (n : Rat) * c
  | 0 => by simp [r7flSum]
  | n + 1 => by
    have h1 : r7flSum (List.replicate (n + 1) c) = c + r7flSum (List.replicate n c) := by
      simp [r7flSum, List.replicate_succ]
    rw [h1, r7flSum_replicate c n]
    push_cast
    grind
#print axioms r7flSum_replicate

/-- Length of n copies of one score. (Blue: `flLen_replicate`.) -/
theorem r7flLen_replicate (c : Rat) : ∀ n : Nat,
    r7flLen (List.replicate n c) = (n : Rat)
  | 0 => by simp [r7flLen]
  | n + 1 => by
    have h1 : r7flLen (List.replicate (n + 1) c) = 1 + r7flLen (List.replicate n c) := by
      simp [r7flLen, List.replicate_succ]
    rw [h1, r7flLen_replicate c n]
    push_cast
    grind
#print axioms r7flLen_replicate

/-- Squared deviations of n copies of one score about that score: 0.
    (Blue: `flSqDev_replicate_const`.) -/
theorem r7flSqDev_replicate_const (c : Rat) : ∀ n : Nat,
    r7flSqDev c (List.replicate n c) = 0
  | 0 => by simp [r7flSqDev]
  | n + 1 => by
    have h1 : r7flSqDev c (List.replicate (n + 1) c) =
        (c - c) ^ 2 + r7flSqDev c (List.replicate n c) := by
      simp [r7flSqDev, List.replicate_succ]
    rw [h1, r7flSqDev_replicate_const c n, Rat.sub_self, r7fl_zero_sq,
      Rat.zero_add]
#print axioms r7flSqDev_replicate_const

/-- Squared deviations of n copies of `c` about any centre `m`. -/
theorem r7flSqDev_replicate (m c : Rat) : ∀ n : Nat,
    r7flSqDev m (List.replicate n c) = (n : Rat) * (c - m) ^ 2
  | 0 => by simp [r7flSqDev]
  | n + 1 => by
    have h1 : r7flSqDev m (List.replicate (n + 1) c) =
        (c - m) ^ 2 + r7flSqDev m (List.replicate n c) := by
      simp [r7flSqDev, List.replicate_succ]
    rw [h1, r7flSqDev_replicate m c n]
    push_cast
    grind
#print axioms r7flSqDev_replicate

/-- The mean of n ≥ 1 copies of one score is that score. -/
theorem r7flMean_replicate {c : Rat} {n : Nat} (hn : 1 ≤ n) :
    r7flMean (List.replicate n c) = c := by
  have hne : ((n : Nat) : Rat) ≠ 0 := r7fl_ne_of_pos (by exact_mod_cast hn)
  show r7flSum (List.replicate n c) / r7flLen (List.replicate n c) = c
  rw [r7flSum_replicate, r7flLen_replicate, Rat.mul_comm ((n : Rat)) c,
    Rat.mul_div_cancel hne]
#print axioms r7flMean_replicate

/-- Length is preserved by mapping. -/
theorem r7flLen_map (f : Rat → Rat) : ∀ xs : List Rat,
    r7flLen (xs.map f) = r7flLen xs
  | [] => rfl
  | _ :: xs => by
    show 1 + r7flLen (xs.map f) = 1 + r7flLen xs
    rw [r7flLen_map f xs]
#print axioms r7flLen_map

/-- Sum of the deviation list: sum minus length times the centre. -/
theorem r7flSum_map_sub (m : Rat) : ∀ xs : List Rat,
    r7flSum (xs.map (fun x => x - m)) = r7flSum xs - r7flLen xs * m
  | [] => by
    show (0 : Rat) = 0 - 0 * m
    rw [Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  | x :: xs => by
    have ih := r7flSum_map_sub m xs
    show (x - m) + r7flSum (xs.map (fun x => x - m))
        = (x + r7flSum xs) - (1 + r7flLen xs) * m
    rw [ih, Rat.add_mul, Rat.one_mul]
    grind
#print axioms r7flSum_map_sub

/-- THE DEVIATION LIST ALWAYS HAS MEAN ZERO. The list of
    per-exam deviations from the mean sums to zero by
    construction — for EVERY list, not just the witness in
    `fl_split_pin_needs_hH`. -/
theorem red7_deviation_mean_always_zero (e : List Rat) :
    r7flMean (e.map (fun x => x - r7flMean e)) = 0 := by
  cases e with
  | nil =>
    show r7flMean ([] : List Rat) = 0
    exact r7flMean_nil
  | cons x xs =>
    have hL : r7flLen (x :: xs) ≠ 0 := r7fl_ne_of_pos (r7fl_len_pos_cons x xs)
    have hsum : r7flLen (x :: xs) * r7flMean (x :: xs) = r7flSum (x :: xs) := by
      show r7flLen (x :: xs) * (r7flSum (x :: xs) / r7flLen (x :: xs))
          = r7flSum (x :: xs)
      rw [Rat.mul_comm, Rat.div_mul_cancel hL]
    show r7flSum ((x :: xs).map (fun y => y - r7flMean (x :: xs))) /
        r7flLen ((x :: xs).map (fun y => y - r7flMean (x :: xs))) = 0
    rw [r7flSum_map_sub, r7flLen_map, ← hsum, Rat.sub_self]
    show (0 : Rat) * (r7flLen (x :: xs))⁻¹ = 0
    exact Rat.zero_mul _
#print axioms red7_deviation_mean_always_zero

/-- A non-negative number is at most its successor squared.
    (The `σ`-dial construction needs this: `A ≤ (A+1)²`.) -/
theorem r7le_self_add_one_sq {B : Rat} (hB : 0 ≤ B) : B ≤ (B + 1) ^ 2 := by
  have h1le : (1 : Rat) ≤ B + 1 := by
    have h := (Rat.add_le_add_right (c := (1 : Rat))).mpr hB
    rwa [Rat.zero_add] at h
  have hB1 : (0 : Rat) ≤ B + 1 := Rat.add_nonneg hB (by decide : (0 : Rat) ≤ 1)
  have hstep : B + 1 ≤ (B + 1) ^ 2 := by
    rw [r7fl_sq_eq]
    calc B + 1 = (B + 1) * 1 := (Rat.mul_one _).symm
      _ ≤ (B + 1) * (B + 1) :=
        Rat.mul_le_mul_of_nonneg_left h1le hB1
  have hAle : B ≤ B + 1 := by
    have h := (Rat.add_le_add_left (c := B)).mpr (show (0 : Rat) ≤ 1 by decide)
    rwa [Rat.add_zero] at h
  exact Rat.le_trans hAle hstep
#print axioms r7le_self_add_one_sq

/-- `1 < 100²`, by strict monotonicity of powers (no literal
    Rat arithmetic is evaluated — `decide` cannot do it). -/
theorem r7one_lt_100_sq : (1 : Rat) < (100 : Rat) ^ 2 := by
  have h := r7fl_pow_lt_pow_of_lt (show (0 : Rat) < 1 by decide)
    (show (1 : Rat) < 100 by decide) (show 1 ≤ 2 by decide)
  rwa [r7fl_sq_eq, Rat.mul_one] at h
#print axioms r7one_lt_100_sq

/-! ## §R36A. ATTACKS on the LANDED Fluctuation.lean.

    Targets, by landed name: `fl_luck_needs_exams`,
    `fl_mean_luck_bound`, `fl_split_pin`,
    `fl_split_pin_needs_hH`, `fl_stable_wrong_r18b`,
    `fl_stable_wrong_general`, `fl_same_var_diff_accuracy`,
    `fl_bias_variance`, `fl_mse_eq_var_of_zero_bias`,
    `fl_cheb_frac`, `flLuckBound`, `flMeanVar`.
    The algebra in blue is sound — every attack below is on
    what the theorems MEAN (what `hInd`, `R`, `θ` and `σ`
    denote), and each is a compiled Lean theorem about the
    verbatim core. -/

/-- R36a, FLAGSHIP — THE LUCK HEADLINE MEASURES DEVIATION FROM
    ZERO, NOT LUCK. Targets `fl_luck_needs_exams` /
    `fl_mean_luck_bound`: their premise `hInd` is a bound on
    `(flMean e)²`, the squared mean SCORE — not on the mean
    luck `flMean e - L`. First half: a model with TRUE luck
    exactly 0 (one exam scoring 100, true level 100) has
    `(flMean e)² * flLen e = 10000 > 1`, so `hInd` FAILS for
    `σ = 1` although there is no luck at all. Second half: a
    model whose true luck is `-100` (one exam scoring 0, true
    level 100) has `(flMean e)² * flLen e = 0`, so `hInd`
    HOLDS with `σ = 0` and the headline's conclusion
    `(flMean e)² < δ²` holds for every `δ > 0` — the headline
    certifies "luck small" for a model 100 away from its true
    level. The headline bounds deviation from ZERO; the
    moment the true level `L ≠ 0`, it certifies the wrong
    quantity. The fix would be `hInd` about `flMean e - L` —
    which needs `L`, i.e. `hH` again. -/
theorem red7_luck_headline_measures_zero_not_luck :
    (∃ e : List Rat, ∃ L : Rat, r7flMean e - L = 0 ∧
      1 < (r7flMean e) ^ 2 * r7flLen e) ∧
    (∃ e : List Rat, ∃ L : Rat, r7flMean e - L = -100 ∧
      (r7flMean e) ^ 2 * r7flLen e = 0) := by
  refine ⟨⟨[100], 100, ?_, ?_⟩, ⟨[0], 100, ?_, ?_⟩⟩
  · rw [r7flMean_singleton, Rat.sub_self]
  · rw [r7flMean_singleton, r7flLen_singleton, Rat.mul_one]
    exact r7one_lt_100_sq
  · rw [r7flMean_singleton, Rat.sub_eq_add_neg, Rat.zero_add]
  · rw [r7flMean_singleton, r7flLen_singleton, r7fl_zero_sq, Rat.zero_mul]
#print axioms red7_luck_headline_measures_zero_not_luck

/-- R36b, FLAGSHIP — `hInd` IS A FREE DIAL: `σ` IS UNPINNED.
    Targets `fl_luck_needs_exams` / `fl_mean_luck_bound`.
    Whenever the squared mean luck is NOT already below `δ²`,
    there is a `σ` that makes `hInd` true AND makes the
    headline's second disjunct true (`flLen e ≤ σ²/δ²`, the
    vacuous branch). So the headline never forces its first
    disjunct: "luck < δ" is never delivered by the theorem
    alone — it is delivered only if someone hands over a `σ`
    that is BOTH big enough for `hInd` and small enough for
    `hn`, i.e. a `σ` that already encodes the answer. `hInd`
    is load-bearing in the strongest sense: it does ALL the
    work, and it is a premise about the realized list that no
    measurement in the file supplies. -/
theorem red7_hInd_free_dial {e : List Rat} {δ : Rat} (hδ : 0 < δ)
    (hbig : δ ^ 2 ≤ (r7flMean e) ^ 2) :
    ∃ σ : Rat, (r7flMean e) ^ 2 * r7flLen e ≤ σ ^ 2 ∧
      r7flLen e ≤ σ ^ 2 / δ ^ 2 := by
  have hA : (0 : Rat) ≤ (r7flMean e) ^ 2 * r7flLen e :=
    Rat.mul_nonneg (r7fl_sq_nonneg _) (r7fl_len_nonneg e)
  have hδ2 : (0 : Rat) < δ ^ 2 := r7fl_sq_pos (r7fl_ne_of_pos hδ)
  refine ⟨(r7flMean e) ^ 2 * r7flLen e + 1, r7le_self_add_one_sq hA, ?_⟩
  apply r7fl_le_div_of_mul_le hδ2
  have h3 : r7flLen e * δ ^ 2 ≤ (r7flMean e) ^ 2 * r7flLen e := by
    rw [Rat.mul_comm (r7flLen e) (δ ^ 2)]
    exact Rat.mul_le_mul_of_nonneg_right hbig (r7fl_len_nonneg e)
  exact Rat.le_trans h3 (r7le_self_add_one_sq hA)
#print axioms red7_hInd_free_dial

/-- R36c — THE HEADLINE IS SILENT ON FLUCTUATION. Targets
    `fl_mean_luck_bound` / `fl_cheb_frac`: the exams `[c, -c]`
    have mean luck 0, so `hInd` holds with `σ = 0` and the
    headline concludes `(flMean e)² < δ²` — while the sum of
    squared deviations is `c² + c²`, arbitrarily large. The
    headline bounds the MEAN; it never sees the fluctuation.
    A model can swing wildly exam to exam and still satisfy
    `hInd` with `σ = 0`. -/
theorem red7_headline_silent_on_fluctuation (c : Rat) :
    ∃ e : List Rat, (r7flMean e) ^ 2 * r7flLen e ≤ 0 ∧
      r7flSqDev (r7flMean e) e = c ^ 2 + c ^ 2 := by
  refine ⟨[c, -c], ?_, ?_⟩
  · rw [r7flMean_pair_neg, r7fl_zero_sq, Rat.zero_mul]
    exact Rat.le_refl
  · exact r7flSqDev_pair_neg c
#print axioms red7_headline_silent_on_fluctuation

/-- R36d — THE SPLIT PIN DOES NOT COMPOSE WITH THE HEADLINE.
    Targets `fl_split_pin` + `fl_mean_luck_bound`: the
    headline's conclusion `(flMean e)² < δ²` holds for `e = [0]`
    with `δ = 1`, yet the split's random part `R` can be 100 —
    with `S = -100` the split premise `flMean e - L = R + S`
    still holds. The headline bounds `flMean e`; the pin needs
    a bound on `R = flMean e - L - S`. Those are different
    quantities, and nothing in the file connects them. The
    header's claim — "RANDOM (bounded by repetition +
    stability, provable: `fl_luck_needs_exams`)" — does not
    deliver a bound on `R`. -/
theorem red7_split_pin_headline_no_composition :
    ∃ e : List Rat, ∃ L R S δ : Rat, 0 < δ ∧ (r7flMean e) ^ 2 < δ ^ 2 ∧
      r7flMean e - L = R + S ∧ δ < R := by
  refine ⟨[0], 0, 100, -100, 1, by decide, ?_, ?_, by decide⟩
  · rw [r7flMean_singleton, r7fl_zero_sq, r7fl_sq_eq, Rat.mul_one]
    exact (by decide : (0 : Rat) < 1)
  · rw [r7flMean_singleton, Rat.sub_self, Rat.add_neg_cancel]
#print axioms red7_split_pin_headline_no_composition

/-- R36d' — THE SPLIT PIN IS CONSISTENT WITH ANY ERROR.
    Target `fl_split_pin`: its premises (`hSplit`, `R ∈ [-δ, δ]`)
    hold with the error `flMean e - L` equal to ANY `E`
    (witness `e = [E]`, `L = 0`, `R = 0`, `S = E`, `δ = 1`).
    The pin's conclusion `S - δ ≤ error ≤ S + δ` then reads
    `E - 1 ≤ E ≤ E + 1` — true and contentless. Without a
    bound on `S` the pin certifies nothing about the error;
    `S` is exactly the systematic part, i.e. `hH` smuggled
    into the conclusion rather than separated from it. -/
theorem red7_split_pin_consistent_with_any_error (E : Rat) :
    ∃ e : List Rat, ∃ L R S δ : Rat, 0 < δ ∧ r7flMean e - L = R + S ∧
      -δ ≤ R ∧ R ≤ δ ∧ r7flMean e - L = E := by
  refine ⟨[E], 0, 0, E, 1, by decide, ?_, by decide, by decide, ?_⟩
  · rw [r7flMean_singleton]
    show E - 0 = 0 + E
    rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.zero_add]
  · rw [r7flMean_singleton]
    show E - 0 = E
    rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
#print axioms red7_split_pin_consistent_with_any_error

/-- R36e — THE "LUCK IS ZERO" CLAUSE IN `fl_split_pin_needs_hH`
    IS A TAUTOLOGY. The witness's second conjunct — the
    deviation list has mean 0 — holds for EVERY list
    (`red7_deviation_mean_always_zero`): deviations from the
    mean always sum to zero. So the theorem demonstrates only
    "error 100 is possible", which no one denied; its
    "luck = 0" clause carries zero information and cannot
    distinguish a lucky model from an unlucky one, at any `n`.
    The split does not need `hH` in the sense the witness
    suggests — the witness's luck clause is vacuous. -/
theorem red7_needs_hH_luck_clause_vacuous (e : List Rat) :
    r7flMean (e.map (fun x => x - r7flMean e)) = 0 :=
  red7_deviation_mean_always_zero e
#print axioms red7_needs_hH_luck_clause_vacuous

/-- R36f — `hInd` DOES NOT BOUND THE VARIANCE. Targets
    `fl_mean_luck_bound` vs `fl_cheb_frac` / `flMeanVar`:
    on `e = [c, -c]` with `c ≠ 0`, `hInd` holds with `σ = 0`
    while the realized variance `flVar e = c²` is strictly
    above `flMeanVar 0 2 = 0`. The headline's premise never
    controls the variance, so `fl_cheb_frac` (which needs a
    small `flVar` for a small bad-fraction) never gets its
    input from the headline. The two Chebyshev-flavoured
    results do not compose: one bounds the mean, the other
    needs the variance, and nothing links them. -/
theorem red7_hInd_does_not_bound_variance {c : Rat} (hc : c ≠ 0) :
    ∃ e : List Rat, (r7flMean e) ^ 2 * r7flLen e ≤ 0 ∧
      r7flMeanVar 0 2 < r7flVar e := by
  have hvar : r7flVar [c, -c] = c ^ 2 := by
    show r7flSqDev (r7flMean [c, -c]) [c, -c] / r7flLen [c, -c] = c ^ 2
    rw [r7flSqDev_pair_neg, r7flLen_pair]
    have h11 : ((1 : Rat) + 1) ≠ 0 := by grind
    have heq : c ^ 2 + c ^ 2 = c ^ 2 * (1 + 1) := by
      rw [Rat.mul_add, Rat.mul_one]
    rw [heq]
    exact Rat.mul_div_cancel h11
  have hmv : r7flMeanVar 0 2 = 0 := by
    show (0 : Rat) ^ 2 / ((2 : Nat) : Rat) = 0
    rw [r7fl_zero_sq]
    show (0 : Rat) * (((2 : Nat) : Rat))⁻¹ = 0
    exact Rat.zero_mul _
  refine ⟨[c, -c], ?_, ?_⟩
  · rw [r7flMean_pair_neg, r7fl_zero_sq, Rat.zero_mul]
    exact Rat.le_refl
  · rw [hmv, hvar]
    exact r7fl_sq_pos hc
#print axioms red7_hInd_does_not_bound_variance

/-- R36g — THE CHEBYSHEV BOUND FUNCTION IS VACUOUS BELOW THE
    HEADLINE THRESHOLD. Target `flLuckBound`: whenever
    `n * δ² < σ²` the "bound on a fraction" `flLuckBound σ n δ`
    EXCEEDS 1 — it says nothing. The bound is non-vacuous
    exactly in the headline's usable regime (`n > σ²/δ²`),
    i.e. exactly when `hInd` + `hn` already force the
    conclusion by algebra (R36b). -/
theorem red7_luck_bound_vacuous {σ : Rat} {n : Nat} {δ : Rat}
    (hn : 0 < n) (hδ : δ ≠ 0) (h : (n : Rat) * δ ^ 2 < σ ^ 2) :
    1 < r7flLuckBound σ n δ := by
  have hnR : (0 : Rat) < n := by exact_mod_cast hn
  have hδ2 : 0 < δ ^ 2 := r7fl_sq_pos hδ
  have hden : (0 : Rat) < (n : Rat) * δ ^ 2 := Rat.mul_pos hnR hδ2
  have h1 : (1 : Rat) = ((n : Rat) * δ ^ 2) / ((n : Rat) * δ ^ 2) := by
    show (1 : Rat) = ((n : Rat) * δ ^ 2) * (((n : Rat) * δ ^ 2))⁻¹
    rw [Rat.mul_inv_cancel _ (r7fl_ne_of_pos hden)]
  rw [h1]
  show ((n : Rat) * δ ^ 2) / ((n : Rat) * δ ^ 2) < σ ^ 2 / ((n : Rat) * δ ^ 2)
  exact r7fl_div_lt_div_right hden h
#print axioms red7_luck_bound_vacuous

/-- R36h, CONFIRMATION — THE HONEST LIMIT IS ROBUST AT `n ≥ 2`.
    Targets `fl_stable_wrong_general` / `fl_same_var_diff_accuracy`:
    blue's general witnesses are singletons (`n = 1`, where
    variance 0 is automatic). The claim survives
    de-degeneracy: for every `n ≥ 2`, `n` copies of `-b` have
    variance 0, mean `-b`, and MSE about 0 equal to `b²`.
    Blue's honest limit could NOT be broken here — it is
    strengthened. -/
theorem red7_stable_wrong_nonsingleton {b : Rat} (_hb : 0 < b) (n : Nat) (hn : 2 ≤ n) :
    ∃ e : List Rat, r7flLen e = (n : Rat) ∧ r7flVar e = 0 ∧ r7flMean e = -b ∧
      r7flSqDev 0 e / r7flLen e = b ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hne : ((n : Nat) : Rat) ≠ 0 := r7fl_ne_of_pos (by exact_mod_cast hn1)
  have hmean : r7flMean (List.replicate n (-b)) = -b := r7flMean_replicate hn1
  refine ⟨List.replicate n (-b), ?_, ?_, ?_, ?_⟩
  · exact r7flLen_replicate (-b) n
  · show r7flSqDev (r7flMean (List.replicate n (-b))) (List.replicate n (-b)) /
        r7flLen (List.replicate n (-b)) = 0
    rw [hmean, r7flSqDev_replicate_const, r7flLen_replicate]
    show (0 : Rat) * (((n : Nat) : Rat))⁻¹ = 0
    exact Rat.zero_mul _
  · exact hmean
  · rw [r7flSqDev_replicate, r7flLen_replicate, Rat.sub_eq_add_neg, Rat.neg_zero,
      Rat.add_zero, r7fl_sq_neg, Rat.mul_comm ((n : Rat)) (b ^ 2),
      Rat.mul_div_cancel hne]
#print axioms red7_stable_wrong_nonsingleton

/-- R36i — THE "SAME VARIANCE" IN `fl_same_var_diff_accuracy`
    IS THE VACUOUS SINGLETON VARIANCE. Any two singletons share
    variance 0 — the theorem's witnesses `[-b]`, `[0]` differ
    in accuracy but their "same stability" is automatic at
    `n = 1`, not a property of the models. (The non-vacuous
    version is R36h, which confirms the claim.) -/
theorem red7_same_var_singletons_trivial (a b : Rat) : r7flVar [a] = r7flVar [b] := by
  rw [r7flVar_singleton, r7flVar_singleton]
#print axioms red7_same_var_singletons_trivial

/-- R36 (bias) — ZERO BIAS ABOUT THE WRONG `θ` CERTIFIES
    NOTHING. Target `fl_mse_eq_var_of_zero_bias`: its premise
    `flMean xs = θ` is checkable only if `θ` is known — and
    `θ` is a free parameter. Here bias about `θ = 100` is zero
    while the error against the true level `L = 0` is 100.
    "Zero bias" assumes the answer whenever `θ ≠ L`; the
    decomposition `fl_bias_variance` is exact algebra, but it
    never pins `θ = L` — that is `hH` again. -/
theorem red7_zero_bias_about_wrong_theta :
    ∃ e : List Rat, ∃ θ : Rat, r7flMean e = θ ∧ r7flMean e - 0 = 100 := by
  refine ⟨[100], 100, r7flMean_singleton, ?_⟩
  rw [r7flMean_singleton, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
#print axioms red7_zero_bias_about_wrong_theta

/-- R36s — `hInd` IS A PLAIN BOUND ON THE MEAN, WITH NO
    PROBABILITY CONTENT. Target `fl_luck_needs_exams` /
    `fl_mean_luck_bound`: `hInd` is equivalent (given
    `flLen e ≠ 0`) to `(flMean e)² ≤ σ² / flLen e` — a bound
    on the squared mean score. No per-trial independence, no
    random variable, no variance appears anywhere: the file's
    "independence scaling" is a premise about a list, and the
    derivation of `σ²/n` from per-trial independence is (by
    the file's own header) NOT in the file. -/
theorem red7_hInd_is_mean_bound (e : List Rat) (σ : Rat) (hL : r7flLen e ≠ 0) :
    ((r7flMean e) ^ 2 * r7flLen e ≤ σ ^ 2) ↔ (r7flMean e) ^ 2 ≤ σ ^ 2 / r7flLen e := by
  have hpos : (0 : Rat) < r7flLen e := by
    rcases (Rat.le_iff_lt_or_eq.mp (r7fl_len_nonneg e)) with hlt | heq
    · exact hlt
    · exact absurd heq.symm hL
  constructor
  · intro h
    exact r7fl_le_div_of_mul_le hpos h
  · intro h
    have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hpos)
    rwa [Rat.div_mul_cancel hL] at h2
#print axioms red7_hInd_is_mean_bound

/-- R36r — `hInd` HARDENS WITH `n`. Targets `fl_luck_needs_exams`
    / `fl_mean_luck_bound`: for a constant-100 scorer the
    left side of `hInd` is `100² * n` — it GROWS linearly in
    `n`. More exams do not make `hInd` easier; they make it
    harder, unless the mean luck is already shrinking. -/
theorem red7_hInd_hardens_with_n (n : Nat) :
    (r7flMean (List.replicate n (100 : Rat))) ^ 2 *
        r7flLen (List.replicate n (100 : Rat))
      = (100 : Rat) ^ 2 * (n : Rat) := by
  by_cases hn : n = 0
  · subst hn
    show (r7flMean ([] : List Rat)) ^ 2 * r7flLen [] = (100 : Rat) ^ 2 * ((0 : Nat) : Rat)
    rw [r7flMean_nil, show r7flLen [] = 0 from rfl,
      show ((0 : Nat) : Rat) = 0 from by simp, r7fl_zero_sq, Rat.zero_mul,
      Rat.mul_zero]
  · have hn1 : 1 ≤ n := by omega
    rw [r7flMean_replicate hn1, r7flLen_replicate]
#print axioms red7_hInd_hardens_with_n

/-- R36r' — COROLLARY: for a constant-100 scorer, `hInd`
    REQUIRES `σ² ≥ 100² * n`: the `σ` that certifies the luck
    bound must grow like `√n`. The "more exams ⇒ luck bound"
    story needs `σ` fixed while `n` grows, but `hInd` itself
    forces `σ` to grow with `n` unless the mean is already
    small — i.e. unless the conclusion is already known. -/
theorem red7_hInd_needs_sigma_grows (n : Nat) (_hn : 1 ≤ n) (σ : Rat)
    (hInd : (r7flMean (List.replicate n (100 : Rat))) ^ 2 *
        r7flLen (List.replicate n (100 : Rat)) ≤ σ ^ 2) :
    (100 : Rat) ^ 2 * (n : Rat) ≤ σ ^ 2 := by
  rwa [red7_hInd_hardens_with_n n] at hInd
#print axioms red7_hInd_needs_sigma_grows

/-! ## §R36B. Verbatim core — MemorizationCollapse.lean (defs), copied verbatim, prefixed r7. -/

/-- A task's kind: its first rule (the schema's head). (Blue: `mcKind`.) -/
def r7mcKind (t : List Nat) : Nat := t.headD 0

/-- INSTANCE-MEMORIZER: scores 1 exactly on memorized instances. (Blue: `mcMemScore`.) -/
def r7mcMemScore (M : List (List Nat)) (t : List Nat) : Rat :=
  if t ∈ M then 1 else 0

/-- SCHEMA-MEMORIZER: scores 1 exactly on tasks whose kind is stored. (Blue: `mcSchemaScore`.) -/
def r7mcSchemaScore (SM : List Nat) (t : List Nat) : Rat :=
  if r7mcKind t ∈ SM then 1 else 0

/-- COMBINATION-MEMORIZER: scores 1 exactly when every rule is stored.
    (Blue: `mcComboScore`.) -/
def r7mcComboScore (MR : List Nat) (t : List Nat) : Rat :=
  if t.all (· ∈ MR) then 1 else 0

/-- How many tasks of a family are memorized instances. (Blue: `mcMemCount`.) -/
def r7mcMemCount (M : List (List Nat)) : List (List Nat) → Nat
  | [] => 0
  | t :: F => (if t ∈ M then 1 else 0) + r7mcMemCount M F

/-! ## §R36B (continued). Blue's collapse lemmas, re-proved about the r7 core
    (copies of `mc_collapse_fresh`, `mc_score_full_of_memorized`,
    `mc_collapse_schema_disjoint`, `mc_schema_memorizer_full`,
    `mc_collapse_complex` — needed as scaffolding for the attacks). -/

/-- COLLAPSE, FRESHNESS (blue's lemma, r7 core). -/
theorem r7mc_collapse_fresh (M : List (List Nat)) : ∀ F : List (List Nat),
    (∀ t ∈ F, t ∉ M) → (F.map (r7mcMemScore M)).sum = 0
  | [] => by simp
  | t :: F => by
    intro h
    have ht : t ∉ M := h t (by simp)
    have hr : ∀ u ∈ F, u ∉ M := fun u hu => h u (by simp [hu])
    have ih := r7mc_collapse_fresh M F hr
    show r7mcMemScore M t + (F.map (r7mcMemScore M)).sum = 0
    rw [ih]
    show (if t ∈ M then (1 : Rat) else 0) + 0 = 0
    rw [ite_eq_right ht]
    grind
#print axioms r7mc_collapse_fresh

/-- FULL SCORE ON MEMORIZED FAMILY (blue's lemma, r7 core). -/
theorem r7mc_score_full_of_memorized (M : List (List Nat)) :
    ∀ F : List (List Nat),
    (∀ t ∈ F, t ∈ M) → (F.map (r7mcMemScore M)).sum = (F.length : Rat)
  | [] => by simp
  | t :: F => by
    intro h
    have ht : t ∈ M := h t (by simp)
    have hr : ∀ u ∈ F, u ∈ M := fun u hu => h u (by simp [hu])
    have ih := r7mc_score_full_of_memorized M F hr
    show r7mcMemScore M t + (F.map (r7mcMemScore M)).sum = ((t :: F).length : Rat)
    rw [ih]
    show (if t ∈ M then (1 : Rat) else 0) + (F.length : Rat) =
      ((t :: F).length : Rat)
    rw [ite_eq_left ht]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms r7mc_score_full_of_memorized

/-- COLLAPSE, DIVERSITY (blue's lemma, r7 core). -/
theorem r7mc_collapse_schema_disjoint (SM : List Nat) :
    ∀ F : List (List Nat),
    (∀ t ∈ F, r7mcKind t ∉ SM) → (F.map (r7mcSchemaScore SM)).sum = 0
  | [] => by simp
  | t :: F => by
    intro h
    have ht : r7mcKind t ∉ SM := h t (by simp)
    have hr : ∀ u ∈ F, r7mcKind u ∉ SM := fun u hu => h u (by simp [hu])
    have ih := r7mc_collapse_schema_disjoint SM F hr
    show r7mcSchemaScore SM t + (F.map (r7mcSchemaScore SM)).sum = 0
    rw [ih]
    show (if r7mcKind t ∈ SM then (1 : Rat) else 0) + 0 = 0
    rw [ite_eq_right ht]
    grind
#print axioms r7mc_collapse_schema_disjoint

/-- FULL SCORE ON STORED SCHEMAS (blue's lemma, r7 core). -/
theorem r7mc_schema_memorizer_full (SM : List Nat) :
    ∀ F : List (List Nat),
    (∀ t ∈ F, r7mcKind t ∈ SM) → (F.map (r7mcSchemaScore SM)).sum = (F.length : Rat)
  | [] => by simp
  | t :: F => by
    intro h
    have ht : r7mcKind t ∈ SM := h t (by simp)
    have hr : ∀ u ∈ F, r7mcKind u ∈ SM := fun u hu => h u (by simp [hu])
    have ih := r7mc_schema_memorizer_full SM F hr
    show r7mcSchemaScore SM t + (F.map (r7mcSchemaScore SM)).sum =
      ((t :: F).length : Rat)
    rw [ih]
    show (if r7mcKind t ∈ SM then (1 : Rat) else 0) + (F.length : Rat) =
      ((t :: F).length : Rat)
    rw [ite_eq_left ht]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms r7mc_schema_memorizer_full

/-- COLLAPSE, COMPLEXITY (blue's lemma, r7 core). -/
theorem r7mc_collapse_complex (MR : List Nat) : ∀ F : List (List Nat),
    (∀ t ∈ F, ∃ r ∈ t, r ∉ MR) → (F.map (r7mcComboScore MR)).sum = 0
  | [] => by simp
  | t :: F => by
    intro h
    have hex : ∃ r ∈ t, r ∉ MR := h t (by simp)
    have hr : ∀ u ∈ F, ∃ r ∈ u, r ∉ MR := fun u hu => h u (by simp [hu])
    have ih := r7mc_collapse_complex MR F hr
    have hnot : ¬ (t.all (· ∈ MR) = true) := by
      intro hall
      obtain ⟨r, hrt, hrM⟩ := hex
      have hall' := (List.all_eq_true.mp hall) r hrt
      exact hrM (of_decide_eq_true hall')
    show r7mcComboScore MR t + (F.map (r7mcComboScore MR)).sum = 0
    rw [ih]
    show (if t.all (· ∈ MR) then (1 : Rat) else 0) + 0 = 0
    rw [ite_eq_right hnot]
    grind
#print axioms r7mc_collapse_complex

/-- Map congruence (core Lean has no `List.map_congr` in this toolchain). -/
theorem r7List_map_congr {α β : Type} {f g : α → β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g :=
  Red1.r6List_map_congr h
#print axioms r7List_map_congr

/-- Sum of a constant `1` over a range. -/
theorem r7sum_range_one : ∀ K : Nat,
    ((List.range K).map (fun _ : Nat => (1 : Rat))).sum = (K : Rat)
  | 0 => by simp
  | K + 1 => by
    have hmap : (List.range (K + 1)).map (fun _ : Nat => (1 : Rat))
        = (List.range K).map (fun _ : Nat => (1 : Rat)) ++ [(1 : Rat)] := by
      rw [List.range_succ, List.map_append]
      rfl
    rw [hmap, List.sum_append, r7sum_range_one K]
    rw [show ([(1 : Rat)].sum) = 1 from by
      show (1 : Rat) + 0 = 1
      rw [Rat.add_zero]]
    simp
#print axioms r7sum_range_one

/-- Sum over `K` copies of one score. -/
theorem r7sum_replicate (c : Rat) : ∀ K : Nat,
    (List.replicate K c).sum = (K : Rat) * c
  | 0 => by simp
  | K + 1 => by
    rw [List.replicate_succ, List.sum_cons, r7sum_replicate c K]
    push_cast
    grind
#print axioms r7sum_replicate

/-- The kind of a non-empty replicate of `1` is 1. -/
theorem r7mcKind_replicate_succ (i : Nat) :
    r7mcKind (List.replicate (i + 1) 1) = 1 := by
  simp [r7mcKind, List.replicate_succ]
#print axioms r7mcKind_replicate_succ

/-! ## §R36B. ATTACKS on the LANDED MemorizationCollapse.lean.

    Targets, by landed name: `mc_collapse_fresh`,
    `mc_collapse_schema_disjoint`, `mc_schema_memorizer_full`,
    `mc_collapse_complex`, `mc_collapse_bound`,
    `mc_memorizer_gap`, `mc_fresh_instance_not_fresh_schema`,
    `mc_score_full_of_memorized`. The collapse lemmas are
    true as conditionals — every attack below is on what they
    do NOT cover: the boundary where the collapse fails, the
    definition of "schema" and "complexity", and what the gap
    can and cannot identify. -/

/-- R36j, FLAGSHIP — THE COMBO MEMORIZER ACES NOVEL
    COMBINATIONS. Target `mc_collapse_complex`: the file's
    English says the combination-memorizer "can only replay
    stored single rules, never a novel combination" — but its
    OWN definition scores 1 iff EVERY rule is stored. So
    `[2, 1]` (a novel order of stored rules `[1, 2]`) and
    `[3, 1]` (a novel subset of stored rules `[1, 2, 3]`) both
    score 1. "Complexity" as formalized is ATOMIC-rule novelty
    only: a family built from novel COMBINATIONS of a small
    stored rule set never triggers the collapse. The English
    claim is FALSE of the definition. -/
theorem red7_combo_aces_novel_combination :
    r7mcComboScore [1, 2] [2, 1] = 1 ∧ r7mcComboScore [1, 2, 3] [3, 1] = 1 := by
  refine ⟨by decide, by decide⟩
#print axioms red7_combo_aces_novel_combination

/-- R36k — THE COMBO MEMORIZER SCORES THE RULE-FREE TASK FOR
    FREE. Target `mc_collapse_complex`: `List.all` on `[]` is
    vacuously true, so the combination-memorizer scores 1 on
    the empty (rule-free) task whatever it stores. -/
theorem red7_combo_scores_rule_free (MR : List Nat) : r7mcComboScore MR [] = 1 := by rfl
#print axioms red7_combo_scores_rule_free

/-- R36k' — THE COMPLEXITY PREMISE CANNOT HOLD FOR THE
    RULE-FREE TASK. Target `mc_collapse_complex`: its premise
    `∃ r ∈ t, r ∉ MR` requires a rule to be novel — the empty
    task has none. Any family containing the rule-free task
    fails the premise, so the collapse is inapplicable exactly
    where §R30 already found the rule-free task sitting in
    both families. -/
theorem red7_complex_premise_fails_rule_free (MR : List Nat) :
    ¬ ∃ r ∈ ([] : List Nat), r ∉ MR := by
  rintro ⟨r, hr, _⟩
  exact List.not_mem_nil hr
#print axioms red7_complex_premise_fails_rule_free

/-- R36k'' — THE HOLE AT FAMILY LEVEL. Target
    `mc_collapse_complex`: the one-task family `[[]]` scores 1
    under the combination-memorizer — the collapse conclusion
    (`sum = 0`) fails on it, and the premise fails too, so the
    theorem is silent where the memorizer passes. -/
theorem red7_collapse_complex_hole :
    (([[]] : List (List Nat)).map (r7mcComboScore [1])).sum = 1 := by
  show r7mcComboScore [1] [] + 0 = 1
  rw [red7_combo_scores_rule_free, Rat.add_zero]
#print axioms red7_collapse_complex_hole

/-- R36l — "SCHEMA" IS ONE RULE: THE HEAD ONLY. Target
    `mc_collapse_schema_disjoint` / `mc_schema_memorizer_full`:
    `mcKind` is `t.headD 0` — the FIRST rule. Two distinct
    tasks sharing only their head rule (`[1, 2]` and `[1, 3]`)
    have the same kind and both score 1 under the
    schema-memorizer keyed on that kind. "Schema-disjointness"
    is single-rule disjointness, not schema disjointness. -/
theorem red7_schema_is_one_rule :
    ∃ t₁ t₂ : List Nat, t₁ ≠ t₂ ∧ r7mcKind t₁ = r7mcKind t₂ ∧
      r7mcSchemaScore [r7mcKind t₁] t₁ = 1 ∧ r7mcSchemaScore [r7mcKind t₁] t₂ = 1 := by
  refine ⟨[1, 2], [1, 3], by decide, rfl, by decide, by decide⟩
#print axioms red7_schema_is_one_rule

/-- R36l' — THE TAIL IS IRRELEVANT TO THE SCHEMA SCORE.
    Target `mc_schema_memorizer_full`: any task whose head rule
    is stored scores 1, however novel the rest of it is. The
    schema-memorizer needs ONE stored rule to score fully. -/
theorem red7_schema_scores_novel_tail (SM : List Nat) (t : List Nat)
    (h : r7mcKind t ∈ SM) : r7mcSchemaScore SM t = 1 := by
  show (if r7mcKind t ∈ SM then (1 : Rat) else 0) = 1
  rw [ite_eq_left h]
#print axioms red7_schema_scores_novel_tail

/-- R36l'' — THE EMPTY TASK'S KIND IS 0. Target
    `mcSchemaScore`: `mcKind [] = 0`, so if `0 ∈ SM` the
    schema-memorizer scores 1 on the rule-free task too. -/
theorem red7_empty_task_kind_zero : r7mcKind [] = 0 := by rfl
#print axioms red7_empty_task_kind_zero

/-- R36m — THE COLLAPSE IS BRITTLE: ONE LEAK BREAKS EXACT-0.
    Target `mc_collapse_fresh` / `mc_collapse_bound`: the
    exact-0 collapse needs PERFECT freshness. One memorized
    task in the family (`[1]` among `[[1], [2]]`) already
    gives score 1. The bound (`sum ≤ count`) is the honest
    form — and it is compatible with full score (R36m'). -/
theorem red7_collapse_brittle :
    ∃ M : List (List Nat), ∃ F : List (List Nat),
      (∃ t ∈ F, t ∈ M) ∧ (F.map (r7mcMemScore M)).sum = 1 := by
  refine ⟨[[1]], [[1], [2]], ⟨[1], by decide, by decide⟩, ?_⟩
  have h1 : r7mcMemScore [[1]] [1] = 1 := by
    show (if [1] ∈ ([[1]] : List (List Nat)) then (1 : Rat) else 0) = 1
    rw [ite_eq_left (by decide)]
  have h2 : r7mcMemScore [[1]] [2] = 0 := by
    show (if [2] ∈ ([[1]] : List (List Nat)) then (1 : Rat) else 0) = 0
    rw [ite_eq_right (by decide)]
  show r7mcMemScore [[1]] [1] + (r7mcMemScore [[1]] [2] + 0) = 1
  rw [h1, h2, Rat.add_zero, Rat.add_zero]
#print axioms red7_collapse_brittle

/-- R36m' — THE COLLAPSE BOUND IS COMPATIBLE WITH FULL SCORE.
    Target `mc_collapse_bound`: with `M := F` (memory covering
    the family) the instance-memorizer scores the full length.
    The bound `sum ≤ mcMemCount` forces nothing by itself;
    the "fraction → 0" story needs `|M|` fixed while `|F|`
    grows — and NO theorem in the file states the fraction. -/
theorem red7_collapse_bound_compatible_with_full_score (F : List (List Nat)) :
    (F.map (r7mcMemScore F)).sum = (F.length : Rat) :=
  r7mc_score_full_of_memorized F F (fun _t ht => ht)
#print axioms red7_collapse_bound_compatible_with_full_score

/-- R36n — THE GAP DOES NOT IDENTIFY MEMORIZATION. Target
    `mc_memorizer_gap`: any solver `σ` scoring 1 on every
    issued task and 0 on every held-out task (held-out disjoint
    from issued) AGREES with the instance-memorizer `M := F`
    on both families. So the held-out gap — the file's
    "measurable signature of memorization" — is shared by
    every solver with that score pattern, including a genuine
    solver that fails held-out for another reason (held-out
    harder, different distribution). The gap cannot distinguish
    memorizer from non-memorizer; it is the identification
    failure again, for the gap signature. -/
theorem red7_gap_does_not_identify (F Hf : List (List Nat)) (σ : List Nat → Rat)
    (hF : ∀ t ∈ F, σ t = 1) (hHf : ∀ t ∈ Hf, σ t = 0)
    (hdisj : ∀ t ∈ Hf, t ∉ F) :
    (∀ t ∈ F, σ t = r7mcMemScore F t) ∧ (∀ t ∈ Hf, σ t = r7mcMemScore F t) := by
  constructor
  · intro t ht
    rw [hF t ht]
    show (1 : Rat) = (if t ∈ F then (1 : Rat) else 0)
    rw [ite_eq_left ht]
  · intro t ht
    rw [hHf t ht]
    show (0 : Rat) = (if t ∈ F then (1 : Rat) else 0)
    rw [ite_eq_right (hdisj t ht)]
#print axioms red7_gap_does_not_identify

/-- R36o, CONFIRMATION WITH A NON-DEGENERATE WITNESS — THE
    HONEST LIMIT HOLDS WITH NONEMPTY MEMORY. Target
    `mc_fresh_instance_not_fresh_schema`: blue's witness uses
    `M = []` — a memorizer that remembers NOTHING, so its
    score-0 is trivial. The limit survives de-degeneracy: with
    `M = [[9, 9]]` (nonempty memory, disjoint from the family)
    the instance-memorizer still scores 0 while the
    schema-memorizer scores the full family. Blue's theorem
    could NOT be broken here — it is strengthened. -/
theorem red7_fresh_schema_nonempty_memory :
    ∃ F : List (List Nat), ∃ M : List (List Nat), ∃ SM : List Nat,
      M ≠ [] ∧ (∀ t ∈ F, t ∉ M) ∧ (∀ t ∈ F, r7mcKind t ∈ SM) ∧
      (F.map (r7mcMemScore M)).sum = 0 ∧
      (F.map (r7mcSchemaScore SM)).sum = (F.length : Rat) := by
  have hkind : ∀ t ∈ ([[1, 2], [1, 3]] : List (List Nat)), r7mcKind t ∈ [1] := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl <;> show (1 : Nat) ∈ [1] <;> simp
  have hfresh : ∀ t ∈ ([[1, 2], [1, 3]] : List (List Nat)),
      t ∉ ([[9, 9]] : List (List Nat)) := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl <;> decide
  refine ⟨[[1, 2], [1, 3]], [[9, 9]], [1], by decide, hfresh, hkind, ?_, ?_⟩
  · exact r7mc_collapse_fresh [[9, 9]] _ hfresh
  · exact r7mc_schema_memorizer_full [1] _ hkind
#print axioms red7_fresh_schema_nonempty_memory

/-- R36p — COMPLEXITY IS IRRELEVANT TO THE SCHEMA PROCEDURE
    (LANDED VERSION). Targets `mc_collapse_complex` /
    `mc_schema_memorizer_full`: tasks with ARBITRARILY many
    rules (task `i` has `i + 1` rules, all kind 1) are all
    scored by the schema procedure — the family of `K` such
    tasks scores `K`. This is the landed-`mc_*` version of
    `red6_complexity_irrelevant` (Round 6): complexity of the
    instance does not collapse a procedure that keys on the
    schema, and `mc_collapse_complex` says nothing about the
    schema procedure at all — its premise is about the
    combination-memorizer only. -/
theorem red7_complexity_irrelevant_schema (K : Nat) :
    (((List.range K).map (fun i => List.replicate (i + 1) 1)).map
      (r7mcSchemaScore [1])).sum = (K : Rat) := by
  have hmap : ((List.range K).map (fun i => List.replicate (i + 1) 1)).map
        (r7mcSchemaScore [1])
      = (List.range K).map (fun _ : Nat => (1 : Rat)) := by
    rw [List.map_map]
    apply r7List_map_congr
    intro i _
    show r7mcSchemaScore [1] (List.replicate (i + 1) 1) = 1
    show (if r7mcKind (List.replicate (i + 1) 1) ∈ [1] then (1 : Rat) else 0) = 1
    rw [ite_eq_left (by simp [r7mcKind_replicate_succ i])]
  rw [hmap, r7sum_range_one]
#print axioms red7_complexity_irrelevant_schema

/-- R36p' — COMPLEXITY IS IRRELEVANT, SIMPLE VERSION: `K`
    copies of a 3-rule kind-1 task score `K` under the schema
    procedure. Same point as R36p, without the range. -/
theorem red7_complexity_irrelevant_schema_simple (K : Nat) :
    ((List.replicate K [1, 1, 1]).map (r7mcSchemaScore [1])).sum = (K : Rat) := by
  have h1 : r7mcSchemaScore [1] [1, 1, 1] = 1 := by decide
  have hmap : (List.replicate K [1, 1, 1]).map (r7mcSchemaScore [1])
      = List.replicate K (1 : Rat) := by
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [List.replicate_succ, List.map_cons, List.replicate_succ, ih, h1]
  rw [hmap, r7sum_replicate, Rat.mul_one]
#print axioms red7_complexity_irrelevant_schema_simple

/-! ## §R37A — Attacks on AuditConditional §13 (`ac7_*`, Round 7 blue).

Blue's §13 answers red's §R30 in the §11 model. Red replays those
answers in the verbatim §11 model below — the model is copied here
in full because the §R30 copies live in namespace `Red1` and are
not visible from `Red7` — and attacks the LANDED theorem names
`ac7_hH_hX_iff_hcover_checked`,
`ac7_hH_hX_iff_hcover_needs_hlen`, `ac7_latent_pin_no_hlen`,
`ac7_hlen_scope`, `ac7_X_ranks_measured_L_upper`,
`ac7_X_ranks_measured_L_lower`, `ac7_X_ranking_needs_same_issued`,
`ac7_X_ranking_latent_via_hH`, `ac7_two_kind_free_L`,
`ac7_ideal_channel_free_L`, `ac7_checkRun_passes_hH_fails`,
`ac7CheckDisjointStrict`, `ac7_strict_checker_rejects_rule_free`,
`ac7CheckRunStrict`, `ac7CheckRunValid`.
-/

/-- The §11 model, replayed verbatim in `Red7` (cf. §R30 in `Red1`). -/
structure R6Rule where
  kind : Nat
  param : Nat

/-- A task, Round 5 §11 model: rules + ideal drawing. -/
structure R6Task where
  rules : List R6Rule
  ideal : List Nat

/-- A task's SCHEMA: its rule kinds in canonical order. -/
def r6Schema (t : R6Task) : List Nat := t.rules.map R6Rule.kind

/-- A family's schema multiset. -/
def r6FamKinds (fam : List R6Task) : List Nat := fam.flatMap r6Schema

/-- Disjointness of two kind lists. -/
def r6DisjointProp (xs ys : List Nat) : Prop := ∀ a ∈ xs, a ∉ ys

/-- Decidable disjointness check. -/
def r6Disjoint (xs ys : List Nat) : Bool := xs.all fun x => decide (x ∉ ys)

/-- SCHEMA-DISJOINTNESS of two families. -/
def r6SchemaDisjoint (F Hf : List R6Task) : Prop :=
  r6DisjointProp (r6FamKinds F) (r6FamKinds Hf)

/-- The schema-disjointness checker. -/
def r6CheckDisjoint (F Hf : List R6Task) : Bool :=
  r6Disjoint (r6FamKinds F) (r6FamKinds Hf)

/-- Family score. -/
def r6FamScore (σ : R6Task → Rat) (fam : List R6Task) : Rat := (fam.map σ).sum

/-- Family audit gain: SUM of per-task gains. -/
def r6FamGain (g : R6Task → Rat) (fam : List R6Task) : Rat := (fam.map g).sum

/-- Measured shortcut advantage. -/
def r6MeasuredSpec (σ : R6Task → Rat) (F Hf : List R6Task) : Rat :=
  r6FamScore σ F - r6FamScore σ Hf

/-- Measured latent level: the held-out total. -/
def r6MeasuredL (σ : R6Task → Rat) (Hf : List R6Task) : Rat :=
  r6FamScore σ Hf

/-- The checkable premise X, as a Bool. -/
def r6CheckX (σ : R6Task → Rat) (F Hf : List R6Task) (g : Rat) : Bool :=
  decide (0 ≤ r6MeasuredSpec σ F Hf ∧ r6MeasuredSpec σ F Hf ≤ g)

/-- The run checker: disjointness AND X. -/
def r6CheckRun (σ : R6Task → Rat) (g : R6Task → Rat)
    (F Hf : List R6Task) : Bool :=
  r6CheckDisjoint F Hf && r6CheckX σ F Hf (r6FamGain g F)

/-- Family score under a per-task additive decomposition. -/
theorem r6FamScore_decomp (σ : R6Task → Rat) (L : Rat) (spec : R6Task → Rat)
    (fam : List R6Task) (h : ∀ t ∈ fam, σ t = L + spec t) :
    r6FamScore σ fam = (fam.length : Rat) * L + (fam.map spec).sum := by
  induction fam with
  | nil => show (0 : Rat) = (0 : Rat) * L + 0; grind
  | cons t fam ih =>
    have ht : σ t = L + spec t := h t (by simp)
    have hr : ∀ u ∈ fam, σ u = L + spec u := fun u hu => h u (by simp [hu])
    have ih2 := ih hr
    have e1 : r6FamScore σ (t :: fam) = σ t + r6FamScore σ fam := rfl
    have e2 : ((t :: fam).map spec).sum = spec t + (fam.map spec).sum := rfl
    rw [e1, e2, ih2, ht]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms r6FamScore_decomp

/-- A spec-sum over a family with zero spec everywhere is 0. -/
theorem r6FamScore_spec_zero (spec : R6Task → Rat) (fam : List R6Task)
    (h : ∀ t ∈ fam, spec t = 0) : (fam.map spec).sum = 0 := by
  induction fam with
  | nil => simp
  | cons t fam ih =>
    have ht : spec t = 0 := h t (by simp)
    have hr : ∀ u ∈ fam, spec u = 0 := fun u hu => h u (by simp [hu])
    have ih2 := ih hr
    show spec t + (fam.map spec).sum = 0
    rw [ht, ih2]
    grind
#print axioms r6FamScore_spec_zero

/-- Helper: the family score of a singleton family is the single score. -/
theorem r7famScore_singleton (σ : R6Task → Rat) (t : R6Task) :
    r6FamScore σ [t] = σ t := by
  show (List.map σ [t]).sum = σ t
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
#print axioms r7famScore_singleton

/-- R37a — THE DECOMPOSITION PREMISE IS VACUOUS: for EVERY
    solver σ and EVERY latent level L there is a spec making
    `σ t = L + spec t` hold — take `spec := σ − L`. So the
    `hdecomp` premise of `ac7_hH_hX_iff_hcover_checked` (and of
    the latent pin) adds NOTHING: the biconditional's real
    premises are `hlen` + `hH` only. The decomposition is not
    a measurement, it is algebra. -/
theorem red7_hdecomp_vacuous (σ : R6Task → Rat) (L : Rat) :
    ∃ spec : R6Task → Rat, ∀ t, σ t = L + spec t := by
  exact ⟨fun t => σ t - L, fun t => by grind⟩
#print axioms red7_hdecomp_vacuous

/-- R37b — MEASURED SPEC, EXACT FORM: under `hdecomp` + `hH`,
    the measured spec is the spec-sum over F PLUS the
    length-mismatch times L. This is the identity behind
    `ac7_hH_hX_iff_hcover_needs_hlen` (where the mismatch term
    is −800): `hlen` is EXACTLY the condition killing the
    L-term, and without it X measures spec-sum PLUS
    mismatch × L. -/
theorem red7_measured_spec_identity (σ : R6Task → Rat) (L : Rat)
    (spec : R6Task → Rat) (F Hf : List R6Task)
    (hdecomp : ∀ t, σ t = L + spec t) (hH : ∀ t ∈ Hf, spec t = 0) :
    r6MeasuredSpec σ F Hf =
      (F.map spec).sum + ((F.length : Rat) - (Hf.length : Rat)) * L := by
  have hF := r6FamScore_decomp σ L spec F (fun t _ => hdecomp t)
  have hHf := r6FamScore_decomp σ L spec Hf (fun t _ => hdecomp t)
  have hH0 := r6FamScore_spec_zero spec Hf hH
  show r6FamScore σ F - r6FamScore σ Hf = _
  rw [hF, hHf, hH0]
  grind
#print axioms red7_measured_spec_identity

/-- R37c, FLAGSHIP — THE RANKING REVERSES WITHOUT hH: the
    passer (σ₁ ≡ 10, passes X at g = 0) has measured L 10
    while the upper-bound failer (σ₂, measured spec 10 > 0)
    has measured L 90. `ac7_X_ranks_measured_L_upper` proves
    passer > failer ONLY under equal issued totals; here the
    issued totals differ (10 vs 100) and the ranking is
    REVERSED. With `hH` for neither solver, X ranks measured
    totals only — and the verdict flips. -/
theorem red7_ranking_reverses_without_hH :
    ∃ σ₁ σ₂ : R6Task → Rat, ∃ F Hf : List R6Task,
      r6CheckX σ₁ F Hf 0 = true ∧ 0 < r6MeasuredSpec σ₂ F Hf ∧
      r6MeasuredL σ₁ Hf < r6MeasuredL σ₂ Hf := by
  refine ⟨fun _ => (10 : Rat),
    fun t => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · have hspec : r6MeasuredSpec (fun _ : R6Task => (10 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show r6FamScore (fun _ : R6Task => (10 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore (fun _ : R6Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [r7famScore_singleton, r7famScore_singleton]
      grind
    show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (10 : Rat)) _ _ ∧
      r6MeasuredSpec (fun _ : R6Task => (10 : Rat)) _ _ ≤ (0 : Rat)) = true
    rw [hspec]
    exact decide_eq_true ⟨by grind, by grind⟩
  · have hv0 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        ⟨[⟨0, 0⟩], []⟩ = 100 := by simp [r6Schema]
    have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        ⟨[⟨1, 0⟩], []⟩ = 90 := by simp [r6Schema]
    have hspec : r6MeasuredSpec
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 10 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
          [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
          [⟨[⟨1, 0⟩], []⟩] = 10
      rw [r7famScore_singleton, r7famScore_singleton]
      simp [r6Schema] <;> grind
    rw [hspec]
    grind
  · have hL1 : r6MeasuredL (fun _ : R6Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 10 := by
      show r6FamScore (fun _ : R6Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 10
      rw [r7famScore_singleton]
    have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        ⟨[⟨1, 0⟩], []⟩ = 90 := by simp [r6Schema]
    have hL2 : r6MeasuredL
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        [⟨[⟨1, 0⟩], []⟩] = 90 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
          [⟨[⟨1, 0⟩], []⟩] = 90
      rw [r7famScore_singleton]
      exact hv1
    rw [hL1, hL2]
    grind
#print axioms red7_ranking_reverses_without_hH

/-- R37c'' — THE LOWER-BOUND RANKING REVERSES TOO: the
    pair to R37c. σ₁ ≡ −10 passes X at g = 0; σ₂ fails X
    on the LOWER bound (measured spec −10 < 0); yet
    measured L₁ (−10) EXCEEDS measured L₂ (−90), the
    opposite of `ac7_X_ranks_measured_L_lower`'s
    conclusion (passer < failer). Both ranking forms need
    equal issued totals; without it, either direction can
    flip. -/
theorem red7_ranking_reverses_lower_without_hH :
    ∃ σ₁ σ₂ : R6Task → Rat, ∃ F Hf : List R6Task,
      r6CheckX σ₁ F Hf 0 = true ∧ r6MeasuredSpec σ₂ F Hf < 0 ∧
      r6MeasuredL σ₂ Hf < r6MeasuredL σ₁ Hf := by
  refine ⟨fun _ => (-10 : Rat),
    fun t => if (0 : Nat) ∈ r6Schema t then (-100 : Rat) else -90,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · have hspec : r6MeasuredSpec (fun _ : R6Task => (-10 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show r6FamScore (fun _ : R6Task => (-10 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore (fun _ : R6Task => (-10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [r7famScore_singleton, r7famScore_singleton]
      grind
    show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (-10 : Rat)) _ _ ∧
      r6MeasuredSpec (fun _ : R6Task => (-10 : Rat)) _ _ ≤ (0 : Rat)) = true
    rw [hspec]
    exact decide_eq_true ⟨by grind, by grind⟩
  · have hspec : r6MeasuredSpec
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (-100 : Rat) else -90)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = -10 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (-100 : Rat) else -90)
          [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (-100 : Rat) else -90)
          [⟨[⟨1, 0⟩], []⟩] = -10
      rw [r7famScore_singleton, r7famScore_singleton]
      simp [r6Schema] <;> grind
    rw [hspec]
    grind
  · have hL1 : r6MeasuredL (fun _ : R6Task => (-10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = -10 := by
      show r6FamScore (fun _ : R6Task => (-10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = -10
      rw [r7famScore_singleton]
    have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (-100 : Rat) else -90)
        ⟨[⟨1, 0⟩], []⟩ = -90 := by simp [r6Schema]
    have hL2 : r6MeasuredL
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (-100 : Rat) else -90)
        [⟨[⟨1, 0⟩], []⟩] = -90 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (-100 : Rat) else -90)
          [⟨[⟨1, 0⟩], []⟩] = -90
      rw [r7famScore_singleton]
      exact hv1
    rw [hL1, hL2]
    grind
#print axioms red7_ranking_reverses_lower_without_hH

/-- R37c' — THE LATENT RANKING REVERSES WITHOUT hJ: same
    witness, with `hH` for BOTH solvers (spec₁ ≡ 0, spec₂
    vanishing on Hf) and a non-empty held-out family — every
    premise of `ac7_X_ranking_latent_via_hH` EXCEPT equal
    issued totals — yet the passer's latent L (10) is
    STRICTLY BELOW the failer's (90). The latent ranking
    needs hJ exactly as much as the measured one; `hH` alone
    does not carry it. -/
theorem red7_latent_ranking_reverses_without_hJ :
    ∃ σ₁ σ₂ : R6Task → Rat, ∃ L₁ L₂ : Rat,
    ∃ spec₁ spec₂ : R6Task → Rat, ∃ F Hf : List R6Task,
      (∀ t, σ₁ t = L₁ + spec₁ t) ∧ (∀ t, σ₂ t = L₂ + spec₂ t) ∧
      (∀ t ∈ Hf, spec₁ t = 0) ∧ (∀ t ∈ Hf, spec₂ t = 0) ∧
      0 < (Hf.length : Rat) ∧
      r6CheckX σ₁ F Hf 0 = true ∧ 0 < r6MeasuredSpec σ₂ F Hf ∧
      L₁ < L₂ := by
  refine ⟨fun _ => (10 : Rat),
    fun t => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90,
    10, 90, fun _ => (0 : Rat),
    fun t => if (0 : Nat) ∈ r6Schema t then (10 : Rat) else 0,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    show (10 : Rat) = 10 + 0
    grind
  · intro t
    show (if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90) =
      90 + (if (0 : Nat) ∈ r6Schema t then (10 : Rat) else 0)
    by_cases h : (0 : Nat) ∈ r6Schema t
    · rw [ite_eq_left h]
      rw [ite_eq_left h]
      grind
    · rw [ite_eq_right h]
      rw [ite_eq_right h]
      grind
  · intro t _
    rfl
  · intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    decide
  · decide
  · have hspec : r6MeasuredSpec (fun _ : R6Task => (10 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show r6FamScore (fun _ : R6Task => (10 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore (fun _ : R6Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [r7famScore_singleton, r7famScore_singleton]
      grind
    show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (10 : Rat)) _ _ ∧
      r6MeasuredSpec (fun _ : R6Task => (10 : Rat)) _ _ ≤ (0 : Rat)) = true
    rw [hspec]
    exact decide_eq_true ⟨by grind, by grind⟩
  · have hv0 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        ⟨[⟨0, 0⟩], []⟩ = 100 := by simp [r6Schema]
    have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        ⟨[⟨1, 0⟩], []⟩ = 90 := by simp [r6Schema]
    have hspec : r6MeasuredSpec
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 10 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
          [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
          [⟨[⟨1, 0⟩], []⟩] = 10
      rw [r7famScore_singleton, r7famScore_singleton]
      simp [r6Schema] <;> grind
    rw [hspec]
    grind
  · grind
#print axioms red7_latent_ranking_reverses_without_hJ

/-- R37d — BLUE'S OWN RANKING WITNESS DOES NOT REVERSE: the
    witness of `ac7_X_ranking_needs_same_issued` (σ₁ ≡ 900,
    σ₂ the kind-0 scorer) proves, in the r6 model, the
    ranking conclusion `MeasuredL σ₂ < MeasuredL σ₁`
    (0 < 900) — the SAME direction as
    `ac7_X_ranks_measured_L_upper`'s conclusion (failer <
    passer), NOT "the opposite of the ranking theorem's
    conclusion" as its docstring claims. The witness shows
    the ranking conclusion holding WITHOUT equal issued
    totals (coincidentally), not the premise being
    load-bearing. The correct load-bearing demonstration is
    `red7_ranking_reverses_without_hH` above. -/
theorem red7_blue_ranking_witness_no_reversal :
    ∃ σ₁ σ₂ : R6Task → Rat, ∃ F Hf : List R6Task,
      r6CheckX σ₁ F Hf 0 = true ∧ 0 < r6MeasuredSpec σ₂ F Hf ∧
      r6MeasuredL σ₂ Hf < r6MeasuredL σ₁ Hf := by
  refine ⟨fun _ => (900 : Rat),
    fun t => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · have hspec : r6MeasuredSpec (fun _ : R6Task => (900 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show r6FamScore (fun _ : R6Task => (900 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore (fun _ : R6Task => (900 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [r7famScore_singleton, r7famScore_singleton]
      grind
    show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (900 : Rat)) _ _ ∧
      r6MeasuredSpec (fun _ : R6Task => (900 : Rat)) _ _ ≤ (0 : Rat)) = true
    rw [hspec]
    exact decide_eq_true ⟨by grind, by grind⟩
  · have hv0 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        ⟨[⟨0, 0⟩], []⟩ = 1 := by simp [r6Schema]
    have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        ⟨[⟨1, 0⟩], []⟩ = 0 := by simp [r6Schema]
    have hspec : r6MeasuredSpec
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 1 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
          [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
          [⟨[⟨1, 0⟩], []⟩] = 1
      rw [r7famScore_singleton, r7famScore_singleton]
      simp [r6Schema] <;> grind
    rw [hspec]
    grind
  · have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        ⟨[⟨1, 0⟩], []⟩ = 0 := by simp [r6Schema]
    have hL2 : r6MeasuredL
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
          [⟨[⟨1, 0⟩], []⟩] = 0
      rw [r7famScore_singleton]
      exact hv1
    have hL1 : r6MeasuredL (fun _ : R6Task => (900 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 900 := by
      show r6FamScore (fun _ : R6Task => (900 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 900
      rw [r7famScore_singleton]
    rw [hL2, hL1]
    grind
#print axioms red7_blue_ranking_witness_no_reversal

/-- R37e — THE PIN WIDTH IS THE ANALYST'S CHOICE: the pin
    conclusion at ε implies it at every ε' ≥ ε. The width
    ε is not measured — it is chosen (only constrained by
    `g ≤ ε` in `ac7_latent_pin_no_hlen`). A pin that widens
    on demand pins nothing about the measurement. -/
theorem red7_pin_width_analyst_choice (σ : R6Task → Rat) (F Hf : List R6Task)
    (ε ε' : Rat) (hε : ε ≤ ε')
    (h : r6FamScore σ F - ε ≤ r6MeasuredL σ Hf ∧
      r6MeasuredL σ Hf ≤ r6FamScore σ F) :
    r6FamScore σ F - ε' ≤ r6MeasuredL σ Hf ∧
    r6MeasuredL σ Hf ≤ r6FamScore σ F := by
  obtain ⟨hlo, hhi⟩ := h
  constructor
  · grind
  · exact hhi
#print axioms red7_pin_width_analyst_choice

/-! ### The strict checker, replayed in the r6 model.

Blue's `ac7SchemaDisjointStrict` / `ac7CheckDisjointStrict` /
`ac7CheckRunStrict` / `ac7CheckRunValid` close the rule-free
hole by definition. The replay below shows what strictness
does NOT close: the two-kind and ideal channels
(`ac7_two_kind_free_L`, `ac7_ideal_channel_free_L`) pass the
strict checker AND the combined validity checker, with free
measured L and hH failing. -/

/-- Strict schema-disjointness checker, r6 model. -/
def r7CheckDisjointStrict (F Hf : List R6Task) : Bool :=
  r6CheckDisjoint F Hf &&
    (F.all fun t => decide (r6Schema t ≠ [])) &&
    (Hf.all fun t => decide (r6Schema t ≠ []))

/-- Strict run checker, r6 model. -/
def r7CheckRunStrict (σ : R6Task → Rat) (g : R6Task → Rat)
    (F Hf : List R6Task) : Bool :=
  r7CheckDisjointStrict F Hf && r6CheckX σ F Hf (r6FamGain g F)

/-- Combined validity checker, r6 model. -/
def r7CheckRunValid (σ : R6Task → Rat) (g : R6Task → Rat)
    (F Hf : List R6Task) : Bool :=
  r7CheckRunStrict σ g F Hf && decide (F.length = Hf.length)

/-- The two-kind procedure: scores 1 on kind 0 OR kind 1. -/
def r7TwoKind (t : R6Task) : Rat :=
  (if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0) +
    (if (1 : Nat) ∈ r6Schema t then (1 : Rat) else 0)

/-- The ideal-keyed procedure: scores 1 on every task with the ideal [1,2,3]. -/
def r7IdealKind (t : R6Task) : Rat :=
  if t.ideal = [1, 2, 3] then (1 : Rat) else 0

/-- Issued family: one kind-0 task. -/
def r7Fam0 : List R6Task := [⟨[⟨0, 0⟩], []⟩]

/-- Held-out family: one kind-1 task. -/
def r7Fam1 : List R6Task := [⟨[⟨1, 0⟩], []⟩]

/-- Issued family, ideal-channel version: kind-0 task with ideal [1,2,3]. -/
def r7Fam0Ideal : List R6Task := [⟨[⟨0, 0⟩], [1, 2, 3]⟩]

/-- Held-out family, ideal-channel version: kind-1 task with ideal [1,2,3]. -/
def r7Fam1Ideal : List R6Task := [⟨[⟨1, 0⟩], [1, 2, 3]⟩]

/-- Helper: the strict checker follows from its four parts. -/
theorem r7strict_of_parts (σ : R6Task → Rat) (g : R6Task → Rat)
    (F Hf : List R6Task)
    (hdisj : r6CheckDisjoint F Hf = true)
    (hF : (F.all fun t => decide (r6Schema t ≠ [])) = true)
    (hHf : (Hf.all fun t => decide (r6Schema t ≠ [])) = true)
    (hX : r6CheckX σ F Hf (r6FamGain g F) = true) :
    r7CheckRunStrict σ g F Hf = true := by
  unfold r7CheckRunStrict r7CheckDisjointStrict
  rw [hdisj, hF, hHf, hX]
  rfl
#print axioms r7strict_of_parts

/-- R37f — THE TWO-KIND PROCEDURE PASSES THE STRICT CHECKER:
    its schemas are non-empty ([0], [1]), the families are
    schema-disjoint, X holds at g = 0 — yet measured L = 1
    with hH failing at L = 0. Strictness closes ONLY the
    rule-free hole; the two-kind channel
    (`ac7_two_kind_free_L`) survives it, and the pin
    (`ac7_pin_from_strict_run_check`) pins a free number. -/
theorem red7_strict_checker_passes_two_kind :
    ∃ σ : R6Task → Rat, ∃ F Hf : List R6Task, ∃ g : R6Task → Rat,
      r7CheckRunStrict σ g F Hf = true ∧ r6MeasuredL σ Hf = 1 ∧
      (∀ t, σ t = 0 + σ t) ∧ ¬ (∀ t ∈ Hf, σ t = 0) := by
  have hvF : r7TwoKind ⟨[⟨0, 0⟩], []⟩ = 1 := by simp [r7TwoKind, r6Schema] <;> grind
  have hvH : r7TwoKind ⟨[⟨1, 0⟩], []⟩ = 1 := by simp [r7TwoKind, r6Schema] <;> grind
  have hdisj : r6CheckDisjoint r7Fam0 r7Fam1 = true := by decide
  have hF : (r7Fam0.all fun t => decide (r6Schema t ≠ [])) = true := by decide
  have hHf : (r7Fam1.all fun t => decide (r6Schema t ≠ [])) = true := by decide
  have hspec : r6MeasuredSpec r7TwoKind r7Fam0 r7Fam1 = 0 := by
    show r6FamScore r7TwoKind [⟨[⟨0, 0⟩], []⟩] -
      r6FamScore r7TwoKind [⟨[⟨1, 0⟩], []⟩] = 0
    rw [r7famScore_singleton, r7famScore_singleton, hvF, hvH]
    grind
  have hgain : r6FamGain (fun _ => (0 : Rat)) r7Fam0 = 0 := by
    simp only [r6FamGain, r7Fam0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
  have hX : r6CheckX r7TwoKind r7Fam0 r7Fam1
      (r6FamGain (fun _ => (0 : Rat)) r7Fam0) = true := by
    show decide (0 ≤ r6MeasuredSpec r7TwoKind r7Fam0 r7Fam1 ∧
      r6MeasuredSpec r7TwoKind r7Fam0 r7Fam1 ≤
      r6FamGain (fun _ => (0 : Rat)) r7Fam0) = true
    rw [hspec, hgain]
    exact decide_eq_true ⟨by grind, by grind⟩
  refine ⟨r7TwoKind, r7Fam0, r7Fam1, fun _ => (0 : Rat), ?_, ?_, ?_, ?_⟩
  · exact r7strict_of_parts r7TwoKind (fun _ => (0 : Rat)) r7Fam0 r7Fam1
      hdisj hF hHf hX
  · show r6FamScore r7TwoKind r7Fam1 = 1
    show r6FamScore r7TwoKind [⟨[⟨1, 0⟩], []⟩] = 1
    rw [r7famScore_singleton]
    exact hvH
  · intro t
    grind
  · intro h
    have h0 := h ⟨[⟨1, 0⟩], []⟩ (by simp [r7Fam1])
    rw [hvH] at h0
    exact absurd h0 (by decide)
#print axioms red7_strict_checker_passes_two_kind

/-- R37g — THE TWO-KIND PROCEDURE PASSES THE COMBINED
    VALIDITY CHECKER: same witness, equal family lengths
    (1 = 1). `ac7CheckRunValid` — "the whole Round 7
    enforcement as one Bool" — returns true for a solver
    with free measured L and failing hH. Applicability of
    the pin is not validity of the measurement. -/
theorem red7_valid_checker_passes_two_kind :
    ∃ σ : R6Task → Rat, ∃ F Hf : List R6Task, ∃ g : R6Task → Rat,
      r7CheckRunValid σ g F Hf = true ∧ r6MeasuredL σ Hf = 1 ∧
      (∀ t, σ t = 0 + σ t) ∧ ¬ (∀ t ∈ Hf, σ t = 0) := by
  have hvF : r7TwoKind ⟨[⟨0, 0⟩], []⟩ = 1 := by simp [r7TwoKind, r6Schema] <;> grind
  have hvH : r7TwoKind ⟨[⟨1, 0⟩], []⟩ = 1 := by simp [r7TwoKind, r6Schema] <;> grind
  have hdisj : r6CheckDisjoint r7Fam0 r7Fam1 = true := by decide
  have hF : (r7Fam0.all fun t => decide (r6Schema t ≠ [])) = true := by decide
  have hHf : (r7Fam1.all fun t => decide (r6Schema t ≠ [])) = true := by decide
  have hspec : r6MeasuredSpec r7TwoKind r7Fam0 r7Fam1 = 0 := by
    show r6FamScore r7TwoKind [⟨[⟨0, 0⟩], []⟩] -
      r6FamScore r7TwoKind [⟨[⟨1, 0⟩], []⟩] = 0
    rw [r7famScore_singleton, r7famScore_singleton, hvF, hvH]
    grind
  have hgain : r6FamGain (fun _ => (0 : Rat)) r7Fam0 = 0 := by
    simp only [r6FamGain, r7Fam0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
  have hX : r6CheckX r7TwoKind r7Fam0 r7Fam1
      (r6FamGain (fun _ => (0 : Rat)) r7Fam0) = true := by
    show decide (0 ≤ r6MeasuredSpec r7TwoKind r7Fam0 r7Fam1 ∧
      r6MeasuredSpec r7TwoKind r7Fam0 r7Fam1 ≤
      r6FamGain (fun _ => (0 : Rat)) r7Fam0) = true
    rw [hspec, hgain]
    exact decide_eq_true ⟨by grind, by grind⟩
  have hstrict : r7CheckRunStrict r7TwoKind (fun _ => (0 : Rat)) r7Fam0 r7Fam1 = true :=
    r7strict_of_parts r7TwoKind (fun _ => (0 : Rat)) r7Fam0 r7Fam1
      hdisj hF hHf hX
  refine ⟨r7TwoKind, r7Fam0, r7Fam1, fun _ => (0 : Rat), ?_, ?_, ?_, ?_⟩
  · show (r7CheckRunStrict r7TwoKind (fun _ => (0 : Rat)) r7Fam0 r7Fam1 &&
      decide (r7Fam0.length = r7Fam1.length)) = true
    rw [hstrict, show decide (r7Fam0.length = r7Fam1.length) = true from by decide]
    rfl
  · show r6FamScore r7TwoKind r7Fam1 = 1
    show r6FamScore r7TwoKind [⟨[⟨1, 0⟩], []⟩] = 1
    rw [r7famScore_singleton]
    exact hvH
  · intro t
    grind
  · intro h
    have h0 := h ⟨[⟨1, 0⟩], []⟩ (by simp [r7Fam1])
    rw [hvH] at h0
    exact absurd h0 (by decide)
#print axioms red7_valid_checker_passes_two_kind

/-- R37h — THE IDEAL CHANNEL PASSES THE STRICT CHECKER: the
    strongest memorization channel — keying on the exact
    ideal drawing [1,2,3], which the kinds-only schema
    excludes by construction — scores 1 on both families,
    passes strict disjointness (non-empty schemas), X at
    g = 0, and reads measured L = 1 with hH failing at
    L = 0. The strict checker cannot see the ideal at all:
    it checks kinds, and the ideal is not a kind. -/
theorem red7_strict_checker_passes_ideal_channel :
    ∃ σ : R6Task → Rat, ∃ F Hf : List R6Task, ∃ g : R6Task → Rat,
      r7CheckRunStrict σ g F Hf = true ∧ r6MeasuredL σ Hf = 1 ∧
      (∀ t, σ t = 0 + σ t) ∧ ¬ (∀ t ∈ Hf, σ t = 0) := by
  have hvF : r7IdealKind ⟨[⟨0, 0⟩], [1, 2, 3]⟩ = 1 := by simp [r7IdealKind]
  have hvH : r7IdealKind ⟨[⟨1, 0⟩], [1, 2, 3]⟩ = 1 := by simp [r7IdealKind]
  have hdisj : r6CheckDisjoint r7Fam0Ideal r7Fam1Ideal = true := by decide
  have hF : (r7Fam0Ideal.all fun t => decide (r6Schema t ≠ [])) = true := by decide
  have hHf : (r7Fam1Ideal.all fun t => decide (r6Schema t ≠ [])) = true := by decide
  have hspec : r6MeasuredSpec r7IdealKind r7Fam0Ideal r7Fam1Ideal = 0 := by
    show r6FamScore r7IdealKind [⟨[⟨0, 0⟩], [1, 2, 3]⟩] -
      r6FamScore r7IdealKind [⟨[⟨1, 0⟩], [1, 2, 3]⟩] = 0
    rw [r7famScore_singleton, r7famScore_singleton, hvF, hvH]
    grind
  have hgain : r6FamGain (fun _ => (0 : Rat)) r7Fam0Ideal = 0 := by
    simp only [r6FamGain, r7Fam0Ideal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
  have hX : r6CheckX r7IdealKind r7Fam0Ideal r7Fam1Ideal
      (r6FamGain (fun _ => (0 : Rat)) r7Fam0Ideal) = true := by
    show decide (0 ≤ r6MeasuredSpec r7IdealKind r7Fam0Ideal r7Fam1Ideal ∧
      r6MeasuredSpec r7IdealKind r7Fam0Ideal r7Fam1Ideal ≤
      r6FamGain (fun _ => (0 : Rat)) r7Fam0Ideal) = true
    rw [hspec, hgain]
    exact decide_eq_true ⟨by grind, by grind⟩
  refine ⟨r7IdealKind, r7Fam0Ideal, r7Fam1Ideal, fun _ => (0 : Rat), ?_, ?_, ?_, ?_⟩
  · exact r7strict_of_parts r7IdealKind (fun _ => (0 : Rat))
      r7Fam0Ideal r7Fam1Ideal hdisj hF hHf hX
  · show r6FamScore r7IdealKind r7Fam1Ideal = 1
    show r6FamScore r7IdealKind [⟨[⟨1, 0⟩], [1, 2, 3]⟩] = 1
    rw [r7famScore_singleton]
    exact hvH
  · intro t
    grind
  · intro h
    have h0 := h ⟨[⟨1, 0⟩], [1, 2, 3]⟩ (by simp [r7Fam1Ideal])
    rw [hvH] at h0
    exact absurd h0 (by decide)
#print axioms red7_strict_checker_passes_ideal_channel

/-- R37i, CONFIRMATION — THE STRICT CHECKER DOES REJECT THE
    RULE-FREE TASK: on identical rule-free families the
    strict checker returns false. Blue's
    `ac7_strict_checker_rejects_rule_free` is correct in
    the r6 replay: the rule-free hole IS closed by the
    definition. What the strict checker closes is exactly
    that hole — no more (see R37f–h). -/
theorem red7_strict_checker_rejects_rule_free :
    r7CheckDisjointStrict [⟨[], []⟩] [⟨[], []⟩] = false := by
  decide
#print axioms red7_strict_checker_rejects_rule_free

/-! ## §R37B — Attacks on Bridge §8 (`bg8_*`, Round 7 blue).

Targets: `bg8_sumMax` / `bg8_maxSum` / `bg8_witness`,
`bg8_fix_loosens_unbounded`, `bg8_sumMax_frankenstein`,
`bg8_fix_boundary_iff`, `bg8FamGainFam`, `bg8BundleGainOfFam`,
`bg8_maxSum_le_sumMax_fam`, `bg8_famGain_range`,
`bg8_famGain_eq_engine_sum_fam`, `bg8_conversion_fam`,
`bg8_identification_load_bearing_fam`,
`bg8_pin_from_engine_gain_checked_fam`,
`bg8_bundle_case_conclusion`, `bg8_witness_famGain`,
`bg8_witness_bundleGain`, `bg8_witness_loosens_fam`,
`bg8_famGain_two_eq_sumMax`, `bg8_bundleGain_two_eq_maxSum`,
`bg8_fix_boundary_fam`. The pair model is replayed verbatim
with r7 names; the family model is attacked through its
parametrization, which needs no replay. -/

/-- The §8 pair model, verbatim with r7 names: sum of per-task maxima. -/
def r7bg8SumMax (gains : List (Rat × Rat)) : Rat :=
  (gains.map fun p => max p.1 p.2).sum

/-- The §8 pair model, verbatim with r7 names: max of the two sums. -/
def r7bg8MaxSum (gains : List (Rat × Rat)) : Rat :=
  max (gains.map Prod.fst).sum (gains.map Prod.snd).sum

/-- R37j — THE KEYSTONE FORCES EQUAL LENGTHS: mapping one
    family list over two family functions always gives equal
    lengths. `bg8_pin_from_engine_gain_checked_fam` takes
    ONE `fam` for both families — it structurally excludes
    unequal runs. §13 names `hlen` explicitly
    (`ac7_hH_hX_iff_hcover_checked`); §8 smuggles it in via
    the single-`fam` parametrization. The §R32
    "generalization over arbitrary held-out families" does
    not cover the engine's actual unequal pair (the 3-vs-2
    verification pair of Round 6). -/
theorem red7_keystone_forces_equal_lengths {α : Type} (fam : List Nat)
    (F Hf : Nat → α) :
    (fam.map F).length = (fam.map Hf).length := by simp
#print axioms red7_keystone_forces_equal_lengths

/-- R37k — A FAILED IDENTIFICATION ON A DOMINATED BASELINE IS
    FREE: the family gain is 1 whether the second baseline
    gains 0 or 1/2 on the task, since the first baseline's 1
    dominates. `bg8_identification_load_bearing_fam`'s
    "single failed identification breaks the equality" holds
    only because its witness baseline is the per-task WINNER
    (gspec = 1, others 0). The plug is load-bearing only for
    winners; dominated baselines can be misidentified
    arbitrarily without moving the gain. -/
theorem red7_dominated_baseline_identification_free :
    r7bg8SumMax [(1, 0)] = 1 ∧ r7bg8SumMax [(1, 1 / 2)] = 1 := by
  constructor
  · simp only [r7bg8SumMax, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Rat.add_zero]
    grind
  · simp only [r7bg8SumMax, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Rat.add_zero]
    grind
#print axioms red7_dominated_baseline_identification_free

/-! ### The 3-baseline boundary.

Blue proves the 2-baseline boundary (`bg8_fix_boundary_iff`,
`bg8_fix_boundary_fam`): sum-of-maxes = max-of-sums iff one
baseline dominates pointwise. The replay below generalizes
it to 3 baselines in the dominance direction, and shows the
strict gap in the cyclic case. The full 3-baseline ↔ is NOT
proved here — the gap-sum argument (sum of nonneg gaps = 0
→ each gap = 0) is not replayed; the witness below shows
strictness where no baseline dominates, which is the
load-bearing direction for red's purposes. -/

/-- Three-way max. -/
def r7max3 (a b c : Rat) : Rat := max (max a b) c

/-- Three-baseline sum of per-task maxima. -/
def r7sumMax3 (gains : List (Rat × Rat × Rat)) : Rat :=
  (gains.map fun p => r7max3 p.1 p.2.1 p.2.2).sum

/-- Three-baseline max of the three sums. -/
def r7maxSum3 (gains : List (Rat × Rat × Rat)) : Rat :=
  r7max3 (gains.map fun p => p.1).sum (gains.map fun p => p.2.1).sum
    (gains.map fun p => p.2.2).sum

/-- Helper: pointwise ≤ lifts to sums. -/
theorem r7sum_le_of_pointwise {α : Type} (f g : α → Rat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  revert h
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (by simp [hy])
    have ih2 := ih hr
    show f x + (xs.map f).sum ≤ g x + (xs.map g).sum
    grind
#print axioms r7sum_le_of_pointwise

/-- Helper: under first-component dominance, sum-of-maxes is the first sum. -/
theorem r7sumMax3_eq_fst_of_dom (gains : List (Rat × Rat × Rat))
    (h : ∀ p ∈ gains, p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1) :
    r7sumMax3 gains = (gains.map fun p => p.1).sum := by
  revert h
  induction gains with
  | nil => intro _; simp [r7sumMax3]
  | cons p gs ih =>
    intro h
    have hp := h p (by simp)
    have hr : ∀ q ∈ gs, q.2.1 ≤ q.1 ∧ q.2.2 ≤ q.1 :=
      fun q hq => h q (by simp [hq])
    have ih2 := ih hr
    show r7max3 p.1 p.2.1 p.2.2 + r7sumMax3 gs = p.1 + (gs.map fun q => q.1).sum
    rw [ih2]
    have hmax : r7max3 p.1 p.2.1 p.2.2 = p.1 := by
      show max (max p.1 p.2.1) p.2.2 = p.1
      grind
    rw [hmax]
#print axioms r7sumMax3_eq_fst_of_dom

/-- Helper: under first-component dominance, max-of-sums is the first sum. -/
theorem r7maxSum3_eq_fst_of_dom (gains : List (Rat × Rat × Rat))
    (h : ∀ p ∈ gains, p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1) :
    r7maxSum3 gains = (gains.map fun p => p.1).sum := by
  have hge1 : (gains.map fun p => p.2.1).sum ≤ (gains.map fun p => p.1).sum :=
    r7sum_le_of_pointwise _ _ gains (fun p hp => (h p hp).1)
  have hge2 : (gains.map fun p => p.2.2).sum ≤ (gains.map fun p => p.1).sum :=
    r7sum_le_of_pointwise _ _ gains (fun p hp => (h p hp).2)
  show r7max3 (gains.map fun p => p.1).sum (gains.map fun p => p.2.1).sum
      (gains.map fun p => p.2.2).sum = (gains.map fun p => p.1).sum
  show max (max (gains.map fun p => p.1).sum (gains.map fun p => p.2.1).sum)
      (gains.map fun p => p.2.2).sum = (gains.map fun p => p.1).sum
  grind
#print axioms r7maxSum3_eq_fst_of_dom

/-- R37l, CONFIRMATION/GENERALIZATION — THE BOUNDARY HOLDS FOR
    3 BASELINES (dominance direction): under pointwise
    first-component dominance, sum-of-maxes = max-of-sums.
    Blue's 2-baseline boundary generalizes; red could NOT
    break it in this direction. The converse (no dominance
    → strict gap) is shown for the cyclic witness below, not
    proved in general. -/
theorem red7_boundary_three_baselines (gains : List (Rat × Rat × Rat))
    (h : ∀ p ∈ gains, p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1) :
    r7sumMax3 gains = r7maxSum3 gains := by
  rw [r7sumMax3_eq_fst_of_dom gains h, r7maxSum3_eq_fst_of_dom gains h]
#print axioms red7_boundary_three_baselines

/-- R37m — THE CYCLIC 3-BASELINE WITNESS: no baseline
    dominates, sum-of-maxes (3) strictly exceeds
    max-of-sums (1). The boundary is exactly pointwise
    domination, in the representative non-dominated case. -/
theorem red7_sumMax3_witness :
    r7sumMax3 [(1, 0, 0), (0, 1, 0), (0, 0, 1)] = 3 ∧
    r7maxSum3 [(1, 0, 0), (0, 1, 0), (0, 0, 1)] = 1 := by
  constructor
  · simp only [r7sumMax3, r7max3, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Rat.add_zero]
    grind
  · simp only [r7maxSum3, r7max3, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Rat.add_zero]
    grind
#print axioms red7_sumMax3_witness

/-! ## §R37C — The engine fluctuation measurement's Lean interface (Task 3).

No Lean theorem stated by blue connects the engine's
`measure_held_out_repeated` output to `fl_*`. The engine
sets σ² := the MEASURED per-exam variance and computes
`flLuckBound` with it (`engine/held_out.py`,
`luck_bound = variance / (n * delta ** 2)`). But
`fl_mean_luck_bound` needs `hInd : (flMean e)² · flLen e
≤ σ²` — a premise about the realized MEAN, not about the
variance. The two theorems below show the engine's σ
choice makes `hInd` FAIL for exactly the flagship case
(the stable-high scorer), and its luck bound reads 0
there. The engine measures variance; the headline needs a
mean bound; the two do not compose. Fresh seeds and
disjoint seed ranges do not imply `hInd` (R36b, R36r) —
`hInd` is a numerical condition on the realized list,
checkable only from the numbers, and the engine does not
check it. -/

/-- R37n, FLAGSHIP (Task 3) — THE ENGINE'S σ MAKES hInd FAIL
    FOR THE STABLE-HIGH SCORER: for n ≥ 1 exams all scoring
    100, with σ² := the per-exam variance (0), the `hInd`
    premise `(flMean e)² · flLen e ≤ σ²` is false:
    100² · n > 0. The luck headline `fl_mean_luck_bound`
    never fires on the engine's own data for a constant
    high scorer — the very case ("stable + high") the
    fluctuation measurement exists to certify. `hInd` holds
    only when the mean is small relative to the variance,
    i.e. for noisy LOW scorers — backwards from the
    intended use. -/
theorem red7_engine_sigma_fails_hInd {n : Nat} (hn : 1 ≤ n) :
    ¬ ((r7flMean (List.replicate n 100)) ^ 2 * r7flLen (List.replicate n 100)
      ≤ r7flVar (List.replicate n 100)) := by
  have hmean : r7flMean (List.replicate n 100) = 100 :=
    r7flMean_replicate hn
  have hlen : r7flLen (List.replicate n 100) = (n : Rat) :=
    r7flLen_replicate 100 n
  have hvar : r7flVar (List.replicate n 100) = 0 := by
    show r7flSqDev (r7flMean (List.replicate n 100)) (List.replicate n 100) /
      r7flLen (List.replicate n 100) = 0
    rw [hmean, r7flSqDev_replicate_const, hlen]
    show (0 : Rat) * ((n : Rat))⁻¹ = 0
    exact Rat.zero_mul _
  intro h
  rw [hmean, hlen, hvar] at h
  have hnR : (1 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
  have hpos : (0 : Rat) < (100 : Rat) ^ 2 * (n : Rat) := by grind
  exact (Rat.not_le.mpr hpos) h
#print axioms red7_engine_sigma_fails_hInd

/-- R37o — THE ENGINE'S LUCK BOUND READS 0 FOR THE
    STABLE-HIGH SCORER: with σ = 0 (zero measured
    variance), `flLuckBound 0 n δ = 0` for every n and δ.
    The engine's `luck_bound` is 0 exactly when the model
    never varies — while its mean is 100 away from any
    latent level the headline does not know. A zero luck
    bound is a statement about variance, not about luck. -/
theorem red7_engine_luck_bound_zero_for_stable_high {n : Nat} (δ : Rat) :
    r7flLuckBound 0 n δ = 0 := by
  show (0 : Rat) ^ 2 / ((n : Rat) * δ ^ 2) = 0
  have h0 : (0 : Rat) ^ 2 = 0 := by grind
  rw [h0]
  show (0 : Rat) * (((n : Rat) * δ ^ 2))⁻¹ = 0
  exact Rat.zero_mul _
#print axioms red7_engine_luck_bound_zero_for_stable_high

end Red7
namespace Red8

/-! ## §R38A. The 3-baseline boundary, full iff (Round 8 task 4).

    STATUS AT WRITE TIME (2026-12-09 ~09:50 EET): Round 8 proof blue
    has NOT landed any new Lean statement (AuditConditional.lean still
    119 theorems, Bridge.lean still 126 — Round 7 state). The
    2-baseline iff `bg8_fix_boundary_iff` stands; the 3-baseline iff
    and the 3+-baseline family transport are OPEN (Round 7 gate
    refutation 5). This section does the red work that stands
    regardless of what blue lands: it PROVES the full 3-baseline iff
    in the Bridge's own list style, so the open gap is closed from
    the red side and any blue version can be checked against it —
    and it attacks the transport blue DID land
    (`bg8_fix_boundary_fam`: two baselines, five zeroed, plus
    unnecessary non-negativity premises).

    The model copies blue's pair model, extended to triples:
    `r8SumMax3` / `r8MaxSum3` on `List (Rat × Rat × Rat)`. -/

/-- Sum-of-maxes over per-task baseline triples. (Blue's `bg8SumMax`, triple form.) -/
def r8SumMax3 (gains : List (Rat × Rat × Rat)) : Rat :=
  (gains.map (fun p => max (max p.1 p.2.1) p.2.2)).sum

/-- Max-of-sums over per-task baseline triples. (Blue's `bg8MaxSum`, triple form.) -/
def r8MaxSum3 (gains : List (Rat × Rat × Rat)) : Rat :=
  max (gains.map (fun p => p.1)).sum
    (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum)

/-- Sum-of-maxes over per-task baseline pairs (blue's `bg8SumMax`, copied for §R38B). -/
def r8SumMax2 (gains : List (Rat × Rat)) : Rat :=
  (gains.map (fun p => max p.1 p.2)).sum

/-- A sum of non-negative rationals is non-negative. -/
theorem r8_sum_nonneg_of_mem_nonneg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) :
    0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    show (0 : Rat) ≤ x + xs.sum
    have hx : 0 ≤ x := h x (by simp)
    have hr : 0 ≤ xs.sum := ih (fun y hy => h y (by simp [hy]))
    grind
#print axioms r8_sum_nonneg_of_mem_nonneg

/-- A sum of non-negative rationals is 0 only if every term is 0. -/
theorem r8_sum_eq_zero_of_nonneg (l : List Rat) (hnn : ∀ x ∈ l, 0 ≤ x)
    (h0 : l.sum = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons x xs ih =>
    intro y hy
    have hx : 0 ≤ x := hnn x (by simp)
    have hr : 0 ≤ xs.sum := r8_sum_nonneg_of_mem_nonneg xs
      (fun z hz => hnn z (by simp [hz]))
    have hsum : x + xs.sum = 0 := h0
    have hx0 : x = 0 := by grind
    have hs0 : xs.sum = 0 := by rw [hx0] at hsum; grind
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx0
    · exact ih (fun z hz => hnn z (by simp [hz])) hs0 y hy'
#print axioms r8_sum_eq_zero_of_nonneg

/-- Sum-of-maxes minus the first sum is the sum of the positive parts. -/
theorem r8_sumMax3_sub_fst (gains : List (Rat × Rat × Rat)) :
    r8SumMax3 gains - (gains.map (fun p => p.1)).sum =
      (gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.1)).sum := by
  induction gains with
  | nil => simp only [r8SumMax3, List.map_nil, List.sum_nil]; grind
  | cons p gains ih =>
    show max (max p.1 p.2.1) p.2.2 + r8SumMax3 gains -
        (p.1 + (gains.map (fun q => q.1)).sum) =
      (max (max p.1 p.2.1) p.2.2 - p.1) +
        (gains.map (fun q => max (max q.1 q.2.1) q.2.2 - q.1)).sum
    grind
#print axioms r8_sumMax3_sub_fst

/-- Sum-of-maxes minus the second sum is the sum of the positive parts. -/
theorem r8_sumMax3_sub_snd (gains : List (Rat × Rat × Rat)) :
    r8SumMax3 gains - (gains.map (fun p => p.2.1)).sum =
      (gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.2.1)).sum := by
  induction gains with
  | nil => simp only [r8SumMax3, List.map_nil, List.sum_nil]; grind
  | cons p gains ih =>
    show max (max p.1 p.2.1) p.2.2 + r8SumMax3 gains -
        (p.2.1 + (gains.map (fun q => q.2.1)).sum) =
      (max (max p.1 p.2.1) p.2.2 - p.2.1) +
        (gains.map (fun q => max (max q.1 q.2.1) q.2.2 - q.2.1)).sum
    grind
#print axioms r8_sumMax3_sub_snd

/-- Sum-of-maxes minus the third sum is the sum of the positive parts. -/
theorem r8_sumMax3_sub_thd (gains : List (Rat × Rat × Rat)) :
    r8SumMax3 gains - (gains.map (fun p => p.2.2)).sum =
      (gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.2.2)).sum := by
  induction gains with
  | nil => simp only [r8SumMax3, List.map_nil, List.sum_nil]; grind
  | cons p gains ih =>
    show max (max p.1 p.2.1) p.2.2 + r8SumMax3 gains -
        (p.2.2 + (gains.map (fun q => q.2.2)).sum) =
      (max (max p.1 p.2.1) p.2.2 - p.2.2) +
        (gains.map (fun q => max (max q.1 q.2.1) q.2.2 - q.2.2)).sum
    grind
#print axioms r8_sumMax3_sub_thd

/-- Reverse, first baseline: sum-of-maxes = first sum forces the other two
    baselines to be dominated pointwise. -/
theorem r8_sumMax3_eq_fstSum_of (gains : List (Rat × Rat × Rat))
    (h : r8SumMax3 gains = (gains.map (fun p => p.1)).sum) :
    ∀ p ∈ gains, p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1 := by
  have hdiff : (gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.1)).sum = 0 := by
    have h2 := r8_sumMax3_sub_fst gains
    rw [h] at h2
    grind
  have hnn : ∀ x ∈ gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.1), 0 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    grind
  have hall := r8_sum_eq_zero_of_nonneg _ hnn hdiff
  intro p hp
  have h0 := hall (max (max p.1 p.2.1) p.2.2 - p.1)
    (List.mem_map.mpr ⟨p, hp, rfl⟩)
  grind
#print axioms r8_sumMax3_eq_fstSum_of

/-- Reverse, second baseline. -/
theorem r8_sumMax3_eq_sndSum_of (gains : List (Rat × Rat × Rat))
    (h : r8SumMax3 gains = (gains.map (fun p => p.2.1)).sum) :
    ∀ p ∈ gains, p.1 ≤ p.2.1 ∧ p.2.2 ≤ p.2.1 := by
  have hdiff : (gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.2.1)).sum = 0 := by
    have h2 := r8_sumMax3_sub_snd gains
    rw [h] at h2
    grind
  have hnn : ∀ x ∈ gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.2.1), 0 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    grind
  have hall := r8_sum_eq_zero_of_nonneg _ hnn hdiff
  intro p hp
  have h0 := hall (max (max p.1 p.2.1) p.2.2 - p.2.1)
    (List.mem_map.mpr ⟨p, hp, rfl⟩)
  grind
#print axioms r8_sumMax3_eq_sndSum_of

/-- Reverse, third baseline. -/
theorem r8_sumMax3_eq_thdSum_of (gains : List (Rat × Rat × Rat))
    (h : r8SumMax3 gains = (gains.map (fun p => p.2.2)).sum) :
    ∀ p ∈ gains, p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2 := by
  have hdiff : (gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.2.2)).sum = 0 := by
    have h2 := r8_sumMax3_sub_thd gains
    rw [h] at h2
    grind
  have hnn : ∀ x ∈ gains.map (fun p => max (max p.1 p.2.1) p.2.2 - p.2.2), 0 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    grind
  have hall := r8_sum_eq_zero_of_nonneg _ hnn hdiff
  intro p hp
  have h0 := hall (max (max p.1 p.2.1) p.2.2 - p.2.2)
    (List.mem_map.mpr ⟨p, hp, rfl⟩)
  grind
#print axioms r8_sumMax3_eq_thdSum_of

/-- Pointwise domination lifts to mapped sums. -/
theorem r8_map_sum_le_of_pointwise (gains : List (Rat × Rat × Rat))
    (f g : (Rat × Rat × Rat) → Rat)
    (h : ∀ p ∈ gains, f p ≤ g p) :
    (gains.map f).sum ≤ (gains.map g).sum := by
  induction gains with
  | nil => simp
  | cons p gains ih =>
    show f p + (gains.map f).sum ≤ g p + (gains.map g).sum
    have hp : f p ≤ g p := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    grind
#print axioms r8_map_sum_le_of_pointwise

/-- Forward, first baseline: pointwise domination makes sum-of-maxes equal the
    first sum. -/
theorem r8_sumMax3_eq_fst_of_dom (gains : List (Rat × Rat × Rat))
    (h : ∀ p ∈ gains, p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1) :
    r8SumMax3 gains = (gains.map (fun p => p.1)).sum := by
  induction gains with
  | nil => rfl
  | cons p gains ih =>
    show max (max p.1 p.2.1) p.2.2 + r8SumMax3 gains =
      p.1 + (gains.map (fun q => q.1)).sum
    rw [ih (fun q hq => h q (by simp [hq]))]
    have hp : max (max p.1 p.2.1) p.2.2 = p.1 := by grind [h p (by simp)]
    rw [hp]
#print axioms r8_sumMax3_eq_fst_of_dom

/-- Forward, second baseline. -/
theorem r8_sumMax3_eq_snd_of_dom (gains : List (Rat × Rat × Rat))
    (h : ∀ p ∈ gains, p.1 ≤ p.2.1 ∧ p.2.2 ≤ p.2.1) :
    r8SumMax3 gains = (gains.map (fun p => p.2.1)).sum := by
  induction gains with
  | nil => rfl
  | cons p gains ih =>
    show max (max p.1 p.2.1) p.2.2 + r8SumMax3 gains =
      p.2.1 + (gains.map (fun q => q.2.1)).sum
    rw [ih (fun q hq => h q (by simp [hq]))]
    have hp : max (max p.1 p.2.1) p.2.2 = p.2.1 := by grind [h p (by simp)]
    rw [hp]
#print axioms r8_sumMax3_eq_snd_of_dom

/-- Forward, third baseline. -/
theorem r8_sumMax3_eq_thd_of_dom (gains : List (Rat × Rat × Rat))
    (h : ∀ p ∈ gains, p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2) :
    r8SumMax3 gains = (gains.map (fun p => p.2.2)).sum := by
  induction gains with
  | nil => rfl
  | cons p gains ih =>
    show max (max p.1 p.2.1) p.2.2 + r8SumMax3 gains =
      p.2.2 + (gains.map (fun q => q.2.2)).sum
    rw [ih (fun q hq => h q (by simp [hq]))]
    have hp : max (max p.1 p.2.1) p.2.2 = p.2.2 := by grind [h p (by simp)]
    rw [hp]
#print axioms r8_sumMax3_eq_thd_of_dom

/-- Max-of-sums never exceeds sum-of-maxes (three baselines). -/
theorem r8_maxSum3_le_sumMax3 (gains : List (Rat × Rat × Rat)) :
    r8MaxSum3 gains ≤ r8SumMax3 gains := by
  have h1 : (gains.map (fun p => p.1)).sum ≤ r8SumMax3 gains :=
    r8_map_sum_le_of_pointwise gains _ _
      (fun p _ => by grind)
  have h2 : (gains.map (fun p => p.2.1)).sum ≤ r8SumMax3 gains :=
    r8_map_sum_le_of_pointwise gains _ _
      (fun p _ => by grind)
  have h3 : (gains.map (fun p => p.2.2)).sum ≤ r8SumMax3 gains :=
    r8_map_sum_le_of_pointwise gains _ _
      (fun p _ => by grind)
  show max (gains.map (fun p => p.1)).sum
      (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum) ≤
    r8SumMax3 gains
  grind
#print axioms r8_maxSum3_le_sumMax3

/-- R38a, THE 3-BASELINE BOUNDARY, FULL IFF: sum-of-maxes equals
    max-of-sums if and only if ONE baseline dominates pointwise.
    No non-negativity hypothesis is needed (the positive parts
    are non-negative by construction — the same reason blue's
    2-baseline `bg8_fix_boundary_iff` needs none). This closes
    the Round 7 gate's open item 5 for three baselines, from
    the red side. -/
theorem r8_fix_boundary_iff_3 (gains : List (Rat × Rat × Rat)) :
    r8SumMax3 gains = r8MaxSum3 gains ↔
      (∀ p ∈ gains, p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1) ∨
      (∀ p ∈ gains, p.1 ≤ p.2.1 ∧ p.2.2 ≤ p.2.1) ∨
      (∀ p ∈ gains, p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2) := by
  constructor
  · intro h
    have hmax : r8MaxSum3 gains =
        max (gains.map (fun p => p.1)).sum
          (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum) := rfl
    rw [hmax] at h
    by_cases h1 : (gains.map (fun p => p.2.1)).sum ≤ (gains.map (fun p => p.1)).sum ∧
        (gains.map (fun p => p.2.2)).sum ≤ (gains.map (fun p => p.1)).sum
    · left
      have hm : max (gains.map (fun p => p.1)).sum
          (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum) =
        (gains.map (fun p => p.1)).sum := by grind
      rw [hm] at h
      exact r8_sumMax3_eq_fstSum_of gains h
    · by_cases h2 : (gains.map (fun p => p.1)).sum ≤ (gains.map (fun p => p.2.1)).sum ∧
          (gains.map (fun p => p.2.2)).sum ≤ (gains.map (fun p => p.2.1)).sum
      · right; left
        have hm : max (gains.map (fun p => p.1)).sum
            (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum) =
          (gains.map (fun p => p.2.1)).sum := by grind
        rw [hm] at h
        exact r8_sumMax3_eq_sndSum_of gains h
      · by_cases h3 : (gains.map (fun p => p.1)).sum ≤ (gains.map (fun p => p.2.2)).sum ∧
            (gains.map (fun p => p.2.1)).sum ≤ (gains.map (fun p => p.2.2)).sum
        · right; right
          have hm : max (gains.map (fun p => p.1)).sum
              (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum) =
            (gains.map (fun p => p.2.2)).sum := by grind
          rw [hm] at h
          exact r8_sumMax3_eq_thdSum_of gains h
        · exfalso
          grind
  · intro h
    rcases h with h | h | h
    · rw [r8_sumMax3_eq_fst_of_dom gains h]
      show (gains.map (fun p => p.1)).sum =
        max (gains.map (fun p => p.1)).sum
          (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum)
      have h2 := r8_map_sum_le_of_pointwise gains (fun p => p.2.1) (fun p => p.1)
        (fun p hp => (h p hp).1)
      have h3 := r8_map_sum_le_of_pointwise gains (fun p => p.2.2) (fun p => p.1)
        (fun p hp => (h p hp).2)
      grind
    · rw [r8_sumMax3_eq_snd_of_dom gains h]
      show (gains.map (fun p => p.2.1)).sum =
        max (gains.map (fun p => p.1)).sum
          (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum)
      have h2 := r8_map_sum_le_of_pointwise gains (fun p => p.1) (fun p => p.2.1)
        (fun p hp => (h p hp).1)
      have h3 := r8_map_sum_le_of_pointwise gains (fun p => p.2.2) (fun p => p.2.1)
        (fun p hp => (h p hp).2)
      grind
    · rw [r8_sumMax3_eq_thd_of_dom gains h]
      show (gains.map (fun p => p.2.2)).sum =
        max (gains.map (fun p => p.1)).sum
          (max (gains.map (fun p => p.2.1)).sum (gains.map (fun p => p.2.2)).sum)
      have h2 := r8_map_sum_le_of_pointwise gains (fun p => p.1) (fun p => p.2.2)
        (fun p hp => (h p hp).1)
      have h3 := r8_map_sum_le_of_pointwise gains (fun p => p.2.1) (fun p => p.2.2)
        (fun p hp => (h p hp).2)
      grind
#print axioms r8_fix_boundary_iff_3

/-- R38a', THE CYCLIC WITNESS (strict gap, three baselines):
    each baseline wins one task, so each totals 1 while the
    credited sum-of-maxes is 3. The gap is 2, not 1 — the
    frankenstein grows with the number of baselines. -/
theorem r8_sumMax3_cyclic_gap :
    r8SumMax3 [(1, 0, 0), (0, 1, 0), (0, 0, 1)] = 3 ∧
    r8MaxSum3 [(1, 0, 0), (0, 1, 0), (0, 0, 1)] = 1 := by
  constructor
  · show max (max (1 : Rat) 0) 0 +
        (max (max (0 : Rat) 1) 0 +
          (max (max (0 : Rat) 0) 1 + 0)) = 3
    grind
  · show max ((1 : Rat) + (0 + (0 + 0)))
        (max ((0 : Rat) + (1 + (0 + 0))) ((0 : Rat) + (0 + (1 + 0)))) = 1
    grind
#print axioms r8_sumMax3_cyclic_gap

/-- R38a'', FRANKENSTEIN FOR THREE: no single baseline totals
    what the audit credits. -/
theorem r8_sumMax3_frankenstein :
    ((([(1, 0, 0), (0, 1, 0), (0, 0, 1)] : List (Rat × Rat × Rat)).map
      (fun p => p.1)).sum = 1) ∧
    ((([(1, 0, 0), (0, 1, 0), (0, 0, 1)] : List (Rat × Rat × Rat)).map
      (fun p => p.2.1)).sum = 1) ∧
    ((([(1, 0, 0), (0, 1, 0), (0, 0, 1)] : List (Rat × Rat × Rat)).map
      (fun p => p.2.2)).sum = 1) ∧
    r8SumMax3 [(1, 0, 0), (0, 1, 0), (0, 0, 1)] = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (1 : Rat) + (0 + (0 + 0)) = 1
    grind
  · show (0 : Rat) + (1 + (0 + 0)) = 1
    grind
  · show (0 : Rat) + (0 + (1 + 0)) = 1
    grind
  · exact (r8_sumMax3_cyclic_gap).1
#print axioms r8_sumMax3_frankenstein

/-! ## §R38B. The 3-baseline family transport + attacks on blue's
    2-baseline transport (`bg8_fix_boundary_fam`).

    Blue's landed transport covers TWO baselines with the other
    FIVE zeroed, and carries non-negativity premises hG/hL that
    the pair iff does not need. Two attacks, both Lean theorems:

    (1) The 3-baseline transport EXISTS and needs NO non-negativity
    premise — `r8_fix_boundary_fam3`. Blue's transport is
    incomplete (2 of 9 baselines) and over-premised.
    (2) Zeroing baselines CHANGES the gain — `r8_third_baseline_matters`:
    a task where only the third baseline scores gives sum-of-maxes 1
    in the triple model and 0 in the pair model. Blue's
    `bg8_fix_boundary_fam` therefore does not describe the engine's
    9-baseline family gain; it describes a 2-baseline projection of
    it. Any blue Round 8 transport that still zeroes baselines has
    the same hole; the transport must be stated for all baselines
    the engine actually sums. -/

/-- Family gain over three baselines, fam-indexed (cf. blue's `bg8FamGainFam`). -/
def r8FamGain3 (gspec lspec mspec : Nat → Rat) (fam : List Nat) : Rat :=
  r8SumMax3 (fam.map (fun i => (gspec i, lspec i, mspec i)))

/-- Family max-of-sums over three baselines, fam-indexed. -/
def r8FamMaxSum3 (gspec lspec mspec : Nat → Rat) (fam : List Nat) : Rat :=
  r8MaxSum3 (fam.map (fun i => (gspec i, lspec i, mspec i)))

/-- R38b, THE 3-BASELINE FAMILY TRANSPORT: the boundary iff
    transported into a fam-indexed family gain, with NO
    non-negativity premise — blue's `bg8_fix_boundary_fam`
    assumes hG/hL, but the pair iff needs none, and neither
    does this transport. -/
theorem r8_fix_boundary_fam3 (gspec lspec mspec : Nat → Rat) (fam : List Nat) :
    r8FamGain3 gspec lspec mspec fam = r8FamMaxSum3 gspec lspec mspec fam ↔
      (∀ i ∈ fam, lspec i ≤ gspec i ∧ mspec i ≤ gspec i) ∨
      (∀ i ∈ fam, gspec i ≤ lspec i ∧ mspec i ≤ lspec i) ∨
      (∀ i ∈ fam, gspec i ≤ mspec i ∧ lspec i ≤ mspec i) := by
  show r8SumMax3 (fam.map (fun i => (gspec i, lspec i, mspec i))) =
      r8MaxSum3 (fam.map (fun i => (gspec i, lspec i, mspec i))) ↔
    (∀ i ∈ fam, lspec i ≤ gspec i ∧ mspec i ≤ gspec i) ∨
    (∀ i ∈ fam, gspec i ≤ lspec i ∧ mspec i ≤ lspec i) ∨
    (∀ i ∈ fam, gspec i ≤ mspec i ∧ lspec i ≤ mspec i)
  rw [r8_fix_boundary_iff_3]
  constructor
  · intro h
    rcases h with h | h | h
    · left
      intro i hi
      exact h (gspec i, lspec i, mspec i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩)
    · right; left
      intro i hi
      exact h (gspec i, lspec i, mspec i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩)
    · right; right
      intro i hi
      exact h (gspec i, lspec i, mspec i)
        (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro h
    rcases h with h | h | h
    · left
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact h i hi
    · right; left
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact h i hi
    · right; right
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact h i hi
#print axioms r8_fix_boundary_fam3

/-- R38b', ZEROING A BASELINE CHANGES THE GAIN: on the single
    task where only the third baseline scores, the triple
    sum-of-maxes is 1 while the pair sum-of-maxes (third
    baseline zeroed, as in blue's `bg8_fix_boundary_fam`) is
    0. The 2-baseline transport does not describe the
    9-baseline engine gain. -/
theorem r8_third_baseline_matters :
    r8SumMax3 [(0, 0, 1)] = 1 ∧ r8SumMax2 [(0, 0)] = 0 := by
  constructor
  · show max (max (0 : Rat) 0) 1 + 0 = 1
    grind
  · show max (0 : Rat) 0 + 0 = 0
    grind
#print axioms r8_third_baseline_matters

/-- R38b'', THE TRANSPORT'S SCOPE IS THE WHOLE FAMILY: the
    3-baseline transport above is stated for an ARBITRARY
    family list, with no length or non-negativity premise —
    the same form blue's §R32 generalisation has for the
    keystone. A transport that only covers the 9-bundle, or
    only 2 baselines, is strictly narrower. -/
theorem r8_fam3_transport_arbitrary_family (gspec lspec mspec : Nat → Rat)
    (fam : List Nat) :
    r8FamGain3 gspec lspec mspec fam = r8FamMaxSum3 gspec lspec mspec fam ↔
      (∀ i ∈ fam, lspec i ≤ gspec i ∧ mspec i ≤ gspec i) ∨
      (∀ i ∈ fam, gspec i ≤ lspec i ∧ mspec i ≤ lspec i) ∨
      (∀ i ∈ fam, gspec i ≤ mspec i ∧ lspec i ≤ mspec i) :=
  r8_fix_boundary_fam3 gspec lspec mspec fam
#print axioms r8_fam3_transport_arbitrary_family

/-! ## §R39. The fluctuation interface, attacked from BOTH sides
    (Round 8 task 3).

    STATUS AT WRITE TIME: no Lean interface theorem connects the
    engine's repeated-exam output to `fl_mean_luck_bound`
    (Round 7 gate refutation 4; engine blue Round 8 restated the
    measurement as VARIANCE, not luck — `engine/held_out.py`,
    "MEANING RESTATED (Round 8 -- red R37n/R37o)"). Proof blue
    has not landed an interface theorem or an impossibility
    proof. This section does both sides in Lean:

    (A) THE IMPOSSIBILITY SIDE — the engine's own σ (measured
    variance) cannot discharge `hInd` for the scorers that
    matter, and no engine output pins L:
      * `r8_hInd_engine_sigma_fails_const`: for every n ≥ 1,
        the constant-100 scorer has `hInd` FALSE with σ² :=
        measured variance (R37n, generalised to every n).
      * `r8_same_output_any_L`: fixed engine output (mean,
        variance) is compatible with ANY latent error.
      * `r8_interface_bounds_zero_not_L`: even when the
        interface fires, its conclusion is compatible with
        error 100 against L (R36a in interface form).
    (B) THE POSITIVE SIDE — the interface that DOES exist:
      * `r8_interface_conditional`: IF the checkable condition
        C(e) := (flMean e)²·len ≤ flVar e holds AND
        flVar e / δ² < len, THEN (flMean e)² < δ². This is
        `fl_mean_luck_bound` with σ² := measured variance —
        the exact plug the engine output supplies.
      * `r8_hInd_engine_sigma_holds_mixed`: C is NOT vacuous —
        it holds for [1,-1,1]. So the interface is real but
        its premise is a SHAPE condition (spread dominates the
        mean), which fails exactly for stable high scorers.
    The net verdict: the interface exists conditionally, and
    its condition is what the engine cannot guarantee — the
    measurement stays variance, not luck, until C is checked
    per run and hH is supplied. -/

/-- Rat-valued length of a list. (Blue: `flLen`.) -/
def r8flLen : List Rat → Rat
  | [] => 0
  | _ :: xs => 1 + r8flLen xs

/-- Sum of a list. (Blue: `flSum`.) -/
def r8flSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + r8flSum xs

/-- Sum of squared deviations from a fixed centre m. (Blue: `flSqDev`.) -/
def r8flSqDev (m : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - m) ^ 2 + r8flSqDev m xs

/-- Sample mean. (Blue: `flMean`.) -/
def r8flMean (xs : List Rat) : Rat := r8flSum xs / r8flLen xs

/-- Population variance. (Blue: `flVar`.) -/
def r8flVar (xs : List Rat) : Rat := r8flSqDev (r8flMean xs) xs / r8flLen xs

/-- The Chebyshev bound as a function of (σ, n, δ). (Blue: `flLuckBound`.) -/
def r8flLuckBound (σ : Rat) (n : Nat) (δ : Rat) : Rat :=
  σ ^ 2 / ((n : Rat) * δ ^ 2)

/-- A square is the product with itself. -/
theorem r8fl_sq_eq (a : Rat) : a ^ 2 = a * a :=
  Red1.r6_sq_eq a
#print axioms r8fl_sq_eq

/-- Zero squared is zero. -/
theorem r8fl_zero_sq : (0 : Rat) ^ 2 = 0 :=
  Red1.r6_zero_sq
#print axioms r8fl_zero_sq

/-- Length is non-negative. -/
theorem r8fl_len_nonneg : ∀ xs : List Rat, 0 ≤ r8flLen xs
  | [] => Rat.le_refl
  | _ :: xs => by
    show (0 : Rat) ≤ 1 + r8flLen xs
    exact Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) (r8fl_len_nonneg xs)
#print axioms r8fl_len_nonneg

/-- Division is monotone in the numerator. -/
theorem r8fl_div_le_div_right {a b c : Rat} (hc : 0 < c) (h : a ≤ b) :
    a / c ≤ b / c :=
  Red1.r6_div_le_div_right hc h
#print axioms r8fl_div_le_div_right

/-- From a product bound to a division bound. -/
theorem r8fl_le_div_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) :
    a ≤ b / c :=
  Red7.r7fl_le_div_of_mul_le hc h
#print axioms r8fl_le_div_of_mul_le

/-- The length of a replicate list. -/
theorem r8flLen_replicate (c : Rat) (n : Nat) :
    r8flLen (List.replicate n c) = (n : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    show 1 + r8flLen (List.replicate n c) = ((n + 1 : Nat) : Rat)
    rw [ih]
    have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by push_cast; rfl
    rw [hcast]
    grind
#print axioms r8flLen_replicate

/-- The sum of a replicate list. -/
theorem r8flSum_replicate (c : Rat) (n : Nat) :
    r8flSum (List.replicate n c) = (n : Rat) * c := by
  induction n with
  | zero => simp [r8flSum]
  | succ n ih =>
    rw [List.replicate_succ]
    show c + r8flSum (List.replicate n c) = ((n + 1 : Nat) : Rat) * c
    rw [ih]
    have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by push_cast; rfl
    rw [hcast, Rat.add_mul, Rat.one_mul, Rat.add_comm]
#print axioms r8flSum_replicate

/-- Squared deviations of a constant list from its own value are 0. -/
theorem r8flSqDev_replicate_const (c : Rat) (n : Nat) :
    r8flSqDev c (List.replicate n c) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    show (c - c) ^ 2 + r8flSqDev c (List.replicate n c) = 0
    rw [ih, Rat.sub_self, r8fl_zero_sq]
    grind
#print axioms r8flSqDev_replicate_const

/-- The mean of a non-empty constant list is the constant. -/
theorem r8flMean_replicate_const (c : Rat) {n : Nat} (hn : 1 ≤ n) :
    r8flMean (List.replicate n c) = c := by
  have hn0 : 0 < n := by omega
  have hne : (n : Rat) ≠ 0 := by
    have hpos : (0 : Rat) < (n : Rat) := by exact_mod_cast hn0
    exact (Rat.ne_of_lt hpos).symm
  show r8flSum (List.replicate n c) / r8flLen (List.replicate n c) = c
  rw [r8flSum_replicate, r8flLen_replicate]
  show (n : Rat) * c / (n : Rat) = c
  rw [Rat.mul_comm (n : Rat) c, Rat.mul_div_cancel hne]
#print axioms r8flMean_replicate_const

/-- The variance of a non-empty constant list is 0. -/
theorem r8flVar_replicate_const (c : Rat) {n : Nat} (hn : 1 ≤ n) :
    r8flVar (List.replicate n c) = 0 := by
  show r8flSqDev (r8flMean (List.replicate n c)) (List.replicate n c) /
      r8flLen (List.replicate n c) = 0
  rw [r8flMean_replicate_const c hn, r8flSqDev_replicate_const]
  show (0 : Rat) * (r8flLen (List.replicate n c))⁻¹ = 0
  exact Rat.zero_mul _
#print axioms r8flVar_replicate_const

/-- R39a, IMPOSSIBILITY SIDE (R37n, every n): for a constant-100
    scorer, `hInd` with σ² := the MEASURED variance (0) is
    FALSE for every n ≥ 1. The engine's own σ never discharges
    the headline for a stable high scorer. -/
theorem r8_hInd_engine_sigma_fails_const {n : Nat} (hn : 1 ≤ n) :
    ¬ ((r8flMean (List.replicate n (100 : Rat))) ^ 2 *
        r8flLen (List.replicate n (100 : Rat)) ≤
      r8flVar (List.replicate n (100 : Rat))) := by
  rw [r8flMean_replicate_const 100 hn, r8flLen_replicate,
    r8flVar_replicate_const 100 hn]
  intro h
  have hpos : (0 : Rat) < (100 : Rat) ^ 2 * (n : Rat) := by
    apply Rat.mul_pos _ _
    · decide
    · exact_mod_cast (by omega : 0 < n)
  exact absurd h (Rat.not_le.mpr hpos)
#print axioms r8_hInd_engine_sigma_fails_const

/-- R39b, THE INTERFACE PREMISE IS NOT VACUOUS: C holds for
    [1,-1,1] (mean 1/3, variance 8/9, mean²·3 = 1/3 ≤ 8/9).
    The condition is a SHAPE condition — spread dominating the
    mean — not a luck condition. -/
theorem r8_hInd_engine_sigma_holds_mixed :
    (r8flMean [(1 : Rat), -1, 1]) ^ 2 * r8flLen [(1 : Rat), -1, 1] ≤
      r8flVar [(1 : Rat), -1, 1] := by
  have hmean : r8flMean [(1 : Rat), -1, 1] = 1 / 3 := by
    show (1 + (-1 + (1 + 0)) : Rat) / (1 + (1 + (1 + 0))) = 1 / 3
    grind
  have hvar : r8flVar [(1 : Rat), -1, 1] = 8 / 9 := by
    show r8flSqDev (r8flMean [(1 : Rat), -1, 1]) [(1 : Rat), -1, 1] /
        r8flLen [(1 : Rat), -1, 1] = 8 / 9
    rw [hmean]
    show ((1 - 1 / 3 : Rat) ^ 2 + ((-1 - 1 / 3) ^ 2 + ((1 - 1 / 3) ^ 2 + 0))) /
        (1 + (1 + (1 + 0))) = 8 / 9
    grind
  have hlen : r8flLen [(1 : Rat), -1, 1] = 3 := by
    show (1 : Rat) + (1 + (1 + 0)) = 3
    grind
  rw [hmean, hvar, hlen]
  grind
#print axioms r8_hInd_engine_sigma_holds_mixed

/-- R39c, THE POSITIVE INTERFACE (proved, not asserted): with
    σ² := the MEASURED variance, the headline
    `fl_mean_luck_bound` fires exactly when the checkable
    condition C(e) holds and the variance-scaled count is
    below n. This is the interface theorem the engine output
    plugs into — its premise C is checkable from the recorded
    per-exam totals, and it fails exactly for the stable
    scorers of R39a. -/
theorem r8_interface_conditional {e : List Rat} {δ : Rat} (hδ : 0 < δ)
    (hC : (r8flMean e) ^ 2 * r8flLen e ≤ r8flVar e)
    (hn : r8flVar e / δ ^ 2 < r8flLen e) :
    (r8flMean e) ^ 2 < δ ^ 2 := by
  by_cases hlt : (r8flMean e) ^ 2 < δ ^ 2
  · exact hlt
  · exfalso
    have hδ2 : (0 : Rat) < δ ^ 2 := by
      simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
      exact Rat.mul_pos hδ hδ
    have hge : δ ^ 2 ≤ (r8flMean e) ^ 2 := by grind
    have hmul : δ ^ 2 * r8flLen e ≤ r8flVar e :=
      Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right hge (r8fl_len_nonneg e)) hC
    have hle : r8flLen e ≤ r8flVar e / δ ^ 2 := by
      apply r8fl_le_div_of_mul_le hδ2
      rwa [Rat.mul_comm] at hmul
    exact absurd hle (Rat.not_le.mpr hn)
#print axioms r8_interface_conditional

/-- R39d, THE INTERFACE BOUNDS ZERO, NOT L (R36a in interface
    form): there is a list e and a latent level L such that
    the interface's premises AND conclusion all hold, while
    the measured mean sits exactly 100 away from L. The
    interface, even when it fires, says nothing about L
    without hH. -/
theorem r8_interface_bounds_zero_not_L :
    ∃ e : List Rat, ∃ L : Rat,
      (r8flMean e) ^ 2 * r8flLen e ≤ r8flVar e ∧
      r8flVar e / (1 : Rat) ^ 2 < r8flLen e ∧
      (r8flMean e) ^ 2 < (1 : Rat) ^ 2 ∧
      r8flMean e - L = -100 := by
  have hmean : r8flMean [(0 : Rat), 0] = 0 := by
    show (0 + (0 + 0) : Rat) / (1 + (1 + 0)) = 0
    grind
  have hvar : r8flVar [(0 : Rat), 0] = 0 := by
    show r8flSqDev (r8flMean [(0 : Rat), 0]) [(0 : Rat), 0] /
        r8flLen [(0 : Rat), 0] = 0
    rw [hmean]
    show ((0 - 0 : Rat) ^ 2 + ((0 - 0) ^ 2 + 0)) / (1 + (1 + 0)) = 0
    grind
  have hlen : r8flLen [(0 : Rat), 0] = 2 := by
    show (1 : Rat) + (1 + 0) = 2
    grind
  refine ⟨[(0 : Rat), 0], 100, ?_, ?_, ?_, ?_⟩
  · rw [hmean, hvar, hlen, r8fl_zero_sq]
    grind
  · rw [hvar, hlen]
    show (0 : Rat) * ((1 : Rat) ^ 2)⁻¹ < 2
    rw [Rat.zero_mul]
    grind
  · rw [hmean]
    show (0 : Rat) ^ 2 < (1 : Rat) ^ 2
    grind
  · rw [hmean]
    show (0 : Rat) - 100 = -100
    grind
#print axioms r8_interface_bounds_zero_not_L

/-- R39e, SAME OUTPUT, ANY LATENT ERROR: fixed per-exam totals
    are compatible with ANY latent error K — the engine output
    (mean, variance) does not determine L, at any n. -/
theorem r8_same_output_any_L (e : List Rat) (K : Rat) :
    ∃ L : Rat, r8flMean e - L = K :=
  ⟨r8flMean e - K, by grind⟩
#print axioms r8_same_output_any_L

/-- R39f, THE ENGINE'S FORMULA IS THE LEAN FORMULA: the
    engine's `luck_bound` (σ²/(n·δ²), σ² := measured variance)
    is definitionally `flLuckBound`. The identity is trivial;
    the content is all in the premises R39a–R39e. -/
theorem r8_engine_luck_bound_identity (σ : Rat) (n : Nat) (δ : Rat) :
    r8flLuckBound σ n δ = σ ^ 2 / ((n : Rat) * δ ^ 2) := rfl
#print axioms r8_engine_luck_bound_identity

/-! ## §R40. Pre-attacks on the Round 8 replacements (R37d, R36j).

    STATUS AT WRITE TIME: proof blue has NOT landed the R37d
    replacement theorem or the R36j restatement. These theorems
    pin what the replacements MUST be, so a landed version can
    be checked mechanically:

    (1) R37d: the replacement MUST be the R37c form
    (`r8_r37c_replay`: passer 10 vs failer 90, conclusion
    REVERSED without equal issued totals). Any replacement that
    reuses blue's old 900/0 witness still does not show
    load-bearing (`r8_old_witness_no_reversal`, R37d replayed):
    the old witness satisfies the ranking conclusion, so it
    cannot demonstrate the premise is necessary.
    (2) R36j: the restatement must say the complexity condition
    buys ATOMIC-rule novelty only. `r8_combo_scores_novel_combination`
    replays R36j; `r8_complex_does_not_stop_schema` proves the
    NEW scope limit the restatement must also carry: a
    schema-memorizer scores a full COMPLEX family (every task
    carries a rule outside MR) — complexity does not touch the
    schema channel. `r8_complexity_premise_load_bearing` proves
    the premise is necessary for the combo collapse (if a task
    has all rules stored, the combo memorizer scores 1 on it). -/

/-- A rule: kind + param. (Round 5 §11 model, replayed verbatim.) -/
structure R6Rule where
  kind : Nat
  param : Nat

/-- A task: rules + ideal drawing. (Round 5 §11 model, replayed verbatim.) -/
structure R6Task where
  rules : List R6Rule
  ideal : List Nat

/-- A task's SCHEMA: its rule kinds in canonical order. -/
def r6Schema (t : R6Task) : List Nat := t.rules.map R6Rule.kind

/-- Family score. -/
def r6FamScore (σ : R6Task → Rat) (fam : List R6Task) : Rat := (fam.map σ).sum

/-- Measured shortcut advantage. -/
def r6MeasuredSpec (σ : R6Task → Rat) (F Hf : List R6Task) : Rat :=
  r6FamScore σ F - r6FamScore σ Hf

/-- Measured latent level: the held-out total. -/
def r6MeasuredL (σ : R6Task → Rat) (Hf : List R6Task) : Rat :=
  r6FamScore σ Hf

/-- The checkable premise X, as a Bool. -/
def r6CheckX (σ : R6Task → Rat) (F Hf : List R6Task) (g : Rat) : Bool :=
  decide (0 ≤ r6MeasuredSpec σ F Hf ∧ r6MeasuredSpec σ F Hf ≤ g)

/-- Helper: the family score of a singleton family is the single score. -/
theorem r8famScore_singleton (σ : R6Task → Rat) (t : R6Task) :
    r6FamScore σ [t] = σ t := by
  show (List.map σ [t]).sum = σ t
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
#print axioms r8famScore_singleton

/-- R40a, THE REPLACEMENT FORM (R37c replayed in Red8): passer
    (σ₁ ≡ 10, passes X at g = 0) has measured L 10 while the
    upper-bound failer (σ₂, measured spec 10 > 0) has measured
    L 90 — the ranking is REVERSED without equal issued totals.
    This is the witness blue's R37d replacement must use; any
    replacement whose witness does not reverse the conclusion
    does not demonstrate load-bearing. -/
theorem r8_r37c_replay :
    ∃ σ₁ σ₂ : R6Task → Rat, ∃ F Hf : List R6Task,
      r6CheckX σ₁ F Hf 0 = true ∧ 0 < r6MeasuredSpec σ₂ F Hf ∧
      r6MeasuredL σ₁ Hf < r6MeasuredL σ₂ Hf := by
  refine ⟨fun _ => (10 : Rat),
    fun t => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · have hspec : r6MeasuredSpec (fun _ : R6Task => (10 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show r6FamScore (fun _ : R6Task => (10 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore (fun _ : R6Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [r8famScore_singleton, r8famScore_singleton]
      grind
    show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (10 : Rat)) _ _ ∧
      r6MeasuredSpec (fun _ : R6Task => (10 : Rat)) _ _ ≤ (0 : Rat)) = true
    rw [hspec]
    exact decide_eq_true ⟨by grind, by grind⟩
  · have hv0 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        ⟨[⟨0, 0⟩], []⟩ = 100 := by simp [r6Schema]
    have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        ⟨[⟨1, 0⟩], []⟩ = 90 := by simp [r6Schema]
    have hspec : r6MeasuredSpec
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 10 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
          [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
          [⟨[⟨1, 0⟩], []⟩] = 10
      rw [r8famScore_singleton, r8famScore_singleton]
      simp [r6Schema] <;> grind
    rw [hspec]
    grind
  · have hL1 : r6MeasuredL (fun _ : R6Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 10 := by
      show r6FamScore (fun _ : R6Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 10
      rw [r8famScore_singleton]
    have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        ⟨[⟨1, 0⟩], []⟩ = 90 := by simp [r6Schema]
    have hL2 : r6MeasuredL
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
        [⟨[⟨1, 0⟩], []⟩] = 90 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (100 : Rat) else 90)
          [⟨[⟨1, 0⟩], []⟩] = 90
      rw [r8famScore_singleton]
      exact hv1
    rw [hL1, hL2]
    grind
#print axioms r8_r37c_replay

/-- R40b, THE OLD WITNESS STILL DOES NOT REVERSE (R37d replayed
    in Red8): blue's `ac7_X_ranking_needs_same_issued` witness
    (σ₁ ≡ 900, σ₂ the kind-0 scorer) proves the ranking
    conclusion `MeasuredL σ₂ < MeasuredL σ₁` (0 < 900) — the
    SAME direction as `ac7_X_ranks_measured_L_upper`'s
    conclusion. A replacement that keeps this witness and only
    fixes the docstring still does not show the premise
    load-bearing. -/
theorem r8_old_witness_no_reversal :
    ∃ σ₁ σ₂ : R6Task → Rat, ∃ F Hf : List R6Task,
      r6CheckX σ₁ F Hf 0 = true ∧ 0 < r6MeasuredSpec σ₂ F Hf ∧
      r6MeasuredL σ₂ Hf < r6MeasuredL σ₁ Hf := by
  refine ⟨fun _ => (900 : Rat),
    fun t => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · have hspec : r6MeasuredSpec (fun _ : R6Task => (900 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show r6FamScore (fun _ : R6Task => (900 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore (fun _ : R6Task => (900 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [r8famScore_singleton, r8famScore_singleton]
      grind
    show decide (0 ≤ r6MeasuredSpec (fun _ : R6Task => (900 : Rat)) _ _ ∧
      r6MeasuredSpec (fun _ : R6Task => (900 : Rat)) _ _ ≤ (0 : Rat)) = true
    rw [hspec]
    exact decide_eq_true ⟨by grind, by grind⟩
  · have hv0 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        ⟨[⟨0, 0⟩], []⟩ = 1 := by simp [r6Schema]
    have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        ⟨[⟨1, 0⟩], []⟩ = 0 := by simp [r6Schema]
    have hspec : r6MeasuredSpec
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 1 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
          [⟨[⟨0, 0⟩], []⟩] -
        r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
          [⟨[⟨1, 0⟩], []⟩] = 1
      rw [r8famScore_singleton, r8famScore_singleton]
      simp [r6Schema] <;> grind
    rw [hspec]
    grind
  · have hv1 : (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        ⟨[⟨1, 0⟩], []⟩ = 0 := by simp [r6Schema]
    have hL2 : r6MeasuredL
        (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
        [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show r6FamScore
          (fun t : R6Task => if (0 : Nat) ∈ r6Schema t then (1 : Rat) else 0)
          [⟨[⟨1, 0⟩], []⟩] = 0
      rw [r8famScore_singleton]
      exact hv1
    have hL1 : r6MeasuredL (fun _ : R6Task => (900 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 900 := by
      show r6FamScore (fun _ : R6Task => (900 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 900
      rw [r8famScore_singleton]
    rw [hL2, hL1]
    grind
#print axioms r8_old_witness_no_reversal

/-- A task's kind: its first rule. (Blue: `mcKind`.) -/
def r8mcKind (t : List Nat) : Nat := t.headD 0

/-- SCHEMA-MEMORIZER: scores 1 exactly on tasks whose kind is stored. (Blue: `mcSchemaScore`.) -/
def r8mcSchemaScore (SM : List Nat) (t : List Nat) : Rat :=
  if r8mcKind t ∈ SM then 1 else 0

/-- COMBINATION-MEMORIZER: scores 1 exactly when every rule is stored. (Blue: `mcComboScore`.) -/
def r8mcComboScore (MR : List Nat) (t : List Nat) : Rat :=
  if t.all (· ∈ MR) then 1 else 0

/-- R40c, R36j REPLAYED: `mcComboScore` scores 1 on novel
    combinations of stored rules ([1,2] vs [2,1], [1,2,3] vs
    [3,1]). The header prose "never a novel combination" is
    false of the definition; the restatement must say
    atomic-rule novelty only. -/
theorem r8_combo_scores_novel_combination :
    r8mcComboScore [1, 2] [2, 1] = 1 ∧ r8mcComboScore [1, 2, 3] [3, 1] = 1 := by
  constructor <;> decide
#print axioms r8_combo_scores_novel_combination

/-- R40d, THE RULE-FREE HOLE (R36k replayed): the combo
    memorizer scores 1 on the empty task for every MR — the
    complexity premise cannot hold for []. -/
theorem r8_combo_scores_rule_free (MR : List Nat) :
    r8mcComboScore MR [] = 1 := by
  show (if ([] : List Nat).all (· ∈ MR) then (1 : Rat) else 0) = 1
  simp
#print axioms r8_combo_scores_rule_free

/-- R40e, COMPLEXITY DOES NOT STOP THE SCHEMA CHANNEL (new
    scope limit the R36j restatement must carry): the family
    [[1,9]] is COMPLEX for MR = [9] (rule 1 is unstored) and
    the schema-memorizer with SM = [1] still scores the FULL
    family (1 = length). `mc_collapse_complex` is about the
    combo memorizer only; a restatement that presents
    complexity as stopping memorization in general overclaims. -/
theorem r8_complex_does_not_stop_schema :
    (∀ t ∈ ([[1, 9]] : List (List Nat)), ∃ r ∈ t, r ∉ [9]) ∧
    ((([[1, 9]] : List (List Nat)).map (r8mcSchemaScore [1])).sum =
      ((([[1, 9]] : List (List Nat)).length : Rat))) := by
  constructor
  · decide
  · have hk : r8mcKind [1, 9] = 1 := rfl
    have hmem : r8mcKind [1, 9] ∈ ([1] : List Nat) := by rw [hk]; simp
    have h1 : r8mcSchemaScore [1] [1, 9] = 1 := by
      show (if r8mcKind [1, 9] ∈ ([1] : List Nat) then (1 : Rat) else 0) = 1
      rw [ite_eq_left hmem]
    have hmap : ([[1, 9]].map (r8mcSchemaScore [1])) = [(1 : Rat)] := by
      show r8mcSchemaScore [1] [1, 9] :: ([].map (r8mcSchemaScore [1])) = [(1 : Rat)]
      rw [List.map_nil, h1]
    rw [hmap]
    show ([(1 : Rat)].sum) = ((([[1, 9]] : List (List Nat)).length : Rat))
    rw [List.sum_cons, List.sum_nil, Rat.add_zero]
    show (1 : Rat) = ((([[1, 9]] : List (List Nat)).length : Rat))
    simp
#print axioms r8_complex_does_not_stop_schema

/-- R40f, THE COMPLEXITY PREMISE IS LOAD-BEARING: if a task's
    rules are all stored, the combo memorizer scores 1 on it —
    so the complexity premise (some rule unstored) is necessary
    for the collapse, not decorative. -/
theorem r8_complexity_premise_load_bearing (MR : List Nat) (t : List Nat)
    (h : t.all (· ∈ MR)) : r8mcComboScore MR t = 1 := by
  show (if t.all (· ∈ MR) then (1 : Rat) else 0) = 1
  rw [ite_eq_left h]
#print axioms r8_complexity_premise_load_bearing

/-! ## §R41. Seed-400: the named limit is exact, and the next
    width still misses (Round 8 task 5).

    Engine blue Round 8 recorded seed 400 as the NAMED LIMIT
    (audit best 4/6, beam-32 5/6, beam-64 also 5/6; no beam-32
    added; boundary stays widths ≤ 20 — `engine/shortcut_audit.py`,
    "THE CLASS BOUNDARY, NAMED"). Two Lean checks on that
    decision:

    (1) BOUNDARY EXACTNESS: 20 is in the class, 32 is outside
    it (`r8_beam20_in_class`, `r8_beam32_outside_class`) — the
    stated boundary is exactly the landed baseline set.
    (2) THE NEXT WIDTH STILL MISSES: beam-32 misses the
    CountEq-7 task while brute force solves it
    (`r8_beam32_still_misses`, instantiating red's
    `red6_beam_width_general_n`), and in general EVERY finite
    width bound B has a task its own widest beam misses while
    brute force solves (`r8_any_finite_width_bound_misses`,
    `r8_in_class_max_width_misses` for B = 20). Adding a width
    moves the boundary; it cannot remove it. The named-limit
    decision is therefore the only closable form — but it is a
    decision, not a fix, and the next fresh seed can always
    exhibit the next outside-class miss. -/

/-- The stated class boundary is exactly the landed widths: 20 is in it. -/
theorem r8_beam20_in_class : (20 : Nat) ∈ [4, 8, 16, 20] := by decide
#print axioms r8_beam20_in_class

/-- The stated class boundary is exactly the landed widths: 32 is outside it. -/
theorem r8_beam32_outside_class : (32 : Nat) ∉ [4, 8, 16, 20] := by decide
#print axioms r8_beam32_outside_class

/-- Every width is below twice itself, shifted: B < 2^(B+1). -/
theorem r8_lt_two_pow_succ (B : Nat) : B < 2 ^ (B + 1) := by
  have h : B + 1 ≤ 2 ^ B := by
    induction B with
    | zero => decide
    | succ B ih =>
      have hk : 1 ≤ 2 ^ B := Nat.pow_pos (by decide : 0 < 2)
      rw [Nat.pow_succ]
      omega
  have h2 : 2 ^ B < 2 ^ (B + 1) := by
    rw [Nat.pow_succ]
    have hk : 0 < 2 ^ B := Nat.pow_pos (by decide : 0 < 2)
    omega
  have h3 : B + 1 < 2 ^ (B + 1) := Nat.lt_of_le_of_lt h h2
  exact Nat.lt_trans (Nat.lt_succ_self B) h3
#print axioms r8_lt_two_pow_succ

/-- R41a, BEAM-32 STILL MISSES: the width engine blue declined
    to add misses ([CountEq 7], 7) while brute force solves it.
    Closing seed 400 by adding beam-32 would leave this miss
    standing. -/
theorem r8_beam32_still_misses :
    Red1.aqScore (Red1.bqBeamSolveW 32) ([Red1.BqRule.CountEq 7], 7) = 0 ∧
    Red1.aqScore Red1.bqBrute ([Red1.BqRule.CountEq 7], 7) = 1 :=
  Red1.red6_beam_width_general_n 32 7 (by decide) (by decide) (by decide)
#print axioms r8_beam32_still_misses

/-- R41b, EVERY FINITE WIDTH BOUND HAS ITS OWN MISS: for every
    B ≥ 1, beam-B misses ([CountEq (B+2)], B+2) while brute
    force solves it. No finite width set closes the class. -/
theorem r8_any_finite_width_bound_misses (B : Nat) (hB : 1 ≤ B) :
    Red1.aqScore (Red1.bqBeamSolveW B) ([Red1.BqRule.CountEq (B + 2)], B + 2) = 0 ∧
    Red1.aqScore Red1.bqBrute ([Red1.BqRule.CountEq (B + 2)], B + 2) = 1 := by
  apply Red1.red6_beam_width_general_n B (B + 2) hB (by omega)
  have h1 : B + 2 - 1 = B + 1 := by omega
  rw [h1]
  exact r8_lt_two_pow_succ B
#print axioms r8_any_finite_width_bound_misses

/-- R41c, THE WIDEST IN-CLASS WIDTH IS ITSELF INCOMPLETE:
    beam-20 (the boundary) misses ([CountEq 22], 22) while
    brute force solves it. The class boundary is a parameter,
    not a completeness claim. -/
theorem r8_in_class_max_width_misses :
    Red1.aqScore (Red1.bqBeamSolveW 20) ([Red1.BqRule.CountEq 22], 22) = 0 ∧
    Red1.aqScore Red1.bqBrute ([Red1.BqRule.CountEq 22], 22) = 1 :=
  r8_any_finite_width_bound_misses 20 (by decide)
#print axioms r8_in_class_max_width_misses

/-! ## §R42. Fresh red pass on the LANDED Round 8 blue statements
    (Fluctuation §4, MemorizationCollapse Round 8, AuditConditional §14).

    STATUS: proof blue landed during this round (Fluctuation.lean
    07:59 UTC, 58 → 69 theorems; MemorizationCollapse.lean 07:58,
    8 → 20; AuditConditional.lean 07:54, 119 → 122). Bridge.lean
    is UNCHANGED — the N-baseline iff was NOT landed by blue;
    §R38A/§R38B above remain the only 3-baseline iff + transport.
    Every attack below names a landed `fl_*` / `mc_*` / `ac7_*`
    theorem and is proved against a verbatim copy of blue's defs.

    VERDICTS, FIRST (detail below):
    * COULD NOT BREAK: `fl_engine_interface` (the conditional
      interface — my R39c is the same theorem in σ-free form);
      `fl_engine_hInd_fails_constant` / `fl_engine_luck_bound_zero_constant`
      (R37n/R37o re-proved, same statements as my R39a);
      `ac7_X_ranking_needs_same_issued` as corrected (it IS red's
      R37c witness, 10/100/90) and the §14 lower + latent reversals
      and `ac7_X_ranking_scope`; `mc_collapse_complex_iff`
      (forward direction re-proved below as a confirmation).
    * BROKE / WEAKENED (Lean theorems below):
      - `r8_blue_interface_uninstantiable_var_two` — blue's
        interface needs a Rat σ with σ² = flVar e; for the
        concrete engine output e = [0,0,3] (variance 2) NO such
        σ exists (√2 is irrational, proved in Lean). The
        interface is true as stated but VACUOUS on that output.
      - `r8_hInd_div_form_no_len` + `r8_luck_bound_zero_iff_no_len`
        — blue's `fl_engine_hInd_div_form` and
        `fl_engine_luck_bound_zero_iff` carry a hypothesis
        (flLen e ≠ 0 / 0 < flLen e) that is NOT load-bearing:
        both iffs hold for e = [] too.
      - `r8_luck_bound_zero_iff_needs_delta_ne` — the OTHER
        hypothesis (δ ≠ 0) IS load-bearing: with δ = 0 the bound
        reads 0 while the variance is 1. Blue's premise split
        is exactly half-necessary.
      - `r8_blue_interface_bounds_zero_not_L` — blue's LANDED
        interface fires on e = [0,0] while L sits 100 away:
        it bounds deviation from zero, not from L (R36a in
        blue's own σ-shape).
      - `r8_luck_bound_does_not_determine_mean` — strengthens
        blue's `fl_luck_bound_does_not_discharge_hInd`: the
        bound does not even determine the MEAN (0 vs 100 with
        identical variance, length and bound).
    * STILL OPEN (not closed by blue): the schema channel of
      the memorization collapse — my R40e
      (`r8_complex_does_not_stop_schema`) stands: a complex
      family scores full under the schema-memorizer. Blue's
      restatement is exact for the COMBO memorizer only. -/

/-- The engine's luck bound, in Lean (blue: `flEngineLuckBound`). -/
def r8flEngineLuckBound (e : List Rat) (δ : Rat) : Rat :=
  r8flVar e / (r8flLen e * δ ^ 2)

/-- Squares are non-negative. (Blue: `fl_sq_nonneg`.) -/
theorem r8fl_sq_nonneg (a : Rat) : 0 ≤ a ^ 2 :=
  Red1.r6_sq_nonneg a
#print axioms r8fl_sq_nonneg

/-- A non-zero rational has a positive square. (Blue: `fl_sq_pos`.) -/
theorem r8fl_sq_pos {a : Rat} (h : a ≠ 0) : 0 < a ^ 2 :=
  Red1.r6_sq_pos h
#print axioms r8fl_sq_pos

/-- The mean of the empty list is 0. -/
theorem r8flMean_nil : r8flMean [] = 0 := by
  show r8flSum [] / r8flLen [] = 0
  show (0 : Rat) * (0 : Rat)⁻¹ = 0
  exact Rat.zero_mul _
#print axioms r8flMean_nil

/-- The variance of the empty list is 0. -/
theorem r8flVar_nil : r8flVar [] = 0 := by
  show r8flSqDev (r8flMean []) [] / r8flLen [] = 0
  rw [r8flMean_nil]
  show (0 : Rat) * (0 : Rat)⁻¹ = 0
  exact Rat.zero_mul _
#print axioms r8flVar_nil

/-- A non-empty list has positive length. -/
theorem r8fl_len_pos_of_ne_nil (e : List Rat) (he : e ≠ []) : 0 < r8flLen e := by
  cases e with
  | nil => exact absurd rfl he
  | cons x xs =>
    show (0 : Rat) < 1 + r8flLen xs
    have hnn := r8fl_len_nonneg xs
    grind
#print axioms r8fl_len_pos_of_ne_nil

/-- R42a, THE INTERFACE'S σ IS UNINSTANTIABLE FOR VARIANCE 2:
    no rational squares to 2. Proved in Lean (num-squared
    argument: σ.num² = 2 in Int, so |σ.num|² = 2 in Nat,
    impossible). -/
theorem r8_no_rat_sq_two : ¬ ∃ σ : Rat, σ ^ 2 = 2 := by
  rintro ⟨σ, h⟩
  have hnum : σ.num ^ 2 = 2 := by
    have h2 := congrArg Rat.num h
    simpa [Rat.num_pow] using h2
  have hnat : σ.num.natAbs ^ 2 = 2 := by
    have h3 : (σ.num ^ 2).natAbs = (2 : Int).natAbs := by rw [hnum]
    rw [Int.natAbs_pow] at h3
    exact h3
  have hle : σ.num.natAbs ≤ 1 ∨ 2 ≤ σ.num.natAbs := by omega
  rcases hle with hle | hle
  · have h4 : σ.num.natAbs ^ 2 ≤ 1 := by
      calc σ.num.natAbs ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hle 2
        _ = 1 := by decide
    omega
  · have h4 : 4 ≤ σ.num.natAbs ^ 2 := by
      calc (4 : Nat) = 2 ^ 2 := by decide
        _ ≤ σ.num.natAbs ^ 2 := Nat.pow_le_pow_left hle 2
    omega
#print axioms r8_no_rat_sq_two

/-- R42a', THE ENGINE CAN OUTPUT VARIANCE 2: e = [0,0,3] has
    mean 1 and population variance 2. -/
theorem r8_engine_var_two : r8flVar [(0 : Rat), 0, 3] = 2 := by
  have hmean : r8flMean [(0 : Rat), 0, 3] = 1 := by
    show (0 + (0 + (3 + 0)) : Rat) / (1 + (1 + (1 + 0))) = 1
    grind
  show r8flSqDev (r8flMean [(0 : Rat), 0, 3]) [(0 : Rat), 0, 3] /
      r8flLen [(0 : Rat), 0, 3] = 2
  rw [hmean]
  show ((0 - 1 : Rat) ^ 2 + ((0 - 1) ^ 2 + ((3 - 1) ^ 2 + 0))) /
      (1 + (1 + (1 + 0))) = 2
  grind
#print axioms r8_engine_var_two

/-- R42a'', THE LANDED INTERFACE IS VACUOUS ON THAT OUTPUT:
    blue's `fl_engine_interface` (and `fl_engine_luck_bound_eq`)
    need a Rat σ with σ² = flVar e; for e = [0,0,3] no such σ
    exists. The theorems are TRUE as stated (conditional) —
    what fails is their APPLICABILITY to a concrete engine
    output: the engine reports a luck bound for variance 2,
    and there is no σ to plug into `flLuckBound`. -/
theorem r8_blue_interface_uninstantiable_var_two :
    ¬ ∃ σ : Rat, σ ^ 2 = r8flVar [(0 : Rat), 0, 3] := by
  rw [r8_engine_var_two]
  exact r8_no_rat_sq_two
#print axioms r8_blue_interface_uninstantiable_var_two

/-- R42b, BLUE'S hL IS NOT LOAD-BEARING (div form): the
    `fl_engine_hInd_div_form` iff holds with NO length
    hypothesis — for e = [] both sides are true (0 ≤ 0). -/
theorem r8_hInd_div_form_no_len (e : List Rat) :
    ((r8flMean e) ^ 2 * r8flLen e ≤ r8flVar e) ↔
    (r8flMean e) ^ 2 ≤ r8flVar e / r8flLen e := by
  by_cases he : e = []
  · subst he
    rw [r8flMean_nil, r8flVar_nil]
    show (0 : Rat) ^ 2 * r8flLen [] ≤ 0 ↔ (0 : Rat) ^ 2 ≤ 0 / r8flLen []
    rw [r8fl_zero_sq]
    have hz1 : (0 : Rat) * r8flLen [] = 0 := Rat.zero_mul _
    have hz2 : (0 : Rat) / r8flLen [] = 0 := by
      show (0 : Rat) * (r8flLen [])⁻¹ = 0
      exact Rat.zero_mul _
    rw [hz1, hz2]
  · have hL : 0 < r8flLen e := r8fl_len_pos_of_ne_nil e he
    constructor
    · intro h
      have h2 : (r8flMean e) ^ 2 * r8flLen e / r8flLen e ≤ r8flVar e / r8flLen e := by
        show ((r8flMean e) ^ 2 * r8flLen e) * (r8flLen e)⁻¹ ≤ r8flVar e * (r8flLen e)⁻¹
        exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hL))
      rwa [Rat.mul_div_cancel (Rat.ne_of_lt hL).symm] at h2
    · intro h
      have h2 : (r8flMean e) ^ 2 * r8flLen e ≤ r8flVar e / r8flLen e * r8flLen e := by
        exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hL)
      rwa [Rat.div_mul_cancel (Rat.ne_of_lt hL).symm] at h2
#print axioms r8_hInd_div_form_no_len

/-- R42c, BLUE'S hL IS NOT LOAD-BEARING (zero iff): the
    `fl_engine_luck_bound_zero_iff` holds with NO length
    hypothesis, for every δ ≠ 0 — for e = [] both sides are
    true (bound 0, variance 0). -/
theorem r8_luck_bound_zero_iff_no_len {e : List Rat} {δ : Rat} (hδ : δ ≠ 0) :
    r8flEngineLuckBound e δ = 0 ↔ r8flVar e = 0 := by
  by_cases he : e = []
  · subst he
    constructor
    · intro _
      exact r8flVar_nil
    · intro _
      show r8flEngineLuckBound [] δ = 0
      show r8flVar [] / (r8flLen [] * δ ^ 2) = 0
      rw [r8flVar_nil]
      show (0 : Rat) * (r8flLen [] * δ ^ 2)⁻¹ = 0
      exact Rat.zero_mul _
  · have hLpos : 0 < r8flLen e := r8fl_len_pos_of_ne_nil e he
    have hL : r8flLen e ≠ 0 := (Rat.ne_of_lt hLpos).symm
    have hδ2 : δ ^ 2 ≠ 0 := (Rat.ne_of_lt (r8fl_sq_pos hδ)).symm
    have hden : r8flLen e * δ ^ 2 ≠ 0 := by
      intro h
      rcases Rat.mul_eq_zero.mp h with h1 | h1
      · exact hL h1
      · exact hδ2 h1
    constructor
    · intro h
      unfold r8flEngineLuckBound at h
      have h2 : r8flVar e * (r8flLen e * δ ^ 2)⁻¹ = 0 := h
      have h3 := Rat.mul_eq_zero.mp h2
      rcases h3 with h4 | h4
      · exact h4
      · exfalso
        have h5 : (r8flLen e * δ ^ 2)⁻¹ * (r8flLen e * δ ^ 2) = 1 :=
          Rat.inv_mul_cancel _ hden
        rw [h4, Rat.zero_mul] at h5
        exact (by decide : (1 : Rat) ≠ 0) h5.symm
    · intro h
      unfold r8flEngineLuckBound
      rw [h]
      show (0 : Rat) * _ = 0
      exact Rat.zero_mul _
#print axioms r8_luck_bound_zero_iff_no_len

/-- The variance of [1,-1] is 1. -/
theorem r8flVar_pair_one_neg : r8flVar [(1 : Rat), -1] = 1 := by
  have hmean : r8flMean [(1 : Rat), -1] = 0 := by
    show (1 + (-1 + 0) : Rat) / (1 + (1 + 0)) = 0
    grind
  show r8flSqDev (r8flMean [(1 : Rat), -1]) [(1 : Rat), -1] /
      r8flLen [(1 : Rat), -1] = 1
  rw [hmean]
  show ((1 - 0 : Rat) ^ 2 + ((-1 - 0) ^ 2 + 0)) / (1 + (1 + 0)) = 1
  grind
#print axioms r8flVar_pair_one_neg

/-- R42d, BLUE'S δ ≠ 0 IS LOAD-BEARING (the other half): with
    δ = 0 the engine's luck bound reads 0 while the variance
    is 1 — so `fl_engine_luck_bound_zero_iff` genuinely needs
    δ ≠ 0, unlike its length hypothesis. Blue's premise split
    is exactly half-necessary. -/
theorem r8_luck_bound_zero_iff_needs_delta_ne :
    ∃ e : List Rat, ∃ δ : Rat,
      δ = 0 ∧ r8flEngineLuckBound e δ = 0 ∧ r8flVar e ≠ 0 := by
  refine ⟨[(1 : Rat), -1], 0, rfl, ?_, ?_⟩
  · show r8flEngineLuckBound [(1 : Rat), -1] (0 : Rat) = 0
    show r8flVar [(1 : Rat), -1] / (r8flLen [(1 : Rat), -1] * (0 : Rat) ^ 2) = 0
    rw [r8flVar_pair_one_neg]
    have hden : r8flLen [(1 : Rat), -1] * (0 : Rat) ^ 2 = 0 := by
      have hlen : r8flLen [(1 : Rat), -1] = 2 := by
        show (1 : Rat) + (1 + 0) = 2
        grind
      rw [hlen, r8fl_zero_sq, Rat.mul_zero]
    rw [hden]
    show (1 : Rat) * (0 : Rat)⁻¹ = 0
    rw [Rat.inv_zero, Rat.mul_zero]
  · rw [r8flVar_pair_one_neg]
    decide
#print axioms r8_luck_bound_zero_iff_needs_delta_ne

/-- R42e, THE LANDED INTERFACE BOUNDS ZERO, NOT L: blue's
    `fl_engine_interface` fires on e = [0,0] (σ = 0, δ = 1,
    hInd and hn both hold) while L sits 100 away from the
    mean. The interface is true as stated; it certifies
    deviation from zero, never from a latent level — hH is
    still the missing premise. -/
theorem r8_blue_interface_bounds_zero_not_L :
    ∃ e : List Rat, ∃ σ δ L : Rat,
      0 < δ ∧ σ ^ 2 = r8flVar e ∧
      (r8flMean e) ^ 2 * r8flLen e ≤ r8flVar e ∧
      r8flVar e / δ ^ 2 < r8flLen e ∧
      (r8flMean e) ^ 2 < δ ^ 2 ∧ r8flMean e - L = -100 := by
  have hmean : r8flMean [(0 : Rat), 0] = 0 := by
    show (0 + (0 + 0) : Rat) / (1 + (1 + 0)) = 0
    grind
  have hvar : r8flVar [(0 : Rat), 0] = 0 := by
    show r8flSqDev (r8flMean [(0 : Rat), 0]) [(0 : Rat), 0] /
        r8flLen [(0 : Rat), 0] = 0
    rw [hmean]
    show ((0 - 0 : Rat) ^ 2 + ((0 - 0) ^ 2 + 0)) / (1 + (1 + 0)) = 0
    grind
  have hlen : r8flLen [(0 : Rat), 0] = 2 := by
    show (1 : Rat) + (1 + 0) = 2
    grind
  refine ⟨[(0 : Rat), 0], 0, 1, 100, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvar]
    show (0 : Rat) ^ 2 = 0
    exact r8fl_zero_sq
  · rw [hmean, hvar]
    show (0 : Rat) ^ 2 * r8flLen [(0 : Rat), 0] ≤ 0
    rw [hlen, r8fl_zero_sq]
    grind
  · rw [hvar, hlen]
    show (0 : Rat) / (1 : Rat) ^ 2 < 2
    show (0 : Rat) * ((1 : Rat) ^ 2)⁻¹ < 2
    rw [Rat.zero_mul]
    grind
  · rw [hmean]
    show (0 : Rat) ^ 2 < (1 : Rat) ^ 2
    grind
  · rw [hmean]
    show (0 : Rat) - 100 = -100
    grind
#print axioms r8_blue_interface_bounds_zero_not_L

/-- R42f, THE BOUND DOES NOT EVEN DETERMINE THE MEAN
    (strengthening blue's `fl_luck_bound_does_not_discharge_hInd`):
    two exam lists with the SAME variance, SAME length and SAME
    engine luck bound have DIFFERENT means (0 vs 100). The bound
    carries no information about the mean, let alone about luck. -/
theorem r8_luck_bound_does_not_determine_mean (δ : Rat) :
    ∃ e₁ e₂ : List Rat,
      r8flVar e₁ = r8flVar e₂ ∧ r8flLen e₁ = r8flLen e₂ ∧
      r8flEngineLuckBound e₁ δ = r8flEngineLuckBound e₂ δ ∧
      r8flMean e₁ ≠ r8flMean e₂ := by
  refine ⟨List.replicate 2 (0 : Rat), List.replicate 2 (100 : Rat),
    ?_, ?_, ?_, ?_⟩
  · rw [r8flVar_replicate_const 0 (by decide : 1 ≤ 2),
      r8flVar_replicate_const 100 (by decide : 1 ≤ 2)]
  · rw [r8flLen_replicate, r8flLen_replicate]
  · show r8flEngineLuckBound (List.replicate 2 (0 : Rat)) δ =
      r8flEngineLuckBound (List.replicate 2 (100 : Rat)) δ
    show r8flVar (List.replicate 2 (0 : Rat)) /
        (r8flLen (List.replicate 2 (0 : Rat)) * δ ^ 2) =
      r8flVar (List.replicate 2 (100 : Rat)) /
        (r8flLen (List.replicate 2 (100 : Rat)) * δ ^ 2)
    rw [r8flVar_replicate_const 0 (by decide : 1 ≤ 2),
      r8flVar_replicate_const 100 (by decide : 1 ≤ 2), r8flLen_replicate,
      r8flLen_replicate]
  · rw [r8flMean_replicate_const 0 (by decide : 1 ≤ 2),
      r8flMean_replicate_const 100 (by decide : 1 ≤ 2)]
    decide
#print axioms r8_luck_bound_does_not_determine_mean

/-- A combo score is non-negative. (Blue: `mc_combo_nonneg`.) -/
theorem r8mcComboScore_nonneg (MR : List Nat) (t : List Nat) :
    0 ≤ r8mcComboScore MR t := by
  show 0 ≤ (if t.all (· ∈ MR) then (1 : Rat) else 0)
  by_cases h : t.all (· ∈ MR) = true
  · rw [ite_eq_left h]; decide
  · rw [ite_eq_right h]; exact Rat.le_refl
#print axioms r8mcComboScore_nonneg

/-- R42g, CONFIRMATION — BLUE'S `mc_collapse_complex_iff`
    FORWARD DIRECTION STANDS: if a family scores 0 under the
    combo memorizer, every task carries an unstored rule.
    Attacked in red's own model; could not be broken. (The
    reverse direction is the Round 6 `mc_collapse_complex`,
    never broken.) -/
theorem r8_combo_iff_forward_confirmed (MR : List Nat) (F : List (List Nat))
    (h : (F.map (r8mcComboScore MR)).sum = 0) :
    ∀ t ∈ F, ∃ r ∈ t, r ∉ MR := by
  intro t ht
  have hnn : ∀ x ∈ F.map (r8mcComboScore MR), 0 ≤ x := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact r8mcComboScore_nonneg MR u
  have hall := r8_sum_eq_zero_of_nonneg _ hnn h
  have h0 : r8mcComboScore MR t = 0 :=
    hall (r8mcComboScore MR t) (List.mem_map.mpr ⟨t, ht, rfl⟩)
  by_cases hex : ∃ r ∈ t, r ∉ MR
  · exact hex
  · exfalso
    have hall2 : t.all (· ∈ MR) = true := by
      rw [List.all_eq_true]
      intro r hr
      by_cases hrM : r ∈ MR
      · exact decide_eq_true hrM
      · exact absurd ⟨r, hr, hrM⟩ hex
    have h1 : r8mcComboScore MR t = 1 := by
      show (if t.all (· ∈ MR) then (1 : Rat) else 0) = 1
      rw [ite_eq_left hall2]
    rw [h1] at h0
    exact (by decide : (1 : Rat) ≠ 0) h0
#print axioms r8_combo_iff_forward_confirmed

/-! ## §R43. Fresh red pass on the LANDED Bridge §8 (Round 8,
    Bridge.lean 08:09 UTC, 126 → 159 theorems).

    Blue LANDED the N-baseline iff: `bg8_fix_boundary_iffN`
    (general N, with `hnn`), `bg8_fix_boundary_iff3` (triple
    instance, with `hnn`), `bg8_fix_boundary_fam3` (family
    transport, with hG/hL/hK), plus 7-baseline row/col/maxSum
    lemmas — but NO iff7/fam7 yet, and the engine has NINE
    baselines, so the 9-baseline gain is still unbridged by
    blue (my R38B `r8_third_baseline_matters` is the standing
    argument that a smaller-baseline model does not describe
    the engine gain).

    VERDICTS:
    * WEAKENED (already proved in §R38A/B, now aimed at the
      landed statements): blue's `bg8_fix_boundary_iff3` and
      `bg8_fix_boundary_fam3` carry non-negativity hypotheses
      (`hnn`, hG/hL/hK) that are NOT needed — my
      `r8_fix_boundary_iff_3` and `r8_fix_boundary_fam3`
      prove the same iffs with NO nonneg premise, and
      `r8_iff3_works_negative` below shows iff3 firing on
      negative gains (-5,-1,-2), where blue's version does
      not even apply.
    * LOAD-BEARING (proved below): blue's `bg8_fix_boundary_iffN`
      genuinely NEEDS `hnn`. `r8_iffN_needs_nonneg` shows the
      hnn-free N-iff is FALSE on rows = [[-5,-1]], N = 2:
      sum-of-maxes = max-of-sums = 0 (both floored at 0) while
      NO column dominates — the RHS's ∀ k clause (including
      k beyond the row) forces the dominating entry ≥ 0.
      So hnn is the price of the getD-0 padding plus the
      foldr-max-0 floor, and blue's iff3 inherits hnn as an
      artifact of being proved THROUGH iffN, not from the
      triple statement itself. The asymmetry is sharp:
      iffN needs hnn, iff3 does not. -/

/-- Blue's N-model row max (foldr max 0 — floored at 0). -/
def r8RowMax : List Rat → Rat := fun r => r.foldr max 0

/-- Blue's N-model sum-of-maxes. -/
def r8SumMaxN (rows : List (List Rat)) : Rat := (rows.map r8RowMax).sum

/-- Blue's N-model column sum (getD 0 beyond the row). -/
def r8ColSum (rows : List (List Rat)) (j : Nat) : Rat :=
  (rows.map (fun r => r.getD j 0)).sum

/-- Blue's N-model max-of-sums (foldr max 0 — floored at 0). -/
def r8MaxSumN (rows : List (List Rat)) (N : Nat) : Rat :=
  ((List.range N).map (r8ColSum rows)).foldr max 0

/-- Sum-of-maxes on [[-5,-1]] is 0 (floored). -/
theorem r8SumMaxN_neg_row : r8SumMaxN [[(-5 : Rat), -1]] = 0 := by
  show max (-5 : Rat) (max (-1 : Rat) 0) + 0 = 0
  grind
#print axioms r8SumMaxN_neg_row

/-- Column sums on [[-5,-1]]: column 0 is -5, column 1 is -1. -/
theorem r8ColSum_neg_row_0 : r8ColSum [[(-5 : Rat), -1]] 0 = -5 := by
  show ([(-5 : Rat)] : List Rat).sum = -5
  grind
#print axioms r8ColSum_neg_row_0

theorem r8ColSum_neg_row_1 : r8ColSum [[(-5 : Rat), -1]] 1 = -1 := by
  show ([(-1 : Rat)] : List Rat).sum = -1
  grind
#print axioms r8ColSum_neg_row_1

/-- Max-of-sums on [[-5,-1]] with N = 2 is 0 (floored). -/
theorem r8MaxSumN_neg_row : r8MaxSumN [[(-5 : Rat), -1]] 2 = 0 := by
  show max (r8ColSum [[(-5 : Rat), -1]] 0)
      (max (r8ColSum [[(-5 : Rat), -1]] 1) 0) = 0
  rw [r8ColSum_neg_row_0, r8ColSum_neg_row_1]
  grind
#print axioms r8MaxSumN_neg_row

/-- No column dominates [[-5,-1]]: j = 0 fails at k = 1
    (-1 ≤ -5 is false); j = 1 fails at k = 2 (getD past the
    row is 0, and 0 ≤ -1 is false). -/
theorem r8_iffN_rhs_false_neg_row :
    ¬ ∃ j, j < 2 ∧ ∀ r ∈ ([[(-5 : Rat), -1]] : List (List Rat)),
      ∀ k, r.getD k 0 ≤ r.getD j 0 := by
  rintro ⟨j, hj, hdom⟩
  have hj2 : j = 0 ∨ j = 1 := by omega
  have hmem : ([(-5 : Rat), -1] : List Rat) ∈
      ([[(-5 : Rat), -1]] : List (List Rat)) := by simp
  rcases hj2 with rfl | rfl
  · have h1 := hdom ([(-5 : Rat), -1]) hmem 1
    have h1' : (-1 : Rat) ≤ -5 := h1
    exact absurd h1' (by decide)
  · have h2 := hdom ([(-5 : Rat), -1]) hmem 2
    have h2' : (0 : Rat) ≤ -1 := h2
    exact absurd h2' (by decide)
#print axioms r8_iffN_rhs_false_neg_row

/-- R43a, BLUE'S hnn IS LOAD-BEARING (iffN): on rows =
    [[-5,-1]], N = 2, sum-of-maxes EQUALS max-of-sums
    (both 0) while NO column dominates. The hnn-free
    N-iff is FALSE. -/
theorem r8_iffN_needs_nonneg :
    r8SumMaxN [[(-5 : Rat), -1]] = r8MaxSumN [[(-5 : Rat), -1]] 2 ∧
    ¬ ∃ j, j < 2 ∧ ∀ r ∈ ([[(-5 : Rat), -1]] : List (List Rat)),
      ∀ k, r.getD k 0 ≤ r.getD j 0 := by
  constructor
  · rw [r8SumMaxN_neg_row, r8MaxSumN_neg_row]
  · exact r8_iffN_rhs_false_neg_row
#print axioms r8_iffN_needs_nonneg

/-- R43b, THE TRIPLE IFF WORKS ON NEGATIVE GAINS: iff3 fires
    on (-5,-1,-2) — sum-of-maxes = max-of-sums = -1, second
    baseline dominates — where blue's `bg8_fix_boundary_iff3`
    does not even apply (its `hnn` fails). This is the
    weakening attack on the landed iff3, in one witness:
    the triple statement needs no non-negativity. -/
theorem r8_iff3_works_negative :
    r8SumMax3 [((-5 : Rat), -1, -2)] = r8MaxSum3 [((-5 : Rat), -1, -2)] ∧
    (∀ p ∈ [((-5 : Rat), -1, -2)], p.1 ≤ p.2.1 ∧ p.2.2 ≤ p.2.1) := by
  constructor
  · show max (-5 : Rat) (max (-1 : Rat) (-2 : Rat)) + 0 =
      max ((-5 : Rat) + 0) (max ((-1 : Rat) + 0) ((-2 : Rat) + 0))
    grind
  · intro p hp
    simp at hp
    subst hp
    constructor <;> decide
#print axioms r8_iff3_works_negative

/-! ## §R44. Fresh red pass on the JUST-LANDED `bg8_fix_boundary_fam7`
    (Bridge.lean 08:19 UTC, 159 → 161 theorems).

    Blue LANDED the 7-baseline family transport
    (`bg8_fix_boundary_fam7`, 7-way disjunction, SEVEN
    non-negativity hypotheses hG/hT/hL/hK/hB/hR/hE, proved
    through `bg8_fix_boundary_iffN`). Blue's §9 header is
    honest that the 9-baseline family model is NOT built
    here, and that the keystone plug is 7·|fam| (63 for the
    9-bundle) in the 7-baseline model — the plug for the
    ACTUAL 9-baseline engine would be 9·|fam| = 81, unbuilt.

    VERDICT — LOAD-BEARING, STRENGTHENED (R43a's mechanism
    without its padding): `r8_iffN_needs_nonneg_full_length`
    shows the hnn-free N-iff is FALSE even on FULL-LENGTH
    rows. Two tasks, seven baselines, all gains negative:
    rows = [[-5,-1,-2,-2,-2,-2,-2], [-1,-5,-2,-2,-2,-2,-2]],
    N = 7. Sum-of-maxes = 0 = max-of-sums (both floored at 0)
    while NO column dominates — j = 0 fails at (row1, k=1),
    j = 1 fails at (row2, k=0), j = 2..6 fail at (row1, k=1),
    all WITHIN the rows. So blue's fam7 genuinely needs its
    seven nonneg hypotheses — the need comes from the
    foldr-max-0 floor alone, not from getD padding. Contrast
    with fam3 (§R38B/§R43b): the triple model's max has NO
    floor, so fam3's hypotheses are artifacts while fam7's
    are load-bearing. The asymmetry is now proved, not
    asserted. -/

/-- Row maxima of the two negative 7-rows are both 0 (floored). -/
theorem r8RowMax_neg_row1 :
    r8RowMax [(-5 : Rat), -1, -2, -2, -2, -2, -2] = 0 := by
  show max (-5 : Rat) (max (-1 : Rat) (max (-2 : Rat)
    (max (-2 : Rat) (max (-2 : Rat) (max (-2 : Rat)
    (max (-2 : Rat) 0)))))) = 0
  grind
#print axioms r8RowMax_neg_row1

theorem r8RowMax_neg_row2 :
    r8RowMax [(-1 : Rat), -5, -2, -2, -2, -2, -2] = 0 := by
  show max (-1 : Rat) (max (-5 : Rat) (max (-2 : Rat)
    (max (-2 : Rat) (max (-2 : Rat) (max (-2 : Rat)
    (max (-2 : Rat) 0)))))) = 0
  grind
#print axioms r8RowMax_neg_row2

/-- Sum-of-maxes on the two negative 7-rows is 0. -/
theorem r8SumMaxN_two_neg_rows :
    r8SumMaxN [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] = 0 := by
  show r8RowMax [(-5 : Rat), -1, -2, -2, -2, -2, -2] +
    (r8RowMax [(-1 : Rat), -5, -2, -2, -2, -2, -2] + 0) = 0
  rw [r8RowMax_neg_row1, r8RowMax_neg_row2]
  grind
#print axioms r8SumMaxN_two_neg_rows

/-- Column 0 of the two negative 7-rows sums to -6. -/
theorem r8ColSum_two_neg_0 :
    r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 0 = -6 := by
  show ([(-5 : Rat), -1] : List Rat).sum = -6
  grind
#print axioms r8ColSum_two_neg_0

/-- Column 1 of the two negative 7-rows sums to -6. -/
theorem r8ColSum_two_neg_1 :
    r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 1 = -6 := by
  show ([(-1 : Rat), -5] : List Rat).sum = -6
  grind
#print axioms r8ColSum_two_neg_1

/-- Columns 2..6 of the two negative 7-rows each sum to -4. -/
theorem r8ColSum_two_neg_2 :
    r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 2 = -4 := by
  show ([(-2 : Rat), -2] : List Rat).sum = -4
  grind
#print axioms r8ColSum_two_neg_2

theorem r8ColSum_two_neg_3 :
    r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 3 = -4 := by
  show ([(-2 : Rat), -2] : List Rat).sum = -4
  grind
#print axioms r8ColSum_two_neg_3

theorem r8ColSum_two_neg_4 :
    r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 4 = -4 := by
  show ([(-2 : Rat), -2] : List Rat).sum = -4
  grind
#print axioms r8ColSum_two_neg_4

theorem r8ColSum_two_neg_5 :
    r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 5 = -4 := by
  show ([(-2 : Rat), -2] : List Rat).sum = -4
  grind
#print axioms r8ColSum_two_neg_5

theorem r8ColSum_two_neg_6 :
    r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 6 = -4 := by
  show ([(-2 : Rat), -2] : List Rat).sum = -4
  grind
#print axioms r8ColSum_two_neg_6

/-- Max-of-sums on the two negative 7-rows with N = 7 is 0 (floored). -/
theorem r8MaxSumN_two_neg_rows :
    r8MaxSumN [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
      [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 7 = 0 := by
  show max (r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 0)
      (max (r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 1)
      (max (r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 2)
      (max (r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 3)
      (max (r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 4)
      (max (r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 5)
      (max (r8ColSum [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 6) 0)))))) = 0
  rw [r8ColSum_two_neg_0, r8ColSum_two_neg_1, r8ColSum_two_neg_2,
    r8ColSum_two_neg_3, r8ColSum_two_neg_4, r8ColSum_two_neg_5,
    r8ColSum_two_neg_6]
  grind
#print axioms r8MaxSumN_two_neg_rows

/-- No column dominates the two negative 7-rows: j = 0 fails at
    (row1, k=1); j = 1 fails at (row2, k=0); j = 2..6 fail at
    (row1, k=1) — all inside the rows, no padding involved. -/
theorem r8_iffN_rhs_false_two_neg_rows :
    ¬ ∃ j, j < 7 ∧ ∀ r ∈ ([[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] : List (List Rat)),
      ∀ k, r.getD k 0 ≤ r.getD j 0 := by
  rintro ⟨j, hj, hdom⟩
  have hj7 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  have hm1 : ([(-5 : Rat), -1, -2, -2, -2, -2, -2] : List Rat) ∈
      ([[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] : List (List Rat)) := by simp
  have hm2 : ([(-1 : Rat), -5, -2, -2, -2, -2, -2] : List Rat) ∈
      ([[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] : List (List Rat)) := by simp
  rcases hj7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hdom ([(-5 : Rat), -1, -2, -2, -2, -2, -2]) hm1 1
    have h1' : (-1 : Rat) ≤ -5 := h1
    exact absurd h1' (by decide)
  · have h2 := hdom ([(-1 : Rat), -5, -2, -2, -2, -2, -2]) hm2 0
    have h2' : (-1 : Rat) ≤ -5 := h2
    exact absurd h2' (by decide)
  · have h1 := hdom ([(-5 : Rat), -1, -2, -2, -2, -2, -2]) hm1 1
    have h1' : (-1 : Rat) ≤ -2 := h1
    exact absurd h1' (by decide)
  · have h1 := hdom ([(-5 : Rat), -1, -2, -2, -2, -2, -2]) hm1 1
    have h1' : (-1 : Rat) ≤ -2 := h1
    exact absurd h1' (by decide)
  · have h1 := hdom ([(-5 : Rat), -1, -2, -2, -2, -2, -2]) hm1 1
    have h1' : (-1 : Rat) ≤ -2 := h1
    exact absurd h1' (by decide)
  · have h1 := hdom ([(-5 : Rat), -1, -2, -2, -2, -2, -2]) hm1 1
    have h1' : (-1 : Rat) ≤ -2 := h1
    exact absurd h1' (by decide)
  · have h1 := hdom ([(-5 : Rat), -1, -2, -2, -2, -2, -2]) hm1 1
    have h1' : (-1 : Rat) ≤ -2 := h1
    exact absurd h1' (by decide)
#print axioms r8_iffN_rhs_false_two_neg_rows

/-- R44a, BLUE'S fam7 HYPOTHESES ARE LOAD-BEARING (strengthened):
    the hnn-free N-iff is FALSE even on FULL-LENGTH rows — two
    tasks, seven baselines, all gains negative: sum-of-maxes =
    max-of-sums = 0 while no column dominates. The floor alone
    does it; getD padding is not the culprit. -/
theorem r8_iffN_needs_nonneg_full_length :
    r8SumMaxN [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] =
      r8MaxSumN [[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] 7 ∧
    ¬ ∃ j, j < 7 ∧ ∀ r ∈ ([[(-5 : Rat), -1, -2, -2, -2, -2, -2],
        [(-1 : Rat), -5, -2, -2, -2, -2, -2]] : List (List Rat)),
      ∀ k, r.getD k 0 ≤ r.getD j 0 := by
  constructor
  · rw [r8SumMaxN_two_neg_rows, r8MaxSumN_two_neg_rows]
  · exact r8_iffN_rhs_false_two_neg_rows
#print axioms r8_iffN_needs_nonneg_full_length

end Red8
