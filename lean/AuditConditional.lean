/-
  AuditConditional.lean — Project 2, Proof Blue Team, LOOP ROUND 3
  (second proof task: THE CONDITIONAL FORM WITH THE ENGINE ENFORCING
  THE CONDITION).

  Fresh file, written from zero in this round. Standalone Lean 4.36.0,
  no Mathlib, no imports, no `sorry`, no `native_decide`.
  Every theorem carries exactly one `#print axioms` line.
  Does NOT edit lean/CappedScores.lean, lean/BundleJoint.lean (v3 frozen),
  or any other agent's file.

  THE TARGET (manager's revised proof target, MEMORY.md 2026-12-09):
  the engine is being built with a per-run SHORTCUT AUDIT: for each
  task it measures how much of the score a shortcut strategy could
  obtain (greedy-local baseline, memorized-pattern/template baseline)
  and reports the shortcut gain; tasks are fresh random tasks every
  time. Prove: IF the tasks are fresh AND the shortcut audit shows
  shortcut gain bounded by ε, THEN the joint score pins L within ε.
  The engine's per-run audit output IS the premise — the proof and
  the program meet in the audit.

  THE MODEL (faithful to blue's additive joint model, standalone here):
  * Latent state: perf i = load i * L + spec i, bundle [0..8],
    joint score J = sum over the nine (same object as BundleJoint's
    `bjJ` / CappedScores' `csJ`, re-proved standalone in this file).
  * A task is its rule set + its ideal drawing (`ACTask`), and a
    memorized set M is a finite list of tasks. Fresh(t) means
    t ∉ M — the task's rule set / ideal drawing is not a member of
    the memorized set.
  * A shortcut strategy is a state with load = 0 on every capability:
    its score is a function of spec only, never of L. The greedy-local
    baseline's spec is a function of the task (`gspec t`); the template
    baseline's spec is a FIXED function of the capability only
    (`tspec`), independent of the task's rules. The audit gain is
    g = max(greedy score, template score) — exactly the concrete
    audit's definition (research/shortcut_audit_reference.py:
    audit_gain = max(greedy_score, template_score)).
  * The audit-completeness premise is stated as an IMPLICATION from
    freshness: Fresh(t) → spec-sum(model) ≤ g. That is the bridge
    premise: on a FRESH task, all the non-L score obtainable is
    measured by the audit. Freshness is load-bearing in the proof
    (the implication is applied to it), not decorative.

  VERDICTS (each is a Lean theorem in this file):
  * AUDIT SOUNDNESS — PROVEN, FINAL (`ac_shortcut_J_eq_spec`,
    `ac_shortcut_J_indep_L`, `ac_greedy_score_indep_L`,
    `ac_template_score_indep_L`, `ac_template_score_indep_task`,
    `ac_spec_part_is_shortcut`): a shortcut baseline's joint score
    does not load on L — it is a function of spec only. The non-L
    part of ANY model's joint score IS exactly the joint score of
    the load-0 state with the same spec.
  * AUDIT DOMINANCE — PROVEN, FINAL (`ac_audit_gain_ge_greedy`,
    `ac_audit_gain_ge_template`, `ac_audit_gain_dominates_greedy`,
    `ac_audit_gain_dominates_template`): the audit gain dominates
    every shortcut strategy whose per-capability spec is bounded by
    the measured baseline's — the gain is an upper bound on what
    memorized/local strategies can obtain WITHOUT L, within the
    measured baselines.
  * CONDITIONAL PIN, AUDIT-ENFORCED — PROVEN, FINAL
    (`ac_audit_conditional`): under unit loads + Fresh(t) +
    audit-completeness (Fresh → spec-sum ≤ g) + g ≤ ε + specs ≥ 0,
    the joint score pins 9·L within ε: J − ε ≤ 9L ≤ J. That is L
    within ε/9 — TIGHTER than the old [0,ε]-spec bound (9ε on 9L),
    because the audit bounds the TOTAL spec, not each capability.
    This is the tightest bound provable from these premises (see
    tightness below). The audit REPLACES the uncheckable per-cap
    spec bound: the old premises assumed specs in [0,ε] and never
    checked them; here the checkable audit output is the premise.
  * CONDITIONAL RANKING — PROVEN, FINAL (`ac_audit_ranking`): a
    joint gap strictly above ε ranks L correctly under the same
    audit premises for both models.
  * RESOLUTION EXACT — PROVEN, FINAL (`ac_audit_resolution_tight`):
    the ε width on 9L is exact: for EVERY u < ε there are models
    satisfying ALL audit premises (fresh task, gain ≤ ε) with equal
    joint scores and L differing by u/9. No audit-enforced proof
    can claim a tighter pin from these premises alone.
  * NECESSITY — PROVEN, FINAL (`ac_shortcut_mimics_high_L`): if the
    audit gain is NOT bounded, the pin fails — for EVERY N ≥ 0 there
    is a shortcut baseline and a model with L = 0 and a model with
    L = N, all three with the SAME joint score 9N, and audit gain
    exactly 9N. A model whose score equals the shortcut baseline is
    FLAGGED, not celebrated: the audit reports the large gain.
  * FLAG RULE — PROVEN, FINAL (`ac_flag_low_L`): a model whose joint
    score is at or below the audit gain g has 9L ≤ g — small L when
    g is small. The formal content of the engine's flag rule.
  * LITERAL TASK-SPECIFIED FORM — PROVEN, FINAL
    (`ac_audit_conditional_spec`): unit loads + specs in [0,ε] +
    Fresh + g ≤ ε pins 9L within 9ε — but HONESTLY: this follows
    from the old bound alone; Fresh and g are REDUNDANT here. The
    audit's contribution is `ac_audit_conditional`, where it
    replaces the per-cap spec bound, not where it decorates it.
  * FRESHNESS — PROVEN (`ac_fresh_ne`, `ac_fresh_fields`): a fresh
    task differs from every memorized task, and differs in its rule
    set or its ideal drawing — freshness is about the rules/ideal,
    as specified.

  HONESTY / THE BRIDGE (read before citing): the audit premise as
  formalized here is an ABSTRACT model of the engine's audit. What
  is PROVED is the mathematics inside the model: IF the audit's two
  baselines are load-0 strategies AND the audit is complete on fresh
  tasks (spec-sum ≤ g) AND g ≤ ε, THEN the pin holds with width ε.
  Whether the engine's CONCRETE audit output satisfies those
  premises is an EMPIRICAL / VERIFICATION question, not proved in
  this file: (a) whether the engine's greedy baseline truly sees
  only local constraints (modelled here by `gspec` being an arbitrary
  function of the task — locality itself is NOT proved here, it is
  the verification team's check on the engine code); (b) whether the
  engine's template baseline is truly task-independent (modelled
  here by `tspec` taking no task argument); (c) whether the audit is
  complete — a strategy the audit does not measure could in
  principle obtain non-L score above g (OPEN: audit-completeness is
  an empirical axiom, §6, used by NO theorem); (d) whether the
  engine's tasks are really fresh (empirical axiom, §6). The
  unconditional form stays REFUTED (BundleJoint `bj_joint_ref_unconditional`,
  verification `jb_joint_gap_arbitrary`); nobody claims it. No
  theorem here mentions a real model.
-/

/-!
  ROUND 6 ADDENDUM (2026-12-09, proof blue — §12 below, before `end AC`).
  §12 answers the red team's §R27 questions as Lean theorems and
  records the manager's binding hH decision in its header: the
  definitional reading (L := held-out total) is REJECTED; hH stays
  an explicit named premise and the transfer question stays
  empirical. §12 also states the scope correction that
  `ac5_heldout_pin` / `ac_restated_pin` pin MEASURED totals, not
  latent L.
-/

/-!
  ROUND 4 ADDENDUM (2026-12-09, proof blue — §§7–10 below).

  VERDICT ON THE ROUND 3 TARGET: REFUTED as a claim about audit
  output (red R18b, manager-confirmed). `ac_audit_conditional`
  itself STANDS (true conditional on `hcover`), but `hcover`
  (Fresh → spec-sum ≤ gain) is uncheckable and is NOT supplied by
  the audit — the premise that does the work is an assumption
  about the model's unmeasured spec. The Round 4 restatement
  therefore takes the task's option (b): the conditional names
  the additional checkable premise X explicitly, and proves X is
  checkable. NOTHING from Round 3 is deleted or changed: the
  hcover form, the literal form, the resolution-tightness and
  necessity theorems all stand as proved.

  THE RESTATEMENT (option b): L is DEFINED as held-out
  performance and spec as issued-minus-held-out — the project's
  own §R17 formalisation (red: L(σ) := held-out score,
  spec(σ) := issued − held-out). The checkable premise X is:
  the model's MEASURED shortcut advantage (issued-family total
  minus held-out-family total) is between 0 and the audit gain g.
  Both totals are measured numbers; X is decided by the finite
  checker `acCheckX` (proved: `acCheckX_iff`). The audit gain's
  job is exactly to supply the threshold g that X is compared
  against. The pin `ac_restated_pin` / `ac_pin_checkable` then
  holds with the audit output PLUS X — no uncheckable premise.
  Under this definition the pin is definitional algebra; the
  content is (i) the definition, (ii) the proved checkability,
  (iii) the impossibility theorem `ac_audit_output_pins_nothing`
  (ANY audit gain is compatible with ANY L-gap behind equal
  issued scores — no audit-only premise can do better), and
  (iv) the bridge `ac_family_ac_bridge` tying the family model
  back to the additive AC model with explicit conditions.

  ANSWERS TO THE SUPPORTING REFUTATIONS (each a Lean theorem
  below, or an explicit outside-Lean statement in §10):
  * R18a (gain is a free parameter): CONFIRMED — `ac_gain_free_parameter`.
  * R18b (audit output alone does not pin L): CONFIRMED and
    GENERALISED — `ac_audit_output_pins_nothing` (arbitrary gain,
    arbitrary gap); ANSWERED by the restated pin, whose premise X
    the R18b witness FAILS (spec-sum 900 > gain 0).
  * R18c (dominance circular): CONFIRMED and GENERALISED to ANY
    finite baseline set — `ac_no_finite_baseline_set_complete`;
    the restated pin does not use dominance at all.
  * R18d (greedy may read the ideal): CONFIRMED —
    `ac_r18d_greedy_may_read_ideal`; an ideal-reading baseline
    only INFLATES the pin width — `ac_ideal_reading_width` — and
    the engine check (greedy never reads the ideal) is §10.
  * R17a/b (baseline set incomplete; unbounded gap at gain 0):
    CONFIRMED — `ac_no_finite_baseline_set_complete`,
    `ac_r17b_measured_spec_unpinned` (the R17b witness fails X).
  * R17c (instance ≠ schema freshness): ANSWERED —
    `ac_schema_lands_in_L`: schema advantage that transfers to
    held-out tasks counts as L, not spec, by definition; the
    residual (held-out family schema-disjointness) is §10.
  * R17d (baseline loads on L): CONFIRMED —
    `ac_baseline_can_load`; the gain is used as a THRESHOLD, never
    subtracted from the model's score (visible in
    `ac_pin_checkable`, whose proof subtracts no baseline).
  * R17f (audit measures the task, not the method): CONFIRMED —
    `ac_gain_is_task_property`.
  * R17g (shuffle removes the positional shortcut, not the
    schema): the invariance distinction is formalised —
    `ac_const_solver_invariant`, `ac_positional_solver_not_invariant`;
    which engine baseline is invariant is §10.

  OUTSIDE LEAN'S REACH (§10, stated with reasons): held-out
  family schema-disjointness; greedy locality / no-ideal-reading
  (verified by reading the engine code, not proved); whether the
  engine's strengthened baseline set changes the gain formula
  (the Lean gain is defined over a LIST of baselines, so it
  absorbs any strengthening — see `acGainList` and
  `lean/Bridge.lean`).
-/

/-!
  ROUND 5 ADDENDUM (2026-12-09, proof blue — §11 below).

  VERDICT ON THE ROUND 4 RESTATEMENT (manager's task 1(b)):
  R24a CONFIRMED, R24b CONFIRMED, R24c CONFIRMED, R24f CONFIRMED,
  R24g CONFIRMED, R24i CONFIRMED — each reproduced in blue's own
  file on blue's own definitions (§11, `ac5_r24a_*` … `ac5_r24i_*`).
  The restated pin CANNOT escape the tautology charge: its
  conclusion is EQUIVALENT to X-with-ε (`ac5_r24a_pin_is_tautology`),
  the audit contributes nothing to it (`ac5_r24b_pin_without_audit`),
  and it certifies the held-out TOTAL, not latent L
  (`ac5_r24c_wrong_quantity` — the R18b/§D witness, L = 0, spec 100,
  X passes, pin applies, held-out total 900 ≠ 9L = 0). The exact step
  that fails is not a proof step — every proof step is valid — it is
  the DEFINITION: the pin's conclusion is X-with-ε rearranged, so
  no step adds content. Said plainly, in Lean, not dressed up.

  WHAT OPTION (a) DELIVERS, AND ITS EXACT LIMIT (§11, part A):
  the held-out measurement is formalised as a RUN PROTOCOL the
  engine must execute — schema-disjoint held-out families, the
  measured totals, the audit gain, and ONE Bool checker deciding
  the whole measurable premise bundle (`ac5CheckRun`, proved:
  `ac5CheckRun_iff`). X is thereby a RUN OUTCOME, decided by the
  checker from measured numbers, not an assumption. The genuinely
  NEW, non-tautological content is the schema-disjointness theorem
  (`ac5_disjoint_single_schema_no_free_L`): under schema-disjoint
  families, a single-schema procedure that passes X has measured
  L = 0 — the shared-schema free lunch is removed, and its
  non-disjoint twin (`ac5_schema_solver_passes_X_when_not_disjoint`)
  shows disjointness is exactly what does the work. BUT the latent
  pin still needs hH, now named `ac5_hH` and proved LOAD-BEARING
  (`ac5_hH_load_bearing` — the §D witness in this model) and
  UNIDENTIFIABLE from measurement (`ac5_latent_not_identified` —
  one solver, two decompositions, L differing by 100). No measurable
  premise can replace hH: that is the honest limit of (a), proved,
  not asserted. Schema-disjointness does NOT kill spec in general
  (`ac5_disjoint_does_not_kill_spec` — constant-100 spec passes
  disjointness with spec 100 on held-out). X's exact logical status
  is proved: NECESSARY for the latent pin (`ac5_X_necessary`),
  not sufficient.

  THE ENGINE INTERFACE (§11 defines it; the engine team builds it
  in this same round — NO held-out code exists in `engine/` at the
  time of writing, verified by grep; the verification probe
  `research/proof-verification/probe-round5.py` P5 asserts the
  same absence). The Lean model is grounded in the engine's
  existing structures and must match what the engine outputs:
  * a task's SCHEMA is its rule KINDS in canonical order
    (`engine/program.py: RULE_KINDS`, 11 kinds: count, percentage,
    mixed, equal_division, adjacency_ban, adjacency_require,
    position, symmetry, tiling, exclusion, construction);
    a rule is its kind + its parameters, so two tasks share a
    schema iff they share rule kinds, whatever their parameters;
  * the engine MUST output, per run: the issued family F, the
    held-out family Hf (same size as F), the model's per-task
    scores on both, and the per-task audit gains on F; the family
    gain is the SUM of per-task gains (`ac5FamGain`), matching the
    bundle convention (9 tasks → gain in [0,9]);
  * the engine MUST check schema-disjointness
    (`ac5SchemaDisjoint`, decidable, checker proved correct) and
    report it; a run whose families are not schema-disjoint does
    not satisfy the protocol, and the single-schema theorem does
    not apply to it.
  If the engine implements a different schema notion or a different
  family-gain aggregation, §11 must be re-checked against it —
  the interface above is the contract.
-/

namespace AC

/-! ## §0. The joint object + decomposition (re-proved standalone). -/

/-- A model's joint state: shared latent factor `L`, capability-specific
    factors `spec i`, loadings `load i`. -/
structure ACState where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat

/-- Performance in capability `i`. -/
def acPerf (st : ACState) (i : Nat) : Rat := st.load i * st.L + st.spec i

/-- Joint score over a list of capability indices. -/
def acScore (st : ACState) (idxs : List Nat) : Rat := (idxs.map (acPerf st)).sum

/-- Total loading / total specific factor of a list. -/
def acLoadSum (st : ACState) (idxs : List Nat) : Rat := (idxs.map st.load).sum
def acSpecSum (st : ACState) (idxs : List Nat) : Rat := (idxs.map st.spec).sum

/-- The bundle: all nine capabilities together, ONE joint object. -/
def acBundle : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The JOINT score. -/
def acJ (st : ACState) : Rat := acScore st acBundle

/-- JOINT DECOMPOSITION: a joint score over any list is its total
    loading times L plus its total specific factor. -/
theorem acScore_decomp (st : ACState) (idxs : List Nat) :
    acScore st idxs = acLoadSum st idxs * st.L + acSpecSum st idxs := by
  induction idxs with
  | nil => simp only [acScore, acLoadSum, acSpecSum, List.map_nil, List.sum_nil]; grind
  | cons i idxs ih =>
    simp only [acScore, acLoadSum, acSpecSum, List.map_cons, List.sum_cons, acPerf] at *
    rw [ih]
    grind
#print axioms acScore_decomp

/-- The total loading of a list is 0 when every loading in it is 0. -/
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

/-- If every loading in the list is 1, the total loading is the length. -/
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

/-- The total specific factor of a list is non-negative when every
    specific factor in the list is. -/
theorem acSpecSum_nonneg (st : ACState) (idxs : List Nat)
    (h : ∀ i ∈ idxs, 0 ≤ st.spec i) :
    0 ≤ acSpecSum st idxs := by
  induction idxs with
  | nil => simp [acSpecSum]
  | cons i idxs ih =>
    simp only [acSpecSum, List.map_cons, List.sum_cons] at *
    have hi : 0 ≤ st.spec i := h i (by simp)
    have hr : ∀ j ∈ idxs, 0 ≤ st.spec j := fun j hj => h j (by simp [hj])
    grind
#print axioms acSpecSum_nonneg

/-- The total specific factor of a list is at most length × ε when
    every specific factor in the list is at most ε. -/
theorem acSpecSum_le (st : ACState) (idxs : List Nat) (ε : Rat)
    (h : ∀ i ∈ idxs, st.spec i ≤ ε) :
    acSpecSum st idxs ≤ (idxs.length : Rat) * ε := by
  induction idxs with
  | nil => simp [acSpecSum]
  | cons i idxs ih =>
    simp only [acSpecSum, List.map_cons, List.sum_cons] at *
    have hi : st.spec i ≤ ε := h i (by simp)
    have hr : ∀ j ∈ idxs, st.spec j ≤ ε := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.length_cons]
    push_cast
    grind
#print axioms acSpecSum_le

/-- Pointwise ≤ gives sum ≤. -/
theorem ac_map_sum_le_map (f g : Nat → Rat) (idxs : List Nat)
    (h : ∀ i ∈ idxs, f i ≤ g i) :
    (idxs.map f).sum ≤ (idxs.map g).sum := by
  induction idxs with
  | nil => simp
  | cons i idxs ih =>
    have hi : f i ≤ g i := h i (by simp)
    have hr : ∀ j ∈ idxs, f j ≤ g j := fun j hj => h j (by simp [hj])
    have ih2 := ih hr
    simp only [List.map_cons, List.sum_cons]
    grind
#print axioms ac_map_sum_le_map

/-- A sum of constant terms is length × the constant. -/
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

/-- The total specific factor of the bundle when every specific factor
    is the constant `c`. -/
theorem acSpecSum_const_state (L c : Rat) (load : Nat → Rat) :
    acSpecSum ⟨L, fun _ => c, load⟩ acBundle = 9 * c := by
  have hh := ac_map_const_sum (fun _ : Nat => c) acBundle c (fun i _ => rfl)
  have hlen : (acBundle.length : Rat) = 9 := by simp [acBundle]
  rw [hlen] at hh
  show (acBundle.map (fun _ => c)).sum = 9 * c
  exact hh
#print axioms acSpecSum_const_state

/-- Joint score of a unit-loaded model with constant specific factor. -/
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

/-- Joint score of a shortcut (load-0) state with constant specific
    factor: the L term vanishes. -/
theorem acJ_const_load_zero (L c : Rat) :
    acJ ⟨L, fun _ => c, fun _ => 0⟩ = 9 * c := by
  have hd := acScore_decomp ⟨L, fun _ => c, fun _ => 0⟩ acBundle
  have hW := acLoadSum_eq_zero ⟨L, fun _ => c, fun _ => 0⟩ acBundle (fun i _ => rfl)
  have hS := acSpecSum_const_state L c (fun _ => 0)
  show acScore ⟨L, fun _ => c, fun _ => 0⟩ acBundle = 9 * c
  rw [hd, hW, hS]
  grind
#print axioms acJ_const_load_zero

/-- JOINT BOUND, GENERAL: the joint score pins the LOADED latent
    factor `W * L` within 9·ε. Division-free. -/
theorem ac_joint_bound_general (st : ACState) (ε : Rat)
    (hspec : ∀ i ∈ acBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    acJ st - 9 * ε ≤ acLoadSum st acBundle * st.L ∧
    acLoadSum st acBundle * st.L ≤ acJ st := by
  have hdec : acJ st = acLoadSum st acBundle * st.L + acSpecSum st acBundle :=
    acScore_decomp st acBundle
  have hS0 := acSpecSum_nonneg st acBundle (fun i hi => (hspec i hi).1)
  have hS9 := acSpecSum_le st acBundle ε (fun i hi => (hspec i hi).2)
  have hlenR : (acBundle.length : Rat) = 9 := by simp [acBundle]
  rw [hlenR] at hS9
  grind
#print axioms ac_joint_bound_general

/-- JOINT BOUND, UNIT LOADINGS: the old conditional form, re-proved
    standalone (the base the audit version improves on). -/
theorem ac_joint_bound_unit (st : ACState) (ε : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hspec : ∀ i ∈ acBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε) :
    acJ st - 9 * ε ≤ 9 * st.L ∧ 9 * st.L ≤ acJ st := by
  have hgen := ac_joint_bound_general st ε hspec
  have hW := acLoadSum_unit st acBundle hload
  have hlenR : (acBundle.length : Rat) = 9 := by simp [acBundle]
  rw [hlenR] at hW
  grind
#print axioms ac_joint_bound_unit

/-- JOINT DECOMPOSITION, UNIT LOADINGS: the workhorse — J = 9L + spec-sum. -/
theorem acJ_decomp_unit (st : ACState)
    (hload : ∀ i ∈ acBundle, st.load i = 1) :
    acJ st = 9 * st.L + acSpecSum st acBundle := by
  have hd := acScore_decomp st acBundle
  have hW := acLoadSum_unit st acBundle hload
  have hlen : (acBundle.length : Rat) = 9 := by simp [acBundle]
  rw [hlen] at hW
  show acScore st acBundle = 9 * st.L + acSpecSum st acBundle
  rw [hd, hW]
#print axioms acJ_decomp_unit

/-! ## §1. Tasks and freshness. -/

/-- A task: its rule set and its ideal drawing. Freshness is about
    these two fields — the task is fresh iff neither its rules nor
    its ideal occur in the memorized set. -/
structure ACTask where
  rules : List Nat
  ideal : List Nat

/-- FRESH: the task is not a member of the memorized set M. -/
def acFresh (t : ACTask) (M : List ACTask) : Prop := t ∉ M

/-- A fresh task differs from every memorized task. -/
theorem ac_fresh_ne {t : ACTask} {M : List ACTask} (h : acFresh t M)
    (m : ACTask) (hm : m ∈ M) :
    t ≠ m := by
  intro heq
  exact h (by rw [heq]; exact hm)
#print axioms ac_fresh_ne

/-- A fresh task differs from every memorized task in its rule set
    or in its ideal drawing — freshness is about the rules/ideal,
    as specified. -/
theorem ac_fresh_fields {t m : ACTask} (h : t ≠ m) :
    t.rules ≠ m.rules ∨ t.ideal ≠ m.ideal := by
  by_cases hr : t.rules = m.rules
  · by_cases hi : t.ideal = m.ideal
    · exfalso
      apply h
      obtain ⟨r, d⟩ := t
      obtain ⟨r', d'⟩ := m
      dsimp only at hr hi
      rw [hr, hi]
    · exact Or.inr hi
  · exact Or.inl hr
#print axioms ac_fresh_fields

/-! ## §2. Shortcut baselines and audit soundness. -/

/-- The greedy-local baseline's specific factors on a task: a function
    of the task (its local constraints). Abstract: ANY function of
    (task, capability). The locality — that the engine's greedy
    baseline sees ONLY local constraints — is NOT proved here; it is
    the verification team's check on the engine code (see header). -/
def acGreedyState (gspec : ACTask → Nat → Rat) (t : ACTask) : ACState :=
  ⟨0, gspec t, fun _ => 0⟩

/-- The template baseline's specific factors: a FIXED function of the
    capability only, independent of the task's rules — it takes no
    task argument at all. -/
def acTemplateState (tspec : Nat → Rat) : ACState :=
  ⟨0, tspec, fun _ => 0⟩

/-- The greedy baseline's joint score on a task. -/
def acGreedyScore (gspec : ACTask → Nat → Rat) (t : ACTask) : Rat :=
  acJ (acGreedyState gspec t)

/-- The template baseline's joint score (task-independent by
    construction). -/
def acTemplateScore (tspec : Nat → Rat) : Rat :=
  acJ (acTemplateState tspec)

/-- The template score, viewed as a function of the task — constant,
    because the template never looks at the task. (The task argument
    is `_t`: unused by design; that IS the content.) -/
def acTemplateScoreOn (tspec : Nat → Rat) (_t : ACTask) : Rat :=
  acJ (acTemplateState tspec)

/-- THE AUDIT GAIN: the best shortcut baseline's score on the task —
    the larger of the greedy and template scores, exactly the concrete
    audit's definition (research/shortcut_audit_reference.py:
    audit_gain = max(greedy_score, template_score)). Written as an
    if-then-else because core Lean 4.36.0 has no generic `max` lemmas
    for `Rat`; it IS the max of the two scores. -/
def acAuditGain (gspec : ACTask → Nat → Rat) (tspec : Nat → Rat)
    (t : ACTask) : Rat :=
  if acTemplateScore tspec ≤ acGreedyScore gspec t then acGreedyScore gspec t
  else acTemplateScore tspec

/-- SOUNDNESS, CORE: a shortcut (load-0) state's joint score is its
    total specific factor — no L term at all. -/
theorem ac_shortcut_J_eq_spec (st : ACState) (hload : ∀ i, st.load i = 0) :
    acJ st = acSpecSum st acBundle := by
  have hdec := acScore_decomp st acBundle
  have hW := acLoadSum_eq_zero st acBundle (fun i _ => hload i)
  show acScore st acBundle = acSpecSum st acBundle
  rw [hdec, hW]
  grind
#print axioms ac_shortcut_J_eq_spec

/-- SOUNDNESS: a shortcut state's joint score does not depend on L —
    changing L changes nothing. -/
theorem ac_shortcut_J_indep_L (spec : Nat → Rat) (L₁ L₂ : Rat) :
    acJ ⟨L₁, spec, fun _ => 0⟩ = acJ ⟨L₂, spec, fun _ => 0⟩ := by
  have e1 := ac_shortcut_J_eq_spec ⟨L₁, spec, fun _ => 0⟩ (fun _ => rfl)
  have e2 := ac_shortcut_J_eq_spec ⟨L₂, spec, fun _ => 0⟩ (fun _ => rfl)
  rw [e1, e2]
  rfl
#print axioms ac_shortcut_J_indep_L

/-- The greedy baseline's score does not load on L: any L gives the
    same score. -/
theorem ac_greedy_score_indep_L (gspec : ACTask → Nat → Rat)
    (t : ACTask) (L : Rat) :
    acJ ⟨L, gspec t, fun _ => 0⟩ = acGreedyScore gspec t :=
  ac_shortcut_J_indep_L (gspec t) L 0
#print axioms ac_greedy_score_indep_L

/-- The template baseline's score does not load on L. -/
theorem ac_template_score_indep_L (tspec : Nat → Rat) (L : Rat) :
    acJ ⟨L, tspec, fun _ => 0⟩ = acTemplateScore tspec :=
  ac_shortcut_J_indep_L tspec L 0
#print axioms ac_template_score_indep_L

/-- The template baseline's score does not depend on the task at all
    — it is the same on every task, because the template never reads
    the task's rules. -/
theorem ac_template_score_indep_task (tspec : Nat → Rat)
    (t₁ t₂ : ACTask) :
    acTemplateScoreOn tspec t₁ = acTemplateScoreOn tspec t₂ :=
  rfl
#print axioms ac_template_score_indep_task

/-- The non-L part of ANY model's joint score IS exactly the joint
    score of the load-0 state with the same spec: the audit measures
    exactly the part of the score that is not L. -/
theorem ac_spec_part_is_shortcut (st : ACState)
    (hload : ∀ i ∈ acBundle, st.load i = 1) :
    acJ st = 9 * st.L + acJ ⟨0, st.spec, fun _ => 0⟩ := by
  have hdec := acJ_decomp_unit st hload
  have hsh : acJ ⟨0, st.spec, fun _ => 0⟩ = acSpecSum st acBundle :=
    ac_shortcut_J_eq_spec _ (fun _ => rfl)
  rw [hdec, ← hsh]
#print axioms ac_spec_part_is_shortcut

/-- The audit gain dominates the greedy baseline's score. -/
theorem ac_audit_gain_ge_greedy (gspec : ACTask → Nat → Rat)
    (tspec : Nat → Rat) (t : ACTask) :
    acGreedyScore gspec t ≤ acAuditGain gspec tspec t := by
  unfold acAuditGain
  split <;> grind
#print axioms ac_audit_gain_ge_greedy

/-- The audit gain dominates the template baseline's score. -/
theorem ac_audit_gain_ge_template (gspec : ACTask → Nat → Rat)
    (tspec : Nat → Rat) (t : ACTask) :
    acTemplateScore tspec ≤ acAuditGain gspec tspec t := by
  unfold acAuditGain
  split <;> grind
#print axioms ac_audit_gain_ge_template

/-- DOMINANCE, GREEDY: the audit gain is an upper bound on EVERY
    load-0 strategy whose per-capability spec is bounded by the
    greedy baseline's — no local strategy beats the measured gain
    without loading on L. -/
theorem ac_audit_gain_dominates_greedy (gspec : ACTask → Nat → Rat)
    (tspec : Nat → Rat) (t : ACTask) (s : ACState)
    (hload : ∀ i, s.load i = 0)
    (hle : ∀ i ∈ acBundle, s.spec i ≤ gspec t i) :
    acJ s ≤ acAuditGain gspec tspec t := by
  have hs : acJ s = acSpecSum s acBundle := ac_shortcut_J_eq_spec s hload
  have hg : acGreedyScore gspec t = acSpecSum (acGreedyState gspec t) acBundle :=
    ac_shortcut_J_eq_spec _ (fun _ => rfl)
  have hle2 : acSpecSum s acBundle ≤ acSpecSum (acGreedyState gspec t) acBundle := by
    show (acBundle.map s.spec).sum ≤ (acBundle.map (gspec t)).sum
    exact ac_map_sum_le_map _ _ _ hle
  have hge := ac_audit_gain_ge_greedy gspec tspec t
  grind
#print axioms ac_audit_gain_dominates_greedy

/-- DOMINANCE, TEMPLATE: the same for the template baseline. -/
theorem ac_audit_gain_dominates_template (gspec : ACTask → Nat → Rat)
    (tspec : Nat → Rat) (t : ACTask) (s : ACState)
    (hload : ∀ i, s.load i = 0)
    (hle : ∀ i ∈ acBundle, s.spec i ≤ tspec i) :
    acJ s ≤ acAuditGain gspec tspec t := by
  have hs : acJ s = acSpecSum s acBundle := ac_shortcut_J_eq_spec s hload
  have ht : acTemplateScore tspec = acSpecSum (acTemplateState tspec) acBundle :=
    ac_shortcut_J_eq_spec _ (fun _ => rfl)
  have hle2 : acSpecSum s acBundle ≤ acSpecSum (acTemplateState tspec) acBundle := by
    show (acBundle.map s.spec).sum ≤ (acBundle.map tspec).sum
    exact ac_map_sum_le_map _ _ _ hle
  have hge := ac_audit_gain_ge_template gspec tspec t
  grind
#print axioms ac_audit_gain_dominates_template

/-! ## §3. The conditional form, audit-enforced — the headline. -/

/-- CONDITIONAL PIN, AUDIT-ENFORCED, FINAL: under unit loads +
    Fresh(t) + audit-completeness on fresh tasks (Fresh → the model's
    total spec is at most the audit gain) + gain ≤ ε + specs ≥ 0,
    the joint score pins 9·L within ε: J − ε ≤ 9L ≤ J. That is L
    within ε/9 — tighter than the old 9ε bound on 9L, because the
    audit bounds the TOTAL spec, not each capability. Freshness is
    load-bearing: `hcover` is applied to `hfresh`. -/
theorem ac_audit_conditional (st : ACState)
    (gspec : ACTask → Nat → Rat) (tspec : Nat → Rat)
    (t : ACTask) (M : List ACTask) (ε : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hfresh : acFresh t M)
    (hcover : acFresh t M → acSpecSum st acBundle ≤ acAuditGain gspec tspec t)
    (hgain : acAuditGain gspec tspec t ≤ ε)
    (hspec0 : ∀ i ∈ acBundle, 0 ≤ st.spec i) :
    acJ st - ε ≤ 9 * st.L ∧ 9 * st.L ≤ acJ st := by
  have hdec := acJ_decomp_unit st hload
  have hcov := hcover hfresh
  have hS0 := acSpecSum_nonneg st acBundle hspec0
  constructor <;> grind
#print axioms ac_audit_conditional

/-- CONDITIONAL RANKING, AUDIT-ENFORCED, FINAL: under the same audit
    premises for both models, a joint gap strictly above ε ranks L
    correctly. -/
theorem ac_audit_ranking (st₁ st₂ : ACState)
    (gspec : ACTask → Nat → Rat) (tspec : Nat → Rat)
    (t : ACTask) (M : List ACTask) (ε : Rat)
    (hload₁ : ∀ i ∈ acBundle, st₁.load i = 1)
    (hload₂ : ∀ i ∈ acBundle, st₂.load i = 1)
    (hfresh : acFresh t M)
    (hcover₁ : acFresh t M → acSpecSum st₁ acBundle ≤ acAuditGain gspec tspec t)
    (hcover₂ : acFresh t M → acSpecSum st₂ acBundle ≤ acAuditGain gspec tspec t)
    (hgain : acAuditGain gspec tspec t ≤ ε)
    (hspec0₁ : ∀ i ∈ acBundle, 0 ≤ st₁.spec i)
    (hspec0₂ : ∀ i ∈ acBundle, 0 ≤ st₂.spec i)
    (hgap : acJ st₂ + ε < acJ st₁) :
    st₂.L < st₁.L := by
  have hb₁ := ac_audit_conditional st₁ gspec tspec t M ε hload₁ hfresh hcover₁ hgain hspec0₁
  have hb₂ := ac_audit_conditional st₂ gspec tspec t M ε hload₂ hfresh hcover₂ hgain hspec0₂
  grind
#print axioms ac_audit_ranking

/-- RESOLUTION IS EXACT, FINAL: the ε width on 9L cannot be improved.
    For EVERY u < ε (u ≥ 0) there are two models satisfying ALL audit
    premises — fresh task, audit-completeness, gain ≤ ε, specs ≥ 0 —
    with EQUAL joint scores and L differing by u/9. Behind one joint
    score the hidden L-gap can still be u/9; the pin's width ε is the
    content, and no tighter width follows from these premises alone. -/
theorem ac_audit_resolution_tight (ε u : Rat) (hu0 : 0 ≤ u) (hu : u < ε) :
    ∃ st₁ st₂ : ACState, ∃ gspec : ACTask → Nat → Rat, ∃ tspec : Nat → Rat,
      ∃ t : ACTask, ∃ M : List ACTask,
      (∀ i ∈ acBundle, st₁.load i = 1) ∧
      (∀ i ∈ acBundle, st₂.load i = 1) ∧
      acFresh t M ∧
      (acFresh t M → acSpecSum st₁ acBundle ≤ acAuditGain gspec tspec t) ∧
      (acFresh t M → acSpecSum st₂ acBundle ≤ acAuditGain gspec tspec t) ∧
      acAuditGain gspec tspec t ≤ ε ∧
      (∀ i ∈ acBundle, 0 ≤ st₁.spec i) ∧
      (∀ i ∈ acBundle, 0 ≤ st₂.spec i) ∧
      acJ st₁ = acJ st₂ ∧ st₂.L - st₁.L = u / 9 := by
  have hG : acAuditGain (fun _ _ => u / 9) (fun _ => 0) ⟨[], []⟩ = u := by
    have hg : acGreedyScore (fun _ _ => u / 9) ⟨[], []⟩ = u := by
      show acJ ⟨0, fun _ => u / 9, fun _ => 0⟩ = u
      rw [acJ_const_load_zero]
      grind
    have ht : acTemplateScore (fun _ => 0) = 0 := by
      show acJ ⟨0, fun _ => 0, fun _ => 0⟩ = 0
      rw [acJ_const_load_zero]
      grind
    unfold acAuditGain
    rw [hg, ht]
    split <;> grind
  have hS1 := acSpecSum_const_state (0 : Rat) (u / 9) (fun _ => 1)
  have hS2 := acSpecSum_const_state (u / 9) (0 : Rat) (fun _ => 1)
  refine ⟨⟨0, fun _ => u / 9, fun _ => 1⟩, ⟨u / 9, fun _ => 0, fun _ => 1⟩,
    fun _ _ => u / 9, fun _ => 0, ⟨[], []⟩, [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; rfl
  · simp [acFresh]
  · intro _
    rw [hG]
    rw [hS1]
    grind
  · intro _
    rw [hG]
    rw [hS2]
    grind
  · rw [hG]
    grind
  · intro i _
    show (0 : Rat) ≤ u / 9
    grind
  · intro i _
    show (0 : Rat) ≤ 0
    grind
  · rw [acJ_const_load_one, acJ_const_load_one]
    grind
  · show u / 9 - 0 = u / 9
    grind
#print axioms ac_audit_resolution_tight

/-! ## §4. Necessity: without a bounded audit gain, the pin fails. -/

/-- NECESSITY, FINAL: if the audit gain is NOT bounded, the pin
    fails. For EVERY N ≥ 0 there is a shortcut baseline, a model
    with L = 0, and a model with L = N — all three with the SAME
    joint score 9N — and the audit gain is exactly 9N. The audit
    does not hide this: it reports the large gain, flagging the task.
    A model whose score equals the shortcut baseline is flagged, not
    celebrated. -/
theorem ac_shortcut_mimics_high_L (N : Rat) (hN : 0 ≤ N) :
    ∃ st₀ st_hi : ACState, ∃ gspec : ACTask → Nat → Rat, ∃ tspec : Nat → Rat,
      ∃ t : ACTask,
      st₀.L = 0 ∧ st_hi.L = N ∧
      (∀ i ∈ acBundle, st₀.load i = 1) ∧
      (∀ i ∈ acBundle, st_hi.load i = 1) ∧
      acJ st₀ = acJ st_hi ∧ acJ st₀ = 9 * N ∧
      acAuditGain gspec tspec t = 9 * N := by
  refine ⟨⟨0, fun _ => N, fun _ => 1⟩, ⟨N, fun _ => 0, fun _ => 1⟩,
    fun _ _ => 0, fun _ => N, ⟨[], []⟩, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _; rfl
  · rw [acJ_const_load_one, acJ_const_load_one]
    grind
  · rw [acJ_const_load_one]
    grind
  · show (if acTemplateScore (fun _ => N) ≤ acGreedyScore (fun _ _ => 0) ⟨[], []⟩
      then acGreedyScore (fun _ _ => 0) ⟨[], []⟩
      else acTemplateScore (fun _ => N)) = 9 * N
    have hg : acGreedyScore (fun _ _ => 0) ⟨[], []⟩ = 0 := by
      show acJ ⟨0, fun _ => 0, fun _ => 0⟩ = 0
      rw [acJ_const_load_zero]
      grind
    have ht : acTemplateScore (fun _ => N) = 9 * N := by
      show acJ ⟨0, fun _ => N, fun _ => 0⟩ = 9 * N
      exact acJ_const_load_zero 0 N
    rw [hg, ht]
    split <;> grind
#print axioms ac_shortcut_mimics_high_L

/-- FLAG RULE, FINAL: a model whose joint score is at or below the
    audit gain g has 9L ≤ g — small L when g is small. This is the
    formal content of the engine's flag rule ("no better than
    shortcut"): scoring at the baseline certifies a LOW latent
    level, not a high one. -/
theorem ac_flag_low_L (st : ACState) (g : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hspec0 : ∀ i ∈ acBundle, 0 ≤ st.spec i)
    (hJ : acJ st ≤ g) :
    9 * st.L ≤ g := by
  have hdec := acJ_decomp_unit st hload
  have hS0 := acSpecSum_nonneg st acBundle hspec0
  grind
#print axioms ac_flag_low_L

/-! ## §5. The literal task-specified form — and why the audit is
    redundant in it. -/

/-- LITERAL FORM, FINAL — with the honesty note: unit loads + specs
    in [0,ε] + Fresh + g ≤ ε pins 9L within 9ε, but this follows from
    the OLD bound (`ac_joint_bound_unit`) alone. Fresh and g are
    REDUNDANT premises here (marked `_`). The audit's contribution
    is §3, where it REPLACES the per-cap spec bound — the premise
    the old form assumed and never checked — not where it decorates
    a proof that already works without it. -/
theorem ac_audit_conditional_spec (st : ACState)
    (gspec : ACTask → Nat → Rat) (tspec : Nat → Rat)
    (t : ACTask) (M : List ACTask) (ε : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hspec : ∀ i ∈ acBundle, 0 ≤ st.spec i ∧ st.spec i ≤ ε)
    (_hfresh : acFresh t M)
    (_hgain : acAuditGain gspec tspec t ≤ ε) :
    acJ st - 9 * ε ≤ 9 * st.L ∧ 9 * st.L ≤ acJ st :=
  ac_joint_bound_unit st ε hload hspec
#print axioms ac_audit_conditional_spec

/-! ## §6. Empirical status (axioms used by NO theorem). -/

/-- A real model's data: its latent state, its program scores, and
    the empirical quantities the audit-enforced theorems would need:
    `eps` (the gain bound), `gain` (the audit's measured gain on the
    task), `task` and `memorized` (the freshness check). -/
structure ACRealModel where
  L : Rat
  spec : Nat → Rat
  load : Nat → Rat
  perf : Nat → Rat
  eps : Rat
  gain : Rat
  task : ACTask
  memorized : List ACTask

/-- Empirical premise (NOT proved, NOT an axiom): real performance decomposes additively
    with loadings into the shared factor plus specific factors.
    NOT used by any theorem. -/
def ac_emp1_additive : Prop := ∀ (m : ACRealModel) (i : Nat),
  m.perf i = m.load i * m.L + m.spec i

/-- Empirical premise (NOT proved, NOT an axiom): the audit is COMPLETE on fresh tasks —
    on a task outside the memorized set, the model's total specific
    factor is at most the audit gain. This is the bridge premise of
    `ac_audit_conditional`; its truth is a verification question
    about the engine's baselines, not a theorem. NOT used by any
    theorem. -/
def ac_emp2_audit_complete : Prop := ∀ (m : ACRealModel),
  acFresh m.task m.memorized →
    (acBundle.map m.spec).sum ≤ m.gain

/-- Empirical premise (NOT proved, NOT an axiom): real loadings on the bundle are 1.
    NOT used by any theorem. -/
def ac_emp3_unit_loads : Prop := ∀ (m : ACRealModel),
  ∀ i ∈ acBundle, m.load i = 1

/-- Empirical premise (NOT proved, NOT an axiom): on a fresh task the audit gain is bounded
    by ε. NOT used by any theorem. -/
def ac_emp4_gain_bounded : Prop := ∀ (m : ACRealModel),
  acFresh m.task m.memorized → m.gain ≤ m.eps

/-- Empirical premise (NOT proved, NOT an axiom): the engine generates fresh tasks — the
    task is outside the memorized set. NOT used by any theorem. -/
def ac_emp5_fresh : Prop := ∀ (m : ACRealModel),
  acFresh m.task m.memorized

/-- The audit-completeness axiom has content: a model violating it
    exists (specific factor 100 on every capability, gain 1, fresh
    task). -/
theorem ac_emp2_has_content :
    ∃ (m : ACRealModel),
      ¬ (acFresh m.task m.memorized →
        (acBundle.map m.spec).sum ≤ m.gain) := by
  refine ⟨⟨0, fun _ => 100, fun _ => 1, fun _ => 0, 1, 1, ⟨[], []⟩, []⟩, ?_⟩
  intro h
  have h1 := h (by simp [acFresh])
  have hsum : (acBundle.map (fun _ : Nat => (100 : Rat))).sum = 9 * 100 :=
    ac_map_const_sum _ _ _ (fun i _ => rfl)
  rw [hsum] at h1
  grind
#print axioms ac_emp2_has_content

/-- The freshness axiom has content: a model violating it exists
    (its task IS in the memorized set). -/
theorem ac_emp5_has_content :
    ∃ (m : ACRealModel), ¬ acFresh m.task m.memorized := by
  refine ⟨⟨0, fun _ => 0, fun _ => 1, fun _ => 0, 1, 1, ⟨[], []⟩, [⟨[], []⟩]⟩, ?_⟩
  intro h
  exact h (by simp)
#print axioms ac_emp5_has_content

/-! ## §7. ROUND 4 — the restated proof target (option b).

    The Round 3 target — "the audit output IS the premise" — is
    REFUTED (R18b). The restatement below takes option (b): the
    conditional names the additional checkable premise X
    explicitly, and proves X is checkable from the audit output
    plus a stated finite check. `hcover` is NOT smuggled back:
    no theorem in §§7–9 assumes Fresh → spec-sum ≤ gain, and the
    old hcover form (`ac_audit_conditional`) is kept untouched
    above as a true conditional, superseded as the deliverable
    target, not refuted.

    THE MODEL. A solver σ is its per-task score function
    (`ACTask → Rat`): the measured number the engine reports for
    that solver on that task. An ISSUED family F and a HELD-OUT
    family Hf are finite lists of tasks. L is DEFINED as held-out
    performance and spec as issued-minus-held-out (the project's
    own §R17 formalisation). The CHECKABLE PREMISE X is
    `0 ≤ measured-spec ≤ g`, where g is the audit gain. The
    finite check is: run σ on F and on Hf (both finite), compute
    the two sums, subtract, compare with g — exactly the checker
    `acCheckX`, proved correct by `acCheckX_iff`. The audit gain's
    only job is to supply the threshold g.
-/

/-- Family score: a solver's total over a finite family of tasks. -/
def acFamScore (σ : ACTask → Rat) (fam : List ACTask) : Rat := (fam.map σ).sum

/-- Family score over K copies of one task. -/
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

/-- Family score of a constant solver: length × the constant. -/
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

/-- The MEASURED shortcut advantage: issued-family total minus
    held-out-family total. Both totals are measured numbers. -/
def acMeasuredSpec (σ : ACTask → Rat) (F Hf : List ACTask) : Rat :=
  acFamScore σ F - acFamScore σ Hf

/-- The MEASURED latent level: the held-out total (9L in bundle
    units — see `ac_family_ac_bridge`). -/
def acMeasuredL (σ : ACTask → Rat) (Hf : List ACTask) : Rat :=
  acFamScore σ Hf

/-- THE CHECKABLE PREMISE X, as a Bool: decide it from the two
    finite family scores and the audit gain g. The finite check
    is: run σ on F and on Hf, compute the sums, subtract, compare. -/
def acCheckX (σ : ACTask → Rat) (F Hf : List ACTask) (g : Rat) : Bool :=
  decide (0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ g)

/-- X IS CHECKABLE: the checker returns true exactly when X holds.
    This is the proof that the restated premise is decidable from
    the audit output (g) plus the stated finite check (the two
    family scores) — no uncheckable assumption is involved. -/
theorem acCheckX_iff (σ : ACTask → Rat) (F Hf : List ACTask) (g : Rat) :
    acCheckX σ F Hf g = true ↔
    0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ g := by
  unfold acCheckX
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; exact decide_eq_true h
#print axioms acCheckX_iff

/-- RESTATED PIN, FINAL (option b): IF the audit gain is bounded
    by ε AND the checkable premise X holds (measured spec between
    0 and the audit gain), THEN the issued total pins the
    held-out total within ε. The audit output (g) supplies the
    threshold; the finite check supplies X; nothing uncheckable
    is assumed. -/
theorem ac_restated_pin (σ : ACTask → Rat) (F Hf : List ACTask)
    (g ε : Rat)
    (hgain : g ≤ ε)
    (hX : 0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ g) :
    acFamScore σ F - ε ≤ acMeasuredL σ Hf ∧
    acMeasuredL σ Hf ≤ acFamScore σ F := by
  have hspec : acMeasuredSpec σ F Hf =
      acFamScore σ F - acFamScore σ Hf := rfl
  have hL : acMeasuredL σ Hf = acFamScore σ Hf := rfl
  rw [hspec] at hX
  rw [hL] at ⊢
  constructor <;> grind
#print axioms ac_restated_pin

/-- RESTATED RANKING, FINAL: under the same audit bound and the
    checkable premise for both solvers, an issued-total gap
    strictly above ε ranks the held-out totals correctly. -/
theorem ac_restated_ranking (σ₁ σ₂ : ACTask → Rat) (F Hf : List ACTask)
    (g ε : Rat)
    (hgain : g ≤ ε)
    (hX₁ : 0 ≤ acMeasuredSpec σ₁ F Hf ∧ acMeasuredSpec σ₁ F Hf ≤ g)
    (hX₂ : 0 ≤ acMeasuredSpec σ₂ F Hf ∧ acMeasuredSpec σ₂ F Hf ≤ g)
    (hgap : acFamScore σ₂ F + ε < acFamScore σ₁ F) :
    acMeasuredL σ₂ Hf < acMeasuredL σ₁ Hf := by
  have p₁ := ac_restated_pin σ₁ F Hf g ε hgain hX₁
  have p₂ := ac_restated_pin σ₂ F Hf g ε hgain hX₂
  have hL₁ : acMeasuredL σ₁ Hf = acFamScore σ₁ Hf := rfl
  have hL₂ : acMeasuredL σ₂ Hf = acFamScore σ₂ Hf := rfl
  rw [hL₁] at p₁ ⊢
  rw [hL₂] at p₂ ⊢
  grind
#print axioms ac_restated_ranking

/-- FLAG, MEASURED FORM: a measured spec above ε BREAKS the pin —
    the lower pin bound fails. This is the operational flag: the
    checker reporting measured-spec > ε means "not pinned", and
    the failure is proved, not asserted. -/
theorem ac_spec_above_eps_breaks_pin (σ : ACTask → Rat)
    (F Hf : List ACTask) (ε : Rat)
    (h : ε < acMeasuredSpec σ F Hf) :
    ¬ (acFamScore σ F - ε ≤ acMeasuredL σ Hf) := by
  have hspec : acMeasuredSpec σ F Hf =
      acFamScore σ F - acFamScore σ Hf := rfl
  have hL : acMeasuredL σ Hf = acFamScore σ Hf := rfl
  rw [hspec] at h
  rw [hL]
  intro hc
  grind
#print axioms ac_spec_above_eps_breaks_pin

/-- R18a, REPRODUCED (CONFIRMED): the audit gain is a FREE
    PARAMETER. For every G ≥ 0 there are baselines and a task
    with gain exactly G. The gain takes no model argument, so it
    carries no information about any model — which is why the
    restated pin needs the model-dependent premise X. -/
theorem ac_gain_free_parameter (G : Rat) (hG : 0 ≤ G) :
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
#print axioms ac_gain_free_parameter

/-- R18b, GENERALISED (CONFIRMED): the audit output ALONE pins
    NOTHING. For EVERY audit gain g ≥ 0 and EVERY gap K there are
    two solvers with EQUAL issued totals whose held-out totals
    differ by exactly K — behind one joint score and one audit
    output, the hidden L-gap is any natural number. The audit
    gain is exhibited alongside (it takes the value g), so no
    audit-only premise — at any gain value, not just gain 0 —
    can pin L. This is the impossibility proof that no
    audit-output-only restatement can do better than option (b). -/
theorem ac_audit_output_pins_nothing (K : Nat) (g : Rat) (hg : 0 ≤ g) :
    ∃ σ₁ σ₂ : ACTask → Rat, ∃ F Hf : List ACTask,
    ∃ gspec : ACTask → Nat → Rat, ∃ tspec : Nat → Rat, ∃ t : ACTask,
      acAuditGain gspec tspec t = g ∧
      acFamScore σ₁ F = acFamScore σ₂ F ∧
      acFamScore σ₁ Hf - acFamScore σ₂ Hf = (K : Rat) := by
  obtain ⟨gspec, tspec, t, hgain⟩ := ac_gain_free_parameter g hg
  have hF : acFamScore (fun u => if u.rules = [] then (1 : Rat) else 0)
      (List.replicate K ⟨[], []⟩) = (K : Rat) := by
    rw [acFamScore_replicate]; simp
  have hF1 : acFamScore (fun _ => (1 : Rat))
      (List.replicate K ⟨[], []⟩) = (K : Rat) := by
    rw [acFamScore_replicate]; simp
  have hH1 : acFamScore (fun _ => (1 : Rat))
      (List.replicate K ⟨[0], []⟩) = (K : Rat) := by
    rw [acFamScore_replicate]; simp
  have hH : acFamScore (fun u => if u.rules = [] then (1 : Rat) else 0)
      (List.replicate K ⟨[0], []⟩) = 0 := by
    rw [acFamScore_replicate]
    have hne : ([0] : List Nat) ≠ [] := by decide
    simp [hne]
  refine ⟨fun _ => 1, fun u => if u.rules = [] then (1 : Rat) else 0,
    List.replicate K ⟨[], []⟩, List.replicate K ⟨[0], []⟩,
    gspec, tspec, t, hgain, ?_, ?_⟩
  · rw [hF1, hF]
  · rw [hH1, hH]; grind
#print axioms ac_audit_output_pins_nothing

/-! ## §8. Answers to the supporting refutations.

    Each refutation below is CONFIRMED by a Lean theorem (its
    witness reproduced in blue's own model) and then ANSWERED by
    pointing at the exact place the restatement (§7) removes the
    refuted inference. The restated pin uses neither dominance
    nor any baseline-subtraction, and its only model-dependent
    premise is the checkable X.
-/

/-- Joint score of a load-0 baseline with spec function `spec`. -/
def acBaselineJoint (spec : Nat → Rat) : Rat :=
  acSpecSum ⟨0, spec, fun _ => 0⟩ acBundle

/-- Gain over a FINITE LIST of baselines: the max joint score.
    The two-baseline `acAuditGain` is the 2-element case (see
    `acGainList_two`). The list form absorbs any strengthened
    baseline set: strengthening the audit is adding elements. -/
def acGainList (B : List (Nat → Rat)) : Rat :=
  List.foldr max 0 (B.map acBaselineJoint)

/-- A foldr-max is at least every element of its list. -/
theorem acFoldrMax_ge_of_mem {x : Rat} {l : List Rat} (h : x ∈ l) :
    x ≤ List.foldr max 0 l := by
  induction l with
  | nil => exact absurd h (by simp)
  | cons a l ih =>
    rw [List.mem_cons] at h
    show x ≤ max a (List.foldr max 0 l)
    rcases h with h | h
    · rw [← h]; grind
    · have h2 := ih h; grind
#print axioms acFoldrMax_ge_of_mem

/-- A foldr-max from 0 is non-negative. -/
theorem acFoldrMax_nonneg (l : List Rat) : 0 ≤ List.foldr max 0 l := by
  induction l with
  | nil => simp
  | cons a l ih => show (0 : Rat) ≤ max a (List.foldr max 0 l); grind
#print axioms acFoldrMax_nonneg

/-- The list gain is non-negative. -/
theorem acGainList_nonneg (B : List (Nat → Rat)) : 0 ≤ acGainList B :=
  acFoldrMax_nonneg _
#print axioms acGainList_nonneg

/-- The list gain dominates every baseline in the list. -/
theorem acGainList_ge_of_mem (spec : Nat → Rat) (B : List (Nat → Rat))
    (h : spec ∈ B) : acBaselineJoint spec ≤ acGainList B := by
  apply acFoldrMax_ge_of_mem
  exact List.mem_map_of_mem h
#print axioms acGainList_ge_of_mem

/-- R18c/R17a, GENERALISED (CONFIRMED): NO finite baseline set is
    complete. For ANY finite list B of baselines there is a
    load-0 strategy (spec = gain/9 + 1 per capability) whose joint
    score is gain + 9, strictly above the gain. The audit
    dominates exactly what it measures, nothing more — and no
    finite strengthening of the baseline set can change that:
    the missed shortcut is always one step outside the list.
    Consequence for the restatement: the pin (§7) does NOT rest
    on dominance; it rests on X, which is checked for THIS model,
    not for all strategies. -/
theorem ac_no_finite_baseline_set_complete (B : List (Nat → Rat)) :
    ∃ spec : Nat → Rat, acGainList B < acBaselineJoint spec := by
  refine ⟨fun _ => acGainList B / 9 + 1, ?_⟩
  have hJ : acBaselineJoint (fun _ => acGainList B / 9 + 1) =
      9 * (acGainList B / 9 + 1) := by
    show acSpecSum ⟨0, fun _ => acGainList B / 9 + 1, fun _ => 0⟩ acBundle = _
    exact acSpecSum_const_state 0 (acGainList B / 9 + 1) (fun _ => 0)
  rw [hJ]
  grind
#print axioms ac_no_finite_baseline_set_complete

/-- The two-baseline gain IS the list gain (with non-negative
    baseline scores): `acGainList [gspec t, tspec]` equals
    `acAuditGain gspec tspec t`. -/
theorem acGainList_two (gspec : ACTask → Nat → Rat) (tspec : Nat → Rat)
    (t : ACTask)
    (hg0 : 0 ≤ acGreedyScore gspec t) (ht0 : 0 ≤ acTemplateScore tspec) :
    acGainList [gspec t, tspec] = acAuditGain gspec tspec t := by
  have hG : acBaselineJoint (gspec t) = acGreedyScore gspec t := by
    show acSpecSum ⟨0, gspec t, fun _ => 0⟩ acBundle = acJ (acGreedyState gspec t)
    exact (ac_shortcut_J_eq_spec _ (fun _ => rfl)).symm
  have hT : acBaselineJoint tspec = acTemplateScore tspec := by
    show acSpecSum ⟨0, tspec, fun _ => 0⟩ acBundle = acJ (acTemplateState tspec)
    exact (ac_shortcut_J_eq_spec _ (fun _ => rfl)).symm
  show max (acBaselineJoint (gspec t)) (max (acBaselineJoint tspec) 0) = _
  rw [hG, hT]
  unfold acAuditGain
  split <;> grind
#print axioms acGainList_two

/-- R17b, REPRODUCED (CONFIRMED): audit gain 0, UNBOUNDED measured
    spec. For EVERY K ≥ 1 there is a solver (issued K, held-out
    0 — the LastK shape: solves the issued family, nothing
    held-out) whose measured spec is K while the gain bound it is
    compared against is 0 — so X FAILS for it, and the restated
    pin correctly does NOT apply. The R17b witness is unpinned
    by the restatement, not by an extra assumption. -/
theorem ac_r17b_measured_spec_unpinned (K : Nat) (hK : 1 ≤ K) :
    ∃ σ : ACTask → Rat, ∃ F Hf : List ACTask,
      acFamScore σ F = (K : Rat) ∧ acFamScore σ Hf = 0 ∧
      ¬ (0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ 0) := by
  have hF : acFamScore (fun u => if u.rules = [] then (1 : Rat) else 0)
      (List.replicate K ⟨[], []⟩) = (K : Rat) := by
    rw [acFamScore_replicate]; simp
  have hH : acFamScore (fun u => if u.rules = [] then (1 : Rat) else 0)
      (List.replicate K ⟨[0], []⟩) = 0 := by
    rw [acFamScore_replicate]
    have hne : ([0] : List Nat) ≠ [] := by decide
    simp [hne]
  refine ⟨fun u => if u.rules = [] then (1 : Rat) else 0,
    List.replicate K ⟨[], []⟩, List.replicate K ⟨[0], []⟩, hF, hH, ?_⟩
  intro h
  obtain ⟨_, hhi⟩ := h
  have hspec : acMeasuredSpec (fun u => if u.rules = [] then (1 : Rat) else 0)
      (List.replicate K ⟨[], []⟩) (List.replicate K ⟨[0], []⟩) = (K : Rat) := by
    unfold acMeasuredSpec
    rw [hF, hH]; grind
  rw [hspec] at hhi
  have hK' : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
  grind
#print axioms ac_r17b_measured_spec_unpinned

/-- R17c, ANSWERED: schema advantage that transfers to the
    held-out family counts as L, not spec. If a solver scores
    the same on the issued and the held-out family, its measured
    spec is 0 — whatever schema it memorised is IN its held-out
    performance, i.e. in L by definition. Instance-freshness
    (t ∉ M) does not bound schema advantage; the held-out
    definition does not need it to: a schema that generalises to
    held-out tasks IS general ability under this definition. The
    residual — whether the held-out family is schema-disjoint
    from the issued family — is an engine design check (§10). -/
theorem ac_schema_lands_in_L (σ : ACTask → Rat) (F Hf : List ACTask)
    (h : acFamScore σ F = acFamScore σ Hf) :
    acMeasuredSpec σ F Hf = 0 := by
  unfold acMeasuredSpec
  rw [h]
  grind
#print axioms ac_schema_lands_in_L

/-- R17d, REPRODUCED (CONFIRMED): a baseline CAN load on L — in
    the family model, "loads on L" means a positive held-out
    score. The constant-1 solver scores its family's length on
    ANY non-empty held-out family. Subtracting such a baseline
    would subtract signal, not just shortcut — which is why the
    restated pin NEVER subtracts a baseline: the gain is used
    only as the threshold g in X (see `ac_pin_checkable`, whose
    proof contains no baseline subtraction). -/
theorem ac_baseline_can_load (Hf : List ACTask) (h : Hf ≠ []) :
    0 < acFamScore (fun _ => (1 : Rat)) Hf := by
  rw [acFamScore_const]
  have hlen : 0 < Hf.length := by
    cases Hf with
    | nil => exact absurd rfl h
    | cons a l => simp
  have hlenR : (0 : Rat) < (Hf.length : Rat) := by exact_mod_cast hlen
  grind
#print axioms ac_baseline_can_load

/-- R17f, REPRODUCED (CONFIRMED): the audit measures the TASK,
    not the method. Two baseline sets give gains 0 and 9 on their
    tasks while ONE fixed model state keeps joint score 900 in
    both. A high gain does not show the model cheated and a zero
    gain does not show it did not — so the restatement never
    infers cheating from the gain alone; the cheating verdict
    comes from X, the model's own measured advantage. -/
theorem ac_gain_is_task_property :
    ∃ gspec₁ : ACTask → Nat → Rat, ∃ tspec₁ : Nat → Rat, ∃ t₁ : ACTask,
    ∃ gspec₂ : ACTask → Nat → Rat, ∃ tspec₂ : Nat → Rat, ∃ t₂ : ACTask,
    ∃ st : ACState,
      acAuditGain gspec₁ tspec₁ t₁ = 0 ∧
      acAuditGain gspec₂ tspec₂ t₂ = 9 ∧ acJ st = 900 := by
  refine ⟨fun _ _ => 0, fun _ => 0, ⟨[], []⟩, fun _ _ => 1, fun _ => 0,
    ⟨[], []⟩, ⟨0, fun _ => 100, fun _ => 1⟩, ?_, ?_, ?_⟩
  · have hg : acGreedyScore (fun _ _ => (0 : Rat)) ⟨[], []⟩ = 0 := by
      show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
      rw [acJ_const_load_zero]; grind
    have ht : acTemplateScore (fun _ => (0 : Rat)) = 0 := by
      show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
      rw [acJ_const_load_zero]; grind
    unfold acAuditGain
    rw [hg, ht]
    split <;> grind
  · have hg : acGreedyScore (fun _ _ => (1 : Rat)) ⟨[], []⟩ = 9 := by
      show acJ ⟨0, fun _ => (1 : Rat), fun _ => 0⟩ = 9
      rw [acJ_const_load_zero]; grind
    have ht : acTemplateScore (fun _ => (0 : Rat)) = 0 := by
      show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
      rw [acJ_const_load_zero]; grind
    unfold acAuditGain
    rw [hg, ht]
    split <;> grind
  · rw [acJ_const_load_one]; grind
#print axioms ac_gain_is_task_property

/-- A solver is invariant under a task map π if relabelling tasks
    does not change its scores. -/
def acInvariant (σ : ACTask → Rat) (π : ACTask → ACTask) : Prop :=
  ∀ t, σ (π t) = σ t

/-- R17g, FIRST HALF: a structure-only (constant) solver is
    invariant under EVERY relabelling. -/
theorem ac_const_solver_invariant (c : Rat) (π : ACTask → ACTask) :
    acInvariant (fun _ => c) π := fun _ => rfl
#print axioms ac_const_solver_invariant

/-- R17g, SECOND HALF: a positional solver is NOT invariant — it
    scores 1 on one task and 0 on its relabelled twin. Shuffling
    removes the positional shortcut, not the schema: the
    distinction between the two solver kinds is formalisable,
    but which engine baseline is of which kind is an engine
    check (§10). -/
theorem ac_positional_solver_not_invariant :
    ∃ σ : ACTask → Rat, ∃ π : ACTask → ACTask, ¬ acInvariant σ π := by
  refine ⟨fun t => if t.rules = [] then (1 : Rat) else 0,
    fun t => if t.rules = [] then ⟨[0], []⟩ else
      if t.rules = [0] then ⟨[], []⟩ else t, ?_⟩
  intro hinv
  have h1 := hinv ⟨[], []⟩
  have hne : ([0] : List Nat) ≠ [] := by decide
  simp [hne] at h1
#print axioms ac_positional_solver_not_invariant

/-- R18d, REPRODUCED (CONFIRMED): the "greedy-local" baseline may
    READ THE IDEAL. Blue's `gspec` is an arbitrary function of
    the task — it takes the task, including its ideal drawing, as
    an argument. This `gspec` scores a perfect 9 on a FRESH task
    by reading the task's ideal. Locality is not in the model. -/
theorem ac_r18d_greedy_may_read_ideal :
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
#print axioms ac_r18d_greedy_may_read_ideal

/-- The ideal-reading baseline's gain is 9 (against the zero
    template), so the pin width it forces is at least 9. -/
theorem ac_ideal_reading_gain_nine :
    ∃ gspec : ACTask → Nat → Rat, ∃ t : ACTask,
      acAuditGain gspec (fun _ => (0 : Rat)) t = 9 := by
  refine ⟨fun (u : ACTask) (_ : Nat) => if u.ideal = [4, 5, 6] then (1 : Rat) else 0,
    ⟨[1, 2, 3], [4, 5, 6]⟩, ?_⟩
  have hg : acGreedyScore (fun (u : ACTask) (_ : Nat) => if u.ideal = [4, 5, 6] then (1 : Rat) else 0)
      ⟨[1, 2, 3], [4, 5, 6]⟩ = 9 := by
    have hspec : (fun (u : ACTask) (_ : Nat) => if u.ideal = [4, 5, 6] then (1 : Rat) else 0)
        ⟨[1, 2, 3], [4, 5, 6]⟩ = fun _ => (1 : Rat) := by
      funext i
      simp
    show acJ ⟨0, (fun (u : ACTask) (_ : Nat) => if u.ideal = [4, 5, 6] then (1 : Rat) else 0)
        ⟨[1, 2, 3], [4, 5, 6]⟩, fun _ => 0⟩ = 9
    rw [hspec, acJ_const_load_zero]
    grind
  have ht : acTemplateScore (fun _ => (0 : Rat)) = 0 := by
    show acJ ⟨0, fun _ => (0 : Rat), fun _ => 0⟩ = 0
    rw [acJ_const_load_zero]
    grind
  unfold acAuditGain
  rw [hg, ht]
  split <;> grind
#print axioms ac_ideal_reading_gain_nine

/-- R18d, ANSWER: an ideal-reading baseline can only INFLATE the
    pin width, never falsify the pin. If the gain is 9, every ε
    the pin can use is ≥ 9 — the audit's dishonesty is priced
    into the width, and the pin stays true. (The engine-side
    question — does the real greedy read the ideal? — is §10:
    verified by reading the code, not proved here.) -/
theorem ac_ideal_reading_width (gspec : ACTask → Nat → Rat) (t : ACTask)
    (h : acAuditGain gspec (fun _ => (0 : Rat)) t = 9) (ε : Rat)
    (hle : acAuditGain gspec (fun _ => (0 : Rat)) t ≤ ε) :
    9 ≤ ε := by
  rw [h] at hle
  exact hle
#print axioms ac_ideal_reading_width

/-! ## §9. Bridge: the family model and the additive model.

    The keystone: IF a model's per-capability issued perfs are
    what σ measures on the issued tasks, AND σ measures exactly
    L on the held-out tasks (no spec on held-out — the DEFINITION
    of L as held-out performance), THEN the measured spec IS the
    model's spec-sum and the measured held-out total IS 9L. The
    pin with the CHECKABLE premise follows: `ac_pin_checkable`
    proves J − ε ≤ 9L ≤ J from the audit bound g ≤ ε plus the
    checker `acCheckX = true` — no `hcover`, no dominance, no
    baseline subtraction anywhere in the proof.
-/

/-- Pointwise equality of functions gives equality of maps. -/
theorem ac_map_eq_of_pointwise (f g : Nat → Rat) (l : List Nat)
    (h : ∀ i ∈ l, f i = g i) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : f a = g a := h a (by simp)
    have hr : ∀ i ∈ l, f i = g i := fun i hi => h i (by simp [hi])
    simp only [List.map_cons, ha, ih hr]
#print axioms ac_map_eq_of_pointwise

/-- BRIDGE, KEYSTONE: under unit loads, if σ measures the model's
    issued perfs on the issued tasks and exactly L on the
    held-out tasks, then the measured spec is the model's
    spec-sum and the measured held-out total is 9L. -/
theorem ac_family_ac_bridge (st : ACState)
    (F Hf : Nat → ACTask) (σ : ACTask → Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hF : ∀ i ∈ acBundle, σ (F i) = acPerf st i)
    (hH : ∀ i ∈ acBundle, σ (Hf i) = st.L) :
    acFamScore σ (acBundle.map F) = acJ st ∧
    acFamScore σ (acBundle.map Hf) = 9 * st.L ∧
    acMeasuredSpec σ (acBundle.map F) (acBundle.map Hf) =
      acSpecSum st acBundle := by
  have hmapF : acBundle.map (σ ∘ F) = acBundle.map (acPerf st) :=
    ac_map_eq_of_pointwise _ _ _ (fun i hi => hF i hi)
  have hmapH : acBundle.map (σ ∘ Hf) = acBundle.map (fun _ => st.L) :=
    ac_map_eq_of_pointwise _ _ _ (fun i hi => hH i hi)
  have hJF : acFamScore σ (acBundle.map F) = acJ st := by
    show ((acBundle.map F).map σ).sum = (acBundle.map (acPerf st)).sum
    rw [List.map_map, hmapF]
  have hJH : acFamScore σ (acBundle.map Hf) = 9 * st.L := by
    show ((acBundle.map Hf).map σ).sum = 9 * st.L
    rw [List.map_map, hmapH]
    have hh := ac_map_const_sum (fun _ : Nat => st.L) acBundle st.L (fun i _ => rfl)
    have hlen : (acBundle.length : Rat) = 9 := by simp [acBundle]
    rw [hlen] at hh
    exact hh
  have hspec : acMeasuredSpec σ (acBundle.map F) (acBundle.map Hf) =
      acSpecSum st acBundle := by
    have hdec := acJ_decomp_unit st hload
    show acFamScore σ (acBundle.map F) - acFamScore σ (acBundle.map Hf) =
      acSpecSum st acBundle
    rw [hJF, hJH]
    grind
  exact ⟨hJF, hJH, hspec⟩
#print axioms ac_family_ac_bridge

/-- KEYSTONE COROLLARY — THE PIN WITH THE CHECKABLE PREMISE,
    FINAL: under unit loads + non-negative specs + the bridge
    conditions + audit gain ≤ ε + the checker returning true,
    the joint score pins 9L within ε. The premises are: audit
    output (g ≤ ε) and the finite check (`acCheckX = true`).
    No `hcover`. No dominance premise. No baseline is subtracted. -/
theorem ac_pin_checkable (st : ACState) (F Hf : Nat → ACTask)
    (σ : ACTask → Rat) (g ε : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hF : ∀ i ∈ acBundle, σ (F i) = acPerf st i)
    (hH : ∀ i ∈ acBundle, σ (Hf i) = st.L)
    (hspec0 : ∀ i ∈ acBundle, 0 ≤ st.spec i)
    (hgain : g ≤ ε)
    (hX : acCheckX σ (acBundle.map F) (acBundle.map Hf) g = true) :
    acJ st - ε ≤ 9 * st.L ∧ 9 * st.L ≤ acJ st := by
  have hbr := ac_family_ac_bridge st F Hf σ hload hF hH
  obtain ⟨hJF, hJH, hspec⟩ := hbr
  have hX' := (acCheckX_iff σ (acBundle.map F) (acBundle.map Hf) g).mp hX
  rw [hspec] at hX'
  have hS0 := acSpecSum_nonneg st acBundle hspec0
  have hdec := acJ_decomp_unit st hload
  constructor <;> grind
#print axioms ac_pin_checkable

/-! ## §10. Outside Lean's reach — stated explicitly, with reasons.

    1. HELD-OUT FAMILY SCHEMA-DISJOINTNESS (R17c residual).
       Whether the held-out family shares a schema with the issued
       family is a property of RULE STRUCTURE (which rule kinds
       and parameters the tasks carry). The abstract `ACTask`
       (rules : List Nat, ideal : List Nat) carries no schema
       structure, so schema-disjointness cannot even be stated
       here. It is an ENGINE design check: the held-out family
       must be generated schema-disjoint from the issued family,
       and the verification team must check that generation.
       If the families share a schema, the schema advantage lands
       in L (`ac_schema_lands_in_L`) and the pin still holds — but
       L then measures schema knowledge, and that must be labelled
       as such by the engine, not by Lean.
    2. GREEDY LOCALITY / NO-IDEAL-READING (R18d residual).
       Whether the engine's greedy baseline reads only local
       constraints and never the ideal is a property of the
       engine's CODE, not of the abstract `gspec` (an arbitrary
       function of the task). It cannot be proved in this model.
       VERIFIED BY READING in Round 4 (not proved in Lean):
       `engine/shortcut_audit.py: greedy_local_drawing` reads
       `task.width/height`, `allowed_colors/symbols`, and the
       LOCAL rules only — it never reads `task.ideal`; and
       `template_drawing` reads `shape_kind` and the first
       colour/symbol only — it reads neither the rules nor the
       ideal. If the engine changes either function to read the
       ideal, `ac_ideal_reading_width` prices that into the pin
       width (≥ 9), and the audit must be re-checked.
    3. BASELINE INVARIANCE UNDER RELABELLING (R17g residual).
       Whether the engine's concrete baselines are invariant
       under `relabel_task` is a property of the relabelling
       code and the baselines' label-dependence (greedy picks
       the FIRST colour × FIRST symbol, so its drawing moves with
       the labels even though the task structure is unchanged).
       The invariance distinction itself is formalised
       (`ac_const_solver_invariant`,
       `ac_positional_solver_not_invariant`); the engine-side
       invariance of the audit gain under relabelling is a
       verification check on the engine, not a Lean theorem.
    4. REAL MODELS' LOADS / ADDITIVITY (§6, unchanged from Round
       3). Whether a real model's performance decomposes
       additively with unit loads, and whether its tasks are
       really fresh, remain empirical axioms used by NO theorem.
    5. THE ENGINE'S STRENGTHENED GAIN. The Round 4 engine work
       (stronger baselines / gain definition) had not landed when
       this file was written (`engine/shortcut_audit.py` is still
       the Round 3 version: gain = best baseline's rules share).
       The Lean side is defined over a LIST of baselines
       (`acGainList`, `acGainList_two`), so any strengthened set
       plugs in without changing a statement; if the engine
       changes the gain FORMULA (not just the baseline set), the
       bridge in `lean/Bridge.lean` must be re-checked against
       the new formula. The conversion factor (9, bundle) and the
       per-capability identity (factor 1) are proved there.
-/

/-! ## §11. ROUND 5 — held-out measurement made real (option a)
    + the tautology verdict (option b).

    PART A — THE PROTOCOL. A task carries its rules as
    (kind, param) pairs (`AC5Rule`); its SCHEMA is its rule kinds
    in canonical order (`ac5Schema`) — the engine's
    `RULE_KINDS` notion, not the parameters or the ideal. Two
    families are schema-disjoint when no kind occurs in both
    (`ac5SchemaDisjoint`), a DECIDABLE property of the two
    families, decided by the Bool checker `ac5CheckDisjoint`
    (proved correct: `ac5CheckDisjoint_iff`). The engine's per-run
    output is modelled as a solver σ (per-task scores), a
    per-task audit gain g, and the two families F (issued) and Hf
    (held-out); the measured totals are family sums
    (`ac5FamScore`, `ac5FamGain`). The whole measurable premise
    bundle — disjointness + X — is decided by ONE Bool checker,
    `ac5CheckRun` (proved: `ac5CheckRun_iff`), and the measured
    pin follows from the checker plus the gain bound
    (`ac5_pin_from_run_check`).

    THE LATENT PIN keeps exactly ONE uncheckable premise, named
    `ac5_hH` (σ measures exactly L on the held-out family, i.e.
    zero specific factor there). X is proved NECESSARY for it
    (`ac5_X_necessary`) and hH is proved LOAD-BEARING
    (`ac5_hH_load_bearing`) and UNIDENTIFIABLE from any
    measurement of σ (`ac5_latent_not_identified`). The
    schema-disjointness theorem (`ac5_disjoint_single_schema_no_free_L`)
    is the new content option (a) buys: a single-schema procedure
    cannot take free measured-L under disjointness + X. Its limit
    is proved alongside (`ac5_disjoint_does_not_kill_spec`):
    disjointness removes the shared-schema channel, not spec.
-/

/-- A rule, Round 5 model: its KIND (an index into the engine's
    `RULE_KINDS`) plus its parameters (encoded as one Nat — the
    exact encoding does not matter, only that two rules with the
    same kind and different parameters are different rules with
    the same schema). -/
structure AC5Rule where
  kind : Nat
  param : Nat

/-- A task, Round 5 model: its rules and its ideal drawing. -/
structure AC5Task where
  rules : List AC5Rule
  ideal : List Nat

/-- A task's SCHEMA: its rule kinds in canonical order. Two tasks
    share a schema iff they share rule kinds, whatever their
    parameters or ideals. -/
def ac5Schema (t : AC5Task) : List Nat := t.rules.map AC5Rule.kind

/-- A family's schema multiset: all rule kinds of all its tasks. -/
def ac5FamKinds (fam : List AC5Task) : List Nat := fam.flatMap ac5Schema

/-- Disjointness of two kind lists: no kind of `xs` occurs in `ys`.
    (Core Lean 4.36.0 has no `List.Disjoint`; this is the definition.) -/
def ac5DisjointProp (xs ys : List Nat) : Prop := ∀ a ∈ xs, a ∉ ys

/-- Decidable disjointness check on kind lists: every kind of `xs`
    is absent from `ys`. -/
def ac5Disjoint (xs ys : List Nat) : Bool := xs.all fun x => decide (x ∉ ys)

/-- The disjointness check is correct. -/
theorem ac5Disjoint_iff (xs ys : List Nat) :
    ac5Disjoint xs ys = true ↔ ac5DisjointProp xs ys := by
  unfold ac5Disjoint ac5DisjointProp
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    exact of_decide_eq_true (h a ha)
  · intro h a ha
    exact decide_eq_true (h a ha)
#print axioms ac5Disjoint_iff

/-- SCHEMA-DISJOINTNESS: no rule kind occurs in both families. -/
def ac5SchemaDisjoint (F Hf : List AC5Task) : Prop :=
  ac5DisjointProp (ac5FamKinds F) (ac5FamKinds Hf)

/-- The schema-disjointness checker: one Bool for the two families. -/
def ac5CheckDisjoint (F Hf : List AC5Task) : Bool :=
  ac5Disjoint (ac5FamKinds F) (ac5FamKinds Hf)

/-- The schema-disjointness checker is correct. -/
theorem ac5CheckDisjoint_iff (F Hf : List AC5Task) :
    ac5CheckDisjoint F Hf = true ↔ ac5SchemaDisjoint F Hf :=
  ac5Disjoint_iff _ _
#print axioms ac5CheckDisjoint_iff

/-- Schema-disjoint families share no task that has any rule:
    a shared task would put its kinds in both families. -/
theorem ac5_disjoint_no_shared_task_with_kinds (F Hf : List AC5Task)
    (hdisj : ac5SchemaDisjoint F Hf) (t : AC5Task)
    (htF : t ∈ F) (htHf : t ∈ Hf) :
    ac5Schema t = [] := by
  cases hs : ac5Schema t with
  | nil => rfl
  | cons k ks =>
    exfalso
    have hkF : k ∈ ac5FamKinds F := by
      show k ∈ F.flatMap ac5Schema
      rw [List.mem_flatMap]
      exact ⟨t, htF, by rw [hs]; simp⟩
    have hkHf : k ∈ ac5FamKinds Hf := by
      show k ∈ Hf.flatMap ac5Schema
      rw [List.mem_flatMap]
      exact ⟨t, htHf, by rw [hs]; simp⟩
    exact hdisj k hkF hkHf
#print axioms ac5_disjoint_no_shared_task_with_kinds

/-- Disjointness is about KINDS only: two tasks with the SAME ideal
    and the SAME parameters can still be schema-disjoint — the
    check sees kinds, not instances. -/
theorem ac5_disjoint_same_ideal_ok :
    ac5CheckDisjoint [⟨[⟨0, 0⟩], [1, 2, 3]⟩] [⟨[⟨1, 0⟩], [1, 2, 3]⟩] = true := by
  show ac5Disjoint [0] [1] = true
  rw [ac5Disjoint_iff]
  show ∀ a ∈ ([0] : List Nat), a ∉ ([1] : List Nat)
  intro a ha
  rw [List.mem_singleton] at ha
  subst ha
  simp
#print axioms ac5_disjoint_same_ideal_ok

/-- Family score: a solver's total over a finite family of tasks. -/
def ac5FamScore (σ : AC5Task → Rat) (fam : List AC5Task) : Rat := (fam.map σ).sum

/-- Family score over K copies of one task. -/
theorem ac5FamScore_replicate (σ : AC5Task → Rat) (t : AC5Task) (K : Nat) :
    ac5FamScore σ (List.replicate K t) = (K : Rat) * σ t := by
  induction K with
  | zero => simp [ac5FamScore]
  | succ K ih =>
    have h1 : ac5FamScore σ (List.replicate (K + 1) t) =
        σ t + ac5FamScore σ (List.replicate K t) := by
      simp [ac5FamScore, List.replicate_succ]
    rw [h1, ih]
    push_cast
    grind
#print axioms ac5FamScore_replicate

/-- Family score of a constant solver: length × the constant. -/
theorem ac5FamScore_const (c : Rat) (fam : List AC5Task) :
    ac5FamScore (fun _ => c) fam = (fam.length : Rat) * c := by
  induction fam with
  | nil => simp [ac5FamScore]
  | cons t fam ih =>
    simp only [ac5FamScore, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [ih]
    push_cast
    grind
#print axioms ac5FamScore_const

/-- THE FAMILY AUDIT GAIN: the SUM of the per-task audit gains over
    the issued family — the bundle convention (9 tasks → gain in
    [0,9]), matching the engine's per-task `shortcut_gain` summed
    over the family. This is the threshold X is compared against. -/
def ac5FamGain (g : AC5Task → Rat) (fam : List AC5Task) : Rat := (fam.map g).sum

/-- The MEASURED shortcut advantage: issued-family total minus
    held-out-family total. Both totals are measured numbers. -/
def ac5MeasuredSpec (σ : AC5Task → Rat) (F Hf : List AC5Task) : Rat :=
  ac5FamScore σ F - ac5FamScore σ Hf

/-- The MEASURED latent level: the held-out total. -/
def ac5MeasuredL (σ : AC5Task → Rat) (Hf : List AC5Task) : Rat :=
  ac5FamScore σ Hf

/-- THE CHECKABLE PREMISE X, as a Bool: decide it from the two
    finite family scores and the family audit gain. -/
def ac5CheckX (σ : AC5Task → Rat) (F Hf : List AC5Task) (g : Rat) : Bool :=
  decide (0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ g)

/-- X IS CHECKABLE: the checker returns true exactly when X holds. -/
theorem ac5CheckX_iff (σ : AC5Task → Rat) (F Hf : List AC5Task) (g : Rat) :
    ac5CheckX σ F Hf g = true ↔
    0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ g := by
  unfold ac5CheckX
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; exact decide_eq_true h
#print axioms ac5CheckX_iff

/-- THE RUN CHECKER: one Bool deciding the whole measurable premise
    bundle — schema-disjointness AND X (against the family audit
    gain). This is what the engine reports per run: a single
    true/false, computed from measured numbers only. -/
def ac5CheckRun (σ : AC5Task → Rat) (g : AC5Task → Rat)
    (F Hf : List AC5Task) : Bool :=
  ac5CheckDisjoint F Hf && ac5CheckX σ F Hf (ac5FamGain g F)

/-- THE RUN CHECKER IS CORRECT: it returns true exactly when the
    families are schema-disjoint and X holds. -/
theorem ac5CheckRun_iff (σ : AC5Task → Rat) (g : AC5Task → Rat)
    (F Hf : List AC5Task) :
    ac5CheckRun σ g F Hf = true ↔
    ac5SchemaDisjoint F Hf ∧
    0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ ac5FamGain g F := by
  unfold ac5CheckRun
  rw [Bool.and_eq_true, ac5CheckDisjoint_iff, ac5CheckX_iff]
#print axioms ac5CheckRun_iff

/-- MEASURED PIN, FINAL (option a, measured form): IF the family
    audit gain is bounded by ε AND the checkable premise X holds,
    THEN the issued total pins the held-out total within ε. X is
    a run outcome here — decided by `ac5CheckX` from measured
    numbers — not an assumption. NOTE (see part B): as a statement
    about measured quantities this pin is equivalent to X-with-ε
    (`ac5_r24a_pin_is_tautology`); its content is the measurement
    protocol, not the algebra. -/
theorem ac5_heldout_pin (σ : AC5Task → Rat) (F Hf : List AC5Task)
    (g ε : Rat)
    (hgain : g ≤ ε)
    (hX : 0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ g) :
    ac5FamScore σ F - ε ≤ ac5MeasuredL σ Hf ∧
    ac5MeasuredL σ Hf ≤ ac5FamScore σ F := by
  have hspec : ac5MeasuredSpec σ F Hf =
      ac5FamScore σ F - ac5FamScore σ Hf := rfl
  have hL : ac5MeasuredL σ Hf = ac5FamScore σ Hf := rfl
  rw [hspec] at hX
  rw [hL]
  constructor <;> grind
#print axioms ac5_heldout_pin

/-- MEASURED PIN FROM THE RUN CHECKER, FINAL: the pin follows from
    the audit bound plus the single Bool the engine reports. The
    disjointness half of the checker is NOT needed for the pin
    itself — it is needed for the schema theorem below
    (`ac5_disjoint_single_schema_no_free_L`), which is where
    disjointness does its work. -/
theorem ac5_pin_from_run_check (σ : AC5Task → Rat) (g : AC5Task → Rat)
    (F Hf : List AC5Task) (ε : Rat)
    (hgain : ac5FamGain g F ≤ ε)
    (hcheck : ac5CheckRun σ g F Hf = true) :
    ac5FamScore σ F - ε ≤ ac5MeasuredL σ Hf ∧
    ac5MeasuredL σ Hf ≤ ac5FamScore σ F := by
  have hck := (ac5CheckRun_iff σ g F Hf).mp hcheck
  obtain ⟨_, hX⟩ := hck
  exact ac5_heldout_pin σ F Hf (ac5FamGain g F) ε hgain hX
#print axioms ac5_pin_from_run_check

/-- Family score under a per-task additive decomposition:
    total = length × L + spec-sum. -/
theorem ac5FamScore_decomp (σ : AC5Task → Rat) (L : Rat) (spec : AC5Task → Rat)
    (fam : List AC5Task) (h : ∀ t ∈ fam, σ t = L + spec t) :
    ac5FamScore σ fam = (fam.length : Rat) * L + (fam.map spec).sum := by
  induction fam with
  | nil => show (0 : Rat) = (0 : Rat) * L + 0; grind
  | cons t fam ih =>
    have ht : σ t = L + spec t := h t (by simp)
    have hr : ∀ u ∈ fam, σ u = L + spec u := fun u hu => h u (by simp [hu])
    have ih2 := ih hr
    have e1 : ac5FamScore σ (t :: fam) = σ t + ac5FamScore σ fam := rfl
    have e2 : ((t :: fam).map spec).sum = spec t + (fam.map spec).sum := rfl
    rw [e1, e2, ih2, ht]
    simp only [List.length_cons]
    push_cast
    grind
#print axioms ac5FamScore_decomp

/-- A spec-sum over a family with zero spec everywhere is 0. -/
theorem ac5FamScore_spec_zero (spec : AC5Task → Rat) (fam : List AC5Task)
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
#print axioms ac5FamScore_spec_zero

/-- LATENT PIN, FINAL — with the ONE remaining latent premise NAMED
    `hH`: under a per-task additive decomposition (σ t = L + spec t
    on every task), equal-size families, hH (zero spec on every
    held-out task — σ measures EXACTLY L there), the audit bound
    and X, the issued total pins length × L within ε. hH is the
    premise no measurement can replace: see
    `ac5_hH_load_bearing` (drop it and the pin is FALSE while
    every checkable premise holds) and `ac5_latent_not_identified`
    (L is a decomposition parameter, not a measurement). -/
theorem ac5_latent_pin (σ : AC5Task → Rat) (L : Rat) (spec : AC5Task → Rat)
    (F Hf : List AC5Task) (g ε : Rat)
    (hdecomp : ∀ t, σ t = L + spec t)
    (hlen : F.length = Hf.length)
    (hH : ∀ t ∈ Hf, spec t = 0)
    (hgain : g ≤ ε)
    (hX : 0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ g) :
    ac5FamScore σ F - ε ≤ (Hf.length : Rat) * L ∧
    (Hf.length : Rat) * L ≤ ac5FamScore σ F := by
  have hF := ac5FamScore_decomp σ L spec F (fun t _ => hdecomp t)
  have hHf := ac5FamScore_decomp σ L spec Hf (fun t _ => hdecomp t)
  have hH0 := ac5FamScore_spec_zero spec Hf hH
  have hlenR : (F.length : Rat) = (Hf.length : Rat) := by rw [hlen]
  have hspec : ac5MeasuredSpec σ F Hf = (F.map spec).sum := by
    show ac5FamScore σ F - ac5FamScore σ Hf = (F.map spec).sum
    rw [hF, hHf, hH0, hlenR]
    grind
  have hL : ac5FamScore σ Hf = (Hf.length : Rat) * L := by
    rw [hHf, hH0]; grind
  have hJ : ac5FamScore σ F = (Hf.length : Rat) * L + (F.map spec).sum := by
    rw [hF, hlenR]
  rw [hspec] at hX
  constructor <;> grind
#print axioms ac5_latent_pin

/-- X IS NECESSARY FOR THE LATENT PIN, FINAL: under the same
    decomposition, equal-size families and hH, the latent pin
    (issued pins length × L within ε) IMPLIES X-with-ε. X is a
    checkable necessary screen for the latent pin: a run that
    FAILS X refutes the latent pin; a run that passes X does not
    establish it (that needs hH). This is X's exact logical
    status — necessary, not sufficient. -/
theorem ac5_X_necessary (σ : AC5Task → Rat) (L : Rat) (spec : AC5Task → Rat)
    (F Hf : List AC5Task) (ε : Rat)
    (hdecomp : ∀ t, σ t = L + spec t)
    (hlen : F.length = Hf.length)
    (hH : ∀ t ∈ Hf, spec t = 0)
    (hpin : ac5FamScore σ F - ε ≤ (Hf.length : Rat) * L ∧
      (Hf.length : Rat) * L ≤ ac5FamScore σ F) :
    0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ ε := by
  have hF := ac5FamScore_decomp σ L spec F (fun t _ => hdecomp t)
  have hHf := ac5FamScore_decomp σ L spec Hf (fun t _ => hdecomp t)
  have hH0 := ac5FamScore_spec_zero spec Hf hH
  have hlenR : (F.length : Rat) = (Hf.length : Rat) := by rw [hlen]
  have hspec : ac5MeasuredSpec σ F Hf = (F.map spec).sum := by
    show ac5FamScore σ F - ac5FamScore σ Hf = (F.map spec).sum
    rw [hF, hHf, hH0, hlenR]
    grind
  have hJ : ac5FamScore σ F = (Hf.length : Rat) * L + (F.map spec).sum := by
    rw [hF, hlenR]
  rw [hspec]
  constructor <;> grind
#print axioms ac5_X_necessary

/-- THE LATENT FACTOR IS NOT IDENTIFIED BY MEASUREMENT, FINAL:
    ONE solver admits TWO decompositions whose L differs by 100
    (L = 0 with spec 100 everywhere, and L = 100 with spec 0
    everywhere — the same σ ≡ 100 on every task). No predicate
    on σ's scores — no audit gain, no family total, no checker
    output — can tell these apart, because there is nothing to
    tell apart in the measurements: they ARE the same solver.
    hH is a claim about WHICH decomposition is the true one, and
    that claim is not a measurement. -/
theorem ac5_latent_not_identified :
    ∃ σ : AC5Task → Rat, ∃ L₁ L₂ : Rat, ∃ spec₁ spec₂ : AC5Task → Rat,
      (∀ t, σ t = L₁ + spec₁ t) ∧ (∀ t, σ t = L₂ + spec₂ t) ∧ L₁ ≠ L₂ := by
  refine ⟨fun _ => 100, 0, 100, fun _ => 100, fun _ => 0, ?_, ?_, ?_⟩
  · intro t
    show (100 : Rat) = 0 + 100
    grind
  · intro t
    show (100 : Rat) = 100 + 0
    grind
  · decide
#print axioms ac5_latent_not_identified

/-- hH IS LOAD-BEARING, FINAL (the verification-§D witness, in this
    model): L = 0, spec ≡ 100, σ ≡ 100, equal 9-task families,
    gain 0. The decomposition holds, X holds (measured spec 0),
    the gain bound holds — hH FAILS (spec is 100 on held-out) and
    the latent pin is FALSE (issued 900, 9 × L = 0). Every
    checkable premise holds while the conclusion fails: the
    checkable premises cannot distinguish this witness from a
    genuine L = 100 model. The dilemma was moved into hH, not
    dissolved — and hH is now named, not hidden. -/
theorem ac5_hH_load_bearing :
    ∃ σ : AC5Task → Rat, ∃ L : Rat, ∃ spec : AC5Task → Rat,
    ∃ F Hf : List AC5Task, ∃ g : Rat,
      (∀ t, σ t = L + spec t) ∧ F.length = Hf.length ∧
      (0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ g) ∧ g ≤ 0 ∧
      ¬ (∀ t ∈ Hf, spec t = 0) ∧
      ¬ (ac5FamScore σ F - 0 ≤ (Hf.length : Rat) * L ∧
        (Hf.length : Rat) * L ≤ ac5FamScore σ F) := by
  refine ⟨fun _ => 100, 0, fun _ => 100,
    (List.replicate 9 (⟨[⟨0, 0⟩], []⟩ : AC5Task)),
    (List.replicate 9 (⟨[⟨1, 0⟩], []⟩ : AC5Task)), 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    show (100 : Rat) = 0 + 100
    grind
  · simp
  · have hF900 : ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 900 := by
      rw [ac5FamScore_const]
      simp
      grind
    have hH900 : ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) = 900 := by
      rw [ac5FamScore_const]
      simp
      grind
    show 0 ≤ ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ∧
      ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ≤ 0
    show 0 ≤ ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) -
      ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ∧
      ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) -
      ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ≤ 0
    rw [hF900, hH900]
    constructor <;> grind
  · grind
  · intro h
    have hmem : (⟨[⟨1, 0⟩], []⟩ : AC5Task) ∈ List.replicate 9 ⟨[⟨1, 0⟩], []⟩ := by
      simp
    have h0 := h _ hmem
    exact absurd h0 (by decide)
  · intro hpin
    obtain ⟨h1, _⟩ := hpin
    have hF900 : ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 900 := by
      rw [ac5FamScore_const]
      simp
      grind
    have hlen9 : ((List.replicate 9 (⟨[⟨1, 0⟩], []⟩ : AC5Task)).length : Rat) = 9 := by
      simp
    rw [hF900, hlen9] at h1
    grind
#print axioms ac5_hH_load_bearing

/-- How many tasks of a family carry kind `k` in their schema. -/
def ac5CountKind (k : Nat) (fam : List AC5Task) : Nat :=
  (fam.filter (fun t => k ∈ ac5Schema t)).length

/-- A single-kind indicator solver's family score IS the count of
    tasks carrying that kind. -/
theorem ac5FamScore_indicator (k : Nat) (fam : List AC5Task) :
    ac5FamScore (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) fam =
      (ac5CountKind k fam : Rat) := by
  induction fam with
  | nil => simp [ac5FamScore, ac5CountKind]
  | cons t fam ih =>
    have e1 : ac5FamScore (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) (t :: fam) =
        (if k ∈ ac5Schema t then (1 : Rat) else 0) +
          ac5FamScore (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) fam := rfl
    have e2 : ac5CountKind k (t :: fam) =
        (if k ∈ ac5Schema t then 1 else 0) + ac5CountKind k fam := by
      show ((t :: fam).filter (fun u => k ∈ ac5Schema u)).length = _
      rw [List.filter_cons]
      by_cases h : k ∈ ac5Schema t <;> simp [h, ac5CountKind] <;> grind
    rw [e1, e2, ih]
    by_cases h : k ∈ ac5Schema t
    · simp only [h, ite_true]
      push_cast
      grind
    · simp only [h, ite_false]
      push_cast
      grind
#print axioms ac5FamScore_indicator

/-- If no task of the family carries kind `k`, the count is 0. -/
theorem ac5CountKind_eq_zero_of_not_mem (k : Nat) (fam : List AC5Task)
    (h : k ∉ ac5FamKinds fam) : ac5CountKind k fam = 0 := by
  have hfilter : fam.filter (fun t => k ∈ ac5Schema t) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    intro hkt
    apply h
    show k ∈ fam.flatMap ac5Schema
    rw [List.mem_flatMap]
    exact ⟨t, ht, of_decide_eq_true hkt⟩
  show (fam.filter (fun t => k ∈ ac5Schema t)).length = 0
  rw [hfilter]
  simp
#print axioms ac5CountKind_eq_zero_of_not_mem

/-- If a task of the family carries kind `k`, the count is positive. -/
theorem ac5CountKind_pos_of_mem (k : Nat) (fam : List AC5Task) (t : AC5Task)
    (ht : t ∈ fam) (hkt : k ∈ ac5Schema t) : 0 < ac5CountKind k fam := by
  have hmem : t ∈ fam.filter (fun u => k ∈ ac5Schema u) := by
    rw [List.mem_filter]
    exact ⟨ht, decide_eq_true hkt⟩
  show 0 < (fam.filter (fun u => k ∈ ac5Schema u)).length
  exact List.length_pos_of_mem hmem
#print axioms ac5CountKind_pos_of_mem

/-- THE SCHEMA-DISJOINTNESS THEOREM, FINAL — the new content option
    (a) buys: under schema-disjoint families, a SINGLE-KIND
    procedure (scores 1 exactly on tasks whose schema carries
    kind k, 0 elsewhere) that passes X has measured L = 0. The
    shared-schema free lunch is removed: such a procedure can only
    score on schemas present in the issued family (then its
    held-out score is 0) or on schemas present in the held-out
    family (then its measured spec is negative and X fails) —
    either way it takes no free measured-L. SCOPE, stated plainly:
    this covers single-kind procedures only; a procedure keying on
    a combination of kinds, or a general procedure, is not covered
    — see `ac5_disjoint_does_not_kill_spec` for the limit. -/
theorem ac5_disjoint_single_schema_no_free_L (F Hf : List AC5Task) (k : Nat)
    (g : Rat)
    (hdisj : ac5SchemaDisjoint F Hf)
    (hX : 0 ≤ ac5MeasuredSpec (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) F Hf ∧
          ac5MeasuredSpec (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) F Hf ≤ g) :
    ac5MeasuredL (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) Hf = 0 := by
  have hspec : ac5MeasuredSpec (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) F Hf =
      (ac5CountKind k F : Rat) - (ac5CountKind k Hf : Rat) := by
    show ac5FamScore (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) F -
      ac5FamScore (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) Hf = _
    rw [ac5FamScore_indicator, ac5FamScore_indicator]
  have hL : ac5MeasuredL (fun t => if k ∈ ac5Schema t then (1 : Rat) else 0) Hf =
      (ac5CountKind k Hf : Rat) := ac5FamScore_indicator k Hf
  rw [hspec] at hX
  apply Classical.byContradiction
  intro hne
  rw [hL] at hne
  have hpos : 0 < ac5CountKind k Hf :=
    Nat.pos_of_ne_zero (fun h0 => hne (by rw [h0]; simp))
  have hpos' : 0 < (Hf.filter (fun u => k ∈ ac5Schema u)).length := hpos
  have hne2 : (Hf.filter (fun u => k ∈ ac5Schema u)) ≠ [] := by
    intro hnil
    rw [hnil] at hpos'
    simp at hpos'
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne2
  rw [List.mem_filter] at ht
  obtain ⟨htHf, hkt⟩ := ht
  have hkHf : k ∈ ac5FamKinds Hf := by
    show k ∈ Hf.flatMap ac5Schema
    rw [List.mem_flatMap]
    exact ⟨t, htHf, of_decide_eq_true hkt⟩
  have hkF : k ∉ ac5FamKinds F := by
    intro hkF
    exact hdisj k hkF hkHf
  have hcountF : ac5CountKind k F = 0 := ac5CountKind_eq_zero_of_not_mem k F hkF
  rw [hcountF] at hX
  obtain ⟨hlo, _⟩ := hX
  have hposR : (0 : Rat) < (ac5CountKind k Hf : Rat) := by exact_mod_cast hpos
  simp at hlo
  grind
#print axioms ac5_disjoint_single_schema_no_free_L

/-- THE NON-DISJOINT TWIN (R24e in this model): WITHOUT
    schema-disjointness, the same single-kind procedure passes X
    with measured L = K — the schema advantage lands in measured
    L, exactly as `ac_schema_lands_in_L` concedes. Disjointness
    is what does the work in the theorem above; without it, the
    free lunch is back. (Needs K ≥ 1: empty families are
    trivially disjoint.) -/
theorem ac5_schema_solver_passes_X_when_not_disjoint (K : Nat) (hK : 1 ≤ K) :
    ∃ σ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ¬ ac5SchemaDisjoint F Hf ∧ ac5CheckX σ F Hf 0 = true ∧
      ac5MeasuredL σ Hf = (K : Rat) := by
  refine ⟨fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0,
    List.replicate K ⟨[⟨1, 2⟩], []⟩, List.replicate K ⟨[⟨1, 3⟩], []⟩, ?_, ?_, ?_⟩
  · intro hdisj
    have h1F : (1 : Nat) ∈ ac5FamKinds (List.replicate K ⟨[⟨1, 2⟩], []⟩) := by
      show (1 : Nat) ∈ (List.replicate K ⟨[⟨1, 2⟩], []⟩).flatMap ac5Schema
      rw [List.mem_flatMap]
      refine ⟨⟨[⟨1, 2⟩], []⟩, ?_, ?_⟩
      · rw [List.mem_replicate]
        exact ⟨by omega, rfl⟩
      · show (1 : Nat) ∈ [1]
        simp
    have h1Hf : (1 : Nat) ∈ ac5FamKinds (List.replicate K ⟨[⟨1, 3⟩], []⟩) := by
      show (1 : Nat) ∈ (List.replicate K ⟨[⟨1, 3⟩], []⟩).flatMap ac5Schema
      rw [List.mem_flatMap]
      refine ⟨⟨[⟨1, 3⟩], []⟩, ?_, ?_⟩
      · rw [List.mem_replicate]
        exact ⟨by omega, rfl⟩
      · show (1 : Nat) ∈ [1]
        simp
    exact hdisj 1 h1F h1Hf
  · have hcountF : ac5CountKind 1 (List.replicate K ⟨[⟨1, 2⟩], []⟩) = K := by
      show ((List.replicate K ⟨[⟨1, 2⟩], []⟩).filter
        (fun u => (1 : Nat) ∈ ac5Schema u)).length = K
      have hfil : (List.replicate K ⟨[⟨1, 2⟩], []⟩).filter
          (fun u => (1 : Nat) ∈ ac5Schema u) =
            List.replicate K ⟨[⟨1, 2⟩], []⟩ := by
        apply List.filter_eq_self.mpr
        intro u hu
        rw [List.mem_replicate] at hu
        obtain ⟨_, rfl⟩ := hu
        simp [ac5Schema]
      rw [hfil, List.length_replicate]
    have hcountHf : ac5CountKind 1 (List.replicate K ⟨[⟨1, 3⟩], []⟩) = K := by
      show ((List.replicate K ⟨[⟨1, 3⟩], []⟩).filter
        (fun u => (1 : Nat) ∈ ac5Schema u)).length = K
      have hfil : (List.replicate K ⟨[⟨1, 3⟩], []⟩).filter
          (fun u => (1 : Nat) ∈ ac5Schema u) =
            List.replicate K ⟨[⟨1, 3⟩], []⟩ := by
        apply List.filter_eq_self.mpr
        intro u hu
        rw [List.mem_replicate] at hu
        obtain ⟨_, rfl⟩ := hu
        simp [ac5Schema]
      rw [hfil, List.length_replicate]
    have hspec : ac5MeasuredSpec (fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨1, 2⟩], []⟩) (List.replicate K ⟨[⟨1, 3⟩], []⟩) = 0 := by
      show ac5FamScore (fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0)
          (List.replicate K ⟨[⟨1, 2⟩], []⟩) -
        ac5FamScore (fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0)
          (List.replicate K ⟨[⟨1, 3⟩], []⟩) = 0
      rw [ac5FamScore_indicator, ac5FamScore_indicator, hcountF, hcountHf]
      grind
    rw [ac5CheckX_iff]
    constructor <;> rw [hspec] <;> grind
  · show ac5FamScore (fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨1, 3⟩], []⟩) = (K : Rat)
    rw [ac5FamScore_indicator]
    have hcountHf : ac5CountKind 1 (List.replicate K ⟨[⟨1, 3⟩], []⟩) = K := by
      show ((List.replicate K ⟨[⟨1, 3⟩], []⟩).filter
        (fun u => (1 : Nat) ∈ ac5Schema u)).length = K
      have hfil : (List.replicate K ⟨[⟨1, 3⟩], []⟩).filter
          (fun u => (1 : Nat) ∈ ac5Schema u) =
            List.replicate K ⟨[⟨1, 3⟩], []⟩ := by
        apply List.filter_eq_self.mpr
        intro u hu
        rw [List.mem_replicate] at hu
        obtain ⟨_, rfl⟩ := hu
        simp [ac5Schema]
      rw [hfil, List.length_replicate]
    rw [hcountHf]
#print axioms ac5_schema_solver_passes_X_when_not_disjoint

/-- THE LIMIT OF DISJOINTNESS, FINAL: schema-disjointness does NOT
    kill spec in general. The constant-100 solver has spec 100 on
    every held-out task while the families are schema-disjoint
    (kinds {0} vs {1}). Disjointness removes the SHARED-SCHEMA
    channel; a procedure that does not key on schemas at all is
    untouched by it. The single-kind theorem above is the exact
    scope of what disjointness buys — no more. -/
theorem ac5_disjoint_does_not_kill_spec :
    ∃ σ : AC5Task → Rat, ∃ L : Rat, ∃ spec : AC5Task → Rat,
    ∃ F Hf : List AC5Task,
      ac5SchemaDisjoint F Hf ∧ (∀ t, σ t = L + spec t) ∧
      (∀ t ∈ Hf, spec t = 100) := by
  refine ⟨fun _ => 100, 0, fun _ => 100,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · show ac5DisjointProp [0] [1]
    show ∀ a ∈ ([0] : List Nat), a ∉ ([1] : List Nat)
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    simp
  · intro t
    show (100 : Rat) = 0 + 100
    grind
  · intro t _
    rfl
#print axioms ac5_disjoint_does_not_kill_spec

/-! ## §11 (continued). PART B — THE TAUTOLOGY VERDICT (option b).

    Each Round 4 refutation below is REPRODUCED in blue's own file,
    on blue's own §7/§9 definitions, and CONFIRMED. Nothing here is
    re-proved to dodge the charge: the verdict is that the §7
    restated pin CANNOT escape it, and the exact point of failure is
    named in each theorem's doc comment.

    * R24a: the pin's conclusion is EQUIVALENT to X-with-ε. The
      proof of the pin IS the rearrangement of its premise; no step
      adds content about a latent factor. This is the exact step
      that fails: there is no step. The pin is the definition of
      subtraction, rearranged.
    * R24b: the pin follows from X-with-ε alone — no audit gain,
      no g, no checker. The audit contributes NOTHING to the
      restated pin except a number g that must merely satisfy
      spec ≤ g ≤ ε; any number in [spec, ε] would do.
    * R24c (FLAGSHIP): the pin certifies the WRONG QUANTITY. The
      witness (L = 0, spec 100, σ ≡ 100) satisfies hF, FAILS hH,
      PASSES X, and the §7 pin applies — while the pinned held-out
      total (900) is NOT 9L (0). The pin is true and about the
      wrong quantity: the held-out total contains all the spec.
    * R24f: HIGH L FAILS X, and zero L PASSES X. X-failure is not
      a verdict on L; it is a verdict on issued-advantage. The
      pin's non-application says nothing about the model's level.
    * R24g: hH + hX IS hcover — factored, not eliminated. Given
      the bridge identifications, the checker passing IMPLIES
      spec-sum ≤ g. "No theorem assumes hcover" is true of the
      LETTER and false of the CONTENT: the content of hcover is
      recovered from hH + hX, and hH is the uncheckable half.
    * R24i: a DISHONEST baseline LOOSENS X. The ideal-reading
      baseline (gain 9) makes a solver with measured spec 5 PASS
      X, while the honest audit (gain 0) makes it FAIL. The
      check gets easier exactly when the audit is dishonest. The
      mitigation is proved, not asserted (`ac5_r24i_loosening_priced`):
      the loosening is priced into the pin width exactly — the
      width is at least the measured spec, and a dishonest gain
      can only raise the width, never lower it; the width is
      reported WITH the pin, so the pin never claims more than
      its width.

    R24d (hH fails for the performance-measuring solver) is the
    ¬hH component of R24c's witness, exhibited there. R24e (a
    schema procedure passes X) is answered in part A by
    `ac5_disjoint_single_schema_no_free_L` (under disjointness it
    cannot take free measured-L) and its non-disjoint twin. R24h
    (the audit gain is not invariant under relabelling) STANDS
    UNCHANGED from Round 4 — it is not re-proved here; the
    relabelling invariance of the gain remains an engine
    verification check, not a Lean theorem (§10).
-/

/-- R24a, REPRODUCED (CONFIRMED): the restated pin IS a tautology.
    Its conclusion is EQUIVALENT to X-with-ε, where L and spec are
    the §7 MEASURED ones. The pin restates its premise; it proves
    nothing about a latent factor. -/
theorem ac5_r24a_pin_is_tautology (σ : ACTask → Rat)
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
#print axioms ac5_r24a_pin_is_tautology

/-- R24b, REPRODUCED (CONFIRMED): the pin WITHOUT the audit. From
    X-with-ε alone — the two bounds on the MEASURED spec, with no
    audit gain, no g, no checker — the same pin follows. The audit
    contributes NOTHING to the restated pin except a number g that
    must merely satisfy spec ≤ g ≤ ε; any number in [spec, ε]
    would do. -/
theorem ac5_r24b_pin_without_audit (σ : ACTask → Rat)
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
#print axioms ac5_r24b_pin_without_audit

/-- R24c, REPRODUCED (CONFIRMED — FLAGSHIP): the restated pin
    certifies the WRONG QUANTITY. A model with L = 0 and spec 100
    per capability, measured by a solver σ that reports
    performance on every task, satisfies hF (σ measures issued
    perfs), FAILS hH (σ does not measure pure L on held-out — it
    measures performance), PASSES X (measured spec 0 ≤ g = 0),
    and the §7 pin applies (issued pins held-out within 0) —
    while the "pinned" held-out total (900) is NOT 9L (0). -/
theorem ac5_r24c_wrong_quantity :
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
      show acFamScore (fun _ : ACTask => (100 : Rat))
          (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) -
        acFamScore (fun _ : ACTask => (100 : Rat))
          (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 0
      rw [hF900, hH900]
      grind
    rw [acCheckX_iff]
    constructor <;> rw [hspec0] <;> grind
  · have hF900 : acFamScore (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))) = 900 := by
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    have hL900 : acMeasuredL (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900 := by
      show acFamScore (fun _ : ACTask => (100 : Rat))
          (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    rw [hF900, hL900]
    constructor <;> grind
  · have hL900 : acMeasuredL (fun _ : ACTask => (100 : Rat))
        (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900 := by
      show acFamScore (fun _ : ACTask => (100 : Rat))
          (acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))) = 900
      rw [acFamScore_const]
      have hlen : (((acBundle.map (fun _ : Nat => (⟨[0], []⟩ : ACTask))).length : Nat) : Rat) = 9 := by
        simp [acBundle]
      rw [hlen]
      grind
    rw [hL900]
    show (900 : Rat) ≠ 9 * 0
    grind
#print axioms ac5_r24c_wrong_quantity

/-- R24f, REPRODUCED (CONFIRMED): X is NOT a verdict on L. A
    solver with held-out total K and issued total 2K FAILS X
    (g = 0) for every K ≥ 1 — high L, failed check — while a
    solver with held-out total 0 PASSES X. X-failure says nothing
    about the model's level; it is a verdict on issued-advantage
    only. -/
theorem ac5_r24f_X_is_not_a_verdict_on_L (K : Nat) (hK : 1 ≤ K) :
    (∃ σ : ACTask → Rat, ∃ F Hf : List ACTask,
      acMeasuredL σ Hf = (K : Rat) ∧ acCheckX σ F Hf 0 = false) ∧
    (∃ σ : ACTask → Rat, ∃ F Hf : List ACTask,
      acMeasuredL σ Hf = 0 ∧ acCheckX σ F Hf 0 = true) := by
  constructor
  · refine ⟨fun t => if t.rules = [] then (2 : Rat) else 1,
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
  · refine ⟨fun _ => (0 : Rat), List.replicate K ⟨[], []⟩,
      List.replicate K ⟨[0], []⟩, ?_, ?_⟩
    · show acFamScore (fun _ : ACTask => (0 : Rat))
          (List.replicate K (⟨[0], []⟩ : ACTask)) = 0
      rw [acFamScore_const]
      simp
    · rw [acCheckX_iff]
      have hspec : acMeasuredSpec (fun _ : ACTask => (0 : Rat))
          (List.replicate K (⟨[], []⟩ : ACTask))
          (List.replicate K (⟨[0], []⟩ : ACTask)) = 0 := by
        show acFamScore (fun _ : ACTask => (0 : Rat))
            (List.replicate K (⟨[], []⟩ : ACTask)) -
          acFamScore (fun _ : ACTask => (0 : Rat))
            (List.replicate K (⟨[0], []⟩ : ACTask)) = 0
        rw [acFamScore_const, acFamScore_const]
        simp
        grind
      constructor <;> rw [hspec] <;> grind
#print axioms ac5_r24f_X_is_not_a_verdict_on_L

/-- R24g, REPRODUCED (CONFIRMED): hH + hX IS hcover — the old
    premise, factored. Given the bridge identifications (hF, hH),
    the checker passing (measured spec ≤ g) IMPLIES spec-sum ≤ g.
    "No theorem assumes hcover" is true of the LETTER (no theorem
    takes hcover as a hypothesis) and false of the CONTENT: the
    content of hcover is recovered from hH + hX, and hH is the
    uncheckable identification. The restatement did not eliminate
    hcover; it split it into an uncheckable half (hH) and a
    checkable half (hX, meaningful only given hH). -/
theorem ac5_r24g_hH_plus_hX_is_hcover (st : ACState) (F Hf : Nat → ACTask)
    (σ : ACTask → Rat) (g : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hF : ∀ i ∈ acBundle, σ (F i) = acPerf st i)
    (hH : ∀ i ∈ acBundle, σ (Hf i) = st.L)
    (hX : acCheckX σ (acBundle.map F) (acBundle.map Hf) g = true) :
    acSpecSum st acBundle ≤ g := by
  have hbr := ac_family_ac_bridge st F Hf σ hload hF hH
  have hX' := (acCheckX_iff σ (acBundle.map F) (acBundle.map Hf) g).mp hX
  rw [hbr.2.2] at hX'
  exact hX'.2
#print axioms ac5_r24g_hH_plus_hX_is_hcover

/-- R24i, REPRODUCED (CONFIRMED): a DISHONEST baseline LOOSENS X.
    The ideal-reading baseline (gain 9) makes a solver with
    measured spec 5 PASS X, while the honest audit (gain 0) makes
    it FAIL. The audit's corruption helps the model pass: the check
    gets easier exactly when the audit is dishonest. -/
theorem ac5_r24i_dishonest_loosens_X :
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
#print axioms ac5_r24i_dishonest_loosens_X

/-- R24i, ANSWERED — THE LOOSENING IS PRICED INTO THE WIDTH,
    EXACTLY: whenever X passes at gain g and the pin is used with
    width ε ≥ g, the width is at least the measured spec. A
    dishonest (inflated) gain can only RAISE the minimal width —
    it never lets the pin claim a tighter bound than the measured
    spec allows. The width is reported WITH the pin, so the pin
    never claims more than its width. -/
theorem ac5_r24i_loosening_priced (σ : ACTask → Rat) (F Hf : List ACTask)
    (g ε : Rat)
    (hX : 0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ g)
    (hgain : g ≤ ε) :
    acMeasuredSpec σ F Hf ≤ ε := by
  grind
#print axioms ac5_r24i_loosening_priced

/-- X IS MONOTONE IN THE GAIN: passing at the honest gain implies
    passing at any inflated gain — the loosening direction — while
    the minimal usable width grows with the gain. The honest gain
    is therefore the one that makes the pin strongest; inflating
    the gain weakens the conclusion, never the check's honesty. -/
theorem ac5_X_mono_in_gain (σ : ACTask → Rat) (F Hf : List ACTask)
    (g₀ g : Rat) (h : g₀ ≤ g)
    (hX : 0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ g₀) :
    0 ≤ acMeasuredSpec σ F Hf ∧ acMeasuredSpec σ F Hf ≤ g := by
  constructor <;> grind
#print axioms ac5_X_mono_in_gain


/-! ## §12. ROUND 6 — THE R27 ANSWERS (hH STAYS AN EXPLICIT NAMED PREMISE).

    ROUND 6 ADDENDUM (2026-12-09, proof blue).

    MANAGER'S BINDING DECISION ON hH (recorded 2026-12-09 in
    research/loop-log.md): the definitional reading (L :=
    held-out total) is REJECTED. Defining L as the held-out
    total makes the pin true by definition but changes what L
    means — Mohamed's L is general intelligence, not "score on
    held-out tasks". The claim stays conditional with hH as an
    EXPLICIT NAMED PREMISE, and whether held-out performance
    actually tracks general intelligence stays an EMPIRICAL
    question for the decisive transfer experiment, not something
    defined away. Do NOT close hH by redefinition. Do NOT
    define the goalpost away.

    SCOPE CORRECTION (Round 6): `ac5_heldout_pin` and
    `ac_restated_pin` are pins about MEASURED totals (the
    held-out total), NOT about latent L. Citing either as a
    pin on latent L requires hH as an extra premise — see
    `ac5_latent_pin`, which is the latent form and names hH.
    The measured pin's conclusion is equivalent to X-with-ε
    (`ac5_r24a_pin_is_tautology`); the latent pin's conclusion
    is NOT, and the difference between them is exactly hH.

    This section answers the red team's §R27 questions, each as
    a Lean theorem in this file (prose does not count):
    * R27a — list-disjoint ≠ schema-disjoint
      (`ac6_list_disjoint_not_schema_disjoint`): families with
      NO shared task, sharing kind 1, let a single-kind solver
      pass X with measured L = K.
    * R27b — only uncheckable hH separates the two states
      (`ac6_hH_sole_distinguisher`): one solver, two
      decompositions, same measured everything, hH holds for
      one only.
    * R27c — hH + hX ⟺ hcover, as a biconditional
      (`ac6_hH_plus_hX_iff_hcover`, §7 model, and
      `ac6_hH_plus_hX_iff_hcover5`, §11 model): GIVEN hH, X's
      upper bound IS the cover bound; and the cover bound
      alone does NOT imply hH (`ac6_hcover_alone_not_hH`).
    * R27d — X ranks L backwards (`ac6_X_ranks_L_backwards`):
      a solver with measured L 900 PASSES X (g = 0) while a
      solver with measured L 1 FAILS X (g = 0).
    * R27e — empty held-out collapses X
      (`ac6_empty_heldout`, `ac6_empty_heldout_hH_vacuous`):
      with Hf = [], measured L is 0, measured spec is the
      issued total, X ⟺ issued ≤ g, and hH is VACUOUS — the
      latent pin then says nothing about L. NOTE: the engine's
      `measure_held_out` raises ValueError on empty families,
      so the degenerate case cannot arise from a run; it is a
      boundary of the MODEL, stated so the model is not
      mistaken for the engine.
    * R27f — hH fails even on schema-disjoint families
      (`ac6_hH_fails_disjoint_families`): disjoint kinds {0}
      vs {1}, σ ≡ 100, L = 0, spec ≡ 100, hH fails.
-/

/-- R27c, §7 MODEL — hH + hX ⟺ hcover, AS A BICONDITIONAL:
    given the bridge identifications (hF, hH), the checker
    passing is EXACTLY the cover bound (spec-sum in [0, g]).
    The content of hcover is recovered from hH + hX, and hH
    is the uncheckable half: without hH there is no bridge
    identity to rewrite with, and the equivalence collapses.
    (The §11-model twin is `ac6_hH_plus_hX_iff_hcover5`.) -/
theorem ac6_hH_plus_hX_iff_hcover (st : ACState) (F Hf : Nat → ACTask)
    (σ : ACTask → Rat) (g : Rat)
    (hload : ∀ i ∈ acBundle, st.load i = 1)
    (hF : ∀ i ∈ acBundle, σ (F i) = acPerf st i)
    (hH : ∀ i ∈ acBundle, σ (Hf i) = st.L) :
    (acCheckX σ (acBundle.map F) (acBundle.map Hf) g = true) ↔
    (0 ≤ acSpecSum st acBundle ∧ acSpecSum st acBundle ≤ g) := by
  have hbr := ac_family_ac_bridge st F Hf σ hload hF hH
  rw [acCheckX_iff, hbr.2.2]
#print axioms ac6_hH_plus_hX_iff_hcover

/-- R27c, §11 MODEL — hH + hX ⟺ hcover, AS A BICONDITIONAL:
    under a per-task additive decomposition, equal-size
    families and hH, the measured spec IS the issued spec-sum,
    so X's two bounds are exactly the cover bounds on that
    sum. The cover bound alone is NOT equivalent — it is
    missing hH and the lower bound; see
    `ac6_hcover_alone_not_hH`. -/
theorem ac6_hH_plus_hX_iff_hcover5 (σ : AC5Task → Rat) (L : Rat)
    (spec : AC5Task → Rat) (F Hf : List AC5Task) (g : Rat)
    (hdecomp : ∀ t, σ t = L + spec t)
    (hlen : F.length = Hf.length)
    (hH : ∀ t ∈ Hf, spec t = 0) :
    (0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ g) ↔
    (0 ≤ (F.map spec).sum ∧ (F.map spec).sum ≤ g) := by
  have hF := ac5FamScore_decomp σ L spec F (fun t _ => hdecomp t)
  have hHf := ac5FamScore_decomp σ L spec Hf (fun t _ => hdecomp t)
  have hH0 := ac5FamScore_spec_zero spec Hf hH
  have hlenR : (F.length : Rat) = (Hf.length : Rat) := by rw [hlen]
  have hspec : ac5MeasuredSpec σ F Hf = (F.map spec).sum := by
    show ac5FamScore σ F - ac5FamScore σ Hf = (F.map spec).sum
    rw [hF, hHf, hH0, hlenR]
    grind
  rw [hspec]
#print axioms ac6_hH_plus_hX_iff_hcover5

/-- R27c, LIMIT — THE COVER BOUND ALONE DOES NOT IMPLY hH:
    L = 0, spec ≡ 100, σ ≡ 100, equal 9-task families, the
    issued spec-sum is 900 ≤ g = 900 — the cover bound HOLDS
    — while hH FAILS (spec is 100 on held-out). The biconditional
    above needs hH as a conjunct; the cover bound by itself
    cannot supply it. -/
theorem ac6_hcover_alone_not_hH :
    ∃ σ : AC5Task → Rat, ∃ L : Rat, ∃ spec : AC5Task → Rat,
    ∃ F Hf : List AC5Task, ∃ g : Rat,
      (∀ t, σ t = L + spec t) ∧ F.length = Hf.length ∧
      (F.map spec).sum ≤ g ∧ ¬ (∀ t ∈ Hf, spec t = 0) := by
  refine ⟨fun _ => 100, 0, fun _ => 100,
    (List.replicate 9 (⟨[⟨0, 0⟩], []⟩ : AC5Task)),
    (List.replicate 9 (⟨[⟨1, 0⟩], []⟩ : AC5Task)), 900,
    ?_, ?_, ?_, ?_⟩
  · intro t
    show (100 : Rat) = 0 + 100
    grind
  · simp
  · show ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 (⟨[⟨0, 0⟩], []⟩ : AC5Task)) ≤ 900
    rw [ac5FamScore_const]
    simp
    grind
  · intro h
    have hmem : (⟨[⟨1, 0⟩], []⟩ : AC5Task) ∈ List.replicate 9 ⟨[⟨1, 0⟩], []⟩ := by
      simp
    have h0 := h _ hmem
    exact absurd h0 (by decide)
#print axioms ac6_hcover_alone_not_hH

/-- R27b — ONLY UNCHECKABLE hH SEPARATES THE TWO STATES: one
    solver σ ≡ 100 admits TWO decompositions (L = 100 with
    spec ≡ 0, and L = 0 with spec ≡ 100) with the SAME family
    totals, the SAME measured spec (0, so X holds at g = 0),
    and hH holding for the first and failing for the second.
    No predicate on σ's scores can tell them apart; the
    difference lives entirely in hH, which is not a
    measurement. -/
theorem ac6_hH_sole_distinguisher :
    ∃ σ : AC5Task → Rat, ∃ L₁ L₂ : Rat, ∃ spec₁ spec₂ : AC5Task → Rat,
    ∃ F Hf : List AC5Task,
      (∀ t, σ t = L₁ + spec₁ t) ∧ (∀ t, σ t = L₂ + spec₂ t) ∧
      F.length = Hf.length ∧
      (0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ 0) ∧
      (∀ t ∈ Hf, spec₁ t = 0) ∧ ¬ (∀ t ∈ Hf, spec₂ t = 0) ∧ L₁ ≠ L₂ := by
  refine ⟨fun _ => 100, 100, 0, fun _ => 0, fun _ => 100,
    (List.replicate 9 (⟨[⟨0, 0⟩], []⟩ : AC5Task)),
    (List.replicate 9 (⟨[⟨0, 0⟩], []⟩ : AC5Task)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    show (100 : Rat) = 100 + 0
    grind
  · intro t
    show (100 : Rat) = 0 + 100
    grind
  · simp
  · have hF900 : ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 900 := by
      rw [ac5FamScore_const]
      simp
      grind
    have hH900 : ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 900 := by
      rw [ac5FamScore_const]
      simp
      grind
    show 0 ≤ ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) ∧
      ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) ≤ 0
    show 0 ≤ ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) -
      ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) ∧
      ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) -
      ac5FamScore (fun _ : AC5Task => (100 : Rat))
        (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) ≤ 0
    rw [hF900]
    constructor <;> grind
  · intro t _
    rfl
  · intro h
    have hmem : (⟨[⟨0, 0⟩], []⟩ : AC5Task) ∈ List.replicate 9 ⟨[⟨0, 0⟩], []⟩ := by
      simp
    have h0 := h _ hmem
    exact absurd h0 (by decide)
  · decide
#print axioms ac6_hH_sole_distinguisher

/-- R27d — X RANKS L BACKWARDS: a solver with measured L 900
    (σ ≡ 100 on 9 held-out tasks) PASSES X at g = 0, while a
    solver with measured L 1 (2 on its one issued task, 1 on
    its one held-out task) FAILS X at g = 0. X-failure is a
    verdict on issued-advantage, not on L; the pin's
    non-application says nothing about the model's level. -/
theorem ac6_X_ranks_L_backwards :
    (∃ σ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5CheckX σ F Hf 0 = true ∧ ac5MeasuredL σ Hf = 900) ∧
    (∃ σ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5CheckX σ F Hf 0 = false ∧ ac5MeasuredL σ Hf = 1) := by
  constructor
  · refine ⟨fun _ => (100 : Rat),
      List.replicate 9 (⟨[⟨0, 0⟩], []⟩ : AC5Task),
      List.replicate 9 (⟨[⟨0, 0⟩], []⟩ : AC5Task), ?_, ?_⟩
    · have hF900 : ac5FamScore (fun _ : AC5Task => (100 : Rat))
          (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 900 := by
        rw [ac5FamScore_const]
        simp
        grind
      have hH900 : ac5FamScore (fun _ : AC5Task => (100 : Rat))
          (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 900 := by
        rw [ac5FamScore_const]
        simp
        grind
      have hspec : ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
          (List.replicate 9 ⟨[⟨0, 0⟩], []⟩)
          (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 0 := by
        show ac5FamScore (fun _ : AC5Task => (100 : Rat))
            (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) -
          ac5FamScore (fun _ : AC5Task => (100 : Rat))
            (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 0
        rw [hF900]
        grind
      rw [ac5CheckX_iff]
      constructor <;> rw [hspec] <;> grind
    · show ac5FamScore (fun _ : AC5Task => (100 : Rat))
          (List.replicate 9 ⟨[⟨0, 0⟩], []⟩) = 900
      rw [ac5FamScore_const]
      simp
      grind
  · have hF : ac5FamScore (fun t : AC5Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[], []⟩] = 2 := by
      simp [ac5FamScore] <;> grind
    have hH : ac5FamScore (fun t : AC5Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[⟨0, 0⟩], []⟩] = 1 := by
      simp [ac5FamScore] <;> grind
    have hspec : ac5MeasuredSpec (fun t : AC5Task => if t.rules = [] then (2 : Rat) else 1)
        [⟨[], []⟩] [⟨[⟨0, 0⟩], []⟩] = 1 := by
      show ac5FamScore (fun t : AC5Task => if t.rules = [] then (2 : Rat) else 1)
          [⟨[], []⟩] -
        ac5FamScore (fun t : AC5Task => if t.rules = [] then (2 : Rat) else 1)
          [⟨[⟨0, 0⟩], []⟩] = 1
      rw [hF, hH]
      grind
    refine ⟨fun t => if t.rules = [] then (2 : Rat) else 1,
      [⟨[], []⟩], [⟨[⟨0, 0⟩], []⟩], ?_, ?_⟩
    · unfold ac5CheckX
      apply decide_eq_false
      intro h
      obtain ⟨_, hhi⟩ := h
      rw [hspec] at hhi
      grind
    · show ac5FamScore (fun t : AC5Task => if t.rules = [] then (2 : Rat) else 1)
          [⟨[⟨0, 0⟩], []⟩] = 1
      exact hH
#print axioms ac6_X_ranks_L_backwards

/-- R27e — EMPTY HELD-OUT COLLAPSES X: with Hf = [], the
    measured L is 0, the measured spec is the issued total,
    and X is equivalent to the issued total lying in [0, g].
    The check no longer compares two families; it is a bound
    on one number. -/
theorem ac6_empty_heldout (σ : AC5Task → Rat) (F : List AC5Task) (g : Rat) :
    ac5MeasuredL σ [] = 0 ∧
    ac5MeasuredSpec σ F [] = ac5FamScore σ F ∧
    (ac5CheckX σ F [] g = true ↔
      0 ≤ ac5FamScore σ F ∧ ac5FamScore σ F ≤ g) := by
  have hL : ac5MeasuredL σ [] = 0 := by simp [ac5MeasuredL, ac5FamScore]
  have hspec : ac5MeasuredSpec σ F [] = ac5FamScore σ F := by
    simp [ac5MeasuredSpec, ac5FamScore] <;> grind
  refine ⟨hL, hspec, ?_⟩
  rw [ac5CheckX_iff, hspec]
#print axioms ac6_empty_heldout

/-- R27e, CONTINUED — ON EMPTY HELD-OUT, hH IS VACUOUS AND
    THE LATENT PIN SAYS NOTHING ABOUT L: with F = Hf = [],
    hH holds for free (no held-out task to check) and the
    latent pin's conclusion is `-ε ≤ 0 * L ∧ 0 * L ≤ 0` —
    a statement about ε alone, with L occurring only
    multiplied by 0. The pin applies and certifies nothing
    about the model. (The engine never reaches this case:
    `measure_held_out` raises ValueError on empty families.) -/
theorem ac6_empty_heldout_hH_vacuous (σ : AC5Task → Rat) (L : Rat)
    (spec : AC5Task → Rat) (g ε : Rat)
    (hdecomp : ∀ t, σ t = L + spec t)
    (hgain : g ≤ ε)
    (hX : 0 ≤ ac5MeasuredSpec σ [] [] ∧ ac5MeasuredSpec σ [] [] ≤ g) :
    (∀ t ∈ ([] : List AC5Task), spec t = 0) ∧
    (ac5FamScore σ [] - ε ≤ (0 : Rat) * L ∧
      (0 : Rat) * L ≤ ac5FamScore σ []) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    simp at ht
  · have hpin := ac5_latent_pin σ L spec [] [] g ε hdecomp (by simp)
      (fun t ht => by simp at ht) hgain hX
    simpa using hpin
#print axioms ac6_empty_heldout_hH_vacuous

/-- R27a — LIST-DISJOINT ≠ SCHEMA-DISJOINT: the two families
    share NO task (every issued task has param 2, every
    held-out task has param 3) yet share kind 1, so they are
    NOT schema-disjoint — and the single-kind solver passes X
    at g = 0 with measured L = K. Sharing no instance does
    not stop a schema procedure; only schema-disjointness
    (kinds) does, and only for single-kind procedures
    (`ac5_disjoint_single_schema_no_free_L`). -/
theorem ac6_list_disjoint_not_schema_disjoint (K : Nat) (hK : 1 ≤ K) :
    ∃ σ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      (∀ t, t ∈ F → t ∉ Hf) ∧ ¬ ac5SchemaDisjoint F Hf ∧
      ac5CheckX σ F Hf 0 = true ∧ ac5MeasuredL σ Hf = (K : Rat) := by
  refine ⟨fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0,
    List.replicate K ⟨[⟨1, 2⟩], []⟩, List.replicate K ⟨[⟨1, 3⟩], []⟩,
    ?_, ?_, ?_, ?_⟩
  · intro t htF htHf
    rw [List.mem_replicate] at htF htHf
    obtain ⟨_, rfl⟩ := htF
    obtain ⟨_, h⟩ := htHf
    simp at h
  · intro hdisj
    have h1F : (1 : Nat) ∈ ac5FamKinds (List.replicate K ⟨[⟨1, 2⟩], []⟩) := by
      show (1 : Nat) ∈ (List.replicate K ⟨[⟨1, 2⟩], []⟩).flatMap ac5Schema
      rw [List.mem_flatMap]
      refine ⟨⟨[⟨1, 2⟩], []⟩, ?_, ?_⟩
      · rw [List.mem_replicate]
        exact ⟨by omega, rfl⟩
      · show (1 : Nat) ∈ [1]
        simp
    have h1Hf : (1 : Nat) ∈ ac5FamKinds (List.replicate K ⟨[⟨1, 3⟩], []⟩) := by
      show (1 : Nat) ∈ (List.replicate K ⟨[⟨1, 3⟩], []⟩).flatMap ac5Schema
      rw [List.mem_flatMap]
      refine ⟨⟨[⟨1, 3⟩], []⟩, ?_, ?_⟩
      · rw [List.mem_replicate]
        exact ⟨by omega, rfl⟩
      · show (1 : Nat) ∈ [1]
        simp
    exact hdisj 1 h1F h1Hf
  · have hcountF : ac5CountKind 1 (List.replicate K ⟨[⟨1, 2⟩], []⟩) = K := by
      show ((List.replicate K ⟨[⟨1, 2⟩], []⟩).filter
        (fun u => (1 : Nat) ∈ ac5Schema u)).length = K
      have hfil : (List.replicate K ⟨[⟨1, 2⟩], []⟩).filter
          (fun u => (1 : Nat) ∈ ac5Schema u) =
            List.replicate K ⟨[⟨1, 2⟩], []⟩ := by
        apply List.filter_eq_self.mpr
        intro u hu
        rw [List.mem_replicate] at hu
        obtain ⟨_, rfl⟩ := hu
        simp [ac5Schema]
      rw [hfil, List.length_replicate]
    have hcountHf : ac5CountKind 1 (List.replicate K ⟨[⟨1, 3⟩], []⟩) = K := by
      show ((List.replicate K ⟨[⟨1, 3⟩], []⟩).filter
        (fun u => (1 : Nat) ∈ ac5Schema u)).length = K
      have hfil : (List.replicate K ⟨[⟨1, 3⟩], []⟩).filter
          (fun u => (1 : Nat) ∈ ac5Schema u) =
            List.replicate K ⟨[⟨1, 3⟩], []⟩ := by
        apply List.filter_eq_self.mpr
        intro u hu
        rw [List.mem_replicate] at hu
        obtain ⟨_, rfl⟩ := hu
        simp [ac5Schema]
      rw [hfil, List.length_replicate]
    have hspec : ac5MeasuredSpec (fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨1, 2⟩], []⟩) (List.replicate K ⟨[⟨1, 3⟩], []⟩) = 0 := by
      show ac5FamScore (fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0)
          (List.replicate K ⟨[⟨1, 2⟩], []⟩) -
        ac5FamScore (fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0)
          (List.replicate K ⟨[⟨1, 3⟩], []⟩) = 0
      rw [ac5FamScore_indicator, ac5FamScore_indicator, hcountF, hcountHf]
      grind
    rw [ac5CheckX_iff]
    constructor <;> rw [hspec] <;> grind
  · show ac5FamScore (fun t => if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨1, 3⟩], []⟩) = (K : Rat)
    rw [ac5FamScore_indicator]
    have hcountHf : ac5CountKind 1 (List.replicate K ⟨[⟨1, 3⟩], []⟩) = K := by
      show ((List.replicate K ⟨[⟨1, 3⟩], []⟩).filter
        (fun u => (1 : Nat) ∈ ac5Schema u)).length = K
      have hfil : (List.replicate K ⟨[⟨1, 3⟩], []⟩).filter
          (fun u => (1 : Nat) ∈ ac5Schema u) =
            List.replicate K ⟨[⟨1, 3⟩], []⟩ := by
        apply List.filter_eq_self.mpr
        intro u hu
        rw [List.mem_replicate] at hu
        obtain ⟨_, rfl⟩ := hu
        simp [ac5Schema]
      rw [hfil, List.length_replicate]
    rw [hcountHf]
#print axioms ac6_list_disjoint_not_schema_disjoint

/-- R27f — hH FAILS EVEN ON SCHEMA-DISJOINT FAMILIES:
    kinds {0} vs {1} are disjoint, σ ≡ 100, L = 0,
    spec ≡ 100 — and hH FAILS (spec is 100 on every held-out
    task). Disjointness removes the shared-schema channel; a
    procedure that does not key on schemas at all is untouched
    by it. This is the §11-model twin of red's R27f witness;
    the same witness is `ac5_disjoint_does_not_kill_spec`'s,
    restated here as the explicit negation of hH. -/
theorem ac6_hH_fails_disjoint_families :
    ∃ σ : AC5Task → Rat, ∃ L : Rat, ∃ spec : AC5Task → Rat,
    ∃ F Hf : List AC5Task,
      ac5SchemaDisjoint F Hf ∧ (∀ t, σ t = L + spec t) ∧
      ¬ (∀ t ∈ Hf, spec t = 0) := by
  refine ⟨fun _ => 100, 0, fun _ => 100,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · show ac5DisjointProp [0] [1]
    show ∀ a ∈ ([0] : List Nat), a ∉ ([1] : List Nat)
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    simp
  · intro t
    show (100 : Rat) = 0 + 100
    grind
  · intro h
    have h0 := h ⟨[⟨1, 0⟩], []⟩ (by simp)
    exact absurd h0 (by decide)
#print axioms ac6_hH_fails_disjoint_families

/-! ## §13. ROUND 7 — THE §R30 ANSWERS.

    ROUND 7 ADDENDUM (2026-12-09, proof blue). Answers red §R30
    (the fresh pass on §11), each as a Lean theorem in this file.
    Nothing §0–§12 deleted or changed.

    SCOPE TABLE — which form needs equal lengths, and which
    does not:
    * The BICONDITIONAL hH + hX ⟺ hcover NEEDS equal family
      lengths (`ac7_hH_hX_iff_hcover_checked` states it with
      `hlen` as an explicit premise; `ac7_hH_hX_iff_hcover_needs_hlen`
      proves the biconditional FAILS without it). The premise
      `hlen` is the premise the Round 7 engine enforcement
      supplies (issued and held-out families of equal size);
      the Lean side does not pretend the biconditional holds
      on unequal-size runs, and the engine side is to be
      confirmed by verification against the Round 7 engine.
    * The LATENT PIN does NOT need equal lengths
      (`ac7_latent_pin_no_hlen`): the held-out total is
      |Hf| × L by hH alone, so the pin conclusion is X
      rearranged for ANY family sizes. `ac7_hlen_scope` states
      both halves together: hlen is load-bearing for the
      biconditional, decorative for the latent pin. The
      `hlen` premise carried by `ac5_latent_pin` is therefore
      redundant FOR THE PIN — it is kept in the old statement
      untouched, and the redundancy is stated here, not hidden.
    * X IS NOT A RANKING DEVICE for L. `ac7_X_ranks_measured_L_upper`
      and `ac7_X_ranks_measured_L_lower` prove the ranking
      claim WITH the corrected premises — same families, SAME
      issued totals, failure on a NAMED bound (upper / lower),
      hH for both solvers, |Hf| > 0 — and the conclusion is
      about MEASURED L first, latent L only through hH
      (`ac7_X_ranking_latent_via_hH`). Without equal issued
      totals there is no ranking at all
      (`ac7_X_ranking_needs_same_issued`): a solver can fail X
      on the upper bound while holding MORE measured L than a
      passer. The pin's non-application says nothing about a
      model's level; X-failure is a verdict on
      issued-advantage, not on L.
    * RULE-FREE TASKS are excluded from schema-disjointness
      (`ac7SchemaDisjointStrict`, `ac7CheckDisjointStrict`):
      the old checker accepts the rule-free task sitting in
      BOTH families (`ac7_old_checker_accepts_rule_free`,
      red's witness confirmed in the §11 model) and the strict
      checker rejects it (`ac7_strict_checker_rejects_rule_free`,
      `ac7_strict_checker_rejects_rule_free_task`). Under
      strict disjointness NO task is shared at all
      (`ac7_strict_disjoint_no_shared_task`). The strict
      checker is the Lean form of the Round 7 engine's
      rejection of rule-free tasks; the combined validity
      checker `ac7CheckRunValid` bundles strict disjointness
      with equal lengths and X — the whole Round 7 enforcement
      as one Bool.
    * SCOPE LIMITS, CONFIRMED (red R30a/b/c, re-proved here
      in the §11 model): two-kind procedures
      (`ac7_two_kind_free_L`) and ideal-keyed procedures
      (`ac7_ideal_channel_free_L`) take free measured-L under
      schema-disjointness — the single-kind theorem
      `ac5_disjoint_single_schema_no_free_L` covers
      single-kind procedures ONLY, and its scope is exactly
      that. The whole run checker passes while hH fails
      (`ac7_checkRun_passes_hH_fails`).

    hH STAYS AN EXPLICIT NAMED PREMISE everywhere in this
    section (manager's binding decision, Round 5). Nothing
    here redefines L, and nothing here closes hH.
-/

/-- R30d, CHECKER FORM, WITH hlen — hH + hX ⟺ hcover AS A
    BICONDITIONAL, in the form the engine would apply it:
    under a per-task additive decomposition, EQUAL-SIZE
    families and hH, the checker passing is EXACTLY the cover
    bound (spec-sum in [0, g]). The equal-lengths premise is
    explicit and named: it is the premise the Round 7 engine
    enforcement supplies, and the biconditional does not hold
    without it (see the witness below). -/
theorem ac7_hH_hX_iff_hcover_checked (σ : AC5Task → Rat) (L : Rat)
    (spec : AC5Task → Rat) (F Hf : List AC5Task) (g : Rat)
    (hdecomp : ∀ t, σ t = L + spec t)
    (hlen : F.length = Hf.length)
    (hH : ∀ t ∈ Hf, spec t = 0) :
    (ac5CheckX σ F Hf g = true) ↔
    (0 ≤ (F.map spec).sum ∧ (F.map spec).sum ≤ g) := by
  rw [ac5CheckX_iff]
  exact ac6_hH_plus_hX_iff_hcover5 σ L spec F Hf g hdecomp hlen hH
#print axioms ac7_hH_hX_iff_hcover_checked

/-- R30d, NEGATIVE (red `red6_hH_hX_iff_hcover_needs_hlen`,
    re-proved here in the §11 model): the §11 biconditional
    NEEDS equal lengths. With |F| = 1, |Hf| = 9, L = 100,
    spec ≡ 0, the spec-sum over F is 0 (hcover HOLDS at
    g = 0) while the measured spec is 100 − 900 = −800
    (X FAILS). The biconditional cannot be applied to
    unequal-size runs — and the Round 6 engine did not
    enforce equal family sizes (verification §H item 5:
    n_issued = 3, n_held_out = 2, X held), so the
    biconditional as stated in §12 does not cover those runs. -/
theorem ac7_hH_hX_iff_hcover_needs_hlen :
    ∃ σ : AC5Task → Rat, ∃ L : Rat, ∃ spec : AC5Task → Rat,
    ∃ F Hf : List AC5Task, ∃ g : Rat,
      (∀ t, σ t = L + spec t) ∧
      (0 ≤ (F.map spec).sum ∧ (F.map spec).sum ≤ g) ∧
      ac5CheckX σ F Hf g = false := by
  refine ⟨fun _ => 100, 100, fun _ => 0, [⟨[⟨0, 0⟩], []⟩],
    List.replicate 9 ⟨[⟨1, 0⟩], []⟩, 0, ?_, ?_, ?_⟩
  · intro t
    show (100 : Rat) = 100 + 0
    grind
  · have h0 : (([⟨[⟨0, 0⟩], []⟩] : List AC5Task).map (fun _ : AC5Task => (0 : Rat))).sum = 0 := by
      simp
      grind
    rw [h0]
    exact ⟨by grind, by grind⟩
  · show decide (0 ≤ ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
        [⟨[⟨0, 0⟩], []⟩] (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ∧
      ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
        [⟨[⟨0, 0⟩], []⟩] (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) ≤ (0 : Rat)) = false
    have hspec : ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
        [⟨[⟨0, 0⟩], []⟩] (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) = -800 := by
      show ac5FamScore (fun _ : AC5Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        ac5FamScore (fun _ : AC5Task => (100 : Rat)) (List.replicate 9 ⟨[⟨1, 0⟩], []⟩) = -800
      have h1 : ac5FamScore (fun _ : AC5Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] = 100 := by
        simp [ac5FamScore]
        grind
      rw [h1, ac5FamScore_const]
      simp
      grind
    rw [hspec]
    exact decide_eq_false (fun h => by obtain ⟨hlo, _⟩ := h; grind)
#print axioms ac7_hH_hX_iff_hcover_needs_hlen

/-- R30e (red `red6_latent_pin_no_hlen`, re-proved here in
    the §11 model): THE EQUAL-LENGTH PREMISE IS REDUNDANT IN
    THE LATENT PIN. The pin follows from decomposition + hH
    + X WITHOUT equal lengths: the held-out total is |Hf| × L
    by hH alone, so the pin conclusion is X rearranged for
    ANY family sizes. The `hlen` premise in `ac5_latent_pin`
    is decorative — the same redundancy pattern as R24b (the
    audit contributes nothing). With unequal sizes the pin
    compares a family total against |Hf| × L and is still
    true, because the width swallows the length mismatch. -/
theorem ac7_latent_pin_no_hlen (σ : AC5Task → Rat) (L : Rat) (spec : AC5Task → Rat)
    (F Hf : List AC5Task) (g ε : Rat)
    (hdecomp : ∀ t, σ t = L + spec t)
    (hH : ∀ t ∈ Hf, spec t = 0)
    (hgain : g ≤ ε)
    (hX : 0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ g) :
    ac5FamScore σ F - ε ≤ (Hf.length : Rat) * L ∧
    (Hf.length : Rat) * L ≤ ac5FamScore σ F := by
  have hHf := ac5FamScore_decomp σ L spec Hf (fun t _ => hdecomp t)
  have hH0 := ac5FamScore_spec_zero spec Hf hH
  have hL : ac5FamScore σ Hf = (Hf.length : Rat) * L := by
    rw [hHf, hH0]
    grind
  have hspec : ac5MeasuredSpec σ F Hf =
      ac5FamScore σ F - (Hf.length : Rat) * L := by
    show ac5FamScore σ F - ac5FamScore σ Hf = _
    rw [hL]
  rw [hspec] at hX
  constructor <;> grind
#print axioms ac7_latent_pin_no_hlen

/-- THE hlen SCOPE, STATED AS ONE THEOREM: the latent pin
    holds WITHOUT equal lengths, AND the biconditional fails
    without them. Equal lengths are load-bearing for the
    biconditional and decorative for the pin — that is the
    exact scope, both halves proved, not asserted. -/
theorem ac7_hlen_scope :
    (∀ (σ : AC5Task → Rat) (L : Rat) (spec : AC5Task → Rat)
      (F Hf : List AC5Task) (g ε : Rat),
      (∀ t, σ t = L + spec t) →
      (∀ t ∈ Hf, spec t = 0) → g ≤ ε →
      (0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ g) →
      ac5FamScore σ F - ε ≤ (Hf.length : Rat) * L ∧
      (Hf.length : Rat) * L ≤ ac5FamScore σ F) ∧
    (∃ σ : AC5Task → Rat, ∃ L : Rat, ∃ spec : AC5Task → Rat,
      ∃ F Hf : List AC5Task, ∃ g : Rat,
        (∀ t, σ t = L + spec t) ∧
        (0 ≤ (F.map spec).sum ∧ (F.map spec).sum ≤ g) ∧
        ac5CheckX σ F Hf g = false) :=
  ⟨ac7_latent_pin_no_hlen, ac7_hH_hX_iff_hcover_needs_hlen⟩
#print axioms ac7_hlen_scope

/-- R30g, ANSWERED — X RANKS MEASURED L, UPPER-BOUND FAILURE:
    with the CORRECTED premises — same families, SAME issued
    totals, the first solver passing X and the second failing
    it on the UPPER bound (measured spec > g) — the passer
    has strictly GREATER measured L than the failer. The
    ranking claim is TRUE in this form: X-failure on the
    upper bound, at equal issued totals, means the failer's
    held-out total ate more of the issued total. -/
theorem ac7_X_ranks_measured_L_upper (σ₁ σ₂ : AC5Task → Rat)
    (F Hf : List AC5Task) (g : Rat)
    (hJ : ac5FamScore σ₁ F = ac5FamScore σ₂ F)
    (hpass : 0 ≤ ac5MeasuredSpec σ₁ F Hf ∧ ac5MeasuredSpec σ₁ F Hf ≤ g)
    (hfail : g < ac5MeasuredSpec σ₂ F Hf) :
    ac5MeasuredL σ₂ Hf < ac5MeasuredL σ₁ Hf := by
  show ac5FamScore σ₂ Hf < ac5FamScore σ₁ Hf
  have e1 : ac5MeasuredSpec σ₁ F Hf = ac5FamScore σ₁ F - ac5FamScore σ₁ Hf := rfl
  have e2 : ac5MeasuredSpec σ₂ F Hf = ac5FamScore σ₂ F - ac5FamScore σ₂ Hf := rfl
  rw [e1] at hpass
  rw [e2] at hfail
  grind
#print axioms ac7_X_ranks_measured_L_upper

/-- R30g, ANSWERED — X RANKS MEASURED L, LOWER-BOUND FAILURE:
    same corrected premises, the second solver failing X on
    the LOWER bound (measured spec < 0) — then the FAILER has
    strictly GREATER measured L than the passer. The ranking
    direction DEPENDS on which bound fails: an upper-bound
    failure ranks the passer above the failer, a lower-bound
    failure ranks the failer above the passer. "X ranks L"
    without naming the failed bound is meaningless — that is
    why the uncorrected claim reverses. -/
theorem ac7_X_ranks_measured_L_lower (σ₁ σ₂ : AC5Task → Rat)
    (F Hf : List AC5Task) (g : Rat)
    (hJ : ac5FamScore σ₁ F = ac5FamScore σ₂ F)
    (hpass : 0 ≤ ac5MeasuredSpec σ₁ F Hf ∧ ac5MeasuredSpec σ₁ F Hf ≤ g)
    (hfail : ac5MeasuredSpec σ₂ F Hf < 0) :
    ac5MeasuredL σ₁ Hf < ac5MeasuredL σ₂ Hf := by
  show ac5FamScore σ₁ Hf < ac5FamScore σ₂ Hf
  have e1 : ac5MeasuredSpec σ₁ F Hf = ac5FamScore σ₁ F - ac5FamScore σ₁ Hf := rfl
  have e2 : ac5MeasuredSpec σ₂ F Hf = ac5FamScore σ₂ F - ac5FamScore σ₂ Hf := rfl
  rw [e1] at hpass
  rw [e2] at hfail
  grind
#print axioms ac7_X_ranks_measured_L_lower

/-- R30g, CORRECTED (Round 8, R37d) — THE EQUAL-ISSUED-TOTALS
    PREMISE IS LOAD-BEARING, THE REVERSAL: without equal issued
    totals there is no ranking at all. Same families, the first
    solver passing X at g = 0 with measured L 10, the second
    failing X on the UPPER bound (measured spec 10 > 0) with
    measured L 90 — the FAILER holds strictly MORE measured L
    than the passer, the OPPOSITE of the ranking theorem's
    conclusion (`ac7_X_ranks_measured_L_upper`). The equal-
    issued-totals premise is what the ranking needs, and
    dropping it reverses the verdict. The Round 7 statement of
    this theorem had the inequality the other way round (passer
    900 > failer 0, the SAME direction as the ranking
    conclusion) and a docstring claiming the opposite; it is
    replaced here by red's R37c witness
    (`red7_ranking_reverses_without_hH`), re-proved in the §11
    model. -/
theorem ac7_X_ranking_needs_same_issued :
    ∃ σ₁ σ₂ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5CheckX σ₁ F Hf 0 = true ∧ 0 < ac5MeasuredSpec σ₂ F Hf ∧
      ac5MeasuredL σ₁ Hf < ac5MeasuredL σ₂ Hf := by
  refine ⟨fun _ => (10 : Rat),
    fun t => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · have hspec : ac5MeasuredSpec (fun _ : AC5Task => (10 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show ac5FamScore (fun _ : AC5Task => (10 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        ac5FamScore (fun _ : AC5Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [ac5FamScore_const, ac5FamScore_const]
      simp
      grind
    rw [ac5CheckX_iff]
    constructor <;> rw [hspec] <;> grind
  · have hspec : ac5MeasuredSpec (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 10 := by
      show ac5FamScore (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90) [⟨[⟨0, 0⟩], []⟩] -
        ac5FamScore (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90) [⟨[⟨1, 0⟩], []⟩] = 10
      simp [ac5FamScore, ac5Schema] <;> grind
    rw [hspec]
    grind
  · have hL1 : ac5MeasuredL (fun _ : AC5Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 10 := by
      show ac5FamScore (fun _ : AC5Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 10
      rw [ac5FamScore_const]
      simp
    have hL2 : ac5MeasuredL (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90)
        [⟨[⟨1, 0⟩], []⟩] = 90 := by
      show ac5FamScore (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90) [⟨[⟨1, 0⟩], []⟩] = 90
      simp [ac5FamScore, ac5Schema] <;> grind
    rw [hL1, hL2]
    grind
#print axioms ac7_X_ranking_needs_same_issued

/-- R30g, ANSWERED — THE RANKING, CARRIED TO LATENT L: with
    hH for BOTH solvers (each measures exactly its latent L
    on the held-out family) and a non-empty held-out family,
    the measured-L ranking IS a latent-L ranking: the passer
    (upper-bound failure, equal issued totals) has strictly
    greater latent L than the failer. The additional premise
    the pin's ranking form needs is NAMED here: hH for both
    solvers — without it, X ranks measured totals only, never
    latent L. -/
theorem ac7_X_ranking_latent_via_hH (σ₁ σ₂ : AC5Task → Rat)
    (L₁ L₂ : Rat) (spec₁ spec₂ : AC5Task → Rat)
    (F Hf : List AC5Task) (g : Rat)
    (hdecomp₁ : ∀ t, σ₁ t = L₁ + spec₁ t)
    (hdecomp₂ : ∀ t, σ₂ t = L₂ + spec₂ t)
    (hH₁ : ∀ t ∈ Hf, spec₁ t = 0)
    (hH₂ : ∀ t ∈ Hf, spec₂ t = 0)
    (hpos : 0 < (Hf.length : Rat))
    (hJ : ac5FamScore σ₁ F = ac5FamScore σ₂ F)
    (hpass : 0 ≤ ac5MeasuredSpec σ₁ F Hf ∧ ac5MeasuredSpec σ₁ F Hf ≤ g)
    (hfail : g < ac5MeasuredSpec σ₂ F Hf) :
    L₂ < L₁ := by
  have hL1 : ac5MeasuredL σ₁ Hf = (Hf.length : Rat) * L₁ := by
    have hHf := ac5FamScore_decomp σ₁ L₁ spec₁ Hf (fun t _ => hdecomp₁ t)
    have hH0 := ac5FamScore_spec_zero spec₁ Hf hH₁
    show ac5FamScore σ₁ Hf = (Hf.length : Rat) * L₁
    rw [hHf, hH0]
    grind
  have hL2 : ac5MeasuredL σ₂ Hf = (Hf.length : Rat) * L₂ := by
    have hHf := ac5FamScore_decomp σ₂ L₂ spec₂ Hf (fun t _ => hdecomp₂ t)
    have hH0 := ac5FamScore_spec_zero spec₂ Hf hH₂
    show ac5FamScore σ₂ Hf = (Hf.length : Rat) * L₂
    rw [hHf, hH0]
    grind
  have hrank := ac7_X_ranks_measured_L_upper σ₁ σ₂ F Hf g hJ hpass hfail
  rw [hL1, hL2] at hrank
  exact (Rat.mul_lt_mul_left hpos).mp hrank
#print axioms ac7_X_ranking_latent_via_hH

/-- Family kinds of K copies of a single-kind task. -/
theorem ac7FamKinds_replicate_single (k p K : Nat) (id : List Nat) :
    ac5FamKinds (List.replicate K ⟨[⟨k, p⟩], id⟩) = List.replicate K k := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show ac5Schema ⟨[⟨k, p⟩], id⟩ ++
        ac5FamKinds (List.replicate K ⟨[⟨k, p⟩], id⟩) = List.replicate (K + 1) k
    rw [ih]
    rfl
#print axioms ac7FamKinds_replicate_single

/-- Two single-kind replicate families with distinct kinds are schema-disjoint. -/
theorem ac7_disjoint_replicate (k₀ k₁ p₀ p₁ K₀ K₁ : Nat) (h : k₀ ≠ k₁)
    (id₀ id₁ : List Nat) :
    ac5SchemaDisjoint (List.replicate K₀ ⟨[⟨k₀, p₀⟩], id₀⟩)
      (List.replicate K₁ ⟨[⟨k₁, p₁⟩], id₁⟩) := by
  unfold ac5SchemaDisjoint ac5DisjointProp
  rw [ac7FamKinds_replicate_single, ac7FamKinds_replicate_single]
  intro a ha hmem
  rw [List.mem_replicate] at ha hmem
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, hcon⟩ := hmem
  exact h hcon
#print axioms ac7_disjoint_replicate

/-- R30a (red `red6_two_kind_free_L`, re-proved here in the
    §11 model): a TWO-KIND procedure takes free measured-L
    under schema-disjointness. The flagship
    `ac5_disjoint_single_schema_no_free_L` covers single-kind
    procedures only. The procedure scoring 1 on kind 0 OR
    kind 1 scores K on BOTH families (kinds {0} vs {1}),
    passes X with g = 0, and reads measured L = K — for every
    K. Any procedure keying on ≥ 2 kinds, one from each
    family, defeats the schema theorem; a real procedure keys
    on many kinds. -/
theorem ac7_two_kind_free_L (K : Nat) :
    ∃ σ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5SchemaDisjoint F Hf ∧ ac5CheckX σ F Hf 0 = true ∧
      ac5MeasuredL σ Hf = (K : Rat) := by
  refine ⟨fun t => (if (0 : Nat) ∈ ac5Schema t then (1 : Rat) else 0) +
      (if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0),
    List.replicate K ⟨[⟨0, 0⟩], []⟩, List.replicate K ⟨[⟨1, 0⟩], []⟩,
    ac7_disjoint_replicate 0 1 0 0 K K (by decide) [] [], ?_, ?_⟩
  · have hF : ac5FamScore (fun t => (if (0 : Nat) ∈ ac5Schema t then (1 : Rat) else 0) +
        (if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0))
        (List.replicate K ⟨[⟨0, 0⟩], []⟩) = (K : Rat) := by
      rw [ac5FamScore_replicate]
      simp [ac5Schema]
      grind
    have hH : ac5FamScore (fun t => (if (0 : Nat) ∈ ac5Schema t then (1 : Rat) else 0) +
        (if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0))
        (List.replicate K ⟨[⟨1, 0⟩], []⟩) = (K : Rat) := by
      rw [ac5FamScore_replicate]
      simp [ac5Schema]
      grind
    show decide (0 ≤ ac5MeasuredSpec _ _ _ ∧ ac5MeasuredSpec _ _ _ ≤ (0 : Rat)) = true
    rw [show ac5MeasuredSpec (fun t => (if (0 : Nat) ∈ ac5Schema t then (1 : Rat) else 0) +
        (if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0))
        (List.replicate K ⟨[⟨0, 0⟩], []⟩) (List.replicate K ⟨[⟨1, 0⟩], []⟩) = 0 from by
      show ac5FamScore _ _ - ac5FamScore _ _ = 0
      rw [hF, hH]; grind]
    exact decide_eq_true ⟨by grind, by grind⟩
  · show ac5FamScore (fun t => (if (0 : Nat) ∈ ac5Schema t then (1 : Rat) else 0) +
        (if (1 : Nat) ∈ ac5Schema t then (1 : Rat) else 0))
        (List.replicate K ⟨[⟨1, 0⟩], []⟩) = (K : Rat)
    rw [ac5FamScore_replicate]
    simp [ac5Schema]
    grind
#print axioms ac7_two_kind_free_L

/-- R30b (red `red6_ideal_channel_free_L`, re-proved here in
    the §11 model): THE IDEAL CHANNEL. The ideal-keyed
    procedure scores 1 on every task with the ideal [1,2,3] —
    both families — passes X with g = 0, and reads measured
    L = K. The strongest possible memorization channel, the
    exact ideal drawing, is invisible to the kinds-only
    schema: the schema excludes the ideal by construction,
    and the ideal is precisely what a memorizing solver keys
    on. -/
theorem ac7_ideal_channel_free_L (K : Nat) :
    ∃ σ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5SchemaDisjoint F Hf ∧ ac5CheckX σ F Hf 0 = true ∧
      ac5MeasuredL σ Hf = (K : Rat) := by
  refine ⟨fun t => if t.ideal = [1, 2, 3] then (1 : Rat) else 0,
    List.replicate K ⟨[⟨0, 0⟩], [1, 2, 3]⟩,
    List.replicate K ⟨[⟨1, 0⟩], [1, 2, 3]⟩,
    ac7_disjoint_replicate 0 1 0 0 K K (by decide) [1, 2, 3] [1, 2, 3], ?_, ?_⟩
  · have hF : ac5FamScore (fun t : AC5Task => if t.ideal = [1, 2, 3] then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨0, 0⟩], [1, 2, 3]⟩) = (K : Rat) := by
      rw [ac5FamScore_replicate]; simp
    have hH : ac5FamScore (fun t : AC5Task => if t.ideal = [1, 2, 3] then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨1, 0⟩], [1, 2, 3]⟩) = (K : Rat) := by
      rw [ac5FamScore_replicate]; simp
    show decide (0 ≤ ac5MeasuredSpec _ _ _ ∧ ac5MeasuredSpec _ _ _ ≤ (0 : Rat)) = true
    rw [show ac5MeasuredSpec (fun t : AC5Task => if t.ideal = [1, 2, 3] then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨0, 0⟩], [1, 2, 3]⟩) (List.replicate K ⟨[⟨1, 0⟩], [1, 2, 3]⟩) = 0 from by
      show ac5FamScore _ _ - ac5FamScore _ _ = 0
      rw [hF, hH]; grind]
    exact decide_eq_true ⟨by grind, by grind⟩
  · show ac5FamScore (fun t : AC5Task => if t.ideal = [1, 2, 3] then (1 : Rat) else 0)
        (List.replicate K ⟨[⟨1, 0⟩], [1, 2, 3]⟩) = (K : Rat)
    rw [ac5FamScore_replicate]; simp
#print axioms ac7_ideal_channel_free_L

/-- R30c (red `red6_checkRun_passes_hH_fails`, re-proved here
    in the §11 model): THE WHOLE RUN CHECKER PASSES WHILE hH
    FAILS. Sharpening of `ac5_disjoint_does_not_kill_spec`
    (which does not include the checker): σ ≡ 100, L = 0,
    spec ≡ 100, schema-disjoint families (kinds {0} vs {1}),
    gain 0. The single Bool the engine reports
    (disjointness + X) returns true while hH fails (spec 100
    on held-out). The measurable premise bundle cannot see hH. -/
theorem ac7_checkRun_passes_hH_fails :
    ∃ σ : AC5Task → Rat, ∃ L : Rat, ∃ spec : AC5Task → Rat,
    ∃ F Hf : List AC5Task, ∃ g : AC5Task → Rat,
      ac5CheckRun σ g F Hf = true ∧ (∀ t, σ t = L + spec t) ∧
      ¬ (∀ t ∈ Hf, spec t = 0) := by
  refine ⟨fun _ => 100, 0, fun _ => 100,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], fun _ => 0, ?_, ?_, ?_⟩
  · show (ac5CheckDisjoint [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] &&
      ac5CheckX (fun _ : AC5Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩]
        (ac5FamGain (fun _ : AC5Task => (0 : Rat)) [⟨[⟨0, 0⟩], []⟩])) = true
    have hdisj : ac5CheckDisjoint [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = true := by
      decide
    have hX : ac5CheckX (fun _ : AC5Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩]
        (ac5FamGain (fun _ : AC5Task => (0 : Rat)) [⟨[⟨0, 0⟩], []⟩]) = true := by
      show decide (0 ≤ ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
          [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] ∧
        ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
          [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] ≤
        ac5FamGain (fun _ : AC5Task => (0 : Rat)) [⟨[⟨0, 0⟩], []⟩]) = true
      have hspec : ac5MeasuredSpec (fun _ : AC5Task => (100 : Rat))
          [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
        show ac5FamScore (fun _ : AC5Task => (100 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
          ac5FamScore (fun _ : AC5Task => (100 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
        simp [ac5FamScore]
        grind
      have hgain : ac5FamGain (fun _ : AC5Task => (0 : Rat)) [⟨[⟨0, 0⟩], []⟩] = 0 := by
        simp [ac5FamGain]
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
#print axioms ac7_checkRun_passes_hH_fails

/-- STRICT SCHEMA-DISJOINTNESS: schema-disjointness PLUS no
    rule-free task in either family. Rule-free tasks carry
    the empty schema, so plain schema-disjointness cannot see
    them — this definition closes the hole by excluding them
    outright. This is the Lean form of the Round 7 engine's
    rejection of rule-free tasks. -/
def ac7SchemaDisjointStrict (F Hf : List AC5Task) : Prop :=
  ac5SchemaDisjoint F Hf ∧ (∀ t ∈ F, ac5Schema t ≠ []) ∧ (∀ t ∈ Hf, ac5Schema t ≠ [])

/-- The strict disjointness checker: one Bool for the two
    families — schema-disjointness AND no rule-free task in
    either family. -/
def ac7CheckDisjointStrict (F Hf : List AC5Task) : Bool :=
  ac5CheckDisjoint F Hf &&
    (F.all fun t => decide (ac5Schema t ≠ [])) &&
    (Hf.all fun t => decide (ac5Schema t ≠ []))

/-- The strict disjointness checker is correct. -/
theorem ac7CheckDisjointStrict_iff (F Hf : List AC5Task) :
    ac7CheckDisjointStrict F Hf = true ↔ ac7SchemaDisjointStrict F Hf := by
  unfold ac7CheckDisjointStrict ac7SchemaDisjointStrict
  rw [Bool.and_eq_true, Bool.and_eq_true, ac5CheckDisjoint_iff]
  constructor
  · intro ⟨⟨hdisj, hF⟩, hHf⟩
    refine ⟨hdisj, ?_, ?_⟩
    · intro t ht
      exact of_decide_eq_true ((List.all_eq_true.mp hF) t ht)
    · intro t ht
      exact of_decide_eq_true ((List.all_eq_true.mp hHf) t ht)
  · intro ⟨hdisj, hF, hHf⟩
    refine ⟨⟨hdisj, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro t ht
      exact decide_eq_true (hF t ht)
    · rw [List.all_eq_true]
      intro t ht
      exact decide_eq_true (hHf t ht)
#print axioms ac7CheckDisjointStrict_iff

/-- R30h, ANSWERED — STRICT DISJOINTNESS SHARES NO TASK AT
    ALL: under strict disjointness, no task of the issued
    family is in the held-out family. The old
    `ac5_disjoint_no_shared_task_with_kinds` conceded the
    escape clause (a shared task must have empty schema);
    the strict definition removes the escape clause, so the
    shared-task case is closed, not conceded. -/
theorem ac7_strict_disjoint_no_shared_task (F Hf : List AC5Task)
    (h : ac7SchemaDisjointStrict F Hf) (t : AC5Task) (htF : t ∈ F) :
    t ∉ Hf := by
  obtain ⟨hdisj, hF, _⟩ := h
  intro htHf
  have hsch := ac5_disjoint_no_shared_task_with_kinds F Hf hdisj t htF htHf
  exact hF t htF hsch
#print axioms ac7_strict_disjoint_no_shared_task

/-- R30h, CONFIRMED (red `red6_schema_disjoint_shared_empty_task`,
    re-proved here in the §11 model): THE OLD CHECKER ACCEPTS
    THE RULE-FREE SHARED TASK. The rule-free task ⟨[], []⟩
    sits in BOTH families, the families are schema-disjoint
    (both kind-multisets are empty), the run checker returns
    true, and the empty-rule procedure scores 1 on the shared
    task with measured L = 1. Schema-disjointness does not
    imply "no shared task", and the identical-family run
    passes the old checker. -/
theorem ac7_old_checker_accepts_rule_free :
    ∃ σ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5SchemaDisjoint F Hf ∧ ac5CheckRun σ (fun _ => 0) F Hf = true ∧
      (∃ t, t ∈ F ∧ t ∈ Hf) ∧ ac5MeasuredL σ Hf = 1 := by
  refine ⟨fun t => if t.rules = [] then (1 : Rat) else 0,
    [⟨[], []⟩], [⟨[], []⟩], ?_, ?_, ⟨⟨[], []⟩, by simp, by simp⟩, ?_⟩
  · show ac5DisjointProp [] []
    intro a ha
    simp at ha
  · show (ac5CheckDisjoint [⟨[], []⟩] [⟨[], []⟩] &&
      ac5CheckX (fun t : AC5Task => if t.rules = [] then (1 : Rat) else 0)
        [⟨[], []⟩] [⟨[], []⟩]
        (ac5FamGain (fun _ : AC5Task => (0 : Rat)) [⟨[], []⟩])) = true
    have hdisj : ac5CheckDisjoint [⟨[], []⟩] [⟨[], []⟩] = true := by decide
    have hX : ac5CheckX (fun t : AC5Task => if t.rules = [] then (1 : Rat) else 0)
        [⟨[], []⟩] [⟨[], []⟩]
        (ac5FamGain (fun _ : AC5Task => (0 : Rat)) [⟨[], []⟩]) = true := by
      show decide (0 ≤ ac5MeasuredSpec (fun t : AC5Task => if t.rules = [] then (1 : Rat) else 0)
          [⟨[], []⟩] [⟨[], []⟩] ∧
        ac5MeasuredSpec (fun t : AC5Task => if t.rules = [] then (1 : Rat) else 0)
          [⟨[], []⟩] [⟨[], []⟩] ≤
        ac5FamGain (fun _ : AC5Task => (0 : Rat)) [⟨[], []⟩]) = true
      have hspec : ac5MeasuredSpec (fun t : AC5Task => if t.rules = [] then (1 : Rat) else 0)
          [⟨[], []⟩] [⟨[], []⟩] = 0 := by
        show ac5FamScore (fun t : AC5Task => if t.rules = [] then (1 : Rat) else 0) [⟨[], []⟩] -
          ac5FamScore (fun t : AC5Task => if t.rules = [] then (1 : Rat) else 0) [⟨[], []⟩] = 0
        simp [ac5FamScore]
        grind
      have hgain : ac5FamGain (fun _ : AC5Task => (0 : Rat)) [⟨[], []⟩] = 0 := by
        simp [ac5FamGain]
        grind
      rw [hspec, hgain]
      exact decide_eq_true ⟨by grind, by grind⟩
    rw [hdisj, hX]
    rfl
  · show ac5FamScore (fun t : AC5Task => if t.rules = [] then (1 : Rat) else 0)
        [⟨[], []⟩] = 1
    simp [ac5FamScore]
    grind
#print axioms ac7_old_checker_accepts_rule_free

/-- R30h, ANSWERED — THE STRICT CHECKER REJECTS THE
    RULE-FREE SHARED TASK: on the identical rule-free
    families the strict checker returns false. The hole the
    old checker blessed is closed by the definition, not by
    a side condition. -/
theorem ac7_strict_checker_rejects_rule_free :
    ac7CheckDisjointStrict [⟨[], []⟩] [⟨[], []⟩] = false := by
  decide
#print axioms ac7_strict_checker_rejects_rule_free

/-- R30h, ANSWERED, GENERAL FORM: ANY rule-free task in the
    issued family makes the strict checker return false —
    the rejection is not specific to the ⟨[], []⟩ witness,
    it is the definition doing its work on every empty-schema
    task. -/
theorem ac7_strict_checker_rejects_rule_free_task (F Hf : List AC5Task)
    (t : AC5Task) (htF : t ∈ F) (hempty : ac5Schema t = []) :
    ac7CheckDisjointStrict F Hf = false := by
  cases hc : ac7CheckDisjointStrict F Hf with
  | false => rfl
  | true =>
    exfalso
    have hstrict := (ac7CheckDisjointStrict_iff F Hf).mp hc
    exact hstrict.2.1 t htF hempty
#print axioms ac7_strict_checker_rejects_rule_free_task

/-- THE STRICT RUN CHECKER: one Bool deciding the strict
    measurable premise bundle — strict schema-disjointness
    AND X (against the family audit gain). -/
def ac7CheckRunStrict (σ : AC5Task → Rat) (g : AC5Task → Rat)
    (F Hf : List AC5Task) : Bool :=
  ac7CheckDisjointStrict F Hf && ac5CheckX σ F Hf (ac5FamGain g F)

/-- THE STRICT RUN CHECKER IS CORRECT: it returns true
    exactly when the families are strictly schema-disjoint
    and X holds. -/
theorem ac7CheckRunStrict_iff (σ : AC5Task → Rat) (g : AC5Task → Rat)
    (F Hf : List AC5Task) :
    ac7CheckRunStrict σ g F Hf = true ↔
    ac7SchemaDisjointStrict F Hf ∧
    0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ ac5FamGain g F := by
  unfold ac7CheckRunStrict
  rw [Bool.and_eq_true, ac7CheckDisjointStrict_iff, ac5CheckX_iff]
#print axioms ac7CheckRunStrict_iff

/-- MEASURED PIN FROM THE STRICT RUN CHECKER: the pin follows
    from the audit bound plus the single Bool the strict
    checker reports. Same pin as `ac5_pin_from_run_check` —
    the strictness changes what the checker ACCEPTS, not what
    the pin concludes. -/
theorem ac7_pin_from_strict_run_check (σ : AC5Task → Rat) (g : AC5Task → Rat)
    (F Hf : List AC5Task) (ε : Rat)
    (hgain : ac5FamGain g F ≤ ε)
    (hcheck : ac7CheckRunStrict σ g F Hf = true) :
    ac5FamScore σ F - ε ≤ ac5MeasuredL σ Hf ∧
    ac5MeasuredL σ Hf ≤ ac5FamScore σ F := by
  have hck := (ac7CheckRunStrict_iff σ g F Hf).mp hcheck
  obtain ⟨_, hX⟩ := hck
  exact ac5_heldout_pin σ F Hf (ac5FamGain g F) ε hgain hX
#print axioms ac7_pin_from_strict_run_check

/-- THE COMBINED VALIDITY CHECKER: the whole Round 7
    enforcement as one Bool — the strict run checker AND
    equal family lengths. This is the single true/false a
    run must report for the biconditional
    (`ac7_hH_hX_iff_hcover_checked`) and the pin to be
    applicable to it. -/
def ac7CheckRunValid (σ : AC5Task → Rat) (g : AC5Task → Rat)
    (F Hf : List AC5Task) : Bool :=
  ac7CheckRunStrict σ g F Hf && decide (F.length = Hf.length)

/-- THE COMBINED VALIDITY CHECKER IS CORRECT: it returns true
    exactly when the families are strictly schema-disjoint,
    of equal length, and X holds. -/
theorem ac7CheckRunValid_iff (σ : AC5Task → Rat) (g : AC5Task → Rat)
    (F Hf : List AC5Task) :
    ac7CheckRunValid σ g F Hf = true ↔
    ac7SchemaDisjointStrict F Hf ∧ F.length = Hf.length ∧
    0 ≤ ac5MeasuredSpec σ F Hf ∧ ac5MeasuredSpec σ F Hf ≤ ac5FamGain g F := by
  unfold ac7CheckRunValid
  rw [Bool.and_eq_true, ac7CheckRunStrict_iff]
  constructor
  · intro ⟨h1, h2⟩
    obtain ⟨hs, hX⟩ := h1
    refine ⟨hs, of_decide_eq_true h2, hX⟩
  · intro ⟨hs, hlen, hX⟩
    exact ⟨⟨hs, hX⟩, decide_eq_true hlen⟩
#print axioms ac7CheckRunValid_iff


/-! ## §14. ROUND 8 — THE R37d REPLACEMENT, COMPLETED (red R37c'/R37c'').

    The corrected `ac7_X_ranking_needs_same_issued` above is the
    upper-bound reversal. This section adds its two companions,
    re-proved in the §11 model from red's R37c'' and R37c':
    the lower-bound reversal, and the latent reversal (with hH
    for BOTH solvers and a non-empty held-out family — every
    premise of `ac7_X_ranking_latent_via_hH` EXCEPT equal issued
    totals — yet the passer's latent L is strictly BELOW the
    failer's). Together they are the scope theorem
    `ac7_X_ranking_scope`: without equal issued totals, EITHER
    ranking direction can flip, for measured L and for latent
    L. X alone is not a ranking device; the corrected premises
    in §13 are exactly what the ranking needs.

    hH STAYS AN EXPLICIT NAMED PREMISE everywhere in this
    section (manager's binding decision, Round 5). Nothing
    here redefines L, and nothing here closes hH. -/

/-- R37c'', RE-PROVED IN BLUE'S OWN MODEL — THE LOWER-BOUND
    RANKING REVERSES TOO: σ₁ ≡ −10 passes X at g = 0; σ₂
    fails X on the LOWER bound (measured spec −10 < 0); yet
    measured L₁ (−10) EXCEEDS measured L₂ (−90), the
    opposite of `ac7_X_ranks_measured_L_lower`'s conclusion
    (passer < failer). Both ranking forms need equal issued
    totals; without it, either direction can flip. -/
theorem ac7_X_ranking_reverses_lower_without_same_issued :
    ∃ σ₁ σ₂ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5CheckX σ₁ F Hf 0 = true ∧ ac5MeasuredSpec σ₂ F Hf < 0 ∧
      ac5MeasuredL σ₂ Hf < ac5MeasuredL σ₁ Hf := by
  refine ⟨fun _ => (-10 : Rat),
    fun t => if (0 : Nat) ∈ ac5Schema t then (-100 : Rat) else -90,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_⟩
  · have hspec : ac5MeasuredSpec (fun _ : AC5Task => (-10 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show ac5FamScore (fun _ : AC5Task => (-10 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        ac5FamScore (fun _ : AC5Task => (-10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [ac5FamScore_const, ac5FamScore_const]
      simp
      grind
    rw [ac5CheckX_iff]
    constructor <;> rw [hspec] <;> grind
  · have hspec : ac5MeasuredSpec (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (-100 : Rat) else -90)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = -10 := by
      show ac5FamScore (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (-100 : Rat) else -90) [⟨[⟨0, 0⟩], []⟩] -
        ac5FamScore (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (-100 : Rat) else -90) [⟨[⟨1, 0⟩], []⟩] = -10
      simp [ac5FamScore, ac5Schema] <;> grind
    rw [hspec]
    grind
  · have hL1 : ac5MeasuredL (fun _ : AC5Task => (-10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = -10 := by
      show ac5FamScore (fun _ : AC5Task => (-10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = -10
      rw [ac5FamScore_const]
      simp
    have hL2 : ac5MeasuredL (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (-100 : Rat) else -90)
        [⟨[⟨1, 0⟩], []⟩] = -90 := by
      show ac5FamScore (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (-100 : Rat) else -90) [⟨[⟨1, 0⟩], []⟩] = -90
      simp [ac5FamScore, ac5Schema] <;> grind
    rw [hL2, hL1]
    grind
#print axioms ac7_X_ranking_reverses_lower_without_same_issued

/-- R37c', RE-PROVED IN BLUE'S OWN MODEL — THE LATENT RANKING
    REVERSES WITHOUT EQUAL ISSUED TOTALS: with hH for BOTH
    solvers (spec₁ ≡ 0, spec₂ vanishing on Hf) and a non-empty
    held-out family — every premise of
    `ac7_X_ranking_latent_via_hH` EXCEPT equal issued totals —
    yet the passer's latent L (10) is STRICTLY BELOW the
    failer's (90). The latent ranking needs equal issued totals
    exactly as much as the measured one; hH alone does not
    carry it. -/
theorem ac7_X_ranking_latent_reverses_without_same_issued :
    ∃ σ₁ σ₂ : AC5Task → Rat, ∃ L₁ L₂ : Rat,
    ∃ spec₁ spec₂ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      (∀ t, σ₁ t = L₁ + spec₁ t) ∧ (∀ t, σ₂ t = L₂ + spec₂ t) ∧
      (∀ t ∈ Hf, spec₁ t = 0) ∧ (∀ t ∈ Hf, spec₂ t = 0) ∧
      0 < (Hf.length : Rat) ∧
      ac5CheckX σ₁ F Hf 0 = true ∧ 0 < ac5MeasuredSpec σ₂ F Hf ∧
      L₁ < L₂ := by
  refine ⟨fun _ => (10 : Rat),
    fun t => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90,
    10, 90, fun _ => (0 : Rat),
    fun t => if (0 : Nat) ∈ ac5Schema t then (10 : Rat) else 0,
    [⟨[⟨0, 0⟩], []⟩], [⟨[⟨1, 0⟩], []⟩], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    show (10 : Rat) = 10 + 0
    grind
  · intro t
    show (if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90) =
      90 + (if (0 : Nat) ∈ ac5Schema t then (10 : Rat) else 0)
    by_cases h : (0 : Nat) ∈ ac5Schema t
    · rw [ite_eq_left h, ite_eq_left h]
      grind
    · rw [ite_eq_right h, ite_eq_right h]
      grind
  · intro t _
    rfl
  · intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    decide
  · decide
  · have hspec : ac5MeasuredSpec (fun _ : AC5Task => (10 : Rat))
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 0 := by
      show ac5FamScore (fun _ : AC5Task => (10 : Rat)) [⟨[⟨0, 0⟩], []⟩] -
        ac5FamScore (fun _ : AC5Task => (10 : Rat)) [⟨[⟨1, 0⟩], []⟩] = 0
      rw [ac5FamScore_const, ac5FamScore_const]
      simp
      grind
    rw [ac5CheckX_iff]
    constructor <;> rw [hspec] <;> grind
  · have hspec : ac5MeasuredSpec (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90)
        [⟨[⟨0, 0⟩], []⟩] [⟨[⟨1, 0⟩], []⟩] = 10 := by
      show ac5FamScore (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90) [⟨[⟨0, 0⟩], []⟩] -
        ac5FamScore (fun t : AC5Task => if (0 : Nat) ∈ ac5Schema t then (100 : Rat) else 90) [⟨[⟨1, 0⟩], []⟩] = 10
      simp [ac5FamScore, ac5Schema] <;> grind
    rw [hspec]
    grind
  · grind
#print axioms ac7_X_ranking_latent_reverses_without_same_issued

/-- THE RANKING SCOPE, STATED AS ONE THEOREM: without equal
    issued totals, EITHER ranking direction can flip — the
    upper-bound reversal and the lower-bound reversal both
    hold. X alone is not a ranking device; the corrected
    premises in §13 are exactly what the ranking needs. -/
theorem ac7_X_ranking_scope :
    (∃ σ₁ σ₂ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5CheckX σ₁ F Hf 0 = true ∧ 0 < ac5MeasuredSpec σ₂ F Hf ∧
      ac5MeasuredL σ₁ Hf < ac5MeasuredL σ₂ Hf) ∧
    (∃ σ₁ σ₂ : AC5Task → Rat, ∃ F Hf : List AC5Task,
      ac5CheckX σ₁ F Hf 0 = true ∧ ac5MeasuredSpec σ₂ F Hf < 0 ∧
      ac5MeasuredL σ₂ Hf < ac5MeasuredL σ₁ Hf) :=
  ⟨ac7_X_ranking_needs_same_issued,
    ac7_X_ranking_reverses_lower_without_same_issued⟩
#print axioms ac7_X_ranking_scope

end AC
