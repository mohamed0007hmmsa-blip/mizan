import Foundation

/-
  GeneralTrainingNecessity.lean — Mizan proof progress, 2026-12-18.

  Mohamed's argument, formalised with its exact scope:

    "Any test that requires GENERAL training (not specialised
     training / memorisation) to succeed measures general
     capabilities, which are basic (necessary) for general
     intelligence."

  What is PROVEN here, under explicit premises:
  * If a score decomposes as general + narrow + noise - form,
    and the narrow and noise channels are bounded above while
    form loss is nonnegative, then a high enough score FORCES
    the general component to be high. Equivalently, a model
    whose general component is below threshold cannot pass:
    specialised training alone cannot buy the pass.
  * Training form: a score gain larger than the total possible
    narrow+noise gain forces a general-capability gain of the
    excess. So "only general training can produce this gain"
    is a theorem exactly when the narrow channels are bounded.
  * Breadth form: passing many families with low general
    component forces total narrow contribution to grow linearly
    in the number of families.
  * Memorisation form: a duplicate-free battery larger than a
    memorizer's table contains a task the memorizer cannot
    pass by table lookup.
  * GI form: IF general capability at threshold is a necessary
    component of GI (a named premise, Mohamed's definition),
    then failing the gate refutes GI in that sense; passing
    does NOT prove GI (other components may be absent).

  What is REFUTED here, with witnesses:
  * The unconditional claim. With unbounded narrow channel, a
    model with zero general component passes any threshold:
    specialised training CAN buy success if the test lets the
    narrow channel grow. The channel bounds are load-bearing.
  * High general component does not guarantee passing (form
    loss / negative noise can sink it).
  * Passing does not prove GI: a model can pass with the
    general component high and every other GI component absent.
  * Equal scores do not identify equal general components.

  Rust correspondence section: executable mirrors of the
  relational/nested verdict shape (all-rules conjunction,
  one violated rule kills the verdict, nested layers conjoin,
  attack results never enter the headline verdict), proven
  for all rule lists. This is a formal model of the Rust
  algorithms; the binary itself is covered by Rust tests and
  equivalence checks, not by this file.

  Lean 4.36.0, no Mathlib, no sorry, no native_decide,
  no empirical axioms. Every theorem: #print axioms.
-/

namespace GTN

/-! ## §1. Channel decomposition and the forcing theorem. -/

structure Channels where
  general : Rat
  narrow : Rat
  noise : Rat
  formLoss : Rat

def score (x : Channels) : Rat :=
  x.general + x.narrow + x.noise - x.formLoss

/-- PROVEN (forcing): narrow ≤ ε, noise ≤ δ, formLoss ≥ 0 and
    score ≥ T + ε + δ together force general ≥ T. Success at
    that level cannot be bought by the narrow channels. -/
theorem pass_forces_general (x : Channels) (T ε δ : Rat)
    (hn : x.narrow ≤ ε) (hz : x.noise ≤ δ)
    (hf : 0 ≤ x.formLoss) (hpass : T + ε + δ ≤ score x) :
    T ≤ x.general := by
  simp only [score] at hpass; grind
#print axioms pass_forces_general

/-- PROVEN (contrapositive): general below T cannot reach the
    pass level T + ε + δ under the same channel bounds. This
    is "specialised training alone cannot succeed", exactly. -/
theorem low_general_cannot_pass (x : Channels) (T ε δ : Rat)
    (hn : x.narrow ≤ ε) (hz : x.noise ≤ δ)
    (hf : 0 ≤ x.formLoss) (hlow : x.general < T) :
    score x < T + ε + δ := by
  simp only [score]; grind
#print axioms low_general_cannot_pass

/-- PROVEN (exact disjunction, no bounds assumed): passing at
    level T + ε + δ implies general ≥ T, OR narrow exceeds ε,
    OR noise exceeds δ, OR formLoss is negative. These are the
    only explanations of success in this model class. -/
theorem pass_disjunction (x : Channels) (T ε δ : Rat)
    (hpass : T + ε + δ ≤ score x) :
    T ≤ x.general ∨ ε < x.narrow ∨ δ < x.noise ∨
      x.formLoss < 0 := by
  by_cases h1 : T ≤ x.general
  · exact Or.inl h1
  by_cases h2 : ε < x.narrow
  · exact Or.inr (Or.inl h2)
  by_cases h3 : δ < x.noise
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : x.formLoss < 0
  · exact Or.inr (Or.inr (Or.inr h4))
  · exfalso; simp only [score] at hpass; grind
#print axioms pass_disjunction

/-- Tightness: general = T, narrow = ε, noise = δ, formLoss = 0
    attains score = T + ε + δ exactly. The pass level in the
    forcing theorem cannot be lowered. -/
theorem forcing_tight (T ε δ : Rat) :
    ∃ x : Channels, x.general = T ∧ x.narrow = ε ∧
      x.noise = δ ∧ x.formLoss = 0 ∧
      score x = T + ε + δ := by
  exact ⟨⟨T, ε, δ, 0⟩, rfl, rfl, rfl, rfl, by
    simp [score]; grind⟩
#print axioms forcing_tight

/-- PROVEN (ranking): if two models' narrow+noise-form channels
    differ by at most ε in total and the score gap exceeds ε,
    the higher scorer has the higher general component. -/
theorem ranking_forces_general (x y : Channels) (ε : Rat)
    (hchan : (y.narrow + y.noise - y.formLoss) -
      (x.narrow + x.noise - x.formLoss) ≤ ε)
    (hgap : ε < score y - score x) :
    x.general < y.general := by
  simp only [score] at hgap; grind
#print axioms ranking_forces_general

/-! ## §2. Training form: gains force general gains. -/

/-- PROVEN: if narrow gain ≤ ε, noise gain ≤ δ, form loss does
    not decrease by more than φ, and total score gain exceeds
    ε + δ + φ + γ, then general capability gained more than γ.
    A gain that large REQUIRES general training. -/
theorem gain_forces_general_gain (before after : Channels)
    (ε δ φ γ : Rat)
    (hn : after.narrow - before.narrow ≤ ε)
    (hz : after.noise - before.noise ≤ δ)
    (hf : before.formLoss - after.formLoss ≤ φ)
    (hgain : ε + δ + φ + γ < score after - score before) :
    γ < after.general - before.general := by
  simp only [score] at hgain; grind
#print axioms gain_forces_general_gain

/-- PROVEN (converse direction): general gain above γ plus
    narrow/noise/form channels not collapsing by more than
    ε + δ + φ in total yields score gain above γ - (ε+δ+φ).
    General training does show up in the score. -/
theorem general_gain_shows (before after : Channels)
    (ε δ φ γ : Rat)
    (hg : γ < after.general - before.general)
    (hn : -ε ≤ after.narrow - before.narrow)
    (hz : -δ ≤ after.noise - before.noise)
    (hf : after.formLoss - before.formLoss ≤ φ) :
    γ - (ε + δ + φ) < score after - score before := by
  simp only [score]; grind
#print axioms general_gain_shows

/-- PROVEN: zero general gain caps score gain at the total
    narrow+noise+form improvement. Pure specialised training
    has a provable ceiling exactly equal to its channel room. -/
theorem no_general_gain_caps_score (before after : Channels)
    (ε δ φ : Rat)
    (hg : after.general = before.general)
    (hn : after.narrow - before.narrow ≤ ε)
    (hz : after.noise - before.noise ≤ δ)
    (hf : before.formLoss - after.formLoss ≤ φ) :
    score after - score before ≤ ε + δ + φ := by
  simp only [score]; grind
#print axioms no_general_gain_caps_score

/-! ## §3. Breadth: narrow cost grows with families. -/

abbrev sumRat : List Rat → Rat := MizanFoundation.sumRat

/-- PROVEN: passing k families at level T with general
    component g forces total narrow contribution at least
    k * (T - g). Breadth multiplies the specialised cost;
    with g < T the required narrow total grows without bound
    in k, so any fixed narrow budget is eventually exceeded. -/
theorem breadth_narrow_cost (g T : Rat) (narrows : List Rat)
    (hpass : ∀ n ∈ narrows, T ≤ g + n) :
    (T - g) * narrows.length ≤ sumRat narrows := by
  apply MizanFoundation.sumRat_ge_of_all_ge
  intro n hn
  have := hpass n hn; grind
#print axioms breadth_narrow_cost

/-- PROVEN: under a total narrow budget B, passing k families
    at per-family narrow cost at least c requires k * c ≤ B. -/
theorem narrow_budget_bounds_breadth (narrows : List Rat)
    (c B : Rat) (hc : ∀ n ∈ narrows, c ≤ n)
    (hB : sumRat narrows ≤ B) :
    c * narrows.length ≤ B := by
  have := MizanFoundation.sumRat_ge_of_all_ge narrows c hc
  grind
#print axioms narrow_budget_bounds_breadth

/-! ## §4. Memorisation: freshness defeats tables. -/

/-- PROVEN: a duplicate-free battery strictly larger than a
    memorizer's table contains a task outside the table, so
    table lookup alone cannot pass the whole battery. -/
theorem fresh_battery_defeats_table {α : Type} [DecidableEq α]
    (battery table : List α) (hnd : battery.Nodup)
    (hbig : table.length < battery.length) :
    ∃ t ∈ battery, t ∉ table := by
  by_cases h : ∃ t ∈ battery, t ∉ table
  · exact h
  · exfalso
    have hsub : ∀ t ∈ battery, t ∈ table := by
      intro t ht
      by_cases ht' : t ∈ table
      · exact ht'
      · exact absurd ⟨t, ht, ht'⟩ h
    have := MizanFoundation.nodup_subset_length_le
      battery table hnd hsub
    omega
#print axioms fresh_battery_defeats_table

/-- PROVEN: for every finite table there is a battery size
    defeating it, and the defeating battery can be taken as
    distinct natural-numbered tasks. Freshness scales past
    any fixed memory. -/
theorem table_defeated_at_some_size (table : List Nat) :
    ∃ battery : List Nat, battery.Nodup ∧
      table.length < battery.length ∧
      ∃ t ∈ battery, t ∉ table := by
  refine ⟨List.range (table.length + 1),
    List.nodup_range, by simp, ?_⟩
  apply fresh_battery_defeats_table
  · exact List.nodup_range
  · simp
#print axioms table_defeated_at_some_size

/-! ## §5. GI form: necessary, not sufficient. -/

structure Agent where
  general : Rat
  other : Rat

/-- GI in Mohamed's sense, as a named definition: general
    capability at threshold AND the remaining components at
    threshold. The definition is a premise, not a discovery. -/
def IsGI (a : Agent) (T : Rat) : Prop :=
  T ≤ a.general ∧ T ≤ a.other

/-- PROVEN: GI implies the general component is at threshold.
    General capability is necessary for GI by this definition. -/
theorem gi_requires_general (a : Agent) (T : Rat)
    (h : IsGI a T) : T ≤ a.general := h.1
#print axioms gi_requires_general

/-- PROVEN: general below threshold refutes GI. Combined with
    §1, failing the engine gate under channel bounds refutes
    GI in this sense: the gate is a necessary gate. -/
theorem low_general_refutes_gi (a : Agent) (T : Rat)
    (hlow : a.general < T) : ¬ IsGI a T := by
  intro h; grind [h.1]
#print axioms low_general_refutes_gi

/-- PROVEN (composed gate): under channel bounds, failing to
    reach pass level T + ε + δ refutes GI, provided the
    agent's general component is the engine's general channel. -/
theorem gate_failure_refutes_gi (a : Agent) (x : Channels)
    (T ε δ φ : Rat) (hlink : x.general = a.general)
    (hn : -ε ≤ x.narrow) (hz : -δ ≤ x.noise)
    (hf : x.formLoss ≤ φ)
    (hfail : score x < T - ε - δ - φ) :
    ¬ IsGI a T := by
  apply low_general_refutes_gi
  by_cases h : a.general < T
  · exact h
  · exfalso
    simp only [score] at hfail; grind
#print axioms gate_failure_refutes_gi

/-! ## §6. Refutations: the unconditional forms are false. -/

/-- REFUTED: without a narrow-channel bound, zero general
    component passes any threshold. Specialised training CAN
    buy success in a test whose narrow channel is unbounded;
    the bounds in §1 are load-bearing, not decoration. -/
theorem unbounded_narrow_buys_pass (T : Rat) :
    ∃ x : Channels, x.general = 0 ∧ T ≤ score x := by
  exact ⟨⟨0, T, 0, 0⟩, rfl, by simp only [score]; grind⟩
#print axioms unbounded_narrow_buys_pass

/-- REFUTED: high general component does not guarantee
    passing; form loss alone can sink any general level. -/
theorem high_general_can_fail (T : Rat) :
    ∃ x : Channels, T ≤ x.general ∧ score x < T := by
  exact ⟨⟨T, 0, 0, 1⟩, by grind, by simp [score]; grind⟩
#print axioms high_general_can_fail

/-- REFUTED: passing does not prove GI. An agent with general
    component at threshold and other components absent passes
    the general gate and is not GI. Necessary ≠ sufficient. -/
theorem pass_not_gi (T : Rat) (hT : 0 < T) :
    ∃ a : Agent, T ≤ a.general ∧ ¬ IsGI a T := by
  exact ⟨⟨T, 0⟩, by grind, by
    simp [IsGI]; grind⟩
#print axioms pass_not_gi

/-- REFUTED: equal scores do not identify equal general
    components; narrow contribution can mask any general gap. -/
theorem equal_score_not_equal_general :
    ∃ x y : Channels, score x = score y ∧
      x.general ≠ y.general := by
  exact ⟨⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩,
    by simp only [score]; grind, by simp⟩
#print axioms equal_score_not_equal_general

/-- REFUTED: score gain does not by itself prove general gain;
    narrow gain alone can produce it. The channel-gain bounds
    in §2 are exactly what excludes this witness. -/
theorem gain_without_general_gain :
    ∃ before after : Channels,
      score before < score after ∧
      after.general = before.general := by
  exact ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩,
    by simp only [score]; grind, rfl⟩
#print axioms gain_without_general_gain

/-! ## §7. Rust correspondence strengthening.

  Executable mirrors of the verdict shape used by the Rust
  relational-rules and nested-attack extensions: a verdict is
  the conjunction of every rule outcome; one violated rule
  kills it; nested layers conjoin; attack outcomes are a
  separate value that cannot enter the headline verdict. -/

def allRules (outcomes : List Bool) : Bool :=
  outcomes.all id

theorem allRules_true_iff (outcomes : List Bool) :
    allRules outcomes = true ↔
      ∀ b ∈ outcomes, b = true := by
  simp [allRules, List.all_eq_true]
#print axioms allRules_true_iff

theorem one_violation_kills_verdict (outcomes : List Bool)
    (h : false ∈ outcomes) :
    allRules outcomes = false := by
  simp only [allRules, List.all_eq_false]
  exact ⟨false, h, by simp⟩
#print axioms one_violation_kills_verdict

theorem verdict_append (a b : List Bool) :
    allRules (a ++ b) = (allRules a && allRules b) := by
  simp [allRules, List.all_append]
#print axioms verdict_append

/-- Nested request-in-request: layers conjoin, so the nested
    verdict is true iff every layer's rules all hold. -/
def nestedVerdict (layers : List (List Bool)) : Bool :=
  layers.all allRules

theorem nestedVerdict_true_iff (layers : List (List Bool)) :
    nestedVerdict layers = true ↔
      ∀ layer ∈ layers, ∀ b ∈ layer, b = true := by
  simp [nestedVerdict, List.all_eq_true, allRules_true_iff]
#print axioms nestedVerdict_true_iff

theorem nested_one_violation_kills (layers : List (List Bool))
    (layer : List Bool) (hl : layer ∈ layers)
    (h : false ∈ layer) :
    nestedVerdict layers = false := by
  simp only [nestedVerdict, List.all_eq_false]
  exact ⟨layer, hl, by
    have := one_violation_kills_verdict layer h; grind⟩
#print axioms nested_one_violation_kills

/-- Attack separation: the headline verdict is a function of
    the headline outcomes only; changing attack outcomes
    cannot change it. -/
def headlineVerdict (headline _attack : List Bool) : Bool :=
  allRules headline

theorem attack_cannot_move_headline
    (headline attack₁ attack₂ : List Bool) :
    headlineVerdict headline attack₁ =
      headlineVerdict headline attack₂ := rfl
#print axioms attack_cannot_move_headline

/-- Break-threshold mirror: if every attempt at level ≥ L
    failed and some attempt was made at L, then no pass exists
    at or above L; a pass below L is untouched. -/
theorem break_threshold_no_pass_above
    (results : List (Nat × Bool)) (L : Nat)
    (hfail : ∀ r ∈ results, L ≤ r.1 → r.2 = false) :
    ¬ ∃ r ∈ results, L ≤ r.1 ∧ r.2 = true := by
  rintro ⟨r, hr, hL, hp⟩
  have := hfail r hr hL
  grind
#print axioms break_threshold_no_pass_above

/-- The composed statement, in one place: under bounded narrow
    and noise channels and nonnegative form loss, passing the
    engine gate forces general capability at threshold, and
    failing it refutes GI in Mohamed's necessary-component
    sense. Both directions keep every premise visible. -/
theorem general_training_necessity_composed
    (a : Agent) (x : Channels) (T ε δ φ : Rat)
    (hlink : x.general = a.general)
    (hn : x.narrow ≤ ε) (hz : x.noise ≤ δ)
    (hf : 0 ≤ x.formLoss)
    (hn' : -ε ≤ x.narrow) (hz' : -δ ≤ x.noise)
    (hf' : x.formLoss ≤ φ) :
    (T + ε + δ ≤ score x → T ≤ a.general) ∧
    (score x < T - ε - δ - φ → ¬ IsGI a T) := by
  constructor
  · intro hpass
    have := pass_forces_general x T ε δ hn hz hf hpass
    grind
  · intro hfail
    exact gate_failure_refutes_gi a x T ε δ φ hlink hn' hz'
      hf' hfail
#print axioms general_training_necessity_composed

/-! ## §8. No artificial cap on interlocking.

  Mohamed: do not put limits on interlocking dynamic rules.
  The engine's level-driven rule count `6 + 2 * level`, symbol
  count and nesting depth grow without a ceiling; the only
  bounds are mathematical feasibility and loud safety guards.
  Formally: every finite bound is exceeded at some level. -/

def rulesAtLevel (level : Nat) : Nat := 6 + 2 * level

theorem rules_unbounded (bound : Nat) :
    ∃ level, bound < rulesAtLevel level := by
  exact ⟨bound, by simp [rulesAtLevel]; omega⟩
#print axioms rules_unbounded

theorem rules_strictly_grow (a b : Nat) (h : a < b) :
    rulesAtLevel a < rulesAtLevel b := by
  simp [rulesAtLevel]; omega
#print axioms rules_strictly_grow

/-- Task-space growth is unbounded in interlocking choices:
    k binary rule choices give 2^k combinations, exceeding
    every finite bound at some k. -/
theorem interlocking_space_unbounded (bound : Nat) :
    ∃ k, bound < 2 ^ k := by
  have h : ∀ n : Nat, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        simp [Nat.pow_succ]; omega
      omega
  exact ⟨bound, h bound⟩
#print axioms interlocking_space_unbounded

end GTN
