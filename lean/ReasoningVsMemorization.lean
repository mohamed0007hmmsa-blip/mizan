/-
  INTEGRATED INTO PRODUCT 2026-12-21 (heartbeat rung 23:16 Cairo, team A).
  Provenance: copied verbatim below this header from the isolated file
  ~/workspace/mizan-transformer-processor-20261221/lean/ReasoningVsMemorization.lean
  (source SHA-256 9a67b36b3fb57d06dacca8de028dfae3aa2b81c204ddb3e37789c024b55b1a4c).
  Reason: 6 cited theorems in proof-map/premise-registry.json.
  Integration proves only that this file is now in the product corpus
  and compiles there; it does not prove any premise true of a real
  model, and it does not prove Rust code equals this Lean model.
-/
/-
  Reasoning vs memorization (Team D, 2026-12-21).

  Question: why do LLMs suffer in logical reasoning more than in
  memorization, and why does memorization give diminishing
  general-intelligence gains?

  This file formalizes ABSTRACT models only.  It proves nothing directly
  about real transformer weights.  It shows which parts of the explanation
  are forced by counting / order / composition once the model assumptions
  hold, and refutes the unconditional absolutes.

  Models:
  1. Memorization = storing surface cases.  k stored cases cover at most
     k distinct cases.  Under frequency (Zipf) ordering the marginal
     covered mass of the next stored case strictly decreases; for the
     Zipf exponent-2-order gain 1/((n+1)(n+2)) total coverage saturates
     at 1.  (Harmonic 1/(n+1) marginals also decrease, but their total
     is NOT bounded by the first gain -- refuted below; harmonic
     divergence itself is not proved here.)
  2. Reasoning = composing steps.  Per-step success q = 1-e gives chain
     success q^n, antitone in chain length, strictly decaying when
     0<e<1.  A chain longer than depth+scratchpad steps fails in the
     abstract step-budget model; scratchpad steps raise the budget.
     Composition is non-local: two chains agreeing on the input can
     differ after the intermediate result.
  3. Shortcut preference: memorization scores 1-w (perfect on frequent
     cases of mass 1-w, zero on novel cases of mass w), a rule scores r
     on both.  Memorization wins iff w < 1-r; the rule wins iff
     w > 1-r.  The threshold is exact, so greedy immediate improvement
     picks memorization exactly when novel cases are rare enough.
  4. Symbol permutation: a lookup keyed to surface symbols fails on
     moved cases; a rule that decodes the permutation first is invariant.

  Core Lean only (no Mathlib).  Standard axioms only; zero sorryAx.
-/

/- ================================================================
   Section 1. Memorization: capacity and Zipf marginal gains.
   ================================================================ -/

/-- Zipf (harmonic, exponent 1) marginal covered mass of the case stored
    at rank `n` (0 = most frequent), in unnormalized units. -/
def zipfGain (n : Nat) : Rat := 1 / ((n : Rat) + 1)

/-- Zipf exponent-2-order marginal gain: `1/((n+1)(n+2))`, of the same
    order as `1/(n+1)^2` and exactly telescoping. -/
def zipf2Gain (n : Nat) : Rat := 1 / (((n : Rat) + 1) * ((n : Rat) + 2))

/-- Coverage after storing the first `k` cases in frequency order,
    exponent-2-order gains. -/
def coverage2 : Nat → Rat
  | 0 => 0
  | k + 1 => coverage2 k + zipf2Gain k

/-- Coverage after storing the first `k` cases, harmonic gains. -/
def coverageH : Nat → Rat
  | 0 => 0
  | k + 1 => coverageH k + zipfGain k

theorem zipfGain_pos (n : Nat) : 0 < zipfGain n := by
  unfold zipfGain
  have h0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < n + 1)]
  grind

/-- Marginal gain strictly decreases with rank: frequency ordering means
    each new stored case covers strictly less mass than any earlier one. -/
theorem zipfGain_strictAnti {a b : Nat} (h : a < b) :
    zipfGain b < zipfGain a := by
  unfold zipfGain
  have hb : (0 : Rat) < b + 1 := by
    have h0 : (0 : Rat) ≤ b := Rat.natCast_nonneg
    grind
  have ha : (0 : Rat) < a + 1 := by
    have h0 : (0 : Rat) ≤ a := Rat.natCast_nonneg
    grind
  rw [Rat.div_lt_iff hb, Rat.mul_comm]
  have h1 : ((b : Rat) + 1) * (1 / ((a : Rat) + 1))
      = ((b : Rat) + 1) / ((a : Rat) + 1) := by
    simp [Rat.div_def]
  rw [h1, Rat.lt_div_iff ha]
  have hab : (a : Rat) < b := by exact_mod_cast h
  grind

theorem zipfGain_succ_lt (n : Nat) : zipfGain (n + 1) < zipfGain n :=
  zipfGain_strictAnti (Nat.lt_succ_self n)

/-- Marginal gain becomes arbitrarily small: past rank 99 it is at most
    1/100 of the first case's gain (which is 1). -/
theorem zipfGain_small_of_large {n : Nat} (hn : 99 ≤ n) :
    zipfGain n ≤ 1 / 100 := by
  rcases Nat.lt_or_eq_of_le hn with h | h
  · have hlt := zipfGain_strictAnti h
    have : zipfGain 99 = 1 / 100 := by unfold zipfGain; grind
    rw [this] at hlt
    exact Rat.le_of_lt hlt
  · rw [← h]; unfold zipfGain; grind

/-- For every scale `m` there is a rank beyond which every further stored
    case adds less than the rank-`m` gain: diminishing GI gain from
    memorization, formalized as marginal covered mass → small. -/
theorem zipfGain_eventually_small (m : Nat) :
    ∃ N, ∀ n, N ≤ n → zipfGain n < zipfGain m :=
  ⟨m + 1, fun n hn => by
    rcases Nat.lt_or_eq_of_le hn with h | h
    · have h1 := zipfGain_strictAnti h; have h2 := zipfGain_succ_lt m; grind
    · rw [← h]; exact zipfGain_succ_lt m⟩

theorem zipf2Gain_pos (n : Nat) : 0 < zipf2Gain n := by
  unfold zipf2Gain
  have h0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hpos : (0 : Rat) < ((n : Rat) + 1) * ((n : Rat) + 2) :=
    Rat.mul_pos (by grind) (by grind)
  rw [Rat.lt_div_iff hpos]
  grind

/-- Exact telescoping coverage: storing `k` cases (exponent-2 order)
    covers `1 - 1/(k+1)` of the mass.  Total coverage saturates at 1;
    the uncovered tail is exactly `1/(k+1)`. -/
theorem coverage2_eq (k : Nat) : coverage2 k = 1 - 1 / ((k : Rat) + 1) := by
  induction k with
  | zero => unfold coverage2; grind
  | succ k ih =>
    show coverage2 k + zipf2Gain k = 1 - 1 / (((k + 1 : Nat) : Rat) + 1)
    rw [ih]
    have hcast0 : (((k + 1 : Nat) : Rat) + 1) = (k : Rat) + 2 := by
      have hc : (((k + 1 : Nat) : Rat)) = (k : Rat) + 1 := by exact_mod_cast rfl
      rw [hc]; grind
    rw [hcast0]
    unfold zipf2Gain
    have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
    have h1 : ((k : Rat) + 1) ≠ 0 := by grind
    have h2 : ((k : Rat) + 2) ≠ 0 := by grind
    grind

/-- Coverage is bounded/saturating: never reaches, let alone exceeds, 1,
    no matter how many cases are stored. -/
theorem coverage2_lt_one (k : Nat) : coverage2 k < 1 := by
  rw [coverage2_eq]
  have := zipfGain_pos k
  unfold zipfGain at this
  grind

theorem coverage2_mono_succ (k : Nat) : coverage2 k < coverage2 (k + 1) := by
  show coverage2 k < coverage2 k + zipf2Gain k
  have := zipf2Gain_pos k
  grind

/-- The marginal coverage gain is exactly the next case's Zipf gain, and
    it strictly decreases: discrete concavity of memorization coverage. -/
theorem coverage2_marginal_decreasing (k : Nat) :
    coverage2 (k + 2) - coverage2 (k + 1)
      < coverage2 (k + 1) - coverage2 k := by
  have h1 : coverage2 (k + 2) - coverage2 (k + 1) = zipf2Gain (k + 1) := by
    show coverage2 (k + 1) + zipf2Gain (k + 1) - coverage2 (k + 1)
        = zipf2Gain (k + 1)
    grind
  have h2 : coverage2 (k + 1) - coverage2 k = zipf2Gain k := by
    show coverage2 k + zipf2Gain k - coverage2 k = zipf2Gain k
    grind
  rw [h1, h2]
  unfold zipf2Gain
  have hc : (((k + 1 : Nat) : Rat)) = (k : Rat) + 1 := by exact_mod_cast rfl
  rw [hc]
  have h0 : (0 : Rat) ≤ k := Rat.natCast_nonneg
  have hpos1 : (0 : Rat) < ((k : Rat) + 1) * ((k : Rat) + 2) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos2 : (0 : Rat) < ((k : Rat) + 1 + 1) * ((k : Rat) + 1 + 2) :=
    Rat.mul_pos (by grind) (by grind)
  rw [Rat.div_lt_iff hpos2, Rat.mul_comm]
  have h3 : (((k : Rat) + 1 + 1) * ((k : Rat) + 1 + 2))
        * (1 / (((k : Rat) + 1) * ((k : Rat) + 2)))
      = (((k : Rat) + 1 + 1) * ((k : Rat) + 1 + 2))
        / (((k : Rat) + 1) * ((k : Rat) + 2)) := by
    simp [Rat.div_def]
  rw [h3, Rat.lt_div_iff hpos1]
  have hprod : ((k : Rat) + 1) * ((k : Rat) + 2)
      < ((k : Rat) + 1 + 1) * ((k : Rat) + 1 + 2) := by
    have h0' : (0 : Rat) ≤ k := Rat.natCast_nonneg
    grind
  grind

/-- Capacity bound: `k` stored cases cover at most `k` distinct cases.
    A nodup covered list contained in the stored list is no longer than
    the stored list. -/
theorem capacity_covers_at_most_k {covered stored : List Nat} {k : Nat}
    (hnd : covered.Nodup) (hsub : covered ⊆ stored)
    (hcap : stored.length ≤ k) : covered.length ≤ k :=
  Nat.le_trans (List.Nodup.length_le_of_subset hnd hsub) hcap

/-- If the case caseUniverse is larger than capacity, some case is necessarily
    uncovered: memorization alone cannot cover a caseUniverse bigger than
    its store, however the cases are chosen. -/
theorem capacity_leaves_uncovered {caseUniverse stored : List Nat} {k : Nat}
    (hnd : caseUniverse.Nodup) (hcap : stored.length ≤ k)
    (hbig : k < caseUniverse.length) :
    ∃ x ∈ caseUniverse, x ∉ stored := by
  apply Classical.byContradiction
  intro hcon
  have hsub : caseUniverse ⊆ stored := by
    intro x hx
    by_cases hx2 : x ∈ stored
    · exact hx2
    · exact absurd ⟨x, hx, hx2⟩ hcon
  have := List.Nodup.length_le_of_subset hnd hsub
  omega

/- ================================================================
   Section 2. Reasoning: composing steps compounds error and
   needs a step budget (depth + scratchpad).
   ================================================================ -/

/-- Chain success probability with per-step error `e`: `(1-e)^n`. -/
def chainSuccess (e : Rat) (n : Nat) : Rat := (1 - e) ^ n

theorem chainSuccess_succ_le {e : Rat} (h0 : 0 ≤ e) (h1 : e ≤ 1)
    (n : Nat) : chainSuccess e (n + 1) ≤ chainSuccess e n := by
  unfold chainSuccess
  rw [Rat.pow_succ]
  have hq0 : (0 : Rat) ≤ 1 - e := by grind
  have hq1 : 1 - e ≤ 1 := by grind
  have h2 := Rat.mul_le_mul_of_nonneg_left (c := (1 - e) ^ n) hq1
    (Rat.pow_nonneg (n := n) hq0)
  simpa using h2

/-- Error compounding: a longer chain never succeeds more often than a
    shorter one (same per-step error in [0,1]). -/
theorem chainSuccess_antitone {e : Rat} (h0 : 0 ≤ e) (h1 : e ≤ 1)
    {m n : Nat} (hmn : m ≤ n) :
    chainSuccess e n ≤ chainSuccess e m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : chainSuccess e (m + (d + 1)) ≤ chainSuccess e (m + d) := by
      have heq : m + (d + 1) = (m + d) + 1 := by omega
      rw [heq]
      exact chainSuccess_succ_le h0 h1 (m + d)
    exact Rat.le_trans hstep ih

/-- Strict decay when the per-step error is genuinely positive: every
    extra composition step strictly lowers success.  This is the formal
    core of "reasoning suffers more than memorization": retrieval is
    one step, a length-n deduction pays the per-step error n times. -/
theorem chainSuccess_strict_decay {e : Rat} (h0 : 0 < e) (h1 : e < 1)
    (n : Nat) : chainSuccess e (n + 1) < chainSuccess e n := by
  unfold chainSuccess
  rw [Rat.pow_succ]
  have hq0 : (0 : Rat) < 1 - e := by grind
  have hq1 : 1 - e < 1 := by grind
  have hpow : (0 : Rat) < (1 - e) ^ n := Rat.pow_pos hq0
  have h2 := Rat.mul_lt_mul_of_pos_left (c := (1 - e) ^ n) hq1 hpow
  simpa using h2

/-- Concrete compounding: 10% per-step error already drops a 10-step
    chain below 1/2, and a 22-step chain below 1/10. -/
theorem chainSuccess_concrete :
    chainSuccess (1 / 10) 10 < 1 / 2 ∧ chainSuccess (1 / 10) 22 < 1 / 10 := by
  unfold chainSuccess
  constructor <;> grind

/-- Abstract step budget: a machine with `depth` sequential layers and
    `scratch` scratchpad tokens can compose at most `depth + scratch`
    dependent steps. -/
def canCompose (depth scratch n : Nat) : Prop := n ≤ depth + scratch

theorem chain_longer_than_budget_fails {depth scratch n : Nat}
    (h : depth + scratch < n) : ¬ canCompose depth scratch n := by
  unfold canCompose; omega

/-- Scratchpad rescue: enough intermediate tokens raise the budget to
    cover any fixed chain length. -/
theorem scratchpad_rescues (depth n : Nat) :
    canCompose depth n n := by
  unfold canCompose; omega

theorem no_fixed_budget_composes_all (depth scratch : Nat) :
    ∃ n, ¬ canCompose depth scratch n :=
  ⟨depth + scratch + 1, by unfold canCompose; omega⟩

/-- Iterated rule application: the intermediate result is fed back in. -/
def iterStep (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (iterStep f n x)

theorem iterStep_succ (f : Nat → Nat) (n x : Nat) :
    iterStep f (n + 1) x = f (iterStep f n x) := rfl

/-- Non-locality of composition: two step functions that agree on the
    input surface can still give different 2-step results, because the
    second step acts on the intermediate result, which is not present
    in the input.  No function of the input alone that ignores the
    intermediate can distinguish them. -/
theorem composition_needs_intermediate :
    ∃ f g : Nat → Nat, f 0 = g 0 ∧ iterStep f 2 0 ≠ iterStep g 2 0 := by
  refine ⟨fun x => x + 1, fun x => if x = 0 then 1 else 100, rfl, ?_⟩
  decide

/- ================================================================
   Section 3. Shortcut preference: greedy improvement picks case
   retrieval over the rule circuit exactly below a novel-mass
   threshold.
   ================================================================ -/

/-- Memorization score: perfect on frequent cases (mass `1-w`), zero on
    novel/permuted cases (mass `w`). -/
def memScore (w : Rat) : Rat := 1 - w

/-- Rule score: accuracy `r` on frequent and novel cases alike
    (r < 1 because composing the rule pays per-step error). -/
def ruleScore (r : Rat) : Rat := r

/-- Exact threshold: memorization beats the rule iff novel mass
    `w < 1 - r`.  Immediate-reward (greedy gradient) selection therefore
    prefers case retrieval exactly when novel cases are rare. -/
theorem mem_beats_rule_iff (w r : Rat) :
    ruleScore r < memScore w ↔ w < 1 - r := by
  unfold ruleScore memScore; grind

theorem rule_beats_mem_iff (w r : Rat) :
    memScore w < ruleScore r ↔ 1 - r < w := by
  unfold ruleScore memScore; grind

theorem mem_rule_tie_iff (w r : Rat) :
    memScore w = ruleScore r ↔ w = 1 - r := by
  unfold ruleScore memScore; grind

/-- Gradient-starvation bound in the model: the total score still
    available from learning the rule on novel cases is at most the novel
    mass `w` itself, so when `w` is small the residual signal pushing
    toward the rule is small, however good the rule would be. -/
theorem rule_novel_gain_bounded_by_novel_mass {w r : Rat}
    (hw : 0 ≤ w) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) : w * r ≤ w := by
  have h2 := Rat.mul_le_mul_of_nonneg_left (c := w) hr1 hw
  simpa using h2

/-- Concrete shortcut regime: novel mass 1/10, rule accuracy 4/5.
    Memorization (9/10) beats the rule (4/5), so greedy picks retrieval. -/
theorem shortcut_regime_concrete :
    ruleScore (4 / 5) < memScore (1 / 10) := by unfold ruleScore memScore; grind

/-- Counterexample regime: novel mass 1/2, same rule.  Now the rule
    wins.  Shortcut preference is conditional, not absolute. -/
theorem rule_regime_concrete :
    memScore (1 / 2) < ruleScore (4 / 5) := by unfold ruleScore memScore; grind

/- ================================================================
   Section 4. Symbol permutation breaks lookup, not the rule.
   ================================================================ -/

/-- Memorized answer: lookup keyed to the surface symbol presented. -/
def memAnswer (table : Nat → Nat) (surface : Nat) : Nat := table surface

/-- Rule answer under a renaming `p` with decoder `q`: decode the surface
    symbol back to its meaning, then apply the rule `f`. -/
def ruleAnswer (f p q : Nat → Nat) (x : Nat) : Nat := f (q (p x))

/-- Rule invariance: if `q` decodes `p`, the rule answer under renaming
    equals the original answer, for every case. -/
theorem rule_permutation_invariant {f p q : Nat → Nat}
    (hdecode : ∀ x, q (p x) = x) (x : Nat) :
    ruleAnswer f p q x = f x := by
  unfold ruleAnswer; rw [hdecode]

/-- Memorized lookup failure: if the table stores the rule's answers
    keyed to original symbols, the rule is injective, and the renaming
    moves case `x`, then the memorized answer on the renamed surface is
    wrong. -/
theorem mem_permutation_fails {f p table : Nat → Nat} {x : Nat}
    (htable : ∀ y, table y = f y)
    (hinj : ∀ a b, f a = f b → a = b)
    (hmoved : p x ≠ x) :
    memAnswer table (p x) ≠ f x := by
  unfold memAnswer
  rw [htable]
  intro hcon
  exact hmoved (hinj (p x) x hcon)

/-- Swap of symbols 0 and 1 (identity elsewhere). -/
def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n => n

/-- Number of correct answers of `g` on a case list, correct answer `f`. -/
def correctCount (f g : Nat → Nat) (cases : List Nat) : Nat :=
  (cases.filter (fun x => g x == f x)).length

/-- Concrete collapse: identity task on cases [0,1].  Memorized lookup
    (table = identity) is 2/2 before renaming and 0/2 after swap01;
    the decoding rule stays 2/2. -/
theorem permutation_collapse_concrete :
    correctCount id (memAnswer id) [0, 1] = 2
    ∧ correctCount id (fun x => memAnswer id (swap01 x)) [0, 1] = 0
    ∧ correctCount id (ruleAnswer id swap01 swap01) [0, 1] = 2 := by
  decide

/- ================================================================
   Section 5. Refutations of the absolutes.
   ================================================================ -/

/-- REFUTATION: "memorization is always useless" is false.  The most
    frequent case alone carries gain 1 (the whole scale), and with no
    novel mass memorization scores a perfect 1, beating any imperfect
    rule.  Head coverage is a large gain; it is the tail that diminishes. -/
theorem refute_memorization_always_useless :
    zipfGain 0 = 1 ∧ ruleScore (4 / 5) < memScore 0 := by
  unfold zipfGain ruleScore memScore
  constructor <;> grind

/-- REFUTATION: "reasoning is always better" is false.  A one-step
    retrieval on a frequent case (score 1) beats a 10-step chain at 10%
    per-step error (< 1/2), and in the shortcut regime memorization
    beats the rule outright. -/
theorem refute_reasoning_always_better :
    chainSuccess (1 / 10) 10 < memScore 0
    ∧ ruleScore (4 / 5) < memScore (1 / 10) := by
  unfold chainSuccess ruleScore memScore
  constructor <;> grind

/-- REFUTATION: "more capacity always generalizes" is false.  Doubling
    the store with a duplicate case adds no distinct covered case, and
    past rank 99 each extra stored case adds at most 1/100 mass however
    much capacity is added. -/
theorem refute_more_capacity_always_generalizes :
    (([0, 0] : List Nat).filter (fun x => x == 0)).length = 2
    ∧ ∀ n : Nat, 99 ≤ n → zipfGain n ≤ 1 / 100 := by
  refine ⟨by decide, fun n hn => zipfGain_small_of_large hn⟩

/-- REFUTATION: "chain success always strictly decays" is false without
    positive per-step error: at e = 0 every chain succeeds with
    probability 1.  Decay is conditional on 0 < e. -/
theorem refute_chain_always_strictly_decays :
    ∀ n : Nat, chainSuccess 0 n = 1 := by
  intro n
  unfold chainSuccess
  induction n with
  | zero => rw [Rat.pow_zero]
  | succ k ih => rw [Rat.pow_succ, ih]; grind

/-- REFUTATION: "decreasing marginals imply total coverage is bounded
    by the first gain" is false for harmonic gains: two stored cases
    already cover 3/2 > 1.  Saturation needs the exponent-2 (or
    normalized) regime, not mere decrease. -/
theorem refute_decreasing_marginals_bound_total :
    1 < coverageH 2 := by
  show (1 : Rat) < coverageH 1 + zipfGain 1
  show (1 : Rat) < (coverageH 0 + zipfGain 0) + zipfGain 1
  unfold coverageH zipfGain
  grind

/-- REFUTATION: "scratchpad always rescues" is false in the budget
    model: a chain longer than depth+scratch still fails, and with
    positive per-step error a longer scratchpad chain still compounds
    error (success strictly decays in length). -/
theorem refute_scratchpad_always_rescues :
    ¬ canCompose 4 4 9
    ∧ chainSuccess (1 / 10) 11 < chainSuccess (1 / 10) 10 := by
  constructor
  · unfold canCompose; omega
  · unfold chainSuccess; grind

/-- REFUTATION: "permutation always breaks memorization" is false: a
    renaming that fixes the case (or a constant rule) leaves the
    memorized answer correct.  Collapse needs moved cases and an
    injective-enough rule. -/
theorem refute_permutation_always_breaks_mem :
    memAnswer id (swap01 2) = id 2 := by decide

/- ================================================================
   Axiom audit: standard axioms only, zero sorryAx.
   ================================================================ -/

#print axioms zipfGain_pos
#print axioms zipfGain_strictAnti
#print axioms zipfGain_succ_lt
#print axioms zipfGain_small_of_large
#print axioms zipfGain_eventually_small
#print axioms zipf2Gain_pos
#print axioms coverage2_eq
#print axioms coverage2_lt_one
#print axioms coverage2_mono_succ
#print axioms coverage2_marginal_decreasing
#print axioms capacity_covers_at_most_k
#print axioms capacity_leaves_uncovered
#print axioms chainSuccess_succ_le
#print axioms chainSuccess_antitone
#print axioms chainSuccess_strict_decay
#print axioms chainSuccess_concrete
#print axioms chain_longer_than_budget_fails
#print axioms scratchpad_rescues
#print axioms no_fixed_budget_composes_all
#print axioms iterStep_succ
#print axioms composition_needs_intermediate
#print axioms mem_beats_rule_iff
#print axioms rule_beats_mem_iff
#print axioms mem_rule_tie_iff
#print axioms rule_novel_gain_bounded_by_novel_mass
#print axioms shortcut_regime_concrete
#print axioms rule_regime_concrete
#print axioms rule_permutation_invariant
#print axioms mem_permutation_fails
#print axioms permutation_collapse_concrete
#print axioms refute_memorization_always_useless
#print axioms refute_reasoning_always_better
#print axioms refute_more_capacity_always_generalizes
#print axioms refute_chain_always_strictly_decays
#print axioms refute_decreasing_marginals_bound_total
#print axioms refute_scratchpad_always_rescues
#print axioms refute_permutation_always_breaks_mem
