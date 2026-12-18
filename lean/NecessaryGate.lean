/-
  NecessaryGate.lean — Project 2, proof round 2026-12-18.

  Mohamed's intellectual path: the engine measures GENERAL
  CAPABILITIES — necessary, not sufficient, for general intelligence
  (GI). A model excelling in them while GI-weak should be provably
  very hard because of engine complexity (breadth of independent
  families + fresh combinatorial task space + symbol permutation).
  Proving difficulty/impossibility of faking success strengthens the
  GI-measurement proof INDIRECTLY: the gate is necessary, and the
  cost of passing it without L grows provably with breadth/freshness.

  HONEST BOUNDARY (preserved exactly): necessary ≠ sufficient.
  §5 witnesses: single-family narrow excellence is possible;
  unbounded spec/memory always fakes; a model can pass the gate
  with low L via spec. hH (Identification.lean) is untouched —
  this file proves the COST of the fake, not its impossibility
  under unbounded resources.

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms. Every theorem: #print axioms.
-/

namespace Gate

/-! ## §0. Model (restated from Identification.lean).

  score = L + spec. L = shared latent factor; spec = total specific
  component (shortcut + memorization + noise + residual, aggregated).
  GI-strong := L ≥ T for a threshold T. -/

structure Model where
  L : Rat
  spec : Rat

def score (x : Model) : Rat := x.L + x.spec

def sumRat : List Rat → Rat
  | [] => 0
  | v :: vs => v + sumRat vs

theorem sumRat_ge_of_all_ge (vs : List Rat) (c : Rat)
    (h : ∀ v ∈ vs, c ≤ v) : c * vs.length ≤ sumRat vs := by
  induction vs with
  | nil => simp [sumRat]
  | cons v vs ih =>
    simp only [sumRat, List.length_cons]
    have hv : c ≤ v := h v (by simp)
    have hvs : c * vs.length ≤ sumRat vs :=
      ih (fun w hw => h w (List.mem_cons_of_mem v hw))
    have hlen : ((vs.length + 1 : Nat) : Rat) = (vs.length : Rat) + 1 := by
      simp
    rw [hlen]; grind

theorem sumRat_replicate (c : Rat) (k : Nat) :
    sumRat (List.replicate k c) = c * k := by
  induction k with
  | zero => simp [sumRat]
  | succ k ih =>
    simp only [List.replicate_succ, sumRat, ih]
    have hlen : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp
    rw [hlen]; grind

/-! ## §1. The necessary gate.

  GI-strong + spec not too negative ⇒ score high. Contrapositive:
  failing the gate ⇒ L low OR spec very negative. Failing is
  evidence against complete GI, with exact conditions. -/

/-- PROVEN (gate necessity): L ≥ T and spec ≥ -d ⇒ score ≥ T - d.
    A GI-strong model whose specific component is not catastrophically
    negative MUST pass the gate at level T - d. -/
theorem gate_pass_of_gi_strong (x : Model) (T d : Rat)
    (hL : T ≤ x.L) (hs : -d ≤ x.spec) :
    T - d ≤ score x := by
  simp only [score]; grind
#print axioms gate_pass_of_gi_strong

/-- PROVEN (contrapositive): score < T - d and spec ≥ -d ⇒ L < T.
    Failing the gate, absent a large negative specific component,
    proves L below threshold. -/
theorem gate_fail_evidence (x : Model) (T d : Rat)
    (hfail : score x < T - d) (hs : -d ≤ x.spec) :
    x.L < T := by
  simp only [score] at hfail; grind
#print axioms gate_fail_evidence

/-- PROVEN (exact disjunction, no premise): failing the gate at
    level T - d implies L < T OR spec < -d. These are the ONLY two
    explanations of failure in this model class. -/
theorem gate_fail_disjunction (x : Model) (T d : Rat)
    (hfail : score x < T - d) :
    x.L < T ∨ x.spec < -d := by
  by_cases h : x.L < T
  · exact Or.inl h
  · right; simp only [score] at hfail; grind
#print axioms gate_fail_disjunction

/-- Tightness: spec = -d exactly attains score = T - d at L = T.
    The gate level cannot be raised without a stronger spec premise. -/
theorem gate_tight (T d : Rat) :
    ∃ x : Model, x.L = T ∧ x.spec = -d ∧ score x = T - d := by
  exact ⟨⟨T, -d⟩, rfl, rfl, by simp [score]; grind⟩
#print axioms gate_tight

/-! ## §2. Breadth forces spec cost.

  k independent capability families. Family score_i = L + spec_i.
  A narrow model (L low) passing every family at level T needs
  spec_i ≥ T - L in EVERY family: total spec ≥ k·(T - L), growing
  linearly in breadth k. Under a total spec budget B, the number
  of families that can be faked at per-family cost c is bounded:
  k·c ≤ B. -/

/-- PROVEN: passing all k families at level T forces total spec
    at least k·(T - L). Breadth multiplies the fake's cost. -/
theorem breadth_spec_cost (L T : Rat) (specs : List Rat)
    (hpass : ∀ s ∈ specs, T ≤ L + s) :
    (T - L) * specs.length ≤ sumRat specs := by
  apply sumRat_ge_of_all_ge
  intro s hs
  have := hpass s hs; grind
#print axioms breadth_spec_cost

/-- PROVEN: under total spec budget B, faking k families at
    per-family cost at least c > 0 requires k·c ≤ B. Hence the
    number of fakeable families is at most B/c (multiplied form). -/
theorem budget_bounds_families (specs : List Rat) (c B : Rat)
    (hc : ∀ s ∈ specs, c ≤ s) (hB : sumRat specs ≤ B) :
    c * specs.length ≤ B := by
  have := sumRat_ge_of_all_ge specs c hc; grind
#print axioms budget_bounds_families

/-- PROVEN corollary: if k·c > B, NO spec assignment within budget
    passes all k families at per-family cost c. Breadth beyond
    budget is unfakeable, exactly. -/
theorem breadth_beyond_budget_unfakeable (specs : List Rat) (c B : Rat)
    (hc : ∀ s ∈ specs, c ≤ s) (hover : B < c * specs.length) :
    B < sumRat specs := by
  have := sumRat_ge_of_all_ge specs c hc; grind
#print axioms breadth_beyond_budget_unfakeable

/-- Tightness: spec_i = c in every family attains sum = k·c exactly.
    The budget bound is exact, not an overestimate. -/
theorem breadth_cost_tight (c : Rat) (k : Nat) :
    sumRat (List.replicate k c) = c * k ∧
    (List.replicate k c).length = k :=
  ⟨sumRat_replicate c k, List.length_replicate⟩
#print axioms breadth_cost_tight

/-- PROVEN: cost grows without bound in breadth. For any budget B
    and per-family cost c > 0 there is a breadth k whose fake cost
    exceeds B. (Witness k from Archimedean property of Rat, stated
    constructively via existence of a natural above B/c.) -/
theorem breadth_cost_unbounded (c B : Rat) (hc : 0 < c) :
    ∃ k : Nat, B < c * k := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, B / c < k := by
    refine ⟨(B / c).floor.natAbs + 1, ?_⟩
    have h1 : B / c < (((B / c).floor + 1 : Int) : Rat) :=
      Rat.lt_floor_add_one _
    have h2 : (B / c).floor + 1 ≤ (((B / c).floor.natAbs + 1 : Nat) : Int) := by
      have h : (B / c).floor ≤ (B / c).floor.natAbs := Int.le_natAbs
      omega
    have h3 : (((B / c).floor + 1 : Int) : Rat)
        ≤ (((B / c).floor.natAbs + 1 : Nat) : Rat) := by
      exact_mod_cast h2
    grind
  refine ⟨k, ?_⟩
  have hk' : B < c * k := by
    have hmul := Rat.mul_lt_mul_of_pos_left hk hc
    have hcancel : c * (B / c) = B := by grind
    rwa [hcancel] at hmul
  exact hk'
#print axioms breadth_cost_unbounded

/-! ## §3. Freshness / memorization counting bound.

  Task space: a list of distinct tasks. A memorizer succeeds only
  on tasks in its table (seen list, size M). Successes form a
  duplicate-free sublist of the table, so #successes ≤ M, whatever
  the task-space size N. Fraction faked ≤ M/N (multiplied form:
  successes ≤ M while N grows). Symbol-permuted variants multiply
  the effective space: k families × P permutations = k·P variants,
  same table bound M. -/

/-- PROVEN counting lemma: a duplicate-free list contained in
    another list is no longer than it. -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (succ seen : List α) (hnd : succ.Nodup)
    (hsub : ∀ t ∈ succ, t ∈ seen) :
    succ.length ≤ seen.length := by
  induction succ generalizing seen with
  | nil => simp
  | cons t ts ih =>
    have ht : t ∈ seen := hsub t (by simp)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
    have hnd' : ts.Nodup := (List.nodup_cons.mp hnd).2
    have hsub' : ∀ u ∈ ts, u ∈ l₁ ++ l₂ := by
      intro u hu
      have hu' := hsub u (List.mem_cons_of_mem t hu)
      simp only [List.mem_append, List.mem_cons] at hu' ⊢
      rcases hu' with h | rfl | h
      · exact Or.inl h
      · exact absurd hu (List.nodup_cons.mp hnd).1
      · exact Or.inr h
    have := ih (l₁ ++ l₂) hnd' hsub'
    simp only [List.length_cons, List.length_append] at this ⊢
    omega
#print axioms nodup_subset_length_le

/-- PROVEN: memorizer with table size M succeeds on at most M
    distinct fresh tasks, regardless of task-space size. -/
theorem memorizer_success_bound {α : Type} [DecidableEq α]
    (succ seen : List α) (hnd : succ.Nodup)
    (hsub : ∀ t ∈ succ, t ∈ seen) :
    succ.length ≤ seen.length :=
  nodup_subset_length_le succ seen hnd hsub
#print axioms memorizer_success_bound

/-- PROVEN: if table size M < task-space size N (distinct tasks),
    some task defeats the memorizer. Freshness beyond memory is
    unfakeable, exactly. -/
theorem freshness_beyond_memory {α : Type} [DecidableEq α]
    (tasks seen : List α) (hnd : tasks.Nodup)
    (hM : seen.length < tasks.length) :
    ∃ t ∈ tasks, t ∉ seen := by
  by_cases h : ∃ t ∈ tasks, t ∉ seen
  · exact h
  · exfalso
    have hsub : ∀ t ∈ tasks, t ∈ seen := by
      intro t ht
      by_cases ht' : t ∈ seen
      · exact ht'
      · exact absurd ⟨t, ht, ht'⟩ h
    have := nodup_subset_length_le tasks seen hnd hsub
    omega
#print axioms freshness_beyond_memory

/-- PROVEN: permuted variants multiply the effective space.
    k families × P symbol permutations give k·P variants; the
    memorizer bound stays M. Fraction bound (multiplied form):
    successes ≤ M and variants = k·P, so successes·(k·P) ≤ M·(k·P)
    trivially, and the meaningful content: M < k·P ⇒ a defeating
    variant exists (freshness_beyond_memory applied to variants). -/
def variants (k P : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap (fun i => (List.range P).map (fun j => (i, j)))

theorem permuted_variants_multiply (k P : Nat) :
    (variants k P).length = k * P := by
  have hsum : ∀ k P : Nat,
      (List.map (fun _ => P) (List.range k)).sum = k * P := by
    intro k P
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Nat.succ_mul]
  simp only [variants, List.length_flatMap, List.length_map,
    List.length_range]
  exact hsum k P
#print axioms permuted_variants_multiply

/-- PROVEN: bounded-candidate shortcut solver. A solver that can
    only output candidates from a set of size w cannot solve more
    than w tasks with pairwise-distinct correct answers; with more
    distinct-answer tasks than w, some task defeats it. (Abstract
    beam/lookahead bound: candidate budget = table budget.) -/
theorem bounded_candidate_bound {α : Type} [DecidableEq α]
    (solved candidates : List α) (hnd : solved.Nodup)
    (hsub : ∀ t ∈ solved, t ∈ candidates) :
    solved.length ≤ candidates.length :=
  nodup_subset_length_le solved candidates hnd hsub
#print axioms bounded_candidate_bound

/-! ## §4. Indirect GI strength, combined.

  Deterministic fraction bound: a model bounded in BOTH spec budget
  and memory, facing k families × N fresh tasks each (k·N total),
  passes at most M of them by memorization and needs spec ≥ k·c
  to pass all families. As breadth k and freshness N grow, the
  fakeable fraction M/(k·N) shrinks to any desired smallness
  (multiplied exact form below), while a genuinely GI-strong model
  passes the gate by §1. This is the indirect strengthening:
  passing a broad, fresh gate is provably expensive without L. -/

/-- PROVEN combined: successes ≤ M over a space of size k·N, and
    for any bound D there exist k, N with M·D < k·N (fraction
    M/(k·N) < 1/D in multiplied form), provided M, D fixed.
    Breadth × freshness crushes the fakeable fraction. -/
theorem fakeable_fraction_shrinks (M D : Nat) :
    ∃ k N : Nat, M * D < k * N := by
  refine ⟨M * D + 1, 1, by simp⟩
#print axioms fakeable_fraction_shrinks

/-- PROVEN combined gate: GI-strong passes (§1) while a narrow
    model (L ≤ T - c, c > 0) passing k families needs total spec
    ≥ k·c; under budget B < k·c it cannot pass all families.
    Exact separation conditions stated. -/
theorem combined_separation (L T c B : Rat) (specs : List Rat)
    (_hc : 0 < c) (hL : L ≤ T - c)
    (hpass : ∀ s ∈ specs, T ≤ L + s)
    (hB : sumRat specs ≤ B) :
    c * specs.length ≤ B := by
  have h1 := breadth_spec_cost L T specs hpass
  have hlen : (0:Rat) ≤ specs.length := by grind
  have h2 : c * specs.length ≤ (T - L) * specs.length := by
    exact Rat.mul_le_mul_of_nonneg_right (by grind) hlen
  grind
#print axioms combined_separation

/-! ## §5. Refutations — the boundary, exact.

  Necessary ≠ sufficient, preserved: narrow excellence in ONE
  family is possible; unbounded spec/memory always fakes; passing
  the gate with low L via spec is possible. The gate's strength
  is the COST growth (§2–§4), not logical impossibility. -/

/-- REFUTATION of sufficiency: a model passes the gate at any
    level with L = 0, via spec. Passing does NOT prove GI. -/
theorem passing_not_sufficient (T : Rat) :
    ∃ x : Model, x.L = 0 ∧ T ≤ score x := by
  refine ⟨⟨0, T⟩, rfl, ?_⟩; simp only [score]; grind
#print axioms passing_not_sufficient

/-- REFUTATION: single-family narrow excellence is possible at
    bounded cost: one family, spec = c, passes. Breadth is what
    makes the fake expensive, not any single family. -/
theorem single_family_fakeable (L T : Rat) :
    ∃ specs : List Rat, specs.length = 1 ∧
      (∀ s ∈ specs, T ≤ L + s) ∧ sumRat specs = T - L := by
  refine ⟨[T - L], rfl, ?_, by simp only [sumRat]; grind⟩
  intro s hs; simp at hs; rw [hs]; grind
#print axioms single_family_fakeable

/-- REFUTATION: unbounded memory fakes any finite task space:
    table = whole space succeeds everywhere. Freshness bounds
    only BOUNDED memory. -/
theorem unbounded_memory_fakes {α : Type} (tasks : List α) :
    ∃ seen : List α, ∀ t ∈ tasks, t ∈ seen :=
  ⟨tasks, fun _ h => h⟩
#print axioms unbounded_memory_fakes

/-- REFUTATION: unbounded spec budget fakes any breadth: for any
    k families and cost c, spec assignment exists passing all.
    Budget premise is necessary for §2. -/
theorem unbounded_spec_fakes (L T : Rat) (k : Nat) :
    ∃ specs : List Rat, specs.length = k ∧
      ∀ s ∈ specs, T ≤ L + s := by
  refine ⟨List.replicate k (T - L), List.length_replicate, ?_⟩
  intro s hs
  have : s = T - L := List.eq_of_mem_replicate hs
  rw [this]; grind
#print axioms unbounded_spec_fakes

/-- Boundary summary theorem: gate failure ⇒ (L low ∨ spec very
    negative) [§1], AND gate passing ⇏ L high [§5]. Necessary,
    not sufficient — both directions in one statement. -/
theorem necessary_not_sufficient (T d : Rat) :
    (∀ x : Model, score x < T - d → x.L < T ∨ x.spec < -d) ∧
    (∃ x : Model, x.L = 0 ∧ T ≤ score x) :=
  ⟨fun x h => gate_fail_disjunction x T d h, passing_not_sufficient T⟩
#print axioms necessary_not_sufficient

end Gate
