/-
  DiverseGeneration.lean — diverse constructive generation beyond a
  single anchor (Mohamed, 2026-12-18).

  The redesign: many constructive mechanisms instead of one anchor
  pattern; symbols / letters / words / shapes / colours interwoven
  in one grid; dynamic interlocking rules; the unique solution is
  generated together with the question, never searched for after.

  What is proven here, exactly:
  §1 A CONCRETE generator algorithm, defined in this file, with
     NO initial assumptions: `build x ds` emits the witness list
     for anchor `x` and interlocking step-laws `ds`, and
     `generate m x ds` wraps it in mechanism `m`.  Correctness
     (the emitted witness satisfies the laws), uniqueness (the
     laws force that witness cell by cell — forced
     reconstruction), and injectivity (distinct parameters give
     distinct specs) are proven from the definitions alone, by
     induction on the algorithm's own recursion (its invariant:
     after consuming a step `d`, the remaining problem is the
     same problem at anchor `x + d`).  Anti-stereotypy is a
     counting metric, not a slogan: the family of all step-law
     choices at `k` positions with `A` options each has exactly
     `A^k` pairwise-distinct specs/witnesses, any list of `T`
     templates covers at most `T` of them, so `T < A^k` templates
     provably miss a task, and one template covers at most one.
  §2 Abstract mechanism union: `counts` mechanism families with
     those many parameters each contain `sumCounts counts`
     pairwise-distinct tagged tasks (sum bound); interwoven axes
     contain `prodCounts counts` distinct tuples (product bound,
     `≥ a^k` when every axis has `≥ a` options; five binary axes
     — symbol/letter/word/shape/colour — already give `≥ 32`).
     Adding a mechanism with a positive count strictly grows the
     space; adding an axis with `≥ 2` options at least doubles
     it.  Encoding tuples into tasks needs injectivity of the
     encoding — a named premise, refuted without it in §5.
  §3 Constructive witness + forced reconstruction ⇒ exactly one
     solution, cellwise form included; the verdict "reply =
     witness" is then exact.  Interlocking extra laws preserve
     uniqueness iff the generated witness satisfies them (the
     load-bearing premise, refuted without it in §5); two laws
     that are each loose can conjoin to a unique solution; law
     choices multiply the spec space (product) while every spec
     keeps its unique solution.
  §4 Shortcut baselines are bounded: a shortcut whose answers
     come from a stored list of size `b` is correct on at most
     `b` tasks with pairwise-distinct ideals, so it provably
     misses a task once the battery exceeds `b`; a constant
     shortcut gets at most one; a mechanism-tag-only shortcut
     cannot get two parameters of one mechanism right.
  §5 REFUTATIONS, each showing a premise above is load-bearing:
     diversity alone is not validity (diverse tasks, no solution;
     diverse tasks, every answer valid); one mechanism's pattern
     CAN be memorised as a schema (fresh parameters, perfect
     schema solver — freshness inside one mechanism defeats
     instance memory, not schema memory); uniqueness + perfect
     score do not entail general intelligence (no hH, no
     identification); the sum bound fails without disjointness,
     the product bound fails without injective encoding,
     interlocking destroys existence if the witness violates a
     new law, the shortcut bound fails if ideals repeat, a
     zero-count mechanism adds nothing, and a one-option axis
     (`A = 1`) never grows however long the task.

  Assumption audit (minimised, explicit only): §1 and the
  composed master theorem assume NOTHING — every fact is derived
  from the generator's definition.  The abstract sections name
  exactly three kinds of premise, each discharged by §1 for the
  concrete generator and each shown necessary in §5:
  (i) injective encoding of parameters into tasks,
  (ii) the generated witness satisfies every interlocked law,
  (iii) pairwise-distinct ideals across a battery.
  NOT proven here: Python/Rust correspondence of `build` /
  `generate` (the cell-code encoding of symbols/letters/words/
  shapes/colours into `Nat` steps is a modelling boundary,
  tested in code, not in Lean), that any real model cannot
  learn the schema family (empirical), and anything about
  general intelligence (hH remains empirical; see
  Identification.lean).

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms. Every theorem:
  #print axioms.
-/

namespace DiverseGen

/-- Exactly one object satisfies `P` (core Lean has no
exists-unique notation, so it is defined here). -/
def ExactlyOne {α : Type} (P : α → Prop) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

/-! ## §0. Counting helpers (proven here, used throughout). -/

/-- Mapping a function injective on a duplicate-free list keeps
it duplicate-free. -/
theorem nodup_map_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        have hab : a = b :=
          hinj a (by simp) b (List.mem_cons_of_mem a hb) hfb.symm
        exact hnd'.1 (hab ▸ hb)
      · exact ih hnd'.2
          (fun u hu v hv => hinj u (List.mem_cons_of_mem a hu)
            v (List.mem_cons_of_mem a hv))
#print axioms nodup_map_inj_on

/-- Filtering keeps duplicate-freedom. -/
theorem nodup_filter {α : Type} (p : α → Bool) {l : List α}
    (hnd : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hnd' := List.nodup_cons.mp hnd
      by_cases hp : p a = true
      · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
        constructor
        · intro hmem
          exact hnd'.1 (List.mem_filter.mp hmem).1
        · exact ih hnd'.2
      · simp only [List.filter_cons, hp, Bool.false_eq_true,
          ↓reduceIte]
        exact ih hnd'.2
#print axioms nodup_filter

/-- A flatMap of duplicate-free, pairwise-disjoint blocks over a
duplicate-free index list is duplicate-free. -/
theorem nodup_flatMap_disjoint {α β : Type} {l : List α}
    {f : α → List β} (hnd : l.Nodup)
    (hblock : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨hblock a (by simp),
        ih hnd'.2
          (fun u hu => hblock u (List.mem_cons_of_mem a hu))
          (fun u hu v hv =>
            hdisj u (List.mem_cons_of_mem a hu)
              v (List.mem_cons_of_mem a hv)), ?_⟩
      intro x hx y hy hxy
      obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
      exact hdisj a (by simp) b (List.mem_cons_of_mem a hb)
        (fun hab => hnd'.1 (hab ▸ hb)) x hx (hxy ▸ hyb)
#print axioms nodup_flatMap_disjoint

/-- Summing a constant over `range A` multiplies. -/
theorem sum_const_range (A c : Nat) :
    ((List.range A).map (fun _ => c)).sum = A * c := by
  induction A with
  | zero => simp
  | succ A ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Nat.succ_mul, Nat.add_comm]
#print axioms sum_const_range

/-- An injective map on lists is injective elementwise. -/
theorem map_inj_of_inj {α β : Type} {f : α → β}
    (hf : Function.Injective f) :
    ∀ {l₁ l₂ : List α}, l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf h.1, map_inj_of_inj hf h.2]
#print axioms map_inj_of_inj

/-- A filter that keeps everything has the original length. -/
theorem filter_length_eq_of_all {α : Type} {p : α → Bool}
    {l : List α} (h : ∀ x ∈ l, p x = true) :
    (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.filter_cons, h a (by simp), ↓reduceIte,
        List.length_cons,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
#print axioms filter_length_eq_of_all

/-! ## §1. The concrete generator: correctness, uniqueness and
anti-stereotypy from the algorithm's own invariant, with no
initial assumptions.

A task is an anchor `x` plus a list of interlocking step-laws
`ds`: cell 0 is `x`, and each next cell is forced by the next
law, `next = current + d`.  (A step code `d` is where the
engine packs one interwoven symbol/letter/word/shape/colour
choice; the packing itself is the modelling boundary named in
the header.)  `Lawful` states the laws independently of the
generator; `build` is the generator emitting the witness with
the question. -/

/-- The laws of a task, stated without reference to `build`:
the head cell is the anchor, and each step law forces the next
cell from the current one. -/
inductive Lawful : Nat → List Nat → List Nat → Prop
  | nil {x : Nat} : Lawful x [] [x]
  | cons {x d : Nat} {ds rest : List Nat} :
      Lawful (x + d) ds rest → Lawful x (d :: ds) (x :: rest)

/-- The generator: emit the witness together with the task.
Invariant of the recursion: after consuming step `d`, the
remaining subproblem is exactly the same kind of problem at
anchor `x + d` — this is what every proof below inducts on. -/
def build : Nat → List Nat → List Nat
  | x, [] => [x]
  | x, d :: ds => x :: build (x + d) ds

/-- The witness has one more cell than there are step-laws. -/
theorem build_length (x : Nat) (ds : List Nat) :
    (build x ds).length = ds.length + 1 := by
  induction ds generalizing x with
  | nil => simp [build]
  | cons d ds ih => simp [build, ih]
#print axioms build_length

/-- PROVEN (generation correctness, no assumptions): the witness
the algorithm emits satisfies the task's laws. -/
theorem build_valid (x : Nat) (ds : List Nat) :
    Lawful x ds (build x ds) := by
  induction ds generalizing x with
  | nil => exact Lawful.nil
  | cons d ds ih => exact Lawful.cons (ih (x := x + d))
#print axioms build_valid

/-- PROVEN (forced reconstruction): anything satisfying the laws
IS the generated witness — the laws determine every cell, in
order, with no search and no choice. -/
theorem lawful_eq_build {x : Nat} {ds ys : List Nat}
    (h : Lawful x ds ys) : ys = build x ds := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [build, ih]
#print axioms lawful_eq_build

/-- PROVEN: at most one solution — two lawful answers coincide. -/
theorem lawful_unique {x : Nat} {ds ys zs : List Nat}
    (hy : Lawful x ds ys) (hz : Lawful x ds zs) : ys = zs := by
  rw [lawful_eq_build hy, lawful_eq_build hz]
#print axioms lawful_unique

/-- PROVEN: exactly one solution, and it is the generated one.
The algorithm never asks a question without its proven unique
answer, for every anchor and every law list, unconditionally. -/
theorem exists_unique_lawful (x : Nat) (ds : List Nat) :
    ExactlyOne (fun ys => Lawful x ds ys ∧ ys = build x ds) :=
  ⟨build x ds, ⟨build_valid x ds, rfl⟩,
    fun _ys h => h.2⟩
#print axioms exists_unique_lawful

/-- PROVEN (no stereotypy in the parameters): the witness
determines the anchor and every step-law.  Distinct parameters
never collapse onto one witness, so the parameter space is
exactly as large as it looks — no hidden identification. -/
theorem build_injective_pair {x y : Nat} {ds es : List Nat}
    (h : build x ds = build y es) : x = y ∧ ds = es := by
  induction ds generalizing x y es with
  | nil =>
      cases es with
      | nil =>
          simp only [build, List.cons.injEq] at h
          exact ⟨h.1, rfl⟩
      | cons e es =>
          have hlen := congrArg List.length h
          simp [build, build_length] at hlen
  | cons d ds ih =>
      cases es with
      | nil =>
          have hlen := congrArg List.length h
          simp [build, build_length] at hlen
      | cons e es =>
          simp only [build, List.cons.injEq] at h
          obtain ⟨hxy, htail⟩ := h
          obtain ⟨hstep, hds⟩ := ih htail
          exact ⟨hxy, by rw [hds]; congr 1; omega⟩
#print axioms build_injective_pair

/-- The full generator with mechanism tag `m`: mechanism `m`
shifts the anchor and every step-law by `m` (one concrete
interlocking transformation; the tag travels with the spec).
Output: `((mechanism, anchor, laws), witness)`. -/
def generate (m x : Nat) (ds : List Nat) :
    (Nat × Nat × List Nat) × List Nat :=
  ((m, x + m, ds.map (fun d => d + m)),
    build (x + m) (ds.map (fun d => d + m)))

/-- PROVEN: the generated witness satisfies the generated spec's
laws, for every mechanism, anchor and law list. -/
theorem generate_valid (m x : Nat) (ds : List Nat) :
    Lawful (generate m x ds).1.2.1 (generate m x ds).1.2.2
      (generate m x ds).2 :=
  build_valid _ _
#print axioms generate_valid

/-- PROVEN: the generated spec has exactly one lawful answer,
the generated witness.  Correctness + uniqueness of the
algorithm itself, no premises. -/
theorem generate_exists_unique (m x : Nat) (ds : List Nat) :
    ExactlyOne (fun ys => Lawful (generate m x ds).1.2.1
      (generate m x ds).1.2.2 ys ∧ ys = (generate m x ds).2) :=
  exists_unique_lawful _ _
#print axioms generate_exists_unique

/-- PROVEN: distinct `(mechanism, anchor, laws)` give distinct
specs — the mechanism tag plus parameter injectivity means
mechanisms cannot silently merge into one stereotyped family. -/
theorem generate_spec_injective {m₁ m₂ x₁ x₂ : Nat}
    {ds₁ ds₂ : List Nat}
    (h : (generate m₁ x₁ ds₁).1 = (generate m₂ x₂ ds₂).1) :
    m₁ = m₂ ∧ x₁ = x₂ ∧ ds₁ = ds₂ := by
  simp only [generate, Prod.mk.injEq] at h
  obtain ⟨hm, hx, hds⟩ := h
  subst hm
  refine ⟨rfl, by omega, ?_⟩
  exact map_inj_of_inj
    (f := fun d => d + m₁) (fun _ _ hab => Nat.add_right_cancel hab) hds
#print axioms generate_spec_injective

/-- PROVEN: inside one fixed mechanism, distinct parameters give
distinct witnesses (the witness alone identifies the task). -/
theorem generate_witness_injective_fixed_mechanism
    {m x₁ x₂ : Nat} {ds₁ ds₂ : List Nat}
    (h : (generate m x₁ ds₁).2 = (generate m x₂ ds₂).2) :
    x₁ = x₂ ∧ ds₁ = ds₂ := by
  simp only [generate] at h
  obtain ⟨hx, hds⟩ := build_injective_pair h
  exact ⟨by omega,
    map_inj_of_inj (f := fun d => d + m)
      (fun _ _ hab => Nat.add_right_cancel hab) hds⟩
#print axioms generate_witness_injective_fixed_mechanism

/-- REFUTED: the witness alone does NOT identify the mechanism
across mechanisms — `(m=1, x=0, ds=[0])` and `(m=0, x=1,
ds=[1])` emit the same witness.  The mechanism tag in the spec
is load-bearing; dropping it reintroduces exactly the
stereotypy collapse the redesign removes. -/
theorem witness_alone_does_not_identify_mechanism :
    (generate 1 0 [0]).2 = (generate 0 1 [1]).2 ∧
    (generate 1 0 [0]).1 ≠ (generate 0 1 [1]).1 := by
  decide
#print axioms witness_alone_does_not_identify_mechanism

/-! ### Anti-stereotypy as a metric: the full choice family.

`allSteps k A` = every law list of length `k` with each law
chosen from `A` options.  Its size, distinctness, and template
coverage bound are exact, not asymptotic. -/

/-- All step-law lists: `k` positions, `A` options at each. -/
def allSteps : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, A =>
      (List.range A).flatMap
        (fun d => (allSteps k A).map (d :: ·))

/-- Membership is exactly: right length, every choice in range. -/
theorem mem_allSteps_iff {k A : Nat} {ds : List Nat} :
    ds ∈ allSteps k A ↔
      ds.length = k ∧ ∀ d ∈ ds, d < A := by
  induction k generalizing ds with
  | zero =>
      constructor
      · intro h
        simp only [allSteps, List.mem_cons, List.not_mem_nil,
          or_false] at h
        subst h; exact ⟨rfl, by simp⟩
      · rintro ⟨hlen, -⟩
        cases ds with
        | nil => simp [allSteps]
        | cons d ds => simp at hlen
  | succ k ih =>
      constructor
      · intro h
        obtain ⟨d, hd, hds⟩ := List.mem_flatMap.mp h
        obtain ⟨ds', hds', rfl⟩ := List.mem_map.mp hds
        obtain ⟨hlen, hlt⟩ := ih.mp hds'
        refine ⟨by simp [hlen], ?_⟩
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact List.mem_range.mp hd
        · exact hlt e he
      · rintro ⟨hlen, hlt⟩
        cases ds with
        | nil => simp at hlen
        | cons d ds =>
            have hd : d < A := hlt d (by simp)
            have hds : ds ∈ allSteps k A :=
              ih.mpr ⟨by simpa using hlen,
                fun e he => hlt e (List.mem_cons_of_mem d he)⟩
            exact List.mem_flatMap.mpr
              ⟨d, List.mem_range.mpr hd,
                List.mem_map.mpr ⟨ds, hds, rfl⟩⟩
#print axioms mem_allSteps_iff

/-- PROVEN: the choice family has exactly `A^k` members. -/
theorem allSteps_length (k A : Nat) :
    (allSteps k A).length = A ^ k := by
  induction k with
  | zero => simp [allSteps]
  | succ k ih =>
      simp only [allSteps, List.length_flatMap]
      rw [show ((List.range A).map
            (fun d => ((allSteps k A).map (d :: ·)).length))
          = (List.range A).map (fun _ => A ^ k) from
        List.map_congr_left (fun d _ => by simp [ih])]
      rw [sum_const_range, Nat.pow_succ]
      exact Nat.mul_comm _ _
#print axioms allSteps_length

/-- PROVEN: the choice family is pairwise distinct — no
stereotyped repeats inside it. -/
theorem allSteps_nodup (k A : Nat) : (allSteps k A).Nodup := by
  induction k with
  | zero => simp [allSteps]
  | succ k ih =>
      simp only [allSteps]
      refine nodup_flatMap_disjoint List.nodup_range
        (fun d _ => nodup_map_inj_on ih
          (fun u _ v _ h => by simpa using h)) ?_
      intro d _ e _ hde x hx hxe
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hxe
      exact hde ((List.cons.injEq e v d u).mp hv).1.symm
#print axioms allSteps_nodup

/-- PROVEN (anti-stereotypy, exact): the generated witnesses
over the whole choice family are `A^k` pairwise-distinct
answers.  Diversity here is a count of distinct objects, not a
claim about surface variety. -/
theorem family_witnesses_distinct (x k A : Nat) :
    ((allSteps k A).map (build x)).Nodup ∧
    ((allSteps k A).map (build x)).length = A ^ k :=
  ⟨nodup_map_inj_on (allSteps_nodup k A)
      (fun u _ v _ h => (build_injective_pair h).2),
    by simp [allSteps_length]⟩
#print axioms family_witnesses_distinct

/-- PROVEN (template coverage bound): any list of `T` stored
templates covers at most `T` members of the `A^k` family —
coverage is at most `T / A^k` of the family, in exact integer
form.  This is the anti-stereotypy metric: to cover the family
a template library must be as large as the family itself. -/
theorem template_cover_bound (x k A : Nat)
    (templates : List (List Nat)) :
    ((allSteps k A).filter
      (fun ds => decide (build x ds ∈ templates))).length
      ≤ templates.length := by
  have hnd : (((allSteps k A).filter
        (fun ds => decide (build x ds ∈ templates))).map
        (build x)).Nodup :=
    nodup_map_inj_on
      (nodup_filter _ (allSteps_nodup k A))
      (fun u _ v _ h => (build_injective_pair h).2)
  have hsub : ∀ y ∈ ((allSteps k A).filter
        (fun ds => decide (build x ds ∈ templates))).map
        (build x), y ∈ templates := by
    intro y hy
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
    exact of_decide_eq_true (List.mem_filter.mp hds).2
  have hle := List.Nodup.length_le_of_subset hnd hsub
  simpa using hle
#print axioms template_cover_bound

/-- PROVEN: fewer templates than `A^k` provably miss a task in
the family — no fixed template library stereotypes the family
once `k` grows past it. -/
theorem templates_miss_some (x k A : Nat)
    (templates : List (List Nat))
    (h : templates.length < A ^ k) :
    ∃ ds ∈ allSteps k A, build x ds ∉ templates := by
  apply Classical.byContradiction
  intro hcon
  have hcon : ∀ ds ∈ allSteps k A, build x ds ∈ templates :=
    fun ds hds => Classical.byContradiction
      (fun hnot => hcon ⟨ds, hds, hnot⟩)
  have hnd := (family_witnesses_distinct x k A).1
  have hsub : ∀ y ∈ (allSteps k A).map (build x),
      y ∈ templates := by
    intro y hy
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
    exact hcon ds hds
  have hle := List.Nodup.length_le_of_subset hnd hsub
  rw [(family_witnesses_distinct x k A).2] at hle
  omega
#print axioms templates_miss_some

/-- PROVEN: one template covers at most one family member —
maximum frequency of any single pattern is `1 / A^k`. -/
theorem single_template_covers_at_most_one (x k A : Nat)
    (t : List Nat) :
    ((allSteps k A).filter
      (fun ds => decide (build x ds ∈ [t]))).length ≤ 1 :=
  template_cover_bound x k A [t]
#print axioms single_template_covers_at_most_one

/-- PROVEN: with at least two options per position the family
strictly grows with every added position — diversity is
unbounded in `k`, so any fixed template bound is eventually
exceeded. -/
theorem family_grows (A k : Nat) (hA : 2 ≤ A) :
    A ^ k < A ^ (k + 1) := by
  rw [Nat.pow_succ]
  have hpos : 0 < A ^ k := Nat.pow_pos (by omega)
  calc A ^ k = A ^ k * 1 := (Nat.mul_one _).symm
    _ < A ^ k * A :=
        (Nat.mul_lt_mul_left hpos).mpr (by omega)
#print axioms family_grows

/-- PROVEN: the family is at least `2^k` when every position
has at least two options. -/
theorem family_at_least_two_pow (A k : Nat) (hA : 2 ≤ A) :
    2 ^ k ≤ A ^ k :=
  Nat.pow_le_pow_left hA k
#print axioms family_at_least_two_pow

/-- COMPOSED MASTER (concrete, no assumptions): for every
mechanism, anchor, length and option count, the generator
produces `A^k` pairwise-distinct specs, each with exactly one
lawful solution (its generated witness).  Correctness,
uniqueness and anti-stereotypy in one statement, derived from
the algorithm definition alone. -/
theorem diverse_generation_master (m x k A : Nat) :
    ∃ specs : List (Nat × Nat × List Nat),
      specs.Nodup ∧ specs.length = A ^ k ∧
      ∀ spec ∈ specs, ExactlyOne (fun ys => Lawful spec.2.1 spec.2.2 ys) := by
  refine ⟨(allSteps k A).map (fun ds => (generate m x ds).1),
    nodup_map_inj_on (allSteps_nodup k A)
      (fun u _ v _ h =>
        (generate_spec_injective h).2.2),
    by simp [allSteps_length], ?_⟩
  intro spec hspec
  obtain ⟨ds, -, rfl⟩ := List.mem_map.mp hspec
  exact ⟨(generate m x ds).2, generate_valid m x ds,
    fun ys hy => lawful_unique hy (generate_valid m x ds)⟩
#print axioms diverse_generation_master

/-! ## §2. Abstract mechanism union (sum) and interwoven axes
(product).  The only premise is injective encoding of parameters
into tasks — discharged for `generate` by
`generate_spec_injective`, and shown necessary in §5. -/

/-- Sum of per-mechanism parameter counts. -/
def sumCounts : List Nat → Nat
  | [] => 0
  | c :: cs => c + sumCounts cs

/-- Product of per-axis option counts. -/
def prodCounts : List Nat → Nat
  | [] => 1
  | c :: cs => c * prodCounts cs

/-- Tagged parameters from mechanism index `m` onward: the
disjoint union of the mechanism families, made disjoint by the
tag — this is why the union bound is a sum, not a max. -/
def taggedFrom : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | m, c :: cs =>
      (List.range c).map (fun p => (m, p)) ++
        taggedFrom (m + 1) cs

/-- Every tagged parameter carries a tag at least the starting
mechanism index. -/
theorem taggedFrom_fst_ge {m : Nat} {cs : List Nat}
    {p : Nat × Nat} (h : p ∈ taggedFrom m cs) : m ≤ p.1 := by
  induction cs generalizing m with
  | nil => simp [taggedFrom] at h
  | cons c cs ih =>
      simp only [taggedFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
        exact Nat.le_refl m
      · have := ih h
        omega
#print axioms taggedFrom_fst_ge

/-- The tagged union has exactly the sum of the counts. -/
theorem taggedFrom_length (m : Nat) (cs : List Nat) :
    (taggedFrom m cs).length = sumCounts cs := by
  induction cs generalizing m with
  | nil => simp [taggedFrom, sumCounts]
  | cons c cs ih => simp [taggedFrom, sumCounts, ih]
#print axioms taggedFrom_length

/-- The tagged union is pairwise distinct: tags separate the
mechanisms, parameters separate tasks inside a mechanism. -/
theorem taggedFrom_nodup (m : Nat) (cs : List Nat) :
    (taggedFrom m cs).Nodup := by
  induction cs generalizing m with
  | nil => simp [taggedFrom]
  | cons c cs ih =>
      simp only [taggedFrom]
      rw [List.nodup_append]
      refine ⟨nodup_map_inj_on List.nodup_range
          (fun u _ v _ h => by simpa using h),
        ih (m := m + 1), ?_⟩
      intro p hp q hq hpq
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
      have hge := taggedFrom_fst_ge hq
      have hfst := congrArg Prod.fst hpq
      simp only at hfst
      omega
#print axioms taggedFrom_nodup

/-- PROVEN (sum bound): mechanism families with parameter
counts `counts`, encoded into tasks injectively, yield at
least — in fact exactly a list of — `sumCounts counts`
pairwise-distinct tasks.  Diversity of mechanisms adds. -/
theorem mechanism_union_at_least_sum {Task : Type}
    (counts : List Nat) (encode : Nat × Nat → Task)
    (hinj : Function.Injective encode) :
    ∃ tasks : List Task, tasks.Nodup ∧
      tasks.length = sumCounts counts :=
  ⟨(taggedFrom 0 counts).map encode,
    nodup_map_inj_on (taggedFrom_nodup 0 counts)
      (fun u _ v _ h => hinj h),
    by simp [taggedFrom_length]⟩
#print axioms mechanism_union_at_least_sum

/-- Sum over an appended mechanism list adds. -/
theorem sumCounts_append (cs ds : List Nat) :
    sumCounts (cs ++ ds) = sumCounts cs + sumCounts ds := by
  induction cs with
  | nil => simp [sumCounts]
  | cons c cs ih => simp [sumCounts, ih, Nat.add_assoc]
#print axioms sumCounts_append

/-- PROVEN: adding a mechanism with a positive parameter count
strictly grows the task space. -/
theorem adding_mechanism_grows (counts : List Nat) (c : Nat)
    (hc : 0 < c) :
    sumCounts counts < sumCounts (counts ++ [c]) := by
  rw [sumCounts_append]
  simp [sumCounts]
  omega
#print axioms adding_mechanism_grows

/-- All interwoven axis tuples: one choice per axis. -/
def tuplesOf : List Nat → List (List Nat)
  | [] => [[]]
  | b :: bs =>
      (List.range b).flatMap
        (fun a => (tuplesOf bs).map (a :: ·))

/-- PROVEN (product bound, exact): the tuple space has exactly
the product of the axis counts.  Interweaving multiplies. -/
theorem tuplesOf_length (counts : List Nat) :
    (tuplesOf counts).length = prodCounts counts := by
  induction counts with
  | nil => simp [tuplesOf, prodCounts]
  | cons b bs ih =>
      simp only [tuplesOf, List.length_flatMap, prodCounts]
      rw [show ((List.range b).map
            (fun a => ((tuplesOf bs).map (a :: ·)).length))
          = (List.range b).map (fun _ => prodCounts bs) from
        List.map_congr_left (fun a _ => by simp [ih])]
      exact sum_const_range b _
#print axioms tuplesOf_length

/-- The tuple space is pairwise distinct. -/
theorem tuplesOf_nodup (counts : List Nat) :
    (tuplesOf counts).Nodup := by
  induction counts with
  | nil => simp [tuplesOf]
  | cons b bs ih =>
      simp only [tuplesOf]
      refine nodup_flatMap_disjoint List.nodup_range
        (fun a _ => nodup_map_inj_on ih
          (fun u _ v _ h => by simpa using h)) ?_
      intro a _ c _ hac x hx hxc
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hxc
      exact hac ((List.cons.injEq c v a u).mp hv).1.symm
#print axioms tuplesOf_nodup

/-- PROVEN: `k` axes with at least `a` options each give at
least `a^k` tuples. -/
theorem prodCounts_ge_pow (counts : List Nat) (a : Nat)
    (h : ∀ b ∈ counts, a ≤ b) :
    a ^ counts.length ≤ prodCounts counts := by
  induction counts with
  | nil => simp [prodCounts]
  | cons b bs ih =>
      have hb : a ≤ b := h b (by simp)
      have hbs := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
      simp only [List.length_cons, prodCounts, Nat.pow_succ']
      exact Nat.mul_le_mul hb hbs
#print axioms prodCounts_ge_pow

/-- PROVEN (the interwoven grid): five axes — symbol, letter,
word, shape, colour — with at least two options each already
give at least 32 distinct combinations before any size or
mechanism variation. -/
theorem five_interwoven_axes (counts : List Nat)
    (hlen : counts.length = 5)
    (h : ∀ b ∈ counts, 2 ≤ b) :
    32 ≤ prodCounts counts := by
  have := prodCounts_ge_pow counts 2 h
  rw [hlen] at this
  exact this
#print axioms five_interwoven_axes

/-- PROVEN: axis tuples encoded injectively into tasks give
`prodCounts counts` pairwise-distinct tasks. -/
theorem axis_product_at_least {Task : Type}
    (counts : List Nat) (encode : List Nat → Task)
    (hinj : Function.Injective encode) :
    ∃ tasks : List Task, tasks.Nodup ∧
      tasks.length = prodCounts counts :=
  ⟨(tuplesOf counts).map encode,
    nodup_map_inj_on (tuplesOf_nodup counts)
      (fun u _ v _ h => hinj h),
    by simp [tuplesOf_length]⟩
#print axioms axis_product_at_least

/-- Product over an appended axis list multiplies. -/
theorem prodCounts_append (cs ds : List Nat) :
    prodCounts (cs ++ ds) = prodCounts cs * prodCounts ds := by
  induction cs with
  | nil => simp [prodCounts]
  | cons c cs ih =>
      simp [prodCounts, ih, Nat.mul_assoc]
#print axioms prodCounts_append

/-- Positive counts give a positive product. -/
theorem prodCounts_pos (counts : List Nat)
    (h : ∀ b ∈ counts, 0 < b) : 0 < prodCounts counts := by
  induction counts with
  | nil => simp [prodCounts]
  | cons b bs ih =>
      simp only [prodCounts]
      exact Nat.mul_pos (h b (by simp))
        (ih (fun c hc => h c (List.mem_cons_of_mem b hc)))
#print axioms prodCounts_pos

/-- PROVEN: adding one interwoven axis with at least two
options at least doubles the space.  Diversity growth is
multiplicative in axes, additive in mechanisms — both exact. -/
theorem adding_axis_at_least_doubles (counts : List Nat)
    (b : Nat) (hb : 2 ≤ b)
    (hpos : ∀ c ∈ counts, 0 < c) :
    2 * prodCounts counts ≤ prodCounts (counts ++ [b]) := by
  rw [prodCounts_append]
  simp only [prodCounts, Nat.mul_one]
  have hp := prodCounts_pos counts hpos
  calc 2 * prodCounts counts
      = prodCounts counts * 2 := Nat.mul_comm _ _
    _ ≤ prodCounts counts * b :=
        Nat.mul_le_mul_left _ hb
#print axioms adding_axis_at_least_doubles

/-! ## §3. Witness + forced reconstruction, interlocking laws. -/

/-- PROVEN: a generated witness that satisfies the spec, plus
forced reconstruction (every valid answer equals the witness),
gives exactly one solution.  §1 discharges both premises for
the concrete generator; here they are the explicit interface
any mechanism must meet. -/
theorem unique_of_witness_forced {Spec Sol : Type}
    (Valid : Spec → Sol → Prop) (s : Spec) (w : Sol)
    (hw : Valid s w)
    (forced : ∀ x, Valid s x → x = w) :
    ExactlyOne (fun x => Valid s x) :=
  ⟨w, hw, fun x hx => forced x hx⟩
#print axioms unique_of_witness_forced

/-- PROVEN: a generator emitting `(spec, witness)` pairs whose
witness is valid and forced never asks a question without its
proven unique answer — for every seed, mechanism, or parameter
the generator can produce. -/
theorem generated_never_without_unique_ideal
    {Seed Spec Sol : Type} (gen : Seed → Spec × Sol)
    (Valid : Spec → Sol → Prop)
    (hw : ∀ seed, Valid (gen seed).1 (gen seed).2)
    (forced : ∀ seed x, Valid (gen seed).1 x → x = (gen seed).2)
    (seed : Seed) :
    ExactlyOne (fun x => Valid (gen seed).1 x) :=
  unique_of_witness_forced Valid _ _ (hw seed) (forced seed)
#print axioms generated_never_without_unique_ideal

/-- PROVEN (cellwise form): if validity forces every cell to
the witness's cell, the solution is unique as a whole grid —
forced propagation cell by cell is enough, no global search. -/
theorem cellwise_forced_unique {Spec : Type} (s : Spec)
    (Valid : Spec → (Nat → Nat) → Prop) (w : Nat → Nat)
    (hw : Valid s w)
    (forced : ∀ x, Valid s x → ∀ i, x i = w i) :
    ExactlyOne (fun x => Valid s x) :=
  unique_of_witness_forced Valid s w hw
    (fun x hx => funext (forced x hx))
#print axioms cellwise_forced_unique

/-- PROVEN: under witness + forced reconstruction, the verdict
"reply equals the generated witness" is exact — it accepts
precisely the valid replies, no false accept, no false reject. -/
theorem verdict_iff_valid {Spec Sol : Type} [DecidableEq Sol]
    (Valid : Spec → Sol → Prop) (s : Spec) (w x : Sol)
    (hw : Valid s w)
    (forced : ∀ y, Valid s y → y = w) :
    decide (x = w) = true ↔ Valid s x := by
  constructor
  · intro h
    rw [of_decide_eq_true h]; exact hw
  · intro h
    rw [forced x h]; simp
#print axioms verdict_iff_valid

/-- A list of interlocking laws, all of which must hold. -/
def AllLaws {Sol : Type} (laws : List (Sol → Prop)) (x : Sol) :
    Prop :=
  ∀ law ∈ laws, law x

/-- PROVEN: interlocking extra laws onto a spec with a unique
witness preserves exactly-one-solution, PROVIDED the generated
witness satisfies every new law.  Constraint space grows;
uniqueness is untouched.  (§5: drop the proviso and existence
dies.) -/
theorem interlock_preserves_unique {Spec Sol : Type}
    (Base : Spec → Sol → Prop) (s : Spec) (w : Sol)
    (hw : Base s w)
    (forced : ∀ x, Base s x → x = w)
    (laws : List (Sol → Prop))
    (hlaws : AllLaws laws w) :
    ExactlyOne (fun x => Base s x ∧ AllLaws laws x) :=
  ⟨w, ⟨hw, hlaws⟩, fun x hx => forced x hx.1⟩
#print axioms interlock_preserves_unique

/-- PROVEN: interlocking one more law at a time preserves
uniqueness the same way — dynamic rule addition is safe
exactly when the witness is checked against the new law,
which constructive generation does by construction. -/
theorem interlock_add_one {Sol : Type}
    (laws : List (Sol → Prop)) (law : Sol → Prop) (w : Sol)
    (hlaws : AllLaws laws w) (hlaw : law w) :
    AllLaws (law :: laws) w := by
  intro l hl
  simp only [List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact hlaw
  · exact hlaws l hl
#print axioms interlock_add_one

/-- PROVEN (loose laws, tight conjunction): each of two laws
alone admits at least two answers, yet interlocked they admit
exactly one.  Uniqueness can be an interaction effect — no
single law needs to pin the answer, which is precisely what
makes interlocked tasks resist single-pattern shortcuts. -/
theorem loose_laws_conjoin_unique :
    (∃ a b : Nat, a ≠ b ∧ (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1)) ∧
    (∃ a b : Nat, a ≠ b ∧ (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)) ∧
    ExactlyOne (fun x : Nat => (x = 0 ∨ x = 1) ∧ (x = 0 ∨ x = 2)) := by
  refine ⟨⟨0, 1, by decide, Or.inl rfl, Or.inr rfl⟩,
    ⟨0, 2, by decide, Or.inl rfl, Or.inr rfl⟩,
    ⟨0, ⟨Or.inl rfl, Or.inl rfl⟩, ?_⟩⟩
  rintro x ⟨h1 | h1, h2 | h2⟩ <;> omega
#print axioms loose_laws_conjoin_unique

/-- PROVEN (interlocking multiplies, uniqueness stays): law
choices on axes `counts`, encoded injectively into specs, each
spec carrying a generated valid-and-forced witness, give
`prodCounts counts` pairwise-distinct specs EVERY one of which
has exactly one solution.  This is §2's product bound and §3's
uniqueness composed — the redesign's central claim in abstract
form, with its three premises visible. -/
theorem law_choices_multiply_unique {Spec Sol : Type}
    (counts : List Nat) (encode : List Nat → Spec)
    (hinj : Function.Injective encode)
    (Valid : Spec → Sol → Prop) (witness : List Nat → Sol)
    (hw : ∀ t ∈ tuplesOf counts,
      Valid (encode t) (witness t))
    (forced : ∀ t ∈ tuplesOf counts, ∀ x,
      Valid (encode t) x → x = witness t) :
    ∃ specs : List Spec, specs.Nodup ∧
      specs.length = prodCounts counts ∧
      ∀ s ∈ specs, ExactlyOne (fun x => Valid s x) := by
  refine ⟨(tuplesOf counts).map encode,
    nodup_map_inj_on (tuplesOf_nodup counts)
      (fun u _ v _ h => hinj h),
    by simp [tuplesOf_length], ?_⟩
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact unique_of_witness_forced Valid _ _ (hw t ht)
    (forced t ht)
#print axioms law_choices_multiply_unique

/-! ## §4. Shortcut baselines are bounded. -/

/-- PROVEN: a shortcut whose answers all come from a stored
list of size `b` is correct on at most `b` tasks of a
duplicate-free battery whose ideals are pairwise distinct.
Memorised answers cannot scale with a growing diverse family;
the bound is the library size itself. -/
theorem shortcut_correct_le_stored {Task Sol : Type}
    [DecidableEq Sol] (tasks : List Task) (htasks : tasks.Nodup)
    (ideal ans : Task → Sol) (stored : List Sol)
    (hstored : ∀ t ∈ tasks, ans t ∈ stored)
    (hideal : ∀ a ∈ tasks, ∀ b ∈ tasks,
      ideal a = ideal b → a = b) :
    (tasks.filter (fun t => decide (ans t = ideal t))).length
      ≤ stored.length := by
  have hnd : ((tasks.filter
        (fun t => decide (ans t = ideal t))).map ideal).Nodup :=
    nodup_map_inj_on
      (nodup_filter _ htasks)
      (fun a ha b hb h =>
        hideal a (List.mem_filter.mp ha).1
          b (List.mem_filter.mp hb).1 h)
  have hsub : ∀ y ∈ (tasks.filter
        (fun t => decide (ans t = ideal t))).map ideal,
      y ∈ stored := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    have hcorrect : ans t = ideal t :=
      of_decide_eq_true (List.mem_filter.mp ht).2
    rw [← hcorrect]
    exact hstored t (List.mem_filter.mp ht).1
  have hle := List.Nodup.length_le_of_subset hnd hsub
  simpa using hle
#print axioms shortcut_correct_le_stored

/-- PROVEN: once the battery is larger than the stored library,
the shortcut provably misses a task — diversity growth (§1, §2)
is exactly what makes this bite. -/
theorem shortcut_misses_some {Task Sol : Type}
    [DecidableEq Sol] (tasks : List Task) (htasks : tasks.Nodup)
    (ideal ans : Task → Sol) (stored : List Sol)
    (hstored : ∀ t ∈ tasks, ans t ∈ stored)
    (hideal : ∀ a ∈ tasks, ∀ b ∈ tasks,
      ideal a = ideal b → a = b)
    (hbig : stored.length < tasks.length) :
    ∃ t ∈ tasks, ans t ≠ ideal t := by
  apply Classical.byContradiction
  intro hcon
  have hall : ∀ t ∈ tasks, ans t = ideal t :=
    fun t ht => Classical.byContradiction
      (fun hne => hcon ⟨t, ht, hne⟩)
  have hle := shortcut_correct_le_stored tasks htasks ideal ans
    stored hstored hideal
  rw [filter_length_eq_of_all
    (fun t ht => by simp [hall t ht])] at hle
  omega
#print axioms shortcut_misses_some

/-- PROVEN: a constant shortcut (always the same answer) gets
at most one task right in a distinct-ideal battery. -/
theorem constant_shortcut_at_most_one {Task Sol : Type}
    [DecidableEq Sol] (tasks : List Task) (htasks : tasks.Nodup)
    (ideal : Task → Sol) (c : Sol)
    (hideal : ∀ a ∈ tasks, ∀ b ∈ tasks,
      ideal a = ideal b → a = b) :
    (tasks.filter (fun t => decide (c = ideal t))).length ≤ 1 :=
  shortcut_correct_le_stored tasks htasks ideal (fun _ => c) [c]
    (fun _ _ => by simp) hideal
#print axioms constant_shortcut_at_most_one

/-- PROVEN: a shortcut that sees only the mechanism tag, not
the parameter, cannot answer two parameters of one mechanism
correctly when their ideals differ — mechanism diversity alone
is not the defence; parameter diversity inside each mechanism
is. -/
theorem tag_only_shortcut_not_both {Sol : Type}
    (g : Nat → Sol) (ideal : Nat → Nat → Sol)
    (m p q : Nat) (hpq : p ≠ q)
    (hideal : ∀ a b, ideal m a = ideal m b → a = b) :
    ¬ (g m = ideal m p ∧ g m = ideal m q) := by
  rintro ⟨hp, hq⟩
  exact hpq (hideal p q (hp.symm.trans hq))
#print axioms tag_only_shortcut_not_both

/-- PROVEN: any fixed template library is eventually outgrown
by the concrete family — for every library there is a length
`k` and a generated task it does not cover.  Anti-stereotypy
is not a property of one battery size; it scales. -/
theorem template_library_eventually_missed (x : Nat)
    (templates : List (List Nat)) :
    ∃ k ds, ds ∈ allSteps k 2 ∧ build x ds ∉ templates := by
  obtain ⟨ds, hds, hmiss⟩ := templates_miss_some x
    templates.length 2 templates Nat.lt_two_pow_self
  exact ⟨templates.length, ds, hds, hmiss⟩
#print axioms template_library_eventually_missed

/-! ## §5. Refutations: every premise above is load-bearing,
and the flattering overclaims are false. -/

/-- REFUTED: diversity alone is not validity.  Arbitrarily many
pairwise-distinct tasks can have NO valid answer at all;
distinctness of the question space says nothing about
existence of solutions.  (Constructive generation is what
supplies existence — §1, §3 — not diversity.) -/
theorem diversity_alone_not_validity :
    ¬ ∀ (Valid : Nat → Nat → Prop) (encode : Nat → Nat),
      Function.Injective encode →
      ∀ s, ∃ x, Valid s x := by
  intro h
  obtain ⟨x, hx⟩ := h (fun _ _ => False) id
    (fun a b hab => hab) 0
  exact hx
#print axioms diversity_alone_not_validity

/-- REFUTED: diversity alone is not uniqueness either.
Distinct tasks where every answer is "valid" are diverse and
worthless as measurement; uniqueness comes from forced
reconstruction, not from variety. -/
theorem diversity_alone_not_uniqueness :
    ¬ ∀ (Valid : Nat → Nat → Prop) (encode : Nat → Nat),
      Function.Injective encode →
      ∀ s, ExactlyOne (fun x => Valid s x) := by
  intro h
  obtain ⟨x, -, huniq⟩ := h (fun _ _ => True) id
    (fun a b hab => hab) 0
  have h1 : x + 1 = x := huniq (x + 1) trivial
  omega
#print axioms diversity_alone_not_uniqueness

/-- REFUTED: one mechanism's pattern CAN be memorised as a
schema.  Inside a single mechanism with ideal `p ↦ p`, a
schema solver that learned the pattern answers every fresh
parameter perfectly, forever.  Freshness defeats instance
memorisation, not schema memorisation — which is why the
redesign needs many mechanisms and interlocking laws, and why
even then schema-resistance is empirical, not a theorem. -/
theorem one_mechanism_schema_can_be_memorised :
    ∃ ideal ans : Nat → Nat, Function.Injective ideal ∧
      ∀ p, ans p = ideal p :=
  ⟨id, id, fun _a _b hab => hab, fun _ => rfl⟩
#print axioms one_mechanism_schema_can_be_memorised

/-- REFUTED: uniqueness + perfect score do not entail general
intelligence.  For an arbitrary external predicate `G` on
solvers there is a model where every task has exactly one
solution, the solver is perfect, and `G` fails.  The missing
premise is exactly hH (Identification.lean); no amount of
diversity or uniqueness inside the engine manufactures it. -/
theorem uniqueness_not_general_intelligence :
    ¬ ∀ (Valid : Nat → Nat → Prop) (ans : Nat → Nat)
      (G : (Nat → Nat) → Prop),
      (∀ s, ExactlyOne (fun x => Valid s x)) →
      (∀ s, Valid s (ans s)) → G ans := by
  intro h
  exact h (fun s x => x = s) id (fun _ => False)
    (fun s => ⟨s, rfl, fun y hy => hy⟩) (fun _ => rfl)
#print axioms uniqueness_not_general_intelligence

/-- REFUTED: the sum bound fails without disjointness.  Two
mechanism families that are secretly the same task contribute
one distinct task, not two — the tag in `taggedFrom` (and in
`generate`'s spec) is what earns the sum. -/
theorem sum_bound_needs_disjointness :
    ¬ ∀ (A B U : List Nat),
      (∀ x ∈ A, x ∈ U) → (∀ x ∈ B, x ∈ U) →
      A.length + B.length ≤ U.length := by
  intro h
  have := h [0] [0] [0] (by simp) (by simp)
  simp at this
#print axioms sum_bound_needs_disjointness

/-- REFUTED: the product bound fails without injective
encoding.  A constant encoding collapses a `2 × 2` axis space
onto one task; interweaving multiplies only what the encoding
keeps distinct. -/
theorem product_bound_needs_injective_encoding :
    ¬ ∀ (encode : List Nat → Nat) (counts : List Nat)
      (tasks : List Nat),
      (∀ t ∈ tuplesOf counts, encode t ∈ tasks) →
      prodCounts counts ≤ tasks.length := by
  intro h
  have := h (fun _ => 0) [2, 2] [0] (by simp)
  simp [prodCounts] at this
#print axioms product_bound_needs_injective_encoding

/-- REFUTED: interlocking a law the witness violates destroys
existence.  Base spec pins `x = 0`; the new law demands
`x = 1`; together they have no solution at all.  Dynamic rules
are safe only with the witness-satisfaction check of
`interlock_preserves_unique` — which constructive generation
performs by construction, and post-hoc rule addition does
not. -/
theorem interlock_without_witness_check_destroys_existence :
    ¬ ∃ x : Nat, x = 0 ∧ x = 1 := by
  rintro ⟨x, h0, h1⟩
  omega
#print axioms interlock_without_witness_check_destroys_existence

/-- REFUTED: the shortcut bound fails if ideals repeat.  Two
tasks sharing one ideal are both answered by one stored
answer; distinct ideals (earned in §1 by parameter
injectivity) are load-bearing in §4. -/
theorem shortcut_bound_needs_distinct_ideals :
    ¬ ∀ (tasks : List Nat) (ideal ans : Nat → Nat)
      (stored : List Nat),
      tasks.Nodup → (∀ t ∈ tasks, ans t ∈ stored) →
      (tasks.filter (fun t => decide (ans t = ideal t))).length
        ≤ stored.length := by
  intro h
  have := h [0, 1] (fun _ => 0) (fun _ => 0) [0]
    (by decide) (by simp)
  exact absurd this (by decide)
#print axioms shortcut_bound_needs_distinct_ideals

/-- REFUTED: adding a mechanism with zero parameters grows
nothing.  Mechanism COUNT is not diversity; only mechanisms
with a positive parameter space contribute to the sum. -/
theorem zero_count_mechanism_adds_nothing (counts : List Nat) :
    sumCounts (counts ++ [0]) = sumCounts counts := by
  rw [sumCounts_append]
  simp [sumCounts]
#print axioms zero_count_mechanism_adds_nothing

/-- REFUTED: a one-option axis never grows, however long the
task.  Length without choice is stereotypy: `1^k = 1` for
every `k`, so the anti-stereotypy metric correctly reports a
single pattern.  The `A ≥ 2` premise in §1 is load-bearing. -/
theorem one_option_axis_never_grows (k : Nat) :
    (allSteps k 1).length = 1 := by
  rw [allSteps_length]
  exact Nat.one_pow k
#print axioms one_option_axis_never_grows

end DiverseGen
