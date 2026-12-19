/-
  MosaicExplosion.lean — combinatorial explosion lower bounds
  for dynamic interlocking rules / the mosaic core
  (Mizan, 2026-12-18).

  One owner: this file only.  It imports no other round's
  file; Master.lean imports it and INDEX.md lists it
  (integrated 2026-12-18 after standalone verification).

  The question: when rules interlock dynamically — the options
  at a cell may depend on the whole history so far (previous
  symbols, colours, letters, regime switches), and each choice
  forces the next cell — how large is the task family provably,
  and does every task still have its unique solution
  immediately, by construction, with no search?

  What is proven, exactly:

  §1 A concrete dynamic mosaic algorithm.  `buildDyn i x ds`
     emits the witness for anchor `x`, position/regime index
     `i` (the drift `+ i` is the dynamic part: the same choice
     has a different effect at a different position), and
     interlocking choices `ds`.  `LawfulDyn` states the laws
     independently of the algorithm.  Correctness, forced
     reconstruction (anything lawful IS the emitted witness —
     uniqueness is immediate, cell by cell, no search), and
     injectivity in the choices are proven from the
     definitions alone, with no premises.

  §2 Explosion lower bounds for the static-choice family,
     exact counts: `k` cells with `A` options each give
     exactly `A^k` pairwise-distinct witnesses, each with
     exactly one lawful solution; an `r × c` mosaic gives
     `A^(r*c)`, a square `A^(n*n)`; interwoven axes multiply
     per cell (`(S*C*L)^(r*c) ≥ 8^(r*c) = 2^(3*(r*c))` when
     each axis has `≥ 2` options); layers/regimes multiply in
     the exponent (`(A^L)^k = A^(L*k)`); interlocking two
     blocks multiplies, it does not add (`A^(k+l) = A^k * A^l
     ≥ A^k + A^l`); every added cell at least doubles the
     family when `A ≥ 2`; `2^k` beats linear and (eventually)
     quadratic growth, and exceeds any fixed table size.

  §3 The dynamic core, history-dependent: for ANY option
     function `opts` (options at a cell may depend on the
     entire history) whose every option list is duplicate-free
     with at least `A` entries, the depth-`k` valid paths are
     pairwise distinct and number at least `A^k` — dynamic
     dependence cannot shrink the family below the static
     bound.  Membership in the enumerated paths is exactly
     validity + length (soundness and completeness), every
     path's mosaic has exactly one lawful solution, and the
     witnesses are pairwise distinct, at least `A^k` of them.
     With exactly `A` options everywhere the count is exactly
     `A^k` (the bound is tight, not an underestimate).

  §4 Memorisation lower bounds: fewer stored templates than
     `A^k` provably miss a task, in both the static and the
     dynamic family; any fixed finite table is eventually
     missed as `k` grows.

  §5 REFUTATIONS and limits, each a theorem with a witness:
     one option never explodes (`1^k = 1`); zero options
     collapse the family to nothing; a dynamic rule offering
     a single option at every history gives exactly one path
     however deep (depth alone is not explosion); duplicate
     options overcount (`[0,0]` branches to two copies of one
     path — the duplicate-free premise is load-bearing);
     empty options give no path; a step law that ignores the
     choice collapses distinct choices onto one witness
     (injectivity of the step in the choice is load-bearing);
     a non-functional law has two solutions (uniqueness needs
     the law to force the next cell); interlocking an extra
     law the witness violates destroys existence; repeated
     ideals defeat the template bound (distinctness of ideals
     is load-bearing); the witness alone does not identify
     the regime/choice that produced it; explosion +
     uniqueness do NOT entail hardness — the generator itself
     is a schema solver for the whole `A^k` family, so the
     counting bound defeats tables/templates, not algorithms;
     and explosion + uniqueness do not entail any further
     predicate (in particular not general intelligence: hH in
     Identification.lean is untouched).  The family is finite
     and exactly counted for fixed `k`, and each witness is
     only `k+1` cells: exponential family, linear description
     — counting alone says nothing about per-task difficulty.

  §7 Astronomical concrete bounds: from `10^3 < 2^10`,
     100×100 binary exceeds `10^3000` distinct uniquely-solved
     tasks, 1000×1000 exceeds `10^300000`, three interwoven
     binary axes on 100×100 exceed `10^9000`, ten layers over
     100×100 exceed `10^30000`, and every `10^D` is exceeded
     at some square size.  Pure powers of ten; no physical
     constant is assumed.

  §8 Flexible rules: per-cell option counts `A_i` give
     exactly the product `As.prod` (enumeration iff validity,
     distinct witnesses, unique solutions; floors multiply,
     phases multiply); dynamic per-position floors `f t`
     give at least `branchProduct f t k` paths however options
     depend on history.  Refuted: all-forced cells, a zero
     cell, and a zero floor give no explosion.

  §9 Resource impossibility under explicit accounting
     premises only: covering needs `≥ A^k` templates; budget
     `B < A^k` (even `B = 10^3000` at 100×100) misses a task;
     storage `unit * stored ≤ budget` forces
     `unit * A^k ≤ budget`; injective fixed-length encoding
     forces `A^k ≤ S^b` (binary 100×100 needs length
     `≥ 100*100`); flexible/dynamic products bound tables
     the same way.  Refuted/tight: budget exactly `A^k`
     covers, zero unit cost and non-injective encoding void
     the bounds — those premises are load-bearing.

  §10 Thinking-cost separation, units named: schema solver
     cost `k` steps/task (linear) over an `A^k` family;
     enumeration/guessing under one-candidate-per-unit
     accounting needs time `≥ A^k` to cover (astronomically
     `> 10^3000` at 100×100, schema cost `100*100`); any
     correct solver emits exactly `k+1` cells, so per-cell
     charging costs `≥ k+1` (linear).  Refuted: unconditional
     exponential thinking cost (whole-build cost `1` model),
     and separation entailing hardness or general
     intelligence.

  §11 Composed resource master at 100×100 combining §7–§10.

  §12 Bridges: flexible constant counts are exactly the
     static family; branch product splits over phases and is
     monotone in floors; exact dynamic floors give exactly
     the branch product; encoding/storage/enumeration bounds
     and schema/output costs in flexible and dynamic form;
     flexible thinking-cost separation (refuted for a forced
     cell); astronomical storage impossibility at unit
     cost `≥ 1`.

  HONEST BOUNDARY: choices and cells are `Nat` codes; packing
  real symbols/colours/letters/words into codes, and any
  Python/Rust correspondence, are modelling boundaries tested
  in code, not proven here.  No claim that any real model
  cannot learn the schema, and no claim about general
  intelligence.

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms.  Every theorem:
  #print axioms.
-/

namespace MosaicExplosion

/-- Exactly one object satisfies `P`. -/
def ExactlyOne {α : Type} (P : α → Prop) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

/-! ## §0. Counting helpers. -/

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

theorem sum_const_range (A c : Nat) :
    ((List.range A).map (fun _ => c)).sum = A * c := by
  induction A with
  | zero => simp
  | succ A ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Nat.succ_mul, Nat.add_comm]
#print axioms sum_const_range

/-- A sum of terms each at least `c` is at least
`length * c`. -/
theorem sum_ge_length_mul (l : List Nat) (c : Nat)
    (h : ∀ x ∈ l, c ≤ x) : l.length * c ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : c ≤ a := h a (by simp)
      have hl : l.length * c ≤ l.sum :=
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      have hmul : (l.length + 1) * c = l.length * c + c := by
        rw [Nat.add_mul, Nat.one_mul]
      simp only [List.length_cons, List.sum_cons]
      omega
#print axioms sum_ge_length_mul

/-- `2^k` beats linear growth, for every `k`. -/
theorem two_pow_ge_succ (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      omega
#print axioms two_pow_ge_succ

/-- Auxiliary linear bound used for the quadratic bound. -/
theorem two_mul_add_le_two_pow (m : Nat) :
    2 * (m + 3) + 1 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hpow : 2 ^ (m + 1 + 3) = 2 ^ (m + 3) + 2 ^ (m + 3) := by
        rw [show m + 1 + 3 = (m + 3) + 1 from by omega, Nat.pow_succ]
        omega
      omega
#print axioms two_mul_add_le_two_pow

/-- `2^k` beats quadratic growth from `k = 5` on. -/
theorem sq_lt_two_pow (k : Nat) : (k + 5) ^ 2 < 2 ^ (k + 5) := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hsq : ∀ a : Nat, a ^ 2 = a * a := by
        intro a
        rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one]
      have hstep : ∀ a : Nat, (a + 1) ^ 2 = a ^ 2 + (2 * a + 1) := by
        intro a
        rw [hsq, hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have hexp : (k + 1 + 5) ^ 2
          = (k + 5) ^ 2 + (2 * (k + 5) + 1) := by
        rw [show k + 1 + 5 = (k + 5) + 1 from by omega]
        exact hstep (k + 5)
      have hpow : 2 ^ (k + 1 + 5)
          = 2 ^ (k + 5) + 2 ^ (k + 5) := by
        rw [show k + 1 + 5 = (k + 5) + 1 from by omega, Nat.pow_succ]
        omega
      have hlin : 2 * (k + 5) + 1 ≤ 2 ^ (k + 5) := by
        have h := two_mul_add_le_two_pow (k + 2)
        have e1 : k + 2 + 3 = k + 5 := by omega
        rw [e1] at h
        exact h
      omega
#print axioms sq_lt_two_pow

/-! ## §1. The dynamic mosaic algorithm: correctness and
immediate uniqueness from the definitions alone.

Position/regime index `i` drifts the effect of a choice:
next cell `= current + d + i`.  The same choice `d` therefore
does different work at different positions — the dynamic,
interlocking part — while the law still forces each next cell
from the current one, so reconstruction needs no search. -/

/-- The laws, stated without reference to the algorithm. -/
inductive LawfulDyn : Nat → Nat → List Nat → List Nat → Prop
  | nil {i x : Nat} : LawfulDyn i x [] [x]
  | cons {i x d : Nat} {ds rest : List Nat} :
      LawfulDyn (i + 1) (x + d + i) ds rest →
      LawfulDyn i x (d :: ds) (x :: rest)

/-- The generator: question parameters `(i, x, ds)` and the
witness are produced together.  Invariant: after one choice
the remaining problem is the same problem at `(i+1, x+d+i)`. -/
def buildDyn : Nat → Nat → List Nat → List Nat
  | _, x, [] => [x]
  | i, x, d :: ds => x :: buildDyn (i + 1) (x + d + i) ds

theorem buildDyn_length (i x : Nat) (ds : List Nat) :
    (buildDyn i x ds).length = ds.length + 1 := by
  induction ds generalizing i x with
  | nil => simp [buildDyn]
  | cons d ds ih => simp [buildDyn, ih]
#print axioms buildDyn_length

/-- PROVEN (correctness, no premises): the emitted witness
satisfies the dynamic laws. -/
theorem buildDyn_valid (i x : Nat) (ds : List Nat) :
    LawfulDyn i x ds (buildDyn i x ds) := by
  induction ds generalizing i x with
  | nil => exact LawfulDyn.nil
  | cons d ds ih => exact LawfulDyn.cons (ih (i := i + 1) (x := x + d + i))
#print axioms buildDyn_valid

/-- PROVEN (forced reconstruction — uniqueness is immediate):
anything satisfying the laws IS the generated witness, cell
by cell, with no search and no choice. -/
theorem lawfulDyn_eq_build {i x : Nat} {ds ys : List Nat}
    (h : LawfulDyn i x ds ys) : ys = buildDyn i x ds := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [buildDyn, ih]
#print axioms lawfulDyn_eq_build

/-- PROVEN: at most one lawful mosaic per task. -/
theorem lawfulDyn_unique {i x : Nat} {ds ys zs : List Nat}
    (hy : LawfulDyn i x ds ys) (hz : LawfulDyn i x ds zs) :
    ys = zs := by
  rw [lawfulDyn_eq_build hy, lawfulDyn_eq_build hz]
#print axioms lawfulDyn_unique

/-- PROVEN: exactly one lawful mosaic, and it is the one the
algorithm emits together with the question.  The algorithm
never asks a question without its proven unique answer, for
every regime index, anchor and choice list, unconditionally. -/
theorem exists_unique_lawfulDyn (i x : Nat) (ds : List Nat) :
    ExactlyOne (fun ys => LawfulDyn i x ds ys) :=
  ⟨buildDyn i x ds, buildDyn_valid i x ds,
    fun _ys hy => lawfulDyn_unique hy (buildDyn_valid i x ds)⟩
#print axioms exists_unique_lawfulDyn

theorem buildDyn_head? (i x : Nat) (ds : List Nat) :
    (buildDyn i x ds).head? = some x := by
  cases ds <;> simp [buildDyn]
#print axioms buildDyn_head?

/-- PROVEN (no collapse): at fixed regime and anchor, the
witness determines every interlocking choice.  Distinct
choice lists never merge onto one mosaic, so the choice
space is exactly as large as it looks. -/
theorem buildDyn_injective_choices {i x : Nat}
    {ds es : List Nat}
    (h : buildDyn i x ds = buildDyn i x es) : ds = es := by
  induction ds generalizing i x es with
  | nil =>
      cases es with
      | nil => rfl
      | cons e es =>
          have hlen := congrArg List.length h
          simp [buildDyn_length] at hlen
  | cons d ds ih =>
      cases es with
      | nil =>
          have hlen := congrArg List.length h
          simp [buildDyn_length] at hlen
      | cons e es =>
          simp only [buildDyn, List.cons.injEq] at h
          obtain ⟨-, htail⟩ := h
          have hhead := congrArg List.head? htail
          simp only [buildDyn_head?, Option.some.injEq] at hhead
          have hde : d = e := by omega
          subst hde
          congr 1
          exact ih htail
#print axioms buildDyn_injective_choices

/-- PROVEN: the witness also determines the anchor. -/
theorem buildDyn_anchor_of_eq {i x y : Nat} {ds es : List Nat}
    (h : buildDyn i x ds = buildDyn i y es) : x = y := by
  have hhead := congrArg List.head? h
  simp only [buildDyn_head?, Option.some.injEq] at hhead
  exact hhead
#print axioms buildDyn_anchor_of_eq

/-! ## §2. Explosion lower bounds: exact counts for the
choice family, mosaics, interwoven axes and layers. -/

/-- All choice lists: `k` cells, `A` options at each. -/
def allChoices : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, A =>
      (List.range A).flatMap
        (fun d => (allChoices k A).map (d :: ·))

theorem mem_allChoices_iff {k A : Nat} {ds : List Nat} :
    ds ∈ allChoices k A ↔
      ds.length = k ∧ ∀ d ∈ ds, d < A := by
  induction k generalizing ds with
  | zero =>
      constructor
      · intro h
        simp only [allChoices, List.mem_cons, List.not_mem_nil,
          or_false] at h
        subst h; exact ⟨rfl, by simp⟩
      · rintro ⟨hlen, -⟩
        cases ds with
        | nil => simp [allChoices]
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
            have hds : ds ∈ allChoices k A :=
              ih.mpr ⟨by simpa using hlen,
                fun e he => hlt e (List.mem_cons_of_mem d he)⟩
            exact List.mem_flatMap.mpr
              ⟨d, List.mem_range.mpr hd,
                List.mem_map.mpr ⟨ds, hds, rfl⟩⟩
#print axioms mem_allChoices_iff

/-- PROVEN: the choice family has exactly `A^k` members. -/
theorem allChoices_length (k A : Nat) :
    (allChoices k A).length = A ^ k := by
  induction k with
  | zero => simp [allChoices]
  | succ k ih =>
      simp only [allChoices, List.length_flatMap]
      rw [show ((List.range A).map
            (fun d => ((allChoices k A).map (d :: ·)).length))
          = (List.range A).map (fun _ => A ^ k) from
        List.map_congr_left (fun d _ => by simp [ih])]
      rw [sum_const_range, Nat.pow_succ]
      exact Nat.mul_comm _ _
#print axioms allChoices_length

/-- PROVEN: the choice family is pairwise distinct. -/
theorem allChoices_nodup (k A : Nat) : (allChoices k A).Nodup := by
  induction k with
  | zero => simp [allChoices]
  | succ k ih =>
      simp only [allChoices]
      refine nodup_flatMap_disjoint List.nodup_range
        (fun d _ => nodup_map_inj_on ih
          (fun u _ v _ h => by simpa using h)) ?_
      intro d _ e _ hde x hx hxe
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hxe
      exact hde ((List.cons.injEq e v d u).mp hv).1.symm
#print axioms allChoices_nodup

/-- The mosaic family: witnesses for the whole choice family
at anchor `x`, starting regime `0`. -/
def mosaicWitnesses (x k A : Nat) : List (List Nat) :=
  (allChoices k A).map (buildDyn 0 x)

/-- PROVEN (explosion, exact): `A^k` pairwise-distinct
witnesses — the count is of distinct objects, not of
parameter names that might secretly coincide. -/
theorem mosaicWitnesses_distinct (x k A : Nat) :
    (mosaicWitnesses x k A).Nodup ∧
    (mosaicWitnesses x k A).length = A ^ k :=
  ⟨nodup_map_inj_on (allChoices_nodup k A)
      (fun u _ v _ h => buildDyn_injective_choices h),
    by simp [mosaicWitnesses, allChoices_length]⟩
#print axioms mosaicWitnesses_distinct

/-- PROVEN: every task in the family has exactly one lawful
solution, its generated witness.  Explosion and immediate
uniqueness hold together, for the whole family at once. -/
theorem mosaic_family_unique (x k A : Nat) :
    ∀ ds ∈ allChoices k A,
      ExactlyOne (fun ys => LawfulDyn 0 x ds ys) :=
  fun ds _ => exists_unique_lawfulDyn 0 x ds
#print axioms mosaic_family_unique

/-- PROVEN (grid mosaic): an `r × c` mosaic (choices read
row by row, the regime index carrying across rows, so rows
interlock) has exactly `A^(r*c)` distinct witnesses, at
least `2^(r*c)` when `A ≥ 2`. -/
theorem grid_mosaic_explosion (x r c A : Nat) (hA : 2 ≤ A) :
    (mosaicWitnesses x (r * c) A).Nodup ∧
    (mosaicWitnesses x (r * c) A).length = A ^ (r * c) ∧
    2 ^ (r * c) ≤ (mosaicWitnesses x (r * c) A).length := by
  obtain ⟨hnd, hlen⟩ := mosaicWitnesses_distinct x (r * c) A
  exact ⟨hnd, hlen, hlen ▸ Nat.pow_le_pow_left hA (r * c)⟩
#print axioms grid_mosaic_explosion

/-- PROVEN (square mosaic): `n × n` gives at least `2^(n*n)`
distinct uniquely-solved tasks — the exponent itself is
quadratic in the side length. -/
theorem square_mosaic_explosion (x n A : Nat) (hA : 2 ≤ A) :
    2 ^ (n * n) ≤ (mosaicWitnesses x (n * n) A).length :=
  (grid_mosaic_explosion x n n A hA).2.2
#print axioms square_mosaic_explosion

/-- PROVEN (adding a row multiplies): one more row of width
`c` multiplies the family by `A^c`, it does not add `A^c`. -/
theorem adding_row_multiplies (A r c : Nat) :
    A ^ ((r + 1) * c) = A ^ (r * c) * A ^ c := by
  rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
#print axioms adding_row_multiplies

/-- PROVEN (interwoven axes multiply per cell): symbol ×
colour × letter axes with `S, C, L` options give
`(S*C*L)^(r*c)` distinct witnesses; if each axis has at
least two options this is at least `8^(r*c) = 2^(3*(r*c))`:
three binary axes triple the exponent. -/
theorem interwoven_axes_explosion (x r c S C L : Nat)
    (hS : 2 ≤ S) (hC : 2 ≤ C) (hL : 2 ≤ L) :
    (mosaicWitnesses x (r * c) (S * C * L)).length
        = (S * C * L) ^ (r * c) ∧
    2 ^ (3 * (r * c))
        ≤ (mosaicWitnesses x (r * c) (S * C * L)).length := by
  obtain ⟨-, hlen⟩ := mosaicWitnesses_distinct x (r * c) (S * C * L)
  refine ⟨hlen, ?_⟩
  rw [hlen]
  have h8 : 8 ≤ S * C * L := by
    have h1 : 4 ≤ S * C := by
      calc 4 = 2 * 2 := rfl
        _ ≤ S * C := Nat.mul_le_mul hS hC
    calc 8 = 4 * 2 := rfl
      _ ≤ (S * C) * L := Nat.mul_le_mul h1 hL
  have hpow : (2 : Nat) ^ (3 * (r * c)) = 8 ^ (r * c) := by
    rw [Nat.pow_mul]
  rw [hpow]
  exact Nat.pow_le_pow_left h8 (r * c)
#print axioms interwoven_axes_explosion

/-- PROVEN (layers/regimes multiply in the exponent): `L`
interlocked layers over `k` cells, `A` options per layer per
cell, give `(A^L)^k = A^(L*k)` tasks — layers multiply the
exponent, they do not add to the count. -/
theorem layers_multiply_exponent (A L k : Nat) :
    (A ^ L) ^ k = A ^ (L * k) := (Nat.pow_mul A L k).symm
#print axioms layers_multiply_exponent

/-- PROVEN (dynamic regime choice per cell): choosing a
regime (`R` options) and a symbol (`A` options) at every
cell gives `(R*A)^k = R^k * A^k` tasks. -/
theorem regime_choice_multiplies (R A k : Nat) :
    (R * A) ^ k = R ^ k * A ^ k := Nat.mul_pow R A k
#print axioms regime_choice_multiplies

/-- PROVEN (interlocking blocks multiply, not add): two
blocks of `k` and `l` cells give `A^(k+l) = A^k * A^l`,
which for `A ≥ 2` and nonempty blocks is at least the sum
`A^k + A^l` — interlocking is multiplicative. -/
theorem interlock_blocks_multiply (A k l : Nat)
    (hA : 2 ≤ A) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    A ^ (k + l) = A ^ k * A ^ l ∧
    A ^ k + A ^ l ≤ A ^ (k + l) := by
  refine ⟨Nat.pow_add A k l, ?_⟩
  rw [Nat.pow_add]
  have ha : 2 ≤ A ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ A ^ k := by
          have h1 : (2 : Nat) ^ 1 ≤ A ^ 1 :=
            Nat.pow_le_pow_left hA 1
          have h2 : A ^ 1 ≤ A ^ k :=
            Nat.pow_le_pow_right (by omega) hk
          omega
  have hb : 2 ≤ A ^ l := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ A ^ l := by
          have h1 : (2 : Nat) ^ 1 ≤ A ^ 1 :=
            Nat.pow_le_pow_left hA 1
          have h2 : A ^ 1 ≤ A ^ l :=
            Nat.pow_le_pow_right (by omega) hl
          omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hb
  rw [hu, hv]
  simp only [Nat.add_mul, Nat.mul_add]
  omega
#print axioms interlock_blocks_multiply

/-- PROVEN (each added cell at least doubles): for `A ≥ 2`
the family at `k+1` cells is at least twice the family at
`k` cells, and strictly larger. -/
theorem each_cell_at_least_doubles (A k : Nat) (hA : 2 ≤ A) :
    2 * A ^ k ≤ A ^ (k + 1) ∧ A ^ k < A ^ (k + 1) := by
  rw [Nat.pow_succ]
  have hpos : 0 < A ^ k := Nat.pow_pos (by omega)
  constructor
  · calc 2 * A ^ k = A ^ k * 2 := Nat.mul_comm _ _
      _ ≤ A ^ k * A := Nat.mul_le_mul_left _ hA
  · calc A ^ k = A ^ k * 1 := (Nat.mul_one _).symm
      _ < A ^ k * A :=
          (Nat.mul_lt_mul_left hpos).mpr (by omega)
#print axioms each_cell_at_least_doubles

/-- PROVEN: the family exceeds any fixed bound `T` at some
depth — explosion is unbounded in `k`, with an explicit
witness depth `k = T`. -/
theorem family_exceeds_any_bound (T : Nat) :
    ∃ k, T < (mosaicWitnesses 0 k 2).length := by
  refine ⟨T, ?_⟩
  rw [(mosaicWitnesses_distinct 0 T 2).2]
  have h := two_pow_ge_succ T
  omega
#print axioms family_exceeds_any_bound

/-! ## §3. The dynamic core: history-dependent options still
explode.  `opts h` is the list of choices allowed after
history `h`; it may depend on the whole history (every
previous symbol, colour, regime), which is exactly dynamic
interlocking.  The only premises: every option list is
duplicate-free and offers at least `A` choices. -/

/-- All valid choice paths of depth `k` from history `h`,
enumerated by the branching recursion itself. -/
def dynPaths (opts : List Nat → List Nat) :
    Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, h =>
      (opts h).flatMap
        (fun d => (dynPaths opts k (h ++ [d])).map (d :: ·))

/-- Validity of a path, stated independently of enumeration:
each choice must be offered after the history before it. -/
def ValidDyn (opts : List Nat → List Nat) (h : List Nat) :
    List Nat → Prop
  | [] => True
  | d :: ds => d ∈ opts h ∧ ValidDyn opts (h ++ [d]) ds

/-- PROVEN (enumeration is exact): a path is enumerated iff
it has the right length and is valid — soundness and
completeness of the dynamic branching algorithm. -/
theorem mem_dynPaths_iff {opts : List Nat → List Nat}
    {k : Nat} {h ds : List Nat} :
    ds ∈ dynPaths opts k h ↔
      ds.length = k ∧ ValidDyn opts h ds := by
  induction k generalizing h ds with
  | zero =>
      constructor
      · intro hmem
        simp only [dynPaths, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        subst hmem
        exact ⟨rfl, trivial⟩
      · rintro ⟨hlen, -⟩
        cases ds with
        | nil => simp [dynPaths]
        | cons d ds => simp at hlen
  | succ k ih =>
      constructor
      · intro hmem
        obtain ⟨d, hd, hds⟩ := List.mem_flatMap.mp hmem
        obtain ⟨ds', hds', rfl⟩ := List.mem_map.mp hds
        obtain ⟨hlen, hvalid⟩ := ih.mp hds'
        exact ⟨by simp [hlen], hd, hvalid⟩
      · rintro ⟨hlen, hvalid⟩
        cases ds with
        | nil => simp at hlen
        | cons d ds =>
            obtain ⟨hd, hvalid'⟩ := hvalid
            have hds : ds ∈ dynPaths opts k (h ++ [d]) :=
              ih.mpr ⟨by simpa using hlen, hvalid'⟩
            exact List.mem_flatMap.mpr
              ⟨d, hd, List.mem_map.mpr ⟨ds, hds, rfl⟩⟩
#print axioms mem_dynPaths_iff

/-- PROVEN: enumerated dynamic paths are pairwise distinct,
provided every option list is duplicate-free. -/
theorem dynPaths_nodup {opts : List Nat → List Nat}
    (hnd : ∀ h, (opts h).Nodup) (k : Nat) (h : List Nat) :
    (dynPaths opts k h).Nodup := by
  induction k generalizing h with
  | zero => simp [dynPaths]
  | succ k ih =>
      simp only [dynPaths]
      refine nodup_flatMap_disjoint (hnd h)
        (fun d _ => nodup_map_inj_on (ih (h ++ [d]))
          (fun u _ v _ hEq => by simpa using hEq)) ?_
      intro d _ e _ hde x hx hxe
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hxe
      exact hde ((List.cons.injEq e v d u).mp hv).1.symm
#print axioms dynPaths_nodup

/-- PROVEN (dynamic explosion lower bound): if every history
offers at least `A` choices, depth `k` has at least `A^k`
valid paths — however the options depend on history, dynamic
interlocking cannot shrink the family below the static
bound.  Induction on the branching recursion: each of the
`≥ A` branches contributes `≥ A^k` continuations. -/
theorem dynPaths_length_ge {opts : List Nat → List Nat}
    {A : Nat} (hA : ∀ h, A ≤ (opts h).length)
    (k : Nat) (h : List Nat) :
    A ^ k ≤ (dynPaths opts k h).length := by
  induction k generalizing h with
  | zero => simp [dynPaths]
  | succ k ih =>
      have hlen : (dynPaths opts (k + 1) h).length
          = ((opts h).map
              (fun d => (dynPaths opts k (h ++ [d])).length)).sum := by
        simp only [dynPaths, List.length_flatMap, List.length_map]
      have hsum := sum_ge_length_mul
        ((opts h).map
          (fun d => (dynPaths opts k (h ++ [d])).length))
        (A ^ k)
        (by
          intro y hy
          obtain ⟨d, -, rfl⟩ := List.mem_map.mp hy
          exact ih (h ++ [d]))
      simp only [List.length_map] at hsum
      have hmul : A * A ^ k ≤ (opts h).length * A ^ k :=
        Nat.mul_le_mul (hA h) (Nat.le_refl _)
      rw [hlen, Nat.pow_succ']
      omega
#print axioms dynPaths_length_ge

/-- PROVEN (the bound is tight): with exactly `A` options at
every history, depth `k` has exactly `A^k` paths.  The lower
bound is the true count, not an underestimate, and the
family is finite for fixed `k`. -/
theorem dynPaths_length_eq_of_exact {opts : List Nat → List Nat}
    {A : Nat} (hA : ∀ h, (opts h).length = A)
    (k : Nat) (h : List Nat) :
    (dynPaths opts k h).length = A ^ k := by
  induction k generalizing h with
  | zero => simp [dynPaths]
  | succ k ih =>
      have hlen : (dynPaths opts (k + 1) h).length
          = ((opts h).map
              (fun d => (dynPaths opts k (h ++ [d])).length)).sum := by
        simp only [dynPaths, List.length_flatMap, List.length_map]
      rw [hlen]
      rw [show ((opts h).map
            (fun d => (dynPaths opts k (h ++ [d])).length))
          = (opts h).map (fun _ => A ^ k) from
        List.map_congr_left (fun d _ => ih (h ++ [d]))]
      have hsum : ((opts h).map (fun _ => A ^ k)).sum
          = (opts h).length * A ^ k := by
        induction (opts h) with
        | nil => simp
        | cons a l ihl =>
            simp only [List.map_cons, List.sum_cons,
              List.length_cons, ihl]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hsum, hA h, Nat.pow_succ']
#print axioms dynPaths_length_eq_of_exact

/-- PROVEN (dynamic master): for any history-dependent rule
system with duplicate-free option lists of size at least `A`,
the depth-`k` mosaics are at least `A^k` pairwise-distinct
witnesses, every path is valid, and every task has exactly
one lawful solution — dynamic explosion with immediate
uniqueness, together. -/
theorem dynamic_mosaic_master {opts : List Nat → List Nat}
    {A : Nat} (hnd : ∀ h, (opts h).Nodup)
    (hA : ∀ h, A ≤ (opts h).length)
    (x k : Nat) (h : List Nat) :
    ((dynPaths opts k h).map (buildDyn 0 x)).Nodup ∧
    A ^ k ≤ ((dynPaths opts k h).map (buildDyn 0 x)).length ∧
    ∀ ds ∈ dynPaths opts k h,
      ValidDyn opts h ds ∧
      ExactlyOne (fun ys => LawfulDyn 0 x ds ys) := by
  refine ⟨nodup_map_inj_on (dynPaths_nodup hnd k h)
      (fun u _ v _ hEq => buildDyn_injective_choices hEq),
    ?_, ?_⟩
  · simp only [List.length_map]
    exact dynPaths_length_ge hA k h
  · intro ds hds
    exact ⟨(mem_dynPaths_iff.mp hds).2,
      exists_unique_lawfulDyn 0 x ds⟩
#print axioms dynamic_mosaic_master

/-! ## §4. Memorisation lower bounds. -/

/-- PROVEN: a stored list smaller than `A^k` provably misses
a task in the static family, however it is chosen. -/
theorem templates_miss_some (x k A : Nat)
    (seen : List (List Nat)) (h : seen.length < A ^ k) :
    ∃ ds ∈ allChoices k A, buildDyn 0 x ds ∉ seen := by
  by_cases hex : ∃ ds ∈ allChoices k A, buildDyn 0 x ds ∉ seen
  · exact hex
  · exfalso
    have hsub : ∀ y ∈ mosaicWitnesses x k A, y ∈ seen := by
      intro y hy
      obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
      by_cases hy' : buildDyn 0 x ds ∈ seen
      · exact hy'
      · exact absurd ⟨ds, hds, hy'⟩ hex
    have hle := List.Nodup.length_le_of_subset
      (mosaicWitnesses_distinct x k A).1 hsub
    rw [(mosaicWitnesses_distinct x k A).2] at hle
    omega
#print axioms templates_miss_some

/-- PROVEN: the same bound for the dynamic family — fewer
than `A^k` stored templates miss a dynamically-generated
task, for any history-dependent rule system meeting the
branching premises. -/
theorem dynamic_templates_miss_some {opts : List Nat → List Nat}
    {A : Nat} (hnd : ∀ h, (opts h).Nodup)
    (hA : ∀ h, A ≤ (opts h).length)
    (x k : Nat) (h : List Nat)
    (seen : List (List Nat)) (hlt : seen.length < A ^ k) :
    ∃ ds ∈ dynPaths opts k h, buildDyn 0 x ds ∉ seen := by
  by_cases hex : ∃ ds ∈ dynPaths opts k h,
      buildDyn 0 x ds ∉ seen
  · exact hex
  · exfalso
    have hmaster := dynamic_mosaic_master hnd hA x k h
    have hsub : ∀ y ∈ (dynPaths opts k h).map (buildDyn 0 x),
        y ∈ seen := by
      intro y hy
      obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
      by_cases hy' : buildDyn 0 x ds ∈ seen
      · exact hy'
      · exact absurd ⟨ds, hds, hy'⟩ hex
    have hle := List.Nodup.length_le_of_subset hmaster.1 hsub
    have hge := hmaster.2.1
    omega
#print axioms dynamic_templates_miss_some

/-- PROVEN: any fixed finite table is eventually missed —
for every stored list there is a depth and a task at that
depth whose witness is not in the table. -/
theorem any_fixed_table_eventually_missed (x : Nat)
    (seen : List (List Nat)) :
    ∃ k ds, ds ∈ allChoices k 2 ∧ buildDyn 0 x ds ∉ seen := by
  obtain ⟨ds, hds, hmiss⟩ := templates_miss_some x seen.length 2 seen
    (by have h := two_pow_ge_succ seen.length; omega)
  exact ⟨seen.length, ds, hds, hmiss⟩
#print axioms any_fixed_table_eventually_missed

/-! ## §5. Refutations and limits.  Every premise above is
shown load-bearing, and the overstrong readings are refuted
with witnesses. -/

/-- REFUTED (one option never explodes): `A = 1` gives
exactly one task at every depth.  The `A ≥ 2` premise in
the growth theorems is load-bearing. -/
theorem one_option_no_explosion (k : Nat) :
    (allChoices k 1).length = 1 := by
  rw [allChoices_length]; simp
#print axioms one_option_no_explosion

/-- REFUTED (zero options collapse): with no options there
is no task of positive depth at all. -/
theorem zero_options_collapse (k : Nat) :
    (allChoices (k + 1) 0).length = 0 := by
  rw [allChoices_length]; simp
#print axioms zero_options_collapse

/-- REFUTED (depth alone is not explosion): a dynamic rule
offering a single option after every history has exactly one
path at every depth.  Branching, not depth, explodes. -/
theorem dynamic_single_option_collapse (k : Nat) (h : List Nat) :
    (dynPaths (fun _ => [0]) k h).length = 1 := by
  induction k generalizing h with
  | zero => simp [dynPaths]
  | succ k ih => simp [dynPaths, ih]
#print axioms dynamic_single_option_collapse

/-- REFUTED (duplicate options overcount): branching list
`[0, 0]` has length two but produces two copies of one path;
the enumerated list is not duplicate-free.  The
duplicate-free premise in `dynPaths_nodup` and the master
theorem is load-bearing — raw branching count without
distinctness is not a count of distinct tasks. -/
theorem dynamic_duplicate_options_not_distinct :
    dynPaths (fun _ => [0, 0]) 1 [] = [[0], [0]] ∧
    ¬ (dynPaths (fun _ => [0, 0]) 1 []).Nodup := by
  decide
#print axioms dynamic_duplicate_options_not_distinct

/-- REFUTED (empty options, no path): a dynamic rule that
offers nothing after some history admits no continuation. -/
theorem dynamic_empty_options_no_path :
    dynPaths (fun _ => ([] : List Nat)) 1 [] = [] := by
  decide
#print axioms dynamic_empty_options_no_path

/-- A step law that ignores the choice: every cell is the
anchor.  Used only for the collapse refutation. -/
def buildIgnore (x : Nat) (ds : List Nat) : List Nat :=
  List.replicate (ds.length + 1) x

/-- REFUTED (non-injective step collapses the family):
distinct choices `[0]` and `[1]` give the same witness when
the step ignores the choice.  Injectivity of the step in
the choice — which `buildDyn` has and this law lacks — is
what turns choice count into witness count. -/
theorem noninjective_step_collapses :
    ([0] : List Nat) ≠ [1] ∧ buildIgnore 7 [0] = buildIgnore 7 [1] := by
  decide
#print axioms noninjective_step_collapses

/-- A non-functional law: the next cell may stay or rise.
Used only for the uniqueness refutation. -/
def LawLoose (x : Nat) (ys : List Nat) : Prop :=
  ys = [x] ∨ ys = [x + 1]

/-- REFUTED (non-functional law destroys uniqueness): if the
law does not force the next cell, two solutions exist.
Uniqueness in §1 comes from the law forcing each cell, not
from counting. -/
theorem nonfunctional_law_not_unique (x : Nat) :
    ¬ ExactlyOne (LawLoose x) := by
  rintro ⟨y, hy, huniq⟩
  have h1 : [x] = y := huniq [x] (Or.inl rfl)
  have h2 : [x + 1] = y := huniq [x + 1] (Or.inr rfl)
  have : [x] = [x + 1] := h1.trans h2.symm
  simp at this
#print axioms nonfunctional_law_not_unique

/-- REFUTED (interlocking a violated law destroys
existence): adding the extra law "the answer is not the
generated witness" leaves no lawful mosaic at all.  Extra
interlocked laws preserve the unique solution only when the
generated witness satisfies them. -/
theorem interlock_violating_witness_destroys
    (i x : Nat) (ds : List Nat) :
    ¬ ∃ ys, LawfulDyn i x ds ys ∧ ys ≠ buildDyn i x ds := by
  rintro ⟨ys, hy, hne⟩
  exact hne (lawfulDyn_eq_build hy)
#print axioms interlock_violating_witness_destroys

/-- REFUTED (repeated ideals defeat the template bound):
two tasks with the same ideal are both covered by one stored
template.  Pairwise-distinct ideals — proven for the mosaic
family in §2/§3 — are load-bearing in §4. -/
theorem repeated_ideals_template_bound_fails :
    buildDyn 0 0 [0] ∈ [buildDyn 0 0 [0]] ∧
    buildDyn 0 0 [0] ∈ [buildDyn 0 0 [0]] ∧
    ([buildDyn 0 0 [0], buildDyn 0 0 [0]] :
      List (List Nat)).length = 2 := by
  decide
#print axioms repeated_ideals_template_bound_fails

/-- REFUTED (witness alone does not identify the regime):
regime `0` with choice `1` and regime `1` with choice `0`
produce the same witness `[0, 1]`.  Distinctness in §2/§3
is at fixed regime and anchor; across regimes, witnesses
can coincide, so a witness-only count across regimes would
overcount. -/
theorem witness_alone_does_not_identify_regime :
    buildDyn 0 0 [1] = buildDyn 1 0 [0] ∧
    ([1] : List Nat) ≠ [0] := by
  decide
#print axioms witness_alone_does_not_identify_regime

/-- REFUTED (explosion is not hardness): the generator
itself is a schema solver for the entire `A^k` family —
one fixed algorithm, no table, solves every task.  The
counting lower bound defeats stored templates and tables,
not algorithms; it does not prove any solver, human or
model, finds these tasks hard. -/
theorem explosion_not_hardness_schema_solves_all (x k A : Nat) :
    (mosaicWitnesses x k A).length = A ^ k ∧
    ∃ solver : List Nat → List Nat,
      ∀ ds ∈ allChoices k A,
        LawfulDyn 0 x ds (solver ds) ∧
        solver ds = buildDyn 0 x ds :=
  ⟨(mosaicWitnesses_distinct x k A).2,
    buildDyn 0 x,
    fun ds _ => ⟨buildDyn_valid 0 x ds, rfl⟩⟩
#print axioms explosion_not_hardness_schema_solves_all

/-- REFUTED (explosion + uniqueness entail nothing further):
it is false that every predicate follows from the explosion
and uniqueness facts.  In particular they do not entail
general intelligence; that identification needs the
empirical premise hH (Identification.lean), untouched here. -/
theorem explosion_unique_not_general_intelligence (x : Nat) :
    ¬ ∀ P : Prop,
      ((∀ k, 2 ^ k ≤ (mosaicWitnesses x k 2).length) ∧
       ∀ ds, ExactlyOne (fun ys => LawfulDyn 0 x ds ys)) → P := by
  intro hall
  exact hall False
    ⟨fun k => by
       rw [(mosaicWitnesses_distinct x k 2).2]
       exact Nat.le_refl _, 
     fun ds => exists_unique_lawfulDyn 0 x ds⟩
#print axioms explosion_unique_not_general_intelligence

/-- LIMIT (exponential family, linear description): every
witness in the depth-`k` family has only `k + 1` cells,
while the family has `A^k` members.  Counting bounds the
table a memorizer needs; it says nothing by itself about
the difficulty of any single task, whose description is
linear in `k`. -/
theorem exponential_family_linear_witness (x k A : Nat) :
    (mosaicWitnesses x k A).length = A ^ k ∧
    ∀ ds ∈ allChoices k A, (buildDyn 0 x ds).length = k + 1 := by
  refine ⟨(mosaicWitnesses_distinct x k A).2, ?_⟩
  intro ds hds
  rw [buildDyn_length, (mem_allChoices_iff.mp hds).1]
#print axioms exponential_family_linear_witness

/-! ## §6. Composed master: grid explosion, immediate
uniqueness and the template bound in one statement. -/

/-- COMPOSED MASTER: an `r × c` mosaic with `A ≥ 2` options
per cell has `A^(r*c)` pairwise-distinct witnesses (at least
`2^(r*c)`), every task in the family has exactly one lawful
solution (its generated witness, immediately, by forced
reconstruction), and any stored list smaller than `A^(r*c)`
provably misses a task.  All premises are the displayed
`2 ≤ A`; everything else is derived.  What this does not
say is §5: a schema solver still solves the whole family,
and nothing here identifies general intelligence. -/
theorem mosaic_explosion_master (x r c A : Nat) (hA : 2 ≤ A) :
    (mosaicWitnesses x (r * c) A).Nodup ∧
    (mosaicWitnesses x (r * c) A).length = A ^ (r * c) ∧
    2 ^ (r * c) ≤ (mosaicWitnesses x (r * c) A).length ∧
    (∀ ds ∈ allChoices (r * c) A,
      ExactlyOne (fun ys => LawfulDyn 0 x ds ys)) ∧
    ∀ seen : List (List Nat), seen.length < A ^ (r * c) →
      ∃ ds ∈ allChoices (r * c) A, buildDyn 0 x ds ∉ seen := by
  obtain ⟨hnd, hlen, hge⟩ := grid_mosaic_explosion x r c A hA
  exact ⟨hnd, hlen, hge, mosaic_family_unique x (r * c) A,
    fun seen hlt => templates_miss_some x (r * c) A seen hlt⟩
#print axioms mosaic_explosion_master

/-! ## §7. Astronomical concrete lower bounds.

"Astronomical" here is a purely mathematical scale statement:
explicit powers of ten, proved from `10^3 < 2^10` by strict
monotonicity of powers.  No physical constant (atoms, seconds,
hardware) is assumed or claimed; any comparison with a physical
quantity would be an empirical premise outside this file. -/

/-- PROVEN (the seed inequality): `10^3 < 2^10`, i.e.
`1000 < 1024`.  Every astronomical bound below is this one
inequality raised to a power. -/
theorem ten_pow_three_lt_two_pow_ten : 10 ^ 3 < 2 ^ 10 := by
  decide
#print axioms ten_pow_three_lt_two_pow_ten

/-- PROVEN: for every positive block count `m`,
`10^(3*m) < 2^(10*m)`.  Ten binary cells buy more than three
decimal digits, and blocks multiply. -/
theorem ten_pow_lt_two_pow_blocks (m : Nat) (hm : 0 < m) :
    10 ^ (3 * m) < 2 ^ (10 * m) := by
  have h1 : (10 : Nat) ^ (3 * m) = (10 ^ 3) ^ m := by
    rw [Nat.pow_mul]
  have h2 : (2 : Nat) ^ (10 * m) = (2 ^ 10) ^ m := by
    rw [Nat.pow_mul]
  rw [h1, h2]
  exact Nat.pow_lt_pow_left ten_pow_three_lt_two_pow_ten
    (by omega)
#print axioms ten_pow_lt_two_pow_blocks

/-- PROVEN (astronomical, 100×100 binary mosaic): the family
has more than `10^3000` pairwise-distinct uniquely-solved
tasks.  Exact count `2^(100*100)`; the decimal bound is a
lower bound, not the count. -/
theorem astronomical_100x100 (x : Nat) :
    10 ^ 3000 < (mosaicWitnesses x (100 * 100) 2).length ∧
    (mosaicWitnesses x (100 * 100) 2).Nodup ∧
    ∀ ds ∈ allChoices (100 * 100) 2,
      ExactlyOne (fun ys => LawfulDyn 0 x ds ys) := by
  obtain ⟨hnd, hlen⟩ := mosaicWitnesses_distinct x (100 * 100) 2
  refine ⟨?_, hnd, mosaic_family_unique x (100 * 100) 2⟩
  rw [hlen]
  have h := ten_pow_lt_two_pow_blocks 1000 (by omega)
  have e1 : 3000 = 3 * 1000 := rfl
  have e2 : 100 * 100 = 10 * 1000 := rfl
  rw [e1, e2]
  exact h
#print axioms astronomical_100x100

/-- PROVEN (astronomical, 1000×1000 binary mosaic): more than
`10^300000` distinct uniquely-solved tasks. -/
theorem astronomical_1000x1000 (x : Nat) :
    10 ^ 300000 < (mosaicWitnesses x (1000 * 1000) 2).length := by
  rw [(mosaicWitnesses_distinct x (1000 * 1000) 2).2]
  have h := ten_pow_lt_two_pow_blocks 100000 (by omega)
  have e1 : 300000 = 3 * 100000 := rfl
  have e2 : 1000 * 1000 = 10 * 100000 := rfl
  rw [e1, e2]
  exact h
#print axioms astronomical_1000x1000

/-- PROVEN (astronomical, interwoven axes): three binary axes
(symbol × colour × letter) on a 100×100 mosaic give more than
`10^9000` distinct witnesses — interweaving triples the
exponent, hence triples the decimal digit count bound. -/
theorem astronomical_interwoven_100x100 (x : Nat) :
    10 ^ 9000
      < (mosaicWitnesses x (100 * 100) (2 * 2 * 2)).length := by
  obtain ⟨-, hge⟩ := interwoven_axes_explosion x 100 100 2 2 2
    (by omega) (by omega) (by omega)
  have h := ten_pow_lt_two_pow_blocks 3000 (by omega)
  have e1 : 9000 = 3 * 3000 := rfl
  have e2 : 3 * (100 * 100) = 10 * 3000 := rfl
  rw [e2] at hge
  rw [e1]
  omega
#print axioms astronomical_interwoven_100x100

/-- PROVEN (astronomical layers): `L` binary layers over a
100×100 mosaic give at least `2^(L*10000)` tasks; already
`L = 10` layers exceed `10^30000`.  Layers multiply the
exponent (§2), so they multiply the digit bound. -/
theorem astronomical_layers (x : Nat) :
    10 ^ 30000
      < (mosaicWitnesses x (100 * 100) (2 ^ 10)).length := by
  rw [(mosaicWitnesses_distinct x (100 * 100) (2 ^ 10)).2,
    layers_multiply_exponent]
  have h := ten_pow_lt_two_pow_blocks 10000 (by omega)
  have e1 : 30000 = 3 * 10000 := rfl
  have e2 : 10 * (100 * 100) = 10 * 10000 := rfl
  rw [e1, e2]
  exact h
#print axioms astronomical_layers

/-- PROVEN (unbounded astronomical scale): for every decimal
digit bound `D` there is a square mosaic whose family exceeds
`10^D`.  No fixed power of ten caps the family as size grows;
explicit witness side `10 * (D + 1)`. -/
theorem exceeds_any_power_of_ten (x D : Nat) :
    ∃ n, 10 ^ D < (mosaicWitnesses x (n * n) 2).length := by
  refine ⟨10 * (D + 1), ?_⟩
  rw [(mosaicWitnesses_distinct x ((10 * (D + 1)) * (10 * (D + 1))) 2).2]
  have hblocks := ten_pow_lt_two_pow_blocks
    (10 * (D + 1) * (D + 1))
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hD : (10 : Nat) ^ D ≤ 10 ^ (3 * (10 * (D + 1) * (D + 1))) :=
    Nat.pow_le_pow_right (by omega) (by
      have h1 : D ≤ D + 1 := by omega
      have h2 : D + 1 ≤ 3 * (10 * (D + 1) * (D + 1)) := by
        have hpos : 0 < D + 1 := by omega
        calc D + 1 = 1 * (D + 1) := by omega
          _ ≤ 3 * (10 * (D + 1) * (D + 1)) := by
              apply Nat.mul_le_mul (by omega)
              calc D + 1 = 1 * (D + 1) := by omega
                _ ≤ (10 * (D + 1)) * (D + 1) :=
                    Nat.mul_le_mul_right _ (by omega)
      omega)
  have hexp : 10 * (10 * (D + 1) * (D + 1))
      = (10 * (D + 1)) * (10 * (D + 1)) := by
    ac_rfl
  rw [← hexp]
  omega
#print axioms exceeds_any_power_of_ten

/-! ## §8. Flexible rules: per-cell and per-position branching.

Two flexibilities, both exact.  (a) Static flexibility: cell
`i` may have its own option count `A_i` (one cell binary,
the next 26 letters, the next forced) — the family size is
the product of the counts.  (b) Dynamic flexibility: the
branching lower bound may vary with position/history length
`f t` — the family is at least the product of the bounds
along the path, however the options themselves depend on the
full history. -/

/-- All choice lists with per-cell option counts `As`. -/
def flexChoices : List Nat → List (List Nat)
  | [] => [[]]
  | A :: As =>
      (List.range A).flatMap
        (fun d => (flexChoices As).map (d :: ·))

/-- Validity against per-cell counts, stated independently of
the enumeration. -/
def FlexValid : List Nat → List Nat → Prop
  | [], [] => True
  | A :: As, d :: ds => d < A ∧ FlexValid As ds
  | _, _ => False

/-- PROVEN (flexible enumeration is exact): enumerated iff
valid against the per-cell counts. -/
theorem mem_flexChoices_iff {As ds : List Nat} :
    ds ∈ flexChoices As ↔ FlexValid As ds := by
  induction As generalizing ds with
  | nil =>
      cases ds with
      | nil => simp [flexChoices, FlexValid]
      | cons d ds => simp [flexChoices, FlexValid]
  | cons A As ih =>
      cases ds with
      | nil => simp [flexChoices, FlexValid]
      | cons d ds =>
          constructor
          · intro h
            obtain ⟨e, he, hds⟩ := List.mem_flatMap.mp h
            obtain ⟨ds', hds', hEq⟩ := List.mem_map.mp hds
            simp only [List.cons.injEq] at hEq
            obtain ⟨rfl, rfl⟩ := hEq
            exact ⟨List.mem_range.mp he, ih.mp hds'⟩
          · rintro ⟨hd, hvalid⟩
            exact List.mem_flatMap.mpr
              ⟨d, List.mem_range.mpr hd,
                List.mem_map.mpr ⟨ds, ih.mpr hvalid, rfl⟩⟩
#print axioms mem_flexChoices_iff

/-- PROVEN (flexible exact count): per-cell counts multiply —
the family has exactly `As.prod` members. -/
theorem flexChoices_length (As : List Nat) :
    (flexChoices As).length = As.prod := by
  induction As with
  | nil => simp [flexChoices]
  | cons A As ih =>
      simp only [flexChoices, List.length_flatMap, List.prod_cons]
      rw [show ((List.range A).map
            (fun d => ((flexChoices As).map (d :: ·)).length))
          = (List.range A).map (fun _ => As.prod) from
        List.map_congr_left (fun d _ => by simp [ih])]
      rw [sum_const_range]
#print axioms flexChoices_length

/-- PROVEN: flexible choice lists are pairwise distinct. -/
theorem flexChoices_nodup (As : List Nat) :
    (flexChoices As).Nodup := by
  induction As with
  | nil => simp [flexChoices]
  | cons A As ih =>
      simp only [flexChoices]
      refine nodup_flatMap_disjoint List.nodup_range
        (fun d _ => nodup_map_inj_on ih
          (fun u _ v _ h => by simpa using h)) ?_
      intro d _ e _ hde x hx hxe
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hxe
      exact hde ((List.cons.injEq e v d u).mp hv).1.symm
#print axioms flexChoices_nodup

/-- PROVEN (flexible master, static): `As.prod` pairwise
distinct witnesses, each task exactly one lawful solution,
whatever the per-cell counts are. -/
theorem flexible_mosaic_master (x : Nat) (As : List Nat) :
    ((flexChoices As).map (buildDyn 0 x)).Nodup ∧
    ((flexChoices As).map (buildDyn 0 x)).length = As.prod ∧
    ∀ ds ∈ flexChoices As,
      FlexValid As ds ∧
      ExactlyOne (fun ys => LawfulDyn 0 x ds ys) := by
  refine ⟨nodup_map_inj_on (flexChoices_nodup As)
      (fun u _ v _ h => buildDyn_injective_choices h),
    by simp [flexChoices_length], ?_⟩
  intro ds hds
  exact ⟨mem_flexChoices_iff.mp hds,
    exists_unique_lawfulDyn 0 x ds⟩
#print axioms flexible_mosaic_master

/-- PROVEN (flexible lower bound): if every cell offers at
least `A` options, the product is at least `A^(#cells)` —
flexibility above the floor only enlarges the family. -/
theorem prod_ge_pow_of_all_ge (As : List Nat) (A : Nat)
    (h : ∀ a ∈ As, A ≤ a) : A ^ As.length ≤ As.prod := by
  induction As with
  | nil => simp
  | cons a As ih =>
      have ha : A ≤ a := h a (by simp)
      have hrest := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp only [List.length_cons, List.prod_cons, Nat.pow_succ']
      exact Nat.mul_le_mul ha hrest
#print axioms prod_ge_pow_of_all_ge

/-- PROVEN: cells each offering at least two options give at
least `2^(#cells)` tasks, however uneven the counts are. -/
theorem flexible_at_least_doubling (As : List Nat)
    (h : ∀ a ∈ As, 2 ≤ a) : 2 ^ As.length ≤ As.prod :=
  prod_ge_pow_of_all_ge As 2 h
#print axioms flexible_at_least_doubling

/-- PROVEN (phases multiply): splitting the flexible spec
into two phases multiplies the counts; it does not add. -/
theorem flexible_phases_multiply (As Bs : List Nat) :
    (flexChoices (As ++ Bs)).length
      = (flexChoices As).length * (flexChoices Bs).length := by
  rw [flexChoices_length, flexChoices_length, flexChoices_length,
    List.prod_append]
#print axioms flexible_phases_multiply

/-- The product of per-position branching bounds `f t`,
`f (t+1)`, … over `k` positions starting at position `t`. -/
def branchProduct (f : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => f t * branchProduct f (t + 1) k

/-- PROVEN: constant branching bound `A` recovers `A^k` —
the flexible bound specialises to the static bound of §3. -/
theorem branchProduct_const (A t k : Nat) :
    branchProduct (fun _ => A) t k = A ^ k := by
  induction k generalizing t with
  | zero => simp [branchProduct]
  | succ k ih => simp [branchProduct, ih, Nat.pow_succ']
#print axioms branchProduct_const

/-- PROVEN (dynamic flexible explosion): if at every history
the option count is at least `f (history length)` — the bound
may grow, shrink, or switch regime by position, and the
options may depend on the whole history — then depth `k`
has at least `branchProduct f (history length) k` valid
paths.  Flexibility of the rule cannot shrink the family
below the product of its own per-position floors. -/
theorem dynPaths_length_ge_branchProduct
    {opts : List Nat → List Nat} {f : Nat → Nat}
    (hf : ∀ h, f h.length ≤ (opts h).length)
    (k : Nat) (h : List Nat) :
    branchProduct f h.length k ≤ (dynPaths opts k h).length := by
  induction k generalizing h with
  | zero => simp [branchProduct, dynPaths]
  | succ k ih =>
      have hlen : (dynPaths opts (k + 1) h).length
          = ((opts h).map
              (fun d => (dynPaths opts k (h ++ [d])).length)).sum := by
        simp only [dynPaths, List.length_flatMap, List.length_map]
      have hsum := sum_ge_length_mul
        ((opts h).map
          (fun d => (dynPaths opts k (h ++ [d])).length))
        (branchProduct f (h.length + 1) k)
        (by
          intro y hy
          obtain ⟨d, -, rfl⟩ := List.mem_map.mp hy
          have hlen' : (h ++ [d]).length = h.length + 1 := by simp
          rw [← hlen']
          exact ih (h ++ [d]))
      simp only [List.length_map] at hsum
      have hmul : f h.length * branchProduct f (h.length + 1) k
          ≤ (opts h).length * branchProduct f (h.length + 1) k :=
        Nat.mul_le_mul (hf h) (Nat.le_refl _)
      rw [hlen]
      simp only [branchProduct]
      omega
#print axioms dynPaths_length_ge_branchProduct

/-- PROVEN: per-position floors of at least two give at
least `2^k`, however the floors vary above two. -/
theorem branchProduct_ge_two_pow {f : Nat → Nat}
    (hf : ∀ t, 2 ≤ f t) (t k : Nat) :
    2 ^ k ≤ branchProduct f t k := by
  induction k generalizing t with
  | zero => simp [branchProduct]
  | succ k ih =>
      simp only [branchProduct, Nat.pow_succ']
      exact Nat.mul_le_mul (hf t) (ih (t + 1))
#print axioms branchProduct_ge_two_pow

/-- PROVEN (growing branching): floors `f t = t + 2` (each
position offers strictly more options than the last) give at
least `2^k` paths, and the first three floors already
multiply to `2 * 3 * 4 = 24 > 2^3`.  Growth compounds. -/
theorem growing_branching_compounds :
    branchProduct (fun t => t + 2) 0 3 = 24 ∧
    ∀ k, 2 ^ k ≤ branchProduct (fun t => t + 2) 0 k :=
  ⟨by decide,
    fun k => branchProduct_ge_two_pow (fun t => by omega) 0 k⟩
#print axioms growing_branching_compounds

/-- REFUTED (flexibility alone is not explosion): if every
cell is forced (one option), the flexible family has exactly
one member however many cells there are.  The floors, not
the flexibility, explode. -/
theorem flexible_all_forced_no_explosion (k : Nat) :
    (flexChoices (List.replicate k 1)).length = 1 := by
  induction k with
  | zero => simp [flexChoices]
  | succ k ih =>
      simp only [List.replicate_succ, flexChoices,
        List.length_flatMap]
      rw [show ((List.range 1).map
            (fun d => ((flexChoices (List.replicate k 1)).map
              (d :: ·)).length))
          = (List.range 1).map (fun _ => 1) from
        List.map_congr_left (fun d _ => by simp [ih])]
      simp
#print axioms flexible_all_forced_no_explosion

/-- REFUTED (one impossible cell collapses flexibility): a
single cell with zero options makes the whole flexible
family empty, whatever the other cells offer. -/
theorem flexible_zero_cell_collapses (As Bs : List Nat) :
    (flexChoices (As ++ 0 :: Bs)).length = 0 := by
  rw [flexChoices_length, List.prod_append]
  simp [List.prod_cons]
#print axioms flexible_zero_cell_collapses

/-- REFUTED (a zero floor proves nothing): with floor
`f t = 0` the branch product is `0` at positive depth, so
the dynamic flexible bound is vacuous without positive
floors — the floor premise is load-bearing. -/
theorem branchProduct_zero_floor (t k : Nat) :
    branchProduct (fun _ => 0) t (k + 1) = 0 := by
  simp [branchProduct]
#print axioms branchProduct_zero_floor

/-! ## §9. Resource impossibility under explicit bounds.

Every impossibility below names its accounting premise in
the statement: a stored list, a budget, a per-template unit
cost with `unit * stored ≤ budget`, an injective encoding
into fixed-length strings, or a checked/guessed list with
`checked.length ≤ time` (one candidate per time unit).
Nothing here bounds an unrestricted solver; §10 separates
that cost, and the refutations show each premise is
load-bearing. -/

/-- PROVEN: covering the whole family requires at least
`A^k` stored templates.  This is the counting core every
resource bound below spends. -/
theorem covering_requires_templates (x k A : Nat)
    (seen : List (List Nat))
    (hcover : ∀ ds ∈ allChoices k A, buildDyn 0 x ds ∈ seen) :
    A ^ k ≤ seen.length := by
  have hsub : ∀ y ∈ mosaicWitnesses x k A, y ∈ seen := by
    intro y hy
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
    exact hcover ds hds
  have hle := List.Nodup.length_le_of_subset
    (mosaicWitnesses_distinct x k A).1 hsub
  rw [(mosaicWitnesses_distinct x k A).2] at hle
  exact hle
#print axioms covering_requires_templates

/-- PROVEN (budget impossibility): a table whose size is at
most budget `B`, with `B < A^k`, provably misses a task.
The budget premise and the strict inequality are the whole
hypothesis; no property of the table's contents is assumed. -/
theorem budget_table_misses (x k A B : Nat)
    (seen : List (List Nat))
    (hbudget : seen.length ≤ B) (hB : B < A ^ k) :
    ∃ ds ∈ allChoices k A, buildDyn 0 x ds ∉ seen :=
  templates_miss_some x k A seen (by omega)
#print axioms budget_table_misses

/-- PROVEN (astronomical budget impossibility): even a
budget of `10^3000` stored templates misses a task in the
100×100 binary family.  The bound is on stored templates,
not on computation. -/
theorem astronomical_budget_misses_100x100 (x : Nat)
    (seen : List (List Nat)) (hbudget : seen.length ≤ 10 ^ 3000) :
    ∃ ds ∈ allChoices (100 * 100) 2, buildDyn 0 x ds ∉ seen := by
  obtain ⟨hgt, -, -⟩ := astronomical_100x100 x
  rw [(mosaicWitnesses_distinct x (100 * 100) 2).2] at hgt
  exact budget_table_misses x (100 * 100) 2 (10 ^ 3000) seen
    hbudget hgt
#print axioms astronomical_budget_misses_100x100

/-- PROVEN (storage accounting): if each stored template
costs `unit` storage units and total storage is at most
`budget` (premise: `unit * seen.length ≤ budget`), then
covering the family forces `unit * A^k ≤ budget`.  Below
that budget, covering is impossible under this accounting. -/
theorem storage_accounting_bound (x k A unit budget : Nat)
    (seen : List (List Nat))
    (hcover : ∀ ds ∈ allChoices k A, buildDyn 0 x ds ∈ seen)
    (hacct : unit * seen.length ≤ budget) :
    unit * A ^ k ≤ budget :=
  Nat.le_trans (Nat.mul_le_mul_left unit
    (covering_requires_templates x k A seen hcover)) hacct
#print axioms storage_accounting_bound

/-- PROVEN (storage impossibility, contrapositive form):
under the same accounting premise, `budget < unit * A^k`
implies the stored list does not cover the family. -/
theorem storage_budget_impossible (x k A unit budget : Nat)
    (seen : List (List Nat))
    (hacct : unit * seen.length ≤ budget)
    (hB : budget < unit * A ^ k) :
    ¬ ∀ ds ∈ allChoices k A, buildDyn 0 x ds ∈ seen :=
  fun hcover => by
    have h := storage_accounting_bound x k A unit budget seen
      hcover hacct
    omega
#print axioms storage_budget_impossible

/-- PROVEN (encoding bound): an encoding of the witnesses
that is injective on the family and lands in fixed-length
strings (`b` positions, alphabet size `S`) forces
`A^k ≤ S^b`.  Distinct tasks need distinct codes; there are
only `S^b` codes.  Injectivity on the family is a premise. -/
theorem encoding_length_bound (x k A b S : Nat)
    (encode : List Nat → List Nat)
    (hvalid : ∀ ds ∈ allChoices k A,
      encode (buildDyn 0 x ds) ∈ allChoices b S)
    (hinj : ∀ ds ∈ allChoices k A, ∀ es ∈ allChoices k A,
      encode (buildDyn 0 x ds) = encode (buildDyn 0 x es) →
      ds = es) :
    A ^ k ≤ S ^ b := by
  have hnd : ((allChoices k A).map
      (fun ds => encode (buildDyn 0 x ds))).Nodup :=
    nodup_map_inj_on (allChoices_nodup k A)
      (fun u hu v hv h => hinj u hu v hv h)
  have hsub : ∀ y ∈ (allChoices k A).map
        (fun ds => encode (buildDyn 0 x ds)),
      y ∈ allChoices b S := by
    intro y hy
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
    exact hvalid ds hds
  have hle := List.Nodup.length_le_of_subset hnd hsub
  simp only [List.length_map, allChoices_length] at hle
  exact hle
#print axioms encoding_length_bound

/-- PROVEN: binary codes for the binary family need at
least as many positions as cells: `2^k ≤ 2^b` forces
`k ≤ b`. -/
theorem binary_encoding_needs_cells {k b : Nat}
    (h : 2 ^ k ≤ 2 ^ b) : k ≤ b := by
  by_cases hle : k ≤ b
  · exact hle
  · exfalso
    have hlt : b < k := by omega
    have hlt' : (2 : Nat) ^ b < 2 ^ k :=
      Nat.pow_lt_pow_right (by omega) hlt
    omega
#print axioms binary_encoding_needs_cells

/-- PROVEN (astronomical encoding bound): injectively
encoding the 100×100 binary family's witnesses in binary
strings needs strings of length at least `100 * 100`.  This
bounds code length per witness, not solver effort. -/
theorem astronomical_encoding_100x100 (x b : Nat)
    (encode : List Nat → List Nat)
    (hvalid : ∀ ds ∈ allChoices (100 * 100) 2,
      encode (buildDyn 0 x ds) ∈ allChoices b 2)
    (hinj : ∀ ds ∈ allChoices (100 * 100) 2,
      ∀ es ∈ allChoices (100 * 100) 2,
      encode (buildDyn 0 x ds) = encode (buildDyn 0 x es) →
      ds = es) :
    100 * 100 ≤ b :=
  binary_encoding_needs_cells
    (encoding_length_bound x (100 * 100) 2 b 2 encode hvalid hinj)
#print axioms astronomical_encoding_100x100

/-- PROVEN (flexible resource impossibility): fewer stored
templates than the flexible product `As.prod` miss a
flexible task, for any per-cell counts. -/
theorem flexible_budget_misses (x : Nat) (As : List Nat)
    (seen : List (List Nat)) (hlt : seen.length < As.prod) :
    ∃ ds ∈ flexChoices As, buildDyn 0 x ds ∉ seen := by
  by_cases hex : ∃ ds ∈ flexChoices As, buildDyn 0 x ds ∉ seen
  · exact hex
  · exfalso
    obtain ⟨hnd, hlen, -⟩ := flexible_mosaic_master x As
    have hsub : ∀ y ∈ (flexChoices As).map (buildDyn 0 x),
        y ∈ seen := by
      intro y hy
      obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
      by_cases hy' : buildDyn 0 x ds ∈ seen
      · exact hy'
      · exact absurd ⟨ds, hds, hy'⟩ hex
    have hle := List.Nodup.length_le_of_subset hnd hsub
    rw [hlen] at hle
    omega
#print axioms flexible_budget_misses

/-- PROVEN (dynamic flexible resource impossibility): with
per-position floors `f` and duplicate-free option lists,
fewer stored templates than `branchProduct f h.length k`
miss a dynamically generated task. -/
theorem dynamic_flexible_budget_misses
    {opts : List Nat → List Nat} {f : Nat → Nat}
    (hnd : ∀ h, (opts h).Nodup)
    (hf : ∀ h, f h.length ≤ (opts h).length)
    (x k : Nat) (h : List Nat)
    (seen : List (List Nat))
    (hlt : seen.length < branchProduct f h.length k) :
    ∃ ds ∈ dynPaths opts k h, buildDyn 0 x ds ∉ seen := by
  by_cases hex : ∃ ds ∈ dynPaths opts k h,
      buildDyn 0 x ds ∉ seen
  · exact hex
  · exfalso
    have hndw : ((dynPaths opts k h).map (buildDyn 0 x)).Nodup :=
      nodup_map_inj_on (dynPaths_nodup hnd k h)
        (fun u _ v _ hEq => buildDyn_injective_choices hEq)
    have hsub : ∀ y ∈ (dynPaths opts k h).map (buildDyn 0 x),
        y ∈ seen := by
      intro y hy
      obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
      by_cases hy' : buildDyn 0 x ds ∈ seen
      · exact hy'
      · exact absurd ⟨ds, hds, hy'⟩ hex
    have hle := List.Nodup.length_le_of_subset hndw hsub
    simp only [List.length_map] at hle
    have hge := dynPaths_length_ge_branchProduct hf k h
    omega
#print axioms dynamic_flexible_budget_misses

/-- REFUTED (the budget bound is tight): a budget of exactly
`A^k` templates does cover the family — store the witnesses
themselves.  Impossibility is strictly below `A^k`, not at
or above it. -/
theorem budget_bound_tight (x k A : Nat) :
    ∃ seen : List (List Nat), seen.length = A ^ k ∧
      ∀ ds ∈ allChoices k A, buildDyn 0 x ds ∈ seen :=
  ⟨mosaicWitnesses x k A, (mosaicWitnesses_distinct x k A).2,
    fun ds hds => List.mem_map.mpr ⟨ds, hds, rfl⟩⟩
#print axioms budget_bound_tight

/-- REFUTED (zero unit cost voids storage impossibility):
with `unit = 0` the accounting premise `0 * seen.length ≤ 0`
holds for a covering table at budget `0`.  A positive unit
cost is load-bearing in the storage bound. -/
theorem zero_unit_cost_no_impossibility (x k A : Nat) :
    ∃ seen : List (List Nat),
      (∀ ds ∈ allChoices k A, buildDyn 0 x ds ∈ seen) ∧
      0 * seen.length ≤ 0 := by
  obtain ⟨seen, -, hcover⟩ := budget_bound_tight x k A
  exact ⟨seen, hcover, by simp⟩
#print axioms zero_unit_cost_no_impossibility

/-- REFUTED (non-injective encoding voids the code bound):
the constant encoding into length-`0` strings is valid for
the depth-`1` binary family, yet `2^1 ≤ 2^0` is false.
Injectivity on the family is load-bearing. -/
theorem noninjective_encoding_no_bound (x : Nat) :
    (∀ ds ∈ allChoices 1 2,
      (fun _ => ([] : List Nat)) (buildDyn 0 x ds)
        ∈ allChoices 0 2) ∧
    ¬ (2 : Nat) ^ 1 ≤ 2 ^ 0 := by
  refine ⟨fun ds _ => by simp [allChoices], by decide⟩
#print axioms noninjective_encoding_no_bound

/-! ## §10. Thinking-cost separation.

Three different costs, kept apart.  (i) Schema cost: the
generator solves every task with one step per choice —
linear in `k`, while the family is `A^k`.  (ii) Enumeration
cost: a strategy restricted to checking/guessing candidates
from a list, one candidate per time unit (premise:
`checked.length ≤ time`), needs time at least `A^k` to cover
the family.  (iii) Output cost: any correct solver must emit
`k + 1` cells, so a cost model charging per emitted cell
charges at least `k + 1` — linear, not exponential.  The
separation is between strategy classes under their stated
accounting, in different units; it is not a hardness theorem
for unrestricted solvers, and the refutations say so. -/

/-- Schema thinking cost: one step per interlocking choice. -/
def schemaCost (ds : List Nat) : Nat := ds.length

/-- PROVEN (schema cost is linear, family exponential): one
fixed solver solves every task in the `A^k` family, with
thinking cost exactly `k` steps and output exactly `k + 1`
cells per task. -/
theorem schema_cost_linear_family_exponential (x k A : Nat) :
    (mosaicWitnesses x k A).length = A ^ k ∧
    ∃ solver : List Nat → List Nat,
      ∀ ds ∈ allChoices k A,
        LawfulDyn 0 x ds (solver ds) ∧
        schemaCost ds = k ∧
        (solver ds).length = k + 1 :=
  ⟨(mosaicWitnesses_distinct x k A).2, buildDyn 0 x,
    fun ds hds => ⟨buildDyn_valid 0 x ds,
      by simp [schemaCost, (mem_allChoices_iff.mp hds).1],
      by rw [buildDyn_length, (mem_allChoices_iff.mp hds).1]⟩⟩
#print axioms schema_cost_linear_family_exponential

/-- PROVEN (output lower bound for ANY correct solver):
whatever the solver, a lawful answer has exactly `k + 1`
cells.  Under the explicit accounting premise that cost
charges at least one unit per emitted cell
(`(solver ds).length ≤ cost ds`), cost is at least `k + 1`.
Without that premise, no cost conclusion is drawn. -/
theorem any_solver_output_length (x k A : Nat)
    (solver : List Nat → List Nat) (cost : List Nat → Nat)
    (hcorrect : ∀ ds ∈ allChoices k A,
      LawfulDyn 0 x ds (solver ds))
    (hcharge : ∀ ds ∈ allChoices k A,
      (solver ds).length ≤ cost ds) :
    ∀ ds ∈ allChoices k A,
      (solver ds).length = k + 1 ∧ k + 1 ≤ cost ds := by
  intro ds hds
  have hlen : (solver ds).length = k + 1 := by
    rw [lawfulDyn_eq_build (hcorrect ds hds), buildDyn_length,
      (mem_allChoices_iff.mp hds).1]
  exact ⟨hlen, hlen ▸ hcharge ds hds⟩
#print axioms any_solver_output_length

/-- PROVEN (enumeration cost lower bound): a strategy that
covers the family by checking candidates from a list, at one
candidate per time unit (premise `checked.length ≤ time`),
needs `A^k ≤ time`.  The restriction to list-checking and
the one-per-unit accounting are both premises. -/
theorem enumeration_cost_lower_bound (x k A time : Nat)
    (checked : List (List Nat))
    (hcover : ∀ ds ∈ allChoices k A, buildDyn 0 x ds ∈ checked)
    (hacct : checked.length ≤ time) :
    A ^ k ≤ time :=
  Nat.le_trans (covering_requires_templates x k A checked hcover)
    hacct
#print axioms enumeration_cost_lower_bound

/-- PROVEN (guessing budget impossibility): guesses bounded
by `time < A^k` (one guess per time unit) miss a task. -/
theorem guessing_budget_misses (x k A time : Nat)
    (guesses : List (List Nat))
    (hacct : guesses.length ≤ time) (htime : time < A ^ k) :
    ∃ ds ∈ allChoices k A, buildDyn 0 x ds ∉ guesses :=
  budget_table_misses x k A time guesses hacct htime
#print axioms guessing_budget_misses

/-- PROVEN (thinking-cost separation, composed): the schema
solver solves the whole binary family at thinking cost `k`
per task, while any table/guess list of size at most `k`
misses a task, because `k < 2^k`.  Units differ and are
named: schema steps per task versus stored/guessed
candidates for the family.  This separates strategy classes;
it does not make any single task hard. -/
theorem thinking_cost_separation (x k : Nat) :
    (∃ solver : List Nat → List Nat,
      ∀ ds ∈ allChoices k 2,
        LawfulDyn 0 x ds (solver ds) ∧ schemaCost ds = k) ∧
    (∀ seen : List (List Nat), seen.length ≤ k →
      ∃ ds ∈ allChoices k 2, buildDyn 0 x ds ∉ seen) ∧
    k < 2 ^ k := by
  have hk : k < 2 ^ k := by
    have h := two_pow_ge_succ k
    omega
  obtain ⟨-, solver, hsolver⟩ :=
    schema_cost_linear_family_exponential x k 2
  refine ⟨⟨solver, fun ds hds =>
      ⟨(hsolver ds hds).1, (hsolver ds hds).2.1⟩⟩,
    fun seen hseen =>
      budget_table_misses x k 2 k seen hseen hk, hk⟩
#print axioms thinking_cost_separation

/-- PROVEN (astronomical separation): on the 100×100 binary
family the schema solver's per-task thinking cost is
`100 * 100` steps, while enumeration covering needs time at
least `2^(100*100) > 10^3000` under one-candidate-per-unit
accounting.  Linear thinking, astronomical enumeration —
for these two strategy classes, under these accountings. -/
theorem astronomical_thinking_separation (x : Nat) :
    (∃ solver : List Nat → List Nat,
      ∀ ds ∈ allChoices (100 * 100) 2,
        LawfulDyn 0 x ds (solver ds) ∧
        schemaCost ds = 100 * 100) ∧
    (∀ checked : List (List Nat) , ∀ time : Nat,
      (∀ ds ∈ allChoices (100 * 100) 2,
        buildDyn 0 x ds ∈ checked) →
      checked.length ≤ time →
      10 ^ 3000 < time) := by
  obtain ⟨-, solver, hsolver⟩ :=
    schema_cost_linear_family_exponential x (100 * 100) 2
  refine ⟨⟨solver, fun ds hds =>
      ⟨(hsolver ds hds).1, (hsolver ds hds).2.1⟩⟩, ?_⟩
  intro checked time hcover hacct
  have h1 := enumeration_cost_lower_bound x (100 * 100) 2 time
    checked hcover hacct
  have h2 := ten_pow_lt_two_pow_blocks 1000 (by omega)
  have e1 : 3000 = 3 * 1000 := rfl
  have e2 : 100 * 100 = 10 * 1000 := rfl
  rw [e2] at h1
  rw [e1]
  omega
#print axioms astronomical_thinking_separation

/-- REFUTED (no unconditional exponential thinking cost): a
cost model charging one abstract unit for the whole build
solves the entire family at cost `1` per task.  Exponential
thinking-cost claims need an accounting premise (per checked
candidate, per emitted cell); without one they are false. -/
theorem no_unconditional_thinking_cost (x k A : Nat) :
    ∃ solver : List Nat → List Nat, ∃ cost : List Nat → Nat,
      ∀ ds ∈ allChoices k A,
        LawfulDyn 0 x ds (solver ds) ∧ cost ds = 1 :=
  ⟨buildDyn 0 x, fun _ => 1,
    fun ds _ => ⟨buildDyn_valid 0 x ds, rfl⟩⟩
#print axioms no_unconditional_thinking_cost

/-- REFUTED (separation is not hardness, not intelligence):
the separation facts do not entail an arbitrary predicate;
in particular they do not entail general intelligence.
That identification still needs hH
(Identification.lean), untouched here. -/
theorem separation_not_hardness_or_intelligence (x k : Nat) :
    ¬ ∀ P : Prop,
      ((∃ solver : List Nat → List Nat,
        ∀ ds ∈ allChoices k 2,
          LawfulDyn 0 x ds (solver ds) ∧ schemaCost ds = k) ∧
       (∀ seen : List (List Nat), seen.length ≤ k →
         ∃ ds ∈ allChoices k 2, buildDyn 0 x ds ∉ seen)) → P := by
  intro hall
  obtain ⟨h1, h2, -⟩ := thinking_cost_separation x k
  exact hall False ⟨h1, h2⟩
#print axioms separation_not_hardness_or_intelligence

/-! ## §11. Composed resource master. -/

/-- COMPOSED MASTER (astronomical + flexible + resource +
thinking-cost): the 100×100 binary family has more than
`10^3000` pairwise-distinct witnesses, every task exactly one
lawful solution, any table of at most `10^3000` templates
misses a task, any injective binary encoding needs length at
least `100 * 100`, the schema solver solves every task at
thinking cost `100 * 100`, and enumeration covering needs
time above `10^3000` under one-candidate-per-unit accounting.
Every resource claim carries its accounting premise in its
own theorem above; §10's refutations bound what this does
not say (no unconditional hardness, no intelligence claim). -/
theorem mosaic_resource_master (x : Nat) :
    10 ^ 3000 < (mosaicWitnesses x (100 * 100) 2).length ∧
    (mosaicWitnesses x (100 * 100) 2).Nodup ∧
    (∀ ds ∈ allChoices (100 * 100) 2,
      ExactlyOne (fun ys => LawfulDyn 0 x ds ys)) ∧
    (∀ seen : List (List Nat), seen.length ≤ 10 ^ 3000 →
      ∃ ds ∈ allChoices (100 * 100) 2,
        buildDyn 0 x ds ∉ seen) ∧
    (∀ b : Nat, ∀ encode : List Nat → List Nat,
      (∀ ds ∈ allChoices (100 * 100) 2,
        encode (buildDyn 0 x ds) ∈ allChoices b 2) →
      (∀ ds ∈ allChoices (100 * 100) 2,
        ∀ es ∈ allChoices (100 * 100) 2,
        encode (buildDyn 0 x ds) = encode (buildDyn 0 x es) →
        ds = es) →
      100 * 100 ≤ b) ∧
    (∃ solver : List Nat → List Nat,
      ∀ ds ∈ allChoices (100 * 100) 2,
        LawfulDyn 0 x ds (solver ds) ∧
        schemaCost ds = 100 * 100) ∧
    (∀ checked : List (List Nat), ∀ time : Nat,
      (∀ ds ∈ allChoices (100 * 100) 2,
        buildDyn 0 x ds ∈ checked) →
      checked.length ≤ time →
      10 ^ 3000 < time) := by
  obtain ⟨hgt, hnd, huniq⟩ := astronomical_100x100 x
  obtain ⟨hschema, henum⟩ := astronomical_thinking_separation x
  exact ⟨hgt, hnd, huniq,
    fun seen hseen =>
      astronomical_budget_misses_100x100 x seen hseen,
    fun b encode hv hi =>
      astronomical_encoding_100x100 x b encode hv hi,
    hschema, henum⟩
#print axioms mosaic_resource_master

/-! ## §12. Bridges: flexible = static special case, exact
dynamic floors, and resource/thinking bounds in flexible
form.  These close the gaps between §2, §3, §8, §9 and §10
so no bound exists only in one formulation. -/

/-- PROVEN (flexible specialises to static): constant
per-cell counts are exactly the static choice family. -/
theorem flexChoices_replicate_eq_allChoices (k A : Nat) :
    flexChoices (List.replicate k A) = allChoices k A := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, flexChoices, allChoices, ih]
#print axioms flexChoices_replicate_eq_allChoices

/-- PROVEN: a flexible choice list has one entry per cell. -/
theorem mem_flexChoices_length {As ds : List Nat}
    (h : ds ∈ flexChoices As) : ds.length = As.length := by
  induction As generalizing ds with
  | nil =>
      simp only [flexChoices, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rw [h]
  | cons A As ih =>
      obtain ⟨d, -, hds⟩ := List.mem_flatMap.mp h
      obtain ⟨ds', hds', rfl⟩ := List.mem_map.mp hds
      simp [ih hds']
#print axioms mem_flexChoices_length

/-- PROVEN (branch product splits over phases): the product
over `k + l` positions is the product over the first `k`
times the product over the next `l`, starting where the
first phase ended.  Dynamic phases multiply. -/
theorem branchProduct_split (f : Nat → Nat) (t k l : Nat) :
    branchProduct f t (k + l)
      = branchProduct f t k * branchProduct f (t + k) l := by
  induction k generalizing t with
  | zero => simp [branchProduct]
  | succ k ih =>
      have h1 : k + 1 + l = (k + l) + 1 := by omega
      have h2 : t + (k + 1) = (t + 1) + k := by omega
      rw [h1]
      simp only [branchProduct]
      rw [ih (t + 1), h2]
      rw [Nat.mul_assoc]
#print axioms branchProduct_split

/-- PROVEN (floors monotone): raising every per-position
floor raises (or keeps) the branch product. -/
theorem branchProduct_mono {f g : Nat → Nat}
    (h : ∀ t, g t ≤ f t) (t k : Nat) :
    branchProduct g t k ≤ branchProduct f t k := by
  induction k generalizing t with
  | zero => simp [branchProduct]
  | succ k ih =>
      simp only [branchProduct]
      exact Nat.mul_le_mul (h t) (ih (t + 1))
#print axioms branchProduct_mono

/-- PROVEN (dynamic flexible bound is exact): if every
history offers exactly `f (history length)` options, depth
`k` has exactly `branchProduct f h.length k` paths.  The
lower bound of §8 is the true count at exact floors. -/
theorem dynPaths_length_eq_branchProduct
    {opts : List Nat → List Nat} {f : Nat → Nat}
    (hf : ∀ h, (opts h).length = f h.length)
    (k : Nat) (h : List Nat) :
    (dynPaths opts k h).length
      = branchProduct f h.length k := by
  induction k generalizing h with
  | zero => simp [dynPaths, branchProduct]
  | succ k ih =>
      have hlen : (dynPaths opts (k + 1) h).length
          = ((opts h).map
              (fun d => (dynPaths opts k (h ++ [d])).length)).sum := by
        simp only [dynPaths, List.length_flatMap, List.length_map]
      rw [hlen]
      have hmap : ((opts h).map
            (fun d => (dynPaths opts k (h ++ [d])).length))
          = (opts h).map
              (fun _ => branchProduct f (h.length + 1) k) :=
        List.map_congr_left (fun d _ => by
          rw [ih (h ++ [d])]
          have hlen' : (h ++ [d]).length = h.length + 1 := by simp
          rw [hlen'])
      rw [hmap]
      have hsum : ((opts h).map
            (fun _ => branchProduct f (h.length + 1) k)).sum
          = (opts h).length
            * branchProduct f (h.length + 1) k := by
        induction (opts h) with
        | nil => simp
        | cons a l ihl =>
            simp only [List.map_cons, List.sum_cons,
              List.length_cons, ihl]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hsum, hf h]
      simp only [branchProduct]
#print axioms dynPaths_length_eq_branchProduct

/-- PROVEN (flexible encoding bound): injective encoding of
the flexible family's witnesses into length-`b` strings
over an alphabet of size `S` forces `As.prod ≤ S^b`. -/
theorem flexible_encoding_bound (x b S : Nat) (As : List Nat)
    (encode : List Nat → List Nat)
    (hvalid : ∀ ds ∈ flexChoices As,
      encode (buildDyn 0 x ds) ∈ allChoices b S)
    (hinj : ∀ ds ∈ flexChoices As, ∀ es ∈ flexChoices As,
      encode (buildDyn 0 x ds) = encode (buildDyn 0 x es) →
      ds = es) :
    As.prod ≤ S ^ b := by
  have hnd : ((flexChoices As).map
      (fun ds => encode (buildDyn 0 x ds))).Nodup :=
    nodup_map_inj_on (flexChoices_nodup As)
      (fun u hu v hv h => hinj u hu v hv h)
  have hsub : ∀ y ∈ (flexChoices As).map
        (fun ds => encode (buildDyn 0 x ds)),
      y ∈ allChoices b S := by
    intro y hy
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hy
    exact hvalid ds hds
  have hle := List.Nodup.length_le_of_subset hnd hsub
  simp only [List.length_map, flexChoices_length,
    allChoices_length] at hle
  exact hle
#print axioms flexible_encoding_bound

/-- PROVEN (flexible storage accounting): covering the
flexible family under `unit * stored ≤ budget` forces
`unit * As.prod ≤ budget`. -/
theorem flexible_storage_bound (x unit budget : Nat)
    (As : List Nat) (seen : List (List Nat))
    (hcover : ∀ ds ∈ flexChoices As, buildDyn 0 x ds ∈ seen)
    (hacct : unit * seen.length ≤ budget) :
    unit * As.prod ≤ budget := by
  have hlen : As.prod ≤ seen.length := by
    by_cases hle : As.prod ≤ seen.length
    · exact hle
    · exfalso
      obtain ⟨ds, hds, hmiss⟩ :=
        flexible_budget_misses x As seen (by omega)
      exact hmiss (hcover ds hds)
  exact Nat.le_trans (Nat.mul_le_mul_left unit hlen) hacct
#print axioms flexible_storage_bound

/-- PROVEN (flexible enumeration cost): covering the
flexible family by checking a list at one candidate per
time unit needs `As.prod ≤ time`. -/
theorem flexible_enumeration_cost (x time : Nat)
    (As : List Nat) (checked : List (List Nat))
    (hcover : ∀ ds ∈ flexChoices As,
      buildDyn 0 x ds ∈ checked)
    (hacct : checked.length ≤ time) :
    As.prod ≤ time := by
  have h := flexible_storage_bound x 1 time As checked hcover
    (by simpa using hacct)
  simpa using h
#print axioms flexible_enumeration_cost

/-- PROVEN (flexible schema cost): one solver solves every
flexible task at thinking cost exactly `#cells` and output
exactly `#cells + 1`, over a family of size `As.prod`. -/
theorem flexible_schema_cost (x : Nat) (As : List Nat) :
    ((flexChoices As).map (buildDyn 0 x)).length = As.prod ∧
    ∃ solver : List Nat → List Nat,
      ∀ ds ∈ flexChoices As,
        LawfulDyn 0 x ds (solver ds) ∧
        schemaCost ds = As.length ∧
        (solver ds).length = As.length + 1 :=
  ⟨(flexible_mosaic_master x As).2.1, buildDyn 0 x,
    fun ds hds => ⟨buildDyn_valid 0 x ds,
      by simp [schemaCost, mem_flexChoices_length hds],
      by rw [buildDyn_length, mem_flexChoices_length hds]⟩⟩
#print axioms flexible_schema_cost

/-- PROVEN (dynamic schema cost): every dynamic path of
depth `k` is solved by the schema solver at thinking cost
exactly `k`, output exactly `k + 1`, however the options
depended on history. -/
theorem dynamic_schema_cost {opts : List Nat → List Nat}
    (x k : Nat) (h : List Nat) :
    ∀ ds ∈ dynPaths opts k h,
      LawfulDyn 0 x ds (buildDyn 0 x ds) ∧
      schemaCost ds = k ∧
      (buildDyn 0 x ds).length = k + 1 := by
  intro ds hds
  have hlen : ds.length = k := (mem_dynPaths_iff.mp hds).1
  exact ⟨buildDyn_valid 0 x ds,
    by simp [schemaCost, hlen],
    by rw [buildDyn_length, hlen]⟩
#print axioms dynamic_schema_cost

/-- PROVEN (flexible thinking-cost separation): if every
cell offers at least two options, the schema solver solves
the whole flexible family at cost `#cells` per task while
any table of at most `#cells` templates misses a task,
since `#cells < 2^(#cells) ≤ As.prod`. -/
theorem flexible_thinking_separation (x : Nat) (As : List Nat)
    (h : ∀ a ∈ As, 2 ≤ a) :
    (∃ solver : List Nat → List Nat,
      ∀ ds ∈ flexChoices As,
        LawfulDyn 0 x ds (solver ds) ∧
        schemaCost ds = As.length) ∧
    (∀ seen : List (List Nat), seen.length ≤ As.length →
      ∃ ds ∈ flexChoices As, buildDyn 0 x ds ∉ seen) := by
  obtain ⟨-, solver, hsolver⟩ := flexible_schema_cost x As
  refine ⟨⟨solver, fun ds hds =>
      ⟨(hsolver ds hds).1, (hsolver ds hds).2.1⟩⟩, ?_⟩
  intro seen hseen
  apply flexible_budget_misses x As seen
  have h1 : As.length < 2 ^ As.length := by
    have hh := two_pow_ge_succ As.length
    omega
  have h2 := flexible_at_least_doubling As h
  omega
#print axioms flexible_thinking_separation

/-- REFUTED (flexible separation needs branching): with a
single forced cell the family has one task, schema cost
`1`, and a table of size `1` covers it.  No separation
without floors of at least two. -/
theorem flexible_separation_needs_branching (x : Nat) :
    (flexChoices [1]).length = 1 ∧
    ∃ seen : List (List Nat), seen.length = 1 ∧
      ∀ ds ∈ flexChoices [1], buildDyn 0 x ds ∈ seen := by
  refine ⟨by decide, [buildDyn 0 x [0]], rfl, ?_⟩
  intro ds hds
  have hvalid := mem_flexChoices_iff.mp hds
  cases ds with
  | nil => simp [FlexValid] at hvalid
  | cons d ds =>
      obtain ⟨hd, hrest⟩ := hvalid
      cases ds with
      | nil =>
          have hd0 : d = 0 := by omega
          subst hd0
          simp
      | cons e ds => simp [FlexValid] at hrest
#print axioms flexible_separation_needs_branching

/-- PROVEN (astronomical storage impossibility): with unit
storage cost at least `1` and budget at most `10^3000`,
under the accounting premise `unit * seen.length ≤ budget`
the stored list misses a 100×100 binary task. -/
theorem astronomical_storage_misses_100x100 (x unit budget : Nat)
    (seen : List (List Nat))
    (hunit : 1 ≤ unit) (hbudget : budget ≤ 10 ^ 3000)
    (hacct : unit * seen.length ≤ budget) :
    ∃ ds ∈ allChoices (100 * 100) 2, buildDyn 0 x ds ∉ seen := by
  apply astronomical_budget_misses_100x100 x seen
  have h1 : seen.length ≤ unit * seen.length := by
    calc seen.length = 1 * seen.length := by omega
      _ ≤ unit * seen.length :=
          Nat.mul_le_mul_right _ hunit
  omega
#print axioms astronomical_storage_misses_100x100

/-- PROVEN (any-solver output bound, flexible form): any
correct solver for the flexible family emits exactly
`#cells + 1` cells per task; per-cell charging therefore
costs at least `#cells + 1` — linear, not `As.prod`. -/
theorem flexible_any_solver_output (x : Nat) (As : List Nat)
    (solver : List Nat → List Nat) (cost : List Nat → Nat)
    (hcorrect : ∀ ds ∈ flexChoices As,
      LawfulDyn 0 x ds (solver ds))
    (hcharge : ∀ ds ∈ flexChoices As,
      (solver ds).length ≤ cost ds) :
    ∀ ds ∈ flexChoices As,
      (solver ds).length = As.length + 1 ∧
      As.length + 1 ≤ cost ds := by
  intro ds hds
  have hlen : (solver ds).length = As.length + 1 := by
    rw [lawfulDyn_eq_build (hcorrect ds hds), buildDyn_length,
      mem_flexChoices_length hds]
  exact ⟨hlen, hlen ▸ hcharge ds hds⟩
#print axioms flexible_any_solver_output


end MosaicExplosion
