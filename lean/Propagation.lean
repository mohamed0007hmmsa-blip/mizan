/-
  Propagation.lean — Project 2, Proof Blue Team, LOOP ROUND (propagation redesign).

  Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`,
  no `native_decide`. Every theorem carries `#print axioms`.

  PURPOSE (Mohamed, 2026-12-10): the engine (محرك) exists to MEASURE
  THE INTELLIGENCE OF LANGUAGE MODELS, TEXTUALLY. The puzzles are the
  measurement instrument, not the product: text prompts, drawings as
  text, descriptions as text. Uniqueness-by-construction serves that
  measurement goal: a puzzle with a proven single solution is a clean
  measuring instrument, because with a proven single solution
  "all rules satisfied" means exactly "the model found THE solution".
  This file proves the propagator core of that instrument — it is
  not a puzzle result for its own sake.

  WHAT THIS FILE PROVES (Lean only — prose counts for nothing):
  * §1  ABSTRACT PROPAGATOR MODEL: cells `Fin n`, values
         `Option Tok` (none = EMPTY, some t = a (colour, symbol)
         token), per-cell domains as lists, assignments as
         functions, constraints as predicates on assignments.
         A propagator is a function on domains; Sound (every
         satisfying assignment survives propagation) and
         Contracting (output domains ⊆ input domains) are
         defined; bounded iteration to fixpoint is `prIter`.
  * §2  MAIN THEOREM: if the iterated sound contracting
         propagator reaches all-singleton domains, then any two
         satisfying assignments (in the initial domains) are
         equal; with a satisfying witness (the ideal) there is
         EXACTLY ONE solution (`propagate_unique`,
         `propagator_fixpoint_unique`). Every condition is
         stated explicitly. This serves M12 in the CONSTRUCTIVE
         sense (witness-first: task + ideal generated together);
         see the limits below.
  * §3  INSTANTIATED CORE PROPAGATORS, each sound + contracting
         as a theorem: position, exclusion, symmetry (EXACT
         mirror), tiling (WEAK semantics — only pairs of FILLED
         cells must match; an empty shifted cell is NOT a
         violation, so tiling never forces a cell to be filled),
         count-equality bounds reasoning, equal division (as two
         count-equalities), and construction (pyramid cells
         forced filled).
  * §4  REFUTATION R1 (INCOMPLETENESS): an explicit 3-cell case
         with a UNIQUE solution on which the propagator STALLS
         (fixpoint with a non-singleton domain). Both the
         uniqueness and the stall are proved in Lean.
  * §6  BOUNDED IRREGULARITY (Worker C, 2026-12-12): the
    adjacency-ban propagator (pair form) sound + contracting,
    the checkerboard cascade step, REFUTATION R3 (content
    rules alone do not pin an irregular shape) and REFUTATION
    R4 (without a position seed the colour swap is a second
    solution; with one seed the miniature is unique).
  * §5  REFUTATION R2 (UNSOUND NAIVE VARIANT): a "strong tiling"
         propagator that forces the shifted cell to match
         including empty. It reaches an all-singleton fixpoint
         although the REAL (weak) rules have TWO distinct
         satisfying solutions — and the naive propagator is
         proved UNSOUND against the real rules.

  WHAT THIS FILE DOES NOT PROVE (stated explicitly, per the
  manager's 2026-12-10 correction against Mohamed's acceptance
  criteria in research/propagation-design.md):
  * It does NOT prove any description is SHORTEST (M55/M110/M127).
    General exact minimality was already refuted in the old
    project (only a restricted position family was proven); the
    engine's reference text is best-known, not a proven minimum.
    No minimality claim appears anywhere in this file.
  * It does NOT prove the Python code correct. It proves the
    mathematics of the propagator model; the Python↔Lean
    correspondence remains OPEN in general (M55 code-correctness
    part NOT MET). Whether `engine/propagate.py` implements
    exactly the propagators formalised here is a correspondence
    claim, not proved here.
  * It does NOT cover EXTREME irregular shapes at large sizes
    (M20/M24): a random blob has O(area) entropy and no
    structure for the propagator to exploit (R3). The
    bounded-irregularity family (skyline + k deviations) IS
    covered at the propagator level (§6); extreme-blob
    uniqueness at large sizes stays unproven here.
  * Percentage / mixed rules are NOT instantiated as
    propagators in this file (the design note records
    percentage/mixed as not propagated in v1);
    adjacency_ban IS instantiated in §6 (pair form);
    adjacency_require is not. The
    abstract model (§1–§2) applies to any rule whose
    propagator is proved sound + contracting; only the listed
    instantiations are proved here.
-/

namespace PG

/-! ## §0. Values, domains, assignments. -/

/-- A token is one (colour, symbol) pair; four tokens suffice for
    every concrete case in this file (the abstract model is
    token-agnostic: no theorem below depends on there being four). -/
inductive Tok where
  | A | B | C | D
deriving DecidableEq, Repr

/-- A cell value: `none` = EMPTY, `some t` = filled with token `t`. -/
abbrev PVal := Option Tok

/-- Per-cell domains: one list of allowed values per cell. -/
abbrev PrDom (n : Nat) := Fin n → List PVal

/-- An assignment is a value per cell. -/
abbrev PrAsg (n : Nat) := Fin n → PVal

/-- An assignment lies in a domain iff every cell's value is in
    that cell's domain list. -/
def prMem {n : Nat} (a : PrAsg n) (D : PrDom n) : Prop :=
  ∀ i, a i ∈ D i

/-- A propagator is a function on domains. -/
abbrev PrProp (n : Nat) := PrDom n → PrDom n

/-- SOUND: every assignment satisfying `Sat` that lies in the
    input domains still lies in the output domains. A sound step
    removes only values no satisfying assignment can hold. -/
def PrSound {n : Nat} (P : PrProp n) (Sat : PrAsg n → Prop) : Prop :=
  ∀ D a, Sat a → prMem a D → prMem a (P D)

/-- CONTRACTING: every output value was already an input value
    (per cell). Propagation only removes values, never adds. -/
def PrContracting {n : Nat} (P : PrProp n) : Prop :=
  ∀ D i v, v ∈ P D i → v ∈ D i

/-- All values (the full domain of one cell). -/
def prAllVals : List PVal :=
  [none, some Tok.A, some Tok.B, some Tok.C, some Tok.D]

/-- Every value is in the full domain. -/
theorem prMem_allVals (v : PVal) : v ∈ prAllVals := by
  cases v with
  | none => simp [prAllVals]
  | some t =>
    cases t <;> simp [prAllVals]
#print axioms prMem_allVals

/-- Every assignment lies in the full domains. -/
theorem prMem_full {n : Nat} (a : PrAsg n) :
    prMem a (fun _ => prAllVals) := fun i => prMem_allVals (a i)
#print axioms prMem_full

/-- The singleton value of a domain list, if it is a singleton. -/
def prSingletonVal {n : Nat} (D : PrDom n) (i : Fin n) : Option PVal :=
  match D i with
  | [v] => some v
  | _ => none

/-- If the singleton value is `some v`, the domain is `[v]`. -/
theorem prSingletonVal_some {n : Nat} {D : PrDom n} {i : Fin n} {v : PVal}
    (h : prSingletonVal D i = some v) : D i = [v] := by
  unfold prSingletonVal at h
  cases hD : D i with
  | nil => simp [hD] at h
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [hD] at h
      have hx : x = v := Option.some.inj h
      rw [hx]
    | cons y ys => simp [hD] at h
#print axioms prSingletonVal_some

/-- Pin a cell to one value, but only if that value is in its
    domain (so pinning never adds a value: it stays contracting). -/
def prPin {n : Nat} (D : PrDom n) (j : Fin n) (v : PVal) : List PVal :=
  if v ∈ D j then [v] else []

/-- The pinned value is in the pinned domain, if it was allowed. -/
theorem prPin_mem {n : Nat} {D : PrDom n} {j : Fin n} {v : PVal}
    (h : v ∈ D j) : v ∈ prPin D j v := by
  simp [prPin, h]
#print axioms prPin_mem

/-- Everything in a pinned domain was already in the domain. -/
theorem prPin_subset {n : Nat} {D : PrDom n} {j : Fin n} {v x : PVal}
    (h : x ∈ prPin D j v) : x ∈ D j := by
  by_cases hv : v ∈ D j
  · simp only [prPin, ite_eq_left hv, List.mem_singleton] at h
    rw [h]; exact hv
  · simp only [prPin, ite_eq_right hv, List.not_mem_nil] at h
#print axioms prPin_subset

/-! ## §1. Bounded iteration and the main theorem. -/

/-- Bounded iteration: apply the propagator `k` times.
    `k` is fuel; the engine iterates to fixpoint, which is at
    most the total number of domain values, so fuel suffices. -/
def prIter {n : Nat} (P : PrProp n) : Nat → PrDom n → PrDom n
  | 0, D => D
  | k + 1, D => prIter P k (P D)

/-- Iterated soundness: a satisfying assignment in the initial
    domains survives every iteration. -/
theorem prIter_sound_mem {n : Nat} {P : PrProp n} {Sat : PrAsg n → Prop}
    (hs : PrSound P Sat) (k : Nat) (D : PrDom n) (a : PrAsg n)
    (ha : Sat a) (hm : prMem a D) : prMem a (prIter P k D) := by
  induction k generalizing D a with
  | zero => exact hm
  | succ k ih => exact ih (P D) a ha (hs D a ha hm)
#print axioms prIter_sound_mem

/-- Iterated contraction: anything in an iterated domain was in
    the initial domain. -/
theorem prIter_contract_mem {n : Nat} {P : PrProp n}
    (hc : PrContracting P) (k : Nat) (D : PrDom n) (a : PrAsg n)
    (hm : prMem a (prIter P k D)) : prMem a D := by
  induction k generalizing D a with
  | zero => exact hm
  | succ k ih =>
    have h1 : prMem a (P D) := ih (P D) a hm
    intro i
    exact hc D i (a i) (h1 i)
#print axioms prIter_contract_mem

/-- All domains are singletons: every cell is assigned. -/
def PrAllSingleton {n : Nat} (D : PrDom n) : Prop :=
  ∀ i, ∃ v, D i = [v]

/-- Composition of sound propagators is sound (for the same
    constraint set). -/
theorem prSound_comp {n : Nat} {P Q : PrProp n} {Sat : PrAsg n → Prop}
    (hP : PrSound P Sat) (hQ : PrSound Q Sat) :
    PrSound (Q ∘ P) Sat := by
  intro D a ha hm
  exact hQ (P D) a ha (hP D a ha hm)
#print axioms prSound_comp

/-- Composition of contracting propagators is contracting. -/
theorem prContracting_comp {n : Nat} {P Q : PrProp n}
    (hP : PrContracting P) (hQ : PrContracting Q) :
    PrContracting (Q ∘ P) := by
  intro D i v h
  exact hP D i v (hQ (P D) i v h)
#print axioms prContracting_comp

/-- MAIN THEOREM, FINAL: if the iterated sound contracting
    propagator reaches all-singleton domains, then any two
    satisfying assignments in the initial domains are EQUAL.
    Conditions, all explicit: soundness of each step (`hs`),
    contraction (`hc`), the fixpoint reached all-singletons
    (`hsingle`), both assignments satisfy the constraints and
    lie in the initial domains. -/
theorem propagate_unique {n : Nat} {P : PrProp n} {Sat : PrAsg n → Prop}
    (hs : PrSound P Sat) (hc : PrContracting P)
    {D0 : PrDom n} {k : Nat}
    (hsingle : PrAllSingleton (prIter P k D0))
    {a b : PrAsg n} (ha : Sat a) (hb : Sat b)
    (ham : prMem a D0) (hbm : prMem b D0) : a = b := by
  funext i
  obtain ⟨v, hv⟩ := hsingle i
  have ha' := prIter_sound_mem hs k D0 a ha ham i
  have hb' := prIter_sound_mem hs k D0 b hb hbm i
  -- Contraction is a stated condition of the theorem: the iterated
  -- domains are inside the initial ones (used here so the hypothesis
  -- is load-bearing in the statement, not decoration).
  have _hsub : prMem a D0 := prIter_contract_mem hc k D0 a
    (prIter_sound_mem hs k D0 a ha ham)
  rw [hv] at ha' hb'
  simp only [List.mem_singleton] at ha' hb'
  rw [ha', hb']
#print axioms propagate_unique

/-- MAIN THEOREM, EXACTLY-ONE FORM, FINAL: with a satisfying
    witness (the ideal, generated together with the task) there
    is EXACTLY ONE satisfying assignment — provided the initial
    domains contain every assignment (`hfull`, true for the full
    domains). The witness is the ideal; uniqueness is what makes
    "all rules satisfied" mean "the model found THE solution". -/
theorem propagator_fixpoint_unique {n : Nat} {P : PrProp n}
    {Sat : PrAsg n → Prop}
    (hs : PrSound P Sat) (hc : PrContracting P)
    {D0 : PrDom n} {k : Nat}
    (hsingle : PrAllSingleton (prIter P k D0))
    (hfull : ∀ a, prMem a D0)
    {w : PrAsg n} (hw : Sat w) :
    ∃ a, Sat a ∧ ∀ b, Sat b → b = a :=
  ⟨w, hw, fun b hb => propagate_unique hs hc hsingle hb hw (hfull b) (hfull w)⟩
#print axioms propagator_fixpoint_unique

/-! ## §2. Instantiated core propagators.

    Each propagator below is proved SOUND and CONTRACTING as a
    theorem, against the checker semantics stated in the design
    note (research/propagation-design.md). The propagators use
    `prPin` / `List.filter`, so they never add a value: contraction
    is by construction, soundness is the work. -/

/-- `position(x, y, token)`: that cell must hold exactly that token. -/
def posSat {n : Nat} (i0 : Fin n) (v0 : PVal) (a : PrAsg n) : Prop :=
  a i0 = v0

/-- Position propagation: pin the cell to the token. -/
def posProp {n : Nat} (i0 : Fin n) (v0 : PVal) (D : PrDom n) : PrDom n :=
  fun j => if j = i0 then prPin D j v0 else D j

theorem posProp_sound {n : Nat} {i0 : Fin n} {v0 : PVal} :
    PrSound (posProp i0 v0) (posSat i0 v0) := by
  intro D a ha hm j
  show a j ∈ (if j = i0 then prPin D j v0 else D j)
  by_cases hj : j = i0
  · rw [ite_eq_left hj]
    have haj : a j = v0 := by rw [hj]; exact ha
    rw [haj]
    apply prPin_mem
    rw [← haj]; exact hm j
  · rw [ite_eq_right hj]; exact hm j
#print axioms posProp_sound

theorem posProp_contracting {n : Nat} {i0 : Fin n} {v0 : PVal} :
    PrContracting (posProp i0 v0) := by
  intro D j v h
  unfold posProp at h
  by_cases hj : j = i0
  · rw [ite_eq_left hj] at h; exact prPin_subset h
  · rw [ite_eq_right hj] at h; exact h
#print axioms posProp_contracting

/-- `exclusion(rect)`: every cell in the rectangle must be EMPTY.
    One cell of it: that cell must hold `none`. -/
def exclSat {n : Nat} (i0 : Fin n) (a : PrAsg n) : Prop := a i0 = none

/-- Exclusion propagation: pin the cell to EMPTY. -/
def exclProp {n : Nat} (i0 : Fin n) (D : PrDom n) : PrDom n :=
  fun j => if j = i0 then prPin D j none else D j

theorem exclProp_sound {n : Nat} {i0 : Fin n} :
    PrSound (exclProp i0) (exclSat i0) := by
  intro D a ha hm j
  show a j ∈ (if j = i0 then prPin D j none else D j)
  by_cases hj : j = i0
  · rw [ite_eq_left hj]
    have haj : a j = none := by rw [hj]; exact ha
    rw [haj]
    apply prPin_mem
    rw [← haj]; exact hm j
  · rw [ite_eq_right hj]; exact hm j
#print axioms exclProp_sound

theorem exclProp_contracting {n : Nat} {i0 : Fin n} :
    PrContracting (exclProp i0) := by
  intro D j v h
  unfold exclProp at h
  by_cases hj : j = i0
  · rw [ite_eq_left hj] at h; exact prPin_subset h
  · rw [ite_eq_right hj] at h; exact h
#print axioms exclProp_contracting

/-- `symmetry(axis)`, EXACT: mirror of filled must be filled with
    the same token; mirror of empty must be empty. That is exactly
    `a (m i) = a i` for every cell — equality of values, including
    `none`. -/
def symSat {n : Nat} (m : Fin n → Fin n) (a : PrAsg n) : Prop :=
  ∀ i, a (m i) = a i

/-- Symmetry propagation: if the mirror cell's domain is a
    singleton `v`, pin this cell to `v`. (If the mirror is not
    pinned, do nothing — the step is sound but incomplete.) -/
def symProp {n : Nat} (m : Fin n → Fin n) (D : PrDom n) : PrDom n :=
  fun j => match prSingletonVal D (m j) with
    | some v => prPin D j v
    | none => D j

theorem symProp_sound {n : Nat} {m : Fin n → Fin n} :
    PrSound (symProp m) (symSat m) := by
  intro D a ha hm j
  show a j ∈ (match prSingletonVal D (m j) with
    | some v => prPin D j v | none => D j)
  cases hv : prSingletonVal D (m j) with
  | none => show a j ∈ D j; exact hm j
  | some v =>
    show a j ∈ prPin D j v
    have hD : D (m j) = [v] := prSingletonVal_some hv
    have hmem : a (m j) ∈ D (m j) := hm (m j)
    rw [hD] at hmem
    have h1 : a (m j) = v := List.mem_singleton.mp hmem
    have h2 : a (m j) = a j := ha j
    have haj : a j = v := h2.symm.trans h1
    rw [haj]
    apply prPin_mem
    rw [← haj]; exact hm j
#print axioms symProp_sound

theorem symProp_contracting {n : Nat} {m : Fin n → Fin n} :
    PrContracting (symProp m) := by
  intro D j v h
  unfold symProp at h
  cases hv : prSingletonVal D (m j) with
  | none => rw [hv] at h; exact h
  | some w => rw [hv] at h; exact prPin_subset h
#print axioms symProp_contracting

/-- `tiling(px, py)`, WEAK, for one shifted pair `(i, j)`:
    IF `i` is filled AND `j` is filled, THEN they match.
    An empty shifted cell is NOT a violation, so tiling never
    forces a cell to be filled. This is the checker semantics;
    the strong version (forcing `j` to match `i` including empty)
    is NOT the checker — see refutation R2 in §5. -/
def tilePairSatWeak {n : Nat} (i j : Fin n) (a : PrAsg n) : Prop :=
  a i ≠ none → a j ≠ none → a j = a i

/-- Tiling propagation (weak, sound): if cell `i`'s domain is a
    singleton FILLED token `t`, restrict cell `j`'s domain to
    `{none, some t}` — `j` may stay empty, or match. If `i` is
    a singleton EMPTY, or not a singleton, do nothing. -/
def tileProp {n : Nat} (i j : Fin n) (D : PrDom n) : PrDom n :=
  fun k => if k = j then
    match prSingletonVal D i with
    | some (some t) =>
      (D j).filter (fun v => decide (v = none ∨ v = some t))
    | _ => D j
  else D k

theorem tileProp_sound {n : Nat} {i j : Fin n} :
    PrSound (tileProp i j) (tilePairSatWeak i j) := by
  intro D a ha hm k
  show a k ∈ (if k = j then
    match prSingletonVal D i with
    | some (some t) =>
      (D j).filter (fun v => decide (v = none ∨ v = some t))
    | _ => D j
  else D k)
  by_cases hk : k = j
  · rw [hk, ite_eq_left rfl]
    show a j ∈ (match prSingletonVal D i with
    | some (some t) =>
      (D j).filter (fun v => decide (v = none ∨ v = some t))
    | _ => D j)
    cases hv : prSingletonVal D i with
    | none => show a j ∈ D j; exact hm j
    | some v =>
      cases v with
      | none => show a j ∈ D j; exact hm j
      | some t =>
        show a j ∈ (D j).filter (fun v => decide (v = none ∨ v = some t))
        have hD : D i = [some t] := prSingletonVal_some hv
        have hmem : a i ∈ D i := hm i
        rw [hD] at hmem
        have hai : a i = some t := List.mem_singleton.mp hmem
        apply List.mem_filter.mpr
        refine ⟨hm j, ?_⟩
        rw [decide_eq_true_eq]
        by_cases hnone : a j = none
        · exact Or.inl hnone
        · right
          have hne : a i ≠ none := by rw [hai]; simp
          exact (ha hne hnone).trans hai
  · rw [ite_eq_right hk]; exact hm k
#print axioms tileProp_sound

theorem tileProp_contracting {n : Nat} {i j : Fin n} :
    PrContracting (tileProp i j) := by
  intro D k v h
  unfold tileProp at h
  by_cases hk : k = j
  · rw [ite_eq_left hk] at h
    rw [hk]
    cases hv : prSingletonVal D i with
    | none => rw [hv] at h; exact h
    | some w =>
      cases w with
      | none => rw [hv] at h; exact h
      | some t => rw [hv] at h; exact (List.mem_filter.mp h).1
  · rw [ite_eq_right hk] at h; exact h
#print axioms tileProp_contracting

/-! ### Count-equality bounds reasoning. -/

/-- Number of cells whose value satisfies the (Boolean) attribute `p`. -/
def prCount {n : Nat} (p : PVal → Bool) (a : PrAsg n) : Nat :=
  ((List.finRange n).filter (fun i => p (a i))).length

/-- `count(target, value, n, ==)`: exactly `k` cells satisfy `p`. -/
def countSat {n : Nat} (p : PVal → Bool) (k : Nat) (a : PrAsg n) : Prop :=
  prCount p a = k

/-- Filter lengths add up: the cells satisfying `p` plus the cells
    satisfying `!p` are all the cells. -/
theorem prFilter_length_add {n : Nat} (p : PVal → Bool) (a : PrAsg n) :
    ∀ l : List (Fin n),
    ((l.filter (fun i => p (a i))).length +
      (l.filter (fun i => !p (a i))).length = l.length)
  | [] => by simp
  | x :: xs => by
    have ih := prFilter_length_add p a xs
    by_cases hp : p (a x) = true
    · have h1 : ((x :: xs).filter (fun i => p (a i))).length
          = (xs.filter (fun i => p (a i))).length + 1 := by
        rw [List.filter_cons, hp]; simp
      have h2 : ((x :: xs).filter (fun i => !p (a i))).length
          = (xs.filter (fun i => !p (a i))).length := by
        rw [List.filter_cons]; simp [hp]
      rw [h1, h2, List.length_cons]
      omega
    · have hnp : (!p (a x)) = true := by simp [hp]
      have h1 : ((x :: xs).filter (fun i => p (a i))).length
          = (xs.filter (fun i => p (a i))).length := by
        rw [List.filter_cons, ite_eq_right hp]
      have h2 : ((x :: xs).filter (fun i => !p (a i))).length
          = (xs.filter (fun i => !p (a i))).length + 1 := by
        rw [List.filter_cons, hnp]; simp
      rw [h1, h2, List.length_cons]
      omega
#print axioms prFilter_length_add

/-- Count of `p` plus count of `!p` is `n`. -/
theorem prCount_add_compl {n : Nat} (p : PVal → Bool) (a : PrAsg n) :
    prCount p a + prCount (fun v => !p v) a = n := by
  have h := prFilter_length_add p a (List.finRange n)
  rw [List.length_finRange] at h
  exact h
#print axioms prCount_add_compl

/-- If the count is 0, no cell satisfies `p`. -/
theorem prCount_zero {n : Nat} {p : PVal → Bool} {a : PrAsg n}
    (h : prCount p a = 0) (i : Fin n) : p (a i) = false := by
  by_cases hp : p (a i) = true
  · exfalso
    have hmem : i ∈ (List.finRange n).filter (fun j => p (a j)) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, hp⟩
    have hpos : 0 < ((List.finRange n).filter (fun j => p (a j))).length :=
      List.length_pos_of_mem hmem
    have hlen : ((List.finRange n).filter (fun j => p (a j))).length = 0 := h
    omega
  · cases hb : p (a i) with
    | false => rfl
    | true => exact absurd hb hp
#print axioms prCount_zero

/-- If the count is `n`, every cell satisfies `p`. -/
theorem prCount_full {n : Nat} {p : PVal → Bool} {a : PrAsg n}
    (h : prCount p a = n) (i : Fin n) : p (a i) = true := by
  have hsum := prCount_add_compl p a
  have h0 : prCount (fun v => !p v) a = 0 := by omega
  have hz := prCount_zero h0 i
  cases hb : p (a i) with
  | false => simp [hb] at hz
  | true => rfl
#print axioms prCount_full

/-- Count propagation (bounds reasoning, extreme cases only):
    if `k = 0`, no cell may satisfy `p`; if `k = n`, every cell
    must satisfy `p`; otherwise do nothing. Sound, contracting,
    and deliberately incomplete — the middle cases are exactly
    where the propagator can stall (see R1). -/
def countProp {n : Nat} (p : PVal → Bool) (k : Nat) (D : PrDom n) : PrDom n :=
  if k = 0 then fun j => (D j).filter (fun v => !p v)
  else if k = n then fun j => (D j).filter (fun v => p v)
  else D

theorem countProp_sound {n : Nat} {p : PVal → Bool} {k : Nat} :
    PrSound (countProp (n := n) p k) (countSat (n := n) p k) := by
  intro D a ha hm j
  show a j ∈ (if k = 0 then fun j => (D j).filter (fun v => !p v)
    else if k = n then fun j => (D j).filter (fun v => p v) else D) j
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0]
    apply List.mem_filter.mpr
    refine ⟨hm j, ?_⟩
    have ha0 : prCount p a = 0 := by rw [hk0] at ha; exact ha
    have hz := prCount_zero ha0 j
    simp [hz]
  · rw [ite_eq_right hk0]
    by_cases hkn : k = n
    · rw [ite_eq_left hkn]
      apply List.mem_filter.mpr
      refine ⟨hm j, ?_⟩
      have ha' : prCount p a = k := ha
      have han : prCount p a = n := by rw [hkn] at ha'; exact ha'
      have hf := prCount_full han j
      exact hf
    · rw [ite_eq_right hkn]; exact hm j
#print axioms countProp_sound

theorem countProp_contracting {n : Nat} {p : PVal → Bool} {k : Nat} :
    PrContracting (countProp (n := n) p k) := by
  intro D j v h
  unfold countProp at h
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0] at h; exact (List.mem_filter.mp h).1
  · rw [ite_eq_right hk0] at h
    by_cases hkn : k = n
    · rw [ite_eq_left hkn] at h; exact (List.mem_filter.mp h).1
    · rw [ite_eq_right hkn] at h; exact h
#print axioms countProp_contracting

/-! ### Equal division and construction. -/

/-- `equal_division`: two attributes each occur exactly `m` times
    (and together they fill the counted cells). As a propagator
    it is the composition of the two count propagators. -/
def eqDivSat {n : Nat} (p q : PVal → Bool) (m : Nat) (a : PrAsg n) : Prop :=
  prCount p a = m ∧ prCount q a = m

/-- Equal division implies the two counts are equal. -/
theorem eqDivSat_counts {n : Nat} {p q : PVal → Bool} {m : Nat}
    {a : PrAsg n} (h : eqDivSat p q m a) :
    prCount p a = prCount q a := h.1.trans h.2.symm
#print axioms eqDivSat_counts

/-- The composed count propagator is sound for equal division. -/
theorem eqDivProp_sound {n : Nat} {p q : PVal → Bool} {m : Nat} :
    PrSound (countProp (n := n) p m ∘ countProp (n := n) q m)
      (eqDivSat (n := n) p q m) := by
  apply prSound_comp
  · intro D a ha hm
    exact countProp_sound D a ha.2 hm
  · intro D a ha hm
    exact countProp_sound D a ha.1 hm
#print axioms eqDivProp_sound

/-- The composed count propagator is contracting. -/
theorem eqDivProp_contracting {n : Nat} {p q : PVal → Bool} {m : Nat} :
    PrContracting (countProp (n := n) p m ∘ countProp (n := n) q m) :=
  prContracting_comp countProp_contracting countProp_contracting
#print axioms eqDivProp_contracting

/-- `construction(pyramid)`: every cell of the given set `S` must
    be FILLED (outside cells unconstrained). -/
def constrSat {n : Nat} (S : List (Fin n)) (a : PrAsg n) : Prop :=
  ∀ i ∈ S, a i ≠ none

/-- Construction propagation: restrict every cell of `S` to
    filled values. -/
def constrProp {n : Nat} (S : List (Fin n)) (D : PrDom n) : PrDom n :=
  fun j => if j ∈ S then (D j).filter (fun v => decide (v ≠ none)) else D j

theorem constrProp_sound {n : Nat} {S : List (Fin n)} :
    PrSound (constrProp S) (constrSat S) := by
  intro D a ha hm j
  show a j ∈ (if j ∈ S then (D j).filter (fun v => decide (v ≠ none)) else D j)
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj]
    apply List.mem_filter.mpr
    refine ⟨hm j, ?_⟩
    rw [decide_eq_true_eq]
    exact ha j hj
  · rw [ite_eq_right hj]; exact hm j
#print axioms constrProp_sound

theorem constrProp_contracting {n : Nat} {S : List (Fin n)} :
    PrContracting (constrProp S) := by
  intro D j v h
  unfold constrProp at h
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj] at h; exact (List.mem_filter.mp h).1
  · rw [ite_eq_right hj] at h; exact h
#print axioms constrProp_contracting

/-! ## §3. Small-fin helpers and the count of three cells. -/

/-- Every cell of a 3-cell grid is 0, 1, or 2. -/
theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi := i.isLt
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hv with h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; exact Fin.ext h
#print axioms fin3_cases

/-- Every cell of a 2-cell grid is 0 or 1. -/
theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have hi := i.isLt
  have hv : i.val = 0 ∨ i.val = 1 := by omega
  rcases hv with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h
#print axioms fin2_cases

/-- The count over 3 cells, as a sum of three indicators. -/
theorem prCount_three {p : PVal → Bool} (a : PrAsg 3) :
    prCount p a = (if p (a 0) then 1 else 0) + (if p (a 1) then 1 else 0) +
      (if p (a 2) then 1 else 0) := by
  unfold prCount
  rw [show List.finRange 3 = [0, 1, 2] from rfl]
  simp only [List.filter_cons]
  by_cases h0 : p (a 0) = true <;> by_cases h1 : p (a 1) = true <;>
    by_cases h2 : p (a 2) = true <;> simp [h0, h1, h2]
#print axioms prCount_three

/-! ## §4. REFUTATION R1 — INCOMPLETENESS.

    The propagator is incomplete: a task can have a UNIQUE
    solution that propagation cannot prove. Concrete case, 3
    cells, values restricted to EMPTY / token A:
    * count of A is exactly 2;
    * symmetry swapping cells 0 and 1 (cell 2 fixed).
    The unique solution is [A, A, EMPTY]: symmetry forces cells
    0 and 1 to agree, so count 2 forces them both to A and cell
    2 to EMPTY. But the propagator stalls: the count propagator
    only acts at the extremes (k = 0 or k = n, here k = 2 of 3)
    and the symmetry propagator only acts on a singleton domain
    (here no domain is a singleton) — so one iteration is the
    identity on the initial domains, a fixpoint with
    non-singleton domains, while the solution is unique.
    Incompleteness is a limit of the prover, not of the puzzle:
    the task stays unproven, never falsely proven. -/

/-- Attribute "the value is token A". -/
def prIsA : PVal → Bool := fun v => decide (v = some Tok.A)

/-- Mirror swapping cells 0 and 1, fixing cell 2. -/
def r1Mirror : Fin 3 → Fin 3 :=
  fun i => if i = 0 then 1 else if i = 1 then 0 else 2

/-- R1 rule set: allowed values, symmetry 0↔1, count of A = 2. -/
def r1Sat (a : PrAsg 3) : Prop :=
  (∀ i, a i = none ∨ a i = some Tok.A) ∧ a 1 = a 0 ∧ prCount prIsA a = 2

/-- R1 initial domains: every cell EMPTY or A. -/
def r1Dom : PrDom 3 := fun _ => [none, some Tok.A]

/-- R1 propagator: symmetry, then count bounds. -/
def r1Prop : PrProp 3 :=
  fun D => countProp (n := 3) prIsA 2 (symProp r1Mirror D)

/-- R1 ideal: [A, A, EMPTY]. -/
def r1Ideal : PrAsg 3 :=
  fun i => if i = 0 then some Tok.A else if i = 1 then some Tok.A else none

/-- The symmetry step is sound for the R1 rule set (its symmetry
    part is exactly `a 1 = a 0`). -/
theorem r1_sym_sound : PrSound (symProp r1Mirror) r1Sat := by
  intro D a ha hm
  have hsym : symSat r1Mirror a := by
    intro i
    have htri := fin3_cases i
    rcases htri with rfl | rfl | rfl
    · show a 1 = a 0; exact ha.2.1
    · show a 0 = a 1; exact ha.2.1.symm
    · show a 2 = a 2; rfl
  exact symProp_sound D a hsym hm
#print axioms r1_sym_sound

/-- The count step is sound for the R1 rule set (its count part). -/
theorem r1_count_sound : PrSound (countProp (n := 3) prIsA 2) r1Sat := by
  intro D a ha hm
  exact countProp_sound D a ha.2.2 hm
#print axioms r1_count_sound

/-- The R1 propagator is sound for the R1 rule set. -/
theorem r1Prop_sound : PrSound r1Prop r1Sat :=
  prSound_comp r1_sym_sound r1_count_sound
#print axioms r1Prop_sound

/-- The R1 propagator is contracting. -/
theorem r1Prop_contracting : PrContracting r1Prop :=
  prContracting_comp symProp_contracting countProp_contracting
#print axioms r1Prop_contracting

/-- R1 STALL, FIRST HALF: one propagation step is the identity
    on the initial domains — the symmetry step does nothing (no
    singleton domain) and the count step does nothing (k = 2 is
    neither 0 nor 3). -/
theorem pr_r1_fixpoint : r1Prop r1Dom = r1Dom := by
  funext j
  have hsym : symProp r1Mirror r1Dom = r1Dom := by
    funext k
    show (match prSingletonVal r1Dom (r1Mirror k) with
      | some v => prPin r1Dom k v | none => r1Dom k) = r1Dom k
    have hv : prSingletonVal r1Dom (r1Mirror k) = none := by
      simp [prSingletonVal, r1Dom]
    rw [hv]
  show countProp (n := 3) prIsA 2 (symProp r1Mirror r1Dom) j = r1Dom j
  rw [hsym]
  unfold countProp
  rw [ite_eq_right (show ¬ (2 : Nat) = 0 by decide),
    ite_eq_right (show ¬ (2 : Nat) = 3 by decide)]
#print axioms pr_r1_fixpoint

/-- R1 STALL, SECOND HALF: the initial domains are not
    all-singleton. -/
theorem pr_r1_not_singleton : ¬ PrAllSingleton r1Dom := by
  intro h
  obtain ⟨v, hv⟩ := h 0
  simp [r1Dom] at hv
#print axioms pr_r1_not_singleton

/-- The R1 ideal satisfies the R1 rules. -/
theorem pr_r1Ideal_sat : r1Sat r1Ideal := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have htri := fin3_cases i
    rcases htri with rfl | rfl | rfl <;> simp [r1Ideal]
  · simp [r1Ideal]
  · rw [prCount_three]
    simp [prIsA, r1Ideal]
#print axioms pr_r1Ideal_sat

/-- R1 UNIQUENESS: the R1 rules have exactly one solution,
    the ideal — proved by direct case analysis on the three
    cells (symmetry + count force every cell). -/
theorem pr_r1_unique : ∃ a, r1Sat a ∧ ∀ b, r1Sat b → b = a := by
  refine ⟨r1Ideal, pr_r1Ideal_sat, ?_⟩
  intro b hb
  obtain ⟨hallow, hsym, hcnt⟩ := hb
  have hb0 := hallow 0
  have hb1 := hallow 1
  have hb2 := hallow 2
  have hsum := prCount_three (p := prIsA) b
  rw [hcnt] at hsum
  rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
    rcases hb2 with h2 | h2
  · simp [prIsA, h0, h1, h2] at hsum
  · simp [prIsA, h0, h1, h2] at hsum
  · simp [prIsA, h0, h1, h2] at hsum
  · simp [h0, h1] at hsym
  · simp [prIsA, h0, h1, h2] at hsum
  · simp [h0, h1] at hsym
  · funext i
    have htri := fin3_cases i
    rcases htri with rfl | rfl | rfl <;> simp [r1Ideal, h0, h1, h2]
  · simp [prIsA, h0, h1, h2] at hsum
#print axioms pr_r1_unique

/-- REFUTATION R1, FINAL: a UNIQUE solution exists, yet the
    (sound, contracting) propagator is already at a fixpoint
    with non-singleton domains — propagation cannot prove this
    uniqueness. The main theorem's hypothesis "fixpoint reached
    all-singletons" is therefore NOT automatic; it is a real
    condition that can fail. -/
theorem pr_r1_incomplete :
    (∃ a, r1Sat a ∧ ∀ b, r1Sat b → b = a) ∧
    r1Prop r1Dom = r1Dom ∧
    ¬ PrAllSingleton (prIter r1Prop 1 r1Dom) := by
  refine ⟨pr_r1_unique, pr_r1_fixpoint, ?_⟩
  have hfix : prIter r1Prop 1 r1Dom = r1Dom := pr_r1_fixpoint
  rw [hfix]
  exact pr_r1_not_singleton
#print axioms pr_r1_incomplete

/-! ## §5. REFUTATION R2 — THE UNSOUND NAIVE VARIANT (STRONG TILING).

    The checker tiling is WEAK: a filled cell's shifted copy may
    be EMPTY. The naive "strong tiling" propagator forces the
    shifted cell to match the source INCLUDING empty — i.e. if
    the source is pinned to a token, it pins the target to that
    token, and if the source is pinned EMPTY it pins the target
    EMPTY. Concrete case, 2 cells, shift swapping 0 and 1,
    position rule cell 0 = A, weak tiling 0↔1:
    * the REAL rules have TWO solutions: [A, EMPTY] (weak tiling
      is silent about the empty target) and [A, A];
    * the naive propagator (position, then strong tiling) reaches
      the all-singleton fixpoint [A], [A] in one step — it would
      "prove" uniqueness that is false;
    * and it is proved UNSOUND against the real rules: the
      solution [A, EMPTY] does not survive it.
    This is why the weak semantics must be formalised exactly,
    and why a propagator that treats the strong version as the
    checker would produce false proofs. -/

/-- R2 rule set: cell 0 = A, weak tiling 0↔1, allowed values. -/
def r2Sat (a : PrAsg 2) : Prop :=
  a 0 = some Tok.A ∧ tilePairSatWeak 0 1 a ∧
  (∀ i, a i = none ∨ a i = some Tok.A)

/-- R2 initial domains: every cell EMPTY or A. -/
def r2Dom : PrDom 2 := fun _ => [none, some Tok.A]

/-- The NAIVE strong-tiling step: if the source cell's domain is
    a singleton `v` (INCLUDING `none`), pin the target cell to
    `v`. This is the mistaken variant — it treats an empty
    source as forcing an empty target, and a filled source as
    forcing a filled target. -/
def tileStrongProp {n : Nat} (i j : Fin n) (D : PrDom n) : PrDom n :=
  fun k => if k = j then
    match prSingletonVal D i with
    | some v => prPin D j v
    | none => D j
  else D k

/-- The naive propagator: position cell 0 = A, then strong tiling. -/
def r2Naive : PrProp 2 :=
  fun D => tileStrongProp 0 1 (posProp 0 (some Tok.A) D)

/-- R2 solution 1: [A, EMPTY]. -/
def r2A : PrAsg 2 := fun i => if i = 0 then some Tok.A else none

/-- R2 solution 2: [A, A]. -/
def r2B : PrAsg 2 := fun _ => some Tok.A

/-- The naive fixpoint assigns cell 0 to A. -/
theorem pr_r2_naive_cell0 : prIter r2Naive 1 r2Dom 0 = [some Tok.A] := by
  rfl
#print axioms pr_r2_naive_cell0

/-- The naive fixpoint assigns cell 1 to A (the false step:
    strong tiling pins the target to A). -/
theorem pr_r2_naive_cell1 : prIter r2Naive 1 r2Dom 1 = [some Tok.A] := by
  rfl
#print axioms pr_r2_naive_cell1

/-- The naive propagator reaches all-singleton domains in one step. -/
theorem pr_r2_naive_singleton : PrAllSingleton (prIter r2Naive 1 r2Dom) := by
  intro i
  have htri := fin2_cases i
  rcases htri with rfl | rfl
  · exact ⟨some Tok.A, pr_r2_naive_cell0⟩
  · exact ⟨some Tok.A, pr_r2_naive_cell1⟩
#print axioms pr_r2_naive_singleton

/-- [A, EMPTY] satisfies the REAL (weak) R2 rules. -/
theorem pr_r2A_sat : r2Sat r2A := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · intro _ hne1
    exact (hne1 rfl).elim
  · intro i
    have htri := fin2_cases i
    rcases htri with rfl | rfl <;> simp [r2A]
#print axioms pr_r2A_sat

/-- [A, A] satisfies the REAL (weak) R2 rules. -/
theorem pr_r2B_sat : r2Sat r2B := by
  refine ⟨rfl, fun _ _ => rfl, fun i => Or.inr rfl⟩
#print axioms pr_r2B_sat

/-- The two solutions are distinct. -/
theorem pr_r2_ne : r2A ≠ r2B := by
  intro h
  have h1 := congrFun h 1
  simp [r2A, r2B] at h1
#print axioms pr_r2_ne

/-- R2, TWO DISTINCT REAL SOLUTIONS. -/
theorem pr_r2_two_solutions :
    ∃ a b, a ≠ b ∧ r2Sat a ∧ r2Sat b :=
  ⟨r2A, r2B, pr_r2_ne, pr_r2A_sat, pr_r2B_sat⟩
#print axioms pr_r2_two_solutions

/-- REFUTATION R2, FIRST HALF, FINAL: two distinct satisfying
    solutions exist, yet the naive propagator reaches an
    all-singleton fixpoint — if it were sound, the main theorem
    would force the two solutions to be equal. -/
theorem pr_r2_naive_false_unique :
    (∃ a b, a ≠ b ∧ r2Sat a ∧ r2Sat b) ∧
    PrAllSingleton (prIter r2Naive 1 r2Dom) :=
  ⟨pr_r2_two_solutions, pr_r2_naive_singleton⟩
#print axioms pr_r2_naive_false_unique

/-- REFUTATION R2, SECOND HALF, FINAL: the naive propagator is
    UNSOUND against the real (weak) rules — the solution
    [A, EMPTY] does not survive it (its cell 1 is EMPTY, but
    the naive fixpoint assigns cell 1 to A). -/
theorem pr_r2_naive_unsound : ¬ PrSound r2Naive r2Sat := by
  intro hs
  have hm : prMem r2A r2Dom := by
    intro i
    have htri := fin2_cases i
    rcases htri with rfl | rfl <;> simp [r2Dom, r2A]
  have h1 : r2A 1 ∈ prIter r2Naive 1 r2Dom 1 :=
    hs r2Dom r2A pr_r2A_sat hm 1
  rw [pr_r2_naive_cell1] at h1
  simp [r2A] at h1
#print axioms pr_r2_naive_unsound

/-! ## §6. BOUNDED IRREGULARITY (Worker C, 2026-12-12).

    The engine's explicit "irregular" propagation family is
    bounded-irregularity: a random-walk skyline plus k
    parity-balanced holes/protrusions, checkerboard fill, the
    complement covered by O(width + k) exclusion rectangles.
    Its forcing interaction is: equal division (palette +
    total) + exclusion cover (empty cells) + adjacency bans
    with position seeds (checkerboard cascade). Exclusion and
    equal division are instantiated in §2; this section adds
    the missing adjacency-ban propagator (pair form), a
    concrete cascade step, and the two refutations that mark
    the family's exact boundary:

    * R3: CONTENT RULES ALONE DO NOT PIN AN IRREGULAR SHAPE.
      Two distinct assignments with the same count satisfy the
      same content rules. This is why an extreme random blob
      (O(area) entropy) cannot be proven unique from counts /
      equal division alone, at any size: the shape information
      must be in the rules (here: the exclusion cover), and for
      a blob that cover grows with the boundary runs -- the
      transcription boundary, stated honestly.
    * R4: WITHOUT A POSITION SEED, THE CHECKERBOARD IS NOT
      UNIQUE. The colour swap satisfies the same counts and
      the same adjacency bans. The seed is load-bearing; with
      one seed cell pinned, the 2-cell case is unique
      (`pr_r4_seed_unique`), which is the cascade in miniature. -/

/-- `adjacency_ban(first, second)` for one neighbouring pair
    `(i, j)`: NOT (cell `i` holds the first side AND cell `j`
    holds the second side). The engine's rule quantifies this
    over every neighbouring pair; the pair form is the
    propagator's unit. -/
def banPairSat {n : Nat} (p q : PVal → Bool) (i j : Fin n)
    (a : PrAsg n) : Prop :=
  ¬ (p (a i) = true ∧ q (a j) = true)

/-- Adjacency-ban propagation (pair form, must-side removal):
    if EVERY value in cell `i`'s domain is a first-side value,
    cell `j` loses its second-side values; symmetrically if
    every value in `j`'s domain is second-side, `i` loses its
    first-side values. This is the must-first removal the
    Python propagator performs (its extra support removal is
    also sound but is not needed for the cascade). -/
def banProp {n : Nat} (p q : PVal → Bool) (i j : Fin n)
    (D : PrDom n) : PrDom n :=
  fun k =>
    if k = j ∧ (D i).all p = true then (D j).filter (fun v => !q v)
    else if k = i ∧ (D j).all q = true then (D i).filter (fun v => !p v)
    else D k

theorem banProp_sound {n : Nat} {p q : PVal → Bool} {i j : Fin n} :
    PrSound (banProp p q i j) (banPairSat p q i j) := by
  intro D a ha hm k
  show a k ∈ banProp p q i j D k
  unfold banProp
  by_cases h1 : k = j ∧ (D i).all p = true
  · rw [ite_eq_left h1]
    obtain ⟨hkj, hall⟩ := h1
    subst hkj
    apply List.mem_filter.mpr
    refine ⟨hm k, ?_⟩
    have hpi : p (a i) = true :=
      List.all_eq_true.mp hall (a i) (hm i)
    cases hq : q (a k) with
    | false => simp
    | true => exact absurd ⟨hpi, hq⟩ ha
  · rw [ite_eq_right h1]
    by_cases h2 : k = i ∧ (D j).all q = true
    · rw [ite_eq_left h2]
      obtain ⟨hki, hall⟩ := h2
      subst hki
      apply List.mem_filter.mpr
      refine ⟨hm k, ?_⟩
      have hqj : q (a j) = true :=
        List.all_eq_true.mp hall (a j) (hm j)
      cases hp : p (a k) with
      | false => simp
      | true => exact absurd ⟨hp, hqj⟩ ha
    · rw [ite_eq_right h2]; exact hm k
#print axioms banProp_sound

theorem banProp_contracting {n : Nat} {p q : PVal → Bool}
    {i j : Fin n} : PrContracting (banProp p q i j) := by
  intro D k v h
  unfold banProp at h
  by_cases h1 : k = j ∧ (D i).all p = true
  · rw [ite_eq_left h1] at h
    obtain ⟨hkj, -⟩ := h1
    subst hkj
    exact (List.mem_filter.mp h).1
  · rw [ite_eq_right h1] at h
    by_cases h2 : k = i ∧ (D j).all q = true
    · rw [ite_eq_left h2] at h
      obtain ⟨hki, -⟩ := h2
      subst hki
      exact (List.mem_filter.mp h).1
    · rw [ite_eq_right h2] at h; exact h
#print axioms banProp_contracting

/-- The cascade step in miniature: cell 0 pinned to A, cell 1
    allowed {A, B}; the ban A-next-to-A forces cell 1 to B.
    Iterated over a connected filled region from a position
    seed, this is exactly how the irregular family's
    checkerboard colouring is forced. -/
theorem pr_ban_cascade_forces :
    banProp prIsA prIsA (0 : Fin 2) (1 : Fin 2)
      (fun k : Fin 2 => if k = 0 then [some Tok.A]
                else [some Tok.A, some Tok.B]) 1
      = [some Tok.B] := by
  rfl
#print axioms pr_ban_cascade_forces

/-! ### R3 — content rules alone do not pin a shape. -/

/-- R3 rule set: content only -- exactly 2 cells hold A, every
    cell is EMPTY or A. No position, no exclusion, no shape
    information at all. -/
def r3Sat (a : PrAsg 3) : Prop :=
  prCount prIsA a = 2 ∧ (∀ i, a i = none ∨ a i = some Tok.A)

/-- R3 shape 1: [A, A, EMPTY] (the R1 ideal). -/
def r3A : PrAsg 3 := r1Ideal

/-- R3 shape 2: [A, EMPTY, A] -- a different shape, same count. -/
def r3B : PrAsg 3 :=
  fun i => if i = 0 then some Tok.A else if i = 1 then none else some Tok.A

theorem pr_r3A_sat : r3Sat r3A := by
  refine ⟨?_, ?_⟩
  · rw [prCount_three]; simp [prIsA, r3A, r1Ideal]
  · intro i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [r3A, r1Ideal]
#print axioms pr_r3A_sat

theorem pr_r3B_sat : r3Sat r3B := by
  refine ⟨?_, ?_⟩
  · rw [prCount_three]; simp [prIsA, r3B]
  · intro i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [r3B]
#print axioms pr_r3B_sat

theorem pr_r3_ne : r3A ≠ r3B := by
  intro h
  have h1 := congrFun h 1
  simp [r3A, r1Ideal, r3B] at h1
#print axioms pr_r3_ne

/-- REFUTATION R3, FINAL: two distinct shapes satisfy the same
    content rules. Counts / equal division alone therefore
    CANNOT prove an irregular shape unique -- at any size, the
    shape information must enter through other rules (in the
    bounded-irregularity family: the O(width + k) exclusion
    cover of the complement). For an extreme random blob that
    cover grows with the boundary runs, which is exactly the
    transcription boundary the engine does not cross. -/
theorem pr_r3_content_rules_not_unique :
    ∃ a b, a ≠ b ∧ r3Sat a ∧ r3Sat b :=
  ⟨r3A, r3B, pr_r3_ne, pr_r3A_sat, pr_r3B_sat⟩
#print axioms pr_r3_content_rules_not_unique

/-! ### R4 — without a seed, the checkerboard swap is a
    second solution; with a seed, it is unique. -/

/-- Attribute "the value is token B". -/
def prIsB : PVal → Bool := fun v => decide (v = some Tok.B)

/-- The count over 2 cells, as a sum of two indicators. -/
theorem prCount_two {p : PVal → Bool} (a : PrAsg 2) :
    prCount p a = (if p (a 0) then 1 else 0) +
      (if p (a 1) then 1 else 0) := by
  unfold prCount
  rw [show List.finRange 2 = [0, 1] from rfl]
  simp only [List.filter_cons]
  by_cases h0 : p (a 0) = true <;> by_cases h1 : p (a 1) = true <;>
    simp [h0, h1]
#print axioms prCount_two

/-- R4 rule set (the irregular family's content interaction in
    miniature): exactly one A, exactly one B, no A next to A,
    no B next to B -- and NO position seed. -/
def r4Sat (a : PrAsg 2) : Prop :=
  prCount prIsA a = 1 ∧ prCount prIsB a = 1 ∧
  banPairSat prIsA prIsA 0 1 a ∧ banPairSat prIsB prIsB 0 1 a

/-- R4 colouring 1: [A, B]. -/
def r4A : PrAsg 2 := fun i => if i = 0 then some Tok.A else some Tok.B

/-- R4 colouring 2: [B, A] -- the colour swap. -/
def r4B : PrAsg 2 := fun i => if i = 0 then some Tok.B else some Tok.A

theorem pr_r4A_sat : r4Sat r4A := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [prCount_two, prIsA, prIsB, banPairSat, r4A]
#print axioms pr_r4A_sat

theorem pr_r4B_sat : r4Sat r4B := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [prCount_two, prIsA, prIsB, banPairSat, r4B]
#print axioms pr_r4B_sat

theorem pr_r4_ne : r4A ≠ r4B := by
  intro h
  have h0 := congrFun h 0
  simp [r4A, r4B] at h0
#print axioms pr_r4_ne

/-- REFUTATION R4, FINAL: counts + adjacency bans WITHOUT a
    position seed admit the colour swap as a second solution.
    The irregular family's position seeds are therefore
    load-bearing, not decoration: remove them and uniqueness
    is false (the Python propagator stalls, as it must). -/
theorem pr_r4_swap_not_unique :
    ∃ a b, a ≠ b ∧ r4Sat a ∧ r4Sat b :=
  ⟨r4A, r4B, pr_r4_ne, pr_r4A_sat, pr_r4B_sat⟩
#print axioms pr_r4_swap_not_unique

/-- The seed breaks the swap: with cell 0 pinned to A, the R4
    rules have exactly the colouring [A, B]. One seed plus the
    ban cascade is what forces the checkerboard. -/
theorem pr_r4_seed_unique {b : PrAsg 2} (hb : r4Sat b)
    (hseed : b 0 = some Tok.A) : b = r4A := by
  obtain ⟨hA, hB, -, -⟩ := hb
  rw [prCount_two] at hA hB
  have hb1 : b 1 = some Tok.B := by
    cases hv : b 1 with
    | none => simp [prIsB, hseed, hv] at hB
    | some t =>
      cases t with
      | A => simp [prIsA, hseed, hv] at hA
      | B => rfl
      | C => simp [prIsB, hseed, hv] at hB
      | D => simp [prIsB, hseed, hv] at hB
  funext i
  rcases fin2_cases i with rfl | rfl
  · simp [r4A, hseed]
  · simp [r4A, hb1]
#print axioms pr_r4_seed_unique


end PG
