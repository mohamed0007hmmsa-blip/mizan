/-
  UnboundedEngine.lean — ALL-SIZES induction layer for the engine
  (محرك), 2026-12-18.

  Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`,
  no `native_decide`. Main theorems carry `#print axioms`.

  WHAT THIS ADDS over the existing files (checked first):
  * Propagation.lean proves uniqueness from a BOUNDED iteration
    `prIter P k` reaching singletons, for abstract `Fin n`. It does
    not model the Rust fixpoint loop (`loop { changed = false;
    for each rule { changed |= prop_one } ; if !changed break }`
    in rust/crates/engine-uniqueness/src/propagate.rs), its
    `changed` flag, or WHY that loop terminates.
  * Uniqueness.lean is exhaustive enumeration (2^n): small grids.
  * EvaluationSoundness.lean grades abstract (total, mismatch)
    counts, not actual cell lists of a `w × h` grid.
  * Infinitude.lean proves the task SPACE is infinite.
  This file adds the missing ALL-SIZES layer, quantified over
  every finite `w, h` (cells `n = w * h`, no bound anywhere),
  with induction on cells / rows / rule lists / loop iterations:

  §1 GENERATOR (witness-first, mirroring
     rust/crates/engine-generation/src/drawing.rs: ideal is
     constructed first, rules are DERIVED from it —
     `derive_count_rule` reads the count off the drawing,
     `derive_position_rule` reads a filled cell's token,
     `derive_exclusion_rule` only accepts an all-empty rectangle,
     `derive_equal_division_rule` only accepts equal counts).
     Model: a `Derived ideal rule` predicate whose constructors
     are exactly those derivation conditions (count / equal
     division / position / exclusion / symmetry / adjacency ban /
     adjacency require / weak tiling, pair-list form). THEOREM:
     for every `w h`, every ideal of length `w*h`, and every rule
     list derived from it, the ideal satisfies every rule
     (induction on the rule list; count correctness by induction
     on the cell list, reconciling the recursive count with the
     filter-length count the Rust derivation computes; row-built
     ideals by induction on rows).
     HONEST ABSTRACTION: `Derived` is the specification of what
     the Rust `derive_*` functions guarantee by construction.
     That the Rust code really only emits `Derived` rules is a
     correspondence claim, TESTED (equivalence batteries), not
     proved here. No theorem in this file mentions the Rust
     binary; see §4.

  §2 PROPAGATION FIXPOINT (mirroring propagate.rs `fixpoint` +
     `prove_unique`): a step returns `(newDomains, changed)`,
     exactly Rust's shape. Named premises, each mirroring a Rust
     fact: Sound (a step only removes values no satisfying
     drawing holds — `restrict` intersects with a mask derived
     from a rule), MeasureContracting (`changed = true` only
     when some domain strictly shrank under intersection, so the
     total domain-value count — the measure — strictly drops;
     `changed = false` means domains unchanged). The measure
     premise is grounded in §2.1: filtering a domain never grows
     it and strictly shrinks it when a value is removed
     (induction on the domain list), and one strictly-shrunk cell
     with no cell growing strictly drops the total measure
     (induction on cells). THEOREMS, for every `w h`:
     termination — the loop is stable within `measure + 1`
     iterations, the measure strictly decreases at every
     changing iteration; soundness is preserved through every
     iteration (induction on iterations); certified full
     assignment (all-singleton fixpoint, reconstruction
     satisfying the rules and agreeing with the ideal — exactly
     `prove_unique`'s acceptance condition) ⇒ the ideal is the
     UNIQUE satisfying drawing on all `w*h` cells; an emptied
     domain (Rust "contradiction") soundly means no solution.

  §3 VERDICT / SCORING (mirroring engine-verify verify.rs:
     verdict 1 iff all rules satisfied and, on a unique task,
     the drawing IS the ideal, with form issues gating the
     text path; content_error_rate = mismatched / total):
     mismatch count over actual cell lists. THEOREMS, for every
     `w h`: the exact ideal scores verdict 1; any reply
     differing in ≥ 1 cell scores verdict 0; mismatch count 0
     iff the drawings are equal; at fixed positive total the
     error rate strictly increases with mismatch count, totals
     arbitrary.

  §4 REFUTATIONS / BOUNDARIES (mandatory):
     * Finite but unbounded, stated precisely: every task has
       finitely many cells (`w*h`, a Nat — an infinite grid is
       not a task), yet no bound B caps all tasks: for every B
       some task has more than B cells. "Unbounded size" is
       `∀ B, ∃ task, B < cells`, never an infinite task.
     * Soundness ≠ completeness: a sound, measure-contracting
       propagator can stall at a non-singleton fixpoint on a
       task whose solution IS unique (witness below; Rust
       analogue: percentage/mixed are not propagated, probing
       is capped at 25 cells / 4000 probes — "stalled" is
       reported, never guessed). Certification may fail; it
       may not lie.
     * Derived rules alone do not imply uniqueness (count rule
       witness): ideal correctness (§1) and uniqueness (§2
       certification) are separate properties.
     * The premises are load-bearing: drop Sound and a
       singleton "certificate" can pin the wrong drawing while
       two solutions exist; drop the measure decrease and a
       forever-`changed` loop never stabilises.
     * Zero-size boundary: at total 0 the verdict is vacuous
       and strict error-rate monotonicity fails — Rust
       `propagate` panics on non-positive size; headline tasks
       require `w, h > 0`.
     * Model ≠ Rust binary: everything here is about the model
       under its named premises. Rust↔model correspondence is
       tested, not proven, and remains an open obligation.
-/

namespace UnboundedEngine

/-! ## §0. Values and drawings.

    A cell value is EMPTY (`none`) or a (colour-id, symbol-id)
    token. Ids are `Nat`, so the alphabet is unbounded too —
    no theorem depends on a fixed palette size. A drawing of a
    `w × h` grid is its flattened cell list, length `w * h`. -/

abbrev Val := Option (Nat × Nat)
abbrev Drawing := List Val

/-- Recursive count of cells satisfying attribute `p`
    (the checker's count, by induction on the cell list). -/
def countAttr (p : Val → Bool) : Drawing → Nat
  | [] => 0
  | v :: vs => (if p v then 1 else 0) + countAttr p vs

/-- The recursive count equals the filter-length count — the
    form a derivation reading the finished drawing computes
    (Rust `count_by_color` / `count_by_symbol` iterate cells).
    Induction on the cell list: holds at every size. -/
theorem countAttr_eq_filter_length (p : Val → Bool) :
    ∀ d : Drawing, countAttr p d = (d.filter p).length
  | [] => rfl
  | v :: vs => by
      have ih := countAttr_eq_filter_length p vs
      by_cases hv : p v = true
      · simp [countAttr, hv, ih]; omega
      · have hvf : p v = false := by
          cases h : p v with
          | false => rfl
          | true => exact absurd h hv
        simp [countAttr, hvf, ih]
#print axioms countAttr_eq_filter_length

/-- Count over appended drawings adds (row-wise counting). -/
theorem countAttr_append (p : Val → Bool) :
    ∀ xs ys : Drawing,
      countAttr p (xs ++ ys) = countAttr p xs + countAttr p ys
  | [], ys => by simp [countAttr]
  | v :: vs, ys => by
      have ih := countAttr_append p vs ys
      simp only [List.cons_append, countAttr, ih]
      omega
#print axioms countAttr_append

/-! ## §1. Generator: ideal first, rules derived from it. -/

/-- Does cell `i` of `d` hold a value satisfying `p`?
    Out-of-range cells satisfy nothing. -/
def cellAttr (p : Val → Bool) (d : Drawing) (i : Nat) : Bool :=
  match d[i]? with
  | some v => p v
  | none => false

/-- The rule family, pair-list form for the relational rules
    (the engine quantifies symmetry / tiling / adjacency over
    the grid's pairs; the pair list is that quantification,
    for any grid size). -/
inductive Rule where
  | countEq (p : Val → Bool) (k : Nat)
  | equalDivision (p q : Val → Bool) (m : Nat)
  | position (i : Nat) (v : Val)
  | exclusion (i : Nat)
  | symmetry (pairs : List (Nat × Nat))
  | adjacencyBan (p q : Val → Bool) (pairs : List (Nat × Nat))
  | adjacencyRequire (p q : Val → Bool) (pairs : List (Nat × Nat))
  | tilingWeak (pairs : List (Nat × Nat))

/-- Rule satisfaction (checker semantics; tiling is WEAK:
    a filled source with an empty shifted cell is not a
    violation — cf. Propagation.lean R2). -/
def Satisfies (r : Rule) (d : Drawing) : Prop :=
  match r with
  | .countEq p k => countAttr p d = k
  | .equalDivision p q m => countAttr p d = m ∧ countAttr q d = m
  | .position i v => d[i]? = some v
  | .exclusion i => d[i]? = some none
  | .symmetry pairs =>
      ∀ pr ∈ pairs, pr.1 < d.length ∧ pr.2 < d.length ∧
        d[pr.1]? = d[pr.2]?
  | .adjacencyBan p q pairs =>
      ∀ pr ∈ pairs,
        ¬ (cellAttr p d pr.1 = true ∧ cellAttr q d pr.2 = true)
  | .adjacencyRequire p q pairs =>
      ∀ pr ∈ pairs,
        cellAttr p d pr.1 = true → cellAttr q d pr.2 = true
  | .tilingWeak pairs =>
      ∀ pr ∈ pairs, ∀ t s,
        d[pr.1]? = some (some t) → d[pr.2]? = some (some s) → t = s

/-- `Derived ideal r`: rule `r` was derived FROM the finished
    ideal, constructor by constructor mirroring the Rust
    derivation functions' acceptance conditions:
    count reads the ideal's own count; equal division is only
    emitted when both counts already equal `m`; position reads
    the token actually at that cell; exclusion is only emitted
    over cells actually empty; symmetry / ban / require /
    tiling are only emitted for pair sets the ideal already
    respects. This predicate is the specification; that Rust
    emits only such rules is tested, not proved (§4). -/
inductive Derived (ideal : Drawing) : Rule → Prop where
  | count (p : Val → Bool) :
      Derived ideal (.countEq p (countAttr p ideal))
  | equalDiv (p q : Val → Bool) (m : Nat)
      (hp : countAttr p ideal = m) (hq : countAttr q ideal = m) :
      Derived ideal (.equalDivision p q m)
  | position (i : Nat) (v : Val) (h : ideal[i]? = some v) :
      Derived ideal (.position i v)
  | exclusion (i : Nat) (h : ideal[i]? = some none) :
      Derived ideal (.exclusion i)
  | symmetry (pairs : List (Nat × Nat))
      (h : ∀ pr ∈ pairs, pr.1 < ideal.length ∧
        pr.2 < ideal.length ∧ ideal[pr.1]? = ideal[pr.2]?) :
      Derived ideal (.symmetry pairs)
  | ban (p q : Val → Bool) (pairs : List (Nat × Nat))
      (h : ∀ pr ∈ pairs,
        ¬ (cellAttr p ideal pr.1 = true ∧
           cellAttr q ideal pr.2 = true)) :
      Derived ideal (.adjacencyBan p q pairs)
  | require (p q : Val → Bool) (pairs : List (Nat × Nat))
      (h : ∀ pr ∈ pairs,
        cellAttr p ideal pr.1 = true →
        cellAttr q ideal pr.2 = true) :
      Derived ideal (.adjacencyRequire p q pairs)
  | tiling (pairs : List (Nat × Nat))
      (h : ∀ pr ∈ pairs, ∀ t s,
        ideal[pr.1]? = some (some t) →
        ideal[pr.2]? = some (some s) → t = s) :
      Derived ideal (.tilingWeak pairs)

/-- One derived rule holds of the ideal it was derived from. -/
theorem ideal_satisfies_derived {ideal : Drawing} {r : Rule}
    (h : Derived ideal r) : Satisfies r ideal := by
  cases h <;> simp only [Satisfies] <;> first | assumption | exact ⟨by assumption, by assumption⟩
#print axioms ideal_satisfies_derived

/-- The count rule as Rust derives it: `n` computed by
    iterating the finished drawing (filter-length form).
    It is a derived rule, hence satisfied — at every size,
    by the cell-list induction above. -/
def deriveCountRule (p : Val → Bool) (ideal : Drawing) : Rule :=
  .countEq p (ideal.filter p).length

theorem deriveCountRule_derived (p : Val → Bool) (ideal : Drawing) :
    Derived ideal (deriveCountRule p ideal) := by
  unfold deriveCountRule
  rw [← countAttr_eq_filter_length]
  exact Derived.count p
#print axioms deriveCountRule_derived

/-- Position rules derived for a list of seed cells (Rust
    `prop_position_rules`): each reads the ideal's token at
    that cell. Every derived seed rule is satisfied, by
    induction on the seed list — any number of seeds, any size. -/
def derivePositionRules (ideal : Drawing) (seeds : List Nat) :
    List Rule :=
  seeds.map (fun i => .position i (ideal[i]?.getD none))

theorem derivePositionRules_all_derived (ideal : Drawing) :
    ∀ seeds : List Nat, (∀ i ∈ seeds, i < ideal.length) →
      ∀ r ∈ derivePositionRules ideal seeds, Derived ideal r
  | [], _, r, hr => by simp [derivePositionRules] at hr
  | i :: seeds, hlt, r, hr => by
      have hi : i < ideal.length := hlt i (by simp)
      have hget : ideal[i]? = some (ideal[i]?.getD none) := by
        cases h : ideal[i]? with
        | none =>
            rw [List.getElem?_eq_none_iff] at h
            omega
        | some v => simp
      simp only [derivePositionRules, List.map_cons, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact Derived.position i _ hget
      · exact derivePositionRules_all_derived ideal seeds
          (fun j hj => hlt j (List.mem_cons_of_mem i hj)) r hr
#print axioms derivePositionRules_all_derived

/-- Exclusion rules derived for a list of cells (an exclusion
    rectangle flattened): only emitted where the ideal is
    actually empty, hence satisfied. Induction on the cell list. -/
theorem exclusion_rules_all_satisfied (ideal : Drawing) :
    ∀ cells : List Nat, (∀ i ∈ cells, ideal[i]? = some none) →
      ∀ r ∈ cells.map Rule.exclusion, Satisfies r ideal
  | [], _, r, hr => by simp at hr
  | i :: cells, hempty, r, hr => by
      simp only [List.map_cons, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hempty i (by simp)
      · exact exclusion_rules_all_satisfied ideal cells
          (fun j hj => hempty j (List.mem_cons_of_mem i hj)) r hr
#print axioms exclusion_rules_all_satisfied

/-- MAIN GENERATOR THEOREM, ALL SIZES: for every width `w`,
    height `h`, ideal of exactly `w * h` cells, and every rule
    list derived from that ideal, the ideal satisfies every
    rule. No bound on `w`, `h`, the rule list, or the alphabet.
    Induction on the rule list. -/
theorem generator_ideal_correct_all_sizes
    (w h : Nat) (ideal : Drawing) (rules : List Rule)
    (_hlen : ideal.length = w * h)
    (hderived : ∀ r ∈ rules, Derived ideal r) :
    ∀ r ∈ rules, Satisfies r ideal := by
  induction rules with
  | nil => intro r hr; simp at hr
  | cons r rs ih =>
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ideal_satisfies_derived (hderived s (by simp))
      · exact ih (fun t ht => hderived t (List.mem_cons_of_mem r ht)) s hs
#print axioms generator_ideal_correct_all_sizes

/-! ### Row-built ideals: induction on rows. -/

/-- Flatten rows into the cell list. -/
def flattenRows : List Drawing → Drawing
  | [] => []
  | row :: rows => row ++ flattenRows rows

/-- `h` rows of width `w` flatten to exactly `h * w` cells,
    for all `w h` (induction on rows). -/
theorem flattenRows_length (w : Nat) :
    ∀ rows : List Drawing, (∀ row ∈ rows, row.length = w) →
      (flattenRows rows).length = rows.length * w
  | [], _ => by simp [flattenRows]
  | row :: rows, hrow => by
      have ih := flattenRows_length w rows
        (fun r hr => hrow r (List.mem_cons_of_mem row hr))
      have hlen : row.length = w := hrow row (by simp)
      simp only [flattenRows, List.length_append, List.length_cons,
        ih, hlen, Nat.succ_mul]
      omega
#print axioms flattenRows_length

/-- A generated task: witness-first pair (ideal, derived rules)
    on a `w × h` grid. Finiteness is in the type: `w`, `h` are
    Nats and the ideal is a list — there is no infinite task. -/
structure GeneratedTask where
  w : Nat
  h : Nat
  ideal : Drawing
  rules : List Rule
  hlen : ideal.length = w * h
  hderived : ∀ r ∈ rules, Derived ideal r

/-- Every generated task's ideal satisfies its rules, at
    whatever (finite, unbounded) size it was generated. -/
theorem generatedTask_ideal_satisfies (t : GeneratedTask) :
    ∀ r ∈ t.rules, Satisfies r t.ideal :=
  generator_ideal_correct_all_sizes t.w t.h t.ideal t.rules
    t.hlen t.hderived
#print axioms generatedTask_ideal_satisfies

/-- Tasks exist at every size (constant ideal + its derived
    count rule): the generator's size parameter is genuinely
    unbounded, not capped by the proof. -/
def taskOfSize (w h : Nat) : GeneratedTask where
  w := w
  h := h
  ideal := List.replicate (w * h) (some (0, 0))
  rules := [deriveCountRule (fun v => decide (v = some (0, 0)))
    (List.replicate (w * h) (some (0, 0)))]
  hlen := by simp
  hderived := by
    intro r hr
    simp only [List.mem_singleton] at hr
    rw [hr]
    exact deriveCountRule_derived _ _
#print axioms taskOfSize

/-! ## §2. Propagation fixpoint, mirroring the Rust loop.

    Cells are indexed by `Nat`; only the first `n = w * h`
    matter. Domains: one value list per cell. A step returns
    `(domains, changed)` — Rust `prop_one` / `restrict` shape:
    `changed` is the OR over all restrictions in the pass. -/

abbrev Dom := Nat → List Val
abbrev Asg := Nat → Val
abbrev Step := Dom → Dom × Bool

/-- Assignment lies in domains on the first `n` cells. -/
def Mem (n : Nat) (a : Asg) (D : Dom) : Prop :=
  ∀ i, i < n → a i ∈ D i

/-- SOUND step (named premise): satisfying assignments survive.
    Rust ground: `restrict` intersects a domain with a mask of
    values the rule still permits, removing only values no
    satisfying drawing can hold. Per-rule soundness of the
    concrete Rust propagators is the correspondence obligation
    (Propagation.lean proves it for the modelled rule kinds). -/
def Sound (n : Nat) (P : Step) (Sat : Asg → Prop) : Prop :=
  ∀ D a, Sat a → Mem n a D → Mem n a (P D).1

/-- Total domain values over the first `n` cells: the
    termination measure. Induction on cells. -/
def measure : Nat → Dom → Nat
  | 0, _ => 0
  | n + 1, D => (D n).length + measure n D

/-- MEASURE-CONTRACTING step (named premise, Rust ground in
    §2.1): `changed = false` means no domain moved;
    `changed = true` means some domain strictly shrank under
    intersection and none grew, so the measure strictly drops.
    This is exactly what `restrict` returning `true` (new mask
    ≠ old, a strict subset) plus intersection-only updates give. -/
def MeasureContracting (n : Nat) (P : Step) : Prop :=
  ∀ D, ((P D).2 = false → (P D).1 = D) ∧
       ((P D).2 = true → measure n (P D).1 < measure n D)

/-! ### §2.1 Grounding the measure premise in `restrict`.

    Rust `restrict(idx, mask)`: new domain = old ∩ mask.
    Modelled as filtering the domain list by a mask predicate. -/

/-- Filtering never grows a domain (induction on the list). -/
theorem filter_length_le (p : Val → Bool) :
    ∀ l : List Val, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | v :: vs => by
      have ih := filter_length_le p vs
      by_cases hv : p v = true
      · simp [hv]; omega
      · have hvf : p v = false := by
          cases h : p v with
          | false => rfl
          | true => exact absurd h hv
        simp [hvf]; omega
#print axioms filter_length_le

/-- Filtering strictly shrinks a domain when it removes a
    value (induction on the list). -/
theorem filter_length_lt_of_removed (p : Val → Bool) :
    ∀ l : List Val, (∃ v ∈ l, p v = false) →
      (l.filter p).length < l.length
  | [], h => by obtain ⟨v, hv, -⟩ := h; simp at hv
  | v :: vs, h => by
      obtain ⟨u, hu, hpu⟩ := h
      by_cases hv : p v = true
      · have hrest : ∃ x ∈ vs, p x = false := by
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · rw [hv] at hpu; exact absurd hpu (by decide)
          · exact ⟨u, hu, hpu⟩
        have ih := filter_length_lt_of_removed p vs hrest
        simp [hv]; omega
      · have hvf : p v = false := by
          cases h' : p v with
          | false => rfl
          | true => exact absurd h' hv
        have hle := filter_length_le p vs
        simp [hvf]; omega
#print axioms filter_length_lt_of_removed

/-- If filtering changed the list, it removed a value. -/
theorem filter_ne_imp_removed {p : Val → Bool} {l : List Val}
    (h : l.filter p ≠ l) : ∃ v ∈ l, p v = false := by
  by_cases hex : ∃ v ∈ l, p v = false
  · exact hex
  · exfalso
    apply h
    rw [List.filter_eq_self]
    intro v hv
    by_cases hp : p v = true
    · exact hp
    · exfalso
      apply hex
      refine ⟨v, hv, ?_⟩
      cases h' : p v with
      | false => rfl
      | true => exact absurd h' hp
#print axioms filter_ne_imp_removed

/-- Pointwise non-growth ⇒ measure non-growth (induction on cells). -/
theorem measure_le_of_pointwise :
    ∀ (n : Nat) (D D' : Dom),
      (∀ i, i < n → (D' i).length ≤ (D i).length) →
      measure n D' ≤ measure n D
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, D, D', h => by
      have ih := measure_le_of_pointwise n D D'
        (fun i hi => h i (by omega))
      have hn := h n (by omega)
      simp only [measure]
      omega
#print axioms measure_le_of_pointwise

/-- Pointwise non-growth + one strictly-shrunk cell ⇒ measure
    strictly drops (induction on cells). This is the arithmetic
    heart of Rust's `changed` flag: one `restrict` returning
    `true` in a pass of intersections strictly drops the total. -/
theorem measure_lt_of_pointwise_exists :
    ∀ (n : Nat) (D D' : Dom),
      (∀ i, i < n → (D' i).length ≤ (D i).length) →
      (∃ j, j < n ∧ (D' j).length < (D j).length) →
      measure n D' < measure n D
  | 0, _, _, _, h => by obtain ⟨j, hj, -⟩ := h; omega
  | n + 1, D, D', hle, hex => by
      obtain ⟨j, hj, hstrict⟩ := hex
      have hle_n := measure_le_of_pointwise n D D'
        (fun i hi => hle i (by omega))
      have hn := hle n (by omega)
      simp only [measure]
      by_cases hjn : j = n
      · subst hjn; omega
      · have hj' : j < n := by omega
        have ih := measure_lt_of_pointwise_exists n D D'
          (fun i hi => hle i (by omega)) ⟨j, hj', hstrict⟩
        omega
#print axioms measure_lt_of_pointwise_exists

/-- A single-cell `restrict` step, Rust-shaped: intersect cell
    `j`'s domain with a mask, report whether it changed. -/
def restrictStep (j : Nat) (mask : Val → Bool) (D : Dom) :
    Dom × Bool :=
  (fun i => if i = j then (D i).filter mask else D i,
   decide ((D j).filter mask ≠ D j))

/-- `restrict` with `changed = true` strictly drops the
    measure, at every grid size containing cell `j`. Together
    with §2.1 this grounds `MeasureContracting` for any pass
    composed of intersections: changed ⇒ some cell shrank,
    no cell grew. -/
theorem restrictStep_measure_lt {n j : Nat} (hj : j < n)
    (mask : Val → Bool) (D : Dom)
    (hchanged : (restrictStep j mask D).2 = true) :
    measure n (restrictStep j mask D).1 < measure n D := by
  have hne : (D j).filter mask ≠ D j := by
    have h := hchanged
    simp only [restrictStep, decide_eq_true_eq] at h
    exact h
  apply measure_lt_of_pointwise_exists n D _ _ ⟨j, hj, ?_⟩
  · intro i _
    by_cases hi : i = j
    · subst hi
      simp only [restrictStep, ite_true]
      exact filter_length_le mask (D i)
    · simp only [restrictStep]
      rw [ite_eq_right hi]
      exact Nat.le_refl _
  · simp only [restrictStep, ite_true]
    exact filter_length_lt_of_removed mask (D j)
      (filter_ne_imp_removed hne)
#print axioms restrictStep_measure_lt

/-! ### §2.2 The fixpoint loop and its termination.

    `runLoop P fuel D` mirrors Rust `fixpoint()`: pass over all
    rules; if nothing changed, stop; else repeat. `fuel` is
    the iteration budget (Rust probing has an explicit budget;
    the main loop's budget is implicit in the measure). -/

def runLoop (P : Step) : Nat → Dom → Dom
  | 0, D => D
  | fuel + 1, D =>
      if (P D).2 then runLoop P fuel (P D).1 else (P D).1

/-- Every changing iteration strictly decreases the measure. -/
theorem step_measure_decreases {n : Nat} {P : Step}
    (hc : MeasureContracting n P) (D : Dom)
    (hchanged : (P D).2 = true) :
    measure n (P D).1 < measure n D :=
  (hc D).2 hchanged
#print axioms step_measure_decreases

/-- TERMINATION, ALL SIZES: with fuel exceeding the initial
    measure, the loop reaches a stable fixpoint
    (`changed = false`) — for every `n = w * h`, every step
    satisfying the measure premise. Induction on iterations:
    each changing pass drops the measure, so at most
    `measure D` changing passes can occur. -/
theorem runLoop_stable_of_fuel {n : Nat} {P : Step}
    (hc : MeasureContracting n P) :
    ∀ (fuel : Nat) (D : Dom), measure n D < fuel →
      (P (runLoop P fuel D)).2 = false
  | 0, D, hfuel => by
      have : measure n D < 0 := hfuel
      omega
  | fuel + 1, D, hfuel => by
      by_cases hchanged : (P D).2 = true
      · have hdec := step_measure_decreases hc D hchanged
        have hrun : runLoop P (fuel + 1) D = runLoop P fuel (P D).1 := by
          simp [runLoop, hchanged]
        rw [hrun]
        exact runLoop_stable_of_fuel hc fuel (P D).1 (by omega)
      · have hfalse : (P D).2 = false := by
          cases h : (P D).2 with
          | false => rfl
          | true => exact absurd h hchanged
        have hsame : (P D).1 = D := (hc D).1 hfalse
        have hrun : runLoop P (fuel + 1) D = D := by
          simp [runLoop, hfalse, hsame]
        rw [hrun]
        exact hfalse
#print axioms runLoop_stable_of_fuel

/-- The loop never grows the measure (induction on iterations). -/
theorem runLoop_measure_le {n : Nat} {P : Step}
    (hc : MeasureContracting n P) :
    ∀ (fuel : Nat) (D : Dom),
      measure n (runLoop P fuel D) ≤ measure n D
  | 0, D => Nat.le_refl _
  | fuel + 1, D => by
      by_cases hchanged : (P D).2 = true
      · have hdec := step_measure_decreases hc D hchanged
        have ih := runLoop_measure_le hc fuel (P D).1
        have hrun : runLoop P (fuel + 1) D = runLoop P fuel (P D).1 := by
          simp [runLoop, hchanged]
        rw [hrun]; omega
      · have hfalse : (P D).2 = false := by
          cases h : (P D).2 with
          | false => rfl
          | true => exact absurd h hchanged
        have hsame : (P D).1 = D := (hc D).1 hfalse
        have hrun : runLoop P (fuel + 1) D = D := by
          simp [runLoop, hfalse, hsame]
        rw [hrun]
        exact Nat.le_refl _
#print axioms runLoop_measure_le

/-- Soundness is preserved through every iteration: a
    satisfying assignment in the initial domains is still in
    the fixpoint domains (induction on iterations). -/
theorem runLoop_sound_mem {n : Nat} {P : Step} {Sat : Asg → Prop}
    (hs : Sound n P Sat) :
    ∀ (fuel : Nat) (D : Dom) (a : Asg),
      Sat a → Mem n a D → Mem n a (runLoop P fuel D)
  | 0, _, _, _, hm => hm
  | fuel + 1, D, a, ha, hm => by
      have hstep : Mem n a (P D).1 := hs D a ha hm
      by_cases hchanged : (P D).2 = true
      · have hrun : runLoop P (fuel + 1) D = runLoop P fuel (P D).1 := by
          simp [runLoop, hchanged]
        rw [hrun]
        exact runLoop_sound_mem hs fuel (P D).1 a ha hstep
      · have hfalse : (P D).2 = false := by
          cases h : (P D).2 with
          | false => rfl
          | true => exact absurd h hchanged
        have hrun : runLoop P (fuel + 1) D = (P D).1 := by
          simp [runLoop, hfalse]
        rw [hrun]
        exact hstep
#print axioms runLoop_sound_mem

/-- Certified full assignment: every cell domain is the
    singleton of the reconstruction `c` (Rust "proven":
    `domains.iter().all(|d| d.popcount() == 1)` plus
    `reconstruction()`). -/
def Certified (n : Nat) (D : Dom) (c : Asg) : Prop :=
  ∀ i, i < n → D i = [c i]

/-- MAIN UNIQUENESS THEOREM, ALL SIZES: for every `w h`, if
    the fixpoint (run with fuel `measure + 1`, which §2.2
    proves reaches stability) certifies a full assignment `c`
    that satisfies the rules and agrees with the ideal on all
    cells — exactly Rust `prove_unique`'s acceptance condition
    (reconstruction satisfies ALL rules AND equals the ideal,
    else "stalled") — then every satisfying assignment in the
    initial domains equals the ideal on all `w * h` cells.
    The ideal is the unique solution, at any size. -/
theorem certified_unique_all_sizes
    (w h : Nat) {P : Step} {Sat : Asg → Prop}
    {ideal c : Asg} {D0 : Dom}
    (hs : Sound (w * h) P Sat)
    (_hc : MeasureContracting (w * h) P)
    (_hidealSat : Sat ideal)
    (hcert : Certified (w * h)
      (runLoop P (measure (w * h) D0 + 1) D0) c)
    (_hcSat : Sat c)
    (hcIdeal : ∀ i, i < w * h → c i = ideal i)
    {b : Asg} (hbSat : Sat b) (hbMem : Mem (w * h) b D0) :
    ∀ i, i < w * h → b i = ideal i := by
  intro i hi
  have hbFinal : Mem (w * h) b
      (runLoop P (measure (w * h) D0 + 1) D0) :=
    runLoop_sound_mem hs _ D0 b hbSat hbMem
  have hmem := hbFinal i hi
  rw [hcert i hi] at hmem
  simp only [List.mem_singleton] at hmem
  rw [hmem, hcIdeal i hi]
#print axioms certified_unique_all_sizes

/-- Exactly-one form: under the same conditions there is a
    solution (the ideal) and every solution in the initial
    domains agrees with it on every cell. Initial domains in
    Rust are full (`{EMPTY} ∪ colours × symbols`), so
    `Mem b D0` excludes nothing there; it is stated explicitly
    because the theorem needs it. -/
theorem certified_exactly_one_all_sizes
    (w h : Nat) {P : Step} {Sat : Asg → Prop}
    {ideal c : Asg} {D0 : Dom}
    (hs : Sound (w * h) P Sat)
    (hc : MeasureContracting (w * h) P)
    (hidealSat : Sat ideal)
    (hcert : Certified (w * h)
      (runLoop P (measure (w * h) D0 + 1) D0) c)
    (hcSat : Sat c)
    (hcIdeal : ∀ i, i < w * h → c i = ideal i) :
    Sat ideal ∧ ∀ b, Sat b → Mem (w * h) b D0 →
      ∀ i, i < w * h → b i = ideal i :=
  ⟨hidealSat, fun _b hb hm =>
    certified_unique_all_sizes w h hs hc hidealSat hcert hcSat
      hcIdeal hb hm⟩
#print axioms certified_exactly_one_all_sizes

/-- Contradiction soundness (Rust "contradiction" status):
    if the fixpoint empties some cell domain, no satisfying
    assignment lay in the initial domains — the status is
    reported, and it cannot fire on a task with a solution
    in the initial domains (in particular not on a generated
    task whose ideal is in the full initial domains). -/
theorem contradiction_sound_all_sizes
    (w h : Nat) {P : Step} {Sat : Asg → Prop} {D0 : Dom}
    (hs : Sound (w * h) P Sat)
    (fuel : Nat) {j : Nat} (hj : j < w * h)
    (hempty : runLoop P fuel D0 j = []) :
    ∀ b, Sat b → Mem (w * h) b D0 → False := by
  intro b hb hm
  have hbFinal := runLoop_sound_mem hs fuel D0 b hb hm
  have hmem := hbFinal j hj
  rw [hempty] at hmem
  simp at hmem
#print axioms contradiction_sound_all_sizes

/-! ## §3. Verdict and scoring over actual cell lists. -/

/-- Mismatched cells between reply and ideal (length
    differences count as mismatches). Induction on cells. -/
def mismatches : Drawing → Drawing → Nat
  | [], ys => ys.length
  | _ :: xs, [] => xs.length + 1
  | x :: xs, y :: ys => (if x = y then 0 else 1) + mismatches xs ys

theorem mismatches_self : ∀ d : Drawing, mismatches d d = 0
  | [] => rfl
  | v :: vs => by
      simp [mismatches, mismatches_self vs]
#print axioms mismatches_self

/-- Zero mismatches iff the drawings are identical. -/
theorem mismatches_eq_zero_iff :
    ∀ {xs ys : Drawing}, mismatches xs ys = 0 ↔ xs = ys
  | [], [] => by simp [mismatches]
  | [], _ :: _ => by simp [mismatches]
  | _ :: _, [] => by simp [mismatches]
  | x :: xs, y :: ys => by
      have ih : mismatches xs ys = 0 ↔ xs = ys :=
        mismatches_eq_zero_iff
      by_cases hxy : x = y
      · subst hxy
        simp only [mismatches, ite_true, Nat.zero_add,
          List.cons.injEq, true_and]
        exact ih
      · simp only [mismatches, ite_eq_right hxy]
        constructor
        · intro h; omega
        · intro h
          simp only [List.cons.injEq] at h
          exact absurd h.1 hxy
#print axioms mismatches_eq_zero_iff

/-- One differing cell ⇒ at least one mismatch, wherever in
    the grid it sits (induction on cells). -/
theorem mismatches_pos_of_cell_ne :
    ∀ {xs ys : Drawing} {i : Nat},
      xs[i]? ≠ ys[i]? → 1 ≤ mismatches xs ys
  | [], [], i, h => by simp at h
  | [], _ :: ys, _, _ => by simp [mismatches]
  | _ :: xs, [], _, _ => by simp [mismatches]
  | x :: xs, y :: ys, 0, h => by
      have hxy : x ≠ y := by
        intro heq
        apply h
        simp [heq]
      simp [mismatches, hxy]
  | _ :: xs, _ :: ys, i + 1, h => by
      have ih : 1 ≤ mismatches xs ys :=
        mismatches_pos_of_cell_ne (xs := xs) (ys := ys) (i := i) h
      simp only [mismatches]
      omega
#print axioms mismatches_pos_of_cell_ne

/-- Mismatches never exceed the cell count at equal length. -/
theorem mismatches_le_length :
    ∀ {xs ys : Drawing}, xs.length = ys.length →
      mismatches xs ys ≤ xs.length
  | [], [], _ => Nat.le_refl 0
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      have hlen : xs.length = ys.length := by
        simp only [List.length_cons] at h; omega
      have ih := mismatches_le_length hlen
      by_cases hxy : x = y
      · simp [mismatches, hxy]; omega
      · simp [mismatches, hxy]; omega
#print axioms mismatches_le_length

/-- Binary verdict, mirroring verify.rs: 1 iff the reply IS
    the ideal (content-perfect; on a certified-unique task
    §2 makes "satisfies all rules" and "is the ideal"
    coincide) and form is clean; else 0. -/
def verdict (reply ideal : Drawing) (formIssues : Nat) : Nat :=
  if mismatches reply ideal = 0 ∧ formIssues = 0 then 1 else 0

/-- The exact ideal scores verdict 1 at every grid size. -/
theorem verdict_ideal_all_sizes (w h : Nat) (ideal : Drawing)
    (_hlen : ideal.length = w * h) :
    verdict ideal ideal 0 = 1 := by
  simp [verdict, mismatches_self]
#print axioms verdict_ideal_all_sizes

/-- Any reply differing in ≥ 1 cell scores verdict 0, at
    every grid size, whatever its form. -/
theorem verdict_zero_of_one_cell_diff_all_sizes
    (w h : Nat) (reply ideal : Drawing)
    (_hrlen : reply.length = w * h)
    (_hilen : ideal.length = w * h)
    (formIssues : Nat)
    (hdiff : ∃ i, i < w * h ∧ reply[i]? ≠ ideal[i]?) :
    verdict reply ideal formIssues = 0 := by
  obtain ⟨i, -, hi⟩ := hdiff
  have hpos : 1 ≤ mismatches reply ideal :=
    mismatches_pos_of_cell_ne hi
  unfold verdict
  rw [ite_eq_right]
  rintro ⟨hm, -⟩
  omega
#print axioms verdict_zero_of_one_cell_diff_all_sizes

/-- Verdict 1 iff reply = ideal and form clean (all sizes;
    no false pass, no false fail in the model). -/
theorem verdict_eq_one_iff (reply ideal : Drawing)
    (formIssues : Nat) :
    verdict reply ideal formIssues = 1 ↔
      reply = ideal ∧ formIssues = 0 := by
  unfold verdict
  by_cases h : mismatches reply ideal = 0 ∧ formIssues = 0
  · rw [ite_eq_left h]
    exact ⟨fun _ => ⟨mismatches_eq_zero_iff.mp h.1, h.2⟩,
      fun _ => rfl⟩
  · rw [ite_eq_right h]
    constructor
    · intro hv; exact absurd hv (by decide)
    · rintro ⟨hre, hf⟩
      exact absurd ⟨by rw [hre]; exact mismatches_self ideal, hf⟩ h
#print axioms verdict_eq_one_iff

/-- Error rate comparison by cross-multiplication
    (mismatched / total, no division): strictly more
    mismatches at fixed positive total ⇒ strictly larger
    error rate, for arbitrary totals. -/
def errLt (m1 m2 total : Nat) : Prop := m1 * total < m2 * total

theorem errLt_of_mismatches_lt {m1 m2 total : Nat}
    (htotal : 0 < total) (hm : m1 < m2) : errLt m1 m2 total := by
  unfold errLt
  exact (Nat.mul_lt_mul_right htotal).mpr hm
#print axioms errLt_of_mismatches_lt

/-- Cell-level form: two replies to the same `w × h` task,
    the one with strictly more mismatched cells has strictly
    larger content error rate (positive size). -/
theorem error_rate_strict_all_sizes
    (w h : Nat) (hw : 0 < w) (hh : 0 < h)
    (reply1 reply2 ideal : Drawing)
    (hm : mismatches reply1 ideal < mismatches reply2 ideal) :
    errLt (mismatches reply1 ideal) (mismatches reply2 ideal)
      (w * h) :=
  errLt_of_mismatches_lt (Nat.mul_pos hw hh) hm
#print axioms error_rate_strict_all_sizes

/-! ## §4. Refutations and boundaries. -/

/-! ### §4.1 Finite but unbounded, precisely.

    "Unbounded size" = `∀ B, ∃ task, B < cells task`, with
    every task finite. It is NOT an infinite grid: no single
    task exceeds every bound, and a task's ideal is a list. -/

/-- No bound caps all tasks: for every `B` there is a
    generated task with more than `B` cells. -/
theorem tasks_unbounded (B : Nat) :
    ∃ t : GeneratedTask, B < t.w * t.h :=
  ⟨taskOfSize (B + 1) 1, by show B < (B + 1) * 1; omega⟩
#print axioms tasks_unbounded

/-- Yet every single task is finite: its cell count is a Nat,
    bounded by itself. An infinite grid is not a task — the
    quantifier order in `tasks_unbounded` is the whole point. -/
theorem every_task_finite (t : GeneratedTask) :
    ∃ B, t.w * t.h ≤ B :=
  ⟨t.w * t.h, Nat.le_refl _⟩
#print axioms every_task_finite

/-- REFUTED: a uniform size bound for the engine. -/
theorem no_uniform_size_bound :
    ¬ ∃ B, ∀ t : GeneratedTask, t.w * t.h ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨t, ht⟩ := tasks_unbounded B
  have := hB t
  omega
#print axioms no_uniform_size_bound

/-! ### §4.2 Soundness ≠ completeness: certification may fail.

    Witness: the identity step (nothing propagated — Rust
    analogue: a rule kind with no propagator, e.g. percentage)
    is sound and measure-contracting, stalls immediately at a
    non-singleton fixpoint, yet the task's solution is unique.
    So §2's certification hypothesis is a real condition that
    can fail; failure means "stalled / unproven", never a
    false uniqueness claim. -/

def stallStep : Step := fun D => (D, false)

theorem stallStep_sound {n : Nat} {Sat : Asg → Prop} :
    Sound n stallStep Sat := fun _ _ _ hm => hm
#print axioms stallStep_sound

theorem stallStep_measureContracting {n : Nat} :
    MeasureContracting n stallStep :=
  fun _ => ⟨fun _ => rfl, fun h => by simp [stallStep] at h⟩
#print axioms stallStep_measureContracting

/-- REFUTATION, FINAL: sound + measure-contracting + unique
    solution does NOT imply certification. 3 cells, solution
    pinned by the rules to all-`(0,0)`, propagator stalls
    with 2-value domains. Soundness ≠ completeness. -/
theorem certification_may_fail :
    ∃ (n : Nat) (P : Step) (Sat : Asg → Prop) (D0 : Dom)
      (ideal : Asg),
      Sound n P Sat ∧ MeasureContracting n P ∧
      Sat ideal ∧
      (∀ b, Sat b → ∀ i, i < n → b i = ideal i) ∧
      (P (runLoop P (measure n D0 + 1) D0)).2 = false ∧
      ¬ ∃ c, Certified n (runLoop P (measure n D0 + 1) D0) c := by
  refine ⟨3, stallStep,
    fun a => ∀ i, i < 3 → a i = some (0, 0),
    fun _ => [none, some (0, 0)],
    fun _ => some (0, 0),
    stallStep_sound, stallStep_measureContracting,
    fun _ _ => rfl, fun b hb i hi => hb i hi, ?_, ?_⟩
  · have hrun : runLoop stallStep
        (measure 3 (fun _ => [none, some (0, 0)]) + 1)
        (fun _ => [none, some (0, 0)])
        = (fun _ => [none, some (0, 0)]) := by
      cases h : measure 3 (fun _ => [none, some (0, 0)]) + 1 with
      | zero => omega
      | succ fuel => simp [runLoop, stallStep]
    rw [hrun]
    rfl
  · rintro ⟨c, hc⟩
    have h0 := hc 0 (by omega)
    have hrun : runLoop stallStep
        (measure 3 (fun _ => [none, some (0, 0)]) + 1)
        (fun _ => [none, some (0, 0)])
        = (fun _ => [none, some (0, 0)]) := by
      cases h : measure 3 (fun _ => [none, some (0, 0)]) + 1 with
      | zero => omega
      | succ fuel => simp [runLoop, stallStep]
    rw [hrun] at h0
    simp at h0
#print axioms certification_may_fail

/-! ### §4.3 Derived rules alone do not imply uniqueness.

    §1 (ideal satisfies derived rules) and §2 (certified
    uniqueness) are separate: a derived count rule admits a
    different drawing with the same count. Uniqueness must be
    certified, never assumed from derivation. -/

theorem derived_rules_not_unique :
    ∃ (ideal other : Drawing) (rules : List Rule),
      ideal ≠ other ∧
      (∀ r ∈ rules, Derived ideal r) ∧
      (∀ r ∈ rules, Satisfies r other) := by
  let p : Val → Bool := fun v => decide (v = some (0, 0))
  refine ⟨[some (0, 0), none], [none, some (0, 0)],
    [deriveCountRule p [some (0, 0), none]], by decide,
    ?_, ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    rw [hr]
    exact deriveCountRule_derived p _
  · intro r hr
    simp only [List.mem_singleton] at hr
    rw [hr]
    show Satisfies (deriveCountRule p [some (0, 0), none])
      [none, some (0, 0)]
    simp [deriveCountRule, Satisfies, countAttr, p]
#print axioms derived_rules_not_unique

/-! ### §4.4 The premises are load-bearing. -/

/-- REFUTED without Sound: a step pinning every cell to EMPTY
    reaches a certified singleton, yet two solutions exist —
    singleton fixpoint alone proves nothing. -/
theorem singleton_without_soundness_not_unique :
    ∃ (P : Step) (Sat : Asg → Prop) (D0 : Dom) (c b : Asg),
      Certified 1 (runLoop P 1 D0) c ∧ Sat c ∧ Sat b ∧
      Mem 1 b D0 ∧ b 0 ≠ c 0 ∧ ¬ Sound 1 P Sat := by
  refine ⟨fun _ => (fun _ => [none], false),
    fun a => a 0 = none ∨ a 0 = some (0, 0),
    fun _ => [none, some (0, 0)],
    fun _ => none,
    fun _ => some (0, 0),
    ?_, Or.inl rfl, Or.inr rfl, ?_, by decide, ?_⟩
  · intro i _
    simp [runLoop]
  · intro i _
    simp
  · intro hs
    have hm := hs (fun _ => [none, some (0, 0)])
      (fun _ => some (0, 0)) (Or.inr rfl)
      (fun i _ => by simp)
    have h0 := hm 0 (by omega)
    simp at h0
#print axioms singleton_without_soundness_not_unique

/-- REFUTED without the measure decrease: a step that always
    reports `changed = true` while changing nothing never
    stabilises, at any fuel — termination really uses the
    measure premise, it is not automatic from looping. -/
theorem no_termination_without_measure :
    ∃ P : Step, (∀ fuel D, (P (runLoop P fuel D)).2 = true) ∧
      ¬ MeasureContracting 1 P := by
  refine ⟨fun D => (D, true), fun _ _ => rfl, ?_⟩
  intro hc
  have h := (hc (fun _ => [none])).2 rfl
  simp [measure] at h
#print axioms no_termination_without_measure

/-! ### §4.5 Zero-size boundary.

    At total 0 strict error-rate monotonicity collapses and
    the verdict is vacuous (empty reply = empty ideal).
    Rust `propagate` panics on non-positive size; headline
    tasks require `w, h > 0`, as in §3's strict theorem. -/

theorem zero_total_boundary :
    verdict [] [] 0 = 1 ∧
    ∃ m1 m2, m1 < m2 ∧ ¬ errLt m1 m2 0 :=
  ⟨by simp [verdict, mismatches],
   0, 1, by omega, by simp [errLt]⟩
#print axioms zero_total_boundary

/-! ### §4.6 Model ≠ Rust binary (stated, not formalisable).

    No theorem above mentions Rust. The bridge obligations are
    exactly the named premises: Rust `derive_*` emits only
    `Derived` rules (§1), each Rust propagator pass is `Sound`
    and `MeasureContracting` in the `changed`-flag sense (§2,
    grounded for `restrict` in §2.1), and verify.rs computes
    the §3 verdict/error rate. Those correspondences are
    TESTED (Python↔Rust equivalence batteries, boundary
    attacks), not proved. A bug in the binary that violated a
    premise would not contradict any theorem here — it would
    break the correspondence, which is why the batteries and
    the per-task `prove_unique` re-check (reconstruction
    satisfies all rules AND equals ideal, else "stalled")
    remain load-bearing in the product. -/

end UnboundedEngine
