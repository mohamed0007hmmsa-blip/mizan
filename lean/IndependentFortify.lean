/-
  Fortification of `crates/engine-uniqueness/src/independent.rs`
  (proof-map level at classification: `empirical-only`, 1472 lines).

  Why this segment is high-risk: it is the *independent* second
  implementation that audits uniqueness.  A programming error here
  can (a) upgrade weak evidence (fuzz / metrics / independent small
  exhaustion) to headline-eligible, (b) mis-round the percentage
  rule so the audit agrees with a wrong checker, (c) check the
  wrong neighbour cells, or (d) enumerate a truncated domain while
  labelling it exhausted.  Each of those silently corrupts the
  uniqueness certificate story.

  This file is an executable Lean mirror of the small, load-bearing
  decision points of that module, with theorems and refutations.
  It does NOT prove the Rust binary equals this model, and it does
  not mirror `spec_satisfies` for every rule kind; the rule-kind
  semantics that are mirrored are the documented quirks, stated as
  such.  Correspondence with the Rust source is by the companion
  `correspondence.py` (transcribed vectors + source-constant
  checks), not by extraction.
-/

namespace MizanFortify.Independent

/-! ## 1. Proof levels and the headline gate

Mirror of `ProofLevel`, `headline_eligible`, and
`label_uniqueness_method`. -/

inductive ProofLevel where
  | leanAbstractTheorem
  | exhaustiveEnumeration
  | propagationCertificate
  | independentExhaustiveSmall
  | propertyFuzzEmpirical
  | diagnosticMetric
  | unproven
  | refutedNotUnique
deriving DecidableEq, Repr

open ProofLevel

/-- Mirror of `ProofLevel::headline_eligible`. -/
def headlineEligible : ProofLevel → Bool
  | .exhaustiveEnumeration => true
  | .propagationCertificate => true
  | _ => false

/-- Mirror of `ProofLevel::label`. -/
def label : ProofLevel → String
  | .leanAbstractTheorem => "lean-abstract-theorem"
  | .exhaustiveEnumeration => "exhaustive-enumeration"
  | .propagationCertificate => "propagation-certificate"
  | .independentExhaustiveSmall => "independent-exhaustive-small"
  | .propertyFuzzEmpirical => "property-fuzz-empirical"
  | .diagnosticMetric => "diagnostic-metric"
  | .unproven => "unproven"
  | .refutedNotUnique => "refuted-not-unique"

/-- Mirror of `label_uniqueness_method`. -/
def labelUniquenessMethod (unique : Bool) (method : String) : ProofLevel :=
  match unique, method with
  | true, "exhaustive" => .exhaustiveEnumeration
  | true, "propagation" => .propagationCertificate
  | true, "propagation(private-constraints)" => .propagationCertificate
  | false, "not-unique" => .refutedNotUnique
  | _, _ => .unproven

/-- Exactly two levels are headline-eligible, no others.  A future
edit that adds a level to the eligible set must break this theorem
loudly instead of silently upgrading evidence. -/
theorem headlineEligible_iff (l : ProofLevel) :
    headlineEligible l = true ↔
      l = exhaustiveEnumeration ∨ l = propagationCertificate := by
  cases l <;> simp [headlineEligible]

/-- Fuzz, metrics, Lean-abstract alone, independent small
exhaustion, unproven and refuted evidence can never confirm a
headline task. -/
theorem weak_levels_never_eligible (l : ProofLevel)
    (h : l = leanAbstractTheorem ∨ l = independentExhaustiveSmall ∨
         l = propertyFuzzEmpirical ∨ l = diagnosticMetric ∨
         l = unproven ∨ l = refutedNotUnique) :
    headlineEligible l = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The label strings are pairwise distinct, so a report reader
cannot confuse one evidence level for another. -/
theorem label_injective : Function.Injective label := by
  intro a b h
  cases a <;> cases b <;> simp_all [label]

/-- Headline eligibility through the labelling function requires
`unique = true` AND one of the three exact method strings.  Any
other method string — including near-misses a buggy caller might
emit — is `unproven`, never upgraded. -/
theorem labelled_eligible_only_known_methods (unique : Bool) (method : String)
    (h : headlineEligible (labelUniquenessMethod unique method) = true) :
    unique = true ∧ (method = "exhaustive" ∨ method = "propagation" ∨
      method = "propagation(private-constraints)") := by
  unfold labelUniquenessMethod at h
  split at h
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  · simp [headlineEligible] at h
  · simp [headlineEligible] at h

/-- A non-unique verdict is never headline-eligible, whatever
method string accompanies it. -/
theorem not_unique_never_eligible (method : String) :
    headlineEligible (labelUniquenessMethod false method) = false := by
  unfold labelUniquenessMethod
  split <;> simp_all [headlineEligible]

/-- Unknown methods are unproven even when `unique = true`:
the flag alone proves nothing. -/
theorem unknown_method_unproven (method : String)
    (h1 : method ≠ "exhaustive") (h2 : method ≠ "propagation")
    (h3 : method ≠ "propagation(private-constraints)") :
    labelUniquenessMethod true method = unproven := by
  unfold labelUniquenessMethod
  split <;> simp_all

/- Refutations: the flattering misreadings are false. -/

/-- Refuted: "a clean fuzz run confirms the task." -/
theorem refute_fuzz_confirms :
    ¬ (∀ l : ProofLevel, l = propertyFuzzEmpirical →
        headlineEligible l = true) := by
  intro h
  have := h propertyFuzzEmpirical rfl
  simp [headlineEligible] at this

/-- Refuted: "independent small exhaustion is as good as engine
exhaustion for headline purposes." -/
theorem refute_independent_small_confirms :
    headlineEligible independentExhaustiveSmall = false := rfl

/-- Refuted: "any unique=true label is eligible" — a typo'd or
invented method string is not. -/
theorem refute_any_method_eligible :
    headlineEligible (labelUniquenessMethod true "exhaustive-ish") = false := by
  decide

/-! ## 2. Percentage rounding (`percent_required`)

Mirror: `floor((2*p*total + 100) / 200)` in exact integer
arithmetic for `total > 0`, else `0`.  This is half-up rounding of
`p` percent of `total`.  If the engine checker and this audit ever
disagree on rounding, percentage rules are audited against the
wrong target. -/

def percentRequired (p total : Int) : Int :=
  if total ≤ 0 then 0 else (2 * p * total + 100) / 200

theorem percentRequired_nonpos_total (p total : Int) (h : total ≤ 0) :
    percentRequired p total = 0 := by
  simp [percentRequired, h]

/-- For a genuine percentage (`0 ≤ p ≤ 100`) of a positive total,
the required count lies between `0` and `total` inclusive: it can
never demand more cells than exist. -/
theorem percentRequired_bounds (p total : Int)
    (hp : 0 ≤ p) (hp2 : p ≤ 100) (ht : 0 < total) :
    0 ≤ percentRequired p total ∧ percentRequired p total ≤ total := by
  have hpos : ¬ total ≤ 0 := by omega
  unfold percentRequired
  rw [ite_eq_right hpos]
  have hpt : 0 ≤ p * total := Int.mul_nonneg hp (by omega)
  have e1 : 2 * p * total = 2 * (p * total) := Int.mul_assoc 2 p total
  constructor
  · apply Int.ediv_nonneg <;> omega
  · have hle : p * total ≤ 100 * total :=
      Int.mul_le_mul_of_nonneg_right hp2 (by omega)
    have hlt : (2 * p * total + 100) / 200 < total + 1 := by
      apply Int.ediv_lt_of_lt_mul (by decide)
      omega
    omega

/-- Exact half-up characterisation: `r = percentRequired p total`
is the unique integer with `200*r ≤ 2*p*total + 100 < 200*(r+1)`
(for `total > 0`).  Any reimplementation satisfying this is the
same function; truncation and banker's rounding do not. -/
theorem percentRequired_spec (p total : Int) (ht : 0 < total) :
    200 * percentRequired p total ≤ 2 * p * total + 100 ∧
    2 * p * total + 100 < 200 * (percentRequired p total + 1) := by
  have hpos : ¬ total ≤ 0 := by omega
  unfold percentRequired
  rw [ite_eq_right hpos]
  omega

/-- Monotone in the percentage: asking for a larger percentage
never requires fewer cells. -/
theorem percentRequired_mono_p (p q total : Int) (h : p ≤ q) (ht : 0 < total) :
    percentRequired p total ≤ percentRequired q total := by
  have hpos : ¬ total ≤ 0 := by omega
  unfold percentRequired
  rw [ite_eq_right hpos, ite_eq_right hpos]
  apply Int.ediv_le_ediv (by decide)
  have hmul : p * total ≤ q * total :=
    Int.mul_le_mul_of_nonneg_right h (by omega)
  have e1 : 2 * p * total = 2 * (p * total) := Int.mul_assoc 2 p total
  have e2 : 2 * q * total = 2 * (q * total) := Int.mul_assoc 2 q total
  omega

/-- 100% requires exactly the total; 0% requires exactly zero. -/
theorem percentRequired_100 (total : Int) (ht : 0 < total) :
    percentRequired 100 total = total := by
  have h := percentRequired_spec 100 total ht
  have e : 2 * (100 : Int) * total = 200 * total := by omega
  omega

theorem percentRequired_0 (total : Int) (ht : 0 < total) :
    percentRequired 0 total = 0 := by
  have h := percentRequired_spec 0 total ht
  omega

/- Refutations around rounding. -/

/-- Refuted: truncation.  Half of one cell rounds UP to 1, not
down to 0 — an audit using truncation would accept drawings the
rule rejects. -/
theorem refute_truncation : percentRequired 50 1 = 1 ∧ (50 * 1) / 100 = 0 := by
  decide

/-- Refuted: banker's rounding.  25% of 2 is exactly 0.5 and
rounds up to 1 here, where round-half-to-even would give 0. -/
theorem refute_bankers : percentRequired 25 2 = 1 := by decide

/-- Refuted: the bounds need `p ≥ 0`.  A corrupt negative
percentage demands a negative count, so callers must not feed
unvalidated `p` and trust the result to be a count. -/
theorem refute_bounds_without_nonneg_p :
    percentRequired (-50) 10 = -5 ∧ ¬ (0 ≤ percentRequired (-50) 10) := by
  decide

/-- Refuted: `percentRequired p total ≤ total` without `p ≤ 100`. -/
theorem refute_bound_without_p_le_100 :
    ¬ (percentRequired 150 10 ≤ 10) := by decide

/-! ## 3. Neighbour geometry (`neighbour_offsets`)

Mirror of the documented geometry.  A left/right swap or a missing
vertical offset here makes the audit check different cells than
the rule describes. -/

def neighbourOffsets (radius : Int) (direction : String) :
    Option (List (Int × Int)) :=
  if direction ≠ "any" ∧ direction ≠ "left" ∧ direction ≠ "right" then
    none
  else if radius = 1 then
    some ((if direction ≠ "right" then [(-1, 0)] else []) ++
          (if direction ≠ "left" then [(1, 0)] else []) ++
          (if direction = "any" then [(0, -1), (0, 1)] else []))
  else if radius = 2 then
    some ((if direction ≠ "right" then [(-1, 0), (-2, 0)] else []) ++
          (if direction ≠ "left" then [(1, 0), (2, 0)] else []))
  else
    none

theorem offsets_radius1_any :
    neighbourOffsets 1 "any" = some [(-1, 0), (1, 0), (0, -1), (0, 1)] := by
  decide

theorem offsets_radius1_left :
    neighbourOffsets 1 "left" = some [(-1, 0)] := by decide

theorem offsets_radius1_right :
    neighbourOffsets 1 "right" = some [(1, 0)] := by decide

theorem offsets_radius2_any :
    neighbourOffsets 2 "any" = some [(-1, 0), (-2, 0), (1, 0), (2, 0)] := by
  decide

theorem offsets_radius2_left :
    neighbourOffsets 2 "left" = some [(-1, 0), (-2, 0)] := by decide

theorem offsets_radius2_right :
    neighbourOffsets 2 "right" = some [(1, 0), (2, 0)] := by decide

/-- Invalid radius or direction is an error (`none`), never a
silently empty neighbour set — an empty set would make
`adjacency_ban` vacuously pass and `adjacency_require` vacuously
fail. -/
theorem offsets_invalid_radius (direction : String) (radius : Int)
    (h1 : radius ≠ 1) (h2 : radius ≠ 2) :
    neighbourOffsets radius direction = none := by
  simp [neighbourOffsets, h1, h2]

theorem offsets_invalid_direction (radius : Int) (direction : String)
    (h : direction ≠ "any" ∧ direction ≠ "left" ∧ direction ≠ "right") :
    neighbourOffsets radius direction = none := by
  simp [neighbourOffsets, h]

/-- Radius-1 `any` offsets are exactly the four side-sharing
cells: each has Manhattan distance 1, none is the cell itself,
and there are no duplicates (a duplicate would double-check one
neighbour and miss another). -/
theorem offsets_radius1_any_shape :
    (∀ o ∈ ([(-1, 0), (1, 0), (0, -1), (0, 1)] : List (Int × Int)),
      o.1.natAbs + o.2.natAbs = 1) ∧
    ([(-1, 0), (1, 0), (0, -1), (0, 1)] : List (Int × Int)).Nodup := by
  decide

/-- Left and right are mirror images, not the same set: swapping
them in code is a real semantic change, caught here. -/
theorem offsets_left_ne_right :
    neighbourOffsets 1 "left" ≠ neighbourOffsets 1 "right" ∧
    neighbourOffsets 2 "left" ≠ neighbourOffsets 2 "right" := by
  decide

/- Refutations: what the geometry does NOT check. -/

/-- Refuted: radius 2 looks vertically or diagonally.  It is
horizontal only, so a vertical neighbour at distance 2 is
invisible to radius-2 adjacency rules. -/
theorem refute_radius2_vertical :
    neighbourOffsets 2 "any" = some [(-1, 0), (-2, 0), (1, 0), (2, 0)] ∧
    (0, 2) ∉ [(-1, 0), (-2, 0), (1, 0), (2, 0)] ∧
    (1, 1) ∉ [(-1, 0), (-2, 0), (1, 0), (2, 0)] := by
  decide

/-- Refuted: radius-1 `left` also sees the right neighbour. -/
theorem refute_left_sees_right :
    (1, 0) ∉ [(-1, 0)] ∧ neighbourOffsets 1 "left" = some [(-1, 0)] := by
  decide

/-! ## 4. Brute-force domain enumeration (`brute_count` odometer)

The audit enumerates `EMPTY + colours × symbols` per cell with an
odometer over digit lists.  The load-bearing facts: the domain
has exactly `base ^ cells` drawings, every drawing in the domain
is enumerated, none twice, and a capped count is only a lower
bound.  Modelled here as the list of all digit lists. -/

/-- All digit lists of length `n` with digits `< base`: the
abstract full domain. -/
def allDrawings : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, base =>
    (List.range base).flatMap fun d =>
      (allDrawings n base).map (d :: ·)

private theorem sum_map_const (l : List Nat) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem nodup_flatMap_of_disjoint {α β : Type} [DecidableEq β]
    (f : α → List β) :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) →
      (l.flatMap f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a l ih =>
    intro hnd hf hdis
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a (by simp), ih hnd.2 (fun b hb => hf b (by simp [hb]))
      (fun b hb c hc => hdis b (by simp [hb]) c (by simp [hc])), ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hy⟩
    exact hdis a (by simp) b (by simp [hb]) (fun hab => hnd.1 (hab ▸ hb)) x hx hy

theorem allDrawings_length (n base : Nat) :
    (allDrawings n base).length = base ^ n := by
  induction n with
  | zero => simp [allDrawings]
  | succ n ih =>
    simp only [allDrawings, List.length_flatMap]
    have hmap : (List.map (fun d => ((allDrawings n base).map (d :: ·)).length)
        (List.range base)) = (List.range base).map (fun _ => base ^ n) := by
      apply List.map_congr_left
      intro d _
      simp [ih]
    rw [hmap, sum_map_const]
    simp [Nat.pow_succ, Nat.mul_comm]

theorem mem_allDrawings {n base : Nat} {ds : List Nat} :
    ds ∈ allDrawings n base ↔
      ds.length = n ∧ ∀ d ∈ ds, d < base := by
  induction n generalizing ds with
  | zero =>
    simp only [allDrawings, List.mem_singleton]
    constructor
    · intro h; subst h; simp
    · intro h
      match ds with
      | [] => rfl
      | _ :: _ => simp at h
  | succ n ih =>
    simp only [allDrawings, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨d, hd, ds', hds', rfl⟩
      rw [ih] at hds'
      constructor
      · simp [hds'.1]
      · intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact hd
        · exact hds'.2 x hx
    · intro h
      match ds with
      | [] => simp at h
      | d :: ds' =>
        refine ⟨d, h.2 d (by simp), ds', ?_, rfl⟩
        rw [ih]
        constructor
        · simpa using h.1
        · intro x hx
          exact h.2 x (by simp [hx])

theorem allDrawings_nodup (n base : Nat) : (allDrawings n base).Nodup := by
  induction n with
  | zero => simp [allDrawings]
  | succ n ih =>
    simp only [allDrawings]
    apply nodup_flatMap_of_disjoint _ _ List.nodup_range
    · intro d _
      -- cons with a fixed head is injective
      have key : ∀ l : List (List Nat), l.Nodup →
          (l.map (d :: ·)).Nodup := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ihl =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons]
          rw [List.nodup_cons]
          refine ⟨?_, ihl hnd.2⟩
          simp only [List.mem_map, not_exists, not_and]
          intro b hb h
          simp only [List.cons.injEq] at h
          exact hnd.1 (h.2 ▸ hb)
      exact key _ ih
    · intro a _ b _ hab x hx hx'
      simp only [List.mem_map] at hx hx'
      rcases hx with ⟨u, -, rfl⟩
      rcases hx' with ⟨v, -, hv⟩
      simp only [List.cons.injEq] at hv
      exact hab hv.1.symm

/-- Domain size is the full product, with no collapse of
unmentioned values: 2 colours × 2 symbols + empty = 5 values per
cell, 3 cells ⇒ 125 drawings, not fewer. -/
theorem domain_size_no_collapse : (allDrawings 3 5).length = 125 := by
  rw [allDrawings_length]

/-- Capped counting: the capped count never exceeds the cap, and
if it is strictly below the cap it is exact.  At the cap it is
only a lower bound (the Rust early return labels this
`exhausted = false`, honestly). -/
def cappedCount (cap sols : Nat) : Nat := min cap sols

theorem cappedCount_le_cap (cap sols : Nat) : cappedCount cap sols ≤ cap :=
  Nat.min_le_left _ _

theorem cappedCount_lt_cap_exact (cap sols : Nat)
    (h : cappedCount cap sols < cap) : cappedCount cap sols = sols := by
  unfold cappedCount at *
  omega

theorem cappedCount_le_true (cap sols : Nat) : cappedCount cap sols ≤ sols :=
  Nat.min_le_right _ _

/-- Refuted: "capped count = cap means exactly cap solutions."
With cap 2 and 3 true solutions the capped count is 2; reading it
as exact would call a non-unique task unique at cap 1. -/
theorem refute_capped_is_exact :
    cappedCount 2 3 = 2 ∧ cappedCount 1 3 = 1 ∧ (3 : Nat) ≠ 1 := by decide

/-- The proof level of a brute count is upgraded only on full
exhaustion, and even then it is audit evidence, never
headline-eligible. -/
def bruteProofLevel (exhausted : Bool) : ProofLevel :=
  if exhausted then independentExhaustiveSmall else unproven

theorem brute_level_never_eligible (exhausted : Bool) :
    headlineEligible (bruteProofLevel exhausted) = false := by
  cases exhausted <;> rfl

/-! ## 5. Documented `spec_satisfies` quirks

These are faithful-to-spec behaviours that a reader might mistake
for stronger semantics.  Each is pinned so a "helpful fix" on one
side only (engine or audit) shows up as a disagreement, and each
refutation states what the rule does NOT guarantee. -/

/-- Percentage over an empty drawing holds iff `p = 0`, with the
comparison operator ignored (mirror of the `total == 0` branch). -/
def percentageEmpty (p : Int) (_op : String) : Bool := p == 0

theorem percentage_empty_op_ignored (p : Int) (op1 op2 : String) :
    percentageEmpty p op1 = percentageEmpty p op2 := rfl

/-- Refuted: on an empty drawing, `p = 50, op = "<="` passing
would be the arithmetic reading (0 ≤ 0); the actual semantics
rejects it because `p ≠ 0`. -/
theorem refute_percentage_empty_arithmetic :
    percentageEmpty 50 "<=" = false ∧ percentageEmpty 0 ">=" = true := by
  decide

/-- Equal division with duplicate listed values: the total uses
the raw list length, counting collapses duplicates (mirror of
the `seen` loop).  Modelled with an abstract count function. -/
def equalDivision (values : List Nat) (each filled : Nat)
    (count : Nat → Nat) : Bool :=
  filled == values.length * each &&
  values.all fun v => count v == each

/-- Refuted: equal division over `[a, a]` with `each = 1` does not
mean one `a` in total; it demands `filled = 2` while only
requiring `count a = 1`, so the second filled cell is some other
value entirely. -/
theorem refute_equal_division_duplicates :
    equalDivision [7, 7] 1 2 (fun v => if v = 7 then 1 else 1) = true ∧
    (2 : Nat) ≠ 1 := by
  decide

/-- Tiling constrains only filled-vs-filled shifted pairs: an
empty shifted cell is unconstrained.  Modelled on a one-row
abstract grid `cell : Nat → Option Nat`, period 1. -/
def tilingRow (cell : Nat → Option Nat) (width : Nat) : Bool :=
  (List.range width).all fun x =>
    match cell x, cell (x + 1) with
    | some a, some b => a == b
    | _, _ => true

/-- Refuted: tiling does not force periodic extension into empty
cells; a single filled cell followed by emptiness tiles. -/
theorem refute_tiling_forces_filled :
    tilingRow (fun x => if x = 0 then some 5 else none) 3 = true := by
  decide

/-- Exclusion with a reversed rectangle (`x1 < x0`) is vacuous:
no cell is examined, so even a filled cell "inside" the nominal
span passes.  Modelled on one row. -/
def exclusionRow (x0 x1 : Int) (filled : Int → Bool) : Bool :=
  if x1 < x0 then true
  else !(List.range (x1 - x0 + 1).toNat).any
    fun i => filled (x0 + i)

theorem refute_exclusion_reversed :
    exclusionRow 5 2 (fun _ => true) = true ∧
    exclusionRow 2 5 (fun _ => true) = false := by
  decide

/-- Zero-size drawings satisfy nothing under the independent
semantics (`width == 0 || height == 0 → Ok(false)`), so a
degenerate ideal can never be certified by this audit path. -/
def specSatisfiesDegenerate (width height : Nat) : Option Bool :=
  if width = 0 ∨ height = 0 then some false else none

theorem degenerate_never_satisfies (height : Nat) :
    specSatisfiesDegenerate 0 height = some false := by
  simp [specSatisfiesDegenerate]

end MizanFortify.Independent

#print axioms MizanFortify.Independent.headlineEligible_iff
#print axioms MizanFortify.Independent.labelled_eligible_only_known_methods
#print axioms MizanFortify.Independent.percentRequired_bounds
#print axioms MizanFortify.Independent.percentRequired_spec
#print axioms MizanFortify.Independent.allDrawings_length
#print axioms MizanFortify.Independent.mem_allDrawings
#print axioms MizanFortify.Independent.allDrawings_nodup

-- Integration 2026-12-22: axiom print for every theorem in this file
-- (generated list; standard axioms only, zero sorryAx checked by build.sh).
#print axioms MizanFortify.Independent.weak_levels_never_eligible
#print axioms MizanFortify.Independent.label_injective
#print axioms MizanFortify.Independent.not_unique_never_eligible
#print axioms MizanFortify.Independent.unknown_method_unproven
#print axioms MizanFortify.Independent.refute_fuzz_confirms
#print axioms MizanFortify.Independent.refute_independent_small_confirms
#print axioms MizanFortify.Independent.refute_any_method_eligible
#print axioms MizanFortify.Independent.percentRequired_nonpos_total
#print axioms MizanFortify.Independent.percentRequired_mono_p
#print axioms MizanFortify.Independent.percentRequired_100
#print axioms MizanFortify.Independent.percentRequired_0
#print axioms MizanFortify.Independent.refute_truncation
#print axioms MizanFortify.Independent.refute_bankers
#print axioms MizanFortify.Independent.refute_bounds_without_nonneg_p
#print axioms MizanFortify.Independent.refute_bound_without_p_le_100
#print axioms MizanFortify.Independent.offsets_radius1_any
#print axioms MizanFortify.Independent.offsets_radius1_left
#print axioms MizanFortify.Independent.offsets_radius1_right
#print axioms MizanFortify.Independent.offsets_radius2_any
#print axioms MizanFortify.Independent.offsets_radius2_left
#print axioms MizanFortify.Independent.offsets_radius2_right
#print axioms MizanFortify.Independent.offsets_invalid_radius
#print axioms MizanFortify.Independent.offsets_invalid_direction
#print axioms MizanFortify.Independent.offsets_radius1_any_shape
#print axioms MizanFortify.Independent.offsets_left_ne_right
#print axioms MizanFortify.Independent.refute_radius2_vertical
#print axioms MizanFortify.Independent.refute_left_sees_right
#print axioms MizanFortify.Independent.domain_size_no_collapse
#print axioms MizanFortify.Independent.cappedCount_le_cap
#print axioms MizanFortify.Independent.cappedCount_lt_cap_exact
#print axioms MizanFortify.Independent.cappedCount_le_true
#print axioms MizanFortify.Independent.refute_capped_is_exact
#print axioms MizanFortify.Independent.brute_level_never_eligible
#print axioms MizanFortify.Independent.percentage_empty_op_ignored
#print axioms MizanFortify.Independent.refute_percentage_empty_arithmetic
#print axioms MizanFortify.Independent.refute_equal_division_duplicates
#print axioms MizanFortify.Independent.refute_tiling_forces_filled
#print axioms MizanFortify.Independent.refute_exclusion_reversed
#print axioms MizanFortify.Independent.degenerate_never_satisfies
