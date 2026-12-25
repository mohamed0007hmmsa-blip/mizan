/-
  TierBMirrorsDirect — direct Lean model of
  `crates/engine-audit/src/tier_b_mirrors.rs` (Team4 next3,
  2026-12-24; partial -> direct upgrade).

  Step-for-step mirror of every public item: the exact-rational
  `Rational` type (private `gcd`, `new`/`int`/`numerator`/
  `denominator`, private `add`/`sub`/`mul`/`div`/`neg`/`pow`/
  `cmp_rat`/`is_positive`/`is_negative`), the counted `Checker`,
  and the four Tier B leaf mirrors with their counted grid checks:
  `surface_trivial_task`, `forcing_steps_lower_bound`,
  `steps_lower_bound_checks` (2.1.1), `difficulty`, `success_p`,
  `bern_var`, `level_reward`, `difficulty_ladder_checks` (3.1.1),
  `bridge_delta`, `integration_threshold`,
  `integration_threshold_checks` (5.1.2), `geom`,
  `propagation_bound`, `equality_model`,
  `propagation_bound_checks` (5.1.3).

  Representation: Rust `Rational { num : i128, den : i128 }` is
  always reduced with `den > 0`; Lean `Rat` is exactly that
  invariant (reduced numerator, positive denominator), so
  `Rational := Rat`, `numerator = Rat.num`,
  `denominator = Rat.den`.  Every operation below is nevertheless
  written with the Rust formula (cross-multiply, then `newRat`
  reduction by the private `gcd` and sign flip), and then proved
  equal to the corresponding `Rat` operation, so the governing
  theorems are about the mirrored formulas, not a substitute.

  The counted checks are mirrored as executable folds returning
  `Option Nat`: `some count` when every counted assertion holds,
  `none` at the first failed assertion (Rust panics there and
  returns no count).  The four counts are proved equal to the
  Rust test constants.  Beyond the grids, the governing
  statements are proved for all inputs: the steps bound is exact
  and minimal, the learnable band is an iff with variance floor
  `3/16`, the integration threshold exists iff `c*b*g > 0` with
  the sign flip across it, and the propagation bound is attained
  exactly by the equality model at every `n` (tight for arbitrary
  leak) while nonnegative-slack sequences stay at or above it.

  Declared boundaries, named exactly:
  * Arithmetic is over `Int` / `Rat`.  Rust uses `i128`; results
    agree whenever no `i128` intermediate overflows.  The Rust
    module itself declares small inputs (its checks use small
    grids); the differential check covers the grids plus larger
    in-range values.  `Rational::new` with `den = 0` and `div` by
    a zero rational are Rust panic paths: the model formula is
    total there and its value is not claimed to match a panic;
    panic rows are checked separately in the differential harness.
  * `difficulty` casts `n : u64` to `i128`; the model takes
    `n : Nat`, same value for every `u64`.
  * Model-class arithmetic only, exactly as the Rust module
    declares: nothing here measures a real model, bridge, ladder,
    or solver; no sculpting leaf moves, the real-parameter
    sibling leaves stay unlinked.  Model != executed Rust
    (correspondence is differential-tested, not extracted;
    executed Rust = Lean remains 0 segments).
-/

namespace TierBMirrorsDirect

/-- Rust `Rational`: reduced `num / den`, `den > 0` — Lean `Rat`. -/
abbrev Rational := Rat

/-- Private `gcd`: Euclid on absolute values = `Nat.gcd`. -/
def gcdI (a b : Int) : Nat := Nat.gcd a.natAbs b.natAbs

/-- `Rational::new(num, den)`: divide by `max(gcd, 1)`, then force
    a positive denominator.  Rust panics on `den = 0` (declared
    boundary); the formula below is total. -/
def newRat (num den : Int) : Rational :=
  let g : Int := max (gcdI num den : Int) 1
  let num' := num / g
  let den' := den / g
  if den' < 0 then Rat.divInt (-num') (-den') else Rat.divInt num' den'

/-- `Rational::int(n)`. -/
def intRat (n : Int) : Rational := Rat.divInt n 1

/-- `Rational::numerator`. -/
def numerator (r : Rational) : Int := r.num

/-- `Rational::denominator` (always positive). -/
def denominator (r : Rational) : Int := (r.den : Int)

/-- Private `add`: `(a.num*b.den + b.num*a.den) / (a.den*b.den)`. -/
def addRat (a b : Rational) : Rational :=
  newRat (a.num * (b.den : Int) + b.num * (a.den : Int))
    ((a.den : Int) * (b.den : Int))

/-- Private `sub`. -/
def subRat (a b : Rational) : Rational :=
  newRat (a.num * (b.den : Int) - b.num * (a.den : Int))
    ((a.den : Int) * (b.den : Int))

/-- Private `mul`. -/
def mulRat (a b : Rational) : Rational :=
  newRat (a.num * b.num) ((a.den : Int) * (b.den : Int))

/-- Private `div`; Rust asserts `o.num != 0` (panic boundary). -/
def divRat (a b : Rational) : Rational :=
  newRat (a.num * (b.den : Int)) ((a.den : Int) * b.num)

/-- Private `neg`: direct field negation, no re-reduction. -/
def negRat (a : Rational) : Rational := Rat.divInt (-a.num) (a.den : Int)

/-- Private `pow`: repeated multiplication from `1`, `n` times. -/
def powRat (a : Rational) : Nat → Rational
  | 0 => intRat 1
  | n + 1 => mulRat (powRat a n) a

/-- Private `cmp_rat`: compare the cross-products. -/
def cmpRat (a b : Rational) : Ordering :=
  compare (a.num * (b.den : Int)) (b.num * (a.den : Int))

/-- Private `is_positive`: numerator sign. -/
def isPositive (a : Rational) : Bool := decide (0 < a.num)

/-- Private `is_negative`: numerator sign. -/
def isNegative (a : Rational) : Bool := decide (a.num < 0)

/-- The counted `Checker`: a fold state `Option Nat`; a failed
    check is `none` (Rust panics, returning no count). -/
abbrev Checker := Option Nat

/-- `Checker::check`: count increments, then the assertion. -/
def check (k : Checker) (cond : Bool) : Checker :=
  match k with
  | none => none
  | some n => if cond then some (n + 1) else none

/-- Fold a list of counted assertions, left to right. -/
def checkAll (conds : List Bool) : Checker :=
  conds.foldl check (some 0)

/-! ## Rational formula lemmas -/

theorem num_div_den (a : Rational) : (a.num : Rat) / (a.den : Rat) = a := by
  have h : Rat.divInt a.num (a.den : Int) = a := by simp [Rat.divInt]
  rwa [Rat.divInt_eq_div] at h

theorem gcdI_dvd_left (num den : Int) : (gcdI num den : Int) ∣ num := by
  unfold gcdI
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left num.natAbs den.natAbs
  refine ⟨(k : Int) * Int.sign num, ?_⟩
  have h1 : (num.natAbs : Int) =
      (Nat.gcd num.natAbs den.natAbs : Int) * k := by exact_mod_cast hk
  have h2 : num = Int.sign num * (num.natAbs : Int) :=
    (Int.sign_mul_natAbs num).symm
  grind

theorem gcdI_dvd_right (num den : Int) : (gcdI num den : Int) ∣ den := by
  unfold gcdI
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right num.natAbs den.natAbs
  refine ⟨(k : Int) * Int.sign den, ?_⟩
  have h1 : (den.natAbs : Int) =
      (Nat.gcd num.natAbs den.natAbs : Int) * k := by exact_mod_cast hk
  have h2 : den = Int.sign den * (den.natAbs : Int) :=
    (Int.sign_mul_natAbs den).symm
  grind

theorem newRat_eq_divInt (num den : Int) (h : den ≠ 0) :
    newRat num den = Rat.divInt num den := by
  unfold newRat
  have hg : (0 : Int) < max (gcdI num den : Int) 1 := by omega
  have hdvd1 : max (gcdI num den : Int) 1 ∣ num := by
    by_cases h1 : (gcdI num den : Int) ≤ 1
    · have : max (gcdI num den : Int) 1 = 1 := by omega
      rw [this]; exact ⟨num, by grind⟩
    · have : max (gcdI num den : Int) 1 = (gcdI num den : Int) := by omega
      rw [this]; exact gcdI_dvd_left num den
  have hdvd2 : max (gcdI num den : Int) 1 ∣ den := by
    by_cases h1 : (gcdI num den : Int) ≤ 1
    · have : max (gcdI num den : Int) 1 = 1 := by omega
      rw [this]; exact ⟨den, by grind⟩
    · have : max (gcdI num den : Int) 1 = (gcdI num den : Int) := by omega
      rw [this]; exact gcdI_dvd_right num den
  obtain ⟨a, ha⟩ := hdvd1
  obtain ⟨b, hb⟩ := hdvd2
  have hcancel : ∀ (x g a : Int), x = g * a → g ≠ 0 → x / g = a := by
    intro x g a hx hg
    rw [hx]
    exact Int.mul_ediv_cancel_left a hg
  have hnum : num / max (gcdI num den : Int) 1 = a :=
    hcancel num _ a ha (by omega)
  have hden : den / max (gcdI num den : Int) 1 = b :=
    hcancel den _ b hb (by omega)
  dsimp only
  rw [hnum, hden, Rat.divInt_eq_div]
  have hb0 : b ≠ 0 := by
    rintro rfl; simp at hb; exact h hb
  have haR : (num : Rat) = ((max (gcdI num den : Int) 1 : Int) : Rat) * (a : Rat) := by
    exact_mod_cast ha
  have hbR : (den : Rat) = ((max (gcdI num den : Int) 1 : Int) : Rat) * (b : Rat) := by
    exact_mod_cast hb
  have hdenR : (den : Rat) ≠ 0 := by exact_mod_cast h
  by_cases hbneg : b < 0
  · rw [ite_eq_left hbneg]; simp only [Rat.divInt_eq_div]
    have hg' : ((max (gcdI num den : Int) 1 : Int) : Rat) ≠ 0 := by
      exact_mod_cast (by omega : max (gcdI num den : Int) 1 ≠ 0)
    have hb' : (b : Rat) ≠ 0 := by exact_mod_cast hb0
    push_cast
    grind
  · rw [ite_eq_right hbneg]; simp only [Rat.divInt_eq_div]
    have hg' : ((max (gcdI num den : Int) 1 : Int) : Rat) ≠ 0 := by
      exact_mod_cast (by omega : max (gcdI num den : Int) 1 ≠ 0)
    have hb' : (b : Rat) ≠ 0 := by exact_mod_cast hb0
    push_cast
    grind

theorem intRat_eq (n : Int) : intRat n = (n : Rat) := by
  unfold intRat; rw [Rat.divInt_eq_div]; grind

theorem addRat_eq (a b : Rational) : addRat a b = a + b := by
  unfold addRat
  rw [newRat_eq_divInt _ _ (by
    exact Int.mul_ne_zero (by exact_mod_cast a.den_nz)
      (by exact_mod_cast b.den_nz)), Rat.divInt_eq_div]
  have ha := num_div_den a
  have hb := num_div_den b
  have ha0 : (a.den : Rat) ≠ 0 := by exact_mod_cast a.den_nz
  have hb0 : (b.den : Rat) ≠ 0 := by exact_mod_cast b.den_nz
  push_cast
  grind

theorem subRat_eq (a b : Rational) : subRat a b = a - b := by
  unfold subRat
  rw [newRat_eq_divInt _ _ (by
    exact Int.mul_ne_zero (by exact_mod_cast a.den_nz)
      (by exact_mod_cast b.den_nz)), Rat.divInt_eq_div]
  have ha := num_div_den a
  have hb := num_div_den b
  have ha0 : (a.den : Rat) ≠ 0 := by exact_mod_cast a.den_nz
  have hb0 : (b.den : Rat) ≠ 0 := by exact_mod_cast b.den_nz
  push_cast
  grind

theorem mulRat_eq (a b : Rational) : mulRat a b = a * b := by
  unfold mulRat
  rw [newRat_eq_divInt _ _ (by
    exact Int.mul_ne_zero (by exact_mod_cast a.den_nz)
      (by exact_mod_cast b.den_nz)), Rat.divInt_eq_div]
  have ha := num_div_den a
  have hb := num_div_den b
  have ha0 : (a.den : Rat) ≠ 0 := by exact_mod_cast a.den_nz
  have hb0 : (b.den : Rat) ≠ 0 := by exact_mod_cast b.den_nz
  push_cast
  grind

theorem divRat_eq (a b : Rational) (hb : b ≠ 0) : divRat a b = a / b := by
  unfold divRat
  have hbnum : b.num ≠ 0 := by
    intro h0
    apply hb
    have h := num_div_den b
    rw [h0] at h
    have hb0 : (b.den : Rat) ≠ 0 := by exact_mod_cast b.den_nz
    grind
  rw [newRat_eq_divInt _ _ (by
    exact Int.mul_ne_zero (by exact_mod_cast a.den_nz) hbnum),
    Rat.divInt_eq_div]
  have ha := num_div_den a
  have hb2 := num_div_den b
  have ha0 : (a.den : Rat) ≠ 0 := by exact_mod_cast a.den_nz
  have hb0 : (b.den : Rat) ≠ 0 := by exact_mod_cast b.den_nz
  have hbn : (b.num : Rat) ≠ 0 := by exact_mod_cast hbnum
  push_cast
  grind

theorem negRat_eq (a : Rational) : negRat a = -a := by
  unfold negRat
  rw [Rat.divInt_eq_div]
  have ha := num_div_den a
  have ha0 : (a.den : Rat) ≠ 0 := by exact_mod_cast a.den_nz
  push_cast
  grind

theorem powRat_eq (a : Rational) (n : Nat) : powRat a n = a ^ n := by
  induction n with
  | zero => simp [powRat, intRat_eq]
  | succ k ih =>
    show mulRat (powRat a k) a = a ^ (k + 1)
    rw [mulRat_eq, ih, Rat.pow_succ]

theorem denominator_pos (a : Rational) : 0 < denominator a := by
  unfold denominator
  exact_mod_cast Nat.pos_of_ne_zero a.den_nz

theorem isPositive_iff (a : Rational) : isPositive a = true ↔ 0 < a := by
  unfold isPositive
  simp only [decide_eq_true_eq]
  have h := num_div_den a
  have hden : (0 : Rat) < (a.den : Rat) := by
    exact_mod_cast Nat.pos_of_ne_zero a.den_nz
  constructor
  · intro hnum
    have hnum' : (0 : Rat) < (a.num : Rat) := by exact_mod_cast hnum
    have hinv : (0 : Rat) < (a.den : Rat)⁻¹ := Rat.inv_pos.mpr hden
    have hpos : (0 : Rat) < (a.num : Rat) / (a.den : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_pos hnum' hinv
    rwa [h] at hpos
  · intro hpos
    by_cases hle : 0 < a.num
    · exact hle
    · exfalso
      have hle' : a.num ≤ 0 := by omega
      have hnum' : (a.num : Rat) ≤ 0 := by exact_mod_cast hle'
      have hinv : (0 : Rat) < (a.den : Rat)⁻¹ := Rat.inv_pos.mpr hden
      have hnonpos : (a.num : Rat) / (a.den : Rat) ≤ 0 := by
        rw [Rat.div_def]
        have := Rat.mul_nonneg (a := -(a.num : Rat)) (b := (a.den : Rat)⁻¹) (by grind) (Rat.le_of_lt hinv)
        grind
      rw [h] at hnonpos
      grind

theorem isNegative_iff (a : Rational) : isNegative a = true ↔ a < 0 := by
  unfold isNegative
  simp only [decide_eq_true_eq]
  have h := num_div_den a
  have hden : (0 : Rat) < (a.den : Rat) := by
    exact_mod_cast Nat.pos_of_ne_zero a.den_nz
  constructor
  · intro hnum
    have hnum' : (a.num : Rat) < 0 := by exact_mod_cast hnum
    have hinv : (0 : Rat) < (a.den : Rat)⁻¹ := Rat.inv_pos.mpr hden
    have hneg : (a.num : Rat) / (a.den : Rat) < 0 := by
      rw [Rat.div_def]
      have := Rat.mul_pos (a := -(a.num : Rat)) (b := (a.den : Rat)⁻¹) (by grind) hinv
      grind
    rwa [h] at hneg
  · intro hneg
    by_cases hle : a.num < 0
    · exact hle
    · exfalso
      have hle' : 0 ≤ a.num := by omega
      have hnum' : (0 : Rat) ≤ (a.num : Rat) := by exact_mod_cast hle'
      have hinv : (0 : Rat) < (a.den : Rat)⁻¹ := Rat.inv_pos.mpr hden
      have hnonneg : (0 : Rat) ≤ (a.num : Rat) / (a.den : Rat) := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg hnum' (Rat.le_of_lt hinv)
      rw [h] at hnonneg
      grind

theorem cross_lt_iff (a b : Rational) :
    (a.num * (b.den : Int) < b.num * (a.den : Int)) ↔ a < b := by
  have ha0 : (0 : Int) < (a.den : Int) := by
    exact_mod_cast Nat.pos_of_ne_zero a.den_nz
  have hb0 : (0 : Int) < (b.den : Int) := by
    exact_mod_cast Nat.pos_of_ne_zero b.den_nz
  have ha := num_div_den a
  have hb := num_div_den b
  have ha0' : (0 : Rat) < (a.den : Rat) := by exact_mod_cast ha0
  have hb0' : (0 : Rat) < (b.den : Rat) := by exact_mod_cast hb0
  have hanum : (a.num : Rat) = a * (a.den : Rat) := by grind
  have hbnum : (b.num : Rat) = b * (b.den : Rat) := by grind
  have hprod : (0 : Rat) < (a.den : Rat) * (b.den : Rat) :=
    Rat.mul_pos ha0' hb0'
  constructor
  · intro hlt
    have hlt' : (a.num : Rat) * (b.den : Rat) <
        (b.num : Rat) * (a.den : Rat) := by exact_mod_cast hlt
    have h1 : a * ((a.den : Rat) * (b.den : Rat)) <
        b * ((a.den : Rat) * (b.den : Rat)) := by grind
    exact (Rat.mul_lt_mul_right hprod).mp (by grind)
  · intro hlt
    have h1 : a * ((a.den : Rat) * (b.den : Rat)) <
        b * ((a.den : Rat) * (b.den : Rat)) :=
      Rat.mul_lt_mul_of_pos_right hlt hprod
    have hlt' : (a.num : Rat) * (b.den : Rat) <
        (b.num : Rat) * (a.den : Rat) := by grind
    exact_mod_cast hlt'

theorem cmpRat_trichotomy (a b : Rational) :
    (cmpRat a b = Ordering.lt ↔ a < b) ∧
    (cmpRat a b = Ordering.eq ↔ a = b) ∧
    (cmpRat a b = Ordering.gt ↔ b < a) := by
  have key := cross_lt_iff a b
  have keyEq : (a.num * (b.den : Int) = b.num * (a.den : Int)) ↔ a = b := by
    constructor
    · intro heq
      by_cases hne : a = b
      · exact hne
      · exfalso
        by_cases hlt : a < b
        · have := key.mpr hlt; omega
        · have hgt : b < a := by grind
          have hswap : b.num * (a.den : Int) < a.num * (b.den : Int) :=
            (cross_lt_iff b a).mpr hgt
          omega
    · intro heq; subst heq; grind
  unfold cmpRat
  by_cases hlt : a.num * (b.den : Int) < b.num * (a.den : Int)
  · have hcmp : compare (a.num * (b.den : Int)) (b.num * (a.den : Int)) =
        Ordering.lt := by simp [compare, compareOfLessAndEq, hlt]
    rw [hcmp]
    refine ⟨⟨fun _ => key.mp hlt, fun _ => rfl⟩, ⟨fun h => absurd h (by decide),
      fun heq => absurd (keyEq.mpr heq) (by omega)⟩,
      ⟨fun h => absurd h (by decide), fun hgt => absurd ((cross_lt_iff b a).mpr hgt) (by omega)⟩⟩
  · by_cases heq : a.num * (b.den : Int) = b.num * (a.den : Int)
    · have hcmp : compare (a.num * (b.den : Int)) (b.num * (a.den : Int)) =
          Ordering.eq := by simp [compare, compareOfLessAndEq, heq]
      rw [hcmp]
      refine ⟨⟨fun h => absurd h (by decide), fun hlt' => absurd (key.mpr hlt') hlt⟩,
        ⟨fun _ => keyEq.mp heq, fun _ => rfl⟩,
        ⟨fun h => absurd h (by decide),
          fun hgt => absurd (keyEq.mp heq) (by grind)⟩⟩
    · have hgt : b.num * (a.den : Int) < a.num * (b.den : Int) := by
        have hlt2 := hlt
        have heq2 := heq
        generalize a.num * (b.den : Int) = x at hlt2 heq2 ⊢
        generalize b.num * (a.den : Int) = y at hlt2 heq2 ⊢
        omega
      have hcmp : compare (a.num * (b.den : Int)) (b.num * (a.den : Int)) =
          Ordering.gt := by
        simp [compare, compareOfLessAndEq, hlt, heq]
      rw [hcmp]
      refine ⟨⟨fun h => absurd h (by decide), fun hlt' => absurd (key.mpr hlt') hlt⟩,
        ⟨fun h => absurd h (by decide), fun heq' => absurd (keyEq.mpr heq') heq⟩,
        ⟨fun _ => (cross_lt_iff b a).mp hgt, fun _ => rfl⟩⟩

/-- `checkAll` returns the length iff every assertion holds. -/
theorem checkAll_eq_some_length (conds : List Bool)
    (h : ∀ c ∈ conds, c = true) : checkAll conds = some conds.length := by
  unfold checkAll
  have key : ∀ (l : List Bool) (n : Nat), (∀ c ∈ l, c = true) →
      l.foldl check (some n) = some (n + l.length) := by
    intro l
    induction l with
    | nil => intro n _; simp
    | cons c l ih =>
      intro n hl
      have hc : c = true := hl c (by simp)
      have hrest : ∀ x ∈ l, x = true :=
        fun x hx => hl x (List.mem_cons_of_mem c hx)
      simp only [List.foldl_cons, check, hc, ite_true]
      rw [ih (n + 1) hrest]
      congr 1
      simp only [List.length_cons]
      omega
  have := key conds 0 h
  simpa using this

/-! ## 2.1.1 steps lower bound -/

/-- `surface_trivial_task`: `(surface_len, 1, depth)`. -/
def surfaceTrivialTask (surfaceLen depth : Nat) : Nat × Nat × Nat :=
  (surfaceLen, 1, depth)

/-- `forcing_steps_lower_bound`: minimal `S` with `depth ≤ S * r`;
    `none` when `r = 0 < depth`.  Rust `u64::div_ceil`. -/
def forcingStepsLowerBound (depth r : Nat) : Option Nat :=
  if depth = 0 then some 0
  else if r = 0 then none
  else some ((depth + r - 1) / r)

/-- The grid assertions of `steps_lower_bound_checks`, in order. -/
def stepsChecks : List Bool :=
  ([0, 1, 10, 1000].flatMap fun surfaceLen =>
    [0, 1, 2, 1000].map fun depth =>
      let (len, out, dep) := surfaceTrivialTask surfaceLen depth
      decide (len = surfaceLen ∧ out = 1 ∧ dep = depth)) ++
  ((List.range 65).flatMap fun depth =>
    (List.range 8).flatMap fun r0 =>
      let r := r0 + 1
      match forcingStepsLowerBound depth r with
      | none => [false]
      | some s =>
        [decide (depth ≤ s * r)] ++
        (if s > 0 then [decide (depth > (s - 1) * r)] else []) ++
        [decide ((List.range s).foldl (fun acc _ => acc + r) 0 = s * r ∧
          (List.range s).foldl (fun acc _ => acc + r) 0 ≥ depth)]) ++
  [decide (forcingStepsLowerBound 1 0 = none),
   decide (forcingStepsLowerBound 0 0 = some 0)]

/-- `steps_lower_bound_checks` as a counted fold. -/
def stepsLowerBoundChecks : Checker := checkAll stepsChecks

theorem surface_trivial_task_fields (surfaceLen depth : Nat) :
    surfaceTrivialTask surfaceLen depth = (surfaceLen, 1, depth) := rfl

theorem forcing_steps_attained (depth r : Nat) (hr : 0 < r) :
    ∃ s, forcingStepsLowerBound depth r = some s ∧ depth ≤ s * r ∧
      (s > 0 → depth > (s - 1) * r) := by
  unfold forcingStepsLowerBound
  by_cases hd : depth = 0
  · exact ⟨0, by simp [hd], by simp [hd], by simp⟩
  · refine ⟨(depth + r - 1) / r, by simp [hd, Nat.pos_iff_ne_zero.mp hr], ?_, ?_⟩
    · have h := Nat.div_add_mod (depth + r - 1) r
      have hmod : (depth + r - 1) % r < r := Nat.mod_lt _ hr
      grind
    · intro hs
      have h := Nat.div_add_mod (depth + r - 1) r
      have hmod : (depth + r - 1) % r < r := Nat.mod_lt _ hr
      obtain ⟨s', hs'⟩ : ∃ s', (depth + r - 1) / r = s' + 1 :=
        ⟨(depth + r - 1) / r - 1, by omega⟩
      rw [hs'] at h ⊢
      simp only [Nat.add_sub_cancel]
      grind

theorem forcing_steps_minimal (depth r s : Nat)
    (h : forcingStepsLowerBound depth r = some s) (t : Nat)
    (ht : depth ≤ t * r) : s ≤ t := by
  unfold forcingStepsLowerBound at h
  by_cases hd : depth = 0
  · simp [hd] at h; omega
  · by_cases hr : r = 0
    · simp [hd, hr] at h
    · simp [hd, hr] at h
      subst h
      have hr' : 0 < r := Nat.pos_of_ne_zero hr
      have hdiv := Nat.div_add_mod (depth + r - 1) r
      have hmod : (depth + r - 1) % r < r := Nat.mod_lt _ hr'
      by_cases hle : (depth + r - 1) / r ≤ t
      · exact hle
      · exfalso
        have hlt : t < (depth + r - 1) / r := by omega
        have hmul1 : (t + 1) * r ≤ ((depth + r - 1) / r) * r :=
          Nat.mul_le_mul_right r hlt
        have hmul2 : (t + 1) * r = t * r + r := by
          rw [Nat.add_mul, Nat.one_mul]
        grind

theorem refute_forcing_steps_zero_rate :
    forcingStepsLowerBound 1 0 = none ∧
    forcingStepsLowerBound 0 0 = some 0 := by decide

theorem refute_surface_bounds_depth :
    surfaceTrivialTask 0 1000 = (0, 1, 1000) ∧
    surfaceTrivialTask 1000 0 = (1000, 1, 0) := by decide

set_option maxRecDepth 8192 in
theorem steps_lower_bound_checks_count :
    stepsLowerBoundChecks = some 1570 := by
  decide

/-! ## 3.1.1 difficulty ladder -/

/-- `difficulty`: `d0 + n * delta` (Rust formula order). -/
def difficulty (d0 delta : Rational) (n : Nat) : Rational :=
  addRat d0 (mulRat delta (intRat (n : Int)))

/-- `success_p`: `1/2 + (cap - d)/2`. -/
def successP (d cap : Rational) : Rational :=
  addRat (newRat 1 2) (divRat (subRat cap d) (intRat 2))

/-- `bern_var`: `p * (1 - p)`. -/
def bernVar (p : Rational) : Rational :=
  mulRat p (subRat (intRat 1) p)

/-- `level_reward`: `1` iff answer equals the ideal. -/
def levelReward (ideal ans : Nat) : Rational :=
  if ans = ideal then intRat 1 else intRat 0

theorem difficulty_eq (d0 delta : Rational) (n : Nat) :
    difficulty d0 delta n = d0 + n * delta := by
  unfold difficulty
  rw [addRat_eq, mulRat_eq, intRat_eq]
  push_cast
  grind

theorem difficulty_strict_mono (d0 delta : Rational) (h : 0 < delta)
    (n : Nat) : difficulty d0 delta n < difficulty d0 delta (n + 1) := by
  rw [difficulty_eq, difficulty_eq]
  push_cast
  grind

theorem exists_nat_gt_rat (x : Rational) : ∃ n : Nat, x < n := by
  refine ⟨x.ceil.natAbs + 1, ?_⟩
  have h1 : x ≤ x.ceil := Rat.le_ceil
  have h2 : (x.ceil : Rat) ≤ x.ceil.natAbs := by
    have h3 : x.ceil ≤ (x.ceil.natAbs : Int) := Int.le_natAbs
    exact_mod_cast h3
  push_cast
  grind

theorem difficulty_unbounded (d0 delta target : Rational) (h : 0 < delta) :
    ∃ n : Nat, target < difficulty d0 delta n := by
  obtain ⟨n, hn⟩ := exists_nat_gt_rat ((target - d0) / delta)
  refine ⟨n, ?_⟩
  rw [difficulty_eq]
  have hmul : (target - d0) / delta * delta < n * delta :=
    Rat.mul_lt_mul_of_pos_right hn h
  have hdiv : (target - d0) / delta * delta = target - d0 :=
    Rat.div_mul_cancel (by grind)
  push_cast
  grind

theorem successP_eq (d cap : Rational) :
    successP d cap = 1 / 2 + (cap - d) / 2 := by
  unfold successP
  rw [addRat_eq, divRat_eq _ _ (by rw [intRat_eq]; decide),
    subRat_eq, intRat_eq]
  have h12 : newRat 1 2 = 1 / 2 := by
    rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]; grind
  rw [h12]
  push_cast
  grind

theorem bernVar_eq (p : Rational) : bernVar p = p * (1 - p) := by
  unfold bernVar
  rw [mulRat_eq, subRat_eq, intRat_eq]
  push_cast
  grind

theorem level_reward_iff (ideal ans : Nat) :
    levelReward ideal ans = intRat 1 ↔ ans = ideal := by
  unfold levelReward
  by_cases h : ans = ideal
  · simp [h]
  · simp [h, intRat_eq]

theorem successP_band_iff (d cap : Rational) :
    (1 / 4 ≤ successP d cap ∧ successP d cap ≤ 3 / 4) ↔
      (-1 / 2 ≤ cap - d ∧ cap - d ≤ 1 / 2) := by
  rw [successP_eq]
  constructor
  · intro h
    constructor <;> grind
  · intro h
    constructor <;> grind

theorem bernVar_band_floor (p : Rational)
    (h1 : 1 / 4 ≤ p) (h2 : p ≤ 3 / 4) : 3 / 16 ≤ bernVar p := by
  rw [bernVar_eq]
  have h : (0 : Rat) ≤ (p - 1 / 4) * (3 / 4 - p) :=
    Rat.mul_nonneg (by grind) (by grind)
  grind

theorem bernVar_extremes :
    bernVar (intRat 0) = intRat 0 ∧ bernVar (intRat 1) = intRat 0 := by
  constructor <;> simp only [bernVar_eq, intRat_eq] <;> grind

theorem refute_bernVar_floor_outside_band :
    bernVar (intRat 0) < 3 / 16 ∧ bernVar (newRat 1 8) < 3 / 16 := by
  constructor
  · simp only [bernVar_eq, intRat_eq]; grind
  · rw [bernVar_eq, newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]; grind

theorem refute_successP_always_probability :
    successP (intRat 0) (intRat 10) > 1 ∧
    successP (intRat 10) (intRat 0) < 0 := by
  constructor <;> simp only [successP_eq, intRat_eq] <;> grind

theorem refute_difficulty_flat_zero_delta (d0 : Rational) (n : Nat) :
    difficulty d0 (intRat 0) n = d0 := by
  rw [difficulty_eq, intRat_eq]
  grind

/-! ## 5.1.2 integration threshold -/

/-- `bridge_delta`: `I*c*b*g - d*h` (Rust formula order). -/
def bridgeDelta (i c b d g h : Rational) : Rational :=
  subRat (mulRat (mulRat (mulRat i c) b) g) (mulRat d h)

/-- `integration_threshold`: `d*h/(c*b*g)` iff `c*b*g > 0`. -/
def integrationThreshold (c b d g h : Rational) : Option Rational :=
  let denom := mulRat (mulRat c b) g
  if isPositive denom then some (divRat (mulRat d h) denom) else none

theorem bridgeDelta_eq (i c b d g h : Rational) :
    bridgeDelta i c b d g h = i * c * b * g - d * h := by
  unfold bridgeDelta
  rw [subRat_eq, mulRat_eq, mulRat_eq, mulRat_eq, mulRat_eq]

theorem integration_threshold_iff (c b d g h : Rational) :
    (integrationThreshold c b d g h).isSome = true ↔ 0 < c * b * g := by
  unfold integrationThreshold
  rw [mulRat_eq, mulRat_eq]
  by_cases hpos : isPositive (c * b * g) = true
  · rw [ite_eq_left hpos]
    simp [(isPositive_iff _).mp hpos]
  · rw [ite_eq_right hpos]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hlt
    exact hpos ((isPositive_iff _).mpr hlt)

theorem integration_threshold_value (c b d g h : Rational)
    (hpos : 0 < c * b * g) :
    integrationThreshold c b d g h = some (d * h / (c * b * g)) := by
  unfold integrationThreshold
  rw [mulRat_eq, mulRat_eq, ite_eq_left ((isPositive_iff _).mpr hpos),
    divRat_eq _ _ (Rat.ne_of_gt hpos), mulRat_eq]

theorem bridgeDelta_at_threshold (c b d g h : Rational)
    (hpos : 0 < c * b * g) :
    bridgeDelta (d * h / (c * b * g)) c b d g h = 0 := by
  rw [bridgeDelta_eq]
  have hden : c * b * g ≠ 0 := Rat.ne_of_gt hpos
  grind

theorem bridgeDelta_sign_flip (c b d g h step : Rational)
    (hpos : 0 < c * b * g) (hstep : 0 < step) :
    0 < bridgeDelta (d * h / (c * b * g) + step) c b d g h ∧
    bridgeDelta (d * h / (c * b * g) - step) c b d g h < 0 := by
  rw [bridgeDelta_eq, bridgeDelta_eq]
  have hden : c * b * g ≠ 0 := Rat.ne_of_gt hpos
  have hkey : (d * h / (c * b * g)) * c * b * g = d * h := by grind
  have hprod : 0 < step * (c * b * g) := Rat.mul_pos hstep hpos
  constructor <;> grind

theorem refute_threshold_no_rescue (c b d g h i0 : Rational)
    (hle : c * b * g ≤ 0) :
    ¬ (0 < bridgeDelta (i0 + 1) c b d g h ∧
       bridgeDelta (i0 - 1) c b d g h < 0) := by
  rw [bridgeDelta_eq, bridgeDelta_eq]
  intro hcon
  grind

theorem bridgeDelta_zero_bridge (i d g h : Rational) :
    bridgeDelta i 1 0 d g h = -(d * h) ∧
    bridgeDelta i 0 1 d g h = -(d * h) := by
  constructor <;> rw [bridgeDelta_eq] <;> grind

theorem refute_threshold_negative_denom :
    integrationThreshold (intRat (-1)) (intRat 1) (intRat 1)
      (intRat 1) (intRat 1) = none := by
  unfold integrationThreshold
  decide

/-! ## 5.1.3 propagation bound -/

/-- `geom`: `geom a 0 = 0`, `geom a (n+1) = a * geom a n + 1`,
    as the Rust loop fold. -/
def geom (a : Rational) : Nat → Rational
  | 0 => intRat 0
  | n + 1 => addRat (mulRat a (geom a n)) (intRat 1)

/-- `propagation_bound`: `alpha^n * d0 - beta * geom(alpha, n)`. -/
def propagationBound (alpha beta d0 : Rational) (n : Nat) : Rational :=
  subRat (mulRat (powRat alpha n) d0) (mulRat beta (geom alpha n))

/-- `equality_model`: iterate `d := alpha * d - beta`, `n` times. -/
def equalityModel (alpha beta d0 : Rational) : Nat → Rational
  | 0 => d0
  | n + 1 => subRat (mulRat alpha (equalityModel alpha beta d0 n)) beta

theorem geom_succ (a : Rational) (n : Nat) :
    geom a (n + 1) = a * geom a n + 1 := by
  show addRat (mulRat a (geom a n)) (intRat 1) = _
  rw [addRat_eq, mulRat_eq, intRat_eq]
  push_cast
  grind

theorem propagationBound_eq (alpha beta d0 : Rational) (n : Nat) :
    propagationBound alpha beta d0 n =
      alpha ^ n * d0 - beta * geom alpha n := by
  unfold propagationBound
  rw [subRat_eq, mulRat_eq, mulRat_eq, powRat_eq]

theorem equality_model_attains_bound (alpha beta d0 : Rational) (n : Nat) :
    equalityModel alpha beta d0 n = propagationBound alpha beta d0 n := by
  induction n with
  | zero =>
    show d0 = propagationBound alpha beta d0 0
    rw [propagationBound_eq]
    simp only [geom, intRat_eq]
    grind
  | succ k ih =>
    show subRat (mulRat alpha (equalityModel alpha beta d0 k)) beta = _
    rw [subRat_eq, mulRat_eq, ih, propagationBound_eq, propagationBound_eq,
      geom_succ, Rat.pow_succ]
    grind

/-- Slack sequences: `d := alpha * d - beta + slack` iterated. -/
def slackModel (alpha beta slack d0 : Rational) : Nat → Rational
  | 0 => d0
  | n + 1 => addRat (subRat (mulRat alpha (slackModel alpha beta slack d0 n))
      beta) slack

theorem slack_model_respects_bound (alpha beta slack d0 : Rational)
    (halpha : 0 ≤ alpha) (hslack : 0 ≤ slack) (n : Nat) :
    propagationBound alpha beta d0 n ≤ slackModel alpha beta slack d0 n := by
  induction n with
  | zero =>
    show propagationBound alpha beta d0 0 ≤ d0
    rw [propagationBound_eq]
    simp only [geom, intRat_eq]
    grind
  | succ k ih =>
    show propagationBound alpha beta d0 (k + 1) ≤
      addRat (subRat (mulRat alpha (slackModel alpha beta slack d0 k)) beta)
        slack
    rw [addRat_eq, subRat_eq, mulRat_eq, propagationBound_eq]
    have hgeom := geom_succ alpha k
    have hpow : alpha ^ (k + 1) = alpha ^ k * alpha := Rat.pow_succ alpha k
    have hbound : propagationBound alpha beta d0 k =
        alpha ^ k * d0 - beta * geom alpha k := propagationBound_eq alpha beta d0 k
    have hmul := Rat.mul_le_mul_of_nonneg_left ih halpha
    rw [hbound] at hmul
    have h1 : alpha ^ (k + 1) * d0 = alpha * (alpha ^ k * d0) := by
      rw [hpow]; grind
    have h2 : beta * geom alpha (k + 1) =
        alpha * (beta * geom alpha k) + beta := by
      rw [hgeom]; grind
    grind

theorem refute_propagation_bound_always_positive :
    propagationBound (intRat 1) (intRat 1) (intRat 0) 3 = intRat (-3) ∧
    equalityModel (intRat 1) (intRat 1) (intRat 0) 3 = intRat (-3) := by
  constructor
  · rw [propagationBound_eq, intRat_eq, intRat_eq, intRat_eq]
    simp only [geom, addRat_eq, mulRat_eq, intRat_eq]
    grind
  · simp only [equalityModel, subRat_eq, mulRat_eq, intRat_eq]
    grind

theorem refute_geom_is_power :
    geom (intRat 2) 3 = intRat 7 ∧ powRat (intRat 2) 3 = intRat 8 := by
  constructor
  · simp only [geom, addRat_eq, mulRat_eq, intRat_eq]
    grind
  · rw [powRat_eq, intRat_eq, intRat_eq]
    grind

theorem refute_slack_negative_breaks_bound :
    slackModel (intRat 1) (intRat 0) (intRat (-1)) (intRat 0) 2 <
      propagationBound (intRat 1) (intRat 0) (intRat 0) 2 := by
  rw [propagationBound_eq]
  simp only [slackModel, geom, addRat_eq, subRat_eq, mulRat_eq, intRat_eq]
  grind

/-! ## Counted grid checks (3.1.1 / 5.1.2 / 5.1.3 mirrors) -/

/-- Rust `Rational == Rational`: reduced-field equality. -/
def ratEq (a b : Rational) : Bool := a.num == b.num && a.den == b.den

/-- Unbounded-witness search of `difficulty_ladder_checks`:
    smallest `n` with `difficulty d0 delta n > target`, fuelled at
    the Rust assertion bound `100000`. -/
def unboundedWitness (d0 delta target : Rational) : Nat → Nat → Nat
  | _, 0 => 100000
  | n, fuel + 1 =>
    if cmpRat (difficulty d0 delta n) target = Ordering.gt then n
    else unboundedWitness d0 delta target (n + 1) fuel

/-- The grid assertions of `difficulty_ladder_checks`, in order. -/
def difficultyChecks : List Bool :=
  ([intRat 0, newRat 1 2, intRat 3].flatMap fun d0 =>
    [newRat 1 4, intRat 1, newRat 3 2].flatMap fun delta =>
      ((List.range 21).flatMap fun n =>
        [ratEq (difficulty d0 delta n)
          (addRat d0 (mulRat delta (intRat (n : Int))))] ++
        (if n > 0 then
          [decide (cmpRat (difficulty d0 delta n)
            (difficulty d0 delta (n - 1)) = Ordering.gt)]
        else [])) ++
      ([intRat 0, intRat 10, intRat 100].map fun target =>
        decide (cmpRat
          (difficulty d0 delta (unboundedWitness d0 delta target 0 100000))
          target = Ordering.gt))) ++
  ((List.range 16).flatMap fun rung =>
    let ideal := rung * 7 + 3
    (List.range 128).map fun ans =>
      decide ((ratEq (levelReward ideal ans) (intRat 1)) = decide (ans = ideal))) ++
  ((List.range 9).flatMap fun dIdx =>
    let dNum : Int := Int.ofNat dIdx - 4
    (List.range 9).flatMap fun gapIdx =>
      let gapNum : Int := Int.ofNat gapIdx - 4
      let d := newRat dNum 2
      let cap := addRat d (newRat gapNum 4)
      let p := successP d cap
      let inBand := cmpRat p (newRat 1 4) != Ordering.lt &&
        cmpRat p (newRat 3 4) != Ordering.gt
      [decide (inBand = decide (gapNum.natAbs ≤ 2))] ++
      (if inBand then
        [decide (cmpRat (bernVar p) (newRat 3 16) != Ordering.lt)] ++
        ([1, 4, 16].map fun g =>
          decide (cmpRat
            (mulRat (intRat g) (divRat (bernVar p) (intRat g)))
            (newRat 3 16) != Ordering.lt))
      else [])) ++
  ((List.range 17).flatMap fun pNum =>
    let p := newRat (Int.ofNat pNum) 16
    if cmpRat p (newRat 1 4) != Ordering.lt &&
        cmpRat p (newRat 3 4) != Ordering.gt then
      [decide (cmpRat (bernVar p) (newRat 3 16) != Ordering.lt)]
    else []) ++
  [ratEq (bernVar (intRat 0)) (intRat 0),
   ratEq (bernVar (intRat 1)) (intRat 0)]

/-- `difficulty_ladder_checks` as a counted fold. -/
def difficultyLadderChecks : Checker := checkAll difficultyChecks

/-- Sign-grid assertions of `integration_threshold_checks`. -/
def integrationGridChecks (vals : List Rational) : List Bool :=
  vals.flatMap fun c =>
    vals.flatMap fun b =>
      vals.flatMap fun g =>
        [(intRat 1, intRat 1), (newRat 1 2, intRat 3),
         (intRat 0, intRat 2)].flatMap fun (d, h) =>
          let denom := mulRat (mulRat c b) g
          let thr := integrationThreshold c b d g h
          [decide (thr.isSome = isPositive denom)] ++
          (match thr with
           | some i0 =>
             [ratEq i0 (divRat (mulRat d h) denom)] ++
             ([newRat 1 8, intRat 1, intRat 5].flatMap fun step =>
               [isPositive (bridgeDelta (addRat i0 step) c b d g h),
                isNegative (bridgeDelta (subRat i0 step) c b d g h)]) ++
             [ratEq (bridgeDelta i0 c b d g h) (intRat 0)]
           | none =>
             vals.map fun i0 =>
               let diff := subRat
                 (bridgeDelta (addRat i0 (intRat 1)) c b d g h)
                 (bridgeDelta (subRat i0 (intRat 1)) c b d g h)
               decide (ratEq diff (mulRat (intRat 2) denom) &&
                 !isPositive diff))

/-- Zero-bridge assertions of `integration_threshold_checks`. -/
def integrationZeroChecks (vals : List Rational) : List Bool :=
  vals.flatMap fun i =>
    [(intRat 1, intRat 0, intRat 2, intRat 3, newRat 1 2),
     (intRat 0, intRat 1, intRat 2, intRat 3, newRat 1 2),
     (intRat 0, intRat 0, intRat 0, intRat 5, intRat 7)].map
      fun (c, b, d, g, h) =>
        ratEq (bridgeDelta i c b d g h) (negRat (mulRat d h))

/-- The grid assertions of `integration_threshold_checks`, in order. -/
def integrationChecks : List Bool :=
  let vals : List Rational :=
    [intRat (-1), newRat (-1) 2, intRat 0, newRat 1 2, intRat 1, intRat 2]
  integrationGridChecks vals ++ integrationZeroChecks vals

/-- `integration_threshold_checks` as a counted fold. -/
def integrationThresholdChecks : Checker := checkAll integrationChecks

/-- Path-indexed equality model loop: fill path vertices
    `n, n-1, ...` from the previous vertex value. -/
def pathGo (alpha beta : Rational) (path : List Nat) (n : Nat) :
    Nat → Array Rational → Array Rational
  | 0, v => v
  | k + 1, v =>
    let i := n - (k + 1)
    pathGo alpha beta path n k
      (v.set! path[i + 1]! (subRat (mulRat alpha (v[path[i]!]!)) beta))

/-- Path-indexed equality model of `propagation_bound_checks`:
    values along vertices `1, 4, 7, ...` of a zero array. -/
def pathModel (alpha beta d0 : Rational) (n : Nat) : Rational :=
  let path : List Nat := (List.range (n + 1)).map fun i => i * 3 + 1
  let vals0 : Array Rational := Array.replicate (3 * n + 2) (intRat 0)
  let vals := vals0.set! (path[0]!) d0
  (pathGo alpha beta path n n vals)[path[n]!]!

/-- The grid assertions of `propagation_bound_checks`, in order. -/
def propagationChecks : List Bool :=
  ([intRat 0, newRat 1 4, newRat 1 2, newRat 9 10, intRat 1,
    newRat 3 2].flatMap fun alpha =>
    [intRat 0, newRat 1 8, intRat 1].flatMap fun beta =>
      [intRat 0, intRat 1, intRat 5].flatMap fun d0 =>
        (List.range 13).flatMap fun n =>
          [ratEq (equalityModel alpha beta d0 n)
            (propagationBound alpha beta d0 n)] ++
          ([newRat 1 16, intRat 1].map fun slack =>
            decide (cmpRat (slackModel alpha beta slack d0 n)
              (propagationBound alpha beta d0 n) != Ordering.lt)) ++
          [ratEq (pathModel alpha beta d0 n)
            (propagationBound alpha beta d0 n)]) ++
  [ratEq (mulRat (mulRat (newRat 1 2) (newRat 4 5)) (newRat 3 4))
    (newRat 3 10)] ++
  ((List.range 11).map fun n =>
    ratEq (equalityModel (newRat 3 10) (newRat 1 8) (intRat 2) n)
      (propagationBound (newRat 3 10) (newRat 1 8) (intRat 2) n))

/-- `propagation_bound_checks` as a counted fold. -/
def propagationBoundChecks : Checker := checkAll propagationChecks





theorem ratEq_iff (a b : Rational) : ratEq a b = true ↔ a = b := by
  unfold ratEq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    cases a with
    | mk' anum aden _ _ =>
      cases b with
      | mk' bnum bden _ _ =>
        simp only [] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
  · intro h
    subst h
    exact ⟨rfl, rfl⟩

theorem ratEq_self (a : Rational) : ratEq a a = true :=
  (ratEq_iff a a).mpr rfl

theorem cmp_ne_lt_iff (a b : Rational) :
    (cmpRat a b != Ordering.lt) = true ↔ b ≤ a := by
  have h := (cmpRat_trichotomy a b).1
  constructor
  · intro hne
    by_cases hlt : a < b
    · rw [h.mpr hlt] at hne
      simp at hne
    · grind
  · intro hle
    by_cases hlt : a < b
    · grind
    · have : cmpRat a b ≠ Ordering.lt := by
        intro hcmp
        exact hlt (h.mp hcmp)
      simp [this]

theorem cmp_eq_gt_iff (a b : Rational) :
    (cmpRat a b = Ordering.gt) ↔ b < a :=
  (cmpRat_trichotomy a b).2.2

theorem unbounded_witness_spec (d0 delta target : Rational)
    (n fuel m : Nat) (hm1 : n ≤ m) (hm2 : m < n + fuel)
    (hm3 : target < difficulty d0 delta m) :
    target < difficulty d0 delta (unboundedWitness d0 delta target n fuel) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold unboundedWitness
    by_cases hgt : cmpRat (difficulty d0 delta n) target = Ordering.gt
    · rw [ite_eq_left hgt]
      exact (cmp_eq_gt_iff _ _).mp hgt
    · rw [ite_eq_right hgt]
      apply ih (n := n + 1)
      · by_cases hnm : n = m
        · subst hnm
          exfalso
          exact hgt ((cmp_eq_gt_iff _ _).mpr hm3)
        · omega
      · omega


theorem path_model_eq (alpha beta d0 : Rational) (n : Nat) :
    pathModel alpha beta d0 n = equalityModel alpha beta d0 n := by
  have hpath : ∀ m, m ≤ n →
      ((List.range (n + 1)).map fun i => i * 3 + 1)[m]! = m * 3 + 1 := by
    intro m hm
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega)]
    simp
  have hsize : ∀ (v : Array Rational) (i : Nat) (x : Rational),
      (v.set! i x).size = v.size := by
    intro v i x
    simp [Array.set!]
  have key : ∀ (k : Nat) (v : Array Rational), k ≤ n →
      v.size = 3 * n + 2 →
      (∀ m, m ≤ n - k → v[m * 3 + 1]! = equalityModel alpha beta d0 m) →
      ∀ m, m ≤ n →
        (pathGo alpha beta ((List.range (n + 1)).map fun i => i * 3 + 1)
          n k v)[m * 3 + 1]! = equalityModel alpha beta d0 m := by
    intro k
    induction k with
    | zero =>
      intro v _ _ hv m hm
      exact hv m (by omega)
    | succ k ih =>
      intro v hk hvsize hv m hm
      show (pathGo alpha beta ((List.range (n + 1)).map fun i => i * 3 + 1)
          n k (v.set!
            (((List.range (n + 1)).map fun i => i * 3 + 1)[n - (k + 1) + 1]!)
            (subRat (mulRat alpha
              (v[((List.range (n + 1)).map fun i => i * 3 + 1)[n - (k + 1)]!]!))
              beta)))[m * 3 + 1]! = equalityModel alpha beta d0 m
      have hile : n - (k + 1) ≤ n := by omega
      have hi1le : n - (k + 1) + 1 ≤ n := by omega
      rw [hpath _ hi1le, hpath _ hile]
      refine ih _ (by omega) ?_ ?_ m hm
      · rw [hsize]; exact hvsize
      · intro m' hm'
        by_cases hmeq : m' = n - (k + 1) + 1
        · subst hmeq
          rw [Array.getElem!_set!_self _ _ _ (by rw [hvsize]; omega)]
          have hprev := hv (n - (k + 1)) (by omega)
          rw [hprev]
          rfl
        · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
          exact hv m' (by omega)
  unfold pathModel
  dsimp only
  rw [hpath n (by omega), hpath 0 (by omega)]
  have hinit : ∀ m, m ≤ n - n →
      (((Array.replicate (3 * n + 2) (intRat 0)).set! (0 * 3 + 1) d0)[m * 3 + 1]!) =
        equalityModel alpha beta d0 m := by
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Array.getElem!_set!_self _ _ _ (by simp)]
    rfl
  have h := key n _ (by omega) (by simp) hinit n (by omega)
  exact h

theorem intRat_nonneg (n : Int) (h : 0 ≤ n) : 0 ≤ intRat n := by
  rw [intRat_eq]
  exact_mod_cast h

theorem intRat_pos (n : Int) (h : 0 < n) : 0 < intRat n := by
  rw [intRat_eq]
  exact_mod_cast h

theorem newRat_nonneg (num den : Int) (hnum : 0 ≤ num) (hden : 0 < den) :
    0 ≤ newRat num den := by
  rw [newRat_eq_divInt _ _ (by omega), Rat.divInt_eq_div]
  have hnum' : (0 : Rat) ≤ (num : Rat) := by exact_mod_cast hnum
  have hden' : (0 : Rat) < (den : Rat) := by exact_mod_cast hden
  have hinv : (0 : Rat) < (den : Rat)⁻¹ := Rat.inv_pos.mpr hden'
  rw [Rat.div_def]
  exact Rat.mul_nonneg hnum' (Rat.le_of_lt hinv)

theorem newRat_pos (num den : Int) (hnum : 0 < num) (hden : 0 < den) :
    0 < newRat num den := by
  rw [newRat_eq_divInt _ _ (by omega), Rat.divInt_eq_div]
  have hnum' : (0 : Rat) < (num : Rat) := by exact_mod_cast hnum
  have hden' : (0 : Rat) < (den : Rat) := by exact_mod_cast hden
  have hinv : (0 : Rat) < (den : Rat)⁻¹ := Rat.inv_pos.mpr hden'
  rw [Rat.div_def]
  exact Rat.mul_pos hnum' hinv

theorem propagation_checks_all :
    ∀ c ∈ propagationChecks, c = true := by
  intro c hc
  unfold propagationChecks at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (⟨alpha, halpha, beta, _, d0, _, n, _, hc⟩ | hc) |
    ⟨n, _, hc⟩
  · rcases hc with (hc | ⟨slack, hslack, hc⟩) | hc
    · rw [hc]
      exact (ratEq_iff _ _).mpr (equality_model_attains_bound alpha beta d0 n)
    · rw [← hc]
      simp only [decide_eq_true_eq]
      rw [cmp_ne_lt_iff]
      have halpha0 : 0 ≤ alpha := by
        rcases halpha with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact intRat_nonneg _ (by decide) | exact newRat_nonneg _ _ (by decide) (by decide)
      have hslack0 : 0 ≤ slack := by
        rcases hslack with rfl | rfl <;> first | exact intRat_nonneg _ (by decide) | exact newRat_nonneg _ _ (by decide) (by decide)
      exact slack_model_respects_bound alpha beta slack d0 halpha0 hslack0 n
    · rw [hc]
      exact (ratEq_iff _ _).mpr (by
        rw [path_model_eq]
        exact equality_model_attains_bound alpha beta d0 n)
  · rw [hc]
    decide
  · rw [← hc]
    exact (ratEq_iff _ _).mpr
      (equality_model_attains_bound (newRat 3 10) (newRat 1 8) (intRat 2) n)

set_option maxRecDepth 1000000 in
theorem propagation_checks_length : propagationChecks.length = 2820 := by
  decide

theorem propagation_bound_checks_count :
    propagationBoundChecks = some 2820 := by
  unfold propagationBoundChecks
  rw [checkAll_eq_some_length _ propagation_checks_all,
    propagation_checks_length]

theorem difficulty_checks_all :
    ∀ c ∈ difficultyChecks, c = true := by
  intro c hc
  unfold difficultyChecks at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((hc | hc) | hc) | hc) | hc
  · -- ladder grid
    obtain ⟨d0, hd0, delta, hdelta, hc⟩ := hc
    rcases hc with ⟨n, _, hc⟩ | ⟨target, htarget, hc⟩
    · rcases hc with hc | hc
      · rw [hc]
        exact ratEq_self _
      · by_cases hn : n > 0
        · rw [ite_eq_left hn] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rw [hc]
          simp only [decide_eq_true_eq]
          rw [cmp_eq_gt_iff]
          have hdelta0 : 0 < delta := by
            rcases hdelta with rfl | rfl | rfl
            · exact newRat_pos _ _ (by decide) (by decide)
            · exact intRat_pos _ (by decide)
            · exact newRat_pos _ _ (by decide) (by decide)
          have h := difficulty_strict_mono d0 delta hdelta0 (n - 1)
          have hn1 : n - 1 + 1 = n := by omega
          rw [hn1] at h
          exact h
        · rw [ite_eq_right hn] at hc
          simp at hc
    · rw [← hc]
      simp only [decide_eq_true_eq, cmp_eq_gt_iff]
      have hd00 : 0 ≤ d0 := by
        rcases hd0 with rfl | rfl | rfl
        · exact intRat_nonneg _ (by decide)
        · exact newRat_nonneg _ _ (by decide) (by decide)
        · exact intRat_nonneg _ (by decide)
      have hdelta14 : newRat 1 4 ≤ delta := by
        rcases hdelta with rfl | rfl | rfl
        · exact Rat.le_refl
        · rw [intRat_eq, newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
          grind
        · rw [newRat_eq_divInt _ _ (by decide), newRat_eq_divInt _ _ (by decide),
            Rat.divInt_eq_div, Rat.divInt_eq_div]
          grind
      have htarget100 : target ≤ 100 := by
        rcases htarget with rfl | rfl | rfl <;>
          simp only [intRat_eq] <;> grind
      apply unbounded_witness_spec d0 delta target 0 100000 401
      · omega
      · omega
      · rw [difficulty_eq]
        have hmul : (401 : Rat) * newRat 1 4 ≤ 401 * delta :=
          Rat.mul_le_mul_of_nonneg_left hdelta14 (by grind)
        have h14 : newRat 1 4 = 1 / 4 := by
          rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
          grind
        rw [h14] at hmul
        push_cast
        grind
  · -- reward grid
    obtain ⟨rung, _, ans, _, hc⟩ := hc
    rw [← hc]
    simp only [decide_eq_true_eq]
    have h := level_reward_iff (rung * 7 + 3) ans
    by_cases hcase : ans = rung * 7 + 3
    · rw [decide_eq_true_eq.mpr hcase]
      exact (ratEq_iff _ _).mpr (h.mpr hcase)
    · rw [decide_eq_false_iff_not.mpr hcase]
      by_cases hreq : ratEq (levelReward (rung * 7 + 3) ans) (intRat 1) = true
      · exfalso
        exact hcase (h.mp ((ratEq_iff _ _).mp hreq))
      · simp [hreq]
  · -- band grid
    obtain ⟨dIdx, _, gapIdx, hgapIdx, hc⟩ := hc
    let d : Rational := newRat (Int.ofNat dIdx - 4) 2
    let cap : Rational := addRat d (newRat (Int.ofNat gapIdx - 4) 4)
    let p : Rational := successP d cap
    have hd : d = newRat (Int.ofNat dIdx - 4) 2 := rfl
    have hcap : cap = addRat d (newRat (Int.ofNat gapIdx - 4) 4) := rfl
    have hp : p = successP d cap := rfl
    rw [← hd] at hc
    rw [← hcap] at hc
    rw [← hp] at hc
    have hgap : cap - d = newRat (Int.ofNat gapIdx - 4) 4 := by
      rw [hcap, addRat_eq]
      grind
    have hinBand : ((cmpRat p (newRat 1 4) != Ordering.lt &&
        cmpRat p (newRat 3 4) != Ordering.gt) = true) ↔
        (1 / 4 ≤ p ∧ p ≤ 3 / 4) := by
      constructor
      · intro h
        simp only [Bool.and_eq_true] at h
        constructor
        · have := (cmp_ne_lt_iff p (newRat 1 4)).mp h.1
          have h14 : newRat 1 4 = 1 / 4 := by
            rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
            grind
          rw [h14] at this
          exact this
        · by_cases hle : p ≤ 3 / 4
          · exact hle
          · exfalso
            have hgt : cmpRat p (newRat 3 4) = Ordering.gt := by
              rw [cmp_eq_gt_iff]
              have h34 : newRat 3 4 = 3 / 4 := by
                rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
                grind
              rw [h34]
              grind
            rw [hgt] at h
            simp at h
      · intro h
        simp only [Bool.and_eq_true]
        constructor
        · rw [cmp_ne_lt_iff]
          have h14 : newRat 1 4 = 1 / 4 := by
            rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
            grind
          rw [h14]
          exact h.1
        · by_cases hgt : cmpRat p (newRat 3 4) = Ordering.gt
          · exfalso
            have := (cmp_eq_gt_iff p (newRat 3 4)).mp hgt
            have h34 : newRat 3 4 = 3 / 4 := by
              rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
              grind
            rw [h34] at this
            grind
          · simp [hgt]
    rcases hc with hc | hc
    · rw [hc]
      simp only [decide_eq_true_eq]
      have hiff : (1 / 4 ≤ p ∧ p ≤ 3 / 4) ↔
          (Int.ofNat gapIdx - 4).natAbs ≤ 2 := by
        rw [hp, successP_band_iff, hgap]
        constructor
        · intro h
          have hgapval : newRat (Int.ofNat gapIdx - 4) 4 =
              ((Int.ofNat gapIdx - 4 : Int) : Rat) / 4 := by
            rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
            grind
          rw [hgapval] at h
          have h1 : (-2 : Int) ≤ Int.ofNat gapIdx - 4 := by
            by_cases hle : (-2 : Int) ≤ Int.ofNat gapIdx - 4
            · exact hle
            · exfalso
              have hle' : Int.ofNat gapIdx - 4 ≤ -3 := by omega
              have : ((Int.ofNat gapIdx - 4 : Int) : Rat) ≤ -3 := by
                exact Rat.intCast_le_intCast.mpr hle'
              grind
          have h2 : Int.ofNat gapIdx - 4 ≤ 2 := by
            by_cases hle : Int.ofNat gapIdx - 4 ≤ 2
            · exact hle
            · exfalso
              have hle' : 3 ≤ Int.ofNat gapIdx - 4 := by omega
              have : (3 : Rat) ≤ ((Int.ofNat gapIdx - 4 : Int) : Rat) := by
                exact Rat.intCast_le_intCast.mpr hle'
              grind
          omega
        · intro h
          have hgapval : newRat (Int.ofNat gapIdx - 4) 4 =
              ((Int.ofNat gapIdx - 4 : Int) : Rat) / 4 := by
            rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
            grind
          rw [hgapval]
          have h1 : (-2 : Int) ≤ Int.ofNat gapIdx - 4 := by omega
          have h2 : Int.ofNat gapIdx - 4 ≤ 2 := by omega
          have h1' : (-2 : Rat) ≤ ((Int.ofNat gapIdx - 4 : Int) : Rat) := by
            exact Rat.intCast_le_intCast.mpr h1
          have h2' : ((Int.ofNat gapIdx - 4 : Int) : Rat) ≤ 2 := by
            exact Rat.intCast_le_intCast.mpr h2
          constructor <;> grind
      by_cases hband : (cmpRat p (newRat 1 4) != Ordering.lt &&
          cmpRat p (newRat 3 4) != Ordering.gt) = true
      · rw [hband, decide_eq_true_eq.mpr (hiff.mp (hinBand.mp hband))]
      · have hband' : (cmpRat p (newRat 1 4) != Ordering.lt &&
            cmpRat p (newRat 3 4) != Ordering.gt) = false := by
          cases hval : (cmpRat p (newRat 1 4) != Ordering.lt &&
              cmpRat p (newRat 3 4) != Ordering.gt) with
          | true => exact absurd hval hband
          | false => rfl
        rw [hband']
        have hnot : ¬ (Int.ofNat gapIdx - 4).natAbs ≤ 2 := by
          intro hle
          exact hband (hinBand.mpr (hiff.mpr hle))
        rw [decide_eq_false_iff_not.mpr hnot]
    · by_cases hband : (cmpRat p (newRat 1 4) != Ordering.lt &&
          cmpRat p (newRat 3 4) != Ordering.gt) = true
      · rw [ite_eq_left hband] at hc
        simp only [List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        have hpband := hinBand.mp hband
        have hfloor : newRat 3 16 ≤ bernVar p := by
          have h := bernVar_band_floor p hpband.1 hpband.2
          have h316 : newRat 3 16 = 3 / 16 := by
            rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
            grind
          rw [h316]
          exact h
        rcases hc with hc | ⟨g, hg, hc⟩
        · rw [hc]
          simp only [decide_eq_true_eq, cmp_ne_lt_iff]
          exact hfloor
        · rw [← hc]
          simp only [decide_eq_true_eq, cmp_ne_lt_iff]
          have hg0 : intRat g ≠ 0 := by
            rcases hg with rfl | rfl | rfl <;> simp [intRat_eq]
          have heq : mulRat (intRat g) (divRat (bernVar p) (intRat g)) =
              bernVar p := by
            rw [mulRat_eq, divRat_eq _ _ hg0]
            grind
          rw [heq]
          exact hfloor
      · rw [ite_eq_right hband] at hc
        simp at hc
  · -- variance grid
    obtain ⟨pNum, _, hc⟩ := hc
    by_cases hband : (cmpRat (newRat (Int.ofNat pNum) 16) (newRat 1 4) !=
        Ordering.lt &&
        cmpRat (newRat (Int.ofNat pNum) 16) (newRat 3 4) !=
          Ordering.gt) = true
    · rw [ite_eq_left hband] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rw [hc]
      simp only [decide_eq_true_eq, cmp_ne_lt_iff]
      have hpband : 1 / 4 ≤ newRat (Int.ofNat pNum) 16 ∧
          newRat (Int.ofNat pNum) 16 ≤ 3 / 4 := by
        simp only [Bool.and_eq_true] at hband
        constructor
        · have := (cmp_ne_lt_iff _ _).mp hband.1
          have h14 : newRat 1 4 = 1 / 4 := by
            rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
            grind
          rw [h14] at this
          exact this
        · by_cases hle : newRat (Int.ofNat pNum) 16 ≤ 3 / 4
          · exact hle
          · exfalso
            have hgt : cmpRat (newRat (Int.ofNat pNum) 16) (newRat 3 4) =
                Ordering.gt := by
              rw [cmp_eq_gt_iff]
              have h34 : newRat 3 4 = 3 / 4 := by
                rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
                grind
              rw [h34]
              grind
            rw [hgt] at hband
            simp at hband
      have h := bernVar_band_floor _ hpband.1 hpband.2
      have h316 : newRat 3 16 = 3 / 16 := by
        rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]
        grind
      rw [h316]
      exact h
    · rw [ite_eq_right hband] at hc
      simp at hc
  · -- extremes
    rcases hc with hc | hc <;> rw [hc] <;>
      exact (ratEq_iff _ _).mpr (by
        first
          | exact bernVar_extremes.1
          | exact bernVar_extremes.2)

set_option maxRecDepth 1000000 in
theorem difficulty_checks_length : difficultyChecks.length = 2716 := by
  decide

theorem difficulty_ladder_checks_count :
    difficultyLadderChecks = some 2716 := by
  unfold difficultyLadderChecks
  rw [checkAll_eq_some_length _ difficulty_checks_all,
    difficulty_checks_length]

theorem integration_checks_all :
    ∀ c ∈ integrationChecks, c = true := by
  intro c hc
  unfold integrationChecks integrationGridChecks integrationZeroChecks at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | hc
  · obtain ⟨c1, _, b, _, g, _, ⟨d, h⟩, _, hc⟩ := hc
    have hdenom : mulRat (mulRat c1 b) g = c1 * b * g := by
      rw [mulRat_eq, mulRat_eq]
    rcases hc with hc | hc
    · rw [hc]
      simp only [decide_eq_true_eq]
      by_cases hpos : 0 < c1 * b * g
      · have h1 : (integrationThreshold c1 b d g h).isSome = true :=
          (integration_threshold_iff c1 b d g h).mpr hpos
        have h2 : isPositive (mulRat (mulRat c1 b) g) = true :=
          (isPositive_iff _).mpr (by rw [hdenom]; exact hpos)
        rw [h1, h2]
      · have h1 : (integrationThreshold c1 b d g h).isSome = false := by
          cases hthr : integrationThreshold c1 b d g h with
          | none => rfl
          | some i0 =>
            exfalso
            exact hpos ((integration_threshold_iff c1 b d g h).mp (by
              rw [hthr]; rfl))
        have h2 : isPositive (mulRat (mulRat c1 b) g) = false := by
          cases hval : isPositive (mulRat (mulRat c1 b) g) with
          | false => rfl
          | true =>
            exfalso
            exact hpos (by
              have := (isPositive_iff _).mp hval
              rw [hdenom] at this
              exact this)
        rw [h1, h2]
    · cases hthr : integrationThreshold c1 b d g h with
      | some i0 =>
        rw [hthr] at hc
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        have hpos : 0 < c1 * b * g :=
          (integration_threshold_iff c1 b d g h).mp (by rw [hthr]; rfl)
        have hi0 : i0 = d * h / (c1 * b * g) := by
          have hval := integration_threshold_value c1 b d g h hpos
          rw [hthr] at hval
          exact Option.some.inj hval
        rcases hc with (hc | ⟨step, hstep, hc⟩) | hc
        · rw [hc]
          exact (ratEq_iff _ _).mpr (by
            rw [hi0, divRat_eq _ _ (by rw [hdenom]; exact Rat.ne_of_gt hpos),
              mulRat_eq, hdenom])
        · have hstep0 : 0 < step := by
            rcases hstep with rfl | rfl | rfl
            · exact newRat_pos _ _ (by decide) (by decide)
            · exact intRat_pos _ (by decide)
            · exact intRat_pos _ (by decide)
          have hflip := bridgeDelta_sign_flip c1 b d g h step hpos hstep0
          rcases hc with hc | hc
          · rw [hc]
            rw [isPositive_iff, addRat_eq, hi0]
            exact hflip.1
          · rw [hc]
            rw [isNegative_iff, subRat_eq, hi0]
            exact hflip.2
        · rw [hc]
          exact (ratEq_iff _ _).mpr (by
            rw [hi0, bridgeDelta_at_threshold c1 b d g h hpos, intRat_eq]
            grind)
      | none =>
        rw [hthr] at hc
        simp only [List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false] at hc
        obtain ⟨i0, _, hc⟩ := hc
        rw [← hc]
        have hle : c1 * b * g ≤ 0 := by
          by_cases hpos : 0 < c1 * b * g
          · exfalso
            have h1 := (integration_threshold_iff c1 b d g h).mpr hpos
            rw [hthr] at h1
            simp at h1
          · grind
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        have hdiff : subRat
            (bridgeDelta (addRat i0 (intRat 1)) c1 b d g h)
            (bridgeDelta (subRat i0 (intRat 1)) c1 b d g h) =
            mulRat (intRat 2) (mulRat (mulRat c1 b) g) := by
          rw [subRat_eq, bridgeDelta_eq, bridgeDelta_eq, addRat_eq,
            subRat_eq, intRat_eq, mulRat_eq, intRat_eq, hdenom]
          push_cast
          grind
        constructor
        · exact (ratEq_iff _ _).mpr hdiff
        · have hnotpos : ¬ 0 < subRat
              (bridgeDelta (addRat i0 (intRat 1)) c1 b d g h)
              (bridgeDelta (subRat i0 (intRat 1)) c1 b d g h) := by
            rw [hdiff, mulRat_eq, intRat_eq, hdenom]
            push_cast
            grind
          cases hval : isPositive (subRat
              (bridgeDelta (addRat i0 (intRat 1)) c1 b d g h)
              (bridgeDelta (subRat i0 (intRat 1)) c1 b d g h)) with
          | false => rfl
          | true =>
            exfalso
            exact hnotpos ((isPositive_iff _).mp hval)
  · obtain ⟨i, _, ⟨c1, b, d, g, h⟩, htuple, hc⟩ := hc
    rw [← hc]
    exact (ratEq_iff _ _).mpr (by
      rw [bridgeDelta_eq, negRat_eq, mulRat_eq]
      rcases htuple with htuple | htuple | htuple <;>
        simp only [Prod.mk.injEq] at htuple <;>
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := htuple <;>
        simp only [intRat_eq] <;>
        first
          | grind
          | (rw [newRat_eq_divInt _ _ (by decide), Rat.divInt_eq_div]; grind))

set_option maxRecDepth 1000000 in
theorem integration_checks_length : integrationChecks.length = 4932 := by
  decide

theorem integration_threshold_checks_count :
    integrationThresholdChecks = some 4932 := by
  unfold integrationThresholdChecks
  rw [checkAll_eq_some_length _ integration_checks_all,
    integration_checks_length]

theorem refute_checks_count_is_evidence_alone :
    stepsLowerBoundChecks = some 1570 ∧
    difficultyLadderChecks = some 2716 ∧
    integrationThresholdChecks = some 4932 ∧
    propagationBoundChecks = some 2820 :=
  ⟨steps_lower_bound_checks_count, difficulty_ladder_checks_count,
   integration_threshold_checks_count, propagation_bound_checks_count⟩

#print axioms num_div_den
#print axioms gcdI_dvd_left
#print axioms gcdI_dvd_right
#print axioms newRat_eq_divInt
#print axioms intRat_eq
#print axioms addRat_eq
#print axioms subRat_eq
#print axioms mulRat_eq
#print axioms divRat_eq
#print axioms negRat_eq
#print axioms powRat_eq
#print axioms denominator_pos
#print axioms isPositive_iff
#print axioms isNegative_iff
#print axioms cross_lt_iff
#print axioms cmpRat_trichotomy
#print axioms checkAll_eq_some_length
#print axioms surface_trivial_task_fields
#print axioms forcing_steps_attained
#print axioms forcing_steps_minimal
#print axioms refute_forcing_steps_zero_rate
#print axioms refute_surface_bounds_depth
#print axioms steps_lower_bound_checks_count
#print axioms difficulty_eq
#print axioms difficulty_strict_mono
#print axioms exists_nat_gt_rat
#print axioms difficulty_unbounded
#print axioms successP_eq
#print axioms bernVar_eq
#print axioms level_reward_iff
#print axioms successP_band_iff
#print axioms bernVar_band_floor
#print axioms bernVar_extremes
#print axioms refute_bernVar_floor_outside_band
#print axioms refute_successP_always_probability
#print axioms refute_difficulty_flat_zero_delta
#print axioms bridgeDelta_eq
#print axioms integration_threshold_iff
#print axioms integration_threshold_value
#print axioms bridgeDelta_at_threshold
#print axioms bridgeDelta_sign_flip
#print axioms refute_threshold_no_rescue
#print axioms bridgeDelta_zero_bridge
#print axioms refute_threshold_negative_denom
#print axioms geom_succ
#print axioms propagationBound_eq
#print axioms equality_model_attains_bound
#print axioms slack_model_respects_bound
#print axioms refute_propagation_bound_always_positive
#print axioms refute_geom_is_power
#print axioms refute_slack_negative_breaks_bound
#print axioms ratEq_iff
#print axioms ratEq_self
#print axioms cmp_ne_lt_iff
#print axioms cmp_eq_gt_iff
#print axioms unbounded_witness_spec
#print axioms path_model_eq
#print axioms intRat_nonneg
#print axioms intRat_pos
#print axioms newRat_nonneg
#print axioms newRat_pos
#print axioms propagation_checks_all
#print axioms propagation_checks_length
#print axioms propagation_bound_checks_count
#print axioms difficulty_checks_all
#print axioms difficulty_checks_length
#print axioms difficulty_ladder_checks_count
#print axioms integration_checks_all
#print axioms integration_checks_length
#print axioms integration_threshold_checks_count
#print axioms refute_checks_count_is_evidence_alone

end TierBMirrorsDirect
