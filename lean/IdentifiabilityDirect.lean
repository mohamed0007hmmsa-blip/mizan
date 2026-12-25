/-
  IdentifiabilityDirect — direct Lean model of
  `crates/engine-audit/src/identifiability.rs` (Team4, 2026-12-24;
  partial -> direct upgrade).

  Step-for-step mirror of every public item: `det3`,
  `contrast_weights`, `recover_exact`, `observe`, `LImpossible` /
  `l_impossible` (with the private `proportional_k` scan and its
  precedence), `l_noise_amplification`,
  `lecam_error_sum_lower_bound`, `hybrid_min_tasks`, and
  `fano_min_binary_tasks` (including the `u128` saturation cap),
  plus the private `gcd` / `reduce` rational normalisation.

  The abstract identifiability theory (kernel criterion,
  proportional-column impossibility, Le Cam / Fano bounds) is in
  `Identifiability.lean`; this file mirrors the executable
  decision procedures and proves their exact input/output
  behaviour, including the refutations the Rust doc-comments
  warn about: `det = 0` is not impossibility, `k = 0` is not the
  proportional impossibility, `None` from `l_impossible` is not
  identifiability, and the Le Cam bound can be vacuous.

  Declared boundaries, named exactly:
  * Arithmetic is over `Int` / `Nat`. The Rust uses `i64` rows
    widened to `i128`; results agree whenever no `i128`
    intermediate overflows (determinant/contrast products of
    three `i64` entries can overflow `i128` only for entries
    near `i64::MAX`, far outside loading scale; the differential
    check covers large-but-in-range entries). `recover_exact`
    scores are `i128` in Rust, `Int` here, same condition.
  * `proportional_k` division: Rust `i64::MIN / -1` (and `% -1`)
    is the one overflowing pair; the model is exact-integer
    there. Declared, excluded from the differential set.
  * `fano_min_binary_tasks` fuel: the Rust loop increments the
    pattern count by doubling with `u128` saturation and breaks
    at `u128::MAX`, so at most 128 iterations; the model carries
    fuel 129 and the cap explicitly, and the saturation case is
    pinned by theorem + differential row.
  * Nothing here measures a real model's loadings; no sculpting
    leaf moves. Model != executed Rust (correspondence is
    differential-tested, not extracted; executed Rust = Lean
    remains 0/93 segments).
-/

namespace IdentifiabilityDirect

/-- One task's loadings on (capability, memorization, shortcut),
    Rust `LoadingRow = [i64; 3]`. -/
abbrev Row := Int × Int × Int

/-- Reduced rational `(numerator, denominator)`, denominator > 0. -/
abbrev Rational := Int × Int

/-- Private `gcd`: Euclid on absolute values = `Nat.gcd`. -/
def gcdI (a b : Int) : Nat := Nat.gcd a.natAbs b.natAbs

/-- Private `reduce(num, den)` (`den != 0` at every call site):
    divide by `max(gcd, 1)`, then force a positive denominator. -/
def reduce (num den : Int) : Rational :=
  let g : Int := max (gcdI num den : Int) 1
  let n := num / g
  let d := den / g
  if d < 0 then (-n, -d) else (n, d)

theorem reduce_examples :
    reduce 6 (-4) = (-3, 2)
      ∧ reduce (-6) (-4) = (3, 2)
      ∧ reduce 0 5 = (0, 1)
      ∧ reduce 0 (-5) = (0, 1)
      ∧ reduce 21 10 = (21, 10)
      ∧ reduce 100 10 = (10, 1) := by decide

/-- `det3(rows)`, Rust's exact expansion order. -/
def det3 : Row × Row × Row → Int
  | ((a, b, c), (d, e, f), (g, h, i)) =>
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- `contrast_weights(rows)`: the adjugate, Rust's exact entries. -/
def contrastWeights : Row × Row × Row → Row × Row × Row
  | ((a, b, c), (d, e, f), (g, h, i)) =>
    ((e * i - f * h, c * h - b * i, b * f - c * e),
     (f * g - d * i, a * i - c * g, c * d - a * f),
     (d * h - e * g, b * g - a * h, a * e - b * d))

/-- `observe(rows, theta)`: mean score of every row. -/
def observe (rows : List Row) (theta : Row) : List Int :=
  rows.map (fun r => r.1 * theta.1 + r.2.1 * theta.2.1 + r.2.2 * theta.2.2)

/-- `recover_exact(rows, scores)`: `none` iff `det3 = 0`; else the
    adjugate contrast of the scores over the determinant, reduced. -/
def recoverExact (rows : Row × Row × Row) (scores : Row) :
    Option (Rational × Rational × Rational) :=
  let det := det3 rows
  if det = 0 then none
  else
    let w := contrastWeights rows
    some
      (reduce (w.1.1 * scores.1 + w.1.2.1 * scores.2.1
          + w.1.2.2 * scores.2.2) det,
       reduce (w.2.1.1 * scores.1 + w.2.1.2.1 * scores.2.1
          + w.2.1.2.2 * scores.2.2) det,
       reduce (w.2.2.1 * scores.1 + w.2.2.2.1 * scores.2.1
          + w.2.2.2.2 * scores.2.2) det)

theorem det3_anchor : det3 ((1, 0, 0), (1, 1, 0), (1, 1, 1)) = 1 := by decide

theorem recoverExact_anchor :
    recoverExact ((1, 0, 0), (1, 1, 0), (1, 1, 1)) (2, 5, 9)
      = some ((2, 1), (3, 1), (4, 1)) := by decide

/-- Adjugate identity, capability component: the first contrast
    row dotted with the observed scores is `det * L` exactly, for
    every loading matrix and latent triple. This is the identity
    `recover_exact` divides by the determinant. -/
theorem contrast_dot_observe_L
    (a b c d e f g h i L m s : Int) :
    let w := contrastWeights ((a, b, c), (d, e, f), (g, h, i))
    let y := observe [(a, b, c), (d, e, f), (g, h, i)] (L, m, s)
    w.1.1 * y[0]! + w.1.2.1 * y[1]! + w.1.2.2 * y[2]!
      = det3 ((a, b, c), (d, e, f), (g, h, i)) * L := by
  simp only [contrastWeights, observe, det3, List.map_cons, List.map_nil]
  grind

/-- Refutation: `det = 0` makes `recover_exact` refuse, but that
    is not impossibility — here `L` is pinned by the anchor row
    while `m`/`a` enter only as a sum, and `l_impossible` (below)
    correctly reports none of its proved cases. -/
theorem refute_det_zero_is_impossible :
    det3 ((1, 0, 0), (0, 1, 1), (0, 2, 2)) = 0
      ∧ recoverExact ((1, 0, 0), (0, 1, 1), (0, 2, 2)) (7, 3, 6) = none := by
  decide

/-- Proved impossibility cases, Rust `LImpossible`. -/
inductive LImpossible where
  | memorizationProportional (k : Int)
  | shortcutProportional (k : Int)
  | noCapabilityLoading
  deriving DecidableEq, Repr

/-- Column entry by Rust index: only `1` (memorization) and `2`
    (shortcut) are ever queried. -/
def colEntry (r : Row) (col : Nat) : Int :=
  if col = 1 then r.2.1 else r.2.2

/-- Private `proportional_k` scan: `col = k * L`-column on every
    row with a single nonzero `k`; a zero-`L` row forces its
    column entry to zero; non-divisible or inconsistent ratios
    and the all-zero ratio (`k = 0`) all give `none`. -/
def proportionalKGo : List Row → Nat → Option Int → Option Int
  | [], _, k =>
    match k with
    | some k => if k ≠ 0 then some k else none
    | none => none
  | r :: rest, col, k =>
    if r.1 = 0 then
      if colEntry r col ≠ 0 then none else proportionalKGo rest col k
    else if colEntry r col % r.1 ≠ 0 then none
    else
      let cand := colEntry r col / r.1
      match k with
      | none => proportionalKGo rest col (some cand)
      | some prev =>
        if prev ≠ cand then none else proportionalKGo rest col k

def proportionalK (rows : List Row) (col : Nat) : Option Int :=
  proportionalKGo rows col none

/-- `l_impossible(rows)`: precedence is no-capability first, then
    memorization-proportional, then shortcut-proportional. An
    empty task list is `noCapabilityLoading`. `none` rules out
    only these three proved cases. -/
def lImpossible (rows : List Row) : Option LImpossible :=
  if rows.all (fun r => r.1 = 0) then
    some LImpossible.noCapabilityLoading
  else
    match proportionalK rows 1 with
    | some k => some (LImpossible.memorizationProportional k)
    | none =>
      match proportionalK rows 2 with
      | some k => some (LImpossible.shortcutProportional k)
      | none => none

theorem lImpossible_examples :
    lImpossible [] = some LImpossible.noCapabilityLoading
      ∧ lImpossible [(0, 1, 1), (0, 2, 2)]
          = some LImpossible.noCapabilityLoading
      ∧ lImpossible [(1, 1, 0), (2, 2, 1), (3, 3, -2)]
          = some (LImpossible.memorizationProportional 1)
      ∧ lImpossible [(1, 0, 2), (3, 1, 6), (0, 5, 0)]
          = some (LImpossible.shortcutProportional 2)
      ∧ lImpossible [(1, 0, 0), (1, 1, 0), (1, 1, 1)] = none := by decide

/-- Refutations around the scan: `k = 0` (column identically
    zero) is the anchor direction, not impossibility; a zero-`L`
    row with a nonzero column entry breaks proportionality;
    inconsistent ratios break it; memorization precedence wins
    when both columns are proportional. -/
theorem refute_proportionalK_edges :
    lImpossible [(1, 0, 0), (2, 0, 1)] = none
      ∧ proportionalK [(1, 2, 0), (0, 1, 0)] 1 = none
      ∧ proportionalK [(1, 2, 0), (1, 3, 0)] 1 = none
      ∧ proportionalK [(2, 1, 0)] 1 = none
      ∧ lImpossible [(1, 2, 3), (2, 4, 6)]
          = some (LImpossible.memorizationProportional 2) := by decide

/-- `l_noise_amplification(rows)`: `(sum |w_j|, |det|)` reduced,
    `none` iff `det = 0`. -/
def lNoiseAmplification (rows : Row × Row × Row) : Option Rational :=
  let det := det3 rows
  if det = 0 then none
  else
    let w := (contrastWeights rows).1
    some (reduce (w.1.natAbs + w.2.1.natAbs + w.2.2.natAbs : Int) det.natAbs)

theorem lNoiseAmplification_examples :
    lNoiseAmplification ((1, 0, 0), (1, 1, 0), (1, 1, 1)) = some (1, 1)
      ∧ lNoiseAmplification ((10, 10, 0), (10, 11, 0), (0, 0, 1))
          = some (21, 10)
      ∧ lNoiseAmplification ((1, 0, 0), (0, 1, 1), (0, 2, 2)) = none := by
  decide

/-- `lecam_error_sum_lower_bound(total, distance) = total - distance`. -/
def lecamErrorSumLowerBound (total distance : Int) : Int :=
  total - distance

/-- Refutation: the Le Cam count bound is not always informative
    — at distance >= total it is zero or negative (vacuous), so
    it must not be read as a positive error floor. -/
theorem refute_lecam_always_positive :
    lecamErrorSumLowerBound 100 30 = 70
      ∧ lecamErrorSumLowerBound 100 100 = 0
      ∧ lecamErrorSumLowerBound 100 130 = -30 := by decide

/-- `hybrid_min_tasks(total, err, per_task)`: smallest `n` with
    `n * per_task >= total - 2 * err`; `some 0` when the need is
    already met (checked first, even for `per_task <= 0`), `none`
    when unreachable. -/
def hybridMinTasks (total err perTask : Int) : Option Int :=
  let need := total - 2 * err
  if need ≤ 0 then some 0
  else if perTask ≤ 0 then none
  else some ((need + perTask - 1) / perTask)

theorem hybridMinTasks_examples :
    hybridMinTasks 100 10 5 = some 16
      ∧ hybridMinTasks 100 5 5 = some 18
      ∧ hybridMinTasks 100 50 5 = some 0
      ∧ hybridMinTasks 100 10 0 = none
      ∧ hybridMinTasks 101 10 5 = some 17 := by decide

/-- Refutation: precedence matters — a met need returns `some 0`
    even with a nonpositive per-task budget, so `none` does not
    mean "per_task <= 0" and `some 0` does not mean the design
    separates anything. -/
theorem refute_hybrid_precedence :
    hybridMinTasks 100 60 0 = some 0
      ∧ hybridMinTasks 100 60 (-3) = some 0
      ∧ hybridMinTasks 100 10 (-3) = none := by decide

/-- `fano_min_binary_tasks(combos)`: smallest `n` with
    `2^n >= combos`, with the Rust `u128` saturation: the pattern
    count doubles saturating at `u128::MAX` and the loop breaks
    there, so the answer caps at 128. Fuel 129 covers every
    `u128` input. -/
def fanoGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, n, _ => n
  | fuel + 1, patterns, n, combos =>
    if patterns < combos then
      let p := min (patterns * 2) 340282366920938463463374607431768211455
      if p = 340282366920938463463374607431768211455 then n + 1
      else fanoGo fuel p (n + 1) combos
    else n

def fanoMinBinaryTasks (combos : Nat) : Nat :=
  fanoGo 129 1 0 combos

theorem fanoMinBinaryTasks_examples :
    fanoMinBinaryTasks 0 = 0
      ∧ fanoMinBinaryTasks 1 = 0
      ∧ fanoMinBinaryTasks 2 = 1
      ∧ fanoMinBinaryTasks 64 = 6
      ∧ fanoMinBinaryTasks 65 = 7
      ∧ fanoMinBinaryTasks 343 = 9 := by decide

set_option maxRecDepth 16384 in
/-- Refutation: the Fano count is a ceiling, not a floor or a
    logarithm rounded down (65 combos need 7 tasks, not 6), and
    saturation caps it at 128 even at `u128::MAX` combos. -/
theorem refute_fano_floor_and_uncapped :
    fanoMinBinaryTasks 65 ≠ 6
      ∧ fanoMinBinaryTasks 340282366920938463463374607431768211455 = 128
      ∧ fanoMinBinaryTasks (2 ^ 127) = 127
      ∧ fanoMinBinaryTasks (2 ^ 127 + 1) = 128 := by decide

/-- Mimic refutation (executable form): one scalar score cannot
    separate `L = 0, m = a = 10` from `L = 20, m = a = 0`. -/
theorem refute_scalar_score_separates :
    observe [(1, 1, 1)] (0, 10, 10) = observe [(1, 1, 1)] (20, 0, 0)
      ∧ observe [(1, 1, 1)] (0, 10, 10) = [20] := by decide

#print axioms reduce_examples
#print axioms det3_anchor
#print axioms recoverExact_anchor
#print axioms contrast_dot_observe_L
#print axioms refute_det_zero_is_impossible
#print axioms lImpossible_examples
#print axioms refute_proportionalK_edges
#print axioms lNoiseAmplification_examples
#print axioms refute_lecam_always_positive
#print axioms hybridMinTasks_examples
#print axioms refute_hybrid_precedence
#print axioms fanoMinBinaryTasks_examples
#print axioms refute_fano_floor_and_uncapped
#print axioms refute_scalar_score_separates

end IdentifiabilityDirect
