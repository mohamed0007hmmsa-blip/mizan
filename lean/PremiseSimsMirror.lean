/-
  PremiseSimsMirror — partial Lean mirror of
  `crates/engine-audit/src/premise_sims.rs`
  (Team3 next5, 2026-12-24; empirical-only -> partial-model).

  Governing equations mirrored step-for-step: `Checker`
  counting, xorshift64* `Rng` (seed forced odd, shifts
  12/25/27, multiplier, top-53-bits draw), bridge `util` /
  `benefit` / `delta` / thresholds `i_star`/`d_star`/`c_star`
  (zero denominator is infinity, modelled `none`),
  `chain_bridges` entry, `uniform_interf`, `pair`, grand
  `gate_util` / `net_benefit` / `c_eff` / `h_eff` /
  `path_gain`, floor `pair_tasks` / `agg_reward` (sum/min/
  soft) / `greedy_move_hurt` (+0.1 capped at 1, distance-2
  neighbours hurt floored at 0), and the five pinned
  assertion counts (10080 / 109 / 74 / 65 / 1203).

  Declared boundaries, named exactly:
  * This is partial, not direct: the five `*_sim_checks`
    scenario bodies (1,600-line file) are not re-modelled
    assertion by assertion. Their counts are differential-
    checked against executed Rust, and the helper equations
    they compose are mirrored and differential-checked
    directly (the harness includes the Rust source textually,
    so private helpers are executed, not transcribed twice).
  * Rust `f64` is modelled as exact `Rat`; differential
    inputs are decimal-exact and compared within 1e-9.
    `representation` contains `exp` and is not value-modelled;
    only its gate neighbours are. `greedy_move_hurt`'s
    1e10 rounding is the identity on the decimal-exact
    differential grid and is declared, not modelled.
  * Model-class arithmetic only: nothing here evidences a
    real model. Leaves 4.1.3/5.1.5/7.1.4/9.1.3 stay `tested`
    in the premise registry; the real-parameter siblings
    stay unlinked. Binding stays 28/73.
  * Model != executed Rust (differential-tested, not
    extracted; executed Rust = Lean remains 0 segments).
-/

import Foundation

namespace PremiseSimsMirror

/-- `Checker`: count of assertions executed. -/
def checkerCount (checks : List Bool) : Nat := checks.length

/-- `Checker::approx`: |actual - expected| <= 1e-9. -/
def approxB (actual expected : Rat) : Bool :=
  decide (actual - expected ≤ 1 / 1000000000 ∧
    expected - actual ≤ 1 / 1000000000)

/-- xorshift64* step on a 64-bit state (Nat mod 2^64):
    x ^= x>>12; x ^= x<<25; x ^= x>>27. -/
def rngStep (x : Nat) : Nat :=
  let m := 2 ^ 64
  let x1 := Nat.xor x (x / 2 ^ 12)
  let x2 := Nat.xor x1 ((x1 * 2 ^ 25) % m)
  Nat.xor x2 (x2 / 2 ^ 27)

/-- `Rng::new`: seed forced odd. -/
def rngSeed (seed : Nat) : Nat :=
  if seed % 2 = 0 then seed + 1 else seed

/-- Draw numerator: `(state * 0x2545F4914F6CDD1D mod 2^64) >> 11`,
    the exact integer behind `next_f64 = numerator / 2^53`. -/
def rngNumerator (state : Nat) : Nat :=
  ((state * 0x2545F4914F6CDD1D) % 2 ^ 64) / 2 ^ 11

/-- Bridge util: 0 below tau, else (m - tau)/(1 - tau). -/
def util (m tau : Rat) : Rat :=
  if m < tau then 0 else (m - tau) / (1 - tau)

/-- Bridge benefit: i*c*b*util(m_source)*g. -/
def benefit (i c b mSource tau g : Rat) : Rat :=
  i * c * b * util mSource tau * g

/-- Bridge delta: diagonal g - d*interf[j][j], else benefit
    minus d*interf[i][j]. -/
def delta (same : Bool) (int c bridge mSource tau g d interfDiag
    interfOff : Rat) : Rat :=
  if same then g - d * interfDiag
  else benefit int c bridge mSource tau g - d * interfOff

/-- Thresholds; `none` is Rust `f64::INFINITY` (zero denom). -/
def iStar (c b m tau g d interf : Rat) : Option Rat :=
  let denom := c * b * util m tau * g
  if denom = 0 then none else some (d * interf / denom)

def dStar (int c b m tau g interf : Rat) : Option Rat :=
  if interf = 0 then none
  else some (int * c * b * util m tau * g / interf)

def cStar (int b m tau g d interf : Rat) : Option Rat :=
  let denom := int * b * util m tau * g
  if denom = 0 then none else some (d * interf / denom)

/-- `chain_bridges` off-diagonal entry:
    strength * decay^(|i-j|-1); diagonal 0. Shortcut override
    replaces both symmetric entries (modelled by caller). -/
def chainEntry (strength decay : Rat) (i j : Nat) : Rat :=
  if i = j then 0
  else strength * decay ^ ((if i < j then j - i else i - j) - 1)

/-- `uniform_interf` entry. -/
def uniformInterfEntry (off diag : Rat) (i j : Nat) : Rat :=
  if i = j then diag else off

/-- Grand gate util: 0 below tau, 1 at or above (no (0,1)). -/
def gateUtil (mastery tau : Rat) : Rat :=
  if mastery < tau then 0 else 1

/-- Grand net benefit: u*i*c*b*g*r - d*h. -/
def netBenefit (i c b g d h u r : Rat) : Rat :=
  u * i * c * b * g * r - d * h

/-- `c_eff(a) = 1 - 1.2 (a - 0.6)^2`. -/
def cEff (a : Rat) : Rat := 1 - (12 / 10) * (a - 6 / 10) ^ 2

/-- `h_eff(a) = 0.08 + 2 max(a - 0.6, 0)^2`. -/
def hEff (a : Rat) : Rat :=
  8 / 100 + 2 * (max (a - 6 / 10) 0) ^ 2

/-- `path_gain`: alpha^n * d0 - beta * sum_{i<n} alpha^i. -/
def geomSum (alpha : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum alpha n + alpha ^ n

def pathGain (alpha beta d0 : Rat) (n : Nat) : Rat :=
  alpha ^ n * d0 - beta * geomSum alpha n

/-- Floor pair tasks: adjacent minima. -/
def pairTasks : List Rat → List Rat
  | a :: b :: rest => min a b :: pairTasks (b :: rest)
  | _ => []

/-- Minimum of a list, `none` on empty. -/
def minList? : List Rat → Option Rat
  | [] => none
  | x :: xs => some (xs.foldl min x)

/-- Floor aggregate reward: sum / min / soft (min + 0.1 mean).
    Empty pair list: min fold is +inf in Rust, modelled `none`
    for min/soft; sum of empty is 0. -/
def aggReward (c : List Rat) (kind : String) : Option Rat :=
  let t := pairTasks c
  match kind with
  | "sum" => some t.sum
  | "min" => minList? t
  | _ => (minList? t).map (fun mn =>
      mn + (1 / 10) * (t.sum / t.length))

/-- `greedy_move_hurt` on one index (1e10 rounding declared
    identity on the differential grid): +0.1 capped at 1 at i,
    distance-2 neighbours lose `hurt`, floored at 0. -/
def greedyMoveHurt (c : List Rat) (i : Nat) (hurt : Rat) :
    List Rat :=
  c.zipIdx.map (fun p =>
    if p.2 = i then min (p.1 + 1 / 10) 1
    else if p.2 + 2 = i ∨ i + 2 = p.2 then max (p.1 - hurt) 0
    else p.1)

/-- Pinned assertion counts of the five sim checks. -/
def bridgeCount : Nat := 10080
def grandCount : Nat := 109
def floorCount : Nat := 74
def processorCount : Nat := 65
def reasoningCount : Nat := 1203

theorem checker_count_anchor :
    checkerCount [true, true, true] = 3 ∧ checkerCount [] = 0 := by
  decide
#print axioms checker_count_anchor

theorem rng_seed_odd (seed : Nat) : rngSeed seed % 2 = 1 := by
  unfold rngSeed
  by_cases h : seed % 2 = 0 <;> simp [h] <;> omega
#print axioms rng_seed_odd

/-- RNG anchors (differential-checked against executed Rust). -/
theorem rng_anchors :
    rngStep (rngSeed 42) = 1442840609 ∧
    rngNumerator (rngStep (rngSeed 42)) < 2 ^ 53 := by decide
#print axioms rng_anchors

/-- Util: below tau exactly 0, at tau exactly 0, at m=1
    exactly 1 (tau < 1). -/
theorem util_anchors :
    util (1/2) (6/10) = 0 ∧ util (6/10) (6/10) = 0 ∧
    util 1 (6/10) = 1 := by simp only [util]; grind
#print axioms util_anchors

/-- Refutation: benefit is not positive below the gate —
    util = 0 kills the whole product however large i*c*b*g. -/
theorem refute_benefit_below_gate :
    benefit 100 100 100 (1/2) (6/10) 100 = 0 := by simp only [benefit, util]; grind
#print axioms refute_benefit_below_gate

/-- Thresholds: zero denominator is infinity (`none`), never a
    finite threshold a real parameter could cross. -/
theorem threshold_infinity :
    iStar 1 1 (1/2) (6/10) 1 1 1 = none ∧
    dStar 1 1 1 1 (6/10) 1 0 = none ∧
    cStar 0 1 1 (6/10) 1 1 1 = none := by simp only [iStar, dStar, cStar, util]; grind
#print axioms threshold_infinity

theorem delta_anchors :
    delta true 0 1 0 1 (6/10) (1/10) (5/100) (2/10) (4/10) =
      9 / 100 ∧
    delta false 0 1 (9/10) 1 (6/10) (1/10) (5/100) (2/10) (4/10) =
      -2 / 100 := by simp only [delta, benefit, util]; grind
#print axioms delta_anchors

/-- I = 0 harm identity (leaf 5.1.5 headline): off-diagonal
    delta at int = 0 does not depend on bridge strength. -/
theorem i_zero_harm_independent (b1 b2 : Rat) :
    delta false 0 1 b1 1 (6/10) (1/10) (5/100) (2/10) (4/10) =
    delta false 0 1 b2 1 (6/10) (1/10) (5/100) (2/10) (4/10) := by
  simp [delta, benefit]
#print axioms i_zero_harm_independent

theorem chain_entry_anchors :
    chainEntry (9/10) (6/10) 0 1 = 9 / 10 ∧
    chainEntry (9/10) (6/10) 0 2 = 54 / 100 ∧
    chainEntry (9/10) (6/10) 3 3 = 0 := by simp only [chainEntry]; grind
#print axioms chain_entry_anchors

theorem gate_util_anchors :
    gateUtil 4 5 = 0 ∧ gateUtil 5 5 = 1 ∧ gateUtil 9 5 = 1 := by simp only [gateUtil]; grind
#print axioms gate_util_anchors

/-- Refutation: strength below the gate is worth exactly 0
    however large g (leaf 9.1.3 headline). -/
theorem refute_strength_below_gate :
    netBenefit 1 1 1 1000000 0 0 (gateUtil 4 5) 1 = 0 := by simp only [netBenefit, gateUtil]; grind
#print axioms refute_strength_below_gate

theorem c_h_eff_anchors :
    cEff (6/10) = 1 ∧ hEff (6/10) = 8 / 100 ∧
    hEff (4/10) = 8 / 100 ∧ cEff (16/10) = -2 / 10 := by simp only [cEff, hEff]; grind
#print axioms c_h_eff_anchors

theorem path_gain_anchor :
    pathGain (1/2) (1/10) 1 3 = -1 / 20 := by simp [pathGain, geomSum]; grind
#print axioms path_gain_anchor

/-- Floor headline arithmetic (leaf 4.1.3): pair tasks of the
    collapse vector, sum vs min aggregates. -/
theorem floor_agg_anchors :
    pairTasks [2/10, 8/10, 8/10, 8/10, 8/10, 8/10] =
      [2/10, 8/10, 8/10, 8/10, 8/10] ∧
    aggReward [2/10, 8/10, 8/10, 8/10, 8/10, 8/10] "sum" =
      some (34 / 10) ∧
    aggReward [2/10, 8/10, 8/10, 8/10, 8/10, 8/10] "min" =
      some (2 / 10) := by simp only [pairTasks, aggReward, minList?]; grind
#print axioms floor_agg_anchors

/-- Refutation: min aggregate does not rise when a non-victim
    rises — the floor collapse mechanism in one line. -/
theorem refute_min_rises_with_sum :
    aggReward [2/10, 9/10, 9/10] "min" =
      aggReward [2/10, 8/10, 8/10] "min" ∧
    aggReward [2/10, 9/10, 9/10] "sum" ≠
      aggReward [2/10, 8/10, 8/10] "sum" := by simp only [pairTasks, aggReward, minList?]; grind
#print axioms refute_min_rises_with_sum

theorem greedy_move_anchor :
    greedyMoveHurt [2/10, 8/10, 8/10, 8/10, 8/10, 8/10] 0 (4/100) =
      [3/10, 8/10, 76/100, 8/10, 8/10, 8/10] := by simp [greedyMoveHurt]; grind
#print axioms greedy_move_anchor

/-- Empty/singleton pair tasks: sum is 0, min/soft are `none`
    (Rust +inf fold), never a measured zero. -/
theorem agg_empty_no_data :
    aggReward [5/10] "sum" = some 0 ∧
    aggReward [5/10] "min" = none ∧
    aggReward [] "soft" = none := by simp only [pairTasks, aggReward, minList?]; grind
#print axioms agg_empty_no_data

theorem pinned_counts :
    bridgeCount + grandCount + floorCount + processorCount +
      reasoningCount = 11531 := by simp only [bridgeCount, grandCount, floorCount, processorCount, reasoningCount]
#print axioms pinned_counts

end PremiseSimsMirror
