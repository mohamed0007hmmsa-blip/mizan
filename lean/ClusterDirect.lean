/-
  ClusterDirect — direct Lean model of
  `crates/engine-audit/src/cluster.rs`
  (Team4 next7, 2026-12-24; partial-model -> direct-model
  prototype, patch only until integrator applies it).

  Why this segment: smallest non-example/test partial-model
  source segment (545 lines, 11 tests) whose public surface
  is pure arithmetic: `ClusterPremise`, `ClusterCount`,
  `ClusterReport`, `t_crit_975`, `design_effect`,
  `effective_n`, `headline_eligible`, `cluster_report`.
  `lean/ClusterRobust.lean` (32 theorems) proves the
  governing equicorrelation/DEFF algebra but explicitly
  does not model the f64 code, the t-quantile table /
  expansion, or the ANOVA ICC estimator. This file mirrors
  every public item step-for-step; together they are the
  theorem half of a theorem+code+test chain for the segment.

  Representation, named exactly:
  * Counts are Nat (Rust usize; sum overflow outside model,
    differential grid far below 2^64).
  * f64 quantities are exact Rat. Rust f64 rounding is
    differential-checked against executed Rust, not modelled.
    Non-finite f64 inputs (NaN/inf guards in `design_effect`
    / `effective_n`) have no Rat counterpart: those guards
    are differential-checked in Rust only, declared here.
  * Square roots are the one non-algebraic boundary:
    `naive_se` / `cluster_se` are modelled squared
    (`naiveSeSq` / `clusterSeSq`, exact Rat), the interval
    is modelled as a function of a supplied SE value
    (`clusterTInterval`), and `width_ratio` squared
    (`widthRatioSq`). Differential checks sqrt of the exact
    squared values against executed Rust to 1e-12.
  * `t_crit_975` table entries are exact decimal Rats
    (micro-units / 10^6, as printed in Rust); the df > 30
    Hill/Cornish-Fisher expansion is mirrored with
    z = 1959963984540054 / 10^15 (the Rust f64 literal
    1.959963984540054 as an exact decimal). Whether the
    table/expansion equals the true Student-t quantile is
    NOT proved here (classical table, error < 1e-4 at
    df = 31 per Rust doc); only that Rust returns these
    values is mirrored.
  * Validity premises (families are the right cluster unit,
    clusters independent, no global shock) are declared,
    not discharged, exactly as in Rust: reporting passes
    `declaredUndischarged`, so `headlineEligible` is false
    there. Nothing here proves any family's actual rho,
    and no sculpting leaf states cluster-robust validity:
    binding stays 28/73, sculpting stays 28/73, 0/12.
  * Model != executed Rust (differential-tested, not
    extracted; executed Rust = Lean remains 0/98).
-/

namespace ClusterDirect

/-- Rust `CLUSTER_ALPHA = 0.05`. -/
def clusterAlpha : Rat := 5 / 100

inductive Premise | declaredUndischarged | discharged
deriving DecidableEq, Repr

def Premise.asStr : Premise → String
  | .declaredUndischarged => "declared_undischarged"
  | .discharged => "discharged"

structure Count where
  passes : Nat
  n : Nat
deriving DecidableEq, Repr

/-- Rust `ClusterReport`, with SEs squared (sqrt boundary)
    and the interval as `clusterTInterval` below. -/
structure Report where
  clusters : Nat
  n : Nat
  passes : Nat
  rate : Rat
  unweightedClusterMean : Rat
  clusterSizeMin : Nat
  clusterSizeMax : Nat
  clusterSizeMean : Rat
  icc : Option Rat
  iccClamped : Option Rat
  m0 : Option Rat
  deff : Option Rat
  nEff : Option Rat
  naiveSeSq : Rat
  clusterSeSq : Option Rat
  tCrit : Option Rat
  widthRatioSq : Option Rat
  fewClusters : Bool
  premise : Premise
  headlineEligible : Bool
deriving DecidableEq, Repr

/-- z_{0.975} literal from Rust, exact decimal. -/
def z975 : Rat := 1959963984540054 / 1000000000000000

/-- t_{df,0.975} table, df = 1..30, micro-units as in Rust. -/
def tTableMicro : List Nat :=
  [12706205, 4302653, 3182446, 2776445, 2570582, 2446912,
   2364624, 2306004, 2262157, 2228139, 2200985, 2178813,
   2160369, 2144787, 2131450, 2119905, 2109816, 2100922,
   2093024, 2085963, 2079614, 2073873, 2068658, 2063899,
   2059539, 2055529, 2051831, 2048407, 2045230, 2042272]

/-- Rust `t_crit_975`: none at df = 0, table to 30, then
    z + g1/df + g2/df^2. -/
def tCrit975 (df : Nat) : Option Rat :=
  if df = 0 then none
  else if df ≤ 30 then
    (tTableMicro[df - 1]?).map (fun micro => micro / 1000000)
  else
    let d : Rat := df
    let g1 := (z975 ^ 3 + z975) / 4
    let g2 := (5 * z975 ^ 5 + 16 * z975 ^ 3 + 3 * z975) / 96
    some (z975 + g1 / d + g2 / (d * d))

def clampRat (x lo hi : Rat) : Rat :=
  if x < lo then lo else if hi < x then hi else x

/-- Rust `design_effect`: none for m < 1 (non-finite guard
    is the declared f64 boundary); rho clamped to [0,1]. -/
def designEffect (m rho : Rat) : Option Rat :=
  if m < 1 then none else some (1 + (m - 1) * clampRat rho 0 1)

/-- Rust `effective_n`: none unless n > 0 and deff >= 1. -/
def effectiveN (n : Nat) (deff : Rat) : Option Rat :=
  if n = 0 ∨ deff < 1 then none else some (n / deff)

/-- Rust `headline_eligible` gate, isolated for refutation. -/
def headlineEligible (p : Premise) (clusters : Nat)
    (intervalDefined : Bool) : Bool :=
  decide (p = .discharged) && decide (2 ≤ clusters) &&
    intervalDefined

/-- Interval endpoints given the (sqrt-boundary) SE value:
    rate +- t*se clamped to [0,1], as in Rust. -/
def clusterTInterval (rate t se : Rat) : Rat × Rat :=
  (clampRat (rate - t * se) 0 1, clampRat (rate + t * se) 0 1)


/-- ANOVA ICC(1,1) + m0 block of Rust `cluster_report`. -/
def iccM0 (counts : List Count) (rate : Rat) (clusters n : Nat) :
    Option Rat × Option Rat :=
  if clusters < 2 ∨ n ≤ clusters then (none, none)
  else
    let c : Rat := clusters
    let nf : Rat := n
    let ssBetween : Rat := counts.foldl (fun acc k =>
      let p : Rat := (k.passes : Rat) / k.n
      acc + (k.n : Rat) * (p - rate) * (p - rate)) (0 : Rat)
    let ssWithin : Rat := counts.foldl (fun acc k =>
      let p : Rat := (k.passes : Rat) / k.n
      acc + (k.n : Rat) * p * (1 - p)) (0 : Rat)
    let msb := ssBetween / (c - 1)
    let msw := ssWithin / (nf - c)
    let sumSqSizes : Rat := counts.foldl
      (fun acc k => acc + (k.n : Rat) ^ 2) (0 : Rat)
    let m0 := (nf - sumSqSizes / nf) / (c - 1)
    let denom := msb + (m0 - 1) * msw
    if denom ≤ 0 then (none, none)
    else (some ((msb - msw) / denom), some m0)

/-- Sandwich SE squared block: C/(C-1) * sum resid^2 / N^2. -/
def sandwichSeSq (counts : List Count) (rate : Rat)
    (clusters n : Nat) : Option Rat :=
  if clusters < 2 then none
  else
    let c : Rat := clusters
    let ssResid : Rat := counts.foldl (fun acc k =>
      let resid : Rat := (k.passes : Rat) - (k.n : Rat) * rate
      acc + resid * resid) (0 : Rat)
    some ((c / (c - 1)) * ssResid / (n : Rat) ^ 2)

/-- Rust `cluster_report`, step-for-step. Refuses empty
    slice, empty cluster, passes > n (none, never zero). -/
def clusterReport (counts : List Count) (premise : Premise) :
    Option Report :=
  if counts.isEmpty ∨ counts.any (fun c => c.n = 0 ∨ c.passes > c.n) then
    none
  else
    let clusters : Nat := counts.length
    let n : Nat := counts.foldl (fun acc c => acc + c.n) 0
    let passes : Nat := counts.foldl (fun acc c => acc + c.passes) 0
    let rate : Rat := (passes : Rat) / n
    let unweighted : Rat :=
      (counts.foldl (fun acc c => acc + (c.passes : Rat) / c.n) (0 : Rat)) /
        clusters
    let sizeMin : Nat := counts.foldl (fun acc c => min acc c.n)
      (counts.head?.map Count.n |>.getD 0)
    let sizeMax : Nat := counts.foldl (fun acc c => max acc c.n) 0
    let sizeMean : Rat := (n : Rat) / clusters
    let naiveSeSq : Rat := rate * (1 - rate) / (n : Rat)
    let pair := iccM0 counts rate clusters n
    let icc := pair.1
    let m0 := pair.2
    let iccClamped := icc.map (fun r => clampRat r 0 1)
    let deff : Option Rat := match m0, iccClamped with
      | some m, some rho => designEffect m rho
      | _, _ => none
    let nEff : Option Rat := deff.bind (effectiveN n)
    let clusterSeSq : Option Rat :=
      sandwichSeSq counts rate clusters n
    let tCrit : Option Rat :=
      if clusters < 2 then none else tCrit975 (clusters - 1)
    let intervalDefined : Bool := clusters ≥ 2
    let widthRatioSq : Option Rat := match clusterSeSq, tCrit with
      | some seSq, some t =>
        if 0 < naiveSeSq then
          some (t ^ 2 * seSq / (z975 ^ 2 * naiveSeSq))
        else none
      | _, _ => none
    some {
      clusters := clusters, n := n, passes := passes,
      rate := rate, unweightedClusterMean := unweighted,
      clusterSizeMin := sizeMin, clusterSizeMax := sizeMax,
      clusterSizeMean := sizeMean,
      icc := icc, iccClamped := iccClamped, m0 := m0,
      deff := deff, nEff := nEff,
      naiveSeSq := naiveSeSq, clusterSeSq := clusterSeSq,
      tCrit := tCrit, widthRatioSq := widthRatioSq,
      fewClusters := clusters < 10,
      premise := premise,
      headlineEligible :=
        headlineEligible premise clusters intervalDefined }

/-! ## Theorems -/

theorem alpha_anchor : clusterAlpha = 1 / 20 := by
  simp only [clusterAlpha]; grind
#print axioms alpha_anchor

theorem premise_names :
    Premise.declaredUndischarged.asStr = "declared_undischarged" ∧
    Premise.discharged.asStr = "discharged" := by decide
#print axioms premise_names

/-- Gate truth table at the boundary: exactly 2 clusters
    with discharged premise and interval is the only
    eligible corner among these. -/
theorem gate_truth_table :
    headlineEligible .discharged 2 true = true ∧
    headlineEligible .discharged 2 false = false ∧
    headlineEligible .discharged 1 true = false ∧
    headlineEligible .declaredUndischarged 20 true = false ∧
    headlineEligible .declaredUndischarged 2 true = false := by
  decide
#print axioms gate_truth_table

/-- Refutation: a declared premise never gates, at any
    cluster count, however defined the interval. -/
theorem refute_declared_gates (c : Nat) (b : Bool) :
    headlineEligible .declaredUndischarged c b = false := by
  simp [headlineEligible]
#print axioms refute_declared_gates

theorem t_crit_zero : tCrit975 0 = none := by decide
#print axioms t_crit_zero

theorem t_crit_table_anchors :
    tCrit975 1 = some (12706205 / 1000000) ∧
    tCrit975 4 = some (2776445 / 1000000) ∧
    tCrit975 19 = some (2093024 / 1000000) ∧
    tCrit975 30 = some (2042272 / 1000000) := by decide +kernel
#print axioms t_crit_table_anchors

/-- Table is strictly decreasing (checked on the literal
    micro table; the df > 30 expansion is differential). -/
theorem t_table_strictly_decreasing :
    tTableMicro.Pairwise (· > ·) := by decide
#print axioms t_table_strictly_decreasing

theorem t_table_length : tTableMicro.length = 30 := by decide
#print axioms t_table_length

/-- Design effect: m = 1 gives exactly 1 at any rho;
    negative rho clamps to DEFF 1 (never claims more
    precision than naive); rho > 1 clamps to m. -/
theorem design_effect_anchors :
    designEffect 1 1 = some 1 ∧
    designEffect 12 (-1 / 2) = some 1 ∧
    designEffect 12 (1 / 5) = some (16 / 5) ∧
    designEffect 12 2 = some 12 ∧
    designEffect 0 (1 / 2) = none ∧
    designEffect (1 / 2) (1 / 2) = none := by
  simp only [designEffect, clampRat]; grind
#print axioms design_effect_anchors

/-- Refutation: signed (unclamped) DEFF below 1 is not
    what the code returns for negative rho. -/
theorem refute_signed_deff :
    designEffect 12 (-1 / 2) ≠ some (1 + 11 * (-1 / 2 : Rat)) := by
  simp only [designEffect, clampRat]; grind
#print axioms refute_signed_deff

theorem clamp_bounds (rho : Rat) :
    0 ≤ clampRat rho 0 1 ∧ clampRat rho 0 1 ≤ 1 := by
  unfold clampRat; grind
#print axioms clamp_bounds

/-- DEFF bounds for m >= 1: 1 <= DEFF <= m. -/
theorem design_effect_bounds (m rho : Rat) (hm : 1 ≤ m)
    (d : Rat) (h : designEffect m rho = some d) :
    1 ≤ d ∧ d ≤ m := by
  simp only [designEffect] at h
  split at h
  · contradiction
  · injection h with h; rw [← h]
    obtain ⟨h0, h1⟩ := clamp_bounds rho
    constructor
    · have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ m - 1) h0
      grind
    · have := Rat.mul_le_mul_of_nonneg_left h1
        (by grind : (0 : Rat) ≤ m - 1)
      grind
#print axioms design_effect_bounds

theorem effective_n_anchors :
    effectiveN 240 12 = some 20 ∧
    effectiveN 240 (1 / 2) = none ∧
    effectiveN 0 2 = none ∧
    effectiveN 8 (8 / 5) = some 5 := by
  simp only [effectiveN]; grind
#print axioms effective_n_anchors

/-- Refutation: effective n never exceeds the task count
    (a DEFF < 1 claim is refused, not returned). -/
theorem refute_effective_n_exceeds (n : Nat) (deff v : Rat)
    (h : effectiveN n deff = some v) : v ≤ n := by
  simp only [effectiveN] at h
  split at h
  · contradiction
  · injection h with h; rw [← h]
    rename_i hcond
    have hn0 : n ≠ 0 := fun hn => hcond (Or.inl hn)
    have hnR : (0 : Rat) < n := by
      exact_mod_cast Nat.pos_of_ne_zero hn0
    have hd : (1 : Rat) ≤ deff :=
      Rat.not_lt.mp (fun hlt => hcond (Or.inr hlt))
    have hpos : (0 : Rat) < deff := by grind
    have h1 : ((n : Rat) / deff) * deff = n :=
      Rat.div_mul_cancel (Rat.ne_of_gt hpos)
    have h2 : ((n : Rat) / deff) * deff ≤ (n : Rat) * deff := by
      rw [h1]
      have := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt hnR)
      grind
    exact Rat.le_of_mul_le_mul_right h2 hpos
#print axioms refute_effective_n_exceeds

/-- Invalid counts are no data (none), never a zero report. -/
theorem invalid_counts_refused :
    clusterReport [] .declaredUndischarged = none ∧
    clusterReport [⟨0, 0⟩] .declaredUndischarged = none ∧
    clusterReport [⟨3, 2⟩] .declaredUndischarged = none ∧
    clusterReport [⟨1, 2⟩, ⟨5, 4⟩] .discharged = none := by
  decide +kernel
#print axioms invalid_counts_refused

/-- Known-values anchor (Rust test): (3/4, 1/4) gives
    rate 1/2, ICC 1/5, m0 4, DEFF 8/5, n_eff 5. -/
theorem known_icc_anchor :
    (clusterReport [⟨3, 4⟩, ⟨1, 4⟩] .declaredUndischarged).map
        (fun r => (r.rate, r.icc, r.m0, r.deff)) =
      some (1 / 2, some (1 / 5), some (4 : Rat), some (8 / 5)) ∧
    (clusterReport [⟨3, 4⟩, ⟨1, 4⟩] .declaredUndischarged).map
        (fun r => (r.nEff, r.fewClusters, r.headlineEligible)) =
      some (some (5 : Rat), true, false) := by decide +kernel
#print axioms known_icc_anchor

/-- Perfect correlation anchor: (4/4, 4/4, 0/4, 0/4) gives
    ICC 1, DEFF = m = 4, n_eff = C = 4. -/
theorem perfect_correlation_anchor :
    (clusterReport [⟨4, 4⟩, ⟨4, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩]
        .declaredUndischarged).map
        (fun r => (r.icc, r.deff, r.nEff, r.clusterSeSq,
          r.naiveSeSq)) =
      some (some 1, some 4, some 4, some (1 / 12), 1 / 64) := by
  decide +kernel
#print axioms perfect_correlation_anchor

/-- Refutation: naive SE squared is not the cluster SE
    squared under perfect correlation. -/
theorem refute_naive_equals_cluster :
    (clusterReport [⟨4, 4⟩, ⟨4, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩]
        .declaredUndischarged).map
        (fun r => decide (r.clusterSeSq ≠ some r.naiveSeSq)) =
      some true := by decide +kernel
#print axioms refute_naive_equals_cluster

/-- No-correlation anchor: every family 6/12 (x4): raw ICC
    negative, clamped 0, DEFF exactly 1, n_eff = N,
    sandwich SE exactly 0. -/
theorem no_correlation_anchor :
    (clusterReport [⟨6, 12⟩, ⟨6, 12⟩, ⟨6, 12⟩, ⟨6, 12⟩]
        .declaredUndischarged).map
        (fun r => (r.icc, r.iccClamped, r.deff, r.nEff,
          r.clusterSeSq)) =
      some (some (-1 / 11), some 0, some 1, some 48, some 0) := by
  decide +kernel
#print axioms no_correlation_anchor

/-- Informative cluster size: task-weighted rate 2/5 is
    the estimand; unweighted cluster mean 1/2 differs. -/
theorem informative_size_anchor :
    (clusterReport [⟨8, 10⟩, ⟨4, 20⟩] .declaredUndischarged).map
        (fun r => (r.rate, r.unweightedClusterMean,
          r.clusterSizeMin, r.clusterSizeMax)) =
      some (2 / 5, 1 / 2, 10, 20) := by decide +kernel
#print axioms informative_size_anchor

/-- Refutation: swapping in the unweighted cluster mean
    changes the estimand under informative size. -/
theorem refute_unweighted_is_rate :
    (clusterReport [⟨8, 10⟩, ⟨4, 20⟩] .declaredUndischarged).map
        (fun r => decide (r.rate ≠ r.unweightedClusterMean)) =
      some true := by decide +kernel
#print axioms refute_unweighted_is_rate

/-- Single cluster: rate defined, ICC/DEFF/n_eff/SE/t all
    none (no between-cluster information), gate closed
    even with discharged premise. -/
theorem single_cluster_no_data :
    (clusterReport [⟨7, 10⟩] .discharged).map
        (fun r => (r.rate, r.icc, r.deff, r.nEff)) =
      some (7 / 10, (none : Option Rat), (none : Option Rat),
        (none : Option Rat)) ∧
    (clusterReport [⟨7, 10⟩] .discharged).map
        (fun r => (r.clusterSeSq, r.tCrit, r.headlineEligible)) =
      some ((none : Option Rat), (none : Option Rat), false) := by
  decide +kernel
#print axioms single_cluster_no_data

/-- All singletons: ICC unidentified (none, not zero),
    sandwich SE still defined. -/
theorem singletons_icc_no_data :
    (clusterReport [⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩]
        .declaredUndischarged).map
        (fun r => (r.icc, r.m0, r.deff, r.clusterSeSq)) =
      some (none, none, none, some (1 / 12)) := by decide +kernel
#print axioms singletons_icc_no_data

/-- All identical: ICC is 0/0 = none, SE genuinely 0,
    width ratio none (naive SE 0). -/
theorem identical_icc_no_data :
    (clusterReport [⟨5, 5⟩, ⟨5, 5⟩] .declaredUndischarged).map
        (fun r => (r.icc, r.clusterSeSq, r.widthRatioSq)) =
      some (none, some 0, none) := by decide +kernel
#print axioms identical_icc_no_data

/-- Near-zero denominator boundary: (1/2, 0/2) has
    denom 1/2 in (0,1], ICC defined and exactly 0. -/
theorem near_zero_denom_defined :
    (clusterReport [⟨1, 2⟩, ⟨0, 2⟩] .declaredUndischarged).map
        (fun r => (r.icc, r.m0)) =
      some (some 0, some 2) := by decide +kernel
#print axioms near_zero_denom_defined

/-- Interval clamping: endpoints stay in [0,1] and contain
    the rate whenever rate in [0,1], t,se >= 0. -/
theorem interval_clamped_contains (rate t se : Rat)
    (hr0 : 0 ≤ rate) (hr1 : rate ≤ 1)
    (ht : 0 ≤ t) (hse : 0 ≤ se) :
    0 ≤ (clusterTInterval rate t se).1 ∧
    (clusterTInterval rate t se).1 ≤ rate ∧
    rate ≤ (clusterTInterval rate t se).2 ∧
    (clusterTInterval rate t se).2 ≤ 1 := by
  have h := Rat.mul_nonneg ht hse
  unfold clusterTInterval clampRat
  grind
#print axioms interval_clamped_contains

/-- Equal-size sandwich identity anchor: counts
    (9,3,6,12,0)/12: clusterSeSq = 1/32 exact. -/
theorem equal_size_sandwich_anchor :
    (clusterReport [⟨9, 12⟩, ⟨3, 12⟩, ⟨6, 12⟩, ⟨12, 12⟩,
        ⟨0, 12⟩] .declaredUndischarged).map
        (fun r => (r.rate, r.clusterSeSq, r.tCrit,
          r.fewClusters)) =
      some (1 / 2, some (1 / 32), some (2776445 / 1000000),
        true) := by decide +kernel
#print axioms equal_size_sandwich_anchor

/-- Declared-premise reports never gate, on a concrete
    many-cluster input (20 families 6/12). -/
theorem declared_report_never_gates :
    (clusterReport (List.replicate 20 ⟨6, 12⟩)
        .declaredUndischarged).map
        (fun r => (r.headlineEligible, r.fewClusters, r.deff,
          r.nEff)) =
      some (false, false, some 1, some 240) := by decide +kernel
#print axioms declared_report_never_gates

/-- Same input, discharged premise: gate opens (the gate
    is about premise discharge, not interval width). -/
theorem discharged_report_gates :
    (clusterReport (List.replicate 20 ⟨6, 12⟩) .discharged).map
        Report.headlineEligible = some true := by decide +kernel
#print axioms discharged_report_gates

end ClusterDirect
