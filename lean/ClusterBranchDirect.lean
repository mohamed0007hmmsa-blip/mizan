import ClusterDirect

/-
  ClusterBranchDirect — direct Lean model of
  `crates/engine-audit/src/cluster_branch.rs`
  (Team3 next9, 2026-12-24; partial-model -> direct-model
  prototype, patch only until integrator applies it; the
  proof-map card is NOT edited by this team).

  Why this segment: smallest non-example/test partial-model
  source segment (576 lines, 7 tests). The partials above it
  in size are examples/tests (f64 timing / simulation
  harnesses — mirroring them would mirror IO, not core
  logic). `lean/ClusterBranch.lean` proves the governing
  algebra (DEFF monotonicity, combined-variance bounds,
  dilution refutations) but does not mirror the concrete
  Rust decision procedure: refusal guards (empty / duplicate
  name / empty branch / impossible count), per-branch
  weights and variance contributions, undefined-SE/Rho
  counters, the combined-variance block (no-data when any
  branch SE is undefined, point interval at var = 0,
  Satterthwaite df and its floor/clamp), deff/n_eff and
  se-ratio definedness, the rho spread/max fold (first wins
  ties), and the headline gate. This file mirrors every
  public item step-for-step, reusing `ClusterDirect` (the
  already-direct mirror of `cluster.rs`, whose
  `cluster_report` this segment composes).

  Representation, named exactly (same discipline as
  ClusterDirect):
  * Counts are Nat (Rust usize; sum overflow outside model).
  * f64 quantities are exact Rat. Rust f64 rounding is
    differential-checked against executed Rust, not modelled.
  * Square roots are the non-algebraic boundary:
    `combined_se` is modelled squared (`combinedSeSq`,
    which is exactly `combinedVar`), `se_ratio_vs_uniform`
    squared (`seRatioSq`), `naive_se` squared (`naiveSeSq`
    from ClusterDirect), and the combined interval as a
    function of a supplied SE (`combinedIntervalOfSe`),
    plus `intervalDefined` and the exact point interval at
    var = 0. Differential checks sqrt of the exact squared
    values against executed Rust.
  * `df_used = (df_sat.floor() as usize).clamp(1, cap.max(1))`
    is mirrored as `dfUsedOf` with `Rat.floor`. Named f64
    boundary, differential-found: when df_sat is an exact
    integer, Rust f64 can land just below it and floor one
    lower (5 of 3,034 differential cases; t_crit/interval
    then follow the Rust df). The exact model floors the
    integer itself (`df_used_exact_integer`); equality with
    executed Rust at that boundary is refuted, not claimed.
  * Duplicate-name refusal: Rust sorts names and checks
    adjacent equality; mirrored as any name occurring
    again later in the list (same predicate).
  * Branch independence / no-global-shock premises are
    declared, not discharged, exactly as in Rust: reporting
    passes `declaredUndischarged`, headline gate closed.
    Nothing here proves any branch's actual rho, rho
    constancy across mu/model, or interval coverage, and
    no sculpting leaf states per-branch cluster validity:
    binding stays 28/73, sculpting stays 28/73, 0/12.
  * Model != executed Rust (differential-tested, not
    extracted; executed Rust = Lean remains 0/100).
-/

namespace ClusterBranchDirect

open ClusterDirect

/-- Rust `BranchInput`. -/
structure BranchInput where
  name : String
  clusters : List Count
deriving Repr

/-- Rust `BranchRho`, with `var_contribution` exact:
    weight^2 * se^2 (Rust: weight*weight*se*se). -/
structure BranchRho where
  name : String
  weight : Rat
  report : Report
  varContribution : Option Rat
deriving Repr

/-- Rust `BranchClusterReport`, SEs squared (sqrt boundary),
    interval as `combinedIntervalOfSe` + `intervalDefined`
    + exact `pointInterval` at var = 0. -/
structure BranchReport where
  branches : List BranchRho
  clusters : Nat
  n : Nat
  passes : Nat
  rate : Rat
  naiveSeSq : Rat
  combinedVar : Option Rat
  combinedSeSq : Option Rat
  satterthwaiteDf : Option Rat
  dfUsed : Option Nat
  tCrit : Option Rat
  intervalDefined : Bool
  pointInterval : Option (Rat × Rat)
  deffCombined : Option Rat
  nEffCombined : Option Rat
  uniform : Report
  rhoSpread : Option Rat
  rhoMaxBranch : Option String
  rhoMax : Option Rat
  seRatioSq : Option Rat
  branchesUndefinedSe : Nat
  branchesUndefinedRho : Nat
  premise : Premise
  headlineEligible : Bool
deriving Repr

/-- Rust `branch_headline_eligible`: discharged premise AND
    at least two branches AND defined combined interval. -/
def branchHeadlineEligible (p : Premise) (branches : Nat)
    (intervalDefined : Bool) : Bool :=
  decide (p = .discharged) && decide (2 ≤ branches) &&
    intervalDefined

/-- Rust duplicate-name predicate (sort + adjacent equal),
    as a later-occurrence check. -/
def hasDuplicateName : List BranchInput → Bool
  | [] => false
  | b :: rest =>
    rest.any (fun c => c.name == b.name) || hasDuplicateName rest

/-- Rust `df = (df_sat.floor() as usize).clamp(1, df_cap.max(1))`. -/
def dfUsedOf (dfSat : Rat) (dfCap : Nat) : Nat :=
  min (max dfSat.floor.toNat 1) (max dfCap 1)

/-- Rust deff_combined block: combined_var / naive_se^2,
    defined only when combined var is some and naive_se > 0
    (naiveSeSq > 0 is the same predicate, exact). -/
def deffCombinedOf (combinedVar : Option Rat)
    (naiveSeSq : Rat) : Option Rat :=
  match combinedVar with
  | some v => if 0 < naiveSeSq then some (v / naiveSeSq) else none
  | none => none

/-- Rust se_ratio block, squared: combined_var /
    uniform_se^2, defined only when both SEs are some and
    the uniform SE is > 0. -/
def seRatioSqOf (combinedVar uniformSeSq : Option Rat) :
    Option Rat :=
  match combinedVar, uniformSeSq with
  | some v, some u => if 0 < u then some (v / u) else none
  | _, _ => none

/-- Rust rho spread/max block over defined (name, icc)
    pairs: fewer than two defined -> all none; else max
    with first-wins ties (fold keeps incumbent unless
    strictly greater), min by fold, spread = max - min. -/
def rhoSummary (defined : List (String × Rat)) :
    Option Rat × Option String × Option Rat :=
  match defined with
  | [] => (none, none, none)
  | [_] => (none, none, none)
  | first :: rest =>
    let (maxName, maxRho) := rest.foldl
      (fun a b => if a.2 < b.2 then b else a) first
    let minRho := defined.foldl
      (fun acc p => min acc p.2) defined.head!.2
    (some (maxRho - minRho), some maxName, some maxRho)

/-- Combined interval given the (sqrt-boundary) SE value:
    rate +- t*se clamped to [0,1], as in Rust. -/
def combinedIntervalOfSe (rate t se : Rat) : Rat × Rat :=
  clusterTInterval rate t se

/-- The combined-variance block of Rust
    `branch_cluster_report`: if any branch SE is undefined
    everything is none (no rho = 0 repair); else var = sum
    of contributions, var <= 0 gives the exact point
    interval with no df, var > 0 gives Satterthwaite df,
    clamped df_used and t_crit. Returns
    (combinedVar, satterthwaiteDf, dfUsed, tCrit,
     intervalDefined, pointInterval). -/
def combinedBlock (branches : List BranchRho)
    (undefinedSe : Nat) (rate : Rat) :
    Option Rat × Option Rat × Option Nat × Option Rat ×
      Bool × Option (Rat × Rat) :=
  if 0 < undefinedSe then
    (none, none, none, none, false, none)
  else
    let contribs : List Rat := branches.map
      (fun b => b.varContribution.getD 0)
    let var : Rat := contribs.foldl (· + ·) 0
    if var ≤ 0 then
      (some 0, none, none, none, true, some (rate, rate))
    else
      let denom : Rat := (branches.zip contribs).foldl
        (fun acc p => acc + p.2 * p.2 / ((p.1.report.clusters - 1 : Nat) : Rat)) 0
      let dfSat : Rat := var * var / denom
      let dfCap : Nat := branches.foldl
        (fun acc b => acc + (b.report.clusters - 1)) 0
      let df := dfUsedOf dfSat dfCap
      (some var, some dfSat, some df, tCrit975 df, true, none)

/-- Rust `branch_cluster_report`, step-for-step. Refuses
    no branches, a duplicate branch name, an empty branch,
    or any impossible cluster count (via `clusterReport`). -/
def branchClusterReport (inputs : List BranchInput)
    (premise : Premise) : Option BranchReport :=
  if inputs.isEmpty ∨ hasDuplicateName inputs then
    none
  else
    match inputs.mapM (fun b => clusterReport b.clusters premise) with
    | none => none
    | some reports =>
      let all : List Count := inputs.flatMap BranchInput.clusters
      match clusterReport all premise with
      | none => none
      | some uniform =>
        let n := uniform.n
        let branches : List BranchRho :=
          (inputs.zip reports).map (fun p =>
            let weight : Rat := (p.2.n : Rat) / n
            { name := p.1.name, weight := weight, report := p.2,
              varContribution :=
                p.2.clusterSeSq.map (fun seSq => weight * weight * seSq) })
        let undefinedSe : Nat := branches.foldl
          (fun acc b => if b.varContribution.isNone then acc + 1 else acc) 0
        let undefinedRho : Nat := branches.foldl
          (fun acc b => if b.report.icc.isNone then acc + 1 else acc) 0
        let block := combinedBlock branches undefinedSe uniform.rate
        let combinedVar := block.1
        let deff := deffCombinedOf combinedVar uniform.naiveSeSq
        let definedRhos : List (String × Rat) := branches.filterMap
          (fun b => b.report.icc.map (fun r => (b.name, r)))
        let rho := rhoSummary definedRhos
        some {
          branches := branches,
          clusters := uniform.clusters,
          n := n, passes := uniform.passes,
          rate := uniform.rate,
          naiveSeSq := uniform.naiveSeSq,
          combinedVar := combinedVar,
          combinedSeSq := combinedVar,
          satterthwaiteDf := block.2.1,
          dfUsed := block.2.2.1,
          tCrit := block.2.2.2.1,
          intervalDefined := block.2.2.2.2.1,
          pointInterval := block.2.2.2.2.2,
          deffCombined := deff,
          nEffCombined := deff.bind (effectiveN n),
          uniform := uniform,
          rhoSpread := rho.1,
          rhoMaxBranch := rho.2.1,
          rhoMax := rho.2.2,
          seRatioSq := seRatioSqOf combinedVar uniform.clusterSeSq,
          branchesUndefinedSe := undefinedSe,
          branchesUndefinedRho := undefinedRho,
          premise := premise,
          headlineEligible := branchHeadlineEligible premise
            inputs.length block.2.2.2.2.1 }

/-! ## Theorems -/

theorem gate_truth_table :
    branchHeadlineEligible .discharged 2 true = true ∧
    branchHeadlineEligible .discharged 2 false = false ∧
    branchHeadlineEligible .discharged 1 true = false ∧
    branchHeadlineEligible .discharged 0 true = false ∧
    branchHeadlineEligible .declaredUndischarged 9 true = false := by
  decide
#print axioms gate_truth_table

/-- Refutation: a declared premise never gates, at any
    branch count, however defined the interval. -/
theorem refute_declared_gates (b : Nat) (i : Bool) :
    branchHeadlineEligible .declaredUndischarged b i = false := by
  simp [branchHeadlineEligible]
#print axioms refute_declared_gates

theorem refute_single_branch_gates (i : Bool) :
    branchHeadlineEligible .discharged 1 i = false := by
  simp [branchHeadlineEligible]
#print axioms refute_single_branch_gates

theorem refute_no_interval_gates (b : Nat) :
    branchHeadlineEligible .discharged b false = false := by
  simp [branchHeadlineEligible]
#print axioms refute_no_interval_gates

/-- df_used is always in [1, max cap 1]: the clamp can
    neither produce df = 0 (where t_crit is none) nor
    exceed the summed branch df cap (when cap >= 1). -/
theorem df_used_bounds (dfSat : Rat) (cap : Nat) :
    1 ≤ dfUsedOf dfSat cap ∧ dfUsedOf dfSat cap ≤ max cap 1 := by
  unfold dfUsedOf
  constructor <;> omega
#print axioms df_used_bounds

theorem df_used_anchors :
    dfUsedOf (7 / 2) 23 = 3 ∧ dfUsedOf (1 / 2) 23 = 1 ∧
    dfUsedOf 100 23 = 23 ∧ dfUsedOf 100 0 = 1 ∧
    dfUsedOf 23 23 = 23 := by
  decide +kernel
#print axioms df_used_anchors

/-- Exact-integer df_sat floors to itself in the model;
    executed Rust f64 may floor one lower there (header). -/
theorem df_used_exact_integer :
    dfUsedOf 13 23 = 13 ∧ dfUsedOf 7 23 = 7 := by
  decide +kernel
#print axioms df_used_exact_integer

/-- deff_combined definedness is exactly the Rust guard. -/
theorem deff_combined_none_cases (v : Rat) :
    deffCombinedOf none v = none ∧
    deffCombinedOf (some v) 0 = none := by
  simp [deffCombinedOf]
#print axioms deff_combined_none_cases

theorem se_ratio_none_cases (v u : Rat) :
    seRatioSqOf none (some u) = none ∧
    seRatioSqOf (some v) none = none ∧
    seRatioSqOf (some v) (some 0) = none := by
  simp [seRatioSqOf]
#print axioms se_ratio_none_cases

/-- n_eff is refused whenever deff < 1 (never claim more
    information than tasks supplied), via ClusterDirect
    `effectiveN`. -/
theorem n_eff_refused_below_one (n : Nat) (d : Rat) (h : d < 1) :
    (some d).bind (effectiveN n) = none := by
  simp [effectiveN, h]
#print axioms n_eff_refused_below_one

/-- Fewer than two defined rhos: no spread, no max branch,
    no max — a single branch cannot fabricate a spread. -/
theorem rho_summary_lt_two (a : String × Rat) :
    rhoSummary [] = (none, none, none) ∧
    rhoSummary [a] = (none, none, none) := by
  simp [rhoSummary]
#print axioms rho_summary_lt_two

/-- Rho max fold: first wins ties (Rust `b.1 > a.1` strict),
    spread is max - min exactly, negative rhos kept raw. -/
theorem rho_summary_anchors :
    rhoSummary [("a", 1 / 2), ("b", 1 / 2), ("c", -1 / 4)] =
      (some (3 / 4), some "a", some (1 / 2)) ∧
    rhoSummary [("a", -1 / 4), ("b", 3 / 4)] =
      (some 1, some "b", some (3 / 4)) := by
  decide +kernel
#print axioms rho_summary_anchors

/-- Any undefined branch SE: the whole combined block is
    none and the interval is undefined — the no-data
    discipline, for every branch list and rate. -/
theorem combined_block_undefined (bs : List BranchRho)
    (u : Nat) (hu : 0 < u) (rate : Rat) :
    combinedBlock bs u rate =
      (none, none, none, none, false, none) := by
  simp [combinedBlock, hu]
#print axioms combined_block_undefined

/-- Invalid inputs refused: no branches, duplicate name,
    empty branch, passes > n, empty cluster. Anchors
    mirroring the Rust `invalid_inputs_refused` test. -/
theorem invalid_inputs_refused :
    (branchClusterReport [] .declaredUndischarged).isNone ∧
    (branchClusterReport
      [{ name := "x", clusters := [⟨1, 2⟩, ⟨0, 2⟩] },
       { name := "x", clusters := [⟨1, 2⟩, ⟨0, 2⟩] }]
      .declaredUndischarged).isNone ∧
    (branchClusterReport
      [{ name := "x", clusters := [] }]
      .declaredUndischarged).isNone ∧
    (branchClusterReport
      [{ name := "x", clusters := [⟨3, 2⟩, ⟨0, 2⟩] }]
      .declaredUndischarged).isNone ∧
    (branchClusterReport
      [{ name := "x", clusters := [⟨0, 0⟩, ⟨0, 2⟩] }]
      .declaredUndischarged).isNone := by
  decide +kernel
#print axioms invalid_inputs_refused

/-- Refutation of the rho = 0 repair, executed anchor: a
    single-cluster branch makes combined var/SE/interval
    none and counts one undefined SE, while the uniform
    pooled SE stays defined — pooling hides exactly this. -/
theorem refute_single_cluster_repair :
    (branchClusterReport
      [{ name := "a", clusters := [⟨6, 12⟩, ⟨3, 12⟩, ⟨9, 12⟩] },
       { name := "b", clusters := [⟨12, 12⟩] }]
      .declaredUndischarged).map (fun r =>
        (r.combinedVar.isNone, r.combinedSeSq.isNone,
         r.intervalDefined, r.branchesUndefinedSe,
         r.uniform.clusterSeSq.isSome, r.headlineEligible)) =
      some (true, true, false, 1, true, false) := by
  decide +kernel
#print axioms refute_single_cluster_repair

/-- Zero-variance anchor: every cluster exactly half gives
    combined var exactly 0, the exact point interval
    (1/2, 1/2), no df, deff 0 and n_eff refused. -/
theorem zero_variance_point_interval :
    (branchClusterReport
      [{ name := "a", clusters := List.replicate 3 ⟨6, 12⟩ },
       { name := "b", clusters := List.replicate 3 ⟨6, 12⟩ }]
      .declaredUndischarged).map (fun r =>
        (decide (r.combinedVar = some 0),
         decide (r.pointInterval = some (1 / 2, 1 / 2)),
         r.satterthwaiteDf.isNone, r.dfUsed.isNone)) =
      some (true, true, true, true) ∧
    (branchClusterReport
      [{ name := "a", clusters := List.replicate 3 ⟨6, 12⟩ },
       { name := "b", clusters := List.replicate 3 ⟨6, 12⟩ }]
      .declaredUndischarged).map (fun r =>
        (decide (r.deffCombined = some 0), r.nEffCombined.isNone,
         r.intervalDefined)) =
      some (true, true, true) := by
  decide +kernel
#print axioms zero_variance_point_interval

/-- Concentrated-rho anchor (prior shape): hot branch
    all-or-nothing (icc exactly 1), flat branch exactly half
    (icc negative raw), spread > 1, max branch is the hot
    one, rate exactly 1/2, weights sum to 1, gate closed
    under declared premise. Refutes "uniform rho prices
    every branch" at the report level. -/
theorem refute_uniform_prices_branches :
    (branchClusterReport
      [{ name := "hot",
         clusters := List.replicate 4 ⟨12, 12⟩ ++
           List.replicate 4 ⟨0, 12⟩ },
       { name := "flat", clusters := List.replicate 8 ⟨6, 12⟩ }]
      .declaredUndischarged).map (fun r =>
        (decide ((r.branches.map (fun b => b.report.icc)).head? =
            some (some 1)),
         r.rhoMaxBranch, decide (r.rhoMax = some 1),
         decide (1 < r.rhoSpread.getD 0), r.rate)) =
      some (true, some "hot", true, true, 1 / 2) ∧
    (branchClusterReport
      [{ name := "hot",
         clusters := List.replicate 4 ⟨12, 12⟩ ++
           List.replicate 4 ⟨0, 12⟩ },
       { name := "flat", clusters := List.replicate 8 ⟨6, 12⟩ }]
      .declaredUndischarged).map (fun r =>
        (r.uniform.rate,
         decide (r.branches.foldl (fun acc b => acc + b.weight) 0 = 1),
         r.combinedVar.isSome, r.seRatioSq.isSome,
         r.headlineEligible)) =
      some (1 / 2, true, true, true, false) ∧
    (branchClusterReport
      [{ name := "hot",
         clusters := List.replicate 4 ⟨12, 12⟩ ++
           List.replicate 4 ⟨0, 12⟩ },
       { name := "flat", clusters := List.replicate 8 ⟨6, 12⟩ }]
      .declaredUndischarged).map (fun r =>
        r.branchesUndefinedSe) = some 0 := by
  decide +kernel
#print axioms refute_uniform_prices_branches

/-- Single branch: no rho spread (one defined rho), gate
    closed even with discharged premise and defined
    interval; combined var equals that branch's se^2
    (weight 1), se ratio squared exactly 1. -/
theorem single_branch_reduces :
    (branchClusterReport
      [{ name := "only",
         clusters := [⟨9, 12⟩, ⟨3, 12⟩, ⟨6, 12⟩, ⟨12, 12⟩, ⟨0, 12⟩] }]
      .discharged).map (fun r =>
        (r.rhoSpread.isNone, r.rhoMaxBranch.isNone,
         r.headlineEligible, r.intervalDefined,
         decide (r.seRatioSq = some 1),
         decide (r.combinedVar = r.uniform.clusterSeSq))) =
      some (true, true, false, true, true, true) := by
  decide +kernel
#print axioms single_branch_reduces

/-- Declared premise: headline gate closed on a defined,
    multi-branch report (the reporting path). -/
theorem declared_report_never_gates :
    (branchClusterReport
      [{ name := "a", clusters := [⟨9, 12⟩, ⟨3, 12⟩, ⟨6, 12⟩] },
       { name := "b", clusters := [⟨1, 4⟩, ⟨3, 4⟩, ⟨2, 4⟩] }]
      .declaredUndischarged).map (fun r =>
        (r.intervalDefined, r.headlineEligible)) =
      some (true, false) := by
  decide +kernel
#print axioms declared_report_never_gates

/-- Discharged premise + two branches + defined interval:
    the one eligible corner, at report level; df_used in
    [1, cap] with cap = (3-1)+(3-1) = 4. -/
theorem discharged_report_gates :
    (branchClusterReport
      [{ name := "a", clusters := [⟨9, 12⟩, ⟨3, 12⟩, ⟨6, 12⟩] },
       { name := "b", clusters := [⟨1, 4⟩, ⟨3, 4⟩, ⟨2, 4⟩] }]
      .discharged).map (fun r =>
        (r.intervalDefined, r.headlineEligible,
         r.dfUsed.isSome, r.tCrit.isSome,
         decide (1 ≤ r.dfUsed.getD 0 ∧ r.dfUsed.getD 0 ≤ 4))) =
      some (true, true, true, true, true) := by
  decide +kernel
#print axioms discharged_report_gates

/-- Interval clamp: endpoints always in [0,1] and ordered
    around the rate when t, se >= 0 (via ClusterDirect). -/
theorem interval_clamped (rate t se : Rat)
    (hr0 : 0 ≤ rate) (hr1 : rate ≤ 1)
    (ht : 0 ≤ t) (hse : 0 ≤ se) :
    0 ≤ (combinedIntervalOfSe rate t se).1 ∧
    (combinedIntervalOfSe rate t se).1 ≤ rate ∧
    rate ≤ (combinedIntervalOfSe rate t se).2 ∧
    (combinedIntervalOfSe rate t se).2 ≤ 1 := by
  have h := Rat.mul_nonneg ht hse
  unfold combinedIntervalOfSe clusterTInterval clampRat
  grind
#print axioms interval_clamped

end ClusterBranchDirect
