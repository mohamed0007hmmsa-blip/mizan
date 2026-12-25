/-
  EbPoolingDirect — direct Lean model of
  `crates/engine-audit/src/eb_pooling.rs`
  (Team3 next10, 2026-12-24; partial-model -> direct-model
  prototype, patch only until the coordinator integrates it;
  the proof-map card is NOT edited by this team).

  Why this segment: smallest non-example/test partial-model
  source segment (800 lines, 27 functions, 14 tests). Every
  smaller partial is an example/test harness (IO/simulation;
  mirroring it mirrors the harness, not core logic).
  `lean/EbPooling.lean` proves the governing algebra
  (betweenness, gate, refutations) over Nat cross-multiplied
  forms but does not mirror the concrete Rust decision
  procedure: refusal guards (fewer than two cells, s > k,
  zero total trials, degenerate all-success/all-failure,
  Bernoulli-only), the exact beta-binomial pmf, the
  clamp-plus-quadratic-penalty objective structure, the
  Nelder-Mead simplex step/selection/polish logic, the
  multi-start best-selection fold, at-boundary thresholds,
  and the report assembly (totals, grand/prior means,
  per-cell raw/shrunk/weight, diagnostic/headline flags).
  This file mirrors every public item step-for-step.

  Representation, named exactly (same discipline as
  ClusterBranchDirect):
  * Counts are Nat (Rust usize; sum overflow outside model,
    differential-demonstrated boundary).
  * f64 quantities are exact Rat. Rust f64 rounding is
    differential-checked against executed Rust, not modelled.
    Non-finite f64 inputs (NaN/inf) have no Rat counterpart:
    the Rust `is_finite` guards are outside the model and
    differential-checked on executed Rust.
  * Logarithm/exponential are the non-algebraic boundary.
    The beta-binomial pmf itself is exactly rational in
    (a, b) — binomial coefficient times rising factorials —
    so `pmfExact` mirrors it exactly; Rust
    `beta_binomial_log_pmf` is `ln (pmfExact)` computed by
    log-sums (k <= 256) or Lanczos ln-gamma (k > 256), here
    `logPmfOf` as a function of a supplied `ln`. The
    differential checks `exp(rust_log_pmf)` against the
    exact pmf. `ln_gamma`/`ln_beta` internals are not
    modelled; their accuracy is differential evidence only.
  * The Nelder-Mead optimizer is mirrored as `runNM` over
    Rat points with a supplied objective `f` (Rust's
    objective composes exp, the log-pmf sum, clamping and
    penalty in f64; the clamp/penalty structure is mirrored
    exactly in `negLogMarginalOf`, with `lo`/`hi` supplied
    because they are `ln 1e-3` / `ln 1e4`). Multi-start
    points need `ln (mu * strength)`, so start construction
    is a boundary; the best-selection fold and polish rule
    over supplied runs are mirrored exactly (`selectBest`,
    `polishChoice`). The differential transcribes the whole
    float pipeline and compares the fitted report.
  * `render_eb_line` `{:.4}` formatting is a boundary: the
    fields it prints are mirrored (`renderFields`), the
    decimal rounding is differential-checked as exact
    strings against executed Rust.
  * Exchangeability is declared, not discharged, exactly as
    in Rust: reporting passes `declaredUndischarged`,
    headline gate closed, diagnostic only. Nothing here
    proves shrinkage helps any real battery, that cells are
    exchangeable, or hyperparameter uncertainty is accounted
    (it is not; no interval exists). No sculpting leaf
    states EB-pooling validity: binding stays 28/73,
    sculpting stays 28/73, conditions stay 0/12.
  * Model != executed Rust (differential-tested, not
    extracted; executed Rust = Lean remains 0/101).
-/

namespace EbPoolingDirect

/-- Rust `MIN_PRIOR_PARAM = 1e-3`, exact. -/
def minPriorParam : Rat := 1 / 1000

/-- Rust `MAX_PRIOR_PARAM = 1e4`, exact. -/
def maxPriorParam : Rat := 10000

/-- Rust `EbPremise`. -/
inductive Premise where
  | declaredUndischarged
  | discharged
deriving DecidableEq, Repr

/-- Rust `EbPremise::as_str`. -/
def premiseAsStr : Premise → String
  | .declaredUndischarged => "declared_undischarged"
  | .discharged => "discharged"

/-- Rust `CellCount`. -/
structure CellCount where
  successes : Nat
  trials : Nat
deriving DecidableEq, Repr

/-- Rust `EbCellReport`, f64 fields as exact Rat. -/
structure CellReport where
  successes : Nat
  trials : Nat
  rawRate : Option Rat
  shrunkRate : Rat
  shrinkageWeight : Rat
deriving Repr

/-- Rust `EbReport`, f64 fields as exact Rat.
    `logMarginalLikelihood` is a supplied boundary value
    (sum of Rust log-pmfs at the fitted prior). -/
structure Report where
  alpha : Rat
  beta : Rat
  priorMean : Rat
  priorStrength : Rat
  grandMean : Rat
  totalSuccesses : Nat
  totalTrials : Nat
  nCells : Nat
  logMarginalLikelihood : Rat
  converged : Bool
  atBoundary : Bool
  cells : List CellReport
  premise : Premise
  diagnosticOnly : Bool
  headlineEligible : Bool
deriving Repr

/-- Rust `EbReport::headline_shrunk_rate`: always refused. -/
def headlineShrunkRate (_r : Report) (_cellIndex : Nat) :
    Option Rat :=
  none

/-- Rust `headline_eligible`: discharged premise AND
    accounted hyperparameter uncertainty AND validated
    structured hierarchy. -/
def headlineEligible (premise : Premise)
    (hyperAccounted hierarchyValidated : Bool) : Bool :=
  decide (premise = .discharged) && hyperAccounted &&
    hierarchyValidated

/-- Rust `shrinkage_weight`: `k / (k + strength)`, refused
    for non-positive strength (non-finite is the named
    f64 boundary). -/
def shrinkageWeight (priorStrength : Rat) (trials : Nat) :
    Option Rat :=
  if priorStrength ≤ 0 then none
  else some ((trials : Rat) / (trials + priorStrength))

/-- Rust `shrunk_rate`: `(a + s) / (a + b + k)`, refused for
    non-positive `a`/`b` or `s > k`. -/
def shrunkRate (alpha beta : Rat) (successes trials : Nat) :
    Option Rat :=
  if alpha ≤ 0 ∨ beta ≤ 0 ∨ trials < successes then none
  else some ((alpha + successes) / (alpha + beta + trials))

/-- Rising factorial `(a)(a+1)...(a+n-1)`, exact Rat. -/
def rising (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => rising a n * (a + n)

/-- Binomial coefficient (Pascal recursion; core Lean has
    no `Nat.choose`). -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem chooseNat_pos {k s : Nat} (h : s ≤ k) :
    0 < chooseNat k s := by
  induction k generalizing s with
  | zero => simp [chooseNat, Nat.le_zero.mp h]
  | succ n ih =>
    cases s with
    | zero => simp [chooseNat]
    | succ s =>
      simp only [chooseNat]
      have h1 : 0 < chooseNat n s := ih (by omega)
      omega
#print axioms chooseNat_pos

/-- Exact beta-binomial pmf: `C(k,s) * rising a s *
    rising b (k-s) / rising (a+b) k`. Rust
    `beta_binomial_log_pmf` is the natural log of this
    (log-sum form for k <= 256, Lanczos ln-gamma above);
    same refusal guards. -/
def pmfExact (alpha beta : Rat) (successes trials : Nat) :
    Option Rat :=
  if alpha ≤ 0 ∨ beta ≤ 0 ∨ trials < successes then none
  else
    some ((chooseNat trials successes : Rat) *
      rising alpha successes *
      rising beta (trials - successes) /
      rising (alpha + beta) trials)

/-- Rust `beta_binomial_log_pmf` as a function of the
    supplied logarithm (transcendental boundary). -/
def logPmfOf (ln : Rat → Rat) (alpha beta : Rat)
    (successes trials : Nat) : Option Rat :=
  (pmfExact alpha beta successes trials).map ln

/-- Rust clamp of one log-space coordinate to `[lo, hi]`
    (`lo = ln MIN`, `hi = ln MAX`, supplied). -/
def clampCoord (lo hi x : Rat) : Rat :=
  if x < lo then lo else if hi < x then hi else x

/-- Rust quadratic penalty `1000 * dist^2` outside the box,
    per coordinate, summed in `negLogMarginalOf`. -/
def penaltyCoord (lo hi x : Rat) : Rat :=
  if x < lo then 1000 * (x - lo) * (x - lo)
  else if hi < x then 1000 * (x - hi) * (x - hi)
  else 0

/-- Rust `neg_log_marginal` structure: `-ll (clamped) +
    penalty`, where supplied `ll` is the log marginal
    likelihood at `exp` of the clamped log-parameters
    (exp + log-pmf sum boundary). -/
def negLogMarginalOf (ll : Rat → Rat → Rat) (lo hi x y : Rat) :
    Rat :=
  -ll (clampCoord lo hi x) (clampCoord lo hi y) +
    penaltyCoord lo hi x + penaltyCoord lo hi y

/-- A Nelder-Mead point in log space. -/
abbrev Point := Rat × Rat

/-- A Nelder-Mead simplex: three points, best first after
    `sortSimplex`. -/
abbrev Simplex := Point × Point × Point

/-- Stable ordering of the simplex by objective value,
    mirroring Rust's stable `sort_by` on indices (ties keep
    original order; NaN objective is the f64 boundary). -/
def sortSimplex (f : Point → Rat) (s : Simplex) : Simplex :=
  let (p0, p1, p2) := s
  if f p1 < f p0 then
    if f p2 < f p1 then (p2, p1, p0)
    else if f p2 < f p0 then (p1, p2, p0)
    else (p1, p0, p2)
  else if f p2 < f p0 then (p2, p0, p1)
  else if f p2 < f p1 then (p0, p2, p1)
  else (p0, p1, p2)

/-- Rust simplex size: max coordinate spread from the best
    point over the other two. -/
def simplexSize (s : Simplex) : Rat :=
  let (p0, p1, p2) := s
  max (max (p2.1 - p0.1).abs (p1.1 - p0.1).abs)
      (max (p2.2 - p0.2).abs (p1.2 - p0.2).abs)

/-- Rust convergence test on the sorted simplex:
    size < 1e-11 and objective spread < 1e-12. -/
def convergedCond (f : Point → Rat) (s : Simplex) : Bool :=
  decide (simplexSize s < 1 / 100000000000) &&
    decide ((f s.2.2 - f s.1).abs < 1 / 1000000000000)

private def addP (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
private def subP (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)
private def scaleP (c : Rat) (p : Point) : Point :=
  (c * p.1, c * p.2)

/-- One Rust Nelder-Mead move on a sorted, unconverged
    simplex: reflect, expand, contract (outside/inside),
    or shrink toward the best point, with Rust's exact
    branch comparisons. -/
def nmStep (f : Point → Rat) (s : Simplex) : Simplex :=
  let (p0, p1, p2) := s
  let centroid : Point :=
    ((p0.1 + p1.1) / 2, (p0.2 + p1.2) / 2)
  let reflect : Point := addP centroid (subP centroid p2)
  let fReflect := f reflect
  if fReflect < f p0 then
    let expand : Point :=
      addP centroid (scaleP 2 (subP centroid p2))
    if f expand < fReflect then (p0, p1, expand)
    else (p0, p1, reflect)
  else if fReflect < f p1 then (p0, p1, reflect)
  else
    let contract : Point :=
      if fReflect < f p2 then
        addP centroid (scaleP (1 / 2) (subP reflect centroid))
      else
        addP centroid (scaleP (1 / 2) (subP p2 centroid))
    if f contract < min fReflect (f p2) then (p0, p1, contract)
    else
      (p0,
       addP p0 (scaleP (1 / 2) (subP p1 p0)),
       addP p0 (scaleP (1 / 2) (subP p2 p0)))

/-- Rust `nelder_mead` loop, fuel = iteration cap (2000 in
    Rust): sort, test convergence, else step. -/
def runNM (f : Point → Rat) : Nat → Simplex → Simplex × Bool
  | 0, s => (s, false)
  | fuel + 1, s =>
    let sorted := sortSimplex f s
    if convergedCond f sorted then (sorted, true)
    else runNM f fuel (nmStep f sorted)

/-- Rust final best-point scan: first index attaining the
    minimum (strict `<` keeps the incumbent on ties). -/
def bestOf (f : Point → Rat) (s : Simplex) : Point :=
  let (p0, p1, p2) := s
  let b := if f p1 < f p0 then p1 else p0
  if f p2 < f b then p2 else b

/-- Rust `nelder_mead` with supplied objective: simplex
    `(start, start+(step,0), start+(0,step))`, 2000
    iterations, returns `(best point, objective, converged)`. -/
def nelderMeadOf (f : Point → Rat) (start : Point)
    (step : Rat) : Point × Rat × Bool :=
  let (simplex, converged) :=
    runNM f 2000 (start, (start.1 + step, start.2),
      (start.1, start.2 + step))
  let best := bestOf f simplex
  (best, f best, converged)

/-- Rust multi-start best selection: fold keeping the run
    with strictly smaller objective (first wins ties).
    Start construction (`ln (mu * strength)` for strengths
    0.5/2/8/32/128) is the transcendental boundary; the
    runs are supplied. -/
def selectBest : List (Point × Rat × Bool) →
    Option (Point × Rat × Bool)
  | [] => none
  | run :: rest =>
    match selectBest rest with
    | none => some run
    | some best => if run.2.1 < best.2.1 then some run
      else some best

/-- Rust polish rule: the polished run replaces the best
    when its objective is `<=` the best objective. -/
def polishChoice (best polished : Point × Rat × Bool) :
    Point × Rat × Bool :=
  if polished.2.1 ≤ best.2.1 then polished else best

/-- Rust at-boundary test with its exact relative
    thresholds (`1.000001` / `0.999999`). -/
def atBoundaryOf (alpha beta : Rat) : Bool :=
  decide (alpha ≤ minPriorParam * 1000001 / 1000000) ||
  decide (beta ≤ minPriorParam * 1000001 / 1000000) ||
  decide (maxPriorParam * 999999 / 1000000 ≤ alpha) ||
  decide (maxPriorParam * 999999 / 1000000 ≤ beta)

/-- Rust refusal guards of `eb_pooling_report`, as one
    predicate: fewer than two cells, any `s > k`, zero
    total trials, degenerate all-success/all-failure, or
    Bernoulli-only (every `k <= 1`). -/
def refused (cells : List CellCount) : Bool :=
  decide (cells.length < 2) ||
  cells.any (fun c => decide (c.trials < c.successes)) ||
  decide (cells.foldl (fun a c => a + c.trials) (0 : Nat) = 0) ||
  decide (cells.foldl (fun a c => a + c.successes) (0 : Nat) = 0) ||
  decide (cells.foldl (fun a c => a + c.successes) (0 : Nat) =
    cells.foldl (fun a c => a + c.trials) (0 : Nat)) ||
  cells.all (fun c => decide (c.trials ≤ 1))

/-- Per-cell report assembly (Rust `cell_reports` map):
    raw rate `none` at `k = 0`, shrunk rate and weight
    from the fitted prior. -/
def cellReportOf (alpha beta : Rat) (c : CellCount) :
    Option CellReport :=
  match shrunkRate alpha beta c.successes c.trials,
      shrinkageWeight (alpha + beta) c.trials with
  | some shrunk, some weight =>
    some { successes := c.successes, trials := c.trials,
           rawRate := if c.trials = 0 then none
             else some ((c.successes : Rat) / c.trials),
           shrunkRate := shrunk, shrinkageWeight := weight }
  | _, _ => none

/-- Rust `eb_pooling_report` given the fitted
    `(alpha, beta, logMarginal, converged)` (optimizer +
    log boundary): refusal guards, then report assembly
    with `diagnosticOnly = true` and the headline gate
    evaluated at `(premise, false, false)`. Fitted values
    are clamped to `[MIN, MAX]` as in Rust. -/
def reportOfFit (cells : List CellCount) (premise : Premise)
    (alphaRaw betaRaw logMarginal : Rat) (converged : Bool) :
    Option Report :=
  if refused cells then none
  else
    let alpha := clampCoord minPriorParam maxPriorParam alphaRaw
    let beta := clampCoord minPriorParam maxPriorParam betaRaw
    let totalSuccesses :=
      cells.foldl (fun a c => a + c.successes) (0 : Nat)
    let totalTrials := cells.foldl (fun a c => a + c.trials) (0 : Nat)
    match cells.mapM (cellReportOf alpha beta) with
    | none => none
    | some cellReports =>
      some { alpha := alpha, beta := beta,
             priorMean := alpha / (alpha + beta),
             priorStrength := alpha + beta,
             grandMean := (totalSuccesses : Rat) / totalTrials,
             totalSuccesses := totalSuccesses,
             totalTrials := totalTrials,
             nCells := cells.length,
             logMarginalLikelihood := logMarginal,
             converged := converged,
             atBoundary := atBoundaryOf alpha beta,
             cells := cellReports,
             premise := premise,
             diagnosticOnly := true,
             headlineEligible :=
               headlineEligible premise false false }

/-- Fields Rust `render_eb_line` prints, in order
    (`{:.4}` decimal formatting is the boundary). -/
def renderFields (r : Report) :
    String × Nat × Rat × Rat × Rat × Rat × Rat × Bool × Bool :=
  (premiseAsStr r.premise, r.nCells, r.alpha, r.beta,
   r.priorMean, r.priorStrength, r.grandMean, r.atBoundary,
   r.converged)

/-! ## Helper Rat lemmas (core only) -/

theorem div_nonneg_of_nonneg {x y : Rat} (hx : 0 ≤ x)
    (hy : 0 < y) : 0 ≤ x / y :=
  Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hy))

#print axioms div_nonneg_of_nonneg

theorem div_pos_of_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    0 < x / y :=
  Rat.mul_pos hx (Rat.inv_pos.mpr hy)

#print axioms div_pos_of_pos

theorem div_le_one_of_le {x y : Rat} (hxy : x ≤ y) (hy : 0 < y) :
    x / y ≤ 1 := by
  have h := Rat.mul_le_mul_of_nonneg_right hxy
    (Rat.le_of_lt (Rat.inv_pos.mpr hy))
  rw [Rat.mul_inv_cancel y (Rat.ne_of_gt hy)] at h
  exact h

#print axioms div_le_one_of_le

theorem le_div_of_le_mul {x y z : Rat} (hz : 0 < z)
    (h : x * z ≤ y) : x ≤ y / z := by
  have h2 := Rat.mul_le_mul_of_nonneg_right h
    (Rat.le_of_lt (Rat.inv_pos.mpr hz))
  rw [Rat.mul_assoc, Rat.mul_inv_cancel z (Rat.ne_of_gt hz),
    Rat.mul_one] at h2
  exact h2

#print axioms le_div_of_le_mul

theorem div_le_div_of_le {x y z : Rat} (hxy : x ≤ y)
    (hz : 0 < z) : x / z ≤ y / z :=
  Rat.mul_le_mul_of_nonneg_right hxy
    (Rat.le_of_lt (Rat.inv_pos.mpr hz))

#print axioms div_le_div_of_le

theorem div_le_div_of_cross {x y d e : Rat} (hd : 0 < d)
    (he : 0 < e) (h : x * e ≤ y * d) : x / d ≤ y / e := by
  apply le_div_of_le_mul he
  have hcancel : (x / d) * d = x :=
    Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have h2 : (x / d * e) * d ≤ y * d := by grind
  exact Rat.le_of_mul_le_mul_right h2 hd
#print axioms div_le_div_of_cross

/-! ## Gate -/

theorem gate_true_iff (p : Premise) (h v : Bool) :
    headlineEligible p h v = true ↔
      p = .discharged ∧ h = true ∧ v = true := by
  cases p <;> cases h <;> cases v <;>
    simp [headlineEligible]
#print axioms gate_true_iff

/-- Refutation: a declared premise never opens the gate,
    however good the fit (both other conditions true). -/
theorem refute_gate_declared_premise :
    headlineEligible .declaredUndischarged true true = false := by
  decide
#print axioms refute_gate_declared_premise

theorem premise_names :
    premiseAsStr .declaredUndischarged =
      "declared_undischarged" ∧
    premiseAsStr .discharged = "discharged" := by decide
#print axioms premise_names

/-! ## Shrinkage weight -/

theorem weight_none_iff (strength : Rat) (k : Nat) :
    shrinkageWeight strength k = none ↔ strength ≤ 0 := by
  simp [shrinkageWeight]
#print axioms weight_none_iff

theorem weight_bounds {strength : Rat} {k : Nat} {w : Rat}
    (h : shrinkageWeight strength k = some w) :
    0 ≤ w ∧ w ≤ 1 := by
  simp only [shrinkageWeight] at h
  split at h
  · contradiction
  · injection h with h; rw [← h]
    rename_i hpos
    have hs : 0 < strength := Rat.not_le.mp hpos
    constructor
    · exact div_nonneg_of_nonneg (by exact_mod_cast Nat.zero_le k)
        (by have : (0:Rat) ≤ k := by exact_mod_cast Nat.zero_le k
            grind)
    · apply div_le_one_of_le _ (by
        have : (0:Rat) ≤ k := by exact_mod_cast Nat.zero_le k
        grind)
      grind
#print axioms weight_bounds

theorem weight_zero_at_no_trials {strength : Rat}
    (hs : 0 < strength) :
    shrinkageWeight strength 0 = some 0 := by
  simp only [shrinkageWeight, Rat.not_le.mpr hs, ↓reduceIte]
  simp [Rat.div_def]
#print axioms weight_zero_at_no_trials

theorem weight_pos_of_trials {strength : Rat} {k : Nat}
    (hs : 0 < strength) (hk : 0 < k) {w : Rat}
    (h : shrinkageWeight strength k = some w) : 0 < w := by
  simp only [shrinkageWeight, Rat.not_le.mpr hs, ↓reduceIte] at h
  injection h with h; rw [← h]
  apply div_pos_of_pos (by exact_mod_cast hk)
  have : (0:Rat) ≤ k := by exact_mod_cast Nat.zero_le k
  grind
#print axioms weight_pos_of_trials

/-- Weight is nondecreasing in trials (cross-multiplied
    through the common positive denominators). -/
theorem weight_mono_in_trials {strength : Rat}
    (hs : 0 < strength) {k1 k2 : Nat} (hk : k1 ≤ k2)
    {w1 w2 : Rat}
    (h1 : shrinkageWeight strength k1 = some w1)
    (h2 : shrinkageWeight strength k2 = some w2) : w1 ≤ w2 := by
  simp only [shrinkageWeight, Rat.not_le.mpr hs, ↓reduceIte]
    at h1 h2
  injection h1 with h1; injection h2 with h2
  rw [← h1, ← h2]
  have hkR : (k1 : Rat) ≤ k2 := by exact_mod_cast hk
  have hk1 : (0:Rat) ≤ k1 := by exact_mod_cast Nat.zero_le k1
  have hk2 : (0:Rat) ≤ k2 := by exact_mod_cast Nat.zero_le k2
  apply div_le_div_of_cross (by grind) (by grind)
  have := Rat.mul_le_mul_of_nonneg_right hkR
    (Rat.le_of_lt hs)
  grind
#print axioms weight_mono_in_trials

/-! ## Shrunk rate -/

theorem shrunk_none_of_invalid {a b : Rat} {s k : Nat}
    (h : a ≤ 0 ∨ b ≤ 0 ∨ k < s) :
    shrunkRate a b s k = none := by
  simp [shrunkRate, h]
#print axioms shrunk_none_of_invalid

theorem shrunk_bounds {a b : Rat} {s k : Nat} {r : Rat}
    (h : shrunkRate a b s k = some r) : 0 < r ∧ r ≤ 1 := by
  simp only [shrunkRate] at h
  split at h
  · contradiction
  · injection h with h; rw [← h]
    rename_i hvalid
    have ha' : 0 < a := Rat.not_le.mp
      (fun h => hvalid (Or.inl h))
    have hb' : 0 < b := Rat.not_le.mp
      (fun h => hvalid (Or.inr (Or.inl h)))
    have hsk : s ≤ k := by
      have hnot : ¬ k < s :=
        fun hlt => hvalid (Or.inr (Or.inr hlt))
      omega
    have hsR : (0:Rat) ≤ s := by exact_mod_cast Nat.zero_le s
    have hkR : (0:Rat) ≤ k := by exact_mod_cast Nat.zero_le k
    have hskR : (s : Rat) ≤ k := by exact_mod_cast hsk
    constructor
    · exact div_pos_of_pos (by grind) (by grind)
    · exact div_le_one_of_le (by grind) (by grind)
#print axioms shrunk_bounds

/-- No-data cell: shrunk rate is exactly the prior mean. -/
theorem shrunk_no_trials_eq_prior_mean {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) :
    shrunkRate a b 0 0 = some (a / (a + b)) := by
  simp only [shrunkRate, Rat.not_le.mpr ha, Rat.not_le.mpr hb,
    false_or]
  have h0 : ((0 : Nat) : Rat) = 0 := by decide +kernel
  rw [h0, Rat.add_zero, Rat.add_zero]
  simp
#print axioms shrunk_no_trials_eq_prior_mean

/-- Betweenness: shrunk rate lies between raw rate and
    prior mean (both orders, min/max form), for k > 0. -/
theorem shrunk_between {a b : Rat} {s k : Nat}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hsk : s ≤ k)
    {r : Rat} (h : shrunkRate a b s k = some r) :
    min ((s : Rat) / k) (a / (a + b)) ≤ r ∧
    r ≤ max ((s : Rat) / k) (a / (a + b)) := by
  simp only [shrunkRate, Rat.not_le.mpr ha, Rat.not_le.mpr hb,
    show ¬ k < s by omega, ↓reduceIte, false_or] at h
  injection h with h; rw [← h]
  have hsR : (0:Rat) ≤ s := by exact_mod_cast Nat.zero_le s
  have hkR : (0:Rat) < k := by exact_mod_cast hk
  have hskR : (s : Rat) ≤ k := by exact_mod_cast hsk
  have hden : (0:Rat) < a + b + k := by grind
  have key : a * k ≤ (s : Rat) * (a + b) ∨
      (s : Rat) * (a + b) ≤ a * k :=
    Rat.le_total (a := a * k) (b := (s : Rat) * (a + b))
  rcases key with hk' | hk'
  · have hp : a / (a + b) ≤ (a + s) / (a + b + k) := by
      apply div_le_div_of_cross (by grind) hden; grind
    have hr : (a + s) / (a + b + k) ≤ (s : Rat) / k := by
      apply div_le_div_of_cross hden hkR; grind
    constructor <;>
      by_cases hc : (s : Rat) / k ≤ a / (a + b) <;>
      simp only [min, max, hc, ↓reduceIte] <;>
      first
        | exact hp
        | exact hr
        | exact Rat.le_trans hc hp
        | exact Rat.le_trans hr hc
  · have hp : (a + s) / (a + b + k) ≤ a / (a + b) := by
      apply div_le_div_of_cross hden (by grind); grind
    have hr : (s : Rat) / k ≤ (a + s) / (a + b + k) := by
      apply div_le_div_of_cross hkR hden; grind
    constructor <;>
      by_cases hc : (s : Rat) / k ≤ a / (a + b) <;>
      simp only [min, max, hc, ↓reduceIte] <;>
      first
        | exact hp
        | exact hr
        | exact Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp hc)) hr
        | exact Rat.le_trans hp (Rat.le_of_lt (Rat.not_le.mp hc))
#print axioms shrunk_between

/-- Refutation: shrunk rate is not the raw rate in general
    (a no-data-adjacent cell is pulled to the prior). -/
theorem refute_shrunk_eq_raw :
    shrunkRate 1 1 1 1 = some (2 / 3) ∧
    shrunkRate 1 1 1 1 ≠ some 1 := by decide +kernel
#print axioms refute_shrunk_eq_raw

/-! ## Exact pmf -/

theorem rising_pos {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < rising a n := by
  induction n with
  | zero => show (0:Rat) < 1; decide
  | succ n ih =>
    simp only [rising]
    exact Rat.mul_pos ih
      (by have : (0:Rat) ≤ n := by exact_mod_cast Nat.zero_le n
          grind)
#print axioms rising_pos

theorem pmf_none_of_invalid {a b : Rat} {s k : Nat}
    (h : a ≤ 0 ∨ b ≤ 0 ∨ k < s) :
    pmfExact a b s k = none := by
  simp [pmfExact, h]
#print axioms pmf_none_of_invalid

theorem pmf_pos {a b : Rat} {s k : Nat} {p : Rat}
    (h : pmfExact a b s k = some p) : 0 < p := by
  simp only [pmfExact] at h
  split at h
  · contradiction
  · injection h with h; rw [← h]
    rename_i hvalid
    have ha' : 0 < a := Rat.not_le.mp
      (fun h => hvalid (Or.inl h))
    have hb' : 0 < b := Rat.not_le.mp
      (fun h => hvalid (Or.inr (Or.inl h)))
    have hsk : s ≤ k := by
      have hnot : ¬ k < s :=
        fun hlt => hvalid (Or.inr (Or.inr hlt))
      omega
    apply div_pos_of_pos _ (rising_pos (by grind) k)
    apply Rat.mul_pos _ (rising_pos hb' _)
    apply Rat.mul_pos _ (rising_pos ha' s)
    have hchoose : 0 < chooseNat k s :=
      chooseNat_pos hsk
    exact_mod_cast hchoose
#print axioms pmf_pos

/-- Uniform-prior anchor: Beta(1,1) pmf is 1/(k+1) for
    every s (concrete instances; Rust test
    `log_pmf_sums_to_one_over_s` regime). -/
theorem pmf_uniform_anchors :
    pmfExact 1 1 0 2 = some (1 / 3) ∧
    pmfExact 1 1 1 2 = some (1 / 3) ∧
    pmfExact 1 1 2 2 = some (1 / 3) ∧
    pmfExact 1 1 3 5 = some (1 / 6) := by decide +kernel
#print axioms pmf_uniform_anchors

/-- Refutation: the pmf is not uniform in s for a ≠ b. -/
theorem refute_pmf_uniform :
    pmfExact 3 1 0 2 = some (1 / 10) ∧
    pmfExact 3 1 2 2 = some (3 / 5) := by decide +kernel
#print axioms refute_pmf_uniform

theorem log_pmf_defined_iff (ln : Rat → Rat) (a b : Rat)
    (s k : Nat) :
    (logPmfOf ln a b s k).isSome =
      (pmfExact a b s k).isSome := by
  simp [logPmfOf]
#print axioms log_pmf_defined_iff

/-! ## Clamp / penalty objective structure -/

theorem clamp_bounds {lo hi x : Rat} (h : lo ≤ hi) :
    lo ≤ clampCoord lo hi x ∧ clampCoord lo hi x ≤ hi := by
  simp only [clampCoord]
  split
  · exact ⟨Rat.le_refl, h⟩
  · split
    · exact ⟨h, Rat.le_refl⟩
    · rename_i h1 h2
      constructor <;> grind
#print axioms clamp_bounds

theorem penalty_zero_inside {lo hi x : Rat}
    (h1 : lo ≤ x) (h2 : x ≤ hi) :
    penaltyCoord lo hi x = 0 := by
  simp [penaltyCoord, Rat.not_lt.mpr h1, Rat.not_lt.mpr h2]
#print axioms penalty_zero_inside

theorem penalty_pos_outside {lo hi x : Rat} (h : x < lo) :
    0 < penaltyCoord lo hi x := by
  simp only [penaltyCoord, h, ↓reduceIte]
  have hsq : 0 < (lo - x) * (lo - x) :=
    Rat.mul_pos (by grind) (by grind)
  grind
#print axioms penalty_pos_outside

theorem neg_log_marginal_inside (ll : Rat → Rat → Rat)
    {lo hi x y : Rat} (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hy1 : lo ≤ y) (hy2 : y ≤ hi) :
    negLogMarginalOf ll lo hi x y = -ll x y := by
  simp only [negLogMarginalOf, clampCoord, penaltyCoord,
    Rat.not_lt.mpr hx1, Rat.not_lt.mpr hx2,
    Rat.not_lt.mpr hy1, Rat.not_lt.mpr hy2, ↓reduceIte]
  grind
#print axioms neg_log_marginal_inside

/-! ## Nelder-Mead mirror -/

theorem runNM_zero_fuel (f : Point → Rat) (s : Simplex) :
    runNM f 0 s = (s, false) := rfl
#print axioms runNM_zero_fuel

/-- If the loop reports convergence, the returned simplex
    really satisfies Rust's convergence test. -/
theorem runNM_converged_sound (f : Point → Rat) :
    ∀ (fuel : Nat) (s : Simplex),
      (runNM f fuel s).2 = true →
      convergedCond f (runNM f fuel s).1 = true
  | 0, _, h => by simp [runNM] at h
  | fuel + 1, s, h => by
    have hstep : runNM f (fuel + 1) s =
        (if convergedCond f (sortSimplex f s) then
          (sortSimplex f s, true)
        else runNM f fuel (nmStep f (sortSimplex f s))) := rfl
    rw [hstep] at h ⊢
    split at h
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
    · rename_i hcond
      simp only [hcond]
      exact runNM_converged_sound f fuel _ h
#print axioms runNM_converged_sound


theorem bestOf_le (f : Point → Rat) (s : Simplex) :
    f (bestOf f s) ≤ f s.1 ∧ f (bestOf f s) ≤ f s.2.1 ∧
    f (bestOf f s) ≤ f s.2.2 := by
  obtain ⟨p0, p1, p2⟩ := s
  by_cases h1 : f p1 < f p0
  · by_cases h2 : f p2 < f p1
    · have hbest : bestOf f (p0, p1, p2) = p2 := by
        simp [bestOf, h1, h2]
      rw [hbest]
      exact ⟨Rat.le_trans (Rat.le_of_lt h2) (Rat.le_of_lt h1),
        Rat.le_of_lt h2, Rat.le_refl⟩
    · have hbest : bestOf f (p0, p1, p2) = p1 := by
        simp [bestOf, h1, h2]
      rw [hbest]
      exact ⟨Rat.le_of_lt h1, Rat.le_refl, Rat.not_lt.mp h2⟩
  · by_cases h2 : f p2 < f p0
    · have hbest : bestOf f (p0, p1, p2) = p2 := by
        simp [bestOf, h1, h2]
      rw [hbest]
      exact ⟨Rat.le_of_lt h2,
        Rat.le_trans (Rat.le_of_lt h2) (Rat.not_lt.mp h1),
        Rat.le_refl⟩
    · have hbest : bestOf f (p0, p1, p2) = p0 := by
        simp [bestOf, h1, h2]
      rw [hbest]
      exact ⟨Rat.le_refl, Rat.not_lt.mp h1, Rat.not_lt.mp h2⟩
#print axioms bestOf_le

/-- Refutation: one iteration from a wide simplex does not
    report convergence (constant objective, step 1/2). -/
theorem refute_nm_always_converges :
    (runNM (fun _ => 0) 1 ((0, 0), (1 / 2, 0), (0, 1 / 2))).2 =
      false := by decide +kernel
#print axioms refute_nm_always_converges

/-! ## Selection / polish -/

theorem selectBest_none_iff (runs : List (Point × Rat × Bool)) :
    selectBest runs = none ↔ runs = [] := by
  cases runs with
  | nil => simp [selectBest]
  | cons run rest =>
    simp only [selectBest]
    split
    · simp
    · split <;> simp
#print axioms selectBest_none_iff

theorem selectBest_le_head (run : Point × Rat × Bool)
    (rest : List (Point × Rat × Bool))
    {best : Point × Rat × Bool}
    (h : selectBest (run :: rest) = some best) :
    best.2.1 ≤ run.2.1 := by
  simp only [selectBest] at h
  split at h
  · injection h with h; rw [← h]; exact Rat.le_refl
  · split at h
    · injection h with h; rw [← h]; exact Rat.le_refl
    · injection h with h; rw [← h]
      rename_i hlt
      exact Rat.not_lt.mp hlt
#print axioms selectBest_le_head

theorem polishChoice_le (best polished : Point × Rat × Bool) :
    (polishChoice best polished).2.1 ≤ best.2.1 := by
  simp only [polishChoice]
  split
  · rename_i hle; exact hle
  · exact Rat.le_refl
#print axioms polishChoice_le

/-! ## At-boundary -/

theorem at_boundary_at_cap :
    atBoundaryOf maxPriorParam 1 = true ∧
    atBoundaryOf 1 minPriorParam = true := by decide +kernel
#print axioms at_boundary_at_cap

/-- Refutation: an interior fit is not flagged boundary,
    and the cap itself is (flag is not constant). -/
theorem refute_at_boundary_constant :
    atBoundaryOf 2 3 = false ∧
    atBoundaryOf maxPriorParam maxPriorParam = true := by
  decide +kernel
#print axioms refute_at_boundary_constant

/-! ## Report assembly / refusals -/

theorem report_refused_of_few_cells (premise : Premise)
    (a b l : Rat) (conv : Bool) :
    reportOfFit [] premise a b l conv = none ∧
    reportOfFit [⟨1, 2⟩] premise a b l conv = none := by
  simp [reportOfFit, refused]
#print axioms report_refused_of_few_cells

/-- Bernoulli-only cells are refused (prior strength
    unidentified), never fitted. -/
theorem report_refused_bernoulli_only (premise : Premise)
    (a b l : Rat) (conv : Bool) :
    reportOfFit [⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩] premise a b l conv =
      none := by
  simp [reportOfFit, refused]
#print axioms report_refused_bernoulli_only

theorem report_refused_degenerate (premise : Premise)
    (a b l : Rat) (conv : Bool) :
    reportOfFit [⟨2, 2⟩, ⟨3, 3⟩] premise a b l conv = none ∧
    reportOfFit [⟨0, 2⟩, ⟨0, 3⟩] premise a b l conv = none ∧
    reportOfFit [⟨3, 2⟩, ⟨1, 2⟩] premise a b l conv = none := by
  simp [reportOfFit, refused]
#print axioms report_refused_degenerate

theorem length_mapM_option {α β : Type} (g : α → Option β) :
    ∀ (xs : List α) (ys : List β),
      xs.mapM g = some ys → ys.length = xs.length
  | [], ys, h => by
    cases ys with
    | nil => rfl
    | cons y ys => simp [List.mapM_nil] at h
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hg : g x with
    | none => simp [hg] at h
    | some y =>
      cases hxs : xs.mapM g with
      | none => simp [hg, hxs] at h
      | some ys' =>
        simp [hg, hxs] at h
        rw [← h]
        simp [length_mapM_option g xs ys' hxs]
#print axioms length_mapM_option

/-- Report invariants: diagnostic-only, headline gate
    closed in reporting for either premise, counts and
    cell length preserved, headline rate always refused. -/
theorem report_invariants {cells : List CellCount}
    {premise : Premise} {a b l : Rat} {conv : Bool}
    {r : Report}
    (h : reportOfFit cells premise a b l conv = some r) :
    r.diagnosticOnly = true ∧ r.headlineEligible = false ∧
    r.nCells = cells.length ∧ r.cells.length = cells.length ∧
    r.premise = premise ∧
    headlineShrunkRate r 0 = none := by
  simp only [reportOfFit] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · injection h with h; rw [← h]
      refine ⟨rfl, ?_, rfl, ?_, rfl, rfl⟩
      · show headlineEligible premise false false = false
        cases premise <;> rfl
      · rename_i cellReports hmap
        exact length_mapM_option _ _ _ hmap
#print axioms report_invariants

/-- Fitted parameters in the report lie in `[MIN, MAX]`
    (Rust clamp), whatever the optimizer returned. -/
theorem report_params_clamped {cells : List CellCount}
    {premise : Premise} {a b l : Rat} {conv : Bool}
    {r : Report}
    (h : reportOfFit cells premise a b l conv = some r) :
    minPriorParam ≤ r.alpha ∧ r.alpha ≤ maxPriorParam ∧
    minPriorParam ≤ r.beta ∧ r.beta ≤ maxPriorParam := by
  simp only [reportOfFit] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · injection h with h; rw [← h]
      have hle : minPriorParam ≤ maxPriorParam := by decide +kernel
      exact ⟨(clamp_bounds hle).1, (clamp_bounds hle).2,
        (clamp_bounds hle).1, (clamp_bounds hle).2⟩
#print axioms report_params_clamped

/-- Concrete report anchor: no-data cell kept with prior
    mean shrunk rate and zero weight; totals/grand mean
    exact. -/
theorem report_anchor :
    (reportOfFit [⟨0, 0⟩, ⟨3, 4⟩, ⟨1, 4⟩]
        .declaredUndischarged 2 2 0 true).map
        (fun r => r.grandMean) = some (1 / 2 : Rat) ∧
    (reportOfFit [⟨0, 0⟩, ⟨3, 4⟩, ⟨1, 4⟩]
        .declaredUndischarged 2 2 0 true).map
        (fun r => r.priorMean) = some (1 / 2 : Rat) ∧
    (reportOfFit [⟨0, 0⟩, ⟨3, 4⟩, ⟨1, 4⟩]
        .declaredUndischarged 2 2 0 true).map
        (fun r => r.totalSuccesses + r.totalTrials + r.nCells) =
      some 15 ∧
    (reportOfFit [⟨0, 0⟩, ⟨3, 4⟩, ⟨1, 4⟩]
        .declaredUndischarged 2 2 0 true).map
        (fun r => r.cells.map CellReport.shrunkRate) =
      some [(1 / 2 : Rat), (5 / 8 : Rat), (3 / 8 : Rat)] ∧
    (reportOfFit [⟨0, 0⟩, ⟨3, 4⟩, ⟨1, 4⟩]
        .declaredUndischarged 2 2 0 true).map
        (fun r => r.cells.map CellReport.rawRate) =
      some [none, some (3 / 4 : Rat), some (1 / 4 : Rat)] := by
  decide +kernel
#print axioms report_anchor

theorem render_fields_anchor {r : Report}
    (h : reportOfFit [⟨3, 4⟩, ⟨1, 4⟩] .declaredUndischarged
      2 2 0 true = some r) :
    (renderFields r).1 = "declared_undischarged" ∧
    (renderFields r).2.1 = 2 := by
  simp only [reportOfFit] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · injection h with h; rw [← h]; exact ⟨rfl, rfl⟩
#print axioms render_fields_anchor

end EbPoolingDirect
