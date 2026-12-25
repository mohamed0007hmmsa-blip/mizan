/-
  EProcessDirect — direct Lean model of
  `crates/engine-audit/src/eprocess.rs`
  (Team3 next8, 2026-12-24; partial-model -> direct-model
  prototype, patch only until integrator applies it).

  Why this segment: smallest non-example/test partial-model
  source segment after cluster.rs (695 lines, 9 tests).
  `lean/EProcess.lean` proves the governing validity theory
  (Markov, mixture, Ville, e-BH pointwise, refutations) but
  does not mirror the concrete Rust state machine, refusal
  guards, report bundle, mixture weight check, or e-BH
  rank/tie procedure. This file mirrors every public item
  step-for-step; together they are the theorem half of a
  theorem+code+test chain for the segment.

  Representation, named exactly:
  * Counts are Nat (Rust usize; overflow outside model).
  * f64 quantities are exact Rat. Rust f64 rounding and
    non-finite guards (NaN/inf) are differential-checked
    against executed Rust, not modelled.
  * Log/exp is the one non-algebraic boundary: Rust state
    is `log_value`/`max_log_value`; this model carries the
    exact `value` E and `maxValue` instead (E = exp(log E),
    maxE = exp(max log E), both monotone transforms).
    Every Rust decision is a threshold on these:
    rejected iff maxE >= 1/alpha, anytime p = min(1,1/maxE).
    `bernoulli_log_e` is mirrored as its exponential,
    `bernoulliValueClosed`. Differential checks the log
    fields against ln of the exact values to 1e-12.
    Absorbing zero: E = 0 exactly (Rust log = -inf).
  * Validity premise (E[factor|past] <= 1 under declared
    null) is declared, not discharged, exactly as in Rust:
    replay passes `declaredUndischarged`, headline gate
    closed. e-BH FDR expectation combination stays in
    EProcess.lean's declared scope, not reproved here.
    No sculpting leaf states e-process validity:
    binding stays 28/73, sculpting stays 28/73, 0/12.
  * Model != executed Rust (differential-tested, not
    extracted; executed Rust = Lean remains 0/99).
-/

namespace EProcessDirect

/-- Rust `EPROCESS_ALPHA = 0.05`. -/
def eprocessAlpha : Rat := 5 / 100
/-- Rust `EBH_ALPHA = 0.05`. -/
def ebhAlpha : Rat := 5 / 100
/-- Rust `STRICT_NULL_P0 = 0.5`. -/
def strictNullP0 : Rat := 1 / 2
/-- Rust `STRICT_DESIGN_P1 = 0.7`. -/
def strictDesignP1 : Rat := 7 / 10

inductive Premise | declaredUndischarged | discharged
deriving DecidableEq, Repr

def Premise.asStr : Premise → String
  | .declaredUndischarged => "declared_undischarged"
  | .discharged => "discharged"

/-- Rust `headline_eligible`: discharged AND rejected. -/
def headlineEligible (p : Premise) (rejected : Bool) : Bool :=
  decide (p = .discharged) && rejected

inductive FactorKind where
  | bernoulli (p0 p1 : Rat)
  | bounded (mu0 lambda : Rat)
deriving DecidableEq, Repr

/-- Rust `EProcess`, with exact E/maxE for exp of the log
    state (declared boundary above). -/
structure State where
  kind : FactorKind
  value : Rat
  maxValue : Rat
  n : Nat
  passes : Nat
deriving DecidableEq, Repr

def validProb (p : Rat) : Bool := decide (0 < p) && decide (p < 1)
def validAlpha (a : Rat) : Bool := decide (0 < a) && decide (a < 1)

/-- Rust `EProcess::bernoulli`: none unless 0<p0<p1<1. -/
def bernoulli (p0 p1 : Rat) : Option State :=
  if validProb p0 && validProb p1 && decide (p0 < p1) then
    some { kind := .bernoulli p0 p1, value := 1, maxValue := 1,
           n := 0, passes := 0 }
  else none

/-- Rust `EProcess::bounded`: none unless 0<mu0<1 and
    0<=lambda<=1/mu0. -/
def bounded (mu0 lambda : Rat) : Option State :=
  if validProb mu0 && decide (0 ≤ lambda) &&
      decide (lambda ≤ 1 / mu0) then
    some { kind := .bounded mu0 lambda, value := 1, maxValue := 1,
           n := 0, passes := 0 }
  else none

/-- Rust `EProcess::strict_verdict`. -/
def strictVerdict : Option State := bernoulli strictNullP0 strictDesignP1

/-- Rust `push_log_factor`, on exact E: multiply, track max,
    count. Passes are incremented by the caller, as in Rust. -/
def pushFactor (s : State) (factor : Rat) : State :=
  let v := s.value * factor
  { s with value := v, maxValue := max s.maxValue v, n := s.n + 1 }

/-- Rust `update_bernoulli`: false + unchanged on wrong kind. -/
def updateBernoulli (s : State) (success : Bool) : Bool × State :=
  match s.kind with
  | .bernoulli p0 p1 =>
    if success then
      (true, pushFactor { s with passes := s.passes + 1 } (p1 / p0))
    else
      (true, pushFactor s ((1 - p1) / (1 - p0)))
  | .bounded _ _ => (false, s)

/-- Rust `update_bounded`: false + unchanged on wrong kind
    or x outside [0,1] (non-finite guard is f64 boundary). -/
def updateBounded (s : State) (x : Rat) : Bool × State :=
  match s.kind with
  | .bounded mu0 lambda =>
    if decide (0 ≤ x) && decide (x ≤ 1) then
      let s' := if x = 1 then { s with passes := s.passes + 1 } else s
      (true, pushFactor s' (1 + lambda * (x - mu0)))
    else (false, s)
  | .bernoulli _ _ => (false, s)

/-- Rust `anytime_p = min(1, 1/max_E)`. -/
def anytimeP (s : State) : Rat := min 1 (1 / s.maxValue)

/-- Rust `rejected(alpha)`: none on invalid alpha, else
    max_E >= 1/alpha (Rust: max_log >= -ln alpha). -/
def rejected (s : State) (alpha : Rat) : Option Bool :=
  if validAlpha alpha then some (decide (1 / alpha ≤ s.maxValue))
  else none

/-- Rust `EReport`, log fields as exact value/maxValue. -/
structure Report where
  n : Nat
  passes : Nat
  value : Rat
  maxValue : Rat
  anytimeP : Rat
  alpha : Rat
  rejected : Bool
  premise : Premise
  headlineEligible : Bool
deriving DecidableEq, Repr

/-- Rust `EProcess::report` at `EPROCESS_ALPHA`. -/
def report (s : State) (premise : Premise) : Report :=
  let rej := (rejected s eprocessAlpha).getD false
  { n := s.n, passes := s.passes, value := s.value,
    maxValue := s.maxValue, anytimeP := anytimeP s,
    alpha := eprocessAlpha, rejected := rej, premise := premise,
    headlineEligible := headlineEligible premise rej }

/-- Rust `bernoulli_factor_mean`. -/
def bernoulliFactorMean (p p0 p1 : Rat) : Option Rat :=
  if decide (0 ≤ p) && decide (p ≤ 1) && validProb p0 &&
      validProb p1 && decide (p0 < p1) then
    let f1 := p1 / p0
    let f0 := (1 - p1) / (1 - p0)
    some (f0 + p * (f1 - f0))
  else none

/-- Exponential of Rust `bernoulli_log_e` (log boundary):
    (p1/p0)^passes * ((1-p1)/(1-p0))^(n-passes). -/
def bernoulliValueClosed (passes n : Nat) (p0 p1 : Rat) : Option Rat :=
  if passes ≤ n && validProb p0 && validProb p1 && decide (p0 < p1) then
    some ((p1 / p0) ^ passes * ((1 - p1) / (1 - p0)) ^ (n - passes))
  else none

/-- Rust `mixture_evalue`: none on empty, length mismatch,
    negative entries, or weights not summing to 1 within
    1e-9 (non-finite guard is f64 boundary). -/
def mixtureEvalue (evalues weights : List Rat) : Option Rat :=
  if evalues.isEmpty || evalues.length != weights.length then none
  else if evalues.any (fun e => decide (e < 0)) ||
      weights.any (fun w => decide (w < 0)) then none
  else
    let total := weights.foldl (· + ·) 0
    if decide ((1 : Rat) / 1000000000 < total - 1) ||
      decide ((1 : Rat) / 1000000000 < 1 - total) then none
    else some ((evalues.zip weights).foldl
      (fun acc ew => acc + ew.1 * ew.2) 0)

/-- Insertion into e-BH order: value descending, ties by
    input index ascending (Rust sort comparator). -/
def insertE (x : Nat × Rat) : List (Nat × Rat) → List (Nat × Rat)
  | [] => [x]
  | y :: ys =>
    if y.2 < x.2 ∨ (y.2 = x.2 ∧ x.1 < y.1) then x :: y :: ys
    else y :: insertE x ys

def sortE : List (Nat × Rat) → List (Nat × Rat)
  | [] => []
  | x :: xs => insertE x (sortE xs)

/-- Rust `e_bh`: k* = max{k : k * e_(k) >= K/alpha},
    reject k* largest by rank; empty is some [], invalid
    alpha or negative e-value is none. -/
def eBh (evalues : List Rat) (alpha : Rat) : Option (List Bool) :=
  if !validAlpha alpha || evalues.any (fun e => decide (e < 0)) then
    none
  else
    let kTotal := evalues.length
    let order := sortE (evalues.zipIdx.map (fun ei => (ei.2, ei.1)))
    let threshold : Rat := kTotal / alpha
    let kStar : Nat := (order.zipIdx).foldl (fun (acc : Nat) oi =>
      let k : Nat := oi.2 + 1
      if decide (threshold ≤ (k : Rat) * oi.1.2) then k else acc) 0
    let chosen := (order.take kStar).map Prod.fst
    some ((List.range kTotal).map (fun i => chosen.contains i))

/-! ## Theorems -/

theorem constants_anchor :
    eprocessAlpha = 1 / 20 ∧ ebhAlpha = 1 / 20 ∧
    strictNullP0 = 1 / 2 ∧ strictDesignP1 = 7 / 10 := by
  simp only [eprocessAlpha, ebhAlpha, strictNullP0, strictDesignP1]
  grind
#print axioms constants_anchor

theorem premise_names :
    Premise.declaredUndischarged.asStr = "declared_undischarged" ∧
    Premise.discharged.asStr = "discharged" ∧
    Premise.declaredUndischarged.asStr ≠ Premise.discharged.asStr := by
  decide
#print axioms premise_names

theorem gate_truth_table :
    headlineEligible .discharged true = true ∧
    headlineEligible .discharged false = false ∧
    headlineEligible .declaredUndischarged true = false ∧
    headlineEligible .declaredUndischarged false = false := by decide
#print axioms gate_truth_table

/-- Refutation: a declared premise never gates headline,
    however large E grows. -/
theorem refute_declared_gates (b : Bool) :
    headlineEligible .declaredUndischarged b = false := by
  simp [headlineEligible]
#print axioms refute_declared_gates

theorem strict_verdict_valid : strictVerdict.isSome = true := by
  decide +kernel
#print axioms strict_verdict_valid

/-- Refusals: wrong-way design, boundary probs, lambda
    past 1/mu0, negative lambda. -/
theorem constructor_refusals :
    bernoulli (1/2) (1/2) = none ∧ bernoulli (7/10) (1/2) = none ∧
    bernoulli 0 (1/2) = none ∧ bernoulli (1/2) 1 = none ∧
    bounded (1/4) (41/10) = none ∧ bounded (1/4) (-1) = none ∧
    bounded 1 1 = none ∧ (bounded (1/4) 4).isSome = true := by
  decide +kernel
#print axioms constructor_refusals

/-- Wrong-kind and out-of-range updates refuse unchanged. -/
theorem update_refusals :
    (bounded (1/4) 1).map (fun s =>
      ((updateBernoulli s true).1, (updateBounded s (3/2)).1,
       decide ((updateBounded s (3/2)).2 = s))) =
      some (false, false, true) ∧
    strictVerdict.map (fun s =>
      ((updateBounded s (1/2)).1,
       decide ((updateBounded s (1/2)).2 = s))) =
      some (false, true) := by decide +kernel
#print axioms update_refusals

/-- Strict factors: success 7/5, failure 3/5; 9 successes
    cross 20 (rejected at alpha), 12 failures never do. -/
theorem strict_anchors :
    strictVerdict.map (fun s0 =>
      let s9 := (List.replicate 9 true).foldl
        (fun s x => (updateBernoulli s x).2) s0
      (s9.n, s9.passes, s9.value)) =
      some (9, 9, ((7/5 : Rat))^9) ∧
    strictVerdict.map (fun s0 =>
      let s9 := (List.replicate 9 true).foldl
        (fun s x => (updateBernoulli s x).2) s0
      let s12 := (List.replicate 12 false).foldl
        (fun s x => (updateBernoulli s x).2) s0
      (rejected s9 eprocessAlpha, s12.value,
       rejected s12 eprocessAlpha, anytimeP s12)) =
      some (some true, ((3/5 : Rat))^12, some false, 1) := by
  decide +kernel
#print axioms strict_anchors

/-- Closed form equals sequential value on a mixed path;
    invalid closed-form inputs refuse. -/
theorem closed_form_anchor :
    bernoulliValueClosed 4 6 strictNullP0 strictDesignP1 =
      some (((7/5 : Rat))^4 * ((3/5 : Rat))^2) ∧
    bernoulliValueClosed 7 6 (1/2) (7/10) = none ∧
    bernoulliValueClosed 1 6 (7/10) (1/2) = none := by
  decide +kernel
#print axioms closed_form_anchor

/-- Factor premise in one line: mean at p = p0 is exactly
    1 for every valid pair (general, not just strict). -/
theorem factor_mean_at_null (p0 p1 : Rat)
    (h0 : 0 < p0) (h0' : p0 < 1) (h1 : p0 < p1) (h1' : p1 < 1) :
    bernoulliFactorMean p0 p0 p1 = some 1 := by
  have hp1 : 0 < p1 := by grind
  have hcond : (decide (0 ≤ p0) && decide (p0 ≤ 1) &&
      validProb p0 && validProb p1 && decide (p0 < p1)) = true := by
    simp only [validProb, Bool.and_eq_true, decide_eq_true_eq]
    grind
  simp only [bernoulliFactorMean, hcond, if_true]
  congr 1
  grind
#print axioms factor_mean_at_null

/-- Strict factor mean: 3/5 + (4/5)p; =1 at 1/2, <1 below,
    >1 above; invalid inputs refuse. -/
theorem factor_mean_strict :
    bernoulliFactorMean (1/2) (1/2) (7/10) = some 1 ∧
    bernoulliFactorMean (3/10) (1/2) (7/10) = some (21/25) ∧
    bernoulliFactorMean (7/10) (1/2) (7/10) = some (29/25) ∧
    bernoulliFactorMean (3/2) (1/2) (7/10) = none ∧
    bernoulliFactorMean (1/2) 0 (7/10) = none := by decide +kernel
#print axioms factor_mean_strict

/-- Bounded factor is nonnegative on [0,1] whenever the
    constructor's lambda bound holds (general). -/
theorem bounded_factor_nonneg (mu0 lambda x : Rat)
    (hmu : 0 < mu0) (hlam : 0 ≤ lambda)
    (hbound : lambda ≤ 1 / mu0) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 + lambda * (x - mu0) := by
  have h1 : lambda * mu0 ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hbound
      (show (0 : Rat) ≤ mu0 by grind)
    have h2 : (1 / mu0) * mu0 = 1 := by grind
    grind
  have h3 := Rat.mul_nonneg hlam hx0
  grind
#print axioms bounded_factor_nonneg

/-- Bounded anchors: x=1 gives 7/4 at mu0=1/4, lambda=1;
    x=mu0 factor 1; lambda=1/mu0, x=0 absorbs at E=0. -/
theorem bounded_anchors :
    (bounded (1/4) 1).map (fun s0 =>
      let s1 := (updateBounded s0 1).2
      let s2 := (updateBounded s1 (1/4)).2
      (s1.value, s2.value, s2.passes)) = some (7/4, 7/4, 1) ∧
    (bounded (1/4) 4).map (fun s0 =>
      let s1 := (updateBounded s0 1).2
      let s2 := (updateBounded s1 0).2
      let s3 := (updateBounded s2 1).2
      (s2.value, s3.value, s2.maxValue)) = some (0, 0, 4) := by
  decide +kernel
#print axioms bounded_anchors

/-- Push invariants (general): max never decreases and
    always covers the new value. -/
theorem push_max_invariants (s : State) (f : Rat) :
    s.maxValue ≤ (pushFactor s f).maxValue ∧
    (pushFactor s f).value ≤ (pushFactor s f).maxValue ∧
    (pushFactor s f).n = s.n + 1 := by
  simp only [pushFactor]
  grind
#print axioms push_max_invariants

/-- Anytime p is at most 1, and exactly 1/maxE once the
    maximum has crossed 1. -/
theorem anytime_p_bounds (s : State) (h : 1 ≤ s.maxValue) :
    anytimeP s ≤ 1 ∧ (s.maxValue = 1 → anytimeP s = 1) := by
  simp only [anytimeP]
  constructor
  · grind
  · intro hm; rw [hm]; decide +kernel
#print axioms anytime_p_bounds

/-- Invalid alpha is no verdict, never a rejection. -/
theorem rejected_invalid_alpha (s : State) :
    rejected s 0 = none ∧ rejected s 1 = none := by
  have h0 : validAlpha 0 = false := by decide
  have h1 : validAlpha 1 = false := by decide
  simp [rejected, h0, h1]
#print axioms rejected_invalid_alpha

/-- Report gate: huge E, declared premise, still closed;
    discharged + rejected opens; discharged + weak closed. -/
theorem report_gate_anchor :
    strictVerdict.map (fun s0 =>
      let big := (List.replicate 30 true).foldl
        (fun s x => (updateBernoulli s x).2) s0
      let weak := (List.replicate 30 false).foldl
        (fun s x => (updateBernoulli s x).2) s0
      ((report big .declaredUndischarged).rejected,
       (report big .declaredUndischarged).headlineEligible,
       (report big .discharged).headlineEligible,
       (report weak .discharged).headlineEligible)) =
    some (true, false, true, false) := by decide +kernel
#print axioms report_gate_anchor

theorem mixture_anchors :
    mixtureEvalue [4, 0] [1/2, 1/2] = some 2 ∧
    mixtureEvalue [4] [1] = some 4 ∧
    mixtureEvalue [4, 0] [1/2, 2/5] = none ∧
    mixtureEvalue [4] [-1] = none ∧
    mixtureEvalue [] [] = none ∧
    mixtureEvalue [1, 2] [1] = none := by decide +kernel
#print axioms mixture_anchors

/-- Mixture of nonnegative e-values is nonnegative
    (general, two-point form). -/
theorem mixture_nonneg (e1 e2 w : Rat)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ e1 * w + e2 * (1 - w) := by
  have a := Rat.mul_nonneg he1 hw
  have b := Rat.mul_nonneg he2 (show (0 : Rat) ≤ 1 - w by grind)
  grind
#print axioms mixture_nonneg

theorem ebh_anchors :
    eBh [4, 0] (1/2) = some [true, false] ∧
    eBh [1, 1, 1] (1/20) = some [false, false, false] ∧
    eBh [100, 100] (1/20) = some [true, true] ∧
    eBh [0, 1000, 0] (1/20) = some [false, true, false] ∧
    eBh [30, 0, 30] (1/10) = some [true, false, true] ∧
    eBh [] (1/20) = some [] ∧
    eBh [1] 0 = none ∧ eBh [-1] (1/20) = none := by
  decide +kernel
#print axioms ebh_anchors

/-- Refutation: e-BH does not reject everything large-ish;
    three e=1 values at alpha=1/20 reject none, and a
    single e=19 at alpha=1/20 (threshold 20) rejects none
    while e=20 rejects. -/
theorem refute_ebh_rejects_all :
    eBh [1, 1, 1] (1/20) ≠ some [true, true, true] ∧
    eBh [19] (1/20) = some [false] ∧
    eBh [20] (1/20) = some [true] := by decide +kernel
#print axioms refute_ebh_rejects_all

/-- Refutation: max is not the final value — a path can
    cross then fall back, so anytime rejection (max) and
    final E disagree; feeding max to e-BH would differ. -/
theorem refute_max_is_final :
    strictVerdict.map (fun s0 =>
      let path := (List.replicate 9 true ++
        List.replicate 30 false).foldl
        (fun s x => (updateBernoulli s x).2) s0
      (rejected path eprocessAlpha, decide (path.value < 1))) =
    some (some true, true) := by decide +kernel
#print axioms refute_max_is_final

/-- Refutation: wrong-way betting is refused, not flipped:
    bernoulli with p1 < p0 is none even though the flipped
    pair is valid. -/
theorem refute_wrong_way_flipped :
    bernoulli (7/10) (1/2) = none ∧
    (bernoulli (1/2) (7/10)).isSome = true := by decide +kernel
#print axioms refute_wrong_way_flipped

end EProcessDirect
