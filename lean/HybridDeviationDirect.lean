/-
  HybridDeviationDirect — direct Lean model of
  `crates/engine-complexity/src/hybrid_deviation.rs`
  (Team4 next6, 2026-12-24; empirical-only -> direct upgrade,
  the last empirical-only segment).

  Step-for-step mirror of this file's own logic: frozen constants
  (41 features, 10 rules, lambda 1, B3 penalty 1/2, gain bar
  1/20), family index/name, the diagnostic gate `admit`
  (headline/locked-confirmation forbidden unconditionally,
  diagnostic needs opt-in), task/observation validation order,
  the frozen 41-feature layout (rule indicators, letter
  position, prompt salience, family x rule with the frozen-41
  zero block for invperm/accel/compose2, size x rule, position),
  hybrid softmax distribution, design/objective/gradient,
  deterministic FISTA fit with backtracking + gradient restart
  (5000 iterations, gradient-norm stop 1e-9), old-B3 equal
  credit, B3-fixed MAP-EM (100000 iterations, max-change stop
  1e-15), B3 distribution smoothing, log-loss floor, first-wins
  argmax, per-family fit+score, `evaluate` (no_data on empty
  trace/test, NaN statistics, diagnostic flags) and
  `evaluate_selective` (threshold gate, coverage, covered /
  fallback / full gains).

  Two layers, declared exactly:
  * Exact layer over `Rat`: gate, validation, features, B3
    counts/distribution, EM step normalization, argmax,
    selective/evaluate aggregation algebra. Theorems live here.
  * Executable layer over `Float` mirroring the Rust f64
    operation order (softmax max-shift, objective, FISTA,
    MAP-EM, reports) for the differential set against executed
    Rust. exp/log/sqrt are Float primitives, as in Rust;
    their values are not theorem-modelled.
  Declared boundaries: backtracking inner loop is fuel-capped
  at 300 doublings in the model (Rust doubles unboundedly;
  the differential set checks the cap is never the binding
  constraint on its cases, and a cap hit would surface as a
  weight diff); `mean_f64`/`softmax_from_log_weights` are
  engine-core helpers mirrored inline by their definitions;
  NaN is modelled by the `noData` flag plus Float NaN in the
  executable layer (never a measured zero).
  Model != executed Rust (correspondence is
  differential-tested, not extracted; executed Rust = Lean
  remains 0 segments). Diagnostic only: nothing here enters
  headline measurement, no sculpting leaf moves, no real-model
  claim.
-/

import Foundation

namespace HybridDeviationDirect

/-! ## Frozen constants -/

def nFeatures : Nat := 41
def nRules : Nat := 10
def lambdaRat : Rat := 1
def b3PenaltyRat : Rat := 1 / 2
def gainBarRat : Rat := 1 / 20

def ruleNames : List String :=
  ["ideal", "shortcut", "plus1", "minus1", "double", "undo",
   "first", "last", "input", "example_out"]

def featureNames : List String :=
  ["rule:ideal", "rule:shortcut", "rule:plus1", "rule:minus1",
   "rule:double", "rule:undo", "rule:first", "rule:last",
   "rule:input", "rule:example_out",
   "letterpos:0", "letterpos:1", "letterpos:2", "letterpos:3",
   "letterpos:4", "letterpos:5", "letterpos:6", "letterpos:7",
   "prompt:count", "prompt:last_pos", "prompt:first_pos",
   "prompt:is_last",
   "fam:perm:ideal", "fam:perm:shortcut", "fam:perm:example_out",
   "fam:perm:double",
   "fam:seq:ideal", "fam:seq:shortcut", "fam:seq:example_out",
   "fam:seq:double",
   "fam:coupled:ideal", "fam:coupled:shortcut",
   "fam:coupled:example_out", "fam:coupled:double",
   "size:ideal", "size:shortcut", "size:example_out",
   "pos:frac", "pos:first", "pos:last", "pos:even"]

/-! ## Families, purposes, errors, gate -/

inductive Family where
  | perm | seq | coupled | invPerm | accel | compose2
deriving DecidableEq, Repr

def Family.all : List Family :=
  [.perm, .seq, .coupled, .invPerm, .accel, .compose2]

def Family.index : Family → Nat
  | .perm => 0 | .seq => 1 | .coupled => 2
  | .invPerm => 3 | .accel => 4 | .compose2 => 5

def Family.name : Family → String
  | .perm => "perm" | .seq => "seq" | .coupled => "coupled"
  | .invPerm => "invperm" | .accel => "accel"
  | .compose2 => "compose2"

inductive Purpose where
  | diagnostic | headline | lockedConfirmation
deriving DecidableEq, Repr

inductive HybridError where
  | forbiddenPurpose | notOptedIn | badTask | badAnswer
  | insufficientTrace | badThreshold
deriving DecidableEq, Repr

/-- The diagnostic gate: headline and locked-confirmation are
rejected unconditionally; diagnostic requires opt-in. `true`
is the permit. -/
def admit (purpose : Purpose) (optIn : Bool) :
    Except HybridError Bool :=
  match purpose with
  | .headline => .error .forbiddenPurpose
  | .lockedConfirmation => .error .forbiddenPurpose
  | .diagnostic =>
      if optIn then .ok true else .error .notOptedIn

/-! ## Tasks and validation (Rust check order) -/

structure Task where
  family : Family
  alphabet : Nat
  ruleOutputs : List Nat
  prompt : List Char
  surface : List Char
deriving DecidableEq, Repr

structure Observation where
  task : Task
  answer : Nat
deriving DecidableEq, Repr

def Task.ideal (t : Task) : Nat := t.ruleOutputs.getD 0 0

/-- `HybridTask::validate`: alphabet/surface/rule-output guard
first, then prompt must contain a surface letter. -/
def validateTask (t : Task) : Except HybridError Unit :=
  if !(2 ≤ t.alphabet ∧ t.alphabet ≤ 8) ∨
      t.surface.length < t.alphabet ∨
      t.ruleOutputs.any (fun r => r ≥ t.alphabet) then
    .error .badTask
  else if !(t.prompt.any
      (fun ch => (t.surface.take t.alphabet).contains ch)) then
    .error .badTask
  else .ok ()

def validateObs (o : Observation) : Except HybridError Unit :=
  match validateTask o.task with
  | .error e => .error e
  | .ok () =>
      if o.answer ≥ o.task.alphabet then .error .badAnswer
      else .ok ()

def validateAll (trace test : List Observation) :
    Except HybridError Unit :=
  (trace ++ test).foldl (fun acc o =>
    match acc with
    | .error e => .error e
    | .ok () => validateObs o) (.ok ())

/-! ## Frozen 41 features (exact Rat layer) -/

def ind (b : Bool) : Rat := if b then 1 else 0

/-- Positions of `ch` in the prompt, char indices, in order. -/
def positionsOf (prompt : List Char) (ch : Char) : List Nat :=
  (prompt.zipIdx).filterMap
    (fun p => if p.1 == ch then some p.2 else none)

/-- Last prompt index holding any candidate surface letter. -/
def lastLetterPos (prompt letters : List Char) : Option Nat :=
  (prompt.zipIdx).foldl (fun acc p =>
    if letters.contains p.1 then some p.2 else acc) none

/-- `features`: exact rational form of the Rust f64 layout.
Rule block is padded/truncated to 10 exactly as the fixed
`[usize; 10]` array forces in Rust. -/
def features (t : Task) (c : Nat) :
    Except HybridError (List Rat) :=
  match validateTask t with
  | .error e => .error e
  | .ok () =>
    if c ≥ t.alphabet then .error .badAnswer
    else
      let a := t.alphabet
      let r := t.ruleOutputs
      let letters := t.surface.take a
      let ruleBlock :=
        (List.range 10).map (fun i => ind (c == r.getD i 999))
      let letterBlock :=
        (List.range 8).map (fun k => ind (c == k))
      let pos := positionsOf t.prompt (letters.getD c ' ')
      let plen : Rat := t.prompt.length
      let promptBlock : List Rat :=
        [ (pos.length : Rat) / (max plen 1) * 4,
          match pos.getLast? with
          | some p => (p : Rat) / plen | none => 0,
          match pos.head? with
          | some p => (p : Rat) / plen | none => 0,
          ind (pos.getLast? == lastLetterPos t.prompt letters) ]
      let famRules := [r.getD 0 999, r.getD 1 999,
                       r.getD 9 999, r.getD 4 999]
      let famBlock :=
        (List.range 3).flatMap (fun fam =>
          famRules.map (fun out =>
            ind (t.family.index == fam) * ind (c == out)))
      let size : Rat := (a : Rat) / 8
      let sizeBlock :=
        [r.getD 0 999, r.getD 1 999, r.getD 9 999].map
          (fun out => size * ind (c == out))
      let posBlock : List Rat :=
        [ (c : Rat) / ((a - 1 : Nat) : Rat),
          ind (c == 0), ind (c == a - 1), ind (c % 2 == 0) ]
      .ok (ruleBlock ++ letterBlock ++ promptBlock ++ famBlock ++
           sizeBlock ++ posBlock)

/-! ## B3 baselines (exact Rat layer) -/

def matchingRules (o : Observation) : List Nat :=
  (List.range 10).filter
    (fun r => o.task.ruleOutputs.getD r 999 == o.answer)

def addAt (xs : List Rat) (i : Nat) (v : Rat) : List Rat :=
  xs.zipIdx.map (fun p => if p.2 == i then p.1 + v else p.1)

def sumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRat xs

/-- Old B3 counts: add-1/2 smoothing, credit split 1/k among
coinciding rules, no credit when no rule matches. -/
def b3OldCounts (trace : List Observation) : List Rat :=
  trace.foldl (fun counts o =>
    let m := matchingRules o
    if m.isEmpty then counts
    else m.foldl (fun cs r =>
      addAt cs r (1 / (m.length : Rat))) counts)
    (List.replicate 10 (1 / 2))

def normalizeRat (xs : List Rat) : List Rat :=
  xs.map (fun x => x / sumRat xs)

/-- `b3_old_weights` (validation folded into the Except). -/
def b3OldWeights (trace : List Observation) :
    Except HybridError (List Rat × Nat) :=
  match validateAll trace [] with
  | .error e => .error e
  | .ok () => .ok (normalizeRat (b3OldCounts trace), trace.length)

/-- One MAP-EM step of `b3_fixed_weights`: numerator
`penalty + sum over matching rows of n*w_r/(n*s+1/2)`,
renormalized. -/
def emStep (penalty : Rat) (trace : List Observation)
    (w : List Rat) : List Rat :=
  let n : Rat := trace.length
  let numer := trace.foldl (fun numer o =>
    let s := sumRat ((matchingRules o).map
      (fun r => w.getD r 0))
    let denom := n * s + 1 / 2
    (matchingRules o).foldl (fun nm r =>
      addAt nm r (n * w.getD r 0 / denom)) numer)
    (List.replicate 10 penalty)
  normalizeRat numer

/-- `b3_dist`: mass `1/2 + n * sum_{r: rule_r = c} w_r`,
normalized by `n + (1/2)*A`, built by the same fold the Rust
loop performs. -/
def b3Dist (weights : List Rat) (n : Nat) (t : Task) :
    Except HybridError (List Rat) :=
  match validateTask t with
  | .error e => .error e
  | .ok () =>
    let d := (List.range 10).foldl (fun d r =>
      addAt d (t.ruleOutputs.getD r 999)
        ((n : Rat) * weights.getD r 0))
      (List.replicate t.alphabet (1 / 2))
    let norm : Rat := (n : Rat) + (1 / 2) * t.alphabet
    .ok (d.map (fun v => v / norm))

/-! ## Argmax, log-loss floor, aggregation algebra -/

/-- First-wins argmax over Rat (empty gives 0), mirroring
`argmax_first`: strictly-greater replaces the incumbent. -/
def argmaxFirstRat (xs : List Rat) : Nat :=
  (xs.zipIdx).foldl (fun best p =>
    if p.1 > xs.getD best 0 then p.2 else best) 0

/-- Selective aggregation over row gains (exact algebra of
`evaluate_selective`): covered gain, fallback gain with
abstained rows contributing exactly 0, full gain. -/
structure RowGain where
  gain : Rat
  maxprob : Rat
deriving DecidableEq, Repr

def coveredRows (rows : List RowGain) (threshold : Rat) :
    List RowGain :=
  rows.filter (fun r => r.maxprob ≥ threshold)

def meanRat (xs : List Rat) : Rat := sumRat xs / xs.length

def coveredGain (rows : List RowGain) (threshold : Rat) : Rat :=
  meanRat ((coveredRows rows threshold).map (·.gain))

def fallbackGain (rows : List RowGain) (threshold : Rat) : Rat :=
  sumRat (rows.map (fun r =>
    if r.maxprob ≥ threshold then r.gain else 0)) / rows.length

def fullGain (rows : List RowGain) : Rat :=
  meanRat (rows.map (·.gain))

/-- Threshold gate of `evaluate_selective` (NaN has no Rat
form; the Float layer rejects it by the same range test). -/
def thresholdOk (threshold : Rat) : Bool :=
  0 ≤ threshold ∧ threshold ≤ 1

/-- no_data decision shared by both evaluators. -/
def noData (nTrace nTest : Nat) : Bool :=
  nTrace == 0 || nTest == 0

/-! ## Executable Float layer (Rust f64 operation order) -/

def ratToFloat (q : Rat) : Float :=
  Float.ofInt q.num / Float.ofNat q.den

def featuresF (t : Task) (c : Nat) :
    Except HybridError (List Float) :=
  (features t c).map (fun fs => fs.map ratToFloat)

def dotF (xs ys : List Float) : Float :=
  (xs.zip ys).foldl (fun acc p => acc + p.1 * p.2) 0.0

/-- engine-core `softmax_from_log_weights`, inline by its
definition: max-shift, exp, normalize. -/
def softmaxF (scores : List Float) : List Float :=
  let m := scores.foldl (fun acc x => max acc x) (-1.0 / 0.0)
  let raw := scores.map (fun l => Float.exp (l - m))
  let s := raw.foldl (· + ·) 0.0
  raw.map (fun r => r / s)

def hybridDistF (w : List Float) (t : Task) :
    Except HybridError (List Float) :=
  (List.range t.alphabet).foldl (fun acc c =>
    match acc, featuresF t c with
    | .ok scores, .ok phi => .ok (scores ++ [dotF phi w])
    | .error e, _ => .error e
    | _, .error e => .error e)
    (.ok [] : Except HybridError (List Float))
  |>.map softmaxF

/-- Design rows: per observation, per candidate feature row. -/
def designF (trace : List Observation) :
    Except HybridError (List (List (List Float)) × List Nat) :=
  trace.foldl (fun acc o =>
    match acc with
    | .error e => .error e
    | .ok (rows, answers) =>
      match validateObs o with
      | .error e => .error e
      | .ok () =>
        match (List.range o.task.alphabet).foldl (fun acc2 c =>
            match acc2, featuresF o.task c with
            | .ok rs, .ok phi => .ok (rs ++ [phi])
            | .error e, _ => .error e
            | _, .error e => .error e)
            (.ok [] : Except HybridError (List (List Float))) with
        | .error e => .error e
        | .ok rs => .ok (rows ++ [rs], answers ++ [o.answer]))
    (.ok ([], []) :
      Except HybridError (List (List (List Float)) × List Nat))

/-- `objective`: ridge loss `lambda*||w||^2 - sum log p(ans)`
(floored at 1e-300) and its gradient, Rust accumulation
order. -/
def objectiveF (rows : List (List (List Float)))
    (answers : List Nat) (w : List Float) :
    Float × List Float :=
  let loss0 := 1.0 * (w.map (fun x => x * x)).foldl (· + ·) 0.0
  let grad0 := w.map (fun x => 2.0 * 1.0 * x)
  (rows.zip answers).foldl (fun acc ra =>
    let (loss, grad) := acc
    let scores := ra.1.map (fun phi => dotF phi w)
    let p := softmaxF scores
    let loss' := loss - Float.log (max (p.getD ra.2 0.0) 1e-300)
    let grad' := (ra.1.zipIdx).foldl (fun g cp =>
      let coeff := p.getD cp.2 0.0 -
        (if cp.2 == ra.2 then 1.0 else 0.0)
      if coeff == 0.0 then g
      else (g.zip cp.1).map (fun gx => gx.1 + coeff * gx.2)) grad
    (loss', grad')) (loss0, grad0)

/-- Backtracking inner loop, fuel-capped doublings (declared
in the header; Rust is unbounded). Returns candidate and the
possibly-doubled Lipschitz estimate, which persists. -/
def backtrackF (rows : List (List (List Float)))
    (answers : List Nat) (y gy : List Float) (fy : Float) :
    Nat → Float → List Float × Float
  | 0, lip =>
      ((y.zip gy).map (fun p => p.1 - p.2 / lip), lip)
  | fuel + 1, lip =>
      let cand := (y.zip gy).map (fun p => p.1 - p.2 / lip)
      let fc := (objectiveF rows answers cand).1
      let model := ((cand.zip y).zip gy).foldl (fun acc p =>
        let step := p.1.1 - p.1.2
        acc + p.2 * step + 0.5 * lip * step * step) fy
      if fc ≤ model + 1e-12 then (cand, lip)
      else backtrackF rows answers y gy fy fuel (lip * 2.0)

/-- FISTA loop: gradient-norm stop, backtracking, gradient
restart, momentum `t' = (1+sqrt(1+4t^2))/2`. -/
def fistaF (rows : List (List (List Float)))
    (answers : List Nat) :
    Nat → List Float → List Float → Float → Float →
    List Float
  | 0, x, _, _, _ => x
  | fuel + 1, x, y, t, lip =>
      let (fy, gy) := objectiveF rows answers y
      let gnorm := Float.sqrt
        ((gy.map (fun g => g * g)).foldl (· + ·) 0.0)
      if gnorm < 1e-9 then y
      else
        let (xNew, lip') := backtrackF rows answers y gy fy 300 lip
        let restart := (((y.zip xNew).zip x).map
          (fun p => (p.1.1 - p.1.2) * (p.1.2 - p.2))).foldl
          (· + ·) 0.0 > 0.0
        if restart then
          fistaF rows answers fuel xNew xNew 1.0 lip'
        else
          let tNew := 0.5 * (1.0 + Float.sqrt (1.0 + 4.0 * t * t))
          let mom := (t - 1.0) / tNew
          let yNew := ((xNew.zip x)).map
            (fun p => p.1 + mom * (p.1 - p.2))
          fistaF rows answers fuel xNew yNew tNew lip'

/-- `fit_hybrid`. -/
def fitHybridF (trace : List Observation) :
    Except HybridError (List Float) :=
  if trace.isEmpty then .error .insufficientTrace
  else match designF trace with
    | .error e => .error e
    | .ok (rows, answers) =>
        let zero := List.replicate 41 0.0
        .ok (fistaF rows answers 5000 zero zero 1.0 1.0)

/-- `b3_old_weights` in Float (from the exact counts). -/
def b3OldWeightsF (trace : List Observation) :
    Except HybridError (List Float × Nat) :=
  (b3OldWeights trace).map
    (fun p => (p.1.map ratToFloat, p.2))

/-- MAP-EM loop of `b3_fixed_weights`, Float order. -/
def emLoopF (trace : List Observation) (penalty : Float) :
    Nat → List Float → List Float
  | 0, w => w
  | fuel + 1, w =>
      let n : Float := Float.ofNat trace.length
      let numer := trace.foldl (fun numer o =>
        let m := matchingRules o
        let s := (m.map (fun r => w.getD r 0.0)).foldl (· + ·) 0.0
        let denom := n * s + 0.5
        m.foldl (fun nm r =>
          nm.zipIdx.map (fun p =>
            if p.2 == r then p.1 + n * w.getD r 0.0 / denom
            else p.1)) numer)
        (List.replicate 10 penalty)
      let total := numer.foldl (· + ·) 0.0
      let wNew := numer.map (fun v => v / total)
      let maxChange := ((wNew.zip w).map
        (fun p => Float.abs (p.1 - p.2))).foldl max 0.0
      if maxChange < 1e-15 then wNew
      else emLoopF trace penalty fuel wNew

/-- `b3_fixed_weights`. -/
def b3FixedWeightsF (trace : List Observation)
    (penalty : Float) :
    Except HybridError (List Float × Nat) :=
  if trace.isEmpty then .error .insufficientTrace
  else match validateAll trace [] with
    | .error e => .error e
    | .ok () =>
      match b3OldWeightsF trace with
      | .error e => .error e
      | .ok (w0, _) =>
          .ok (emLoopF trace penalty 100000 w0, trace.length)

/-- `b3_dist` in Float. -/
def b3DistF (weights : List Float) (n : Nat) (t : Task) :
    Except HybridError (List Float) :=
  match validateTask t with
  | .error e => .error e
  | .ok () =>
    let d := (List.range 10).foldl (fun d r =>
      d.zipIdx.map (fun p =>
        if p.2 == t.ruleOutputs.getD r 999
        then p.1 + Float.ofNat n * weights.getD r 0.0
        else p.1)) (List.replicate t.alphabet 0.5)
    let norm := Float.ofNat n + 0.5 * Float.ofNat t.alphabet
    .ok (d.map (fun v => v / norm))

def logLossF (dist : List Float) (answer : Nat) : Float :=
  -Float.log (max (dist.getD answer 0.0) 1e-300)

def argmaxFirstF (values : List Float) : Nat :=
  (values.zipIdx).foldl (fun best p =>
    if p.1 > values.getD best 0.0 then p.2 else best) 0

structure RowLossF where
  hybrid : Float
  b3fixed : Float
  b3old : Float
  hybridMaxprob : Float
  hybridExact : Bool
  b3fixedExact : Bool
  answerIsIdeal : Bool
deriving Repr

structure FittedF where
  weights : List Float
  fixedWeights : List (List Float)
  rows : List RowLossF
deriving Repr

/-- `fit_and_score`: hybrid on all trace rows, B3 baselines
per family; a test family with no trace rows is
insufficientTrace. -/
def fitAndScoreF (trace test : List Observation) :
    Except HybridError FittedF :=
  match fitHybridF trace with
  | .error e => .error e
  | .ok w =>
    let famStep := Family.all.foldl (fun acc fam =>
      match acc with
      | .error e => .error e
      | .ok (fixed, old) =>
        let rows := trace.filter (fun o => o.task.family == fam)
        if rows.isEmpty then
          if test.any (fun o => o.task.family == fam)
          then .error .insufficientTrace
          else .ok (fixed ++ [(List.replicate 10 0.1, 0)],
                    old ++ [(List.replicate 10 0.1, 0)])
        else
          match b3FixedWeightsF rows 0.5, b3OldWeightsF rows with
          | .ok f, .ok o => .ok (fixed ++ [f], old ++ [o])
          | .error e, _ => .error e
          | _, .error e => .error e)
      (.ok ([], []) :
        Except HybridError
          (List (List Float × Nat) × List (List Float × Nat)))
    match famStep with
    | .error e => .error e
    | .ok (fixed, old) =>
      match test.foldl (fun acc o =>
          match acc with
          | .error e => .error e
          | .ok rows =>
            let fi := o.task.family.index
            match hybridDistF w o.task,
                  b3DistF (fixed.getD fi ([], 0)).1
                    (fixed.getD fi ([], 0)).2 o.task,
                  b3DistF (old.getD fi ([], 0)).1
                    (old.getD fi ([], 0)).2 o.task with
            | .ok hd, .ok fd, .ok od =>
                .ok (rows ++ [{
                  hybrid := logLossF hd o.answer,
                  b3fixed := logLossF fd o.answer,
                  b3old := logLossF od o.answer,
                  hybridMaxprob :=
                    hd.foldl (fun a x => max a x) 0.0,
                  hybridExact :=
                    argmaxFirstF hd == o.answer,
                  b3fixedExact :=
                    argmaxFirstF fd == o.answer,
                  answerIsIdeal := o.answer == o.task.ideal }])
            | .error e, _, _ => .error e
            | _, .error e, _ => .error e
            | _, _, .error e => .error e)
          (.ok [] : Except HybridError (List RowLossF)) with
      | .error e => .error e
      | .ok rows =>
          .ok { weights := w,
                fixedWeights := fixed.map (·.1), rows := rows }

structure ReportF where
  diagnosticOnly : Bool
  headlineRulerChanged : Bool
  nTrace : Nat
  nTest : Nat
  noData : Bool
  hybridLoss : Float
  b3fixedLoss : Float
  b3oldLoss : Float
  gainVsFixed : Float
  gainVsOld : Float
  hybridExact : Nat
  b3fixedExact : Nat
  answerIsIdeal : Nat
  weights : List Float
  fixedWeights : List (List Float)
deriving Repr

def meanF (xs : List Float) : Float :=
  xs.foldl (· + ·) 0.0 / Float.ofNat xs.length

/-- `evaluate` (permit already obtained from `admit`). -/
def evaluateF (trace test : List Observation) :
    Except HybridError ReportF :=
  match validateAll trace test with
  | .error e => .error e
  | .ok () =>
    if trace.isEmpty || test.isEmpty then
      .ok { diagnosticOnly := true,
            headlineRulerChanged := false,
            nTrace := trace.length, nTest := test.length,
            noData := true,
            hybridLoss := 0.0 / 0.0, b3fixedLoss := 0.0 / 0.0,
            b3oldLoss := 0.0 / 0.0, gainVsFixed := 0.0 / 0.0,
            gainVsOld := 0.0 / 0.0,
            hybridExact := 0, b3fixedExact := 0,
            answerIsIdeal := 0,
            weights := List.replicate 41 0.0,
            fixedWeights :=
              List.replicate 6 (List.replicate 10 0.1) }
    else match fitAndScoreF trace test with
      | .error e => .error e
      | .ok fitted =>
        let hl := meanF (fitted.rows.map (·.hybrid))
        let fl := meanF (fitted.rows.map (·.b3fixed))
        let ol := meanF (fitted.rows.map (·.b3old))
        .ok { diagnosticOnly := true,
              headlineRulerChanged := false,
              nTrace := trace.length, nTest := test.length,
              noData := false,
              hybridLoss := hl, b3fixedLoss := fl,
              b3oldLoss := ol,
              gainVsFixed := fl - hl, gainVsOld := ol - hl,
              hybridExact :=
                (fitted.rows.filter (·.hybridExact)).length,
              b3fixedExact :=
                (fitted.rows.filter (·.b3fixedExact)).length,
              answerIsIdeal :=
                (fitted.rows.filter (·.answerIsIdeal)).length,
              weights := fitted.weights,
              fixedWeights := fitted.fixedWeights }

structure SelectiveF where
  diagnosticOnly : Bool
  headlineRulerChanged : Bool
  nTrace : Nat
  nTest : Nat
  threshold : Float
  nCovered : Nat
  coverage : Float
  noData : Bool
  coveredGain : Float
  fallbackGain : Float
  fullGain : Float
deriving Repr

/-- `evaluate_selective`. -/
def evaluateSelectiveF (trace test : List Observation)
    (threshold : Float) : Except HybridError SelectiveF :=
  if !(0.0 ≤ threshold ∧ threshold ≤ 1.0) then
    .error .badThreshold
  else match validateAll trace test with
    | .error e => .error e
    | .ok () =>
      let base : SelectiveF :=
        { diagnosticOnly := true,
          headlineRulerChanged := false,
          nTrace := trace.length, nTest := test.length,
          threshold := threshold, nCovered := 0,
          coverage := if test.isEmpty then 0.0 / 0.0 else 0.0,
          noData := true, coveredGain := 0.0 / 0.0,
          fallbackGain := 0.0 / 0.0, fullGain := 0.0 / 0.0 }
      if trace.isEmpty || test.isEmpty then .ok base
      else match fitAndScoreF trace test with
        | .error e => .error e
        | .ok fitted =>
          let n : Float := Float.ofNat fitted.rows.length
          let covered := fitted.rows.filter
            (fun r => r.hybridMaxprob ≥ threshold)
          let full := (fitted.rows.map
            (fun r => r.b3fixed - r.hybrid)).foldl (· + ·) 0.0 / n
          if covered.isEmpty then
            .ok { base with fullGain := full }
          else
            let cg := (covered.map
              (fun r => r.b3fixed - r.hybrid)).foldl
              (· + ·) 0.0 / Float.ofNat covered.length
            let fb := (fitted.rows.map (fun r =>
              if r.hybridMaxprob ≥ threshold
              then r.b3fixed - r.hybrid else 0.0)).foldl
              (· + ·) 0.0 / n
            .ok { base with
                  nCovered := covered.length,
                  coverage := Float.ofNat covered.length / n,
                  noData := false, coveredGain := cg,
                  fallbackGain := fb, fullGain := full }

/-! ## Theorems -/

theorem constants_frozen :
    nFeatures = 41 ∧ nRules = 10 ∧ lambdaRat = 1 ∧
    b3PenaltyRat = 1 / 2 ∧ gainBarRat = 1 / 20 ∧
    ruleNames.length = 10 ∧ featureNames.length = 41 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
#print axioms constants_frozen

theorem family_index_name :
    Family.all.map Family.index = [0, 1, 2, 3, 4, 5] ∧
    Family.all.map Family.name =
      ["perm", "seq", "coupled", "invperm", "accel",
       "compose2"] := by
  decide
#print axioms family_index_name

/-- The gate, all six cells: only diagnostic+opt-in passes. -/
theorem admit_table :
    admit .headline true = .error .forbiddenPurpose ∧
    admit .headline false = .error .forbiddenPurpose ∧
    admit .lockedConfirmation true =
      .error .forbiddenPurpose ∧
    admit .lockedConfirmation false =
      .error .forbiddenPurpose ∧
    admit .diagnostic false = .error .notOptedIn ∧
    admit .diagnostic true = .ok true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
#print axioms admit_table

/-- Refutation: opt-in does not override the headline ban. -/
theorem refute_optin_overrides_headline :
    admit .headline true ≠ .ok true := by intro h; cases h
#print axioms refute_optin_overrides_headline

/-- Refutation: diagnostic without opt-in is not admitted
(the gate is not a formality). -/
theorem refute_diagnostic_no_optin_admitted :
    admit .diagnostic false ≠ .ok true := by intro h; cases h
#print axioms refute_diagnostic_no_optin_admitted

/-- Validation order: a bad alphabet is badTask even when the
answer is also out of range (task checked before answer). -/
theorem validate_task_before_answer :
    validateObs ⟨⟨.perm, 9, List.replicate 10 0,
        ['u'], "uvwxyzjk".toList⟩, 99⟩ =
      .error .badTask := rfl
#print axioms validate_task_before_answer

/-- A prompt with no surface letter is badTask even when every
other guard passes. -/
theorem validate_prompt_needs_surface_letter :
    validateTask ⟨.perm, 4, List.replicate 10 0,
      "qqq ->".toList, "uvwxyzjk".toList⟩ =
      .error .badTask := rfl
#print axioms validate_prompt_needs_surface_letter

/-- Feature vector length is 41 whenever it is produced. -/
theorem features_length (t : Task) (c : Nat) (fs : List Rat)
    (h : features t c = .ok fs) : fs.length = 41 := by
  unfold features at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with h
      rw [← h]
      simp only [List.length_append, List.length_map,
        List.length_range, List.length_flatMap,
        List.length_cons, List.length_nil]
      decide
#print axioms features_length



/-- Candidate outside the alphabet is badAnswer, not badTask. -/
theorem features_bad_candidate :
    features ⟨.perm, 4, List.replicate 10 0,
      "u v".toList, "uvwxyzjk".toList⟩ 4 =
      .error .badAnswer := rfl
#print axioms features_bad_candidate



/-- Normalization sums to 1 whenever the total is nonzero. -/
theorem rat_add_div (a b c : Rat) :
    (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

#print axioms rat_add_div

theorem sumRat_map_div (xs : List Rat) (s : Rat) :
    sumRat (xs.map (fun x => x / s)) = sumRat xs / s := by
  induction xs with
  | nil => grind [sumRat]
  | cons x xs ih =>
      simp only [List.map_cons, sumRat]
      rw [ih, rat_add_div]

#print axioms sumRat_map_div

theorem sumRat_normalize (xs : List Rat)
    (h : sumRat xs ≠ 0) : sumRat (normalizeRat xs) = 1 := by
  unfold normalizeRat
  rw [sumRat_map_div]
  grind
#print axioms sumRat_normalize

/-- EM step weights sum to 1 whenever the numerator total is
nonzero (the renormalization in `b3_fixed_weights`). -/
theorem emStep_sum (penalty : Rat) (trace : List Observation)
    (w : List Rat)
    (h : sumRat (trace.foldl (fun numer o =>
      let s := sumRat ((matchingRules o).map
        (fun r => w.getD r 0))
      let denom := (trace.length : Rat) * s + 1 / 2
      (matchingRules o).foldl (fun nm r =>
        addAt nm r ((trace.length : Rat) * w.getD r 0 / denom))
        numer) (List.replicate 10 penalty)) ≠ 0) :
    sumRat (emStep penalty trace w) = 1 :=
  sumRat_normalize _ h
#print axioms emStep_sum

theorem addAt_length (xs : List Rat) (i : Nat) (v : Rat) :
    (addAt xs i v).length = xs.length := by
  simp [addAt]
#print axioms addAt_length

theorem foldl_addAt_length (rs : List Nat)
    (g : List Rat → Nat → List Rat)
    (hg : ∀ xs r, (g xs r).length = xs.length)
    (xs : List Rat) :
    (rs.foldl g xs).length = xs.length := by
  induction rs generalizing xs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.foldl_cons]
      rw [ih, hg]
#print axioms foldl_addAt_length


/-- First-wins argmax: ties keep the earlier index. -/
theorem argmax_first_ties :
    argmaxFirstRat [1, 1, 0] = 0 ∧
    argmaxFirstRat [0, 2, 2] = 1 ∧
    argmaxFirstRat [] = 0 := by
  decide
#print axioms argmax_first_ties

/-- Refutation: argmax is not last-wins (the core helper
`argmax_f64` is last-wins; this file's is first-wins). -/
theorem refute_argmax_last_wins :
    argmaxFirstRat [1, 1] ≠ 1 := by decide
#print axioms refute_argmax_last_wins

/-- Threshold gate boundaries. -/
theorem threshold_gate :
    thresholdOk 0 = true ∧ thresholdOk 1 = true ∧
    thresholdOk (1 / 2) = true ∧
    thresholdOk (3 / 2) = false ∧
    thresholdOk (-1 / 2) = false := by
  grind [thresholdOk]
#print axioms threshold_gate

/-- Refutation: an out-of-range threshold is rejected, not
clamped to 1. -/
theorem refute_threshold_clamped :
    thresholdOk (3 / 2) ≠ true := by grind [thresholdOk]
#print axioms refute_threshold_clamped

/-- no_data decision: empty trace or empty test. -/
theorem noData_table :
    noData 0 0 = true ∧ noData 0 5 = true ∧
    noData 5 0 = true ∧ noData 5 5 = false := by
  decide
#print axioms noData_table

/-- Refutation: empty test with nonempty trace is no_data,
never a measured zero gain. -/
theorem refute_empty_test_is_zero_gain :
    noData 5 0 ≠ false := by decide
#print axioms refute_empty_test_is_zero_gain

/-- Fallback gain numerator is exactly the covered gain sum:
abstained rows contribute exactly 0 (no cherry-picking). -/
theorem fallback_sum_eq_covered_sum
    (rows : List RowGain) (threshold : Rat) :
    sumRat (rows.map (fun r =>
      if r.maxprob ≥ threshold then r.gain else 0)) =
    sumRat ((coveredRows rows threshold).map (·.gain)) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
      by_cases h : r.maxprob ≥ threshold <;>
        simp [coveredRows, sumRat, h, ih, Rat.zero_add]
#print axioms fallback_sum_eq_covered_sum

/-- Covered gain at threshold 0 covers every row whose
maxprob is nonnegative; in particular for probabilities in
[0,1] it equals the full gain. Stated for the exact
algebra: threshold 0 with all maxprob ≥ 0. -/
theorem coveredGain_zero_threshold (rows : List RowGain)
    (h : ∀ r ∈ rows, r.maxprob ≥ 0) :
    coveredGain rows 0 = fullGain rows := by
  unfold coveredGain fullGain coveredRows meanRat
  have : rows.filter (fun r => r.maxprob ≥ 0) = rows := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (h r hr)
  rw [this]
#print axioms coveredGain_zero_threshold

/-- Refutation: covered gain can differ from full gain
(abstention actually selects rows). -/
theorem refute_covered_eq_full_always :
    coveredGain [⟨1, 1⟩, ⟨0, 0⟩] 1 ≠
    fullGain [⟨1, 1⟩, ⟨0, 0⟩] := by
  have hcov : coveredRows [⟨1, 1⟩, ⟨0, 0⟩] 1 = [⟨1, 1⟩] := rfl
  unfold coveredGain fullGain meanRat
  rw [hcov]
  simp only [List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, sumRat]
  grind
#print axioms refute_covered_eq_full_always

/-- Gain bar is the sealed 1/20 nats, below the measured
pooled gain scale; stated as the exact constant identity
used by callers. -/
theorem gain_bar_sealed : gainBarRat = 1 / 20 := rfl
#print axioms gain_bar_sealed

/-- Sealed-layout indicator entries (Rust test example:
seq, A=4, ideal=2, candidate 2): rule:ideal on, shortcut
off, letterpos:2 on, prompt:is_last off, fam:seq:ideal on,
fam:perm:ideal off, pos:even on. -/
theorem features_sealed_indicators :
    match features ⟨.seq, 4, [2, 3, 3, 1, 0, 1, 0, 3, 3, 0],
        "u v w x y z j k -> u".toList,
        "uvwxyzjk".toList⟩ 2 with
    | .ok fs =>
        fs.getD 0 9 = 1 ∧ fs.getD 1 9 = 0 ∧
        fs.getD 12 9 = 1 ∧ fs.getD 21 9 = 0 ∧
        fs.getD 26 9 = 1 ∧ fs.getD 22 9 = 0 ∧
        fs.getD 40 9 = 1
    | .error _ => False := by
  dsimp [features, validateTask, ind, positionsOf,
    lastLetterPos]
  exact ⟨rfl, rfl, rfl, rfl,
    by show (1 : Rat) * 1 = 1; grind,
    by show (0 : Rat) * 1 = 0; grind, rfl⟩
#print axioms features_sealed_indicators

/-- Refutation: the family-interaction block is NOT live for
the broader families — invperm leaves fam entries 0 even for
the ideal candidate (frozen-41 transfer design). -/
theorem refute_fam_block_live_for_invperm :
    match features ⟨.invPerm, 4, [2, 3, 3, 1, 0, 1, 0, 3, 3, 0],
        "u v w x y z j k -> u".toList,
        "uvwxyzjk".toList⟩ 2 with
    | .ok fs =>
        fs.getD 22 9 = 0 ∧ fs.getD 26 9 = 0 ∧
        fs.getD 30 9 = 0 ∧ fs.getD 33 9 = 0
    | .error _ => False := by
  dsimp [features, validateTask, ind, positionsOf,
    lastLetterPos]
  exact ⟨by show (0 : Rat) * 1 = 0; grind,
    by show (0 : Rat) * 1 = 0; grind,
    by show (0 : Rat) * 1 = 0; grind,
    by show (0 : Rat) * 0 = 0; grind⟩
#print axioms refute_fam_block_live_for_invperm

/-- Refutation: old B3 on empty trace does not error (add-1/2
smoothing gives uniform weights); only B3-fixed rejects
empty trace as insufficient. -/
theorem refute_b3old_empty_errors :
    b3OldWeights [] ≠ .error .insufficientTrace := by
  intro h
  unfold b3OldWeights validateAll at h
  cases h
#print axioms refute_b3old_empty_errors

end HybridDeviationDirect
