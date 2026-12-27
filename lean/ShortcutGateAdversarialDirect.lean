/- Direct Lean model of crates/engine-complexity/tests/
   shortcut_gate_adversarial.rs (394 lines, sha256 739248bb...),
   next25 team2-binding. Segment logic mirrored in source order;
   callees are the declared stub oracle (same construction spec as
   stub-complexity), mode-selected targeted deviations 0..65.
   Panic messages modelled exact; exit 101 on panic. -/
namespace SG

structure Drawing where
  width : Nat
  height : Nat
  fill : Option String
deriving Repr, BEq, Inhabited

structure Rule where
  kind : String
  params : List (String × String)
deriving Repr, Inhabited

structure Task where
  taskId : String
  seed : Nat
  width : Nat
  height : Nat
  shapeKind : String
  symbolMode : String
  allowedSymbols : List String
  allowedColors : List String
  rules : List Rule
  ideal : Drawing
  description : String
  prompt : String
  unique : Bool
  uniquenessMethod : String
  uniquenessDetail : String
  positionRuleFraction : Float
  globalOnlyUnique : Bool
deriving Inhabited

structure Score where
  name : String
  solvesExact : Bool
  verdict : Float
  rulesSatisfied : Nat
  rulesTotal : Nat
  contentScore : Float

structure TaskGate where
  taskId : String
  admitted : Bool
  violations : List String
  uniquenessBrokenBy : List String
  bestBaseline : String
  bestScore : Float
  scores : List Score

structure BaselineAgg where
  name : String
  solves : Nat
  meanContent : Float
  maxContent : Float

structure BatchGate where
  nTasks : Nat
  nScored : Nat
  noData : Bool
  claimed : Nat
  admitted : Nat
  rejected : Nat
  violations : List (String × String)
  uniquenessBroken : List (String × String)
  perBaseline : List BaselineAgg
  meanBest : Float
  taskGates : List TaskGate

structure Stats where
  requested : Nat
  produced : Nat
deriving Repr

structure Batch where
  tasks : List Task
  requested : Nat
  stats : Stats

structure Options where
  seed : Nat
  count : Nat
  families : List String
  sizes : List Nat
  contents : List String
  rejectCheap : Bool

inductive Transform where
  | mirrorH | mirrorV | rotate180 | transpose | rotate90
deriving BEq, Repr

def transformName : Transform → String
  | .mirrorH => "mirror_h"
  | .mirrorV => "mirror_v"
  | .rotate180 => "rotate180"
  | .transpose => "transpose"
  | .rotate90 => "rotate90"

structure VariantOptions where
  relabel : Bool
  transforms : List Transform

def defaultVariantOptions : VariantOptions :=
  ⟨true, [.mirrorH, .transpose, .rotate90]⟩

structure Outcome where
  taskId : String
  variant : String
  applicable : Bool
  invalidReason : Option String
  idealAll : Bool
  proveStatus : String
  reproven : Bool
  cheapSolves : List String
  bestContent : Float
  originalBest : Float
  contentDelta : Float
  noData : Bool

structure Agg where
  variant : String
  attempted : Nat
  applicable : Nat
  inapplicable : Nat
  invalidReasons : List (String × Nat)
  idealAll : Nat
  reproven : Nat
  cheapSolve : Nat
  newCheapSolve : Nat

structure VariantReport where
  aggregates : List Agg
  outcomes : List Outcome

def baselineNames : List String :=
  ["all_empty", "all_filled_first", "greedy", "template",
   "position_only", "position_plus_fill_first", "exclusion_fill_first",
   "count_majority_fill", "checkerboard_phase0", "checkerboard_phase1",
   "position_symmetry_copy", "position_tiling_copy",
   "position_closure_copy"]

/-- Applicable count per variant name under oracle mode. -/
def applicableCount (mode n : Nat) (name : String) : Nat :=
  let base := if name == "relabel" || name == "mirror_h" then n else n - 5
  if mode == 56 then min base 10
  else if mode == 27 && name == "relabel" then n - 1
  else base

def variantNames (options : VariantOptions) : List String :=
  (if options.relabel then ["relabel"] else []) ++
    options.transforms.map transformName

/-- Generated-task content numerator over 16 for baseline index i. -/
def contentNum (i : Nat) : Nat := (i % 8) + 4

/- ---------- formatting (Rust Debug/Display for oracle values) ---------- -/

def fmtBool (b : Bool) : String := if b then "true" else "false"
def fmtStrDebug (s : String) : String := "\"" ++ s ++ "\""
def fmtStrListDebug (l : List String) : String :=
  "[" ++ String.intercalate ", " (l.map fmtStrDebug) ++ "]"
def fmtNatListDebug (l : List Nat) : String :=
  "[" ++ String.intercalate ", " (l.map toString) ++ "]"
def fmtViolations (l : List (String × String)) : String :=
  "[" ++ String.intercalate ", "
    (l.map fun p => "(" ++ fmtStrDebug p.1 ++ ", " ++ fmtStrDebug p.2 ++ ")") ++ "]"
def fmtStats (s : Stats) : String :=
  "GenerationStats { requested: " ++ toString s.requested ++
    ", produced: " ++ toString s.produced ++ " }"
def fmtOptStr (o : Option String) : String :=
  match o with
  | none => "None"
  | some s => "Some(" ++ fmtStrDebug s ++ ")"

/-- Exact decimal for k/32 (debug adds `.0` for integers). -/
def fmtDyadic (k : Int) (debug : Bool) : String :=
  let sign := if k < 0 then "-" else ""
  let a := k.natAbs
  let intPart := a / 32
  let rem := a % 32
  if rem == 0 then
    sign ++ toString intPart ++ (if debug then ".0" else "")
  else
    let frac5 := rem * 3125
    let padded := (String.mk (List.replicate (5 - (toString frac5).length) '0')) ++ toString frac5
    let trimmed := padded.toList.reverse.dropWhile (· == '0') |>.reverse
    sign ++ toString intPart ++ "." ++ String.mk trimmed

/-- Rust f64 formatting for dyadic oracle values (multiples of 1/32,
    NaN, inf). Unmodelled values render a marker that will diff. -/
def fmtFloat (debug : Bool) (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then (if x > 0 then "inf" else "-inf")
  else
    let ks := (List.range 257).map fun i => Int.ofNat i - 128
    match ks.find? fun k => x == (Float.ofInt k) / 32 with
    | some k => fmtDyadic k debug
    | none => "<unmodelled-float>"

def fmtFloatDebug (x : Float) : String := fmtFloat true x
def fmtFloatDisplay (x : Float) : String := fmtFloat false x
def fmtOptFloat (o : Option Float) : String :=
  match o with
  | none => "None"
  | some x => "Some(" ++ fmtFloatDebug x ++ ")"

def fmtScore (s : Score) : String :=
  "BaselineScore { name: " ++ fmtStrDebug s.name ++
    ", solves_exact: " ++ fmtBool s.solvesExact ++
    ", verdict: " ++ fmtFloatDebug s.verdict ++
    ", rules_satisfied: " ++ toString s.rulesSatisfied ++
    ", rules_total: " ++ toString s.rulesTotal ++
    ", content_score: " ++ fmtFloatDebug s.contentScore ++ " }"

def fmtGate (g : TaskGate) : String :=
  "TaskGate { task_id: " ++ fmtStrDebug g.taskId ++
    ", admitted: " ++ fmtBool g.admitted ++
    ", violations: " ++ fmtStrListDebug g.violations ++
    ", uniqueness_broken_by: " ++ fmtStrListDebug g.uniquenessBrokenBy ++
    ", best_content_baseline: " ++ fmtStrDebug g.bestBaseline ++
    ", best_content_score: " ++ fmtFloatDebug g.bestScore ++
    ", scores: [" ++ String.intercalate ", " (g.scores.map fmtScore) ++ "] }"

def fmtOutcome (o : Outcome) : String :=
  "VariantOutcome { task_id: " ++ fmtStrDebug o.taskId ++
    ", variant: " ++ fmtStrDebug o.variant ++
    ", applicable: " ++ fmtBool o.applicable ++
    ", invalid_reason: " ++ fmtOptStr o.invalidReason ++
    ", ideal_satisfies_all: " ++ fmtBool o.idealAll ++
    ", prove_status: " ++ fmtStrDebug o.proveStatus ++
    ", uniqueness_reproven: " ++ fmtBool o.reproven ++
    ", cheap_solves: " ++ fmtStrListDebug o.cheapSolves ++
    ", best_content_score: " ++ fmtFloatDebug o.bestContent ++
    ", original_best_content_score: " ++ fmtFloatDebug o.originalBest ++
    ", content_delta: " ++ fmtFloatDebug o.contentDelta ++
    ", no_data: " ++ fmtBool o.noData ++ " }"

/- ---------- monad: panic (Except) + state (mode, calls, counters) ---------- -/

structure St where
  mode : Nat
  callsRev : List String
  gateBatchCalls : Nat

abbrev M := ExceptT String (StateM St)

def logCall (s : String) : M Unit :=
  modify fun st => { st with callsRev := s :: st.callsRev }

def getMode : M Nat := do return (← get).mode

def assertTrue (cond : Bool) (msg : String) : M Unit :=
  if cond then pure () else throw msg

/-- assert!(cond) without custom message. -/
def assertExpr (cond : Bool) (expr : String) : M Unit :=
  assertTrue cond ("assertion failed: " ++ expr)

def assertEqF (eq : Bool) (left right : String) (custom : Option String) : M Unit :=
  if eq then pure ()
  else throw ("assertion `left == right` failed" ++
    (match custom with | some c => ": " ++ c | none => "") ++
    "\n  left: " ++ left ++ "\n right: " ++ right)

def assertEqNat (a b : Nat) (custom : Option String := none) : M Unit :=
  assertEqF (a == b) (toString a) (toString b) custom
def assertEqBool (a b : Bool) (custom : Option String := none) : M Unit :=
  assertEqF (a == b) (fmtBool a) (fmtBool b) custom
def assertEqStr (a b : String) (custom : Option String := none) : M Unit :=
  assertEqF (a == b) (fmtStrDebug a) (fmtStrDebug b) custom
def assertEqFloat (a b : Float) (custom : Option String := none) : M Unit :=
  assertEqF (a == b) (fmtFloatDebug a) (fmtFloatDebug b) custom
def assertEqViolations (a b : List (String × String)) : M Unit :=
  assertEqF (a == b) (fmtViolations a) (fmtViolations b) none
def assertEqOptFloat (a b : Option Float) : M Unit :=
  let eq := match a, b with
    | none, none => true
    | some x, some y => x == y
    | _, _ => false
  assertEqF eq (fmtOptFloat a) (fmtOptFloat b) none

def unwrapResult {α : Type} (r : Except String α) : M α :=
  match r with
  | .ok v => pure v
  | .error e => throw ("called `Result::unwrap()` on an `Err` value: " ++ fmtStrDebug e)

def unwrapOption {α : Type} (o : Option α) : M α :=
  match o with
  | some v => pure v
  | none => throw "called `Option::unwrap()` on a `None` value"

/- ---------- stub oracle (mirrors stub-complexity spec) ---------- -/

def genTask (options : Options) (i : Nat) : Task :=
  let w := match options.sizes[i % options.sizes.length]? with
    | some s => s
    | none => 9
  { taskId := "t" ++ toString i
    seed := options.seed + i
    width := w
    height := w
    shapeKind := "rectangle"
    symbolMode := "constrained"
    allowedSymbols := ["*"]
    allowedColors := ["red", "blue"]
    rules := [⟨"count", [("target", "color"), ("value", "red"),
                        ("op", "=="), ("n", "1")]⟩]
    ideal := ⟨w, w, none⟩
    description := ""
    prompt := ""
    unique := true
    uniquenessMethod := "stub"
    uniquenessDetail := ""
    positionRuleFraction := 0.0
    globalOnlyUnique := false }

def generateBatch (options : Options) : M (Except String Batch) := do
  logCall ("generate_diverse_batch seed=" ++ toString options.seed ++
    " count=" ++ toString options.count ++
    " sizes=" ++ fmtNatListDebug options.sizes ++
    " families=" ++ fmtStrListDebug options.families ++
    " contents=" ++ fmtStrListDebug options.contents ++
    " reject_cheap_solved=" ++ fmtBool options.rejectCheap)
  let m ← getMode
  if m == 1 || (m == 57 && options.rejectCheap) then
    return .error "boom"
  let ntasks := if m == 2 || m == 52 then options.count - 1 else options.count
  let requested := if m == 52 then ntasks else options.count
  let produced := if m == 2 then ntasks else options.count
  return .ok { tasks := (List.range ntasks).map (genTask options)
               requested := requested
               stats := ⟨options.count, produced⟩ }

def shortfall (b : Batch) : M Nat := do
  logCall "shortfall"
  return b.requested - b.tasks.length

def accountingOk (s : Stats) : M Bool := do
  logCall "accounting_ok"
  let m ← getMode
  return m != 53

def mkScore (i : Nat) (content : Float) (solves : Bool) (verdict : Float) : Score :=
  ⟨baselineNames[i]!, solves, verdict, 1, 2, content⟩

def finishGate (task : Task) (admitted : Bool) (violations broken : List String)
    (scores : List Score) : TaskGate :=
  let (bestName, best) := scores.foldl (fun (acc : String × Float) s =>
    if acc.2.isNaN || s.contentScore > acc.2 then (s.name, s.contentScore) else acc)
    ("none", Float.nan)
  ⟨task.taskId, admitted, violations, broken, bestName, best, scores⟩

def gateTaskInternal (m : Nat) (task : Task) : TaskGate :=
  if task.width == 0 then
    let scores := if m == 49 then [mkScore 0 0.5 false 0.0] else []
    let g := finishGate task (m == 48)
      (if m == 50 then ["greedy"] else []) [] scores
    if m == 49 then g
    else { g with bestBaseline := if m == 51 then "greedy" else "none" }
  else if task.taskId == "hand-built-positive-control" then
    if task.ideal.fill.isNone then
      let scores := (List.range 13).map fun i =>
        if i == 0 then
          mkScore 0 (if m == 38 then 0.5 else 1.0) (m != 36)
            (if m == 37 then 1.0 else 0.0)
        else mkScore i ((i % 8 : Nat).toFloat / 16) false 0.0
      finishGate task false
        (if m == 34 then ["greedy"] else ["all_empty"])
        (if m == 35 then [] else ["count_majority_fill"]) scores
    else
      let scores := (List.range 13).map fun i =>
        if i == 1 then
          mkScore 1 (if m == 43 then 0.5 else 1.0) (m != 41)
            (if m == 42 then 0.0 else 1.0)
        else if i == 0 then mkScore 0 0.0 false 0.0
        else mkScore i ((i % 8 : Nat).toFloat / 16) false 0.0
      finishGate task false
        (if m == 40 then ["greedy"] else ["all_filled_first"]) [] scores
  else
    let scores := (List.range 13).map fun i =>
      let s := mkScore i ((contentNum i).toFloat / 16) false 0.0
      if i == 0 && m == 9 then { s with contentScore := 1.5 }
      else if i == 0 && m == 10 then { s with rulesSatisfied := 3 }
      else if i == 0 && m == 12 then { s with solvesExact := true }
      else s
    let g := finishGate task (!(m == 13 || m == 33))
      (if m == 33 then ["greedy"] else []) [] scores
    if m == 11 then { g with bestScore := 0.5 } else g

def ruleN (task : Task) : String :=
  match task.rules.head? with
  | some r => match r.params.find? (fun p => p.1 == "n") with
    | some p => p.2
    | none => "-"
  | none => "-"

def gateTask (task : Task) : M TaskGate := do
  logCall ("gate_task id=" ++ task.taskId ++ " width=" ++ toString task.width ++
    " ideal_fill=" ++ (task.ideal.fill.getD "none") ++ " rule_n=" ++ ruleN task)
  let m ← getMode
  return gateTaskInternal m task

def cheapDrawings (task : Task) : M (List (String × Drawing)) := do
  logCall ("cheap_baseline_drawings id=" ++ task.taskId)
  let m ← getMode
  return baselineNames.filterMap fun n =>
    if m == 39 && n == "all_filled_first" then none
    else some (n, if n == "all_filled_first"
      then ⟨task.width, task.height, some "red"⟩
      else ⟨task.width, task.height, none⟩)

def rulesShare (s : Score) : M Float := do
  logCall ("rules_share name=" ++ s.name ++ " satisfied=" ++
    toString s.rulesSatisfied ++ " total=" ++ toString s.rulesTotal)
  return if s.rulesTotal == 0 then Float.nan
    else s.rulesSatisfied.toFloat / s.rulesTotal.toFloat

def meanBestOpt (g : BatchGate) : M (Option Float) := do
  logCall "mean_best_content_score_opt"
  let m ← getMode
  if m == 47 then return some 0.0
  return if g.noData || g.nScored == 0 || !g.meanBest.isFinite
    then none else some g.meanBest

def gateBatch (tasks : List Task) : M BatchGate := do
  logCall ("gate_batch ids=" ++ String.intercalate "," (tasks.map (·.taskId)))
  let st ← get
  let callNo := st.gateBatchCalls + 1
  modify fun s => { s with gateBatchCalls := callNo }
  let m := st.mode
  let n := tasks.length
  let gates0 := tasks.map (gateTaskInternal m)
  let claimed := if m == 3 then n + 1
    else (tasks.filter (·.unique)).length
  let admitted0 := (gates0.filter (·.admitted)).length
  let (admitted1, rejected1) :=
    if m == 44 && tasks.any (·.taskId == "hand-built-positive-control")
    then (n, 0)
    else if m == 4 then (admitted0 + 1, n - admitted0)
    else (admitted0, n - admitted0)
  let (admitted, rejected) :=
    if m == 18 && callNo == 2 then (admitted1 - 1, rejected1 + 1)
    else (admitted1, rejected1)
  let violations0 := gates0.flatMap fun g =>
    g.violations.map fun v => (g.taskId, v)
  let violations := violations0 ++
    (if m == 6 then [("t0", "greedy")] else []) ++
    (if m == 7 then [("ghost", "greedy")] else []) ++
    (if m == 8 then [("t0", "bogus_baseline")] else []) ++
    (if m == 61 && callNo == 2 then [("t0", "greedy")] else [])
  let uniquenessBroken := (gates0.flatMap fun g =>
    g.uniquenessBrokenBy.map fun v => (g.taskId, v)) ++
    (if m == 54 then [("t0", "greedy")] else [])
  let perBaseline0 := (List.range 13).map fun i =>
    let solves0 := (gates0.filter fun g =>
      match g.scores[i]? with
      | some s => s.solvesExact
      | none => false).length
    let solves := (if m == 15 && i == 0 then 1 else solves0) +
      (if (m == 7 || m == 8) && baselineNames[i]! == "greedy" then 1 else 0)
    let (mean, maxv) := if n == 0 then (Float.nan, Float.nan)
      else
        let vals := gates0.map fun g =>
          match g.scores[i]? with
          | some s => s.contentScore
          | none => 0.0
        (vals.foldl (· + ·) 0.0 / n.toFloat,
         vals.foldl (fun acc v => if acc.isNaN || v > acc then v else acc) Float.nan)
    { name := baselineNames[i]!
      solves := solves
      meanContent := if m == 16 && i == 0 && n > 0 then 0.0 else mean
      maxContent := if m == 17 && i == 0 && n > 0 then 1.0 else maxv : BaselineAgg }
  let perBaseline1 := if m == 5 then perBaseline0.take 12 else perBaseline0
  let perBaseline := if m == 59 && callNo == 2 then
      match perBaseline1 with
      | [] => []
      | b :: rest => { b with name := "renamed_baseline" } :: rest
    else perBaseline1
  let meanBest0 := if n == 0 then (if m == 46 then 0.0 else Float.nan)
    else (gates0.map (·.bestScore)).foldl (· + ·) 0.0 / n.toFloat
  let meanBest := if m == 60 && callNo == 2 then 0.625
    else if m == 14 && n > 0 then 0.5
    else meanBest0
  let taskGates := if callNo == 2 then
      match m with
      | 62 => gates0.reverse.tail.reverse
      | 63 => match gates0 with
        | [] => [] | g :: rest => { g with taskId := "renamed" } :: rest
      | 64 => match gates0 with
        | [] => [] | g :: rest => { g with admitted := !g.admitted } :: rest
      | 65 => match gates0 with
        | [] => [] | g :: rest => { g with bestScore := 0.625 } :: rest
      | 58 => match gates0 with
        | [] => [] | g :: rest => { g with bestBaseline := "greedy" } :: rest
      | _ => gates0
    else gates0
  return { nTasks := n
           nScored := n
           noData := n == 0 && m != 45
           claimed := claimed
           admitted := admitted
           rejected := rejected
           violations := violations
           uniquenessBroken := uniquenessBroken
           perBaseline := perBaseline
           meanBest := meanBest
           taskGates := taskGates }

def auditVariants (tasks : List Task) (options : VariantOptions) :
    M VariantReport := do
  logCall ("audit_variants n=" ++ toString tasks.length ++
    " relabel=" ++ fmtBool options.relabel ++
    " transforms=" ++ String.intercalate ","
      (options.transforms.map transformName))
  let m ← getMode
  let n := tasks.length
  let names := variantNames options
  let aggregates0 := names.map fun name =>
    let applicable := applicableCount m n name
    let inapplicable := n - applicable
    { variant := name
      attempted := n
      applicable := applicable
      inapplicable := inapplicable
      invalidReasons := if inapplicable == 0 then []
        else if m == 22 then [("pyramid", 0)]
        else [("pyramid", inapplicable)]
      idealAll := applicable
      reproven := applicable
      cheapSolve := 0
      newCheapSolve := 0 : Agg }
  let aggregates1 := match aggregates0 with
    | [] => []
    | a :: rest =>
      let a' := match m with
        | 20 => { a with attempted := a.attempted + 1 }
        | 21 => { a with applicable := a.applicable + 1 }
        | 23 => { a with idealAll := a.applicable - 1 }
        | 24 => { a with reproven := a.applicable - 1 }
        | 25 => { a with cheapSolve := 1 }
        | 26 => { a with newCheapSolve := 1 }
        | _ => a
      a' :: rest
  let aggregates := if m == 19 then aggregates1.reverse.tail.reverse
    else aggregates1
  let outcomes0 := names.flatMap fun name =>
    let applicable := applicableCount m n name
    (List.range n).map fun i =>
      let task := tasks[i]!
      if i < applicable then
        { taskId := task.taskId, variant := name, applicable := true
          invalidReason := none, idealAll := true, proveStatus := "proven"
          reproven := true, cheapSolves := [], bestContent := 0.625
          originalBest := 0.5, contentDelta := 0.125, noData := false : Outcome }
      else
        { taskId := task.taskId, variant := name, applicable := false
          invalidReason := some "pyramid", idealAll := false
          proveStatus := "not_run", reproven := false, cheapSolves := []
          bestContent := Float.nan, originalBest := 0.5
          contentDelta := Float.nan, noData := true : Outcome }
  let rec adjustFirst (pred : Outcome → Bool) (f : Outcome → Outcome) :
      List Outcome → List Outcome
    | [] => []
    | o :: rest => if pred o then f o :: rest else o :: adjustFirst pred f rest
  let outcomes1 := adjustFirst (·.applicable) (fun o => match m with
    | 28 => { o with idealAll := false }
    | 29 => { o with proveStatus := "stalled" }
    | 30 => { o with contentDelta := 0.25 }
    | _ => o) outcomes0
  let outcomes := adjustFirst (fun o => !o.applicable) (fun o => match m with
    | 31 => { o with invalidReason := none }
    | 32 => { o with proveStatus := "proven" }
    | _ => o) outcomes1
  return ⟨aggregates, outcomes⟩

/- ---------- segment logic (source order) ---------- -/

def smallBatch : M (List Task) := do
  let batch ← unwrapResult (← generateBatch
    ⟨20261218, 24, [], [9, 13], [], true⟩)
  assertEqNat (← shortfall batch) 0 (some ("stats=" ++ fmtStats batch.stats))
  return batch.tasks

def handBuiltTask (ideal : Drawing) (redCount : String) : Task :=
  { taskId := "hand-built-positive-control"
    seed := 1
    width := 3
    height := 3
    shapeKind := "rectangle"
    symbolMode := "constrained"
    allowedSymbols := ["*"]
    allowedColors := ["red", "blue"]
    rules := [⟨"count", [("target", "color"), ("value", "red"),
                        ("op", "=="), ("n", redCount)]⟩]
    ideal := ideal
    description := ""
    prompt := ""
    unique := true
    uniquenessMethod := "hand-built"
    uniquenessDetail := ""
    positionRuleFraction := 0.0
    globalOnlyUnique := false }

def testGateAccounting : M Unit := do
  let tasks ← smallBatch
  let gate ← gateBatch tasks
  assertEqNat gate.nTasks tasks.length
  assertEqNat gate.claimed tasks.length
  assertEqNat (gate.admitted + gate.rejected) gate.nTasks
  assertEqNat gate.perBaseline.length baselineNames.length
  let namedSolves := (gate.perBaseline.map (·.solves)).foldl (· + ·) 0
  assertEqNat namedSolves gate.violations.length
  for (taskId, baseline) in gate.violations do
    assertExpr (tasks.any (·.taskId == taskId))
      "tasks.iter().any(|t| &t.task_id == task_id)"
    assertExpr (baselineNames.contains baseline)
      "CHEAP_BASELINE_NAMES.contains(baseline)"
  for tg in gate.taskGates do
    assertEqNat tg.scores.length baselineNames.length
    for score in tg.scores do
      assertExpr (0.0 <= score.contentScore && score.contentScore <= 1.0)
        "(0.0..=1.0).contains(&score.content_score)"
      let share ← rulesShare score
      assertExpr (0.0 <= share && share <= 1.0)
        "(0.0..=1.0).contains(&score.rules_share())"
      assertExpr (score.contentScore <= tg.bestScore + 1e-12)
        "score.content_score <= task_gate.best_content_score + 1e-12"
      assertEqBool score.solvesExact (score.verdict == 1.0)
    assertEqBool tg.admitted tg.violations.isEmpty
  assertEqNat gate.admitted tasks.length
  assertExpr gate.violations.isEmpty "gate.violations.is_empty()"
  assertExpr gate.uniquenessBroken.isEmpty "gate.uniqueness_broken.is_empty()"
  assertTrue (gate.meanBest > 0.5)
    ("baselines look dead: mean best " ++ fmtFloatDisplay gate.meanBest)
  for baseline in gate.perBaseline do
    assertEqNat baseline.solves 0 (some baseline.name)
    assertTrue (baseline.meanContent > 0.0)
      (baseline.name ++ " produces no content")
    assertTrue (baseline.maxContent < 1.0)
      (baseline.name ++ " reaches exact content")
  let again ← gateBatch tasks
  assertEqNat again.admitted gate.admitted
  assertEqViolations again.violations gate.violations
  assertEqFloat again.meanBest gate.meanBest
  assertEqNat again.perBaseline.length gate.perBaseline.length
  for (a, b) in again.perBaseline.zip gate.perBaseline do
    assertEqStr a.name b.name
    assertEqNat a.solves b.solves
    assertEqFloat a.meanContent b.meanContent
  assertEqNat again.taskGates.length gate.taskGates.length
  for (a, b) in again.taskGates.zip gate.taskGates do
    assertEqStr a.taskId b.taskId
    assertEqBool a.admitted b.admitted
    assertEqStr a.bestBaseline b.bestBaseline
    assertEqFloat a.bestScore b.bestScore

def testVariants : M Unit := do
  let tasks ← smallBatch
  let report ← auditVariants tasks defaultVariantOptions
  assertEqNat report.aggregates.length 4
  for agg in report.aggregates do
    assertEqNat agg.attempted tasks.length (some agg.variant)
    assertEqNat (agg.applicable + agg.inapplicable) agg.attempted
      (some agg.variant)
    let reasoned := (agg.invalidReasons.map (·.2)).foldl (· + ·) 0
    assertEqNat reasoned agg.inapplicable (some agg.variant)
    assertEqNat agg.idealAll agg.applicable (some agg.variant)
    assertEqNat agg.reproven agg.applicable (some agg.variant)
    assertEqNat agg.cheapSolve 0 (some agg.variant)
    assertEqNat agg.newCheapSolve 0 (some agg.variant)
  for name in ["relabel", "mirror_h"] do
    let agg ← unwrapOption (report.aggregates.find? (·.variant == name))
    assertEqNat agg.applicable tasks.length (some name)
  for outcome in report.outcomes do
    if outcome.applicable then
      assertTrue outcome.idealAll (fmtOutcome outcome)
      assertEqBool outcome.reproven (outcome.proveStatus == "proven")
        (some (fmtOutcome outcome))
      assertExpr ((outcome.contentDelta -
          (outcome.bestContent - outcome.originalBest)).abs < 1e-12)
        "(outcome.content_delta -\n                (outcome.best_content_score -\n                        outcome.original_best_content_score)).abs() < 1e-12"
    else
      assertTrue outcome.invalidReason.isSome (fmtOutcome outcome)
      assertEqStr outcome.proveStatus "not_run"

def testEnforced : M Unit := do
  let batch ← unwrapResult (← generateBatch
    ⟨20261218, 48, [], [9, 13, 17], [], true⟩)
  assertEqNat (← shortfall batch) 0 (some ("stats=" ++ fmtStats batch.stats))
  assertTrue (← accountingOk batch.stats) ("stats=" ++ fmtStats batch.stats)
  let gate ← gateBatch batch.tasks
  assertEqNat gate.admitted gate.nTasks
    (some ("violations=" ++ fmtViolations gate.violations))
  assertExpr gate.violations.isEmpty "gate.violations.is_empty()"
  assertExpr gate.uniquenessBroken.isEmpty "gate.uniqueness_broken.is_empty()"

def testAllTransforms : M Unit := do
  let tasks ← smallBatch
  let options : VariantOptions :=
    ⟨false, [.mirrorH, .mirrorV, .rotate180, .transpose, .rotate90]⟩
  let report ← auditVariants tasks options
  assertEqNat report.aggregates.length 5
  for agg in report.aggregates do
    assertEqNat agg.idealAll agg.applicable
      (some (agg.variant ++
        ": transformed ideal must satisfy transformed rules"))
    assertTrue (agg.applicable >= 19)
      (agg.variant ++ " applicable only " ++ toString agg.applicable ++
        "/" ++ toString agg.attempted)
    assertEqNat agg.reproven agg.applicable (some agg.variant)

def testGateRejects : M Unit := do
  let task := handBuiltTask ⟨3, 3, none⟩ "0"
  let gate ← gateTask task
  assertTrue (!gate.admitted)
    ("cheap-solved task admitted: " ++ fmtGate gate)
  assertTrue (gate.violations.contains "all_empty")
    ("violations " ++ fmtStrListDebug gate.violations)
  assertTrue (gate.uniquenessBrokenBy.contains "count_majority_fill")
    ("uniqueness_broken_by " ++ fmtStrListDebug gate.uniquenessBrokenBy)
  let allEmpty ← unwrapOption (gate.scores.find? (·.name == "all_empty"))
  assertExpr allEmpty.solvesExact "all_empty.solves_exact"
  assertEqFloat allEmpty.verdict 0.0
  assertEqFloat allEmpty.contentScore 1.0
  let task0 := handBuiltTask ⟨3, 3, none⟩ "9"
  let drawings ← cheapDrawings task0
  let filled ← unwrapOption (drawings.find? (·.1 == "all_filled_first"))
  let task := { task0 with ideal := filled.2 }
  let gate ← gateTask task
  assertTrue (!gate.admitted)
    ("cheap-solved task admitted: " ++ fmtGate gate)
  assertTrue (gate.violations.contains "all_filled_first")
    ("violations " ++ fmtStrListDebug gate.violations)
  let allFilled ← unwrapOption
    (gate.scores.find? (·.name == "all_filled_first"))
  assertExpr allFilled.solvesExact "all_filled.solves_exact"
  assertEqFloat allFilled.verdict 1.0
  assertEqFloat allFilled.contentScore 1.0
  let generated ← smallBatch
  let corrupt := handBuiltTask ⟨3, 3, none⟩ "0"
  let batch ← gateBatch [generated[0]!, corrupt]
  assertEqNat batch.nTasks 2
  assertEqNat (batch.admitted + batch.rejected) 2
  assertEqNat batch.rejected 1
    (some ("violations " ++ fmtViolations batch.violations))
  assertExpr (batch.violations.any fun p =>
      p.1 == "hand-built-positive-control" && p.2 == "all_empty")
    "batch .violations .iter() .any(|(id, name)| id == \"hand-built-positive-control\" && *name == \"all_empty\")"

def testDegenerate : M Unit := do
  let empty ← gateBatch []
  assertEqNat empty.nTasks 0
  assertEqNat empty.admitted 0
  assertEqNat empty.rejected 0
  assertExpr empty.noData "empty.no_data"
  assertEqNat empty.nScored 0
  assertExpr empty.meanBest.isNaN "empty.mean_best_content_score.is_nan()"
  assertEqOptFloat (← meanBestOpt empty) none
  assertEqNat empty.perBaseline.length baselineNames.length
  assertExpr empty.violations.isEmpty "empty.violations.is_empty()"
  let corrupt := { handBuiltTask ⟨3, 3, none⟩ "0" with width := 0 }
  let gate ← gateTask corrupt
  assertExpr (!gate.admitted) "!gate.admitted"
  assertExpr gate.scores.isEmpty "gate.scores.is_empty()"
  assertExpr gate.violations.isEmpty "gate.violations.is_empty()"
  assertEqStr gate.bestBaseline "none"

def testMandatory : M Unit := do
  let batch ← unwrapResult (← generateBatch
    ⟨20261221, 12, ["tiling"], [25], ["single"], false⟩)
  assertEqNat batch.tasks.length 12
    (some ("stats=" ++ fmtStats batch.stats))
  for task in batch.tasks do
    let gate ← gateTask task
    assertTrue gate.admitted
      ("ungated task issued: " ++ fmtStrListDebug gate.violations)
    assertExpr gate.violations.isEmpty "gate.violations.is_empty()"

def runTest (idx mode : Nat) : Nat × String × String × List String :=
  let test : M Unit := match idx with
    | 0 => testGateAccounting
    | 1 => testVariants
    | 2 => testEnforced
    | 3 => testAllTransforms
    | 4 => testGateRejects
    | 5 => testDegenerate
    | _ => testMandatory
  let (res, st) := (ExceptT.run test).run
    { mode := mode, callsRev := [], gateBatchCalls := 0 }
  let calls := st.callsRev.reverse
  match res with
  | .ok () => (0, "HARNESS ok\n", "", calls)
  | .error msg => (101, "HARNESS FAILED\nPANIC: " ++ msg ++ "\n", "", calls)

/- ---------- theorems / refutations ---------- -/

theorem names_length : baselineNames.length = 13 := by decide
theorem names_head : baselineNames[0]! = "all_empty" := by decide
theorem names_second : baselineNames[1]! = "all_filled_first" := by decide
theorem names_contains_majority :
    baselineNames.contains "count_majority_fill" = true := by decide
theorem default_variants_length :
    (variantNames defaultVariantOptions).length = 4 := by decide
theorem default_variants_head :
    (variantNames defaultVariantOptions)[0]! = "relabel" := by decide
theorem all_transforms_length :
    (variantNames ⟨false, [.mirrorH, .mirrorV, .rotate180, .transpose,
      .rotate90]⟩).length = 5 := by decide
theorem applicable_relabel (n : Nat) :
    applicableCount 0 n "relabel" = n := by
  simp [applicableCount]
theorem applicable_mirror_h (n : Nat) :
    applicableCount 0 n "mirror_h" = n := by
  simp [applicableCount]
theorem applicable_transpose_24 :
    applicableCount 0 24 "transpose" = 19 := by decide
theorem content_num_bounds (i : Nat) :
    4 ≤ contentNum i ∧ contentNum i ≤ 11 := by
  unfold contentNum
  omega
theorem content_num_zero : contentNum 0 = 4 := by decide
theorem content_num_seven : contentNum 7 = 11 := by decide
theorem fmt_dyadic_half_debug : fmtDyadic 16 true = "0.5" := by decide
theorem fmt_dyadic_one_debug : fmtDyadic 32 true = "1.0" := by decide
theorem fmt_dyadic_one_display : fmtDyadic 32 false = "1" := by decide
theorem fmt_dyadic_6875 : fmtDyadic 22 true = "0.6875" := by decide
theorem transform_names_distinct :
    ([Transform.mirrorH, .mirrorV, .rotate180, .transpose,
      .rotate90].map transformName).length = 5 := by decide
theorem hand_built_id :
    (handBuiltTask ⟨3, 3, none⟩ "0").taskId =
      "hand-built-positive-control" := by decide
theorem hand_built_unique :
    (handBuiltTask ⟨3, 3, none⟩ "0").unique = true := by decide
theorem gen_task_id :
    (genTask ⟨20261218, 24, [], [9, 13], [], true⟩ 0).taskId = "t0" := by
  decide
theorem gen_task_width_cycle :
    (genTask ⟨20261218, 24, [], [9, 13], [], true⟩ 1).width = 13 := by
  decide

theorem refute_transpose_fully_applicable :
    ¬ applicableCount 0 24 "transpose" = 24 := by decide
theorem refute_relabel_mode27_full :
    ¬ applicableCount 27 24 "relabel" = 24 := by decide
theorem refute_applicable_mode56_full :
    ¬ applicableCount 56 24 "mirror_h" = 24 := by decide
theorem refute_mean_half_passes_strict :
    ¬ (0.5 : Float) > 0.5 := by decide
theorem refute_content_num_reaches_16 (i : Nat) :
    ¬ contentNum i = 16 := by
  unfold contentNum; omega
theorem refute_names_length_12 : ¬ baselineNames.length = 12 := by decide
theorem refute_default_variants_5 :
    ¬ (variantNames defaultVariantOptions).length = 5 := by decide
theorem refute_fmt_one_display_decimal :
    ¬ fmtDyadic 32 false = "1.0" := by decide
theorem refute_fmt_half_is_zero : ¬ fmtDyadic 16 true = "0.0" := by decide
theorem refute_mirror_v_full :
    ¬ applicableCount 0 24 "mirror_v" = 24 := by decide
theorem refute_rotate90_full :
    ¬ applicableCount 0 24 "rotate90" = 24 := by decide
theorem refute_delta_quarter_matches :
    ¬ (0.25 : Float) - (0.625 - 0.5) < 1e-12 := by decide
theorem refute_hand_built_width_zero :
    ¬ (handBuiltTask ⟨3, 3, none⟩ "0").width = 0 := by decide

#print axioms names_length
#print axioms names_head
#print axioms names_second
#print axioms names_contains_majority
#print axioms default_variants_length
#print axioms default_variants_head
#print axioms all_transforms_length
#print axioms applicable_relabel
#print axioms applicable_mirror_h
#print axioms applicable_transpose_24
#print axioms content_num_bounds
#print axioms content_num_zero
#print axioms content_num_seven
#print axioms fmt_dyadic_half_debug
#print axioms fmt_dyadic_one_debug
#print axioms fmt_dyadic_one_display
#print axioms fmt_dyadic_6875
#print axioms transform_names_distinct
#print axioms hand_built_id
#print axioms hand_built_unique
#print axioms gen_task_id
#print axioms gen_task_width_cycle
#print axioms refute_transpose_fully_applicable
#print axioms refute_relabel_mode27_full
#print axioms refute_applicable_mode56_full
#print axioms refute_mean_half_passes_strict
#print axioms refute_content_num_reaches_16
#print axioms refute_names_length_12
#print axioms refute_default_variants_5
#print axioms refute_fmt_one_display_decimal
#print axioms refute_fmt_half_is_zero
#print axioms refute_mirror_v_full
#print axioms refute_rotate90_full
#print axioms refute_delta_quarter_matches
#print axioms refute_hand_built_width_zero

end SG
