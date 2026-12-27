-- Lean mirror of shortcut_gate_measure.rs own logic (next26 team2-binding).
-- Stub-oracle scope: oracle construction below is identical spec to
-- stub-complexity/src/lib.rs; nothing here proves product behaviour.

inductive F where
  | fin (num : Int) (den : Nat)
  | nan | inf | ninf | negZero
deriving Repr, DecidableEq, Inhabited

def F.isFinite : F → Bool
  | .fin _ _ => true
  | .negZero => true
  | _ => false

def optOf (noData : Bool) (v : F) (force : Bool) : Option F :=
  if force then some v
  else if noData || !v.isFinite then none
  else some v

-- exact fixed-precision formatting, round half-even on the rational
def fmtFixedFin (num : Int) (den prec : Nat) : String :=
  let neg := num < 0
  let a := num.natAbs * 10 ^ prec
  let q0 := a / den
  let r := a % den
  let q := if 2 * r > den then q0 + 1
           else if 2 * r == den && q0 % 2 == 1 then q0 + 1
           else q0
  let s := toString q
  let padded := String.ofList (List.replicate (prec + 1 - s.length) '0') ++ s
  let intPart := String.ofList (padded.toList.take (padded.length - prec))
  let fracPart := String.ofList (padded.toList.drop (padded.length - prec))
  (if neg then "-" else "") ++ intPart ++ "." ++ fracPart

def fmtFixed (v : F) (prec : Nat) : String :=
  match v with
  | .negZero => "-" ++ fmtFixedFin 0 1 prec
  | .fin num den => fmtFixedFin num den prec
  | _ => "NaN" -- unreachable through fmtOpt guard

def padLeft (s : String) (w : Nat) : String :=
  String.ofList (List.replicate (w - s.length) ' ') ++ s
def padRight (s : String) (w : Nat) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

def fmtOpt (value : Option F) (prec width : Nat) : String :=
  match value with
  | some v => if v.isFinite then padLeft (fmtFixed v prec) width
              else padLeft "no_data" width
  | none => padLeft "no_data" width

-- partial_cmp on F (none iff either is NaN)
def cmpF : F → F → Option Ordering
  | .nan, _ => none
  | _, .nan => none
  | .inf, .inf => some .eq
  | .inf, _ => some .gt
  | _, .inf => some .lt
  | .ninf, .ninf => some .eq
  | .ninf, _ => some .lt
  | _, .ninf => some .gt
  | a, b =>
    let (n1, d1) := match a with | .fin n d => (n, d) | _ => (0, 1)
    let (n2, d2) := match b with | .fin n d => (n, d) | _ => (0, 1)
    some (compare (n1 * d2) (n2 * d1))

def cmpOptF : Option F → Option F → Option Ordering
  | none, none => some .eq
  | none, some _ => some .lt
  | some _, none => some .gt
  | some a, some b => cmpF a b

structure Rule where
  kind : String
  fields : List (String × String)
deriving Repr, Inhabited
def Rule.get (r : Rule) (k : String) : String :=
  (r.fields.find? (·.1 == k)).map (·.2) |>.getD ""

structure STask where
  taskId : String
  width : Nat
  height : Nat
  rules : List Rule
deriving Repr, Inhabited

structure Baseline where
  name : String
  solves : Nat
  noData : Bool
  meanContent : F
  maxContent : F
  meanRules : F
  maxRules : F
  meanContentful : F
deriving Repr, Inhabited
def Baseline.meanContentOpt (b : Baseline) := optOf b.noData b.meanContent false
def Baseline.maxContentOpt (b : Baseline) := optOf b.noData b.maxContent false
def Baseline.meanRulesOpt (b : Baseline) := optOf b.noData b.meanRules false
def Baseline.maxRulesOpt (b : Baseline) := optOf b.noData b.maxRules false
def Baseline.meanContentfulOpt (b : Baseline) := optOf b.noData b.meanContentful false

def baselineRow (b : Baseline) : String :=
  padRight b.name 26 ++ " " ++ padLeft (toString b.solves) 6 ++ " " ++
  fmtOpt b.meanContentOpt 4 12 ++ " " ++ fmtOpt b.maxContentOpt 4 12 ++ " " ++
  fmtOpt b.meanRulesOpt 4 12 ++ " " ++ fmtOpt b.maxRulesOpt 4 12 ++ " " ++
  fmtOpt b.meanContentfulOpt 4 14

structure TaskGate where
  taskId : String
  width : Nat
  height : Nat
  bestBaseline : String
  admitted : Bool
  scored : Bool
  force : Bool
  bestContent : F
  bestRules : F
  bestContentful : F
deriving Repr, Inhabited
def TaskGate.bestContentOpt (g : TaskGate) := optOf (!g.scored) g.bestContent g.force
def TaskGate.bestRulesOpt (g : TaskGate) := optOf (!g.scored) g.bestRules false
def TaskGate.bestContentfulOpt (g : TaskGate) := optOf (!g.scored) g.bestContentful false

structure Gate where
  noData : Bool
  nTasks : Nat
  nScored : Nat
  perBaseline : List Baseline
  violations : List (String × String)
  uniquenessBroken : List (String × String)
  taskGates : List TaskGate
  summaryText : String
deriving Repr, Inhabited

def violationsNoneLine (gate : Gate) : String :=
  if gate.noData || gate.nScored == 0 then
    s!"violations: no_data (scored_tasks=0/{gate.nTasks}; no task was scored, so no violation claim)"
  else if gate.nScored < gate.nTasks then
    s!"violations: none among scored (scored_tasks={gate.nScored}/{gate.nTasks}; no cheap baseline solves any scored task exactly)"
  else "violations: none (no cheap baseline solves any task exactly)"

def uniquenessNoneLine (gate : Gate) : String :=
  if gate.noData || gate.nScored == 0 then
    s!"uniqueness_broken: no_data (scored_tasks=0/{gate.nTasks}; no task was scored)"
  else if gate.nScored < gate.nTasks then
    s!"uniqueness_broken: none among scored (scored_tasks={gate.nScored}/{gate.nTasks})"
  else "uniqueness_broken: none"

-- stable insertion sort modelling segment sort_by (b.partial_cmp a, Equal fallback):
-- shift previous right only while x score strictly greater than previous
def insertNear (x : TaskGate) : List TaskGate → List TaskGate
  | [] => [x]
  | y :: ys =>
    if cmpOptF x.bestContentOpt y.bestContentOpt == some .gt then x :: y :: ys
    else y :: insertNear x ys

def nearMissLines (gate : Gate) : List String :=
  let near0 := gate.taskGates.filter (fun g => g.bestContentOpt.isSome)
  let near := near0.foldl (fun acc x => insertNear x acc) []
  let isPartial := gate.nScored < gate.nTasks
  let header := if isPartial then
      s!"closest cheap approaches (top 5 by best content, scored_tasks={gate.nScored}/{gate.nTasks}):"
    else "closest cheap approaches (top 5 by best content):"
  let emptyLine := if near.isEmpty then [s!"  no_data (scored_tasks=0/{gate.nTasks})"] else []
  header :: emptyLine ++ (near.take 5).map (fun g =>
    s!"  {g.taskId} {g.width}x{g.height} best={g.bestBaseline} content={fmtOpt g.bestContentOpt 4 0} rules_share={fmtOpt g.bestRulesOpt 4 0} contentful_share={fmtOpt g.bestContentfulOpt 4 0} admitted={g.admitted}")

structure Agg where
  variant : String
  attempted : Nat
  applicable : Nat
  invalidReasons : List (String × Nat)
deriving Repr, Inhabited
def Agg.summary (a : Agg) : String :=
  s!"variant {a.variant} attempted={a.attempted} applicable={a.applicable}"

structure Outcome where
  taskId : String
  variant : String
  applicable : Bool
  idealOk : Bool
  reproven : Bool
  cheapSolves : List String
  proveStatus : String
  contentDelta : F
  rulesDelta : F
  forceContent : Bool
  forceRules : Bool
deriving Repr, Inhabited
def Outcome.contentDeltaOpt (o : Outcome) := optOf (!o.applicable) o.contentDelta o.forceContent
def Outcome.rulesDeltaOpt (o : Outcome) := optOf (!o.applicable) o.rulesDelta o.forceRules

structure VariantReport where
  aggregates : List Agg
  outcomes : List Outcome
deriving Repr, Inhabited

def variantIssuesLine (failures : Nat) (variants : VariantReport) : String :=
  let applicable := variants.aggregates.foldl (fun s a => s + a.applicable) 0
  let attempted := variants.aggregates.foldl (fun s a => s + a.attempted) 0
  if applicable == 0 then
    s!"variant issues named above: no_data (applicable=0/{attempted}; 0 failures over no applicable variant is not a pass)"
  else s!"variant issues named above: {failures}"

def largestJumpLines (variants : VariantReport) : List String :=
  variants.aggregates.map (fun aggregate =>
    let cands := variants.outcomes.filter (fun o =>
      o.variant == aggregate.variant && o.applicable &&
      o.rulesDeltaOpt.isSome && o.contentDeltaOpt.isSome)
    -- max_by: replace current unless cmp(next,current) == Less (last max / NaN-equal wins)
    let worst := cands.foldl (fun (cur : Option Outcome) o =>
      match cur with
      | none => some o
      | some c => if cmpOptF o.rulesDeltaOpt c.rulesDeltaOpt == some .lt then cur else some o) none
    match worst with
    | some w => s!"largest rules-share jump {aggregate.variant}: task={w.taskId} content_delta={fmtOpt w.contentDeltaOpt 6 0} rules_delta={fmtOpt w.rulesDeltaOpt 6 0}"
    | none => s!"largest rules-share jump {aggregate.variant}: no_data (applicable={aggregate.applicable}/{aggregate.attempted})")

-- Rust Debug escaping for strings
def debugEscapeChar (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c.val < 32 || c.val == 127 then "\\u{" ++ String.ofList (Nat.toDigits 16 c.val.toNat) ++ "}"
  else String.ofList [c]
def debugStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map debugEscapeChar) ++ "\""
def debugStrList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map debugStr) ++ "]"

-- parse_args
def parseRustNat (s : String) : Option Nat :=
  let chars := match s.toList with | '+' :: rest => rest | cs => cs
  if chars.isEmpty || !(chars.all (fun c => c.isDigit)) then none
  else
    let v := chars.foldl (fun acc c => acc * 10 + (c.val.toNat - 48)) 0
    if v > 18446744073709551615 then none else some v

def usage : String := "usage: shortcut_gate_measure [count] [seed]"

def parseArgs (args : List String) : Except String (Nat × Nat) :=
  if args.length > 2 then .error usage
  else
    let countE : Except String Nat := match args[0]? with
      | none => .ok 120
      | some a => match parseRustNat a with
        | some v => .ok v
        | none => .error s!"count must be a positive integer, got {debugStr a}\n{usage}"
    match countE with
    | .error e => .error e
    | .ok count =>
      if count == 0 then .error s!"count must be positive\n{usage}"
      else if count > 100000 then .error s!"count must be <= 100000\n{usage}"
      else match args[1]? with
        | none => .ok (count, 20261218)
        | some a => match parseRustNat a with
          | some v => .ok (count, v)
          | none => .error s!"seed must be a non-negative integer, got {debugStr a}\n{usage}"

-- ===== stub oracle (identical spec to Rust stub) =====
def names : List String := ["alpha", "beta", "gamma", "delta"]
def variantsList : List String := ["relabel", "mirror_h", "transpose", "rotate90"]

def mkRule (kind d r : String) : Rule := ⟨kind, [("direction", d), ("radius", r)]⟩

structure Stats where
  attempted : Nat
  rejectedShortcut : Nat
  rejectedUnproven : Nat
  rejectedDuplicate : Nat
  rejectedNearDuplicate : Nat
  ok : Bool
deriving Repr, Inhabited
structure Batch where
  tasks : List STask
  reportText : String
  stats : Stats
  requested : Nat
deriving Repr, Inhabited

def genBatch (m seed count : Nat) (reject : Bool) (c : Nat) : Except String Batch :=
  if m == 1 && c == 0 then .error "boom-gen"
  else if m == 2 && c == 1 then .error "boom-enforced"
  else
    let n := if m == 4 then 0 else if m == 3 then count - 1
             else if m == 5 then count + 2 else count
    let tasks := (List.range n).map (fun i =>
      let taskId := if m == 35 && i == 0 then ""
                    else if m == 35 && i == 1 then s!"tá-{c}-1"
                    else s!"t{c}-{i}"
      let (w, h) := if m == 35 && i == 2 then (0, 0) else (3 + i % 4, 2 + i % 3)
      let rules : List Rule :=
        if m == 46 then []
        else if m == 25 then
          [mkRule "adjacency_require" "east" "1", mkRule "adjacency_require" "east" "1",
           mkRule "Adjacency_require" "east" "9", mkRule "adjacencyX" "north" "3",
           ⟨"adjacency_forbid", []⟩, mkRule "count" "" ""]
        else if m == 47 then [mkRule "adjacency_require" "éast→" ""]
        else if m == 42 then
          [mkRule "adjacency_require" "west" "2", mkRule "adjacency_require" "east" "10",
           mkRule "adjacency_require" "east" "2", mkRule "adjacency_forbid" "east" "2"]
        else match i % 3 with
          | 0 => [mkRule "adjacency_require" "east" "1"]
          | 1 => [mkRule "adjacency_forbid" "west" "2", mkRule "count" "" ""]
          | _ => [mkRule "percentage" "" ""]
      ⟨taskId, w, h, rules⟩)
    let stats : Stats := if m == 26 then ⟨0, 7, 8, 9, 10, false⟩
      else ⟨count + (if reject then 2 else 0) + c, if reject then 2 else 0, c, 1, 0, true⟩
    let text := if m == 28 then s!"report\nline2 é seed={seed}"
      else s!"report seed={seed} count={count} reject={reject} call={c} tasks={n}"
    .ok ⟨tasks, text, stats, count⟩

def finN (num : Int) (den : Nat) : F := .fin num den

def gateBatch (m g : Nat) (tasks : List STask) : Gate :=
  let n := tasks.length
  let taskGates := tasks.zipIdx.map (fun (t, i) =>
    let scored := if m == 10 then false
                  else if m == 9 && i + 1 == n then false
                  else t.width > 0
    let (bc0, br0, bf0) : F × F × F := if scored then
        let bc : F := if m == 13 then finN 8 16
          else if m == 14 then finN (16 - 2 * (i % 8) : Nat) 16
          else if m == 39 then finN ([1,3,5,7,9,11][i % 6]! : Nat) 32
          else if m == 41 then [finN 1 1, finN 0 1, finN 1 2, finN 1 4, finN 3 4][i % 5]!
          else finN ((i * 5 + g * 3) % 13 : Nat) 16
        (bc, finN ((i * 3 + g) % 9 : Nat) 16, finN ((i * 7 + g) % 11 : Nat) 16)
      else (.nan, .nan, .nan)
    let (bc, force) := if m == 15 && i == 0 then (F.nan, true)
                       else if m == 15 && i == 1 then (F.inf, true)
                       else (bc0, false)
    let (br, bf) := if m == 12 && i == 0 then (F.negZero, finN 25 2) else (br0, bf0)
    ⟨t.taskId, t.width, t.height, if m == 45 then "" else names[i % 4]!,
     i % 4 != 3, scored, force, bc, br, bf⟩)
  let nScoredReal := (taskGates.filter (·.scored)).length
  let nTasksField := if m == 29 then n + 3 else n
  let nScoredField := if m == 30 then nTasksField + 2 else nScoredReal
  let violations : List (String × String) :=
    if (m == 6 || m == 8 || (m == 37 && g == 1)) && n > 0 then
      [(tasks[0]!.taskId, "alpha"), (tasks[n - 1]!.taskId, "beta")] else []
  let uniquenessBroken : List (String × String) :=
    if (m == 7 || m == 8) && n > 0 then [(tasks[0]!.taskId, "gamma")] else []
  let perBaseline : List Baseline := if m == 31 then [] else
    (List.range 4).map (fun idx =>
      let noData := nScoredReal == 0
      let (mc0, xc0, mr0, xr0, mf0) : F × F × F × F × F := if noData then
          (.nan, .nan, .nan, .nan, .nan)
        else (finN ((idx * 3 + g) % 11 : Nat) 16, finN ((idx * 5 + 4) % 13 : Nat) 16,
              finN ((idx * 2 + g) % 7 : Nat) 16, finN ((idx * 4 + 1) % 9 : Nat) 16,
              finN ((idx * 6 + g) % 11 : Nat) 16)
      let (mc, xc, mr, xr, mf) :=
        if m == 11 then match idx with
          | 0 => (F.nan, xc0, mr0, xr0, mf0)
          | 1 => (mc0, F.inf, mr0, xr0, mf0)
          | 2 => (mc0, xc0, F.ninf, xr0, mf0)
          | _ => (mc0, xc0, mr0, F.nan, mf0)
        else if m == 12 then (finN (-1) 4, finN 25 2, F.negZero, finN 100 1, finN (-33) 16)
        else if m == 51 then (F.negZero, F.negZero, F.negZero, F.negZero, F.negZero)
        else if m == 39 then
          let v := finN ([1,3,5,7,9,11][idx % 6]! : Nat) 32
          (v, v, v, v, v)
        else (mc0, xc0, mr0, xr0, mf0)
      ⟨if m == 34 && idx == 0 then "alpha_long_baseline_name_xxxxx"
       else if m == 38 && idx == 0 then "" else names[idx]!,
       if m == 34 && idx == 0 then 1234567 else (idx + g) % 3,
       noData, mc, xc, mr, xr, mf⟩)
  let summaryText := if m == 28 then s!"gate\né scored={nScoredField}"
    else s!"gate tasks={n} scored={nScoredField} call={g}"
  ⟨nScoredField == 0, nTasksField, nScoredField, perBaseline, violations,
   uniquenessBroken, taskGates, summaryText⟩

def auditVariants (m : Nat) (tasks : List STask) : VariantReport :=
  let n := tasks.length
  let aggregates : List Agg := if m == 32 then [] else
    let base := variantsList.zipIdx.map (fun (v, idx) =>
      let applicable0 := if idx >= 2 then n - n / 3 else n
      let applicable := if m == 21 then 0 else applicable0
      let attempted := if m == 43 then applicable - 1 else n
      let invalidReasons : List (String × Nat) :=
        if m == 20 && idx == 2 then [("pyramid", 2), ("empty", 1)]
        else if m == 20 && idx == 3 then [("pyramid", 1)]
        else if attempted > applicable then [("pyramid", attempted - applicable)]
        else []
      ⟨v, attempted, applicable, invalidReasons⟩)
    if m == 22 then base ++ [⟨"extra_variant", n, n, []⟩] else base
  let outcomes0 : List Outcome := variantsList.zipIdx.flatMap (fun (v, idx) =>
    tasks.zipIdx.map (fun (t, i) =>
      let applicable := m != 21 && !(idx >= 2 && i % 3 == 2)
      let cd0 : F := finN (((i * 3 + idx) % 9 : Int) - 4) 64
      let rd0 : F := finN (((i * 5 + idx * 2) % 11 : Int) - 5) 64
      let (cd1, rd1) := if m == 40 then (finN 25 8, finN (-3 * (i + 1 : Int)) 2)
                        else (cd0, rd0)
      let rd2 := if m == 23 && idx == 0 then finN 4 64 else rd1
      let rd3 := if m == 36 && idx == 0 && i == 0 then F.nan else rd2
      let cd2 := if m == 36 && idx == 0 && i == 1 then F.nan else cd1
      let (cd3, rd4) := if m == 48 && idx == 1 then (F.nan, F.nan) else (cd2, rd3)
      let (rd5, forceR) := if m == 24 && idx == 0 && i == 0 then (F.nan, true) else (rd4, false)
      let (cd4, forceC) := if m == 24 && idx == 0 && i == 1 then (F.inf, true) else (cd3, false)
      let idealOk := !(m == 16 && idx == 0 && i == 0)
        && !(m == 49 && idx == 0 && i == 0)
        && !(m == 19 && idx == 2 && i == 2)
        && !(m == 44 && ((idx == 0 && i == 0) || (idx == 1 && i == 1) || (idx == 3 && i == 0)))
      let reproven := !(m == 17 && idx == 1 && i == 1)
      let cheap : List String :=
        if m == 18 && idx == 2 && i == 0 then ["alpha"]
        else if m == 50 && idx == 0 && i == 2 then ["alpha", "beta", "gamma"]
        else if m == 19 && idx == 2 && i == 2 then ["alpha"]
        else []
      let prove := if m == 49 && idx == 0 && i == 0 then "not proven \"x\" y"
                   else if m == 17 && idx == 1 && i == 1 then "stalled"
                   else "proven"
      ⟨t.taskId, v, applicable, idealOk, reproven, cheap, prove, cd4, rd5, forceC, forceR⟩))
  let outcomes := if m == 33 && n > 0 then
      outcomes0 ++ [⟨tasks[0]!.taskId, "ghost", true, false, true, [], "proven",
                     finN 0 1, finN 0 1, false, false⟩]
    else outcomes0
  ⟨aggregates, outcomes⟩

def uncoveredKinds (m : Nat) : List String :=
  if m == 27 then ["adjacency_require", "percentage"] else []

-- BTreeMap census: sorted by UTF-8 bytes
def cmpBytes : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => if a == b then cmpBytes as bs else compare a b
def cmpStr (a b : String) : Ordering :=
  cmpBytes (a.toUTF8.toList.map (·.toNat)) (b.toUTF8.toList.map (·.toNat))
def insertCensus (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', v) :: rest =>
    match cmpStr k k' with
    | .eq => (k', v + 1) :: rest
    | .lt => (k, 1) :: (k', v) :: rest
    | .gt => (k', v) :: insertCensus k rest
def census (tasks : List STask) : List (String × Nat) :=
  tasks.foldl (fun acc t => t.rules.foldl (fun acc rule =>
    if rule.kind.startsWith "adjacency" then
      insertCensus s!"{rule.kind} direction={rule.get "direction"} radius={rule.get "radius"}" acc
    else acc) acc) []
def debugCensus (xs : List (String × Nat)) : String :=
  "{" ++ String.intercalate ", " (xs.map (fun (k, v) => s!"{debugStr k}: {v}")) ++ "}"

inductive Arg where | utf8 (s : String) | nonUtf8
deriving Repr, Inhabited

def argsets : List (List Arg) := [
  [.utf8 "3", .utf8 "5"], [.utf8 "6", .utf8 "7"], [],
  [.utf8 "1"], [.utf8 "120"], [.utf8 "2", .utf8 "0"],
  [.utf8 "+5", .utf8 "+7"], [.utf8 "05", .utf8 "007"],
  [.utf8 "2", .utf8 "18446744073709551615"],
  [.utf8 "abc"], [.utf8 "0"], [.utf8 "100001"], [.utf8 "-1"],
  [.utf8 "2", .utf8 "xyz"], [.utf8 "2", .utf8 "5", .utf8 "extra"],
  [.utf8 ""], [.utf8 " 5"], [.utf8 "5 "], [.utf8 "+0"],
  [.utf8 "18446744073709551616"], [.utf8 "2", .utf8 "18446744073709551616"],
  [.utf8 "99999999999999999999999999"], [.utf8 "é"], [.utf8 "\"x\""],
  [.nonUtf8], [.utf8 "5", .nonUtf8], [.utf8 "100000", .utf8 "9"]
]

structure SResult where
  exit : Nat
  stdout : String
  stderr : String
  calls : List String
deriving Repr, Inhabited

def joinLines (xs : List String) : String :=
  String.join (xs.map (· ++ "\n"))

def idsOf (tasks : List STask) : String :=
  String.intercalate "," (tasks.map (·.taskId))

def runMain (m : Nat) (args : List Arg) : SResult :=
  let utf8Args : Option (List String) := args.foldr (fun a acc =>
    match a, acc with
    | .utf8 s, some ss => some (s :: ss)
    | _, _ => none) (some [])
  match utf8Args with
  | none => ⟨2, "", "shortcut_gate_measure: argument is not valid UTF-8\n", []⟩
  | some argStrs =>
  match parseArgs argStrs with
  | .error e => ⟨2, "", s!"shortcut_gate_measure: {e}\n", []⟩
  | .ok (count, seed) =>
    let calls1 := [s!"generate seed={seed} count={count} reject=false call=0"]
    match genBatch m seed count false 0 with
    | .error e => ⟨1, "", s!"shortcut_gate_measure: diverse batch failed: {e}\n", calls1⟩
    | .ok batch =>
      let shortfall1 := batch.requested - batch.tasks.length
      let gate := gateBatch m 0 batch.tasks
      let header := padRight "baseline" 26 ++ " " ++ padLeft "solves" 6 ++ " " ++
        padLeft "mean_content" 12 ++ " " ++ padLeft "max_content" 12 ++ " " ++
        padLeft "mean_rules" 12 ++ " " ++ padLeft "max_rules" 12 ++ " " ++
        padLeft "mean_contentful" 14
      let violLines := if gate.violations.isEmpty then [violationsNoneLine gate]
        else gate.violations.map (fun (tid, b) => s!"VIOLATION task={tid} baseline={b}")
      let uniqLines := if gate.uniquenessBroken.isEmpty then [uniquenessNoneLine gate]
        else gate.uniquenessBroken.map (fun (tid, b) => s!"UNIQUENESS BROKEN task={tid} baseline={b}")
      let variants := auditVariants m batch.tasks
      let aggLines := variants.aggregates.flatMap (fun a =>
        a.summary :: a.invalidReasons.map (fun (reason, n) => s!"  inapplicable x{n}: {reason}"))
      let failureOutcomes := variants.outcomes.filter (fun o =>
        o.applicable && (!o.idealOk || !o.reproven || !o.cheapSolves.isEmpty))
      let failures := failureOutcomes.length
      let issueLines := failureOutcomes.map (fun o =>
        s!"VARIANT ISSUE task={o.taskId} variant={o.variant} ideal_ok={o.idealOk} prove={o.proveStatus} cheap_solves={debugStrList o.cheapSolves}")
      let lines1 : List String :=
        [s!"batch: requested={count} issued={batch.tasks.length} shortfall={shortfall1} seed={seed} gen_elapsed=0.00s",
         batch.reportText, "", "== anti-shortcut admission gate (cheap baselines) ==",
         gate.summaryText, header]
        ++ gate.perBaseline.map baselineRow
        ++ violLines ++ uniqLines ++ nearMissLines gate
        ++ ["gate_elapsed=0.00s", "", "== variant drop (relabel / mirror_h / transpose / rotate90) =="]
        ++ aggLines ++ issueLines
        ++ [s!"{variantIssuesLine failures variants}; variant_elapsed=0.00s"]
        ++ largestJumpLines variants
        ++ [s!"adjacency census: {debugCensus (census batch.tasks)}"]
      let calls2 := calls1 ++ [s!"shortfall={shortfall1}", "report.summary",
        s!"gate_batch ids={idsOf batch.tasks} call=0", "gate.summary",
        s!"audit ids={idsOf batch.tasks}"]
        ++ variants.aggregates.map (fun a => s!"aggregate.summary {a.variant}")
        ++ [s!"generate seed={seed} count={count} reject=true call=1"]
      match genBatch m seed count true 1 with
      | .error e => ⟨1, joinLines lines1,
          s!"shortcut_gate_measure: diverse batch failed: {e}\n", calls2⟩
      | .ok enforced =>
        let enforcedGate := gateBatch m 1 enforced.tasks
        let shortfall2 := enforced.requested - enforced.tasks.length
        let lines2 : List String :=
          ["", "== admission enforced at generation (reject_cheap_solved) ==",
           s!"attempted={enforced.stats.attempted} issued={enforced.tasks.length} shortfall={shortfall2} rejected_shortcut={enforced.stats.rejectedShortcut} rejected_unproven={enforced.stats.rejectedUnproven} dup={enforced.stats.rejectedDuplicate} near_dup={enforced.stats.rejectedNearDuplicate} accounting_ok={enforced.stats.ok} elapsed=0.00s",
           enforcedGate.summaryText,
           s!"uncovered_rule_kinds={debugStrList (uncoveredKinds m)}",
           enforced.reportText,
           "total_elapsed=0.00s"]
        let calls3 := calls2 ++ [s!"gate_batch ids={idsOf enforced.tasks} call=1",
          s!"shortfall={shortfall2}", s!"accounting_ok={enforced.stats.ok}",
          "gate.summary", s!"uncovered ids={idsOf enforced.tasks}", "report.summary"]
        ⟨0, joinLines (lines1 ++ lines2), "", calls3⟩

-- ===== theorems / refutations =====
instance : DecidableEq (Except String (Nat × Nat)) := fun
  | .error a, .error b => if h : a = b then isTrue (by rw [h])
      else isFalse (fun h' => h (Except.error.inj h'))
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h])
      else isFalse (fun h' => h (Except.ok.inj h'))
  | .error _, .ok _ => isFalse (fun h' => by cases h')
  | .ok _, .error _ => isFalse (fun h' => by cases h')
theorem thm_parse_defaults : parseArgs [] = .ok (120, 20261218) := by decide
theorem thm_parse_valid : parseArgs ["2", "5"] = .ok (2, 5) := by decide
theorem thm_parse_plus : parseArgs ["+5", "+7"] = .ok (5, 7) := by decide
theorem thm_parse_max_seed : parseArgs ["2", "18446744073709551615"] = .ok (2, 18446744073709551615) := by decide
theorem thm_fmt_none : fmtOpt none 4 0 = "no_data" := by decide
theorem thm_fmt_nan : fmtOpt (some .nan) 4 0 = "no_data" := by decide
theorem thm_fmt_inf : fmtOpt (some .inf) 4 12 = "     no_data" := by decide
theorem thm_fmt_half : fmtOpt (some (.fin 1 2)) 4 0 = "0.5000" := by decide
theorem thm_fmt_tie_even : fmtOpt (some (.fin 1 32)) 4 0 = "0.0312" := by decide
theorem thm_fmt_tie_odd : fmtOpt (some (.fin 3 32)) 4 0 = "0.0938" := by decide
theorem thm_fmt_neg_zero : fmtOpt (some .negZero) 4 0 = "-0.0000" := by decide
theorem thm_fmt_prec6 : fmtOpt (some (.fin (-5) 64)) 6 0 = "-0.078125" := by decide
theorem thm_fmt_width : fmtOpt (some (.fin 25 2)) 4 12 = "     12.5000" := by decide
theorem thm_debug_escape : debugStr "\"x\"" = "\"\\\"x\\\"\"" := by decide
theorem thm_viol_nodata :
    violationsNoneLine ⟨true, 0, 0, [], [], [], [], ""⟩ =
    "violations: no_data (scored_tasks=0/0; no task was scored, so no violation claim)" := by decide
theorem thm_viol_partial :
    violationsNoneLine ⟨false, 2, 1, [], [], [], [], ""⟩ =
    "violations: none among scored (scored_tasks=1/2; no cheap baseline solves any scored task exactly)" := by decide
theorem thm_uniq_full :
    uniquenessNoneLine ⟨false, 3, 3, [], [], [], [], ""⟩ = "uniqueness_broken: none" := by decide
theorem thm_variant_issues_zero_applicable :
    variantIssuesLine 0 ⟨[⟨"relabel", 3, 0, []⟩], []⟩ =
    "variant issues named above: no_data (applicable=0/3; 0 failures over no applicable variant is not a pass)" := by decide
theorem thm_census_empty : census [] = [] := by decide
theorem thm_cmp_nan : cmpOptF (some .nan) (some (.fin 1 2)) = none := by decide
theorem thm_cmp_none_lt : cmpOptF none (some .nan) = some .lt := by decide
theorem thm_opt_nonfinite : optOf false .inf false = none := by decide
theorem thm_opt_force : optOf true .nan true = some .nan := by decide
theorem thm_baseline_row_nodata :
    baselineRow ⟨"alpha", 0, true, .nan, .nan, .nan, .nan, .nan⟩ =
    "alpha                           0      no_data      no_data      no_data      no_data        no_data" := by decide

theorem refute_count_zero_accepted : ¬ (parseArgs ["0"] = .ok (0, 20261218)) := by decide
theorem refute_seed_negative_accepted : ¬ (parseArgs ["2", "-1"] = .ok (2, 0)) := by decide
theorem refute_leading_space_accepted : ¬ (parseArgs [" 5"] = .ok (5, 20261218)) := by decide
theorem refute_overflow_wraps : ¬ (parseArgs ["18446744073709551616"] = .ok (0, 20261218)) := by decide
theorem refute_count_too_large : ¬ (parseArgs ["100001"] = .ok (100001, 20261218)) := by decide
theorem refute_extra_arg_ignored : ¬ (parseArgs ["2", "5", "extra"] = .ok (2, 5)) := by decide
theorem refute_fmt_nan_prints_nan : ¬ (fmtOpt (some .nan) 4 0 = "NaN") := by decide
theorem refute_fmt_tie_half_up : ¬ (fmtOpt (some (.fin 1 32)) 4 0 = "0.0313") := by decide
theorem refute_neg_zero_unsigned : ¬ (fmtOpt (some .negZero) 4 0 = "0.0000") := by decide
theorem refute_viol_nodata_claims_none :
    ¬ (violationsNoneLine ⟨true, 0, 0, [], [], [], [], ""⟩ =
       "violations: none (no cheap baseline solves any task exactly)") := by decide
theorem refute_variant_issues_zero_is_pass :
    ¬ (variantIssuesLine 0 ⟨[⟨"relabel", 3, 0, []⟩], []⟩ =
       "variant issues named above: 0") := by decide
theorem refute_debug_list_unquoted :
    ¬ (debugStrList ["alpha", "beta"] = "[alpha, beta]") := by decide
theorem refute_debug_list_empty_nonempty :
    ¬ (debugStrList [] = "[\"alpha\"]") := by decide
theorem refute_parse_empty_count : ¬ (parseArgs [""] = .ok (120, 20261218)) := by decide
theorem refute_opt_inf_some : ¬ (optOf false .inf false = some .inf) := by decide

#print axioms thm_parse_defaults
#print axioms thm_parse_valid
#print axioms thm_parse_plus
#print axioms thm_parse_max_seed
#print axioms thm_fmt_none
#print axioms thm_fmt_nan
#print axioms thm_fmt_inf
#print axioms thm_fmt_half
#print axioms thm_fmt_tie_even
#print axioms thm_fmt_tie_odd
#print axioms thm_fmt_neg_zero
#print axioms thm_fmt_prec6
#print axioms thm_fmt_width
#print axioms thm_debug_escape
#print axioms thm_viol_nodata
#print axioms thm_viol_partial
#print axioms thm_uniq_full
#print axioms thm_variant_issues_zero_applicable
#print axioms thm_census_empty
#print axioms thm_cmp_nan
#print axioms thm_cmp_none_lt
#print axioms thm_opt_nonfinite
#print axioms thm_opt_force
#print axioms thm_baseline_row_nodata
#print axioms refute_count_zero_accepted
#print axioms refute_seed_negative_accepted
#print axioms refute_leading_space_accepted
#print axioms refute_overflow_wraps
#print axioms refute_count_too_large
#print axioms refute_extra_arg_ignored
#print axioms refute_fmt_nan_prints_nan
#print axioms refute_fmt_tie_half_up
#print axioms refute_neg_zero_unsigned
#print axioms refute_viol_nodata_claims_none
#print axioms refute_variant_issues_zero_is_pass
#print axioms refute_debug_list_unquoted
#print axioms refute_debug_list_empty_nonempty
#print axioms refute_parse_empty_count
#print axioms refute_opt_inf_some
