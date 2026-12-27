-- Lean mirror of axes_dump.rs segment own logic + stub oracle spec
-- (next29 team2-binding; spec sealed in PREREG.md).
namespace Ax

structure St where
  mode : Nat
  out : Array String
  calls : Array String
deriving Inhabited

abbrev M := ExceptT String (StateM St)

def getMode : M Nat := do return (← get).mode
def logCall (s : String) : M Unit :=
  modify fun st => { st with calls := st.calls.push s }
def emitLine (s : String) : M Unit :=
  modify fun st => { st with out := st.out.push s }

def esc (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\n" "\\n"

def dbgStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => String.singleton c) ++ "\""

def unwrapRes {α : Type} : Except String α → M α
  | .ok a => return a
  | .error e => throw s!"called `Result::unwrap()` on an `Err` value: {dbgStr e}"

def expectOpt {α : Type} (msg : String) : Option α → M α
  | some a => return a
  | none => throw msg

def unwrapOpt {α : Type} : Option α → M α
  | some a => return a
  | none => throw "called `Option::unwrap()` on a `None` value"

def assertEqStr (l r : String) : M Unit :=
  if l == r then return ()
  else throw s!"assertion `left == right` failed\n  left: {dbgStr l}\n right: {dbgStr r}"

def assertNeStr (l r : String) : M Unit :=
  if l != r then return ()
  else throw s!"assertion `left != right` failed\n  left: {dbgStr l}\n right: {dbgStr r}"

-- segment pure helpers (js is oracle json_str, mode-dependent)
def js (mode : Nat) (s : String) : String :=
  if mode == 1 then s
  else "\"" ++ String.join (s.toList.map fun c =>
    match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => if c.toNat < 0x20 then
        "\\u" ++ String.ofList (List.replicate (4 - (Nat.toDigits 16 c.toNat).length) '0'
          ++ Nat.toDigits 16 c.toNat)
      else String.singleton c) ++ "\""

def arrStr (mode : Nat) (items : List String) : String :=
  "[" ++ String.intercalate ", " (items.map (js mode)) ++ "]"

def arrJson (items : List String) : String :=
  "[" ++ String.intercalate ", " items ++ "]"

def bboxJson (b : Int × Int × Int × Int) : String :=
  s!"[{b.1}, {b.2.1}, {b.2.2.1}, {b.2.2.2}]"

def fmtQ (q : Int) : String :=
  let sign := if q < 0 then "-" else ""
  let a := q.natAbs
  let frac := match a % 4 with | 0 => "" | 1 => ".25" | 2 => ".5" | _ => ".75"
  s!"{sign}{a / 4}{frac}"

def mutant (rows : List String) : String :=
  match rows with
  | [] => ""
  | first :: rest =>
    match first.toList with
    | [] => String.intercalate "\n" rows
    | c0 :: cs =>
      let flipped := if c0 == '.' then '#' else '.'
      String.intercalate "\n" ((String.ofList (flipped :: cs)) :: rest)

-- oracle data shapes
abbrev Cells := List (List (Option String))

def patternCells (seed w h : Nat) : Cells :=
  (List.range h).map fun r => (List.range w).map fun c =>
    if (r + c + seed) % 2 == 0 then some "#" else none

def rowsAsText (cells : Cells) : List String :=
  cells.map fun row => String.join (row.map fun c =>
    match c with | none => "." | some s => s)

structure Task where
  taskId : String
  seed : Nat
  width : Nat
  height : Nat
  shapeKind : String
  symbolMode : String
  allowedSymbols : List String
  allowedColors : List String
  rules : List String
  idealCells : Cells
  description : String
  prompt : String
  uniq : Bool
deriving Inhabited

def makeTask (mode : Nat) (tag : String) (seed w h : Nat) : Task where
  taskId := s!"{tag}-{seed}"
  seed := seed
  width := w
  height := h
  shapeKind := s!"rect-{tag}"
  symbolMode := s!"sym-{tag}"
  allowedSymbols := ["#", "."]
  allowedColors := ["red", "blue"]
  rules := [s!"rule-{tag}-a", s!"rule-{tag}-b"]
  idealCells := patternCells seed w h
  description := s!"desc {tag} {seed}"
  prompt := s!"prompt {tag} {seed}\nline2"
  uniq := mode != 50

def taskJson (mode : Nat) (t : Task) : String :=
  "{\"task_id\": " ++ js mode t.taskId
  ++ ", \"seed\": " ++ toString t.seed
  ++ ", \"width\": " ++ toString t.width
  ++ ", \"height\": " ++ toString t.height
  ++ ", \"shape_kind\": " ++ js mode t.shapeKind
  ++ ", \"symbol_mode\": " ++ js mode t.symbolMode
  ++ ", \"allowed_symbols\": " ++ arrStr mode t.allowedSymbols
  ++ ", \"allowed_colors\": " ++ arrStr mode t.allowedColors
  ++ ", \"rules\": " ++ arrJson (t.rules.map (js mode))
  ++ ", \"ideal_rows\": " ++ arrStr mode (rowsAsText t.idealCells)
  ++ ", \"description\": " ++ js mode t.description
  ++ ", \"prompt\": " ++ js mode t.prompt
  ++ ", \"unique\": " ++ toString t.uniq ++ "}"

def emitStr (mode : Nat) (case data : String) : String :=
  "{\"case\": " ++ js mode case ++ ", \"data\": " ++ data ++ "}"

def emit (case data : String) : M Unit := do
  let mode ← getMode
  emitLine (emitStr mode case data)

-- axes oracle
structure AxesResult where
  verdictV : Bool
  seed : Int
  relationResults : List Bool

def axesResultJson (r : AxesResult) : String :=
  s!"\{\"verdict\": {r.verdictV}, \"seed\": {r.seed}}"

structure AxesTask where
  task : Task
  seed : Int
  plainIdealRows : List String
  answerBbox : Int × Int × Int × Int
  segmentBboxes : List (Int × Int × Int × Int)
  frameBbox : Option (Int × Int × Int × Int)

def genAxesTask (seed : Int) : M (Except String AxesTask) := do
  let mode ← getMode
  logCall s!"generate_axes_task({seed},false)"
  if mode == 2 && seed == 3 then return .error "stub axes seed 3"
  let w := 4 + (seed % 3).toNat
  let h := 3 + (seed % 2).toNat
  return .ok {
    task := makeTask mode "axes" seed.toNat w h
    seed := seed
    plainIdealRows := ["#..#", ".##.", "#..#"]
    answerBbox := (0, 0, w, h)
    segmentBboxes := [(0, 0, 1, 1), (1, 1, 2, 2)]
    frameBbox := if seed % 2 == 0 && mode != 49
      then some (-1, -1, (w : Int) + 1, (h : Int) + 1) else none }

def verifyAxes (t : AxesTask) (ans : String) : M AxesResult := do
  let mode ← getMode
  logCall s!"verify_axes_answer(seed={t.seed},ans={esc ans})"
  let perfect := ans == String.intercalate "\n" t.plainIdealRows
  let v := if mode == 3 && perfect then false
    else if mode == 4 && !perfect then true else perfect
  let rel := if mode == 4 && !perfect then [true, true, true]
    else [perfect, true, perfect]
  return { verdictV := v, seed := t.seed, relationResults := rel }

def axisSummary (t : AxesTask) : M String := do
  logCall s!"axis_summary(seed={t.seed})"
  return s!"\{\"seed\": {t.seed}, \"rows\": 3}"

def parameterSpace : M String := do
  let mode ← getMode
  logCall "parameter_space_size()"
  return s!"\{\"axes\": {if mode == 5 then 29 else 30}, \"scripts\": 3}"

def listScripts : M (List String) := do
  let mode ← getMode
  logCall "list_scripts()"
  return if mode == 6 then [] else ["arabic", "latin", "digits"]

def findGlyph (ch : String) : M (Except String (String × List String)) := do
  let mode ← getMode
  logCall s!"find_glyph({esc ch})"
  if mode == 7 && ch == "ß" then return .error "stub glyph ß"
  let script := match ch with
    | "Ä" | "ä" | "ß" | "a" => "latin"
    | "ي" => "arabic"
    | "5" => "digits"
    | "-" | "+" => "punct"
    | _ => "space"
  return .ok (script, ["##", "#."])

def autoSegments (text : String) : M (Except String (List (String × String))) := do
  let mode ← getMode
  logCall s!"auto_segments({esc text})"
  if mode == 8 then return .ok []
  return .ok [("arabic", "سلام"), ("latin", "Ähre"), ("digits", "42"), ("punct", "?!")]

def distinctness (n : Nat) (s : Int) : M (Except String String) := do
  let mode ← getMode
  logCall s!"distinctness_battery({n},{s})"
  if mode == 9 then return .error "stub distinctness"
  return .ok s!"\{\"n\": {n}, \"distinct\": {n}}"

-- propagation wrapper (segment) + oracle
def genPropagation (family : String) (seed size : Nat) :
    M (Except String (Option Task)) := do
  let mode ← getMode
  logCall s!"generate_propagation_task(family={esc family},seed=Some({seed}),w=Some({size}),h=Some({size}))"
  if mode == 10 && family == "tiling" then return .ok none
  if mode == 11 && family == "symmetry" then
    return .error "stub propagation symmetry"
  return .ok (some (makeTask mode family seed size size))

def propagation (family : String) (seed size : Nat) : M Task := do
  let r ← genPropagation family seed size
  let o ← unwrapRes r
  expectOpt "propagation task" o

structure Permuted where
  task : Task
  colorMap : List (String × String)
  symbolMap : List (String × String)
  variantIdealVerdict : Bool
  originalAnswerVerdict : Bool
  originalCellsMatching : Int
  cellsChanged : Int
  params : String

def permuteTask (t : Task) (pseed : Int) : M (Except String Permuted) := do
  let mode ← getMode
  logCall s!"permute_task(task={t.taskId},pseed={pseed})"
  if mode == 12 then return .error "stub permute"
  let dev := mode == 13
  return .ok {
    task := { t with taskId := s!"{t.taskId}-perm{pseed}", prompt := t.prompt ++ " permuted" }
    colorMap := if dev then [] else [("red", "blue"), ("blue", "red")]
    symbolMap := if dev then [] else [("#", "@"), (".", "%")]
    variantIdealVerdict := !dev
    originalAnswerVerdict := dev
    originalCellsMatching := (t.width : Int) + pseed
    cellsChanged := 2
    params := s!"\{\"pseed\": {pseed}}" }

-- semantic oracle
structure SemTask where
  task : Task
  symbol : String
  dotSymbol : Option String
  internalDot : Option String
  idealCells : Cells
deriving Inhabited

def semCells : Cells :=
  [[some "fill", some "dot-tok", none, some "fill"],
   [some "dot-tok", none, some "fill", none],
   [none, some "fill", some "dot-tok", some "fill"]]

def plainRowsOf (sem : SemTask) : List String :=
  sem.idealCells.map fun row => String.join (row.map fun c =>
    match c with
    | none => "."
    | some b => if some b == sem.internalDot
        then sem.dotSymbol.getD "." else sem.symbol)

def semPlainRows (sem : SemTask) : M (List String) := do
  logCall s!"semantic_plain_rows(task={sem.task.taskId})"
  return plainRowsOf sem

def genArithmetic : M (Except String SemTask) := do
  let mode ← getMode
  logCall "generate_arithmetic_task(47,38,+,seed=5,scale=Some(1))"
  if mode == 14 then return .error "stub arithmetic"
  return .ok {
    task := makeTask mode "arith" 5 5 4
    symbol := "#"
    dotSymbol := if mode == 47 then none else some "o"
    internalDot := some "dot-tok"
    idealCells := semCells }

def genGlyph : M (Except String SemTask) := do
  let mode ← getMode
  logCall "generate_glyph_task(ي,seed=5,scale=Some(1))"
  if mode == 15 then return .error "stub glyph task"
  return .ok {
    task := makeTask mode "glyph" 5 5 4
    symbol := "G"
    dotSymbol := some "g"
    internalDot := some "dot-tok"
    idealCells := semCells }

def arithmetic : M SemTask := do unwrapRes (← genArithmetic)
def glyphSem : M SemTask := do unwrapRes (← genGlyph)

-- composed / nested
structure Composed where
  task : Task
  params : String
  sem : SemTask
  coupling : String

def composeSem (sem : SemTask) (coupling : String) (rx ry : Nat) :
    M (Except String Composed) := do
  let mode ← getMode
  logCall s!"compose_semantic(task={sem.task.taskId},coupling={esc coupling},rx={rx},ry={ry},flag=false)"
  if mode == 16 then return .error "stub compose"
  return .ok {
    task := makeTask mode s!"composed-{coupling}" sem.task.seed (rx * 4) (ry * 3)
    params := s!"\{\"coupling\": \"{coupling}\", \"rx\": {rx}, \"ry\": {ry}}"
    sem := sem, coupling := coupling }

def composedScore (c : Composed) (ans : String) : M String := do
  let mode ← getMode
  logCall s!"composed_score(coupling={c.coupling},ans={esc ans})"
  let perfect := ans == String.intercalate "\n" (plainRowsOf c.sem)
  let v := if mode == 17 && perfect then false else perfect
  return s!"\{\"verdict\": {v}, \"coupling\": \"{c.coupling}\"}"

-- segment composed_plain_rows
def composedPlainRows (c : Composed) : M (List String) := do
  let sem := c.sem
  let mut rows : List String := []
  for row in c.sem.idealCells do
    let mut s := ""
    for cell in row do
      match cell with
      | none => s := s ++ "."
      | some b =>
        if some b == sem.internalDot then
          s := s ++ (← unwrapOpt sem.dotSymbol)
        else s := s ++ sem.symbol
    rows := rows ++ [s]
  return rows

structure Nested where
  task : Task
  params : String
  finalSymbol : String
  finalDot : Option String
  idealCells : Cells
  transforms : List String

def internalToken (s : String) : M (Except String String) := do
  let mode ← getMode
  logCall s!"internal_token({esc s})"
  if mode == 48 then return .error "stub internal token"
  return .ok s!"tok:{s}"

def nestedPlainOf (n : Nested) : List String :=
  n.idealCells.map fun row => String.join (row.map fun c =>
    match c with
    | none => "."
    | some b => if (n.finalDot.map fun d => s!"tok:{d}") == some b
        then n.finalDot.getD n.finalSymbol else n.finalSymbol)

def nestedScore (n : Nested) (ans : String) : M String := do
  logCall s!"nested_score(transforms={String.intercalate "," n.transforms},ans={esc ans})"
  let perfect := ans == String.intercalate "\n" (nestedPlainOf n)
  return s!"\{\"verdict\": {perfect}}"

def nestedSem (sem : SemTask) (transforms : List String)
    (relabel : Option (List (String × String))) :
    M (Except String Nested) := do
  let mode ← getMode
  let mapStr := match relabel with
    | none => "none"
    | some m => String.intercalate "," (m.map fun (kv : String × String) => s!"{kv.1}>{kv.2}")
  logCall s!"nested_semantic(task={sem.task.taskId},transforms={String.intercalate "," transforms},map={mapStr},flag=false)"
  if mode == 18 then return .error "stub nested"
  let finalSymbol := match relabel with
    | some ((_, v) :: _) => v | _ => sem.symbol
  let finalDot := if mode == 19 then none else match relabel with
    | some (_ :: (_, v) :: _) => some v | _ => sem.dotSymbol
  let dotForCells := match relabel with
    | some (_ :: (_, v) :: _) => v
    | _ => sem.dotSymbol.getD "-"
  let cells := sem.idealCells.map fun row => row.map fun c =>
    match c with
    | none => none
    | some b => if some b == sem.internalDot
        then some s!"tok:{dotForCells}" else some s!"tok:{finalSymbol}"
  return .ok {
    task := makeTask mode "nested" sem.task.seed 5 4
    params := s!"\{\"transforms\": \"{String.intercalate "," transforms}\"}"
    finalSymbol := finalSymbol, finalDot := finalDot,
    idealCells := cells, transforms := transforms }

-- segment nested_plain_rows (internal_token per Some cell)
def nestedPlainRows (n : Nested) : M (List String) := do
  let mut rows : List String := []
  for row in n.idealCells do
    let mut s := ""
    for cell in row do
      match cell with
      | none => s := s ++ "."
      | some b =>
        let dotInternal ← (match n.finalDot with
          | some d => do
            let tok ← unwrapRes (← internalToken d)
            return (some tok : Option String)
          | none => return (none : Option String) : M (Option String))
        if some b == dotInternal then
          s := s ++ (← unwrapOpt n.finalDot)
        else s := s ++ n.finalSymbol
    rows := rows ++ [s]
  return rows

-- bundle
structure BundleItem where
  family : String
  attempts : Nat
  task : Task
deriving Inhabited

structure Bundle where
  items : List BundleItem
  params : String

def bundleFamilies (b : Bundle) : List String :=
  b.items.foldl (fun acc i => if acc.contains i.family then acc else acc ++ [i.family]) []

def genBundle (k : Int) (seed : Nat) : M (Except String Bundle) := do
  let mode ← getMode
  logCall s!"generate_bundle(k={k},seed={seed},w=9,h=9,opt=None)"
  if mode == 20 then return .error "stub bundle"
  let fams := ["symmetry", "tiling", "pyramid"]
  let items := if mode == 21 then [] else
    (List.range k.toNat).map fun i =>
      let fam := fams[i % 3]!
      { family := fam, attempts := i + 1,
        task := makeTask mode fam (seed + i) 5 5 }
  return .ok { items := items, params := s!"\{\"k\": {k}, \"seed\": {seed}}" }

def scoreBundle (b : Bundle) (answers : List Cells) : M (Except String String) := do
  let mode ← getMode
  let perfect := (b.items.zip answers).filter
    (fun p => p.2 == p.1.task.idealCells) |>.length
  logCall s!"score_bundle(perfect={perfect},total={b.items.length},answers={answers.length})"
  if mode == 22 then return .error "stub score bundle"
  return .ok s!"\{\"perfect\": {perfect}, \"total\": {b.items.length}, \"verdict\": {perfect == b.items.length}}"

def fluctuationQ (mode : Nat) (qs : List Int) : Int × Int × Int × Int × Int :=
  let len : Int := qs.length
  let meanQ := qs.sum / len
  let minQ := qs.foldl min (qs.headD 0)
  let maxQ := qs.foldl max (qs.headD 0)
  let varQ := (qs.map fun q => (q - meanQ) * (q - meanQ)).sum / (len * 4)
  let stdevQ : Int := Nat.sqrt varQ.toNat
  let d : Int := if mode == 24 then 1 else 0
  (meanQ + d, minQ + d, stdevQ + d, varQ + d, (maxQ - minQ) + d)

def fluctuation (qs : List Int) :
    M (Except String (Int × Int × Int × Int × Int)) := do
  let mode ← getMode
  logCall s!"fluctuation_stats(qs={String.intercalate "," (qs.map toString)})"
  if mode == 23 then return .error "stub fluctuation"
  return .ok (fluctuationQ mode qs)

structure Primed where
  task : Task
  decoyCells : Cells
  decoyVerdict : Bool
  decoyDistance : Nat
  params : String

def primeTask (t : Task) (pseed : Nat) : M (Except String Primed) := do
  let mode ← getMode
  logCall s!"prime_task(task={t.taskId},pseed={pseed},opt=None)"
  if mode == 25 then return .error "stub prime"
  return .ok {
    task := { t with taskId := s!"{t.taskId}-primed" }
    decoyCells := (List.range t.height).map fun _ =>
      (List.range t.width).map fun _ => none
    decoyVerdict := false, decoyDistance := 3
    params := s!"\{\"pseed\": {pseed}}" }

structure PrimedSem where
  sem : SemTask
  wrongAnswer : String
  wrongDistance : Nat
  params : String

def primeSem (sem : SemTask) (wrong : String) :
    M (Except String PrimedSem) := do
  let mode ← getMode
  logCall s!"prime_semantic_task(task={sem.task.taskId},wrong={esc wrong})"
  if mode == 26 then return .error "stub prime semantic"
  return .ok {
    sem := { sem with task := { sem.task with
      prompt := sem.task.prompt ++ " primed" } }
    wrongAnswer := wrong, wrongDistance := 2
    params := s!"\{\"wrong\": \"{esc wrong}\"}" }

-- checksum
structure Checksum where
  totalFilled : Nat
  perRow : List Nat

def checksumOfCells (cells : Cells) : Checksum where
  totalFilled := (cells.map fun r => (r.filter Option.isSome).length).sum
  perRow := cells.map fun r => (r.filter Option.isSome).length

def checksumCanonical (c : Checksum) : String :=
  s!"COUNT {c.totalFilled}\nROWS {String.intercalate "," (c.perRow.map toString)}"

def checksumOfDrawing (cells : Cells) : M Checksum := do
  let c := checksumOfCells cells
  logCall s!"checksum_of_drawing(filled={c.totalFilled})"
  return c

def formatChecksum (c : Checksum) : M String := do
  let mode ← getMode
  logCall s!"format_checksum(total={c.totalFilled})"
  return if mode == 27 then "COUNT 999\nROWS 9,9" else checksumCanonical c

def verifyChecksum (sem : SemTask) (ans : String) : M String := do
  let mode ← getMode
  logCall s!"verify_semantic_with_checksum(task={sem.task.taskId},ans={esc ans})"
  let expected := String.intercalate "\n" (plainRowsOf sem) ++ "\n"
    ++ checksumCanonical (checksumOfCells sem.idealCells)
  let v := if mode == 28 then true else ans == expected
  return s!"\{\"verdict\": {v}, \"len\": {ans.utf8ByteSize}}"

def measureDetection (cells : Cells) : M (Nat × Nat) := do
  let mode ← getMode
  let filled := (checksumOfCells cells).totalFilled
  logCall s!"measure_single_cell_detection(filled={filled},sym=Some(\"@\"))"
  return (filled, if mode == 29 then 0 else filled)

def detectionJson (d : Nat × Nat) : M String := do
  logCall s!"detection_stats_json(cells={d.1},detected={d.2})"
  return s!"\{\"cells\": {d.1}, \"detected\": {d.2}}"

def addSelfVerif (p : String) (n : Nat) : M String := do
  let mode ← getMode
  logCall s!"add_self_verification_to_prompt(p={esc p},n={n})"
  return if mode == 30 then s!"{p} [no verify]" else s!"{p} [verify {n}]"

def genAuditCandidates : M (Except String Nat) := do
  let mode ← getMode
  logCall "generate_audit_candidates(1,pyramid,5,1)"
  if mode == 31 then return .error "stub audit candidates"
  return .ok 3

def selectByAudit (n : Nat) (thresholdQ : Int) :
    M (Except String (String × String)) := do
  let mode ← getMode
  logCall s!"select_by_audit(n={n},threshold_q={thresholdQ},flag=false)"
  if mode == 32 then return .error "stub select audit"
  return .ok (s!"\{\"selected\": 2, \"threshold\": {fmtQ thresholdQ}}",
    s!"\{\"threshold\": {fmtQ thresholdQ}}")

def freshness (family : String) (seeds : List Int) :
    M (Except String String) := do
  let mode ← getMode
  logCall s!"estimate_freshness_battery(family={esc family},seeds={String.intercalate "," (seeds.map toString)},w=5,h=5)"
  if mode == 33 then return .error "stub freshness"
  return .ok s!"\{\"family\": \"{esc family}\", \"seeds\": {seeds.length}}"

-- planning
structure PlanTask where
  seed : Int
  band : String
  n : Nat
  prompt : String
  reference : String

def planJson (t : PlanTask) : String :=
  s!"\{\"seed\": {t.seed}, \"band\": \"{t.band}\", \"n\": {t.n}}"

def planNew (seed : Int) : M Unit := logCall s!"PlanningTaskGenerator::new({seed})"

def planNext (seed : Int) (band : String) (n : Nat) :
    M (Except String PlanTask) := do
  let mode ← getMode
  logCall s!"next_task(seed={seed},band={esc band},n={n})"
  if mode == 34 && band == "medium" then
    return .error "stub planning medium"
  return .ok {
    seed := seed
    band := band
    n := n
    prompt := s!"plan {seed} {band}"
    reference := s!"ref {seed} {band}" }

def scorePlanning (ans : String) (t : PlanTask) : M String := do
  let mode ← getMode
  logCall s!"score_planning(ans={esc ans},seed={t.seed},band={t.band})"
  let perfect := ans == t.reference
  let v := if mode == 35 && perfect then false else perfect
  return s!"\{\"verdict\": {v}, \"len\": {ans.utf8ByteSize}}"

def spearmanQ (mode : Nat) : Option Int :=
  if mode == 36 then none else some (-3)

def spearman : M (Option Int) := do
  let mode ← getMode
  logCall "spearman(len_a=4,len_b=4)"
  return spearmanQ mode

-- levels
def bandOf (mode w : Nat) : String :=
  if mode == 37 then "huge"
  else if w <= 4 then "small" else if w <= 6 then "medium" else "large"

def difficultyBand (w h : Nat) : M String := do
  let mode ← getMode
  logCall s!"difficulty_band({w},{h})"
  return bandOf mode w

def levelOf (mode : Nat) (pairs : List (Int × Int)) : Int × Nat :=
  let passed := (pairs.filter fun p => p.2 >= 2).length
  let level := if mode == 38 then 99
    else (pairs.filter fun p => p.2 >= 2).foldl
      (fun acc p => max acc p.1) (-1)
  (level, passed)

def levelFromBands (name : String) (pairs : List (Int × Int)) : M String := do
  let mode ← getMode
  logCall s!"level_from_bands(name={esc name},pairs={String.intercalate "," (pairs.map fun p => s!"{p.1}:{p.2}")})"
  let (level, passed) := levelOf mode pairs
  return s!"\{\"model\": \"{esc name}\", \"level\": {level}, \"passed\": {passed}}"

def ladderTasks (seed : Int) (n : Nat) : M (Except String (List Task)) := do
  let mode ← getMode
  logCall s!"ladder_tasks(seed=Some({seed}),n={n})"
  if mode == 39 then return .error "stub ladder"
  return .ok ((List.range n).map fun (i : Nat) =>
    makeTask mode "ladder" (seed + (i : Int)).toNat (3 + i) (3 + i))

-- inference
structure InfItem where
  kind : String
  idealAnswer : String
  taskId : String

def infJson (i : InfItem) : String :=
  s!"\{\"kind\": \"{i.kind}\", \"task\": \"{i.taskId}\"}"

def makeInference (t : Task) : M (Except String (List InfItem)) := do
  let mode ← getMode
  logCall s!"make_inference_tasks(task={t.taskId})"
  if mode == 40 then return .error "stub inference make"
  return .ok (["rule", "ideal", "counter"].map fun k =>
    { kind := k, idealAnswer := s!"ans-{k}", taskId := t.taskId })

def verifyInference (item : InfItem) (ans : String) :
    M (Except String String) := do
  let mode ← getMode
  logCall s!"verify_inference(kind={item.kind},ans={esc ans})"
  if mode == 41 then return .error "stub inference verify"
  return .ok s!"\{\"verdict\": {ans == item.idealAnswer}, \"kind\": \"{item.kind}\"}"

-- held_out
structure FamilySpec where
  width : Nat
  height : Nat
  shapeKind : String
  ruleKinds : List String
  nRules : Nat
  symbolMode : String
  colors : List String
  symbols : List String

def issuedSpec : M FamilySpec := do
  let mode ← getMode
  logCall "issued_family_spec()"
  return {
    width := if mode == 42 then 99 else 5
    height := 5
    shapeKind := "rect"
    ruleKinds := ["symmetry"]
    nRules := 2
    symbolMode := "sym"
    colors := ["red"]
    symbols := ["#"] }

def heldSpec : M FamilySpec := do
  logCall "held_out_family_spec()"
  return {
    width := 6
    height := 6
    shapeKind := "irregular"
    ruleKinds := ["tiling"]
    nRules := 3
    symbolMode := "sym2"
    colors := ["blue"]
    symbols := ["@"] }

def buildPair (seed : Nat) : M (Except String (List Task × List Task)) := do
  let mode ← getMode
  logCall s!"build_held_out_pair(seed=Some({seed}))"
  if mode == 43 then return .error "stub held pair"
  return .ok ([makeTask mode "issued" seed 5 5,
      makeTask mode "issued" (seed + 1) 5 5],
    [makeTask mode "held" seed 6 6, makeTask mode "held" (seed + 1) 6 6])

def schemaDisjoint (a b : List Task) : M Bool := do
  let mode ← getMode
  logCall s!"families_schema_disjoint(issued={a.length},held={b.length})"
  return mode != 44

-- solver: 0 = ideal closure, 1 = failing closure (segment code)
def measureHeld (solver : Nat) (issued held : List Task) :
    M (Except String String) := do
  let mode ← getMode
  let total := issued.length + held.length
  let ok := if solver == 0 then total else 0
  let err := if solver == 0 then 0 else total
  logCall s!"measure_held_out(ok={ok},err={err},total={total})"
  if mode == 45 then return .error "stub measure held"
  return .ok s!"\{\"ok\": {ok}, \"err\": {err}, \"total\": {total}}"

def repeatedStats (qs : List Int) (dq : Int) : M (Except String String) := do
  let mode ← getMode
  logCall s!"repeated_exam_stats(qs={String.intercalate "," (qs.map toString)},delta_q={dq})"
  if mode == 46 then return .error "stub repeated stats"
  let meanQ := qs.sum / (qs.length : Int)
  return .ok s!"\{\"n\": {qs.length}, \"mean\": {fmtQ meanQ}, \"delta\": {fmtQ dq}}"

def mapJson (mode : Nat) (m : List (String × String)) : String :=
  "{" ++ String.intercalate ", "
    (m.map fun kv => js mode kv.1 ++ ": " ++ js mode kv.2) ++ "}"

def specJson (mode : Nat) (s : FamilySpec) : String :=
  "{\"width\": " ++ toString s.width
  ++ ", \"height\": " ++ toString s.height
  ++ ", \"shape_kind\": " ++ js mode s.shapeKind
  ++ ", \"rule_kinds\": " ++ arrStr mode s.ruleKinds
  ++ ", \"n_rules\": " ++ toString s.nRules
  ++ ", \"symbol_mode\": " ++ js mode s.symbolMode
  ++ ", \"colors\": " ++ arrStr mode s.colors
  ++ ", \"symbols\": " ++ arrStr mode s.symbols ++ "}"

-- segment main, source order
def runMain : M Unit := do
  let mode ← getMode
  for seed in List.range 30 do
    let task ← unwrapRes (← genAxesTask seed)
    let idealAnswer := String.intercalate "\n" task.plainIdealRows
    let idealResult ← verifyAxes task idealAnswer
    let mutantResult ← verifyAxes task (mutant task.plainIdealRows)
    let summary ← axisSummary task
    emit s!"axes-seed-{seed}"
      ("{\"summary\": " ++ summary
      ++ ", \"task\": " ++ taskJson mode task.task
      ++ ", \"plain_ideal_rows\": " ++ arrStr mode task.plainIdealRows
      ++ ", \"answer_bbox\": " ++ bboxJson task.answerBbox
      ++ ", \"segment_bboxes\": " ++ arrJson (task.segmentBboxes.map bboxJson)
      ++ ", \"frame_bbox\": " ++ (match task.frameBbox with
          | some b => bboxJson b | none => "null")
      ++ ", \"ideal_result\": " ++ axesResultJson idealResult
      ++ ", \"mutant_verdict\": " ++ toString mutantResult.verdictV
      ++ ", \"mutant_relations\": " ++ arrJson
          (mutantResult.relationResults.map toString) ++ "}")
  emit "axes-parameter-space" (← parameterSpace)
  emit "axes-scripts" (arrStr mode (← listScripts))
  for ch in ["Ä", "ä", "ß", "ي", "a", "-", "+", "5", " "] do
    let (script, rows) ← unwrapRes (← findGlyph ch)
    emit s!"axes-glyph-{ch}"
      ("{\"script\": " ++ js mode script
      ++ ", \"rows\": " ++ arrStr mode rows ++ "}")
  let segs ← unwrapRes (← autoSegments "سلام Ähre 42?!")
  emit "axes-auto-segments" (arrJson (segs.map fun s =>
    "{\"script\": " ++ js mode s.1 ++ ", \"text\": " ++ js mode s.2 ++ "}"))
  emit "axes-distinctness-10" (← unwrapRes (← distinctness 10 0))
  -- complexity: permute
  for (family, seed, pseed, size) in
      [("symmetry", 11, 3, 5), ("tiling", 4, 0, 5),
       ("pyramid", 7, 5, 5), ("irregular", 9, 2, 9)] do
    let task ← propagation family seed size
    let variant ← unwrapRes (← permuteTask task pseed)
    emit s!"complexity-permute-{family}-{seed}-{pseed}"
      ("{\"task\": " ++ taskJson mode variant.task
      ++ ", \"color_map\": " ++ mapJson mode variant.colorMap
      ++ ", \"symbol_map\": " ++ mapJson mode variant.symbolMap
      ++ ", \"variant_ideal_verdict\": " ++ toString variant.variantIdealVerdict
      ++ ", \"original_answer_verdict\": " ++ toString variant.originalAnswerVerdict
      ++ ", \"original_cells_matching\": " ++ toString variant.originalCellsMatching
      ++ ", \"cells_changed\": " ++ toString variant.cellsChanged
      ++ ", \"params\": " ++ variant.params ++ "}")
  -- complexity: composed + nested
  let sem ← arithmetic
  let glyph ← glyphSem
  for (name, s, coupling, rx, ry) in
      [("arith-mirror", sem, "mirror", 2, 2), ("arith-tile", sem, "tile", 2, 2),
       ("glyph-mirror", glyph, "mirror", 2, 2),
       ("glyph-tile31", glyph, "tile", 3, 1)] do
    let composed ← unwrapRes (← composeSem s coupling rx ry)
    let rows ← composedPlainRows composed
    let perfect ← composedScore composed (String.intercalate "\n" rows)
    let mutScore ← composedScore composed (mutant rows)
    emit s!"complexity-composed-{name}"
      ("{\"task\": " ++ taskJson mode composed.task
      ++ ", \"plain_rows\": " ++ arrStr mode rows
      ++ ", \"params\": " ++ composed.params
      ++ ", \"perfect\": " ++ perfect
      ++ ", \"mutant\": " ++ mutScore ++ "}")
  let nestedCases : List (String × SemTask × List String ×
      Option (List (String × String))) :=
    [("arith-rotate90", sem, ["rotate90"], none),
     ("arith-rotate180", sem, ["rotate180"], none),
     ("glyph-transpose", glyph, ["transpose"], none),
     ("glyph-relabel", glyph, ["reflect_vertical"],
       some [(glyph.symbol, "@"), (glyph.dotSymbol.getD "-", "%")])]
  for (name, s, transforms, map) in nestedCases do
    let nested ← unwrapRes (← nestedSem s transforms map)
    let rows ← nestedPlainRows nested
    let baseRows ← semPlainRows s
    let perfect ← nestedScore nested (String.intercalate "\n" rows)
    let base ← nestedScore nested (String.intercalate "\n" baseRows)
    emit s!"complexity-nested-{name}"
      ("{\"task\": " ++ taskJson mode nested.task
      ++ ", \"plain_rows\": " ++ arrStr mode rows
      ++ ", \"params\": " ++ nested.params
      ++ ", \"final_symbol\": " ++ js mode nested.finalSymbol
      ++ ", \"final_dot_symbol\": " ++ (match nested.finalDot with
          | some d => js mode d | none => "null")
      ++ ", \"perfect\": " ++ perfect
      ++ ", \"base_submitted\": " ++ base ++ "}")
  -- complexity: bundle
  for (seed, k) in [(7, 4), (0, 9), (13, 3)] do
    let bundle ← unwrapRes (← genBundle k seed)
    let answers := bundle.items.map fun i => i.task.idealCells
    if answers.isEmpty then
      throw "index out of bounds: the len is 0 but the index is 0"
    let first := bundle.items.head!
    let broken := (List.range first.task.height).map fun _ =>
      (List.range first.task.width).map fun _ => (none : Option String)
    let brokenAnswers := broken :: answers.tail!
    let perfect ← unwrapRes (← scoreBundle bundle answers)
    let brokenScore ← unwrapRes (← scoreBundle bundle brokenAnswers)
    emit s!"complexity-bundle-{seed}-{k}"
      ("{\"families\": " ++ arrStr mode (bundleFamilies bundle)
      ++ ", \"items\": " ++ arrJson (bundle.items.map fun i =>
          "{\"family\": " ++ js mode i.family
          ++ ", \"attempts\": " ++ toString i.attempts
          ++ ", \"task\": " ++ taskJson mode i.task ++ "}")
      ++ ", \"params\": " ++ bundle.params
      ++ ", \"perfect\": " ++ perfect
      ++ ", \"broken\": " ++ brokenScore ++ "}")
  for qs in [[4, 0, 4], [2, 1, 3, 4]] do
    let (mean, minimum, stdev, variance, range) ←
      unwrapRes (← fluctuation qs)
    emit s!"complexity-fluctuation-{qs.length}"
      s!"\{\"mean\": {fmtQ mean}, \"minimum\": {fmtQ minimum}, \"stdev\": {fmtQ stdev}, \"variance\": {fmtQ variance}, \"range\": {fmtQ range}}"
  -- complexity: primed
  for (family, seed, pseed) in [("tiling", 4, 2), ("symmetry", 11, 0)] do
    let task ← propagation family seed 5
    let primed ← unwrapRes (← primeTask task pseed)
    emit s!"complexity-primed-{family}-{seed}-{pseed}"
      ("{\"task\": " ++ taskJson mode primed.task
      ++ ", \"decoy_rows\": " ++ arrStr mode (rowsAsText primed.decoyCells)
      ++ ", \"decoy_verdict\": " ++ toString primed.decoyVerdict
      ++ ", \"decoy_cell_distance\": " ++ toString primed.decoyDistance
      ++ ", \"params\": " ++ primed.params ++ "}")
  let primedSem ← unwrapRes (← primeSem sem "84")
  emit "complexity-primed-semantic"
    ("{\"task\": " ++ taskJson mode primedSem.sem.task
    ++ ", \"wrong_answer\": " ++ js mode primedSem.wrongAnswer
    ++ ", \"wrong_answer_distance\": " ++ toString primedSem.wrongDistance
    ++ ", \"params\": " ++ primedSem.params ++ "}")
  -- complexity: checksum
  let rows ← semPlainRows sem
  let checksum ← checksumOfDrawing sem.idealCells
  let good := String.intercalate "\n" rows ++ "\n" ++ (← formatChecksum checksum)
  let mutantAns := mutant rows ++ "\n" ++ (← formatChecksum checksum)
  for (name, answer) in
      [("good", good), ("mutant", mutantAns),
       ("no-checksum", String.intercalate "\n" rows),
       ("bad-rows", String.intercalate "\n" rows
         ++ s!"\nCOUNT {checksum.totalFilled}\nROWS 1,2")] do
    emit s!"complexity-checksum-{name}" (← verifyChecksum sem answer)
  emit "complexity-checksum-detection"
    (← detectionJson (← measureDetection sem.idealCells))
  emit "complexity-checksum-instruction" (js mode (← addSelfVerif "P." 5))
  -- complexity: audit + freshness
  let candidates ← unwrapRes (← genAuditCandidates)
  let (selJson, selParams) ← unwrapRes (← selectByAudit candidates 8)
  emit "complexity-audit-selection"
    ("{\"selection\": " ++ selJson ++ ", \"params\": " ++ selParams ++ "}")
  emit "complexity-freshness-battery"
    (← unwrapRes (← freshness "tiling" [1, 2, 3, 4, 5]))
  -- planning
  for seed in [1, 2] do
    planNew seed
    for (band, n) in [("small", 0), ("medium", 1), ("large", 2)] do
      let task ← unwrapRes (← planNext seed band n)
      let refScore ← scorePlanning task.reference task
      let emptyScore ← scorePlanning "" task
      let junkScore ← scorePlanning "hello world" task
      emit s!"planning-{seed}-{band}"
        ("{\"task\": " ++ planJson task
        ++ ", \"prompt\": " ++ js mode task.prompt
        ++ ", \"reference_score\": " ++ refScore
        ++ ", \"empty_score\": " ++ emptyScore
        ++ ", \"junk_score\": " ++ junkScore ++ "}")
  let sp ← spearman
  emit "planning-spearman" (match sp with
    | some v => fmtQ v | none => "null")
  -- levels
  let mut bands : List String := []
  for (w, h) in [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10)] do
    bands := bands ++ [← difficultyBand w h]
  emit "levels-bands" (arrJson bands)
  for (name, pairs) in
      [("monotone", [(0, 4), (1, 4), (2, 0)]),
       ("nonmonotone", [(0, 0), (2, 4), (1, 2)]),
       ("none", [(0, 0), (1, 0)])] do
    emit s!"levels-from-bands-{name}" (← levelFromBands "model-x" pairs)
  let ladder ← unwrapRes (← ladderTasks 42 3)
  emit "levels-ladder-42-3" (arrJson (ladder.map (taskJson mode)))
  -- inference
  let task ← propagation "symmetry" 11 5
  let items ← unwrapRes (← makeInference task)
  for (item, i) in items.zipIdx do
    let ideal ← unwrapRes (← verifyInference item item.idealAnswer)
    let wrong ← unwrapRes (← verifyInference item "nonsense answer here")
    emit s!"inference-{i}-{item.kind}"
      ("{\"item\": " ++ infJson item
      ++ ", \"ideal_result\": " ++ ideal
      ++ ", \"wrong_result\": " ++ wrong ++ "}")
  -- held_out
  let issuedSpecV ← issuedSpec
  let heldSpecV ← heldSpec
  emit "held-out-specs"
    ("{\"issued\": " ++ specJson mode issuedSpecV
    ++ ", \"held_out\": " ++ specJson mode heldSpecV ++ "}")
  let (issued, held) ← unwrapRes (← buildPair 41)
  let disjoint ← schemaDisjoint issued held
  emit "held-out-pair-41"
    ("{\"issued\": " ++ arrJson (issued.map (taskJson mode))
    ++ ", \"held_out\": " ++ arrJson (held.map (taskJson mode))
    ++ ", \"schema_disjoint\": " ++ toString disjoint ++ "}")
  emit "held-out-measure-ideal" (← unwrapRes (← measureHeld 0 issued held))
  emit "held-out-measure-failing" (← unwrapRes (← measureHeld 1 issued held))
  for (name, totals, dq) in
      [("three", [4, 8, 12], 4), ("one", [8], 4),
       ("constant", [8, 8, 8], 2)] do
    emit s!"held-out-repeated-stats-{name}"
      (← unwrapRes (← repeatedStats totals dq))

-- segment unit tests
def runTest1 : M Unit := do
  assertEqStr (mutant [".#", ".."]) "##\n.."
  assertEqStr (mutant ["#."]) ".."
  assertEqStr (mutant ["😀#"]) ".#"
  assertEqStr (mutant []) ""
  assertEqStr (mutant [""]) ""

def runTest2 : M Unit := do
  let mode ← getMode
  let rows := [".#", ".."]
  let m := mutant rows
  assertNeStr m (String.intercalate "\n" rows)
  assertEqStr (mutant (m.splitOn "\n")) (String.intercalate "\n" rows)
  assertEqStr (arrStr mode []) "[]"
  assertEqStr (arrJson []) "[]"
  assertEqStr (bboxJson (1, 2, 3, 4)) "[1, 2, 3, 4]"

def runInv (inv mode : Nat) : Nat × String × String × List String :=
  if inv == 1 then
    (2, "", "usage: axes_dump  (no arguments; deterministic cases on stdout)\n", [])
  else
    let prog : M Unit := match inv with
      | 0 => runMain
      | 2 => runTest1
      | _ => runTest2
    let (res, st) := (prog.run).run ⟨mode, #[], #[]⟩
    let stdout := String.join (st.out.toList.map fun l => l ++ "\n")
    match res with
    | .ok () =>
      if inv == 0 then (0, stdout, "", st.calls.toList)
      else (0, "HARNESS ok\n", "", st.calls.toList)
    | .error msg =>
      if inv == 0 then (101, stdout, s!"PANIC: {msg}\n", st.calls.toList)
      else (101, s!"HARNESS FAILED\nPANIC: {msg}\n", "", st.calls.toList)

-- theorems / refutations (pure helpers + oracle cores)
theorem mutant_dot : mutant [".#", ".."] = "##\n.." := by decide
theorem mutant_hash : mutant ["#."] = ".." := by decide
theorem mutant_emoji : mutant ["😀#"] = ".#" := by decide
theorem mutant_empty : mutant [] = "" := by decide
theorem mutant_empty_row : mutant [""] = "" := by decide
theorem mutant_involution : mutant ["##", ".."] = ".#\n.." := by decide
theorem arrStr_empty : arrStr 0 [] = "[]" := by decide
theorem arrJson_empty : arrJson [] = "[]" := by decide
theorem arrStr_two : arrStr 0 ["a", "b"] = "[\"a\", \"b\"]" := by decide
theorem arrJson_raw : arrJson ["1", "true"] = "[1, true]" := by decide
theorem bbox_example : bboxJson (1, 2, 3, 4) = "[1, 2, 3, 4]" := by decide
theorem js_quote : js 0 "a\"b" = "\"a\\\"b\"" := by decide
theorem js_newline : js 0 "a\nb" = "\"a\\nb\"" := by decide
theorem js_arabic : js 0 "ي" = "\"ي\"" := by decide
theorem fmtQ_neg : fmtQ (-3) = "-0.75" := by decide
theorem fmtQ_int : fmtQ 8 = "2" := by decide
theorem fmtQ_half : fmtQ 2 = "0.5" := by decide
theorem emit_format : emitStr 0 "c" "1" = "{\"case\": \"c\", \"data\": 1}" := by decide
theorem band_small : bandOf 0 3 = "small" := by decide
theorem band_large : bandOf 0 10 = "large" := by decide
theorem level_none : levelOf 0 [(0, 0), (1, 0)] = (-1, 0) := by decide
theorem level_mono : levelOf 0 [(0, 4), (1, 4), (2, 0)] = (1, 2) := by decide
theorem fluct_first : fluctuationQ 0 [4, 0, 4] = (2, 0, 1, 1, 4) := by decide
theorem checksum_canon : checksumCanonical (checksumOfCells semCells)
    = "COUNT 8\nROWS 3,2,3" := by decide
theorem plain_rows_arith : plainRowsOf
    { task := makeTask 0 "arith" 5 5 4
      symbol := "#"
      dotSymbol := some "o"
      internalDot := some "dot-tok"
      idealCells := semCells } = ["#o.#", "o.#.", ".#o#"] := by decide
theorem argv_exit : (runInv 1 0).1 = 2 := by decide
theorem spearman_good : spearmanQ 0 = some (-3) := by decide

theorem refute_mutant_identity : mutant [".#"] ≠ ".#" := by decide
theorem refute_mutant_involution_other : mutant ["@#"] ≠ "@#" := by decide
theorem refute_arrStr_eq_arrJson : arrStr 0 ["a"] ≠ arrJson ["a"] := by decide
theorem refute_js_raw_mode : js 1 "a" ≠ js 0 "a" := by decide
theorem refute_bbox_order : bboxJson (1, 2, 3, 4) ≠ bboxJson (4, 3, 2, 1) := by decide
theorem refute_band_huge : bandOf 37 3 ≠ bandOf 0 3 := by decide
theorem refute_spearman_mode36 : spearmanQ 36 ≠ spearmanQ 0 := by decide
theorem refute_level_mode38 : levelOf 38 [(0, 4)] ≠ levelOf 0 [(0, 4)] := by decide
theorem refute_fmtQ_quarter : fmtQ 1 ≠ "0.1" := by decide
theorem refute_mutant_empty_nonempty : mutant [] ≠ mutant ["."] := by decide
theorem refute_argv_zero : (runInv 1 0).1 ≠ 0 := by decide
theorem refute_fluct_mode24 : fluctuationQ 24 [4, 0, 4] ≠ fluctuationQ 0 [4, 0, 4] := by decide
theorem refute_plain_dot_symbol : plainRowsOf
    { task := makeTask 0 "arith" 5 5 4
      symbol := "#"
      dotSymbol := some "o"
      internalDot := some "dot-tok"
      idealCells := semCells } ≠ ["##.#", "#.#.", ".## #"] := by decide
theorem refute_task_uniq_mode50 :
    (makeTask 50 "axes" 0 4 3).uniq ≠ (makeTask 0 "axes" 0 4 3).uniq := by decide
theorem refute_emit_case : emitStr 0 "c" "1" ≠ emitStr 0 "d" "1" := by decide

#print axioms mutant_dot
#print axioms mutant_hash
#print axioms mutant_emoji
#print axioms mutant_empty
#print axioms mutant_empty_row
#print axioms mutant_involution
#print axioms arrStr_empty
#print axioms arrJson_empty
#print axioms arrStr_two
#print axioms arrJson_raw
#print axioms bbox_example
#print axioms js_quote
#print axioms js_newline
#print axioms js_arabic
#print axioms fmtQ_neg
#print axioms fmtQ_int
#print axioms fmtQ_half
#print axioms emit_format
#print axioms band_small
#print axioms band_large
#print axioms level_none
#print axioms level_mono
#print axioms fluct_first
#print axioms checksum_canon
#print axioms plain_rows_arith
#print axioms argv_exit
#print axioms spearman_good
#print axioms refute_mutant_identity
#print axioms refute_mutant_involution_other
#print axioms refute_arrStr_eq_arrJson
#print axioms refute_js_raw_mode
#print axioms refute_bbox_order
#print axioms refute_band_huge
#print axioms refute_spearman_mode36
#print axioms refute_level_mode38
#print axioms refute_fmtQ_quarter
#print axioms refute_mutant_empty_nonempty
#print axioms refute_argv_zero
#print axioms refute_fluct_mode24
#print axioms refute_plain_dot_symbol
#print axioms refute_task_uniq_mode50
#print axioms refute_emit_case

end Ax
