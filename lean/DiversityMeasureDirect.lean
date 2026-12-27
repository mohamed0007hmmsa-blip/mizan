/- Direct model of crates/engine-complexity/examples/diversity_measure.rs
   (267 lines). Segment's own logic only; callees (diversity/drawing/
   prove_unique) are a declared oracle boundary, stubbed identically
   on the Rust side. Differential-tested, not extracted. -/
namespace DivMeasure

structure Oracle where
  argCount : Nat
  naiveMode : Nat
  legacyMode : Nat
  familyMode : Nat
  batchFail : Int
  errIdx : Nat
  batchTasks : Nat
  yieldIdx : Nat
  rejectionIdx : Nat
  failedIdx : Nat
  statsDelta : Nat
  issuedDelta : Nat
  accounting : Bool
deriving Repr

structure Outcome where
  exitCode : Nat
  stdout : String
  stderr : String
  calls : List String
deriving Repr

/-- Rust `{:.4}` on a finite rate, modelled as exact rational
    rounding half-even to 4 decimals (pool values + issued/240). -/
def pad4 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (4 - s.length) '0') ++ s

def fmtRat (num : Int) (den : Nat) : String :=
  let scaled := num.natAbs * 10000
  let q := scaled / den
  let r := scaled % den
  let q' := if 2 * r > den then q + 1
            else if 2 * r = den ∧ q % 2 = 1 then q + 1 else q
  (if num < 0 then "-" else "") ++ toString (q' / 10000) ++ "." ++ pad4 (q' % 10000)

/-- fmt_rate over the oracle rate pool: 0=None 1=NaN 2=+inf 3=-inf
    4=-0.0, rest finite rationals matching the env f64 strings. -/
def rateStr : Nat → String
  | 0 => "no_data" | 1 => "no_data" | 2 => "no_data" | 3 => "no_data"
  | 4 => "-0.0000"
  | 5 => fmtRat 0 1 | 6 => fmtRat 1 2 | 7 => fmtRat 1 1
  | 8 => fmtRat 1 3 | 9 => fmtRat 2 3
  | 10 => fmtRat 1 32 | 11 => fmtRat 3 32 | 12 => fmtRat 5 32 | 13 => fmtRat 7 32
  | 14 => fmtRat 99996 100000 | 15 => fmtRat 3 2 | 16 => fmtRat (-1) 4
  | 17 => fmtRat 123456789 1000000 | 18 => fmtRat 4 100000
  | _ => fmtRat 2 1

def debugStr (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap (fun c =>
    if c = '"' then ['\\', '"']
    else if c = '\\' then ['\\', '\\']
    else if c = '\n' then ['\\', 'n']
    else if c = '\t' then ['\\', 't']
    else if c = '\r' then ['\\', 'r']
    else [c])) ++ "\""

def debugList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map debugStr) ++ "]"

def errStr : Nat → String
  | 0 => "boom" | 1 => "" | 2 => "err \"q\" \\"
  | 3 => "multi\nline" | 4 => "échec 🚀" | _ => "tab\terr"

def failedStrata : Nat → List String
  | 0 => [] | 1 => ["a"] | 2 => ["a\"b", "c\\d"]
  | 3 => ["é", "🚀", ""] | 4 => ["x\ny", "x\ty", "x\ry"]
  | _ => ["symmetry/single/9", "tiling/multi/13"]

/-- Oracle task pool (stub scaffolding): rule kinds by index mod 8. -/
def taskKinds (i : Nat) : List String :=
  match i % 8 with
  | 0 => ["count"] | 1 => ["percentage", "count"] | 2 => ["mixed"]
  | 3 => ["adjacency_require", "percentage", "mixed"] | 4 => []
  | 5 => ["count", "count", "percentage"] | 6 => ["Percentage", "COUNT"]
  | _ => ["adjacency_require", "symmetry"]

def taskWidth (i : Nat) : Nat := 5 + i % 3

/-- Oracle outcome: 0=Some/Ok 1=None 2=Err. -/
def outcomeMode (mode x : Nat) : Nat :=
  match mode with
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => x % 3
  | _ => match x % 7 with | 5 => 1 | 6 => 2 | _ => 0

def insertSorted (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def dedupSorted (xs : List String) : List String :=
  (xs.foldr insertSorted []).foldr
    (fun x acc => if acc.head? = some x then acc else x :: acc) []

def kindsOf (tasks : List Nat) : List String :=
  dedupSorted (tasks.flatMap taskKinds)

def reportSummary (tasks : List Nat) : String :=
  s!"report tasks={tasks.length} kinds=[{String.intercalate "," (kindsOf tasks)}]"

def uncoveredKinds (tasks : List Nat) : List String :=
  ["count", "percentage", "mixed", "adjacency_require", "symmetry", "tiling"].filter
    (fun k => !(kindsOf tasks).contains k)

def uncoveredFamilies (tasks : List Nat) : List String :=
  ["symmetry", "tiling", "pyramid"].filter (fun k => !(kindsOf tasks).contains k)

def presence (tasks : List Nat) (kind : String) : Nat :=
  (tasks.filter (fun i => (taskKinds i).contains kind)).length

def stripped (kinds : List String) : List String :=
  kinds.filter (fun k => k ≠ "percentage" ∧ k ≠ "mixed" ∧ k ≠ "adjacency_require")

def proveStatus (kinds : List String) : String :=
  if kinds.contains "count" then "proven"
  else if kinds.isEmpty then "stalled"
  else if kinds.contains "Percentage" then "Proven"
  else "contradiction"

def stillProven (tasks : List Nat) : Nat :=
  (tasks.filter (fun i => proveStatus (stripped (taskKinds i)) = "proven")).length

def shortfall (requested tasksLen : Nat) : Nat := requested - tasksLen

def boolStr (b : Bool) : String := if b then "true" else "false"

-- Sections: (stdout lines, call log lines)
def naiveSection (o : Oracle) : List String × List String :=
  let seeds := List.range 240
  let outs := seeds.map (fun s => (s, outcomeMode o.naiveMode s))
  let tasks := (outs.filter (fun p => p.2 = 0)).map Prod.fst
  let issued := tasks.length
  let rejected := (outs.filter (fun p => p.2 = 1)).length
  let errors := (outs.filter (fun p => p.2 = 2)).length
  let lines := ["== naive default sampling, seeds 0..240 ==",
    s!"attempted=240 issued={issued} rejected_unproven={rejected} errors={errors} yield={fmtRat (Int.ofNat issued) 240}",
    reportSummary tasks,
    s!"naive uncovered_rule_kinds={debugList (uncoveredKinds tasks)} (default path unchanged)"]
  let calls := seeds.map (fun s => s!"prop seed={s} w=none h=none fam=none content=none")
    ++ [s!"divreport tasks={tasks.length}", s!"uncovered_kinds tasks={tasks.length}"]
  (lines, calls)

def batchCallLine : Nat → String
  | 0 => "batch seed=20261218 count=240 held=none pairs=[]"
  | 1 => "batch seed=777 count=120 held=none pairs=[]"
  | 2 => "batch seed=20261218 count=120 held=4 pairs=[]"
  | _ => "batch seed=5 count=90 held=none pairs=[(9, 13), (17, 11), (21, 9), (13, 25), (25, 13)]"

def batchSection (o : Oracle) : List String × List String :=
  let tasks := List.range o.batchTasks
  let held := (tasks.filter (fun i => i % 4 = 0)).length
  let issuedPart := o.batchTasks - held
  let lines := ["", "== stratified diverse batch, count=240 ==",
    s!"attempted={240 + o.statsDelta} issued={o.batchTasks + o.issuedDelta} shortfall={shortfall 240 o.batchTasks} rejected_unproven=11 dup=3 near_dup=2 held_out=1 privilege=4 errors=5 yield={rateStr o.yieldIdx} rejection={rateStr o.rejectionIdx} accounting_ok={boolStr o.accounting}",
    s!"failed_strata={debugList (failedStrata o.failedIdx)}",
    s!"uncovered_rule_kinds={debugList (uncoveredKinds tasks)} uncovered_families={debugList (uncoveredFamilies tasks)}",
    reportSummary tasks]
    ++ ["percentage", "mixed", "adjacency_require", "count"].map
        (fun k => s!"presence {k}: {presence tasks k}/{o.batchTasks}")
    ++ [s!"extra-kind redundancy: proof still closes without percentage/mixed/adjacency_require on {stillProven tasks}/{o.batchTasks} tasks",
        "",
        s!"held-out partition mod4: issued_tasks={issuedPart} held_tasks={held} leak issued={issuedPart} held={held}"]
  let calls := [batchCallLine 0,
      s!"uncovered_kinds tasks={o.batchTasks}", s!"uncovered_families tasks={o.batchTasks}"]
    ++ tasks.map (fun i =>
        s!"prove kinds=[{String.intercalate "," (stripped (taskKinds i))}] w={taskWidth i} h=7 colors=[red,blue] symbols=[+] probe=true")
    ++ [s!"partition tasks={o.batchTasks} mod=4 res=0",
        s!"heldreport issued={issuedPart} held={held}"]
  (lines, calls)

def spaceSection (o : Oracle) : List String × List String :=
  let sizes := [5, 9, 13, 21, 33, 50]
  let lines := ["", "== astronomical space bounds (enumeration/memorisation only) =="]
    ++ sizes.map (fun s => s!"space {s}x{s} 4c/4s")
    ++ (if o.batchTasks > 0 then ["thinking 5x7 rules=1"] else [])
  let calls := sizes.map (fun s => s!"space w={s} h={s} c=4 s=4")
    ++ (if o.batchTasks > 0 then ["thinking w=5 h=7 rules=1"] else [])
  (lines, calls)

def stabSection (idx : Nat) : List String × List String :=
  let (label, count, ntasks, yieldIdx) : String × Nat × Nat × Nat :=
    match idx with
    | 1 => ("second seed", 120, 2, 6)
    | 2 => ("held-out reserved mod4", 120, 0, 0)
    | _ => ("rectangular", 90, 5, 8)
  let tasks := List.range ntasks
  let lines := ["", s!"== {label} ==",
    s!"attempted={count + idx} issued={ntasks} shortfall={shortfall count ntasks} dup={idx} near_dup=1 held_out_rejected={2 * idx} yield={rateStr yieldIdx}",
    reportSummary tasks,
    s!"uncovered_rule_kinds={debugList (uncoveredKinds tasks)}"]
  (lines, [batchCallLine idx, s!"uncovered_kinds tasks={ntasks}"])

def legacySection (o : Oracle) : List String × List String :=
  let seeds := List.range 120
  let isErr := fun s => match o.legacyMode with
    | 0 => false | 1 => true | 2 => s % 2 = 1 | 3 => s % 5 = 0 | _ => s % 3 = 0
  let tasks := seeds.filter (fun s => !(isErr s))
  let errors := (seeds.filter isErr).length
  let lines := ["", s!"== legacy generate_task, seeds 0..120, errors={errors} ==",
    reportSummary tasks,
    s!"uncovered_rule_kinds={debugList (uncoveredKinds tasks)}"]
  let calls := seeds.map (fun s => s!"legacy seed={s}")
    ++ [s!"divreport tasks={tasks.length}", s!"uncovered_kinds tasks={tasks.length}"]
  (lines, calls)

def families : List String :=
  ["symmetry", "tiling", "pyramid", "irregular", "symmetry_tiling", "symmetry_irregular"]

def familyCombo (o : Oracle) (fi ci size : Nat) : String × List String :=
  let seeds := (List.range 20).map (fun s => s * 7919 + size)
  let outs := seeds.map (fun seed => outcomeMode o.familyMode (seed + size + fi + ci))
  let ok := (outs.filter (· = 0)).length
  let none := (outs.filter (· = 1)).length
  let err := (outs.filter (· = 2)).length
  let fam := families.getD fi "?"
  let content := if ci = 1 then "multi" else "single"
  (s!"{fam} {content} {size}x{size}: issued={ok}/20 none={none} err={err}",
   seeds.map (fun seed => s!"prop seed={seed} w={size} h={size} fam={fam} content={content}"))

def familySection (o : Oracle) : List String × List String :=
  let per := (List.range 6).flatMap (fun fi =>
    [0, 1].flatMap (fun ci => [5, 9, 13, 21, 33].map (familyCombo o fi ci)))
  (["", "== yield per family/content/size, 20 seeds each =="] ++ per.map Prod.fst,
   per.flatMap Prod.snd)

def joinLines (lines : List String) : String :=
  String.intercalate "\n" lines ++ "\n"

def mainModel (o : Oracle) : Outcome :=
  if o.argCount > 0 then
    { exitCode := 2, stdout := "",
      stderr := "usage: diversity_measure  (no arguments; fixed seeded measurement)\n",
      calls := [] }
  else
    let naive := naiveSection o
    if o.batchFail = 0 then
      { exitCode := 1, stdout := joinLines naive.1,
        stderr := s!"diversity_measure: diverse batch failed: {errStr o.errIdx}\n",
        calls := naive.2 ++ [batchCallLine 0] }
    else
      let batch := batchSection o
      let space := spaceSection o
      let pre := (naive.1 ++ batch.1 ++ space.1, naive.2 ++ batch.2 ++ space.2)
      if o.batchFail == 1 || o.batchFail == 2 || o.batchFail == 3 then
        let k := o.batchFail.toNat
        let done := (List.range (k - 1)).map (fun i => stabSection (i + 1))
        { exitCode := 1,
          stdout := joinLines (pre.1 ++ done.flatMap Prod.fst),
          stderr := s!"diversity_measure: batch failed: {errStr o.errIdx}\n",
          calls := pre.2 ++ done.flatMap Prod.snd ++ [batchCallLine k] }
      else
        let stab := [stabSection 1, stabSection 2, stabSection 3]
        let legacy := legacySection o
        let fam := familySection o
        { exitCode := 0,
          stdout := joinLines (pre.1 ++ stab.flatMap Prod.fst ++ legacy.1 ++ fam.1),
          stderr := "",
          calls := pre.2 ++ stab.flatMap Prod.snd ++ legacy.2 ++ fam.2 }

-- Theorems and mandatory refutations
theorem fmt_none_no_data : rateStr 0 = "no_data" := rfl
theorem fmt_nan_inf_no_data : rateStr 1 = "no_data" ∧ rateStr 2 = "no_data"
    ∧ rateStr 3 = "no_data" := ⟨rfl, rfl, rfl⟩
theorem refute_none_is_zero : rateStr 0 ≠ "0.0000" := by decide
theorem refute_nan_printed : rateStr 1 ≠ "NaN" ∧ rateStr 2 ≠ "inf" := by decide
theorem refute_neg_zero_unsigned : rateStr 4 = "-0.0000" ∧ rateStr 4 ≠ "0.0000" := by decide
theorem refute_tie_half_up : rateStr 10 = "0.0312" ∧ rateStr 10 ≠ "0.0313" := by decide
theorem tie_odd_rounds_up : rateStr 11 = "0.0938" ∧ rateStr 13 = "0.2188" := by decide
theorem refute_99996_truncates : rateStr 14 = "1.0000" ∧ rateStr 14 ≠ "0.9999" := by decide
theorem refute_presence_case_insensitive :
    presence [6] "percentage" = 0 ∧ presence [6] "count" = 0 := by decide
theorem refute_stripped_case_insensitive :
    stripped ["Percentage", "percentage", "COUNT", "count", "mixed"] = ["Percentage", "COUNT", "count"] := by decide
theorem refute_proven_capital_counts : stillProven [6] = 0 ∧ proveStatus ["Percentage"] = "Proven" := by decide
theorem refute_shortfall_negative : shortfall 240 241 = 0 ∧ shortfall 240 240 = 0
    ∧ shortfall 240 0 = 240 := by decide
theorem refute_presence_counts_duplicates : presence [5] "count" = 1 := by decide
theorem refute_thinking_always_printed :
    (spaceSection ⟨0,0,0,0,-1,0,0,0,0,0,0,0,true⟩).1.length = 8
    ∧ (spaceSection ⟨0,0,0,0,-1,0,1,0,0,0,0,0,true⟩).1.length = 9 := by decide
theorem refute_usage_exit_zero :
    (mainModel ⟨1,0,0,0,-1,0,0,0,0,0,0,0,true⟩).exitCode = 2 := rfl
theorem presence_le (tasks : List Nat) (k : String) :
    presence tasks k ≤ tasks.length := List.length_filter_le _ _
theorem stripped_le (kinds : List String) :
    (stripped kinds).length ≤ kinds.length := List.length_filter_le _ _
theorem fmt_third : rateStr 8 = "0.3333" ∧ rateStr 9 = "0.6667" := by decide
theorem debug_escapes : debugList ["a\"b", "c\\d", "x\ny"] = "[\"a\\\"b\", \"c\\\\d\", \"x\\ny\"]" := by decide

#print axioms fmt_none_no_data
#print axioms fmt_nan_inf_no_data
#print axioms refute_none_is_zero
#print axioms refute_nan_printed
#print axioms refute_neg_zero_unsigned
#print axioms refute_tie_half_up
#print axioms tie_odd_rounds_up
#print axioms refute_99996_truncates
#print axioms refute_presence_case_insensitive
#print axioms refute_stripped_case_insensitive
#print axioms refute_proven_capital_counts
#print axioms refute_shortfall_negative
#print axioms refute_presence_counts_duplicates
#print axioms refute_thinking_always_printed
#print axioms refute_usage_exit_zero
#print axioms presence_le
#print axioms stripped_le
#print axioms fmt_third
#print axioms debug_escapes

end DivMeasure
