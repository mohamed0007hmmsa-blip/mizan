/- CorrespondenceDirect: Lean mirror of
   crates/engine-extensions/tests/correspondence.rs (649 lines)
   own logic + sealed stub-oracle spec (PREREG.md next28 team2).
   Exit 101 panic / 0 pass, exact Rust panic messages, partial
   call sequence preserved. Whitespace calls unlogged (declared).
   Std is_whitespace modelled as 25-codepoint Pattern_White_Space. -/
namespace Corr

/- ---------- state monad preserving state on panic ---------- -/
structure St where
  mode : Nat
  calls : List String := []
  relGen : Nat := 0
  nestGen : Nat := 0

abbrev M (α : Type) := St → Except String α × St

instance : Monad M where
  pure a := fun s => (Except.ok a, s)
  bind x f := fun s =>
    match x s with
    | (Except.ok a, s') => f a s'
    | (Except.error e, s') => (Except.error e, s')

def throwP {α : Type} (msg : String) : M α := fun s => (Except.error msg, s)
def getMode : M Nat := fun s => (Except.ok s.mode, s)
def logCall (line : String) : M Unit :=
  fun s => (Except.ok (), { s with calls := line :: s.calls })
def bumpRel : M Nat :=
  fun s => (Except.ok s.relGen, { s with relGen := s.relGen + 1 })
def bumpNest : M Nat :=
  fun s => (Except.ok s.nestGen, { s with nestGen := s.nestGen + 1 })

/- ---------- Rust Debug rendering (declared scope) ---------- -/
def hexDigit : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5'
  | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def hexNoPad : Nat → String
  | 0 => "0"
  | n + 1 =>
    let rec go : Nat → List Char → List Char
      | 0, acc => acc
      | m + 1, acc => go ((m + 1) / 16) (hexDigit ((m + 1) % 16) :: acc)
    String.mk (go (n + 1) [])

def isDebugEscaped (n : Nat) : Bool :=
  (0x80 <= n && n <= 0x9F) || n == 0xAD || (0x300 <= n && n <= 0x36F) ||
  n == 0xA0 || n == 0x1680 || (0x2000 <= n && n <= 0x200F) ||
  n == 0x2028 || n == 0x2029 || (0x202A <= n && n <= 0x202E) ||
  n == 0x202F || n == 0x205F || (0x2060 <= n && n <= 0x2064) ||
  n == 0x3000 || n == 0xFEFF || n % 65536 >= 0xFFFE

def debugCharBody (c : Char) : String :=
  if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c == '\\' then "\\\\"
  else if c == '"' then "\\\""
  else if c.toNat < 0x20 || c.toNat == 0x7F || isDebugEscaped c.toNat then
    "\\u{" ++ hexNoPad c.toNat ++ "}"
  else c.toString

def dbgStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map debugCharBody) ++ "\""
def boolStr (b : Bool) : String := if b then "true" else "false"
def dbgPairs (ps : List (String × String)) : String :=
  "[" ++ String.intercalate ", "
    (ps.map fun p => "(" ++ dbgStr p.1 ++ ", " ++ dbgStr p.2 ++ ")") ++ "]"
def dbgVecUsize (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"
def dbgOptUsize : Option Nat → String
  | none => "None"
  | some n => "Some(" ++ toString n ++ ")"
def dbgFloatQ (q : Nat) : String :=
  match q with
  | 0 => "0.0" | 1 => "0.25" | 2 => "0.5" | 3 => "0.75" | 4 => "1.0"
  | _ => toString q ++ "/4"
def dbgResults (rs : List (Nat × Bool)) : String :=
  "[" ++ String.intercalate ", "
    (rs.map fun r => "(" ++ toString r.1 ++ ", " ++ boolStr r.2 ++ ")") ++ "]"

/- ---------- assertions with exact Rust panic messages ---------- -/
def assertTrue (cond : Bool) (msg : String) : M Unit :=
  if cond then pure () else throwP msg

def assertEqGen {α : Type} [DecidableEq α] (dbg : α → String)
    (left right : α) (msg : Option String) : M Unit :=
  if left == right then pure ()
  else throwP ("assertion `left == right` failed" ++
    (match msg with | some m => ": " ++ m | none => "") ++
    "\n  left: " ++ dbg left ++ "\n right: " ++ dbg right)

def assertNeGen {α : Type} [DecidableEq α] (dbg : α → String)
    (left right : α) (msg : Option String) : M Unit :=
  if left != right then pure ()
  else throwP ("assertion `left != right` failed" ++
    (match msg with | some m => ": " ++ m | none => "") ++
    "\n  left: " ++ dbg left ++ "\n right: " ++ dbg right)

def unwrapRes {α : Type} : Except String α → M α
  | Except.ok a => pure a
  | Except.error e =>
    throwP ("called `Result::unwrap()` on an `Err` value: " ++ dbgStr e)

def unwrapOpt {α : Type} : Option α → M α
  | some a => pure a
  | none => throwP "called `Option::unwrap()` on a `None` value"

def parseNat (s : String) : Option Nat :=
  if s.isEmpty then none
  else if s.toList.all (fun c => '0' <= c && c <= '9') then
    some (s.toList.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)
  else none

def unwrapParse (s : String) : M Nat :=
  match parseNat s with
  | some n => pure n
  | none => throwP
      "called `Result::unwrap()` on an `Err` value: ParseIntError { kind: InvalidDigit }"

/- ---------- whitespace spec (segment whitespace_tv own logic) ---------- -/
inductive Decl where | drop | collapse | exact
  deriving DecidableEq, Repr

def dbgDecl : Decl → String
  | .drop => "DropBlankLines"
  | .collapse => "CollapseBlankLines"
  | .exact => "ExactStated"

def isRustWS (n : Nat) : Bool :=
  (9 <= n && n <= 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
  (8192 <= n && n <= 8202) || n == 8232 || n == 8233 || n == 8239 ||
  n == 8287 || n == 12288

def trimWith (p : Nat → Bool) (line : List Char) : List Char :=
  let rec dropFront : List Char → List Char
    | [] => []
    | c :: cs => if p c.toNat then dropFront cs else c :: cs
  (dropFront (dropFront line.reverse).reverse)

def specTrim (line : List Char) : List Char := trimWith isRustWS line

def specLines (cs : List Char) : List (List Char) :=
  let rec go : List Char → List Char → List (List Char) → List (List Char)
    | [], cur, acc => if cur.isEmpty then acc.reverse else (cur.reverse :: acc).reverse
    | '\n' :: rest, cur, acc =>
      let line := match cur with
        | '\r' :: t => t.reverse
        | _ => cur.reverse
      go rest [] (line :: acc)
    | c :: rest, cur, acc => go rest (c :: cur) acc
  go cs [] []

def collapseKept (trimmed : List (List Char)) : List (List Char) :=
  let rec go : List (List Char) → Bool → Bool → List (List Char) → List (List Char)
    | [], _, _, acc => acc.reverse
    | t :: ts, started, pending, acc =>
      if t.isEmpty then go ts started started acc
      else if pending then go ts true false (t :: [] :: acc)
      else go ts true false (t :: acc)
  go trimmed false false []

def normalizeWith (trimP : Nat → Bool) (decl : Decl) (text : String) : String :=
  match decl with
  | .exact => text
  | .drop =>
    String.intercalate "\n"
      ((specLines text.toList).map (trimWith trimP) |>.filter (fun t => !t.isEmpty)
        |>.map String.mk)
  | .collapse =>
    String.intercalate "\n"
      ((collapseKept ((specLines text.toList).map (trimWith trimP))).map String.mk)

def specNormalize (decl : Decl) (text : String) : String :=
  normalizeWith isRustWS decl text

/- oracle whitespace (mode deviations per PREREG) -/
def oracleTrimP (mode : Nat) : Nat → Bool :=
  if mode == 37 then fun n => n != 160 && isRustWS n
  else if mode == 38 then fun n => n == 0x200B || isRustWS n
  else isRustWS

def oracleNormalize (mode : Nat) (decl : Decl) (text : String) : String :=
  match decl, mode with
  | .drop, 35 => text
  | .collapse, 36 => normalizeWith (oracleTrimP mode) .drop text
  | .exact, 42 => normalizeWith (oracleTrimP mode) .drop text
  | _, _ => normalizeWith (oracleTrimP mode) decl text

def oracleEquivalent (mode : Nat) (decl : Decl) (a b : String) : Bool :=
  if mode == 39 then true
  else oracleNormalize mode decl a == oracleNormalize mode decl b

def oracleNormalizeLineWS (mode : Nat) (text : String) : String :=
  if mode == 40 then text else oracleNormalize mode .drop text

def oracleLineWSEquiv (mode : Nat) (a b : String) : Bool :=
  if mode == 41 then false else oracleEquivalent mode .drop a b

/- ---------- corpus (segment own logic, exact order) ---------- -/
structure XorShift where state : UInt64

def XorShift.next (r : XorShift) : UInt64 × XorShift :=
  let x := r.state
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  (x * 0x2545F4914F6CDD1D, ⟨x⟩)

def XorShift.below (r : XorShift) (n : Nat) : Nat × XorShift :=
  let (v, r') := r.next
  ((v % n.toUInt64).toNat, r')

def exhaustive (alphabet : List Char) (maxLen : Nat) : List String :=
  (List.range (maxLen + 1)).flatMap fun len =>
    (List.range (alphabet.length ^ len)).map fun code0 =>
      let rec go : Nat → Nat → List Char → List Char
        | 0, _, acc => acc.reverse
        | k + 1, code, acc =>
          go k (code / alphabet.length) (alphabet[code % alphabet.length]! :: acc)
      String.mk (go len code0 [])

def targetedCases : List String :=
  ["", "\n", "\n\n", "\r", "\r\n", "a\r", "a\r\n", "a\rb", "a\n\nb",
   "\u00A0", "\u200B", "\uFEFF", "\u00E9", "e\u0301", "a  b", " a ",
   "\u000Ba\u000C", "\u3000a\u3000", "a\n\u00A0\nb", "a\n\r\nb",
   "\u0627 \u0628", String.mk [Char.ofNat 0x1F600, '\n', Char.ofNat 0x1F600],
   "a\u0085b", "\u0085", "\u2028", "a\u2028b",
   "LAYER 1\nR+ .. B-\nLAYER 2\n.. G+ ..",
   "  LAYER 1  \n\n\n R+ .. B- \r\n"]

def randomAlphabet : List Char :=
  ['a', 'b', ' ', '\t', '\n', '\r', Char.ofNat 0x0B, Char.ofNat 0x0C,
   Char.ofNat 0xA0, Char.ofNat 0x2003, Char.ofNat 0x3000, Char.ofNat 0x85,
   Char.ofNat 0x200B, Char.ofNat 0xFEFF, Char.ofNat 0xE9, Char.ofNat 0x301,
   Char.ofNat 0x627, '.', '+', '-', 'R', '1', Char.ofNat 0x2028,
   Char.ofNat 0x1680]

def genChars (r : XorShift) (count : Nat) : List Char × XorShift :=
  let rec go : Nat → XorShift → List Char → List Char × XorShift
    | 0, r, acc => (acc.reverse, r)
    | k + 1, r, acc =>
      let (i, r') := r.below randomAlphabet.length
      go k r' (randomAlphabet[i]! :: acc)
  go count r []

def genRandomCase (r0 : XorShift) : String × XorShift :=
  let (branch, r1) := r0.below 2
  if branch == 0 then
    let (len, r2) := r1.below 41
    let (cs, r3) := genChars r2 len
    (String.mk cs, r3)
  else
    let separators := ["\n", "\r\n", "\n\n", "\n \n"]
    let (nlines, r2) := r1.below 7
    let rec lines : Nat → Nat → XorShift → List Char → List Char × XorShift
      | 0, _, r, acc => (acc, r)
      | k + 1, idx, r, acc =>
        let (acc, r) := if idx > 0 then
            let (si, r') := r.below separators.length
            (acc ++ separators[si]!.toList, r')
          else (acc, r)
        let (len, r) := r.below 12
        let (cs, r) := genChars r len
        lines k (idx + 1) r (acc ++ cs)
    let (cs, r3) := lines nlines 0 r2 []
    let (d1, r4) := r3.below 10
    let (cs, r5) := if d1 < 3 then
        let (i, r') := r4.below 3
        ([['\n', ' ', Char.ofNat 0xA0][i]!] ++ cs, r')
      else (cs, r4)
    let (d2, r6) := r5.below 10
    if d2 < 3 then
      let (i, r7) := r6.below 4
      (String.mk (cs ++ [['\n', ' ', '\r', Char.ofNat 0xA0][i]!]), r7)
    else (String.mk cs, r6)

def corpus : List String :=
  exhaustive ['a', ' ', '\n', '\r', Char.ofNat 0xA0, '\t'] 5 ++
  exhaustive ['a', '\n', Char.ofNat 0x0B, Char.ofNat 0x200B, Char.ofNat 0x3000] 4 ++
  targetedCases ++
  (let rec go : Nat → XorShift → List String → List String
     | 0, _, acc => acc.reverse
     | k + 1, r, acc =>
       let (s, r') := genRandomCase r
       go k r' (s :: acc)
   go 30000 ⟨20261223⟩ [])


/- ---------- oracle types ---------- -/
structure ExtTask where
  ext : String
  seed : Nat
  params : List (String × String)
  prompt : String
  ideal : String
  metadata : List (String × String)
  uniq : Bool
  deriving DecidableEq

structure Score where
  v : Nat
  c : Nat
  f : Nat
  cls : String
  deriving DecidableEq

def paramLookup (ps : List (String × String)) (key : String) : Option String :=
  (ps.find? (fun p => p.1 == key)).map Prod.snd

def paramUsize (ps : List (String × String)) (key : String) (dflt : Nat) : Nat :=
  match paramLookup ps key with
  | some v => (parseNat v).getD dflt
  | none => dflt

def genRelPure (mode count seed : Nat) (params : List (String × String)) :
    Except String ExtTask :=
  let level := paramUsize params "level" 0
  let rulesP := paramLookup params "rules"
  if mode == 12 then Except.error "stub relational generate failed"
  else if (match rulesP with
           | some v => match parseNat v with
                       | some r => r >= 100000 && mode != 34
                       | none => false
           | none => false) then
    Except.error ("stub infeasible rules " ++ rulesP.getD "")
  else
    let ideal := "R" ++ toString (seed % 10) ++ " L" ++ toString level ++
      " AAAA\nBBBB " ++ toString seed ++ " CCCC\nDDDD EEEE FFFF"
    let prompt0 := "Solve relational seed " ++ toString seed ++ " level " ++
      toString level ++ " size " ++ (paramLookup params "size").getD "-" ++
      " symbols " ++ (paramLookup params "symbols").getD "-" ++
      " rules " ++ rulesP.getD "-"
    let prompt := if mode == 14 then ideal
      else if mode == 16 then "Solve relational task"
      else if mode == 15 && count >= 1 then prompt0 ++ " again"
      else prompt0
    let rulesMeta := if mode == 33 then "299"
      else match rulesP with
           | some v => v
           | none => toString (10 + level)
    let metadata := [("level", toString level), ("rules", rulesMeta),
                     ("seed", toString seed)] ++
      (if mode == 47 && count >= 1 then [("again", "1")] else [])
    let outParams := params ++
      (if mode == 48 && count >= 1 then [("again", "1")] else [])
    Except.ok ⟨"relational-rules", seed, outParams, prompt, ideal,
      metadata, mode != 1⟩

def genNestPure (mode seed : Nat) (params : List (String × String)) :
    Except String ExtTask :=
  if mode == 19 then Except.error "stub nested generate failed"
  else
    let depth := paramUsize params "depth" 1
    let level := paramUsize params "level" 0
    Except.ok ⟨"nested-attack", seed, params,
      "Solve nested seed " ++ toString seed ++ " depth " ++
        toString depth ++ " level " ++ toString level,
      "N" ++ toString (seed % 10) ++ " D" ++ toString depth ++
        " AAAA\nBBBB " ++ toString seed ++ " CCCC\nDDDD EEEE FFFF",
      [("depth", toString depth), ("level", toString level),
        ("rules", if mode == 33 then "299" else "10"),
        ("seed", toString seed)],
      mode != 17⟩

def scorePure (mode : Nat) (nested : Bool) (task : ExtTask) (answer : String) :
    Except String Score :=
  if !nested && mode == 13 then Except.error "stub relational score failed"
  else
    let rel := if answer == task.ideal then "exact"
      else if answer == task.ideal ++ "\n#mutation" then "mutated"
      else if answer.isEmpty then "empty" else "other"
    let base : Score := match rel with
      | "exact" => ⟨4, 4, 4, if nested then "nested_exact" else "exact"⟩
      | "mutated" => ⟨0, 4, 2, "right_answer_wrong_encoding"⟩
      | "empty" => ⟨0, 0, 0, "both_wrong"⟩
      | _ => ⟨0, 2, 3, "wrong_answer_right_encoding"⟩
    Except.ok (match nested, rel, mode with
      | false, "exact", 2 => { base with v := 0 }
      | false, "exact", 3 => { base with c := 2 }
      | false, "exact", 4 => { base with f := 2 }
      | false, "exact", 5 => { base with cls := "wrong" }
      | false, "mutated", 6 => { base with v := 4 }
      | false, "mutated", 7 => { base with c := 2 }
      | false, "mutated", 8 => { base with f := 4 }
      | false, "empty", 9 => { base with c := 2 }
      | false, "other", 10 => { base with v := 4 }
      | false, "other", 11 => { base with c := 4 }
      | true, "exact", 18 => { base with cls := "exact" }
      | true, "mutated", 20 => { base with v := 4 }
      | true, "empty", 46 => { base with c := 2 }
      | _, _, _ => base)

inductive Criterion where
  | seedSearch | difficultyEscalation | flawTargeting
  | nestedDepth | ruleDensity | crossLawInterlock
  deriving DecidableEq

def Criterion.name : Criterion → String
  | .seedSearch => "seed-search"
  | .difficultyEscalation => "difficulty-escalation"
  | .flawTargeting => "flaw-targeting"
  | .nestedDepth => "nested-depth"
  | .ruleDensity => "rule-density"
  | .crossLawInterlock => "cross-law-interlock"

def Criterion.dbg : Criterion → String
  | .seedSearch => "SeedSearch"
  | .difficultyEscalation => "DifficultyEscalation"
  | .flawTargeting => "FlawTargeting"
  | .nestedDepth => "NestedDepth"
  | .ruleDensity => "RuleDensity"
  | .crossLawInterlock => "CrossLawInterlock"

def Criterion.all : List Criterion :=
  [.seedSearch, .difficultyEscalation, .flawTargeting,
   .nestedDepth, .ruleDensity, .crossLawInterlock]

def Criterion.next : Criterion → Criterion
  | .seedSearch => .difficultyEscalation
  | .difficultyEscalation => .flawTargeting
  | .flawTargeting => .nestedDepth
  | .nestedDepth => .ruleDensity
  | .ruleDensity => .crossLawInterlock
  | .crossLawInterlock => .seedSearch

structure Plan where
  headline : Bool
  criterion : Criterion
  attempts : Nat
  failures : Nat
  status : String
  nextParams : List (String × String)
  deriving DecidableEq

def attackPure (mode : Nat) (criterion : Criterion) (budget : Nat)
    (params : List (String × String)) (outcomes : String) : Plan :=
  let attempts := outcomes.toList.length
  let failures := (outcomes.toList.filter (· == '0')).length
  let passes := (outcomes.toList.filter (· == '1')).length
  let status := if mode == 24 then "continue"
    else if failures > 0 then "flaw_found"
    else if attempts >= budget then "budget_exhausted_all_pass"
    else "continue"
  let baseLevel := paramUsize params "level" 6
  let baseDepth := paramUsize params "depth" 1
  let level := baseLevel +
    (if criterion == .difficultyEscalation && mode != 26 then passes else 0)
  let depth := baseDepth +
    (if criterion == .nestedDepth then passes else 0)
  { headline := mode == 21,
    criterion := if mode == 43 then criterion.next else criterion,
    attempts := if mode == 22 then attempts + 1 else attempts,
    failures := if mode == 23 then 0 else failures,
    status := status,
    nextParams := (if mode == 25 then []
                   else [("criterion", criterion.name)]) ++
      [("level", toString level), ("depth", toString depth)] }

structure Report where
  breaking : Option Nat
  status : String
  attempted : Nat
  passes : Nat
  loHalf : Nat
  hiHalf : Nat
  deriving DecidableEq

def breakReportPure (mode : Nat) (results : List (Nat × Bool)) : Report :=
  let attempted := results.length
  let passes := (results.filter Prod.snd).length
  let firstFail := (results.find? (fun r => !r.2)).map Prod.fst
  let (breaking, status) : Option Nat × String := match firstFail with
    | none => (none, "not_broken_within_range")
    | some l => if passes == 0 then (some l, "breaks_at_floor")
                else (some l, "broken")
  let pct := if attempted == 0 then 0 else passes * 100 / attempted
  let loHalf := min 200 (2 * pct)
  let hiHalf := min 200 (loHalf + 25)
  { breaking := if mode == 27 then none else breaking,
    status := if mode == 28 then "broken" else status,
    attempted := if mode == 29 then attempted + 1 else attempted,
    passes := if mode == 44 then passes + 1 else passes,
    loHalf := if mode == 30 then 100 else loHalf,
    hiHalf := if mode == 30 then 100 else hiHalf }

def breakAllocPure (mode count lo hi : Nat) : List Nat :=
  if mode == 32 then []
  else if count == 0 then []
  else if lo > hi then if mode == 45 then [lo] else []
  else if mode == 31 || lo == hi then List.replicate count lo
  else (List.range count).map (fun i => lo + i % (hi - lo + 1))

/- oracle wrappers with call logging -/
def genRel (seed : Nat) (params : List (String × String)) :
    M (Except String ExtTask) := do
  let mode ← getMode
  let count ← bumpRel
  let r := genRelPure mode count seed params
  match r with
  | Except.error e => logCall ("gen_rel seed=" ++ toString seed ++
      " params=" ++ dbgPairs params ++ " -> err " ++ dbgStr e)
  | Except.ok t => logCall ("gen_rel seed=" ++ toString seed ++
      " params=" ++ dbgPairs params ++ " -> ok prompt=" ++ dbgStr t.prompt ++
      " ideal=" ++ dbgStr t.ideal ++ " unique=" ++ boolStr t.uniq ++
      " metadata=" ++ dbgPairs t.metadata ++ " extension=" ++
      dbgStr t.ext ++ " params_out=" ++ dbgPairs t.params)
  pure r

def genNest (seed : Nat) (params : List (String × String)) :
    M (Except String ExtTask) := do
  let mode ← getMode
  let _ ← bumpNest
  let r := genNestPure mode seed params
  match r with
  | Except.error e => logCall ("gen_nest seed=" ++ toString seed ++
      " params=" ++ dbgPairs params ++ " -> err " ++ dbgStr e)
  | Except.ok t => logCall ("gen_nest seed=" ++ toString seed ++
      " params=" ++ dbgPairs params ++ " -> ok prompt=" ++ dbgStr t.prompt ++
      " ideal=" ++ dbgStr t.ideal ++ " unique=" ++ boolStr t.uniq ++
      " metadata=" ++ dbgPairs t.metadata ++ " extension=" ++
      dbgStr t.ext ++ " params_out=" ++ dbgPairs t.params)
  pure r

def score (nested : Bool) (task : ExtTask) (answer : String) :
    M (Except String Score) := do
  let mode ← getMode
  let r := scorePure mode nested task answer
  let tag := if nested then "score_nest" else "score_rel"
  match r with
  | Except.error e => logCall (tag ++ " ideal=" ++ dbgStr task.ideal ++
      " answer=" ++ dbgStr answer ++ " -> err " ++ dbgStr e)
  | Except.ok s => logCall (tag ++ " ideal=" ++ dbgStr task.ideal ++
      " answer=" ++ dbgStr answer ++ " -> verdict_q=" ++ toString s.v ++
      " content_q=" ++ toString s.c ++ " form_q=" ++ toString s.f ++
      " class=" ++ dbgStr s.cls)
  pure r

def attackPlan (criterion : Criterion) (budget : Nat)
    (params : List (String × String)) (outcomes : String) :
    M (Except String Plan) := do
  let mode ← getMode
  let plan := attackPure mode criterion budget params outcomes
  logCall ("attack criterion=" ++ criterion.name ++ " budget=" ++
    toString budget ++ " params=" ++ dbgPairs params ++ " outcomes=" ++
    dbgStr outcomes ++ " -> headline=" ++ boolStr plan.headline ++
    " attempts=" ++ toString plan.attempts ++ " failures=" ++
    toString plan.failures ++ " status=" ++ dbgStr plan.status ++
    " next_params=" ++ dbgPairs plan.nextParams ++ " criterion_out=" ++
    plan.criterion.name)
  pure (Except.ok plan)

def breakReport (results : List (Nat × Bool)) : M Report := do
  let mode ← getMode
  let rep := breakReportPure mode results
  logCall ("break_report results=" ++ dbgResults results ++ " -> breaking=" ++
    dbgOptUsize rep.breaking ++ " status=" ++ dbgStr rep.status ++
    " attempted=" ++ toString rep.attempted ++ " passes=" ++
    toString rep.passes ++ " interval_half=(" ++ toString rep.loHalf ++
    "," ++ toString rep.hiHalf ++ ")")
  pure rep

def breakAlloc (count lo hi : Nat) : M (List Nat) := do
  let mode ← getMode
  let alloc := breakAllocPure mode count lo hi
  logCall ("break_alloc count=" ++ toString count ++ " lo=" ++ toString lo ++
    " hi=" ++ toString hi ++ " -> " ++ dbgVecUsize alloc)
  pure alloc

/- ---------- segment helpers ---------- -/
def mutated (ideal : String) : String := ideal ++ "\n#mutation"

def isAlnumAscii (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

def flipped (ideal : String) : String :=
  let rec go : List Char → List Char
    | [] => []
    | c :: cs => if isAlnumAscii c then (if c == 'Z' then 'Y' else 'Z') :: cs
                 else c :: go cs
  String.mk (go ideal.toList)

def reversedLines (ideal : String) : String :=
  String.intercalate "\n" ((specLines ideal.toList).reverse.map String.mk)

def containsSub (hay needle : String) : Bool :=
  let h := hay.toList
  let n := needle.toList
  if n.isEmpty then true
  else
    let rec starts : List Char → List Char → Bool
      | [], [] => true
      | _ :: _, [] => true
      | [], _ :: _ => false
      | a :: as, b :: bs => a == b && starts as bs
    let rec go : List Char → Bool
      | [] => false
      | l@(_ :: t) => starts l n || go t
    go h

def trimStr (s : String) : String := String.mk (specTrim s.toList)
def linesStr (s : String) : List String := (specLines s.toList).map String.mk
def byteLen (s : String) : Nat :=
  s.toList.foldl (fun acc c =>
    acc + (if c.toNat < 0x80 then 1 else if c.toNat < 0x800 then 2
           else if c.toNat < 0x10000 then 3 else 4)) 0
def distinctCount (xs : List String) : Nat :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).length
def distinctNatCount (xs : List Nat) : Nat :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).length


/- ---------- segment tests, assertion order preserved ---------- -/
def test0 : M Unit := do
  for level in [0, 4, 8, 12, 16, 20] do
    for seed in [1, 7, 42, 1000] do
      let msg := "level " ++ toString level ++ " seed " ++ toString seed
      let p := [("level", toString level)]
      let task ← unwrapRes (← genRel seed p)
      assertTrue task.uniq msg
      let ideal ← unwrapRes (← score false task task.ideal)
      assertEqGen dbgFloatQ ideal.v 4 (some msg)
      assertEqGen dbgFloatQ ideal.c 4 (some msg)
      assertEqGen dbgFloatQ ideal.f 4 (some msg)
      assertEqGen dbgStr ideal.cls "exact" (some msg)
      let bad ← unwrapRes (← score false task (mutated task.ideal))
      assertEqGen dbgFloatQ bad.v 0 (some msg)
      assertEqGen dbgFloatQ bad.c 4 (some msg)
      assertTrue (bad.f < 4) msg
      let empty ← unwrapRes (← score false task "")
      assertEqGen dbgFloatQ empty.v 0 (some msg)
      assertEqGen dbgFloatQ empty.c 0 (some msg)
      let flip := flipped task.ideal
      assertNeGen dbgStr flip task.ideal (some msg)
      let flipScore ← unwrapRes (← score false task flip)
      assertEqGen dbgFloatQ flipScore.v 0
        (some ("flip level " ++ toString level ++ " seed " ++ toString seed))
      let rev := reversedLines task.ideal
      assertNeGen dbgStr rev task.ideal (some msg)
      let revScore ← unwrapRes (← score false task rev)
      assertEqGen dbgFloatQ revScore.v 0
        (some ("rev level " ++ toString level ++ " seed " ++ toString seed))
      assertTrue (revScore.c < 4)
        ("rev content level " ++ toString level ++ " seed " ++ toString seed)
      let again ← unwrapRes (← genRel seed p)
      assertEqGen dbgStr task.prompt again.prompt none
      assertEqGen dbgStr task.ideal again.ideal none
      assertEqGen dbgPairs task.metadata again.metadata none
      assertEqGen dbgPairs task.params again.params none
      assertEqGen boolStr task.uniq again.uniq none
      assertEqGen dbgStr task.ext again.ext none
      assertTrue (!containsSub task.prompt (trimStr task.ideal))
        ("ideal leaked at level " ++ toString level ++ " seed " ++ toString seed)
      for line in linesStr task.ideal do
        if byteLen line >= 8 then
          assertTrue (!containsSub task.prompt line)
            ("ideal line leaked at level " ++ toString level ++ " seed " ++
             toString seed ++ ": " ++ dbgStr line)

def test1 : M Unit := do
  let p := [("level", "8")]
  let mut prompts : List String := []
  for seed in List.range 30 do
    let task ← unwrapRes (← genRel seed p)
    prompts := prompts ++ [task.prompt]
  assertEqGen toString (distinctCount prompts) 30 none

def test2 : M Unit := do
  for depth in [1, 2, 3] do
    for seed in [3, 11, 99] do
      let msg := "depth " ++ toString depth ++ " seed " ++ toString seed
      let p := [("depth", toString depth), ("level", "6")]
      let task ← unwrapRes (← genNest seed p)
      assertTrue task.uniq msg
      let ideal ← unwrapRes (← score true task task.ideal)
      assertEqGen dbgFloatQ ideal.v 4 (some msg)
      assertEqGen dbgFloatQ ideal.c 4 (some msg)
      assertEqGen dbgFloatQ ideal.f 4 (some msg)
      assertEqGen dbgStr ideal.cls "nested_exact" (some msg)
      let bad ← unwrapRes (← score true task (mutated task.ideal))
      assertEqGen dbgFloatQ bad.v 0 (some msg)
      let empty ← unwrapRes (← score true task "")
      assertEqGen dbgFloatQ empty.v 0 (some msg)
      assertEqGen dbgFloatQ empty.c 0 (some msg)
      let flip := flipped task.ideal
      assertNeGen dbgStr flip task.ideal (some msg)
      let flipScore ← unwrapRes (← score true task flip)
      assertEqGen dbgFloatQ flipScore.v 0
        (some ("flip depth " ++ toString depth ++ " seed " ++ toString seed))
      let again ← unwrapRes (← genNest seed p)
      assertEqGen dbgStr task.prompt again.prompt none
      assertEqGen dbgStr task.ideal again.ideal none
      assertEqGen dbgPairs task.metadata again.metadata none

def test3 : M Unit := do
  for criterion in Criterion.all do
    for outcomes in ["", "1", "111", "0", "110"] do
      let msg := criterion.name ++ " " ++ outcomes
      let plan ← unwrapRes (← attackPlan criterion 50 [("level", "6")] outcomes)
      assertTrue (!plan.headline) msg
      assertEqGen Criterion.dbg plan.criterion criterion (some msg)
      assertEqGen toString plan.attempts outcomes.toList.length (some msg)
      assertEqGen toString plan.failures
        (outcomes.toList.filter (· == '0')).length (some msg)
      let expectedStatus := if plan.failures > 0 then "flaw_found" else "continue"
      assertEqGen dbgStr plan.status expectedStatus (some msg)
      assertTrue (plan.nextParams.any
          (fun kv => kv.1 == "criterion" && kv.2 == criterion.name))
        (msg ++ ": next_params " ++ dbgPairs plan.nextParams)
    let plan ← unwrapRes (← attackPlan criterion 3 [("level", "6")] "111")
    assertEqGen dbgStr plan.status "budget_exhausted_all_pass"
      (some criterion.name)
    assertTrue (!plan.headline) "assertion failed: !plan.headline"
    let plan ← unwrapRes (← attackPlan criterion 3 [("level", "6")] "110")
    assertEqGen dbgStr plan.status "flaw_found" (some criterion.name)
  let levelOf := fun (plan : Plan) => do
    let kv ← unwrapOpt (plan.nextParams.find? (fun kv => kv.1 == "level"))
    unwrapParse kv.2
  let esc := fun (outcomes : String) => do
    let criterion ← unwrapOpt
      (Criterion.all.find? (fun c => c.name == "difficulty-escalation"))
    unwrapRes (← attackPlan criterion 50 [("level", "6")] outcomes)
  assertEqGen toString (← levelOf (← esc "")) 6 none
  assertEqGen toString (← levelOf (← esc "1")) 7 none
  assertEqGen toString (← levelOf (← esc "111")) 9 none

def test4 : M Unit := do
  let results := (List.range 13).map (fun level => (level, decide (level < 8)))
  let report ← breakReport results
  assertEqGen dbgOptUsize report.breaking (some 8) none
  assertEqGen dbgStr report.status "broken" none
  assertTrue (report.loHalf < report.hiHalf)
    "assertion failed: report.score_interval.0 < report.score_interval.1"
  let report ← breakReport [(0, true), (5, true), (10, true)]
  assertEqGen dbgOptUsize report.breaking none none
  assertEqGen dbgStr report.status "not_broken_within_range" none
  let report ← breakReport [(2, false), (3, false)]
  assertEqGen dbgOptUsize report.breaking (some 2) none
  assertEqGen dbgStr report.status "breaks_at_floor" none
  let report ← breakReport results
  assertEqGen toString report.attempted 13 none
  assertEqGen toString report.passes 8 none
  assertTrue (report.loHalf <= 200)
    "assertion failed: (0.0..=100.0).contains(&report.score_interval.0)"
  assertTrue (report.hiHalf <= 200)
    "assertion failed: (0.0..=100.0).contains(&report.score_interval.1)"
  let alloc ← breakAlloc 50 0 20
  assertEqGen toString alloc.length 50 none
  assertTrue (alloc.all (· <= 20))
    "assertion failed: alloc.iter().all(|level| *level <= 20)"
  assertEqGen toString (distinctNatCount alloc) 21
    (some "allocation must cover all levels")
  assertTrue (← breakAlloc 0 0 20).isEmpty
    "assertion failed: break_allocation(0, 0, 20).is_empty()"
  assertTrue (← breakAlloc 5 10 3).isEmpty
    "assertion failed: break_allocation(5, 10, 3).is_empty()"
  assertEqGen dbgVecUsize (← breakAlloc 7 4 4) [4, 4, 4, 4, 4, 4, 4] none
  assertEqGen toString (← breakAlloc 1 0 20).length 1 none

def test5 : M Unit := do
  let p := [("level", "40"), ("size", "24"), ("symbols", "40"),
            ("rules", "300")]
  let task ← unwrapRes (← genRel 5 p)
  assertTrue task.uniq "assertion failed: task.unique"
  let s ← unwrapRes (← score false task task.ideal)
  assertEqGen dbgFloatQ s.v 4 none
  let rulesStr ← unwrapOpt (paramLookup task.metadata "rules")
  let rules ← unwrapParse rulesStr
  assertTrue (rules >= 300) ("rules " ++ toString rules)
  let nested ← unwrapRes (← genNest 5 [("depth", "12"), ("level", "30")])
  let s ← unwrapRes (← score true nested nested.ideal)
  assertEqGen dbgFloatQ s.v 4 none
  let r ← genRel 5 [("size", "4"), ("symbols", "3"), ("rules", "100000")]
  assertTrue (match r with | Except.error _ => true | Except.ok _ => false)
    "assertion failed: RelationalRules.generate(5,\n        &params(&[(\"size\", \"4\"), (\"symbols\", \"3\"),\n                            (\"rules\", \"100000\")])).is_err()"

/- whitespace tests: pure loops (calls unlogged), panic = Except error -/
def eqPanic (dbg : String → String) (left right : String)
    (msg : Option String) : Except String Unit :=
  if left == right then Except.ok ()
  else Except.error ("assertion `left == right` failed" ++
    (match msg with | some m => ": " ++ m | none => "") ++
    "\n  left: " ++ dbg left ++ "\n right: " ++ dbg right)

def test6Pure (mode : Nat) : Except String Unit := do
  let cases := corpus
  if cases.length != 40140 then
    Except.error ("assertion `left == right` failed: corpus size drifted" ++
      "\n  left: " ++ toString cases.length ++ "\n right: 40140")
  else
    let decls : List Decl := [.drop, .collapse, .exact]
    let rec goCases : List String → Nat → Except String Nat
      | [], comparisons => Except.ok comparisons
      | case :: rest, comparisons => do
        let rec goDecls : List Decl → Nat → Except String Nat
          | [], n => Except.ok n
          | decl :: ds, n => do
            let executed := oracleNormalize mode decl case
            let spec := specNormalize decl case
            eqPanic dbgStr executed spec (some
              ("decl " ++ dbgDecl decl ++ " case " ++ dbgStr case ++
               ": executed " ++ dbgStr executed ++ " != spec " ++ dbgStr spec))
            eqPanic dbgStr (oracleNormalize mode decl executed) executed (some
              ("decl " ++ dbgDecl decl ++ " case " ++ dbgStr case))
            goDecls ds (n + 1)
        let comparisons ← goDecls decls comparisons
        eqPanic dbgStr (oracleNormalizeLineWS mode case)
          (oracleNormalize mode .drop case) none
        let _ ← (if oracleLineWSEquiv mode case case then Except.ok ()
          else Except.error
            "assertion failed: line_whitespace_equivalent(case, case)")
        goCases rest comparisons
    let comparisons ← goCases cases 0
    if comparisons == 120420 then Except.ok ()
    else Except.error ("assertion `left == right` failed" ++
      "\n  left: " ++ toString comparisons ++ "\n right: 120420")

def test7Pure : Except String Unit :=
  let count := (List.range 0x110000).foldl (fun acc n =>
    if 0xD800 <= n && n <= 0xDFFF then acc
    else if isRustWS n then acc + 1 else acc) 0
  if count == 25 then Except.ok ()
  else Except.error ("assertion `left == right` failed" ++
    "\n  left: " ++ toString count ++ "\n right: 25")

def test8 : M Unit := do
  let mode ← getMode
  assertEqGen dbgStr (oracleNormalize mode .drop "a\n\u00A0\nb") "a\nb" none
  assertTrue (oracleEquivalent mode .drop "a\n\u00A0\nb" "a\nb")
    "assertion failed: DropBlankLines.equivalent(\"a\\n\\u{00A0}\\nb\", \"a\\nb\")"
  assertTrue (!oracleEquivalent mode .drop "\u200B" "")
    "assertion failed: !DropBlankLines.equivalent(\"\\u{200B}\", \"\")"
  assertTrue (!oracleEquivalent mode .drop "\uFEFF" "")
    "assertion failed: !DropBlankLines.equivalent(\"\\u{FEFF}\", \"\")"
  for decl in [Decl.drop, Decl.collapse, Decl.exact] do
    assertTrue (!oracleEquivalent mode decl "a  b" "a b")
      ("decl " ++ dbgDecl decl)
    assertTrue (!oracleEquivalent mode decl "a\nb" "b\na")
      ("decl " ++ dbgDecl decl)
    assertTrue (!oracleEquivalent mode decl "\u00E9" "e\u0301")
      ("decl " ++ dbgDecl decl)
  assertEqGen dbgStr (oracleNormalize mode .collapse "a\n\nb") "a\n\nb" none
  assertEqGen dbgStr (oracleNormalize mode .drop "a\n\nb") "a\nb" none
  assertTrue (!oracleEquivalent mode .exact "a\n" "a")
    "assertion failed: !ExactStated.equivalent(\"a\\n\", \"a\")"
  assertTrue (oracleEquivalent mode .drop "a\n" "a")
    "assertion failed: DropBlankLines.equivalent(\"a\\n\", \"a\")"
  assertTrue (!oracleEquivalent mode .drop "a\rb" "a\nb")
    "assertion failed: !DropBlankLines.equivalent(\"a\\rb\", \"a\\nb\")"
  assertTrue (oracleEquivalent mode .drop "a\r" "a")
    "assertion failed: DropBlankLines.equivalent(\"a\\r\", \"a\")"

def runTest (idx mode : Nat) : Nat × String × String × List String :=
  let test : M Unit := match idx with
    | 0 => test0
    | 1 => test1
    | 2 => test2
    | 3 => test3
    | 4 => test4
    | 5 => test5
    | 6 => fun s => (test6Pure s.mode, s)
    | 7 => fun s => (test7Pure, s)
    | _ => test8
  match test { mode := mode } with
  | (Except.ok (), s) => (0, "HARNESS ok\n", "", s.calls.reverse)
  | (Except.error msg, s) =>
    (101, "HARNESS FAILED\nPANIC: " ++ msg ++ "\n", "", s.calls.reverse)


/- ---------- theorems + explicit refutations ---------- -/
def sampleTask : ExtTask :=
  { ext := "relational-rules", seed := 7, params := [("level", "8")],
    prompt := "Solve relational seed 7 level 8 size - symbols - rules -",
    ideal := "R7 L8 AAAA\nBBBB 7 CCCC\nDDDD EEEE FFFF",
    metadata := [("level", "8"), ("rules", "18"), ("seed", "7")],
    uniq := true }

theorem thm_spec_drop : specNormalize .drop "a\n\nb" = "a\nb" := by decide
theorem thm_spec_collapse : specNormalize .collapse "a\n\nb" = "a\n\nb" := by decide
theorem thm_spec_exact : specNormalize .exact "a\n" = "a\n" := by decide
theorem thm_spec_nbsp_blank : specNormalize .drop "a\n\u00A0\nb" = "a\nb" := by decide
theorem thm_spec_zwsp_content : specNormalize .drop "\u200B" = "\u200B" := by decide
theorem thm_spec_lines_crlf :
    specLines "a\r\nb".toList = [['a'], ['b']] := by decide
theorem thm_ws_members : isRustWS 160 = true ∧ isRustWS 12288 = true ∧
    isRustWS 8239 = true ∧ isRustWS 9 = true := by decide
theorem thm_flipped : flipped "R7 L8 AAAA" = "Z7 L8 AAAA" := by decide
theorem thm_reversed : reversedLines "a\nb\nc" = "c\nb\na" := by decide
theorem thm_mutated : mutated "x" = "x\n#mutation" := by decide
theorem thm_alloc_len : (breakAllocPure 0 50 0 20).length = 50 := by decide
theorem thm_alloc_covers : distinctNatCount (breakAllocPure 0 50 0 20) = 21 := by decide
theorem thm_alloc_degenerate : breakAllocPure 0 5 10 3 = [] ∧
    breakAllocPure 0 7 4 4 = [4, 4, 4, 4, 4, 4, 4] := by decide
theorem thm_break_broken :
    (breakReportPure 0 [(0, true), (1, false)]).breaking = some 1 ∧
    (breakReportPure 0 [(0, true), (1, false)]).status = "broken" := by decide
theorem thm_attack_escalates :
    (attackPure 0 .difficultyEscalation 50 [("level", "6")] "111").nextParams =
      [("criterion", "difficulty-escalation"), ("level", "9"),
       ("depth", "1")] := by decide
theorem thm_attack_no_headline :
    (attackPure 0 .seedSearch 50 [("level", "6")] "0").headline = false := by decide
theorem thm_score_exact :
    (scorePure 0 false sampleTask sampleTask.ideal).toOption.map Score.v =
      some 4 := by decide
theorem thm_gen_prompt :
    (genRelPure 0 0 7 [("level", "8")]).toOption.map ExtTask.prompt =
      some "Solve relational seed 7 level 8 size - symbols - rules -" := by decide
theorem thm_oracle35_identity : oracleNormalize 35 .drop " a " = " a " := by decide
theorem thm_dbg_escape : hexDigit 10 = 'a' ∧ isDebugEscaped 0xA0 = true := by decide
theorem thm_targeted_len : targetedCases.length = 28 := by decide
theorem thm_exhaustive_len : (exhaustive ['a', ' '] 2).length = 7 := by decide
theorem thm_contains : containsSub "Solve relational seed 7" "seed 7" = true := by decide

theorem refute_mutated_verdict :
    (scorePure 0 false sampleTask (mutated sampleTask.ideal)).toOption.map
      Score.v ≠ some 4 := by decide
theorem refute_mutated_content_perfect_yet_zero :
    (scorePure 0 false sampleTask (mutated sampleTask.ideal)).toOption.map
      (fun s => (s.v, s.c)) = some (0, 4) := by decide
theorem refute_drop_eq_collapse :
    specNormalize .drop "a\n\nb" ≠ specNormalize .collapse "a\n\nb" := by decide
theorem refute_nbsp_is_content : specNormalize .drop "\u00A0" ≠ "\u00A0" := by decide
theorem refute_zwsp_is_blank : specNormalize .drop "\u200B" ≠ "" := by decide
theorem refute_exact_absorbs :
    oracleEquivalent 0 .exact "a\n" "a" = false := by decide
theorem refute_lone_cr_break :
    oracleEquivalent 0 .drop "a\rb" "a\nb" = false := by decide
theorem refute_alloc_constant_covers :
    distinctNatCount (breakAllocPure 31 50 0 20) ≠ 21 := by decide
theorem refute_headline_always_false :
    (attackPure 21 .seedSearch 50 [] "").headline ≠ false := by decide
theorem refute_breaking_always_none :
    (breakReportPure 0 [(0, false)]).breaking ≠ none := by decide
theorem refute_zwsp_whitespace : isRustWS 0x200B = false := by decide
theorem refute_flipped_eq_ideal : flipped sampleTask.ideal ≠ sampleTask.ideal := by decide
theorem refute_reversed_eq_ideal :
    reversedLines sampleTask.ideal ≠ sampleTask.ideal := by decide
theorem refute_prompt_eq_ideal_mode0 :
    (genRelPure 0 0 7 [("level", "8")]).toOption.map
      (fun t => t.prompt == t.ideal) = some false := by decide
theorem refute_identity_idempotent_yet_wrong :
    oracleNormalize 35 .drop " " = " " ∧
    oracleNormalize 35 .drop " " ≠ specNormalize .drop " " := by decide
theorem refute_status_always_continue :
    (attackPure 0 .seedSearch 3 [] "111").status ≠ "continue" := by decide
theorem refute_interval_degenerate_mode0 :
    (breakReportPure 0 ((List.range 13).map (fun l => (l, decide (l < 8))))).loHalf ≠
    (breakReportPure 0 ((List.range 13).map (fun l => (l, decide (l < 8))))).hiHalf := by
  decide

#print axioms thm_spec_drop
#print axioms thm_spec_collapse
#print axioms thm_spec_exact
#print axioms thm_spec_nbsp_blank
#print axioms thm_spec_zwsp_content
#print axioms thm_spec_lines_crlf
#print axioms thm_ws_members
#print axioms thm_flipped
#print axioms thm_reversed
#print axioms thm_mutated
#print axioms thm_alloc_len
#print axioms thm_alloc_covers
#print axioms thm_alloc_degenerate
#print axioms thm_break_broken
#print axioms thm_attack_escalates
#print axioms thm_attack_no_headline
#print axioms thm_score_exact
#print axioms thm_gen_prompt
#print axioms thm_oracle35_identity
#print axioms thm_dbg_escape
#print axioms thm_targeted_len
#print axioms thm_exhaustive_len
#print axioms thm_contains
#print axioms refute_mutated_verdict
#print axioms refute_mutated_content_perfect_yet_zero
#print axioms refute_drop_eq_collapse
#print axioms refute_nbsp_is_content
#print axioms refute_zwsp_is_blank
#print axioms refute_exact_absorbs
#print axioms refute_lone_cr_break
#print axioms refute_alloc_constant_covers
#print axioms refute_headline_always_false
#print axioms refute_breaking_always_none
#print axioms refute_zwsp_whitespace
#print axioms refute_flipped_eq_ideal
#print axioms refute_reversed_eq_ideal
#print axioms refute_prompt_eq_ideal_mode0
#print axioms refute_identity_idempotent_yet_wrong
#print axioms refute_status_always_continue
#print axioms refute_interval_degenerate_mode0

end Corr
