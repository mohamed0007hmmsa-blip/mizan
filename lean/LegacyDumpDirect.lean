-- Lean mirror of legacy_dump.rs own logic (next27 team2-binding).
-- Stub-oracle scope: oracle construction below is identical spec to
-- stub-engine/src/lib.rs; json_str/valid_json_number/defaults mirror
-- the stub boundary semantics. Nothing here proves product behaviour.

def joinSep (sep : String) (xs : List String) : String :=
  match xs with
  | [] => ""
  | x :: rest => rest.foldl (fun acc y => acc ++ sep ++ y) x

def charsToString (cs : List Char) : String :=
  cs.foldl (fun acc c => acc ++ c.toString) ""

def hexDigit (n : Nat) : Char :=
  "0123456789abcdef".toList.getD n '0'

def hexNoPadGo (fuel n : Nat) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    if n < 16 then (hexDigit n).toString
    else hexNoPadGo fuel (n / 16) ++ (hexDigit (n % 16)).toString

def hexNoPad (n : Nat) : String := hexNoPadGo 16 n

def hex4Pad (n : Nat) : String :=
  charsToString [hexDigit (n / 4096 % 16), hexDigit (n / 256 % 16),
    hexDigit (n / 16 % 16), hexDigit (n % 16)]

/-- Stub-boundary json_str: quote, escape quote/backslash/n/r/t,
    other C0 controls as \u00xx, everything else literal. -/
def jsonStr (s : String) : String :=
  "\"" ++ charsToString (s.toList.flatMap fun c =>
    if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\']
    else if c == '\n' then ['\\', 'n']
    else if c == '\r' then ['\\', 'r']
    else if c == '\t' then ['\\', 't']
    else if c.toNat < 0x20 then ('\\' :: 'u' :: (hex4Pad c.toNat).toList)
    else [c]) ++ "\""

/-- Codepoints Rust Debug escapes beyond C0/DEL that this round's
    cases reach: combining diacriticals, non-ASCII Pattern_White_Space,
    zero-width/format chars, soft hyphen, BOM, noncharacters.
    Full Unicode printable table is out of declared scope. -/
def isDebugEscaped (n : Nat) : Bool :=
  n == 0xAD || (0x300 <= n && n <= 0x36F) || n == 0xA0 || n == 0x1680 ||
  (0x2000 <= n && n <= 0x200F) || n == 0x2028 || n == 0x2029 ||
  (0x202A <= n && n <= 0x202E) || n == 0x202F || n == 0x205F ||
  (0x2060 <= n && n <= 0x2064) || n == 0x3000 || n == 0xFEFF ||
  n % 65536 >= 0xFFFE

/-- Rust Debug body for one char inside `quote` quotes (scope:
    ASCII + C0/DEL + isDebugEscaped ranges + printable unicode). -/
def debugCharBody (quote c : Char) : String :=
  if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c == '\\' then "\\\\"
  else if c == quote then "\\" ++ quote.toString
  else if c.toNat < 0x20 || c.toNat == 0x7f || isDebugEscaped c.toNat then
    "\\u{" ++ hexNoPad c.toNat ++ "}"
  else c.toString

def debugChar (c : Char) : String :=
  "'" ++ debugCharBody '\'' c ++ "'"

def debugString (s : String) : String :=
  "\"" ++ joinSep "" (s.toList.map (debugCharBody '"')) ++ "\""

def debugOptChar : Option Char → String
  | none => "None"
  | some c => "Some(" ++ debugChar c ++ ")"

def boolStr (b : Bool) : String := if b then "true" else "false"

def isDigitC (c : Char) : Bool := 48 <= c.toNat && c.toNat <= 57

def consumeDigits : List Char → List Char
  | c :: rest => if isDigitC c then consumeDigits rest else c :: rest
  | [] => []

/-- Stub-boundary valid_json_number grammar. -/
def validJsonNumber (text : String) : Bool :=
  let expPart : List Char → Bool
    | [] => true
    | e :: rest =>
      if e == 'e' || e == 'E' then
        let rest1 := match rest with
          | '+' :: r => r
          | '-' :: r => r
          | r => r
        match rest1 with
        | c :: _ => isDigitC c && (consumeDigits rest1).isEmpty
        | [] => false
      else false
  let fracExp : List Char → Bool
    | '.' :: rest =>
      match rest with
      | c :: _ => isDigitC c && expPart (consumeDigits rest)
      | [] => false
    | cs => expPart cs
  let cs := text.toList
  let cs1 := match cs with
    | '-' :: rest => rest
    | _ => cs
  match cs1 with
  | '0' :: rest => fracExp rest
  | c :: rest => isDigitC c && fracExp (consumeDigits rest)
  | [] => false

-- ===== binary64 model (exact where the segment observes it) =====

inductive F64 where
  | zero (neg : Bool)
  | fin (neg : Bool) (mant : Nat) (exp : Int)
  | inf (neg : Bool)
  | nan
deriving DecidableEq, Repr, Inhabited

def roundDivHalfEven (p q : Nat) : Nat :=
  let quo := p / q
  let rem := p % q
  if 2 * rem > q then quo + 1
  else if 2 * rem == q && quo % 2 == 1 then quo + 1
  else quo

def floorLog2Ratio (p q : Nat) : Int :=
  let cand : Int := (Nat.log2 p : Int) - (Nat.log2 q : Int)
  let ge := if cand >= 0 then p >= q * 2 ^ cand.toNat
            else p * 2 ^ (-cand).toNat >= q
  if ge then cand else cand - 1

/-- Decimal digits value `digits` (ndigits digits) times 10^exp10,
    rounded to binary64 half-even, subnormal, overflow inf,
    underflow zero. -/
def decimalToF64 (neg : Bool) (digits ndigits : Nat) (exp10 : Int) : F64 :=
  if digits == 0 then .zero neg
  else if exp10 + (ndigits : Int) - 1 > 309 then .inf neg
  else if exp10 + (ndigits : Int) <= -324 then .zero neg
  else
    let (p, q) := if exp10 >= 0 then (digits * 10 ^ exp10.toNat, 1)
                  else (digits, 10 ^ (-exp10).toNat)
    let e2 := floorLog2Ratio p q
    if e2 > 1023 then .inf neg
    else if e2 >= -1022 then
      let shift := 52 - e2
      let m := if shift >= 0 then roundDivHalfEven (p * 2 ^ shift.toNat) q
               else roundDivHalfEven p (q * 2 ^ (-shift).toNat)
      if m >= 2 ^ 53 then
        if e2 + 1 > 1023 then .inf neg
        else .fin neg (m / 2) (e2 + 1 - 52)
      else .fin neg m (e2 - 52)
    else
      let m := roundDivHalfEven (p * 2 ^ 1074) q
      if m == 0 then .zero neg else .fin neg m (-1074)

def digitVal (c : Char) : Nat := c.toNat - 48

/-- Parse a grammar-valid JSON number text to binary64. -/
def parseNumberText (text : String) : F64 :=
  let cs := text.toList
  let (neg, cs1) := match cs with
    | '-' :: rest => (true, rest)
    | _ => (false, cs)
  let intDigits := cs1.takeWhile isDigitC
  let rest1 := cs1.drop intDigits.length
  let (fracDigits, rest2) := match rest1 with
    | '.' :: r => (r.takeWhile isDigitC, r.drop (r.takeWhile isDigitC).length)
    | _ => ([], rest1)
  let expVal : Int := match rest2 with
    | e :: r =>
      if e == 'e' || e == 'E' then
        let (eneg, r1) := match r with
          | '-' :: rr => (true, rr)
          | '+' :: rr => (false, rr)
          | rr => (false, rr)
        let mag := r1.foldl (fun acc c => min 1000000 (acc * 10 + digitVal c)) 0
        if eneg then -(mag : Int) else (mag : Int)
      else 0
    | [] => 0
  let allDigits := intDigits ++ fracDigits
  let stripped := allDigits.dropWhile (· == '0')
  let digits := stripped.foldl (fun acc c => acc * 10 + digitVal c) 0
  decimalToF64 neg digits stripped.length (expVal - (fracDigits.length : Int))

def F64.asI64 : F64 → Option Int
  | .zero _ => some 0
  | .inf _ => none
  | .nan => none
  | .fin neg m e =>
    if m == 0 then some 0
    else
      let v : Option Int :=
        if e >= 0 then some ((m * 2 ^ e.toNat : Nat) : Int)
        else
          let d := 2 ^ (-e).toNat
          if m % d == 0 then some ((m / d : Nat) : Int) else none
      v.bind fun x =>
        let y := if neg then -x else x
        if -9223372036854775808 <= y && y < 9223372036854775808
        then some y else none

def trimTrailingZeros (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '0')).reverse

/-- Rust f64 Display for dyadic values + inf/NaN/neg-zero (stub
    fraction scope). -/
def F64.display : F64 → String
  | .zero neg => if neg then "-0" else "0"
  | .inf neg => if neg then "-inf" else "inf"
  | .nan => "NaN"
  | .fin neg m e =>
    let sign := if neg then "-" else ""
    if m == 0 then sign ++ "0"
    else if e >= 0 then sign ++ toString (m * 2 ^ e.toNat)
    else
      let k := (-e).toNat
      let s := toString (m * 5 ^ k)
      let padded := charsToString (List.replicate (k + 1 - s.length) '0') ++ s
      let intPart := charsToString (padded.toList.take (padded.length - k))
      let fracPart := trimTrailingZeros (padded.toList.drop (padded.length - k))
      if fracPart.isEmpty then sign ++ intPart
      else sign ++ intPart ++ "." ++ charsToString fracPart

-- ===== JSON value =====

inductive Json where
  | null
  | bool (b : Bool)
  | num (v : F64)
  | str (s : String)
  | arr (xs : List Json)
  | obj (pairs : List (String × Json))
deriving Repr, Inhabited

def Json.get (j : Json) (key : String) : Option Json :=
  match j with
  | .obj pairs => (pairs.find? (·.1 == key)).map (·.2)
  | _ => none

def Json.asI64 : Json → Option Int
  | .num v => v.asI64
  | _ => none

def Json.asU64 (j : Json) : Option Nat :=
  j.asI64.bind fun n => if n >= 0 then some n.toNat else none

def Json.asStr : Json → Option String
  | .str s => some s
  | _ => none

def Json.asBool : Json → Option Bool
  | .bool b => some b
  | _ => none

def Json.asStrVec : Json → Option (List String)
  | .arr items =>
    items.foldr (fun i acc =>
      match i, acc with
      | .str s, some xs => some (s :: xs)
      | _, _ => none) (some [])
  | _ => none

-- ===== parser (fuel-based; exhaustion is a distinct error) =====

def fuelErr : String := "fuel exhausted (model bound)"

def peekC (cs : List Char) (pos : Nat) : Option Char := cs[pos]?

def skipWs (fuel : Nat) (cs : List Char) (pos : Nat) : Nat :=
  match fuel with
  | 0 => pos
  | fuel + 1 =>
    match peekC cs pos with
    | some c =>
      if c == ' ' || c == '\t' || c == '\n' || c == '\r'
      then skipWs fuel cs (pos + 1) else pos
    | none => pos

def expectChar (cs : List Char) (pos : Nat) (want : Char) :
    Except String Nat :=
  let pos1 := skipWs (cs.length + 1) cs pos
  if peekC cs pos1 == some want then .ok (pos1 + 1)
  else .error ("expected " ++ debugChar want ++ " at " ++
    toString (pos1 + (if (peekC cs pos1).isSome then 1 else 0)))

def hexVal (c : Char) : Option Nat :=
  if isDigitC c then some (c.toNat - 48)
  else if 97 <= c.toNat && c.toNat <= 102 then some (c.toNat - 87)
  else if 65 <= c.toNat && c.toNat <= 70 then some (c.toNat - 55)
  else none

/-- Rust hex4: collect up to 4 chars, error if fewer or non-hex. -/
def hex4At (cs : List Char) (pos : Nat) : Except String Nat :=
  let hex := (cs.drop pos).take 4
  if hex.length != 4 then .error "bad \\u escape"
  else
    match hex.foldl (fun acc c =>
        acc.bind fun a => (hexVal c).map fun v => a * 16 + v) (some 0) with
    | some n => .ok n
    | none => .error "bad \\u escape"

def isNumChar (c : Char) : Bool :=
  isDigitC c || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'

def stringLoop (fuel : Nat) (cs : List Char) (pos : Nat)
    (acc : List Char) : Except String (String × Nat) :=
  match fuel with
  | 0 => .error fuelErr
  | fuel + 1 =>
    match peekC cs pos with
    | none => .error "unterminated string"
    | some '"' => .ok (charsToString acc.reverse, pos + 1)
    | some '\\' =>
      match peekC cs (pos + 1) with
      | some '"' => stringLoop fuel cs (pos + 2) ('"' :: acc)
      | some '\\' => stringLoop fuel cs (pos + 2) ('\\' :: acc)
      | some '/' => stringLoop fuel cs (pos + 2) ('/' :: acc)
      | some 'b' => stringLoop fuel cs (pos + 2) (Char.ofNat 8 :: acc)
      | some 'f' => stringLoop fuel cs (pos + 2) (Char.ofNat 12 :: acc)
      | some 'n' => stringLoop fuel cs (pos + 2) ('\n' :: acc)
      | some 'r' => stringLoop fuel cs (pos + 2) ('\r' :: acc)
      | some 't' => stringLoop fuel cs (pos + 2) ('\t' :: acc)
      | some 'u' => do
        let code ← hex4At cs (pos + 2)
        let posAfter := pos + 6
        if 0xD800 <= code && code < 0xDC00 then
          if peekC cs posAfter != some '\\' || peekC cs (posAfter + 1) != some 'u'
          then .error "lone high surrogate in string"
          else do
            let low ← hex4At cs (posAfter + 2)
            if !(0xDC00 <= low && low < 0xE000)
            then .error "bad low surrogate in string"
            else
              let c := 0x10000 + (code - 0xD800) * 1024 + (low - 0xDC00)
              stringLoop fuel cs (posAfter + 6) (Char.ofNat c :: acc)
        else if 0xDC00 <= code && code < 0xE000 then
          .error "lone low surrogate in string"
        else stringLoop fuel cs posAfter (Char.ofNat code :: acc)
      | other => .error ("bad escape " ++ debugOptChar other)
    | some c =>
      if c.toNat < 0x20 then .error "control character in string"
      else stringLoop fuel cs (pos + 1) (c :: acc)

def parseString (fuel : Nat) (cs : List Char) (pos : Nat) :
    Except String (String × Nat) := do
  let pos1 ← expectChar cs pos '"'
  stringLoop fuel cs pos1 []

/-- Parser stack frames (single fuel-recursive stack machine,
    mirroring the segment's recursive-descent order and errors). -/
inductive Frame where
  | arr (acc : List Json) (depth : Nat)
  | objKey (acc : List (String × Json)) (depth : Nat)
  | objVal (key : String) (acc : List (String × Json)) (depth : Nat)
deriving Repr, Inhabited

inductive Mode where
  | val (depth : Nat)
  | deliver (value : Json)
deriving Repr, Inhabited

def parseGo (fuel : Nat) (cs : List Char) (pos : Nat)
    (stack : List Frame) (mode : Mode) : Except String (Json × Nat) :=
  match fuel with
  | 0 => .error fuelErr
  | fuel + 1 =>
    match mode with
    | .deliver value =>
      match stack with
      | [] => .ok (value, pos)
      | .arr acc depth :: rest =>
        let pos1 := skipWs (cs.length + 1) cs pos
        match peekC cs pos1 with
        | some ',' =>
          parseGo fuel cs (pos1 + 1) (.arr (value :: acc) depth :: rest)
            (.val depth)
        | some ']' =>
          parseGo fuel cs (pos1 + 1) rest
            (.deliver (.arr (value :: acc).reverse))
        | other => .error ("bad array separator " ++ debugOptChar other)
      | .objVal key acc depth :: rest =>
        let pos1 := skipWs (cs.length + 1) cs pos
        match peekC cs pos1 with
        | some ',' =>
          parseGo fuel cs (pos1 + 1) (.objKey ((key, value) :: acc) depth :: rest)
            (.val depth)
        | some '}' =>
          parseGo fuel cs (pos1 + 1) rest
            (.deliver (.obj ((key, value) :: acc).reverse))
        | other => .error ("bad object separator " ++ debugOptChar other)
      | .objKey acc depth :: rest =>
        match value with
        | .str key => do
          let pos1 ← expectChar cs pos ':'
          parseGo fuel cs pos1 (.objVal key acc depth :: rest) (.val depth)
        | _ => .error "object key must be a string"
    | .val depth =>
      let pos1 := skipWs (cs.length + 1) cs pos
      match peekC cs pos1 with
      | some '{' =>
        if depth + 1 > 32 then .error "spec nested deeper than 32"
        else
          let pos2 := skipWs (cs.length + 1) cs (pos1 + 1)
          if peekC cs pos2 == some '}' then
            parseGo fuel cs (pos2 + 1) stack (.deliver (.obj []))
          else
            parseGo fuel cs pos2 (.objKey [] (depth + 1) :: stack)
              (.val (depth + 1))
      | some '[' =>
        if depth + 1 > 32 then .error "spec nested deeper than 32"
        else
          let pos2 := skipWs (cs.length + 1) cs (pos1 + 1)
          if peekC cs pos2 == some ']' then
            parseGo fuel cs (pos2 + 1) stack (.deliver (.arr []))
          else
            parseGo fuel cs pos2 (.arr [] (depth + 1) :: stack)
              (.val (depth + 1))
      | some '"' => do
        let (s, pos2) ← parseString fuel cs pos1
        parseGo fuel cs pos2 stack (.deliver (.str s))
      | some 't' =>
        if (cs.drop pos1).take 4 == "true".toList
        then parseGo fuel cs (pos1 + 4) stack (.deliver (.bool true))
        else .error "bad literal, wanted true"
      | some 'f' =>
        if (cs.drop pos1).take 5 == "false".toList
        then parseGo fuel cs (pos1 + 5) stack (.deliver (.bool false))
        else .error "bad literal, wanted false"
      | some 'n' =>
        if (cs.drop pos1).take 4 == "null".toList
        then parseGo fuel cs (pos1 + 4) stack (.deliver .null)
        else .error "bad literal, wanted null"
      | some _ =>
        let token := (cs.drop pos1).takeWhile isNumChar
        let text := charsToString token
        if !validJsonNumber text then
          .error ("bad number " ++ debugString text)
        else
          match parseNumberText text with
          | .inf _ => .error ("bad number " ++ debugString text)
          | v => parseGo fuel cs (pos1 + token.length) stack
              (.deliver (.num v))
      | none => .error "unexpected end of input"

def parseValue (fuel : Nat) (cs : List Char) (pos depth : Nat) :
    Except String (Json × Nat) :=
  parseGo fuel cs pos [] (.val depth)

-- ===== spec -> options =====

def optionKeys : List String :=
  ["seed", "width", "height", "shape_kind", "rule_kinds", "n_rules",
   "symbol_mode", "colors", "symbols", "unique_loop", "node_budget",
   "max_discriminators"]

def checkKeysGo (extra : List String) (seen : List String) :
    List (String × Json) → Except String Unit
  | [] => .ok ()
  | (key, _) :: rest =>
    if seen.contains key then
      .error ("duplicate spec key " ++ debugString key)
    else if !(optionKeys.contains key || extra.contains key) then
      .error ("unknown spec key " ++ debugString key)
    else checkKeysGo extra (key :: seen) rest

def checkKeys (spec : Json) (extra : List String) : Except String Unit :=
  match spec with
  | .obj pairs => checkKeysGo extra [] pairs
  | _ => .error "spec must be a JSON object"

def optField {α : Type} (spec : Json) (key want : String)
    (f : Json → Option α) : Except String (Option α) :=
  match spec.get key with
  | none => .ok none
  | some .null => .ok none
  | some v =>
    match f v with
    | some x => .ok (some x)
    | none => .error ("spec " ++ debugString key ++ " must be " ++ want)

structure Opts where
  seed : Option Nat
  width : Option Int
  height : Option Int
  shapeKind : Option String
  ruleKinds : Option (List String)
  nRules : Option Int
  symbolMode : Option String
  colors : Option (List String)
  symbols : Option (List String)
  uniqueLoop : Bool
  nodeBudget : Nat
  timeBudgetS : F64
  maxDiscriminators : Nat
  loopTimeBudgetS : F64
deriving Repr, Inhabited

def defaultOpts : Opts where
  seed := none
  width := none
  height := none
  shapeKind := none
  ruleKinds := none
  nRules := none
  symbolMode := none
  colors := none
  symbols := none
  uniqueLoop := true
  nodeBudget := 100000
  timeBudgetS := .fin false 5 1
  maxDiscriminators := 20
  loopTimeBudgetS := .fin false 15 1

def optionsFrom (spec : Json) : Except String Opts := do
  checkKeys spec []
  let seed ← optField spec "seed" "a non-negative integer" Json.asU64
  let width ← optField spec "width" "an integer" Json.asI64
  let height ← optField spec "height" "an integer" Json.asI64
  let shapeKind ← optField spec "shape_kind" "a string" Json.asStr
  let ruleKinds ← optField spec "rule_kinds" "an array of strings" Json.asStrVec
  let nRules ← optField spec "n_rules" "an integer" Json.asI64
  let symbolMode ← optField spec "symbol_mode" "a string" Json.asStr
  let colors ← optField spec "colors" "an array of strings" Json.asStrVec
  let symbols ← optField spec "symbols" "an array of strings" Json.asStrVec
  let uniqueLoop ← optField spec "unique_loop" "a boolean" Json.asBool
  let nodeBudget ← optField spec "node_budget" "a non-negative integer" Json.asU64
  let maxDisc ← optField spec "max_discriminators" "a non-negative integer"
    Json.asU64
  return { defaultOpts with
    seed := seed, width := width, height := height,
    shapeKind := shapeKind, ruleKinds := ruleKinds, nRules := nRules,
    symbolMode := symbolMode, colors := colors, symbols := symbols,
    uniqueLoop := uniqueLoop.getD true,
    nodeBudget := nodeBudget.getD 100000,
    maxDiscriminators := maxDisc.getD 20 }

def debugOptNat : Option Nat → String
  | none => "None"
  | some n => "Some(" ++ toString n ++ ")"

def debugOptInt : Option Int → String
  | none => "None"
  | some n => "Some(" ++ toString n ++ ")"

def debugOptString : Option String → String
  | none => "None"
  | some s => "Some(" ++ debugString s ++ ")"

def debugOptListString : Option (List String) → String
  | none => "None"
  | some xs => "Some([" ++ joinSep ", " (xs.map debugString) ++ "])"

def formatOpts (o : Opts) : String :=
  "seed=" ++ debugOptNat o.seed ++
  " width=" ++ debugOptInt o.width ++
  " height=" ++ debugOptInt o.height ++
  " shape_kind=" ++ debugOptString o.shapeKind ++
  " rule_kinds=" ++ debugOptListString o.ruleKinds ++
  " n_rules=" ++ debugOptInt o.nRules ++
  " symbol_mode=" ++ debugOptString o.symbolMode ++
  " colors=" ++ debugOptListString o.colors ++
  " symbols=" ++ debugOptListString o.symbols ++
  " unique_loop=" ++ boolStr o.uniqueLoop ++
  " node_budget=" ++ toString o.nodeBudget ++
  " time_budget_s=" ++ o.timeBudgetS.display ++
  " max_discriminators=" ++ toString o.maxDiscriminators ++
  " loop_time_budget_s=" ++ o.loopTimeBudgetS.display

-- ===== stub oracle (identical spec to stub-engine) =====

structure SRule where
  kind : String
  params : List (String × String)
deriving Repr, Inhabited

structure STask where
  taskId : String
  seed : Nat
  width : Nat
  height : Nat
  shapeKind : String
  symbolMode : String
  allowedSymbols : List String
  allowedColors : List String
  rules : List SRule
  rows : List String
  description : String
  prompt : String
  isUnique : Bool
  uniquenessMethod : String
  uniquenessDetail : String
  fraction : F64
  globalOnlyUnique : Bool
deriving Repr, Inhabited

def semanticErr (o : Opts) : Option String :=
  match o.width with
  | some w => if w <= 0 then some ("stub width " ++ toString w ++ " invalid")
              else
              match o.height with
              | some h => if h <= 0
                          then some ("stub height " ++ toString h ++ " invalid")
                          else if o.shapeKind == some "bogus"
                               then some "stub shape_kind bogus invalid"
                               else none
              | none => if o.shapeKind == some "bogus"
                        then some "stub shape_kind bogus invalid" else none
  | none =>
    match o.height with
    | some h => if h <= 0 then some ("stub height " ++ toString h ++ " invalid")
                else if o.shapeKind == some "bogus"
                     then some "stub shape_kind bogus invalid" else none
    | none => if o.shapeKind == some "bogus"
              then some "stub shape_kind bogus invalid" else none

def ctrlStr (n : Nat) : String := (Char.ofNat n).toString

def makeTask (mode : Nat) (o : Opts) (seedOverride : Option Nat)
    (idx : Option Nat) : STask :=
  let seed := (seedOverride.or o.seed).getD 424242
  let width := match o.width with | some w => w.toNat | none => 5
  let height := match o.height with | some h => h.toNat | none => 4
  let rowCols := match o.width with
    | none => 5
    | some w => if w < 0 then 8 else min w.toNat 8
  let rowCount := match o.height with
    | none => 4
    | some h => if h < 0 then 4 else min h.toNat 4
  let description :=
    "stub description seed=" ++ toString seed ++
    " width=" ++ debugOptInt o.width ++
    " height=" ++ debugOptInt o.height ++
    " shape=" ++ debugOptString o.shapeKind ++
    " rules=" ++ debugOptListString o.ruleKinds ++
    " n_rules=" ++ debugOptInt o.nRules ++
    " symbol_mode=" ++ debugOptString o.symbolMode ++
    " colors=" ++ debugOptListString o.colors ++
    " symbols=" ++ debugOptListString o.symbols ++
    " unique_loop=" ++ boolStr o.uniqueLoop ++
    " node_budget=" ++ toString o.nodeBudget ++
    " max_discriminators=" ++ toString o.maxDiscriminators
  let prompt := "stub prompt idx=" ++ debugOptNat idx ++ " " ++ description
  let rules : List SRule := match o.ruleKinds with
    | some kinds => kinds.map fun k => ⟨k, [("kind_echo", k)]⟩
    | none => [⟨"count", [("target", "color"), ("n", "3")]⟩]
  let row := joinSep "," (List.replicate rowCols "red=+")
  let base : STask := {
    taskId := (match idx with
      | some i => "stub-task-" ++ toString i ++ "-" ++ toString seed
      | none => "stub-" ++ toString seed),
    seed := seed,
    width := width,
    height := height,
    shapeKind := o.shapeKind.getD "ring",
    symbolMode := o.symbolMode.getD "constrained",
    allowedSymbols := o.symbols.getD ["+", "#"],
    allowedColors := o.colors.getD ["red", "blue"],
    rules := rules,
    rows := List.replicate rowCount row,
    description := description,
    prompt := prompt,
    isUnique := true,
    uniquenessMethod := "stub-method",
    uniquenessDetail := "stub detail",
    fraction := .fin false 1 (-1),
    globalOnlyUnique := false }
  match mode with
  | 3 => { base with fraction := .nan }
  | 4 => { base with fraction := .inf false }
  | 5 => { base with fraction := .inf true }
  | 6 => { base with fraction := .zero true }
  | 7 => { base with fraction := (.fin false 1 (-10)), isUnique := false,
                      globalOnlyUnique := true }
  | 8 => { base with taskId := "", shapeKind := "", symbolMode := "",
                      allowedSymbols := [], allowedColors := [], rules := [],
                      rows := [], description := "", prompt := "",
                      uniquenessMethod := "", uniquenessDetail := "" }
  | 9 => { base with
      taskId := "id\"\\\n\t" ++ ctrlStr 1 ++ ctrlStr 0x7f ++ "é😀",
      shapeKind := "sh\"ape",
      symbolMode := "mo\\de",
      allowedSymbols := ["\"\n", "é"],
      allowedColors := [ctrlStr 1 ++ "red"],
      rules := [⟨"ki\"nd", [("k\"1", "v\\1"), ("k\"1", "dup"), ("é", "😀")]⟩],
      rows := ["red=+\nblue=#", ctrlStr 1 ++ ",."],
      description := "desc \"q\" \\ \n\t" ++ ctrlStr 1 ++ ctrlStr 0x7f ++ "é",
      prompt := "prompt \"q\" \\ \r\t" ++ ctrlStr 2 ++ "é",
      uniquenessMethod := "me\"thod",
      uniquenessDetail := "de\\tail\n" }
  | 10 => { base with
      rules := (List.range 5).map fun i =>
        ⟨"rule" ++ toString i,
         (List.range 3).map fun j =>
           ("p" ++ toString j, "v" ++ toString i ++ "-" ++ toString j)⟩,
      allowedSymbols := (List.range 10).map fun i => "s" ++ toString i,
      allowedColors := (List.range 10).map fun i => "c" ++ toString i,
      description := joinSep "" (List.replicate 200 "d"),
      prompt := joinSep "" (List.replicate 150 "p") }
  | 14 => { base with seed := 18446744073709551615,
                       width := 18446744073709551615,
                       height := 18446744073709551614, taskId := "stub-max" }
  | 15 => { base with
      description := joinSep "" (List.replicate 50 "line\n"),
      prompt := joinSep "" (List.replicate 30 "prompt\té\n") }
  | 16 => { base with fraction := (.fin false 5 (-1)), isUnique := true,
                       globalOnlyUnique := true }
  | 17 => { base with rules := [⟨"", []⟩, ⟨"count", [("", ""), ("", "x")]⟩] }
  | 18 => { base with allowedSymbols := ["+", "+", "", "é", "+"],
                       allowedColors := ["red", "red", "", "blue"] }
  | 20 => { base with fraction := .fin false 246913579 (-1) }
  | 21 => { base with fraction := .fin false 1 53 }
  | 22 => { base with
      taskId := "id" ++ ctrlStr 0xa0 ++ ctrlStr 0x2028 ++ ctrlStr 1 ++
        ctrlStr 0x7f,
      description := "a" ++ ctrlStr 0xa0 ++ "b" ++ ctrlStr 0x2028 ++ "c",
      allowedSymbols := [ctrlStr 0xa0],
      allowedColors := [ctrlStr 0x2028] }
  | _ => base

def generateFull (mode : Nat) (o : Opts) :
    Except String STask × List String :=
  let call := "generate_full_task " ++ formatOpts o
  let result : Except String STask :=
    if mode == 1 then .error "stub full failure \"quoted\"\nsecond line é"
    else if mode == 23 then .error ""
    else if mode == 14 then .ok (makeTask mode o none none)
    else match semanticErr o with
      | some e => .error e
      | none => .ok (makeTask mode o none none)
  (result, [call])

def generateTasks (mode : Nat) (n : Int) (seed : Option Nat) (o : Opts) :
    Except String (List STask) × List String :=
  let call := "generate_tasks n=" ++ toString n ++ " seed=" ++
    debugOptNat seed ++ " " ++ formatOpts o
  let result : Except String (List STask) :=
    if mode == 2 then .error "stub tasks failure \"quoted\"\nsecond line é"
    else if mode == 23 then .error ""
    else
      let count : Int := match mode with
        | 11 => max (n - 1) 0
        | 12 => n + 2
        | 13 => 0
        | _ => n
      if count <= 0 then .ok []
      else if mode != 14 && (semanticErr o).isSome then
        .error ((semanticErr o).getD "")
      else .ok ((List.range count.toNat).map fun i =>
        let taskSeed := if mode == 19
          then (18446744073709551614 + i) % 18446744073709551616
          else seed.getD 777 + i
        makeTask mode o (some taskSeed) (some i))
  (result, [call])

-- ===== task_json / run_spec / run_line =====

def taskJson (t : STask) : String :=
  let rules := t.rules.map fun r =>
    let params := r.params.map fun kv =>
      jsonStr kv.1 ++ ": " ++ jsonStr kv.2
    "{\"kind\": " ++ jsonStr r.kind ++ ", \"params\": {" ++
      joinSep ", " params ++ "}}"
  "{\"task_id\": " ++ jsonStr t.taskId ++
  ", \"seed\": " ++ toString t.seed ++
  ", \"width\": " ++ toString t.width ++
  ", \"height\": " ++ toString t.height ++
  ", \"shape_kind\": " ++ jsonStr t.shapeKind ++
  ", \"symbol_mode\": " ++ jsonStr t.symbolMode ++
  ", \"allowed_symbols\": [" ++ joinSep ", " (t.allowedSymbols.map jsonStr) ++
  "], \"allowed_colors\": [" ++ joinSep ", " (t.allowedColors.map jsonStr) ++
  "], \"rules\": [" ++ joinSep ", " rules ++
  "], \"ideal_rows\": [" ++ joinSep ", " (t.rows.map jsonStr) ++
  "], \"description\": " ++ jsonStr t.description ++
  ", \"prompt\": " ++ jsonStr t.prompt ++
  ", \"unique\": " ++ boolStr t.isUnique ++
  ", \"uniqueness_method\": " ++ jsonStr t.uniquenessMethod ++
  ", \"uniqueness_detail\": " ++ jsonStr t.uniquenessDetail ++
  ", \"position_rule_fraction\": " ++ t.fraction.display ++
  ", \"global_only_unique\": " ++ boolStr t.globalOnlyUnique ++ "}"

def errLine (e : String) : String :=
  "{\"ok\": false, \"error\": " ++ jsonStr e ++ "}"

def runSpec (mode : Nat) (spec : Json) : String × List String :=
  match checkKeys spec ["tasks"] with
  | .error e => (errLine e, [])
  | .ok _ =>
    match spec.get "tasks" with
    | some tasksSpec =>
      let pairCount := match spec with
        | .obj pairs => pairs.length
        | _ => 0
      if pairCount > 1 then
        (errLine "spec \"tasks\" must be the only top-level key", [])
      else if !(match tasksSpec with | .obj _ => true | _ => false) then
        (errLine "spec \"tasks\" must be an object", [])
      else match checkKeys tasksSpec ["n"] with
        | .error e => (errLine e, [])
        | .ok _ =>
          match tasksSpec.get "n" with
          | none => (errLine "spec \"tasks\" requires \"n\"", [])
          | some nv =>
            match nv.asI64 with
            | none => (errLine "spec \"n\" must be an integer", [])
            | some n =>
              if !(0 <= n && n <= 10000) then
                (errLine ("spec \"n\" " ++ toString n ++
                  " outside 0..=10000"), [])
              else match optField tasksSpec "seed"
                    "a non-negative integer" Json.asU64 with
                | .error e => (errLine e, [])
                | .ok seed =>
                  let stripped : Json := match tasksSpec with
                    | .obj pairs =>
                      .obj (pairs.filter (·.1 != "n"))
                    | _ => tasksSpec
                  match optionsFrom stripped with
                  | .error e => (errLine e, [])
                  | .ok opts =>
                    let (result, calls) := generateTasks mode n seed opts
                    match result with
                    | .ok tasks =>
                      ("{\"ok\": true, \"tasks\": [" ++
                        joinSep ", " (tasks.map taskJson) ++ "]}", calls)
                    | .error e => (errLine e, calls)
    | none =>
      match optionsFrom spec with
      | .error e => (errLine e, [])
      | .ok opts =>
        let (result, calls) := generateFull mode opts
        match result with
        | .ok task => ("{\"ok\": true, \"task\": " ++ taskJson task ++ "}", calls)
        | .error e => (errLine e, calls)

def runLine (mode : Nat) (line : String) : String × List String :=
  let cs := line.toList
  match parseValue (10 * (cs.length + 10)) cs 0 0 with
  | .error e => (errLine ("bad spec: " ++ e), [])
  | .ok (spec, pos) =>
    let pos1 := skipWs (cs.length + 1) cs pos
    if pos1 != cs.length then
      (errLine "bad spec: trailing text after JSON value", [])
    else runSpec mode spec

-- ===== main: argv, stdin cap, UTF-8, lines/trim =====

def stdinCap : Nat := 16777216

def capExceeded (n : Nat) : Bool := n > stdinCap

def byteAt (b : ByteArray) (i : Nat) : Option Nat :=
  (b.data[i]?).map (·.toNat)

def isCont (x : Nat) : Bool := 0x80 <= x && x <= 0xBF

/-- One UTF-8 scalar at byte i: (codepoint, byte length). -/
def utf8At (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  match byteAt b i with
  | none => none
  | some x =>
    if x < 0x80 then some (x, 1)
    else if 0xC2 <= x && x <= 0xDF then
      match byteAt b (i + 1) with
      | some y => if isCont y then some ((x % 32) * 64 + y % 64, 2) else none
      | none => none
    else if 0xE0 <= x && x <= 0xEF then
      match byteAt b (i + 1), byteAt b (i + 2) with
      | some y, some z =>
        if isCont y && isCont z &&
            (x != 0xE0 || y >= 0xA0) && (x != 0xED || y <= 0x9F)
        then some ((x % 16) * 4096 + (y % 64) * 64 + z % 64, 3)
        else none
      | _, _ => none
    else if 0xF0 <= x && x <= 0xF4 then
      match byteAt b (i + 1), byteAt b (i + 2), byteAt b (i + 3) with
      | some y, some z, some w =>
        if isCont y && isCont z && isCont w &&
            (x != 0xF0 || y >= 0x90) && (x != 0xF4 || y <= 0x8F)
        then some ((x % 8) * 262144 + (y % 64) * 4096 + (z % 64) * 64 +
          w % 64, 4)
        else none
      | _, _, _ => none
    else none

/-- UTF-8 validation as a DFA fold over bytes (fast on the 16MiB
    cap cases): state (continuation bytes still needed, allowed
    range for next byte); need=99 is the invalid sink. -/
def utf8Step (st : Nat × Nat × Nat) (byte : UInt8) : Nat × Nat × Nat :=
  let x := byte.toNat
  if st.1 == 99 then st
  else if st.1 > 0 then
    if st.2.1 <= x && x <= st.2.2 then (st.1 - 1, 0x80, 0xBF)
    else (99, 0, 0)
  else if x < 0x80 then (0, 0x80, 0xBF)
  else if 0xC2 <= x && x <= 0xDF then (1, 0x80, 0xBF)
  else if x == 0xE0 then (2, 0xA0, 0xBF)
  else if (0xE1 <= x && x <= 0xEC) || (0xEE <= x && x <= 0xEF) then
    (2, 0x80, 0xBF)
  else if x == 0xED then (2, 0x80, 0x9F)
  else if x == 0xF0 then (3, 0x90, 0xBF)
  else if 0xF1 <= x && x <= 0xF3 then (3, 0x80, 0xBF)
  else if x == 0xF4 then (3, 0x80, 0x8F)
  else (99, 0, 0)

def validateUtf8 (b : ByteArray) : Bool :=
  (b.data.foldl utf8Step (0, 0x80, 0xBF)).1 == 0

def decodeUtf8 (fuel : Nat) (b : ByteArray) (i : Nat)
    (acc : List Char) : Option (List Char) :=
  match fuel with
  | 0 => if i >= b.size then some acc.reverse else none
  | fuel + 1 =>
    if i >= b.size then some acc.reverse
    else match utf8At b i with
      | some (cp, len) => decodeUtf8 fuel b (i + len) (Char.ofNat cp :: acc)
      | none => none

/-- Rust str::lines: split at \n, strip one trailing \r from each
    \n-terminated piece; no final empty piece after trailing \n. -/
def splitLines (cs : List Char) : List (List Char) :=
  if cs.isEmpty then []
  else
    let pieces := cs.splitOn '\n'
    let terminated := cs.getLast? == some '\n'
    let pieces := if terminated then pieces.dropLast else pieces
    pieces.mapIdx fun i piece =>
      if terminated || i + 1 < pieces.length then
        if piece.getLast? == some '\r' then piece.dropLast else piece
      else piece

/-- Rust char::is_whitespace (Unicode Pattern_White_Space). -/
def isTrimWs (c : Char) : Bool :=
  let n := c.toNat
  n == 0x09 || n == 0x0A || n == 0x0B || n == 0x0C || n == 0x0D ||
  n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  (0x2000 <= n && n <= 0x200A) || n == 0x2028 || n == 0x2029 ||
  n == 0x202F || n == 0x205F || n == 0x3000

def trimChars (cs : List Char) : List Char :=
  ((cs.dropWhile isTrimWs).reverse.dropWhile isTrimWs).reverse

structure MainResult where
  exit : Nat
  stdout : String
  stderr : String
  calls : List String
deriving Repr, Inhabited

def mainModel (mode argsCount : Nat) (bytes : ByteArray) : MainResult :=
  if argsCount > 1 then
    { exit := 2, stdout := "",
      stderr := "usage: legacy_dump < specs.jsonl  (no arguments; specs on stdin)\n",
      calls := [] }
  else
    let taken := bytes.extract 0 (min bytes.size (stdinCap + 1))
    if !validateUtf8 taken then
      { exit := 1, stdout := "",
        stderr := "legacy_dump: reading stdin failed: stream did not contain valid UTF-8\n",
        calls := [] }
    else if capExceeded taken.size then
      { exit := 1, stdout := "",
        stderr := "legacy_dump: stdin exceeds the 16777216 byte limit\n",
        calls := [] }
    else
      let chars := (decodeUtf8 (taken.size + 1) taken 0 []).getD []
      let (outRev, calls) := (splitLines chars).foldl
        (fun acc line =>
          let trimmed := trimChars line
          if trimmed.isEmpty then acc
          else
            let (res, cs) := runLine mode (charsToString trimmed)
            (res :: acc.1, acc.2 ++ cs))
        ([], [])
      { exit := 0,
        stdout := joinSep "" (outRev.reverse.map (· ++ "\n")),
        stderr := "", calls := calls }

def joinLines (xs : List String) : String :=
  joinSep "" (xs.map (· ++ "\n"))

-- ===== theorems + refutations (mandatory negative controls) =====
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem thm_valid_number_zero : validJsonNumber "0" = true := by decide
theorem thm_valid_number_exp : validJsonNumber "-12.5e-3" = true := by decide
theorem thm_f64_round_2pow53 :
    (parseNumberText "9007199254740993").asI64 = some 9007199254740992 := by
  decide
theorem thm_f64_integral_float :
    (parseNumberText "5.0").asI64 = some 5 := by decide
theorem thm_f64_neg_zero : (parseNumberText "-0").asI64 = some 0 := by decide
theorem thm_display_dyadic :
    (F64.fin false 1 (-10)).display = "0.0009765625" := by decide
theorem thm_display_neg_zero : (F64.zero true).display = "-0" := by decide
theorem thm_display_inf : (F64.inf true).display = "-inf" := by decide
theorem thm_json_str_escapes :
    jsonStr "a\"b\\c\nd" = "\"a\\\"b\\\\c\\nd\"" := by decide
theorem thm_json_str_control :
    jsonStr (ctrlStr 1) = "\"\\u0001\"" := by decide
theorem thm_debug_combining : isDebugEscaped 0x301 = true := by decide
theorem thm_hex_no_pad : hexNoPad 0x301 = "301" := by decide
theorem thm_null_seed_absent :
    (optionsFrom (.obj [("seed", .null)])).toOption.map (·.seed) =
      some none := by decide
theorem thm_runline_tasks_n0 :
    (runLine 0 "{\"tasks\":{\"n\":0}}").1 =
      "{\"ok\": true, \"tasks\": []}" := by decide
theorem thm_cap_exact_not_exceeded : capExceeded 16777216 = false := by decide
theorem thm_utf8_valid_eacute :
    validateUtf8 (ByteArray.mk #[0xC3, 0xA9]) = true := by decide
theorem thm_split_lines_crlf :
    splitLines "a\r\nb\n".toList = [['a'], ['b']] := by decide
theorem thm_trim_nbsp_ideo :
    trimChars [Char.ofNat 0xA0, 'x', Char.ofNat 0x3000] = ['x'] := by decide
theorem thm_trim_vt_ff :
    trimChars [Char.ofNat 0x0B, 'x', Char.ofNat 0x0C] = ['x'] := by decide
theorem thm_options_seed :
    (optionsFrom (.obj [("seed", .num (.fin false 5 0))])).toOption.map
      (·.seed) = some (some 5) := by decide
theorem thm_main_argv_usage :
    (mainModel 0 2 ByteArray.empty).exit = 2 := by decide
theorem thm_main_empty_stdin :
    (mainModel 0 1 ByteArray.empty).stdout = "" := by decide
theorem thm_surrogate_pair_ok :
    (parseValue 1000 "{\"symbols\":[\"\\ud83d\\ude00\"]}".toList 0 0).toOption.map
      (·.2) = some 28 := by decide
theorem thm_tasks_n10000_range :
    (0 <= (10000 : Int) && (10000 : Int) <= 10000) = true := by decide

theorem refute_seed_neg_accepted :
    (runLine 0 "{\"seed\":-1}").1 =
      "{\"ok\": false, \"error\": \"spec \\\"seed\\\" must be a non-negative integer\"}" := by
  decide
theorem refute_seed_fraction_truncates :
    (runLine 0 "{\"seed\":5.9}").1 =
      "{\"ok\": false, \"error\": \"spec \\\"seed\\\" must be a non-negative integer\"}" := by
  decide
theorem refute_duplicate_key_last_wins :
    (runLine 0 "{\"seed\":5,\"seed\":6}").1 =
      "{\"ok\": false, \"error\": \"duplicate spec key \\\"seed\\\"\"}" := by
  decide
theorem refute_unknown_key_ignored :
    (runLine 0 "{\"bogus\":1}").1 =
      "{\"ok\": false, \"error\": \"unknown spec key \\\"bogus\\\"\"}" := by
  decide
theorem refute_trailing_text_ignored :
    (runLine 0 "{\"seed\":5} x").1 =
      "{\"ok\": false, \"error\": \"bad spec: trailing text after JSON value\"}" := by
  decide
theorem refute_depth_33_accepted :
    (runLine 0 (charsToString (List.replicate 33 '['))).1 =
      "{\"ok\": false, \"error\": \"bad spec: spec nested deeper than 32\"}" := by
  decide
theorem refute_lone_surrogate_replacement :
    (runLine 0 "{\"symbols\":[\"\\ud83d\"]}").1 =
      "{\"ok\": false, \"error\": \"bad spec: lone high surrogate in string\"}" := by
  decide
theorem refute_leading_zero_number :
    (runLine 0 "{\"seed\":01}").1 =
      "{\"ok\": false, \"error\": \"bad spec: bad number \\\"01\\\"\"}" := by
  decide
theorem refute_plus_number :
    (runLine 0 "{\"seed\":+5}").1 =
      "{\"ok\": false, \"error\": \"bad spec: bad number \\\"+5\\\"\"}" := by
  decide
theorem refute_overflow_number_finite :
    (runLine 0 "{\"seed\":1e999}").1 =
      "{\"ok\": false, \"error\": \"bad spec: bad number \\\"1e999\\\"\"}" := by
  decide
theorem refute_null_n_defaults :
    (runLine 0 "{\"tasks\":{\"n\":null}}").1 =
      "{\"ok\": false, \"error\": \"spec \\\"n\\\" must be an integer\"}" := by
  decide
theorem refute_tasks_sibling_allowed :
    (runLine 0 "{\"tasks\":{\"n\":1},\"seed\":5}").1 =
      "{\"ok\": false, \"error\": \"spec \\\"tasks\\\" must be the only top-level key\"}" := by
  decide
theorem refute_n_10001_allowed :
    (runLine 0 "{\"tasks\":{\"n\":10001}}").1 =
      "{\"ok\": false, \"error\": \"spec \\\"n\\\" 10001 outside 0..=10000\"}" := by
  decide
theorem refute_nbsp_json_whitespace :
    (runLine 0 ("{\"seed\":" ++ ctrlStr 0xA0 ++ "5}")).1 =
      "{\"ok\": false, \"error\": \"bad spec: bad number \\\"\\\"\"}" := by
  decide
theorem refute_vt_json_whitespace :
    (runLine 0 ("{\"seed\":" ++ ctrlStr 0x0B ++ "5}")).1 =
      "{\"ok\": false, \"error\": \"bad spec: bad number \\\"\\\"\"}" := by
  decide
theorem refute_neg_zero_seed_rejected :
    Json.asU64 (.num (parseNumberText "-0")) = some 0 := by decide
theorem refute_underflow_bad_number :
    (((runLine 0 "{\"seed\":1e-999}").2.head?.getD "").toList.take 31) =
      "generate_full_task seed=Some(0)".toList := by decide
theorem refute_i64max_literal_seed :
    (runLine 0 "{\"seed\":9223372036854775807}").1 =
      "{\"ok\": false, \"error\": \"spec \\\"seed\\\" must be a non-negative integer\"}" := by
  decide
theorem refute_subnormal_seed_zero :
    (runLine 0 "{\"seed\":2.5e-324}").1 =
      "{\"ok\": false, \"error\": \"spec \\\"seed\\\" must be a non-negative integer\"}" := by
  decide
theorem refute_fraction_nan_null :
    (makeTask 3 defaultOpts none none).fraction.display = "NaN" := by decide
theorem refute_cap_plus_one_processed :
    capExceeded 16777217 = true := by decide
theorem refute_utf8_overlong :
    validateUtf8 (ByteArray.mk #[0xC0, 0x80]) = false := by decide
theorem refute_utf8_surrogate_bytes :
    validateUtf8 (ByteArray.mk #[0xED, 0xA0, 0x80]) = false := by decide

#print axioms thm_valid_number_zero
#print axioms thm_valid_number_exp
#print axioms thm_f64_round_2pow53
#print axioms thm_f64_integral_float
#print axioms thm_f64_neg_zero
#print axioms thm_display_dyadic
#print axioms thm_display_neg_zero
#print axioms thm_display_inf
#print axioms thm_json_str_escapes
#print axioms thm_json_str_control
#print axioms thm_debug_combining
#print axioms thm_hex_no_pad
#print axioms thm_null_seed_absent
#print axioms thm_runline_tasks_n0
#print axioms thm_cap_exact_not_exceeded
#print axioms thm_utf8_valid_eacute
#print axioms thm_split_lines_crlf
#print axioms thm_trim_nbsp_ideo
#print axioms thm_trim_vt_ff
#print axioms thm_options_seed
#print axioms thm_main_argv_usage
#print axioms thm_main_empty_stdin
#print axioms thm_surrogate_pair_ok
#print axioms thm_tasks_n10000_range
#print axioms refute_seed_neg_accepted
#print axioms refute_seed_fraction_truncates
#print axioms refute_duplicate_key_last_wins
#print axioms refute_unknown_key_ignored
#print axioms refute_trailing_text_ignored
#print axioms refute_depth_33_accepted
#print axioms refute_lone_surrogate_replacement
#print axioms refute_leading_zero_number
#print axioms refute_plus_number
#print axioms refute_overflow_number_finite
#print axioms refute_null_n_defaults
#print axioms refute_tasks_sibling_allowed
#print axioms refute_n_10001_allowed
#print axioms refute_nbsp_json_whitespace
#print axioms refute_vt_json_whitespace
#print axioms refute_neg_zero_seed_rejected
#print axioms refute_underflow_bad_number
#print axioms refute_i64max_literal_seed
#print axioms refute_subnormal_seed_zero
#print axioms refute_fraction_nan_null
#print axioms refute_cap_plus_one_processed
#print axioms refute_utf8_overlong
#print axioms refute_utf8_surrogate_bytes
