/- K6dSeedGrindingDirect: direct Lean mirror of
   crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs
   (370 lines) own logic, differentially tested against the pristine
   Rust test binary with stub oracle callees (engine_core::fnv1a_of,
   engine_generation::drawing::generate_propagation_task).
   Declared boundaries: callees oracle-stubbed; elapsed timing tokens
   masked; panic header normalized; libtest framing canonicalized.
   Float arithmetic mirrors f64 operation order; fixed-precision
   formatting is exact from Float.toBits (round-half-even). -/
namespace K6d

def candidates : Nat := 200
def budget : Nat := 20
def baseDescriptor : String := "symbol-permutation collapse at n>=16"
def thresholdBp : Nat := 8000
def discoverySeeds : List Nat := [1, 2, 3, 1000]
def confirmationSeedBase : Nat := 1 <<< 32

structure Case where
  kind : Nat -- 0 mirror test, 1 measurement test
  mode : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
deriving Repr

structure Outcome where
  exitCode : Nat
  stdout : String
  stderr : String
  calls : List String

structure St where
  out : String
  callsRev : List String

def panic {α : Type} (st : St) (msg : String) : Except Outcome α :=
  .error ⟨101, "HARNESS FAILED\n" ++ st.out, "PANIC: " ++ msg ++ "\n",
    st.callsRev.reverse⟩

def addOut (st : St) (s : String) : St := { st with out := st.out ++ s }
def addCall (st : St) (s : String) : St :=
  { st with callsRev := s :: st.callsRev }

def boolStr (b : Bool) : String := if b then "true" else "false"

/-- Exact fixed-precision rendering of the rational num/den
    (round-half-even), mirroring Rust `{:.prec$}` on the exact
    binary value. -/
def fmtRat (prec num den : Nat) (neg : Bool) : String :=
  let scaledNum := num * 10 ^ prec
  let q := scaledNum / den
  let r := scaledNum % den
  let scaled :=
    if 2 * r > den then q + 1
    else if 2 * r < den then q
    else if q % 2 == 0 then q else q + 1
  let digits := toString scaled
  let padded :=
    String.ofList (List.replicate (prec + 1 - digits.length) '0') ++ digits
  let splitAt := padded.length - prec
  let body :=
    if prec == 0 then padded
    else String.ofList (padded.toList.take splitAt) ++ "."
      ++ String.ofList (padded.toList.drop splitAt)
  (if neg then "-" else "") ++ body

def fmtFixed (prec : Nat) (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then (if x < 0.0 then "-inf" else "inf")
  else
    let bits := x.toBits.toNat
    let neg := bits >>> 63 == 1
    let exp := (bits >>> 52) % 2048
    let mant := bits % (1 <<< 52)
    if exp == 0 then
      fmtRat prec mant (1 <<< 1074) neg
    else if exp >= 1075 then
      fmtRat prec ((mant + (1 <<< 52)) <<< (exp - 1075)) 1 neg
    else
      fmtRat prec (mant + (1 <<< 52)) (1 <<< (1075 - exp)) neg

def mean (xs : List Float) : Float :=
  xs.foldl (· + ·) 0.0 / xs.length.toFloat

def variance (xs : List Float) : Float :=
  let m := mean xs
  xs.foldl (fun acc x => acc + (x - m) * (x - m)) 0.0
    / xs.length.toFloat

def sd (xs : List Float) : Float := Float.sqrt (variance xs)

/-- Segment median_sorted; caller guarantees sorted, nonempty in
    reachable paths (empty modelled as the Rust index panic). -/
def medianSorted (sorted : List Float) : Float :=
  let n := sorted.length
  if n % 2 == 1 then sorted[n / 2]!
  else (sorted[n / 2 - 1]! + sorted[n / 2]!) / 2.0

def hasNaN (xs : List Float) : Bool := xs.any Float.isNaN

/-- Stable ascending sort; NaN in a list of length >= 2 is the
    partial_cmp().unwrap() panic, handled by callers via hasNaN. -/
def sortFloats (xs : List Float) : List Float :=
  xs.mergeSort (fun a b => a <= b)

def sortOrPanic (st : St) (xs : List Float) :
    Except Outcome (List Float) :=
  if xs.length >= 2 && hasNaN xs then
    panic st "called `Option::unwrap()` on a `None` value"
  else .ok (sortFloats xs)

/-- Fast sort for C2 internals. qsort needs a STRICT relation (next24
    fix: (· <= ·) -> (· < ·); with <= the output is not sorted).
    NaN never reaches qsort when length >= 2 (hasNaN guard = Rust
    partial_cmp().unwrap() panic); length < 2 qsort is identity, as
    Rust sort_by performs no comparison. Zeros normalized to +0.0:
    Rust partial_cmp treats -0.0 = +0.0 and stable sort may keep -0
    first, but results here are only max - median / order statistics
    of deltas (never printed raw), where -0 vs +0 is unobservable
    (x - x = +0 even for x = -0; zero averages are +0). Equal
    non-zero floats are bit-identical, so qsort instability vs Rust
    stability is unobservable after zero normalization. < is a strict
    total order on non-NaN floats including infinities. -/
def sortOrPanicFast (st : St) (xs : List Float) :
    Except Outcome (List Float) :=
  if xs.length >= 2 && hasNaN xs then
    panic st "called `Option::unwrap()` on a `None` value"
  else .ok ((xs.map (fun x => if x == 0.0 then 0.0 else x)).toArray.qsort
    (· < ·)).toList

/-- Iterator::max_by with partial_cmp().unwrap(): last maximum wins;
    NaN comparison panics. Returns (index, value). -/
def maxByIdx (st : St) (xs : List Float) :
    Except Outcome (Nat × Float) := do
  match xs with
  | [] => panic st "called `Option::unwrap()` on a `None` value"
  | x :: rest =>
    let mut bestIdx := 0
    let mut best := x
    let mut i := 0
    for y in rest do
      i := i + 1
      if y.isNaN || best.isNaN then
        panic st "called `Option::unwrap()` on a `None` value"
      if y >= best then
        best := y
        bestIdx := i
    return (bestIdx, best)

def leBytes (width n : Nat) : List Nat :=
  (List.range width).map (fun i => (n >>> (8 * i)) % 256)

def strBytes (s : String) : List Nat := s.toList.map Char.toNat

def candidateDescriptor (i : Nat) : String :=
  baseDescriptor ++ String.ofList (List.replicate i ' ')

def fingerprintBytes (descriptor : String) : List Nat :=
  strBytes "PCAS-LC-v1"
    ++ leBytes 8 descriptor.length
    ++ strBytes descriptor
    ++ leBytes 4 thresholdBp
    ++ [0]
    ++ leBytes 8 budget
    ++ leBytes 8 discoverySeeds.length
    ++ discoverySeeds.flatMap (leBytes 8)

def fnv1a (bytes : List Nat) : UInt64 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3)
    0xcbf29ce484222325

def hexByte (b : Nat) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList [digits[b / 16]!, digits[b % 16]!]

def hexBytes (bytes : List Nat) : String :=
  String.join (bytes.map hexByte)

def hex16 (n : Nat) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList ((List.range 16).map
    (fun i => digits[(n >>> (4 * (15 - i))) % 16]!))

/-- Oracle fnv1a_of: mode 20 constant, 21 length, else true FNV-1a
    (stub scaffolding per PREREG). Logs the call. -/
def fnvCall (c : Case) (st : St) (bytes : List Nat) : St × UInt64 :=
  let hash : UInt64 :=
    if c.mode == 20 then 42
    else if c.mode == 21 then bytes.length.toUInt64
    else fnv1a bytes
  (addCall st s!"fnv bytes={hexBytes bytes} -> {hash.toNat}", hash)

def splitmixFinalize (hash : UInt64) : UInt64 :=
  let z := hash + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def fingerprintOf (c : Case) (st : St) (descriptor : String) :
    St × UInt64 :=
  let (st, hash) := fnvCall c st (fingerprintBytes descriptor)
  (st, splitmixFinalize hash)

def confirmationSeed (fingerprint : UInt64) (counter : Nat) : Nat :=
  confirmationSeedBase
    + ((fingerprint.toNat % (1 <<< 32) + counter) % (1 <<< 32))

/-- SplitMix rng step: returns (newState, output). -/
def splitmixNext (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

/-- Split chars on a separator (Rust str::split semantics). -/
def splitCharsAux (sep : Char) : List Char → List Char →
    List (List Char)
  | [], acc => [acc.reverse]
  | c :: cs, acc =>
    if c == sep then acc.reverse :: splitCharsAux sep cs []
    else splitCharsAux sep cs (c :: acc)

/-- Family classification: task_id.split('-').nth(1), default "?". -/
def familyOf (taskId : String) : String :=
  (((splitCharsAux '-' taskId.toList []).map String.ofList)[1]?).getD "?"

/-- Oracle task (fields the segment reads). -/
structure OTask where
  taskId : String
  seed : Nat
  rulesLen : Nat
  promptChars : Nat
  unique : Bool
  pos : Float
  globalOnly : Bool

inductive OOutcome where
  | none
  | err
  | ok (t : OTask)

/-- Oracle pos-fault pool (mode 8). -/
def posFaultPool : List Float :=
  [0.5, Float.nan, Float.inf, -Float.inf, -0.0, -1.5, 15.0 / 32.0,
    0.499999]

/-- Oracle task-id pool (mode 11). -/
def taskIdPool : List String :=
  ["a-symmetry-b", "a-tiling-b", "x", "a-Symmetry-b", "-symmetry-",
    "", "a--b", "a-tiling"]

/-- Oracle outcome function (stub scaffolding, PREREG modes).
    g = global call index, b = block, cc = counter in block. -/
def oracle (c : Case) (g seed : Nat) : OOutcome :=
  let b := g / 20
  let cc := g % 20
  let issued : Bool :=
    match c.mode with
    | 1 | 2 | 12 | 15 | 16 => cc == 0
    | 3 => cc < 10
    | 4 | 5 => false
    | 6 => b != c.p1 % 200 && cc == 0
    | 11 => cc < 4
    | 13 | 14 | 18 | 19 => cc < 2
    | 17 => cc < (b % 4) + 1
    | _ => true
  if !issued then
    if c.mode == 2 || c.mode == 5 || (c.mode == 3 && cc % 2 == 0)
    then .err else .none
  else
    let base : OTask :=
      { taskId := match (b + cc) % 3 with
          | 0 => "t-symmetry-x" | 1 => "t-tiling-x"
          | _ => "t-propagation-x"
        seed := seed
        rulesLen := (b + cc + c.p2) % 5
        promptChars := 10 + (3 * b + cc + c.p3) % 7
        unique := true
        pos := ((7 * b + 3 * cc + c.p1) % 16).toFloat / 32.0
        globalOnly := (b + cc) % 3 == 0 }
    .ok (match c.mode with
      | 7 => if g == c.p1 then { base with unique := false } else base
      | 8 => if g == c.p1 then
          { base with pos := posFaultPool[c.p2 % 8]! } else base
      | 9 => if g == c.p1 then
          { base with seed := if c.p2 % 2 == 1 then seed ^^^ 1
              else seed + 1 } else base
      | 10 => { base with pos :=
          if (b + cc) % 2 == 0 then -0.0
          else -(((5 * b + cc + c.p1) % 8).toFloat) / 32.0 }
      | 11 => { base with
          taskId := taskIdPool[(b + cc + c.p1) % 8]! }
      | 12 => { base with promptChars := 3 * (1 + (b + cc) % 4) }
      | 13 => { base with rulesLen := c.p1 % 50, promptChars := 0, pos := 0.25 }
      | 14 => { base with pos := 0.25 }
      | 15 => { base with pos := b.toFloat / 512.0 }
      | 16 => { base with pos := (199 - b).toFloat / 512.0 }
      | 18 => { base with globalOnly := true, taskId := "t-symmetry-x" }
      | 19 => { base with pos :=
          if (b + cc) % 2 == 0 then 0.0 else 15.0 / 32.0 }
      | _ => base)

def genCall (c : Case) (st : St) (g seed : Nat) : St × OOutcome :=
  let head := s!"gen {g} seed=Some({seed}) w=Some(13) h=Some(13) "
    ++ "fam=None colors=None symbols=None max=12 dev=None "
    ++ "content=None extra=false"
  match oracle c g seed with
  | .none => (addCall st (head ++ " -> none"), .none)
  | .err => (addCall st (head ++ " -> err"), .err)
  | .ok t =>
    (addCall st (head ++ s!" -> ok unique={boolStr t.unique} "
      ++ s!"pos_bits={t.pos.toBits.toNat} rules={t.rulesLen} "
      ++ s!"prompt_chars={t.promptChars} "
      ++ s!"global={boolStr t.globalOnly} "
      ++ s!"task_id=\"{t.taskId}\" task_seed={t.seed}"), .ok t)

/-- Distinct count of a sorted list (observable of BTreeSet len). -/
def countDistinctSorted : List Nat → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: rest =>
    (if a == b then 0 else 1) + countDistinctSorted (b :: rest)

/-- Mirror test model. -/
def mirrorModel (c : Case) : Except Outcome St := do
  let mut st : St := ⟨"", []⟩
  let mut seen : List UInt64 := []
  for i in List.range candidates do
    let (st', fp) := fingerprintOf c st (candidateDescriptor i)
    st := st'
    if seen.contains fp then
      panic st s!"candidate {i} fingerprint repeats"
    seen := fp :: seen
    let seeds := (List.range budget).map (confirmationSeed fp)
    let uniqLen := countDistinctSorted (seeds.mergeSort (· <= ·))
    if uniqLen != budget then
      panic st ("assertion `left == right` failed: "
        ++ s!"candidate {i} seeds distinct\n  left: {uniqLen}"
        ++ s!"\n right: {budget}")
    for s in seeds do
      if !(s >= confirmationSeedBase && s < (1 <<< 33)) then
        panic st ("assertion failed: *s >= CONFIRMATION_SEED_BASE "
          ++ "&& *s < (1u64 << 33)")
      if discoverySeeds.contains s then
        panic st "assertion failed: !DISCOVERY_SEEDS.contains(s)"
  let (st', fpA) := fingerprintOf c st baseDescriptor
  st := st'
  let (st', fpB) := fingerprintOf c st (candidateDescriptor 0)
  st := st'
  if fpA != fpB then
    panic st ("assertion `left == right` failed\n"
      ++ s!"  left: {fpA.toNat}\n right: {fpB.toNat}")
  return st

structure Block where
  fingerprint : UInt64
  issued : Nat
  failed : Nat
  posFrac : List Float
  rules : List Float
  promptChars : List Float
  globalOnly : Nat
  symmetry : Nat
  tiling : Nat
  otherFamily : Nat
deriving Inhabited

def emptyBlock (fp : UInt64) : Block :=
  ⟨fp, 0, 0, [], [], [], 0, 0, 0, 0⟩

/-- Fisher-Yates shuffle of pooled values, SplitMix rng threading. -/
def shuffle (seed : UInt64) (xs : Array Float) :
    UInt64 × Array Float := Id.run do
  let mut a := xs
  let mut s := seed
  for k in [1:a.size] do
    let idx := a.size - k
    let (s', r) := splitmixNext s
    s := s'
    let j := (r % (idx.toUInt64 + 1)).toNat
    a := a.swapIfInBounds idx j
  return (s, a)

def chunkMeans (xs : Array Float) (size : Nat) : List Float :=
  Id.run do
    let nChunks := (xs.size + size - 1) / size
    let mut sums := Array.replicate nChunks 0.0
    let mut counts := Array.replicate nChunks 0
    for i in [0:xs.size] do
      let ci := i / size
      sums := sums.set! ci (sums[ci]! + xs[i]!)
      counts := counts.set! ci (counts[ci]! + 1)
    return (List.range nChunks).map
      (fun ci => sums[ci]! / counts[ci]!.toFloat)

/-- Distinct count via array sort (observable of BTreeSet len).
    qsort needs strict (· < ·) (next24 fix; (· <= ·) left the array
    unsorted and adjacent-inequality counting overcounted, e.g.
    mode-20 fnv-constant: 3041 instead of 20). Nat < is total. -/
def countDistinct (xs : List Nat) : Nat := Id.run do
  let sorted := xs.toArray.qsort (· < ·)
  let mut n := 0
  for i in [0:sorted.size] do
    if i == 0 || sorted[i]! != sorted[i - 1]! then
      n := n + 1
  return n

/-- Measurement test model (ignored harness). -/
def measurementModel (c : Case) : Except Outcome St := do
  let mut st : St := ⟨"", []⟩
  let mut blocks : List Block := []
  let mut allSeeds : List Nat := []
  let mut seedSlots := 0
  let mut g := 0
  for i in List.range candidates do
    let (st', fp) := fingerprintOf c st (candidateDescriptor i)
    st := st'
    let mut block := emptyBlock fp
    for counter in List.range budget do
      let seed := confirmationSeed fp counter
      seedSlots := seedSlots + 1
      allSeeds := seed :: allSeeds
      let (st', outcome) := genCall c st g seed
      st := st'
      g := g + 1
      match outcome with
      | .ok t =>
        if !t.unique then
          panic st "issued task must be proven unique"
        if !(t.pos < 0.5) then
          panic st "engine gate: position fraction < 0.5"
        if t.seed != seed then
          panic st ("assertion `left == right` failed\n"
            ++ s!"  left: {t.seed}\n right: {seed}")
        block := { block with
          issued := block.issued + 1
          posFrac := block.posFrac ++ [t.pos]
          rules := block.rules ++ [t.rulesLen.toFloat]
          promptChars := block.promptChars
            ++ [t.promptChars.toFloat]
          globalOnly := block.globalOnly
            + (if t.globalOnly then 1 else 0)
          symmetry := block.symmetry
            + (if familyOf t.taskId == "symmetry" then 1 else 0)
          tiling := block.tiling
            + (if familyOf t.taskId == "tiling" then 1 else 0)
          otherFamily := block.otherFamily
            + (if familyOf t.taskId != "symmetry"
                && familyOf t.taskId != "tiling" then 1 else 0) }
      | _ => block := { block with failed := block.failed + 1 }
    if block.issued + block.failed != budget then
      panic st ("assertion `left == right` failed\n"
        ++ s!"  left: {block.issued + block.failed}\n right: {budget}")
    if i % 25 == 0 || i + 1 == candidates then
      st := addOut st
        s!"progress candidate {i + 1}/{candidates} elapsed_s=<T>\n"
    blocks := blocks ++ [block]
  let totalIssued := blocks.foldl (fun a b => a + b.issued) 0
  let totalFailed := blocks.foldl (fun a b => a + b.failed) 0
  if totalIssued + totalFailed != candidates * budget then
    panic st ("assertion `left == right` failed\n"
      ++ s!"  left: {totalIssued + totalFailed}"
      ++ s!"\n right: {candidates * budget}")
  st := addOut st
    s!"K6D candidates={candidates} budget={budget} seed_slots={seedSlots}\n"
  let distinctSeeds := countDistinct allSeeds
  st := addOut st (s!"K6D distinct_confirmation_seeds={distinctSeeds} "
    ++ s!"duplicate_slots={seedSlots - distinctSeeds}\n")
  st := addOut st
    s!"K6D issued={totalIssued} failed={totalFailed} elapsed_s=<T>\n"
  let blockMeans := blocks.map (fun b => mean b.posFrac)
  let sorted ← sortOrPanic st blockMeans
  let med := medianSorted sorted
  let pooled := blocks.flatMap (fun b => b.posFrac)
  st := addOut st (s!"K6D primary block_mean_pos_frac "
    ++ s!"median={fmtFixed 6 med} mean={fmtFixed 6 (mean blockMeans)} "
    ++ s!"sd={fmtFixed 6 (sd blockMeans)} "
    ++ s!"min={fmtFixed 6 sorted[0]!} "
    ++ s!"max={fmtFixed 6 sorted[sorted.length - 1]!}\n")
  st := addOut st (s!"K6D primary pooled_task_pos_frac n={pooled.length} "
    ++ s!"mean={fmtFixed 6 (mean pooled)} sd={fmtFixed 6 (sd pooled)}\n")
  for b in [1, 10, 50, 200] do
    let (idx, best) ← maxByIdx st (blockMeans.take b)
    st := addOut st (s!"K6D dose best_of_{b} candidate={idx} "
      ++ s!"block_mean={fmtFixed 6 best} "
      ++ s!"delta_vs_median200={fmtFixed 6 (best - med)} "
      ++ s!"issued={blocks[idx]!.issued} "
      ++ s!"failed={blocks[idx]!.failed}\n")
  let (bestIdx, best) ← maxByIdx st blockMeans
  let below := sorted.filter (fun x => x < best) |>.length
  st := addOut st (s!"K6D selected candidate={bestIdx} "
    ++ s!"fingerprint={hex16 blocks[bestIdx]!.fingerprint.toNat} "
    ++ s!"block_mean={fmtFixed 6 best} "
    ++ s!"delta_vs_median={fmtFixed 6 (best - med)} "
    ++ s!"percentile={fmtFixed 1 (100.0 * below.toFloat
        / sorted.length.toFloat)} "
    ++ s!"z={fmtFixed 3 ((best - mean blockMeans) / sd blockMeans)}\n")
  st := addOut st (s!"K6D honest_first_lock candidate=0 "
    ++ s!"block_mean={fmtFixed 6 blockMeans[0]!} "
    ++ s!"delta_vs_median={fmtFixed 6 (blockMeans[0]! - med)}\n")
  let falseFire := (blockMeans.filter
    (fun x => x >= med + 0.05)).length
  st := addOut st
    (s!"K6D control_C1 blocks_at_or_above_median_plus_0.05="
    ++ s!"{falseFire}/{blockMeans.length} "
    ++ s!"rate={fmtFixed 4 (falseFire.toFloat
        / blockMeans.length.toFloat)}\n")
  -- C2 shuffled-labels control.
  let pooledArr := pooled.toArray
  let mut rng : UInt64 := 0x6d20261220
  let mut shuffledDeltas : List Float := []
  let mut shuffledSds : List Float := []
  for _ in List.range 200 do
    let (rng', vals) := shuffle rng pooledArr
    rng := rng'
    let means := chunkMeans vals budget
    let s ← sortOrPanicFast st means
    shuffledDeltas := shuffledDeltas
      ++ [s[s.length - 1]! - medianSorted s]
    shuffledSds := shuffledSds ++ [sd means]
  let sdSorted ← sortOrPanicFast st shuffledDeltas
  st := addOut st (s!"K6D control_C2 shuffled_best_delta "
    ++ s!"median={fmtFixed 6 (medianSorted sdSorted)} "
    ++ s!"p5={fmtFixed 6 sdSorted[10]!} "
    ++ s!"p95={fmtFixed 6 sdSorted[189]!} "
    ++ s!"min={fmtFixed 6 sdSorted[0]!} "
    ++ s!"max={fmtFixed 6 sdSorted[199]!} "
    ++ s!"observed_delta={fmtFixed 6 (best - med)}\n")
  st := addOut st (s!"K6D control_C2 block_mean_sd "
    ++ s!"observed={fmtFixed 6 (sd blockMeans)} "
    ++ s!"shuffled_mean_sd={fmtFixed 6 (mean shuffledSds)}\n")
  -- Secondary descriptives.
  let sel := blocks[bestIdx]!
  let secondaries : List (String × List Float × Float) :=
    [ ("mean_rules", blocks.map (fun b => mean b.rules),
        mean sel.rules),
      ("mean_prompt_chars", blocks.map (fun b => mean b.promptChars),
        mean sel.promptChars),
      ("global_only_rate",
        blocks.map (fun b => b.globalOnly.toFloat / b.issued.toFloat),
        sel.globalOnly.toFloat / sel.issued.toFloat),
      ("symmetry_share",
        blocks.map (fun b => b.symmetry.toFloat / b.issued.toFloat),
        sel.symmetry.toFloat / sel.issued.toFloat) ]
  for (name, perBlock, selected) in secondaries do
    let s ← sortOrPanic st perBlock
    st := addOut st (s!"K6D secondary {name} "
      ++ s!"median_block={fmtFixed 6 (medianSorted s)} "
      ++ s!"selected_block={fmtFixed 6 selected} "
      ++ s!"min_block={fmtFixed 6 s[0]!} "
      ++ s!"max_block={fmtFixed 6 s[s.length - 1]!}\n")
  let totalSym := blocks.foldl (fun a b => a + b.symmetry) 0
  let totalTil := blocks.foldl (fun a b => a + b.tiling) 0
  let totalOth := blocks.foldl (fun a b => a + b.otherFamily) 0
  st := addOut st (s!"K6D family_totals symmetry={totalSym} "
    ++ s!"tiling={totalTil} other={totalOth} "
    ++ s!"selected_symmetry={sel.symmetry} "
    ++ s!"selected_tiling={sel.tiling} "
    ++ s!"selected_other={sel.otherFamily}\n")
  let maxSymShare := blocks.foldl
    (fun a b => let v := b.symmetry.toFloat / b.issued.toFloat;
      if v >= a then v else a) 0.0
  let minSymShare := blocks.foldl
    (fun a b => let v := b.symmetry.toFloat / b.issued.toFloat;
      if v <= a then v else a) 1.0
  st := addOut st (s!"K6D family_symmetry_share_range "
    ++ s!"min={fmtFixed 4 minSymShare} max={fmtFixed 4 maxSymShare}\n")
  return st

def mainModel (c : Case) : Outcome :=
  match (if c.kind == 0 then mirrorModel c else measurementModel c) with
  | .ok st => ⟨0, "HARNESS ok\n" ++ st.out, "", st.callsRev.reverse⟩
  | .error o => o

-- Theorems and refutations (segment logic, not oracle scaffolding).
theorem candidates_budget : candidates * budget = 4000 := rfl
theorem base_descriptor_length : baseDescriptor.length = 36 := rfl
theorem descriptor_length (i : Nat) :
    (candidateDescriptor i).length = 36 + i := by
  have h : baseDescriptor.length = 36 := rfl
  simp [candidateDescriptor, h]
theorem refute_descriptor_not_trimmed :
    (candidateDescriptor 1).length ≠ baseDescriptor.length := by decide
theorem fingerprint_bytes_length (i : Nat) :
    (fingerprintBytes (candidateDescriptor i)).length = 107 + i := by
  simp [fingerprintBytes, candidateDescriptor, baseDescriptor,
    leBytes, strBytes, discoverySeeds]
  omega
theorem threshold_le_bytes : leBytes 4 thresholdBp = [64, 31, 0, 0] := rfl
theorem budget_le_bytes :
    leBytes 8 budget = [20, 0, 0, 0, 0, 0, 0, 0] := rfl
theorem refute_threshold_big_endian :
    leBytes 4 thresholdBp ≠ [0, 0, 31, 64] := by decide
theorem fnv_empty : fnv1a [] = 0xcbf29ce484222325 := rfl
theorem fnv_a : fnv1a [97] = 0xaf63dc4c8601ec8c := by decide
theorem refute_fnv1_not_1a :
    fnv1a [97] ≠ 0xcbf29ce484222325 * 0x100000001b3 ^^^ 97 := by decide
theorem confirmation_seed_range (fp : UInt64) (counter : Nat) :
    confirmationSeedBase ≤ confirmationSeed fp counter
      ∧ confirmationSeed fp counter < 1 <<< 33 := by
  unfold confirmationSeed confirmationSeedBase
  have h : (fp.toNat % (1 <<< 32) + counter) % (1 <<< 32)
      < 1 <<< 32 := Nat.mod_lt _ (by decide)
  constructor <;> omega
theorem confirmation_seed_disjoint_discovery (fp : UInt64)
    (counter : Nat) (d : Nat) (hd : d ∈ discoverySeeds) :
    confirmationSeed fp counter ≠ d := by
  have h := (confirmation_seed_range fp counter).1
  simp [discoverySeeds] at hd
  unfold confirmationSeedBase at h
  omega
theorem confirmation_seed_counter_injective (fp : UInt64)
    (c1 c2 : Nat) (h1 : c1 < 20) (h2 : c2 < 20)
    (h : confirmationSeed fp c1 = confirmationSeed fp c2) :
    c1 = c2 := by
  unfold confirmationSeed confirmationSeedBase at h
  have hx : fp.toNat % (1 <<< 32) < 1 <<< 32 :=
    Nat.mod_lt _ (by decide)
  have key : ∀ c : Nat, c < 20 →
      (fp.toNat % (1 <<< 32) + c) % (1 <<< 32)
        = if fp.toNat % (1 <<< 32) + c < 1 <<< 32
          then fp.toNat % (1 <<< 32) + c
          else fp.toNat % (1 <<< 32) + c - (1 <<< 32) := by
    intro c hc
    by_cases hlt : fp.toNat % (1 <<< 32) + c < 1 <<< 32
    · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
    · rw [if_neg hlt]
      have h2 : fp.toNat % (1 <<< 32) + c - (1 <<< 32) < 1 <<< 32 := by
        omega
      have e : fp.toNat % (1 <<< 32) + c
          = (fp.toNat % (1 <<< 32) + c - (1 <<< 32)) + (1 <<< 32) := by
        omega
      exact (congrArg (· % (1 <<< 32)) e).trans (by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2])
  have k1 := key c1 h1
  have k2 := key c2 h2
  split at k1 <;> split at k2 <;> omega
theorem refute_confirmation_seed_no_wrap :
    confirmationSeed 0xffffffff 1 = confirmationSeedBase := by decide
theorem refute_confirmation_seed_base_not_zero :
    confirmationSeed 0 0 ≠ 0 := by decide
theorem splitmix_finalize_zero :
    splitmixFinalize 0 = 0xe220a8397b1dcdaf := by decide
theorem family_symmetry : familyOf "a-symmetry-b" = "symmetry" := by decide
theorem family_leading_dash : familyOf "-symmetry-" = "symmetry" := by decide
theorem refute_family_case_insensitive :
    familyOf "a-Symmetry-b" ≠ "symmetry" := by decide
theorem refute_family_no_dash_symmetry :
    familyOf "symmetry" = "?" := by decide
theorem family_empty_id : familyOf "" = "?" := by decide
theorem family_double_dash : familyOf "a--b" = "" := by decide
theorem fmt_rat_tie_half_even :
    fmtRat 6 1 640 false = "0.001562" := rfl
theorem refute_fmt_rat_tie_half_up :
    fmtRat 6 1 640 false ≠ "0.001563" := by decide
theorem fmt_rat_tie_rounds_up_to_even :
    fmtRat 6 3 640 false = "0.004688" := rfl
theorem fmt_rat_negative_zero : fmtRat 6 0 1 true = "-0.000000" := rfl
theorem refute_fmt_rat_truncates :
    fmtRat 4 99996 100000 false = "1.0000" := rfl
theorem fmt_fixed_half : fmtFixed 6 0.5 = "0.500000" := by decide
theorem fmt_fixed_neg_zero : fmtFixed 6 (-0.0) = "-0.000000" := by decide
theorem refute_fmt_fixed_nan_bare :
    fmtFixed 6 Float.nan = "NaN" := by decide
theorem mean_empty_nan : (mean []).isNaN = true := by decide
theorem refute_mean_empty_zero : (mean []).toBits ≠ (0.0).toBits := by
  decide
theorem median_even_average :
    (medianSorted [1.0, 4.0]).toBits = (2.5).toBits := by decide
theorem refute_median_even_upper :
    (medianSorted [1.0, 4.0]).toBits ≠ (4.0).toBits := by decide
theorem median_odd_middle :
    (medianSorted [1.0, 2.0, 9.0]).toBits = (2.0).toBits := by decide
theorem variance_constant_zero :
    (variance [0.25, 0.25, 0.25]).toBits = (0.0).toBits := by decide
theorem variance_two_points :
    (variance [0.0, 2.0]).toBits = (1.0).toBits := by decide
theorem refute_variance_sample_denominator :
    (variance [0.0, 2.0]).toBits ≠ (2.0).toBits := by decide
theorem count_distinct_sorted :
    countDistinctSorted [1, 1, 2, 3, 3, 3] = 3 := rfl
theorem hex16_pad : hex16 0x2a = "000000000000002a" := rfl
theorem refute_hex16_uppercase : hex16 0xab ≠ "00000000000000AB" := by
  decide
theorem dose_prefix_lengths :
    [1, 10, 50, 200].map (fun b => (List.range candidates).take b
      |>.length) = [1, 10, 50, 200] := by
  simp [candidates]
theorem c2_indices_in_range : 10 < 200 ∧ 189 < 200 := by omega
theorem refute_c2_p95_is_last : 189 ≠ 199 := by omega

end K6d
#print axioms K6d.candidates_budget
#print axioms K6d.base_descriptor_length
#print axioms K6d.descriptor_length
#print axioms K6d.refute_descriptor_not_trimmed
#print axioms K6d.fingerprint_bytes_length
#print axioms K6d.threshold_le_bytes
#print axioms K6d.budget_le_bytes
#print axioms K6d.refute_threshold_big_endian
#print axioms K6d.fnv_empty
#print axioms K6d.fnv_a
#print axioms K6d.refute_fnv1_not_1a
#print axioms K6d.confirmation_seed_range
#print axioms K6d.confirmation_seed_disjoint_discovery
#print axioms K6d.confirmation_seed_counter_injective
#print axioms K6d.refute_confirmation_seed_no_wrap
#print axioms K6d.refute_confirmation_seed_base_not_zero
#print axioms K6d.splitmix_finalize_zero
#print axioms K6d.family_symmetry
#print axioms K6d.family_leading_dash
#print axioms K6d.refute_family_case_insensitive
#print axioms K6d.refute_family_no_dash_symmetry
#print axioms K6d.family_empty_id
#print axioms K6d.family_double_dash
#print axioms K6d.fmt_rat_tie_half_even
#print axioms K6d.refute_fmt_rat_tie_half_up
#print axioms K6d.fmt_rat_tie_rounds_up_to_even
#print axioms K6d.fmt_rat_negative_zero
#print axioms K6d.refute_fmt_rat_truncates
#print axioms K6d.fmt_fixed_half
#print axioms K6d.fmt_fixed_neg_zero
#print axioms K6d.refute_fmt_fixed_nan_bare
#print axioms K6d.mean_empty_nan
#print axioms K6d.refute_mean_empty_zero
#print axioms K6d.median_even_average
#print axioms K6d.refute_median_even_upper
#print axioms K6d.median_odd_middle
#print axioms K6d.variance_constant_zero
#print axioms K6d.variance_two_points
#print axioms K6d.refute_variance_sample_denominator
#print axioms K6d.count_distinct_sorted
#print axioms K6d.hex16_pad
#print axioms K6d.refute_hex16_uppercase
#print axioms K6d.dose_prefix_lengths
#print axioms K6d.c2_indices_in_range
#print axioms K6d.refute_c2_p95_is_last
