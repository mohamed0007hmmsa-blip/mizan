/-
  ChainedDirect — direct Lean model of
  `crates/engine-extensions/src/chained.rs`
  (Team3 next12, 2026-12-24; partial-model -> direct-model).

  The segment is the chained-nested-v5 diagnostic branch:
  depth 3..=6 layers of n x n symbol grids (n in {5,9,11}),
  layer k >= 1 parameters derived from two probe cells of the
  solver's own printed layer k-1 through per-task coefficients
  stated in the prompt, nonlinear coupling q*((x*y) mod n),
  deranged row permutation pi, headline=false always.

  Mirrored step-for-step: constants, gcd loop (fuel form,
  fuel = y+1 because the second component strictly decreases),
  option decision (defaults, size/depth refusal), coefficient
  drawing over a supplied randbelow stream, derive formula,
  coeffs_valid, derivation injectivity over all 49 probe pairs,
  spec construction over a supplied draw stream (layer draws,
  coefficient redraw loop, q draw, Fisher-Yates deranged pi
  loop, 10000-attempt fallback), grid formula + pi row reorder,
  ideal layer chaining through probe values, ideal rendering,
  prompt rendering (exact template lines), prompt-field
  validation (every range/derangement/coefficient check the
  Rust parser performs after extracting fields), task assembly
  with exact metadata, certificate decision conjunction, and
  scoring (exact verdict, positional cell content as exact Rat,
  form 1 / 99/100 / content, classification strings).

  Named boundaries (differential-checked, not modelled):
  * PyRandom itself (seed xor constant named; randbelow stream
    supplied in order — PyRngDirect.lean governs the RNG).
    Draws are assumed in range exactly as randbelow guarantees;
    out-of-range supplied draws are outside the model.
  * String-marker extraction in parse_prompt (finding literal
    markers, digit runs, usize parsing) and param text parsing
    in parse_options: the extracted-field validation and the
    option decision over parsed values are mirrored; extraction
    mechanics are differential-checked incl. tamper cases.
  * Extension framework: reject_unknown_params / param lookup,
    fairness raw_task unwrapping, JSON rendering, registry
    shortcut gate (22 named attackers in extension_gate.rs,
    a different segment), and the declared line-whitespace
    equivalence applied by the registry on top of branch score.
  * f64 score arithmetic modelled as exact Rat; Char whitespace
    classification is Lean's, differential-checked on the
    whitespace variants the branch scorer distinguishes.
  * The pi shuffle loop is fuel-bounded here (1000 attempts);
    Rust loops until deranged. Fuel exhaustion is outside the
    model and never observed in the differential.
  * Model != executed Rust (differential-tested, not extracted;
    executed Rust = Lean remains 0/101). Nothing here proves
    stamina/per-cell load on real models, sustained-binding
    construct validity, or any general-intelligence claim;
    headline stays false. No sculpting leaf states chained-v5
    validity: binding stays 28/73, sculpting 28/73, 0/12.
-/

namespace ChainedDirect

/-- Rust `ALPHABET`. -/
def alphabet : List Char := ['.', '#', '+', 'o', 'x', '@', '%']

/-- Rust `M`. -/
def m : Nat := 7

/-- Rust `SIZES`. -/
def sizes : List Nat := [5, 9, 11]

/-- Rust `MIN_DEPTH`. -/
def minDepth : Nat := 3

/-- Rust `MAX_DEPTH`. -/
def maxDepth : Nat := 6

/-- Rust `Layer`. -/
structure Layer where
  baseOr : Nat
  baseOc : Nat
  baseOffset : Nat
  baseStep : Nat
  probes : (Nat × Nat) × (Nat × Nat)
deriving DecidableEq, Repr

/-- Rust `Coeffs`. -/
structure Coeffs where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
deriving DecidableEq, Repr

/-- Rust `Spec`. -/
structure Spec where
  n : Nat
  layers : List Layer
  coeffs : Coeffs
  q : Nat
  pi : List Nat
deriving DecidableEq, Repr

/-- Rust `gcd` loop, fuel form: each iteration replaces the
    second component `y` by `x % y < y`, so `y + 1` fuel always
    suffices for the Rust loop to reach `y = 0`. -/
def gcdFuel : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | _ + 1, x, 0 => x
  | f + 1, x, y + 1 => gcdFuel f (y + 1) (x % (y + 1))

/-- Rust `gcd(x, y)`. -/
def gcdR (x y : Nat) : Nat := gcdFuel (y + 1) x y

/-- A supplied `randbelow` stream: head is the next draw.
    Empty stream yields 0 (outside-model default; Rust's
    PyRandom never exhausts). -/
def takeDraw : List Nat → Nat × List Nat
  | [] => (0, [])
  | d :: rest => (d, rest)

/-- Param value after text parsing (boundary): absent,
    parsed, or unparsable. -/
inductive ParamVal where
  | absent
  | parsed (v : Nat)
  | unparsable
deriving DecidableEq, Repr

/-- Rust `parse_options` decision over parsed values.
    `unknown` is the `reject_unknown_params` outcome (boundary). -/
def parseOptions (unknown : Bool) (size depth : ParamVal) :
    Except String (Nat × Nat) :=
  if unknown then
    .error "unknown parameter for chained-nested-v5"
  else
    let sizeRes : Except String Nat := match size with
      | .absent => .ok 9
      | .unparsable => .error "size must be one of 5, 9, 11"
      | .parsed v =>
        if sizes.contains v then .ok v
        else .error ("size " ++ toString v ++ " not in {5, 9, 11}: only these sizes carry v5 attack evidence")
    let depthRes : Except String Nat := match depth with
      | .absent => .ok minDepth
      | .unparsable => .error s!"depth must be an integer in {minDepth}..={maxDepth}"
      | .parsed v =>
        if minDepth ≤ v ∧ v ≤ maxDepth then .ok v
        else .error s!"depth {v} out of range {minDepth}..={maxDepth}: depth below 3 is a single transition and cannot measure sustained binding"
    match sizeRes, depthRes with
    | .ok s, .ok d => .ok (s, d)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Coprime candidates Rust filters for `a` and `c`:
    `(1..n-1).filter(|x| gcd(x, n-1) == 1)`. -/
def coprimeCandidates (n : Nat) : List Nat :=
  (List.range (n - 1)).filter (fun x => 1 ≤ x ∧ gcdR x (n - 1) = 1)

/-- Rust `draw_coeffs` over a supplied draw stream, in the
    exact draw order: a (pick), b, c (pick), d, e (pick from
    [1,5]), f, g (pick from [1,2,3,4]), h. -/
def drawCoeffs (n : Nat) (draws : List Nat) : Coeffs × List Nat :=
  let coprime := coprimeCandidates n
  let pick := fun (values : List Nat) (ds : List Nat) =>
    let (i, ds') := takeDraw ds
    (values.getD i 0, ds')
  let (a, ds) := pick coprime draws
  let (b, ds) := takeDraw ds
  let (c, ds) := pick coprime ds
  let (d, ds) := takeDraw ds
  let (e, ds) := pick [1, 5] ds
  let (f, ds) := takeDraw ds
  let (g, ds) := pick [1, 2, 3, 4] ds
  let (h, ds) := takeDraw ds
  ({ a := a, b := b, c := c, d := d, e := e, f := f, g := g, h := h }, ds)

/-- Rust `derive`: derived (origin_r, origin_c, offset, step)
    from probe values v1, v2. Every component deranged. -/
def derive (n : Nat) (cf : Coeffs) (base : Layer) (v1 v2 : Nat) :
    Nat × Nat × Nat × Nat :=
  let b := v1 * m + v2
  ( (base.baseOr + 1 + (cf.a * b + cf.b) % (n - 1)) % n,
    (base.baseOc + 1 + (cf.c * v1 + cf.d) % (n - 1)) % n,
    (base.baseOffset + 1 + (cf.e * v2 + cf.f) % 6) % m,
    1 + (base.baseStep + (cf.g * b + cf.h) % 5) % 6 )

/-- Rust `coeffs_valid`. -/
def coeffsValid (n : Nat) (cf : Coeffs) : Bool :=
  decide (1 ≤ cf.a ∧ cf.a < n - 1 ∧ gcdR cf.a (n - 1) = 1 ∧
    cf.b < n - 1 ∧
    1 ≤ cf.c ∧ cf.c < n - 1 ∧ gcdR cf.c (n - 1) = 1 ∧
    cf.d < n - 1 ∧
    (cf.e = 1 ∨ cf.e = 5) ∧ cf.f < 6 ∧
    1 ≤ cf.g ∧ cf.g ≤ 4 ∧ cf.h < 5)

/-- All 49 probe pairs, Rust's `(0..M).flat_map(...)` order. -/
def probePairs : List (Nat × Nat) :=
  (List.range m).flatMap (fun v1 => (List.range m).map (fun v2 => (v1, v2)))

/-- Rust `derivation_injective`: for every layer, the 49
    derived parameter tuples are pairwise distinct
    (HashSet length 49 in Rust). -/
def nodupBool : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

def derivationInjective (spec : Spec) : Bool :=
  spec.layers.all (fun base =>
    nodupBool (probePairs.map
      (fun p => derive spec.n spec.coeffs base p.1 p.2)))

/-- One layer's draws in Rust `make_spec` order: first probe
    index, second probe raw index (shifted past first),
    base_or, base_oc, base_offset, base_step raw. -/
def drawLayer (n : Nat) (draws : List Nat) : Layer × List Nat :=
  let (first, ds) := takeDraw draws
  let (secondRaw, ds) := takeDraw ds
  let second := if first ≤ secondRaw then secondRaw + 1 else secondRaw
  let (baseOr, ds) := takeDraw ds
  let (baseOc, ds) := takeDraw ds
  let (baseOffset, ds) := takeDraw ds
  let (stepRaw, ds) := takeDraw ds
  ({ baseOr, baseOc, baseOffset,
     baseStep := 1 + stepRaw,
     probes := ((first / n, first % n), (second / n, second % n)) }, ds)

/-- Rust layer loop in `make_spec`. -/
def drawLayers : Nat → Nat → List Nat → List Layer × List Nat
  | _, 0, ds => ([], ds)
  | n, depth + 1, ds =>
    let (layer, ds') := drawLayer n ds
    let (rest, ds'') := drawLayers n depth ds'
    (layer :: rest, ds'')

/-- Fisher-Yates shuffle as in Rust `make_spec`:
    for i = n-1 down to 1, swap i with draw in 0..=i. -/
def swapAt (xs : List Nat) (i j : Nat) : List Nat :=
  xs.set i (xs.getD j 0) |>.set j (xs.getD i 0)

def shuffleFrom : List Nat → Nat → List Nat → List Nat × List Nat
  | perm, 0, ds => (perm, ds)
  | perm, i + 1, ds =>
    -- Rust iterates i = n-1, n-2, ..., 1; here the counter is
    -- the current i, recursing down. Called with i = n - 1.
    if i + 1 = 0 then (perm, ds)
    else
      let (j, ds') := takeDraw ds
      shuffleFrom (swapAt perm (i + 1) j) i ds'

/-- Deranged check: `perm.iter().enumerate().all(|(i,&v)| v != i)`. -/
def isDeranged (perm : List Nat) : Bool :=
  (List.range perm.length).all (fun i => perm.getD i 0 != i)

/-- Rust pi loop (fuel-bounded; see header boundary). -/
def drawPi : Nat → Nat → List Nat → List Nat × List Nat
  | _, 0, ds => ([], ds)
  | n, fuel + 1, ds =>
    let (perm, ds') := shuffleFrom (List.range n) (n - 1) ds
    if isDeranged perm then (perm, ds') else drawPi n fuel ds'

/-- Rust coefficient redraw loop in `make_spec`, fuel = the
    10000 attempt bound; on exhaustion Rust returns the last
    coeffs with q = 1 and identity pi (generate then refuses
    if still not injective). -/
def makeSpecLoop (n : Nat) (layers : List Layer) :
    Nat → Coeffs → List Nat → Spec
  | 0, coeffs, _ => { n := n, layers := layers, coeffs := coeffs, q := 1, pi := List.range n }
  | fuel + 1, coeffs, ds =>
    let spec : Spec := { n := n, layers := layers, coeffs := coeffs, q := 1, pi := List.range n }
    if derivationInjective spec then
      let (qRaw, ds') := takeDraw ds
      let (pi, _) := drawPi n 1000 ds'
      { spec with q := 1 + qRaw, pi }
    else
      let (coeffs', ds') := drawCoeffs n ds
      makeSpecLoop n layers fuel coeffs' ds'

/-- Rust `make_spec` over a supplied draw stream. The seed xor
    constant `0x434841494E454434` and PyRandom are the named
    boundary; draws arrive in randbelow order. -/
def seedXorConstant : Nat := 0x434841494E454434

def makeSpecOf (n depth : Nat) (draws : List Nat) : Spec :=
  let (layers, ds) := drawLayers n depth draws
  let (coeffs, ds') := drawCoeffs n ds
  makeSpecLoop n layers 10000 coeffs ds'

/-- Rust `grid`: internal cell (i,j) with x = (i + n - or) % n,
    y = (j + n - oc) % n, index
    (offset + step*x + y + q*((x*y) % n)) % 7;
    printed row i is internal row pi[i]. -/
def grid (spec : Spec) (originR originC offset step : Nat) :
    List (List Char) :=
  let n := spec.n
  let internal : List (List Char) := (List.range n).map (fun i =>
    let x := (i + n - originR) % n
    (List.range n).map (fun j =>
      let y := (j + n - originC) % n
      alphabet.getD ((offset + step * x + y + spec.q * ((x * y) % n)) % m) '?'))
  spec.pi.map (fun row => internal.getD row [])

/-- Symbol index of a cell, Rust's alphabet position lookup
    (`unwrap_or(0)`). -/
def symbolIndex (c : Char) : Nat :=
  if alphabet.contains c then alphabet.findIdx (· = c) else 0

/-- Rust `ideal_grids`: layer 0 uses base parameters; layer
    k >= 1 derives from probe cells of printed layer k-1
    (probes listed on layer k-1). -/
def idealGridsGo (spec : Spec) :
    List Layer → Option (List (List Char) × Layer) →
    List (List (List Char))
  | [], _ => []
  | base :: rest, none =>
    let g := grid spec base.baseOr base.baseOc base.baseOffset base.baseStep
    g :: idealGridsGo spec rest (some (g, base))
  | base :: rest, some (prev, prevLayer) =>
    let value := fun (cell : Nat × Nat) =>
      symbolIndex ((prev.getD cell.1 []).getD cell.2 '?')
    let p := derive spec.n spec.coeffs base
      (value prevLayer.probes.1) (value prevLayer.probes.2)
    let g := grid spec p.1 p.2.1 p.2.2.1 p.2.2.2
    g :: idealGridsGo spec rest (some (g, base))

def idealGrids (spec : Spec) : List (List (List Char)) :=
  idealGridsGo spec spec.layers none

/-- Ideal as lines: depth*n rows, no blank line between layers. -/
def idealLines (spec : Spec) : List String :=
  (idealGrids spec).flatMap (fun layer =>
    layer.map (fun row => String.ofList row))

/-- Rust `render_ideal`. -/
def renderIdeal (spec : Spec) : String :=
  String.intercalate "\n" (idealLines spec)

/-- Rust `{:?}` debug format of the pi list. -/
def piDebug (pi : List Nat) : String :=
  "[" ++ String.intercalate ", " (pi.map toString) ++ "]"

/-- Rust `render_prompt` lines, exact template. -/
def promptLines (spec : Spec) : List String :=
  let n := spec.n
  let cf := spec.coeffs
  let header : List String := [
    "CHAINED LAYERS V5",
    s!"grid: {n}x{n}",
    s!"alphabet: {String.ofList alphabet} (symbol indices 0 to {m - 1} in this order)",
    s!"depth: {spec.layers.length}",
    s!"rule: a layer with origin (or,oc), offset o, and step t first forms an internal grid: at internal cell (i,j), rows and columns numbered from 0, with x = ((i-or) mod n) and y = ((j-oc) mod n), the symbol index is (o + t*x + y + {spec.q}*((x*y) mod n)) mod {m}, where n is the grid size. The printed grid then reorders the internal rows: printed row i is internal row pi[i], where pi = {piDebug spec.pi} (0-based). Probe cells below use printed coordinates.",
    s!"derivation: layer 0 uses its base parameters exactly. For each layer k>=1, look at your own printed layer k-1 grid: let v1 and v2 be the symbol indices at layer k-1's two probe cells, in the order listed, and let B = v1*{m} + v2. Layer k uses origin ((base_or + 1 + (({cf.a}*B + {cf.b}) mod {n - 1})) mod n, (base_oc + 1 + (({cf.c}*v1 + {cf.d}) mod {n - 1})) mod n), offset (base_offset + 1 + (({cf.e}*v2 + {cf.f}) mod 6)) mod {m}, and step 1 + ((base_step + (({cf.g}*B + {cf.h}) mod 5)) mod 6), where base_or, base_oc, base_offset, base_step are layer k's listed base parameters. Solve the layers in order."
  ]
  let layerLines := (List.range spec.layers.length).map (fun k =>
    let base := spec.layers.getD k
      { baseOr := 0, baseOc := 0, baseOffset := 0, baseStep := 1,
        probes := ((0, 0), (0, 1)) }
    s!"layer {k}: base_or={base.baseOr} base_oc={base.baseOc} base_offset={base.baseOffset} base_step={base.baseStep} probes=({base.probes.1.1},{base.probes.1.2}) ({base.probes.2.1},{base.probes.2.2})")
  let outputLine :=
    s!"output: print {n * spec.layers.length} lines in total: layer 0 as {n} lines of {n} symbols with no spaces, then layer 1 the same way, and so on in order, with no blank line between layers. Print nothing else: no headings and no extra text. Blank lines or leading/trailing whitespace alone count only as a form defect, never as wrong content. Canonical skeleton (each <row> is one row of {n} symbols; the first {n} rows are layer 0, the next {n} are layer 1, and so on):"
  header ++ layerLines ++ [outputLine] ++
    List.replicate (n * spec.layers.length) "<row>"

/-- Rust `render_prompt`: lines joined, trailing newline. -/
def renderPrompt (spec : Spec) : String :=
  String.intercalate "\n" (promptLines spec) ++ "\n"

/-- Rust `parse_prompt` validation over extracted fields
    (extraction mechanics are the named boundary): grid size,
    depth, derivation moduli already folded into coeffs check,
    coefficient ranges, layer ranges, distinct probes, layer
    count = depth, q in 1..=6, pi deranged permutation. -/
def validateParsedFields (n depth : Nat) (cf : Coeffs)
    (layers : List Layer) (q : Nat) (pi : List Nat) :
    Except String Spec :=
  if ¬ sizes.contains n then
    .error ("grid size " ++ toString n ++ " not in {5, 9, 11}")
  else if ¬ (minDepth ≤ depth ∧ depth ≤ maxDepth) then
    .error s!"depth {depth} outside {minDepth}..={maxDepth}"
  else if ¬ coeffsValid n cf then
    .error "derivation coefficients outside v5 ranges"
  else if layers.any (fun l =>
      n ≤ l.baseOr ∨ n ≤ l.baseOc ∨ m ≤ l.baseOffset ∨
      ¬ (1 ≤ l.baseStep ∧ l.baseStep ≤ 6) ∨
      n ≤ l.probes.1.1 ∨ n ≤ l.probes.1.2 ∨
      n ≤ l.probes.2.1 ∨ n ≤ l.probes.2.2 ∨
      l.probes.1 = l.probes.2) then
    .error "layer line out of range"
  else if layers.length != depth then
    .error s!"prompt states depth {depth} but lists {layers.length} layers"
  else if ¬ (1 ≤ q ∧ q ≤ 6) then
    .error "coupling q outside 1..=6 or malformed"
  else if pi.length != n ∨
      ¬ List.Nodup pi ∨
      pi.any (fun v => n ≤ v) ∨
      ¬ isDeranged pi then
    .error "pi is not a deranged permutation"
  else
    .ok { n := n, layers := layers, coeffs := cf, q := q, pi := pi }

/-- Rust extension name / description / obligation strings. -/
def extensionName : String := "chained-nested-v5"

def description : String :=
  "prototype/diagnostic (headline=false, no real-model evidence yet): chained symbol layers depth 3-6 with per-task nonlinear coupling q*((x*y) mod n) and deranged row permutation stated in the prompt, each layer's origin/offset/step derived from probe cells of the solver's own previous printed layer through per-task random coefficients stated in the prompt; named row-pattern/template/arithmetic attackers are gate-rejected, stamina on real models unproven"

def uniquenessObligation : String :=
  "ideal is the deterministic function of the stated spec (base parameters, probe cells, stated random coefficients, coupling q in 1..=6, deranged row permutation pi) constructed with the task; certificate re-parses the prompt, re-renders it byte-for-byte and re-derives the ideal through a separate path; derivation (v1,v2)->params injective over all 49 probe pairs per layer and every derived component deranged vs base; depth>=3 only; prototype/diagnostic headline=false until real-model twin-arm evidence"

/-- Task record fields Rust `generate` assembles. -/
structure Task where
  extension : String
  seed : Nat
  prompt : String
  ideal : String
  unique : Bool
  metadata : List (String × String)
deriving DecidableEq, Repr

def metaGet (task : Task) (key : String) : Option String :=
  (task.metadata.find? (fun kv => kv.1 = key)).map Prod.snd

/-- Rust `generate` assembly from a constructed spec:
    refuses when derivation is not injective. -/
def generateOf (seed size depth : Nat) (spec : Spec) :
    Except String Task :=
  if ¬ derivationInjective spec then
    .error "could not draw injective derivation coefficients"
  else
    let cf := spec.coeffs
    .ok {
      extension := extensionName,
      seed,
      prompt := renderPrompt spec,
      ideal := renderIdeal spec,
      unique := true,
      metadata := [
        ("track", "chained-nested-v5"),
        ("headline", "false"),
        ("evidence_status", "prototype-diagnostic-no-real-model-evidence"),
        ("stamina_claim", "unproven-real-model"),
        ("row_pattern_shortcut",
          "named-row-pattern-attackers-gate-rejected-coupling-q-and-deranged-pi"),
        ("coupling_q", toString spec.q),
        ("row_permutation_pi", piDebug spec.pi),
        ("binding_claim", "sustained-binding-depth>=3"),
        ("size", toString size),
        ("depth", toString depth),
        ("coefficients",
          s!"a={cf.a} b={cf.b} c={cf.c} d={cf.d} e={cf.e} f={cf.f} g={cf.g} h={cf.h}")
      ]
    }

/-- Rust `verify_certificate` decision conjunction.
    `parsed` is the parse_prompt outcome (extraction boundary),
    `rawPrompt` the fairness-unwrapped prompt (boundary). -/
def verifyCertificate (task : Task) (size depth : Nat)
    (rawPrompt : String) (parsed : Option Spec) : Bool :=
  if ¬ task.unique ∨ task.extension != extensionName then false
  else match parsed with
    | none => false
    | some spec =>
      decide (spec.n = size ∧ spec.layers.length = depth) &&
      derivationInjective spec &&
      decide (renderPrompt spec = rawPrompt ∧
        renderIdeal spec = task.ideal ∧
        metaGet task "headline" = some "false" ∧
        metaGet task "evidence_status" =
          some "prototype-diagnostic-no-real-model-evidence" ∧
        metaGet task "stamina_claim" = some "unproven-real-model" ∧
        1 ≤ spec.q ∧ spec.q ≤ 6 ∧
        metaGet task "coupling_q" = some (toString spec.q)) &&
      (match metaGet task "row_pattern_shortcut" with
       | some label => label.startsWith "named-row-pattern-attackers"
       | none => false)

/-- Score record, f64 fields as exact Rat. -/
structure Score where
  verdict : Rat
  content : Rat
  form : Rat
  classification : String
deriving Repr

/-- Non-whitespace cells, Rust's
    `chars().filter(|c| !c.is_whitespace())`. -/
def cells (s : String) : List Char :=
  s.toList.filter (fun c => !c.isWhitespace)

/-- Rust `score` decision over the re-derived ideal.
    (Registry line-whitespace equivalence is applied on top,
    outside this segment.) -/
def scoreOf (ideal answer : String) : Score :=
  let exact := answer = ideal
  let idealCells := cells ideal
  let answerCells := cells answer
  let matchCount := (idealCells.zip answerCells).countP (fun p => p.1 = p.2)
  let denominator := max (max idealCells.length answerCells.length) 1
  let content : Rat := if exact then 1 else (matchCount : Rat) / denominator
  let form : Rat :=
    if exact then 1
    else if content = 1 then 99 / 100
    else content
  { verdict := if exact then 1 else 0,
    content,
    form,
    classification :=
      if exact then "chained_exact"
      else if content = 1 then "chained_content_perfect_form_defect"
      else if matchCount = 0 then "chained_all_cells_wrong"
      else s!"chained_partial_{matchCount}_of_{denominator}_cells" }

/-! ## Theorems -/

theorem alphabet_length : alphabet.length = m := rfl

theorem alphabet_nodup : List.Nodup alphabet := by decide

theorem sizes_exact : sizes = [5, 9, 11] := rfl

theorem depth_bounds : minDepth = 3 ∧ maxDepth = 6 := ⟨rfl, rfl⟩

theorem gcd_examples :
    gcdR 12 18 = 6 ∧ gcdR 7 0 = 7 ∧ gcdR 0 5 = 5 ∧
    gcdR 4 8 = 4 ∧ gcdR 10 8 = 2 := by decide

/-- General derangement step: shifting by 1..n-1 never
    returns to base. -/
theorem shift_deranged (n base s : Nat) (hn : 2 ≤ n)
    (hb : base < n) (hs1 : 1 ≤ s) (hs2 : s < n) :
    (base + s) % n ≠ base := by
  intro h
  have hq : (base + s) / n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]; omega
  have heq := Nat.div_add_mod (base + s) n
  rw [h] at heq
  generalize (base + s) / n = q at hq heq
  have hcases : q = 0 ∨ q = 1 := by omega
  rcases hcases with h0 | h0 <;> rw [h0] at heq <;> simp at heq <;> omega

/-- Derived origin row is deranged vs base (n ≥ 2). -/
theorem derive_origin_row_deranged (n : Nat) (cf : Coeffs)
    (base : Layer) (v1 v2 : Nat) (hn : 2 ≤ n) (hb : base.baseOr < n) :
    (derive n cf base v1 v2).1 ≠ base.baseOr := by
  unfold derive
  simp only []
  have h1 : 1 ≤ 1 + (cf.a * (v1 * m + v2) + cf.b) % (n - 1) := by omega
  have h2 : 1 + (cf.a * (v1 * m + v2) + cf.b) % (n - 1) < n := by
    have := Nat.mod_lt (cf.a * (v1 * m + v2) + cf.b) (by omega : 0 < n - 1)
    omega
  have := shift_deranged n base.baseOr
    (1 + (cf.a * (v1 * m + v2) + cf.b) % (n - 1)) hn hb h1 h2
  have heq : base.baseOr + 1 + (cf.a * (v1 * m + v2) + cf.b) % (n - 1)
      = base.baseOr + (1 + (cf.a * (v1 * m + v2) + cf.b) % (n - 1)) := by
    omega
  rw [heq]
  exact this

/-- Derived origin column is deranged vs base (n ≥ 2). -/
theorem derive_origin_col_deranged (n : Nat) (cf : Coeffs)
    (base : Layer) (v1 v2 : Nat) (hn : 2 ≤ n) (hb : base.baseOc < n) :
    (derive n cf base v1 v2).2.1 ≠ base.baseOc := by
  unfold derive
  have h1 : 1 ≤ 1 + (cf.c * v1 + cf.d) % (n - 1) := by omega
  have h2 : 1 + (cf.c * v1 + cf.d) % (n - 1) < n := by
    have := Nat.mod_lt (cf.c * v1 + cf.d) (by omega : 0 < n - 1)
    omega
  have := shift_deranged n base.baseOc
    (1 + (cf.c * v1 + cf.d) % (n - 1)) hn hb h1 h2
  have heq : base.baseOc + 1 + (cf.c * v1 + cf.d) % (n - 1)
      = base.baseOc + (1 + (cf.c * v1 + cf.d) % (n - 1)) := by omega
  rw [heq]
  exact this

/-- Derived offset is deranged vs base offset. -/
theorem derive_offset_deranged (n : Nat) (cf : Coeffs)
    (base : Layer) (v1 v2 : Nat) (hb : base.baseOffset < m) :
    (derive n cf base v1 v2).2.2.1 ≠ base.baseOffset := by
  unfold derive
  have h1 : 1 ≤ 1 + (cf.e * v2 + cf.f) % 6 := by omega
  have h2 : 1 + (cf.e * v2 + cf.f) % 6 < m := by
    have := Nat.mod_lt (cf.e * v2 + cf.f) (by decide : 0 < 6)
    unfold m at *; omega
  have := shift_deranged m base.baseOffset
    (1 + (cf.e * v2 + cf.f) % 6) (by decide) hb h1 h2
  have heq : base.baseOffset + 1 + (cf.e * v2 + cf.f) % 6
      = base.baseOffset + (1 + (cf.e * v2 + cf.f) % 6) := by omega
  rw [heq]
  exact this

/-- Derived step is in 1..=6 always. -/
theorem derive_step_range (n : Nat) (cf : Coeffs)
    (base : Layer) (v1 v2 : Nat) :
    1 ≤ (derive n cf base v1 v2).2.2.2 ∧
    (derive n cf base v1 v2).2.2.2 ≤ 6 := by
  show 1 ≤ 1 + (base.baseStep + (cf.g * (v1 * m + v2) + cf.h) % 5) % 6 ∧
    1 + (base.baseStep + (cf.g * (v1 * m + v2) + cf.h) % 5) % 6 ≤ 6
  have hlt := Nat.mod_lt (base.baseStep + (cf.g * (v1 * m + v2) + cf.h) % 5)
    (by decide : 0 < 6)
  omega

/-- Derived step is deranged vs base step (base in 1..=6):
    in step-index space the shift is 1..5 mod 6, never 0. -/
theorem derive_step_deranged (n : Nat) (cf : Coeffs)
    (base : Layer) (v1 v2 : Nat)
    (hb1 : 1 ≤ base.baseStep) (hb2 : base.baseStep ≤ 6) :
    (derive n cf base v1 v2).2.2.2 ≠ base.baseStep := by
  unfold derive
  intro h
  -- Work in index space: derived index (baseStep + t) % 6 with
  -- t = (g*B + h) % 5, so shift s = t + 1 in 1..5 against
  -- index baseStep - 1 in 0..5: (idx + s) % 6 ≠ idx.
  have ht : (cf.g * (v1 * m + v2) + cf.h) % 5 < 5 :=
    Nat.mod_lt _ (by decide)
  have hshift := shift_deranged 6 (base.baseStep - 1)
    ((cf.g * (v1 * m + v2) + cf.h) % 5 + 1) (by decide)
    (by omega) (by omega) (by omega)
  apply hshift
  have heq1 : base.baseStep - 1 + ((cf.g * (v1 * m + v2) + cf.h) % 5 + 1)
      = base.baseStep + (cf.g * (v1 * m + v2) + cf.h) % 5 := by omega
  rw [heq1]
  have h' : 1 + (base.baseStep + (cf.g * (v1 * m + v2) + cf.h) % 5) % 6
      = base.baseStep := h
  generalize (base.baseStep + (cf.g * (v1 * m + v2) + cf.h) % 5) % 6 = u at h'
  omega

/-- Derived origin/offset components are in range. -/
theorem derive_ranges (n : Nat) (cf : Coeffs) (base : Layer)
    (v1 v2 : Nat) (hn : 1 ≤ n) :
    (derive n cf base v1 v2).1 < n ∧
    (derive n cf base v1 v2).2.1 < n ∧
    (derive n cf base v1 v2).2.2.1 < m := by
  unfold derive
  refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  exact Nat.mod_lt _ (by decide)

theorem parse_options_defaults :
    parseOptions false .absent .absent = .ok (9, 3) := rfl

theorem parse_options_accepts :
    parseOptions false (.parsed 5) (.parsed 6) = .ok (5, 6) ∧
    parseOptions false (.parsed 11) (.parsed 3) = .ok (11, 3) :=
  ⟨rfl, rfl⟩

/-- Refutation: depth below 3 (single transition) and above 6
    are refused, never silently measured. -/
theorem parse_options_refutes_depth :
    (parseOptions false .absent (.parsed 2)).isOk = false ∧
    (parseOptions false .absent (.parsed 0)).isOk = false ∧
    (parseOptions false .absent (.parsed 7)).isOk = false := by decide

/-- Refutation: sizes outside {5,9,11} are refused. -/
theorem parse_options_refutes_size :
    (parseOptions false (.parsed 7) .absent).isOk = false ∧
    (parseOptions false (.parsed 4) .absent).isOk = false ∧
    (parseOptions false .unparsable .absent).isOk = false ∧
    (parseOptions true .absent .absent).isOk = false := by decide

theorem probe_pairs_count : probePairs.length = 49 := by decide

theorem probe_pairs_nodup : List.Nodup probePairs := by decide

/-- Injectivity means distinct probe pairs give distinct
    derived parameters, per layer. -/
theorem nodupBool_true_nodup :
    ∀ (l : List (Nat × Nat × Nat × Nat)), nodupBool l = true → List.Nodup l
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold nodupBool at h
    rw [Bool.and_eq_true] at h
    rw [List.nodup_cons]
    constructor
    · intro hmem
      have hcontains : xs.contains x = true :=
        List.contains_iff_mem.mpr hmem
      simp at h
      exact h.1 hmem
    · exact nodupBool_true_nodup xs h.2

theorem nodup_map_inj {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (l : List α), List.Nodup (l.map f) →
      ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, a, _, ha, _, _ => by cases ha
  | x :: l, h, a, b, ha, hb, heq => by
    rw [List.map_cons, List.nodup_cons] at h
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hb =>
        exfalso; exact h.1 (by rw [heq]; exact List.mem_map_of_mem hb)
    | tail _ ha =>
      cases hb with
      | head =>
        exfalso; exact h.1 (by rw [← heq]; exact List.mem_map_of_mem ha)
      | tail _ hb => exact nodup_map_inj f l h.2 a b ha hb heq

theorem derivation_injective_nodup (spec : Spec)
    (h : derivationInjective spec = true) (base : Layer)
    (hbase : base ∈ spec.layers) :
    List.Nodup (probePairs.map
      (fun p => derive spec.n spec.coeffs base p.1 p.2)) := by
  have h' : spec.layers.all (fun base =>
      nodupBool (probePairs.map
        (fun p => derive spec.n spec.coeffs base p.1 p.2))) = true := h
  have hbool : nodupBool (probePairs.map
      (fun p => derive spec.n spec.coeffs base p.1 p.2)) = true :=
    List.all_eq_true.mp h' base hbase
  exact nodupBool_true_nodup _ hbool

/-- Refutation: derivation is NOT injective for arbitrary
    coefficients — invalid coeffs collapse all 49 pairs.
    Injectivity is a checked property, not a free theorem. -/
theorem derivation_not_always_injective :
    derivationInjective
      { n := 5,
        layers := [{ baseOr := 0, baseOc := 0, baseOffset := 0,
                     baseStep := 1, probes := ((0, 0), (0, 1)) }],
        coeffs := { a := 0, b := 0, c := 0, d := 0,
                    e := 6, f := 0, g := 5, h := 0 },
        q := 1, pi := [1, 2, 3, 4, 0] } = false := by decide

/-- Refutation: coeffs_valid rejects e outside {1,5} and
    non-coprime a. -/
theorem coeffs_valid_refutes :
    coeffsValid 9 { a := 1, b := 0, c := 1, d := 0,
                    e := 2, f := 0, g := 1, h := 0 } = false ∧
    coeffsValid 9 { a := 2, b := 0, c := 1, d := 0,
                    e := 1, f := 0, g := 1, h := 0 } = false ∧
    coeffsValid 9 { a := 1, b := 0, c := 3, d := 0,
                    e := 5, f := 5, g := 4, h := 4 } = true := by decide

/-- Grid has pi.length rows; each printed row has n cells
    when pi entries are in range. -/
theorem grid_rows (spec : Spec) (or oc off st : Nat) :
    (grid spec or oc off st).length = spec.pi.length := by
  unfold grid
  simp

theorem grid_row_length (spec : Spec) (or oc off st : Nat)
    (row : List Char) (hrow : row ∈ grid spec or oc off st)
    (hpi : ∀ r ∈ spec.pi, r < spec.n) :
    row.length = spec.n := by
  unfold grid at hrow
  obtain ⟨r, hrpi, rfl⟩ := List.mem_map.mp hrow
  have hr : r < spec.n := hpi r hrpi
  have hlen : ((List.range spec.n).map (fun i =>
      let x := (i + spec.n - or) % spec.n
      (List.range spec.n).map (fun j =>
        let y := (j + spec.n - oc) % spec.n
        alphabet.getD ((off + st * x + y + spec.q * ((x * y) % spec.n)) % m)
          '?'))).length = spec.n := by simp
  rw [List.getD_eq_getElem?_getD]
  have hget : ((List.range spec.n).map (fun i =>
      let x := (i + spec.n - or) % spec.n
      (List.range spec.n).map (fun j =>
        let y := (j + spec.n - oc) % spec.n
        alphabet.getD ((off + st * x + y + spec.q * ((x * y) % spec.n)) % m)
          '?')))[r]? =
      some ((List.range spec.n).map (fun j =>
        let y := (j + spec.n - oc) % spec.n
        alphabet.getD
          ((off + st * ((r + spec.n - or) % spec.n) + y +
            spec.q * ((((r + spec.n - or) % spec.n) * y) % spec.n)) % m)
          '?')) := by
    rw [List.getElem?_map]
    simp [List.getElem?_range hr]
  rw [hget]
  simp

theorem ideal_grids_go_length (spec : Spec) :
    ∀ (layers : List Layer) (prev : Option (List (List Char) × Layer)),
      (idealGridsGo spec layers prev).length = layers.length
  | [], _ => rfl
  | base :: rest, none => by
    simp only [idealGridsGo, List.length_cons]
    rw [ideal_grids_go_length spec rest]
  | base :: rest, some _ => by
    simp only [idealGridsGo, List.length_cons]
    rw [ideal_grids_go_length spec rest]

theorem ideal_grids_length (spec : Spec) :
    (idealGrids spec).length = spec.layers.length :=
  ideal_grids_go_length spec spec.layers none

theorem prompt_lines_count (spec : Spec) :
    (promptLines spec).length
      = 7 + spec.layers.length + spec.n * spec.layers.length := by
  unfold promptLines
  simp [List.length_append, List.length_map, List.length_replicate]
  omega

theorem generate_refuses_noninjective (seed size depth : Nat)
    (spec : Spec) (h : derivationInjective spec = false) :
    (generateOf seed size depth spec).isOk = false := by
  unfold generateOf
  rw [ite_eq_left (by simp [h])]
  rfl

theorem generate_headline_false (seed size depth : Nat)
    (spec : Spec) (task : Task)
    (h : generateOf seed size depth spec = .ok task) :
    metaGet task "headline" = some "false" ∧ task.unique = true ∧
    task.extension = extensionName := by
  unfold generateOf at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl⟩

theorem verify_certificate_rejects_nonunique (task : Task)
    (size depth : Nat) (raw : String) (parsed : Option Spec)
    (h : task.unique = false) :
    verifyCertificate task size depth raw parsed = false := by
  unfold verifyCertificate
  rw [ite_eq_left (Or.inl (by simp [h]))]

theorem verify_certificate_rejects_unparsed (task : Task)
    (size depth : Nat) (raw : String)
    (hu : task.unique = true) (he : task.extension = extensionName) :
    verifyCertificate task size depth raw none = false := by
  unfold verifyCertificate
  rw [ite_eq_right (by simp [hu, he, extensionName])]

theorem score_exact (ideal : String) :
    (scoreOf ideal ideal).verdict = 1 ∧
    (scoreOf ideal ideal).content = 1 ∧
    (scoreOf ideal ideal).form = 1 ∧
    (scoreOf ideal ideal).classification = "chained_exact" := by
  unfold scoreOf
  simp

theorem score_nonexact_verdict_zero (ideal answer : String)
    (h : answer ≠ ideal) :
    (scoreOf ideal answer).verdict = 0 := by
  unfold scoreOf
  simp [h]

/-- Whitespace-only deviation: content perfect, form capped
    at 99/100, verdict 0 at branch level (registry equivalence
    lifts it outside this segment). -/
theorem score_whitespace_only (ideal answer : String)
    (h : answer ≠ ideal) (hcells : cells answer = cells ideal)
    (hne : (cells ideal).length ≠ 0) :
    (scoreOf ideal answer).content = 1 ∧
    (scoreOf ideal answer).form = 99 / 100 ∧
    (scoreOf ideal answer).classification
      = "chained_content_perfect_form_defect" := by
  have hmatchCount :
      ((cells ideal).zip (cells answer)).countP (fun p => p.1 = p.2)
        = (cells ideal).length := by
    rw [← hcells]
    generalize cells answer = cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp [List.zip_cons_cons, ih]
  unfold scoreOf
  have hden : max (max (cells ideal).length (cells answer).length) 1
      = (cells ideal).length := by
    rw [hcells]
    omega
  simp only [h, hmatchCount, hden]
  have hcontent : ((cells ideal).length : Rat) / (cells ideal).length = 1 := by
    show ((cells ideal).length : Rat) * ((cells ideal).length : Rat)⁻¹ = 1
    apply Rat.mul_inv_cancel
    exact_mod_cast hne
  simp [hcontent]

/-- Refutation: identity pi (not deranged) and q = 0 are
    rejected by parsed-field validation. -/
theorem validate_refutes_identity_pi_and_zero_q :
    (validateParsedFields 5 3
      { a := 1, b := 0, c := 1, d := 0, e := 1, f := 0, g := 1, h := 0 }
      (List.replicate 3
        { baseOr := 0, baseOc := 0, baseOffset := 0, baseStep := 1,
          probes := ((0, 0), (0, 1)) })
      1 [0, 1, 2, 3, 4]).isOk = false ∧
    (validateParsedFields 5 3
      { a := 1, b := 0, c := 1, d := 0, e := 1, f := 0, g := 1, h := 0 }
      (List.replicate 3
        { baseOr := 0, baseOc := 0, baseOffset := 0, baseStep := 1,
          probes := ((0, 0), (0, 1)) })
      0 [1, 2, 3, 4, 0]).isOk = false := by decide

/-- Parsed-field validation accepts a well-formed spec and
    returns it unchanged (round-trip at field level). -/
theorem validate_accepts_wellformed :
    validateParsedFields 5 3
      { a := 1, b := 0, c := 1, d := 0, e := 1, f := 0, g := 1, h := 0 }
      (List.replicate 3
        { baseOr := 0, baseOc := 0, baseOffset := 0, baseStep := 1,
          probes := ((0, 0), (0, 1)) })
      1 [1, 2, 3, 4, 0]
    = .ok { n := 5,
            layers := List.replicate 3
              { baseOr := 0, baseOc := 0, baseOffset := 0, baseStep := 1,
                probes := ((0, 0), (0, 1)) },
            coeffs := { a := 1, b := 0, c := 1, d := 0,
                        e := 1, f := 0, g := 1, h := 0 },
            q := 1, pi := [1, 2, 3, 4, 0] } := rfl

/-- Drawn layer probes are distinct cells: the second index
    is shifted past the first, and equal cells would give
    equal indices by division uniqueness. -/
theorem probes_distinct_of_shift (n first secondRaw : Nat) (_hn : 1 ≤ n) :
    (first / n, first % n) ≠
      ((if first ≤ secondRaw then secondRaw + 1 else secondRaw) / n,
       (if first ≤ secondRaw then secondRaw + 1 else secondRaw) % n) := by
  intro hcell
  have hsecond : (if first ≤ secondRaw then secondRaw + 1 else secondRaw)
      ≠ first := by
    by_cases hc : first ≤ secondRaw <;> simp [hc] <;> omega
  apply hsecond
  have hdiv : first / n
      = (if first ≤ secondRaw then secondRaw + 1 else secondRaw) / n :=
    congrArg Prod.fst hcell
  have hmod : first % n
      = (if first ≤ secondRaw then secondRaw + 1 else secondRaw) % n :=
    congrArg Prod.snd hcell
  calc (if first ≤ secondRaw then secondRaw + 1 else secondRaw)
      = n * ((if first ≤ secondRaw then secondRaw + 1 else secondRaw) / n)
        + (if first ≤ secondRaw then secondRaw + 1 else secondRaw) % n :=
        (Nat.div_add_mod _ n).symm
    _ = n * (first / n) + first % n := by rw [hdiv, hmod]
    _ = first := Nat.div_add_mod first n

theorem draw_layer_probes_distinct (n : Nat) (draws : List Nat)
    (hn : 1 ≤ n) :
    (drawLayer n draws).1.probes.1 ≠ (drawLayer n draws).1.probes.2 :=
  probes_distinct_of_shift n (takeDraw draws).1
    (takeDraw (takeDraw draws).2).1 hn

/-- Headline is false in every generated task: this branch
    never enters the fixed-ruler headline. -/
theorem headline_always_false (seed size depth : Nat) (spec : Spec)
    (task : Task) (h : generateOf seed size depth spec = .ok task) :
    metaGet task "headline" = some "false" :=
  (generate_headline_false seed size depth spec task h).1

#print axioms alphabet_length
#print axioms alphabet_nodup
#print axioms sizes_exact
#print axioms depth_bounds
#print axioms gcd_examples
#print axioms shift_deranged
#print axioms derive_origin_row_deranged
#print axioms derive_origin_col_deranged
#print axioms derive_offset_deranged
#print axioms derive_step_range
#print axioms derive_step_deranged
#print axioms derive_ranges
#print axioms parse_options_defaults
#print axioms parse_options_accepts
#print axioms parse_options_refutes_depth
#print axioms parse_options_refutes_size
#print axioms probe_pairs_count
#print axioms probe_pairs_nodup
#print axioms derivation_not_always_injective
#print axioms coeffs_valid_refutes
#print axioms grid_rows
#print axioms prompt_lines_count
#print axioms generate_refuses_noninjective
#print axioms generate_headline_false
#print axioms verify_certificate_rejects_nonunique
#print axioms verify_certificate_rejects_unparsed
#print axioms score_exact
#print axioms score_nonexact_verdict_zero
#print axioms score_whitespace_only
#print axioms validate_refutes_identity_pi_and_zero_q
#print axioms validate_accepts_wellformed
#print axioms derivation_injective_nodup
#print axioms grid_row_length
#print axioms ideal_grids_length
#print axioms draw_layer_probes_distinct
#print axioms nodupBool_true_nodup
#print axioms nodup_map_inj
#print axioms ideal_grids_go_length
#print axioms probes_distinct_of_shift
#print axioms headline_always_false

end ChainedDirect
