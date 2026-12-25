/-
  GlyphDirect — direct Lean model of
  `crates/engine-extensions/src/glyph.rs` (Team4 next3,
  2026-12-24; partial -> direct upgrade).

  Step-for-step mirror of every item: `DISTRACTORS`,
  `GlyphOptions::parse` (unknown/duplicate/empty parameter
  rejection in the exact order of `extension.rs`
  `reject_unknown_params`, alphabet/mode validation, single
  non-whitespace ink/dot/empty symbols pairwise distinct, margin
  `usize` parse and `0..=6` range), `alphabet_letters`,
  `build_grid` (seed-derived margin and distractor rotation via
  the direct `PyRngDirect` model, glyph-box cell mapping,
  row-major distractor cycling), `GlyphDrawing::generate`
  (letter selection and alphabet membership, both prompt texts
  byte-for-byte including Rust `{:?}` debug rendering, metadata),
  `verify_certificate` (rebuild-and-bind), and `score` (exact
  verdict, ink/frame counting, extra-ink cancellation inside and
  outside the grid, whitespace-padding form cap `0.99`,
  glyph/frame classification).

  Declared boundaries, named exactly:
  * The canonical glyph tables (`arabic_glyphs`, `glyph_chars`,
    `glyph_rows` from `engine-text::semantic`, itself
    partial-model) are a parameter `Tables`; this file mirrors
    everything glyph.rs does with the tables, not the tables'
    contents.  The differential harness instantiates `Tables`
    with the executed Rust tables and compares prompts, ideals,
    certificates, and scores byte-for-byte.
  * `param` / `reject_unknown_params` / `ExtensionTask::meta`
    live in `extension.rs` (partial-model); they are mirrored
    here because glyph.rs's behaviour is defined through them,
    which does not upgrade extension.rs.
  * Scores are exact `Rat`; Rust returns `f64` quotients of the
    same small counts (and the literal `0.99`), so executed
    values differ from the exact rationals by at most f64
    rounding.  The differential check compares within `1e-12`.
  * Rust `{:?}` debug escaping is mirrored for printable
    characters and the named escapes; Unicode non-printable
    characters beyond the control ranges (format/unassigned)
    may render as `\u{...}` in Rust where the model keeps the
    character.  Differential rows cover letters, Arabic, symbols,
    and control characters.
  * Panic paths are modelled by their checked counterparts or a
    declared default: empty bitmap (`bitmap[0]`), empty alphabet
    letter choice (`choice_index(0)` asserts in Rust).  Neither
    occurs with the real tables; both are excluded from the
    differential set and named here.
  * Model != executed Rust (correspondence is
    differential-tested, not extracted; executed Rust = Lean
    remains 0 segments).
-/

import FairnessDirect
import HelpersDirect
import PyRngDirect
import RustCorrespondence

namespace GlyphDirect

open FairnessDirect (isWs trim rustLines joinStr findSub prefixOf)

/-- The semantic layer's canonical tables, as a parameter. -/
structure Tables where
  arabic : List String
  chars : List String
  rows : List (String × List String)
deriving DecidableEq, Repr

/-- Rust `ExtensionParams`. -/
abbrev Params := List (String × String)

/-- Rust `ExtensionTask` fields glyph.rs reads/writes. -/
structure Task where
  extension : String
  seed : UInt64
  params : Params
  prompt : String
  ideal : String
  unique : Bool
  metadata : List (String × String)
deriving DecidableEq, Repr

/-- Rust `ExtensionScore`, scores as exact rationals. -/
structure Score where
  verdict : Rat
  contentScore : Rat
  formScore : Rat
  classification : String
  decodedAnswer : Option String
deriving DecidableEq, Repr

/-- `DISTRACTORS`, in order. -/
def distractors : List Char :=
  ['_', '+', '-', '=', '~', '^', '<', '>', 'x', 'o', 'A', 'ب', 'Z', 'م']

/-! ## Rust debug rendering `{:?}` -/

/-- Lowercase hex without leading zeros (Rust `\u{...}`). -/
def hexNat : Nat → List Char
  | 0 => ['0']
  | n + 1 =>
    let rec go : Nat → List Char
      | 0 => []
      | m + 1 => go ((m + 1) / 16) ++ [HelpersDirect.hexDigit ((m + 1) % 16)]
    go (n + 1)

/-- One character under Rust `escape_debug` (declared boundary:
    Unicode non-printables beyond control ranges). -/
def escapeDebug (quote : Char) (c : Char) : List Char :=
  if c = '\t' then ['\\', 't']
  else if c = '\r' then ['\\', 'r']
  else if c = '\n' then ['\\', 'n']
  else if c = '\\' then ['\\', '\\']
  else if c = quote then ['\\', quote]
  else if c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat ≤ 0x9f) then
    ['\\', 'u', '{'] ++ hexNat c.toNat ++ ['}']
  else [c]

/-- Rust `{:?}` for `char`: single-quoted. -/
def debugChar (c : Char) : String :=
  String.ofList ('\'' :: escapeDebug '\'' c ++ ['\''])

/-- Rust `{:?}` for `str`: double-quoted. -/
def debugStr (s : String) : String :=
  String.ofList ('"' :: (s.toList.flatMap (escapeDebug '"')) ++ ['"'])

/-! ## Parameter lookup (extension.rs mirrors) -/

/-- `param`: first occurrence wins. -/
def param (params : Params) (key : String) : Option String :=
  (params.find? fun kv => kv.1 = key).map Prod.snd

/-- `reject_unknown_params`: empty key, then duplicate, then
    unknown, in parameter order. -/
def rejectUnknown (params : Params) (allowed : List String)
    (extension : String) : Except String Unit :=
  let rec go : List String → Params → Except String Unit
    | _, [] => .ok ()
    | seen, (key, _) :: rest =>
      if (trim key.toList).isEmpty then
        .error s!"empty parameter key for extension {debugStr extension}"
      else if seen.contains key then
        .error s!"duplicate parameter {debugStr key} for extension {debugStr extension}"
      else if !allowed.contains key then
        .error s!"unknown parameter {debugStr key} for extension {debugStr extension} (allowed: {String.intercalate ", " allowed})"
      else go (seen ++ [key]) rest
  go [] params

/-- `ExtensionTask::meta`: first occurrence wins. -/
def taskMeta (task : Task) (key : String) : Option String :=
  (task.metadata.find? fun kv => kv.1 = key).map Prod.snd

/-! ## Options parsing -/

/-- Parsed, validated glyph options. -/
structure Options where
  letter : Option String
  alphabet : String
  mode : String
  ink : Char
  dot : Char
  empty : Char
  margin : Option Nat
deriving DecidableEq, Repr

/-- Rust `usize::from_str`: optional `+`, digits, `u64` range. -/
def parseUsize (text : String) : Option Nat :=
  let chars := match text.toList with
    | '+' :: rest => rest
    | cs => cs
  if chars.isEmpty || !chars.all (fun c => '0' ≤ c && c ≤ '9') then none
  else
    let value := chars.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
    if value < 18446744073709551616 then some value else none

/-- `GlyphOptions::parse`, validation in Rust order. -/
def parseOptions (params : Params) : Except String Options := do
  rejectUnknown params
    ["letter", "alphabet", "mode", "ink", "dot", "empty", "margin"]
    "glyph-drawing"
  let alphabet := (param params "alphabet").getD "arabic"
  if !(alphabet = "arabic" || alphabet = "latin" ||
      alphabet = "digits" || alphabet = "any") then
    throw s!"unknown alphabet {debugStr alphabet} (expected arabic|latin|digits|any)"
  let mode := (param params "mode").getD "mixed-distract"
  if !(mode = "symbols" || mode = "mixed-distract") then
    throw s!"unknown mode {debugStr mode} (expected symbols|mixed-distract)"
  let single : String → Char → Except String Char := fun key default =>
    match param params key with
    | none => .ok default
    | some text =>
      match text.toList with
      | [c] => if isWs c then
          .error s!"{key} must be exactly one non-space character"
        else .ok c
      | _ => .error s!"{key} must be exactly one non-space character"
  let ink ← single "ink" '#'
  let dot ← single "dot" 'o'
  let empty ← single "empty" '.'
  if ink = dot || ink = empty || dot = empty then
    throw "ink, dot and empty symbols must be pairwise distinct"
  let margin : Option Nat ← match param params "margin" with
    | none => .ok none
    | some text =>
      match parseUsize text with
      | none => .error "margin must be an integer in 0..=6"
      | some m =>
        if m > 6 then .error s!"margin {m} out of range 0..=6"
        else .ok (some m)
  return {
    letter := param params "letter",
    alphabet, mode, ink, dot, empty, margin }

/-! ## Alphabet and bitmap lookup -/

/-- `glyph_rows`: first table match, never substitutes. -/
def glyphRows (tables : Tables) (letter : String) :
    Except String (List String) :=
  match tables.rows.find? fun kv => kv.1 = letter with
  | some (_, rows) => .ok rows
  | none => .error s!"no canonical glyph for {String.ofList (HelpersDirect.pyReprStr letter.toList)}"

/-- `alphabet_letters`. -/
def alphabetLetters (tables : Tables) (alphabet : String) : List String :=
  match alphabet with
  | "arabic" => tables.arabic
  | "latin" => tables.chars.filter fun c =>
      c.toList.all fun ch =>
        ('a' ≤ ch && ch ≤ 'z') || ('A' ≤ ch && ch ≤ 'Z')
  | "digits" => tables.chars.filter fun c =>
      c.toList.all fun ch => '0' ≤ ch && ch ≤ '9'
  | _ => tables.chars

/-! ## Grid construction -/

/-- `PyRandom::new(seed ^ const).choice_index(len)`; Rust asserts
    `len > 0` (declared panic boundary, model default `0`). -/
def choiceIndex (seed : UInt64) (salt : UInt64) (len : Nat) : Nat :=
  match PyRngDirect.choiceIndex (PyRngDirect.new (seed ^^^ salt)) len with
  | some (i, _) => i
  | none => 0

/-- Glyph box geometry `(x0, y0, width, height)`. -/
abbrev GlyphBox := Nat × Nat × Nat × Nat

/-- Background cells before `(x, y)` in row-major order: the
    `bg_index` counter of the Rust loop at that cell. -/
def bgIndexBefore (margin glyphW glyphH width x y : Nat) : Nat :=
  ((List.range y).map fun yy =>
    ((List.range width).filter fun xx =>
      !(margin ≤ xx && xx < margin + glyphW &&
        margin ≤ yy && yy < margin + glyphH)).length).sum +
  ((List.range x).filter fun xx =>
    !(margin ≤ xx && xx < margin + glyphW &&
      margin ≤ y && y < margin + glyphH)).length

/-- `build_grid`: ideal rows and glyph box. -/
def buildGrid (tables : Tables) (seed : UInt64) (options : Options)
    (letter : String) : Except String (List String × GlyphBox) := do
  let bitmap ← glyphRows tables letter
  let glyphH := bitmap.length
  let glyphW := (bitmap[0]?.map fun row => row.toList.length).getD 0
  let derivedMargin := 1 + choiceIndex seed 0x4D415247494E5F47 3
  let margin := if options.mode = "symbols" then 0
    else options.margin.getD derivedMargin
  let width := glyphW + 2 * margin
  let height := glyphH + 2 * margin
  let offset := choiceIndex seed 0x474C5950485F4452 distractors.length
  let rotated := distractors.drop offset ++ distractors.take offset
  let rows := (List.range height).map fun y =>
    String.ofList ((List.range width).map fun x =>
      if margin ≤ x && x < margin + glyphW &&
          margin ≤ y && y < margin + glyphH then
        let cell := ((bitmap[y - margin]?.map String.toList).getD [])[x - margin]?.getD '.'
        match cell with
        | '#' => options.ink
        | 'o' => options.dot
        | _ => options.empty
      else
        rotated[bgIndexBefore margin glyphW glyphH width x y %
          rotated.length]?.getD '_')
  return (rows, (margin, margin, glyphW, glyphH))

/-- The rotated distractor sequence stated in the prompt. -/
def distractorSequence (seed : UInt64) : String :=
  let offset := choiceIndex seed 0x474C5950485F4452 distractors.length
  String.ofList (distractors.drop offset ++ distractors.take offset)

/-! ## Generate / verify / score -/

def name : String := "glyph-drawing"

def description : String :=
  "draw a letter (e.g. Arabic ي) textually with symbols only, or inside a distracting mixed words+symbols composition verified as a whole"

def uniquenessObligation : String :=
  "the canonical glyph bitmap comes from the semantic layer's certified table and every grid cell is fixed by the stated conditions (ink, dots, empty box, deterministic distractor cycle), so exactly one grid — the constructed ideal — satisfies the whole composition and can score verdict 1"


/-- The two prompt texts of `generate`, byte-for-byte. -/
def promptFor (seed : UInt64) (options : Options) (letter : String)
    (bitmapText : String) (rows : List String) (box : GlyphBox) : String :=
  let (x0, y0, glyphW, glyphH) := box
  let width := (rows[0]?.map fun row => row.toList.length).getD 0
  let height := rows.length
  if options.mode = "symbols" then
    s!"Draw the letter {debugStr letter} textually using symbols only, exactly as a {glyphW}x{glyphH} grid of characters: {debugChar options.ink} for the letter body, {debugChar options.dot} for its dots (if any), {debugChar options.empty} for empty cells. The canonical bitmap (# body, o dots, . empty) is:\n{bitmapText}\nWrite exactly {glyphH} lines of {glyphW} characters, nothing else."
  else
    s!"Draw the letter {debugStr letter} textually inside a distracting composition, verified as one whole grid of {width} columns and {height} rows. The letter occupies the box starting at column {x0}, row {y0} (0-based), {glyphW} wide and {glyphH} tall: inside the box use {debugChar options.ink} for the letter body, {debugChar options.dot} for its dots (if any), {debugChar options.empty} for empty cells. The canonical bitmap (# body, o dots, . empty) is:\n{bitmapText}\n Every cell outside the box is filled, left to right and top to bottom, by cycling through this exact distractor sequence, repeating: {debugStr (distractorSequence seed)}. Write exactly {height} lines of {width} characters, nothing else."

/-- `GlyphDrawing::generate`. -/
def generate (tables : Tables) (seed : UInt64) (params : Params) :
    Except String Task := do
  let options ← parseOptions params
  let letter ← (match options.letter with
    | some letter => do
      let _ ← glyphRows tables letter
      if (trim letter.toList).isEmpty ||
          (options.alphabet != "any" &&
            !(alphabetLetters tables options.alphabet).contains letter) then
        throw s!"letter {debugStr letter} is not in alphabet {debugStr options.alphabet}"
      return letter
    | none =>
      let letters := alphabetLetters tables options.alphabet
      .ok (letters[choiceIndex seed 0x4C45545445525F50 letters.length]?.getD "")
    : Except String String)
  let (rows, (x0, y0, glyphW, glyphH)) ← buildGrid tables seed options letter
  let ideal := String.intercalate "\n" rows
  let width := (rows[0]?.map fun row => row.toList.length).getD 0
  let height := rows.length
  let bitmapText := String.intercalate "\n" (← glyphRows tables letter)
  let prompt := promptFor seed options letter bitmapText rows (x0, y0, glyphW, glyphH)
  return {
    extension := name,
    seed, params, prompt, ideal,
    unique := true,
    metadata := [
      ("letter", letter),
      ("alphabet", options.alphabet),
      ("mode", options.mode),
      ("width", toString width),
      ("height", toString height),
      ("glyph_box", s!"{x0},{y0},{glyphW},{glyphH}")] }

/-- `GlyphDrawing::verify_certificate`. -/
def verifyCertificate (tables : Tables) (task : Task) :
    Except String Bool := do
  if !task.unique || task.extension != name then
    return false
  let options ← parseOptions task.params
  let some letter := taskMeta task "letter" | return false
  if let some expected := options.letter then
    if letter != expected then
      return false
  let (rows, (x0, y0, glyphW, glyphH)) ←
    buildGrid tables task.seed options letter
  let width := (rows[0]?.map fun row => row.toList.length).getD 0
  let height := rows.length
  return task.ideal == String.intercalate "\n" rows &&
    taskMeta task "alphabet" == some options.alphabet &&
    taskMeta task "mode" == some options.mode &&
    taskMeta task "width" == some (toString width) &&
    taskMeta task "height" == some (toString height) &&
    taskMeta task "glyph_box" == some s!"{x0},{y0},{glyphW},{glyphH}" &&
    (findSub (debugStr letter).toList task.prompt.toList).isSome

/-- Indexed cells `(x, y, cell)` of a grid, row-major. -/
def indexedCells (rows : List (List Char)) : List (Nat × Nat × Char) :=
  rows.zipIdx.flatMap fun (row, y) =>
    row.zipIdx.map fun (c, x) => (x, y, c)


/-- Content score: correct ink minus extra/box ink, over ink total
    (`0` when there is no ink). -/
def contentOf (inkCorrect extraCells boxExtraInk inkTotal : Nat) : Rat :=
  if inkTotal = 0 then 0
  else ((inkCorrect - (extraCells + boxExtraInk) : Nat) : Rat) /
    (inkTotal : Rat)

/-- Form score: correct cells minus extra cells, over grid size,
    capped at `99/100` when content and raw form are both `1`
    (only whitespace padding reaches that branch non-exactly). -/
def formOf (allCorrect extraCells width height : Nat)
    (contentScore : Rat) : Rat :=
  let formRaw : Rat :=
    ((allCorrect - extraCells : Nat) : Rat) / ((width * height : Nat) : Rat)
  if contentScore = 1 && formRaw = 1 then 99 / 100 else formRaw

/-- `GlyphDrawing::score`. -/
def score (tables : Tables) (task : Task) (answer : String) :
    Except String Score := do
  let options ← parseOptions task.params
  let letter ← match taskMeta task "letter" with
    | some letter => .ok letter
    | none => .error "glyph-drawing task is missing letter metadata"
  let (idealRows, (x0, y0, glyphW, glyphH)) ←
    buildGrid tables task.seed options letter
  if answer = task.ideal then
    return {
      verdict := 1, contentScore := 1, formScore := 1,
      classification := "exact", decodedAnswer := some letter }
  let submitted := answer.toList.dropWhile (· = '\n') |>.reverse
    |>.dropWhile (· = '\n') |>.reverse
  let submittedRows := rustLines submitted
  let height := idealRows.length
  let width := (idealRows[0]?.map fun row => row.toList.length).getD 0
  let shapeOk := submittedRows.length = height &&
    submittedRows.all fun row => row.length = width
  let cellAt : Nat → Nat → Option Char := fun x y =>
    (submittedRows[y]?).bind fun row => row[x]?
  let extraCells := (indexedCells submittedRows).filter
    (fun (x, y, c) => (width ≤ x || height ≤ y) && !isWs c) |>.length
  let cells := indexedCells (idealRows.map String.toList)
  let inGlyph : Nat → Nat → Bool := fun x y =>
    x0 ≤ x && x < x0 + glyphW && y0 ≤ y && y < y0 + glyphH
  let correct : Nat × Nat × Char → Bool := fun (x, y, c) =>
    cellAt x y == some c
  let inkCells := cells.filter fun (x, y, c) =>
    inGlyph x y && c != options.empty
  let inkTotal := inkCells.length
  let inkCorrect := (inkCells.filter correct).length
  let frameCells := cells.filter fun (x, y, _) => !inGlyph x y
  let frameTotal := frameCells.length
  let frameCorrect := (frameCells.filter correct).length
  let allCorrect := (cells.filter correct).length
  let boxExtraInk := (cells.filter fun (x, y, c) =>
    inGlyph x y && c == options.empty && !correct (x, y, c)).length
  let contentScore : Rat :=
    contentOf inkCorrect extraCells boxExtraInk inkTotal
  let formScore : Rat :=
    formOf allCorrect extraCells width height contentScore
  let glyphRight := shapeOk && inkCorrect = inkTotal &&
    inkTotal > 0 && boxExtraInk = 0
  let frameRight := shapeOk && frameCorrect = frameTotal
  let classification :=
    if (trim submitted).isEmpty then "undecodable"
    else if glyphRight && !frameRight then "right_glyph_wrong_frame"
    else if frameRight && !glyphRight then "wrong_glyph_right_frame"
    else "both_wrong"
  return {
    verdict := 0, contentScore, formScore, classification,
    decodedAnswer := none }

/-! ## Theorems and refutations -/

theorem except_bind_eq_ok {α β : Type} {e : Except String α}
    {f : α → Except String β} {b : β} :
    (e >>= f) = .ok b ↔ ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error err =>
    constructor
    · intro h
      have hred : (Except.error err >>= f) = Except.error err := rfl
      rw [hred] at h
      simp at h
    · rintro ⟨a, h, -⟩
      simp at h
  | ok a =>
    constructor
    · intro h
      exact ⟨a, rfl, h⟩
    · rintro ⟨a', h, hf⟩
      simp only [Except.ok.injEq] at h
      subst h
      exact hf

theorem except_bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

theorem rat_div_le_one {a b : Rat} (hb : 0 < b) (h : a ≤ b) : a / b ≤ 1 := by
  rw [Rat.div_def]
  have hinv : (0:Rat) ≤ b⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hb)
  have hmul := Rat.mul_le_mul_of_nonneg_right h hinv
  have hcancel : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (Rat.ne_of_gt hb)
  rwa [hcancel] at hmul

theorem rat_div_lt_one {a b : Rat} (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [Rat.div_lt_iff hb]
  simpa using h



theorem param_first_wins (key v1 v2 : String) (rest : Params) :
    param ((key, v1) :: (key, v2) :: rest) key = some v1 := by
  unfold param
  simp

theorem parse_defaults :
    parseOptions [] = .ok {
      letter := none, alphabet := "arabic", mode := "mixed-distract",
      ink := '#', dot := 'o', empty := '.', margin := none } := by
  rfl

theorem refute_parse_duplicate_param :
    (parseOptions [("ink", "#"), ("ink", "o")]).isOk = false := by
  decide

theorem refute_parse_unknown_param :
    (parseOptions [("bogus", "1")]).isOk = false := by
  decide

theorem refute_parse_empty_key :
    (parseOptions [(" ", "1")]).isOk = false := by
  decide

theorem refute_parse_unknown_alphabet :
    parseOptions [("alphabet", "greek")] =
      .error "unknown alphabet \"greek\" (expected arabic|latin|digits|any)" := by
  rfl

theorem refute_parse_unknown_mode :
    parseOptions [("mode", "chaos")] =
      .error "unknown mode \"chaos\" (expected symbols|mixed-distract)" := by
  rfl

theorem refute_parse_ink_equals_empty :
    parseOptions [("ink", ".")] =
      .error "ink, dot and empty symbols must be pairwise distinct" := by
  rfl

theorem refute_parse_margin_too_large :
    parseOptions [("margin", "7")] =
      .error "margin 7 out of range 0..=6" := by
  rfl

theorem refute_parse_margin_not_integer :
    parseOptions [("margin", "999999999999999999999")] =
      .error "margin must be an integer in 0..=6" := by
  rfl

theorem refute_parse_multi_char_ink :
    (parseOptions [("ink", "€€")]).isOk = false := by
  decide

theorem parse_margin_plus_sign :
    (parseOptions [("margin", "+3")]).map Options.margin =
      .ok (some 3) := by
  rfl

theorem alphabet_letters_any (tables : Tables) :
    alphabetLetters tables "any" = tables.chars := rfl

theorem alphabet_letters_arabic (tables : Tables) :
    alphabetLetters tables "arabic" = tables.arabic := rfl

theorem alphabet_letters_latin_ascii (tables : Tables)
    (c : String) (h : c ∈ alphabetLetters tables "latin") :
    c ∈ tables.chars ∧
    c.toList.all (fun ch =>
      ('a' ≤ ch && ch ≤ 'z') || ('A' ≤ ch && ch ≤ 'Z')) = true := by
  unfold alphabetLetters at h
  exact List.mem_filter.mp h

theorem distractors_length : distractors.length = 14 := by decide

theorem distractor_sequence_length (seed : UInt64) :
    (distractorSequence seed).toList.length = 14 := by
  unfold distractorSequence
  rw [String.toList_ofList]
  have h : choiceIndex seed 0x474C5950485F4452 distractors.length ≤
      distractors.length := by
    unfold choiceIndex
    match hci : PyRngDirect.choiceIndex
        (PyRngDirect.new (seed ^^^ 0x474C5950485F4452))
        distractors.length with
    | none => simp
    | some (i, _) =>
      have hlt := PyRngDirect.choiceIndex_lt _ _ _ _ hci
      show i ≤ distractors.length
      omega
  have hlen : distractors.length = 14 := rfl
  rw [List.length_append, List.length_drop, List.length_take, hlen] at *
  omega

theorem build_grid_dimensions (tables : Tables) (seed : UInt64)
    (options : Options) (letter : String) (bitmap : List String)
    (hrows : glyphRows tables letter = .ok bitmap) :
    ∃ rows margin glyphW,
      buildGrid tables seed options letter =
        .ok (rows, (margin, margin, glyphW, bitmap.length)) ∧
      rows.length = bitmap.length + 2 * margin ∧
      ∀ row ∈ rows, row.toList.length = glyphW + 2 * margin := by
  unfold buildGrid
  rw [hrows]
  refine ⟨_, _, _, rfl, ?_, ?_⟩
  · simp
  · intro row hrow
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨y, _, rfl⟩ := hrow
    rw [String.toList_ofList, List.length_map, List.length_range]

theorem refute_symbols_mode_ignores_margin (tables : Tables)
    (seed : UInt64) (options : Options) (letter : String)
    (hmode : options.mode = "symbols") (bitmap : List String)
    (hrows : glyphRows tables letter = .ok bitmap)
    (rows : List String) (box : GlyphBox)
    (hgrid : buildGrid tables seed options letter = .ok (rows, box)) :
    box.1 = 0 ∧ box.2.1 = 0 := by
  unfold buildGrid at hgrid
  rw [hrows, hmode] at hgrid
  simp at hgrid
  obtain ⟨_, rfl⟩ := hgrid
  exact ⟨rfl, rfl⟩







theorem refute_verify_forged_unique (tables : Tables) (task : Task)
    (h : task.unique = false) :
    verifyCertificate tables task = .ok false := by
  unfold verifyCertificate
  simp only [h, Bool.not_false, Bool.true_or, ↓reduceIte]
  rfl



theorem content_of_bounds (inkCorrect extraCells boxExtraInk inkTotal : Nat)
    (h : inkCorrect ≤ inkTotal) :
    0 ≤ contentOf inkCorrect extraCells boxExtraInk inkTotal ∧
    contentOf inkCorrect extraCells boxExtraInk inkTotal ≤ 1 := by
  unfold contentOf
  by_cases htotal : inkTotal = 0
  · simp [htotal]
    grind
  · rw [ite_eq_right htotal]
    have hnum : inkCorrect - (extraCells + boxExtraInk) ≤ inkTotal := by omega
    have hden : (0 : Rat) < (inkTotal : Rat) := by
      exact_mod_cast Nat.pos_of_ne_zero htotal
    constructor
    · have hnn : (0 : Rat) ≤
          ((inkCorrect - (extraCells + boxExtraInk) : Nat) : Rat) := by
        exact_mod_cast Nat.zero_le _
      exact RustCorrespondence.rat_div_nonneg hnn hden
    · have hle : ((inkCorrect - (extraCells + boxExtraInk) : Nat) : Rat) ≤
          (inkTotal : Rat) := by exact_mod_cast hnum
      exact rat_div_le_one hden hle

theorem form_of_bounds (allCorrect extraCells width height : Nat)
    (contentScore : Rat) (h : allCorrect ≤ width * height) :
    0 ≤ formOf allCorrect extraCells width height contentScore ∧
    formOf allCorrect extraCells width height contentScore ≤ 1 := by
  unfold formOf
  by_cases hcap : contentScore = 1 &&
      ((allCorrect - extraCells : Nat) : Rat) /
        ((width * height : Nat) : Rat) = 1
  · rw [ite_eq_left hcap]
    constructor <;> grind
  · rw [ite_eq_right hcap]
    by_cases hsize : width * height = 0
    · simp [hsize]
      grind
    · have hnum : allCorrect - extraCells ≤ width * height := by omega
      have hden : (0 : Rat) < ((width * height : Nat) : Rat) := by
        exact_mod_cast Nat.pos_of_ne_zero hsize
      constructor
      · have hnn : (0 : Rat) ≤ ((allCorrect - extraCells : Nat) : Rat) := by
          exact_mod_cast Nat.zero_le _
        exact RustCorrespondence.rat_div_nonneg hnn hden
      · have hle : ((allCorrect - extraCells : Nat) : Rat) ≤
            ((width * height : Nat) : Rat) := by exact_mod_cast hnum
        exact rat_div_le_one hden hle

theorem refute_padding_form_one (allCorrect width height : Nat)
    (hraw : ((allCorrect - 0 : Nat) : Rat) /
      ((width * height : Nat) : Rat) = 1) :
    formOf allCorrect 0 width height 1 = 99 / 100 := by
  simp only [Nat.sub_zero] at hraw
  unfold formOf
  simp only [Nat.sub_zero]
  rw [ite_eq_left (by push_cast at hraw; simp [hraw])]

theorem refute_extra_ink_free (inkTotal extraCells : Nat)
    (htotal : 0 < inkTotal) (hextra : 0 < extraCells) :
    contentOf inkTotal extraCells 0 inkTotal < 1 := by
  unfold contentOf
  rw [ite_eq_right (by omega : inkTotal ≠ 0)]
  have hden : (0 : Rat) < (inkTotal : Rat) := by exact_mod_cast htotal
  have hnum : inkTotal - (extraCells + 0) < inkTotal := by omega
  have hlt : ((inkTotal - (extraCells + 0) : Nat) : Rat) <
      (inkTotal : Rat) := by exact_mod_cast hnum
  exact rat_div_lt_one hden hlt

theorem refute_box_ink_free (inkTotal boxExtraInk : Nat)
    (htotal : 0 < inkTotal) (hbox : 0 < boxExtraInk) :
    contentOf inkTotal 0 boxExtraInk inkTotal < 1 := by
  unfold contentOf
  rw [ite_eq_right (by omega : inkTotal ≠ 0)]
  have hden : (0 : Rat) < (inkTotal : Rat) := by exact_mod_cast htotal
  have hnum : inkTotal - (0 + boxExtraInk) < inkTotal := by omega
  have hlt : ((inkTotal - (0 + boxExtraInk) : Nat) : Rat) <
      (inkTotal : Rat) := by exact_mod_cast hnum
  exact rat_div_lt_one hden hlt

theorem content_of_no_ink (inkCorrect extraCells boxExtraInk : Nat) :
    contentOf inkCorrect extraCells boxExtraInk 0 = 0 := by
  unfold contentOf
  simp

theorem score_missing_letter (tables : Tables) (task : Task)
    (options : Options)
    (hparse : parseOptions task.params = .ok options)
    (hmeta : taskMeta task "letter" = none) (answer : String) :
    score tables task answer =
      .error "glyph-drawing task is missing letter metadata" := by
  unfold score
  rw [hparse, hmeta]
  rfl



theorem refute_debug_char_quote :
    debugChar '\'' = "'\\''" ∧ debugChar '"' = "'\"'" := by
  decide


#print axioms except_bind_eq_ok
#print axioms except_bind_ok
#print axioms rat_div_le_one
#print axioms rat_div_lt_one
#print axioms param_first_wins
#print axioms parse_defaults
#print axioms refute_parse_duplicate_param
#print axioms refute_parse_unknown_param
#print axioms refute_parse_empty_key
#print axioms refute_parse_unknown_alphabet
#print axioms refute_parse_unknown_mode
#print axioms refute_parse_ink_equals_empty
#print axioms refute_parse_margin_too_large
#print axioms refute_parse_margin_not_integer
#print axioms refute_parse_multi_char_ink
#print axioms parse_margin_plus_sign
#print axioms alphabet_letters_any
#print axioms alphabet_letters_arabic
#print axioms alphabet_letters_latin_ascii
#print axioms distractors_length
#print axioms distractor_sequence_length
#print axioms build_grid_dimensions
#print axioms refute_symbols_mode_ignores_margin
#print axioms refute_verify_forged_unique
#print axioms content_of_bounds
#print axioms form_of_bounds
#print axioms refute_padding_form_one
#print axioms refute_extra_ink_free
#print axioms refute_box_ink_free
#print axioms content_of_no_ink
#print axioms score_missing_letter
#print axioms refute_debug_char_quote

end GlyphDirect
