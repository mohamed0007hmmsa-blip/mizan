/-
  BlocksDirect — direct Lean model of
  `crates/engine-core/src/blocks.rs` (Team 3, 2026-12-23;
  partial -> direct upgrade).

  Step-for-step mirror of every public item: `COLORS`, `SYMBOLS`,
  `LETTERS`, `is_valid_token`, `MAX_DRAWING_CELLS`, `neighbours4`
  (i64-saturating), `Block::try_new`/`position`/`key`/`to_json`,
  `check_allocatable`, and `Drawing::try_new`/`try_empty`/
  `try_from_cells`/`at`/`filled_cells`/`n_filled`/
  `count_by_color`/`count_by_symbol`/`colors_used`/
  `symbols_used`/`is_symmetric`/`rows_as_text`/`to_json`,
  including validation order, exact error strings, corrupt
  hand-built drawings (public fields: shape disagreeing with
  width/height, blocks off their own position, invalid tokens
  accepted by `Drawing::try_new`), and fail-closed symmetry.

  Representation choices, named exactly:
  * Strings are `List Char` (codepoints). Rust `String` order
    (UTF-8 byte order) equals codepoint lexicographic order, so
    `BTreeSet` ordering in `colors_used`/`symbols_used` is
    modelled by codepoint-lex sorted-unique insertion.
  * `usize` coordinates/dimensions are `Nat`. The only place
    64-bit overflow is observable is `check_allocatable`'s
    `checked_mul`: overflow and `> MAX_DRAWING_CELLS` produce
    the identical error, and `MAX_DRAWING_CELLS` is far below
    `usize::MAX`, so the `Nat` product decides the same branch
    with the same message. Allocation itself (capacity, OOM)
    is not modelled; it is unobservable in results below the
    cap the Rust code itself enforces.
  * `py_repr_str` / `json_str` are parameters (`reprStr`,
    `jsonStr`): they live in `helpers.rs`, already direct-
    modelled as `HelpersDirect.pyReprStr` / `jsonStr`, and the
    differential checker instantiates this model with exactly
    those functions. No formatting behaviour is re-invented or
    left opaque here.
  * Panicking wrappers (`Block::new`, `Drawing::new`/`empty`/
    `from_cells`, `Drawing::at` outside) are modelled by their
    checked counterparts: `Except.error msg` / `none` is
    exactly the Rust panic path, with the same message where
    Rust has one (`at`'s message is `atPanicMsg` below).

  Correspondence evidence: differential check against executed
  Rust (exact counts in REPORT.md). This file does NOT prove
  compiled Rust = this model (executed-program gap 0/91).
-/

namespace BlocksDirect

/-- A Rust `String`, as its codepoint list. -/
abbrev Text := List Char

def textOf (s : String) : Text := s.toList

/-- `COLORS` palette. -/
def colors : List Text :=
  ["red", "blue", "green", "yellow", "orange", "purple", "black",
   "white"].map textOf

/-- `SYMBOLS` palette. -/
def symbols : List Text :=
  ["-", "*", "#", "+", "o", "/", "@", "~"].map textOf

/-- `LETTERS` palette. -/
def letters : List Text :=
  ["A", "B", "C", "D", "E", "F", "G", "H", "I", "J", "K", "L", "M",
   "N", "O", "P", "Q", "R", "S", "T", "U", "V", "W", "X", "Y",
   "Z"].map textOf

/-- `FORBIDDEN_IN_TOKEN`. -/
def forbiddenInToken : List Char :=
  [' ', '\t', '\n', '\r', '|', ';', ':', ',', '=']

/-- `is_valid_token`: non-empty, no forbidden character. Other
    Unicode whitespace is allowed, exactly as in Rust. -/
def isValidToken (token : Text) : Bool :=
  !token.isEmpty && !token.any (fun ch => forbiddenInToken.contains ch)

/-- `MAX_DRAWING_CELLS`. -/
def maxDrawingCells : Nat := 16777216

def i64Max : Int := 9223372036854775807
def i64Min : Int := -9223372036854775808

/-- `i64::saturating_add(1)` / `saturating_sub(1)` on in-range
    inputs, as clamping. -/
def satSucc (x : Int) : Int := min (x + 1) i64Max
def satPred (x : Int) : Int := max (x - 1) i64Min

/-- `neighbours4`, in Rust's order: right, left, down, up. -/
def neighbours4 (x y : Int) : List (Int × Int) :=
  [(satSucc x, y), (satPred x, y), (x, satSucc y), (x, satPred y)]

/-- `Block`: one cell, colour AND symbol, both content. -/
structure Block where
  x : Nat
  y : Nat
  color : Text
  symbol : Text
deriving DecidableEq, Repr

section Formatters
variable (reprStr jsonStr : Text → Text)

/-- `Block::try_new`: colour checked before symbol. -/
def blockTryNew (x y : Nat) (color symbol : Text) :
    Except Text Block :=
  if !isValidToken color then
    .error (textOf "invalid colour token " ++ reprStr color)
  else if !isValidToken symbol then
    .error (textOf "invalid symbol token " ++ reprStr symbol)
  else
    .ok ⟨x, y, color, symbol⟩

/-- `Block::to_json`, same keys, same order. -/
def blockToJson (b : Block) : Text :=
  textOf "{\"x\": " ++ textOf (toString b.x) ++
  textOf ", \"y\": " ++ textOf (toString b.y) ++
  textOf ", \"color\": " ++ jsonStr b.color ++
  textOf ", \"symbol\": " ++ jsonStr b.symbol ++ textOf "}"

end Formatters

/-- `Block::position`. -/
def blockPosition (b : Block) : Nat × Nat := (b.x, b.y)

/-- `Block::key`. -/
def blockKey (b : Block) : Nat × Nat × Text × Text :=
  (b.x, b.y, b.color, b.symbol)

/-- `check_allocatable`: zero width, then zero height, then the
    cell cap (overflow of the Rust `checked_mul` lands in the
    same error branch; see header). -/
def checkAllocatable (width height : Nat) : Except Text Unit :=
  if width = 0 then
    .error (textOf "width must be a positive integer, got " ++
      textOf (toString width))
  else if height = 0 then
    .error (textOf "height must be a positive integer, got " ++
      textOf (toString height))
  else if width * height ≤ maxDrawingCells then
    .ok ()
  else
    .error (textOf "drawing " ++ textOf (toString width) ++
      textOf "x" ++ textOf (toString height) ++
      textOf " exceeds " ++ textOf (toString maxDrawingCells) ++
      textOf " cells")

/-- `Drawing`: rectangular grid, `cells` rows of columns. -/
structure Drawing where
  width : Nat
  height : Nat
  cells : List (List (Option Block))
deriving DecidableEq, Repr

/-- Row check inside `Drawing::try_new`: row length first, then
    each filled block must report its own position. Token
    validity is deliberately NOT checked. Returns the first
    error, in Rust's scan order. -/
def checkRow (width y : Nat) : Nat → List (Option Block) →
    Option Text
  | _, [] => none
  | x, cell :: rest =>
    match cell with
    | some block =>
      if (block.x, block.y) != (x, y) then
        some (textOf "block at (" ++ textOf (toString x) ++
          textOf ", " ++ textOf (toString y) ++
          textOf ") reports position (" ++
          textOf (toString block.x) ++ textOf ", " ++
          textOf (toString block.y) ++ textOf ")")
      else checkRow width y (x + 1) rest
    | none => checkRow width y (x + 1) rest

/-- All rows of `Drawing::try_new`, in order. -/
def checkRows (width : Nat) : Nat → List (List (Option Block)) →
    Option Text
  | _, [] => none
  | y, row :: rest =>
    if row.length != width then
      some (textOf "row " ++ textOf (toString y) ++
        textOf " needs " ++ textOf (toString width) ++
        textOf " cells, got " ++ textOf (toString row.length))
    else
      match checkRow width y 0 row with
      | some e => some e
      | none => checkRows width (y + 1) rest

/-- `Drawing::try_new`, validation in Rust's exact order. -/
def drawingTryNew (width height : Nat)
    (cells : List (List (Option Block))) : Except Text Drawing :=
  if width = 0 then
    .error (textOf "width must be a positive integer, got " ++
      textOf (toString width))
  else if height = 0 then
    .error (textOf "height must be a positive integer, got " ++
      textOf (toString height))
  else if cells.length != height then
    .error (textOf "drawing needs " ++ textOf (toString height) ++
      textOf " rows, got " ++ textOf (toString cells.length))
  else
    match checkRows width 0 cells with
    | some e => .error e
    | none => .ok ⟨width, height, cells⟩

/-- `Drawing::try_empty`: cap decided before allocation. -/
def drawingTryEmpty (width height : Nat) : Except Text Drawing :=
  match checkAllocatable width height with
  | .error e => .error e
  | .ok () =>
    .ok ⟨width, height,
      List.replicate height (List.replicate width none)⟩

section FromCells
variable (reprStr : Text → Text)

/-- Insert the filled blocks of `Drawing::try_from_cells` in
    order: outside-grid error before duplicate error, per
    block, exactly as Rust. -/
def insertFilled (width height : Nat) :
    List (List (Option Block)) → List Block →
    Except Text (List (List (Option Block)))
  | grid, [] => .ok grid
  | grid, block :: rest =>
    if block.x ≥ width || block.y ≥ height then
      .error (textOf "block Block(x=" ++ textOf (toString block.x) ++
        textOf ", y=" ++ textOf (toString block.y) ++
        textOf ", color=" ++ reprStr block.color ++
        textOf ", symbol=" ++ reprStr block.symbol ++
        textOf ") is outside the grid")
    else if (grid[block.y]?.bind (fun row => row[block.x]?)).isSome
        && ((grid[block.y]?.bind (fun row => row[block.x]?)).getD
          none).isSome then
      .error (textOf "two blocks at (" ++ textOf (toString block.x) ++
        textOf ", " ++ textOf (toString block.y) ++ textOf ")")
    else
      let row := (grid[block.y]?).getD []
      insertFilled width height
        (grid.set block.y (row.set block.x (some block))) rest

/-- `Drawing::try_from_cells`. -/
def drawingTryFromCells (width height : Nat) (filled : List Block) :
    Except Text Drawing :=
  match checkAllocatable width height with
  | .error e => .error e
  | .ok () =>
    match insertFilled reprStr width height
        (List.replicate height (List.replicate width none)) filled with
    | .error e => .error e
    | .ok grid => drawingTryNew width height grid

end FromCells

/-- The exact Rust panic message of `Drawing::at` outside. -/
def atPanicMsg (x y : Nat) : Text :=
  textOf "cell (" ++ textOf (toString x) ++ textOf ", " ++
  textOf (toString y) ++ textOf ") is outside the grid"

/-- `Drawing::at`: `none` is the panic path (outside the
    declared grid, or a hand-built shape too short to hold the
    cell); `some cell` is the returned `Option<&Block>`. -/
def drawingAt (d : Drawing) (x y : Nat) : Option (Option Block) :=
  match d.cells[y]?.bind (fun row => row[x]?) with
  | some cell =>
    if x < d.width && y < d.height then some cell else none
  | none => none

/-- `Drawing::filled_cells`: row-major, stored cells verbatim
    even in a corrupt hand-built shape. -/
def filledCells (d : Drawing) : List Block :=
  d.cells.flatMap (fun row => row.filterMap id)

/-- `Drawing::n_filled`. -/
def nFilled (d : Drawing) : Nat :=
  (d.cells.map (fun row =>
    (row.filter (fun cell => cell.isSome)).length)).sum

/-- `Drawing::count_by_color`. -/
def countByColor (d : Drawing) (color : Text) : Nat :=
  (d.cells.flatMap id |>.filter (fun cell =>
    match cell with
    | some b => b.color == color
    | none => false)).length

/-- `Drawing::count_by_symbol`. -/
def countBySymbol (d : Drawing) (symbol : Text) : Nat :=
  (d.cells.flatMap id |>.filter (fun cell =>
    match cell with
    | some b => b.symbol == symbol
    | none => false)).length

/-- Codepoint-lexicographic `≤` on texts (= Rust `String`
    byte order for UTF-8). -/
def textLe : Text → Text → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if a.toNat = b.toNat then textLe as bs
    else false

/-- Insert into a sorted-unique list (the `BTreeSet` collect
    in `colors_used` / `symbols_used`). -/
def insertSortedUnique (t : Text) : List Text → List Text
  | [] => [t]
  | u :: rest =>
    if t = u then u :: rest
    else if textLe t u then t :: u :: rest
    else u :: insertSortedUnique t rest

/-- Sorted distinct values, `BTreeSet` order. -/
def sortedUnique (ts : List Text) : List Text :=
  ts.foldl (fun acc t => insertSortedUnique t acc) []

/-- `Drawing::colors_used`. -/
def colorsUsed (d : Drawing) : List Text :=
  sortedUnique ((filledCells d).map Block.color)

/-- `Drawing::symbols_used`. -/
def symbolsUsed (d : Drawing) : List Text :=
  sortedUnique ((filledCells d).map Block.symbol)

/-- One axis of `Drawing::is_symmetric` (`vertical` mirror
    x ↦ width-1-x, else horizontal y ↦ height-1-y), after the
    zero/shape gates. Empty cells impose nothing directly;
    filled-ness of mirrors is forced from the filled side. -/
def symmetricRow (d : Drawing) (vertical : Bool) (y : Nat) :
    Nat → List (Option Block) → Bool
  | _, [] => true
  | x, cell :: rest =>
    match cell with
    | none => symmetricRow d vertical y (x + 1) rest
    | some block =>
      if (block.x, block.y) != (x, y) then false
      else
        let mx := if vertical then d.width - 1 - x else x
        let my := if vertical then y else d.height - 1 - y
        match d.cells[my]?.bind (fun row => row[mx]?) with
        | some (some other) =>
          if (other.color, other.symbol) !=
              (block.color, block.symbol) then false
          else symmetricRow d vertical y (x + 1) rest
        | _ => false

def symmetricRows (d : Drawing) (vertical : Bool) : Nat →
    List (List (Option Block)) → Bool
  | _, [] => true
  | y, row :: rest =>
    symmetricRow d vertical y 0 row &&
    symmetricRows d vertical (y + 1) rest

/-- `Drawing::is_symmetric`: zero dimension, unknown axis,
    corrupt shape, off-position block — all `false`, never
    vacuous, never a panic. -/
def isSymmetricAxis (d : Drawing) (vertical : Bool) : Bool :=
  if d.cells.length != d.height ||
      d.cells.any (fun row => row.length != d.width) then false
  else symmetricRows d vertical 0 d.cells

def isSymmetric (d : Drawing) (axis : Text) : Bool :=
  if d.width = 0 || d.height = 0 then false
  else if axis = textOf "vertical" then isSymmetricAxis d true
  else if axis = textOf "horizontal" then isSymmetricAxis d false
  else if axis = textOf "both" then
    isSymmetricAxis d true && isSymmetricAxis d false
  else false

/-- Join texts with a separator (`Vec::join`). -/
def joinText (sep : Text) : List Text → Text
  | [] => []
  | [t] => t
  | t :: rest => t ++ sep ++ joinText sep rest

/-- `Drawing::rows_as_text`: `color=symbol` cells, `.` empty,
    comma-joined, verbatim even for corrupt tokens. -/
def rowsAsText (d : Drawing) : List Text :=
  d.cells.map (fun row =>
    joinText [','] (row.map (fun cell =>
      match cell with
      | some block => block.color ++ ['='] ++ block.symbol
      | none => ['.'])))

section DrawingJson
variable (jsonStr : Text → Text)

/-- `Drawing::to_json`, same keys, same order. -/
def drawingToJson (d : Drawing) : Text :=
  textOf "{\"width\": " ++ textOf (toString d.width) ++
  textOf ", \"height\": " ++ textOf (toString d.height) ++
  textOf ", \"cells\": [" ++
  joinText (textOf ", ")
    ((filledCells d).map (blockToJson jsonStr)) ++
  textOf "]}"

end DrawingJson

/-! ## Theorems -/

theorem colors_length : colors.length = 8 := rfl
theorem symbols_length : symbols.length = 8 := rfl
theorem letters_length : letters.length = 26 := rfl

theorem palette_tokens_valid :
    (colors ++ symbols ++ letters).all isValidToken = true := by
  decide

theorem isValidToken_empty : isValidToken [] = false := rfl

theorem isValidToken_iff (t : Text) :
    isValidToken t = true ↔
    t ≠ [] ∧ ∀ c ∈ t, c ∉ forbiddenInToken := by
  unfold isValidToken
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ht => by rw [ht] at h1; exact absurd h1 (by decide),
      fun c hc hcf => ?_⟩
    have hAny : t.any (fun ch => forbiddenInToken.contains ch) = true :=
      List.any_eq_true.mpr ⟨c, hc, by simpa [List.contains_iff_mem] using hcf⟩
    rw [hAny] at h2
    exact absurd h2 (by decide)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · cases t with
      | nil => exact absurd rfl h1
      | cons a as => rfl
    · cases hAny : t.any (fun ch => forbiddenInToken.contains ch) with
      | false => rfl
      | true =>
        obtain ⟨c, hc, hcf⟩ := List.any_eq_true.mp hAny
        exact absurd (h2 c hc (by simpa [List.contains_iff_mem] using hcf)) (by simp)

theorem forbidden_chars_invalid (c : Char)
    (h : c ∈ forbiddenInToken) (pre post : Text) :
    isValidToken (pre ++ c :: post) = false := by
  have hany : (pre ++ c :: post).any
      (fun ch => forbiddenInToken.contains ch) = true :=
    List.any_eq_true.mpr ⟨c, by simp, by simpa [List.contains_iff_mem] using h⟩
  unfold isValidToken
  rw [hany]
  simp

/-- Refutation: not all Unicode whitespace is forbidden — a
    non-breaking space (U+00A0) and vertical tab are valid
    token characters in Rust, by design. -/
theorem refute_all_whitespace_forbidden :
    isValidToken [Char.ofNat 0xA0] = true ∧
    isValidToken [Char.ofNat 0x0B] = true ∧
    isValidToken [' '] = false := by decide

/-- Refutation: `=` is not a usable symbol token even though
    it is the canonical-text separator. -/
theorem refute_equals_is_token :
    isValidToken ['='] = false ∧ ['='] ∉ symbols := by decide

theorem neighbours4_interior (x y : Int)
    (hx : i64Min < x ∧ x < i64Max)
    (hy : i64Min < y ∧ y < i64Max) :
    neighbours4 x y =
      [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)] := by
  have h1 : satSucc x = x + 1 := by
    unfold satSucc i64Max; unfold i64Max at hx; omega
  have h2 : satPred x = x - 1 := by
    unfold satPred i64Min; unfold i64Min at hx; omega
  have h3 : satSucc y = y + 1 := by
    unfold satSucc i64Max; unfold i64Max at hy; omega
  have h4 : satPred y = y - 1 := by
    unfold satPred i64Min; unfold i64Min at hy; omega
  simp [neighbours4, h1, h2, h3, h4]

/-- Refutation: neighbours saturate, they do not wrap — at
    `i64::MAX` the right neighbour is `i64::MAX` itself. -/
theorem refute_neighbours_wrap :
    neighbours4 i64Max i64Min =
      [(i64Max, i64Min), (i64Max - 1, i64Min),
       (i64Max, i64Min + 1), (i64Max, i64Min)] := by
  decide

theorem checkAllocatable_ok_iff (w h : Nat) :
    checkAllocatable w h = .ok () ↔
    0 < w ∧ 0 < h ∧ w * h ≤ maxDrawingCells := by
  unfold checkAllocatable
  by_cases hw : w = 0
  · simp [hw]
  · by_cases hh : h = 0
    · simp [hw, hh]
    · by_cases hc : w * h ≤ maxDrawingCells
      · simp [hw, hh, hc, Nat.pos_of_ne_zero hw, Nat.pos_of_ne_zero hh]
      · simp [hw, hh, hc]

theorem checkAllocatable_cap :
    checkAllocatable (maxDrawingCells + 1) 1 =
      .error (textOf "drawing 16777217x1 exceeds 16777216 cells") := rfl

theorem blockTryNew_ok_iff (reprStr : Text → Text) (x y : Nat)
    (color symbol : Text) :
    (∃ b, blockTryNew reprStr x y color symbol = .ok b) ↔
    isValidToken color = true ∧ isValidToken symbol = true := by
  unfold blockTryNew
  by_cases hc : isValidToken color <;> by_cases hs : isValidToken symbol <;>
    simp [hc, hs]

/-- Colour error precedes symbol error when both are invalid. -/
theorem blockTryNew_color_first (reprStr : Text → Text) (x y : Nat)
    (color symbol : Text) (hc : isValidToken color = false) :
    blockTryNew reprStr x y color symbol =
      .error (textOf "invalid colour token " ++ reprStr color) := by
  simp [blockTryNew, hc]

theorem drawingTryNew_zero_width (h : Nat)
    (cells : List (List (Option Block))) :
    drawingTryNew 0 h cells =
      .error (textOf "width must be a positive integer, got 0") := rfl

theorem drawingTryNew_row_count (w h : Nat) (hw : w ≠ 0) (hh : h ≠ 0)
    (cells : List (List (Option Block)))
    (hc : cells.length ≠ h) :
    drawingTryNew w h cells =
      .error (textOf "drawing needs " ++ textOf (toString h) ++
        textOf " rows, got " ++ textOf (toString cells.length)) := by
  simp [drawingTryNew, hw, hh, hc]

/-- Refutation: `Drawing::try_new` does NOT check token
    validity — a corrupt-token block at its own position is
    accepted (scorers charge it downstream). -/
theorem refute_drawing_checks_tokens :
    ∃ d, drawingTryNew 1 1 [[some ⟨0, 0, [], ['=']⟩]] = .ok d := by
  exact ⟨⟨1, 1, [[some ⟨0, 0, [], ['=']⟩]]⟩, rfl⟩

theorem drawingTryEmpty_shape (w h : Nat)
    (hw : 0 < w) (hh : 0 < h) (hc : w * h ≤ maxDrawingCells) :
    drawingTryEmpty w h =
      .ok ⟨w, h, List.replicate h (List.replicate w none)⟩ := by
  have hok : checkAllocatable w h = .ok () :=
    (checkAllocatable_ok_iff w h).mpr ⟨hw, hh, hc⟩
  simp [drawingTryEmpty, hok]

/-- Refutation: a duplicate cell is an error, and the
    outside-grid error for a later block never masks an
    earlier duplicate (scan order). -/
theorem refute_from_cells_last_wins (reprStr : Text → Text)
    (b1 b2 : Block) (h1 : b1.x = 0 ∧ b1.y = 0)
    (h2 : b2.x = 0 ∧ b2.y = 0) :
    drawingTryFromCells reprStr 2 2 [b1, b2] =
      .error (textOf "two blocks at (0, 0)") := by
  obtain ⟨hx1, hy1⟩ := h1; obtain ⟨hx2, hy2⟩ := h2
  simp only [drawingTryFromCells, insertFilled, checkAllocatable,
    maxDrawingCells, hx1, hy1, hx2, hy2]
  rfl

theorem drawingAt_outside (d : Drawing) (x y : Nat)
    (h : d.width ≤ x ∨ d.height ≤ y) :
    drawingAt d x y = none := by
  unfold drawingAt
  cases hc : d.cells[y]?.bind (fun row => row[x]?) with
  | none => rfl
  | some cell =>
    simp only []
    split
    · rename_i hlt
      simp at hlt
      omega
    · rfl

theorem nFilled_eq_filledCells_length (d : Drawing) :
    nFilled d = (filledCells d).length := by
  unfold nFilled filledCells
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro row hrow
  clear hrow d
  induction row with
  | nil => rfl
  | cons cell rest ih =>
    cases cell with
    | none => simpa using ih
    | some b => simp [ih]

theorem isSymmetric_unknown_axis (d : Drawing) (axis : Text)
    (h1 : axis ≠ textOf "vertical") (h2 : axis ≠ textOf "horizontal")
    (h3 : axis ≠ textOf "both") :
    isSymmetric d axis = false := by
  unfold isSymmetric
  by_cases hz : d.width = 0 || d.height = 0 <;> simp [hz, h1, h2, h3]

theorem isSymmetric_zero (axis : Text) :
    isSymmetric ⟨0, 0, []⟩ axis = false := rfl

theorem isSymmetric_both_iff (d : Drawing)
    (hw : d.width ≠ 0) (hh : d.height ≠ 0) :
    isSymmetric d (textOf "both") = true ↔
    isSymmetric d (textOf "vertical") = true ∧
    isSymmetric d (textOf "horizontal") = true := by
  unfold isSymmetric
  simp [hw, hh,
    show textOf "both" ≠ textOf "vertical" from by decide,
    show textOf "both" ≠ textOf "horizontal" from by decide,
    show textOf "horizontal" ≠ textOf "vertical" from by decide]

/-- Refutation: symmetry is not vacuous for a filled cell
    whose mirror is empty, and an all-empty positive drawing
    IS symmetric. -/
theorem refute_symmetry_ignores_empty_mirror :
    isSymmetric ⟨2, 1, [[some ⟨0, 0, textOf "red", ['*']⟩, none]]⟩
        (textOf "vertical") = false ∧
    isSymmetric ⟨2, 2, [[none, none], [none, none]]⟩
        (textOf "both") = true := by
  decide

/-- Refutation: `colors_used` is sorted, not insertion order. -/
theorem refute_colors_used_insertion_order :
    colorsUsed ⟨2, 1,
      [[some ⟨0, 0, textOf "red", ['*']⟩,
        some ⟨1, 0, textOf "blue", ['#']⟩]]⟩ =
      [textOf "blue", textOf "red"] := by
  decide

theorem rowsAsText_length (d : Drawing) :
    (rowsAsText d).length = d.cells.length := by
  simp [rowsAsText]

theorem drawingAt_inside_empty :
    drawingAt ⟨2, 1, [[none, none]]⟩ 1 0 = some none := rfl

theorem blockKey_injective (a b : Block)
    (h : blockKey a = blockKey b) : a = b := by
  obtain ⟨ax, ay, ac, as⟩ := a
  obtain ⟨bx, byy, bc, bs⟩ := b
  simp [blockKey] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem countByColor_example :
    countByColor ⟨3, 1,
      [[some ⟨0, 0, textOf "red", ['*']⟩, none,
        some ⟨2, 0, textOf "red", ['#']⟩]]⟩ (textOf "red") = 2 ∧
    nFilled ⟨3, 1,
      [[some ⟨0, 0, textOf "red", ['*']⟩, none,
        some ⟨2, 0, textOf "red", ['#']⟩]]⟩ = 2 := by
  decide

#print axioms colors_length
#print axioms symbols_length
#print axioms letters_length
#print axioms palette_tokens_valid
#print axioms isValidToken_empty
#print axioms isValidToken_iff
#print axioms forbidden_chars_invalid
#print axioms refute_all_whitespace_forbidden
#print axioms refute_equals_is_token
#print axioms neighbours4_interior
#print axioms refute_neighbours_wrap
#print axioms checkAllocatable_ok_iff
#print axioms checkAllocatable_cap
#print axioms blockTryNew_ok_iff
#print axioms blockTryNew_color_first
#print axioms drawingTryNew_zero_width
#print axioms drawingTryNew_row_count
#print axioms refute_drawing_checks_tokens
#print axioms drawingTryEmpty_shape
#print axioms refute_from_cells_last_wins
#print axioms drawingAt_outside
#print axioms nFilled_eq_filledCells_length
#print axioms isSymmetric_unknown_axis
#print axioms isSymmetric_zero
#print axioms isSymmetric_both_iff
#print axioms refute_symmetry_ignores_empty_mirror
#print axioms refute_colors_used_insertion_order
#print axioms rowsAsText_length
#print axioms drawingAt_inside_empty
#print axioms blockKey_injective
#print axioms countByColor_example

end BlocksDirect
