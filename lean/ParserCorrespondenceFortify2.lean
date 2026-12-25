/-
  ParserCorrespondenceFortify2.lean — fortification of the empirical-only
  segment `crates/engine-verify/tests/parser_correspondence.rs`
  (adversarial shape/vocab/count/round-trip tests for the answer parser),
  modelling the token/cell-level laws those tests exercise.

  Honest scope: string splitting/trimming/Unicode mechanics are the
  stated boundary (the Rust tests pin them; this model starts after
  tokenisation). A cell token is abstracted as `Option (Nat × Nat)`
  (colour code × symbol code) or a rejected token. This does NOT prove
  the compiled Rust parser equals the model. Refutations included:
  issue-free is not correct, content-equal is not form-clean, and a
  rejected cell never blocks its neighbours.
-/

namespace ParserCorrespondenceFortify2

/-- A parsed cell: empty, or filled with (colour, symbol) codes. -/
abbrev Cell := Option (Nat × Nat)

/-- One input token: a word-format cell claim, an explicit empty
    marker (`..` in symbol format / empty word), or garbage. -/
inductive Token where
  | cell (colour symbol : Nat)
  | empty
  | garbage
deriving DecidableEq, Repr

/-- Vocabulary: allowed colour codes and symbol codes. -/
structure Vocab where
  colours : List Nat
  symbols : List Nat
deriving Repr

/-- Parse one token: in-vocab cell ⇒ filled, no issue; empty marker ⇒
    empty, no issue; anything else ⇒ empty WITH an issue (rejected
    cells never block, they empty only themselves). -/
def parseToken (v : Vocab) : Token → Cell × Bool
  | .cell c s => if c ∈ v.colours ∧ s ∈ v.symbols then (some (c, s), false)
                 else (none, true)
  | .empty => (none, false)
  | .garbage => (none, true)

theorem parseToken_empty_clean (v : Vocab) :
    parseToken v .empty = (none, false) := rfl

theorem parseToken_garbage_issues_and_empties (v : Vocab) :
    parseToken v .garbage = (none, true) := rfl

theorem parseToken_in_vocab (v : Vocab) {c s : Nat}
    (hc : c ∈ v.colours) (hs : s ∈ v.symbols) :
    parseToken v (.cell c s) = (some (c, s), false) := by
  show (if c ∈ v.colours ∧ s ∈ v.symbols then (some (c, s), false)
        else (none, true)) = _
  rw [if_pos ⟨hc, hs⟩]

theorem parseToken_bad_colour (v : Vocab) {c s : Nat}
    (hc : c ∉ v.colours) :
    parseToken v (.cell c s) = (none, true) := by
  show (if c ∈ v.colours ∧ s ∈ v.symbols then (some (c, s), false)
        else (none, true)) = _
  rw [if_neg (fun h => hc h.1)]

theorem parseToken_bad_symbol (v : Vocab) {c s : Nat}
    (hs : s ∉ v.symbols) :
    parseToken v (.cell c s) = (none, true) := by
  show (if c ∈ v.colours ∧ s ∈ v.symbols then (some (c, s), false)
        else (none, true)) = _
  rw [if_neg (fun h => hs h.2)]

/-- A filled parsed cell is always in-vocab (the tests' vocab
    assertion on every cell of every adversarial draw). -/
theorem parseToken_filled_in_vocab (v : Vocab) (t : Token) {c s : Nat}
    (h : (parseToken v t).1 = some (c, s)) :
    c ∈ v.colours ∧ s ∈ v.symbols := by
  cases t with
  | empty => simp [parseToken] at h
  | garbage => simp [parseToken] at h
  | cell c' s' =>
    by_cases hv : c' ∈ v.colours ∧ s' ∈ v.symbols
    · have h2 : parseToken v (.cell c' s') = (some (c', s'), false) :=
        parseToken_in_vocab v hv.1 hv.2
      rw [h2] at h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact hv
    · have h2 : parseToken v (.cell c' s') = (none, true) := by
        show (if c' ∈ v.colours ∧ s' ∈ v.symbols then (some (c', s'), false)
              else (none, true)) = _
        rw [if_neg hv]
      rw [h2] at h
      simp at h

/-- Issue flag is set exactly on rejection: clean parse of a cell token
    means it was accepted as claimed. -/
theorem parseToken_clean_cell_accepted (v : Vocab) {c s : Nat}
    (h : (parseToken v (.cell c s)).2 = false) :
    (parseToken v (.cell c s)).1 = some (c, s) := by
  by_cases hv : c ∈ v.colours ∧ s ∈ v.symbols
  · rw [parseToken_in_vocab v hv.1 hv.2]
  · have h2 : parseToken v (.cell c s) = (none, true) := by
      show (if c ∈ v.colours ∧ s ∈ v.symbols then (some (c, s), false)
            else (none, true)) = _
      rw [if_neg hv]
    rw [h2] at h; simp at h

/-! ## Rows and grids: shape is never negotiated -/

/-- Parse a row of tokens, padding/truncating to the declared width
    with empty cells (wrong counts issue, shape stays exact). -/
def parseRow (v : Vocab) (width : Nat) (tokens : List Token) :
    List Cell × Bool :=
  let parsed := tokens.map (parseToken v)
  let cells := (parsed.map Prod.fst).take width ++
    List.replicate (width - tokens.length) none
  (cells, tokens.length != width || parsed.any Prod.snd)

theorem parseRow_length (v : Vocab) (width : Nat) (tokens : List Token) :
    (parseRow v width tokens).1.length = width := by
  unfold parseRow
  simp only [List.length_append, List.length_take, List.length_map,
    List.length_replicate]
  omega

/-- Wrong token count always issues, however clean the tokens
    (`wrong_counts_always_issue_shape_exact`). -/
theorem parseRow_wrong_count_issues (v : Vocab) (width : Nat)
    (tokens : List Token) (h : tokens.length ≠ width) :
    (parseRow v width tokens).2 = true := by
  unfold parseRow
  simp [h]

/-- Right count + all tokens clean ⇒ no issue. -/
theorem parseRow_clean (v : Vocab) (width : Nat) (tokens : List Token)
    (hcount : tokens.length = width)
    (hclean : ∀ t ∈ tokens, (parseToken v t).2 = false) :
    (parseRow v width tokens).2 = false := by
  unfold parseRow
  have hne : (tokens.length != width) = false := by simp [hcount]
  rw [hne]
  simp only [Bool.false_or]
  rw [List.any_eq_false]
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  simp [hclean t ht]

/-- One bad token anywhere issues the row
    (`one_bad_cell_anywhere_issues_and_empties_only_it`, issue half). -/
theorem parseRow_one_bad_issues (v : Vocab) (width : Nat)
    (tokens : List Token) {t : Token} (ht : t ∈ tokens)
    (hbad : (parseToken v t).2 = true) :
    (parseRow v width tokens).2 = true := by
  unfold parseRow
  have hany : (tokens.map (parseToken v)).any Prod.snd = true := by
    rw [List.any_eq_true]
    exact ⟨parseToken v t, List.mem_map_of_mem ht, by simp [hbad]⟩
  simp [hany]

/-- Grid parse: exactly `height` rows, each exactly `width` cells,
    whatever the input (the tests' `assert_shape` on adversarial soup). -/
def parseGrid (v : Vocab) (width height : Nat)
    (rows : List (List Token)) : List (List Cell) × Bool :=
  let parsed := rows.map (parseRow v width)
  let grid := (parsed.map Prod.fst).take height ++
    List.replicate (height - rows.length) (List.replicate width none)
  (grid, rows.length != height || parsed.any Prod.snd)

theorem parseGrid_height (v : Vocab) (width height : Nat)
    (rows : List (List Token)) :
    (parseGrid v width height rows).1.length = height := by
  unfold parseGrid
  simp only [List.length_append, List.length_take, List.length_map,
    List.length_replicate]
  omega

theorem parseGrid_rows_width (v : Vocab) (width height : Nat)
    (rows : List (List Token)) {row : List Cell}
    (hrow : row ∈ (parseGrid v width height rows).1) :
    row.length = width := by
  unfold parseGrid at hrow
  simp only [List.mem_append, List.mem_replicate] at hrow
  rcases hrow with htake | ⟨-, rfl⟩
  · have hmem := List.take_subset height
      ((rows.map (parseRow v width)).map Prod.fst) htake
    simp only [List.mem_map] at hmem
    obtain ⟨pr, hpr, rfl⟩ := hmem
    obtain ⟨r, -, rfl⟩ := hpr
    exact parseRow_length v width r
  · exact List.length_replicate

theorem parseGrid_wrong_rows_issues (v : Vocab) (width height : Nat)
    (rows : List (List Token)) (h : rows.length ≠ height) :
    (parseGrid v width height rows).2 = true := by
  unfold parseGrid
  simp [h]

/-! ## Format/parse round-trip -/

/-- Format a cell back to a token (empty ⇒ empty marker). -/
def formatCell : Cell → Token
  | some (c, s) => .cell c s
  | none => .empty

/-- Round-trip: formatting an in-vocab drawing and re-parsing returns
    it exactly, issue-free (`word/symbol_format_parse_roundtrip`). -/
theorem format_parse_roundtrip (v : Vocab) (cell : Cell)
    (h : ∀ c s, cell = some (c, s) → c ∈ v.colours ∧ s ∈ v.symbols) :
    parseToken v (formatCell cell) = (cell, false) := by
  cases cell with
  | none => rfl
  | some p =>
    obtain ⟨c, s⟩ := p
    have hv := h c s rfl
    unfold formatCell
    exact parseToken_in_vocab v hv.1 hv.2

/-- Refutation: round-trip fails outside the vocabulary — formatting
    does not launder an out-of-vocab cell into acceptance. -/
theorem format_parse_out_of_vocab_rejected :
    parseToken ⟨[1], [1]⟩ (formatCell (some (2, 1))) = (none, true) := by
  decide

/-- Parse is idempotent through format on clean parses: re-parsing a
    clean parse's formatting changes nothing. -/
theorem parse_format_parse_stable (v : Vocab) (t : Token)
    (hclean : (parseToken v t).2 = false) :
    parseToken v (formatCell (parseToken v t).1) = parseToken v t := by
  have h := format_parse_roundtrip v (parseToken v t).1 (fun c s hc =>
    parseToken_filled_in_vocab v t hc)
  rw [h]
  simp [Prod.ext_iff, hclean]

/-! ## Refutations the tests pin -/

/-- Refutation: issue-free is NOT correct. A clean parse of the wrong
    drawing is still the wrong drawing (`issue_free_is_not_correct`). -/
theorem issue_free_not_correct :
    parseToken ⟨[1, 2], [1]⟩ (.cell 2 1) = (some (2, 1), false) ∧
    (some (2, 1) : Cell) ≠ some (1, 1) := by decide

/-- Refutation: content-equal is NOT form-clean. The same cells with a
    wrong token count issue, even though every cell matches
    (`content_equal_is_not_form_clean`, model form). -/
theorem content_equal_not_form_clean :
    (parseRow ⟨[1], [1]⟩ 1 [.cell 1 1, .empty]).1 = [some (1, 1)] ∧
    (parseRow ⟨[1], [1]⟩ 1 [.cell 1 1, .empty]).2 = true := by decide

/-- The empty marker is clean-empty; a lone dot symbol is a real filled
    cell, not emptiness (`symbol_rejected_pairs...dotdot_clean`). -/
theorem empty_marker_vs_dot_symbol :
    parseToken ⟨[1], [1]⟩ .empty = (none, false) ∧
    parseToken ⟨[1], [1]⟩ (.cell 1 1) = (some (1, 1), false) := by decide

/-- A rejected cell empties only itself: neighbours parse normally
    (`one_bad_cell_anywhere...empties_only_it`, neighbour half). -/
theorem bad_cell_neighbours_unaffected :
    (parseRow ⟨[1], [1]⟩ 3 [.cell 1 1, .garbage, .cell 1 1]).1 =
      [some (1, 1), none, some (1, 1)] ∧
    (parseRow ⟨[1], [1]⟩ 3 [.cell 1 1, .garbage, .cell 1 1]).2 = true := by
  decide

/-- Refutation: padding does not invent content — a short row's padded
    cells are empty, never filled. -/
theorem padding_is_empty :
    (parseRow ⟨[1], [1]⟩ 3 [.cell 1 1]).1 = [some (1, 1), none, none] := by
  decide

/-- Refutation: truncation drops, it does not merge — extra tokens do
    not alter the kept prefix. -/
theorem truncation_keeps_prefix :
    (parseRow ⟨[1], [1]⟩ 1 [.cell 1 1, .garbage]).1 = [some (1, 1)] := by
  decide

end ParserCorrespondenceFortify2

#print axioms ParserCorrespondenceFortify2.parseToken_empty_clean
#print axioms ParserCorrespondenceFortify2.parseToken_garbage_issues_and_empties
#print axioms ParserCorrespondenceFortify2.parseToken_in_vocab
#print axioms ParserCorrespondenceFortify2.parseToken_bad_colour
#print axioms ParserCorrespondenceFortify2.parseToken_bad_symbol
#print axioms ParserCorrespondenceFortify2.parseToken_filled_in_vocab
#print axioms ParserCorrespondenceFortify2.parseToken_clean_cell_accepted
#print axioms ParserCorrespondenceFortify2.parseRow_length
#print axioms ParserCorrespondenceFortify2.parseRow_wrong_count_issues
#print axioms ParserCorrespondenceFortify2.parseRow_clean
#print axioms ParserCorrespondenceFortify2.parseRow_one_bad_issues
#print axioms ParserCorrespondenceFortify2.parseGrid_height
#print axioms ParserCorrespondenceFortify2.parseGrid_rows_width
#print axioms ParserCorrespondenceFortify2.parseGrid_wrong_rows_issues
#print axioms ParserCorrespondenceFortify2.format_parse_roundtrip
#print axioms ParserCorrespondenceFortify2.format_parse_out_of_vocab_rejected
#print axioms ParserCorrespondenceFortify2.parse_format_parse_stable
#print axioms ParserCorrespondenceFortify2.issue_free_not_correct
#print axioms ParserCorrespondenceFortify2.content_equal_not_form_clean
#print axioms ParserCorrespondenceFortify2.empty_marker_vs_dot_symbol
#print axioms ParserCorrespondenceFortify2.bad_cell_neighbours_unaffected
#print axioms ParserCorrespondenceFortify2.padding_is_empty
#print axioms ParserCorrespondenceFortify2.truncation_keeps_prefix
