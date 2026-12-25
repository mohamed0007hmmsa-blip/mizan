/-
  HelpersDirect — direct Lean model of
  `crates/engine-core/src/helpers.rs` (Team 3, 2026-12-23;
  partial -> direct upgrade).

  Step-by-step mirror of every public function: `json_escape`,
  `json_str`, `py_repr_str`, `fnv1a`/`fnv1a_of`, `py_repr_str_list`,
  `py_repr_tuple`, `rule_int_param` (lookup + the `i64` parse it
  performs), `py_splitlines`, the decision half of `json_f64`, and
  (2026-12-24 completion, after the segment grew with canonical
  helpers and was demoted to partial) `finite_opt`,
  `json_opt_f64`, `json_f64_prec`, `json_opt_f64_prec`,
  `summary_f64`, `summary_f64_signed`, `fmt_f64`, and the full
  streaming `sha256_hex` (schedule, rounds, padding boundaries,
  wrapping bit length, hex rendering), `splitmix64_next`,
  `sentinel_token`, `argmax_f64` (tie/NaN-panic decisions),
  and the structure of `softmax_from_log_weights`/`entropy_nats`
  (`exp`/`ln` transcendental parameters).

  Declared opaque / not modelled, named exactly:
  * Finite `f64` formatting (`json_f64`/`fmt_f64` `Display`,
    `{:.prec$}`/`{:+.prec$}` precision forms): the model takes
    the formatted string as a parameter and proves the branch
    decision and non-finite marker (`null` vs `no_data`, never a
    bare `NaN`/`inf` token); `formatPrecRat` models the
    round-half-even precision form exactly for rationals equal
    to the `f64`. Exact finite formatting is matched
    differentially on a named finite set, not proven for all
    `f64`.
  * `rule_int_param` panic message construction: the model returns
    `Option Int`; `none` is exactly the Rust panic path (parse
    failure), `some v` the returned value. Message text is
    `py_repr_str` of the raw value, modelled above.
  * `py_repr_str` vs CPython: the Rust source itself declares it
    escapes only C0 controls and DEL, emitting other non-printables
    literally (712 CPython ranges not tabled in std). The model
    mirrors the Rust, and a refutation below pins the divergence
    from CPython repr for U+00A0 — this is a declared limit of the
    segment, not of the model.
  * Allocation/capacity behaviour: not modelled (unobservable in
    results).

  Correspondence evidence: differential check against executed Rust
  including exhaustive single-codepoint closure for `json_escape`
  and `py_repr_str` (exact counts in REPORT.md). This file does
  NOT prove compiled Rust = this model (executed-program gap 0/90).
-/

namespace HelpersDirect

/-- Lowercase hex digit, as in Rust `{:04x}` / `{:02x}`. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- `\u00xx` for `c < 0x20` (Rust `format!("\\u{:04x}", c as u32)`). -/
def unicodeEscape (c : Char) : List Char :=
  ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]

/-- `\xXX` for `c < 0x20` or `c = 0x7f` (Rust `format!("\\x{:02x}", ..)`). -/
def hexEscape (c : Char) : List Char :=
  ['\\', 'x', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]

def jsonEscapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else if c.toNat < 0x20 then unicodeEscape c
  else [c]

/-- `json_escape(s)` over the char list of `s`. -/
def jsonEscape (s : List Char) : List Char :=
  s.flatMap jsonEscapeChar

/-- `json_str(s)`. -/
def jsonStr (s : List Char) : List Char :=
  '"' :: jsonEscape s ++ ['"']

/-- Quote choice of `py_repr_str`: double quotes iff the string
    contains `'` and no `"`. -/
def pyQuote (s : List Char) : Char :=
  if '\'' ∈ s ∧ '"' ∉ s then '"' else '\''

def pyReprChar (quote c : Char) : List Char :=
  if c = quote then ['\\', c]
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else if c.toNat < 0x20 ∨ c.toNat = 0x7f then hexEscape c
  else [c]

/-- `py_repr_str(s)`. -/
def pyReprStr (s : List Char) : List Char :=
  let q := pyQuote s
  q :: s.flatMap (pyReprChar q) ++ [q]

/-- Join with `", "` (Rust `join(", ")`). -/
def joinComma : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: y :: rest => x ++ [',', ' '] ++ joinComma (y :: rest)

/-- `py_repr_str_list(items)`. -/
def pyReprStrList (items : List (List Char)) : List Char :=
  '[' :: joinComma (items.map pyReprStr) ++ [']']

/-- `py_repr_tuple(items)`, with one-element trailing comma. -/
def pyReprTuple (items : List (List Char)) : List Char :=
  let inner := items.map pyReprStr
  if inner.length = 1 then '(' :: joinComma inner ++ [',', ')']
  else '(' :: joinComma inner ++ [')']

/-- `fnv1a(text)`: FNV-1a 64 over the UTF-8 bytes. -/
def fnv1aBytes (bytes : List UInt8) : UInt64 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 0x00000100000001b3)
    0xcbf29ce484222325

def fnv1a (s : String) : UInt64 := fnv1aBytes s.toUTF8.data.toList

/-- The `json_f64` decision: non-finite renders `"null"`; finite
    renders the (opaque, differentially checked) Display string. -/
def jsonF64 (display : String) (isFinite : Bool) : String :=
  if isFinite then display else "null"

/-- Rust `str::parse::<i64>()` as used by `rule_int_param`:
    optional `+`/`-`, at least one ASCII digit, no spaces or
    underscores, value in `i64` range. `none` = Rust panic path. -/
def parseI64 (s : List Char) : Option Int :=
  let digitsValue : List Char → Option Nat
    | [] => none
    | cs =>
      if cs.all (fun c => '0' ≤ c ∧ c ≤ '9') then
        some (cs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)
      else none
  match s with
  | '+' :: rest =>
    match digitsValue rest with
    | some v => if v ≤ 9223372036854775807 then some (v : Int) else none
    | none => none
  | '-' :: rest =>
    match digitsValue rest with
    | some v => if v ≤ 9223372036854775808 then some (-(v : Int)) else none
    | none => none
  | _ =>
    match digitsValue s with
    | some v => if v ≤ 9223372036854775807 then some (v : Int) else none
    | none => none

/-- Unicode line boundaries recognised by `py_splitlines`
    (excluding `\r`, handled with `\r\n` pairing). -/
def isLineBoundary (c : Char) : Bool :=
  c = '\n' ∨ c = '\u000b' ∨ c = '\u000c' ∨ c = '\u001c' ∨ c = '\u001d'
    ∨ c = '\u001e' ∨ c = '\u0085' ∨ c = '\u2028' ∨ c = '\u2029'

/-- `py_splitlines(text)`, mirroring the Rust state machine:
    scan with current-line buffer and last-was-boundary flag,
    `\r\n` consumed as one boundary, trailing boundary produces
    no final empty line, empty text produces no lines. -/
def pySplitlines (text : List Char) : List (List Char) :=
  let rec go : List Char → List Char → List (List Char) → Bool →
      List (List Char) × List Char × Bool
    | [], cur, lines, lastB => (lines, cur, lastB)
    | '\r' :: '\n' :: rest, cur, lines, _ =>
      go rest [] (lines ++ [cur]) true
    | c :: rest, cur, lines, _ =>
      if isLineBoundary c ∨ c = '\r' then
        go rest [] (lines ++ [cur]) true
      else
        go rest (cur ++ [c]) lines false
  let (lines, cur, lastB) := go text [] [] false
  if !cur.isEmpty || (text.isEmpty && lines.isEmpty) then
    if !text.isEmpty then lines ++ [cur] else lines
  else if !lastB && !cur.isEmpty then lines ++ [cur]
  else lines

/-! ## Theorems -/

theorem jsonEscape_nil : jsonEscape [] = [] := rfl

theorem jsonEscape_length_ge (s : List Char) :
    s.length ≤ (jsonEscape s).length := by
  induction s with
  | nil => simp [jsonEscape]
  | cons c s ih =>
    have h1 : 1 ≤ (jsonEscapeChar c).length := by
      unfold jsonEscapeChar unicodeEscape
      by_cases h : c = '"' <;> simp [h]
      by_cases h : c = '\\' <;> simp [h]
      by_cases h : c = '\n' <;> simp [h]
      by_cases h : c = '\r' <;> simp [h]
      by_cases h : c = '\t' <;> simp [h]
      by_cases h : c.toNat < 0x20 <;> simp [h]
    simp [jsonEscape, List.length_flatMap] at *
    omega

/-- No raw control character survives `json_escape`: every output
    char is either `≥ 0x20` or part of an escape (all escape chars
    are printable ASCII). In particular no literal newline, tab,
    or NUL can appear inside a JSON string built by `json_str`. -/
theorem hexDigit_toNat_ge (n : Nat) (h : n < 16) :
    0x20 ≤ (hexDigit n).toNat := by
  unfold hexDigit
  by_cases hh : n < 10
  · simp only [hh, ite_true]
    have : (Char.ofNat (48 + n)).toNat = 48 + n := by
      have hv : (48 + n).isValidChar := by
        unfold Nat.isValidChar; omega
      unfold Char.ofNat Char.ofNatAux Char.toNat
      simp [hv]; omega
    omega
  · simp only [hh, ite_false]
    have : (Char.ofNat (87 + n)).toNat = 87 + n := by
      have hv : (87 + n).isValidChar := by
        unfold Nat.isValidChar; omega
      unfold Char.ofNat Char.ofNatAux Char.toNat
      simp [hv]; omega
    omega

theorem jsonEscape_no_control (s : List Char) (c : Char)
    (hc : c ∈ jsonEscape s) : 0x20 ≤ c.toNat := by
  unfold jsonEscape at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨d, _, hd⟩ := hc
  unfold jsonEscapeChar unicodeEscape at hd
  by_cases h1 : d = '"'
  · simp [h1] at hd; rcases hd with rfl | rfl <;> decide
  by_cases h2 : d = '\\'
  · simp [h2] at hd; rcases hd with rfl | rfl <;> decide
  by_cases h3 : d = '\n'
  · simp [h3] at hd; rcases hd with rfl | rfl <;> decide
  by_cases h4 : d = '\r'
  · simp [h4] at hd; rcases hd with rfl | rfl <;> decide
  by_cases h5 : d = '\t'
  · simp [h5] at hd; rcases hd with rfl | rfl <;> decide
  by_cases h6 : d.toNat < 0x20
  · simp only [h1, h2, h3, h4, h5, h6, ite_false, ite_true,
      List.mem_cons] at hd
    rcases hd with rfl | rfl | rfl | rfl | hd | hd
    · decide
    · decide
    · decide
    · decide
    · rw [hd]; exact hexDigit_toNat_ge _ (by omega)
    · rcases hd with hd | hd
      · rw [hd]; exact hexDigit_toNat_ge _ (Nat.mod_lt _ (by decide))
      · simp at hd
  · simp [h1, h2, h3, h4, h5, h6] at hd
    rw [hd]; omega

theorem jsonStr_quoted (s : List Char) :
    (jsonStr s).head? = some '"' ∧ (jsonStr s).getLast? = some '"' := by
  unfold jsonStr
  constructor
  · rfl
  · rw [List.getLast?_append]
    simp

theorem pyQuote_double_iff (s : List Char) :
    pyQuote s = '"' ↔ '\'' ∈ s ∧ '"' ∉ s := by
  unfold pyQuote
  by_cases h : '\'' ∈ s ∧ '"' ∉ s
  · simp [h]
  · simp [h]

theorem pyReprStr_quoted (s : List Char) :
    (pyReprStr s).head? = some (pyQuote s)
      ∧ (pyReprStr s).getLast? = some (pyQuote s) := by
  unfold pyReprStr
  constructor
  · rfl
  · rw [List.getLast?_append]
    simp

theorem pyReprStrList_nil : pyReprStrList [] = ['[', ']'] := rfl
theorem pyReprTuple_nil : pyReprTuple [] = ['(', ')'] := rfl
theorem pyReprTuple_one (x : List Char) :
    pyReprTuple [x] = '(' :: pyReprStr x ++ [',', ')'] := rfl

theorem fnv1aBytes_nil : fnv1aBytes [] = 0xcbf29ce484222325 := rfl

theorem fnv1a_empty : fnv1a "" = 0xcbf29ce484222325 := rfl

/-- Refutation: FNV-1a is order-sensitive (`"ab" ≠ "ba"`), so it
    cannot be replaced by any commutative byte aggregate. -/
theorem refute_fnv1a_order_insensitive :
    fnv1a "ab" ≠ fnv1a "ba" := by decide

/-- Refutation: `json_escape` is not length-preserving and not
    the identity on control characters. -/
theorem refute_jsonEscape_identity :
    jsonEscape ['\n'] ≠ ['\n'] ∧ jsonEscape ['\x01'] = ['\\', 'u', '0', '0', '0', '1'] := by
  decide

/-- Refutation: `py_repr_str` is not always single-quoted. -/
theorem refute_pyRepr_always_single :
    pyReprStr ['a', '\'', 'b'] = ['"', 'a', '\'', 'b', '"'] := by decide

/-- Refutation (declared segment limit): Rust `py_repr_str` emits
    U+00A0 literally, where CPython `repr` escapes it as `\xa0`.
    The model mirrors the Rust; equivalence with CPython repr is
    false in general and must not be claimed. -/
theorem refute_pyRepr_cpython_equiv :
    pyReprStr ['\u00a0'] = ['\'', '\u00a0', '\''] := by decide

/-- `json_f64` never emits a bare non-finite token. -/
theorem jsonF64_nonfinite (display : String) :
    jsonF64 display false = "null" := rfl

theorem refute_jsonF64_nan_token (display : String) :
    jsonF64 display false ≠ "NaN" ∧ jsonF64 display false ≠ "inf" := by
  simp [jsonF64]

theorem parseI64_examples :
    parseI64 ['4', '2'] = some 42
      ∧ parseI64 ['-', '7'] = some (-7)
      ∧ parseI64 ['+', '7'] = some 7
      ∧ parseI64 [] = none
      ∧ parseI64 [' '] = none
      ∧ parseI64 ['4', ' '] = none
      ∧ parseI64 ['4', '_', '2'] = none
      ∧ parseI64 ['-'] = none := by decide

/-- `parseI64` success implies the value is in `i64` range —
    the exact condition under which Rust does not panic. -/
theorem parseI64_range (s : List Char) (v : Int)
    (h : parseI64 s = some v) :
    -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807 := by
  unfold parseI64 at h
  match s with
  | '+' :: rest =>
    simp only [] at h
    split at h
    · split at h
      · simp at h; omega
      · simp at h
    · simp at h
  | '-' :: rest =>
    simp only [] at h
    split at h
    · split at h
      · simp at h; omega
      · simp at h
    · simp at h
  | [] =>
    simp at h
  | c :: rest =>
    -- c is neither '+' nor '-' here only if the match fell through;
    -- handle by cases on c
    by_cases hc : c = '+'
    · subst hc; simp at h
      split at h
      · split at h
        · simp at h; omega
        · simp at h
      · simp at h
    · by_cases hc2 : c = '-'
      · subst hc2; simp at h
        split at h
        · split at h
          · simp at h; omega
          · simp at h
        · simp at h
      · simp [hc, hc2] at h
        split at h
        · split at h
          · simp at h; omega
          · simp at h
        · simp at h

theorem pySplitlines_empty : pySplitlines [] = [] := rfl
theorem pySplitlines_trailing : pySplitlines ['a', '\n'] = [['a']] := by decide
theorem pySplitlines_crlf :
    pySplitlines ['a', '\r', '\n', 'b', '\r', 'c'] = [['a'], ['b'], ['c']] := by
  decide

/-- Refutation: splitlines is not `split('\n')` — a trailing
    boundary yields no final empty line, and `\r\n` is one
    boundary, not two. -/
theorem refute_splitlines_naive :
    pySplitlines ['a', '\n'] ≠ [['a'], []]
      ∧ pySplitlines ['\r', '\n'] = [[]] := by decide

/-- `json_escape` is a per-character map: appends distribute.
    Together with exhaustive single-codepoint differential closure
    (1,112,064/1,112,064 Unicode scalar values, REPORT.md), this
    closes the whole string domain for `json_escape` up to the
    64-bit hash used in checking. -/
theorem jsonEscape_append (a b : List Char) :
    jsonEscape (a ++ b) = jsonEscape a ++ jsonEscape b := by
  unfold jsonEscape
  rw [List.flatMap_append]

/-- The body of `py_repr_str` is a per-character map once the
    quote is fixed; the quote depends only on presence of `'`
    and `"` (`pyQuote_double_iff`). -/
theorem pyReprBody_append (q : Char) (a b : List Char) :
    (a ++ b).flatMap (pyReprChar q)
      = a.flatMap (pyReprChar q) ++ b.flatMap (pyReprChar q) := by
  rw [List.flatMap_append]


/-- `fnv1a(text)` is `fnv1a_of(text.bytes())`: the byte loop is
    the single definition (`fnv1aBytes` here). -/
theorem fnv1a_eq_bytes (s : String) :
    fnv1a s = fnv1aBytes s.toUTF8.data.toList := rfl


/-! ## Canonical renderer family (2026-12-24 direct completion)

The helpers added when this segment grew 257 -> 538 lines:
`finite_opt`, `json_opt_f64`, `json_f64_prec`,
`json_opt_f64_prec`, `summary_f64`, `summary_f64_signed`,
`fmt_f64`, `sha256_hex`, and `rule_int_param` as a whole
(lookup + parse). Same declared boundary as `json_f64`: the
finite `f64` formatting itself (`Display` / `{:.prec$}`) is
taken as a parameter string; the branch decision and the
non-finite marker are modelled exactly, and the formatting is
matched differentially. `formatPrecRat` additionally models
fixed-precision rounding (round-half-even on the exact value)
for exact rationals, which is the Rust behaviour whenever the
rational equals the `f64` exactly (denominator a power of two
within range); decimal inputs that are not exact in binary
(e.g. 9.995) are outside that claim and are not used. -/

/-- `finite_opt(has_data, v)`: `some v` iff data exists and `v`
    is finite. `isFinite` is the `v.is_finite()` decision. -/
def finiteOpt {α : Type} (hasData isFinite : Bool) (v : α) : Option α :=
  if hasData && isFinite then some v else none

theorem finiteOpt_some_iff {α : Type} (hasData isFinite : Bool) (v w : α) :
    finiteOpt hasData isFinite v = some w ↔
      hasData = true ∧ isFinite = true ∧ v = w := by
  unfold finiteOpt
  cases hasData <;> cases isFinite <;> simp

/-- Refutation: empty evidence is not a measured zero, and a
    non-finite value with data is not a measurement either. -/
theorem refute_finiteOpt_empty_is_zero :
    finiteOpt false true (0 : Int) = none
      ∧ finiteOpt true false (0 : Int) = none := by decide

/-- `json_opt_f64(v)`: `none` renders `null`, exactly like a
    non-finite `some`. The pair is (Display string, is_finite). -/
def jsonOptF64 : Option (String × Bool) → String
  | none => "null"
  | some (display, isFinite) => jsonF64 display isFinite

/-- `json_f64_prec(x, prec)`: finite keeps the `{:.prec$}` form
    (parameter), non-finite renders `null`. -/
def jsonF64Prec (formatted : String) (isFinite : Bool) : String :=
  jsonF64 formatted isFinite

/-- `json_opt_f64_prec(v, prec)`. -/
def jsonOptF64Prec : Option (String × Bool) → String
  | none => "null"
  | some (formatted, isFinite) => jsonF64Prec formatted isFinite

/-- `summary_f64(x, prec)`: like `json_f64_prec` but the
    non-finite marker is `no_data`, not `null`. -/
def summaryF64 (formatted : String) (isFinite : Bool) : String :=
  if isFinite then formatted else "no_data"

/-- `summary_f64_signed(x, prec)`: `formatted` is the
    `{:+.prec$}` form (explicit sign), marker as `summary_f64`. -/
def summaryF64Signed (formatted : String) (isFinite : Bool) : String :=
  summaryF64 formatted isFinite

theorem summaryF64_nonfinite (formatted : String) :
    summaryF64 formatted false = "no_data"
      ∧ summaryF64Signed formatted false = "no_data" := ⟨rfl, rfl⟩

/-- Refutation: the two non-finite markers are distinct and
    load-bearing; unifying summary into JSON form would rewrite
    pinned outputs. -/
theorem refute_summary_json_marker_unified (formatted : String) :
    summaryF64 formatted false ≠ jsonF64Prec formatted false
      ∧ jsonOptF64 none = "null"
      ∧ jsonOptF64Prec none = "null" := by
  simp [summaryF64, jsonF64Prec, jsonF64, jsonOptF64, jsonOptF64Prec]

/-- Fixed-precision decimal formatting of the exact rational
    `num / den` (`den > 0`), round-half-even at `prec` digits,
    Rust `{:.prec$}` / `{:+.prec$}` shape: sign always shown for
    negatives (including a rounded-to-zero negative), `+` only
    when `signed`. -/
def formatPrecRat (num : Int) (den prec : Nat) (signed : Bool) : String :=
  let sign : List Char :=
    if num < 0 then ['-'] else if signed then ['+'] else []
  let scaled := num.natAbs * 10 ^ prec
  let q := scaled / den
  let r := scaled % den
  let rounded :=
    if 2 * r > den then q + 1
    else if 2 * r = den ∧ q % 2 = 1 then q + 1
    else q
  let digits := (toString rounded).toList
  let padded :=
    List.replicate (prec + 1 - digits.length) '0' ++ digits
  let body :=
    if prec = 0 then padded
    else
      padded.take (padded.length - prec) ++ ['.']
        ++ padded.drop (padded.length - prec)
  String.ofList (sign ++ body)

theorem formatPrecRat_examples :
    formatPrecRat 123456 100000 3 false = "1.235"
      ∧ formatPrecRat 3 2 2 true = "+1.50"
      ∧ formatPrecRat (-3) 2 2 true = "-1.50"
      ∧ formatPrecRat 2 1 2 false = "2.00"
      ∧ formatPrecRat 0 1 4 false = "0.0000"
      ∧ formatPrecRat (-1) 1000 2 false = "-0.00" := by decide

/-- Refutation: fixed-precision rounding is half-even, not
    half-up (2.5 -> "2", 0.125 -> "0.12"), and a carry can grow
    the integer part (9.995 exact-rational -> "10.00"). -/
theorem refute_formatPrecRat_half_up :
    formatPrecRat 5 2 0 false = "2"
      ∧ formatPrecRat 7 2 0 false = "4"
      ∧ formatPrecRat 1 8 2 false = "0.12"
      ∧ formatPrecRat 3 8 2 false = "0.38"
      ∧ formatPrecRat 1999 200 2 false = "10.00" := by decide

/-- `fmt_f64(x)` decision: non-finite `null`; else integral with
    `|x| < 1e15` renders the `i64` form (`intDisplay`); else the
    `Display` form (`display`). The three booleans are the exact
    Rust predicates `is_finite`, `x == x.trunc()`, `|x| < 1e15`. -/
def fmtF64 (display intDisplay : String)
    (isFinite isIntegral absLt1e15 : Bool) : String :=
  if !isFinite then "null"
  else if isIntegral && absLt1e15 then intDisplay
  else display

theorem fmtF64_nonfinite (display intDisplay : String)
    (isIntegral absLt1e15 : Bool) :
    fmtF64 display intDisplay false isIntegral absLt1e15 = "null" := rfl

/-- Refutation: the `1e15` bound is strict — at exactly `1e15`
    the `Display` branch is taken, not the `i64` branch; and
    `fmt_f64` differs from `json_f64` exactly at `-0.0`
    (`"0"` vs `"-0"`), so the two renderers cannot be unified. -/
theorem refute_fmtF64_boundary_and_neg_zero :
    fmtF64 "D" "I" true true false = "D"
      ∧ fmtF64 "-0" "0" true true true = "0"
      ∧ jsonF64 "-0" true = "-0" := by decide

/-- `rule_int_param(rule, key)` as a whole: first occurrence of
    `key` in the parameter list (Rust `Rule::get`/`get_opt`
    first-wins on a corrupt duplicate), then the `i64` parse.
    `none` is exactly a Rust panic path — missing key (`get`
    panics) or non-integer value (parse panics); message text
    is `py_repr_str` of the raw value, modelled above. -/
def ruleIntParam (params : List (String × List Char)) (key : String) :
    Option Int :=
  match params.find? (fun p => p.1 = key) with
  | some p => parseI64 p.2
  | none => none

theorem ruleIntParam_examples :
    ruleIntParam [("n", ['4', '2'])] "n" = some 42
      ∧ ruleIntParam [("n", ['1']), ("n", ['2'])] "n" = some 1
      ∧ ruleIntParam [("n", ['x'])] "n" = none
      ∧ ruleIntParam [("m", ['1'])] "n" = none
      ∧ ruleIntParam [] "n" = none := by decide

/-! ## `sha256_hex` (FIPS 180-4), step-for-step

Streaming form as in the Rust: bytes are folded into 64-byte
blocks and each full block is compressed in place; the padded
tail (remaining bytes + `0x80` + zeros + 64-bit wrapping bit
length, one block iff the remainder is `< 56`, else two) is
exactly `shaPad`. All arithmetic is `UInt32` wrapping, as Rust
`wrapping_add`. -/

/-- Rotate right, Rust `u32::rotate_right` (`n` in 2..=25 here). -/
def rotr32 (x : UInt32) (n : Nat) : UInt32 :=
  (x >>> n.toUInt32) ||| (x <<< (32 - n).toUInt32)

/-- The 64 round constants, in Rust's order. -/
def shaK : List UInt32 :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
   0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
   0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
   0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
   0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
   0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
   0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
   0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
   0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- Compression state `(a, b, c, d, e, f, g, h)`. -/
abbrev ShaState :=
  UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

/-- Initial hash values, in Rust's order. -/
def shaH0 : ShaState :=
  (0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
   0x1f83d9ab, 0x5be0cd19)

/-- Big-endian word `i` of a 64-byte block (Rust `from_be_bytes`). -/
def shaWordAt (chunk : List UInt8) (i : Nat) : UInt32 :=
  ((chunk.getD (4 * i) 0).toNat.toUInt32 <<< 24)
    ||| ((chunk.getD (4 * i + 1) 0).toNat.toUInt32 <<< 16)
    ||| ((chunk.getD (4 * i + 2) 0).toNat.toUInt32 <<< 8)
    ||| (chunk.getD (4 * i + 3) 0).toNat.toUInt32

/-- Message schedule `w[0..64]`: first 16 words from the block,
    then the Rust recurrence for `i` in 16..64. -/
def shaSchedule (chunk : List UInt8) : List UInt32 :=
  (List.range 48).foldl
    (fun w j =>
      let i := j + 16
      let x := w.getD (i - 15) 0
      let y := w.getD (i - 2) 0
      let s0 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
      let s1 := rotr32 y 17 ^^^ rotr32 y 19 ^^^ (y >>> 10)
      w ++ [w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1])
    ((List.range 16).map (shaWordAt chunk))

/-- One compression round with schedule word `wi` and constant `ki`. -/
def shaRound : ShaState → UInt32 → UInt32 → ShaState
  | (a, b, c, d, e, f, g, hh), wi, ki =>
    let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := hh + s1 + ch + ki + wi
    let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    (t1 + t2, a, b, c, d + t1, e, f, g)

/-- `compress(h, chunk)`: 64 rounds, then wrapping-add into `h`. -/
def shaCompress (h : ShaState) (chunk : List UInt8) : ShaState :=
  let w := shaSchedule chunk
  let fin := (List.range 64).foldl
    (fun st i => shaRound st (w.getD i 0) (shaK.getD i 0)) h
  (h.1 + fin.1, h.2.1 + fin.2.1, h.2.2.1 + fin.2.2.1,
   h.2.2.2.1 + fin.2.2.2.1, h.2.2.2.2.1 + fin.2.2.2.2.1,
   h.2.2.2.2.2.1 + fin.2.2.2.2.2.1, h.2.2.2.2.2.2.1 + fin.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2 + fin.2.2.2.2.2.2.2)

/-- Zero padding count: tail fits one block iff remainder `< 56`. -/
def shaPadZeros (len : Nat) : Nat :=
  if len % 64 < 56 then 55 - len % 64 else 119 - len % 64

/-- 64-bit big-endian wrapping bit length (Rust
    `(len as u64).wrapping_mul(8).to_be_bytes()`). -/
def shaBitLenBytes (len : Nat) : List UInt8 :=
  (List.range 8).map
    (fun i => (((len * 8) % 18446744073709551616) >>> (56 - 8 * i)) % 256
      |>.toUInt8)

/-- Padded message: data + `0x80` + zeros + bit length. The Rust
    streaming form compresses full blocks from `data` and
    materialises only this tail; the byte stream compressed is
    the same, which the differential check pins at every padding
    boundary. -/
def shaPad (data : List UInt8) : List UInt8 :=
  data ++ [0x80] ++ List.replicate (shaPadZeros data.length) 0
    ++ shaBitLenBytes data.length

/-- Fold the padded stream block by block (streaming, O(1) extra
    state beyond the current block, as in the Rust). -/
def sha256State (data : List UInt8) : ShaState :=
  ((shaPad data).foldl
    (fun (st : ShaState × List UInt8) byte =>
      let chunk := st.2 ++ [byte]
      if chunk.length = 64 then (shaCompress st.1 chunk, [])
      else (st.1, chunk))
    (shaH0, [])).1

/-- `format!("{x:08x}")` for one word. -/
def hexWord (x : UInt32) : List Char :=
  (List.range 8).map (fun i => hexDigit ((x.toNat >>> (28 - 4 * i)) % 16))

def hexState : ShaState → List Char
  | (a, b, c, d, e, f, g, h) =>
    hexWord a ++ hexWord b ++ hexWord c ++ hexWord d
      ++ hexWord e ++ hexWord f ++ hexWord g ++ hexWord h

/-- `sha256_hex(data)`: lowercase hex digest, 64 chars. -/
def sha256Hex (data : List UInt8) : String :=
  String.ofList (hexState (sha256State data))

theorem shaPad_length_mod (data : List UInt8) :
    (shaPad data).length % 64 = 0 := by
  have hlen : (shaPad data).length
      = data.length + 1 + shaPadZeros data.length + 8 := by
    simp only [shaPad, shaBitLenBytes, List.length_append,
      List.length_replicate, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
  rw [hlen, shaPadZeros]
  by_cases h : data.length % 64 < 56 <;> simp only [h, ite_true, ite_false] <;> omega

set_option maxRecDepth 16384 in
/-- Refutation: padding is not one block at every length — the
    55/56 boundary flips the padded length 64 -> 128, so a
    one-block-tail simplification is false. -/
theorem refute_shaPad_always_one_block :
    (shaPad (List.replicate 55 0x61)).length = 64
      ∧ (shaPad (List.replicate 56 0x61)).length = 128
      ∧ (shaPad (List.replicate 64 0x61)).length = 128 := by decide

theorem hexWord_length (x : UInt32) : (hexWord x).length = 8 := by
  simp [hexWord]

theorem sha256Hex_length (data : List UInt8) :
    (sha256Hex data).length = 64 := by
  unfold sha256Hex
  rw [String.length_ofList]
  obtain ⟨a, b, c, d, e, f, g, h⟩ := sha256State data
  simp [hexState, hexWord_length]

set_option maxRecDepth 16384 in
/-- FIPS 180-4 known-answer vectors, computed by the model. -/
theorem sha256Hex_vectors :
    sha256Hex [] =
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      ∧ sha256Hex [0x61, 0x62, 0x63] =
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  decide

set_option maxRecDepth 16384 in
/-- Refutation: the digest is not a prefix/truncation invariant —
    appending one byte, or flipping the last byte, moves it;
    the empty and one-byte digests differ. -/
theorem refute_sha256Hex_prefix_invariant :
    sha256Hex [0x61, 0x62, 0x63] ≠ sha256Hex [0x61, 0x62, 0x64]
      ∧ sha256Hex [] ≠ sha256Hex [0x61]
      ∧ sha256Hex (List.replicate 64 0x61)
          ≠ sha256Hex (List.replicate 65 0x61) := by decide


/-! ## Dedup helpers added 2026-12-24 (concurrent canonicalisation)

`softmax_from_log_weights`, `argmax_f64`, `entropy_nats`,
`splitmix64_next`, `sentinel_token`. The integer/string ones are
mirrored exactly; `exp`/`ln` are transcendental `f64` operations
and are parameters, with the structure (max-shift, filter,
normalisation shape, tie/panic decisions) modelled exactly and
exact special cases matched differentially. -/

/-- `splitmix64_next(state)`: returns `(newState, output)`, all
    wrapping `UInt64` arithmetic in Rust's exact order. -/
def splitmix64Next (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z1 := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  (s, z2 ^^^ (z2 >>> 31))

theorem splitmix64Next_state (state : UInt64) :
    (splitmix64Next state).1 = state + 0x9e3779b97f4a7c15 := rfl

/-- Refutation: the output is not the advanced state and the
    step is not the identity on either component. -/
theorem refute_splitmix64_trivial :
    splitmix64Next 0 = (0x9e3779b97f4a7c15, 0xe220a8397b1dcdaf)
      ∧ (splitmix64Next 0).2 ≠ (splitmix64Next 0).1 := by decide

/-- `sentinel_token(base, reserved)`: append `'x'` until the
    token is not reserved. Fuel `reserved.length + 1` always
    suffices: successive candidates have strictly increasing
    lengths, so at most `reserved.length` of them can collide. -/
def sentinelGo : Nat → List Char → List (List Char) → List Char
  | 0, cur, _ => cur
  | fuel + 1, cur, reserved =>
    if cur ∈ reserved then sentinelGo fuel (cur ++ ['x']) reserved
    else cur

def sentinelToken (base : List Char) (reserved : List (List Char)) :
    List Char :=
  sentinelGo (reserved.length + 1) base reserved

theorem sentinelToken_examples :
    sentinelToken ['a'] [] = ['a']
      ∧ sentinelToken ['a'] [['a']] = ['a', 'x']
      ∧ sentinelToken ['a'] [['a'], ['a', 'x'], ['a', 'x', 'x']]
          = ['a', 'x', 'x', 'x']
      ∧ sentinelToken [] [[]] = ['x'] := by decide

/-- Refutation: the base token is not always returned, and
    reserved order/duplicates do not matter to the result. -/
theorem refute_sentinel_always_base :
    sentinelToken ['s'] [['s']] ≠ ['s']
      ∧ sentinelToken ['s'] [['s', 'x'], ['s'], ['s']]
          = sentinelToken ['s'] [['s'], ['s', 'x']] := by decide

/-- `f64` value class for `argmax_f64`: NaN, infinities, and
    finite exact rationals `num / den` (`den > 0`). Comparison
    is `partial_cmp`: `none` exactly when a NaN is involved. -/
inductive F64Class where
  | nan
  | negInf
  | fin (num : Int) (den : Nat)
  | posInf
  deriving DecidableEq, Repr

def compareF64Class : F64Class → F64Class → Option Ordering
  | .nan, _ => none
  | _, .nan => none
  | .negInf, .negInf => some .eq
  | .negInf, _ => some .lt
  | _, .negInf => some .gt
  | .posInf, .posInf => some .eq
  | .posInf, _ => some .gt
  | _, .posInf => some .lt
  | .fin a da, .fin b db =>
    some (compare (a * db) (b * da))

/-- `argmax_f64(values)`: `max_by(partial_cmp().unwrap())`, last
    maximum wins ties, empty gives 0. `none` is the Rust panic
    path, which needs a comparison involving NaN: a lone NaN
    never compares and returns 0. -/
def argmaxGo : List F64Class → Nat → Option (Nat × F64Class) → Option Nat
  | [], _, best =>
    match best with
    | some (i, _) => some i
    | none => some 0
  | v :: rest, i, best =>
    match best with
    | none => argmaxGo rest (i + 1) (some (i, v))
    | some (bi, bv) =>
      match compareF64Class bv v with
      | none => none
      | some .lt => argmaxGo rest (i + 1) (some (i, v))
      | some .eq => argmaxGo rest (i + 1) (some (i, v))
      | some .gt => argmaxGo rest (i + 1) (some (bi, bv))

def argmaxF64 (values : List F64Class) : Option Nat :=
  argmaxGo values 0 none

theorem argmaxF64_examples :
    argmaxF64 [] = some 0
      ∧ argmaxF64 [.fin 1 2, .fin 3 2, .fin 1 1] = some 1
      ∧ argmaxF64 [.negInf, .fin (-5) 1, .posInf] = some 2
      ∧ argmaxF64 [.fin 0 1, .fin 0 1] = some 1 := by decide

/-- Refutation: ties go to the last index, not the first; and
    NaN does not always panic (lone NaN returns 0) but any NaN
    among two or more values does. -/
theorem refute_argmax_first_tie_and_nan :
    argmaxF64 [.fin 1 1, .fin 2 2, .fin 3 3] = some 2
      ∧ argmaxF64 [.nan] = some 0
      ∧ argmaxF64 [.nan, .fin 1 1] = none
      ∧ argmaxF64 [.fin 1 1, .nan] = none := by decide

/-- `softmax_from_log_weights(log_w)` structure: max-shift
    (`max` folded from `-inf`, so empty stays empty), `exp` of
    each shifted weight (parameter `expFn`, exact on the
    differential special cases), then divide by the sum. The
    model returns `(raw, sum)` pairs, i.e. each output as the
    exact fraction `raw / sum` before `f64` division rounding. -/
def softmaxModel (expFn : Int → Nat) (logW : List Int) :
    List (Nat × Nat) :=
  match logW with
  | [] => []
  | _ =>
    let max := logW.foldl (fun acc l => if acc < l then l else acc)
      logW.head!
    let raw := logW.map (fun l => expFn (l - max))
    let sum := raw.foldl (· + ·) 0
    raw.map (fun r => (r, sum))

theorem softmaxModel_empty (expFn : Int → Nat) :
    softmaxModel expFn [] = [] := rfl

theorem softmaxModel_length (expFn : Int → Nat) (logW : List Int) :
    (softmaxModel expFn logW).length = logW.length := by
  unfold softmaxModel
  cases logW with
  | nil => rfl
  | cons a rest => simp

/-- Refutation: softmax is not the identity/normalise-by-count —
    equal weights give equal fractions with the count as the
    sum denominator only because `exp(0) = 1`; a shifted weight
    changes the raw numerator through `expFn`, not linearly. -/
theorem refute_softmax_identity :
    softmaxModel (fun _ => 1) [5, 5, 5] = [(1, 3), (1, 3), (1, 3)]
      ∧ softmaxModel (fun d => if d = 0 then 1 else 0) [0, -10]
          = [(1, 1), (0, 1)] := by decide

/-- `entropy_nats(p)` structure: terms are exactly the entries
    with `x > 0` (zero/negative entries contribute nothing, not
    `0 * -inf = NaN`); each term contributes `-x * ln x` with
    `ln` the transcendental parameter. The model returns the
    surviving exact-rational entries in order. -/
def entropyTerms (p : List (Int × Nat)) : List (Int × Nat) :=
  p.filter (fun x => 0 < x.1)

theorem entropyTerms_examples :
    entropyTerms [(0, 1), (1, 2), (1, 2)] = [(1, 2), (1, 2)]
      ∧ entropyTerms [(0, 1), (0, 1)] = []
      ∧ entropyTerms [] = []
      ∧ entropyTerms [(-1, 2), (1, 1)] = [(1, 1)] := by decide

/-- Refutation: entropy terms are not all entries — including a
    zero entry would change the term list (and in `f64` would
    be the `0 * ln 0` NaN trap the filter exists to avoid). -/
theorem refute_entropy_all_entries :
    entropyTerms [(0, 1), (1, 1)] ≠ [(0, 1), (1, 1)]
      ∧ (entropyTerms [(0, 1), (1, 1)]).length = 1 := by decide


/-- Refutation (signed-zero boundary, differential-found):
    zero entropy renders `"-0.000000"` through Rust
    `summary_f64(entropy_nats(..), 6)` even for the empty slice,
    while the exact-rational formatter gives `"0.000000"`. The
    sign of a zero `f64` sum is outside the term model and must
    not be claimed from it. -/
theorem refute_entropy_zero_sign :
    formatPrecRat 0 1 6 false = "0.000000"
      ∧ formatPrecRat 0 1 6 false ≠ "-0.000000" := by decide

-- Axiom audit (integration 2026-12-23): every theorem printed;
-- build.sh fails on any sorryAx.
#print axioms jsonEscape_nil
#print axioms jsonEscape_length_ge
#print axioms hexDigit_toNat_ge
#print axioms jsonEscape_no_control
#print axioms jsonStr_quoted
#print axioms pyQuote_double_iff
#print axioms pyReprStr_quoted
#print axioms pyReprStrList_nil
#print axioms pyReprTuple_nil
#print axioms pyReprTuple_one
#print axioms fnv1aBytes_nil
#print axioms fnv1a_empty
#print axioms refute_fnv1a_order_insensitive
#print axioms refute_jsonEscape_identity
#print axioms refute_pyRepr_always_single
#print axioms refute_pyRepr_cpython_equiv
#print axioms jsonF64_nonfinite
#print axioms refute_jsonF64_nan_token
#print axioms parseI64_examples
#print axioms parseI64_range
#print axioms pySplitlines_empty
#print axioms pySplitlines_trailing
#print axioms pySplitlines_crlf
#print axioms refute_splitlines_naive
#print axioms jsonEscape_append
#print axioms pyReprBody_append
#print axioms fnv1a_eq_bytes

#print axioms finiteOpt_some_iff
#print axioms refute_finiteOpt_empty_is_zero
#print axioms summaryF64_nonfinite
#print axioms refute_summary_json_marker_unified
#print axioms formatPrecRat_examples
#print axioms refute_formatPrecRat_half_up
#print axioms fmtF64_nonfinite
#print axioms refute_fmtF64_boundary_and_neg_zero
#print axioms ruleIntParam_examples
#print axioms shaPad_length_mod
#print axioms refute_shaPad_always_one_block
#print axioms hexWord_length
#print axioms sha256Hex_length
#print axioms sha256Hex_vectors
#print axioms refute_sha256Hex_prefix_invariant

#print axioms splitmix64Next_state
#print axioms refute_splitmix64_trivial
#print axioms sentinelToken_examples
#print axioms refute_sentinel_always_base
#print axioms argmaxF64_examples
#print axioms refute_argmax_first_tie_and_nan
#print axioms softmaxModel_empty
#print axioms softmaxModel_length
#print axioms refute_softmax_identity
#print axioms entropyTerms_examples
#print axioms refute_entropy_all_entries

#print axioms refute_entropy_zero_sign

end HelpersDirect
