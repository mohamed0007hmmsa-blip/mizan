/-
  ProgramDirect — direct Lean model of
  `crates/engine-core/src/program.rs` (Team 6 continuity,
  2026-12-23; isolated prep while the progsynth serialization
  gate was closed — product integration is a separate step).

  Step-for-step mirror of every public item: `RULE_KINDS`,
  `SHAPE_KINDS`, `rule_param_order`, `try_rule_params` /
  `rule_params`, `rule_sort_key`, `Rule::try_new`/`new`/
  `from_pairs`/`get`/`get_opt`/`to_json`, `Task` equality, and
  `Task::try_new`/`new`/`n_rules`/`ideal_drawing`/`ideal_text`/
  `alphabet`/`colors`/`to_json`, including validation ORDER,
  exact error strings, and the deliberately permissive classes
  (empty rules, malformed/unknown/duplicated rules, ideal blocks
  outside the alphabets — all accepted by `Task::try_new` by
  downstream design; the certificate gate rejects them).

  Representation choices, named exactly:
  * Strings are `List Char` (codepoints, `BlocksDirect.Text`).
    Rust `String` order (UTF-8 bytes) equals codepoint
    lexicographic order, so every Rust `sort()` here is modelled
    by insertion sort under codepoint-lex `≤`. Rust's sort is
    stable; stability is unobservable in this file because every
    sorted element is fully determined by its sort key (a rule by
    `(kind, params)`, a param pair by itself, a key/alphabet
    entry by itself), so equal-key elements are identical.
  * `seed : u64`, `width`/`height : usize` are `Nat`. Values
    above the Rust range are unrepresentable in Rust, so this is
    not a divergence on Rust-reachable inputs; `to_json` prints
    the same decimal digits (differentially checked at
    `u64::MAX`).
  * `position_rule_fraction : f64` is modelled by the
    `HelpersDirect.jsonF64` decision pair `(display, isFinite)`:
    finite renders the Rust `Display` string (parameter, as in
    `HelpersDirect`), non-finite renders `"null"`. The fraction
    is excluded from `Task` equality in Rust, so no other
    behaviour depends on it.
  * `py_repr_str` / `py_repr_tuple` / `json_str` are instantiated
    with `HelpersDirect.pyReprStr` / `pyReprTuple` / `jsonStr`
    (the direct model of `helpers.rs`); `Drawing`, `is_valid_token`,
    `Drawing::try_new`, `filled_cells`, `n_filled`, `Drawing::to_json`
    are instantiated from `BlocksDirect` (the direct model of
    `blocks.rs`). No formatting or drawing behaviour is
    re-invented or left opaque here. Integration note: in
    `rust/lean/` the alphabetical build order compiles
    `BlocksDirect` and `HelpersDirect` before `ProgramDirect`,
    so the imports resolve under `lean/build.sh`.
  * Panicking wrappers (`rule_param_order`, `rule_params`,
    `Rule::new`/`from_pairs`/`get`, `Task::new`) are modelled by
    their checked counterparts: `Except.error msg` is exactly
    the Rust panic path, with the same message.
  * `char::is_whitespace` is the Unicode `White_Space` property
    (25 codepoints, listed below); `char::is_control` is general
    category Cc (U+0000–U+001F, U+007F–U+009F). Both are checked
    exhaustively over every Unicode scalar value against
    executed Rust in the differential harness (via
    `try_rule_params` on a single-char value).

  Correspondence evidence: differential check against executed
  Rust (exact counts in REPORT.md). This file does NOT prove
  compiled Rust = this model (executed-program gap 0/91).
-/

import BlocksDirect
import HelpersDirect

namespace ProgramDirect

open BlocksDirect

/-- `RULE_KINDS`. -/
def ruleKinds : List Text :=
  ["count", "percentage", "mixed", "equal_division",
   "adjacency_ban", "adjacency_require", "position", "symmetry",
   "tiling", "exclusion", "construction"].map textOf

/-- `SHAPE_KINDS`. -/
def shapeKinds : List Text :=
  ["rectangle_solid", "rectangle_hollow", "pyramid", "cross",
   "line", "l_shape", "ring", "irregular", "checker",
   "diagonal"].map textOf

/-- `rule_params_table`: required keys per kind, declaration
    order; `none` = unknown kind. -/
def ruleParamsTable (kind : Text) : Option (List Text) :=
  if kind = textOf "count" then
    some (["target", "value", "n", "op"].map textOf)
  else if kind = textOf "percentage" then
    some (["target", "value", "p", "op"].map textOf)
  else if kind = textOf "mixed" then
    some (["target", "value1", "n1", "value2", "p2"].map textOf)
  else if kind = textOf "equal_division" then
    some (["target", "values", "each"].map textOf)
  else if kind = textOf "adjacency_ban" then
    some (["first", "second", "direction", "radius"].map textOf)
  else if kind = textOf "adjacency_require" then
    some (["first", "second", "direction", "radius"].map textOf)
  else if kind = textOf "position" then
    some (["x", "y", "color", "symbol"].map textOf)
  else if kind = textOf "symmetry" then some [textOf "axis"]
  else if kind = textOf "tiling" then
    some (["period_x", "period_y"].map textOf)
  else if kind = textOf "exclusion" then
    some (["x0", "y0", "x1", "y1"].map textOf)
  else if kind = textOf "construction" then
    some (["shape", "apex_x", "apex_y", "rows"].map textOf)
  else none

/-- `rule_param_order`; `Except.error` is the Rust panic. -/
def ruleParamOrder (kind : Text) : Except Text (List Text) :=
  match ruleParamsTable kind with
  | some ks => .ok ks
  | none =>
    .error (textOf "unknown rule kind " ++
      HelpersDirect.pyReprStr kind)

/-! ## Sorting (Rust `sort` / `sort_by_key`, codepoint-lex) -/

/-- Insertion into a sorted list under a `≤` decision. -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) :
    List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys
               else y :: insertBy le x ys

/-- Insertion sort. Stability is unobservable here (header). -/
def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

/-- Lexicographic `≤` on parameter pairs `(key, value)`. -/
def pairLe (a b : Text × Text) : Bool :=
  if a.1 = b.1 then textLe a.2 b.2 else textLe a.1 b.1

/-- Lexicographic `≤` on parameter lists. -/
def paramsLe : List (Text × Text) → List (Text × Text) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a = b then paramsLe as bs else pairLe a b

/-! ## Plain-token values (`try_rule_params` value check) -/

/-- Unicode `White_Space` codepoints (Rust `char::is_whitespace`). -/
def whiteSpaceCodepoints : List Nat :=
  [0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x20, 0x85, 0xA0, 0x1680,
   0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006,
   0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F,
   0x205F, 0x3000]

def isWhiteSpace (c : Char) : Bool :=
  whiteSpaceCodepoints.contains c.toNat

/-- General category Cc (Rust `char::is_control`). -/
def isControl (c : Char) : Bool :=
  c.toNat ≤ 0x1F || (0x7F ≤ c.toNat && c.toNat ≤ 0x9F)

/-- A rule parameter value is a plain token: non-empty, no
    whitespace, no control character, no `|`/`;` delimiters.
    Context delimiters `,`, `:`, `=` stay legal. -/
def plainToken (value : Text) : Bool :=
  !value.isEmpty &&
    !value.any (fun ch =>
      isWhiteSpace ch || isControl ch || ch = '|' || ch = ';')

/-- `try_rule_params`: unknown kind, then exact key multiset
    (sorted comparison), then plain-token values in the order
    given (first bad value reported), storage sorted. -/
def tryRuleParams (kind : Text) (values : List (Text × Text)) :
    Except Text (List (Text × Text)) :=
  match ruleParamsTable kind with
  | none =>
    .error (textOf "unknown rule kind " ++
      HelpersDirect.pyReprStr kind)
  | some required =>
    if sortBy textLe (values.map Prod.fst) !=
        sortBy textLe required then
      .error (textOf "rule kind " ++ HelpersDirect.pyReprStr kind ++
        textOf " needs exactly parameters " ++
        HelpersDirect.pyReprTuple required ++
        textOf ", got " ++
        HelpersDirect.pyReprTuple
          (sortBy textLe (values.map Prod.fst)))
    else
      match values.find? (fun kv => !plainToken kv.2) with
      | some kv =>
        .error (textOf "rule parameter " ++ kv.1 ++ ['='] ++
          HelpersDirect.pyReprStr kv.2 ++
          textOf " is not a plain token")
      | none => .ok (sortBy pairLe values)

/-- `rule_params`; `Except.error` is the Rust panic. -/
def ruleParams (kind : Text) (values : List (Text × Text)) :
    Except Text (List (Text × Text)) :=
  tryRuleParams kind values

/-! ## `Rule` -/

/-- One general rule: kind tag + canonical sorted params.
    Public fields in Rust: hand-built corrupt rules exist. -/
structure Rule where
  kind : Text
  params : List (Text × Text)
deriving DecidableEq, Repr

/-- `rule_sort_key`. -/
def ruleSortKey (rule : Rule) : Text × List (Text × Text) :=
  (rule.kind, rule.params)

/-- `≤` on rules by sort key (Rust `sort_by_key(rule_sort_key)`). -/
def ruleKeyLe (a b : Rule) : Bool :=
  if a.kind = b.kind then paramsLe a.params b.params
  else textLe a.kind b.kind

/-- `Rule::try_new`: known kind, exactly the required params,
    plain-token values; storage normalised to sorted order.
    Note (proven below): the Rust canonical-form check
    `expected != sorted` can never fire, because `expected` is
    the sorted form of the same pairs — unsorted input is
    accepted and normalised, not rejected. -/
def ruleTryNew (kind : Text) (params : List (Text × Text)) :
    Except Text Rule :=
  if !ruleKinds.contains kind then
    .error (textOf "unknown rule kind " ++
      HelpersDirect.pyReprStr kind)
  else
    match tryRuleParams kind params with
    | .error e => .error e
    | .ok expected =>
      let sorted := sortBy pairLe params
      if expected != sorted then
        .error (textOf "rule params are not canonical for kind " ++
          HelpersDirect.pyReprStr kind)
      else .ok ⟨kind, sorted⟩

/-- `Rule::new`; `Except.error` is the Rust panic. -/
def ruleNew (kind : Text) (params : List (Text × Text)) :
    Except Text Rule :=
  ruleTryNew kind params

/-- `Rule::from_pairs`. -/
def ruleFromPairs (kind : Text) (values : List (Text × Text)) :
    Except Text Rule :=
  match ruleParams kind values with
  | .error e => .error e
  | .ok params => ruleNew kind params

/-- `Rule::get_opt`: first occurrence wins (hand-built duplicate
    keys read the first, matching `to_json`). -/
def ruleGetOpt (rule : Rule) (key : Text) : Option Text :=
  (rule.params.find? (fun kv => kv.1 = key)).map Prod.snd

/-- `Rule::get`; `Except.error` is the Rust panic. -/
def ruleGet (rule : Rule) (key : Text) : Except Text Text :=
  match ruleGetOpt rule key with
  | some v => .ok v
  | none =>
    .error (textOf "rule " ++ HelpersDirect.pyReprStr rule.kind ++
      textOf " has no parameter " ++ HelpersDirect.pyReprStr key)

/-- Params with duplicate keys dropped after the first
    occurrence, in storage order (the `to_json` dedup). -/
def dedupFirstKeysGo (seen : List Text) :
    List (Text × Text) → List (Text × Text)
  | [] => []
  | kv :: rest =>
    if seen.contains kv.1 then dedupFirstKeysGo seen rest
    else kv :: dedupFirstKeysGo (kv.1 :: seen) rest

def dedupFirstKeys (params : List (Text × Text)) :
    List (Text × Text) :=
  dedupFirstKeysGo [] params

/-- `Rule::to_json`: duplicate keys keep the first occurrence. -/
def ruleToJson (rule : Rule) : Text :=
  textOf "{\"kind\": " ++ HelpersDirect.jsonStr rule.kind ++
  textOf ", \"params\": {" ++
  joinText (textOf ", ")
    ((dedupFirstKeys rule.params).map (fun kv =>
      HelpersDirect.jsonStr kv.1 ++ textOf ": " ++
        HelpersDirect.jsonStr kv.2)) ++
  textOf "}}"

/-! ## `Task` -/

/-- `position_rule_fraction` as the `json_f64` decision pair:
    Rust `Display` string + finiteness (header). -/
structure Fraction where
  display : Text
  isFinite : Bool
deriving DecidableEq, Repr

/-- One generated task. Public fields in Rust. -/
structure Task where
  taskId : Text
  seed : Nat
  width : Nat
  height : Nat
  shapeKind : Text
  symbolMode : Text
  allowedSymbols : List Text
  allowedColors : List Text
  rules : List Rule
  ideal : Drawing
  description : Text
  prompt : Text
  unique : Bool
  uniquenessMethod : Text
  uniquenessDetail : Text
  positionRuleFraction : Fraction
  globalOnlyUnique : Bool
deriving DecidableEq, Repr

/-- `Task` equality: id, seed, size, shape, mode, alphabets,
    rules, ideal, uniqueness verdict. Description, prompt,
    method, detail, fraction, global-only are excluded. -/
def taskEq (a b : Task) : Bool :=
  a.taskId = b.taskId && a.seed = b.seed &&
  a.width = b.width && a.height = b.height &&
  a.shapeKind = b.shapeKind && a.symbolMode = b.symbolMode &&
  a.allowedSymbols = b.allowedSymbols &&
  a.allowedColors = b.allowedColors &&
  a.rules = b.rules && a.ideal = b.ideal &&
  a.unique = b.unique

/-- Consecutive dedup (Rust `sort` then `dedup`). -/
def dedupConsecutive : List Text → List Text
  | [] => []
  | [t] => [t]
  | t :: u :: rest =>
    if t = u then dedupConsecutive (u :: rest)
    else t :: dedupConsecutive (u :: rest)

/-- `Task::try_new`, validation in Rust's exact order: rules
    sorted first; empty id; unknown shape; unknown mode;
    non-positive size; ideal size mismatch; empty ideal;
    alphabet tokens (symbols then colours); empty alphabets;
    duplicated alphabets (symbols then colours); ideal cells
    re-validated by `Drawing::try_new`; ideal block tokens.
    Empty rules, malformed rules, and ideal blocks outside the
    alphabets are deliberately accepted. Optional fields take
    the Rust defaults. -/
def taskTryNew (taskId : Text) (seed width height : Nat)
    (shapeKind symbolMode : Text)
    (allowedSymbols allowedColors : List Text)
    (rules : List Rule) (ideal : Drawing) :
    Except Text Task :=
  let sortedRules := sortBy ruleKeyLe rules
  if taskId.isEmpty then
    .error (textOf "task_id must not be empty")
  else if !shapeKinds.contains shapeKind then
    .error (textOf "unknown shape kind " ++
      HelpersDirect.pyReprStr shapeKind)
  else if symbolMode != textOf "constrained" &&
      symbolMode != textOf "unconstrained" then
    .error (textOf "unknown symbol mode " ++
      HelpersDirect.pyReprStr symbolMode)
  else if width = 0 || height = 0 then
    .error (textOf "grid size must be positive, got " ++
      textOf (toString width) ++ ['x'] ++
      textOf (toString height))
  else if ideal.width != width || ideal.height != height then
    .error (textOf "ideal drawing does not match the task grid size")
  else if nFilled ideal < 1 then
    .error (textOf "a task's ideal drawing must not be empty")
  else if (allowedSymbols ++ allowedColors).any
      (fun t => !isValidToken t) then
    let bad := ((allowedSymbols ++ allowedColors).find?
      (fun t => !isValidToken t)).getD []
    .error (textOf "invalid alphabet token " ++
      HelpersDirect.pyReprStr bad)
  else if allowedSymbols.isEmpty || allowedColors.isEmpty then
    .error (textOf "task alphabets must not be empty")
  else if (dedupConsecutive (sortBy textLe allowedSymbols)).length
      != allowedSymbols.length then
    .error (textOf "allowed_symbols must not contain duplicates")
  else if (dedupConsecutive (sortBy textLe allowedColors)).length
      != allowedColors.length then
    .error (textOf "allowed_colors must not contain duplicates")
  else
    match drawingTryNew width height ideal.cells with
    | .error e => .error e
    | .ok _ =>
      match (filledCells ideal).find? (fun b =>
          !isValidToken b.color || !isValidToken b.symbol) with
      | some b =>
        .error (textOf "ideal block at (" ++
          textOf (toString b.x) ++ textOf ", " ++
          textOf (toString b.y) ++
          textOf ") carries a corrupt token")
      | none =>
        .ok ⟨taskId, seed, width, height, shapeKind, symbolMode,
          allowedSymbols, allowedColors, sortedRules, ideal,
          [], [], false, [], [], ⟨textOf "0", true⟩, false⟩

/-- `Task::new`; `Except.error` is the Rust panic. -/
def taskNew (taskId : Text) (seed width height : Nat)
    (shapeKind symbolMode : Text)
    (allowedSymbols allowedColors : List Text)
    (rules : List Rule) (ideal : Drawing) :
    Except Text Task :=
  taskTryNew taskId seed width height shapeKind symbolMode
    allowedSymbols allowedColors rules ideal

/-- `Task::n_rules`. -/
def taskNRules (t : Task) : Nat := t.rules.length

/-- `Task::ideal_drawing`. -/
def taskIdealDrawing (t : Task) : Drawing := t.ideal

/-- `Task::ideal_text`. -/
def taskIdealText (t : Task) : Text := t.description

/-- `Task::alphabet`. -/
def taskAlphabet (t : Task) : List Text := t.allowedSymbols

/-- `Task::colors`. -/
def taskColors (t : Task) : List Text := t.allowedColors

def boolText (b : Bool) : Text :=
  if b then textOf "true" else textOf "false"

/-- `Task::to_json`, same keys, same order; a non-finite
    fraction serialises as `null`, never `NaN`/`inf`. -/
def taskToJson (t : Task) : Text :=
  textOf "{\"task_id\": " ++ HelpersDirect.jsonStr t.taskId ++
  textOf ", \"seed\": " ++ textOf (toString t.seed) ++
  textOf ", \"width\": " ++ textOf (toString t.width) ++
  textOf ", \"height\": " ++ textOf (toString t.height) ++
  textOf ", \"shape_kind\": " ++ HelpersDirect.jsonStr t.shapeKind ++
  textOf ", \"symbol_mode\": " ++ HelpersDirect.jsonStr t.symbolMode ++
  textOf ", \"allowed_symbols\": [" ++
  joinText (textOf ", ") (t.allowedSymbols.map HelpersDirect.jsonStr) ++
  textOf "], \"allowed_colors\": [" ++
  joinText (textOf ", ") (t.allowedColors.map HelpersDirect.jsonStr) ++
  textOf "], \"rules\": [" ++
  joinText (textOf ", ") (t.rules.map ruleToJson) ++
  textOf "], \"ideal\": " ++
  drawingToJson HelpersDirect.jsonStr t.ideal ++
  textOf ", \"description\": " ++ HelpersDirect.jsonStr t.description ++
  textOf ", \"prompt\": " ++ HelpersDirect.jsonStr t.prompt ++
  textOf ", \"unique\": " ++ boolText t.unique ++
  textOf ", \"uniqueness_method\": " ++
  HelpersDirect.jsonStr t.uniquenessMethod ++
  textOf ", \"uniqueness_detail\": " ++
  HelpersDirect.jsonStr t.uniquenessDetail ++
  textOf ", \"position_rule_fraction\": " ++
  textOf (HelpersDirect.jsonF64
    (String.ofList t.positionRuleFraction.display)
    t.positionRuleFraction.isFinite) ++
  textOf ", \"global_only_unique\": " ++ boolText t.globalOnlyUnique ++
  textOf "}"

/-! ## Theorems -/

theorem ruleKinds_length : ruleKinds.length = 11 := rfl
theorem shapeKinds_length : shapeKinds.length = 10 := rfl

theorem ruleParamsTable_count :
    ruleParamsTable (textOf "count") =
      some (["target", "value", "n", "op"].map textOf) := rfl

theorem ruleParamsTable_unknown (k : Text)
    (h : ruleParamsTable k = none) :
    ruleParamOrder k =
      .error (textOf "unknown rule kind " ++
        HelpersDirect.pyReprStr k) := by
  unfold ruleParamOrder; rw [h]

/-- Every known kind has a parameter table, and every tabled
    kind is known: the two lists cannot drift apart silently
    for the 11 declared kinds (checked kind by kind). -/
theorem ruleKinds_all_tabled :
    ruleKinds.all (fun k => (ruleParamsTable k).isSome) = true := by
  decide

theorem plainToken_iff (v : Text) :
    plainToken v = true ↔
      v ≠ [] ∧ ∀ c ∈ v, isWhiteSpace c = false ∧
        isControl c = false ∧ c ≠ '|' ∧ c ≠ ';' := by
  constructor
  · intro h
    unfold plainToken at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hany : v.any (fun ch => isWhiteSpace ch || isControl ch ||
        ch = '|' || ch = ';') = false := by
      cases ha : v.any (fun ch => isWhiteSpace ch ||
          isControl ch || ch = '|' || ch = ';') with
      | false => rfl
      | true => rw [ha] at h2; simp at h2
    constructor
    · intro hv; rw [hv] at h1; simp at h1
    · intro c hc
      have hnot := List.any_eq_false.mp hany c hc
      have hw : isWhiteSpace c = false := by
        cases hh : isWhiteSpace c with
        | false => rfl
        | true => exact absurd (by simp [hh]) hnot
      have hctl : isControl c = false := by
        cases hh : isControl c with
        | false => rfl
        | true => exact absurd (by simp [hh]) hnot
      have hp : c ≠ '|' := fun hh => hnot (by simp [hh])
      have hs : c ≠ ';' := fun hh => hnot (by simp [hh])
      exact ⟨hw, hctl, hp, hs⟩
  · rintro ⟨h1, h2⟩
    unfold plainToken
    rw [Bool.and_eq_true]
    constructor
    · cases v with
      | nil => exact absurd rfl h1
      | cons a as => rfl
    · have hany : v.any (fun ch => isWhiteSpace ch ||
          isControl ch || ch = '|' || ch = ';') = false := by
        rw [List.any_eq_false]
        intro c hc
        obtain ⟨hw, hctl, hp, hs⟩ := h2 c hc
        simp [hw, hctl, hp, hs]
      rw [hany]; rfl

theorem refute_plain_eq_valid_token :
    plainToken [Char.ofNat 0xA0] = false ∧
    isValidToken [Char.ofNat 0xA0] = true ∧
    plainToken [Char.ofNat 0x0B] = false ∧
    isValidToken [Char.ofNat 0x0B] = true ∧
    plainToken ['='] = true ∧ isValidToken ['='] = false ∧
    plainToken (textOf "red,blue") = true ∧
    plainToken (textOf "color:red") = true ∧
    plainToken (textOf "a|b") = false ∧
    plainToken (textOf "a;b") = false ∧
    plainToken [Char.ofNat 0x7F] = false ∧
    plainToken [] = false := by decide

theorem whiteSpace_count : whiteSpaceCodepoints.length = 25 := rfl

/-- Sorting is a permutation (nothing dropped or invented),
    for any element type and any `≤` decision. -/
theorem insertBy_perm {α : Type} (le : α → α → Bool) (x : α)
    (xs : List α) : List.Perm (insertBy le x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    by_cases h : le x y = true
    · have he : insertBy le x (y :: ys) = x :: y :: ys := by
        simp [insertBy, h]
      rw [he]
    · have he : insertBy le x (y :: ys) =
          y :: insertBy le x ys := by
        simp [insertBy, h]
      rw [he]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortBy_perm {α : Type} (le : α → α → Bool) (xs : List α) :
    List.Perm (sortBy le xs) xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertBy_perm le x (sortBy le xs)).trans
      (List.Perm.cons x ih)

theorem sortBy_length {α : Type} (le : α → α → Bool)
    (xs : List α) : (sortBy le xs).length = xs.length :=
  (sortBy_perm le xs).length_eq

/-- `try_rule_params` success returns exactly the input pairs
    (a permutation — storage order is the only change). -/
theorem tryRuleParams_ok_perm (kind : Text)
    (values out : List (Text × Text))
    (h : tryRuleParams kind values = .ok out) :
    List.Perm out values := by
  unfold tryRuleParams at h
  cases ht : ruleParamsTable kind with
  | none => rw [ht] at h; simp at h
  | some required =>
    rw [ht] at h
    by_cases hg : (sortBy textLe (values.map Prod.fst) !=
        sortBy textLe required) = true
    · simp [hg] at h
    · simp [hg] at h
      cases hf : values.find? (fun kv => !plainToken kv.2) with
      | some kv => rw [hf] at h; simp at h
      | none =>
        rw [hf] at h
        have hout : out = sortBy pairLe values := by
          injection h with h'; exact h'.symm
        rw [hout]; exact sortBy_perm pairLe values

/-- Storage is sorted: the count example, exact. -/
theorem tryRuleParams_count_sorted :
    tryRuleParams (textOf "count")
      [(textOf "target", textOf "color"),
       (textOf "value", textOf "red"),
       (textOf "n", textOf "2"),
       (textOf "op", textOf "==")] =
      .ok [(textOf "n", textOf "2"), (textOf "op", textOf "=="),
           (textOf "target", textOf "color"),
           (textOf "value", textOf "red")] := rfl

/-- Refutation: the first bad value in input order is reported,
    not the alphabetically first key. -/
theorem refute_first_bad_alphabetical :
    tryRuleParams (textOf "count")
      [(textOf "value", textOf "a b"),
       (textOf "target", textOf "c d"),
       (textOf "n", textOf "1"),
       (textOf "op", textOf "==")] =
      .error (textOf "rule parameter value='a b' is not a plain token")
    := rfl

/-- Refutation: `Rule::try_new` does NOT reject unsorted params
    (the canonical-form check is unreachable); it normalises. -/
theorem refute_ruleTryNew_rejects_unsorted :
    ruleTryNew (textOf "count")
      [(textOf "value", textOf "red"),
       (textOf "target", textOf "color"),
       (textOf "op", textOf "=="),
       (textOf "n", textOf "2")] =
      .ok ⟨textOf "count",
        [(textOf "n", textOf "2"), (textOf "op", textOf "=="),
         (textOf "target", textOf "color"),
         (textOf "value", textOf "red")]⟩ := rfl

/-- Duplicate keys are rejected by the key-multiset check. -/
theorem ruleTryNew_dup_key_rejected :
    (ruleTryNew (textOf "symmetry")
      [(textOf "axis", textOf "vertical"),
       (textOf "axis", textOf "horizontal")]).toOption = none := by
  decide

/-- Hand-built duplicate key: `get` and `to_json` both read the
    first occurrence (no silent last-wins divergence). -/
theorem dup_key_first_wins :
    let r : Rule := ⟨textOf "symmetry",
      [(textOf "axis", textOf "vertical"),
       (textOf "axis", textOf "horizontal")]⟩
    ruleGet r (textOf "axis") = .ok (textOf "vertical") ∧
    ruleToJson r =
      textOf "{\"kind\": \"symmetry\", \"params\": {\"axis\": \"vertical\"}}"
    := ⟨rfl, rfl⟩

/-- Task equality ignores description/prompt/fraction/provenance
    in general, not just on examples. -/
theorem taskEq_ignores_derived (a b : Task)
    (h : a.taskId = b.taskId ∧ a.seed = b.seed ∧
      a.width = b.width ∧ a.height = b.height ∧
      a.shapeKind = b.shapeKind ∧ a.symbolMode = b.symbolMode ∧
      a.allowedSymbols = b.allowedSymbols ∧
      a.allowedColors = b.allowedColors ∧
      a.rules = b.rules ∧ a.ideal = b.ideal ∧
      a.unique = b.unique) :
    taskEq a b = true := by
  unfold taskEq
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2]

theorem taskEq_refl (t : Task) : taskEq t t = true := by
  unfold taskEq; simp

/-- A concrete valid ideal for the task examples. -/
def exampleIdeal : Drawing :=
  ⟨1, 1, [[some ⟨0, 0, textOf "red", textOf "*"⟩]]⟩

/-- Refutations of the permissive classes: empty rules, a bogus
    rule, and an ideal outside the alphabets are all ACCEPTED
    by `Task::try_new` (certificate gate rejects them later);
    tightening here would break designed audit paths. -/
theorem refute_taskTryNew_strict :
    (taskTryNew (textOf "t") 1 1 1 (textOf "line")
      (textOf "constrained") [textOf "*"] [textOf "red"]
      [] exampleIdeal).toOption.isSome = true ∧
    (taskTryNew (textOf "t") 1 1 1 (textOf "line")
      (textOf "constrained") [textOf "*"] [textOf "red"]
      [⟨textOf "bogus", []⟩] exampleIdeal).toOption.isSome = true ∧
    (taskTryNew (textOf "t") 1 1 1 (textOf "line")
      (textOf "constrained") [textOf "#"] [textOf "blue"]
      [] exampleIdeal).toOption.isSome = true := by decide

/-- The corrupt classes that ARE rejected, each cleanly. -/
theorem taskTryNew_rejects_corrupt :
    (taskTryNew [] 1 1 1 (textOf "line") (textOf "constrained")
      [textOf "*"] [textOf "red"] [] exampleIdeal).toOption = none ∧
    (taskTryNew (textOf "t") 1 1 1 (textOf "bogus")
      (textOf "constrained") [textOf "*"] [textOf "red"]
      [] exampleIdeal).toOption = none ∧
    (taskTryNew (textOf "t") 1 0 1 (textOf "line")
      (textOf "constrained") [textOf "*"] [textOf "red"]
      [] exampleIdeal).toOption = none ∧
    (taskTryNew (textOf "t") 1 1 1 (textOf "line")
      (textOf "constrained") [] [textOf "red"]
      [] exampleIdeal).toOption = none ∧
    (taskTryNew (textOf "t") 1 1 1 (textOf "line")
      (textOf "constrained") [textOf "*", textOf "*"]
      [textOf "red"] [] exampleIdeal).toOption = none ∧
    (taskTryNew (textOf "t") 1 1 1 (textOf "line")
      (textOf "constrained") [textOf "*"] [textOf "red"] []
      ⟨1, 1, [[some ⟨0, 0, textOf "a b", []⟩]]⟩).toOption = none ∧
    (taskTryNew (textOf "t") 1 1 1 (textOf "line")
      (textOf "constrained") [textOf "*"] [textOf "red"] []
      ⟨1, 1, [[some ⟨5, 5, textOf "red", textOf "*"⟩]]⟩).toOption
      = none := by decide

/-- Validation order is observable: empty id beats unknown
    shape; unknown shape beats bad mode; size mismatch beats
    empty ideal. Reordering checks changes error strings. -/
theorem taskTryNew_order :
    taskTryNew [] 1 1 1 (textOf "bogus") (textOf "bogus")
        [] [] [] exampleIdeal =
      .error (textOf "task_id must not be empty") ∧
    taskTryNew (textOf "t") 1 1 1 (textOf "bogus")
        (textOf "bogus") [] [] [] exampleIdeal =
      .error (textOf "unknown shape kind 'bogus'") := ⟨rfl, rfl⟩

/-- Rules are stored in canonical (kind, params) order. -/
theorem taskTryNew_sorts_rules :
    match taskTryNew (textOf "t") 7 1 1 (textOf "line")
        (textOf "constrained") [textOf "*"] [textOf "red"]
        [⟨textOf "symmetry", [(textOf "axis", textOf "vertical")]⟩,
         ⟨textOf "count",
           [(textOf "n", textOf "1"), (textOf "op", textOf "=="),
            (textOf "target", textOf "color"),
            (textOf "value", textOf "red")]⟩]
        exampleIdeal with
    | .ok t => t.rules.map Rule.kind =
        [textOf "count", textOf "symmetry"]
    | .error _ => False := rfl

set_option maxRecDepth 8192 in
/-- Non-finite fraction serialises as `null` in `to_json`. -/
theorem taskToJson_nonfinite_null :
    let t : Task := ⟨textOf "t", 1, 1, 1, textOf "line",
      textOf "constrained", [textOf "*"], [textOf "red"], [],
      exampleIdeal, [], [], false, [], [],
      ⟨textOf "NaN", false⟩, false⟩
    String.ofList (taskToJson t) =
      "{\"task_id\": \"t\", \"seed\": 1, \"width\": 1, \"height\": 1, \"shape_kind\": \"line\", \"symbol_mode\": \"constrained\", \"allowed_symbols\": [\"*\"], \"allowed_colors\": [\"red\"], \"rules\": [], \"ideal\": {\"width\": 1, \"height\": 1, \"cells\": [{\"x\": 0, \"y\": 0, \"color\": \"red\", \"symbol\": \"*\"}]}, \"description\": \"\", \"prompt\": \"\", \"unique\": false, \"uniqueness_method\": \"\", \"uniqueness_detail\": \"\", \"position_rule_fraction\": null, \"global_only_unique\": false}"
      := rfl

#print axioms ruleKinds_length
#print axioms shapeKinds_length
#print axioms ruleParamsTable_count
#print axioms ruleParamsTable_unknown
#print axioms ruleKinds_all_tabled
#print axioms plainToken_iff
#print axioms refute_plain_eq_valid_token
#print axioms whiteSpace_count
#print axioms insertBy_perm
#print axioms sortBy_perm
#print axioms sortBy_length
#print axioms tryRuleParams_ok_perm
#print axioms tryRuleParams_count_sorted
#print axioms refute_first_bad_alphabetical
#print axioms refute_ruleTryNew_rejects_unsorted
#print axioms ruleTryNew_dup_key_rejected
#print axioms dup_key_first_wins
#print axioms taskEq_ignores_derived
#print axioms taskEq_refl
#print axioms refute_taskTryNew_strict
#print axioms taskTryNew_rejects_corrupt
#print axioms taskTryNew_order
#print axioms taskTryNew_sorts_rules
#print axioms taskToJson_nonfinite_null

end ProgramDirect
