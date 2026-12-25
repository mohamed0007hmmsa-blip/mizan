/-
  LeaderboardDirect — direct Lean model of
  `crates/engine-cli/src/leaderboard.rs` (Team4 next4,
  2026-12-24; partial -> direct upgrade).

  Step-for-step mirror of every public item: `Track` (all
  seven tracks, report order, machine names, human labels),
  `track_of` (the exact precedence chain: relational, READ,
  noise/mixed, glyph, custom, semantic/compositional, the
  eight spatial families, else loud error), `TrackStats`
  (`add`, the three finite means), `ModelEntry`,
  `entry_from_jsonl` / `entry_from_jsonl_with_provenance`
  (locked attrition rule, error+verdict refusal, corrupt-row
  refusals, provenance gate, verdict/content/form/economy
  range gates, duplicate collapse only on exact agreement,
  provider-error/scored id consistency), `comparability`,
  `pct` / `stats_cells`, `render_markdown` and `render_json`
  (track rows first, overall only alongside, no-data as `—` /
  `null`, comparability warning).

  Representation, named exactly:
  * Input rows are modelled after JSON parsing: a `Field` is
    the `JsonValue` kind the Rust code branches on (missing /
    null / bool / int-literal / float / string / other).
    The JSON parser itself lives in `custom.rs` (a different
    segment, still partial-model) and is not mirrored here;
    bad-JSON and non-object rows are the two `ErrKind`s this
    segment raises before field logic, modelled as row kinds.
    `num` mirrors Rust exactly: int literals parse as exact
    rationals, floats are exact rationals in the differential
    set, everything else is `none`. A float field carries
    `Option Rat` (`none` = NaN/inf, which JSON text cannot
    literally carry but forged rows can).
  * Errors are modelled as an `ErrKind` enum, one constructor
    per loud-error branch in Rust order; the differential
    check maps each Rust error message to its kind. Error
    message text itself is not modelled.
  * Sums are exact `Rat`; a forged non-finite sum is
    `Option Rat` `none`, and finite means of it are `none`
    (no data), exactly as Rust renders NaN/inf sums.
  * Rendering: markdown is mirrored byte-for-byte for
    decimal-exact inputs (`pct` rounds the exact rational
    percent to one decimal, half to even; Rust
    `{:.1}` rounds the binary `f64`, so exact decimal ties
    are the declared boundary and are excluded from the
    differential set). JSON means are rendered as exact
    decimals when the rational terminates, else as a
    fraction string is NOT emitted — the model emits the
    decimal expansion rounded to 12 places; the differential
    check parses both JSON outputs and compares numbers
    within 1e-9, strings/structure exactly. Rust `f64`
    `Display` shortest-repr bytes are not claimed.
  * `scored_ids` order is Rust `BTreeMap` key order (byte
    order); the model sorts by codepoint list, identical for
    the ASCII ids in the differential set.
  * Nothing here re-verifies input provenance beyond the
    gates the Rust code itself applies; a forged `ModelEntry`
    remains forgeable plain data. Model != executed Rust
    (correspondence is differential-tested, not extracted;
    executed Rust = Lean remains 0 segments). No sculpting
    leaf moves. The abstract partition theorem is in
    `Leaderboard.lean`.
-/

import Foundation

namespace LeaderboardDirect

/-- One capability track (branch), Rust `Track`. -/
inductive Track where
  | spatial2d | noiseMultilingual | glyphDrawing
  | semanticCompositional | customQuestion | readEconomy
  | relationalRules
deriving DecidableEq, Repr, Inhabited

/-- `Track::ALL`, report order. -/
def Track.all : List Track :=
  [.spatial2d, .noiseMultilingual, .glyphDrawing,
   .semanticCompositional, .customQuestion, .readEconomy,
   .relationalRules]

/-- `Track::name`, stable machine name. -/
def Track.name : Track → String
  | .spatial2d => "spatial_2d"
  | .noiseMultilingual => "noise_multilingual"
  | .glyphDrawing => "glyph_drawing"
  | .semanticCompositional => "semantic_compositional"
  | .customQuestion => "custom_question"
  | .readEconomy => "read_economy"
  | .relationalRules => "relational_rules"

/-- `Track::label`, human label. -/
def Track.label : Track → String
  | .spatial2d => "Spatial 2D"
  | .noiseMultilingual => "Noise / multilingual decoding"
  | .glyphDrawing => "Symbolic glyph drawing"
  | .semanticCompositional => "Semantic / compositional"
  | .customQuestion => "Custom question"
  | .readEconomy => "READ description economy"
  | .relationalRules => "Dynamic relational rules"

/-- ASCII lowercasing, Rust `to_ascii_lowercase`. -/
def lowerAscii (s : String) : String :=
  String.ofList (s.toList.map (fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c))

/-- Substring test on codepoint lists, Rust `str::contains`. -/
def containsSub (hay needle : List Char) : Bool :=
  match needle with
  | [] => true
  | _ =>
    (List.range (hay.length + 1)).any (fun i =>
      (hay.drop i).take needle.length == needle)

def containsStr (hay needle : String) : Bool :=
  containsSub hay.toList needle.toList

def startsWithStr (s pre : String) : Bool :=
  s.toList.take pre.toList.length == pre.toList

/-- The eight classic spatial families. -/
def spatialFamilies : List String :=
  ["symmetry", "tiling", "irregular", "pyramid",
   "symmetry_tiling", "symmetry_irregular",
   "symmetry_permuted", "tiling_permuted"]

/-- `track_of(family, id, extension)`: exact precedence
    chain; `none` is the loud unknown-family error. -/
def trackOf (family id : String) (extension : Option String) :
    Option Track :=
  let fam := lowerAscii family
  let ext := lowerAscii (extension.getD "")
  let idl := lowerAscii id
  if containsStr fam "relational" || containsStr ext "relational" then
    some .relationalRules
  else if containsStr fam "read" || containsStr ext "read"
      || startsWithStr idl "read" then
    some .readEconomy
  else if containsStr fam "noise" || containsStr fam "mixed"
      || containsStr ext "noise" || containsStr ext "mixed" then
    some .noiseMultilingual
  else if containsStr fam "glyph" || containsStr ext "glyph"
      || containsStr idl "glyph" then
    some .glyphDrawing
  else if containsStr fam "custom" || containsStr ext "custom" then
    some .customQuestion
  else if containsStr fam "semantic"
      || containsStr fam "compositional" then
    some .semanticCompositional
  else if spatialFamilies.contains fam then
    some .spatial2d
  else none

/-- Aggregated metrics for one track (or overall). Sums are
    `Option Rat`: `none` is a forged non-finite sum. -/
structure TrackStats where
  n : Nat
  strict : Nat
  contentPerfect : Nat
  contentErrorSum : Option Rat
  formErrorSum : Option Rat
  formN : Nat
  economySum : Option Rat
  economyN : Nat
deriving DecidableEq, Repr

def TrackStats.empty : TrackStats :=
  { n := 0, strict := 0, contentPerfect := 0,
    contentErrorSum := some 0, formErrorSum := some 0, formN := 0,
    economySum := some 0, economyN := 0 }

def addOpt (a : Option Rat) (b : Rat) : Option Rat :=
  a.map (fun x => x + b)

/-- `TrackStats::add`. -/
def TrackStats.add (s : TrackStats) (verdict contentError : Rat)
    (formError economy : Option Rat) : TrackStats :=
  { n := s.n + 1,
    strict := s.strict + (if verdict = 1 then 1 else 0),
    contentPerfect := s.contentPerfect
      + (if contentError = 0 then 1 else 0),
    contentErrorSum := addOpt s.contentErrorSum contentError,
    formErrorSum := match formError with
      | some f => addOpt s.formErrorSum f
      | none => s.formErrorSum,
    formN := s.formN + (if formError.isSome then 1 else 0),
    economySum := match economy with
      | some e => addOpt s.economySum e
      | none => s.economySum,
    economyN := s.economyN + (if economy.isSome then 1 else 0) }

/-- `finite_mean`: no rows or non-finite sum is no data. -/
def finiteMean (sum : Option Rat) (n : Nat) : Option Rat :=
  if n = 0 then none else sum.map (fun x => x / n)

def TrackStats.meanContentError (s : TrackStats) : Option Rat :=
  finiteMean s.contentErrorSum s.n

def TrackStats.meanFormError (s : TrackStats) : Option Rat :=
  finiteMean s.formErrorSum s.formN

def TrackStats.meanEconomy (s : TrackStats) : Option Rat :=
  finiteMean s.economySum s.economyN

/-- A parsed JSON field, the kinds Rust branches on. -/
inductive Field where
  | missing | null | bool (b : Bool) | int (s : String)
  | float (v : Option Rat) | str (s : String) | other
deriving DecidableEq, Repr

/-- Rust `num`: int literals parse, floats pass, else none.
    Int parse failure (overflow of `f64` parse is impossible
    for a literal; a malformed literal cannot come from the
    parser) is `none`, as `s.parse().ok()`. -/
def numField : Field → Option Rat
  | .int s => (s.toInt?).map (fun i => (i : Rat))
  | .float v => v
  | _ => none

def fieldPresent : Field → Bool
  | .missing => false
  | .null => false
  | _ => true

def fieldStr : Field → Option String
  | .str s => some s
  | _ => none

inductive RowKind where
  | object | badJson | nonObject | blank
deriving DecidableEq, Repr

/-- One input row after JSON parsing. `badJson` / `nonObject`
    are the pre-field loud errors. -/
structure Row where
  kind : RowKind
  id : Field
  family : Field
  extension : Field
  verdict : Field
  contentError : Field
  formError : Field
  economy : Field
  error : Field
  finishReason : Field
  unique : Field
  certificateMethod : Field
  checkerId : Field
  answerDomain : Field
  equivalence : Field
deriving DecidableEq, Repr

/-- One loud-error branch, in Rust order. -/
inductive ErrKind where
  | badJson | nonObject | providerFailedScored | errorAndScored
  | verdictNonNumeric | contentNonNumeric | onlyOneScored
  | notUnique | unrecognisedCertificate | lacksProvenance
  | invalidVerdictContent | scoredWithoutId | unknownFamily
  | formNonNumeric | formOutOfRange | economyNonNumeric
  | economyInvalid | duplicateDisagrees | errorAndScoredId
deriving DecidableEq, Repr

/-- A scored row as stored for duplicate comparison:
    (verdict, content, form, economy, track, family). -/
structure ScoredRow where
  verdict : Rat
  contentError : Rat
  formError : Option Rat
  economy : Option Rat
  track : Track
  family : String
deriving DecidableEq, Repr

/-- One model's leaderboard entry. -/
structure ModelEntry where
  label : String
  note : String
  tracks : List (Track × TrackStats)
  overall : TrackStats
  providerErrors : Nat
  providerErrorsWithoutId : Nat
  unscoredRows : Nat
  duplicatesCollapsed : Nat
  scoredIds : List String
deriving DecidableEq, Repr

/-- Fold state of `entry_from_jsonl_with_provenance`. -/
structure FoldState where
  scored : List (String × ScoredRow)
  errorIds : List String
  providerErrorsWithoutId : Nat
  unscoredRows : Nat
  duplicatesCollapsed : Nat
deriving DecidableEq, Repr

def FoldState.empty : FoldState :=
  { scored := [], errorIds := [], providerErrorsWithoutId := 0,
    unscoredRows := 0, duplicatesCollapsed := 0 }

/-- Rust `str::trim` on the fields it trims (id, error,
    provenance strings): ASCII whitespace trim is exact for
    the differential set; Unicode whitespace is the declared
    boundary. -/
def trimAscii (s : String) : String :=
  let ws : List Char := [' ', '\t', '\n', '\r']
  String.ofList ((s.toList.dropWhile (fun c => ws.contains c)).reverse
    |>.dropWhile (fun c => ws.contains c) |>.reverse)

def recognisedCertificates : List String :=
  ["propagation", "exhaustive", "propagation(private-constraints)",
   "extension-certificate", "relational-certificate",
   "mosaic-certificate", "injective-encoding", "equivalence-class"]

/-- The scored-row continuation: provenance, ranges, track,
    optional fields, duplicate collapse — Rust order. -/
def scoredStep (requireProvenance : Bool) (st : FoldState)
    (row : Row) (id : String) (verdict contentError : Rat) :
    Except ErrKind FoldState :=
  let proven := row.unique == .bool true
  let fieldsOk := [row.certificateMethod, row.checkerId,
      row.answerDomain, row.equivalence].all (fun f =>
    match fieldStr f with
    | some s => !(trimAscii s).isEmpty
    | none => false)
  if requireProvenance && (!proven || !fieldsOk) then
    .error .lacksProvenance
  else if !(verdict = 0 || verdict = 1)
      || !(0 ≤ contentError && contentError ≤ 1) then
    .error .invalidVerdictContent
  else if id.isEmpty then .error .scoredWithoutId
  else
    let family := (fieldStr row.family).getD ""
    match trackOf family id (fieldStr row.extension) with
    | none => .error .unknownFamily
    | some track =>
      let formField := optionalNum row.formError
      match formField with
      | .error k => .error k
      | .ok formError =>
        if (match formError with
            | some f => !(0 ≤ f && f ≤ 1)
            | none => false) then .error .formOutOfRange
        else
          match optionalNumEconomy row.economy with
          | .error k => .error k
          | .ok economy =>
            if (match economy with
                | some e => decide (e < 0)
                | none => false) then .error .economyInvalid
            else
              let parsed : ScoredRow :=
                { verdict := verdict, contentError := contentError,
                  formError := formError, economy := economy,
                  track := track, family := family }
              match st.scored.lookup id with
              | some prev =>
                if prev == parsed then
                  .ok { st with
                    duplicatesCollapsed := st.duplicatesCollapsed + 1 }
                else .error .duplicateDisagrees
              | none =>
                .ok { st with scored := st.scored ++ [(id, parsed)] }
where
  optionalNum (f : Field) : Except ErrKind (Option Rat) :=
    match f with
    | .missing => .ok none
    | .null => .ok none
    | _ => match numField f with
      | some v => .ok (some v)
      | none => .error .formNonNumeric
  optionalNumEconomy (f : Field) : Except ErrKind (Option Rat) :=
    match f with
    | .missing => .ok none
    | .null => .ok none
    | _ => match numField f with
      | some v => .ok (some v)
      | none => .error .economyNonNumeric

/-- One row step, checks in exact Rust order. -/
def stepRow (requireProvenance : Bool) (st : FoldState) (row : Row) :
    Except ErrKind FoldState :=
  match row.kind with
  | .blank => .ok st
  | .badJson => .error .badJson
  | .nonObject => .error .nonObject
  | .object =>
    let id := trimAscii ((fieldStr row.id).getD "")
    let verdict := numField row.verdict
    let contentError := numField row.contentError
    let hasError : Bool := match row.error with
      | .missing => false
      | .null => false
      | .str s => !(trimAscii s).isEmpty
      | _ => true
    let finish := (fieldStr row.finishReason).getD ""
    if (finish == "failed" || finish == "error"
        || finish == "provider_error")
        && (verdict.isSome || contentError.isSome) then
      .error .providerFailedScored
    else if hasError then
      if verdict.isSome || contentError.isSome then
        .error .errorAndScored
      else if id.isEmpty then
        .ok { st with
          providerErrorsWithoutId := st.providerErrorsWithoutId + 1 }
      else if st.errorIds.contains id then .ok st
      else .ok { st with errorIds := st.errorIds ++ [id] }
    else if fieldPresent row.verdict && verdict.isNone then
      .error .verdictNonNumeric
    else if fieldPresent row.contentError && contentError.isNone then
      .error .contentNonNumeric
    else
      match verdict, contentError with
      | some v, some ce =>
        if row.unique == .bool false then .error .notUnique
        else
          match fieldStr row.certificateMethod with
          | some method =>
            if recognisedCertificates.contains method then
              scoredStep requireProvenance st row id v ce
            else .error .unrecognisedCertificate
          | none => scoredStep requireProvenance st row id v ce
      | _, _ =>
        if verdict.isSome || contentError.isSome then
          .error .onlyOneScored
        else .ok { st with unscoredRows := st.unscoredRows + 1 }

/-- Codepoint-list order for scored ids (BTreeMap byte order
    on ASCII). -/
def idLe (a b : String) : Bool :=
  go a.toList b.toList
where
  go : List Char → List Char → Bool
    | [], _ => true
    | _ :: _, [] => false
    | x :: xs, y :: ys =>
      if x == y then go xs ys else x.toNat ≤ y.toNat

def sortIds : List String → List String
  | [] => []
  | x :: xs =>
    sortIds (xs.filter (fun y => idLe y x))
      ++ [x] ++ sortIds (xs.filter (fun y => !idLe y x))
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_unattach]
    apply Nat.lt_succ_of_le
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Finalize: per-track and overall stats from the scored
    map (insertion order here; Rust iterates BTreeMap order —
    sums of exact rationals are order-free, counts too), then
    the error/scored id consistency gate. -/
def finalize (label note : String) (st : FoldState) :
    Except ErrKind ModelEntry :=
  if st.errorIds.any (fun id => (st.scored.lookup id).isSome) then
    .error .errorAndScoredId
  else
    let trackStats := Track.all.map (fun t =>
      (t, st.scored.foldl (fun acc p =>
        if p.2.track == t then
          acc.add p.2.verdict p.2.contentError p.2.formError p.2.economy
        else acc) TrackStats.empty))
    let overallStats := st.scored.foldl (fun acc p =>
      acc.add p.2.verdict p.2.contentError p.2.formError p.2.economy)
      TrackStats.empty
    Except.ok ({ label := label, note := note,
                  tracks := trackStats, overall := overallStats,
                  providerErrors := st.errorIds.length
                  + st.providerErrorsWithoutId,
                  providerErrorsWithoutId := st.providerErrorsWithoutId,
                  unscoredRows := st.unscoredRows,
                  duplicatesCollapsed := st.duplicatesCollapsed,
                  scoredIds := sortIds (st.scored.map Prod.fst) } : ModelEntry)

/-- `entry_from_jsonl_with_provenance` over parsed rows. -/
def entryFromRows (label note : String) (rows : List Row)
    (requireProvenance : Bool) : Except ErrKind ModelEntry :=
  match rows.foldl (fun acc row => acc >>= fun st =>
      stepRow requireProvenance st row) (.ok FoldState.empty) with
  | .error k => .error k
  | .ok st => finalize label note st

/-- `entry_from_jsonl`: provenance not required. -/
def entryFromRowsLegacy (label note : String) (rows : List Row) :
    Except ErrKind ModelEntry :=
  entryFromRows label note rows false

/-- `comparability`: (same set for all, common count,
    per-entry (label, scored n, only-this-entry count)). -/
def comparability (entries : List ModelEntry) :
    Bool × Nat × List (String × Nat × Nat) :=
  let sets := entries.map (fun e => e.scoredIds)
  let same := match sets with
    | [] => true
    | s0 :: rest => rest.all (fun s => s == s0)
  let common := match sets with
    | [] => 0
    | s0 :: rest =>
      (s0.filter (fun id => rest.all (fun s => s.contains id))).length
  let perModel := entries.zipIdx.map (fun p =>
    let only := (p.1.scoredIds.filter (fun id =>
      (entries.zipIdx).all (fun q =>
        q.2 == p.2 || !(q.1.scoredIds.contains id)))).length
    (p.1.label, p.1.scoredIds.length, only))
  (same, common, perModel)

def padLeft (s : String) (n : Nat) (c : Char) : String :=
  String.ofList (List.replicate (n - s.length) c) ++ s

/-- Exact decimal rendering of a rational to `places`
    digits after the point, half to even. -/
def renderDecimal (v : Rat) (places : Nat) : String :=
  let scale : Nat := 10 ^ places
  let neg := v < 0
  let a := if neg then -v else v
  let scaled := a * scale
  -- round half to even, matching Rust `{:.1}` / `{:.3}` on
  -- exact (dyadic) ties; non-dyadic decimal ties are the
  -- declared boundary (binary f64 sits off the tie).
  let fl := scaled.floor
  let frac := scaled - fl
  let rounded : Nat :=
    if frac > 1 / 2 then (fl + 1).toNat
    else if frac = 1 / 2 && fl % 2 = 1 then (fl + 1).toNat
    else fl.toNat
  let intPart := rounded / scale
  let fracPart := rounded % scale
  let fracStr := padLeft (toString fracPart) places '0'
  (if neg && rounded != 0 then "-" else "")
    ++ toString intPart
    ++ (if places = 0 then "" else "." ++ fracStr)

/-- `pct`: one-decimal percent, non-finite/no-data as `—`. -/
def pct (x : Option Rat) : String :=
  match x with
  | some v => renderDecimal (v * 100) 1 ++ "%"
  | none => "—"

/-- `stats_cells`: empty track is five `—`, never zeros. -/
def statsCells (s : TrackStats) : String :=
  if s.n = 0 then "— | — | — | — | —"
  else
    let economy := match s.meanEconomy with
      | some e => renderDecimal e 3
      | none => "—"
    s!"{s.n} | {s.strict}/{s.n} | {s.contentPerfect} | {pct s.meanContentError} | {economy}"

/-- `engine-core::json_escape` / `json_str` mirror. -/
def jsonEscape (s : String) : String :=
  String.ofList (s.toList.flatMap (fun c =>
    match c with
    | '"' => ['\\', '"']
    | '\\' => ['\\', '\\']
    | '\n' => ['\\', 'n']
    | '\r' => ['\\', 'r']
    | '\t' => ['\\', 't']
    | c =>
      if c.toNat < 0x20 then

        ("\\u" ++ padLeft (String.ofList (Nat.toDigits 16 c.toNat)) 4 '0').toList
      else [c]))

def jsonStr (s : String) : String := "\"" ++ jsonEscape s ++ "\""

def joinStr (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinStr sep xs

/-- `render_markdown`: tracks first, overall only alongside. -/
def renderMarkdown (entries : List ModelEntry) : String :=
  let header := "# Mizan leaderboard by track\n\n"
    ++ "Results are split into capability tracks (branches) first; "
    ++ "the overall row is reported only alongside them, never as a "
    ++ "single merged number. A track shown as — has no scored "
    ++ "tasks yet (no data, not zero). Strict = verdict 1 (the "
    ++ "proven ideal exactly); content-perfect = content error 0.\n\n"
  if entries.isEmpty then
    header ++ "No models supplied: no data (not a zero score for anyone).\n"
  else
    let (sameSet, common, perModel) := comparability entries
    let compText :=
      if entries.length > 1 && !sameSet then
        let detail := joinStr "; " (perModel.map (fun p =>
          s!"{p.1} scored n={p.2.1} ({p.2.2} only in {p.1})"))
        s!"**Comparability warning:** the scored task sets differ ({detail}; {common} task(s) scored by every model). Denominators are unequal, so the overall rows below are NOT directly comparable as one headline; compare per track and on the common tasks only.\n\n"
      else if entries.length > 1 then
        s!"Comparability: every model scored the same {common} task(s); denominators are equal.\n\n"
      else ""
    header ++ compText ++ joinStr "" (entries.map (fun e =>
      s!"## {e.label}\n\n"
      ++ (if e.note.isEmpty then "" else s!"{e.note}\n\n")
      ++ "| Track | Tasks | Strict | Content-perfect | Mean content error | Mean economy (READ) |\n|---|---:|---:|---:|---:|---:|\n"
      ++ joinStr "" (Track.all.map (fun t =>
          let s := (e.tracks.lookup t).getD TrackStats.empty
          s!"| {t.label} | {statsCells s} |\n"))
      ++ s!"| **Overall** | {statsCells e.overall} |\n\n"
      ++ s!"Provider-error tasks never scored: {e.providerErrors} ({e.providerErrorsWithoutId} without a task id). Unscored/raw rows: {e.unscoredRows}. Duplicate scored rows collapsed (streaming + batch, identical): {e.duplicatesCollapsed}.\n\n"))

/-- JSON number for a mean: exact decimal to 12 places,
    trailing zeros trimmed (Rust `Display` bytes not claimed;
    differential compares parsed numbers). -/
def jsonNum (x : Option Rat) : String :=
  match x with
  | none => "null"
  | some v =>
    let s := renderDecimal v 12
    let trimmed := (s.toList.reverse.dropWhile (fun c => c == '0')).reverse
    let trimmed2 := if trimmed.getLast? == some '.' then
        trimmed.dropLast else trimmed
    String.ofList trimmed2

def statsJson (s : TrackStats) : String :=
  s!"\{\"n\":{s.n},\"strict\":{s.strict},\"content_perfect\":{s.contentPerfect},\"mean_content_error\":{jsonNum s.meanContentError},\"mean_form_error\":{jsonNum s.meanFormError},\"mean_economy\":{jsonNum s.meanEconomy}}"

/-- `render_json` with the same track split. -/
def renderJson (entries : List ModelEntry) : String :=
  let models := entries.map (fun e =>
    let tracks := joinStr "," (Track.all.map (fun t =>
      let s := (e.tracks.lookup t).getD TrackStats.empty
      s!"\"{t.name}\":{statsJson s}"))
    s!"\{\"label\":{jsonStr e.label},\"note\":{jsonStr e.note},\"tracks\":\{{tracks}},\"overall\":{statsJson e.overall},\"provider_errors\":{e.providerErrors},\"provider_errors_without_id\":{e.providerErrorsWithoutId},\"unscored_rows\":{e.unscoredRows},\"duplicates_collapsed\":{e.duplicatesCollapsed},\"scored_task_ids\":[{joinStr "," (e.scoredIds.map jsonStr)}]}")
  let (sameSet, common, perModel) := comparability entries
  let perModelJson := joinStr "," (perModel.map (fun p =>
    s!"\{\"label\":{jsonStr p.1},\"scored_n\":{p.2.1},\"only_in_this_model\":{p.2.2}}"))
  let compJson :=
    if entries.isEmpty then
      "{\"status\":\"no_data\",\"same_scored_task_set\":null,\"common_scored_tasks\":0,\"per_model\":[]}"
    else
      s!"\{\"status\":\"{if sameSet then "comparable" else "unequal_denominators"}\",\"same_scored_task_set\":{sameSet},\"common_scored_tasks\":{common},\"per_model\":[{perModelJson}],\"warning\":{if sameSet then "null" else jsonStr "scored task sets differ; overall rows are not directly comparable"}}"
  s!"\{\"leaderboard\":[{joinStr "," models}],\"comparability\":{compJson}}"


/-- Decidable equality on entry results (for anchors). -/
instance : DecidableEq (Except ErrKind ModelEntry)
  | .ok a, .ok b =>
    if h : a = b then isTrue (by rw [h])
    else isFalse (fun hc => h (Except.ok.inj hc))
  | .error a, .error b =>
    if h : a = b then isTrue (by rw [h])
    else isFalse (fun hc => h (Except.error.inj hc))
  | .ok _, .error _ => isFalse (fun hc => by cases hc)
  | .error _, .ok _ => isFalse (fun hc => by cases hc)

/-! ## Anchors and governing laws. -/

/-- Row builder for anchors: all fields missing by default. -/
def mkRow : Row :=
  { kind := .object, id := .missing, family := .missing,
    extension := .missing, verdict := .missing,
    contentError := .missing, formError := .missing,
    economy := .missing, error := .missing,
    finishReason := .missing, unique := .missing,
    certificateMethod := .missing, checkerId := .missing,
    answerDomain := .missing, equivalence := .missing }

theorem track_names_labels :
    Track.all.map Track.name
      = ["spatial_2d", "noise_multilingual", "glyph_drawing",
         "semantic_compositional", "custom_question",
         "read_economy", "relational_rules"]
      ∧ Track.all.length = 7 := by decide +kernel

/-- Precedence: relational beats READ beats noise beats
    glyph beats custom beats semantic; spatial is exact-match
    only; unknown is loud (`none`). -/
theorem track_of_precedence :
    trackOf "relational-read" "read1" none = some .relationalRules
      ∧ trackOf "read-noise" "x" none = some .readEconomy
      ∧ trackOf "noise-glyph" "glyph1" none = some .noiseMultilingual
      ∧ trackOf "glyph-custom" "x" none = some .glyphDrawing
      ∧ trackOf "custom-semantic" "x" none = some .customQuestion
      ∧ trackOf "semantic" "x" none = some .semanticCompositional
      ∧ trackOf "compositional" "x" none = some .semanticCompositional
      ∧ trackOf "SYMMETRY" "x" none = some .spatial2d
      ∧ trackOf "symmetry_tiling" "x" none = some .spatial2d
      ∧ trackOf "mystery" "x" none = none
      ∧ trackOf "symmetry2" "x" none = none
      ∧ trackOf "" "read-9" none = some .readEconomy
      ∧ trackOf "" "x" (some "mixed-language") = some .noiseMultilingual
      := by decide +kernel

/-- Every classic spatial family classifies spatial. -/
theorem spatial_families_all_spatial :
    spatialFamilies.all (fun f => trackOf f "x" none == some .spatial2d)
      = true := by decide +kernel

/-- `add` counts exactly: n +1, strict iff verdict 1,
    content-perfect iff content error 0, optional sums only
    over rows carrying them. -/
theorem stats_add_counts (s : TrackStats) (v ce : Rat)
    (f e : Option Rat) :
    (s.add v ce f e).n = s.n + 1
      ∧ (s.add v ce f e).strict
        = s.strict + (if v = 1 then 1 else 0)
      ∧ (s.add v ce f e).contentPerfect
        = s.contentPerfect + (if ce = 0 then 1 else 0)
      ∧ (s.add v ce f e).formN
        = s.formN + (if f.isSome then 1 else 0)
      ∧ (s.add v ce f e).economyN
        = s.economyN + (if e.isSome then 1 else 0) := by
  unfold TrackStats.add
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- No rows or a non-finite sum is no data, never zero. -/
theorem finite_mean_no_data (sum : Option Rat) (n : Nat) :
    finiteMean sum 0 = none ∧ finiteMean none n = none := by
  unfold finiteMean
  constructor
  · simp
  · by_cases hn : n = 0 <;> simp [hn]

/-- The Rust `SAMPLE` battery, exact: 6 scored, 3 strict,
    1 duplicate collapsed, 1 provider error, 1 unscored. -/
theorem sample_entry_exact :
    let rows : List Row :=
      [{ mkRow with id := .str "sym25", family := .str "symmetry", verdict := .int "1", contentError := .int "0", formError := .int "0" },
       { mkRow with id := .str "sym25", family := .str "symmetry", verdict := .int "1", contentError := .int "0", formError := .int "0" },
       { mkRow with id := .str "sem_glyph_ya", family := .str "semantic", verdict := .int "0", contentError := .float (some (1/4)), formError := .float (some (1/4)) },
       { mkRow with id := .str "noise1", family := .str "noise-channel", verdict := .int "1", contentError := .int "0", formError := .int "0" },
       { mkRow with id := .str "read1", family := .str "read", verdict := .int "1", contentError := .int "0", formError := .int "0", economy := .float (some (4/5)) },
       { mkRow with id := .str "cust1", family := .str "custom", verdict := .int "0", contentError := .float (some (1/2)), formError := .float (some (1/2)) },
       { mkRow with id := .str "comp1", family := .str "compositional", verdict := .int "0", contentError := .float (some (1/10)), formError := .float (some (1/10)) },
       { mkRow with id := .str "later", family := .str "tiling", error := .str "quota", verdict := .null },
       { mkRow with id := .str "raw", family := .str "tiling" }]
    (match entryFromRowsLegacy "m" "note" rows with
    | .ok e => decide (e.overall.n = 6 ∧ e.overall.strict = 3
        ∧ e.duplicatesCollapsed = 1 ∧ e.providerErrors = 1
        ∧ e.unscoredRows = 1
        ∧ (e.tracks.map (fun p => p.2.n)).sum = e.overall.n
        ∧ (e.tracks.map (fun p => p.2.strict)).sum = e.overall.strict
        ∧ e.scoredIds.length = 6)
    | .error _ => false) = true := by native_decide

/-- Empty input is no data: overall mean `none`, markdown
    carries `—`, JSON status `no_data`. -/
theorem empty_entry_no_data :
    (match entryFromRowsLegacy "m" "" [] with
    | .ok e => decide (e.overall.n = 0 ∧ e.overall.meanContentError = none
        ∧ containsStr (renderMarkdown [e]) "—" = true
        ∧ containsStr (renderJson []) "\"status\":\"no_data\"" = true
        ∧ containsStr (renderMarkdown []) "no data" = true)
    | .error _ => false) = true := by native_decide

/-! ## Refutations: corrupt evidence is never reinterpreted. -/

/-- Error + verdict is loud, not a model zero; provider-
    failed with verdict is loud (locked attrition); an id
    both error and scored is loud. -/
theorem refute_provider_error_counted :
    entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "b", family := .str "symmetry", verdict := .int "0", contentError := .int "1", error := .str "quota" }] = .error .errorAndScored
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "b2", family := .str "symmetry", verdict := .int "0", contentError := .int "1", finishReason := .str "failed" }]
        = .error .providerFailedScored
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "b3", error := .str "quota" },
         { mkRow with id := .str "b3", family := .str "symmetry", verdict := .int "1", contentError := .int "0" }]
        = .error .errorAndScoredId := by native_decide

/-- Half-scored, non-numeric, out-of-range and non-object
    rows are each loud with their own kind — none is dropped
    from the denominator silently. -/
theorem refute_corrupt_rows_dropped :
    entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "d", family := .str "symmetry", verdict := .int "1" }] = .error .onlyOneScored
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "f", family := .str "symmetry", verdict := .bool true, contentError := .int "0" }]
        = .error .verdictNonNumeric
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "g", family := .str "symmetry", verdict := .int "1", contentError := .int "0", formError := .int "9" }] = .error .formOutOfRange
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "h", family := .str "symmetry", verdict := .int "1", contentError := .int "0", economy := .int "-1" }] = .error .economyInvalid
      ∧ entryFromRowsLegacy "m" "" [{ mkRow with kind := .nonObject }]
        = .error .nonObject
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "x", family := .str "mystery", verdict := .int "1", contentError := .int "0" }]
        = .error .unknownFamily := by native_decide

/-- Disagreeing duplicates are loud in every scored field,
    including track/form/economy with verdict agreeing. -/
theorem refute_duplicate_averaged :
    entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "a", family := .str "symmetry", verdict := .int "1", contentError := .int "0" },
         { mkRow with id := .str "a", family := .str "symmetry", verdict := .int "0", contentError := .int "1" }]
        = .error .duplicateDisagrees
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "a", family := .str "symmetry", verdict := .int "1", contentError := .int "0", formError := .int "0" },
         { mkRow with id := .str "a", family := .str "noise-channel", verdict := .int "1", contentError := .int "0", formError := .float (some (1/2)), economy := .float (some (1/2)) }]
        = .error .duplicateDisagrees := by native_decide

/-- Provenance: legacy rows pass without it, fail with it
    required; explicit non-unique always fails; unrecognised
    certificate always fails. -/
theorem refute_provenance_optional_official :
    ((match entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "s", family := .str "symmetry", verdict := .int "1", contentError := .int "0" }] with
     | .ok _ => true | .error _ => false) = true)
      ∧ entryFromRows "m" ""
        [{ mkRow with id := .str "s", family := .str "symmetry", verdict := .int "1", contentError := .int "0" }] true
        = .error .lacksProvenance
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "s", family := .str "symmetry", verdict := .int "1", contentError := .int "0", unique := .bool false }] = .error .notUnique
      ∧ entryFromRowsLegacy "m" ""
        [{ mkRow with id := .str "s", family := .str "symmetry", verdict := .int "1", contentError := .int "0", certificateMethod := .str "trust-me" }]
        = .error .unrecognisedCertificate := by native_decide

/-- Unequal denominators carry the comparability warning;
    equal sets are explicitly comparable. -/
theorem refute_unequal_denominators_silent :
    let a := entryFromRowsLegacy "A" ""
      [{ mkRow with id := .str "x", family := .str "symmetry", verdict := .int "1", contentError := .int "0" },
       { mkRow with id := .str "y", family := .str "symmetry", verdict := .int "0", contentError := .int "1" }]
    let b := entryFromRowsLegacy "B" ""
      [{ mkRow with id := .str "x", family := .str "symmetry", verdict := .int "1", contentError := .int "0" }]
    (match a, b with
    | .ok ea, .ok eb => decide (containsStr (renderMarkdown [ea, eb])
          "Comparability warning" = true
        ∧ containsStr (renderMarkdown [ea, eb])
          "A scored n=2 (1 only in A)" = true
        ∧ containsStr (renderJson [ea, eb])
          "\"status\":\"unequal_denominators\"" = true
        ∧ containsStr (renderJson [ea, eb])
          "\"common_scored_tasks\":1" = true
        ∧ comparability [ea, eb] = (false, 1, [("A", 2, 1), ("B", 1, 0)]))
    | _, _ => false) = true := by native_decide

/-- A forged non-finite sum renders no-data, never NaN/inf:
    means are `none`, pct is `—`, JSON mean is `null`. -/
theorem refute_nonfinite_sum_rendered :
    let s : TrackStats :=
      { n := 2, strict := 1, contentPerfect := 1,
        contentErrorSum := none, formErrorSum := none, formN := 2,
        economySum := none, economyN := 2 }
    s.meanContentError = none ∧ s.meanFormError = none
      ∧ s.meanEconomy = none ∧ pct none = "—"
      ∧ pct (some 0) = "0.0%"
      ∧ containsStr (statsJson s) "\"mean_content_error\":null" = true
      ∧ containsStr (statsJson s) "NaN" = false := by native_decide

/-- Track precedence is not family equality: a semantic
    family with a glyph id still lands semantic (glyph checks
    family/extension/id, but semantic family containing
    "glyph" would land glyph) — the chain order is the law,
    and `read` as a substring captures `already`. -/
theorem refute_track_of_is_exact_family :
    trackOf "already" "x" none = some .readEconomy
      ∧ trackOf "semantic-glyph" "x" none = some .glyphDrawing
      ∧ trackOf "tiling" "glyph-3" none = some .glyphDrawing
      ∧ trackOf "tiling" "x" (some "relational-rules")
        = some .relationalRules := by native_decide


#print axioms track_names_labels
#print axioms track_of_precedence
#print axioms spatial_families_all_spatial
#print axioms stats_add_counts
#print axioms finite_mean_no_data
#print axioms sample_entry_exact
#print axioms empty_entry_no_data
#print axioms refute_provider_error_counted
#print axioms refute_corrupt_rows_dropped
#print axioms refute_duplicate_averaged
#print axioms refute_provenance_optional_official
#print axioms refute_unequal_denominators_silent
#print axioms refute_nonfinite_sum_rendered
#print axioms refute_track_of_is_exact_family

end LeaderboardDirect
