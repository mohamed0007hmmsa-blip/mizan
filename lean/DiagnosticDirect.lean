import AdaptiveDirect
import HelpersDirect

/-
  DiagnosticDirect — direct Lean model of
  `crates/engine-complexity/src/diagnostic.rs` (Team 3,
  2026-12-24; partial -> direct upgrade).

  Step-for-step mirror of every public item: `Axis::parse`/
  `name`, `Observation`, `Class::name`, `DomainProfile`,
  `classify`, `weakness_profile` (grouping order, corrupt-
  row filtering, contradictory-bracket rule, targeting,
  stable weakest-first sort), `parse_observations`
  (validation order and exact error strings), and
  `profile_json` (diagnostic-only flags by construction).
  `Track`/`level_params`/`MAX_LEVEL` are instantiated from
  `AdaptiveDirect`, `json_str` from `HelpersDirect`.

  Representation choices, named exactly:
  * Strings are `List Char`; `{:?}` debug formatting is
    `AdaptiveDirect.debugText` with its declared non-ASCII
    printability boundary.
  * An error rate `Option<f64>` is `Option ErrorRate`:
    `invalid` (None, NaN, ±inf, or outside `[0,1]` — every
    branch in this segment treats those identically: they
    never enter a mean) or `valid num den`, the exact
    rational `num/den` with `den > 0` and `num ≤ den`
    (representation invariant). Means are exact rationals;
    Rust computes the mean in `f64` (sum then divide), so
    the rendered 4-decimal mean and the mean tie-break in
    the sort can differ from the exact rational only when
    the exact mean lies within `f64` rounding distance
    (~2^-53 relative) of a 4-decimal tie or of another
    domain's mean. Declared float boundary, differentially
    checked on dyadic values where the `f64` sum is exact.
  * `classify` compares the exact rational pass rate with
    `1/2` and `4/5`; Rust compares the `f64` quotient with
    `0.5`/`0.8`. These agree unless the rate is within
    `f64` rounding distance of a threshold, which needs
    `trials` above ~10^15 — unreachable for a slice in
    memory. Same declared boundary for the sort's pass-rate
    comparison.
  * `{:.4}` formatting is modelled exactly for rationals:
    round-half-even at the fourth decimal, as Rust formats
    the exact binary value. Pass rate is the rational
    `passes/trials`, so its rendering is exact up to the
    same `f64` quotient boundary.
  * `str::trim` uses the Unicode `White_Space` property
    (25 codepoints, listed below); `usize` parse accepts an
    optional leading `+` and ASCII digits, overflow is an
    error, exactly as Rust.
  * Allocation behaviour is not modelled (unobservable).

  Correspondence evidence: differential check against
  executed Rust (exact counts in the team REPORT.md). This
  file does NOT prove compiled Rust = this model (executed
  Rust = Lean remains 0/92 segments).
-/

namespace DiagnosticDirect

abbrev Text := List Char

def textOf (s : String) : Text := s.toList

/-- `Axis`, declaration order is the `Ord` order. -/
inductive Axis where
  | size | coupling | permutation | content | dose | density
  | language | deviations | form
deriving DecidableEq, Repr

/-- Axis ordinal for `BTreeMap` key order. -/
def Axis.ord : Axis → Nat
  | .size => 0 | .coupling => 1 | .permutation => 2
  | .content => 3 | .dose => 4 | .density => 5
  | .language => 6 | .deviations => 7 | .form => 8

/-- `Axis::name`. -/
def Axis.name : Axis → Text
  | .size => textOf "size"
  | .coupling => textOf "coupling"
  | .permutation => textOf "permutation"
  | .content => textOf "content"
  | .dose => textOf "dose"
  | .density => textOf "density"
  | .language => textOf "language"
  | .deviations => textOf "deviations"
  | .form => textOf "form"

/-- `Axis::parse`, exact error. -/
def Axis.parse (name : Text) : Except Text Axis :=
  if name = textOf "size" then .ok .size
  else if name = textOf "coupling" then .ok .coupling
  else if name = textOf "permutation" then .ok .permutation
  else if name = textOf "content" then .ok .content
  else if name = textOf "dose" then .ok .dose
  else if name = textOf "density" then .ok .density
  else if name = textOf "language" then .ok .language
  else if name = textOf "deviations" then .ok .deviations
  else if name = textOf "form" then .ok .form
  else .error (textOf "unknown axis " ++
    AdaptiveDirect.debugText name)

/-- Error-rate representation (see header). -/
inductive ErrorRate where
  | invalid
  | valid (num den : Nat)
deriving DecidableEq, Repr

/-- `Observation`. -/
structure Observation where
  track : AdaptiveDirect.Track
  axis : Axis
  level : Nat
  passed : Bool
  contentError : ErrorRate
  formError : ErrorRate
deriving DecidableEq, Repr

/-- `Class`. -/
inductive Class where
  | weakness | strength | uncertain
deriving DecidableEq, Repr

/-- `Class::name`. -/
def Class.name : Class → Text
  | .weakness => textOf "weakness"
  | .strength => textOf "strength"
  | .uncertain => textOf "uncertain"

/-- Exact rational as `(num, den)`, `den > 0`, unreduced. -/
abbrev Rat := Prod Nat Nat

/-- Rational addition, unreduced. -/
def ratAdd (a b : Rat) : Rat :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

/-- Rational `≤` by cross-multiplication. -/
def ratLe (a b : Rat) : Bool := a.1 * b.2 ≤ b.1 * a.2

/-- `DomainProfile`; means are exact rationals. -/
structure DomainProfile where
  track : AdaptiveDirect.Track
  axis : Axis
  trials : Nat
  passes : Nat
  confirmedPass : Option Nat
  confirmedFail : Option Nat
  meanContentError : Option Rat
  meanFormError : Option Rat
  cls : Class
  nextLevel : Nat
  action : Text
deriving DecidableEq, Repr

/-- `classify`: exact-rational thresholds (header boundary). -/
def classify (trials passes : Nat) : Class :=
  if trials < 2 then .uncertain
  else if 2 * passes < trials then .weakness
  else if 4 * trials ≤ 5 * passes then .strength
  else .uncertain

/-- Mean of the valid error rates, `none` if there are none
    (Rust: filter finite in `[0,1]`, empty means `None`). -/
def meanError (rates : List ErrorRate) : Option Rat :=
  let vals := rates.filterMap (fun r => match r with
    | .valid num den => some (num, den)
    | .invalid => none)
  match vals with
  | [] => none
  | v :: rest =>
    let sum := rest.foldl ratAdd v
    some (sum.1, sum.2 * vals.length)

/-- Group key order: Rust `BTreeMap<(String, Axis), _>` —
    track name lexicographic (codepoint = UTF-8 byte order),
    then axis declaration order. -/
def groupKey (o : Observation) : Text × Nat :=
  (o.track.name, o.axis.ord)

def keyLe (a b : Text × Nat) : Bool :=
  decide (a.1 < b.1) || (a.1 = b.1 && a.2 ≤ b.2)

/-- Insert a row into its group, groups kept in key order,
    rows in input order (Rust `entry().or_default().push`). -/
def insertGroup : List ((Text × Nat) × List Observation) →
    Observation → List ((Text × Nat) × List Observation)
  | [], o => [(groupKey o, [o])]
  | (k, rows) :: rest, o =>
    if groupKey o = k then (k, rows ++ [o]) :: rest
    else if keyLe (groupKey o) k then
      (groupKey o, [o]) :: (k, rows) :: rest
    else (k, rows) :: insertGroup rest o

/-- One domain's profile from its rows (the closure inside
    `weakness_profile`). Rows is non-empty by construction;
    the empty case is unreachable and returns a dummy. -/
def profileOf (rows : List Observation) : DomainProfile :=
  let first := rows.head?.getD
    { track := .spatial, axis := .size, level := 0,
      passed := false, contentError := .invalid,
      formError := .invalid }
  let trials := rows.length
  let passes := (rows.filter Observation.passed).length
  let confirmedPass := (rows.filter Observation.passed).map
    Observation.level |>.foldl
      (fun acc l => some (match acc with
                          | some m => max m l
                          | none => l)) none
  let confirmedFail := (rows.filter
    (fun r => !r.passed)).map Observation.level |>.foldl
      (fun acc l => some (match acc with
                          | some m => min m l
                          | none => l)) none
  let contradictory : Bool :=
    match confirmedPass, confirmedFail with
    | some p, some f => decide (f ≤ p)
    | _, _ => false
  let cls := if contradictory then .uncertain
    else classify trials passes
  let targeting : Nat × Text := match cls with
    | .weakness => match confirmedPass, confirmedFail with
      | some p, some f =>
        if f = p + 1 then
          (min f AdaptiveDirect.maxLevel, textOf "harden_step")
        else (f - 2, textOf "ease_to_confirm")
      | _, some f => (f - 2, textOf "ease_to_confirm")
      | _, none => (0, textOf "ease_to_confirm")
    | .strength =>
      (match confirmedPass with
       | some p => min (p + 2) AdaptiveDirect.maxLevel
       | none => AdaptiveDirect.maxLevel,
       textOf "harden_strength")
    | .uncertain =>
      let lo : Int := match confirmedPass with
        | some p => p
        | none => -1
      let hi : Int := match confirmedFail with
        | some f => f
        | none => AdaptiveDirect.maxLevel + 1
      ((min (max (AdaptiveDirect.truncDiv (lo + hi) 2) 0)
          AdaptiveDirect.maxLevel).toNat,
       textOf "probe_midpoint")
  { track := first.track, axis := first.axis, trials := trials,
    passes := passes, confirmedPass := confirmedPass,
    confirmedFail := confirmedFail,
    meanContentError := meanError (rows.map
      Observation.contentError),
    meanFormError := meanError (rows.map
      Observation.formError),
    cls := cls, nextLevel := targeting.1,
    action := targeting.2 }

/-- Sort rank: weakness first, then uncertain, then strength. -/
def classRank : Class → Nat
  | .weakness => 0
  | .uncertain => 1
  | .strength => 2

/-- The `sort_by` comparator as `a ≤ b`: rank, then pass
    rate ascending, then mean content error descending
    (`unwrap_or(0.0)`). Rust's sort is stable. -/
def profileLe (a b : DomainProfile) : Bool :=
  if classRank a.cls ≠ classRank b.cls then
    classRank a.cls ≤ classRank b.cls
  else
    let rateA : Rat := (a.passes, max a.trials 1)
    let rateB : Rat := (b.passes, max b.trials 1)
    if rateA.1 * rateB.2 ≠ rateB.1 * rateA.2 then
      ratLe rateA rateB
    else
      ratLe (b.meanContentError.getD (0, 1))
        (a.meanContentError.getD (0, 1))

/-- Stable insertion sort (Rust `sort_by` is stable; equal
    profiles keep `BTreeMap` group order). -/
def stableSort : List DomainProfile → List DomainProfile
  | [] => []
  | x :: rest =>
    let rec insert : List DomainProfile → List DomainProfile
      | [] => [x]
      | y :: ys => if profileLe x y then x :: y :: ys
                   else y :: insert ys
    insert (stableSort rest)

/-- `weakness_profile`: rows above `MAX_LEVEL` excluded,
    grouped, profiled, sorted weakest first. -/
def weaknessProfile (observations : List Observation) :
    List DomainProfile :=
  let groups := (observations.filter
    (fun o => o.level ≤ AdaptiveDirect.maxLevel)).foldl
      insertGroup []
  stableSort (groups.map (fun g => profileOf g.2))

/-- Unicode `White_Space` codepoints (Rust `char::is_whitespace`,
    used by `str::trim`). -/
def isWhiteSpace (c : Char) : Bool :=
  [0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x20, 0x85, 0xA0, 0x1680,
   0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006,
   0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F,
   0x205F, 0x3000].contains c.toNat

/-- `str::trim`. -/
def trim (s : Text) : Text :=
  (s.dropWhile isWhiteSpace).reverse.dropWhile
    isWhiteSpace |>.reverse

/-- Split on a separator char, Rust `split` semantics
    (empty fields kept, including leading/trailing). -/
def splitOn (sep : Char) : Text → List Text
  | [] => [[]]
  | c :: rest =>
    if c = sep then [] :: splitOn sep rest
    else match splitOn sep rest with
      | [] => [[c]]
      | f :: fs => (c :: f) :: fs

/-- Rust `usize` parse: optional `+`, ASCII digits, overflow
    is an error. -/
def parseUsize (s : Text) : Option Nat :=
  let digits : Text → Option Nat
    | [] => none
    | cs =>
      if cs.all (fun c => '0' ≤ c ∧ c ≤ '9') then
        let v := cs.foldl
          (fun acc c => acc * 10 + (c.toNat - 48)) 0
        if v ≤ AdaptiveDirect.usizeMax then some v else none
      else none
  match s with
  | '+' :: rest => digits rest
  | _ => digits s

/-- One `track:axis:level:outcome` part, validation order
    as in Rust: field count, level parse, level bound,
    outcome, then track, then axis. The error messages use
    the untrimmed `part` where Rust does. -/
def parsePart (part : Text) : Except Text Observation :=
  let fields := splitOn ':' (trim part)
  if fields.length ≠ 4 then
    .error (textOf "observation " ++
      AdaptiveDirect.debugText part ++
      textOf " must be track:axis:level:outcome")
  else
    match parseUsize (fields[2]?.getD []) with
    | none => .error (textOf "bad level in " ++
        AdaptiveDirect.debugText part)
    | some level =>
      if AdaptiveDirect.maxLevel < level then
        .error (textOf "level " ++ textOf (toString level) ++
          textOf " above MAX_LEVEL " ++
          textOf (toString AdaptiveDirect.maxLevel))
      else
        let outcome := fields[3]?.getD []
        if outcome ≠ textOf "1" ∧ outcome ≠ textOf "0" then
          .error (textOf "outcome " ++
            AdaptiveDirect.debugText outcome ++
            textOf " must be 1 or 0")
        else
          match AdaptiveDirect.Track.parse
              (fields[0]?.getD []) with
          | .error e => .error e
          | .ok track =>
            match Axis.parse (fields[1]?.getD []) with
            | .error e => .error e
            | .ok axis =>
              .ok { track := track, axis := axis,
                    level := level,
                    passed := outcome = textOf "1",
                    contentError := .invalid,
                    formError := .invalid }

/-- `parse_observations`: comma-separated, blank parts
    skipped, first error wins, empty is an error. -/
def parseObservations (text : Text) :
    Except Text (List Observation) :=
  let parts := (splitOn ',' text).filter
    (fun s => !(trim s).isEmpty)
  let rec go : List Text → Except Text (List Observation)
    | [] => .ok []
    | p :: rest => match parsePart p with
      | .error e => .error e
      | .ok o => match go rest with
        | .error e => .error e
        | .ok os => .ok (o :: os)
  match go parts with
  | .error e => .error e
  | .ok [] => .error (textOf "no observations")
  | .ok os => .ok os

/-- Rust `{:.4}` of an exact rational: round-half-even. -/
def format4 (r : Rat) : Text :=
  let scaledNum := r.1 * 10000
  let q := scaledNum / r.2
  let rem := scaledNum % r.2
  let rounded := if 2 * rem < r.2 then q
    else if r.2 < 2 * rem then q + 1
    else if q % 2 = 0 then q
    else q + 1
  let intPart := rounded / 10000
  let frac := rounded % 10000
  let fracText := (textOf (toString frac)).reverse ++
    List.replicate (4 - (textOf (toString frac)).length) '0'
  textOf (toString intPart) ++ ['.'] ++ fracText.reverse

/-- `profile_json`: diagnostic only, by construction. -/
def profileJson (observations : List Observation) : Text :=
  let profile := weaknessProfile observations
  let opt : Option Nat → Text := fun v => match v with
    | some n => textOf (toString n)
    | none => textOf "null"
  let optf : Option Rat → Text := fun v => match v with
    | some r => format4 r
    | none => textOf "null"
  let entry : DomainProfile → Text := fun d =>
    textOf "{\"track\":" ++
      HelpersDirect.jsonStr d.track.name ++
    textOf ",\"axis\":" ++ HelpersDirect.jsonStr d.axis.name ++
    textOf ",\"trials\":" ++ textOf (toString d.trials) ++
    textOf ",\"passes\":" ++ textOf (toString d.passes) ++
    textOf ",\"pass_rate\":" ++
      format4 (d.passes, max d.trials 1) ++
    textOf ",\"confirmed_pass\":" ++ opt d.confirmedPass ++
    textOf ",\"confirmed_fail\":" ++ opt d.confirmedFail ++
    textOf ",\"mean_content_error\":" ++
      optf d.meanContentError ++
    textOf ",\"mean_form_error\":" ++ optf d.meanFormError ++
    textOf ",\"class\":" ++ HelpersDirect.jsonStr d.cls.name ++
    textOf ",\"next_probe\":{\"action\":" ++
      HelpersDirect.jsonStr d.action ++
    textOf ",\"params\":" ++
      (AdaptiveDirect.levelParams d.nextLevel).toJson ++
    textOf "}}"
  let weaknesses := (profile.filter
    (fun d => d.cls = .weakness)).length
  let strengths := (profile.filter
    (fun d => d.cls = .strength)).length
  textOf "{\"kind\":\"weakness_diagnostic\"," ++
  textOf "\"diagnostic_only\":true," ++
  textOf "\"headline_ruler_changed\":false," ++
  textOf "\"domains\":" ++ textOf (toString profile.length) ++
  textOf ",\"weaknesses\":" ++ textOf (toString weaknesses) ++
  textOf ",\"strengths\":" ++ textOf (toString strengths) ++
  textOf ",\"profile\":[" ++
  AdaptiveDirect.joinComma (profile.map entry) ++
  textOf "]}"

/-! ## Theorems and refutations -/

theorem axis_parse_name (a : Axis) :
    Axis.parse a.name = .ok a := by cases a <;> rfl

theorem classify_thresholds :
    classify 1 0 = .uncertain ∧ classify 2 0 = .weakness ∧
    classify 4 1 = .weakness ∧ classify 4 2 = .uncertain ∧
    classify 5 4 = .strength ∧ classify 2 2 = .strength ∧
    classify 5 3 = .uncertain := by decide

/-- Classification partitions: weakness and strength are
    disjoint rate regions for every trial count. -/
theorem classify_weak_not_strength (trials passes : Nat)
    (h : classify trials passes = .weakness) :
    classify trials passes ≠ .strength := by simp [h]

def obs (track : AdaptiveDirect.Track) (axis : Axis)
    (level : Nat) (passed : Bool) : Observation :=
  { track := track, axis := axis, level := level,
    passed := passed,
    contentError := if passed then .valid 0 1 else .valid 2 5,
    formError := .valid 1 20 }

theorem weakness_eases_strength_hardens :
    let p := weaknessProfile
      [obs .spatial .permutation 12 false,
       obs .spatial .permutation 14 false,
       obs .spatial .size 10 true,
       obs .spatial .size 12 true,
       obs .noise .dose 10 false]
    (p[0]?.map DomainProfile.axis) = some .permutation ∧
    (p[0]?.map DomainProfile.cls) = some .weakness ∧
    (p[0]?.map DomainProfile.action) =
      some (textOf "ease_to_confirm") ∧
    (p[0]?.map DomainProfile.nextLevel) = some 10 ∧
    (weaknessProfile
      [obs .noise .density 6 true, obs .noise .density 7 false,
       obs .noise .density 8 false])[0]?.map
        DomainProfile.action = some (textOf "harden_step") :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Refutation: a contradictory bracket is uncertain, never
    strength (4/5 passes with a fail at a passed level) and
    never weakness (pass above both fails). -/
theorem refute_contradictory_classified :
    (weaknessProfile
      [obs .spatial .size 10 true, obs .spatial .size 11 true,
       obs .spatial .size 12 true, obs .spatial .size 14 true,
       obs .spatial .size 12 false])[0]?.map
        DomainProfile.cls = some .uncertain ∧
    (weaknessProfile
      [obs .spatial .size 12 false, obs .spatial .size 13 false,
       obs .spatial .size 14 true])[0]?.map
        DomainProfile.cls = some .uncertain := ⟨rfl, rfl⟩

/-- Refutation: corrupt error rates do not poison the mean;
    all-invalid means are `none`, rendered null. -/
theorem refute_corrupt_mean :
    meanError [.invalid, .invalid] = none ∧
    meanError [.valid 1 2, .invalid] = some (1, 2) := by
  decide

/-- Refutation: rows above `MAX_LEVEL` are excluded, never
    a strength; a mixed corrupt row does not add a trial. -/
theorem refute_above_max_level_counts :
    weaknessProfile
      [obs .spatial .size 100 true,
       obs .spatial .size 99 true] = [] ∧
    (weaknessProfile
      [obs .spatial .size 10 true,
       obs .spatial .size 100 true])[0]?.map
        DomainProfile.trials = some 1 := ⟨rfl, rfl⟩

theorem parse_errors_exact :
    parseObservations (textOf "") =
      .error (textOf "no observations") ∧
    parseObservations (textOf "spatial:size:99:1") =
      .error (textOf "level 99 above MAX_LEVEL 20") ∧
    parseObservations (textOf "spatial:bogus:1:1") =
      .error (textOf "unknown axis \"bogus\"") :=
  ⟨rfl, rfl, rfl⟩

/-- Refutation: `{:.4}` rounds half to even, not half up:
    0.12345 exactly (2469/20000) renders 0.1234, and
    0.12355 (2471/20000) renders 0.1236. -/
theorem refute_format4_half_up :
    format4 (2469, 20000) = textOf "0.1234" ∧
    format4 (2471, 20000) = textOf "0.1236" ∧
    format4 (1, 1) = textOf "1.0000" ∧
    format4 (0, 7) = textOf "0.0000" := ⟨rfl, rfl, rfl, rfl⟩

/-- The diagnostic report can never claim to move the
    headline ruler: the flags are literal in the output for
    the empty profile. -/
theorem profile_json_diagnostic_only_empty :
    profileJson [] = textOf
      "{\"kind\":\"weakness_diagnostic\",\"diagnostic_only\":true,\"headline_ruler_changed\":false,\"domains\":0,\"weaknesses\":0,\"strengths\":0,\"profile\":[]}" := by
  set_option maxRecDepth 10000 in
  decide

#print axioms axis_parse_name
#print axioms classify_thresholds
#print axioms classify_weak_not_strength
#print axioms weakness_eases_strength_hardens
#print axioms refute_contradictory_classified
#print axioms refute_corrupt_mean
#print axioms refute_above_max_level_counts
#print axioms parse_errors_exact
#print axioms refute_format4_half_up
#print axioms profile_json_diagnostic_only_empty

end DiagnosticDirect
