import HelpersDirect

/-
  AdaptiveDirect — direct Lean model of
  `crates/engine-complexity/src/adaptive.rs` (Team 3,
  2026-12-24; partial -> direct upgrade).

  Step-for-step mirror of every public item: `MAX_LEVEL`,
  `Track::parse`/`name`/`ALL`, `level_params`,
  `LevelParams::to_json`, `StopReason::name`,
  `AdaptiveState::new`/`consistent`/`uncertainty_width`/
  `stop_reason`/`next_level`/`record`/`replay`/`to_json`,
  and `ladder_json`, including validation order, exact error
  strings, corrupt hand-built states (public fields:
  out-of-range or inverted bounds, trials past budget), and
  saturating counter increments.

  Representation choices, named exactly:
  * Strings are `List Char` (codepoints). `json_str` is
    instantiated with `HelpersDirect.jsonStr` (the direct
    model of `helpers.rs`); no formatting is re-invented.
  * `usize` is `Nat`; the only observable 64-bit boundary is
    `saturating_add(1)` on trials/counts, modelled by
    `satSucc` capped at `2^64 - 1`. Values above that are
    unrepresentable in Rust, so this is not a divergence on
    Rust-reachable inputs. `counts` is a `List` where Rust
    has a fixed 21-array; every Rust-reachable state has
    length 21 and `record` only touches index `level ≤ 20`
    after its guard, so list update at that index is the
    same step.
  * Rust `i64` division truncates toward zero; the midpoint
    computations use `truncDiv`, not Lean's floor `Int.ediv`.
  * `{:?}` debug formatting in error strings is `debugText`/
    `debugChar`: exact for ASCII (quotes, backslash,
    `\n`/`\r`/`\t`/`\0`, other C0/DEL as `\u{..}`).
    Declared boundary: Rust also escapes some non-printable
    non-ASCII codepoints per its Unicode tables; those are
    emitted literally here. Differentially checked on ASCII
    plus named non-ASCII inputs.
  * Allocation/capacity behaviour is not modelled
    (unobservable in results).

  Correspondence evidence: differential check against
  executed Rust (exact counts in the team REPORT.md). This
  file does NOT prove compiled Rust = this model (executed
  Rust = Lean remains 0/92 segments).
-/

namespace AdaptiveDirect

abbrev Text := List Char

def textOf (s : String) : Text := s.toList

/-- Lowercase hex without leading zeros (Rust `{:x}`). -/
def hexNat : Nat → Text
  | 0 => ['0']
  | n + 1 =>
    let rec go : Nat → Text
      | 0 => []
      | m + 1 =>
        go ((m + 1) / 16) ++
          [HelpersDirect.hexDigit ((m + 1) % 16)]
    go (n + 1)

/-- One char inside Rust `{:?}` for `&str`: `"` and `\`
    escaped, named escapes for newline/CR/tab/NUL, other
    C0 controls and DEL as `\u{..}`, everything else literal
    (non-ASCII printability boundary declared in header). -/
def debugStrChar (c : Char) : Text :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else if c.toNat = 0 then ['\\', '0']
  else if c.toNat < 0x20 ∨ c.toNat = 0x7f then
    ['\\', 'u', '{'] ++ hexNat c.toNat ++ ['}']
  else [c]

/-- Rust `format!("{:?}", s)` for a string slice. -/
def debugText (s : Text) : Text :=
  '"' :: s.flatMap debugStrChar ++ ['"']

/-- Rust `format!("{:?}", c)` for a `char`. -/
def debugChar (c : Char) : Text :=
  if c = '\'' then ['\'', '\\', '\'', '\'']
  else '\'' :: debugStrChar c ++ ['\'']

/-- Rust `i64` truncating division. -/
def truncDiv (a b : Int) : Int :=
  if (a < 0) = (b < 0) then (a.natAbs / b.natAbs : Nat)
  else -((a.natAbs / b.natAbs : Nat) : Int)

/-- `usize::MAX` on the 64-bit targets the engine ships. -/
def usizeMax : Nat := 18446744073709551615

/-- `usize::saturating_add(1)`. -/
def satSucc (n : Nat) : Nat := min (n + 1) usizeMax

/-- `MAX_LEVEL`. -/
def maxLevel : Nat := 20

/-- `Track`. -/
inductive Track where
  | spatial | noise | glyph | semantic | custom | read
  | crossLingual
deriving DecidableEq, Repr

/-- `Track::name`. -/
def Track.name : Track → Text
  | .spatial => textOf "spatial"
  | .noise => textOf "noise"
  | .glyph => textOf "glyph"
  | .semantic => textOf "semantic"
  | .custom => textOf "custom"
  | .read => textOf "read"
  | .crossLingual => textOf "crosslingual"

/-- `Track::parse`, both cross-lingual spellings, exact error. -/
def Track.parse (name : Text) : Except Text Track :=
  if name = textOf "spatial" then .ok .spatial
  else if name = textOf "noise" then .ok .noise
  else if name = textOf "glyph" then .ok .glyph
  else if name = textOf "semantic" then .ok .semantic
  else if name = textOf "custom" then .ok .custom
  else if name = textOf "read" then .ok .read
  else if name = textOf "crosslingual" ∨
      name = textOf "cross-lingual" then .ok .crossLingual
  else .error (textOf "unknown track " ++ debugText name ++
    textOf " (spatial|noise|glyph|semantic|custom|read|crosslingual)")

/-- `Track::ALL`, leaderboard order. -/
def Track.all : List Track :=
  [.spatial, .noise, .glyph, .semantic, .custom, .read,
   .crossLingual]

/-- `LevelParams`. -/
structure LevelParams where
  level : Nat
  size : Nat
  coupling : Nat
  permutation : Bool
  multiContent : Bool
  noiseDosePct : Nat
  noiseDensity : Nat
  languages : Nat
  lengthScale : Nat
  deviations : Nat
deriving DecidableEq, Repr

/-- `level_params`: clamps to `MAX_LEVEL` first, then the
    exact integer formulas in Rust's order. -/
def levelParams (level0 : Nat) : LevelParams :=
  let level := min level0 maxLevel
  { level := level
    size := 5 + level * 28 / 10
    coupling := min (level / 5) 4
    permutation := decide (12 ≤ level)
    multiContent := decide (8 ≤ level)
    noiseDosePct := min (level * 3) 60
    noiseDensity := 1 + min (level / 6) 3
    languages := 1 + min (level / 8) 2
    lengthScale := 1 + level * 11 / maxLevel
    deviations := min (level / 2) 10 }

/-- Rust `bool` Display. -/
def boolText (b : Bool) : Text := textOf (toString b)

/-- `LevelParams::to_json`, same keys, same order. -/
def LevelParams.toJson (p : LevelParams) : Text :=
  textOf "{\"level\":" ++ textOf (toString p.level) ++
  textOf ",\"size\":" ++ textOf (toString p.size) ++
  textOf ",\"coupling\":" ++ textOf (toString p.coupling) ++
  textOf ",\"permutation\":" ++ boolText p.permutation ++
  textOf ",\"multi_content\":" ++ boolText p.multiContent ++
  textOf ",\"noise_dose_pct\":" ++
    textOf (toString p.noiseDosePct) ++
  textOf ",\"noise_density\":" ++
    textOf (toString p.noiseDensity) ++
  textOf ",\"languages\":" ++ textOf (toString p.languages) ++
  textOf ",\"length_scale\":" ++
    textOf (toString p.lengthScale) ++
  textOf ",\"deviations\":" ++ textOf (toString p.deviations) ++
  textOf "}"

/-- `StopReason`. -/
inductive StopReason where
  | running | ceilingLocated | aboveLadder | belowLadder
  | budgetExhausted | inconsistentOutcomes
deriving DecidableEq, Repr

/-- `StopReason::name`. -/
def StopReason.name : StopReason → Text
  | .running => textOf "running"
  | .ceilingLocated => textOf "ceiling_located"
  | .aboveLadder => textOf "above_ladder"
  | .belowLadder => textOf "below_ladder"
  | .budgetExhausted => textOf "budget_exhausted"
  | .inconsistentOutcomes => textOf "inconsistent_outcomes"

/-- `AdaptiveState`; public fields, so corrupt hand-built
    states are representable exactly as in Rust. -/
structure AdaptiveState where
  track : Track
  confirmedPass : Option Nat
  confirmedFail : Option Nat
  trials : Nat
  budget : Nat
  counts : List (Nat × Nat)
deriving DecidableEq, Repr

/-- `AdaptiveState::new`: budget 0 rejected. -/
def AdaptiveState.new (track : Track) (budget : Nat) :
    Except Text AdaptiveState :=
  if budget = 0 then
    .error (textOf "adaptive budget must be >= 1")
  else
    .ok { track := track, confirmedPass := none,
          confirmedFail := none, trials := 0, budget := budget,
          counts := List.replicate (maxLevel + 1) (0, 0) }

/-- `consistent`: both bounds in range, pass strictly below
    fail when both present. -/
def AdaptiveState.consistent (s : AdaptiveState) : Bool :=
  let inRange : Option Nat → Bool := fun v =>
    match v with
    | none => true
    | some n => decide (n ≤ maxLevel)
  inRange s.confirmedPass && inRange s.confirmedFail &&
    match s.confirmedPass, s.confirmedFail with
    | some p, some f => decide (p < f)
    | _, _ => true

/-- `uncertainty_width`, branch order as in Rust: inverted
    bracket reports the contradicted span first, then any
    other inconsistency the whole ladder, else the open
    interval between the (clamped) bounds. -/
def AdaptiveState.uncertaintyWidth (s : AdaptiveState) : Nat :=
  match s.confirmedPass, s.confirmedFail with
  | some p, some f =>
    if f ≤ p then p - f + 1
    else if !s.consistent then maxLevel + 1
    else
      let lo : Int := min (p : Int) (maxLevel + 1)
      let hi : Int := min (f : Int) (maxLevel + 1)
      (max (hi - lo - 1) 0).toNat
  | _, _ =>
    if !s.consistent then maxLevel + 1
    else
      let lo : Int := match s.confirmedPass with
        | some p => min (p : Int) (maxLevel + 1)
        | none => -1
      let hi : Int := match s.confirmedFail with
        | some f => min (f : Int) (maxLevel + 1)
        | none => maxLevel + 1
      (max (hi - lo - 1) 0).toNat

/-- `stop_reason`, Rust's precedence order: inconsistency,
    above ladder, below ladder, adjacent bracket, budget. -/
def AdaptiveState.stopReason (s : AdaptiveState) : StopReason :=
  if !s.consistent then .inconsistentOutcomes
  else if s.confirmedPass = some maxLevel then .aboveLadder
  else if s.confirmedFail = some 0 then .belowLadder
  else match s.confirmedPass, s.confirmedFail with
    | some p, some f =>
      if f = p + 1 then .ceilingLocated
      else if s.budget ≤ s.trials then .budgetExhausted
      else .running
    | _, _ =>
      if s.budget ≤ s.trials then .budgetExhausted
      else .running

/-- `next_level`: bracket midpoint while running, else none.
    Midpoint is truncating division then clamp, as in Rust. -/
def AdaptiveState.nextLevel (s : AdaptiveState) : Option Nat :=
  if s.stopReason ≠ .running then none
  else
    let lo : Int := match s.confirmedPass with
      | some p => p
      | none => -1
    let hi : Int := match s.confirmedFail with
      | some f => f
      | none => maxLevel + 1
    some (min (max (truncDiv (lo + hi) 2) 0) maxLevel).toNat

/-- List index update; index is in range on every
    Rust-reachable call (guarded `level ≤ 20`, 21 counts). -/
def updateAt : List (Nat × Nat) → Nat → (Nat × Nat) →
    List (Nat × Nat)
  | [], _, _ => []
  | _ :: rest, 0, v => v :: rest
  | x :: rest, n + 1, v => x :: updateAt rest n v

/-- `record`: level guard first, then stopped guard, then
    saturating trial/count increments and inward-only bound
    movement. Error leaves the state unchanged (the model
    returns the error; Rust returns before mutating). -/
def AdaptiveState.record (s : AdaptiveState) (level : Nat)
    (passed : Bool) : Except Text AdaptiveState :=
  if maxLevel < level then
    .error (textOf "level " ++ textOf (toString level) ++
      textOf " above MAX_LEVEL " ++ textOf (toString maxLevel))
  else if s.stopReason ≠ .running then
    .error (textOf "adaptive run already stopped (" ++
      s.stopReason.name ++ textOf ")")
  else
    let cur := s.counts[level]?.getD (0, 0)
    let counts' := updateAt s.counts level
      (if passed then (satSucc cur.1, cur.2)
       else (cur.1, satSucc cur.2))
    .ok { s with
      trials := satSucc s.trials
      counts := counts'
      confirmedPass := if passed then
        some (match s.confirmedPass with
              | some p => max p level
              | none => level)
        else s.confirmedPass
      confirmedFail := if passed then s.confirmedFail
        else some (match s.confirmedFail with
                   | some f => min f level
                   | none => level) }

/-- `replay`: each outcome char applied at `next_level`;
    invalid char errors before the past-stop check for that
    char (Rust matches the char first), past-stop outcomes
    error with the remaining count. Structural recursion on
    the outcome list, one char consumed per step. -/
def AdaptiveState.replay (s : AdaptiveState) :
    List Char → Except Text (AdaptiveState × List Nat)
  | [] => .ok (s, [])
  | ch :: rest =>
    let passed : Except Text Bool := match ch with
      | '1' => .ok true
      | '0' => .ok false
      | other => .error (textOf "outcome " ++ debugChar other ++
          textOf " must be '1' or '0'")
    match passed with
    | .error e => .error e
    | .ok passed =>
      match s.nextLevel with
      | none =>
        .error (textOf (toString (1 + rest.length)) ++
          textOf " recorded outcome(s) past the stop (" ++
          s.stopReason.name ++ textOf ")")
      | some level =>
        match s.record level passed with
        | .error e => .error e
        | .ok s' =>
          match s'.replay rest with
          | .error e => .error e
          | .ok (s'', probed) => .ok (s'', level :: probed)

/-- `Option Nat` JSON: number or `null`. -/
def optNatJson : Option Nat → Text
  | some n => textOf (toString n)
  | none => textOf "null"

/-- `AdaptiveState::to_json`, same keys/order; ceiling
    estimate suppressed for an inconsistent bracket;
    `headline_ruler_changed` is literally false. -/
def AdaptiveState.toJson (s : AdaptiveState) : Text :=
  textOf "{\"track\":" ++ HelpersDirect.jsonStr s.track.name ++
  textOf ",\"max_level\":" ++ textOf (toString maxLevel) ++
  textOf ",\"trials\":" ++ textOf (toString s.trials) ++
  textOf ",\"budget\":" ++ textOf (toString s.budget) ++
  textOf ",\"confirmed_pass\":" ++ optNatJson s.confirmedPass ++
  textOf ",\"confirmed_fail\":" ++ optNatJson s.confirmedFail ++
  textOf ",\"ceiling_estimate\":" ++
    (if s.consistent then optNatJson s.confirmedPass
     else textOf "null") ++
  textOf ",\"uncertainty_width\":" ++
    textOf (toString s.uncertaintyWidth) ++
  textOf ",\"stop_reason\":" ++
    HelpersDirect.jsonStr s.stopReason.name ++
  textOf ",\"next_probe\":" ++
    (match s.nextLevel with
     | some l => (levelParams l).toJson
     | none => textOf "null") ++
  textOf ",\"consistent\":" ++ boolText s.consistent ++
  textOf ",\"headline_ruler_changed\":false}"

/-- Join with `,` (Rust `join(",")`). -/
def joinComma : List Text → Text
  | [] => []
  | [x] => x
  | x :: y :: rest => x ++ [','] ++ joinComma (y :: rest)

/-- `ladder_json`: every level's parameters for a track. -/
def ladderJson (track : Track) : Text :=
  textOf "{\"track\":" ++ HelpersDirect.jsonStr track.name ++
  textOf ",\"levels\":[" ++
  joinComma ((List.range (maxLevel + 1)).map
    (fun l => (levelParams l).toJson)) ++
  textOf "]}"

/-! ## Theorems and refutations -/

theorem track_parse_name (t : Track) :
    Track.parse t.name = .ok t := by
  cases t <;> rfl

theorem track_all_length : Track.all.length = 7 := rfl

theorem levelParams_clamps (l : Nat) (h : maxLevel ≤ l) :
    levelParams l = levelParams maxLevel := by
  have : min l maxLevel = maxLevel := Nat.min_eq_right h
  simp [levelParams, this]

theorem levelParams_top :
    (levelParams maxLevel).size = 61 ∧
    (levelParams maxLevel).noiseDosePct = 60 ∧
    (levelParams 0).noiseDosePct = 0 := by decide

/-- Every field is monotone on the ladder (exhaustive over
    the 21 levels; the clamp extends it past the top). -/
theorem levelParams_monotone :
    ∀ l ∈ List.range maxLevel,
      (levelParams l).size ≤ (levelParams (l + 1)).size ∧
      (levelParams l).coupling ≤
        (levelParams (l + 1)).coupling ∧
      (levelParams l).noiseDosePct ≤
        (levelParams (l + 1)).noiseDosePct ∧
      (levelParams l).noiseDensity ≤
        (levelParams (l + 1)).noiseDensity ∧
      (levelParams l).languages ≤
        (levelParams (l + 1)).languages ∧
      (levelParams l).lengthScale ≤
        (levelParams (l + 1)).lengthScale ∧
      (levelParams l).deviations ≤
        (levelParams (l + 1)).deviations := by decide

theorem new_budget_zero (t : Track) :
    AdaptiveState.new t 0 =
      .error (textOf "adaptive budget must be >= 1") := rfl

theorem fresh_uncertainty (t : Track) :
    ∃ s, AdaptiveState.new t 32 = .ok s ∧
      s.uncertaintyWidth = maxLevel + 1 ∧
      s.stopReason = .running ∧ s.nextLevel = some 10 := by
  refine ⟨{ track := t, confirmedPass := none,
            confirmedFail := none, trials := 0, budget := 32,
            counts := List.replicate (maxLevel + 1) (0, 0) },
          rfl, rfl, ?_, ?_⟩
  · simp [AdaptiveState.stopReason, AdaptiveState.consistent,
      maxLevel]
  · simp only [AdaptiveState.nextLevel, AdaptiveState.stopReason,
      AdaptiveState.consistent, truncDiv, maxLevel]
    rfl

/-- Inconsistency outranks every other stop reason,
    including an exhausted budget and a top pass. -/
theorem inconsistent_outranks (s : AdaptiveState)
    (h : s.consistent = false) :
    s.stopReason = .inconsistentOutcomes ∧
    s.nextLevel = none := by
  constructor
  · simp [AdaptiveState.stopReason, h]
  · simp [AdaptiveState.nextLevel, AdaptiveState.stopReason, h]

/-- Adjacent bracket is a located ceiling even when the
    budget is also exhausted (precedence, not budget). -/
theorem ceiling_outranks_budget (s : AdaptiveState)
    (p : Nat) (hp : s.confirmedPass = some p)
    (hf : s.confirmedFail = some (p + 1))
    (hcon : s.consistent = true)
    (htop : p ≠ maxLevel) :
    s.stopReason = .ceilingLocated := by
  simp [AdaptiveState.stopReason, hcon, hp, hf, maxLevel] at *
  omega

/-- Refutation: passing the top is `above_ladder`, never a
    located ceiling; failing the bottom is `below_ladder`. -/
theorem refute_top_is_ceiling :
    (⟨.spatial, some maxLevel, none, 5, 32,
      List.replicate 21 (0, 0)⟩ : AdaptiveState).stopReason =
        .aboveLadder ∧
    (⟨.spatial, none, some 0, 5, 32,
      List.replicate 21 (0, 0)⟩ : AdaptiveState).stopReason =
        .belowLadder := by decide

/-- Refutation: an inverted bracket does not report zero
    uncertainty or a ceiling (the 2026-12-20 audit bug). -/
theorem refute_inverted_zero_uncertainty :
    (⟨.spatial, some 15, some 10, 2, 32,
      List.replicate 21 (0, 0)⟩ : AdaptiveState).uncertaintyWidth
        = 6 ∧
    (⟨.spatial, some 15, some 10, 2, 32,
      List.replicate 21 (0, 0)⟩ : AdaptiveState).stopReason =
        .inconsistentOutcomes := by decide

/-- Refutation: budget exhaustion is not a located ceiling
    and leaves residual uncertainty. -/
theorem refute_budget_is_ceiling :
    (⟨.spatial, some 10, none, 2, 2,
      List.replicate 21 (0, 0)⟩ : AdaptiveState).stopReason =
        .budgetExhausted ∧
    (⟨.spatial, some 10, none, 2, 2,
      List.replicate 21 (0, 0)⟩ : AdaptiveState).uncertaintyWidth
        = 10 := by decide

/-- Refutation: `level_params` does not keep growing past
    the ladder top (clamped, size stays 61). -/
theorem refute_params_unbounded :
    (levelParams 100).size = 61 ∧
    (levelParams 100).level = maxLevel := by decide

/-- Refutation: a later low pass never lowers the confirmed
    bound; recording is inward-only. -/
theorem refute_bound_moves_outward :
    match (⟨.glyph, some 10, none, 1, 32,
        List.replicate 21 (0, 0)⟩ : AdaptiveState).record 3 true with
    | .ok s => s.confirmedPass = some 10 ∧ s.trials = 2
    | .error _ => False := ⟨rfl, rfl⟩

/-- Refutation: outcomes past the stop are an error with a
    count, never silently dropped. -/
theorem refute_replay_drops_extra :
    ∃ s, AdaptiveState.new .spatial 32 = .ok s ∧
      match s.replay (textOf "1111111111") with
      | .error e => e = textOf
          "5 recorded outcome(s) past the stop (above_ladder)"
      | .ok _ => False := by
  refine ⟨{ track := .spatial, confirmedPass := none,
            confirmedFail := none, trials := 0, budget := 32,
            counts := List.replicate 21 (0, 0) }, rfl, ?_⟩
  rfl

theorem replay_all_pass_probe_sequence :
    ∃ s, AdaptiveState.new .spatial 32 = .ok s ∧
      match s.replay (textOf "11111") with
      | .ok (s', probed) => probed = [10, 15, 18, 19, 20] ∧
          s'.confirmedPass = some 20 ∧ s'.trials = 5
      | .error _ => False := by
  refine ⟨{ track := .spatial, confirmedPass := none,
            confirmedFail := none, trials := 0, budget := 32,
            counts := List.replicate 21 (0, 0) }, rfl, ?_⟩
  exact ⟨rfl, rfl, rfl⟩

/-- Midpoint truncates toward zero (Rust), it does not
    floor: `truncDiv (-1) 2 = 0`, floor would give `-1`. -/
theorem truncDiv_not_floor : truncDiv (-1) 2 = 0 := rfl

#print axioms track_parse_name
#print axioms track_all_length
#print axioms levelParams_clamps
#print axioms levelParams_top
#print axioms levelParams_monotone
#print axioms new_budget_zero
#print axioms fresh_uncertainty
#print axioms inconsistent_outranks
#print axioms ceiling_outranks_budget
#print axioms refute_top_is_ceiling
#print axioms refute_inverted_zero_uncertainty
#print axioms refute_budget_is_ceiling
#print axioms refute_params_unbounded
#print axioms refute_bound_moves_outward
#print axioms refute_replay_drops_extra
#print axioms replay_all_pass_probe_sequence
#print axioms truncDiv_not_floor

end AdaptiveDirect
