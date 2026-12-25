import HelpersDirect
import PyRngDirect

/-
  LevelsDirect — direct Lean model of
  `crates/engine-complexity/src/levels.rs` (Team 3,
  2026-12-24; partial -> direct upgrade).

  Step-for-step mirror of every public item:
  `BAND_MAX_CELLS`, `BAND_SPECS`, `difficulty_band`,
  `difficulty_band_task`, `BandResult`, `LevelReport::to_json`,
  `level_from_bands`, `level_report`, `ladder_tasks_with`,
  and the `ladder_tasks_opts`/`ladder_tasks` wrappers,
  including corrupt-evidence handling (zero dims, overflow
  dims, out-of-ladder bands, non-finite/out-of-range
  verdicts) and exact error strings.

  Representation choices, named exactly:
  * Strings are `List Char`; `json_str` is instantiated with
    `HelpersDirect.jsonStr`.
  * `usize` is `Nat`; `saturating_mul` is capped at
    `2^64 - 1` explicitly. Band caps are ≤ 49, so the cap
    never changes the branch; it is modelled anyway.
  * A verdict `f64` is modelled by its decision class
    (`VerdictClass`): NaN, ±inf, below 0, zero (including
    `-0.0`), strictly between 0 and 1, exactly 1, above 1.
    Every branch in `level_from_bands`/`level_report`
    depends only on this class (`is_finite`, membership in
    `[0,1]`, equality with `1.0`), so the class is a complete
    representation for this segment, not an approximation.
    Differentially checked with boundary representatives
    (nextafter values, `-0.0`, subnormals).
  * Seed derivation is instantiated, not parameterised:
    `PyRandom::seed_i128`/`PyRandom::new`/`randrange(2^31)`
    are `PyRngDirect.seedI128`/`new`/`randrange` (the direct
    model of `pyrng.rs`). `fresh_seed()` (the `seed = None`
    entropy draw, in `drawing.rs`) is a parameter `fresh`;
    everything after the draw is modelled. `randrange`
    fuel exhaustion in the model (`none`) is reported as an
    error; it is unreachable at the model's fuel for
    `2^31` (rejection probability `2^-31` per draw) and has
    no Rust counterpart branch.
  * The task generator is a parameter, exactly as
    `ladder_tasks_with` takes it in Rust. For
    `ladder_tasks_opts`/`ladder_tasks` the generator is
    `generate_task` from `drawing.rs`, which is outside
    this segment (partial-model there); the wrapper logic
    here — seed/width/height/n_rules overwrite order is
    inside the closure in Rust and is represented by the
    generator receiving exactly those four values — plus
    band clamp, seed sequence, error propagation, and the
    returned-dims check are modelled step-for-step. A task
    is represented by `(width, height, payload)`; only the
    dims are read by this segment.
  * Allocation behaviour is not modelled (unobservable).

  Correspondence evidence: differential check against
  executed Rust (exact counts in the team REPORT.md),
  including the CPython seed sequence. This file does NOT
  prove compiled Rust = this model (executed Rust = Lean
  remains 0/92 segments).
-/

namespace LevelsDirect

abbrev Text := List Char

def textOf (s : String) : Text := s.toList

def usizeMax : Nat := 18446744073709551615

/-- `BAND_MAX_CELLS`. -/
def bandMaxCells : List Nat := [9, 16, 25, 36, 49]

/-- `BAND_SPECS`: (width, height, n_rules) per band. -/
def bandSpecs : List (Nat × Nat × Nat) :=
  [(3, 3, 2), (4, 4, 4), (5, 5, 6), (6, 6, 8), (7, 7, 10),
   (8, 8, 12)]

/-- `difficulty_band`: zero dim fails closed to the top
    band; saturating cell count; first cap that fits. -/
def difficultyBand (width height : Nat) : Nat :=
  if width = 0 ∨ height = 0 then bandMaxCells.length
  else
    let cells := min (width * height) usizeMax
    match bandMaxCells.findIdx? (fun cap => cells ≤ cap) with
    | some band => band
    | none => bandMaxCells.length

/-- `difficulty_band_task`: only the dims are read. -/
def difficultyBandTask (width height : Nat) : Nat :=
  difficultyBand width height

/-- Decision class of an `f64` verdict (see header). -/
inductive VerdictClass where
  | nan | posInf | negInf | belowZero | zero | between
  | one | aboveOne
deriving DecidableEq, Repr

/-- `verdict.is_finite() && (0.0..=1.0).contains(&verdict)`. -/
def VerdictClass.valid : VerdictClass → Bool
  | .zero => true
  | .between => true
  | .one => true
  | _ => false

/-- `verdict == 1.0`. -/
def VerdictClass.solved : VerdictClass → Bool
  | .one => true
  | _ => false

/-- `BandResult`. -/
structure BandResult where
  band : Int
  solved : Nat
  attempted : Nat
deriving DecidableEq, Repr

/-- `LevelReport`. -/
structure LevelReport where
  model : Text
  level : Option Int
  bands : List BandResult
  solves : Nat
  attempted : Nat
deriving DecidableEq, Repr

/-- Join with `, ` (Rust `join(", ")`). -/
def joinCommaSpace : List Text → Text
  | [] => []
  | [x] => x
  | x :: y :: rest =>
    x ++ [',', ' '] ++ joinCommaSpace (y :: rest)

/-- `LevelReport::to_json`, same keys/order/spacing. -/
def LevelReport.toJson (r : LevelReport) : Text :=
  let bandJson : BandResult → Text := fun b =>
    textOf "{\"band\": " ++ textOf (toString b.band) ++
    textOf ", \"solved\": " ++ textOf (toString b.solved) ++
    textOf ", \"attempted\": " ++
    textOf (toString b.attempted) ++ textOf "}"
  textOf "{\"model\": " ++ HelpersDirect.jsonStr r.model ++
  textOf ", \"level\": " ++
    (match r.level with
     | some l => textOf (toString l)
     | none => textOf "null") ++
  textOf ", \"bands\": [" ++
    joinCommaSpace (r.bands.map bandJson) ++
  textOf "], \"solves\": " ++ textOf (toString r.solves) ++
  textOf ", \"attempted\": " ++
    textOf (toString r.attempted) ++ textOf "}"

/-- Insert one valid pair into the sorted per-band table
    (Rust `BTreeMap` iteration is ascending band order). -/
def insertPair : List BandResult → Int → Bool → List BandResult
  | [], band, solved =>
    [{ band := band, solved := if solved then 1 else 0,
       attempted := 1 }]
  | b :: rest, band, solved =>
    if band < b.band then
      { band := band, solved := if solved then 1 else 0,
        attempted := 1 } :: b :: rest
    else if band = b.band then
      { b with
        solved := b.solved + (if solved then 1 else 0),
        attempted := b.attempted + 1 } :: rest
    else b :: insertPair rest band solved

/-- `level_from_bands`: corrupt bands (outside `0..=5`) and
    corrupt verdicts are skipped entirely; only exactly 1.0
    solves; level is the highest band with a solve. -/
def levelFromBands (model : Text)
    (pairs : List (Int × VerdictClass)) : LevelReport :=
  let bands := pairs.foldl (fun acc pair =>
    if 0 ≤ pair.1 ∧ pair.1 ≤ (bandMaxCells.length : Int) ∧
        pair.2.valid then
      insertPair acc pair.1 pair.2.solved
    else acc) []
  let level := (bands.filter (fun b => 0 < b.solved)).map
    BandResult.band |>.foldl
      (fun acc b => some (match acc with
                          | some m => max m b
                          | none => b)) none
  { model := model, level := level, bands := bands,
    solves := (bands.map BandResult.solved).foldl (· + ·) 0,
    attempted :=
      (bands.map BandResult.attempted).foldl (· + ·) 0 }

/-- `level_report`: zero-sized grids filtered out before
    banding; verdict class carried through. -/
def levelReport (model : Text)
    (entries : List (Nat × Nat × VerdictClass)) : LevelReport :=
  levelFromBands model ((entries.filter
    (fun e => 0 < e.1 ∧ 0 < e.2.1)).map
    (fun e => ((difficultyBandTask e.1 e.2.1 : Int), e.2.2)))

/-- Ladder construction over the band specs with an explicit
    RNG state and generator, in Rust's order per band: draw
    `randrange(2^31)`, call generator, check returned dims,
    push. First error stops the ladder (`?` in Rust). -/
def ladderAux {α : Type} (generate :
      Nat → Nat → Nat → Nat → Except Text (Nat × Nat × α)) :
    PyRngDirect.Rng → Nat → List (Nat × Nat × Nat) →
    Except Text (List α)
  | _, _, [] => .ok []
  | rng, band, (width, height, nRules) :: rest =>
    match PyRngDirect.randrange rng 2147483648 with
    | none => .error (textOf "randrange fuel exhausted")
    | some (taskSeed, rng') =>
      match generate taskSeed.toNat width height nRules with
      | .error e => .error e
      | .ok (w, h, task) =>
        if w ≠ width ∨ h ≠ height then
          .error (textOf "ladder band " ++
            textOf (toString band) ++
            textOf ": generator returned " ++
            textOf (toString w) ++ textOf "x" ++
            textOf (toString h) ++ textOf " task, expected " ++
            textOf (toString width) ++ textOf "x" ++
            textOf (toString height))
        else
          match ladderAux generate rng' (band + 1) rest with
          | .error e => .error e
          | .ok tasks => .ok (task :: tasks)

/-- `ladder_tasks_with`: `n_bands` clamped to the spec
    count, non-positive is empty (generator never called,
    RNG never seeded — unobservable either way), seed
    derivation via the direct PyRng model. -/
def ladderTasksWith {α : Type} (seed : Option Int)
    (fresh : UInt64) (nBands : Int)
    (generate : Nat → Nat → Nat → Nat →
      Except Text (Nat × Nat × α)) : Except Text (List α) :=
  let n := min nBands bandSpecs.length
  if n ≤ 0 then .ok []
  else
    let rng := match seed with
      | some s => PyRngDirect.seedI128 s
      | none => PyRngDirect.new fresh
    ladderAux generate rng 0 (bandSpecs.take n.toNat)

/-- `ladder_tasks_opts` / `ladder_tasks`: the generator is
    `generate_task` (outside this segment); the wrapper is
    exactly `ladder_tasks_with` with that generator, whose
    closure overwrites seed/width/height/n_rules per band —
    represented by the generator receiving those values. -/
def ladderTasksOpts {α : Type} (seed : Option Int)
    (fresh : UInt64) (nBands : Int)
    (generateTask : Nat → Nat → Nat → Nat →
      Except Text (Nat × Nat × α)) : Except Text (List α) :=
  ladderTasksWith seed fresh nBands generateTask

def ladderTasks {α : Type} (seed : Option Int)
    (fresh : UInt64) (nBands : Int)
    (generateTask : Nat → Nat → Nat → Nat →
      Except Text (Nat × Nat × α)) : Except Text (List α) :=
  ladderTasksOpts seed fresh nBands generateTask

/-! ## Theorems and refutations -/

theorem band_boundaries :
    difficultyBand 3 3 = 0 ∧ difficultyBand 3 4 = 1 ∧
    difficultyBand 4 4 = 1 ∧ difficultyBand 5 5 = 2 ∧
    difficultyBand 6 6 = 3 ∧ difficultyBand 7 7 = 4 ∧
    difficultyBand 8 8 = 5 ∧ difficultyBand 50 50 = 5 := by
  decide

theorem band_specs_shape :
    bandSpecs.length = 6 ∧ bandMaxCells.length = 5 := ⟨rfl, rfl⟩

/-- Band is monotone in each dimension on positive dims
    (checked over a grid that crosses every cap; the
    saturating product argument extends it, stated here as
    the finite check plus the cap structure). -/
theorem band_monotone_grid :
    ∀ w ∈ List.range 15, ∀ h ∈ List.range 15,
      difficultyBand (w + 1) (h + 1) ≤
        difficultyBand (w + 2) (h + 1) ∧
      difficultyBand (w + 1) (h + 1) ≤
        difficultyBand (w + 1) (h + 2) := by decide

theorem level_highest_solved :
    (levelFromBands (textOf "m")
      [(0, .one), (0, .zero), (2, .one), (3, .zero),
       (2, .zero)]).level = some 2 ∧
    (levelFromBands (textOf "m")
      [(1, .zero), (3, .one)]).level = some 3 := ⟨rfl, rfl⟩

theorem level_none_when_nothing_solved :
    (levelFromBands (textOf "m") [(0, .zero)]).level = none ∧
    (levelFromBands (textOf "m") []).level = none ∧
    (levelFromBands (textOf "m") []).attempted = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Refutation: a zero dimension is not the easiest band. -/
theorem refute_zero_dim_easiest :
    difficultyBand 0 0 = 5 ∧ difficultyBand 0 100 = 5 ∧
    difficultyBand 100 0 = 5 ∧ difficultyBand 0 3 ≠ 0 := by
  decide

/-- Refutation: overflow-sized dims do not panic or wrap
    into a low band. -/
theorem refute_overflow_low_band :
    difficultyBand usizeMax usizeMax = 5 ∧
    difficultyBand usizeMax 2 = 5 := by decide

/-- Refutation: corrupt bands/verdicts claim no level and
    do not even count as attempted. -/
theorem refute_corrupt_evidence_counts :
    let r := levelFromBands (textOf "m")
      [(999, .one), (-5, .one), (2, .nan), (3, .posInf),
       (1, .aboveOne), (1, .belowZero), (4, .negInf)]
    r.level = none ∧ r.solves = 0 ∧ r.attempted = 0 ∧
    (levelFromBands (textOf "m") [(5, .between)]).attempted = 1 ∧
    (levelFromBands (textOf "m") [(5, .between)]).level = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Refutation: a zero-sized grid solve is filtered out of
    `level_report`, not a band-0 (or top-band) solve. -/
theorem refute_zero_grid_solve :
    (levelReport (textOf "m") [(0, 100, .one), (3, 3, .zero)]).level
      = none ∧
    (levelReport (textOf "m") [(0, 100, .one)]).attempted = 0 :=
  ⟨rfl, rfl⟩

theorem ladder_nonpositive_empty {α : Type}
    (generate : Nat → Nat → Nat → Nat →
      Except Text (Nat × Nat × α)) (n : Int) (h : n ≤ 0) :
    ladderTasksWith (some 42) 0 n generate = .ok [] := by
  unfold ladderTasksWith
  have : min n (bandSpecs.length : Int) ≤ 0 := by
    simp [bandSpecs]; omega
  simp [this]

/-- One ladder step, conditional on the seed draw: a
    generator error propagates immediately, before any
    later band is attempted. (The concrete seed values are
    checked differentially against executed Rust/CPython;
    kernel-evaluating the Mersenne Twister here would prove
    nothing about correspondence.) -/
theorem ladder_step_error_propagates {α : Type}
    (generate : Nat → Nat → Nat → Nat →
      Except Text (Nat × Nat × α))
    (rng rng' : PyRngDirect.Rng) (seed : Int)
    (band width height nRules : Nat)
    (rest : List (Nat × Nat × Nat)) (e : Text)
    (hseed : PyRngDirect.randrange rng 2147483648 =
      some (seed, rng'))
    (hgen : generate seed.toNat width height nRules =
      .error e) :
    ladderAux generate rng band
        ((width, height, nRules) :: rest) = .error e := by
  unfold ladderAux
  simp [hseed, hgen]

/-- One ladder step: wrong returned dims are rejected with
    the exact message, never laddered. -/
theorem ladder_step_wrong_dims {α : Type}
    (generate : Nat → Nat → Nat → Nat →
      Except Text (Nat × Nat × α))
    (rng rng' : PyRngDirect.Rng) (seed : Int)
    (band width height nRules w h : Nat) (task : α)
    (rest : List (Nat × Nat × Nat))
    (hseed : PyRngDirect.randrange rng 2147483648 =
      some (seed, rng'))
    (hgen : generate seed.toNat width height nRules =
      .ok (w, h, task))
    (hdims : w ≠ width ∨ h ≠ height) :
    ladderAux generate rng band
        ((width, height, nRules) :: rest) =
      .error (textOf "ladder band " ++
        textOf (toString band) ++
        textOf ": generator returned " ++
        textOf (toString w) ++ textOf "x" ++
        textOf (toString h) ++ textOf " task, expected " ++
        textOf (toString width) ++ textOf "x" ++
        textOf (toString height)) := by
  unfold ladderAux
  simp [hseed, hgen, hdims]

/-- Refutation: the ladder never asks for more than the six
    specs, however large `n_bands` is — the spec list taken
    is bounded by construction. -/
theorem refute_ladder_unbounded (n : Int) :
    (bandSpecs.take (min n bandSpecs.length).toNat).length ≤ 6 := by
  have h1 := List.length_take_le (min n bandSpecs.length).toNat
    bandSpecs
  simp [bandSpecs] at h1 ⊢
  omega

#print axioms band_boundaries
#print axioms band_specs_shape
#print axioms band_monotone_grid
#print axioms level_highest_solved
#print axioms level_none_when_nothing_solved
#print axioms refute_zero_dim_easiest
#print axioms refute_overflow_low_band
#print axioms refute_corrupt_evidence_counts
#print axioms refute_zero_grid_solve
#print axioms ladder_nonpositive_empty
#print axioms ladder_step_error_propagates
#print axioms ladder_step_wrong_dims
#print axioms refute_ladder_unbounded

end LevelsDirect
