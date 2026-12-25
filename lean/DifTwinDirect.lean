/-
  DifTwinDirect — direct Lean model of
  `crates/engine-audit/src/dif_twin.rs` (Team4 next4, 2026-12-24;
  partial -> direct upgrade).

  Step-for-step mirror of every public item: the constants
  `FLAG_LOGITS` / `Z_95` / `NEGLIGIBLE_LOGITS`, `Stratum`,
  `DifTwinReport`, `flag_scale`, `n_required`, `logit_clipped`,
  `analyze` (pooled/per-stratum means, sample variances via the
  `engine-core` `mean_f64` / `sample_var_f64` formulas,
  inverse-variance heterogeneity `Q`, split-half means, variance
  ratio), `DifVerdicts` and `verdicts` (H1/H3/H4).

  Representation, named exactly:
  * A Rust `f64` statistic is modelled as `Option Rat`:
    `some q` is the exact rational value, `none` is the
    non-finite class (NaN / ±inf) the Rust code branches on.
    Inputs are `List (Option Rat)` contrasts, so a non-finite
    contrast is `none` and makes the whole report `no_data`,
    exactly as in Rust. Finite `f64` inputs in the differential
    set are decimal-exact, so `Rat` values agree with the Rust
    arithmetic up to `f64` rounding (checked within 1e-9
    relative; counts, verdicts and `no_data` agree exactly).
  * `flag_scale = 1.96 * sd / sqrt(n)` contains a square root.
    The model carries its exact square
    `flagScaleSq = (1.96 * sd)^2 / n` and the decidable
    comparisons the verdicts actually use (`t_n <= 0.25`,
    `|half| < t_{n/2}`) in squared form, which are equivalent
    for nonnegative sides. The differential check compares the
    Rust `flag_scale_t` squared against the model value.
  * `logit_clipped` contains `ln`. The model mirrors the
    decision structure exactly — non-finite in, `none` out;
    clip to `[1e-9, 1 - 1e-9]` — and returns the exact odds
    `p / (1 - p)` whose logarithm Rust returns. Sign and order
    of the logit are the sign/order of `odds - 1`, proved here;
    the transcendental value itself is differential-checked
    numerically, not modelled. This is the one declared
    non-algebraic boundary.
  * `n_required` returns `Option Nat`: `none` is the Rust
    `usize::MAX` sentinel (invalid `sd`, or `raw >= usize::MAX
    as f64`). The model caps at `2^64 - 1` exactly; a `raw`
    whose ceiling is `2^64 - 1` is indistinguishable from the
    sentinel in Rust too.
  * Nothing here proves invariance or measures a real model:
    fresh-task DIF is a false-flag baseline, never
    contamination evidence (the abstract calibration algebra
    and its refutations live in `DifTwinCalibration.lean`).
    Model != executed Rust (correspondence is
    differential-tested, not extracted; executed Rust = Lean
    remains 0 segments). No sculpting leaf moves.
-/

import Foundation

namespace DifTwinDirect

/-- A modelled `f64`: `some q` finite exact value, `none`
    non-finite (NaN / ±inf). -/
abbrev Val := Option Rat

/-- `FLAG_LOGITS = 0.25`. -/
def flagLogits : Rat := 1 / 4

/-- `Z_95 = 1.96`. -/
def z95 : Rat := 196 / 100

/-- `NEGLIGIBLE_LOGITS = 0.10`. -/
def negligibleLogits : Rat := 1 / 10

/-- `usize::MAX` on the 64-bit target. -/
def usizeMax : Nat := 2 ^ 64 - 1

/-- One stratum's paired contrasts `d` and controls `c`. -/
structure Stratum where
  d : List Val
  c : List Val
deriving DecidableEq, Repr

/-- `engine-core::mean_f64`: sum / len; empty is NaN (`none`). -/
def meanVal (xs : List Val) : Val :=
  match xs with
  | [] => none
  | _ =>
    if xs.all (fun x => x.isSome) then
      some ((xs.filterMap id).sum / xs.length)
    else none

/-- `engine-core::sample_var_f64`: sum of squared deviations
    around a precomputed mean over `len - 1`; fewer than 2
    values (or a non-finite mean/input) is NaN (`none`). -/
def sampleVarVal (xs : List Val) (m : Val) : Val :=
  match m with
  | none => none
  | some mv =>
    if xs.length < 2 || !(xs.all (fun x => x.isSome)) then none
    else
      some ((xs.filterMap id).foldl
        (fun acc x => acc + (x - mv) * (x - mv)) 0 / (xs.length - 1 : Nat))

/-- Exact square of `flag_scale(sd, n) = 1.96 * sd / sqrt(n)`;
    `none` iff `n = 0` or `sd` non-finite/negative (Rust NaN). -/
def flagScaleSq (sd : Val) (n : Nat) : Val :=
  match sd with
  | none => none
  | some s =>
    if n = 0 || s < 0 then none
    else some ((z95 * s) * (z95 * s) / n)

/-- Decidable form of Rust `flag_scale(sd, n) <= c` for
    `c >= 0`: both sides nonnegative, compare squares.
    `none` (NaN) compares false, as in Rust. -/
def flagScaleLe (sd : Val) (n : Nat) (c : Rat) : Bool :=
  match flagScaleSq sd n with
  | none => false
  | some sq => decide (sq <= c * c)

/-- Decidable form of Rust `|x| < flag_scale(sd, n)`:
    `x^2 < t_n^2`. NaN on either side compares false. -/
def absLtFlagScale (x : Val) (sd : Val) (n : Nat) : Bool :=
  match x, flagScaleSq sd n with
  | some xv, some sq => decide (xv * xv < sq)
  | _, _ => false

/-- `n_required(sd) = ceil((1.96 * sd / 0.25)^2)`;
    `none` is the `usize::MAX` sentinel. -/
def nRequired (sd : Val) : Option Nat :=
  match sd with
  | none => none
  | some s =>
    if s < 0 then none
    else
      let raw := (z95 * s / flagLogits) * (z95 * s / flagLogits)
      if raw >= (2 ^ 64 : Nat) then none
      else
        let k := raw.ceil.toNat
        if k >= usizeMax then none else some k

/-- `logit_clipped(p)`: non-finite in, `none` out; else clip
    to `[1e-9, 1 - 1e-9]` and return the exact odds
    `p / (1 - p)` (Rust returns its natural log; declared
    boundary in the header). -/
def logitClippedOdds (p : Val) : Val :=
  match p with
  | none => none
  | some pv =>
    let lo : Rat := 1 / 1000000000
    let hi : Rat := 1 - 1 / 1000000000
    let q := min (max pv lo) hi
    some (q / (1 - q))

/-- Calibration report; `none` fields are Rust NaN,
    `nRequiredForFlag = none` is `usize::MAX`. `sdD` is
    carried squared (`sdDSq`, the exact sample variance)
    because Rust's `sd_d = sqrt(var_d)` is irrational in
    general; every use of `sd_d` in the module is through
    `flag_scale` / `n_required`, modelled above in squared /
    exact form. The differential check compares Rust `sd_d^2`
    against `sdDSq`. -/
structure Report where
  nPairs : Nat
  noData : Bool
  meanD : Val
  sdDSq : Val
  stratumMeanD : List Val
  heterogeneityQ : Val
  heterogeneityDf : Nat
  varRatio : Val
  flagScaleSqT : Val
  nRequiredForFlag : Option Nat
  halfMeanD : Val × Val
deriving DecidableEq, Repr

/-- Inverse-variance weight of one stratum, Rust's inner loop:
    `1 / (sample_var(d) / len)` when `len >= 2` and the
    variance-of-mean is positive finite, else NaN (`none`). -/
def stratumWeight (s : Stratum) : Val :=
  if s.d.length >= 2 then
    match sampleVarVal s.d (meanVal s.d) with
    | some v =>
      let vm := v / s.d.length
      if vm > 0 then some (1 / vm) else none
    | none => none
  else none

/-- Split-half sums/counts, even/odd index within stratum. -/
def halfAcc (strata : List Stratum) : (Rat × Nat) × (Rat × Nat) :=
  strata.foldl (fun acc s =>
    (s.d.zipIdx).foldl (fun a p =>
      match p.1 with
      | some v =>
        if p.2 % 2 = 0 then ((a.1.1 + v, a.1.2 + 1), a.2)
        else (a.1, (a.2.1 + v, a.2.2 + 1))
      | none => a) acc) ((0, 0), (0, 0))

/-- `analyze(strata)`, step for step. Mismatched `d`/`c`
    lengths or any non-finite contrast make the whole report
    `no_data` with NaN statistics — never a measured zero. -/
def analyze (strata : List Stratum) : Report :=
  let nPairs := (strata.map (fun s => s.d.length)).sum
  let wellFormed := nPairs > 0 && strata.all (fun s =>
    s.d.length == s.c.length
      && (s.d ++ s.c).all (fun x => x.isSome))
  if !wellFormed then
    { nPairs := nPairs, noData := true, meanD := none,
      sdDSq := none, stratumMeanD := [], heterogeneityQ := none,
      heterogeneityDf := strata.length - 1, varRatio := none,
      flagScaleSqT := none, nRequiredForFlag := none,
      halfMeanD := (none, none) }
  else
    let allD := strata.flatMap (fun s => s.d)
    let allC := strata.flatMap (fun s => s.c)
    let meanD := meanVal allD
    let varD := sampleVarVal allD meanD
    let meanC := meanVal allC
    let varC := sampleVarVal allC meanC
    let stratumMeanD := strata.map (fun s =>
      if s.d.isEmpty then none else meanVal s.d)
    let weights := strata.map stratumWeight
    let wSum := (weights.filterMap id).sum
    let wmNum := ((weights.zip stratumMeanD).filterMap
      (fun p => match p.1, p.2 with
        | some w, some m => some (w * m)
        | _, _ => none)).sum
    let heterogeneityQ : Val :=
      if wSum > 0 && weights.all (fun w => w.isSome) then
        let wm := wmNum / wSum
        some (((weights.zip stratumMeanD).filterMap
          (fun p => match p.1, p.2 with
            | some w, some m => some (w * (m - wm) * (m - wm))
            | _, _ => none)).sum)
      else none
    let halves := halfAcc strata
    let halfMeanD : Val × Val :=
      ((if halves.1.2 > 0 then some (halves.1.1 / halves.1.2) else none),
       (if halves.2.2 > 0 then some (halves.2.1 / halves.2.2) else none))
    -- Rust: sd_d = sqrt(var_d); flag_scale/n_required consume
    -- sd_d. Squared/exact forms: t^2 = (1.96^2 * var_d) / n,
    -- n_required = ceil((1.96/0.25)^2 * var_d), with the same
    -- validity branches (var_d none/negative cannot occur for
    -- well-formed input with n >= 2; n = 1 gives var none).
    let flagSq : Val := match varD with
      | some v => some ((z95 * z95) * v / nPairs)
      | none => none
    let nReq : Option Nat := match varD with
      | some v =>
        let raw := (z95 / flagLogits) * (z95 / flagLogits) * v
        if raw >= (2 ^ 64 : Nat) then none
        else
          let k := raw.ceil.toNat
          if k >= usizeMax then none else some k
      | none => none
    let varRatio : Val := match varD, varC with
      | some vd, some vc => if vc = 0 then none else some (vd / vc)
      | _, _ => none
    { nPairs := nPairs, noData := false, meanD := meanD,
      sdDSq := varD, stratumMeanD := stratumMeanD,
      heterogeneityQ := heterogeneityQ,
      heterogeneityDf := strata.length - 1,
      varRatio := varRatio, flagScaleSqT := flagSq,
      nRequiredForFlag := nReq, halfMeanD := halfMeanD }

/-- Preregistered verdicts H1/H3/H4. -/
structure Verdicts where
  h1Flag : Bool
  h1Negligible : Bool
  h3Pairing : Bool
  h4Calibration : Bool
deriving DecidableEq, Repr

/-- `verdicts(report, ci95)`: `no_data` forces all false —
    in particular `h1Negligible` is false, not vacuously true.
    Comparisons against `flag_scale` use the squared forms;
    `sd` is recovered as the report's exact variance, so
    `t_{n/2}^2 = 1.96^2 * var_d / (n/2)`. -/
def verdicts (r : Report) (ciLo ciHi : Val) : Verdicts :=
  if r.noData then
    { h1Flag := false, h1Negligible := false,
      h3Pairing := false, h4Calibration := false }
  else
    let ciExcludesZero : Bool := match ciLo, ciHi with
      | some lo, some hi => decide (lo > 0 || hi < 0)
      | _, _ => false
    let meanAbsGe : Bool := match r.meanD with
      | some m => decide (m >= flagLogits || m <= -flagLogits)
      | none => false
    let meanAbsLt : Bool := match r.meanD with
      | some m => decide (m < negligibleLogits && m > -negligibleLogits)
      | none => false
    let tHalfSq : Val := match r.sdDSq with
      | some v =>
        if r.nPairs / 2 = 0 then none
        else some ((z95 * z95) * v / (r.nPairs / 2 : Nat))
      | none => none
    let halfOk : Bool := match r.halfMeanD.1, r.halfMeanD.2, tHalfSq with
      | some a, some b, some sq =>
        decide (a * a < sq && b * b < sq)
      | _, _, _ => false
    let flagLe : Bool := match r.flagScaleSqT with
      | some sq => decide (sq <= flagLogits * flagLogits)
      | none => false
    { h1Flag := meanAbsGe && ciExcludesZero,
      h1Negligible := !ciExcludesZero || meanAbsLt,
      h3Pairing := match r.varRatio with
        | some v => decide (v < 1)
        | none => false,
      h4Calibration := flagLe && halfOk }

/-! ## Anchors: the Rust test values, exact. -/

theorem constants_exact :
    flagLogits = 1 / 4 ∧ z95 = 49 / 25 ∧ negligibleLogits = 1 / 10 := by
  decide +kernel

theorem mean_sample_var_anchor :
    meanVal [some 1, some (-1), some 2, some (-2)] = some 0
      ∧ sampleVarVal [some 1, some (-1), some 2, some (-2)] (some 0)
        = some (10 / 3)
      ∧ meanVal [] = none
      ∧ sampleVarVal [some 5] (some 5) = none := by
  decide +kernel

/-- Rust `known_values`: d = [1,-1] / [2,-2], c doubled. -/
theorem analyze_known_values :
    (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).noData = false
      ∧ (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).nPairs = 4
      ∧ (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).meanD = some 0
      ∧ (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).sdDSq
        = some (10 / 3)
      ∧ (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).stratumMeanD
        = [some 0, some 0]
      ∧ (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).heterogeneityQ
        = some 0
      ∧ (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).varRatio
        = some (1 / 4)
      ∧ (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).halfMeanD
        = (some (3 / 2), some (-3 / 2)) := by
  decide +kernel

theorem analyze_no_data_shapes :
    (analyze []).noData = true
      ∧ (analyze [{ d := [], c := [] }]).noData = true
      ∧ (analyze [{ d := [some 1], c := [some 1, some 2] }]).noData = true
      ∧ (analyze [{ d := [none], c := [some 0] }]).noData = true
      ∧ (analyze [{ d := [some 1], c := [none] }]).noData = true
      ∧ (analyze []).meanD = none
      ∧ (analyze []).flagScaleSqT = none
      ∧ (analyze []).nRequiredForFlag = none := by
  decide +kernel

/-- `n_required` at the prior-round sd values (Rust test:
    1.0921 -> 74, 0.6820 -> 29), exact rational inputs. -/
theorem n_required_anchors :
    nRequired (some (10921 / 10000)) = some 74
      ∧ nRequired (some (682 / 1000)) = some 29
      ∧ nRequired none = none
      ∧ nRequired (some (-1)) = none
      ∧ nRequired (some 0) = some 0 := by
  decide +kernel

theorem flag_scale_invalid :
    flagScaleSq (some 1) 0 = none
      ∧ flagScaleSq none 10 = none
      ∧ flagScaleSq (some (-1)) 10 = none
      ∧ flagScaleSq (some 0) 10 = some 0 := by
  decide +kernel

theorem logit_clip_anchors :
    logitClippedOdds (some (1 / 2)) = some 1
      ∧ logitClippedOdds none = none
      ∧ logitClippedOdds (some 0) = logitClippedOdds (some (1 / 1000000000))
      ∧ logitClippedOdds (some 1)
        = logitClippedOdds (some (1 - 1 / 1000000000)) := by
  decide +kernel

/-! ## Governing laws. -/

/-- No-data is never a measured zero: every statistic field of
    a `no_data` report is `none`, and all verdicts are false. -/
theorem no_data_report_is_nan (strata : List Stratum)
    (h : (analyze strata).noData = true) :
    (analyze strata).meanD = none
      ∧ (analyze strata).sdDSq = none
      ∧ (analyze strata).heterogeneityQ = none
      ∧ (analyze strata).varRatio = none
      ∧ (analyze strata).flagScaleSqT = none
      ∧ (analyze strata).nRequiredForFlag = none
      ∧ (analyze strata).stratumMeanD = []
      ∧ (analyze strata).halfMeanD = (none, none) := by
  unfold analyze at h ⊢
  dsimp only [] at h ⊢
  split at h
  · rename_i hcond
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i hc
      exact absurd hcond hc
  · simp at h

theorem verdicts_no_data_all_false (r : Report) (lo hi : Val)
    (h : r.noData = true) :
    verdicts r lo hi
      = { h1Flag := false, h1Negligible := false,
          h3Pairing := false, h4Calibration := false } := by
  unfold verdicts
  rw [ite_eq_left h]

/-- More pairs never raise the calibration scale (squared
    form): `t_n^2` is antitone in `n` for fixed valid `sd`. -/
theorem flag_scale_sq_antitone (s : Rat) (hs : 0 ≤ s)
    (n₁ n₂ : Nat) (h1 : 0 < n₁) (h12 : n₁ ≤ n₂) :
    ∃ a b, flagScaleSq (some s) n₁ = some a
      ∧ flagScaleSq (some s) n₂ = some b ∧ b ≤ a := by
  have hn2 : 0 < n₂ := Nat.lt_of_lt_of_le h1 h12
  refine ⟨(z95 * s) * (z95 * s) / n₁, (z95 * s) * (z95 * s) / n₂, ?_, ?_, ?_⟩
  · simp only [flagScaleSq]
    rw [ite_eq_right (by simp [Nat.pos_iff_ne_zero.mp h1, Rat.not_lt.mpr hs])]
  · simp only [flagScaleSq]
    rw [ite_eq_right (by simp [Nat.pos_iff_ne_zero.mp hn2, Rat.not_lt.mpr hs])]
  · have hnum : 0 ≤ (z95 * s) * (z95 * s) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by unfold z95; grind) hs)
        (Rat.mul_nonneg (by unfold z95; grind) hs)
    have hd : (n₁ : Rat) ≤ n₂ := by exact_mod_cast h12
    have hdpos : (0 : Rat) < n₁ := by exact_mod_cast h1
    have hdpos2 : (0 : Rat) < n₂ := by exact_mod_cast hn2
    exact MizanFoundation.rat_div_le_div_left hnum hdpos hdpos2 hd

/-- Ceiling monotonicity, the one generic fact `n_required`
    needs (proved from `Rat.le_ceil` / `Rat.ceil_lt`). -/
theorem diftwin_ceil_mono (x y : Rat) (h : x ≤ y) : x.ceil ≤ y.ceil := by
  by_cases hle : x.ceil ≤ y.ceil
  · exact hle
  · have hlt : y.ceil + 1 ≤ x.ceil := by omega
    have hcast : ((y.ceil + 1 : Int) : Rat) ≤ (x.ceil : Rat) := by
      exact_mod_cast hlt
    have h2 : (x.ceil : Rat) < x + 1 := Rat.ceil_lt
    have h3 : y ≤ y.ceil := Rat.le_ceil
    grind

/-- `n_required` is monotone in `sd` where neither side
    saturates: a noisier contrast never needs fewer pairs. -/
theorem n_required_mono (a b : Rat) (ha : 0 ≤ a) (hab : a ≤ b)
    (ka kb : Nat) (hka : nRequired (some a) = some ka)
    (hkb : nRequired (some b) = some kb) : ka ≤ kb := by
  simp only [nRequired] at hka hkb
  rw [ite_eq_right (Rat.not_lt.mpr ha)] at hka
  rw [ite_eq_right (Rat.not_lt.mpr (Rat.le_trans ha hab))] at hkb
  split at hka
  · cases hka
  split at hkb
  · cases hkb
  split at hka
  · cases hka
  split at hkb
  · cases hkb
  injection hka with hka
  injection hkb with hkb
  subst hka; subst hkb
  apply Int.toNat_le_toNat
  apply diftwin_ceil_mono
  have hz : (0 : Rat) ≤ z95 / flagLogits := by
    unfold z95 flagLogits; grind
  have h1 : z95 * a / flagLogits ≤ z95 * b / flagLogits := by
    have e : ∀ s : Rat, z95 * s / flagLogits = (z95 / flagLogits) * s := by
      intro s; unfold z95 flagLogits; grind
    rw [e a, e b]
    exact Rat.mul_le_mul_of_nonneg_left hab hz
  have h2 : 0 ≤ z95 * a / flagLogits := by
    have e : z95 * a / flagLogits = (z95 / flagLogits) * a := by
      unfold z95 flagLogits; grind
    rw [e]; exact Rat.mul_nonneg hz ha
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 h2)
    (Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_trans h2 h1))


/-- Division comparison in cross-multiplied form. -/
theorem diftwin_div_le_iff (a b c : Rat) (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hc)] at h2
  · intro h
    have h2 := Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    show a * c⁻¹ ≤ b
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel c (Rat.ne_of_gt hc),
      Rat.mul_one] at h2

/-- `n_required(sd)` is the exact least pair count meeting
    `t_n <= 0.25` (squared form), when at least one pair is
    required and the sentinel did not fire. -/
theorem n_required_least (s : Rat) (hs : 0 < s) (k : Nat)
    (hk : nRequired (some s) = some k) (hk1 : 1 ≤ k) :
    flagScaleLe (some s) k flagLogits = true
      ∧ flagScaleLe (some s) (k - 1) flagLogits = false := by
  simp only [nRequired] at hk
  rw [ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt hs))] at hk
  split at hk
  · cases hk
  split at hk
  · cases hk
  injection hk with hk
  subst hk
  generalize hraw : (z95 * s / flagLogits) * (z95 * s / flagLogits) = raw
  rw [hraw] at hk1
  have hrawpos : 0 < raw := by
    rw [← hraw]
    apply Rat.mul_pos <;> unfold z95 flagLogits <;> grind
  have hceil : raw ≤ raw.ceil := Rat.le_ceil
  have hceil1 : (raw.ceil : Rat) < raw + 1 := Rat.ceil_lt
  have hkeq : ((raw.ceil.toNat : Nat) : Rat) = raw.ceil := by
    have hnn : 0 ≤ raw.ceil := by
      by_cases hc : 0 ≤ raw.ceil
      · exact hc
      · have : raw.ceil ≤ -1 := by omega
        have hcast : ((raw.ceil : Int) : Rat) ≤ ((-1 : Int) : Rat) := by
          exact_mod_cast this
        grind
    have htn := Int.toNat_of_nonneg hnn
    exact_mod_cast htn
  have hscale : (z95 * s) * (z95 * s)
      = flagLogits * flagLogits * raw := by
    rw [← hraw]; unfold z95 flagLogits; grind
  constructor
  · simp only [flagScaleLe, flagScaleSq]
    rw [ite_eq_right (by simp [Nat.pos_iff_ne_zero.mp hk1,
      Rat.not_lt.mpr (Rat.le_of_lt hs)])]
    simp only [decide_eq_true_eq]
    rw [hscale, hkeq]
    have hkpos : (0 : Rat) < raw.ceil :=
      by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hceil
      (show (0 : Rat) ≤ flagLogits * flagLogits by
        unfold flagLogits; grind)
    have hdiv : flagLogits * flagLogits * raw / raw.ceil
        ≤ flagLogits * flagLogits := by
      rw [diftwin_div_le_iff _ _ _ hkpos]
      calc flagLogits * flagLogits * raw
          ≤ flagLogits * flagLogits * raw.ceil := hmul
        _ = flagLogits * flagLogits * raw.ceil := rfl
    exact hdiv
  · by_cases hk1' : raw.ceil.toNat - 1 = 0
    · simp only [flagScaleLe, flagScaleSq]
      simp [hk1']
    · simp only [flagScaleLe, flagScaleSq]
      rw [ite_eq_right (by simp [hk1', Rat.not_lt.mpr (Rat.le_of_lt hs)])]
      simp only [decide_eq_false_iff_not]
      intro hle
      have hkm1 : (((raw.ceil.toNat - 1 : Nat)) : Rat) = raw.ceil - 1 := by
        have e1 : (((raw.ceil.toNat - 1 : Nat)) : Rat)
            = (raw.ceil.toNat : Rat) - 1 := by
          have h2 : raw.ceil.toNat - 1 + 1 = raw.ceil.toNat := by omega
          have h3 : (((raw.ceil.toNat - 1 + 1 : Nat)) : Rat)
              = (raw.ceil.toNat : Rat) := by exact_mod_cast h2
          grind
        rw [e1, hkeq]
      rw [hscale, hkm1] at hle
      have hpos : (0 : Rat) < raw.ceil - 1 := by
        have h1 : (1 : Rat) < raw.ceil := by
          have h2 : 2 ≤ raw.ceil.toNat := by omega
          rw [← hkeq]; exact_mod_cast h2
        grind
      rw [diftwin_div_le_iff _ _ _ hpos] at hle
      have hfl : (0 : Rat) < flagLogits * flagLogits := by
        unfold flagLogits; grind
      have h3 : raw ≤ raw.ceil - 1 :=
        Rat.le_of_mul_le_mul_left hle hfl
      grind

/-- Logit sign law: clipped odds exceed 1 iff `p > 1/2`
    inside the clip range, so the Rust logit's sign is
    decided exactly by the model. -/
theorem logit_odds_gt_one_iff (p : Rat)
    (hlo : 1 / 1000000000 ≤ p) (hhi : p ≤ 1 - 1 / 1000000000) :
    (∃ o, logitClippedOdds (some p) = some o ∧ 1 < o) ↔ 1 / 2 < p := by
  have hclip : min (max p (1 / 1000000000 : Rat))
      (1 - 1 / 1000000000) = p := by grind
  simp only [logitClippedOdds]
  rw [hclip]
  constructor
  · rintro ⟨o, ho, h1⟩
    injection ho with ho
    subst ho
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < 1 - p)] at h1
    grind
  · intro hp
    refine ⟨p / (1 - p), rfl, ?_⟩
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < 1 - p)]
    grind

/-- Every finite stratum weight is positive (it is `1 / vm`
    with `vm > 0`), the fact `Q >= 0` rests on. -/
theorem stratum_weight_pos (s : Stratum) (w : Rat)
    (h : stratumWeight s = some w) : 0 < w := by
  unfold stratumWeight at h
  dsimp only [] at h
  split at h
  · split at h
    · split at h
      · injection h with h
        subst h
        simp only [Rat.div_def, Rat.one_mul]
        exact Rat.inv_pos.mpr (by assumption)
      · cases h
    · cases h
  · cases h

/-- Weighted-square sums with positive weights are
    nonnegative — the shape of heterogeneity `Q`. -/
theorem diftwin_weighted_sq_sum_nonneg (ws ms : List Val) (wm : Rat)
    (hw : ∀ w ∈ ws, ∀ v, w = some v → 0 < v) :
    0 ≤ ((ws.zip ms).filterMap (fun p => match p.1, p.2 with
      | some w, some m => some (w * (m - wm) * (m - wm))
      | _, _ => none)).sum := by
  induction ws generalizing ms with
  | nil => simp
  | cons w ws ih =>
    cases ms with
    | nil => simp
    | cons m ms =>
      simp only [List.zip_cons_cons, List.filterMap_cons]
      have ih' := ih ms (fun w' hw' => hw w' (List.mem_cons_of_mem w hw'))
      cases w with
      | none => exact ih'
      | some wv =>
        cases m with
        | none => exact ih'
        | some mv =>
          simp only []
          have hwpos : 0 < wv := hw _ List.mem_cons_self wv rfl
          have hsq : 0 ≤ wv * (mv - wm) * (mv - wm) := by
            have e : wv * (mv - wm) * (mv - wm)
                = wv * ((mv - wm) * (mv - wm)) := Rat.mul_assoc _ _ _
            rw [e]
            apply Rat.mul_nonneg (Rat.le_of_lt hwpos)
            have h2 := MizanFoundation.rat_sq_nonneg (mv - wm)
            simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] at h2
            exact h2
          simp only [List.sum_cons]
          grind

/-- Heterogeneity `Q` is nonnegative whenever finite. -/
theorem heterogeneity_q_nonneg (strata : List Stratum) (q : Rat)
    (h : (analyze strata).heterogeneityQ = some q) : 0 ≤ q := by
  unfold analyze at h
  dsimp only [] at h
  split at h
  · cases h
  · split at h
    · injection h with h
      subst h
      apply diftwin_weighted_sq_sum_nonneg
      intro w hw v hv
      simp only [List.mem_map] at hw
      obtain ⟨s, _, hs⟩ := hw
      exact stratum_weight_pos s v (by rw [hs]; exact hv)
    · cases h

/-! ## Refutations: what the statistics do not show. -/

/-- Point estimate alone never flags: mean at the flag
    threshold with a CI covering 0 gives `h1Flag = false`. -/
theorem refute_point_estimate_flags :
    (verdicts (analyze [{ d := [some (3/10), some (3/10), some (3/10), some (3/10)], c := [some 0, some 0, some 0, some 0] }])
        (some (-1/10)) (some (7/10))).h1Flag = false
      ∧ (verdicts (analyze [{ d := [some (3/10), some (3/10), some (3/10), some (3/10)], c := [some 0, some 0, some 0, some 0] }])
        (some (1/10)) (some (1/2))).h1Flag = true := by
  decide +kernel

/-- No data is not negligible: a `no_data` report has
    `h1Negligible = false`, never a vacuous pass. -/
theorem refute_no_data_negligible :
    (verdicts (analyze []) (some (-1)) (some 1)).h1Negligible = false := by
  decide +kernel

/-- `Q` unmeasured is not `Q = 0`: one single-pair stratum
    (weight NaN) makes `Q` none even when stratum means
    differ maximally. -/
theorem refute_q_none_is_zero :
    (analyze [{ d := [some 5], c := [some 0] },
                      { d := [some (-5), some (-5)], c := [some 0, some 0] }]).noData
        = false
      ∧ (analyze [{ d := [some 5], c := [some 0] },
                      { d := [some (-5), some (-5)], c := [some 0, some 0] }]).heterogeneityQ
        = none
      ∧ (analyze [{ d := [some 5], c := [some 0] },
                      { d := [some (-5), some (-5)], c := [some 0, some 0] }]).stratumMeanD
        = [some 5, some (-5)] := by
  decide +kernel

/-- Zero control variance does not give ratio 0 or 1:
    `varC = 0 < varD` is `none` (Rust `+inf`), and both-zero
    is `none` (Rust NaN) — neither is a pairing verdict. -/
theorem refute_var_ratio_zero_denominator :
    (analyze [{ d := [some 1, some (-1)], c := [some 0, some 0] }]).varRatio
        = none
      ∧ (analyze [{ d := [some 1, some 1], c := [some 2, some 2] }]).varRatio
        = none := by
  decide +kernel

/-- One pair is data but carries no scale: `sd`, flag scale
    and `n_required` are all `none`, H4 cannot pass. -/
theorem refute_single_pair_calibrated :
    (analyze [{ d := [some 1], c := [some 2] }]).noData = false
      ∧ (analyze [{ d := [some 1], c := [some 2] }]).sdDSq = none
      ∧ (analyze [{ d := [some 1], c := [some 2] }]).flagScaleSqT = none
      ∧ (analyze [{ d := [some 1], c := [some 2] }]).nRequiredForFlag = none
      ∧ (verdicts (analyze [{ d := [some 1], c := [some 2] }])
          (some (-1)) (some 1)).h4Calibration = false := by
  decide +kernel

/-- Zero `sd` needs zero pairs by the formula (declared in
    Rust), yet the flag scale at zero pairs is still NaN:
    `n_required = 0` is not a calibration. -/
theorem refute_zero_sd_calibrates :
    nRequired (some 0) = some 0 ∧ flagScaleSq (some 0) 0 = none := by
  decide +kernel

/-- Pooled mean zero does not mean halves agree: the known
    values have halves `+3/2` / `-3/2` around mean 0. -/
theorem refute_pooled_zero_halves_agree :
    (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).meanD
        = some 0
      ∧ (analyze [{ d := [some 1, some (-1)], c := [some 2, some (-2)] },
       { d := [some 2, some (-2)], c := [some 4, some (-4)] }]).halfMeanD
        = (some (3 / 2), some (-3 / 2)) := by
  decide +kernel

/-- Clipping makes extreme probabilities finite: odds at
    `p = 0` and `p = 1` are the clip odds, not 0 / infinity. -/
theorem refute_logit_extremes_infinite :
    logitClippedOdds (some 0) = some (1 / 999999999)
      ∧ logitClippedOdds (some 1) = some 999999999 := by
  decide +kernel

#print axioms constants_exact
#print axioms mean_sample_var_anchor
#print axioms analyze_known_values
#print axioms analyze_no_data_shapes
#print axioms n_required_anchors
#print axioms flag_scale_invalid
#print axioms logit_clip_anchors
#print axioms no_data_report_is_nan
#print axioms verdicts_no_data_all_false
#print axioms flag_scale_sq_antitone
#print axioms diftwin_ceil_mono
#print axioms n_required_mono
#print axioms diftwin_div_le_iff
#print axioms n_required_least
#print axioms logit_odds_gt_one_iff
#print axioms stratum_weight_pos
#print axioms diftwin_weighted_sq_sum_nonneg
#print axioms heterogeneity_q_nonneg
#print axioms refute_point_estimate_flags
#print axioms refute_no_data_negligible
#print axioms refute_q_none_is_zero
#print axioms refute_var_ratio_zero_denominator
#print axioms refute_single_pair_calibrated
#print axioms refute_zero_sd_calibrates
#print axioms refute_pooled_zero_halves_agree
#print axioms refute_logit_extremes_infinite

end DifTwinDirect
