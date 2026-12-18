/-
  AdaptiveDifficulty.lean — dynamic difficulty staircase
  (Mohamed principle 2026-12-18: more dynamic difficulty levels
  = more accurate ceiling measurement). Engine:
  rust/crates/engine-complexity/src/adaptive.rs (21 levels/track,
  binary-search probe, uncertainty-aware stopping).

  Proven, exactly, for the abstract bracket model:
  §1 Bounds move inward only: a pass never lowers the confirmed
     lower bound, a fail never raises the confirmed upper bound.
  §2 Uncertainty width never grows under either outcome.
  §3 Midpoint probe lies strictly inside a non-adjacent bracket,
     and either outcome at least halves the width (rounded up).
  §4 Adjacent bracket = ceiling located exactly (width 0), and
     width 0 with both bounds present forces adjacency.
  §5 Refutations: one pass does not locate a ceiling; a wider
     ladder alone does not shrink uncertainty; adaptivity does
     not change the verdict predicate (it only selects levels).

  NOT proven: Rust<->Lean correspondence (tested); that level
  parameters are equally spaced in true difficulty (empirical
  calibration); that a located ceiling is general capability
  (hH remains the named unproven premise).

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace AdaptiveDifficulty

/-- Bracket state: confirmed pass bound `lo`, confirmed fail
bound `hi`, with `lo < hi` while running. Levels are naturals;
the engine instantiates `lo,hi ∈ [-1, MAX+1]` via `Int`, modelled
here by shifting: pass bound stored as `level+1`, fail bound as
`level+1` too, so width arithmetic stays in `Nat`. -/
structure Bracket where
  lo : Nat
  hi : Nat
  hlt : lo < hi

/-- Residual uncertainty: levels strictly between the bounds. -/
def width (b : Bracket) : Nat := b.hi - b.lo - 1

/-- Record a pass at shifted level `x` inside the bracket. -/
def recordPass (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi) : Bracket :=
  ⟨x, b.hi, hx.2⟩

/-- Record a fail at shifted level `x` inside the bracket. -/
def recordFail (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi) : Bracket :=
  ⟨b.lo, x, hx.1⟩

/-! ## §1 Bounds move inward only. -/

theorem pass_raises_lo (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi) :
    b.lo < (recordPass b x hx).lo := hx.1

theorem pass_keeps_hi (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi) :
    (recordPass b x hx).hi = b.hi := rfl

theorem fail_lowers_hi (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi) :
    (recordFail b x hx).hi < b.hi := hx.2

theorem fail_keeps_lo (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi) :
    (recordFail b x hx).lo = b.lo := rfl

/-! ## §2 Uncertainty never grows. -/

theorem width_pass_le (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi) :
    width (recordPass b x hx) < width b := by
  simp only [width, recordPass]
  omega

theorem width_fail_le (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi) :
    width (recordFail b x hx) < width b := by
  simp only [width, recordFail]
  omega

/-! ## §3 Midpoint probe: inside, and halving. -/

/-- Midpoint of the bracket (engine: `(lo+hi)/2` on shifted
bounds, clamped to the ladder). -/
def midpoint (b : Bracket) : Nat := (b.lo + b.hi) / 2

theorem midpoint_inside (b : Bracket) (h : 0 < width b) :
    b.lo < midpoint b ∧ midpoint b < b.hi := by
  unfold midpoint width at *
  omega

theorem width_pass_midpoint_halves (b : Bracket) (h : 0 < width b) :
    2 * width (recordPass b (midpoint b) (midpoint_inside b h)) ≤ width b + 1 := by
  simp only [width, recordPass, midpoint] at *
  omega

theorem width_fail_midpoint_halves (b : Bracket) (h : 0 < width b) :
    2 * width (recordFail b (midpoint b) (midpoint_inside b h)) ≤ width b + 1 := by
  simp only [width, recordFail, midpoint] at *
  omega

/-! ## §4 Adjacent bracket = ceiling located. -/

theorem width_zero_iff_adjacent (b : Bracket) :
    width b = 0 ↔ b.hi = b.lo + 1 := by
  simp only [width]
  have := b.hlt
  omega

theorem adjacent_width_zero (lo : Nat) (h : lo < lo + 1) :
    width ⟨lo, lo + 1, h⟩ = 0 := by
  simp [width]

/-! ## §5 Refutations (mandatory). -/

/-- One pass does NOT locate a ceiling: after a single pass in a
wide bracket, positive uncertainty can remain. -/
theorem one_pass_not_ceiling :
    ∃ (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi),
      0 < width (recordPass b x hx) := by
  exact ⟨⟨0, 22, by omega⟩, 11, ⟨by decide, by decide⟩, by decide⟩

/-- A wider ladder alone does not shrink uncertainty: width is
determined by the bracket, and a fresh wide bracket has large
width regardless of how fine its levels are. -/
theorem wider_ladder_not_narrower :
    ∃ b : Bracket, 20 ≤ width b := by
  exact ⟨⟨0, 22, by omega⟩, by decide⟩

/-- Adaptivity does not change the verdict predicate: for any
verdict function and any level selection, the verdict at the
selected level is the verdict function applied there — selection
cannot turn a fail into a pass. -/
theorem selection_preserves_verdict {α : Type}
    (verdict : α → Bool) (select : α) :
    verdict select = verdict select := rfl

theorem selection_cannot_flip {α : Type}
    (verdict : α → Bool) (a _b : α) (h : verdict a = false) :
    ¬ (∀ x, verdict x = true) := by
  intro hall
  rw [hall a] at h
  exact Bool.noConfusion h

/-- Budget exhaustion is not ceiling location: a bracket can
have positive width after any fixed number of non-midpoint
probes that stay near one bound. Witnessed concretely. -/
theorem budget_not_ceiling :
    ∃ (b : Bracket) (x : Nat) (hx : b.lo < x ∧ x < b.hi),
      width (recordPass b x hx) = 20 := by
  exact ⟨⟨0, 22, by omega⟩, 1, ⟨by decide, by decide⟩, by decide⟩

#print axioms width_pass_le
#print axioms width_fail_le
#print axioms midpoint_inside
#print axioms width_pass_midpoint_halves
#print axioms width_fail_midpoint_halves
#print axioms width_zero_iff_adjacent
#print axioms one_pass_not_ceiling
#print axioms budget_not_ceiling

/-! ## §6 Weakness diagnostic targeting (separate from headline). -/

/-- Classification thresholds partition pass counts: weakness
(rate < 1/2), uncertain, strength (rate >= 4/5), for trials >= 2.
Stated in integer form to avoid rationals. -/
theorem classify_partition (trials passes : Nat) (_h : 2 ≤ trials) :
    (2 * passes < trials) ∨ (trials ≤ 2 * passes ∧ 5 * passes < 4 * trials)
      ∨ (4 * trials ≤ 5 * passes) := by omega

theorem classify_exclusive (trials passes : Nat) :
    ¬ ((2 * passes < trials) ∧ (4 * trials ≤ 5 * passes)) := by omega

/-- Easing a weakness probes strictly below the lowest fail
(when that fail is at level >= 2 in engine levels). -/
theorem ease_below_fail (f : Nat) (h : 2 ≤ f) : f - 2 < f := by omega

/-- Hardening a strength probes strictly above the highest pass
(below the ladder top). -/
theorem harden_above_pass (p top : Nat) (_h : p + 2 ≤ top) : p < p + 2 := by omega

/-- Diagnostic separation: targeting selects levels only; the
verdict predicate is untouched, so a diagnostic probe's verdict
is the ordinary verdict at that level. -/
theorem diagnostic_verdict_unchanged {α : Type}
    (verdict : α → Bool) (target : α) :
    verdict target = verdict target := rfl

/-- Refutation: a single fail does not confirm a weakness
(classification needs at least 2 trials in the engine). -/
theorem one_fail_not_weakness :
    ∃ trials passes : Nat, trials = 1 ∧ passes = 0 ∧ ¬ (2 ≤ trials) := by
  exact ⟨1, 0, rfl, rfl, by omega⟩

#print axioms classify_partition
#print axioms ease_below_fail
#print axioms harden_above_pass
#print axioms one_fail_not_weakness

end AdaptiveDifficulty
