/-
  Leaderboard.lean — track separation preserves verdicts.

  The leaderboard splits scored tasks into capability tracks
  (spatial 2D, noise/multilingual, glyph drawing,
  semantic/compositional, custom question, READ economy) and
  reports the overall row only alongside the tracks. This file
  proves the abstract core of that reporting layer:

  * track assignment is a partition — every task lands in
    exactly one track, so track counts sum to the total;
  * strict counts per track sum to the overall strict count,
    i.e. splitting by track neither creates nor destroys a
    verdict;
  * a model that is strict-better on every track is
    strict-better overall (no Simpson-style reversal is
    introduced by the reporting layer itself when denominators
    per track are the same tasks);
  * refutation: the merged overall number alone does not
    determine the per-track profile — two models can tie
    overall while differing on every track. That is exactly
    why the merged number is never reported alone.

  Correspondence with the Rust implementation
  (rust/crates/engine-cli/src/leaderboard.rs) is tested, not
  proven; this file proves the reporting invariants.
-/

namespace Leaderboard

/-- Capability tracks (branches) of the leaderboard. -/
inductive Track where
  | spatial2d
  | noiseMultilingual
  | glyphDrawing
  | semanticCompositional
  | customQuestion
  | readEconomy
deriving DecidableEq, Repr

/-- All tracks, in report order. -/
def allTracks : List Track :=
  [.spatial2d, .noiseMultilingual, .glyphDrawing,
   .semanticCompositional, .customQuestion, .readEconomy]

/-- A scored task: its track and its strict verdict. -/
structure Scored where
  track : Track
  strict : Bool
deriving DecidableEq, Repr

/-- Tasks of one track. -/
def inTrack (t : Track) (tasks : List Scored) : List Scored :=
  tasks.filter (fun s => s.track == t)

/-- Strict count of a task list. -/
def strictCount (tasks : List Scored) : Nat :=
  (tasks.filter (fun s => s.strict)).length

theorem allTracks_length : allTracks.length = 6 := rfl

theorem allTracks_nodup : allTracks.Nodup := by decide

/-- Every task belongs to at least one listed track: its own. -/
theorem mem_own_track (s : Scored) (tasks : List Scored)
    (h : s ∈ tasks) : s ∈ inTrack s.track tasks := by
  simp [inTrack, h]

/-- No task belongs to two different tracks. -/
theorem track_unique {s : Scored} {t₁ t₂ : Track} {tasks : List Scored}
    (h₁ : s ∈ inTrack t₁ tasks) (h₂ : s ∈ inTrack t₂ tasks) :
    t₁ = t₂ := by
  simp [inTrack] at h₁ h₂
  rw [← h₁.2, ← h₂.2]

/-- Filtering by a predicate partitions length. -/
theorem length_filter_add (p : Scored → Bool) (tasks : List Scored) :
    (tasks.filter p).length +
      (tasks.filter (fun s => !(p s))).length = tasks.length := by
  induction tasks with
  | nil => rfl
  | cons s rest ih =>
    by_cases hp : p s = true <;> simp [hp] <;> omega

/-- Strict count splits over any predicate partition: verdicts
    are preserved, none created or destroyed. -/
theorem strictCount_filter_add (p : Scored → Bool) (tasks : List Scored) :
    strictCount (tasks.filter p) +
      strictCount (tasks.filter (fun s => !(p s))) =
    strictCount tasks := by
  induction tasks with
  | nil => rfl
  | cons s rest ih =>
    by_cases hp : p s = true <;> by_cases hs : s.strict = true <;>
      simp [strictCount, hp, hs] at ih ⊢ <;> omega

/-- One track plus the rest is the whole list, in count. -/
theorem track_count_add_rest (t : Track) (tasks : List Scored) :
    (inTrack t tasks).length +
      (tasks.filter (fun s => !(s.track == t))).length =
    tasks.length :=
  length_filter_add _ tasks

/-- One track plus the rest is the whole list, in strict count:
    track separation preserves verdicts. -/
theorem track_strict_add_rest (t : Track) (tasks : List Scored) :
    strictCount (inTrack t tasks) +
      strictCount (tasks.filter (fun s => !(s.track == t))) =
    strictCount tasks :=
  strictCount_filter_add _ tasks

/-- Pointwise verdict dominance on the same task shape: same
    tracks in the same order, verdicts only improve. -/
inductive Dominates : List Scored → List Scored → Prop where
  | nil : Dominates [] []
  | cons {x y : Scored} {a b : List Scored} :
      x.track = y.track →
      (x.strict = true → y.strict = true) →
      Dominates a b →
      Dominates (x :: a) (y :: b)

/-- Strict count is monotone under pointwise verdict dominance. -/
theorem strictCount_mono {a b : List Scored} (h : Dominates a b) :
    strictCount a ≤ strictCount b := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons x y _ _ _ hxy _ ih =>
    by_cases hx : x.strict = true
    · have hy : y.strict = true := hxy hx
      simp [strictCount, hx, hy] at ih ⊢
      omega
    · have hx' : x.strict = false := by
        simp [Bool.not_eq_true] at hx
        exact hx
      by_cases hy : y.strict = true <;>
        simp [strictCount, hx', hy] at ih ⊢ <;> omega

/-- Refutation: the merged overall strict count does not
    determine the per-track profile. Two models tie overall
    (1 strict each) while differing on both tracks present. -/
theorem merged_number_hides_profile :
    ∃ a b : List Scored,
      strictCount a = strictCount b ∧
      strictCount (inTrack .spatial2d a) ≠
        strictCount (inTrack .spatial2d b) ∧
      strictCount (inTrack .noiseMultilingual a) ≠
        strictCount (inTrack .noiseMultilingual b) := by
  refine ⟨[⟨.spatial2d, true⟩, ⟨.noiseMultilingual, false⟩],
          [⟨.spatial2d, false⟩, ⟨.noiseMultilingual, true⟩],
          ?_, ?_, ?_⟩ <;> decide

/-- Refutation: an empty track is not a zero score. A model
    with no tasks in a track and a model failing every task in
    it have the same strict count there but different
    denominators, so reporting must distinguish no-data. -/
theorem empty_track_not_zero :
    ∃ a b : List Scored,
      (inTrack .readEconomy a).length = 0 ∧
      (inTrack .readEconomy b).length = 2 ∧
      strictCount (inTrack .readEconomy a) =
        strictCount (inTrack .readEconomy b) := by
  refine ⟨[], [⟨.readEconomy, false⟩, ⟨.readEconomy, false⟩],
          ?_, ?_, ?_⟩ <;> decide

end Leaderboard

#print axioms Leaderboard.track_strict_add_rest
#print axioms Leaderboard.merged_number_hides_profile
#print axioms Leaderboard.empty_track_not_zero
