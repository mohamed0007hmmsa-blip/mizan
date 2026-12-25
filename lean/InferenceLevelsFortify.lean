/-
  Fortification of `crates/engine-complexity/src/inference.rs`
  (795 lines) + `levels.rs` (311 lines), classification
  empirical-only. Isolated patch in `patched/`; product untouched.

  Fuzz first (harness, 95,343 checks): orig 6,495 failures in
  9 classes — general_rule prompt contained the whole ideal
  (canonical description carries verbatim RULE lines), hint
  examples taught unparseable `op==` and could equal the ideal,
  normalise_label not idempotent (1,793/20,000), duplicate
  ideal scored stating-once 0, explicit label silently ignored,
  corrupt verdicts inflated attempted (3,164/5,000 lists),
  zero dims read as band 0, ladder accepted wrong-dims tasks.

  Scope, honestly: this file models the arithmetic / list /
  token layer — band thresholds, level aggregation over
  (band, verdict-percent) pairs, token-level label
  normalisation (articles/dots as tokens; whitespace/case
  collapse is Rust-side), deduplicated-ideal multiset
  verification via counts, RULE-line stripping, and
  non-colliding hint-example choice. It does NOT prove the
  Rust binary equals this model; that is correspondence-tested
  in `correspondence.py` against the patched Rust harness
  output and CPython seed vectors. Verdicts are modelled as
  percent 0..100 (solved = 100); NaN/inf/out-of-range Rust
  verdicts correspond to percent > 100, i.e. corrupt/skipped.
-/

namespace MizanFortify.InferenceLevels

/-! ## 1. Difficulty band (`levels.rs::difficulty_band`) -/

def bandOfCells (cells : Nat) : Nat :=
  if cells ≤ 9 then 0
  else if cells ≤ 16 then 1
  else if cells ≤ 25 then 2
  else if cells ≤ 36 then 3
  else if cells ≤ 49 then 4
  else 5

/-- Patched band: a zero dimension is corrupt and fails closed
    to band 5, never the easiest band 0. -/
def band (w h : Nat) : Nat :=
  if w = 0 then 5 else if h = 0 then 5 else bandOfCells (w * h)

theorem bandOfCells_le_five (c : Nat) : bandOfCells c ≤ 5 := by
  unfold bandOfCells
  by_cases h1 : c ≤ 9 <;> by_cases h2 : c ≤ 16 <;> by_cases h3 : c ≤ 25 <;>
    by_cases h4 : c ≤ 36 <;> by_cases h5 : c ≤ 49 <;>
    simp [h1, h2, h3, h4, h5]

theorem band_le_five (w h : Nat) : band w h ≤ 5 := by
  unfold band; split
  · omega
  · split
    · omega
    · exact bandOfCells_le_five _

theorem band_zero_left (h : Nat) : band 0 h = 5 := rfl
theorem band_zero_right (w : Nat) : band w 0 = 5 := by
  unfold band; split
  · rfl
  · rfl

theorem band_eq_zero_iff (w h : Nat) :
    band w h = 0 ↔ w ≠ 0 ∧ h ≠ 0 ∧ w * h ≤ 9 := by
  unfold band bandOfCells
  by_cases hw : w = 0 <;> by_cases hh : h = 0 <;>
    by_cases h1 : w * h ≤ 9 <;> by_cases h2 : w * h ≤ 16 <;>
    by_cases h3 : w * h ≤ 25 <;> by_cases h4 : w * h ≤ 36 <;>
    by_cases h5 : w * h ≤ 49 <;>
    simp [hw, hh, h1, h2, h3, h4, h5] <;> omega

theorem bandOfCells_mono {a b : Nat} (hab : a ≤ b) :
    bandOfCells a ≤ bandOfCells b := by
  have ge1 : ∀ c, 9 < c → 1 ≤ bandOfCells c := by
    intro c hc; unfold bandOfCells
    by_cases h1 : c ≤ 9 <;> by_cases h2 : c ≤ 16 <;> by_cases h3 : c ≤ 25 <;>
      by_cases h4 : c ≤ 36 <;> by_cases h5 : c ≤ 49 <;>
      simp [h1, h2, h3, h4, h5] <;> omega
  have ge2 : ∀ c, 16 < c → 2 ≤ bandOfCells c := by
    intro c hc; unfold bandOfCells
    by_cases h1 : c ≤ 9 <;> by_cases h2 : c ≤ 16 <;> by_cases h3 : c ≤ 25 <;>
      by_cases h4 : c ≤ 36 <;> by_cases h5 : c ≤ 49 <;>
      simp [h1, h2, h3, h4, h5] <;> omega
  have ge3 : ∀ c, 25 < c → 3 ≤ bandOfCells c := by
    intro c hc; unfold bandOfCells
    by_cases h1 : c ≤ 9 <;> by_cases h2 : c ≤ 16 <;> by_cases h3 : c ≤ 25 <;>
      by_cases h4 : c ≤ 36 <;> by_cases h5 : c ≤ 49 <;>
      simp [h1, h2, h3, h4, h5] <;> omega
  have ge4 : ∀ c, 36 < c → 4 ≤ bandOfCells c := by
    intro c hc; unfold bandOfCells
    by_cases h1 : c ≤ 9 <;> by_cases h2 : c ≤ 16 <;> by_cases h3 : c ≤ 25 <;>
      by_cases h4 : c ≤ 36 <;> by_cases h5 : c ≤ 49 <;>
      simp [h1, h2, h3, h4, h5] <;> omega
  have eq5 : ∀ c, 49 < c → bandOfCells c = 5 := by
    intro c hc; unfold bandOfCells
    by_cases h1 : c ≤ 9 <;> by_cases h2 : c ≤ 16 <;> by_cases h3 : c ≤ 25 <;>
      by_cases h4 : c ≤ 36 <;> by_cases h5 : c ≤ 49 <;>
      simp [h1, h2, h3, h4, h5] <;> omega
  unfold bandOfCells
  by_cases h1 : a ≤ 9
  · rw [if_pos h1]; exact Nat.zero_le _
  · by_cases h2 : a ≤ 16
    · rw [if_neg h1, if_pos h2]; exact ge1 b (by omega)
    · by_cases h3 : a ≤ 25
      · rw [if_neg h1, if_neg h2, if_pos h3]; exact ge2 b (by omega)
      · by_cases h4 : a ≤ 36
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          exact ge3 b (by omega)
        · by_cases h5 : a ≤ 49
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            exact ge4 b (by omega)
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            have hb := eq5 b (by omega)
            unfold bandOfCells at hb
            omega

/-- Monotone in width for positive dims. (Zero is the
    fail-closed exception, refuted below.) -/
theorem band_mono_width {w₁ w₂ h : Nat} (hw : 0 < w₁) (hh : 0 < h)
    (hle : w₁ ≤ w₂) : band w₁ h ≤ band w₂ h := by
  unfold band
  rw [if_neg (by omega : ¬ w₁ = 0), if_neg (by omega : ¬ h = 0),
    if_neg (by omega : ¬ w₂ = 0), if_neg (by omega : ¬ h = 0)]
  exact bandOfCells_mono (Nat.mul_le_mul_right h hle)

/-- Ladder specs land in their own bands: 3×3..8×8 ↦ 0..5. -/
theorem band_specs :
    [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8)].map
      (fun p => band p.1 p.2) = [0, 1, 2, 3, 4, 5] := by decide

theorem band_thresholds :
    band 3 3 = 0 ∧ band 3 4 = 1 ∧ band 4 4 = 1 ∧ band 5 5 = 2 ∧
    band 6 6 = 3 ∧ band 7 7 = 4 ∧ band 8 8 = 5 ∧
    band 1 49 = 4 ∧ band 1 50 = 5 ∧ band 50 50 = 5 := by decide

/-- REFUTATION: band is not monotone once zero dims fail
    closed — band 0 3 = 5 > band 3 3 = 0. Monotonicity claims
    must carry positivity. -/
theorem refute_band_mono_unconditional :
    ¬ ∀ w₁ w₂ h : Nat, w₁ ≤ w₂ → band w₁ h ≤ band w₂ h := by
  intro h
  have hle := h 0 3 3 (by omega)
  have e1 : band 0 3 = 5 := rfl
  have e2 : band 3 3 = 0 := by decide
  omega

/-- REFUTATION: band sees cell count only, not shape.
    1×49 and 7×7 are the same band; band 0 does not imply
    both dims ≤ 3 (1×9). Difficulty-by-band is a size ruler,
    not a shape/coupling ruler. -/
theorem refute_band_sees_shape :
    band 1 49 = band 7 7 ∧ band 1 9 = 0 ∧ ¬ (1 ≤ 3 ∧ 9 ≤ 3) := by decide

/-! ## 2. Level aggregation (`levels.rs::level_from_bands`)

Pairs are (band, verdict-percent). Valid = band ≤ 5 and
percent ≤ 100; solved = percent = 100 exactly. -/

abbrev Pair := Nat × Nat

def validPair (p : Pair) : Bool := p.1 ≤ 5 && p.2 ≤ 100
def solvedPair (p : Pair) : Bool := validPair p && p.2 == 100

def attempted (ps : List Pair) : Nat :=
  (ps.filter validPair).length

def solves (ps : List Pair) : Nat :=
  (ps.filter solvedPair).length

def levelOf : List Pair → Option Nat
  | [] => none
  | p :: ps =>
    match levelOf ps with
    | none => if solvedPair p then some p.1 else none
    | some m => if solvedPair p then some (max p.1 m) else some m

theorem filter_length_le {α : Type} (q : α → Bool) (ps : List α) :
    (ps.filter q).length ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons]
    split <;> simp_all <;> omega

theorem solves_le_attempted (ps : List Pair) :
    solves ps ≤ attempted ps := by
  unfold solves attempted
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons]
    by_cases hs : solvedPair p = true
    · have hv : validPair p = true := by
        unfold solvedPair at hs; simp_all
      rw [if_pos hs, if_pos hv]; simp; omega
    · rw [if_neg (by simpa using hs)]
      split <;> simp_all <;> omega

theorem levelOf_none_iff (ps : List Pair) :
    levelOf ps = none ↔ ∀ p ∈ ps, solvedPair p = false := by
  induction ps with
  | nil => simp [levelOf]
  | cons p ps ih =>
    constructor
    · intro h q hq
      cases hps : levelOf ps with
      | none =>
        simp only [levelOf, hps] at h
        by_cases hs : solvedPair p = true
        · rw [if_pos hs] at h; simp at h
        · cases hq with
          | head => simpa using hs
          | tail _ hq => exact (ih.mp hps) q hq
      | some m =>
        simp only [levelOf, hps] at h
        by_cases hs : solvedPair p = true
        · rw [if_pos hs] at h; simp at h
        · rw [if_neg (by simpa using hs)] at h; simp at h
    · intro h
      have hp : solvedPair p = false := h p (by simp)
      have hps : levelOf ps = none :=
        ih.mpr (fun q hq => h q (List.mem_cons_of_mem p hq))
      simp only [levelOf, hps, if_neg (by simp [hp] : ¬ solvedPair p = true)]

theorem levelOf_le_five {ps : List Pair} {m : Nat}
    (h : levelOf ps = some m) : m ≤ 5 := by
  induction ps generalizing m with
  | nil => simp [levelOf] at h
  | cons p ps ih =>
    cases hps : levelOf ps with
    | none =>
      simp only [levelOf, hps] at h
      by_cases hs : solvedPair p = true
      · rw [if_pos hs] at h
        simp at h
        unfold solvedPair validPair at hs
        simp_all
      · rw [if_neg (by simpa using hs)] at h; simp at h
    | some k =>
      have hk : k ≤ 5 := ih hps
      simp only [levelOf, hps] at h
      by_cases hs : solvedPair p = true
      · rw [if_pos hs] at h
        simp at h
        unfold solvedPair validPair at hs
        simp_all
        omega
      · rw [if_neg (by simpa using hs)] at h
        simp at h
        omega

theorem levelOf_mem {ps : List Pair} {m : Nat}
    (h : levelOf ps = some m) :
    ∃ p ∈ ps, solvedPair p = true ∧ p.1 = m := by
  induction ps generalizing m with
  | nil => simp [levelOf] at h
  | cons p ps ih =>
    cases hps : levelOf ps with
    | none =>
      simp only [levelOf, hps] at h
      by_cases hs : solvedPair p = true
      · rw [if_pos hs] at h
        simp at h
        exact ⟨p, by simp, hs, h⟩
      · rw [if_neg (by simpa using hs)] at h; simp at h
    | some k =>
      obtain ⟨q, hq, hqs, hqk⟩ := ih hps
      simp only [levelOf, hps] at h
      by_cases hs : solvedPair p = true
      · rw [if_pos hs] at h
        simp at h
        rcases Nat.le_total p.1 k with hle | hle
        · rw [Nat.max_eq_right hle] at h
          exact ⟨q, List.mem_cons_of_mem p hq, hqs, by omega⟩
        · rw [Nat.max_eq_left hle] at h
          exact ⟨p, by simp, hs, h⟩
      · rw [if_neg (by simpa using hs)] at h
        simp at h
        exact ⟨q, List.mem_cons_of_mem p hq, hqs, by omega⟩

theorem levelOf_ge {ps : List Pair} {p : Pair}
    (hp : p ∈ ps) (hs : solvedPair p = true) :
    ∃ m, levelOf ps = some m ∧ p.1 ≤ m := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    cases hps : levelOf ps with
    | none =>
      cases hp with
      | head =>
        refine ⟨p.1, ?_, by omega⟩
        simp only [levelOf, hps, if_pos hs]
      | tail _ hp =>
        obtain ⟨m, hm, _⟩ := ih hp
        rw [hps] at hm; simp at hm
    | some k =>
      cases hp with
      | head =>
        refine ⟨max p.1 k, ?_, Nat.le_max_left _ _⟩
        simp only [levelOf, hps, if_pos hs]
      | tail _ hp =>
        obtain ⟨m, hm, hle⟩ := ih hp
        rw [hps] at hm; simp at hm
        by_cases hq : solvedPair q = true
        · refine ⟨max q.1 k, ?_, ?_⟩
          · simp only [levelOf, hps, if_pos hq]
          · omega
        · refine ⟨k, ?_, by omega⟩
          simp only [levelOf, hps]
          rw [if_neg hq]

/-- Corrupt evidence is skipped entirely: out-of-ladder band
    or out-of-range verdict (Rust NaN/inf/>1/<0) changes
    neither level nor attempted. -/
theorem levelOf_corrupt_band (ps : List Pair) (v : Nat) :
    levelOf ((999, v) :: ps) = levelOf ps := by
  have hs : solvedPair (999, v) = false := by
    unfold solvedPair validPair; simp
  cases hps : levelOf ps with
  | none => simp only [levelOf, hps, if_neg (by simp [hs] : ¬ solvedPair (999, v) = true)]
  | some m => simp only [levelOf, hps, if_neg (by simp [hs] : ¬ solvedPair (999, v) = true)]

theorem levelOf_corrupt_verdict (ps : List Pair) (b : Nat) :
    levelOf ((b, 101) :: ps) = levelOf ps := by
  have hs : solvedPair (b, 101) = false := by
    unfold solvedPair validPair; simp
  cases hps : levelOf ps with
  | none => simp only [levelOf, hps, if_neg (by simp [hs] : ¬ solvedPair (b, 101) = true)]
  | some m => simp only [levelOf, hps, if_neg (by simp [hs] : ¬ solvedPair (b, 101) = true)]

theorem attempted_corrupt (ps : List Pair) :
    attempted ((999, 100) :: (2, 101) :: ps) = attempted ps := by
  unfold attempted validPair; simp

/-- REFUTATION: level does not imply lower bands were solved
    (non-monotone solve pattern still reports the top band). -/
theorem refute_level_implies_lower :
    levelOf [(1, 0), (3, 100)] = some 3 ∧
    ¬ (∃ p ∈ ([(1, 0), (3, 100)] : List Pair), p = (1, 100)) := by
  decide

/-- REFUTATION: level alone hides effort — same level,
    different attempted/solves. Level must ship with bands. -/
theorem refute_level_hides_attempted :
    levelOf [(3, 100)] = levelOf [(0, 0), (1, 0), (3, 100)] ∧
    attempted [(3, 100)] ≠ attempted [(0, 0), (1, 0), (3, 100)] := by
  decide

/-! ## 3. Label normalisation, token model
    (`inference.rs::normalise_label`)

Tokens: 0 = full-stop token, 1/2/3 = a/an/the, other = content.
Rust collapses whitespace/case first; this models the
article/dot fixed-point loop on tokens. -/

def isArticle (t : Nat) : Bool := t == 1 || t == 2 || t == 3

def dropArticles : List Nat → List Nat
  | [] => []
  | t :: ts => if isArticle t then dropArticles ts else t :: ts

def dropDotsHead : List Nat → List Nat
  | [] => []
  | t :: ts => if t == 0 then dropDotsHead ts else t :: ts

def dropTrailDots (ts : List Nat) : List Nat :=
  (dropDotsHead ts.reverse).reverse

def normaliseTokens (ts : List Nat) : List Nat :=
  dropTrailDots (dropArticles ts)

theorem dropArticles_fixed {ts : List Nat}
    (h : ts = [] ∨ ∃ t rest, ts = t :: rest ∧ isArticle t = false) :
    dropArticles ts = ts := by
  rcases h with rfl | ⟨t, rest, rfl, ht⟩
  · rfl
  · unfold dropArticles; rw [if_neg (by simp [ht])]

theorem dropArticles_head (ts : List Nat) :
    dropArticles ts = [] ∨
    ∃ t rest, dropArticles ts = t :: rest ∧ isArticle t = false := by
  induction ts with
  | nil => exact Or.inl rfl
  | cons t ts ih =>
    unfold dropArticles
    by_cases ht : isArticle t = true
    · rw [if_pos ht]; exact ih
    · rw [if_neg (by simpa using ht)]
      exact Or.inr ⟨t, ts, rfl, by simpa using ht⟩

theorem dropDotsHead_idempotent (ts : List Nat) :
    dropDotsHead (dropDotsHead ts) = dropDotsHead ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases ht : (t == 0) = true
    · have e : dropDotsHead (t :: ts) = dropDotsHead ts := by
        simp only [dropDotsHead]; rw [if_pos ht]
      rw [e]; exact ih
    · have e : dropDotsHead (t :: ts) = t :: ts := by
        simp only [dropDotsHead]; rw [if_neg ht]
      rw [e, e]

theorem dropTrailDots_idempotent (ts : List Nat) :
    dropTrailDots (dropTrailDots ts) = dropTrailDots ts := by
  unfold dropTrailDots
  rw [List.reverse_reverse, dropDotsHead_idempotent]

/-- Dropping trailing dots only removes a dot suffix. -/
theorem dropTrailDots_suffix (ts : List Nat) :
    ∃ k, ts = dropTrailDots ts ++ List.replicate k 0 := by
  have aux : ∀ rs : List Nat,
      ∃ k, rs = List.replicate k 0 ++ dropDotsHead rs := by
    intro rs
    induction rs with
    | nil => exact ⟨0, rfl⟩
    | cons t ts ih =>
      by_cases ht : (t == 0) = true
      · obtain ⟨k, hk⟩ := ih
        refine ⟨k + 1, ?_⟩
        have ht0 : t = 0 := by simpa using ht
        have e : dropDotsHead (t :: ts) = dropDotsHead ts := by
          simp only [dropDotsHead]; rw [if_pos ht]
        rw [e]
        simp only [List.replicate_succ, List.cons_append]
        rw [← hk, ht0]
      · refine ⟨0, ?_⟩
        have e : dropDotsHead (t :: ts) = t :: ts := by
          simp only [dropDotsHead]; rw [if_neg ht]
        rw [e]
        simp only [List.replicate_zero, List.nil_append]
  obtain ⟨k, hk⟩ := aux ts.reverse
  refine ⟨k, ?_⟩
  have hts : ts = (List.replicate k 0 ++ dropDotsHead ts.reverse).reverse := by
    rw [← hk]
    exact (List.reverse_reverse ts).symm
  conv => lhs; rw [hts]
  simp only [dropTrailDots, List.reverse_append, List.reverse_replicate]

/-- Normalisation is idempotent (the orig single pass was
    not: "cross ." ↦ "cross " ↦ "cross"). -/
theorem normaliseTokens_idempotent (ts : List Nat) :
    normaliseTokens (normaliseTokens ts) = normaliseTokens ts := by
  unfold normaliseTokens
  have hhead := dropArticles_head ts
  have hfix : dropArticles (dropTrailDots (dropArticles ts))
      = dropTrailDots (dropArticles ts) := by
    apply dropArticles_fixed
    obtain ⟨k, hk⟩ := dropTrailDots_suffix (dropArticles ts)
    cases hdt : dropTrailDots (dropArticles ts) with
    | nil => exact Or.inl rfl
    | cons t rest =>
      refine Or.inr ⟨t, rest, rfl, ?_⟩
      rcases hhead with hempty | ⟨t₀, rest₀, hda, ht₀⟩
      · rw [hempty] at hdt
        simp [dropTrailDots, dropDotsHead] at hdt
      · rw [hda] at hk hdt
        rw [hdt] at hk
        simp at hk
        rw [← hk.1]; exact ht₀
  rw [hfix, dropTrailDots_idempotent]

theorem normaliseTokens_examples :
    normaliseTokens [3, 10, 0] = [10] ∧      -- "the cross ."
    normaliseTokens [3, 3, 10] = [10] ∧      -- "the the cross"
    normaliseTokens [1, 3, 0] = [] ∧         -- "a the ."
    normaliseTokens [10, 0, 0] = [10] := by decide

/-- REFUTATION: normalisation is not injective and does not
    touch internal articles or leading dots — the accepted
    equivalence class is exactly article/dot-edge variants,
    nothing wider. -/
theorem refute_normalise_injective :
    normaliseTokens [3, 10] = normaliseTokens [10] ∧
    normaliseTokens [10, 3] = [10, 3] ∧
    normaliseTokens [0, 10] = [0, 10] := by decide

/-! ## 4. Deduplicated-ideal verification
    (`inference.rs::verify_general_rule_answer`)

Identities as Nat codes; verification by counts against the
deduplicated ideal. Rust compares sorted multisets, which is
the same relation; that equivalence is correspondence-side. -/

def countIn (x : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => (if t == x then 1 else 0) + countIn x ts

def dedupGo (seen : List Nat) : List Nat → List Nat
  | [] => []
  | t :: ts =>
    if t ∈ seen then dedupGo seen ts else t :: dedupGo (t :: seen) ts

def dedup (l : List Nat) : List Nat := dedupGo [] l

def verifyGeneral (model ideal : List Nat) : Prop :=
  ∀ x, countIn x model = countIn x (dedup ideal)

theorem dedup_dup (x : Nat) : dedup [x, x] = [x] := by
  simp [dedup, dedupGo]

/-- Stating a duplicated ideal rule once verifies. -/
theorem verify_dup_ideal_once (x : Nat) :
    verifyGeneral [x] [x, x] := by
  intro y; rw [dedup_dup]

/-- Duplicating a model line against a single ideal fails. -/
theorem refute_verify_dup_model (x : Nat) :
    ¬ verifyGeneral [x, x] [x] := by
  intro h
  have hc := h x
  have hcount : countIn x (dedup [x]) = 1 := by
    simp [dedup, dedupGo, countIn]
  simp [countIn] at hc
  omega

theorem verify_refl_dedup (ideal : List Nat) :
    verifyGeneral (dedup ideal) ideal := fun _ => rfl

theorem countIn_perm {model model' : List Nat}
    (hperm : model.Perm model') (x : Nat) :
    countIn x model = countIn x model' := by
  induction hperm with
  | nil => rfl
  | cons t _ ih => simp only [countIn, ih]
  | swap a b l =>
    simp only [countIn]
    omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem verify_perm_model {model model' ideal : List Nat}
    (hperm : model.Perm model') :
    verifyGeneral model ideal ↔ verifyGeneral model' ideal := by
  constructor <;> intro h x
  · rw [← h x, countIn_perm hperm x]
  · rw [← h x, countIn_perm hperm x]

/-- REFUTATION: order-free is not content-free — a missing
    rule and an extra rule both fail. -/
theorem refute_verify_missing_extra :
    ¬ verifyGeneral [10] [10, 20] ∧ ¬ verifyGeneral [10, 30] [10] := by
  constructor <;> intro h
  · have hc := h 20
    have hcount : countIn 20 (dedup [10, 20]) = 1 := by decide
    simp [countIn] at hc
    omega
  · have hc := h 30
    have hcount : countIn 30 (dedup [10]) = 0 := by decide
    simp [countIn] at hc
    omega

/-! ## 5. Prompt stripping + hint choice
    (`inference.rs` general_rule / rule_format_hint)

Lines modelled as Nat codes: 1 = TASK/SEED line, 2 = RULE
line, other = evidence. Stripping removes 1/2 lines. -/

def stripLines (ls : List Nat) : List Nat :=
  ls.filter (fun l => !(l == 1 || l == 2))

theorem stripLines_no_rule (ls : List Nat) :
    ∀ l ∈ stripLines ls, l ≠ 1 ∧ l ≠ 2 := by
  intro l hl
  unfold stripLines at hl
  simp at hl
  omega

theorem stripLines_idempotent (ls : List Nat) :
    stripLines (stripLines ls) = stripLines ls := by
  simp [stripLines, List.filter_filter]

theorem stripLines_keeps_evidence {ls : List Nat} {l : Nat}
    (hl : l ∈ ls) (h1 : l ≠ 1) (h2 : l ≠ 2) :
    l ∈ stripLines ls := by
  unfold stripLines
  simp [hl, h1, h2]

/-- Hint choice: first variant not in the ideal list, else
    the placeholder (last variant, code 0 here). -/
def chooseExample (ideals : List Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => if v ∈ ideals then chooseExample ideals vs else v

theorem chooseExample_not_ideal {ideals variants : List Nat}
    (h : chooseExample ideals variants ≠ 0) :
    chooseExample ideals variants ∉ ideals := by
  induction variants with
  | nil => simp [chooseExample] at h
  | cons v vs ih =>
    unfold chooseExample
    by_cases hv : v ∈ ideals
    · rw [if_pos hv]
      exact ih (by
        intro hc
        apply h
        unfold chooseExample; rw [if_pos hv]; exact hc)
    · rw [if_neg hv]; exact hv

/-- REFUTATION: a fixed example list can be exhausted by the
    ideal set (all three symmetry axes) — the placeholder
    fallback is load-bearing, not decoration. -/
theorem refute_fixed_example_always_safe :
    chooseExample [10, 20, 30] [10, 20, 30] = 0 := by decide

end MizanFortify.InferenceLevels

-- Axiom audit: every theorem above.
#print axioms MizanFortify.InferenceLevels.bandOfCells_le_five
#print axioms MizanFortify.InferenceLevels.band_le_five
#print axioms MizanFortify.InferenceLevels.band_zero_left
#print axioms MizanFortify.InferenceLevels.band_zero_right
#print axioms MizanFortify.InferenceLevels.band_eq_zero_iff
#print axioms MizanFortify.InferenceLevels.bandOfCells_mono
#print axioms MizanFortify.InferenceLevels.band_mono_width
#print axioms MizanFortify.InferenceLevels.band_specs
#print axioms MizanFortify.InferenceLevels.band_thresholds
#print axioms MizanFortify.InferenceLevels.refute_band_mono_unconditional
#print axioms MizanFortify.InferenceLevels.refute_band_sees_shape
#print axioms MizanFortify.InferenceLevels.filter_length_le
#print axioms MizanFortify.InferenceLevels.solves_le_attempted
#print axioms MizanFortify.InferenceLevels.levelOf_none_iff
#print axioms MizanFortify.InferenceLevels.levelOf_le_five
#print axioms MizanFortify.InferenceLevels.levelOf_mem
#print axioms MizanFortify.InferenceLevels.levelOf_ge
#print axioms MizanFortify.InferenceLevels.levelOf_corrupt_band
#print axioms MizanFortify.InferenceLevels.levelOf_corrupt_verdict
#print axioms MizanFortify.InferenceLevels.attempted_corrupt
#print axioms MizanFortify.InferenceLevels.refute_level_implies_lower
#print axioms MizanFortify.InferenceLevels.refute_level_hides_attempted
#print axioms MizanFortify.InferenceLevels.dropArticles_fixed
#print axioms MizanFortify.InferenceLevels.dropArticles_head
#print axioms MizanFortify.InferenceLevels.dropDotsHead_idempotent
#print axioms MizanFortify.InferenceLevels.dropTrailDots_idempotent
#print axioms MizanFortify.InferenceLevels.dropTrailDots_suffix
#print axioms MizanFortify.InferenceLevels.normaliseTokens_idempotent
#print axioms MizanFortify.InferenceLevels.normaliseTokens_examples
#print axioms MizanFortify.InferenceLevels.refute_normalise_injective
#print axioms MizanFortify.InferenceLevels.dedup_dup
#print axioms MizanFortify.InferenceLevels.verify_dup_ideal_once
#print axioms MizanFortify.InferenceLevels.refute_verify_dup_model
#print axioms MizanFortify.InferenceLevels.verify_refl_dedup
#print axioms MizanFortify.InferenceLevels.countIn_perm
#print axioms MizanFortify.InferenceLevels.verify_perm_model
#print axioms MizanFortify.InferenceLevels.refute_verify_missing_extra
#print axioms MizanFortify.InferenceLevels.stripLines_no_rule
#print axioms MizanFortify.InferenceLevels.stripLines_idempotent
#print axioms MizanFortify.InferenceLevels.stripLines_keeps_evidence
#print axioms MizanFortify.InferenceLevels.chooseExample_not_ideal
#print axioms MizanFortify.InferenceLevels.refute_fixed_example_always_safe
