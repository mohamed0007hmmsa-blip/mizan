/-
  MeasurementAnalysis.lean — abstract properties of the
  reporting/analysis layer that sits on top of scored tasks
  (2026-12-18). Five groups, each with its boundary stated as
  a refutation theorem in the same file:

  * Wilson-style intervals contain the point estimate. The
    score set is modelled in scaled integer units (percent):
    `WilsonSet p z2 n q` says `n*(q-p)^2 ≤ z2 * q*(100-q)`,
    the defining inequality of a Wilson score interval with
    estimate `p`, squared critical value `z2` and sample size
    `n`. The estimate itself always satisfies it when
    `0 ≤ p ≤ 100` and `z2 ≥ 0` — at `q = p` the left side is
    zero and the right side is a product of nonnegatives.
    Boundary: outside `[0,100]`, or with a negative `z2`, the
    estimate need not be contained (witnesses), and containing
    the estimate says nothing about containing the truth —
    a degenerate interval contains its centre and nothing
    else. No coverage-probability claim is made or implied;
    that needs a sampling model this file does not assume.
  * Pareto-nondominated points under a correctness gate.
    Dominance is higher correctness at lower-or-equal cost
    with at least one strict. A dominator of a gated point
    passes the gate itself, so the frontier computed inside
    the gated set is the frontier in the full set — gating
    cannot manufacture nondominance. A nonempty finite set
    always has a nondominated point, and a gated one exists
    whenever any point passes the gate. Boundary:
    nondominated is neither maximal correctness nor minimal
    cost, and two nondominated points can be incomparable.
  * Difficulty bands partition the score line: every score
    lies in exactly one of easy/medium/hard/extreme
    (exhaustive and pairwise disjoint, hence exactly one), band
    ranks are monotone in the score, and per-band counts of
    any list sum to the list length. Boundary: same band does
    not mean same score, and adjacent scores can fall in
    different bands.
  * Paired invariance delta (the cross-lingual pairs of
    `rust/crates/engine-extensions/src/crosslingual.rs`):
    delta zero iff the two verdicts are equal, triple spread
    zero iff all three verdicts are equal, and total delta
    over a list of pairs zero iff every pair agrees.
    Boundary: delta zero does not mean the answers agreed —
    both variants can fail with different wrong answers.
  * Dose area: the area under a dose-response curve (sum of
    per-dose scores) is monotone in the number of doses and
    in the curve pointwise, is bounded by `n*lo` and `n*hi`
    when every dose score lies in `[lo,hi]`, and for a
    monotone dose response by the endpoint values. Strict
    improvement at one dose with no regression anywhere
    strictly increases the area. Boundary: equal area does
    not mean equal shape, and area monotonicity in `n` holds
    for every curve, monotone or not, so it certifies nothing
    about the dose response itself.

  Correspondence with any Rust reporting code is tested, not
  proven; this file proves the abstract invariants. No
  Mathlib; integer/natural models throughout so every proof
  is checkable with core tactics alone.
-/

namespace MeasurementAnalysis

/-! ## Wilson-style intervals contain the estimate -/

/-- A closed integer interval (scaled units, e.g. percent). -/
structure Interval where
  lo : Int
  hi : Int
deriving DecidableEq, Repr

/-- Membership in a closed interval. -/
def Interval.Mem (I : Interval) (x : Int) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Interval centred at `c` with radius `r`: `[c-r, c+r]`. -/
def centered (c r : Int) : Interval := ⟨c - r, c + r⟩

/-- A centred interval with nonnegative radius contains its
    centre. -/
theorem centered_mem_center (c r : Int) (hr : 0 ≤ r) :
    (centered c r).Mem c := by
  show c - r ≤ c ∧ c ≤ c + r
  omega

/-- A centred interval with nonnegative radius is nonempty
    in the endpoint order. -/
theorem centered_lo_le_hi (c r : Int) (hr : 0 ≤ r) :
    (centered c r).lo ≤ (centered c r).hi := by
  show c - r ≤ c + r
  omega

/-- Width of a centred interval is twice the radius. -/
theorem centered_width (c r : Int) :
    (centered c r).hi - (centered c r).lo = 2 * r := by
  show (c + r) - (c - r) = 2 * r
  omega

/-- Widening the radius only adds members. -/
theorem centered_mono_radius {c r₁ r₂ x : Int} (h : r₁ ≤ r₂)
    (hx : (centered c r₁).Mem x) : (centered c r₂).Mem x := by
  obtain ⟨hx1, hx2⟩ := hx
  have hx1' : c - r₁ ≤ x := hx1
  have hx2' : x ≤ c + r₁ := hx2
  show c - r₂ ≤ x ∧ x ≤ c + r₂
  omega

/-- An interval with `hi < lo` contains nothing. -/
theorem empty_interval_mem_none {I : Interval} (h : I.hi < I.lo)
    (x : Int) : ¬ I.Mem x := by
  intro ⟨h1, h2⟩
  omega

/-- Degenerate centred interval contains exactly its centre. -/
theorem centered_zero_mem_iff (c x : Int) :
    (centered c 0).Mem x ↔ x = c := by
  show c - 0 ≤ x ∧ x ≤ c + 0 ↔ x = c
  omega

/-- Wilson score set in scaled percent units: `q` is in the
    interval for estimate `p`, squared critical value `z2`
    and sample size `n` iff `n*(q-p)^2 ≤ z2 * q*(100-q)`. -/
def WilsonSet (p z2 n q : Int) : Prop :=
  n * ((q - p) * (q - p)) ≤ z2 * (q * (100 - q))

/-- The Wilson set always contains the point estimate itself,
    provided the estimate is a percent and `z2 ≥ 0`: at
    `q = p` the left side vanishes and the right side is a
    product of nonnegatives. No condition on `n` is needed. -/
theorem wilsonSet_contains_estimate (p z2 n : Int)
    (hp0 : 0 ≤ p) (hp100 : p ≤ 100) (hz : 0 ≤ z2) :
    WilsonSet p z2 n p := by
  unfold WilsonSet
  have hprod : 0 ≤ z2 * (p * (100 - p)) :=
    Int.mul_nonneg hz (Int.mul_nonneg hp0 (by omega))
  have hzero : n * ((p - p) * (p - p)) = 0 := by simp
  rw [hzero]
  exact hprod

/-- Boundary estimates 0 and 100 are contained too. -/
theorem wilsonSet_contains_boundary_estimate (p z2 n : Int)
    (hp : p = 0 ∨ p = 100) (hz : 0 ≤ z2) :
    WilsonSet p z2 n p := by
  cases hp with
  | inl h => subst h; exact wilsonSet_contains_estimate 0 z2 n (by omega) (by omega) hz
  | inr h => subst h; exact wilsonSet_contains_estimate 100 z2 n (by omega) (by omega) hz

/-- Refutation: an "estimate" outside `[0,100]` need not be
    contained — the percent hypothesis is load-bearing. -/
theorem wilsonSet_estimate_outside_range_refuted :
    ¬ WilsonSet 150 1 1 150 := by
  unfold WilsonSet
  decide

/-- Refutation: a negative squared critical value breaks
    containment even at `p = 50`. -/
theorem wilsonSet_negative_z2_refuted :
    ¬ WilsonSet 50 (-1) 1 50 := by
  unfold WilsonSet
  decide

/-- Refutation: containing the estimate does not imply
    containing the truth. A degenerate interval contains its
    centre and excludes a truth one unit away, so containment
    of the estimate is not a coverage statement. -/
theorem centered_mem_does_not_imply_truth_mem :
    ∃ c r t : Int, (centered c r).Mem c ∧ ¬ (centered c r).Mem t :=
  ⟨0, 0, 1,
    by show (0 : Int) - 0 ≤ 0 ∧ (0 : Int) ≤ 0 + 0; omega,
    by show ¬ ((0 : Int) - 0 ≤ 1 ∧ (1 : Int) ≤ 0 + 0); omega⟩

/-! ## Pareto-nondominated, correctness-gated points -/

/-- A measured operating point: correctness (higher better)
    and cost (lower better), e.g. strict verdicts against
    thinking budget. -/
structure Point where
  correctness : Nat
  cost : Nat
deriving DecidableEq, Repr

/-- `a` dominates `b`: at least as correct, at most as
    costly, and strictly better in one of the two. -/
def Dominates (a b : Point) : Prop :=
  b.correctness ≤ a.correctness ∧ a.cost ≤ b.cost ∧
    (b.correctness < a.correctness ∨ a.cost < b.cost)

/-- `p` is nondominated in `pts`: present, and no point of
    the set dominates it. -/
def Nondominated (pts : List Point) (p : Point) : Prop :=
  p ∈ pts ∧ ∀ q ∈ pts, ¬ Dominates q p

/-- `p` is gated-nondominated: it passes the correctness
    gate and is nondominated in the full set. -/
def GatedNondominated (gate : Nat) (pts : List Point)
    (p : Point) : Prop :=
  gate ≤ p.correctness ∧ Nondominated pts p

/-- Nothing dominates itself: the strict component forbids it. -/
theorem dominates_irrefl (p : Point) : ¬ Dominates p p := by
  unfold Dominates
  omega

/-- Dominance is transitive. -/
theorem dominates_trans {a b c : Point}
    (hab : Dominates a b) (hbc : Dominates b c) :
    Dominates a c := by
  unfold Dominates at hab hbc ⊢
  omega

/-- A nondominated point has no dominator in its set. -/
theorem nondominated_not_dominated {pts : List Point}
    {p : Point} (h : Nondominated pts p) :
    ∀ q ∈ pts, ¬ Dominates q p :=
  h.2

/-- A gated-nondominated point passes the gate. -/
theorem gated_correctness {gate : Nat} {pts : List Point}
    {p : Point} (h : GatedNondominated gate pts p) :
    gate ≤ p.correctness :=
  h.1

/-- A point below the gate is never gated-nondominated. -/
theorem gated_excludes_below_gate {gate : Nat}
    {pts : List Point} {p : Point} (h : p.correctness < gate) :
    ¬ GatedNondominated gate pts p := by
  unfold GatedNondominated
  omega

/-- Any dominator of a gated point passes the gate itself:
    dominance only raises correctness. -/
theorem dominator_of_gated_passes_gate {gate : Nat}
    {p q : Point} (hg : gate ≤ p.correctness)
    (h : Dominates q p) : gate ≤ q.correctness := by
  unfold Dominates at h
  omega

/-- The frontier computed inside the gated subset is sound
    for the full set: if no gated point dominates `p` and
    `p` passes the gate, no point at all dominates `p`,
    because a dominator would itself be gated. Gating
    cannot manufacture nondominance. -/
theorem gated_frontier_sound {gate : Nat} {pts : List Point}
    {p : Point} (hp : p ∈ pts) (hg : gate ≤ p.correctness)
    (hfront : ∀ q ∈ pts.filter (fun q => decide (gate ≤ q.correctness)),
      ¬ Dominates q p) :
    Nondominated pts p := by
  refine ⟨hp, fun q hq hdom => hfront q ?_ hdom⟩
  rw [List.mem_filter]
  exact ⟨hq, by simp [dominator_of_gated_passes_gate hg hdom]⟩

/-- Every nonempty finite set of points has a nondominated
    point. -/
theorem exists_nondominated :
    ∀ {pts : List Point}, pts ≠ [] → ∃ p, Nondominated pts p := by
  intro pts
  induction pts with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _
    by_cases hrest : rest = []
    · subst hrest
      refine ⟨a, by simp, ?_⟩
      intro q hq
      simp at hq
      subst hq
      exact dominates_irrefl q
    · obtain ⟨p, hp⟩ := ih hrest
      by_cases hap : Dominates a p
      · by_cases hdom_a : ∃ q ∈ rest, Dominates q a
        · obtain ⟨q, hq, hqa⟩ := hdom_a
          exact absurd (dominates_trans hqa hap) (hp.2 q hq)
        · refine ⟨a, by simp, ?_⟩
          intro q hq
          simp at hq
          cases hq with
          | inl h => subst h; exact dominates_irrefl q
          | inr h => exact fun hqa => hdom_a ⟨q, h, hqa⟩
      · refine ⟨p, by simp [hp.1], ?_⟩
        intro q hq
        simp at hq
        cases hq with
        | inl h => subst h; exact hap
        | inr h => exact hp.2 q h

/-- If any point passes the correctness gate, a
    gated-nondominated point exists. -/
theorem exists_gated_nondominated {gate : Nat}
    {pts : List Point} (h : ∃ p ∈ pts, gate ≤ p.correctness) :
    ∃ p, GatedNondominated gate pts p := by
  obtain ⟨p0, hp0, hg0⟩ := h
  have hne : pts.filter (fun q => decide (gate ≤ q.correctness)) ≠ [] := by
    intro hempty
    have hmem : p0 ∈ pts.filter (fun q => decide (gate ≤ q.correctness)) := by
      rw [List.mem_filter]
      exact ⟨hp0, by simp [hg0]⟩
    rw [hempty] at hmem
    simp at hmem
  obtain ⟨p, hp⟩ := exists_nondominated hne
  have hpmem : p ∈ pts := (List.mem_filter.mp hp.1).1
  have hpgate : gate ≤ p.correctness := by
    have hdec := (List.mem_filter.mp hp.1).2
    simpa using hdec
  exact ⟨p, hpgate, gated_frontier_sound hpmem hpgate hp.2⟩

/-- Refutation: nondominated does not mean most correct —
    the cheap point below is nondominated while another
    point is strictly more correct. -/
theorem nondominated_not_necessarily_max_correctness :
    ∃ (pts : List Point) (p q : Point),
      Nondominated pts p ∧ q ∈ pts ∧ p.correctness < q.correctness :=
  ⟨[⟨9, 1⟩, ⟨10, 10⟩], ⟨9, 1⟩, ⟨10, 10⟩,
    by unfold Nondominated Dominates; decide, by simp, by decide⟩

/-- Refutation: nondominated does not mean cheapest. -/
theorem nondominated_not_necessarily_min_cost :
    ∃ (pts : List Point) (p q : Point),
      Nondominated pts p ∧ q ∈ pts ∧ q.cost < p.cost :=
  ⟨[⟨9, 1⟩, ⟨10, 10⟩], ⟨10, 10⟩, ⟨9, 1⟩,
    by unfold Nondominated Dominates; decide, by simp, by decide⟩

/-- Refutation: two nondominated points need not be
    comparable — neither need dominate the other, so the
    frontier is not a ranking. -/
theorem nondominated_pair_incomparable :
    ∃ (pts : List Point) (p q : Point),
      Nondominated pts p ∧ Nondominated pts q ∧
        ¬ Dominates p q ∧ ¬ Dominates q p :=
  ⟨[⟨9, 1⟩, ⟨10, 10⟩], ⟨9, 1⟩, ⟨10, 10⟩,
    by unfold Nondominated Dominates; decide,
    by unfold Nondominated Dominates; decide,
    by unfold Dominates; decide, by unfold Dominates; decide⟩

/-! ## Difficulty bands partition the score line -/

/-- Difficulty bands over a 0–100 difficulty score. -/
inductive Band where
  | easy
  | medium
  | hard
  | extreme
deriving DecidableEq, BEq, Repr

/-- Band of a difficulty score: easy below 25, medium below
    50, hard below 75, extreme from 75 up. -/
def bandOf (s : Nat) : Band :=
  if s < 25 then .easy
  else if s < 50 then .medium
  else if s < 75 then .hard
  else .extreme

/-- Numeric rank of a band, for monotonicity statements. -/
def bandRank : Band → Nat
  | .easy => 0
  | .medium => 1
  | .hard => 2
  | .extreme => 3

/-- Score `s` lies in band `b`. -/
def InBand (b : Band) (s : Nat) : Prop := bandOf s = b

/-- Bands are exhaustive: every score is in some band. -/
theorem band_exhaustive (s : Nat) :
    InBand .easy s ∨ InBand .medium s ∨
      InBand .hard s ∨ InBand .extreme s := by
  unfold InBand bandOf
  by_cases h1 : s < 25 <;> by_cases h2 : s < 50 <;>
    by_cases h3 : s < 75 <;> simp [h1, h2, h3]

/-- Bands are pairwise disjoint: no score is in two
    different bands. -/
theorem band_disjoint {b₁ b₂ : Band} {s : Nat} (h : b₁ ≠ b₂) :
    ¬ (InBand b₁ s ∧ InBand b₂ s) := by
  unfold InBand
  intro ⟨h1, h2⟩
  exact h (h1.symm.trans h2)

/-- Every score lies in exactly one band. -/
theorem band_exactly_one (s : Nat) :
    ∃ b, InBand b s ∧ ∀ b', InBand b' s → b' = b :=
  ⟨bandOf s, rfl, fun _b hb => hb.symm⟩

/-- Easy is exactly scores below 25. -/
theorem band_easy_iff (s : Nat) : bandOf s = .easy ↔ s < 25 := by
  unfold bandOf
  by_cases h1 : s < 25 <;> by_cases h2 : s < 50 <;>
    by_cases h3 : s < 75 <;> simp [h1, h2, h3] <;> omega

/-- Medium is exactly scores in `[25, 50)`. -/
theorem band_medium_iff (s : Nat) :
    bandOf s = .medium ↔ 25 ≤ s ∧ s < 50 := by
  unfold bandOf
  by_cases h1 : s < 25 <;> by_cases h2 : s < 50 <;>
    by_cases h3 : s < 75 <;> simp [h1, h2, h3] <;> omega

/-- Hard is exactly scores in `[50, 75)`. -/
theorem band_hard_iff (s : Nat) :
    bandOf s = .hard ↔ 50 ≤ s ∧ s < 75 := by
  unfold bandOf
  by_cases h1 : s < 25 <;> by_cases h2 : s < 50 <;>
    by_cases h3 : s < 75 <;> simp [h1, h2, h3] <;> omega

/-- Extreme is exactly scores from 75 up. -/
theorem band_extreme_iff (s : Nat) :
    bandOf s = .extreme ↔ 75 ≤ s := by
  unfold bandOf
  by_cases h1 : s < 25 <;> by_cases h2 : s < 50 <;>
    by_cases h3 : s < 75 <;> simp [h1, h2, h3] <;> omega

/-- Band boundaries fall where stated. -/
theorem band_boundary_values :
    bandOf 24 = .easy ∧ bandOf 25 = .medium ∧
      bandOf 49 = .medium ∧ bandOf 50 = .hard ∧
      bandOf 74 = .hard ∧ bandOf 75 = .extreme := by
  decide

/-- Band rank is monotone in the score: a harder score is
    never in an easier band. -/
theorem bandRank_mono {s t : Nat} (h : s ≤ t) :
    bandRank (bandOf s) ≤ bandRank (bandOf t) := by
  by_cases h1 : s < 25 <;> by_cases h2 : s < 50 <;>
    by_cases h3 : s < 75 <;> by_cases h4 : t < 25 <;>
    by_cases h5 : t < 50 <;> by_cases h6 : t < 75 <;>
    simp [bandOf, bandRank, h1, h2, h3, h4, h5, h6] <;> omega

/-- Count of scores of a list lying in one band. -/
def countBand (b : Band) (l : List Nat) : Nat :=
  (l.filter (fun s => decide (bandOf s = b))).length

/-- Per-band counts partition any list: they sum to its
    length, so banding neither creates nor destroys tasks. -/
theorem band_counts_sum (l : List Nat) :
    countBand .easy l + countBand .medium l +
      countBand .hard l + countBand .extreme l = l.length := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    cases h : bandOf s <;> simp [countBand, h] at ih ⊢ <;> omega

/-- Refutation: same band does not mean same score — a band
    is a coarse bucket, not an equality. -/
theorem band_same_not_same_score :
    bandOf 0 = bandOf 24 ∧ (0 : Nat) ≠ 24 := by
  decide

/-- Refutation: adjacent scores can fall in different bands,
    so band difference does not measure score distance. -/
theorem band_adjacent_scores_can_differ :
    bandOf 24 ≠ bandOf 25 ∧ 25 = 24 + 1 := by
  decide

/-! ## Paired invariance delta -/

/-- Absolute difference of two verdicts: the paired
    invariance delta of one cross-lingual pair. -/
def delta (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- A verdict has delta zero against itself. -/
theorem delta_self (a : Nat) : delta a a = 0 := by
  unfold delta
  simp

/-- Delta is symmetric in the two variants. -/
theorem delta_symm (a b : Nat) : delta a b = delta b a := by
  unfold delta
  by_cases h : a ≤ b <;> by_cases h2 : b ≤ a <;>
    simp [h, h2] <;> omega

/-- Delta is zero iff the verdicts are equal: the exact
    content of "the pair was language-invariant". -/
theorem delta_eq_zero_iff (a b : Nat) :
    delta a b = 0 ↔ a = b := by
  unfold delta
  by_cases h : a ≤ b <;> simp [h] <;> omega

/-- Binary verdicts have delta at most one. -/
theorem delta_le_one_of_binary {a b : Nat}
    (ha : a ≤ 1) (hb : b ≤ 1) : delta a b ≤ 1 := by
  unfold delta
  by_cases h : a ≤ b <;> simp [h] <;> omega

/-- For binary verdicts, delta one is exactly a split pair:
    one variant passed, the other failed. -/
theorem delta_eq_one_iff_binary {a b : Nat}
    (ha : a ≤ 1) (hb : b ≤ 1) :
    delta a b = 1 ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  unfold delta
  by_cases h : a ≤ b <;> simp [h] <;> omega

/-- Spread of a verdict triple (Arabic, English, German):
    largest minus smallest. -/
def spread3 (a b c : Nat) : Nat :=
  max (max a b) c - min (min a b) c

/-- Triple spread is zero iff all three verdicts agree. -/
theorem spread3_eq_zero_iff (a b c : Nat) :
    spread3 a b c = 0 ↔ a = b ∧ b = c := by
  unfold spread3
  omega

/-- Binary verdict triples have spread at most one. -/
theorem spread3_le_one_of_binary {a b c : Nat}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    spread3 a b c ≤ 1 := by
  unfold spread3
  omega

/-- Total delta over a list of verdict pairs. -/
def totalDelta : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => delta a b + totalDelta rest

/-- Total delta is zero iff every pair in the list agrees:
    a battery-level invariance certificate with no hidden
    cancellation, since deltas are nonnegative. -/
theorem totalDelta_eq_zero_iff (l : List (Nat × Nat)) :
    totalDelta l = 0 ↔ ∀ p ∈ l, p.1 = p.2 := by
  induction l with
  | nil => simp [totalDelta]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [totalDelta]
    constructor
    · intro h q hq
      have hd : delta a b = 0 := by omega
      have ht : totalDelta rest = 0 := by omega
      simp at hq
      cases hq with
      | inl hq =>
        subst hq
        exact delta_eq_zero_iff a b |>.mp hd
      | inr hq => exact (ih.mp ht) q hq
    · intro h
      have hab : a = b := h (a, b) (by simp)
      have ht : totalDelta rest = 0 :=
        ih.mpr (fun q hq => h q (by simp [hq]))
      rw [(delta_eq_zero_iff a b).mpr hab, ht]

/-- Exact-match verdict against a shared ideal, as in the
    cross-lingual extension: 1 iff the answer is the ideal. -/
def verdictOf (ideal answer : String) : Nat :=
  if answer = ideal then 1 else 0

/-- The ideal itself always scores verdict 1. -/
theorem verdictOf_ideal (ideal : String) :
    verdictOf ideal ideal = 1 := by
  unfold verdictOf
  simp

/-- Any answer different from the ideal scores verdict 0. -/
theorem verdictOf_wrong {ideal answer : String}
    (h : answer ≠ ideal) : verdictOf ideal answer = 0 := by
  unfold verdictOf
  simp [h]

/-- Verdicts are binary. -/
theorem verdictOf_le_one (ideal answer : String) :
    verdictOf ideal answer ≤ 1 := by
  unfold verdictOf
  by_cases h : answer = ideal <;> simp [h]

/-- Same ideal and same answer text in two languages give
    delta zero. -/
theorem same_ideal_same_answer_delta_zero
    (ideal answer : String) :
    delta (verdictOf ideal answer) (verdictOf ideal answer) = 0 :=
  delta_self _

/-- Refutation: delta zero does not mean the answers agreed.
    Both variants can fail, with different wrong answers, at
    delta zero — delta compares verdicts, not answer texts. -/
theorem delta_zero_not_same_answer :
    ∃ ideal a b : String, a ≠ b ∧
      delta (verdictOf ideal a) (verdictOf ideal b) = 0 ∧
      verdictOf ideal a = 0 :=
  ⟨"42", "41", "43", by decide, by simp [verdictOf, delta],
    by simp [verdictOf]⟩

/-! ## Dose area: monotonicity and bounds -/

/-- Area under a dose-response curve `f` over the first `n`
    doses: the sum of per-dose scores. -/
def area (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => area f n + f n

/-- Area over zero doses is zero. -/
theorem area_zero (f : Nat → Nat) : area f 0 = 0 := rfl

/-- One more dose adds exactly that dose's score. -/
theorem area_succ (f : Nat → Nat) (n : Nat) :
    area f (n + 1) = area f n + f n := rfl

/-- Area never decreases when a dose is added. -/
theorem area_succ_le (f : Nat → Nat) (n : Nat) :
    area f n ≤ area f (n + 1) := by
  rw [area_succ]
  omega

/-- Area is monotone in the number of doses, for every
    curve whatsoever. -/
theorem area_mono_n (f : Nat → Nat) (m : Nat) :
    ∀ {n : Nat}, m ≤ n → area f m ≤ area f n := by
  intro n
  induction n with
  | zero =>
    intro h
    have hm : m = 0 := by omega
    subst hm
    exact Nat.le_refl _
  | succ n ih =>
    intro h
    by_cases hm : m ≤ n
    · exact Nat.le_trans (ih hm) (area_succ_le f n)
    · have hm : m = n + 1 := by omega
      subst hm
      exact Nat.le_refl _

/-- Area is monotone in the curve, pointwise everywhere. -/
theorem area_le_of_pointwise {f g : Nat → Nat}
    (h : ∀ i, f i ≤ g i) (n : Nat) : area f n ≤ area g n := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    rw [area_succ, area_succ]
    have hn := h n
    omega

/-- Area is monotone in the curve, pointwise on the doses
    actually summed. -/
theorem area_le_of_pointwise_below {f g : Nat → Nat} :
    ∀ {n : Nat}, (∀ i, i < n → f i ≤ g i) → area f n ≤ area g n := by
  intro n
  induction n with
  | zero => intro _; simp [area]
  | succ n ih =>
    intro h
    rw [area_succ, area_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

/-- Lower area bound: every dose at least `lo` gives area
    at least `n * lo`. -/
theorem area_lower_bound {f : Nat → Nat} {lo : Nat} :
    ∀ {n : Nat}, (∀ i, i < n → lo ≤ f i) → n * lo ≤ area f n := by
  intro n
  induction n with
  | zero => intro _; simp [area]
  | succ n ih =>
    intro h
    rw [area_succ, Nat.succ_mul]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

/-- Upper area bound: every dose at most `hi` gives area
    at most `n * hi`. -/
theorem area_upper_bound {f : Nat → Nat} {hi : Nat} :
    ∀ {n : Nat}, (∀ i, i < n → f i ≤ hi) → area f n ≤ n * hi := by
  intro n
  induction n with
  | zero => intro _; simp [area]
  | succ n ih =>
    intro h
    rw [area_succ, Nat.succ_mul]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

/-- Two-sided area bounds from per-dose bounds. -/
theorem area_bounds {f : Nat → Nat} {lo hi n : Nat}
    (hlo : ∀ i, i < n → lo ≤ f i)
    (hhi : ∀ i, i < n → f i ≤ hi) :
    n * lo ≤ area f n ∧ area f n ≤ n * hi :=
  ⟨area_lower_bound hlo, area_upper_bound hhi⟩

/-- A monotone dose response: more dose never scores less. -/
def MonotoneDose (f : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → f i ≤ f j

/-- For a monotone dose response, area over `k+1` doses is
    at least `(k+1)` times the first dose's score. -/
theorem monotone_area_lower_endpoint {f : Nat → Nat}
    (hf : MonotoneDose f) (k : Nat) :
    (k + 1) * f 0 ≤ area f (k + 1) :=
  area_lower_bound (fun i _ => hf 0 i (Nat.zero_le i))

/-- For a monotone dose response, area over `k+1` doses is
    at most `(k+1)` times the last dose's score. -/
theorem monotone_area_upper_endpoint {f : Nat → Nat}
    (hf : MonotoneDose f) (k : Nat) :
    area f (k + 1) ≤ (k + 1) * f k :=
  area_upper_bound (fun i hi => hf i k (by omega))

/-- A monotone dose response never drops at the next dose. -/
theorem monotone_marginal_le_next {f : Nat → Nat}
    (hf : MonotoneDose f) (n : Nat) : f n ≤ f (n + 1) :=
  hf n (n + 1) (by omega)

/-- Strict improvement at one summed dose, with no
    regression at any summed dose, strictly increases the
    area: area comparisons detect real improvements. -/
theorem area_strict_of_pointwise_strict_somewhere
    {f g : Nat → Nat} :
    ∀ {n : Nat}, (∀ i, i < n → f i ≤ g i) →
      (∃ i, i < n ∧ f i < g i) → area f n < area g n := by
  intro n
  induction n with
  | zero =>
    intro _ hstrict
    obtain ⟨i, hi, _⟩ := hstrict
    exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    intro hle hstrict
    rw [area_succ, area_succ]
    obtain ⟨i, hi, hlt⟩ := hstrict
    by_cases hin : i < n
    · have harea := ih (fun j hj => hle j (by omega)) ⟨i, hin, hlt⟩
      have hlast := hle n (by omega)
      omega
    · have hi_eq : i = n := by omega
      rw [hi_eq] at hlt
      have harea : area f n ≤ area g n :=
        area_le_of_pointwise_below (fun j hj => hle j (by omega))
      omega

/-- Refutation: equal area does not mean equal shape — a
    back-loaded curve and a flat curve share area 10 over
    two doses while differing at every dose. -/
theorem area_same_not_same_shape :
    ∃ f g : Nat → Nat, area f 2 = area g 2 ∧
      f 0 ≠ g 0 ∧ f 1 ≠ g 1 :=
  ⟨fun i => if i = 0 then 0 else 10, fun _ => 5,
    by decide, by decide, by decide⟩

/-- Refutation: area monotonicity in the number of doses
    certifies nothing about the dose response — it holds
    even for a strictly decreasing curve, because scores
    are nonnegative. -/
theorem area_mono_not_dose_mono :
    ∃ f : Nat → Nat,
      (∀ m n, m ≤ n → area f m ≤ area f n) ∧ ¬ MonotoneDose f := by
  refine ⟨fun i => 10 - i, ?_, ?_⟩
  · intro m n h
    exact area_mono_n _ m h
  · intro hf
    have h01 := hf 0 1 (by omega)
    have h01' : (10 : Nat) ≤ 9 := h01
    omega

end MeasurementAnalysis

#print axioms MeasurementAnalysis.centered_mem_center
#print axioms MeasurementAnalysis.centered_lo_le_hi
#print axioms MeasurementAnalysis.centered_width
#print axioms MeasurementAnalysis.centered_mono_radius
#print axioms MeasurementAnalysis.empty_interval_mem_none
#print axioms MeasurementAnalysis.centered_zero_mem_iff
#print axioms MeasurementAnalysis.wilsonSet_contains_estimate
#print axioms MeasurementAnalysis.wilsonSet_contains_boundary_estimate
#print axioms MeasurementAnalysis.wilsonSet_estimate_outside_range_refuted
#print axioms MeasurementAnalysis.wilsonSet_negative_z2_refuted
#print axioms MeasurementAnalysis.centered_mem_does_not_imply_truth_mem
#print axioms MeasurementAnalysis.dominates_irrefl
#print axioms MeasurementAnalysis.dominates_trans
#print axioms MeasurementAnalysis.nondominated_not_dominated
#print axioms MeasurementAnalysis.gated_correctness
#print axioms MeasurementAnalysis.gated_excludes_below_gate
#print axioms MeasurementAnalysis.dominator_of_gated_passes_gate
#print axioms MeasurementAnalysis.gated_frontier_sound
#print axioms MeasurementAnalysis.exists_nondominated
#print axioms MeasurementAnalysis.exists_gated_nondominated
#print axioms MeasurementAnalysis.nondominated_not_necessarily_max_correctness
#print axioms MeasurementAnalysis.nondominated_not_necessarily_min_cost
#print axioms MeasurementAnalysis.nondominated_pair_incomparable
#print axioms MeasurementAnalysis.band_exhaustive
#print axioms MeasurementAnalysis.band_disjoint
#print axioms MeasurementAnalysis.band_exactly_one
#print axioms MeasurementAnalysis.band_easy_iff
#print axioms MeasurementAnalysis.band_medium_iff
#print axioms MeasurementAnalysis.band_hard_iff
#print axioms MeasurementAnalysis.band_extreme_iff
#print axioms MeasurementAnalysis.band_boundary_values
#print axioms MeasurementAnalysis.bandRank_mono
#print axioms MeasurementAnalysis.band_counts_sum
#print axioms MeasurementAnalysis.band_same_not_same_score
#print axioms MeasurementAnalysis.band_adjacent_scores_can_differ
#print axioms MeasurementAnalysis.delta_self
#print axioms MeasurementAnalysis.delta_symm
#print axioms MeasurementAnalysis.delta_eq_zero_iff
#print axioms MeasurementAnalysis.delta_le_one_of_binary
#print axioms MeasurementAnalysis.delta_eq_one_iff_binary
#print axioms MeasurementAnalysis.spread3_eq_zero_iff
#print axioms MeasurementAnalysis.spread3_le_one_of_binary
#print axioms MeasurementAnalysis.totalDelta_eq_zero_iff
#print axioms MeasurementAnalysis.verdictOf_ideal
#print axioms MeasurementAnalysis.verdictOf_wrong
#print axioms MeasurementAnalysis.verdictOf_le_one
#print axioms MeasurementAnalysis.same_ideal_same_answer_delta_zero
#print axioms MeasurementAnalysis.delta_zero_not_same_answer
#print axioms MeasurementAnalysis.area_zero
#print axioms MeasurementAnalysis.area_succ
#print axioms MeasurementAnalysis.area_succ_le
#print axioms MeasurementAnalysis.area_mono_n
#print axioms MeasurementAnalysis.area_le_of_pointwise
#print axioms MeasurementAnalysis.area_le_of_pointwise_below
#print axioms MeasurementAnalysis.area_lower_bound
#print axioms MeasurementAnalysis.area_upper_bound
#print axioms MeasurementAnalysis.area_bounds
#print axioms MeasurementAnalysis.monotone_area_lower_endpoint
#print axioms MeasurementAnalysis.monotone_area_upper_endpoint
#print axioms MeasurementAnalysis.monotone_marginal_le_next
#print axioms MeasurementAnalysis.area_strict_of_pointwise_strict_somewhere
#print axioms MeasurementAnalysis.area_same_not_same_shape
#print axioms MeasurementAnalysis.area_mono_not_dose_mono
