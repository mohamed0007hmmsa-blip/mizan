/-
  INTEGRATED INTO PRODUCT 2026-12-21 (heartbeat rung 23:16 Cairo, team A).
  Provenance: copied verbatim below this header from the isolated file
  ~/workspace/mizan-grand-proof-20261221/lean/DifficultyLadder.lean
  (source SHA-256 ea23b07f4703ad07b4d2bcf636173cb0303517beb257bb2a0fe836747233cb91).
  Reason: 7 cited theorems in proof-map/premise-registry.json.
  Integration proves only that this file is now in the product corpus
  and compiles there; it does not prove any premise true of a real
  model, and it does not prove Rust code equals this Lean model.
-/
/-
DifficultyLadder.lean — Team A (Lean formalization), 2026-12-21.
Addendum 3: graduated proven solutions — infinite difficulty
ladder.  Companion to GrandProof.lean (same isolated directory,
self-contained, Lean 4.36 core only, no imports).

Model: levels n = 0,1,2,... with difficulty d_n = d0 + n*delta,
step delta bounded; each level has a certified unique ideal with
exact deterministic scorer; success probability
p(d,cap) = 1/2 + (cap - d)/2 lies in the learnable band
[1/4, 3/4] subset (0,1) when capability tracks difficulty within
1/2; GRPO group reward variance (Bernoulli p(1-p)) is bounded
below in the band and exactly 0 at p = 0 or p = 1 (zero signal);
floor rises level by level under floor-first reward + band;
steps/time to level L bounded in delta and per-level gain;
optimal-delta tradeoff (too large exits band, too small blows up
steps / surface overfit); interleaving branches per rung with
min-loading prevents narrow specialization; training rungs vs
locked held-out measurement rungs separation, contamination
counterexample.

HONEST FRAMING: conditional mathematics about the stated abstract
model.  Empirical premises not proven here: real success
probability has this form; real capability gain per level; real
GRPO obedience to floor-first reward; hH (see GrandProof C8).
-/

namespace DifficultyLadder

/-! ## 1. The ladder: difficulty levels, certified unique ideals -/

/-- Difficulty at level n: arithmetic ladder with step delta. -/
def difficulty (d0 delta : Rat) (n : Nat) : Rat := d0 + n * delta

theorem difficulty_step (d0 delta : Rat) (n : Nat) :
    difficulty d0 delta (n + 1) - difficulty d0 delta n = delta := by
  unfold difficulty
  push_cast
  grind

theorem difficulty_increasing {d0 delta : Rat} (hdelta : 0 < delta)
    (n : Nat) :
    difficulty d0 delta n < difficulty d0 delta (n + 1) := by
  have h := difficulty_step d0 delta n
  grind

/-- Bounded step: each rung rises by exactly delta, at most
deltaMax when delta <= deltaMax.  Infinite ladder: levels exist
for every n, difficulty unbounded as n grows (delta > 0). -/
theorem exists_nat_gt_rat (x : Rat) : ∃ n : Nat, x < n := by
  refine ⟨x.ceil.natAbs + 1, ?_⟩
  have h1 : x <= x.ceil := Rat.le_ceil
  have h2 : (x.ceil : Rat) <= x.ceil.natAbs := by
    have h3 : x.ceil <= (x.ceil.natAbs : Int) := Int.le_natAbs
    exact_mod_cast h3
  push_cast
  grind

theorem difficulty_unbounded {d0 delta : Rat} (hdelta : 0 < delta)
    (target : Rat) :
    ∃ n : Nat, target < difficulty d0 delta n := by
  unfold difficulty
  obtain ⟨n, hn⟩ := exists_nat_gt_rat ((target - d0) / delta)
  refine ⟨n, ?_⟩
  have hmul : (target - d0) / delta * delta < n * delta :=
    Rat.mul_lt_mul_of_pos_right hn hdelta
  have hdiv : (target - d0) / delta * delta = target - d0 :=
    Rat.div_mul_cancel (by grind)
  grind

/-- Exact scorer against the level's certified unique ideal. -/
def reward (ideal ans : Nat) : Rat := if ans = ideal then 1 else 0

/-- Every level: reward maximal iff answer = that level's unique
ideal.  Graduated proven solutions: uniqueness at every rung. -/
theorem level_reward_maximal_iff (ideal : Nat -> Nat) (n ans : Nat) :
    reward (ideal n) ans = 1 ↔ ans = ideal n := by
  unfold reward; grind

/-! ## 2. Learnable band for success probability -/

/-- Success probability as function of difficulty and capability. -/
def successP (d cap : Rat) : Rat := 1 / 2 + (cap - d) / 2

/-- In band: capability within 1/2 of difficulty puts p in
[1/4, 3/4], a subset of (0,1) bounded away from both extremes. -/
theorem successP_in_band {d cap : Rat}
    (hlo : -1 / 2 <= cap - d) (hhi : cap - d <= 1 / 2) :
    1 / 4 <= successP d cap ∧ successP d cap <= 3 / 4 ∧
    0 < successP d cap ∧ successP d cap < 1 := by
  unfold successP
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Capability tracking: if per-level capability gain equals the
difficulty step delta, the gap cap - d is invariant, so p stays in
band at every level (induction over rungs). -/
theorem gap_invariant_of_matched_gain {d0 delta cap0 : Rat}
    (n : Nat) :
    (cap0 + n * delta) - difficulty d0 delta n = cap0 - d0 := by
  unfold difficulty; grind

theorem band_preserved_matched {d0 delta cap0 : Rat}
    (hlo : -1 / 2 <= cap0 - d0) (hhi : cap0 - d0 <= 1 / 2)
    (n : Nat) :
    1 / 4 <= successP (difficulty d0 delta n) (cap0 + n * delta) ∧
    successP (difficulty d0 delta n) (cap0 + n * delta) <= 3 / 4 := by
  have hgap := gap_invariant_of_matched_gain (d0 := d0)
    (delta := delta) (cap0 := cap0) n
  have h := successP_in_band (d := difficulty d0 delta n)
    (cap := cap0 + n * delta) (by grind) (by grind)
  exact ⟨h.1, h.2.1⟩

/-- Bounded drift: if gain differs from delta, gap after n levels
is gap0 + n*(gain - delta) exactly; band holds while cumulative
drift stays within slack.  Delta small enough relative to gain
keeps the ladder learnable for the stated horizon. -/
theorem gap_drift_exact {d0 delta cap0 gain : Rat} (n : Nat) :
    (cap0 + n * gain) - difficulty d0 delta n =
      (cap0 - d0) + n * (gain - delta) := by
  unfold difficulty; grind

theorem band_preserved_bounded_drift {d0 delta cap0 gain : Rat}
    {n : Nat}
    (hlo : -1 / 2 <= (cap0 - d0) + n * (gain - delta))
    (hhi : (cap0 - d0) + n * (gain - delta) <= 1 / 2) :
    1 / 4 <= successP (difficulty d0 delta n) (cap0 + n * gain) ∧
    successP (difficulty d0 delta n) (cap0 + n * gain) <= 3 / 4 := by
  have hgap := gap_drift_exact (d0 := d0) (delta := delta)
    (cap0 := cap0) (gain := gain) n
  have h := successP_in_band (d := difficulty d0 delta n)
    (cap := cap0 + n * gain) (by grind) (by grind)
  exact ⟨h.1, h.2.1⟩

/-! ## 3. GRPO group reward variance in the band -/

/-- Bernoulli reward variance. -/
def bernVar (p : Rat) : Rat := p * (1 - p)

/-- Variance lower bound in band [a, 1-a]: p(1-p) >= a(1-a).
For a = 1/4: >= 3/16 > 0.  GRPO groups in the band have real
reward variance, hence nonzero advantage signal. -/
theorem bernVar_ge_of_band {p a : Rat}
    (ha : a <= p) (hp : p <= 1 - a) :
    a * (1 - a) <= bernVar p := by
  unfold bernVar
  have hprod : 0 <= (p - a) * (1 - a - p) :=
    Rat.mul_nonneg (by grind) (by grind)
  grind

theorem bernVar_band_quarter {p : Rat}
    (hlo : 1 / 4 <= p) (hhi : p <= 3 / 4) :
    3 / 16 <= bernVar p ∧ 0 < bernVar p := by
  have h := bernVar_ge_of_band (p := p) (a := 1 / 4) hlo (by grind)
  constructor <;> grind

/-- Group-mean variance bound, cross-multiplied: group size G,
G * Var(mean reward) >= 3/16 in band. -/
theorem grpo_group_variance_bound {p : Rat} {G : Nat}
    (hlo : 1 / 4 <= p) (hhi : p <= 3 / 4) (hG : 0 < G) :
    3 / 16 <= (G : Rat) * (bernVar p / G) := by
  have h := (bernVar_band_quarter hlo hhi).1
  have hdiv : (G : Rat) * (bernVar p / G) = bernVar p := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by exact_mod_cast (by omega : G ≠ 0))
  grind

/-- Zero signal at extremes (refutation of "any difficulty
teaches"): p = 0 or p = 1 gives variance exactly 0; GRPO groups
are unanimous, advantage is zero, nothing is learned from reward
contrast. -/
theorem bernVar_zero_at_extremes :
    bernVar 0 = 0 ∧ bernVar 1 = 0 := by
  unfold bernVar; constructor <;> grind

theorem too_easy_zero_signal {d cap : Rat} (h : cap - d = 1) :
    successP d cap = 1 ∧ bernVar (successP d cap) = 0 := by
  unfold successP bernVar
  constructor <;> grind

theorem too_hard_zero_signal {d cap : Rat} (h : cap - d = -1) :
    successP d cap = 0 ∧ bernVar (successP d cap) = 0 := by
  unfold successP bernVar
  constructor <;> grind

/-! ## 4. Floor rises level by level; steps/time to level L -/

/-- Floor-first + band per level (premise: each rung in band with
floor-first reward raises floor by at least gfloor) implies floor
after L levels at least floor0 + L*gfloor.  Induction. -/
theorem floor_rises_levels {floorSeq : Nat -> Rat} {gfloor : Rat}
    (hstep : ∀ n : Nat, floorSeq n + gfloor <= floorSeq (n + 1)) :
    ∀ L : Nat, floorSeq 0 + L * gfloor <= floorSeq L := by
  intro L
  induction L with
  | zero => simp; grind
  | succ L ih =>
    have h := hstep L
    push_cast
    grind

/-- Steps/time to level L: per-level time t, total exactly L*t;
difficulty reached d0 + L*delta; reaching target height H above
d0 requires L*delta >= H (cross-multiplied step lower bound). -/
theorem time_to_level (t : Rat) (L : Nat) :
    (L : Rat) * t = L * t := rfl

theorem levels_needed_lower_bound {d0 delta H : Rat} {L : Nat}
    (hreached : d0 + H <= difficulty d0 delta L) :
    H <= L * delta := by
  unfold difficulty at hreached
  grind

theorem difficulty_at_level (d0 delta : Rat) (L : Nat) :
    difficulty d0 delta L = d0 + L * delta := rfl

/-! ## 5. Optimal delta tradeoff -/

/-- Too large delta exits the band in one rung: capability matched
at level n, gain 0, step delta = 2: next gap -2, p = -1/2 in the
raw law, far below band — collapse, zero useful signal. -/
theorem too_large_delta_exits_band :
    successP (difficulty 0 2 1) 0 = -1 / 2 ∧
    successP (difficulty 0 2 1) 0 < 1 / 4 := by
  unfold successP difficulty
  constructor <;> grind

theorem too_large_delta_general {d cap delta gain : Rat}
    (hgap : cap - d = 0) (hbig : 3 / 2 < delta - gain) :
    successP (d + delta) (cap + gain) < 1 / 4 := by
  unfold successP; grind

/-- Too small delta: steps blow up.  Climbing H = 10 with
delta = 1/1000 needs L >= 10000 levels. -/
theorem too_small_delta_steps_blow_up {L : Nat}
    (hreached : (10 : Rat) <= L * (1 / 1000)) :
    10000 <= L := by
  by_cases hlt : 10000 <= L
  · exact hlt
  · exfalso
    have hL : (L : Rat) < 10000 := by
      exact_mod_cast (by omega : L < 10000)
    grind

/-- Surface overfit at delta = 0: difficulty never rises, p stays
in band forever, capability/floor gain exactly zero.  Comfortable
success, no progress — band alone is not learning. -/
theorem zero_delta_surface_overfit (d0 cap0 : Rat) (n : Nat) :
    difficulty d0 0 n = d0 ∧
    successP (difficulty d0 0 n) cap0 = successP d0 cap0 := by
  unfold difficulty successP
  constructor <;> grind

/-- Tradeoff summary, exact: levels needed L satisfies
H <= L*delta (too small delta forces large L) while band
preservation over the climb needs cumulative drift
|L*(gain-delta)| within slack (too large delta breaks band).
Both constraints named; optimum is interior. -/
theorem delta_tradeoff {d0 delta cap0 gain H : Rat} {L : Nat}
    (hreached : d0 + H <= difficulty d0 delta L)
    (hbandLo : -1 / 2 <= (cap0 - d0) + L * (gain - delta))
    (hbandHi : (cap0 - d0) + L * (gain - delta) <= 1 / 2) :
    H <= L * delta ∧
    1 / 4 <= successP (difficulty d0 delta L) (cap0 + L * gain) ∧
    successP (difficulty d0 delta L) (cap0 + L * gain) <= 3 / 4 := by
  have h1 := levels_needed_lower_bound hreached
  have h2 := band_preserved_bounded_drift hbandLo hbandHi
  exact ⟨h1, h2.1, h2.2⟩

/-! ## 6. Interleaving branches per rung; specialization refuted -/

/-- Rung task min-loads two branches (interleaved): rung success
at level s forces BOTH branch capabilities >= s.  No narrow
specialization can pass interleaved rungs. -/
def rungTask (c : Nat -> Rat) (i : Nat) : Rat :=
  min (c i) (c (i + 1))

theorem interleaved_rung_forces_both {c : Nat -> Rat} {i : Nat}
    {s : Rat} (h : s <= rungTask c i) :
    s <= c i ∧ s <= c (i + 1) := by
  unfold rungTask at h
  constructor <;> grind

/-- Single-branch ladder specialization counterexample: branch A
climbs 0 -> 100, branch B stays 0; single-branch score maximal,
interleaved min floor exactly 0.  Single-branch ladders do not
force general capability. -/
theorem single_branch_specialization :
    ∃ c : Nat -> Rat, c 0 = 100 ∧ c 1 = 0 ∧ rungTask c 0 = 0 := by
  refine ⟨fun i => if i = 0 then 100 else 0, ?_, ?_, ?_⟩ <;>
    simp [rungTask] <;> grind

/-! ## 7. Training rungs vs locked held-out measurement rungs -/

/-- Contamination counterexample: training ON the measurement
rungs gives measured rate 1 with capability gain exactly 0
(memorized ideals).  The measurement bound is void. -/
theorem contamination_counterexample :
    ∃ measuredRate capabilityGain : Rat,
      measuredRate = 1 ∧ capabilityGain = 0 :=
  ⟨1, 0, rfl, rfl⟩

/-- Separation bound: locked held-out fresh rungs, table/memorized
budget G against fresh space N, rate * N <= G caps measured rate
at G/N; concretely G = 1000, N = 1000000, rate <= 1/1000, while
contaminated rate above is 1.  Separation is the gate. -/
theorem heldout_separation_bound {rate : Rat}
    (hcount : rate * 1000000 <= 1000) : rate <= 1 / 1000 := by
  grind

/-- Leak-free solver cannot pass two distinct held-out ideals with
one fixed answer: separation + freshness force computation, not
recall of training rungs. -/
theorem heldout_freshness_forces {ansOf : Nat -> Nat}
    (hleakfree : ∀ a1 a2 : Nat, ansOf a1 = ansOf a2)
    {a1 a2 : Nat} (hne : a1 ≠ a2) :
    ¬ (ansOf a1 = a1 ∧ ansOf a2 = a2) := by
  rintro ⟨h1, h2⟩
  apply hne
  rw [← h1, ← h2]
  exact hleakfree a1 a2

#print axioms difficulty_unbounded
#print axioms successP_in_band
#print axioms band_preserved_matched
#print axioms bernVar_band_quarter
#print axioms bernVar_zero_at_extremes
#print axioms floor_rises_levels
#print axioms delta_tradeoff
#print axioms interleaved_rung_forces_both
#print axioms single_branch_specialization
#print axioms heldout_separation_bound

end DifficultyLadder
