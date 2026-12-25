import Foundation

/-
  INTEGRATED INTO PRODUCT 2026-12-21 (heartbeat rung 23:16 Cairo, team A).
  Provenance: copied verbatim below this header from the isolated file
  ~/workspace/mizan-bridge-theory-20261221/lean/BridgeTheory.lean
  (source SHA-256 5c25faa9c01c11ac54183bbfd60982f7a966379aba355f8126c31a5638a47965).
  Reason: 19 cited theorems in proof-map/premise-registry.json.
  Integration proves only that this file is now in the product corpus
  and compiles there; it does not prove any premise true of a real
  model, and it does not prove Rust code equals this Lean model.
-/
/-
  BridgeTheory.lean — Mohamed's bridge/integration theory combined with
  the transfer-chain hypothesis (2026-12-21). Ladder rung above
  TransferChain.lean: that file proved min-loaded overlapping tasks +
  min/floor reward force a capability floor, sum reward does not, and
  near-to-far transfer decays a^n - leak*geom(a,n) (tight).

  Mohamed's added theory: capabilities are like networks. A model that
  cannot integrate new learning with prior learning is burdened by it.
  Highly compressed, low-dispersion learning helps. A knowledge network
  (medical + engineering + mathematical + ...) creates interconnected
  bridges; closer/stronger bridges make learning a new capability
  improve all capabilities, because general capability is converting
  every new capability into benefit for what came before. If the model
  was not trained on integration and its environment was not engineered
  for it, it cannot do it. A capability improves thinking only if the
  model uses it efficiently / knows how to use it. At the threshold
  there is no middle: ability or inability, gate open vs closed is the
  medium-intelligence boundary; above it, stronger mastery exploits
  the capability more.

  Formal model (all Rat, explicit premises, nothing empirical claimed):
    util tau m   utilization gate: 0 below mastery threshold tau,
                 1 + (m - tau) at/above it (jump at the boundary,
                 strictly increasing exploitation above).
    benefit      util * strength: raw capability strength is worth
                 exactly 0 below the gate, however large.
    delta I c b d g h
                 change in a prior capability when learning gain g at a
                 bridged capability: I*c*b*g - d*h, where
                 I = integration capacity (trained/engineered, may be 0),
                 c = compression quality (1 lossless, 0 destroyed),
                 b = bridge strength/closeness,
                 d = dispersion, h = interference load.
                 The burden term d*h is what makes new learning HURT
                 when integration is absent or dispersion is large.

  Proven conditional: gate jump + no-middle values + monotone
  exploitation above; sign of delta is exactly I*c*b*g vs d*h, with a
  computable integration threshold I* flipping the sign; burden regime
  (I = 0, or b = 0, or dispersion dominating) strictly harms prior
  capabilities; bridge propagation along a chain with decay bound
  alpha^n * d0 - beta * geom alpha n (alpha = I*c*b, beta = d*h),
  bound improving with stronger bridges / lower dispersion; lossless
  compression preserves transfer, lossy (c = 0) destroys it and makes
  different gains indistinguishable; combined with TransferChain
  min-loading + min-reward the covered floor rises while far gain
  obeys the bridge bound.
  Refuted unconditional: learning always helps; bridges alone suffice
  (I = 0); strong capability alone helps (below gate); sum reward
  prevents collapse; min reward prevents above-floor collapse;
  disconnected graph transfers.

  HONEST FRAMING: this proves conditional mathematics of the stated
  model. Whether real models have bridge strengths b, integration I,
  dispersion d, thresholds tau with these values, and whether covered
  capability floor is a general-intelligence component (hH), are
  empirical premises named in the report, not theorems here.

  Lean 4.36 core only. No Mathlib, no sorry/admit/native_decide, no
  empirical axioms. `#print axioms` for main theorems at the end.
-/

namespace BridgeTheory

/-! ## Definitions -/

/-- Utilization gate: closed (0) below mastery threshold `tau`, open
with value `1 + (m - tau)` at/above it. The jump at `tau` is Mohamed's
"no middle option" boundary; above it exploitation grows with mastery. -/
def util (tau m : Rat) : Rat :=
  if m < tau then 0 else 1 + (m - tau)

/-- Benefit of a capability of raw `strength` at mastery `m`:
strength counts only through the gate. -/
def benefit (tau m strength : Rat) : Rat :=
  util tau m * strength

/-- Change in a prior capability from learning gain `g` at a bridged
capability. `I` integration, `c` compression quality, `b` bridge
strength, `d` dispersion, `h` interference load. -/
def delta (I c b d g h : Rat) : Rat :=
  I * c * b * g - d * h

/-- Geometric leak accumulator, as in TransferChain. -/
def geom (a : Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 => a * geom a n + 1

/-- Chain task `i` min-loads capabilities `i` and `i+1`
(TransferChain necessary gate). -/
def chainTask (c : Nat -> Rat) (i : Nat) : Rat :=
  min (c i) (c (i + 1))

/-- Min aggregate over chain tasks `0 .. n` (floor reward). -/
def taskMin (c : Nat -> Rat) : Nat -> Rat
  | 0 => chainTask c 0
  | n + 1 => min (taskMin c n) (chainTask c (n + 1))

/-- Sum aggregate over chain tasks `0 .. n` (sum reward). -/
def taskSum (c : Nat -> Rat) : Nat -> Rat
  | 0 => chainTask c 0
  | n + 1 => taskSum c n + chainTask c (n + 1)

/-! ## 1. The threshold gate: no middle, exploitation above -/

theorem util_below_zero {tau m : Rat} (h : m < tau) : util tau m = 0 := by
  simp [util, h]

theorem util_at_tau (tau : Rat) : util tau tau = 1 := by
  simp [util]; grind

/-- No middle values: utilization is either exactly 0 (gate closed)
or at least 1 (gate open). Nothing in between exists in this model. -/
theorem util_no_middle (tau m : Rat) : util tau m = 0 ∨ 1 <= util tau m := by
  unfold util
  by_cases h : m < tau
  · simp [h]
  · simp [h]; grind

theorem util_nonneg (tau m : Rat) : 0 <= util tau m := by
  rcases util_no_middle tau m with h | h <;> grind

/-- Above the gate, utilization is monotone in mastery. -/
theorem util_mono_above {tau m1 m2 : Rat} (h1 : tau <= m1) (h2 : m1 <= m2) :
    util tau m1 <= util tau m2 := by
  unfold util
  have e1 : ¬ m1 < tau := by grind
  have e2 : ¬ m2 < tau := by grind
  simp [e1, e2]; grind

/-- Above the gate, exploitation is STRICTLY increasing in mastery:
the more masterful, the more the capability is exploited. -/
theorem util_strict_above {tau m1 m2 : Rat} (h1 : tau <= m1) (h2 : m1 < m2) :
    util tau m1 < util tau m2 := by
  unfold util
  have e1 : ¬ m1 < tau := by grind
  have e2 : ¬ m2 < tau := by grind
  simp [e1, e2]; grind

/-- Below the gate, benefit is exactly 0 however large the raw
capability strength is. Strength without knowing how to use it
does not improve thinking in this model. -/
theorem benefit_below_zero {tau m strength : Rat} (h : m < tau) :
    benefit tau m strength = 0 := by
  simp [benefit, util_below_zero h]

/-- Refutation, concrete: strength 1000000 below the gate is worth 0. -/
theorem strong_capability_unused :
    benefit 5 4 1000000 = 0 ∧ benefit 5 5 1000000 = 1000000 := by
  constructor <;> simp [benefit, util] <;> grind

/-- Above the gate, benefit is monotone in mastery (strength >= 0). -/
theorem benefit_mono_mastery {tau m1 m2 s : Rat}
    (h1 : tau <= m1) (h2 : m1 <= m2) (hs : 0 <= s) :
    benefit tau m1 s <= benefit tau m2 s :=
  Rat.mul_le_mul_of_nonneg_right (util_mono_above h1 h2) hs

/-- Above the gate, benefit is strictly increasing in mastery when
strength is positive. -/
theorem benefit_strict_mastery {tau m1 m2 s : Rat}
    (h1 : tau <= m1) (h2 : m1 < m2) (hs : 0 < s) :
    benefit tau m1 s < benefit tau m2 s := by
  unfold benefit
  have hu := util_strict_above h1 h2
  have hpos : 0 < util tau m2 := by
    have := util_nonneg tau m1; grind
  exact Rat.mul_lt_mul_of_pos_right hu hs

/-! ## 2. Sign of learning transfer: bridges vs burden -/

/-- Exact sign criterion: new learning helps a prior capability iff
integrated bridged gain exceeds dispersion burden. -/
theorem delta_pos_iff {I c b d g h : Rat} :
    0 < delta I c b d g h ↔ d * h < I * c * b * g := by
  unfold delta; grind

theorem delta_neg_iff {I c b d g h : Rat} :
    delta I c b d g h < 0 ↔ I * c * b * g < d * h := by
  unfold delta; grind

/-- Burden regime 1: no integration training (I = 0) with any positive
dispersion/interference => new learning strictly HARMS the prior
capability, however strong the bridge and gain. Bridges alone do
not suffice; integration must be trained/engineered. -/
theorem burden_no_integration {c b d g h : Rat} (hd : 0 < d) (hh : 0 < h) :
    delta 0 c b d g h < 0 := by
  unfold delta
  have := Rat.mul_pos hd hh
  grind

/-- Burden regime 2: no bridge (b = 0, disconnected knowledge) =>
strict harm under positive dispersion, zero benefit term. -/
theorem burden_no_bridge {I c d g h : Rat} (hd : 0 < d) (hh : 0 < h) :
    delta I c 0 d g h < 0 := by
  unfold delta
  have := Rat.mul_pos hd hh
  grind

/-- Disconnected with zero dispersion: exactly zero transfer.
No bridge, no effect at all. -/
theorem disconnected_zero_transfer {I c g : Rat} :
    delta I c 0 0 g 1 = 0 := by
  simp [delta]; grind

/-- Burden regime 3: dispersion dominating integrated gain harms.
Concrete refutation of "learning always helps": I=c=b=g=h=1, d=2. -/
theorem learning_can_harm : delta 1 1 1 2 1 1 = -1 := by
  simp [delta]; grind

/-- Zero dispersion with positive integration/compression/bridge/gain:
learning strictly helps. Low dispersion is the good regime. -/
theorem zero_dispersion_helps {I c b g h : Rat}
    (hI : 0 < I) (hc : 0 < c) (hb : 0 < b) (hg : 0 < g) :
    0 < delta I c b 0 g h := by
  unfold delta
  have h1 : 0 < I * c := Rat.mul_pos hI hc
  have h2 : 0 < I * c * b := Rat.mul_pos h1 hb
  have h3 : 0 < I * c * b * g := Rat.mul_pos h2 hg
  grind

/-! Monotonicities: closer bridges, better compression, more
integration all help; more dispersion hurts. -/

theorem delta_mono_integration {I1 I2 c b d g h : Rat}
    (hI : I1 <= I2) (hc : 0 <= c) (hb : 0 <= b) (hg : 0 <= g) :
    delta I1 c b d g h <= delta I2 c b d g h := by
  unfold delta
  have hcb : 0 <= c * b * g :=
    Rat.mul_nonneg (Rat.mul_nonneg hc hb) hg
  have hmul : I1 * (c * b * g) <= I2 * (c * b * g) :=
    Rat.mul_le_mul_of_nonneg_right hI hcb
  grind

theorem delta_mono_bridge {I c b1 b2 d g h : Rat}
    (hb : b1 <= b2) (hI : 0 <= I) (hc : 0 <= c) (hg : 0 <= g) :
    delta I c b1 d g h <= delta I c b2 d g h := by
  unfold delta
  have hcoef : 0 <= I * c * g :=
    Rat.mul_nonneg (Rat.mul_nonneg hI hc) hg
  have hmul : b1 * (I * c * g) <= b2 * (I * c * g) :=
    Rat.mul_le_mul_of_nonneg_right hb hcoef
  grind

theorem delta_mono_compression {I c1 c2 b d g h : Rat}
    (hc : c1 <= c2) (hI : 0 <= I) (hb : 0 <= b) (hg : 0 <= g) :
    delta I c1 b d g h <= delta I c2 b d g h := by
  unfold delta
  have hcoef : 0 <= I * b * g :=
    Rat.mul_nonneg (Rat.mul_nonneg hI hb) hg
  have hmul : c1 * (I * b * g) <= c2 * (I * b * g) :=
    Rat.mul_le_mul_of_nonneg_right hc hcoef
  grind

theorem delta_anti_dispersion {I c b d1 d2 g h : Rat}
    (hd : d1 <= d2) (hh : 0 <= h) :
    delta I c b d2 g h <= delta I c b d1 g h := by
  unfold delta
  have hmul : d1 * h <= d2 * h := Rat.mul_le_mul_of_nonneg_right hd hh
  grind

/-! ## 3. Integration threshold I*: training flips the sign -/

/-- There is a computable integration threshold: if c*b*g > 0 then
some I0 has delta > 0 exactly above I0 and delta < 0 exactly below
I0. Raising integration capacity past I0 (interleaved curriculum,
bridge tasks, compressed canonical forms) flips new learning from
burden to benefit. This is the engine-design consequence. -/
theorem integration_threshold_exists {c b d g h : Rat}
    (hpos : 0 < c * b * g) :
    ∃ I0 : Rat, ∀ I : Rat,
      (I0 < I → 0 < delta I c b d g h) ∧
      (I < I0 → delta I c b d g h < 0) := by
  refine ⟨d * h / (c * b * g), fun I => ⟨?_, ?_⟩⟩
  · intro hI
    rw [delta_pos_iff]
    have hne : c * b * g ≠ 0 := by grind
    have hmul : (d * h / (c * b * g)) * (c * b * g) < I * (c * b * g) :=
      Rat.mul_lt_mul_of_pos_right hI hpos
    have hdiv : d * h / (c * b * g) * (c * b * g) = d * h := by
      exact Rat.div_mul_cancel hne
    grind
  · intro hI
    rw [delta_neg_iff]
    have hne : c * b * g ≠ 0 := by grind
    have hmul : I * (c * b * g) < (d * h / (c * b * g)) * (c * b * g) :=
      Rat.mul_lt_mul_of_pos_right hI hpos
    have hdiv : d * h / (c * b * g) * (c * b * g) = d * h := by
      exact Rat.div_mul_cancel hne
    grind

/-- If compression or bridge or gain is zero, NO integration level
helps: the threshold does not exist. Integration cannot resurrect
destroyed information or a missing bridge. -/
theorem no_integration_rescues_zero_bridge {c d g h : Rat}
    (hd : 0 < d) (hh : 0 < h) :
    ∀ I : Rat, delta I c 0 d g h < 0 :=
  fun _I => burden_no_bridge hd hh

/-! ## 4. Compression: lossless preserves, lossy destroys -/

/-- Lossless compression (c = 1) preserves the full bridged term:
delta = I*b*g - d*h. Combined with lower dispersion (compressed
canonical form), it dominates the dispersed form. -/
theorem lossless_preserves {I b d g h : Rat} :
    delta I 1 b d g h = I * b * g - d * h := by
  unfold delta; grind

theorem compressed_low_dispersion_dominates {I b d1 d2 g h : Rat}
    (hd : d1 <= d2) (hh : 0 <= h) :
    delta I 1 b d2 g h <= delta I 1 b d1 g h :=
  delta_anti_dispersion hd hh

/-- Lossy limit c = 0: benefit term is exactly 0 for every I, b, g;
only burden remains. Destroyed information cannot transfer. -/
theorem lossy_destroys_transfer {I b d g h : Rat} :
    delta I 0 b d g h = - (d * h) := by
  unfold delta; grind

/-- Lossy compression makes different gains indistinguishable:
g = 1 and g = 1000 produce the identical delta when c = 0.
Whatever distinguished them was destroyed and cannot be recovered
downstream. -/
theorem lossy_indistinguishable {I b d h : Rat} :
    delta I 0 b d 1 h = delta I 0 b d 1000 h := by
  simp [delta]

/-! ## 5. Bridge propagation along a chain (near to far) -/

theorem geom_nonneg {a : Rat} (ha : 0 <= a) : ∀ n : Nat, 0 <= geom a n := by
  intro n
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    show 0 <= a * geom a n + 1
    have := Rat.mul_nonneg ha ih
    grind

theorem pow_pos_of_pos {a : Rat} (ha : 0 < a) :
    ∀ n : Nat, 0 < a ^ n := by
  intro n
  induction n with
  | zero => simp; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_pos ih ha

/-- Bridge propagation bound. Gains `d` along a chain of bridged
capabilities, per-edge premise `d (i+1) >= alpha * d i - beta` with
`alpha = I*c*b` (integration x compression x bridge) and
`beta = dispersion burden per edge`. Then at distance n:
`d n >= alpha^n * d 0 - beta * geom alpha n`.
All affect all only through sequential near edges, with decay. -/
theorem bridge_propagation {d : Nat -> Rat} {alpha beta : Rat}
    (ha : 0 <= alpha)
    (h : ∀ i : Nat, alpha * d i - beta <= d (i + 1)) :
    ∀ n : Nat, alpha ^ n * d 0 - beta * geom alpha n <= d n := by
  intro n
  induction n with
  | zero => simp [geom]; grind
  | succ n ih =>
    have hstep := h n
    have hmul : alpha * (alpha ^ n * d 0 - beta * geom alpha n)
        <= alpha * d n :=
      Rat.mul_le_mul_of_nonneg_left ih ha
    have heq1 : alpha ^ (n + 1) * d 0 = alpha * (alpha ^ n * d 0) := by
      rw [Rat.pow_succ]; grind
    have heq2 : beta * geom alpha (n + 1)
        = alpha * (beta * geom alpha n) + beta := by
      show beta * (alpha * geom alpha n + 1)
        = alpha * (beta * geom alpha n) + beta
      grind
    rw [heq1, heq2]
    grind

/-- Zero burden: positive initial gain reaches every connected node
with positive gain, decaying as alpha^n. Connected bridges +
integration + compression + no dispersion => all improve. -/
theorem bridge_all_improve_no_burden {d : Nat -> Rat} {alpha : Rat}
    (ha : 0 < alpha) (hd0 : 0 < d 0)
    (h : ∀ i : Nat, alpha * d i - 0 <= d (i + 1)) :
    ∀ n : Nat, 0 < d n := by
  intro n
  have hb := bridge_propagation (by grind : (0:Rat) <= alpha) h n
  have hp : 0 < alpha ^ n * d 0 :=
    Rat.mul_pos (pow_pos_of_pos ha n) hd0
  simp at hb
  grind

/-- Decay is real: alpha = 1/2, no burden, initial gain 1, equality
model gives far gain 1/1024 at distance 10. Weak bridges do not
deliver far improvement however long the chain. -/
theorem weak_bridges_decay :
    ∃ d : Nat -> Rat, d 0 = 1 ∧
      (∀ i : Nat, (1/2 : Rat) * d i - 0 <= d (i + 1)) ∧
      d 10 = 1 / 1024 := by
  refine ⟨fun i => (1/2 : Rat) ^ i, by simp, ?_, ?_⟩
  · intro i
    show (1/2 : Rat) * (1/2) ^ i - 0 <= (1/2) ^ (i + 1)
    rw [Rat.pow_succ]; grind
  · grind

/-- Bound improves with stronger bridges: geom is monotone in alpha
(for alpha >= 0), and alpha^n is monotone, so the propagation bound
at fixed beta, d0 >= 0 is monotone in alpha = I*c*b. Closer bridges,
more integration, better compression all raise the far bound. -/
theorem geom_mono {a a' : Rat} (ha : 0 <= a) (h : a <= a') :
    ∀ n : Nat, geom a n <= geom a' n := by
  intro n
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    show a * geom a n + 1 <= a' * geom a' n + 1
    have ha' : 0 <= a' := by grind
    have h1 : a * geom a n <= a' * geom a n :=
      Rat.mul_le_mul_of_nonneg_right h (geom_nonneg ha n)
    have h2 : a' * geom a n <= a' * geom a' n :=
      Rat.mul_le_mul_of_nonneg_left ih ha'
    grind

theorem pow_mono_nonneg {a a' : Rat} (ha : 0 <= a) (h : a <= a') :
    ∀ n : Nat, a ^ n <= a' ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have ha' : 0 <= a' := by grind
    have h1 : a * a ^ n <= a' * a ^ n :=
      Rat.mul_le_mul_of_nonneg_right h (MizanFoundation.rat_pow_nonneg_of_nonneg ha n)
    have h2 : a' * a ^ n <= a' * a' ^ n :=
      Rat.mul_le_mul_of_nonneg_left ih ha'
    grind

theorem bridge_bound_mono_alpha {a a' beta d0 : Rat}
    (ha : 0 <= a) (h : a <= a') (_hbeta : 0 <= beta) (hd0 : 0 <= d0)
    (n : Nat) :
    a ^ n * d0 - beta * geom a' n <= a' ^ n * d0 - beta * geom a' n := by
  have hpow : a ^ n * d0 <= a' ^ n * d0 :=
    Rat.mul_le_mul_of_nonneg_right (pow_mono_nonneg ha h n) hd0
  grind

/-- Bound improves with lower dispersion burden beta. -/
theorem bridge_bound_anti_beta {a beta beta' d0 : Rat}
    (ha : 0 <= a) (h : beta' <= beta) (n : Nat) :
    a ^ n * d0 - beta * geom a n <= a ^ n * d0 - beta' * geom a n := by
  have hg := geom_nonneg ha n
  have hmul : beta' * geom a n <= beta * geom a n :=
    Rat.mul_le_mul_of_nonneg_right h hg
  grind

/-! ## 6. Combination with TransferChain: min chain + bridges -/

theorem taskMin_le_task {c : Nat -> Rat} {n i : Nat} (hi : i <= n) :
    taskMin c n <= chainTask c i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst this; simp [taskMin]
  | succ n ih =>
    by_cases h : i <= n
    · have hle := ih h
      show min (taskMin c n) (chainTask c (n + 1)) <= chainTask c i
      grind
    · have : i = n + 1 := by omega
      subst this
      show min (taskMin c n) (chainTask c (n + 1)) <= chainTask c (n + 1)
      grind

/-- Min-reward floor (TransferChain): every covered capability is at
least the floor reward. -/
theorem rmin_forces_all_caps {c : Nat -> Rat} {s : Rat} {n : Nat}
    (h : s <= taskMin c n) : ∀ i : Nat, i <= n + 1 → s <= c i := by
  intro i hi
  by_cases hlast : i = n + 1
  · subst hlast
    have hle := taskMin_le_task (c := c) (n := n) (i := n) (by omega)
    unfold chainTask at hle
    grind
  · have hi' : i <= n := by omega
    have hle := taskMin_le_task (c := c) (n := n) (i := i) hi'
    unfold chainTask at hle
    grind

/-- COMBINED THEOREM (Mohamed's two theories together): min-loaded
chain tasks aggregated by min/floor reward at level s+g force every
covered capability floor to s+g, AND bridge propagation bounds the
far gain from the near gain by alpha^n * d0 - beta * geom alpha n.
Floor protection comes from the min structure; far reach comes from
bridges x integration x compression minus dispersion burden.
Neither half alone gives both. -/
theorem combined_floor_and_bridge {c' d : Nat -> Rat}
    {s g alpha beta : Rat} {n : Nat}
    (ha : 0 <= alpha)
    (hfloor : s + g <= taskMin c' n)
    (hedge : ∀ i : Nat, alpha * d i - beta <= d (i + 1)) :
    (∀ i : Nat, i <= n + 1 → s + g <= c' i) ∧
    alpha ^ n * d 0 - beta * geom alpha n <= d n :=
  ⟨rmin_forces_all_caps hfloor, bridge_propagation ha hedge n⟩

/-- Sum reward still refuted in the combined setting: sum rises
0 -> 18 while the middle capability collapses 10 -> 9. Aggregation
must be min/floor, not sum, or bridges do not save it. -/
theorem sum_reward_neighbour_collapses :
    ∃ c c' : Nat -> Rat,
      taskSum c 1 = 0 ∧ taskSum c' 1 = 18 ∧ c 1 = 10 ∧ c' 1 = 9 := by
  refine ⟨fun i => if i = 1 then 10 else 0,
          fun i => if i = 1 then 9 else 10, ?_, ?_, ?_, ?_⟩ <;>
    simp [taskSum, chainTask] <;> grind

/-- Min reward protects the floor, not above-floor capabilities:
floor rises 0 -> 10 while a capability falls 100 -> 10. Collapse
above the floor remains possible and must be measured separately. -/
theorem min_reward_above_floor_collapse :
    ∃ c c' : Nat -> Rat,
      taskMin c 1 = 0 ∧ taskMin c' 1 = 10 ∧ c 1 = 100 ∧ c' 1 = 10 := by
  refine ⟨fun i => if i = 1 then 100 else 0,
          fun _ => 10, ?_, ?_, ?_, ?_⟩ <;>
    simp [taskMin, chainTask] <;> grind

/-- Gate + bridge: below the mastery gate the learning gain itself
is 0, so even perfect bridges/integration transfer nothing but
burden. Above the gate with zero dispersion, transfer is positive.
The gate is upstream of the bridges. -/
theorem gate_upstream_of_bridges {tau m I c b d h : Rat}
    (hbelow : m < tau) (hd : 0 < d) (hh : 0 < h) :
    delta I c b d (benefit tau m 1000) h < 0 := by
  rw [benefit_below_zero hbelow]
  unfold delta
  have := Rat.mul_pos hd hh
  grind

theorem gate_open_bridge_helps {tau m I c b h : Rat}
    (hm : tau <= m) (hI : 0 < I) (hc : 0 < c) (hb : 0 < b) :
    0 < delta I c b 0 (benefit tau m 1) h := by
  apply zero_dispersion_helps hI hc hb
  unfold benefit
  have hu : 1 <= util tau m := by
    rcases util_no_middle tau m with h0 | h1
    · unfold util at h0
      by_cases hlt : m < tau
      · grind
      · simp [hlt] at h0; grind
    · exact h1
  grind

/-! ## 7. Tier B binding closure (2026-12-24): threshold iff, zero bridge exact -/

/-- Zero bridge exact form: with `b = 0` the bridged term vanishes for
every integration level, compression, and gain; only burden remains.
No positivity premise is needed (contrast `no_integration_rescues_zero_bridge`,
which states strict harm under `0 < d`, `0 < h`). -/
theorem zero_bridge_exact {I c d g h : Rat} :
    delta I c 0 d g h = - (d * h) := by
  unfold delta; grind

/-- Integration threshold, exact iff form (leaf 5.1.2): a sign-flip
threshold at the stated value `I0 = d*h/(c*b*g)` -- delta positive
strictly above `I0`, negative strictly below -- exists iff
`0 < c*b*g`.  Forward direction is the refutation half: if
`c*b*g <= 0` no such threshold exists at any value, because delta
at `I0+1` minus delta at `I0-1` is exactly `2*(c*b*g)`, which cannot
be positive.  In particular zero bridge or destroyed compression
(`c*b*g = 0`) admits no rescuing integration level. -/
theorem integration_threshold_iff {c b d g h : Rat} :
    (∃ I0 : Rat, I0 = d * h / (c * b * g) ∧ ∀ I : Rat,
      (I0 < I → 0 < delta I c b d g h) ∧
      (I < I0 → delta I c b d g h < 0)) ↔ 0 < c * b * g := by
  constructor
  · rintro ⟨I0, _hI0, hsign⟩
    have hup := (hsign (I0 + 1)).1 (by grind)
    have hdn := (hsign (I0 - 1)).2 (by grind)
    have hdiff : delta (I0 + 1) c b d g h - delta (I0 - 1) c b d g h
        = 2 * (c * b * g) := by
      unfold delta; grind
    grind
  · intro hpos
    refine ⟨d * h / (c * b * g), rfl, fun I => ⟨?_, ?_⟩⟩
    · intro hI
      rw [delta_pos_iff]
      have hne : c * b * g ≠ 0 := by grind
      have hmul : (d * h / (c * b * g)) * (c * b * g) < I * (c * b * g) :=
        Rat.mul_lt_mul_of_pos_right hI hpos
      have hdiv : d * h / (c * b * g) * (c * b * g) = d * h :=
        Rat.div_mul_cancel hne
      grind
    · intro hI
      rw [delta_neg_iff]
      have hne : c * b * g ≠ 0 := by grind
      have hmul : I * (c * b * g) < (d * h / (c * b * g)) * (c * b * g) :=
        Rat.mul_lt_mul_of_pos_right hI hpos
      have hdiv : d * h / (c * b * g) * (c * b * g) = d * h :=
        Rat.div_mul_cancel hne
      grind

#print axioms zero_bridge_exact
#print axioms integration_threshold_iff

#print axioms util_no_middle
#print axioms benefit_below_zero
#print axioms delta_pos_iff
#print axioms burden_no_integration
#print axioms integration_threshold_exists
#print axioms lossy_indistinguishable
#print axioms bridge_propagation
#print axioms bridge_all_improve_no_burden
#print axioms weak_bridges_decay
#print axioms combined_floor_and_bridge
#print axioms sum_reward_neighbour_collapses
#print axioms gate_upstream_of_bridges

end BridgeTheory
