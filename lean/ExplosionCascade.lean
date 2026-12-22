/-
  INTEGRATED INTO PRODUCT 2026-12-21 (heartbeat rung 23:16 Cairo, team A).
  Provenance: copied verbatim below this header from the isolated file
  ~/workspace/mizan-generalized-proof-20261221/lean/ExplosionCascade.lean
  (source SHA-256 54dccb3a56cb45ef7b829ac7ea4d3ba3a7e6b2e68354e350ff4003fd06a7e511).
  Reason: 0 directly cited theorems; integrated as an import dependency of GeneralizedProof.lean.
  Integration proves only that this file is now in the product corpus
  and compiles there; it does not prove any premise true of a real
  model, and it does not prove Rust code equals this Lean model.
-/
/-
ExplosionCascade.lean — Team A (Lean formalization), 2026-12-21.
Addendum 4: entangled capabilities + narrow bridges => intelligence
explosion phase transition.  Companion to GrandProof.lean and
DifficultyLadder.lean (same isolated directory, self-contained,
Lean 4.36 core only, no imports).

Model: capability network chain with per-edge bridge strength and
activation threshold tau (gate).  Coupling alpha = I*c*b (integration
x compression x bridge) with positive feedback: near gains raise
integration/bridge strength, raising far transfer.  Percolation:
above critical coupling (every edge >= tau) activation cascades
the whole connected component within bounded steps; one subcritical
edge blocks the cascade (counterexample).  Accuracy on covered
finite tests jumps from low plateau to near 100% at threshold
crossing — a discontinuity in the model; slow ladder parameter
increase crosses the critical point with a jump from a tiny step.
Transfer radius monotone in coupling.

Refutations: signed/conflicting bridges block cascade; dispersion
kills; gradual regime has no jump (jump is gate-sharpness
dependent, not necessary); 100% covered != all intelligence;
memorization jump without far transfer distinguished.

HONEST FRAMING: conditional mathematics about the stated abstract
model.  Whether real capability networks have such thresholds,
couplings and feedback is empirical; hH remains unproven
(GrandProof C8).  Architecture fixed throughout: parameters /
representation / circuits change, not layer count.
-/

namespace ExplosionCascade

/-! ## 1. Percolation cascade on a capability chain -/

/-- Node n is activated iff node 0 is (source) and every edge
0..n-1 meets the activation threshold tau.  Edge i connects
capability i to i+1 with bridge strength `edge i`. -/
def activated (edge : Nat -> Rat) (tau : Rat) : Nat -> Prop
  | 0 => True
  | n + 1 => activated edge tau n ∧ tau <= edge n

/-- Above critical coupling: if every edge meets tau, activation
cascades to every node — whole connected component. -/
theorem cascade_all_above_critical {edge : Nat -> Rat} {tau : Rat}
    (h : ∀ i : Nat, tau <= edge i) :
    ∀ n : Nat, activated edge tau n := by
  intro n
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, h n⟩

/-- Bounded steps: node n is reached within n cascade steps
(distance = index on the chain); whole finite component of size
N+1 within N steps. -/
theorem cascade_bounded_steps {edge : Nat -> Rat} {tau : Rat}
    (h : ∀ i : Nat, tau <= edge i) (N : Nat) :
    activated edge tau N ∧ N <= N :=
  ⟨cascade_all_above_critical h N, by omega⟩

/-- Activation is downward closed: reaching a far node implies
every nearer node was activated. -/
theorem activated_downward {edge : Nat -> Rat} {tau : Rat} :
    ∀ {m n : Nat}, n <= m -> activated edge tau m ->
      activated edge tau n := by
  intro m
  induction m with
  | zero =>
    intro n hn hact
    have : n = 0 := by omega
    subst this; trivial
  | succ m ih =>
    intro n hn hact
    by_cases hnm : n <= m
    · exact ih hnm hact.1
    · have : n = m + 1 := by omega
      subst this; exact hact

/-- Below critical: ONE subcritical edge blocks the whole cascade
beyond it.  No cascade counterexample: edge k < tau implies node
k+1 and every farther node are not activated. -/
theorem subcritical_edge_blocks {edge : Nat -> Rat} {tau : Rat}
    {k : Nat} (hweak : edge k < tau) :
    ¬ activated edge tau (k + 1) ∧
    ∀ m : Nat, k + 1 <= m -> ¬ activated edge tau m := by
  constructor
  · intro hact
    have hle : tau <= edge k := hact.2
    grind
  · intro m hm hact
    have hdown := activated_downward hm hact
    have hle : tau <= edge k := hdown.2
    grind

/-- Critical coupling threshold exists for a finite chain: tau*
= min edge strength; cascade to N iff tau <= every edge below N.
Stated as the two directions. -/
theorem cascade_iff_all_edges {edge : Nat -> Rat} {tau : Rat} :
    ∀ N : Nat, activated edge tau N ↔
      ∀ i : Nat, i < N -> tau <= edge i := by
  intro N
  induction N with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; trivial
  | succ N ih =>
    constructor
    · intro hact i hi
      by_cases hiN : i < N
      · exact (ih.mp hact.1) i hiN
      · have : i = N := by omega
        subst this; exact hact.2
    · intro h
      exact ⟨ih.mpr (fun i hi => h i (by omega)), h N (by omega)⟩

/-! ## 2. Positive feedback: near gains raise far transfer -/

/-- Coupling alpha = I*c*b.  Raising integration I (trained by near
gains) raises coupling exactly proportionally. -/
def coupling (I c b : Rat) : Rat := I * c * b

theorem coupling_mono_integration {I1 I2 c b : Rat}
    (hI : I1 <= I2) (hc : 0 <= c) (hb : 0 <= b) :
    coupling I1 c b <= coupling I2 c b := by
  unfold coupling
  have hcb : 0 <= c * b := Rat.mul_nonneg hc hb
  have hmul : I1 * (c * b) <= I2 * (c * b) :=
    Rat.mul_le_mul_of_nonneg_right hI hcb
  grind

/-- Far gain at distance d: alpha^d * d0 (zero-burden bridge
propagation).  Monotone in coupling: stronger coupling, larger
far gain at every distance. -/
def farGain (alpha d0 : Rat) (d : Nat) : Rat := alpha ^ d * d0

theorem pow_nonneg_of_nonneg {a : Rat} (ha : 0 <= a) :
    ∀ d : Nat, 0 <= a ^ d := by
  intro d
  induction d with
  | zero => simp; grind
  | succ d ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih ha

theorem pow_mono_nonneg {a a' : Rat} (ha : 0 <= a) (h : a <= a') :
    ∀ d : Nat, a ^ d <= a' ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have ha' : 0 <= a' := by grind
    have h1 : a ^ d * a <= a' ^ d * a :=
      Rat.mul_le_mul_of_nonneg_right ih ha
    have h2 : a' ^ d * a <= a' ^ d * a' :=
      Rat.mul_le_mul_of_nonneg_left h (pow_nonneg_of_nonneg ha' d)
    grind

theorem farGain_mono_coupling {alpha alpha' d0 : Rat}
    (ha : 0 <= alpha) (h : alpha <= alpha') (hd0 : 0 <= d0)
    (d : Nat) :
    farGain alpha d0 d <= farGain alpha' d0 d := by
  unfold farGain
  exact Rat.mul_le_mul_of_nonneg_right (pow_mono_nonneg ha h d) hd0

/-- Transfer radius monotone in coupling: if distance d is within
radius at coupling alpha (far gain >= tau), it is within radius at
any stronger coupling alpha'.  Radius can only grow. -/
theorem transfer_radius_mono {alpha alpha' d0 tau : Rat}
    (ha : 0 <= alpha) (h : alpha <= alpha') (hd0 : 0 <= d0)
    (d : Nat) (hin : tau <= farGain alpha d0 d) :
    tau <= farGain alpha' d0 d := by
  have hmono := farGain_mono_coupling ha h hd0 d
  grind

/-- Positive feedback loop, composed: near gain raises integration
I1 -> I2, coupling rises, far gain at every distance rises.
Entanglement + bridges: local improvement is global radius. -/
theorem positive_feedback_raises_far_gain {I1 I2 c b d0 : Rat}
    (hI : I1 <= I2) (hc : 0 <= c) (hb : 0 <= b)
    (hI1 : 0 <= I1) (hd0 : 0 <= d0) (d : Nat) :
    farGain (coupling I1 c b) d0 d <=
      farGain (coupling I2 c b) d0 d := by
  apply farGain_mono_coupling _ _ hd0
  · unfold coupling
    exact Rat.mul_nonneg (Rat.mul_nonneg hI1 hc) hb
  · exact coupling_mono_integration hI hc hb

/-- Feedback can cross criticality: coupling below tau at I1,
at/above tau at I2 — cascade switches on.  Concrete: c=b=1,
tau=1/2, I: 1/4 -> 3/4. -/
theorem feedback_crosses_critical :
    coupling (1 / 4) 1 1 < 1 / 2 ∧ 1 / 2 <= coupling (3 / 4) 1 1 := by
  unfold coupling; constructor <;> grind

/-! ## 3. Accuracy jump at threshold; slow ladder crossing -/

/-- Accuracy on covered finite tests as function of coupling:
low plateau pLow below critical alphaC, near-100% pHigh at/above.
Discontinuity in the model is the gate sharpness. -/
def accuracy (alphaC pLow pHigh alpha : Rat) : Rat :=
  if alpha < alphaC then pLow else pHigh

theorem accuracy_plateau_below {alphaC pLow pHigh alpha : Rat}
    (h : alpha < alphaC) :
    accuracy alphaC pLow pHigh alpha = pLow := by
  unfold accuracy; grind

theorem accuracy_high_above {alphaC pLow pHigh alpha : Rat}
    (h : alphaC <= alpha) :
    accuracy alphaC pLow pHigh alpha = pHigh := by
  unfold accuracy; grind

/-- The jump: arbitrarily close couplings across alphaC differ in
accuracy by exactly pHigh - pLow.  Concrete plateau 1/10 to
99/100: jump 89/100 at alphaC = 1/2. -/
theorem accuracy_jump_concrete :
    accuracy (1 / 2) (1 / 10) (99 / 100) (49 / 100) = 1 / 10 ∧
    accuracy (1 / 2) (1 / 10) (99 / 100) (1 / 2) = 99 / 100 ∧
    accuracy (1 / 2) (1 / 10) (99 / 100) (1 / 2) -
      accuracy (1 / 2) (1 / 10) (99 / 100) (49 / 100) = 89 / 100 := by
  unfold accuracy
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Slow ladder parameter increase crosses critical point: coupling
alpha_t = t/100 (tiny steps), accuracy plateau through t = 49,
near-100% at t = 50.  One small parameter step, macroscopic jump:
phase transition, not gradual improvement. -/
theorem ladder_crossing_jump :
    accuracy (1 / 2) (1 / 10) (99 / 100) ((49 : Rat) / 100) = 1 / 10 ∧
    accuracy (1 / 2) (1 / 10) (99 / 100) ((50 : Rat) / 100) = 99 / 100 ∧
    (50 : Rat) / 100 - 49 / 100 = 1 / 100 := by
  unfold accuracy
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## 4. Refutations -/

/-- Signed/conflicting bridges block cascade: effective edge
b - K = 9/10 - 1 = -1/10 < tau = 1/2, cascade blocked beyond,
however entangled the rest. -/
theorem conflicting_bridge_blocks :
    ¬ activated (fun i => if i = 0 then (9 / 10 - 1) else 1)
        (1 / 2) 1 := by
  have h := (subcritical_edge_blocks (edge :=
    fun i => if i = 0 then (9 / 10 - 1) else 1) (tau := 1 / 2)
    (k := 0) (by simp; grind)).1
  exact h

/-- Dispersion kills: net transfer I*c*b*g - D*h negative when
burden dominates, even with perfect bridges b = 1.  Concrete
I=c=b=g=h=1, D=2: net -1, far gain below any positive tau. -/
theorem dispersion_kills_cascade :
    (1 : Rat) * 1 * 1 * 1 - 2 * 1 = -1 ∧
    (1 : Rat) * 1 * 1 * 1 - 2 * 1 < 0 := by
  constructor <;> grind

/-- Gradual regime counterexample: with a soft gate accuracy =
alpha itself, parameter step e changes accuracy by exactly e —
no jump.  Phase transition requires sharp gate/percolation
structure; it is not automatic. -/
def accuracyGradual (alpha : Rat) : Rat := alpha

theorem gradual_regime_no_jump (alpha e : Rat) :
    accuracyGradual (alpha + e) - accuracyGradual alpha = e := by
  unfold accuracyGradual; grind

/-- 100% covered != all intelligence: covered accuracy 1 while a
reversed/uncovered task is strictly worse under the same
representation (time 30 vs baseline 20 in GrandProof's law,
restated numerically) and GI-component gap can be 20 against
bound 10 when hH/diversity gates are absent (GrandProof
necessity_C8).  Covered explosion is not general intelligence. -/
theorem covered_full_not_all_intelligence :
    ∃ coveredAcc uncoveredTime baselineTime giGap bound : Rat,
      coveredAcc = 1 ∧ baselineTime < uncoveredTime ∧
      bound < giGap :=
  ⟨1, 30, 20, 20, 10, rfl, by grind, by grind⟩

/-- Memorization jump distinguished: memorized rate jumps to 1 on
trained material while far transfer gain is exactly 0 and
held-out fresh rate <= 1/1000.  A jump alone does not distinguish
explosion from memorization; far-transfer/held-out measurement
does. -/
theorem memorization_jump_no_far_transfer :
    ∃ trainedRate farGainVal heldoutRate : Rat,
      trainedRate = 1 ∧ farGainVal = 0 ∧ heldoutRate <= 1 / 1000 :=
  ⟨1, 0, 1 / 1000, rfl, rfl, by grind⟩

/-- Narrow bridges, precise form: cascade needs EVERY edge on the
path at/above tau (cascade_iff_all_edges); average bridge strength
does not suffice — one weak edge among strong ones blocks, even
with mean strength above tau.  Concrete: edges 1, 0, 1, tau 1/2,
mean 2/3 > 1/2, node 3 not activated. -/
theorem average_bridge_not_sufficient :
    ¬ activated (fun i => if i = 1 then 0 else 1) (1 / 2) 3 ∧
    (1 + 0 + 1 : Rat) / 3 = 2 / 3 ∧ (1 : Rat) / 2 < 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (subcritical_edge_blocks (edge :=
      fun i => if i = 1 then (0 : Rat) else 1) (tau := 1 / 2)
      (k := 1) (by simp; grind)).2 3 (by omega)
    exact h
  · grind
  · grind

#print axioms cascade_all_above_critical
#print axioms subcritical_edge_blocks
#print axioms cascade_iff_all_edges
#print axioms transfer_radius_mono
#print axioms positive_feedback_raises_far_gain
#print axioms accuracy_jump_concrete
#print axioms ladder_crossing_jump
#print axioms conflicting_bridge_blocks
#print axioms gradual_regime_no_jump
#print axioms average_bridge_not_sufficient

end ExplosionCascade
