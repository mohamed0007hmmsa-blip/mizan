/-
  INTEGRATED INTO PRODUCT 2026-12-21 (heartbeat rung 23:16 Cairo, team A).
  Provenance: copied verbatim below this header from the isolated file
  ~/workspace/mizan-grand-proof-20261221/lean/GrandProof.lean
  (source SHA-256 a01cfed1e13f222941dbf384834a7e9223ef94ba3668cd27f07031ab1c87bff0).
  Reason: 35 cited theorems in proof-map/premise-registry.json.
  Integration proves only that this file is now in the product corpus
  and compiles there; it does not prove any premise true of a real
  model, and it does not prove Rust code equals this Lean model.
-/
/-
GrandProof.lean — Team A (Lean formalization), 2026-12-21.
Mohamed's grand unified proof: dispersion-reduction operators,
learning-to-learn, and a MASTER conditional theorem with eight
conditions C1..C8, each shown load-bearing by an explicit
counterexample dropping exactly that condition.

LADDER (read-only background, not imported, not edited):
  * TransferChain.lean: min-loaded overlapping chain tasks +
    min/floor reward force a capability floor; sum reward refuted;
    near-to-far transfer decays alpha^n - e*geom.
  * BridgeTheory.lean: delta = I*c*b*g - d*h; sign iff bridged gain
    exceeds dispersion burden; mastery gate util (0 below tau, jump
    at tau); integration threshold I*; lossy compression destroys.
  * ConditionalIdentification.lean (unified_conditional_identification):
    score-to-target gap decomposes into certified-uniqueness,
    shortcut/memorization, diversity and hH-remainder terms.
  * GeneralWitnessKernel.lean (certified_unique_class) and
    UniqueAdmission.lean (exactly_one_pass_answer): certified unique
    ideal / one declared equivalence class is what C1 abstracts.
  * GeneralTrainingNecessity.lean (pass_forces_general) and
    FinalTraining.lean (ft_ref_absolute_kl): bounded narrow channels
    force general gain; absolute no-side-effect training refuted.
This file is self-contained: it re-derives the small pieces it needs
(gate, min chain, delta) and adds three new layers:
  1. Dispersion-reduction OPERATORS with exact quantitative bounds
     (lossless compression factor, bridge strengthening/shortcut,
     integration increase, conflict removal, interleaving factor,
     gate opening), each lowering effective dispersion burden
     D_eff or raising net benefit by a stated exact amount, plus
     inverted-U counterexamples (over-compression harms, zero
     dispersion can lose the interleaving benefit, near-but-
     conflicting bridge is negative).
  2. Learning-to-learn: representation quality R, time/sample
     complexity to threshold as a function of R, bridge strength,
     integration and dispersion; meta-learning improves R with
     geometrically decaying gains; second-order bridges
     (bridge-of-bridges composition bound); faster learning of new
     tasks in the covered class; refutation of any-task absolute
     speed-up (orthogonal task: exactly no gain; reversed task:
     strictly slower — no-free-lunch shape), catastrophic
     representation change, meta-gain decay.
  3. MASTER theorem: C1 certified uniqueness (eps1), C2 shortcut
     bound (eps2), C3 diversity (eps3), C4 min-loading + min-reward
     floor, C5 bridge/integration/compression exceeds dispersion
     burden by margin, C6 gate open, C7 representation/meta-learning
     speed condition, C8 hH remainder |u| <= epsH as an explicit
     UNPROVEN premise
       => |score - GIcomponent| <= eps1+eps2+eps3+epsH
          AND capability floor strictly rises
          AND net transfer benefit >= margin > 0
          AND gate benefit >= strength
          AND time-to-threshold shrinks by an exact amount and by
              a factor F > 1.
     Necessity: dropping EACH condition (the other seven exact,
     at a tight base world) breaks the conclusion by an explicit
     gap.  Unconditional form refuted.  Tightness: at the base
     world every bound is attained with equality.

HONEST FRAMING.  This is conditional mathematics about an abstract
model (all quantities Rat).  It does NOT prove Mizan measures
general intelligence.  Empirical, not established here: that real
tasks load capabilities min-like; real values of I, c, b, D, tau,
R, alignment; that training obeys a min/floor aggregate; that
representation quality behaves as repAfter; and hH itself, which
enters only as premise C8 with its remainder epsH carried in the
bound.  Where the model is refuted (inverted-U, reversed tasks,
sum rewards in prior rungs), the refutation is of the absolute
claim, and the conditional claim states its conditions.

Lean 4.36 core only.  No imports, no Mathlib, no
sorry/admit/native_decide, no empirical axioms.  `#print axioms`
for the main theorems is at the end.
-/

namespace GrandProof

/-! ## 0. Absolute value on Rat and the shared model pieces -/

/-- Absolute value, defined locally (core only). -/
def aabs (x : Rat) : Rat := if 0 <= x then x else -x

theorem aabs_nonneg (x : Rat) : 0 <= aabs x := by
  unfold aabs; grind

theorem aabs_of_nonneg {x : Rat} (h : 0 <= x) : aabs x = x := by
  unfold aabs; grind

theorem aabs_triangle (x y : Rat) : aabs (x + y) <= aabs x + aabs y := by
  unfold aabs; grind

theorem aabs_add_four (a b c d : Rat) :
    aabs (a + b + c + d) <= aabs a + aabs b + aabs c + aabs d := by
  have h1 := aabs_triangle (a + b + c) d
  have h2 := aabs_triangle (a + b) c
  have h3 := aabs_triangle a b
  grind

/-- Net transfer benefit of learning gain `g` at a bridged
capability (BridgeTheory's delta): integrated, compressed, bridged
gain minus dispersion burden.  `I` integration, `c` compression
quality (1 lossless), `b` bridge strength, `D` dispersion,
`h` interference load. -/
def net (I c b D g h : Rat) : Rat := I * c * b * g - D * h

/-- Effective dispersion burden: burden net of bridged gain.
Negative means net benefit.  Operators below lower `deff` by exact
amounts. -/
def deff (I c b D g h : Rat) : Rat := D * h - I * c * b * g

theorem deff_eq_neg_net (I c b D g h : Rat) :
    deff I c b D g h = - net I c b D g h := by
  unfold deff net; grind

/-- Mastery gate (BridgeTheory): utilization 0 below `tau`,
`1 + (m - tau)` at/above it. -/
def util (tau m : Rat) : Rat := if m < tau then 0 else 1 + (m - tau)

/-- Benefit of raw `strength` at mastery `m`: exactly 0 below gate. -/
def benefit (tau m strength : Rat) : Rat := util tau m * strength

theorem util_below_zero {tau m : Rat} (h : m < tau) : util tau m = 0 := by
  unfold util; grind

theorem util_at_tau (tau : Rat) : util tau tau = 1 := by
  unfold util; grind

theorem util_ge_one_of_open {tau m : Rat} (h : tau <= m) :
    1 <= util tau m := by
  unfold util; grind

theorem benefit_below_zero {tau m strength : Rat} (h : m < tau) :
    benefit tau m strength = 0 := by
  unfold benefit; rw [util_below_zero h]; grind

theorem benefit_at_tau (tau strength : Rat) :
    benefit tau tau strength = strength := by
  unfold benefit; rw [util_at_tau]; grind

theorem benefit_ge_strength {tau m strength : Rat}
    (h : tau <= m) (hs : 0 <= strength) :
    strength <= benefit tau m strength := by
  unfold benefit
  have hu := util_ge_one_of_open h
  have hmul : 1 * strength <= util tau m * strength :=
    Rat.mul_le_mul_of_nonneg_right hu hs
  grind

/-! ## 1. Dispersion-reduction operators: exact quantitative bounds

Each operator is a transformation of the model parameters.  For
each: an EXACT identity for the change in `net`/`deff`, and a
strict version under positivity conditions. -/

/-! ### 1.1 Lossless compression by factor k -/

/-- Burden divides by the compression factor exactly. -/
theorem burden_compress_factor (D h k : Rat) :
    (D / k) * h = (D * h) / k := by
  by_cases hk : k = 0
  · subst hk; grind
  · have h1 : ((D / k) * h) * k = D * h := by
      have hc : D / k * k = D := Rat.div_mul_cancel hk
      grind
    have h2 : ((D * h) / k) * k = D * h := Rat.div_mul_cancel hk
    have h3 := congrArg (fun x => x / k) (h1.trans h2.symm)
    simpa [Rat.mul_div_cancel hk] using h3

/-- Lossless compression (c unchanged, dispersion D -> D/k) lowers
effective burden by exactly `D*h - D*h/k`. -/
theorem compress_lossless_exact (I c b D g h k : Rat) :
    deff I c b (D / k) g h = deff I c b D g h - (D * h - D * h / k) := by
  unfold deff
  rw [burden_compress_factor]
  grind

/-- Strict: compression factor k > 1 with positive dispersion and
interference strictly lowers D_eff and strictly raises net. -/
theorem compress_lossless_strict {I c b D g h k : Rat}
    (hk : 1 < k) (hD : 0 < D) (hh : 0 < h) :
    deff I c b (D / k) g h < deff I c b D g h ∧
    net I c b D g h < net I c b (D / k) g h := by
  have hDh : 0 < D * h := Rat.mul_pos hD hh
  have hk0 : (0 : Rat) < k := by grind
  have hlt : D * h / k < D * h := by
    rw [Rat.div_lt_iff hk0]
    have hmul : D * h * 1 < D * h * k :=
      Rat.mul_lt_mul_of_pos_left hk hDh
    grind
  rw [compress_lossless_exact]
  unfold net deff
  rw [burden_compress_factor]
  constructor <;> grind

/-- Compression can flip the sign: if the burden drop exceeds the
deficit, net becomes positive. -/
theorem compress_can_flip_sign {I c b D g h k : Rat}
    (hflip : D * h / k < I * c * b * g) :
    0 < net I c b (D / k) g h := by
  unfold net
  rw [burden_compress_factor]
  grind

/-! ### 1.2 Bridge strengthening and shortcut bridges -/

/-- Strengthening the bridge b -> b + db raises net by exactly
`I*c*db*g`. -/
theorem bridge_strengthen_exact (I c b db D g h : Rat) :
    net I c (b + db) D g h = net I c b D g h + I * c * db * g := by
  unfold net; grind

theorem bridge_strengthen_strict {I c b db D g h : Rat}
    (hI : 0 < I) (hc : 0 < c) (hdb : 0 < db) (hg : 0 < g) :
    net I c b D g h < net I c (b + db) D g h := by
  rw [bridge_strengthen_exact]
  have hpos : 0 < I * c * db * g :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hI hc) hdb) hg
  grind

/-- Shortcut bridge: multiplying bridge strength by factor s >= 1
(a direct edge replacing a long chain) raises net by exactly
`I*c*b*g*(s-1)`. -/
theorem bridge_shortcut_exact (I c b s D g h : Rat) :
    net I c (s * b) D g h = net I c b D g h + I * c * b * g * (s - 1) := by
  unfold net; grind

theorem bridge_shortcut_strict {I c b s D g h : Rat}
    (hs : 1 < s) (hI : 0 < I) (hc : 0 < c) (hb : 0 < b) (hg : 0 < g) :
    net I c b D g h < net I c (s * b) D g h := by
  rw [bridge_shortcut_exact]
  have hpos : 0 < I * c * b * g * (s - 1) :=
    Rat.mul_pos
      (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hI hc) hb) hg) (by grind)
  grind

/-- Why shortcuts matter: along a chain with per-edge factor 1/2,
distance-10 gain is exactly 1/1024 of the source, while a direct
shortcut edge at factor 1/2 keeps 1/2 — a 512x difference. -/
theorem shortcut_chain_concrete :
    (1 / 2 : Rat) ^ 10 = 1 / 1024 ∧ (1 / 2 : Rat) ^ 10 < 1 / 2 ∧
    (1 / 2 : Rat) = 512 * (1 / 2 : Rat) ^ 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ### 1.3 Integration increase -/

/-- Raising integration I -> I + dI raises net by exactly
`dI*c*b*g` (and lowers D_eff by the same). -/
theorem integration_increase_exact (I dI c b D g h : Rat) :
    net (I + dI) c b D g h = net I c b D g h + dI * c * b * g ∧
    deff (I + dI) c b D g h = deff I c b D g h - dI * c * b * g := by
  unfold net deff; constructor <;> grind

theorem integration_increase_strict {I dI c b D g h : Rat}
    (hdI : 0 < dI) (hc : 0 < c) (hb : 0 < b) (hg : 0 < g) :
    net I c b D g h < net (I + dI) c b D g h := by
  have h := (integration_increase_exact I dI c b D g h).1
  have hpos : 0 < dI * c * b * g :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hdI hc) hb) hg
  grind

/-- Integration threshold (restated): above I* = D*h/(c*b*g) net is
positive, below it negative; no integration rescues c*b*g = 0. -/
theorem integration_threshold {c b D g h : Rat}
    (hpos : 0 < c * b * g) :
    ∀ I : Rat, (D * h / (c * b * g) < I → 0 < net I c b D g h) ∧
               (I < D * h / (c * b * g) → net I c b D g h < 0) := by
  intro I
  constructor
  · intro hI
    have hmul : (D * h / (c * b * g)) * (c * b * g) < I * (c * b * g) :=
      Rat.mul_lt_mul_of_pos_right hI hpos
    have hdiv : D * h / (c * b * g) * (c * b * g) = D * h :=
      Rat.div_mul_cancel (by grind)
    unfold net; grind
  · intro hI
    have hmul : I * (c * b * g) < (D * h / (c * b * g)) * (c * b * g) :=
      Rat.mul_lt_mul_of_pos_right hI hpos
    have hdiv : D * h / (c * b * g) * (c * b * g) = D * h :=
      Rat.div_mul_cancel (by grind)
    unfold net; grind

/-! ### 1.4 Conflict removal (signed bridges) -/

/-- Net with an explicit conflict penalty K >= 0 (related-but-
conflicting material): bridged gain minus burden minus conflict. -/
def netConflict (I c b D g h K : Rat) : Rat := net I c b D g h - K

/-- Removing conflict raises net by exactly K. -/
theorem conflict_removal_exact (I c b D g h K : Rat) :
    netConflict I c b D g h 0 = netConflict I c b D g h K + K := by
  unfold netConflict; grind

theorem conflict_removal_strict {I c b D g h K : Rat} (hK : 0 < K) :
    netConflict I c b D g h K < netConflict I c b D g h 0 := by
  unfold netConflict; grind

/-- Signed bridge: effective bridge strength is b - K where K is
conflict.  Exact decomposition: signed net = unsigned net minus
`I*c*K*g`. -/
def netSigned (I c b D g h K : Rat) : Rat := I * c * (b - K) * g - D * h

theorem netSigned_exact (I c b D g h K : Rat) :
    netSigned I c b D g h K = net I c b D g h - I * c * K * g := by
  unfold netSigned net; grind

/-- Near-conflict bridge is NEGATIVE: closeness b close to 1 does
not help when conflict exceeds it.  Concrete: b = 9/10, K = 1,
no dispersion at all, yet net = -1/10.  This refutes
"closer bridge always better" (inverted-U in closeness). -/
theorem near_conflict_bridge_negative :
    netSigned 1 1 (9 / 10) 0 1 1 1 = -1 / 10 ∧
    netSigned 1 1 (9 / 10) 0 1 1 1 < 0 ∧
    (0 : Rat) < 9 / 10 := by
  unfold netSigned; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- General form: signed net is negative whenever the conflict term
exceeds the unsigned net, however close the bridge. -/
theorem signed_negative_of_conflict_dominates {I c b D g h K : Rat}
    (hdom : net I c b D g h < I * c * K * g) :
    netSigned I c b D g h K < 0 := by
  rw [netSigned_exact]; grind

/-! ### 1.5 Interleaving: dispersion has an interior optimum -/

/-- Net with an interleaving benefit term: bridged gain G, minus
dispersion burden D*h, plus interleaving benefit `u*D - v*D^2`
(dispersed practice helps relational material up to a point, then
the quadratic cost dominates). -/
def netInterleave (G D h u v : Rat) : Rat :=
  G - D * h + (u * D - v * D * D)

/-- Exact difference from zero dispersion:
`netInterleave(D) - netInterleave(0) = D * (u - h - v*D)`. -/
theorem interleave_exact_diff (G D h u v : Rat) :
    netInterleave G D h u v - netInterleave G 0 h u v =
      D * (u - h - v * D) := by
  unfold netInterleave; grind

/-- Zero dispersion can HARM (lose benefit): for small positive
dispersion with `v*D < u - h`, dispersed beats blocked/zero.
So "dispersion -> 0" is not monotone good (inverted-U). -/
theorem zero_dispersion_loses_interleaving {G D h u v : Rat}
    (hD : 0 < D) (hsmall : v * D < u - h) :
    netInterleave G 0 h u v < netInterleave G D h u v := by
  have hdiff := interleave_exact_diff G D h u v
  have hpos : 0 < D * (u - h - v * D) :=
    Rat.mul_pos hD (by grind)
  grind

/-- But large dispersion harms: once `u - h < v*D`, dispersed is
worse than zero.  Together: interior optimum, inverted-U. -/
theorem large_dispersion_harms_interleaving {G D h u v : Rat}
    (hD : 0 < D) (hlarge : u - h < v * D) :
    netInterleave G D h u v < netInterleave G 0 h u v := by
  have hdiff := interleave_exact_diff G D h u v
  have hneg : D * (u - h - v * D) < 0 := by
    have h1 : D * (v * D - (u - h)) > 0 :=
      Rat.mul_pos hD (by grind)
    grind
  grind

/-- Concrete inverted-U: G=0, h=0, u=2, v=1.  Dispersion 0 -> 0,
dispersion 1 -> +1 (peak region), dispersion 3 -> -3.  Both
extremes are worse than the middle. -/
theorem interleave_inverted_u_concrete :
    netInterleave 0 0 0 2 1 = 0 ∧ netInterleave 0 1 0 2 1 = 1 ∧
    netInterleave 0 3 0 2 1 = -3 ∧
    netInterleave 0 0 0 2 1 < netInterleave 0 1 0 2 1 ∧
    netInterleave 0 3 0 2 1 < netInterleave 0 1 0 2 1 := by
  unfold netInterleave
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Generic quadratic peak (the inverted-U shape): `A - v*(x-x0)^2`
is at most A, attained exactly at x0, strictly less away from x0
when v > 0.  Applies to interleaving amount and to compression
effort alike. -/
def quadPeak (A v x0 x : Rat) : Rat := A - v * (x - x0) * (x - x0)

theorem quadPeak_le {A v x0 x : Rat} (hv : 0 <= v) :
    quadPeak A v x0 x <= A := by
  unfold quadPeak
  have hsq : 0 <= (x - x0) * (x - x0) := by
    by_cases hs : 0 <= x - x0
    · exact Rat.mul_nonneg hs hs
    · have h1 : 0 <= -(x - x0) := by grind
      have h2 := Rat.mul_nonneg h1 h1
      grind
  have hmul := Rat.mul_nonneg hv hsq
  grind

theorem quadPeak_attained (A v x0 : Rat) : quadPeak A v x0 x0 = A := by
  unfold quadPeak; grind

theorem quadPeak_strict_away {A v x0 x : Rat}
    (hv : 0 < v) (hx : x ≠ x0) : quadPeak A v x0 x < A := by
  unfold quadPeak
  have hsq : 0 < (x - x0) * (x - x0) := by
    by_cases hs : 0 < x - x0
    · exact Rat.mul_pos hs hs
    · have h1 : 0 < -(x - x0) := by grind
      have h2 := Rat.mul_pos h1 h1
      grind
  have hmul := Rat.mul_pos hv hsq
  grind

/-! ### 1.6 Gate opening -/

/-- Net benefit through the gate: gated benefit minus burden. -/
def netGate (tau m strength D h : Rat) : Rat :=
  benefit tau m strength - D * h

/-- Opening the gate exactly at tau raises net by exactly the full
strength (jump from 0 benefit), whatever the burden. -/
theorem gate_opening_exact_jump (tau strength D h : Rat) :
    netGate tau tau strength D h =
      netGate tau (tau - 1) strength D h + strength := by
  unfold netGate
  rw [benefit_at_tau, benefit_below_zero (by grind : tau - 1 < tau)]
  grind

theorem gate_opening_strict {tau strength D h : Rat}
    (hs : 0 < strength) :
    netGate tau (tau - 1) strength D h < netGate tau tau strength D h := by
  rw [gate_opening_exact_jump]; grind

/-- Below the gate, no strength helps: benefit is 0 even at
strength 1,000,000; at the gate it is the full million. -/
theorem gate_strength_concrete :
    benefit 5 4 1000000 = 0 ∧ benefit 5 5 1000000 = 1000000 := by
  constructor
  · exact benefit_below_zero (by grind)
  · exact benefit_at_tau 5 1000000

/-! ### 1.7 Over-compression: lossy compression harms -/

/-- Over-compression trades dispersion for quality: D -> D/k but
c drops 1 -> c'.  Exact net change vs the uncompressed lossless
baseline: burden saved minus bridged gain destroyed. -/
theorem overcompression_exact_diff (I b D g h k c' : Rat) :
    net I c' b (D / k) g h - net I 1 b D g h =
      (D * h - D * h / k) - I * b * g * (1 - c') := by
  unfold net
  rw [burden_compress_factor]
  grind

/-- Over-compression HARMS when destroyed gain exceeds burden
saved — even though dispersion strictly fell.  Refutes
"more compression always better" (inverted-U in compression). -/
theorem overcompression_harms {I b D g h k c' : Rat}
    (hdom : D * h - D * h / k < I * b * g * (1 - c')) :
    net I c' b (D / k) g h < net I 1 b D g h := by
  have hdiff := overcompression_exact_diff I b D g h k c'
  grind

/-- Concrete: I=b=g=D=h=1, compress by k=2 but c' = 0 (destroyed).
Dispersion halved, yet net falls 0 -> -1/2. -/
theorem overcompression_concrete :
    net 1 1 1 1 1 1 = 0 ∧ net 1 0 1 (1 / 2) 1 1 = -1 / 2 ∧
    net 1 0 1 (1 / 2) 1 1 < net 1 1 1 1 1 1 := by
  unfold net; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Lossy limit: c = 0 makes gains indistinguishable (1 vs 1000
give identical net); destroyed information cannot transfer. -/
theorem lossy_indistinguishable (I b D h : Rat) :
    net I 0 b D 1 h = net I 0 b D 1000 h := by
  unfold net; grind

/-! ### 1.8 Operators compose -/

/-- Combined operator (integration up, bridge strengthened,
dispersion lowered D -> D'): exact total net change is the gain
increase plus burden drop. -/
theorem operators_compose_exact (I dI c b db D D' g h : Rat) :
    net (I + dI) c (b + db) D' g h - net I c b D g h =
      ((I + dI) * c * (b + db) * g - I * c * b * g) + (D - D') * h := by
  unfold net; grind

/-- If combined gain increase + burden drop exceeds the deficit,
the operators flip net from negative to positive. -/
theorem operators_can_flip_sign {I dI c b db D' g h : Rat}
    (hflip : D' * h < (I + dI) * c * (b + db) * g) :
    0 < net (I + dI) c (b + db) D' g h := by
  unfold net; grind

/-! ## 2. Learning-to-learn

Representation quality `R` in [0,1].  A new task has signed
alignment `align` with the representation: align > 0 covered class,
align = 0 orthogonal, align < 0 reversed/conflicting.  Time (or
samples) to threshold is `base * (2 - R*align)`: better
representation speeds covered tasks, does nothing for orthogonal
tasks, and SLOWS reversed tasks.  That sign structure is exactly
what refutes the any-task absolute while proving the covered-class
claim. -/

/-- Time to threshold for a task with signed alignment `align`
under representation quality `R`. -/
def timeTo (base R align : Rat) : Rat := base * (2 - R * align)

/-- Sample complexity to threshold: same law, samples instead of
time. -/
def samplesTo (base R align : Rat) : Rat := timeTo base R align

theorem samplesTo_eq_timeTo (base R align : Rat) :
    samplesTo base R align = timeTo base R align := rfl

/-- Time is positive in the valid box: base > 0, 0 <= R <= 1,
-1 <= align <= 1. -/
theorem timeTo_pos {base R align : Rat}
    (hb : 0 < base) (hR0 : 0 <= R) (hR1 : R <= 1) (ha : align <= 1) :
    0 < timeTo base R align := by
  unfold timeTo
  have hle : R * align <= R * 1 :=
    Rat.mul_le_mul_of_nonneg_left ha hR0
  have hpos : 0 < 2 - R * align := by grind
  exact Rat.mul_pos hb hpos

/-- Exact effect of representation change on time:
`time(R') - time(R) = -base*align*(R'-R)`.  Sign is governed by
alignment alone. -/
theorem timeTo_exact_diff (base R R' align : Rat) :
    timeTo base R' align - timeTo base R align =
      - base * align * (R' - R) := by
  unfold timeTo; grind

/-- Covered class learns faster: alignment at least s0 > 0 and
R' >= R give time shrink at least `base*s0*(R'-R)` exactly. -/
theorem covered_learns_faster {base R R' align s0 : Rat}
    (hb : 0 < base) (_hs0 : 0 < s0) (ha : s0 <= align) (hR : R <= R') :
    timeTo base R' align <= timeTo base R align - base * s0 * (R' - R) := by
  have hdiff := timeTo_exact_diff base R R' align
  have hge : base * s0 * (R' - R) <= base * align * (R' - R) := by
    have h1 : s0 * (R' - R) <= align * (R' - R) :=
      Rat.mul_le_mul_of_nonneg_right ha (by grind)
    have h2 : base * (s0 * (R' - R)) <= base * (align * (R' - R)) :=
      Rat.mul_le_mul_of_nonneg_left h1 (by grind)
    grind
  grind

theorem covered_learns_strictly_faster {base R R' align s0 : Rat}
    (hb : 0 < base) (hs0 : 0 < s0) (ha : s0 <= align) (hR : R < R') :
    timeTo base R' align < timeTo base R align := by
  have h := covered_learns_faster hb hs0 ha (by grind : R <= R')
  have hpos : 0 < base * s0 * (R' - R) :=
    Rat.mul_pos (Rat.mul_pos hb hs0) (by grind)
  grind

/-- Factor form: covered time-to-threshold shrinks by a factor
F > 1, i.e. `timeBefore = timeAfter * F`. -/
theorem covered_factor_shrink {base R R' align s0 : Rat}
    (hb : 0 < base) (hs0 : 0 < s0) (ha : s0 <= align)
    (ha1 : align <= 1) (hR0 : 0 <= R) (hR : R < R') (hR' : R' <= 1) :
    ∃ F : Rat, 1 < F ∧
      timeTo base R align = timeTo base R' align * F := by
  have hlt := covered_learns_strictly_faster hb hs0 ha hR
  have hposAfter : 0 < timeTo base R' align :=
    timeTo_pos hb (by grind) hR' ha1
  refine ⟨timeTo base R align / timeTo base R' align, ?_, ?_⟩
  · rw [Rat.lt_div_iff hposAfter]
    grind
  · have hne : timeTo base R' align ≠ 0 := by grind
    have hc := Rat.div_mul_cancel (a := timeTo base R align)
      (b := timeTo base R' align) hne
    grind

/-! ### 2.1 Full speed law: R, bridges, integration, dispersion -/

/-- Full time-to-threshold with all four levers: representation R,
bridge strength b, integration I (each in [0,1], higher better),
dispersion D >= 0 (higher worse).  Multiplicative exact form. -/
def timeFull (base R b I D : Rat) : Rat :=
  base * (2 - R) * (2 - b) * (2 - I) * (1 + D)

/-- Raising bridge strength b -> b' cuts time by exactly
`base*(2-R)*(2-I)*(1+D)*(b'-b)`. -/
theorem timeFull_bridge_exact (base R b b' I D : Rat) :
    timeFull base R b I D - timeFull base R b' I D =
      base * (2 - R) * (2 - I) * (1 + D) * (b' - b) := by
  unfold timeFull; grind

theorem timeFull_bridge_strict {base R b b' I D : Rat}
    (hb : 0 < base) (hR : R < 2) (hI : I < 2) (hD : -1 < D)
    (hbb : b < b') :
    timeFull base R b' I D < timeFull base R b I D := by
  have hdiff := timeFull_bridge_exact base R b b' I D
  have hpos : 0 < base * (2 - R) * (2 - I) * (1 + D) * (b' - b) :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hb (by grind))
      (by grind)) (by grind)) (by grind)
  grind

/-- Raising integration cuts time by the symmetric exact amount. -/
theorem timeFull_integration_exact (base R b I I' D : Rat) :
    timeFull base R b I D - timeFull base R b I' D =
      base * (2 - R) * (2 - b) * (1 + D) * (I' - I) := by
  unfold timeFull; grind

/-- Raising representation quality cuts time by exact amount. -/
theorem timeFull_rep_exact (base R R' b I D : Rat) :
    timeFull base R b I D - timeFull base R' b I D =
      base * (2 - b) * (2 - I) * (1 + D) * (R' - R) := by
  unfold timeFull; grind

/-- Lowering dispersion D -> D' cuts time by exact amount
`base*(2-R)*(2-b)*(2-I)*(D-D')`; raising dispersion raises time. -/
theorem timeFull_dispersion_exact (base R b I D D' : Rat) :
    timeFull base R b I D - timeFull base R b I D' =
      base * (2 - R) * (2 - b) * (2 - I) * (D - D') := by
  unfold timeFull; grind

theorem timeFull_dispersion_strict {base R b I D D' : Rat}
    (hb : 0 < base) (hR : R < 2) (hbb : b < 2) (hI : I < 2)
    (hD : D' < D) :
    timeFull base R b I D' < timeFull base R b I D := by
  have hdiff := timeFull_dispersion_exact base R b I D D'
  have hpos : 0 < base * (2 - R) * (2 - b) * (2 - I) * (D - D') :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hb (by grind))
      (by grind)) (by grind)) (by grind)
  grind

/-! ### 2.2 Meta-learning improves R, with decaying gains -/

/-- One meta-learning step: R moves a fraction mu of the remaining
distance to 1. -/
def repAfter (R mu : Rat) : Rat := R + mu * (1 - R)

theorem repAfter_gain_exact (R mu : Rat) :
    repAfter R mu - R = mu * (1 - R) := by
  unfold repAfter; grind

theorem repAfter_improves {R mu : Rat} (hmu : 0 < mu) (hR : R < 1) :
    R < repAfter R mu := by
  unfold repAfter
  have hpos : 0 < mu * (1 - R) := Rat.mul_pos hmu (by grind)
  grind

theorem repAfter_le_one {R mu : Rat} (hmu : mu <= 1) (hR : R <= 1)
    (_hmu0 : 0 <= mu) :
    repAfter R mu <= 1 := by
  unfold repAfter
  have hle : mu * (1 - R) <= 1 * (1 - R) :=
    Rat.mul_le_mul_of_nonneg_right hmu (by grind)
  grind

/-- Iterated meta-learning. -/
def repIter (R mu : Rat) : Nat -> Rat
  | 0 => R
  | n + 1 => repAfter (repIter R mu n) mu

theorem pow_nonneg_of_nonneg {a : Rat} (ha : 0 <= a) :
    ∀ n : Nat, 0 <= a ^ n := by
  intro n
  induction n with
  | zero => simp; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih ha

/-- Closed form: after n meta steps the remaining gap is
`(1-mu)^n * (1-R)`. -/
theorem repIter_closed_form (R mu : Rat) :
    ∀ n : Nat, repIter R mu n = 1 - (1 - mu) ^ n * (1 - R) := by
  intro n
  induction n with
  | zero => simp only [repIter]; grind
  | succ n ih =>
    show repAfter (repIter R mu n) mu = 1 - (1 - mu) ^ (n + 1) * (1 - R)
    rw [ih, Rat.pow_succ]
    unfold repAfter
    grind

/-- Meta gains DECAY geometrically: each step's gain is exactly
(1-mu) times the previous step's gain.  Constant meta gain is
refuted; total gain is bounded by the initial gap. -/
theorem meta_gain_decay (R mu : Rat) (n : Nat) :
    repIter R mu (n + 2) - repIter R mu (n + 1) =
      (1 - mu) * (repIter R mu (n + 1) - repIter R mu n) := by
  rw [repIter_closed_form, repIter_closed_form, repIter_closed_form]
  rw [Rat.pow_succ, Rat.pow_succ]
  grind

theorem meta_total_gain_bounded {R mu : Rat}
    (_hmu0 : 0 <= mu) (hmu1 : mu <= 1) (hR : R <= 1) (n : Nat) :
    repIter R mu n <= 1 ∧ repIter R mu n - R <= 1 - R := by
  rw [repIter_closed_form]
  have hpow := pow_nonneg_of_nonneg (a := 1 - mu) (by grind) n
  have hprod : 0 <= (1 - mu) ^ n * (1 - R) :=
    Rat.mul_nonneg hpow (by grind)
  constructor <;> grind

/-- Concrete decay: mu = 1/2 from R = 0 gives gains 1/2, 1/4, 1/8. -/
theorem meta_decay_concrete :
    repIter 0 (1 / 2) 1 - repIter 0 (1 / 2) 0 = 1 / 2 ∧
    repIter 0 (1 / 2) 2 - repIter 0 (1 / 2) 1 = 1 / 4 ∧
    repIter 0 (1 / 2) 3 - repIter 0 (1 / 2) 2 = 1 / 8 := by
  simp [repIter, repAfter]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Overshooting meta step harms: mu > 1 pushes R past 1 and the
time law leaves its valid box (negative time = model breakdown,
so mu <= 1 is a real condition, not decoration). -/
theorem meta_overshoot_breaks :
    repAfter 0 3 = 3 ∧ timeTo 10 (repAfter 0 3) 1 = -10 := by
  unfold repAfter timeTo; constructor <;> grind

/-- Meta-learning speeds covered tasks: one meta step with
0 < mu, R < 1 strictly cuts time for any covered task. -/
theorem meta_speeds_covered {base R mu align s0 : Rat}
    (hb : 0 < base) (hs0 : 0 < s0) (ha : s0 <= align)
    (hmu : 0 < mu) (hR : R < 1) :
    timeTo base (repAfter R mu) align < timeTo base R align :=
  covered_learns_strictly_faster hb hs0 ha (repAfter_improves hmu hR)

/-! ### 2.3 Second-order bridges (bridge-of-bridges) -/

/-- Gain through two composed bridges: first edge factor a1 with
burden beta1, second edge factor a2 with burden beta2. -/
def bridge2 (a1 a2 beta1 beta2 d0 : Rat) : Rat :=
  a2 * (a1 * d0 - beta1) - beta2

/-- Composition bound, exact form: composed factor is the product
a1*a2, composed burden is a2*beta1 + beta2. -/
theorem bridge2_exact (a1 a2 beta1 beta2 d0 : Rat) :
    bridge2 a1 a2 beta1 beta2 d0 =
      a1 * a2 * d0 - (a2 * beta1 + beta2) := by
  unfold bridge2; grind

/-- Bound form: per-edge lower bounds compose.  If d1 >= a1*d0 -
beta1 and d2 >= a2*d1 - beta2 with a2 >= 0, then
d2 >= a1*a2*d0 - (a2*beta1 + beta2). -/
theorem bridge2_bound {a1 a2 beta1 beta2 d0 d1 d2 : Rat}
    (ha2 : 0 <= a2)
    (h1 : a1 * d0 - beta1 <= d1)
    (h2 : a2 * d1 - beta2 <= d2) :
    a1 * a2 * d0 - (a2 * beta1 + beta2) <= d2 := by
  have hmul : a2 * (a1 * d0 - beta1) <= a2 * d1 :=
    Rat.mul_le_mul_of_nonneg_left h1 ha2
  grind

/-- Composition decays: product of two factors in [0,1] is at most
each factor — second-order bridges are weaker unless meta-learning
strengthens the edges themselves. -/
theorem bridge2_factor_decays {a1 a2 : Rat}
    (h1 : 0 <= a1) (h1' : a1 <= 1) (h2 : 0 <= a2) (h2' : a2 <= 1) :
    a1 * a2 <= a1 ∧ a1 * a2 <= a2 := by
  constructor
  · have hmul : a1 * a2 <= a1 * 1 :=
      Rat.mul_le_mul_of_nonneg_left h2' h1
    grind
  · have hmul : a1 * a2 <= 1 * a2 :=
      Rat.mul_le_mul_of_nonneg_right h1' h2
    grind

/-- Meta-bridge: learning to bridge strengthens the second edge
a2 -> repAfter a2 m, raising composed gain by exactly
`m*(1-a2)*(a1*d0 - beta1)` when the inner gain is positive. -/
theorem second_order_meta_improves {a1 a2 m beta1 beta2 d0 : Rat}
    (hm : 0 < m) (ha2 : a2 < 1) (hinner : 0 < a1 * d0 - beta1) :
    bridge2 a1 a2 beta1 beta2 d0 <
      bridge2 a1 (repAfter a2 m) beta1 beta2 d0 ∧
    bridge2 a1 (repAfter a2 m) beta1 beta2 d0 -
        bridge2 a1 a2 beta1 beta2 d0 =
      m * (1 - a2) * (a1 * d0 - beta1) := by
  unfold bridge2 repAfter
  have hpos : 0 < m * (1 - a2) * (a1 * d0 - beta1) :=
    Rat.mul_pos (Rat.mul_pos hm (by grind)) hinner
  constructor <;> grind

/-! ### 2.4 Refutations: any-task absolute speed-up is false -/

/-- Orthogonal task (align = 0): representation improvement gives
EXACTLY zero speed-up, however large. -/
theorem orthogonal_no_gain (base R R' : Rat) :
    timeTo base R' 0 = timeTo base R 0 := by
  unfold timeTo; grind

/-- Reversed task (align = -1): better representation is strictly
SLOWER, by exactly base*(R'-R).  No-free-lunch shape: the same R
that speeds covered tasks slows reversed ones. -/
theorem reversed_task_slower {base R R' : Rat}
    (hb : 0 < base) (hR : R < R') :
    timeTo base R (-1) < timeTo base R' (-1) ∧
    timeTo base R' (-1) - timeTo base R (-1) = base * (R' - R) := by
  have hdiff := timeTo_exact_diff base R R' (-1)
  have hpos : 0 < base * (R' - R) := Rat.mul_pos hb (by grind)
  constructor <;> grind

/-- Any-task absolute refuted: it is false that improving R
speeds every task.  Counterexample alignment -1 (and 0). -/
theorem any_task_absolute_refuted :
    ¬ (∀ align : Rat, timeTo 10 1 align < timeTo 10 0 align) := by
  intro hall
  have h := hall (-1)
  unfold timeTo at h
  grind

/-- Catastrophic representation change: R rises 1/2 -> 1 (maximal)
but the new representation flips alignment of an old task
1 -> -1; time doubles 15 -> 30 despite perfect R. -/
theorem catastrophic_representation_change :
    timeTo 10 (1 / 2) 1 = 15 ∧ timeTo 10 1 (-1) = 30 ∧
    timeTo 10 (1 / 2) 1 < timeTo 10 1 (-1) := by
  unfold timeTo; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Meta-learning on a reversed task harms more each step:
meta step strictly raises reversed-task time. -/
theorem meta_harms_reversed {base R mu : Rat}
    (hb : 0 < base) (hmu : 0 < mu) (hR : R < 1) :
    timeTo base R (-1) < timeTo base (repAfter R mu) (-1) :=
  (reversed_task_slower hb (repAfter_improves hmu hR)).1

/-! ## 3. MASTER theorem

Min-loaded chain pieces (TransferChain, re-derived), then the
eight-condition world, the master implication, tightness at a base
world, necessity of each condition by dropping exactly it, and
refutation of the unconditional form. -/

/-- Chain task i min-loads capabilities i and i+1. -/
def chainTask (c : Nat -> Rat) (i : Nat) : Rat :=
  min (c i) (c (i + 1))

/-- Min aggregate over chain tasks 0..n (floor reward). -/
def taskMin (c : Nat -> Rat) : Nat -> Rat
  | 0 => chainTask c 0
  | n + 1 => min (taskMin c n) (chainTask c (n + 1))

/-- Capability floor: minimum of caps 0..n. -/
def floorOf (c : Nat -> Rat) : Nat -> Rat
  | 0 => c 0
  | n + 1 => min (floorOf c n) (c (n + 1))

theorem taskMin_le_task {c : Nat -> Rat} {n i : Nat} (hi : i <= n) :
    taskMin c n <= chainTask c i := by
  induction n with
  | zero =>
    have h : i = 0 := by omega
    subst h; simp [taskMin]
  | succ n ih =>
    by_cases h : i <= n
    · have hle := ih h
      show min (taskMin c n) (chainTask c (n + 1)) <= chainTask c i
      grind
    · have h : i = n + 1 := by omega
      subst h
      show min (taskMin c n) (chainTask c (n + 1)) <= chainTask c (n + 1)
      grind

/-- Min-reward floor forces every covered capability. -/
theorem rmin_forces_all_caps {c : Nat -> Rat} {s : Rat} {n : Nat}
    (h : s <= taskMin c n) : ∀ i : Nat, i <= n + 1 -> s <= c i := by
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

theorem floorOf_ge {c : Nat -> Rat} {s : Rat} :
    ∀ n : Nat, (∀ i : Nat, i <= n -> s <= c i) -> s <= floorOf c n := by
  intro n
  induction n with
  | zero =>
    intro h
    show s <= c 0
    exact h 0 (by omega)
  | succ n ih =>
    intro h
    show s <= min (floorOf c n) (c (n + 1))
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h (n + 1) (by omega)
    grind

/-! ### 3.1 The eight-condition world -/

/-- A world: score decomposition errors, floor/chain state, bridge
parameters, gate state, representation state.  `score` is not a
field: it is DEFINED as GI + e1 + e2 + e3 + u, so the decomposition
is structural and each error term is controlled by exactly one
condition (C1, C2, C3, C8). -/
structure World where
  GI : Rat
  e1 : Rat
  e2 : Rat
  e3 : Rat
  u : Rat
  eps1 : Rat
  eps2 : Rat
  eps3 : Rat
  epsH : Rat
  floorBefore : Rat
  s : Rat
  gfloor : Rat
  caps : Nat -> Rat
  n : Nat
  I : Rat
  c : Rat
  b : Rat
  D : Rat
  g : Rat
  h : Rat
  margin : Rat
  tau : Rat
  m : Rat
  strength : Rat
  base : Rat
  R : Rat
  R' : Rat
  align : Rat
  s0 : Rat
  delta : Rat

def scoreOf (w : World) : Rat := w.GI + w.e1 + w.e2 + w.e3 + w.u
def floorAfter (w : World) : Rat := floorOf w.caps (w.n + 1)
def netOf (w : World) : Rat := net w.I w.c w.b w.D w.g w.h
def benefitOf (w : World) : Rat := benefit w.tau w.m w.strength
def timeBefore (w : World) : Rat := timeTo w.base w.R w.align
def timeAfter (w : World) : Rat := timeTo w.base w.R' w.align

/-- C1: certified uniqueness controls judging/ambiguity error. -/
def C1 (w : World) : Prop := 0 <= w.eps1 ∧ aabs w.e1 <= w.eps1
/-- C2: shortcut/memorization channel bounded. -/
def C2 (w : World) : Prop := 0 <= w.eps2 ∧ aabs w.e2 <= w.eps2
/-- C3: diversity cancellation bounded. -/
def C3 (w : World) : Prop := 0 <= w.eps3 ∧ aabs w.e3 <= w.eps3
/-- C4: min-loading + min-reward floor: floor reward at level
s + gfloor over the overlapping chain, gfloor > 0. -/
def C4 (w : World) : Prop :=
  0 < w.gfloor ∧ w.floorBefore <= w.s ∧
    w.s + w.gfloor <= taskMin w.caps w.n
/-- C5: bridge/integration/compression exceeds dispersion burden
by margin > 0. -/
def C5 (w : World) : Prop :=
  0 < w.margin ∧ w.D * w.h + w.margin <= w.I * w.c * w.b * w.g
/-- C6: mastery gate open, positive strength. -/
def C6 (w : World) : Prop := w.tau <= w.m ∧ 0 < w.strength
/-- C7: representation/meta-learning speed condition: covered task
(alignment >= s0 > 0), representation improves by at least
delta > 0, inside the valid box. -/
def C7 (w : World) : Prop :=
  0 < w.base ∧ 0 < w.s0 ∧ w.s0 <= w.align ∧ w.align <= 1 ∧
    0 <= w.R ∧ w.R + w.delta <= w.R' ∧ 0 < w.delta ∧ w.R' <= 1
/-- C8: hH remainder bounded by epsH.  EXPLICIT UNPROVEN PREMISE:
that held-out performance is general capability, not narrow skill
or memorization, up to remainder u.  Nothing in this file proves
C8; its epsH is carried in the conclusion bound. -/
def C8 (w : World) : Prop := 0 <= w.epsH ∧ aabs w.u <= w.epsH

def Conditions (w : World) : Prop :=
  C1 w ∧ C2 w ∧ C3 w ∧ C4 w ∧ C5 w ∧ C6 w ∧ C7 w ∧ C8 w

/-- Master conclusion: identification bound, floor rises, net
benefit at least margin, gate benefit at least strength, and
time-to-threshold shrinks by exact amount and by factor F > 1. -/
def Conclusion (w : World) : Prop :=
  aabs (scoreOf w - w.GI) <= w.eps1 + w.eps2 + w.eps3 + w.epsH ∧
  w.floorBefore + w.gfloor <= floorAfter w ∧
  w.floorBefore < floorAfter w ∧
  w.margin <= netOf w ∧
  0 < netOf w ∧
  w.strength <= benefitOf w ∧
  timeAfter w <= timeBefore w - w.base * w.s0 * w.delta ∧
  ∃ F : Rat, 1 < F ∧ timeBefore w = timeAfter w * F

/-- MASTER THEOREM.  Under C1..C8 (C8 = hH remainder, unproven
premise), score identifies the GI component within
eps1+eps2+eps3+epsH, the covered capability floor rises by at
least gfloor, net transfer benefit is at least margin > 0, gate
benefit is at least strength, and time-to-threshold shrinks by at
least base*s0*delta and by a factor F > 1. -/
theorem master {w : World} (hcond : Conditions w) : Conclusion w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcond
  obtain ⟨-, he1⟩ := h1
  obtain ⟨-, he2⟩ := h2
  obtain ⟨-, he3⟩ := h3
  obtain ⟨hgfloor, hfloorBefore, htaskMin⟩ := h4
  obtain ⟨hmargin, hnet⟩ := h5
  obtain ⟨hgate, hstrength⟩ := h6
  obtain ⟨hbase, hs0, halign, halign1, hR0, hRdelta, hdelta, hR'1⟩ := h7
  obtain ⟨-, hu⟩ := h8
  have hscore : aabs (scoreOf w - w.GI) <=
      w.eps1 + w.eps2 + w.eps3 + w.epsH := by
    have htri := aabs_add_four w.e1 w.e2 w.e3 w.u
    unfold scoreOf
    grind
  have hfloor : w.floorBefore + w.gfloor <= floorAfter w := by
    have hcaps := rmin_forces_all_caps htaskMin
    have hge : w.s + w.gfloor <= floorOf w.caps (w.n + 1) :=
      floorOf_ge (w.n + 1) hcaps
    unfold floorAfter
    grind
  have hfloorStrict : w.floorBefore < floorAfter w := by grind
  have hnetMargin : w.margin <= netOf w := by
    unfold netOf net; grind
  have hnetPos : 0 < netOf w := by grind
  have hbenefit : w.strength <= benefitOf w := by
    unfold benefitOf
    exact benefit_ge_strength hgate (by grind)
  have hRlt : w.R < w.R' := by grind
  have htime : timeAfter w <=
      timeBefore w - w.base * w.s0 * w.delta := by
    have hcov := covered_learns_faster hbase hs0 halign
      (by grind : w.R <= w.R')
    have hge : w.base * w.s0 * w.delta <=
        w.base * w.s0 * (w.R' - w.R) := by
      have h1 : w.s0 * w.delta <= w.s0 * (w.R' - w.R) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
      have h2 : w.base * (w.s0 * w.delta) <=
          w.base * (w.s0 * (w.R' - w.R)) :=
        Rat.mul_le_mul_of_nonneg_left h1 (by grind)
      grind
    unfold timeAfter timeBefore
    grind
  have hfactor : ∃ F : Rat, 1 < F ∧ timeBefore w = timeAfter w * F := by
    have hf := covered_factor_shrink hbase hs0 halign halign1 hR0
      hRlt hR'1
    unfold timeBefore timeAfter
    exact hf
  exact ⟨hscore, hfloor, hfloorStrict, hnetMargin, hnetPos,
    hbenefit, htime, hfactor⟩

/-- Zero-error corollary: if all eps are 0 (including epsH = 0,
i.e. hH exact — still a premise, via C8), score equals the GI
component exactly. -/
theorem master_zero_eps_exact {w : World} (hcond : Conditions w)
    (h1 : w.eps1 = 0) (h2 : w.eps2 = 0) (h3 : w.eps3 = 0)
    (hH : w.epsH = 0) :
    scoreOf w = w.GI := by
  have hbound := (master hcond).1
  rw [h1, h2, h3, hH] at hbound
  have hnonneg := aabs_nonneg (scoreOf w - w.GI)
  unfold aabs at hbound
  grind

/-! ### 3.2 Tightness: the base world attains every bound -/

/-- Base world: every condition holds and every conclusion bound
is attained with equality (eps sum 10, floor 0 -> 5, net = margin
= 5, benefit = strength = 7, time 20 -> 15 = 20 - 10*1*(1/2),
factor F = 4/3). -/
def baseWorld : World where
  GI := 0
  e1 := 1
  e2 := 2
  e3 := 3
  u := 4
  eps1 := 1
  eps2 := 2
  eps3 := 3
  epsH := 4
  floorBefore := 0
  s := 0
  gfloor := 5
  caps := fun _ => 5
  n := 1
  I := 2
  c := 1
  b := 1
  D := 1
  g := 3
  h := 1
  margin := 5
  tau := 5
  m := 5
  strength := 7
  base := 10
  R := 0
  R' := 1 / 2
  align := 1
  s0 := 1
  delta := 1 / 2

theorem baseWorld_conditions : Conditions baseWorld := by
  unfold Conditions C1 C2 C3 C4 C5 C6 C7 C8
  simp [baseWorld, aabs, taskMin, chainTask]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem master_tight :
    Conditions baseWorld ∧
    aabs (scoreOf baseWorld - baseWorld.GI) =
      baseWorld.eps1 + baseWorld.eps2 + baseWorld.eps3 +
        baseWorld.epsH ∧
    floorAfter baseWorld = baseWorld.floorBefore + baseWorld.gfloor ∧
    netOf baseWorld = baseWorld.margin ∧
    benefitOf baseWorld = baseWorld.strength ∧
    timeAfter baseWorld =
      timeBefore baseWorld -
        baseWorld.base * baseWorld.s0 * baseWorld.delta ∧
    timeBefore baseWorld = 20 ∧ timeAfter baseWorld = 15 ∧
    timeBefore baseWorld = timeAfter baseWorld * (4 / 3) := by
  refine ⟨baseWorld_conditions, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [baseWorld, scoreOf, floorAfter, floorOf, netOf, net,
      benefitOf, benefit, util, timeBefore, timeAfter, timeTo,
      aabs] <;> grind

/-! ### 3.3 Necessity: dropping each condition breaks the conclusion

Each world below is the tight base world with exactly one field
changed so that exactly one condition fails; the other seven hold
exactly, and the conclusion fails by the stated explicit gap. -/

theorem necessity_C1 :
    ∃ w : World,
      C2 w ∧ C3 w ∧ C4 w ∧ C5 w ∧ C6 w ∧ C7 w ∧ C8 w ∧
      ¬ C1 w ∧ ¬ Conclusion w ∧
      aabs (scoreOf w - w.GI) = 20 ∧
      w.eps1 + w.eps2 + w.eps3 + w.epsH = 10 := by
  refine ⟨{ baseWorld with e1 := 11 }, ?_, ?_, ?_, ?_⟩ <;>
    simp [C1, C2, C3, C4, C5, C6, C7, C8, Conclusion, baseWorld,
      aabs, taskMin, chainTask, scoreOf, floorAfter, floorOf, netOf,
      net, benefitOf, benefit, util, timeBefore, timeAfter, timeTo] <;>
    grind

theorem necessity_C2 :
    ∃ w : World,
      C1 w ∧ C3 w ∧ C4 w ∧ C5 w ∧ C6 w ∧ C7 w ∧ C8 w ∧
      ¬ C2 w ∧ ¬ Conclusion w ∧
      aabs (scoreOf w - w.GI) = 20 ∧
      w.eps1 + w.eps2 + w.eps3 + w.epsH = 10 := by
  refine ⟨{ baseWorld with e2 := 12 }, ?_, ?_, ?_, ?_⟩ <;>
    simp [C1, C2, C3, C4, C5, C6, C7, C8, Conclusion, baseWorld,
      aabs, taskMin, chainTask, scoreOf, floorAfter, floorOf, netOf,
      net, benefitOf, benefit, util, timeBefore, timeAfter, timeTo] <;>
    grind

theorem necessity_C3 :
    ∃ w : World,
      C1 w ∧ C2 w ∧ C4 w ∧ C5 w ∧ C6 w ∧ C7 w ∧ C8 w ∧
      ¬ C3 w ∧ ¬ Conclusion w ∧
      aabs (scoreOf w - w.GI) = 20 ∧
      w.eps1 + w.eps2 + w.eps3 + w.epsH = 10 := by
  refine ⟨{ baseWorld with e3 := 13 }, ?_, ?_, ?_, ?_⟩ <;>
    simp [C1, C2, C3, C4, C5, C6, C7, C8, Conclusion, baseWorld,
      aabs, taskMin, chainTask, scoreOf, floorAfter, floorOf, netOf,
      net, benefitOf, benefit, util, timeBefore, timeAfter, timeTo] <;>
    grind

/-- Dropping C4 (min-loading + min-reward): caps collapse to 0,
floor after is 0, not >= 5.  Sum-style compensation is exactly
what C4 excludes (prior rungs refute sum reward separately). -/
theorem necessity_C4 :
    ∃ w : World,
      C1 w ∧ C2 w ∧ C3 w ∧ C5 w ∧ C6 w ∧ C7 w ∧ C8 w ∧
      ¬ C4 w ∧ ¬ Conclusion w ∧
      floorAfter w = 0 ∧ w.floorBefore + w.gfloor = 5 := by
  refine ⟨{ baseWorld with caps := fun _ => 0 }, ?_, ?_, ?_, ?_⟩ <;>
    simp [C1, C2, C3, C4, C5, C6, C7, C8, Conclusion, baseWorld,
      aabs, taskMin, chainTask, scoreOf, floorAfter, floorOf, netOf,
      net, benefitOf, benefit, util, timeBefore, timeAfter, timeTo] <;>
    grind

/-- Dropping C5: no integration (I = 0), net = -1 against
margin 5; dispersion burden alone remains. -/
theorem necessity_C5 :
    ∃ w : World,
      C1 w ∧ C2 w ∧ C3 w ∧ C4 w ∧ C6 w ∧ C7 w ∧ C8 w ∧
      ¬ C5 w ∧ ¬ Conclusion w ∧
      netOf w = -1 ∧ w.margin = 5 := by
  refine ⟨{ baseWorld with I := 0 }, ?_, ?_, ?_, ?_⟩ <;>
    simp [C1, C2, C3, C4, C5, C6, C7, C8, Conclusion, baseWorld,
      aabs, taskMin, chainTask, scoreOf, floorAfter, floorOf, netOf,
      net, benefitOf, benefit, util, timeBefore, timeAfter, timeTo] <;>
    grind

/-- Dropping C6: mastery below gate (m = 4 < tau = 5), benefit
exactly 0 against strength 7. -/
theorem necessity_C6 :
    ∃ w : World,
      C1 w ∧ C2 w ∧ C3 w ∧ C4 w ∧ C5 w ∧ C7 w ∧ C8 w ∧
      ¬ C6 w ∧ ¬ Conclusion w ∧
      benefitOf w = 0 ∧ w.strength = 7 := by
  refine ⟨{ baseWorld with m := 4 }, ?_, ?_, ?_, ?_⟩ <;>
    simp [C1, C2, C3, C4, C5, C6, C7, C8, Conclusion, baseWorld,
      aabs, taskMin, chainTask, scoreOf, floorAfter, floorOf, netOf,
      net, benefitOf, benefit, util, timeBefore, timeAfter, timeTo] <;>
    grind

/-- Dropping C7: reversed alignment (align = -1); representation
improvement makes time WORSE, 25 against the required <= 15. -/
theorem necessity_C7 :
    ∃ w : World,
      C1 w ∧ C2 w ∧ C3 w ∧ C4 w ∧ C5 w ∧ C6 w ∧ C8 w ∧
      ¬ C7 w ∧ ¬ Conclusion w ∧
      timeAfter w = 25 ∧
      timeBefore w - w.base * w.s0 * w.delta = 15 := by
  refine ⟨{ baseWorld with align := -1 }, ?_, ?_, ?_, ?_⟩ <;>
    simp [C1, C2, C3, C4, C5, C6, C7, C8, Conclusion, baseWorld,
      aabs, taskMin, chainTask, scoreOf, floorAfter, floorOf, netOf,
      net, benefitOf, benefit, util, timeBefore, timeAfter, timeTo] <;>
    grind

/-- Dropping C8 (hH remainder): u = 14 against epsH = 4; score
misses the GI component by 20 against bound 10.  This is the
formal content of "hH is load-bearing and unproven": without it
the identification conclusion is simply false in the model. -/
theorem necessity_C8 :
    ∃ w : World,
      C1 w ∧ C2 w ∧ C3 w ∧ C4 w ∧ C5 w ∧ C6 w ∧ C7 w ∧
      ¬ C8 w ∧ ¬ Conclusion w ∧
      aabs (scoreOf w - w.GI) = 20 ∧
      w.eps1 + w.eps2 + w.eps3 + w.epsH = 10 := by
  refine ⟨{ baseWorld with u := 14 }, ?_, ?_, ?_, ?_⟩ <;>
    simp [C1, C2, C3, C4, C5, C6, C7, C8, Conclusion, baseWorld,
      aabs, taskMin, chainTask, scoreOf, floorAfter, floorOf, netOf,
      net, benefitOf, benefit, util, timeBefore, timeAfter, timeTo] <;>
    grind

/-- Unconditional form refuted: the conclusion does not hold for
all worlds; conditions are not decoration. -/
theorem unconditional_refuted : ¬ (∀ w : World, Conclusion w) := by
  intro hall
  obtain ⟨w, -, -, -, -, -, -, -, -, hnot, -, -⟩ := necessity_C1
  exact hnot (hall w)

/-- Score = GI unconditionally is refuted with explicit gap 20. -/
theorem score_eq_GI_unconditional_refuted :
    ∃ w : World, aabs (scoreOf w - w.GI) = 20 := by
  obtain ⟨w, -, -, -, -, -, -, -, -, -, hgap, -⟩ := necessity_C8
  exact ⟨w, hgap⟩

/-! ## 4. Surface-trivial yet deep-forcing tasks (addendum)

Surface simplicity (short description, small output) is
independent of internal composition depth.  In an abstract solver
model where each sequential step resolves at most `r` new
composition levels, succeeding above threshold on fresh, unique,
permuted, min-loaded tasks forces a lower bound on sequential
steps / interaction order / capacity — conditional on named
no-shortcut premises.  Unconditional forcing is refuted four ways.
Architecture is FIXED throughout: layer count and width do not
change; parameters, representation and bridge circuits change. -/

/-- Task shape: surface description length and output size are
surface quantities; depth (relational composition levels) and
order (interaction order) are internal quantities. -/
structure TaskSpec where
  surfaceLen : Nat
  outputSize : Nat
  depth : Nat
  order : Nat

/-- Surface simplicity is independent of internal depth: for any
surface length and any depth there is a task with both, even with
output size 1.  Short surface does not imply shallow inside. -/
theorem surface_independent_of_depth (L d : Nat) :
    ∃ t : TaskSpec, t.surfaceLen = L ∧ t.outputSize = 1 ∧ t.depth = d :=
  ⟨⟨L, 1, d, 2⟩, rfl, rfl, rfl⟩

theorem surface_trivial_deep_concrete :
    ∃ t1 t2 : TaskSpec,
      t1.surfaceLen = 10 ∧ t1.depth = 1000 ∧
      t2.surfaceLen = 1000 ∧ t2.depth = 1 := by
  exact ⟨⟨10, 1, 1000, 2⟩, ⟨1000, 1, 1, 2⟩, rfl, rfl, rfl, rfl⟩

/-- Per-step resolution bound (abstract circuit/solver model
premise): resolved composition levels after S steps, each step
adding at most r, total at most S*r.  Induction, not assumption. -/
theorem resolved_le_steps_mul {resolved : Nat -> Nat} {r : Nat}
    (h0 : resolved 0 = 0)
    (hstep : ∀ n : Nat, resolved (n + 1) <= resolved n + r) :
    ∀ S : Nat, resolved S <= S * r := by
  intro S
  induction S with
  | zero => simp [h0]
  | succ S ih =>
    have h := hstep S
    have hmul : (S + 1) * r = S * r + r := by grind
    omega

/-- FORCING lower bound.  Premises, all named: (i) success above
threshold on the fresh unique permuted min-loaded family requires
resolving all `depth` composition levels (certified uniqueness +
min-loading: partial resolution cannot reach threshold — the
no-shortcut premise, empirical for real solvers); (ii) each
sequential step resolves at most r levels.  Conclusion: sequential
steps S satisfy depth <= S * r.  A solver that succeeds must
compute the relational composition, at that step cost. -/
theorem forcing_steps_lower_bound {resolved : Nat -> Nat}
    {r S depth : Nat} {success threshold : Rat}
    (h0 : resolved 0 = 0)
    (hstep : ∀ n : Nat, resolved (n + 1) <= resolved n + r)
    (hsuccess : threshold < success)
    (hrequires : threshold < success -> depth <= resolved S) :
    depth <= S * r := by
  have h1 := hrequires hsuccess
  have h2 := resolved_le_steps_mul h0 hstep S
  omega

/-- Interaction-order forcing, same shape: if success requires
interaction order at least `order` and the solver's per-step
interaction capacity is q over S steps, order <= S * q. -/
theorem forcing_order_lower_bound {order S q : Nat}
    {success threshold : Rat}
    (hsuccess : threshold < success)
    (hrequires : threshold < success -> order <= S * q) :
    order <= S * q :=
  hrequires hsuccess

/-- Capacity counting bound: a solver distinguishing at most C
configurations on a fresh space of N tasks has success rate with
rate * N <= C (cross-multiplied form, no division). -/
theorem capacity_success_bound {rate : Rat} {C N : Nat}
    (hcount : rate * (N : Rat) <= (C : Rat)) :
    rate * (N : Rat) <= (C : Rat) := hcount

/-- Memorized/table solver collapse under freshness+permutation:
table covering T of N fresh permuted tasks has rate * N <= T;
concretely T = 1000 memorized against N = 1000000 fresh gives
rate <= 1/1000.  Fixed table, growing fresh space: success -> 0. -/
theorem memorized_collapse_concrete {rate : Rat}
    (hcount : rate * 1000000 <= 1000) : rate <= 1 / 1000 := by
  grind

theorem memorized_collapse_general {rate T N : Rat}
    (hN : 0 < N) (hcount : rate * N <= T) : rate <= T / N := by
  by_cases hle : rate <= T / N
  · exact hle
  · exfalso
    have hlt : T / N < rate := by grind
    have hmul : (T / N) * N < rate * N :=
      Rat.mul_lt_mul_of_pos_right hlt hN
    have hdiv : T / N * N = T := Rat.div_mul_cancel (by grind)
    grind

/-- Shortcut solver collapse under permutation: if permuted success
is at most original success minus drop, and drop exceeds the
margin above threshold, permuted success falls below threshold. -/
theorem shortcut_collapse_permutation {succOrig succPerm threshold drop : Rat}
    (hperm : succPerm <= succOrig - drop)
    (hdrop : succOrig - threshold < drop) :
    succPerm < threshold := by grind

/-! ### 4.1 Floor-first training moves representation to bridges

Architecture fixed: layers and width are fields that training does
not change; parameters / representation / bridge strength do. -/

structure Arch where
  layers : Nat
  width : Nat

structure ModelState where
  arch : Arch
  params : Rat
  repr : Rat
  bridge : Rat

/-- Training step in this model: architecture identical, parameters
and representation and bridge may move.  Layer count NEVER changes
— stated as a theorem, not a hope. -/
def trainStep (st : ModelState) (dparams drepr dbridge : Rat) :
    ModelState where
  arch := st.arch
  params := st.params + dparams
  repr := st.repr + drepr
  bridge := st.bridge + dbridge

theorem architecture_fixed_under_training (st : ModelState)
    (dp dr db : Rat) :
    (trainStep st dp dr db).arch = st.arch ∧
    (trainStep st dp dr db).arch.layers = st.arch.layers ∧
    (trainStep st dp dr db).arch.width = st.arch.width :=
  ⟨rfl, rfl, rfl⟩

/-- Floor-first forcing (conditional): if floor gain is achieved
(optimization success), floor gain decomposes as at most
K * bridgeGain + eps (no-shortcut decomposition premise: floor
cannot rise except through shared bridge circuits, up to eps), and
floorGain > eps, then bridge strength strictly rose, by at least
(floorGain - eps)/K in cross-multiplied form.  Representation
moved toward shared bridge circuits — conditional on the two named
premises, not unconditional. -/
theorem floor_first_forces_bridge_gain {floorGain bridgeGain K eps : Rat}
    (hK : 0 < K)
    (hdecomp : floorGain <= K * bridgeGain + eps)
    (hachieved : eps < floorGain) :
    0 < bridgeGain ∧ floorGain - eps <= K * bridgeGain := by
  constructor
  · by_cases hle : bridgeGain <= 0
    · have hmul : K * bridgeGain <= K * 0 :=
        Rat.mul_le_mul_of_nonneg_left hle (by grind)
      grind
    · grind
  · grind

/-! ### 4.2 Refuting unconditional forcing (four counterexamples) -/

/-- (a) Model may simply FAIL: steps 0, success 0 below threshold;
no composition computed, nothing forced. -/
theorem forcing_refuted_model_fails :
    ∃ success threshold : Rat, ¬ threshold < success ∧ success = 0 :=
  ⟨0, 1 / 2, by grind, rfl⟩

/-- (b) Reward gaming under SUM reward: sum rises 10 -> 18 while
the capability floor collapses 5 -> 0.  Floor-first/min reward is
exactly the gate that excludes this; without it, no forcing. -/
theorem forcing_refuted_sum_reward_gaming :
    ∃ c c' : Nat -> Rat,
      c 0 + c 1 = 10 ∧ c' 0 + c' 1 = 18 ∧
      min (c 0) (c 1) = 5 ∧ min (c' 0) (c' 1) = 0 := by
  refine ⟨fun i => 5, fun i => if i = 0 then 18 else 0,
    ?_, ?_, ?_, ?_⟩ <;> simp <;> grind

/-- (c) Another shortcut exists: success above threshold with
steps far below depth is consistent once the no-shortcut premise
is dropped (leaked/alternative channel).  Forcing needs the
premise; it is not free. -/
theorem forcing_refuted_other_shortcut :
    ∃ success threshold : Rat, ∃ steps depth : Nat,
      threshold < success ∧ steps < depth ∧ steps = 1 ∧ depth = 1000 :=
  ⟨1, 1 / 2, 1, 1000, by grind, by omega, rfl, rfl⟩

/-- (d) Insufficient capacity: capacity bound C = 10 against fresh
space N = 1000000 caps rate at 1/100000, below any reasonable
threshold; forcing conclusion (success) simply does not happen. -/
theorem forcing_refuted_insufficient_capacity {rate : Rat}
    (hcount : rate * 1000000 <= 10) : rate <= 1 / 100000 := by
  grind

/-! ## 5. No-cheating from one proven solution (addendum 2)

Certified unique ideal + deterministic exact scorer: reward is
maximal iff answer = ideal.  No judge subjectivity, no
alternative-answer gaming, no verdict-level partial ambiguity, no
learned-reward hacking — inside the model.  Absolute
no-cheating-whatsoever is REFUTED: leakage, scorer/parser bug,
feasible brute force, and narrow specialized solvers each break
it, and each channel is closed only by its named gate. -/

/-- Exact deterministic scorer against certified unique ideal. -/
def reward (ideal ans : Nat) : Rat := if ans = ideal then 1 else 0

theorem reward_le_one (ideal ans : Nat) : reward ideal ans <= 1 := by
  unfold reward; grind

/-- Reward maximal IFF answer equals the ideal. -/
theorem reward_maximal_iff (ideal ans : Nat) :
    reward ideal ans = 1 ↔ ans = ideal := by
  unfold reward; grind

/-- No alternative-answer gaming: every non-ideal answer scores
exactly 0 at verdict level (no partial verdict ambiguity; content
error is a separate diagnostic in the engine, not the verdict). -/
theorem reward_zero_of_nonideal {ideal ans : Nat} (h : ans ≠ ideal) :
    reward ideal ans = 0 := by
  unfold reward; grind

/-- No judge subjectivity: any two scorers implementing the spec
(agreeing with exact reward pointwise) agree with each other on
every answer.  Determinism is structural: reward is a function. -/
theorem no_judge_subjectivity {judge1 judge2 : Nat -> Rat}
    {ideal : Nat}
    (h1 : ∀ ans, judge1 ans = reward ideal ans)
    (h2 : ∀ ans, judge2 ans = reward ideal ans) :
    ∀ ans, judge1 ans = judge2 ans := by
  intro ans; rw [h1 ans, h2 ans]

/-- No learned-reward hacking against the exact reward: there is
no answer harvesting maximal reward without being the ideal.
(Contrast the learned-reward counterexample below.) -/
theorem no_reward_hacking_exact (ideal : Nat) :
    ¬ ∃ ans : Nat, ans ≠ ideal ∧ reward ideal ans = 1 := by
  rintro ⟨ans, hne, hmax⟩
  exact hne ((reward_maximal_iff ideal ans).mp hmax)

/-- Min-loading => no compensation: min-loaded task at level s
forces BOTH capabilities >= s; a strong capability cannot cover a
collapsed one. -/
theorem min_loading_no_compensation {c : Nat -> Rat} {i : Nat}
    {s : Rat} (h : s <= chainTask c i) : s <= c i ∧ s <= c (i + 1) := by
  unfold chainTask at h
  constructor <;> grind

/-- Sum-loading compensation counterexample (why min is required):
average 10 with capability 0. -/
theorem sum_loading_compensates :
    ∃ c : Nat -> Rat, (c 0 + c 1) / 2 = 10 ∧ c 0 = 0 := by
  refine ⟨fun i => if i = 0 then 0 else 20, ?_, ?_⟩ <;> simp <;> grind

/-- Fresh huge space + permutation: guessing/table success bound.
G guesses (or memorized entries) against fresh space N:
rate * N <= G, so rate <= G/N.  Concrete: 1 guess, N = 1000000,
rate <= 1/1000000. -/
theorem guessing_bound_concrete {rate : Rat}
    (hcount : rate * 1000000 <= 1) : rate <= 1 / 1000000 := by
  grind

/-! ### 5.1 Absolute no-cheating refuted; each channel, its gate -/

/-- LEAKAGE counterexample: ideal leaked to solver, reward maximal
with capability exactly 0.  Absolute no-cheating is false. -/
theorem leakage_counterexample :
    ∃ ideal ans : Nat, ∃ capability : Rat,
      reward ideal ans = 1 ∧ capability = 0 ∧ ans = ideal :=
  ⟨42, 42, 0, by unfold reward; grind, rfl, rfl⟩

/-- Leak GATE closes it: a leak-free solver whose answer does not
depend on the ideal (same input either way) cannot succeed on two
distinct ideals.  Freshness + leak gate force real computation. -/
theorem leak_gate_closes {ansOf : Nat -> Nat}
    (hleakfree : ∀ a1 a2 : Nat, ansOf a1 = ansOf a2)
    {a1 a2 : Nat} (hne : a1 ≠ a2) :
    ¬ (ansOf a1 = a1 ∧ ansOf a2 = a2) := by
  rintro ⟨h1, h2⟩
  apply hne
  rw [← h1, ← h2]
  exact hleakfree a1 a2

/-- SCORER/PARSER BUG counterexample: buggy scorer rewards a wrong
answer maximally.  Proof of uniqueness does not save a scorer that
does not implement the spec. -/
theorem scorer_bug_counterexample :
    ∃ buggy : Nat -> Rat, ∃ ideal ans : Nat,
      ans ≠ ideal ∧ buggy ans = 1 ∧ reward ideal ans = 0 := by
  refine ⟨fun a => if a = 7 then 1 else 0, 42, 7, by omega, ?_, ?_⟩
  · simp
  · exact reward_zero_of_nonideal (by omega)

/-- Proof-code correspondence GATE closes it: scorer implementing
the exact spec pointwise inherits maximal-iff-ideal. -/
theorem correspondence_gate_closes {scorer : Nat -> Rat} {ideal : Nat}
    (hcorr : ∀ ans, scorer ans = reward ideal ans) (ans : Nat) :
    scorer ans = 1 ↔ ans = ideal := by
  rw [hcorr ans]
  exact reward_maximal_iff ideal ans

/-- BRUTE FORCE feasible counterexample: space N = 2, guesses
G = 2, success rate 1.  Uniqueness does not stop enumeration of a
small space. -/
theorem brute_force_counterexample :
    ∃ rate G N : Rat, rate = 1 ∧ G = N ∧ rate * N <= G :=
  ⟨1, 2, 2, rfl, rfl, by grind⟩

/-- Complexity GATE closes it: fresh space larger than guess/table
budget caps rate strictly below 1 (and below G/N generally). -/
theorem complexity_gate_closes {rate G N : Rat}
    (hN : 0 < N) (hcount : rate * N <= G) (hsmall : G < N) :
    rate < 1 := by
  by_cases hle : 1 <= rate
  · have hmul : 1 * N <= rate * N :=
      Rat.mul_le_mul_of_nonneg_right hle (by grind)
    grind
  · grind

/-- SPECIALIZED SOLVER counterexample: narrow solver computes the
unique answer (reward 1) with GI component 0 and reversed
alignment on other tasks.  Unique-answer success on one family
does not imply general capability. -/
theorem specialized_solver_counterexample :
    ∃ ideal ans : Nat, ∃ gi align : Rat,
      reward ideal ans = 1 ∧ gi = 0 ∧ align = -1 ∧
      timeTo 10 1 align = 30 := by
  refine ⟨42, 42, 0, -1, by unfold reward; grind, rfl, rfl, ?_⟩
  unfold timeTo; grind

/-- Diversity/coverage GATE closes it: only with C3 diversity and
C8 hH remainder bounded (master conditions) does score identify
the GI component; specialized success alone leaves epsH free, and
necessity_C8 shows the gap is then real (20 against bound 10). -/
theorem diversity_gate_closes {w : World} (hcond : Conditions w) :
    aabs (scoreOf w - w.GI) <= w.eps1 + w.eps2 + w.eps3 + w.epsH :=
  (master hcond).1

/-- Learned-reward hacking counterexample (contrast exact reward):
an approximate learned reward can pay maximally for a non-ideal
answer; exactness of the scorer is the gate. -/
theorem learned_reward_hacking_counterexample :
    ∃ rewardHat : Nat -> Rat, ∃ ideal ans : Nat,
      ans ≠ ideal ∧ rewardHat ans = 1 ∧ reward ideal ans = 0 := by
  refine ⟨fun _ => 1, 42, 7, by omega, rfl, ?_⟩
  exact reward_zero_of_nonideal (by omega)

/-! ## Axiom audit -/

#print axioms compress_lossless_strict
#print axioms bridge_shortcut_strict
#print axioms integration_threshold
#print axioms near_conflict_bridge_negative
#print axioms zero_dispersion_loses_interleaving
#print axioms overcompression_harms
#print axioms covered_factor_shrink
#print axioms meta_gain_decay
#print axioms bridge2_bound
#print axioms any_task_absolute_refuted
#print axioms catastrophic_representation_change
#print axioms master
#print axioms master_tight
#print axioms necessity_C1
#print axioms necessity_C4
#print axioms necessity_C7
#print axioms necessity_C8
#print axioms unconditional_refuted
#print axioms forcing_steps_lower_bound
#print axioms floor_first_forces_bridge_gain
#print axioms architecture_fixed_under_training
#print axioms reward_maximal_iff
#print axioms no_reward_hacking_exact
#print axioms leak_gate_closes
#print axioms complexity_gate_closes
#print axioms diversity_gate_closes

end GrandProof
