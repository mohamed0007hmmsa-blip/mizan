/-
  INTEGRATED INTO PRODUCT 2026-12-21 (heartbeat rung 23:16 Cairo, team A).
  Provenance: copied verbatim below this header from the isolated file
  ~/workspace/mizan-transformer-processor-20261221/lean/TransformerProcessor.lean
  (source SHA-256 5419948f085f09dad96c0b0c390e063b546f66773439a40d618aa7b42e0eddfb).
  Reason: 12 cited theorems in proof-map/premise-registry.json.
  Integration proves only that this file is now in the product corpus
  and compiles there; it does not prove any premise true of a real
  model, and it does not prove Rust code equals this Lean model.
-/
/-
  Transformer-as-processor theory (Mohamed, 2026-12-21) — Team A (Lean).

  WHAT THIS FILE IS
  -----------------
  A formalization, in an ABSTRACT model, of four claims:

  1. Weak-signal emergence: a single coordinate / an additive-only model
     (sum of per-coordinate functions, no interaction term) cannot compute
     XOR; one interaction (product) term can.  Computation lives in the
     interaction, not in any single unit alone.
  2. A Transformer executes algorithms across layers:
       layer            = one instruction step
       depth            = number of sequential steps
       width / heads    = parallel lanes (bounded per-layer progress)
       attention        = routing / memory access (part of the step)
       MLP              = stored program (the step function, fixed by params)
       residual stream  = bus / machine state carried between steps
       autoregressive tokens (scratchpad / chain-of-thought)
                        = extra clock cycles: t tokens give d*t layer-steps
     In the abstract model a depth-d machine simulates exactly d steps;
     a FIXED depth cannot simulate arbitrarily many sequential steps, and
     finitely many parameter settings (fixed precision) cannot realize all
     functions.  This is TC0-flavoured intuition only: NO TC0 separation is
     claimed or proved here.  Turing-completeness in this model requires
     unbounded length / precision / recurrence.
  3. Transfer between patterns: a shared internal representation is a
     "bridge" (same representation => same output); shared parameters are
     also a dispersion/interference channel (updating them for one circuit
     moves the other by the same amount; disjoint parameters do not).
     In-context learning = algorithm run in activations with parameters
     fixed; training changes parameters.  Two timescales.
  4. Emulation (Minecraft-style virtual processor on a host): emulating d
     virtual steps at per-step host cost c costs c*d host steps, nested
     emulation multiplies overhead, and the virtual machine is bounded by
     the host budget.  Emulation is never free when c >= 1.

  WHAT THIS FILE IS NOT
  ---------------------
  It is not a proof about real Claude/GPT internals.  Real networks have
  superposition / polysemanticity (one neuron participates in many
  features, features spread over many neurons), continuous activations,
  learned routing, etc.  The theorems below are exact statements about the
  abstract models defined here, with their assumptions stated in each
  theorem.  They show which parts of the processor picture are forced by
  counting/induction once the model assumptions hold, and refute the
  unconditional versions ("a fixed finite model computes any algorithm",
  "each unit alone is weak so the network is weak", "emulation is free",
  "same output means same internal representation", ...).

  Connection terms from the bridge / transfer-chain rounds are reused:
  bridge = shared representation factoring (Section 3); dispersion =
  interference through shared parameters (Section 3); the integration /
  gate / learning-to-learn quantities of those rounds are empirical
  parameters there and are not re-derived here.

  Core Lean only (no Mathlib).  Standard axioms only; zero sorryAx.
-/

/- ================================================================
   Section 1. Weak-signal emergence: XOR needs interaction.
   ================================================================ -/

/-- The interaction task: XOR of two bits. -/
def xor2 : Bool → Bool → Bool
  | true, false => true
  | false, true => true
  | _, _ => false

/-- Numeric encoding of a bit. -/
def enc : Bool → Int
  | true => 1
  | false => 0

/-- A single coordinate alone cannot determine XOR: no function of the
    first bit alone computes XOR for all values of the second bit.
    The single "neuron"/parameter carries no task information by itself. -/
theorem single_first_coord_cannot_determine_xor :
    ∀ f : Bool → Bool, ¬ ∀ a b, f a = xor2 a b := by
  intro f hf
  have h1 : f true = true := hf true false
  have h2 : f true = false := hf true true
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Same for the second coordinate alone. -/
theorem single_second_coord_cannot_determine_xor :
    ∀ g : Bool → Bool, ¬ ∀ a b, g b = xor2 a b := by
  intro g hg
  have h1 : g true = true := hg false true
  have h2 : g true = false := hg true true
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Each coordinate value is compatible with both XOR outputs:
    knowing one bit alone leaves the answer completely undetermined. -/
theorem single_coord_uninformative :
    ∀ a : Bool, ∃ b1 b2 : Bool, xor2 a b1 ≠ xor2 a b2 := by
  intro a
  cases a
  · exact ⟨false, true, by decide⟩
  · exact ⟨true, false, by decide⟩

/-- Additive-only model cannot compute XOR.  Model assumptions, exact:
    the score is f a + g b (a sum of a per-coordinate function of a and a
    per-coordinate function of b — no interaction term), and the answer is
    "score >= threshold t".  No choice of f, g, t computes XOR.
    Reason: (f false + g false) + (f true + g true)
          = (f false + g true) + (f true + g false),
    so the two "true" scores cannot both clear a threshold that both
    "false" scores fail. -/
theorem additive_only_cannot_compute_xor :
    ¬ ∃ (f g : Bool → Int) (t : Int),
        ∀ a b, (t ≤ f a + g b) ↔ xor2 a b = true := by
  rintro ⟨f, g, t, h⟩
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  have e00 : xor2 false false = false := by decide
  have e01 : xor2 false true = true := by decide
  have e10 : xor2 true false = true := by decide
  have e11 : xor2 true true = false := by decide
  rw [e00] at h00; rw [e01] at h01; rw [e10] at h10; rw [e11] at h11
  simp only [Bool.false_eq_true, iff_false, iff_true] at h00 h01 h10 h11
  -- h00 : ¬ t ≤ f false + g false, h01 : t ≤ f false + g true, etc.
  -- omega closes the resulting linear-arithmetic contradiction.
  omega

/-- One interaction term suffices: score = enc a + enc b - 2*(enc a * enc b)
    (additive part plus a single product interaction) computes XOR exactly.
    The computation is carried by the interaction, not by either
    coordinate alone. -/
theorem interaction_term_computes_xor :
    ∀ a b, (1 ≤ enc a + enc b - 2 * (enc a * enc b)) ↔ xor2 a b = true := by
  intro a b
  cases a <;> cases b <;> decide

/-- Refutation of "each unit alone is weak, therefore the network is weak":
    in this model every single coordinate is unable to determine XOR
    (theorems above) AND an interacting model computes XOR exactly.
    Weakness of parts does not imply weakness of the interacting whole. -/
theorem weak_parts_strong_whole :
    (∀ f : Bool → Bool, ¬ ∀ a b, f a = xor2 a b)
    ∧ (∀ a b, (1 ≤ enc a + enc b - 2 * (enc a * enc b)) ↔ xor2 a b = true) :=
  ⟨single_first_coord_cannot_determine_xor, interaction_term_computes_xor⟩

/- ================================================================
   Section 2. Layered machine: depth = sequential steps.
   Abstract model: a machine state, one layer applies one step
   function once.  Width/heads = parallel lanes inside a step;
   attention routing and the MLP stored program are inside the step
   function; the residual stream is the state threaded through.
   ================================================================ -/

/-- Iterate a step function n times: n layers, n sequential steps. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- Zero layers change nothing. -/
theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

/-- One more layer is exactly one more step. -/
theorem iter_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

/-- Steps compose additively: m steps then n steps = m + n steps.
    This is the induction backbone of every simulation claim below. -/
theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f n (iter f m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    show f (iter f (m + n) x) = f (iter f n (iter f m x))
    rw [ih]

/-- A layered machine: fixed depth, one layer function (the stored
    program, including attention routing and MLP), state = residual
    stream. -/
structure LayeredMachine (State : Type) where
  depth : Nat
  layer : State → State

/-- Running the machine = iterating its layer `depth` times. -/
def runMachine {State : Type} (m : LayeredMachine State) (x : State) : State :=
  iter m.layer m.depth x

/-- Conditional simulation: a depth-d machine whose layer is the
    algorithm's step function simulates exactly d steps of the algorithm.
    (Assumption made explicit: one layer = one algorithm step.) -/
theorem depth_d_simulates_d_steps {State : Type} (step : State → State)
    (d : Nat) (x : State) :
    runMachine ⟨d, step⟩ x = iter step d x := rfl

/-- The counter algorithm: state a natural number, each step increments
    it by 1.  After d steps from 0 the state is exactly d. -/
theorem counter_after_d_steps (d : Nat) : iter Nat.succ d 0 = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show Nat.succ (iter Nat.succ d 0) = d + 1
    rw [ih]

/-- Fixed-depth limit (refutation): a depth-d machine whose layer is one
    counter step cannot reach d + 1, i.e. cannot simulate d + 1 sequential
    steps of this algorithm.  Exact assumptions: one layer performs one
    increment step; no layer does unbounded internal iteration.  This is
    the abstract content of "fixed depth = bounded sequential steps";
    it is NOT a TC0 separation proof about real Transformers. -/
theorem fixed_depth_cannot_simulate_more_steps (d : Nat) :
    iter Nat.succ d 0 ≠ d + 1 := by
  rw [counter_after_d_steps]
  omega

/-- Refutation of the unconditional claim "some fixed depth simulates
    arbitrarily many sequential steps" (in the one-step-per-layer model):
    for every depth d there is a step count it cannot reach. -/
theorem no_fixed_depth_simulates_arbitrary_steps :
    ¬ ∃ d : Nat, ∀ k : Nat, iter Nat.succ d 0 = k := by
  rintro ⟨d, hd⟩
  have h := hd (d + 1)
  rw [counter_after_d_steps] at h
  omega

/-- Width does not buy sequential depth.  Model: state is w parallel
    lanes (width/heads); each layer can advance any lane by at most 1
    (bounded per-layer progress).  Then after d layers every lane has
    advanced by at most d, for ANY width w.  Parallelism is not a
    substitute for sequential steps in this model. -/
theorem width_does_not_beat_depth {w : Nat}
    (step : (Fin w → Nat) → Fin w → Nat)
    (hstep : ∀ s i, step s i ≤ s i + 1)
    (d : Nat) (s : Fin w → Nat) (i : Fin w) :
    iter step d s i ≤ s i + d := by
  induction d generalizing s with
  | zero => simp [iter]
  | succ d ih =>
    show step (iter step d s) i ≤ s i + (d + 1)
    have h1 := hstep (iter step d s) i
    have h2 := ih s
    omega

/-- Finite settings are not universal (counting/diagonal refutation of
    "a fixed finite model computes any algorithm"): if a model at fixed
    precision has only m possible parameter settings, each realizing a
    function Nat → Bool, then some function Nat → Bool is realized by no
    setting.  Proof: diagonalize against the m settings at inputs
    0, ..., m - 1.  Unbounded length/precision/recurrence is necessary
    for universality; a fixed finite model does not have it. -/
theorem finite_settings_not_universal (m : Nat)
    (eval : Fin m → Nat → Bool) :
    ∃ h : Nat → Bool, ∀ i : Fin m, h ≠ eval i := by
  refine ⟨fun n => if hn : n < m then !(eval ⟨n, hn⟩ n) else false, ?_⟩
  intro i heq
  have h1 := congrFun heq i.val
  rw [dite_eq_left i.isLt] at h1
  have hfin : (⟨i.val, i.isLt⟩ : Fin m) = i := Fin.ext rfl
  rw [hfin] at h1
  cases eval i i.val <;> simp at h1

/-- Corollary form: no finite-settings model realizes every function. -/
theorem finite_model_not_universal (m : Nat) (eval : Fin m → Nat → Bool) :
    ¬ ∀ h : Nat → Bool, ∃ i : Fin m, eval i = h := by
  intro hall
  obtain ⟨h, hh⟩ := finite_settings_not_universal m eval
  obtain ⟨i, hi⟩ := hall h
  exact hh i hi.symm

/- ---- Scratchpad / chain-of-thought: tokens extend steps. ---- -/

/-- Total layer-steps available with depth d and t autoregressive
    (scratchpad) tokens: each token runs the full depth-d stack once. -/
def totalSteps (d t : Nat) : Nat := d * t

/-- Scratchpad arithmetic: t tokens at depth d give exactly d * t
    layer-steps, and running the depth-d block t times is the same as
    d * t single steps (simulation form, by induction on tokens). -/
theorem scratchpad_block_iter {α : Type} (f : α → α) (d t : Nat) (x : α) :
    iter (iter f d) t x = iter f (totalSteps d t) x := by
  induction t with
  | zero => simp [iter, totalSteps]
  | succ t ih =>
    show iter f d (iter (iter f d) t x) = iter f (totalSteps d (t + 1)) x
    rw [ih]
    unfold totalSteps
    rw [Nat.mul_succ, ← iter_add]

/-- More scratchpad tokens never give fewer steps (monotonicity). -/
theorem scratchpad_monotone (d : Nat) {t1 t2 : Nat} (h : t1 ≤ t2) :
    totalSteps d t1 ≤ totalSteps d t2 :=
  Nat.mul_le_mul_left d h

/-- Scratchpad strictly extends a positive-depth machine: with 2 tokens
    it has strictly more layer-steps than with 1 token.  Depth alone is
    bounded; depth × tokens is not (as t grows).  This is the abstract
    reason chain-of-thought extends sequential computation. -/
theorem scratchpad_extends_steps {d : Nat} (hd : 0 < d) :
    totalSteps d 1 < totalSteps d 2 := by
  unfold totalSteps
  omega

/-- With scratchpad, the counter algorithm reaches any target: depth 1
    with t tokens reaches t.  Contrast `no_fixed_depth_simulates_arbitrary_steps`:
    unbounded token count (length) is exactly the extra resource that
    fixed depth lacks. -/
theorem scratchpad_counter_reaches (t : Nat) :
    iter (iter Nat.succ 1) t 0 = t := by
  rw [scratchpad_block_iter]
  show iter Nat.succ (1 * t) 0 = t
  rw [Nat.one_mul, counter_after_d_steps]

/- ================================================================
   Section 3. Transfer: bridges, dispersion, two timescales.
   ================================================================ -/

/-- Bridge (shared representation): if a model's computation factors
    through a shared internal representation — surface pattern --enc-->
    representation --head--> output — then two surface patterns mapping
    to the same representation get the same output.  This is the formal
    content of "the same circuit is reused across surface patterns":
    whatever the head computes is computed once, for both patterns. -/
theorem bridge_same_representation_same_output
    {Surface Repr Out : Type} (enc : Surface → Repr) (head : Repr → Out)
    {x y : Surface} (h : enc x = enc y) :
    head (enc x) = head (enc y) := by
  rw [h]

/-- Refutation of the converse: same output does NOT imply same internal
    representation.  Counterexample: constant head, distinct encodings.
    Observing equal behaviour on two patterns does not prove a bridge
    exists; the representation must be checked, not inferred from output
    equality alone. -/
theorem same_output_not_same_representation :
    ∃ (enc : Bool → Bool) (head : Bool → Bool),
      head (enc false) = head (enc true) ∧ enc false ≠ enc true :=
  ⟨id, fun _ => true, rfl, by decide⟩

/-- Dispersion / interference through shared parameters: two circuits
    share one parameter θ (outputs θ + a and θ + b).  Updating θ by δ
    (training circuit A) moves circuit B's output by exactly δ.
    Shared parameters are simultaneously the bridge and the interference
    channel. -/
theorem dispersion_shared_parameter_moves_both
    (θ a b δ : Int) :
    (θ + δ + b) - (θ + b) = δ ∧ (θ + δ + a) - (θ + a) = δ := by
  constructor <;> omega

/-- Sign condition for dispersion harm: if the update δ is negative,
    the other circuit's output strictly decreases.  (In bridge-theory
    terms: dispersion burden with the wrong sign is a strict loss for
    the prior capability, before any integration gain is counted.) -/
theorem dispersion_negative_update_harms_other
    (θ b δ : Int) (hδ : δ < 0) :
    θ + δ + b < θ + b := by
  omega

/-- Disjoint parameters do not interfere: if circuit B depends only on
    its own parameter θB, updating circuit A's parameter θA leaves B's
    output unchanged.  Interference is caused by sharing, not by
    training per se. -/
theorem disjoint_parameters_no_interference
    (θA θB b δ : Int) :
    (fun _θA' : Int => θB + b) (θA + δ) = θB + b := rfl

/- ---- Two timescales: in-context learning vs training. ---- -/

/-- One forward-pass step: activations update using the parameters;
    the parameter component is carried through untouched. -/
def forwardStep {P A : Type} (update : P → A → A) (s : P × A) : P × A :=
  (s.1, update s.1 s.2)

/-- In-context learning does not change parameters: after any number d
    of forward steps (any depth, any context), the parameter component
    is exactly the initial one.  Whatever algorithm in-context learning
    executes, it executes in activations, not in weights. -/
theorem forward_pass_parameters_unchanged {P A : Type}
    (update : P → A → A) (d : Nat) (s : P × A) :
    (iter (forwardStep update) d s).1 = s.1 := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    show (forwardStep update (iter (forwardStep update) d s)).1 = s.1
    simp only [forwardStep]
    exact ih s

/-- Training does change parameters (concrete instance): a training step
    that increments the parameter moves it.  Together with the previous
    theorem: forward pass / in-context learning and training act on
    different state components — two timescales, formally separated. -/
theorem training_changes_parameters (p : Nat) : p + 1 ≠ p := by
  omega

/- ================================================================
   Section 4. Emulation: virtual processor on a host.
   Model: each virtual step is simulated by c host steps.
   ================================================================ -/

/-- Host steps needed to emulate d virtual steps at per-step cost c. -/
def hostSteps (c d : Nat) : Nat := c * d

/-- Helper: with per-step cost at least 1, host steps are at least the
    virtual steps. -/
theorem le_hostSteps {c d : Nat} (hc : 1 ≤ c) : d ≤ hostSteps c d := by
  unfold hostSteps
  calc d = 1 * d := (Nat.one_mul d).symm
    _ ≤ c * d := Nat.mul_le_mul_right d hc

/-- Emulation simulation: emulating d virtual steps, each costing c host
    steps, is exactly c * d host steps of the host step function. -/
theorem emulation_simulation {α : Type} (hostStep : α → α) (c d : Nat)
    (x : α) :
    iter (iter hostStep c) d x = iter hostStep (hostSteps c d) x :=
  scratchpad_block_iter hostStep c d x

/-- Refutation of "emulation is free": at per-step cost c ≥ 1, emulating
    d virtual steps costs at least d host steps — never fewer than the
    virtual computation itself in this model. -/
theorem emulation_not_free {c d : Nat} (hc : 1 ≤ c) :
    ¬ hostSteps c d < d := by
  have h := le_hostSteps (c := c) (d := d) hc
  omega

/-- Overhead is strict when each virtual step costs at least 2 host
    steps and at least one virtual step runs: host cost exceeds the
    virtual step count. -/
theorem emulation_overhead_strict {c d : Nat} (hc : 2 ≤ c) (hd : 1 ≤ d) :
    d < hostSteps c d := by
  unfold hostSteps
  calc d = 1 * d := (Nat.one_mul d).symm
    _ < c * d :=
        (Nat.mul_lt_mul_right (by omega : 0 < d)).mpr (by omega)

/-- Nested emulation multiplies overhead: a virtual machine inside a
    virtual machine (Minecraft-in-Minecraft) with per-step costs c1, c2
    costs (c2 * c1) * d host steps for d innermost steps. -/
theorem nested_emulation_overhead (c1 c2 d : Nat) :
    hostSteps c2 (hostSteps c1 d) = hostSteps (c2 * c1) d := by
  unfold hostSteps
  rw [Nat.mul_assoc]

/-- The virtual machine is bounded by the host: if the host budget is B
    host steps and per-step cost c ≥ 1, then any completed emulation of
    d virtual steps satisfies d ≤ B.  Virtual properties cannot exceed
    host resources in this model. -/
theorem virtual_bounded_by_host {c d B : Nat} (hc : 1 ≤ c)
    (hbudget : hostSteps c d ≤ B) : d ≤ B := by
  have h := le_hostSteps (c := c) (d := d) hc
  omega

/-- Combined processor statement (the surviving conditional form):
    (i) interaction computes what single coordinates cannot;
    (ii) depth d simulates d steps but no fixed depth simulates
         arbitrarily many, while scratchpad tokens multiply steps;
    (iii) shared representation gives shared output (bridge), shared
          parameters give interference (dispersion);
    (iv) emulation costs at least the virtual steps.
    Each conjunct is one of the theorems above; the unconditional
    slogans are refuted by the counterexample theorems in this file. -/
theorem transformer_processor_conditional_summary :
    (∀ f : Bool → Bool, ¬ ∀ a b, f a = xor2 a b)
    ∧ (¬ ∃ d : Nat, ∀ k : Nat, iter Nat.succ d 0 = k)
    ∧ (∀ d : Nat, 0 < d → totalSteps d 1 < totalSteps d 2)
    ∧ (∀ (Surface Repr Out : Type) (enc : Surface → Repr) (head : Repr → Out)
          (x y : Surface), enc x = enc y → head (enc x) = head (enc y))
    ∧ (∀ c d : Nat, 1 ≤ c → d ≤ hostSteps c d) :=
  ⟨single_first_coord_cannot_determine_xor,
   no_fixed_depth_simulates_arbitrary_steps,
   fun _ hd => scratchpad_extends_steps hd,
   fun _ _ _ enc head _ _ h => bridge_same_representation_same_output enc head h,
   fun _ _ hc => le_hostSteps hc⟩

/- Axiom audit: only standard axioms (propext, Classical.choice,
   Quot.sound) may appear; sorryAx must not. -/
#print axioms additive_only_cannot_compute_xor
#print axioms interaction_term_computes_xor
#print axioms single_first_coord_cannot_determine_xor
#print axioms weak_parts_strong_whole
#print axioms iter_add
#print axioms depth_d_simulates_d_steps
#print axioms fixed_depth_cannot_simulate_more_steps
#print axioms no_fixed_depth_simulates_arbitrary_steps
#print axioms width_does_not_beat_depth
#print axioms finite_settings_not_universal
#print axioms finite_model_not_universal
#print axioms scratchpad_block_iter
#print axioms scratchpad_extends_steps
#print axioms scratchpad_counter_reaches
#print axioms bridge_same_representation_same_output
#print axioms same_output_not_same_representation
#print axioms dispersion_shared_parameter_moves_both
#print axioms dispersion_negative_update_harms_other
#print axioms forward_pass_parameters_unchanged
#print axioms emulation_simulation
#print axioms emulation_not_free
#print axioms emulation_overhead_strict
#print axioms nested_emulation_overhead
#print axioms virtual_bounded_by_host
#print axioms transformer_processor_conditional_summary
