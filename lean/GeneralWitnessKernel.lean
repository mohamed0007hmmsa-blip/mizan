/-
  GeneralWitnessKernel.lean — Mohamed's expanded vision
  (2026-12-19): Mizan is a general witness-first engine for
  future modalities (images, 3D, Blender scenes, interactive
  traces, unnamed ideas), not only text grids.

  The kernel pattern, modality-agnostically:

  * a latent recipe is sampled from a seed;
  * the witness (ideal solution) is constructed WITH the promptTask
    task, never found by searching the answer space afterwards;
  * a compact certificate proves the promptTask constraints force
    exactly one acceptance class;
  * checking the certificate is cheap (bounded by a linear
    function of input size), even when brute-force verification
    over the whole solution space would be astronomical.

  This file proves the abstract kernel facts and, mandatorily,
  refutes the tempting overclaims: a witness alone is not
  uniqueness, a fingerprint/hash is not uniqueness, a
  many-to-one renderer can destroy uniqueness, and an
  approximate-similarity threshold is not an exact verdict.

  Scope: theorems about the abstract admission pattern. They do
  not prove any concrete image/3D/Blender adapter correct; each
  adapter must discharge the certificate obligations for its own
  canonical form, renderer and equivalence.
-/

namespace GeneralKernel

/-- A promptTask task is certified for `witness` when the witness
satisfies the promptTask constraints and every satisfying answer
lies in the witness's declared equivalence class. -/
def Certified {Public Answer : Type}
    (satisfies : Public → Answer → Prop)
    (equiv : Answer → Answer → Prop)
    (promptTask : Public) (witness : Answer) : Prop :=
  satisfies promptTask witness ∧
    ∀ answer, satisfies promptTask answer → equiv answer witness

/-- The witness itself is in the acceptance class. -/
theorem certified_witness_satisfies {Public Answer : Type}
    {satisfies : Public → Answer → Prop}
    {equiv : Answer → Answer → Prop}
    {promptTask : Public} {witness : Answer}
    (h : Certified satisfies equiv promptTask witness) :
    satisfies promptTask witness :=
  h.1
#print axioms certified_witness_satisfies

/-- Every satisfying answer is equivalent to the witness:
exactly one acceptance class. -/
theorem certified_unique_class {Public Answer : Type}
    {satisfies : Public → Answer → Prop}
    {equiv : Answer → Answer → Prop}
    {promptTask : Public} {witness : Answer}
    (h : Certified satisfies equiv promptTask witness)
    (answer : Answer) (ha : satisfies promptTask answer) :
    equiv answer witness :=
  h.2 answer ha
#print axioms certified_unique_class

/-- Two satisfying answers are equivalent to each other when
the declared equivalence is symmetric and transitive. -/
theorem certified_two_answers_equivalent {Public Answer : Type}
    {satisfies : Public → Answer → Prop}
    {equiv : Answer → Answer → Prop}
    (hsymm : ∀ a b, equiv a b → equiv b a)
    (htrans : ∀ a b c, equiv a b → equiv b c → equiv a c)
    {promptTask : Public} {witness a b : Answer}
    (h : Certified satisfies equiv promptTask witness)
    (ha : satisfies promptTask a) (hb : satisfies promptTask b) :
    equiv a b :=
  htrans a witness b (h.2 a ha) (hsymm b witness (h.2 b hb))
#print axioms certified_two_answers_equivalent

/-- No satisfying answer lies outside the witness class. -/
theorem certified_no_outside_answer {Public Answer : Type}
    {satisfies : Public → Answer → Prop}
    {equiv : Answer → Answer → Prop}
    {promptTask : Public} {witness : Answer}
    (h : Certified satisfies equiv promptTask witness) :
    ¬ ∃ answer, satisfies promptTask answer ∧ ¬ equiv answer witness := by
  rintro ⟨answer, ha, hnot⟩
  exact hnot (h.2 answer ha)
#print axioms certified_no_outside_answer

/-- Composition: a product/sequence/nested task whose
components are certified is certified, componentwise. This is
how huge composed ideas inherit uniqueness without new proof
machinery per composition. -/
theorem certified_compose {Public₁ Public₂ Answer₁ Answer₂ : Type}
    {satisfies₁ : Public₁ → Answer₁ → Prop}
    {satisfies₂ : Public₂ → Answer₂ → Prop}
    {equiv₁ : Answer₁ → Answer₁ → Prop}
    {equiv₂ : Answer₂ → Answer₂ → Prop}
    {promptTask₁ : Public₁} {promptTask₂ : Public₂}
    {witness₁ : Answer₁} {witness₂ : Answer₂}
    (h₁ : Certified satisfies₁ equiv₁ promptTask₁ witness₁)
    (h₂ : Certified satisfies₂ equiv₂ promptTask₂ witness₂) :
    Certified
      (fun promptTask answer =>
        satisfies₁ promptTask.1 answer.1 ∧ satisfies₂ promptTask.2 answer.2)
      (fun a b => equiv₁ a.1 b.1 ∧ equiv₂ a.2 b.2)
      (promptTask₁, promptTask₂) (witness₁, witness₂) := by
  constructor
  · exact ⟨h₁.1, h₂.1⟩
  · intro answer ha
    exact ⟨h₁.2 answer.1 ha.1, h₂.2 answer.2 ha.2⟩
#print axioms certified_compose

/-- Cheap verification accounting: if each component checker
costs at most `k` steps per input byte (plus slack), the
composed checker costs at most the sum — linear, never a
search over the product answer space. -/
theorem compose_cost_linear (k slack size₁ size₂ steps₁ steps₂ : Nat)
    (h₁ : steps₁ ≤ k * size₁ + slack)
    (h₂ : steps₂ ≤ k * size₂ + slack) :
    steps₁ + steps₂ ≤ k * (size₁ + size₂) + 2 * slack := by
  have hmul : k * (size₁ + size₂) = k * size₁ + k * size₂ := by
    exact Nat.left_distrib k size₁ size₂
  omega
#print axioms compose_cost_linear

/-- A checker bounded by a linear function of input size stays
below any quadratic brute-force envelope once the input is
large enough relative to the constant — the formal shadow of
"checking is cheap, searching is not". Stated exactly, with
its hypothesis visible. -/
theorem linear_check_below_quadratic (k size steps : Nat)
    (hsteps : steps ≤ k * size)
    (hsize : k ≤ size) :
    steps ≤ size * size := by
  calc steps ≤ k * size := hsteps
    _ ≤ size * size := Nat.mul_le_mul_right size hsize
#print axioms linear_check_below_quadratic

/-- REFUTED: a witness alone proves uniqueness. Here a witness
satisfies, yet a second, non-equivalent answer also satisfies.
Knowing one solution is not knowing it is the only class. -/
theorem witness_alone_not_uniqueness :
    ¬ ∀ {Public Answer : Type}
        (satisfies : Public → Answer → Prop)
        (equiv : Answer → Answer → Prop)
        (promptTask : Public) (witness : Answer),
        satisfies promptTask witness →
        Certified satisfies equiv promptTask witness := by
  intro h
  let satisfies : Unit → Bool → Prop := fun _ _ => True
  let equiv : Bool → Bool → Prop := fun a b => a = b
  have hcert := h satisfies equiv () true trivial
  have hfalse : equiv false true := hcert.2 false trivial
  exact Bool.false_ne_true hfalse
#print axioms witness_alone_not_uniqueness

/-- REFUTED: a fingerprint/hash proves uniqueness. A constant
fingerprint agrees on two non-equivalent satisfying answers.
Fingerprints bind records; they do not force a class. -/
theorem fingerprint_not_uniqueness :
    ∃ (fingerprint : Bool → Nat) (equiv : Bool → Bool → Prop),
      fingerprint false = fingerprint true ∧ ¬ equiv false true := by
  exact ⟨fun _ => 0, fun a b => a = b, rfl, Bool.false_ne_true⟩
#print axioms fingerprint_not_uniqueness

/-- REFUTED: rendering preserves uniqueness automatically. A
many-to-one promptTask projection (one view of a 3D scene) can be
the image of two non-equivalent witnesses; the projection must
carry enough constraints, or the equivalence must identify
what it cannot distinguish. -/
theorem many_to_one_renderer_destroys_uniqueness :
    ∃ (render : Bool → Unit) (equiv : Bool → Bool → Prop),
      render false = render true ∧ ¬ equiv false true := by
  exact ⟨fun _ => (), fun a b => a = b, rfl, Bool.false_ne_true⟩
#print axioms many_to_one_renderer_destroys_uniqueness

/-- REFUTED: an approximate-similarity threshold is an exact
verdict. With tolerance 1, both 0 and 1 are "close enough" to
the witness 0, yet they are not equal: similarity may price
diagnostics, never decide the binary verdict. -/
theorem similarity_threshold_not_exact :
    ∃ (witness a b : Nat),
      a ≤ witness + 1 ∧ b ≤ witness + 1 ∧ a ≠ b := by
  exact ⟨0, 0, 1, by omega, by omega, by decide⟩
#print axioms similarity_threshold_not_exact

/-- REFUTED: cheap generation alone proves cheap *sound*
judging. A generator can emit a witness and an always-accept
checker cheaply; soundness is the certificate obligation, not
a consequence of generation cost. -/
theorem cheap_generation_not_sound_judging :
    ∃ (checker : Bool → Bool),
      (∀ answer, checker answer = true) ∧
      ∃ answer, checker answer = true ∧ answer ≠ true := by
  exact ⟨fun _ => true, fun _ => rfl, false, rfl, Bool.false_ne_true⟩
#print axioms cheap_generation_not_sound_judging

end GeneralKernel
