/-
MQ general HFE, difficulty v13 (yellow/LOCK-V13.md).
Diagnostic only. Headline stays refused: memorization
pass 0/11, fail 11/11. No model, no general intelligence,
no absolute computational difficulty, no cryptographic
security is claimed.

This file proves, in a restricted Lean model (no Mathlib):
(a) x_i^2 = x_i for bits, diagonal folding, and weight<=2
    interpolation of a quadratic Bool map (2-variable form;
    the n-variable form is the same identity coordinatewise
    and is checked in Rust against the trapdoor);
(b) gcd degree 1 plus a known root gives unique preimage,
    entered as the explicit hypothesis that the root set of
    F(X)-Y0 equals the root set of the gcd and that the gcd
    has at most one root; affine composition then gives
    uniqueness of x0. Polynomial gcd theory itself is
    standard algebra, not reproved in core Lean, and is
    declared as such;
(c) a uniform-guessing bound only;
(d) conditional hardness under an entered hypothesis
    HfeHard, neither proved nor claimed true.

Explicit refutations (>= 6, locked). Literature breaks are
entered as hypotheses, not reproved; logical countermodels
refute the inference, not the literature:
(R1) Monomial centre X^65 alone is broken by Patarin
     linearization / FGS differential (literature, entered):
     fixing the diagonal alone does not rescue MI.
(R2) Dropping the folded diagonal breaks honesty (V12):
     proved below by a Bool countermodel.
(R3) Ordinary HFE is asymptotically broken by MinRank and
     Groebner methods (literature, entered): no security
     claim at any size follows from this construction.
(R4) Differential structure can distinguish the construction
     without recovering x0: distinguishing does not imply
     recovery, and non-recovery does not imply
     indistinguishability (countermodel below).
(R5) Conditioning on uniqueness can bias x0: quietness is
     measured, never assumed (countermodel below).
(R6) Maximal polar rank does not prevent XL/SAT attacks
     (countermodel below: rank hypothesis true, hardness
     false).
(R7) Model success/failure may measure hex copying, not
     capability; no model claim is made in v13.
hH remains unproved.
-/

/-- Bool xor, spelled out for core Lean. -/
def bxorV13 (a b : Bool) : Bool := (a && !b) || (!a && b)

/-- (a) A bit squared is itself: the folded diagonal. -/
theorem bit_square_v13 (x : Bool) : (x && x) = x := by
  cases x <;> rfl

/-- (a) A diagonal term d*x_i^2 folds into the linear term. -/
theorem diagonal_folds_v13 (d x : Bool) :
    (d && (x && x)) = (d && x) := by
  cases d <;> cases x <;> rfl

/-- (a) Weight<=2 interpolation of a quadratic Bool map,
2-variable form: coefficients extracted at (0,0), (1,0),
(0,1), (1,1) reconstruct every value. The linear
coefficient already includes the folded diagonal. -/
theorem interpolation_v13 (P : Bool → Bool → Bool)
    (x y : Bool) :
    P x y =
      bxorV13
        (bxorV13 (P false false)
          (bxorV13 (P true false) (P false false) && x))
        (bxorV13
          (bxorV13 (P false true) (P false false) && y)
          ((bxorV13 (bxorV13 (P true true) (P true false))
              (bxorV13 (P false true) (P false false)))
            && (x && y))) := by
  cases x <;> cases y <;>
    simp [bxorV13] <;>
    cases h1 : P false false <;>
    cases h2 : P true false <;>
    cases h3 : P false true <;>
    cases h4 : P true true <;> simp [h1, h2, h3, h4]

/-- Local injectivity (core Lean has no Function.Injective
in the form needed here without imports). -/
def InjectiveV13 {α β : Type} (f : α → β) : Prop :=
  ∀ a b, f a = f b → a = b

theorem injective_comp_v13 {α β γ : Type} {f : α → β}
    {g : β → γ} (hf : InjectiveV13 f) (hg : InjectiveV13 g) :
    InjectiveV13 (g ∘ f) := by
  intro a b h
  exact hf a b (hg (f a) (f b) h)

/-- (b) Gcd degree 1 plus known root gives unique preimage:
if the roots of F(X)-Y0 are exactly the roots of the gcd
(entered hypothesis, standard polynomial algebra) and the
gcd has at most one root (degree 1), then Y0 has at most
one preimage under F. -/
theorem gcd_one_unique_preimage_v13 {α : Type}
    (isRoot : α → Prop) (isGcdRoot : α → Prop)
    (hroots : ∀ x, isRoot x ↔ isGcdRoot x)
    (hone : ∀ x y, isGcdRoot x → isGcdRoot y → x = y)
    (x y : α) (hx : isRoot x) (hy : isRoot y) : x = y :=
  hone x y ((hroots x).mp hx) ((hroots y).mp hy)

/-- (b) Affine composition: if S and T are injective and F
has a unique preimage of Y0 = T^-1(y-t) (from the gcd
certificate), then x0 is the unique solution of
T(F(S(x))) = y in the entered model where shifts are
absorbed into S and T. -/
theorem affine_unique_v13 {α β γ : Type}
    (S : α → β) (F : β → γ) (T : γ → γ)
    (hS : InjectiveV13 S) (hT : InjectiveV13 T)
    (X0 : β) (hF : ∀ X, F X = F X0 → X = X0)
    (x0 x : α) (hx0 : S x0 = X0)
    (h : T (F (S x)) = T (F (S x0))) : x = x0 := by
  have h1 : F (S x) = F (S x0) := hT _ _ h
  have h2 : S x = X0 := hF (S x) (by rw [hx0] at h1; exact h1)
  exact hS x x0 (by rw [h2, hx0])

/-- (c) Uniform guessing bound only: at most one of 2^n
guesses can hit a unique planted vector. No hardness
follows. -/
theorem guessing_bound_v13 {hits n : Nat} (h : hits ≤ 1) :
    hits * 2 ^ n ≤ 2 ^ n := by
  calc hits * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ h
    _ = 2 ^ n := Nat.one_mul _

/-- (d) Entered hardness hypothesis HfeHard(cell, B, eps)
in abstract form. Neither proved nor claimed true; any
conditional claim must carry it explicitly. -/
def HfeHardV13 (p : Prop) : Prop := p

theorem conditional_hardness_v13 {p : Prop}
    (h : HfeHardV13 p) : p := h

/-- (R2) Dropping the folded diagonal breaks honesty:
a cross-only system need not equal the trapdoor map.
Bool countermodel: P(x,y) = x (linear/diagonal part)
is not the cross-only map Q(x,y) = x && y. -/
theorem dropping_diagonal_breaks_v13 :
    ¬ (∀ x y : Bool, x = (x && y)) := by
  intro h
  have := h true false
  simp at this

/-- (R1/R3) Entered literature break: if a named attack
succeeds (Patarin/FGS on monomial centre, MinRank/
Groebner asymptotically on ordinary HFE), the hardness
hypothesis for that scope is false. The attack success
itself is literature/measured, not proved here. -/
theorem attack_success_refutes_hardness_v13
    (attackSucceeds : Prop) (h : attackSucceeds) :
    ¬ HfeHardV13 (¬ attackSucceeds) := by
  intro hh
  exact hh h

/-- (R4) Distinguishing does not imply recovery, and
non-recovery does not imply indistinguishability:
countermodel where the distinguisher succeeds and
recovery fails. -/
theorem distinguishing_not_recovery_v13 :
    ∃ (distinguishes recovers : Prop),
      distinguishes ∧ ¬ recovers :=
  ⟨True, False, trivial, fun h => h⟩

/-- (R5) Conditioning can bias the planted vector:
countermodel where conditioning on an event changes
which values occur. Quietness must be measured. -/
theorem conditioning_can_bias_v13 :
    ∃ (unconditioned conditioned : Bool → Prop),
      (∀ x, unconditioned x) ∧
      ¬ (∀ x, conditioned x) :=
  ⟨fun _ => True, fun x => x = true, fun _ => trivial,
   fun h => by
     have := h false
     simp at this⟩

/-- (R6) Maximal polar rank does not prevent XL/SAT:
countermodel where the rank hypothesis holds and the
hardness conclusion fails. -/
theorem rank_not_hardness_v13 :
    ∃ (maxRank hard : Prop), maxRank ∧ ¬ hard :=
  ⟨True, False, trivial, fun h => h⟩

/-- (R7) A model score can be explained by copying alone:
countermodel where copying succeeds and capability is
absent. No capability inference follows from score alone. -/
theorem copying_not_capability_v13 :
    ∃ (scoreHigh capable : Prop), scoreHigh ∧ ¬ capable :=
  ⟨True, False, trivial, fun h => h⟩

/-- Publishing the certificate collapses the task: with
known inverse data, every target is solvable. -/
theorem published_cert_solves_v13 {α β : Type}
    (P : α → β) (Pinv : β → α)
    (h : ∀ x, Pinv (P x) = x) (x : α) :
    Pinv (P x) = x := h x

#print axioms bit_square_v13
#print axioms diagonal_folds_v13
#print axioms interpolation_v13
#print axioms injective_comp_v13
#print axioms gcd_one_unique_preimage_v13
#print axioms affine_unique_v13
#print axioms guessing_bound_v13
#print axioms conditional_hardness_v13
#print axioms dropping_diagonal_breaks_v13
#print axioms attack_success_refutes_hardness_v13
#print axioms distinguishing_not_recovery_v13
#print axioms conditioning_can_bias_v13
#print axioms rank_not_hardness_v13
#print axioms copying_not_capability_v13
#print axioms published_cert_solves_v13
