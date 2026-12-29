/-
MQ monomial trapdoor, difficulty v12 (yellow/LOCK-V12.md +
LOCK-V12-AMENDMENT.md). Diagnostic only. Headline stays refused:
memorization pass 0/11, fail 11/11.

This file proves, in a restricted Lean model (no Mathlib):
(a) composition of bijections gives uniqueness of the planted
    preimage for P = T∘F∘S, and a monomial with an inverse
    exponent map is bijective;
(b) the polar-kernel uniqueness statement behind rank n-1,
    with n odd / gcd(a,n)=1 entering as explicit hypotheses
    (rank-nullity itself is standard linear algebra, not
    reproved in core Lean, and is declared as such);
(c) a uniform-guessing bound only;
(d) conditional hardness under an entered hypothesis MqHard,
    neither proved nor claimed true.

CENTRAL REFUTATION (found by blue before any battery, confirmed
by D0 honest 0/3): the locked public system is cross-only,
Σ_{i<j} c[k,i,j]·x_i·x_j = y_k, so its left side Q satisfies
Q(e_i)=0 for every basis vector, while P(e_i)≠0 since P is a
bijection with P(0)=0. Hence Q ≠ P and
P(x) = Q(x) ⊕ Σ_i x_i·P(e_i): the planted x0 satisfies the
public equations only under the extra diagonal condition
Σ_i x0_i·P(e_i)=0, which the lock neither states nor enforces.
Polar data (rank n-1) plus y=P(x0) therefore do NOT certify the
cross-only public system. Adding diagonal/linear terms is a
different construction needing a new lock; it is not done here.

Further explicit refutations (>= 6, locked):
(R1) Triangular/UOV centres leak a low-rank combination / flag;
     max rank of every combination is a property of this
     monomial centre only, not of MQ in general.
(R2) Affine shifts open a differential IP attack (literature);
     excluding them is a locked design choice, not a proof that
     the remaining system is hard.
(R3) Publishing the certificate (S,T,x0) collapses the task to
     root extraction (proved below: a bijection with known
     inverse data is solvable for every target).
(R4) Flat equation-fitness does not prove search hardness
     (countermodel below: constant fitness, trivial solution).
(R5) m=n: algebraic degree can drop at small n; nothing here
     bounds Groebner/XL degree at the locked cells.
(R6) Maximal polar rank does not prevent XL/SAT/hybrid attacks
     (countermodel below: rank hypothesis true, hardness false).
(R7) Model success/failure may measure hex copying, not
     capability; no model claim is made in v12.
(R8) Rejection conditioning (invertible S,T; x0≠0) changes the
     distribution; the conditioned distribution is the declared
     scope and attempt counts are part of any claim.
hH remains unproved. No model, no general intelligence, no
absolute computational difficulty is claimed.
-/

/-- Local bijectivity (core Lean has no `Function.Bijective`);
composition of bijections is bijective, proved next. -/
def BijectiveV12 {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

theorem bijective_comp_v12 {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : BijectiveV12 f) (hg : BijectiveV12 g) :
    BijectiveV12 (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- (a) Uniqueness of the planted preimage under `T∘F∘S`. -/
theorem uniqueness_comp_v12 {α : Type} {S F T : α → α}
    (hS : BijectiveV12 S) (hF : BijectiveV12 F)
    (hT : BijectiveV12 T) (x x0 : α)
    (h : T (F (S x)) = T (F (S x0))) : x = x0 :=
  hS.1 (hF.1 (hT.1 h))

/-- (a) A monomial map with an inverse-exponent map (mutual
inverses on the whole type, zero included) is bijective. The
locked instance is `X^(2^a+1)` with `gcd(2^a+1, 2^n-1)=1`. -/
theorem monomial_bijective_v12 {α : Type} {F G : α → α}
    (hFG : ∀ x, G (F x) = x) (hGF : ∀ x, F (G x) = x) :
    BijectiveV12 F :=
  ⟨fun x y h => by rw [← hFG x, ← hFG y, h], fun y => ⟨G y, hGF y⟩⟩

/-- (b) Polar kernel uniqueness: under the explicit hypotheses
that the polar map `B` (for a nonzero combination `c`, with
`n` odd and `gcd(a,n)=1` in the locked instance) has kernel
exactly `{0, u}`, every nonzero kernel vector equals `u`.
This one-dimensional kernel is the content behind rank `n-1`
via rank-nullity, declared, not reproved in core Lean. -/
theorem polar_kernel_unique_v12 {α : Type} [Zero α] {B : α → α} {u : α}
    (hker : ∀ v, B v = 0 ↔ v = 0 ∨ v = u)
    {v w : α} (hv : B v = 0) (hw : B w = 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) :
    v = w := by
  rcases (hker v).mp hv with h | h
  · exact absurd h hv0
  · rcases (hker w).mp hw with h' | h'
    · exact absurd h' hw0
    · rw [h, h']

/-- (c) Uniform guessing bound only: at most one of `2^n`
guesses can hit a unique planted vector, i.e. the success
count times `2^n` is at most `2^n`. No hardness follows. -/
theorem guessing_bound_v12 {hits n : Nat} (h : hits ≤ 1) :
    hits * 2 ^ n ≤ 2 ^ n := by
  calc hits * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ h
    _ = 2 ^ n := Nat.one_mul _

/-- (d) Entered hardness hypothesis. Neither proved nor
claimed true; any conditional claim must carry it explicitly. -/
def MqHardV12 (p : Prop) : Prop := p

/-- (d) Conditional hardness is exactly the entered hypothesis. -/
theorem conditional_hardness_v12 {p : Prop} (h : MqHardV12 p) : p := h

/-- Central refutation, abstract form: a cross-only left side
`Q` vanishing on every basis vector cannot equal a trapdoor
map `P` that is nonzero on some basis vector. -/
theorem cross_only_ne_trapdoor_v12 {α β : Type} [Zero β] {Q P : α → β}
    {e : α} (hQ : Q e = 0) (hP : P e ≠ 0) : Q ≠ P := by
  intro h
  exact hP (h ▸ hQ)

/-- Central refutation, concrete Bool model: the cross-only
form `x₁∧x₂` vanishes on the basis vector `(true,false)`,
while the identity trapdoor does not. -/
theorem cross_only_bool_v12 :
    (fun x : Bool × Bool => x.1 && x.2) (true, false) = false ∧
    (fun x : Bool × Bool => x.1) (true, false) = true :=
  ⟨rfl, rfl⟩

/-- Honesty needs the diagonal condition: if `P x = Q x ⊕ L x`
(in an additive group model) and `L x ≠ 0`, then `Q x ≠ P x`,
so the planted vector need not satisfy the public system. -/
theorem honest_needs_diagonal_v12 {q l : Bool}
    (hl : l = true) : q ≠ (q ^^ l) := by
  rw [hl]
  cases q <;> decide

/-- (R3) Publishing inverse data collapses the task: with a
known inverse map, every target is solvable. -/
theorem published_cert_solves_v12 {α : Type} {P G : α → α}
    (h : ∀ x, P (G x) = x) (y : α) : ∃ x, P x = y :=
  ⟨G y, h y⟩

/-- (R4) Flat fitness does not prove hardness: constant fitness
coexists with a trivially known solution. -/
theorem flat_fitness_not_hard_v12 :
    ∃ (fitness : Nat → Nat) (sol : Nat),
      (∀ x, fitness x = 0) ∧ sol = 0 :=
  ⟨fun _ => 0, 0, fun _ => rfl, rfl⟩

/-- (R6) Maximal-rank hypothesis alone does not imply a
hardness predicate: countermodel with rank hypothesis true
and hardness false. -/
theorem rank_not_hardness_v12 :
    ∃ (rankHyp hard : Prop), rankHyp ∧ ¬ hard :=
  ⟨True, False, trivial, fun h => h⟩

/-- (R8) Conditioning changes the claim: success on an accepted
subset does not imply success on the whole space. -/
theorem conditioning_changes_claim_v12 :
    ∃ (accepted : Nat → Prop) (good : Nat → Prop),
      (∀ x, accepted x → good x) ∧ ¬ (∀ x, good x) :=
  ⟨fun x => x = 0, fun x => x = 0, fun _ h => h, fun h => by
    have := h 1
    exact Nat.one_ne_zero this⟩

#print axioms bijective_comp_v12
#print axioms uniqueness_comp_v12
#print axioms monomial_bijective_v12
#print axioms polar_kernel_unique_v12
#print axioms guessing_bound_v12
#print axioms conditional_hardness_v12
#print axioms cross_only_ne_trapdoor_v12
#print axioms cross_only_bool_v12
#print axioms honest_needs_diagonal_v12
#print axioms published_cert_solves_v12
#print axioms flat_fitness_not_hard_v12
#print axioms rank_not_hardness_v12
#print axioms conditioning_changes_claim_v12
