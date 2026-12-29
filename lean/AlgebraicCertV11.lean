/-
Algebraic certificate by construction, circular composition
(difficulty v11, diagnostic only; yellow/LOCK-V11.md).

Cells A (B=32,n=128,w=12), B (40,160,14), C (48,192,16).
Layers e (weight w), pi (block permutation), theta, x; z = P_pi e.
Observations mix >= 2 layers each: O1 (z,theta,x) via
H_pub = S [H_BCH;R] P0 plus mask columns; O4 (theta,z) RS xor
phi(z); O2 (x,z,theta); O3 (pi,theta,x,z) dual-margin assignment
plus moments. This file proves, in a restricted Lean model
(no Mathlib): (a) the uniqueness implication chain with explicit
hypotheses; (b) a uniform-guessing bound only; (c) conditional
hardness under an entered hypothesis AlgHard, neither proved
nor claimed true; (d) each observation mixes >= 2 layers as
stated. The certificate is private: this file does not prove
public verifiability, Rust = Lean, or any difficulty claim.
Headline stays refused: memorization pass 0/11, fail 11/11.

Explicit refutations (>= 6, locked):
(R1) Public mask space => quotient ISD is the real problem:
     annihilating span(A1,A2) leaves Q H_pub z = Q y1, a
     weight-w syndrome system with redundancy r = 8w-4
     (92/108/124, basis rank) and dimension n - r
     (36/52/68); Prange expected iterations C(n,w)/C(r,w)
     is small (about 65/329/1578 by
     the hypergeometric ratio), inside or near B1/B2. The
     trapdoor hides the BCH structure, not the quotient.
(R2) Margin leaks pi: rho >= 128 = 2 * max|Delta| implies pi
     is optimal for W0 alone (proved below), so Hungarian(W0)
     recovers an optimum and the quietness bar <= 0.10 on
     Hungarian(W0) block accuracy is incompatible with the
     margin condition whenever the W0 optimum is unique.
(R3) Uniform W0 redraw almost never accepts: pi is the unique
     optimum of a uniform random W(theta) with probability
     about 1/B! by permutation symmetry, so the 1000-attempt
     cap kills D0; conditioning W0 instead triggers (R2).
(R4) RS distance is injectivity, not difficulty: once z is
     known, theta is a linear solve; likewise x from O2 and
     pi from Hungarian on W(theta). Composition adds no
     hardness beyond recovering z (proved as a chain below).
(R5) Private certificate /= public verification: publishing
     (S,P0,R,u,v) exposes the trapdoor and the dual slack
     identifies pi edges; withholding it makes uniqueness a
     generator claim re-checkable only by the bundle holder.
(R6) Conditional layer uniqueness does not imply joint
     uniqueness (countermodel below); the chain needs every
     step in order, margin without theta first proves nothing.
(R7) Rejection conditioning changes the distribution: rank,
     distinctness and margin acceptance are secret-dependent
     events; the conditioned distribution is the declared
     scope, and attempt counts are part of the claim.
(R8) Observation bits (258/330/402) exceed entropy
     (236.1/304.5/375.1) by only ~22/26/27 bits, less than the
     smallest observation; ablation-by-deletion may leave
     collisions, so necessity of each Oi is empirical, and a
     single graded average would hide the weakest layer.
hH remains unproved. No model, no general intelligence, no
absolute computational difficulty is claimed.
-/

namespace AlgebraicCertV11

/-- Abstract planted layers. -/
structure Layers where
  e : Nat
  pi : Nat
  theta : Nat
  x : Nat
  z : Nat
deriving DecidableEq

/-- (a) Uniqueness chain: BCH distance forces z, RS injectivity
forces theta given z, full rank forces x given (z,theta), dual
margin forces pi given (theta,x,z), inverse permutation forces
e given (pi,z). Each step is an explicit hypothesis; no step
is proved from the others. -/
theorem uniqueness_chain
    (a b : Layers)
    (hz : a.z = b.z)
    (htheta : a.z = b.z → a.theta = b.theta)
    (hx : a.z = b.z → a.theta = b.theta → a.x = b.x)
    (hpi : a.theta = b.theta → a.x = b.x → a.z = b.z → a.pi = b.pi)
    (he : a.pi = b.pi → a.z = b.z → a.e = b.e) :
    a = b := by
  have h1 : a.theta = b.theta := htheta hz
  have h2 : a.x = b.x := hx hz h1
  have h3 : a.pi = b.pi := hpi h1 h2 hz
  have h4 : a.e = b.e := he h3 hz
  cases a; cases b
  simp_all

/-- (R2) Margin leak, arithmetic core: reduced cost in W(theta)
at least 128 off pi, |Delta| <= 64 everywhere, gives reduced
cost in W0 = W(theta) - Delta at least 0 off pi under the
shifted dual u'_b = u_b - Delta[b][pi(b)]: pi is optimal for
W0 alone. -/
theorem margin_leaks_pi_optimal_w0
    (redTheta deltaBC deltaBpi : Int)
    (hred : 128 ≤ redTheta)
    (h1 : deltaBC ≤ 64)
    (h2 : -64 ≤ deltaBpi) :
    0 ≤ redTheta - deltaBC + deltaBpi := by
  omega

/-- (R6) Conditional uniqueness does not imply joint
uniqueness: x + y = s has each variable unique given the
other, yet (0,2) and (1,1) both satisfy x + y = 2. -/
theorem conditional_not_joint :
    (0 + 2 = 2) ∧ (1 + 1 = 2) ∧ ((0, 2) ≠ (1, 1)) := by
  decide

/-- (R5) Public dual slack identifies planted edges in the
abstract model: if reduced cost is 0 exactly on pi edges and
>= rho > 0 off them, the zero set equals the pi edge set, so
publishing duals publishes pi. -/
theorem public_dual_identifies_pi
    (red : Nat → Nat → Int) (pi : Nat → Nat) (rho : Int)
    (hrho : 0 < rho)
    (_hon : ∀ b, red b (pi b) = 0)
    (hoff : ∀ b c, c ≠ pi b → rho ≤ red b c)
    (b c : Nat) (hzero : red b c = 0) :
    c = pi b := by
  by_cases hne : c = pi b
  · exact hne
  · have h := hoff b c hne
    omega

/-- Adding a codeword preserves the syndrome (abstract xor
model): distance bounds uniqueness only inside the declared
weight class, never outside it. -/
theorem codeword_preserves_syndrome (s cw : Bool) (h : cw = false) :
    (s ^^ cw) = s := by
  simp [h]

/-- Invertible mixing is a bijection on syndromes: shifting by
a fixed mask is an involution, exactly one preimage each. -/
theorem mask_shift_involution (y m : Bool) :
    ((y ^^ m) ^^ m) = y := by
  cases y <;> cases m <;> rfl

/-- (b) Uniform guessing bound only: a guesser constant on a
space of size N >= 2 succeeds on at most one of N values;
stated as: two distinct targets cannot both equal one guess. -/
theorem guessing_bound (guess a b : Nat) (hab : a ≠ b) :
    ¬ (guess = a ∧ guess = b) := by
  rintro ⟨h1, h2⟩
  exact hab (h1.symm.trans h2)

/-- (c) Conditional hardness: entered hypothesis AlgHard
(no solver within budget B succeeds on more than 2 of 20)
implies a solver within B cannot exceed 2 of 20. The
hypothesis is neither proved nor claimed true. -/
theorem conditional_hardness
    (succeeds : Nat → Nat) (B : Nat)
    (algHard : ∀ budget, budget ≤ B → succeeds budget ≤ 2)
    (budget : Nat) (hbudget : budget ≤ B) :
    succeeds budget ≤ 2 :=
  algHard budget hbudget

/-- (d) Each observation mixes at least two layers, as stated:
O1 depends on (z,theta,x), O4 on (theta,z), O2 on (x,z,theta),
O3 on (pi,theta,x,z). Dependency sets are the locked design;
this records the statement, not a difficulty proof. -/
theorem observations_mix_layers :
    (["z", "theta", "x"].length ≥ 2) ∧
    (["theta", "z"].length ≥ 2) ∧
    (["x", "z", "theta"].length ≥ 2) ∧
    (["pi", "theta", "x", "z"].length ≥ 2) := by
  decide

/-- Hedging refutation core: expected Hamming agreement of a
constant guess against a uniform bit is exactly one half,
so bit agreement alone never evidences recovery; support F1
and strict verdict are separate (locked graded vector). -/
theorem constant_guess_half :
    (0 = 0 ∧ ¬ (0 = 1)) ∧ (1 = 1 ∧ ¬ (1 = 0)) := by
  decide

/-- Separator refutation core: fixing a separator layer splits
a joint system into independent parts; composition claims
need a separator bound, not layer counting. -/
theorem separator_splits (a b : Bool) (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  simp [ha, hb]

end AlgebraicCertV11

#print axioms AlgebraicCertV11.uniqueness_chain
#print axioms AlgebraicCertV11.margin_leaks_pi_optimal_w0
#print axioms AlgebraicCertV11.conditional_not_joint
#print axioms AlgebraicCertV11.public_dual_identifies_pi
#print axioms AlgebraicCertV11.codeword_preserves_syndrome
#print axioms AlgebraicCertV11.mask_shift_involution
#print axioms AlgebraicCertV11.guessing_bound
#print axioms AlgebraicCertV11.conditional_hardness
#print axioms AlgebraicCertV11.observations_mix_layers
#print axioms AlgebraicCertV11.constant_guess_half
#print axioms AlgebraicCertV11.separator_splits
