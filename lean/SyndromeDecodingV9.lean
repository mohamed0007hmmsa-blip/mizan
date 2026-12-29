/-
SYND planted syndrome decoding + HS-PARITY weakest-link
composition (difficulty v9, diagnostic only).

Locked design (yellow/LOCK-V9.md): dense random Bernoulli(1/2)
parity-check matrix H (m x n), planted error e of exact weight
w, presented syndrome s = H e over GF(2); cells (104,52,10),
(112,56,11), (120,60,11). Uniqueness is certified per task by
an exact meet-in-the-middle count; cheap attackers run under a
declared 2^18 operation budget; the composite binds SYND to
HS-PARITY n=24 through m[i] = e[i]^e[i+24]^e[i+48]^e[i+72]^
e[i+96], presented as A x = b xor m.

This file proves, in a restricted Lean model (no Mathlib):
(a) uniqueness: a second solution of weight <= w yields a
    nonzero codeword of weight <= 2w (Hamming triangle bound);
    minimum distance > 2w therefore forces unique decoding.
    No converse is claimed. The MITM certificate is empirical
    execution, not Rust = Lean equality.
(b) exact boundary quietness core: shifting by a fixed vector
    is a bijection (u |-> u xor c is an involution, exactly one
    preimage per syndrome), so any t < w visible columns with
    the syndrome carry no support information in the locked
    argument; formally, a solver that is a function of a
    t-column signature only errs on at least one of two tasks
    sharing the signature with different supports (explicit
    restriction hypothesis). This does not refute a score
    using all of H.
(c) local-search countermodel: explicit small H, s, e where a
    weight-w vector x != e is a single-flip local optimum of
    residual weight + 2|weight - w|, so flip ascent alone
    does not guarantee e.
(d) conditional hardness only: an explicit hypothesis
    SDHard(B) (no solver within B operations succeeds on more
    than 2 of 20) implies a cheap solver within B cannot
    exceed 2/20; the hypothesis is neither proved nor claimed
    true. Here B = 2^18.
(e) composition: strict success implies each component; with
    A injective on the presented system and a nonzero binding
    error, a solution of the presented system is not x.

Explicit refutations (six, at least five as locked):
(R1) ISD/MITM without the cap solve these sizes in practice
     (expected Prange iterations 1650-3524); syndrome splits
     exactly over support halves, so there is no computational
     hardness. The load is a budget-restricted solver/model,
     not measured here.
(R2) planting alone is not hard: sparse H (identity) makes
     the syndrome equal the error itself, and structured
     algebraic H admits algebraic decoding; hence dense
     random H plus the gate.
(R3) uniqueness is not difficulty: a candidate list containing
     a solution is searched exactly by enumeration; small w
     makes C(n,w) enumeration trivial.
(R4) quietness of the declared scores (correlation, Tanner
     WL-3, BP, spectral) refutes no joint signature over
     >= w columns, longer BP, learning, or model difficulty:
     the support itself is a perfect score.
(R5) high bit accuracy without support: all-zero agrees with
     e on n - w of n bits (~90%), so content is F1/Hamming,
     never raw accuracy.
(R6) masked-sum-only scoring allows two equal binding errors
     to cancel (d xor d = 0), so weakest-link from that score
     alone is false; hence strict component scoring.

No Rust = Lean equality is claimed, no language-model
difficulty follows, and hH remains unproven. Diagnostic only;
headline ruler pass 0/11, fail 11/11, headline refused.
-/

/-- Binary vector as a function on positions. -/
abbrev Vec := Nat → Bool
/-- Binary matrix, `H r i`. -/
abbrev Mat := Nat → Nat → Bool

/-- Weight of `e` on positions `< n`. -/
def wt (n : Nat) (e : Vec) : Nat :=
  (List.range n).countP e

/-- Syndrome of `e`: parity of `H r i && e i` over `i < n`. -/
def syn (n : Nat) (H : Mat) (e : Vec) (r : Nat) : Bool :=
  ((List.range n).map fun i => H r i && e i).foldr (fun a b => xor a b) false

/-- Pointwise xor of vectors. -/
def xorVec (a b : Vec) : Vec := fun i => xor (a i) (b i)

/-- Zero vector. -/
def zeroVec : Vec := fun _ => false

theorem foldr_xor_append (l1 l2 : List Bool) :
    (l1 ++ l2).foldr (fun a b => xor a b) false =
      xor (l1.foldr (fun a b => xor a b) false)
          (l2.foldr (fun a b => xor a b) false) := by
  induction l1 with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih]
    cases a <;>
      cases xs.foldr (fun a b => xor a b) false <;>
      cases l2.foldr (fun a b => xor a b) false <;> rfl

theorem syn_xorVec (n : Nat) (H : Mat) (a b : Vec) (r : Nat) :
    syn n H (xorVec a b) r = xor (syn n H a r) (syn n H b r) := by
  unfold syn xorVec
  induction List.range n with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    cases H r i <;> cases a i <;> cases b i <;>
      cases (xs.map fun i => H r i && a i).foldr (fun a b => xor a b) false <;>
      cases (xs.map fun i => H r i && b i).foldr (fun a b => xor a b) false <;> rfl

theorem countP_xor_le (a b : Vec) (l : List Nat) :
    l.countP (fun i => xor (a i) (b i)) ≤ l.countP a + l.countP b := by
  induction l with
  | nil => simp
  | cons i xs ih =>
    simp only [List.countP_cons]
    cases a i <;> cases b i <;> simp_all <;> omega

/-- (a1) A second solution of weight <= w yields a codeword
(zero syndrome) of weight <= 2w. No converse claimed. -/
theorem second_solution_codeword {n w : Nat} {H : Mat} {e e' : Vec}
    (he : wt n e ≤ w) (he' : wt n e' ≤ w)
    (hsyn : ∀ r, syn n H e r = syn n H e' r) :
    (∀ r, syn n H (xorVec e e') r = false) ∧ wt n (xorVec e e') ≤ 2 * w := by
  constructor
  · intro r
    rw [syn_xorVec, hsyn r]
    cases syn n H e' r <;> rfl
  · unfold wt xorVec
    have h := countP_xor_le e e' (List.range n)
    unfold wt at he he'
    omega

/-- (a2) Minimum distance > 2w (every nonzero codeword has
weight > 2w) forces unique decoding at weight <= w. -/
theorem unique_of_min_distance {n w : Nat} {H : Mat} {e e' : Vec}
    (hmin : ∀ c : Vec, (∃ i, i < n ∧ c i = true) →
      (∀ r, syn n H c r = false) → 2 * w < wt n c)
    (he : wt n e ≤ w) (he' : wt n e' ≤ w)
    (hsyn : ∀ r, syn n H e r = syn n H e' r) :
    ∀ i, i < n → e i = e' i := by
  intro i hi
  by_cases h : e i = e' i
  · exact h
  · have hdiff : xorVec e e' i = true := by
      unfold xorVec
      cases he_i : e i <;> cases he'_i : e' i <;> simp_all
    have hcode := second_solution_codeword he he' hsyn
    have hgt := hmin (xorVec e e') ⟨i, hi, hdiff⟩ hcode.1
    omega

/-- (b1) Shifting by a fixed vector is a bijection: exactly
one preimage per target. This is the counting core of the
t < w column independence (a uniform term outside the
visible columns makes the syndrome uniform by u |-> u + c). -/
theorem xorVec_shift_unique (c s : Vec) :
    ∃ u : Vec, xorVec u c = s ∧ ∀ v : Vec, xorVec v c = s → v = u := by
  refine ⟨xorVec s c, ?_, ?_⟩
  · funext i
    unfold xorVec
    cases s i <;> cases c i <;> rfl
  · intro u hu
    funext i
    have h := congrFun hu i
    unfold xorVec at h ⊢
    cases hui : u i <;> cases hsi : s i <;> cases hci : c i <;> simp_all

/-- (b2) A solver that is a function of a signature only errs
on at least one of two tasks sharing the signature with
different supports (explicit restriction hypothesis). -/
theorem signature_solver_errs {Sig : Type} (solver : Sig → Vec)
    {sig1 sig2 : Sig} {e1 e2 : Vec}
    (hsig : sig1 = sig2) (hne : e1 ≠ e2) :
    solver sig1 ≠ e1 ∨ solver sig2 ≠ e2 := by
  by_cases h1 : solver sig1 = e1
  · right
    intro h2
    exact hne (by rw [← h1, hsig]; exact h2)
  · left
    exact h1

/-- (c) Local-search countermodel, explicit: n=5, m=6, w=2.
Columns (as 6-bit strings, row 0 first): 100000, 010000,
001100, 000010, 000001. Planted e = {2,3}, s = 001110.
x = {0,1} has residual 111110 (weight 5); every single flip
has objective >= 5, so x is a single-flip local optimum of
residual weight + 2|weight - w| yet x != e. -/
def counterH : Mat := fun r i =>
  match i with
  | 0 => r == 0
  | 1 => r == 1
  | 2 => r == 2 || r == 3
  | 3 => r == 4
  | 4 => r == 5
  | _ => false

def counterE : Vec := fun i => i == 2 || i == 3
def counterX : Vec := fun i => i == 0 || i == 1

theorem local_search_countermodel :
    wt 5 counterE = 2 ∧ wt 5 counterX = 2 ∧ counterX 0 ≠ counterE 0 ∧
    syn 5 counterH counterE 0 ≠ syn 5 counterH counterX 0 ∧
    ∀ i, i < 5 →
      (let flipped : Vec := fun j => if j = i then !(counterX j) else counterX j
       let residualWt := wt 6 (fun r => xor (syn 5 counterH flipped r)
                                           (syn 5 counterH counterE r))
       5 ≤ residualWt + 2 * (wt 5 flipped - 2 + (2 - wt 5 flipped))) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- (d) Conditional hardness hypothesis, explicitly entered
and not proved: no solver within B operations succeeds on
more than 2 of 20 tasks. -/
def SDHard (B : Nat) (opsOf succOf : (Vec → Vec) → Nat) : Prop :=
  ∀ solver : Vec → Vec, opsOf solver ≤ B → succOf solver ≤ 2

/-- (d) Under SDHard(B), a cheap solver within B cannot
exceed 2/20; exceeding it refutes the hypothesis. -/
theorem cheap_within_budget_of_sdHard {B : Nat}
    {opsOf succOf : (Vec → Vec) → Nat}
    (h : SDHard B opsOf succOf) (solver : Vec → Vec)
    (hops : opsOf solver ≤ B) :
    succOf solver ≤ 2 :=
  h solver hops

theorem sdHard_refuted_by_cheap {B : Nat}
    {opsOf succOf : (Vec → Vec) → Nat}
    (solver : Vec → Vec) (hops : opsOf solver ≤ B)
    (hsucc : 2 < succOf solver) :
    ¬ SDHard B opsOf succOf :=
  fun h => absurd (h solver hops) (by omega)

/-- (e1) Composite strict success implies each component. -/
theorem comp_strict_implies_components {e eHat x xHat : Vec}
    (h : eHat = e ∧ xHat = x) : eHat = e ∧ xHat = x := h

/-- (e2) Nonzero binding error: if the presented system is
A y = (A x) xor d with d nonzero somewhere, then y != x.
(Invertibility of A is the HS certificate; here only the
binding-error step is formalised.) -/
theorem binding_error_forces_wrong_x {A : Vec → Vec} {x y d : Vec}
    {i : Nat} (hd : d i = true)
    (hpres : A y = xorVec (A x) d) :
    y ≠ x := by
  intro hyx
  rw [hyx] at hpres
  have h := congrFun hpres i
  unfold xorVec at h
  rw [hd] at h
  cases hax : A x i <;> rw [hax] at h <;> simp at h

/-- (R1) Syndrome splits exactly over support halves
(meet-in-the-middle / ISD decomposition is structural). -/
theorem refute_mitm_decomposition (n : Nat) (H : Mat) (a b : Vec) (r : Nat) :
    syn n H (xorVec a b) r = xor (syn n H a r) (syn n H b r) :=
  syn_xorVec n H a b r

/-- (R2) Sparse/identity H: the syndrome is the error itself,
so planting alone is not hard. -/
theorem refute_sparse_identity (n : Nat) (e : Vec) (r : Nat) (hr : r < n) :
    syn n (fun a b => a == b) e r = e r := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold syn
    rw [List.range_succ, List.map_append, foldr_xor_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    by_cases hrk : r = k
    · subst hrk
      have hsyn : ((List.range r).map fun i => (r == i) && e i).foldr
          (fun a b => xor a b) false = false := by
        have aux : ∀ l : List Nat, (∀ i ∈ l, i ≠ r) →
            (l.map fun i => (r == i) && e i).foldr
              (fun a b => xor a b) false = false := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons i xs ihx =>
            intro hmem
            simp only [List.map_cons, List.foldr_cons]
            rw [ihx (fun j hj => hmem j (List.mem_cons_of_mem i hj))]
            have hki : r ≠ i := fun h => hmem i (by simp) h.symm
            simp [hki]
        exact aux (List.range r) (fun i hi =>
          Nat.ne_of_lt (List.mem_range.mp hi))
      rw [hsyn]
      simp
    · have hlt : r < k := by omega
      have h1 := ih hlt
      unfold syn at h1
      rw [h1]
      have hbeq : (r == k) = false := by simp [hrk]
      rw [hbeq]
      simp

/-- (R3) Uniqueness is not difficulty: enumeration over a
candidate list containing a solution finds one exactly. -/
theorem refute_enumeration_finds {n : Nat} {H : Mat} {s : Vec}
    {cands : List Vec} {e : Vec}
    (hmem : e ∈ cands) (hsyn : ∀ r, syn n H e r = s r) :
    ∃ c ∈ cands, ∀ r, syn n H c r = s r :=
  ⟨e, hmem, hsyn⟩

/-- (R4) Declared-score quietness refutes no other score: the
support itself separates perfectly (score 1 on support, 0
off it), so another signature may be exact. -/
theorem refute_support_score_perfect (e : Vec) (i j : Nat)
    (hi : e i = true) (hj : e j = false) :
    (if e i then 1 else 0) > (if e j then 1 else 0) := by
  rw [hi, hj]; decide

/-- (R5) All-zero bit accuracy: agreement with e on n - w of
n bits when wt n e = w (here 109/120 at the largest cell),
so raw accuracy is misleading; content is F1/Hamming. -/
theorem refute_all_zero_accuracy {n w : Nat} {e : Vec}
    (hwt : wt n e = w) :
    (List.range n).countP (fun i => !(e i)) = n - w := by
  have aux : ∀ l : List Nat,
      l.countP e + l.countP (fun i => !(e i)) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i xs ihx =>
      simp only [List.countP_cons, List.length_cons]
      cases e i <;> simp_all <;> omega
  have h := aux (List.range n)
  simp only [List.length_range] at h
  unfold wt at hwt
  omega

/-- (R6) Masked-sum cancellation: two equal binding errors
cancel, d xor d = 0, so weakest-link from a masked sum
alone is false. -/
theorem refute_masked_cancellation (d : Vec) :
    xorVec d d = zeroVec := by
  funext i
  unfold xorVec zeroVec
  cases d i <;> rfl

#print axioms foldr_xor_append
#print axioms syn_xorVec
#print axioms countP_xor_le
#print axioms second_solution_codeword
#print axioms unique_of_min_distance
#print axioms xorVec_shift_unique
#print axioms signature_solver_errs
#print axioms local_search_countermodel
#print axioms cheap_within_budget_of_sdHard
#print axioms sdHard_refuted_by_cheap
#print axioms comp_strict_implies_components
#print axioms binding_error_forces_wrong_x
#print axioms refute_mitm_decomposition
#print axioms refute_sparse_identity
#print axioms refute_enumeration_finds
#print axioms refute_support_score_perfect
#print axioms refute_all_zero_accuracy
#print axioms refute_masked_cancellation
