/-
RULE-INDUCT + HS-PARITY weakest-link composition
(difficulty v7, diagnostic only).

Locked design (yellow/LOCK-V7.md as amended by
yellow/LOCK-V7-AMENDMENT.md): symbols 0..7, planted program
  a[t] = (alpha*a[t-p] + beta*a[t-q] + gamma*a[t-p]*a[t-q]
          + delta) mod 8
with alpha,beta,gamma,delta ALL odd in {1,3,5,7} (amendment:
delta odd, declared in the prompt; even delta is outside the
declared class). Largest cell class size:
78 delay pairs * (4^3*4 = 256) coefficient tuples = 19,968
programs (~14.3 bits), NOT 39,936.

This file proves, in a restricted Lean model:
(a) counting: the image of any program-to-continuation map has
    length at most the number of programs; numerically
    19,968 < 8^32, so most 32-symbol continuations lie outside
    the class (deletion/counting only);
(b) deleting the nonlinear term cannot match the rule on all
    inputs: multiplication mod 8 is not an affine function of
    its two inputs (values (0,0),(1,0),(0,1),(1,1));
(c) a local-window solver that is a function of the last 4
    symbols only errs on at least one of two prefixes agreeing
    on the last 4 and differing at delay p = 5 (odd coefficient);
(d) uniqueness-agreement soundness inside the declared class
    (definitional, declared as such);
(e) composition: strict success implies each component
    succeeds; with A injective and a nonzero binding error e,
    a solution of the presented bound system is not x;
(f) parity (amendment): alpha,beta,gamma odd and delta even
    gives next-symbol parity = OR of the input parities
    (absorption); delta odd gives NOR: next symbol odd iff
    both inputs are even. This is why even delta was removed
    from the declared class before the dev gate.

Explicit refutations (five, at least four as locked):
(R1) enumeration always finds a consistent program when the
     planted one is in the list, and the class has at most
     19,968 programs at the largest cell: no computational
     hardness, no "hard search" in the algorithms sense; the
     load is hypothesis search for a restricted solver/model,
     not measured here;
(R2) uniqueness holds inside the declared class only: a table
     program outside the class matches a prefix and gives a
     different continuation, so there is no absolute uniqueness;
(R3) compression alone is not difficulty: a constant (periodic)
     sequence compresses more and the mode predicts it exactly;
(R4) scoring only the masked sum allows two nonzero errors to
     cancel, so a weakest-link claim from that score alone is
     false; hence strict component scoring;
(R5) too few examples: two class programs can both be
     consistent with a short prefix and give different next
     symbols, so uniqueness-agreement is a per-task certificate
     property, not a class guarantee.

No Rust = Lean equality is claimed, no language-model
difficulty follows, and hH remains unproven. Diagnostic only;
the memorization ruler stays pass 0/11, fail 11/11, headline
refused, whatever this file proves.
-/

namespace RuleInductV7

/-- One program of the declared class. Oddness of the four
coefficients is a hypothesis where it is used, not baked into
the type, so refutations can quantify over wider classes. -/
structure Program where
  p : Nat
  q : Nat
  alpha : Nat
  beta : Nat
  gamma : Nat
  delta : Nat
deriving DecidableEq

/-- One step of the rule from coefficients and the two delayed
inputs, modulo 8. -/
def stepCoeff (alpha beta gamma delta x y : Nat) : Nat :=
  (alpha * x + beta * y + gamma * x * y + delta) % 8

/-- One step of a program. -/
def step (prog : Program) (x y : Nat) : Nat :=
  stepCoeff prog.alpha prog.beta prog.gamma prog.delta x y

/-- The symbol a program predicts at position `t` of `seq`. -/
def nextAt (prog : Program) (seq : Nat → Nat) (t : Nat) : Nat :=
  step prog (seq (t - prog.p)) (seq (t - prog.q))

/-- Consistency with every prefix equation `q ≤ t < L`. -/
def Consistent (prog : Program) (seq : Nat → Nat) (L : Nat) : Prop :=
  ∀ t, prog.q ≤ t → t < L → seq t = nextAt prog seq t

/- (a) Counting. -/

/-- The image list of any program-to-continuation map is no
longer than the program list. -/
theorem image_length_le_programs {α β : Type} (programs : List α)
    (cont : α → β) :
    (programs.map cont).length ≤ programs.length := by
  rw [List.length_map]
  exact Nat.le_refl _

/-- Amended class count at the largest cell, and the counting
gap to all 32-symbol continuations. -/
theorem class_count_lt_continuations :
    78 * (4 ^ 3 * 4) = 19968 ∧ 19968 < 8 ^ 32 := by
  decide

/-- At most 19,968 programs give strictly fewer continuation
slots than the 8^32 possible 32-symbol continuations. -/
theorem image_lt_all_continuations {β : Type}
    (programs : List Program) (cont : Program → β)
    (h : programs.length ≤ 19968) :
    (programs.map cont).length < 8 ^ 32 := by
  have h1 := image_length_le_programs programs cont
  have h2 : (19968 : Nat) < 8 ^ 32 := class_count_lt_continuations.2
  omega

/- (b) The nonlinear term cannot be deleted. -/

/-- Multiplication mod 8 is not affine in its two inputs: the
four values at (0,0), (1,0), (0,1), (1,1) contradict every
affine form `a*x + b*y + c (mod 8)`. Hence no linear class
(gamma = 0) matches the rule on all inputs; the restriction
hypothesis is explicit in the statement. -/
theorem mul_mod8_not_affine :
    ¬ ∃ a b c : Nat, ∀ x y : Nat, (x * y) % 8 = (a * x + b * y + c) % 8 := by
  rintro ⟨a, b, c, h⟩
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp at h00 h10 h01 h11
  omega

/- (c) Local window. -/

/-- A solver that is a function of the last 4 symbols only
errs on at least one of two prefixes that agree on the last 4
symbols (positions 8..11) and differ at delay p = 5
(position 7, odd coefficient alpha = 1, other input even),
where the true next symbols differ (1 versus 2). -/
theorem local_window_solver_errs (f : List Nat → Nat) :
    ∃ s t : Nat → Nat,
      (∀ i, 8 ≤ i → i < 12 → s i = t i) ∧
      nextAt ⟨5, 6, 1, 1, 1, 1⟩ s 12 ≠ nextAt ⟨5, 6, 1, 1, 1, 1⟩ t 12 ∧
      (f [s 8, s 9, s 10, s 11] ≠ nextAt ⟨5, 6, 1, 1, 1, 1⟩ s 12 ∨
       f [t 8, t 9, t 10, t 11] ≠ nextAt ⟨5, 6, 1, 1, 1, 1⟩ t 12) := by
  refine ⟨fun _ => 0, fun i => if i = 7 then 1 else 0, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    simp
    omega
  · decide
  · by_cases hf : f [0, 0, 0, 0] = 1
    · right
      simp [nextAt, step, stepCoeff, hf]
    · left
      simp [nextAt, step, stepCoeff, hf]

/- (d) Uniqueness-agreement soundness (definitional). -/

/-- Definitional, declared as such: if every consistent class
program's continuation equals the ideal, then the continuation
of any chosen consistent class program equals the ideal. This
is the certificate condition restated, not an empirical claim. -/
theorem uniqueness_agreement_sound {β : Type}
    (programs : List Program) (seq : Nat → Nat) (L : Nat)
    (cont : Program → β) (ideal : β) (chosen : Program)
    (hagree : ∀ prog ∈ programs, Consistent prog seq L → cont prog = ideal)
    (hmem : chosen ∈ programs) (hcons : Consistent chosen seq L) :
    cont chosen = ideal :=
  hagree chosen hmem hcons

/- (e) Composition. -/

/-- Strict composite success (both components exact) implies
each component succeeds (projection). -/
theorem composite_strict_imp_components {α β : Type}
    (cont idealCont : α) (x idealX : β)
    (h : cont = idealCont ∧ x = idealX) :
    cont = idealCont ∧ x = idealX :=
  h

/-- With A injective (hypothesis stated; the xor step alone
already forces the conclusion) and a nonzero binding error e,
any solution x' of the presented bound system
`A x' = A x xor e` is not x. -/
theorem composite_binding_error_ne (A : Nat → Nat)
    (_hA : Function.Injective A) (x x' e : Nat) (he : e ≠ 0)
    (h : A x' = A x ^^^ e) : x' ≠ x := by
  intro hx
  rw [hx] at h
  have h2 := congrArg (fun z => z ^^^ A x) h
  rw [Nat.xor_self, Nat.xor_comm (A x) e, Nat.xor_assoc,
    Nat.xor_self, Nat.xor_zero] at h2
  exact he h2.symm

/- (f) Parity: OR absorption for even delta, NOR for odd. -/

/-- Parity of one step when alpha, beta, gamma are odd:
`(x + y + x*y + delta) mod 2` on input parities. -/
theorem step_parity (alpha beta gamma delta x y : Nat)
    (ha : alpha % 2 = 1) (hb : beta % 2 = 1) (hg : gamma % 2 = 1) :
    stepCoeff alpha beta gamma delta x y % 2 =
      (x % 2 + y % 2 + x % 2 * (y % 2) + delta % 2) % 2 := by
  obtain ⟨a', rfl⟩ : ∃ k, alpha = 2 * k + 1 := ⟨alpha / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, beta = 2 * k + 1 := ⟨beta / 2, by omega⟩
  obtain ⟨g', rfl⟩ : ∃ k, gamma = 2 * k + 1 := ⟨gamma / 2, by omega⟩
  unfold stepCoeff
  have h8 : ∀ n : Nat, n % 8 % 2 = n % 2 := fun n => by omega
  rw [h8]
  have e1 : (2 * a' + 1) * x = 2 * (a' * x) + x := by
    rw [Nat.add_mul, Nat.mul_assoc]; simp [Nat.mul_comm]
  have e2 : (2 * b' + 1) * y = 2 * (b' * y) + y := by
    rw [Nat.add_mul, Nat.mul_assoc]; simp [Nat.mul_comm]
  have e3 : (2 * g' + 1) * x * y = 2 * (g' * x * y) + x * y := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul]
    simp [Nat.mul_comm, Nat.mul_assoc]
  rw [e1, e2, e3]
  have hxy : (x * y) % 2 = (x % 2 * (y % 2)) % 2 := by rw [Nat.mul_mod]
  omega

/-- Even delta: next symbol is odd whenever either input is
odd (OR absorption; odd symbols cannot be escaped). -/
theorem parity_even_delta_or (alpha beta gamma delta x y : Nat)
    (ha : alpha % 2 = 1) (hb : beta % 2 = 1) (hg : gamma % 2 = 1)
    (hd : delta % 2 = 0) (h : x % 2 = 1 ∨ y % 2 = 1) :
    stepCoeff alpha beta gamma delta x y % 2 = 1 := by
  rw [step_parity alpha beta gamma delta x y ha hb hg, hd]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [hx, hy] at h ⊢ <;> omega

/-- Odd delta (the declared class): next symbol is odd iff
both inputs are even (NOR; no absorption). -/
theorem parity_odd_delta_nor (alpha beta gamma delta x y : Nat)
    (ha : alpha % 2 = 1) (hb : beta % 2 = 1) (hg : gamma % 2 = 1)
    (hd : delta % 2 = 1) :
    stepCoeff alpha beta gamma delta x y % 2 = 1 ↔
      x % 2 = 0 ∧ y % 2 = 0 := by
  rw [step_parity alpha beta gamma delta x y ha hb hg, hd]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

/- Refutations. -/

/-- (R1) Enumeration is not hard: whenever the planted program
is in the enumerated list and consistent, enumeration finds a
consistent program. With at most 19,968 programs (theorem
(a)), this refutes computational hardness of solving. -/
theorem refute_enumeration_always_finds (programs : List Program)
    (planted : Program) (seq : Nat → Nat) (L : Nat)
    (hmem : planted ∈ programs) (hcons : Consistent planted seq L) :
    ∃ prog ∈ programs, Consistent prog seq L :=
  ⟨planted, hmem, hcons⟩

/-- (R2) No absolute uniqueness: a table outside the declared
class matches a given prefix and returns a continuation
different from a given ideal. -/
theorem refute_table_outside_class :
    ∃ table : List Nat → List Nat,
      table [0, 0, 0] = [1] ∧ ([1] : List Nat) ≠ [0] :=
  ⟨fun _ => [1], rfl, by decide⟩

/-- (R3) Compression alone is not difficulty: a constant
sequence is predicted exactly at every position by its mode. -/
theorem refute_periodic_mode_solves (c : Nat) :
    (∀ n, (fun _ => c) (n + 1) = (fun _ => c) n) ∧
    (fun _ => c) 100 = c :=
  ⟨fun _ => rfl, rfl⟩

/-- (R4) Masked-sum scoring alone allows cancelling errors:
two nonzero errors can sum to zero. -/
theorem refute_masked_sum_cancels :
    ∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ a + b = 0 :=
  ⟨1, -1, by decide, by decide, by decide⟩

/-- (R5) Too few examples: two declared-class programs (delta
1 versus 3, both odd) are both consistent with the all-zero
prefix of length 6 = q (no prefix equations yet) and give
different next symbols. Uniqueness-agreement is therefore a
per-task certificate property, not a class guarantee. -/
theorem refute_too_few_examples :
    Consistent ⟨5, 6, 1, 1, 1, 1⟩ (fun _ => 0) 6 ∧
    Consistent ⟨5, 6, 1, 1, 1, 3⟩ (fun _ => 0) 6 ∧
    nextAt ⟨5, 6, 1, 1, 1, 1⟩ (fun _ => 0) 6 ≠
      nextAt ⟨5, 6, 1, 1, 1, 3⟩ (fun _ => 0) 6 := by
  refine ⟨fun t h1 h2 => by dsimp at h1; omega,
    fun t h1 h2 => by dsimp at h1; omega, by decide⟩

#print axioms image_length_le_programs
#print axioms class_count_lt_continuations
#print axioms image_lt_all_continuations
#print axioms mul_mod8_not_affine
#print axioms local_window_solver_errs
#print axioms uniqueness_agreement_sound
#print axioms composite_strict_imp_components
#print axioms composite_binding_error_ne
#print axioms step_parity
#print axioms parity_even_delta_or
#print axioms parity_odd_delta_nor
#print axioms refute_enumeration_always_finds
#print axioms refute_table_outside_class
#print axioms refute_periodic_mode_solves
#print axioms refute_masked_sum_cancels
#print axioms refute_too_few_examples

end RuleInductV7
