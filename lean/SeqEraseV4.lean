/-
SEQ-ERASE (difficulty v4, diagnostic only) — restricted model.

Locked design (yellow/LOCK-V4.md): 8 registers, values modulo 8,
initial state given in the prompt, operations applied in order,
full final state asked. This file proves, in a restricted Lean
model of that operation set:

(a) erase is many-to-one in general: two states differing only at
    the erase target (sources distinct from the target) give one
    identical result after ERASE-ADD and after ERASE-FOLD, so no
    inverse function recovers the old target value always;
(b) a bounded-memory bound with the restriction hypothesis
    explicit in the statement: if a summary collides two states
    whose answers differ under a declared suffix, any solver that
    is a function of the summary only errs on at least one of
    them; a concrete forgetful summary instance is included;
(c) determinism / certificate replay soundness in the restricted
    model: replaying the operation list from the initial state
    gives the unique final state, and chunked replay is exact.

Explicit refutations (at least three, as locked):
(R1) the sequence alone is not hard: an exact simulator always
     succeeds and its result is unique;
(R2) erase alone is not hard: erasing a register that is not
     asked about leaves the asked register unchanged, and the
     erased register's new value is fully determined by its
     sources (certainty, not difficulty);
(R3) length alone is not difficulty: arbitrarily long decoupled
     operation lists preserve every other register, and an
     arbitrarily long repeated-swap sequence is the identity;
(R4) coupling alone at small register count does not force
     error: without the memory restriction an exact solver
     exists (identity summary), so the bound in (b) is entirely
     carried by its explicit restriction hypothesis. Priced
     enumeration remark: the full state space here is
     8^8 = 16777216 states; enumeration is a priced diagnostic,
     not a free cheap solver, and no theorem here prices it.

No Rust = Lean equality is claimed, and no language-model
difficulty follows from these theorems. The initial state being
given in the prompt is part of the locked design; without it the
final state is not determined by the operations alone.
-/

namespace SeqEraseV4

/-- Registers `R0..R7`. -/
abbrev Reg := Fin 8

/-- A state assigns a natural to each register; operation results
are reduced modulo 8, matching the presented digit semantics for
values in `0..7`. -/
abbrev State := Reg → Nat

/-- Point update of one register. -/
def update (s : State) (i : Reg) (v : Nat) : State :=
  fun x => if x = i then v else s x

/-- The locked operation set. -/
inductive Op where
  | swap (i j : Reg)
  | add (i j : Reg) (c : Nat)
  | sub (i j : Reg)
  | cond (i j k : Reg)
  | eraseAdd (i a b : Reg) (c : Nat)
  | eraseFold (i a b : Reg) (c : Nat)
deriving DecidableEq

/-- Exact operation semantics: reads see values just before the
operation, writes take effect immediately, arithmetic modulo 8.
`COND` branches on the parity of the condition register before
the operation. Erase discards the old target value. -/
def applyOp (s : State) : Op → State
  | .swap i j => update (update s i (s j)) j (s i)
  | .add i j c => update s i ((s i + s j + c) % 8)
  | .sub i j => update s i ((s i % 8 + 8 - s j % 8) % 8)
  | .cond i j k =>
      if s k % 2 = 0 then update (update s i (s j)) j (s i)
      else update s i ((s i + s j) % 8)
  | .eraseAdd i a b c => update s i ((s a + s b + c) % 8)
  | .eraseFold i a b c => update s i ((2 * (s a % 4) + (s b % 2) + c) % 8)

/-- Replay an operation list from an initial state. -/
def run (ops : List Op) (s : State) : State :=
  ops.foldl applyOp s

/- (a) Erase is many-to-one, in general. -/

/-- ERASE-ADD: two states agreeing everywhere except possibly at
the target, with both sources distinct from the target, give
identical states after the erase. The old target value is lost. -/
theorem eraseAdd_many_to_one (s t : State) (i a b : Reg) (c : Nat)
    (ha : a ≠ i) (hb : b ≠ i)
    (hagree : ∀ x, x ≠ i → s x = t x) :
    applyOp s (.eraseAdd i a b c) = applyOp t (.eraseAdd i a b c) := by
  funext x
  by_cases hx : x = i
  · subst hx
    simp [applyOp, update, hagree a ha, hagree b hb]
  · simp [applyOp, update, hx, hagree x hx]

/-- ERASE-FOLD: same many-to-one statement for the fold erase. -/
theorem eraseFold_many_to_one (s t : State) (i a b : Reg) (c : Nat)
    (ha : a ≠ i) (hb : b ≠ i)
    (hagree : ∀ x, x ≠ i → s x = t x) :
    applyOp s (.eraseFold i a b c) = applyOp t (.eraseFold i a b c) := by
  funext x
  by_cases hx : x = i
  · subst hx
    simp [applyOp, update, hagree a ha, hagree b hb]
  · simp [applyOp, update, hx, hagree x hx]

/-- No inverse function recovers the old erase target always:
any purported inverse would have to return two different old
values on one identical post-erase state. -/
theorem eraseAdd_no_inverse (i a b : Reg) (c : Nat)
    (ha : a ≠ i) (hb : b ≠ i) :
    ¬ ∃ inv : State → Nat,
        ∀ s, inv (applyOp s (.eraseAdd i a b c)) = s i := by
  rintro ⟨inv, hinv⟩
  let s : State := fun _ => 0
  let t : State := update s i 1
  have hagree : ∀ x, x ≠ i → s x = t x := by
    intro x hx
    simp [t, update, hx]
  have heq := eraseAdd_many_to_one s t i a b c ha hb hagree
  have h1 := hinv s
  have h2 := hinv t
  rw [heq] at h1
  rw [h1] at h2
  simp [s, t, update] at h2

/- (b) Bounded memory, restriction hypothesis explicit. -/

/-- If a summary `m` collides two states `s` and `t` whose
answers differ under a declared suffix, then every solver that
is a function of the summary only errs on at least one of them.
The collision and the separating suffix are explicit hypotheses
of the statement; nothing here restricts a solver that sees the
full prompt or writes intermediate state. -/
theorem bounded_memory_solver_errors {Summary β : Type}
    (m : State → Summary) (suffix : State → State)
    (answer : State → β) (s t : State)
    (hcollide : m s = m t)
    (hseparate : answer (suffix s) ≠ answer (suffix t))
    (solver : Summary → β) :
    solver (m s) ≠ answer (suffix s) ∨
      solver (m t) ≠ answer (suffix t) := by
  by_cases h : solver (m s) = answer (suffix s)
  · right
    intro h2
    apply hseparate
    rw [← h, ← h2, hcollide]
  · left
    exact h

/-- Concrete forgetful summary: a summary that zeroes register
`i` collides the all-zero state with the state differing only at
`i`, and under the identity suffix the answers at `i` differ, so
a solver seeing only that summary errs on at least one. -/
theorem forgetful_summary_solver_errors (i : Reg)
    (solver : State → Nat) :
    solver (update (fun _ => 0) i 0) ≠ 0 ∨
      solver (update (update (fun _ => 0) i 1) i 0) ≠ 1 := by
  have hcollide :
      update (fun _ => 0 : State) i 0 =
        update (update (fun _ => 0 : State) i 1) i 0 := by
    funext x
    by_cases hx : x = i
    · subst hx
      simp [update]
    · simp [update, hx]
  have h := bounded_memory_solver_errors
    (fun s : State => update s i 0) id (fun s : State => s i)
    (fun _ => 0) (update (fun _ => 0) i 1)
    hcollide (by simp [update]) solver
  simpa [update] using h

/- (c) Determinism and certificate replay soundness. -/

/-- Chunked replay is exact: splitting the operation list does
not change the result (checkpointing is sound). -/
theorem run_append (ops₁ ops₂ : List Op) (s : State) :
    run (ops₁ ++ ops₂) s = run ops₂ (run ops₁ s) := by
  simp [run, List.foldl_append]

/-- Certificate soundness: if replay from the initial state
gives the certified final state, that final state is the unique
replay result. -/
theorem certificate_sound (ops : List Op) (initial final : State)
    (hcert : run ops initial = final) :
    ∀ y, run ops initial = y → y = final := by
  intro y hy
  rw [← hy, hcert]

/-- Determinism of replay. -/
theorem run_deterministic (ops : List Op) (s x y : State)
    (hx : run ops s = x) (hy : run ops s = y) : x = y := by
  rw [← hx, hy]

/- Refutations. -/

/-- (R1) The sequence alone is not hard: the exact simulator
always produces a final state, and it is unique. Any difficulty
claim must therefore be about a restricted solver or a model
without intermediate writing, never about the sequence itself. -/
theorem exact_simulator_always_solves (ops : List Op) (s : State) :
    ∃ final, run ops s = final ∧
      ∀ y, run ops s = y → y = final :=
  ⟨run ops s, rfl, fun _y hy => hy.symm⟩

/-- (R2a) Erase alone is not hard: erasing a register that is
not asked about leaves the asked register unchanged. -/
theorem erase_unasked_irrelevant (s : State) (i a b r : Reg)
    (c : Nat) (hr : r ≠ i) :
    applyOp s (.eraseAdd i a b c) r = s r := by
  simp [applyOp, update, hr]

/-- (R2b) The erased register's new value is fully determined
by its sources: erase leaks certainty about the new value at
the same time as it destroys the old one. -/
theorem eraseAdd_value_determined_by_sources (s : State)
    (i a b : Reg) (c : Nat) :
    applyOp s (.eraseAdd i a b c) i = (s a + s b + c) % 8 := by
  simp [applyOp, update]

/-- (R2c) Same determination for ERASE-FOLD. -/
theorem eraseFold_value_determined_by_sources (s : State)
    (i a b : Reg) (c : Nat) :
    applyOp s (.eraseFold i a b c) i =
      (2 * (s a % 4) + (s b % 2) + c) % 8 := by
  simp [applyOp, update]

/-- An operation writes only register `i` (both written
registers of swap/cond are `i`). -/
def writesOnly (i : Reg) : Op → Prop
  | .swap a b => a = i ∧ b = i
  | .add a _ _ => a = i
  | .sub a _ => a = i
  | .cond a b _ => a = i ∧ b = i
  | .eraseAdd a _ _ _ => a = i
  | .eraseFold a _ _ _ => a = i

/-- One decoupled operation preserves every other register. -/
theorem applyOp_preserves_of_writesOnly {op : Op} {i r : Reg}
    (h : writesOnly i op) (hr : r ≠ i) (s : State) :
    applyOp s op r = s r := by
  cases op <;> simp_all [applyOp, update, writesOnly] <;> split <;> simp [update, hr]

/-- (R3a) Length alone is not difficulty: an arbitrarily long
decoupled operation list (every operation writing only `i`)
preserves every other register exactly, so an independent
per-register tracker solves it at any length. -/
theorem run_preserves_of_writesOnly (ops : List Op) {i r : Reg}
    (h : ∀ op ∈ ops, writesOnly i op) (hr : r ≠ i) (s : State) :
    run ops s r = s r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
      have hstep : run (op :: ops) s = run ops (applyOp s op) := rfl
      rw [hstep,
        ih (fun o ho => h o (List.mem_cons_of_mem op ho)) (applyOp s op)]
      exact applyOp_preserves_of_writesOnly (h op (by simp)) hr s

/-- Swapping the same pair twice is the identity. -/
theorem swap_swap (s : State) (i j : Reg) :
    applyOp (applyOp s (.swap i j)) (.swap i j) = s := by
  funext x
  by_cases hxj : x = j
  · rw [hxj]
    by_cases hji : j = i
    · subst hji
      simp [applyOp, update]
    · simp [applyOp, update, Ne.symm hji]
  · by_cases hxi : x = i
    · rw [hxi]
      have hne : i ≠ j := by
        intro h
        apply hxj
        rw [hxi, h]
      simp [applyOp, update, hne]
    · simp [applyOp, update, hxj, hxi]

/-- (R3b) An arbitrarily long repeated-swap sequence (even
length) is the identity: nominal length `T` alone, without
coupling, carries no difficulty. -/
theorem long_swap_sequence_trivial (s : State) (i j : Reg)
    (n : Nat) :
    run (List.replicate (2 * n) (.swap i j)) s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hrep :
          List.replicate (2 * (n + 1)) (Op.swap i j) =
            Op.swap i j :: Op.swap i j ::
              List.replicate (2 * n) (Op.swap i j) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          List.replicate_succ, List.replicate_succ]
      rw [hrep]
      show run (List.replicate (2 * n) (.swap i j))
          (applyOp (applyOp s (.swap i j)) (.swap i j)) = s
      rw [swap_swap]
      exact ih

/-- (R4) Without the memory restriction there is no forced
error: the identity summary with the exact solver answers every
state correctly under any suffix. The bounded-memory conclusion
is carried entirely by its explicit restriction hypothesis;
coupling at this register count alone forces nothing. -/
theorem unrestricted_summary_no_error {β : Type}
    (suffix : State → State) (answer : State → β) :
    ∃ (m : State → State) (solver : State → β),
      ∀ s, solver (m s) = answer (suffix s) :=
  ⟨id, fun s => answer (suffix s), fun _ => rfl⟩

#print axioms eraseAdd_many_to_one
#print axioms eraseFold_many_to_one
#print axioms eraseAdd_no_inverse
#print axioms bounded_memory_solver_errors
#print axioms forgetful_summary_solver_errors
#print axioms run_append
#print axioms certificate_sound
#print axioms run_deterministic
#print axioms exact_simulator_always_solves
#print axioms erase_unasked_irrelevant
#print axioms eraseAdd_value_determined_by_sources
#print axioms eraseFold_value_determined_by_sources
#print axioms applyOp_preserves_of_writesOnly
#print axioms run_preserves_of_writesOnly
#print axioms swap_swap
#print axioms long_swap_sequence_trivial
#print axioms unrestricted_summary_no_error

end SeqEraseV4
