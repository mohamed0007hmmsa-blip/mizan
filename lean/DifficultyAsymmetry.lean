/-
  DifficultyAsymmetry.lean — difficulty-asymmetry round v2,
  2026-12-28. Companion to
  `crates/engine-complexity/src/difficulty_asymmetry.rs`.
  Self-contained Lean 4.36.0 core only, no imports, no sorry,
  no native_decide, no empirical axioms. Every theorem has a
  `#print axioms` line at the end of the file.

  Mohamed's idea, stated honestly: a generator that plants a
  solution makes a fresh puzzle cheaply, while solving from the
  prompt loads a capability cheap shortcuts do not have, and
  different families load different capabilities. Three planted
  families: HS-PARITY (global coupling), PERM-REL (relational
  chaining), PLAN-IRREV (lookahead / irreversible choice).

  HONEST BOUNDARY — read before citing any theorem here.
  Computational hardness is NOT AI difficulty. All three
  families have polynomial honest solvers (Gaussian elimination,
  chain following, reverse reachability), proved/refuted below
  in concrete form: nothing here is computationally hard, and
  nothing here proves a language model will fail or that success
  proves general capability (hH stays unproven). The
  unconditional bounds bind ONLY restricted solvers —
  equation-omitting (HS), bounded-depth chaining (PERM),
  h-local lookahead (PLAN) — plus output/guessing. Query bounds
  do NOT bind a full-prompt LLM with chain-of-thought: the
  measured solver receives the whole prompt at once (R1 below).
  Conditional hardness (noisy parity / LPN-style, fixed-depth
  TC0-style) appears ONLY as an explicit hypothesis parameter,
  never as a proven fact. AI difficulty of these families is
  empirical and must be measured on real models, fresh seeds.
  Diagnostic only: headline stays refused (memorization ruler
  pass 0/11, fail 11/11) regardless of this file.

  One lock claim is REFUTED here, not proved: for PERM-REL,
  omitting one successor edge does NOT leave two consistent
  orders when the start item is given (the two blocks
  concatenate in forced order). See
  `perm_omitted_edge_still_unique_concrete`. The PERM bound
  proved instead is bounded reachable depth, general in n
  and d for d < n-1, with the view defined honestly as the
  first d+1 reachable elements only (n and the label set are
  not in the view; a solver using label-set elimination at
  d = n-2 is not bound, and that limit is declared).

  Cited, not reproven: DifficultyLadder.lean (ladder arithmetic),
  ComplexityMechanisms.lean (permutation/bundle pricing),
  AdaptiveDifficulty.lean (bracket location). This file adds
  only planted-witness + certificate + restricted-model bounds.
-/

namespace DifficultyAsymmetry

/-! ## 0. Restricted-view machinery (the only unconditional engine) -/

/-- Injectivity, stated locally (core has no Bijective). -/
def Inj {α β : Type} (f : α → β) : Prop :=
  ∀ a b, f a = f b → a = b

/-- Surjectivity, stated locally. -/
def Surj {α β : Type} (f : α → β) : Prop :=
  ∀ b, ∃ a, f a = b

/-- Point update of a boolean vector. -/
def upd {n : Nat} (f : Fin n → Bool) (i : Fin n) (v : Bool) :
    Fin n → Bool :=
  fun j => if j = i then v else f j

/-- The omission/lookahead engine: if two instances have the
same restricted view but different answers, no solver whose
output depends only on that view is always correct. This binds
only solvers factoring through the view — a full-prompt solver
does not factor through a restricted view (R1). -/
theorem restricted_view_cannot_distinguish
    {Inst Ans View : Type} {view : Inst → View} {ans : Inst → Ans}
    {i1 i2 : Inst} (hview : view i1 = view i2)
    (hans : ans i1 ≠ ans i2) {solver : Inst → Ans}
    (hdep : ∃ f : View → Ans, ∀ i, solver i = f (view i)) :
    ¬ ∀ i, solver i = ans i := by
  obtain ⟨f, hf⟩ := hdep
  intro hall
  apply hans
  rw [← hall i1, ← hall i2, hf i1, hf i2, hview]

/-- Converse direction: if the answer factors through the view,
no omission countermodel exists for that view. Used to refute
the PERM omission claim honestly instead of faking it. -/
theorem view_determines_answer_no_countermodel
    {Inst Ans View : Type} {view : Inst → View} {ans : Inst → Ans}
    (h : ∃ recon : View → Ans, ∀ i, ans i = recon (view i)) :
    ¬ ∃ i1 i2, view i1 = view i2 ∧ ans i1 ≠ ans i2 := by
  obtain ⟨recon, hrecon⟩ := h
  rintro ⟨i1, i2, hview, hans⟩
  apply hans
  rw [hrecon i1, hrecon i2, hview]

/-- Generation / certificate / answer-space cost model. These
are declared cost functions of the abstract model, not measured
runtimes; the Rust measurement reports wall times separately. -/
def modelGenCost (n : Nat) : Nat := n * n

/-- Certificate-check cost in the abstract model. -/
def modelCertCost (n : Nat) : Nat := n * n

/-- Factorial, for the PERM answer space. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

theorem nat_lt_three_pow (n : Nat) : n < 3 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    rw [Nat.pow_succ]
    omega

/-! ## 1. HS-PARITY: planted secret, invertible parity system

Model: `A` is the linear map secret ↦ right-hand sides.
Invertibility-by-construction is proved below for the exact
Rust construction (elementary row operations from the
identity); the abstract uniqueness/omission theorems take
injectivity/surjectivity as explicit hypotheses. -/

/-- Uniqueness: an injective system has at most one secret. -/
theorem hs_unique_of_injective {n : Nat}
    {A : (Fin n → Bool) → (Fin n → Bool)} (hInj : Inj A)
    {x y b : Fin n → Bool} (hx : A x = b) (hy : A y = b) :
    x = y :=
  hInj x y (by rw [hx, hy])

/-- Certificate model: substitution accepts a candidate iff it
is the planted secret, under the injectivity hypothesis. -/
theorem hs_certificate_iff {n : Nat}
    {A : (Fin n → Bool) → (Fin n → Bool)} (hInj : Inj A)
    {planted candidate b : Fin n → Bool}
    (hplanted : A planted = b) :
    (A candidate = b ↔ candidate = planted) := by
  constructor
  · intro h
    exact hInj candidate planted (by rw [h, hplanted])
  · intro h
    rw [h, hplanted]

/-- Omission countermodel (unconditional, restricted model):
dropping equation `i` leaves a second secret agreeing on every
other equation and differing on equation `i`. Uses only
surjectivity of `A`. -/
theorem hs_omission_countermodel {n : Nat}
    {A : (Fin n → Bool) → (Fin n → Bool)} (hSurj : Surj A)
    (x : Fin n → Bool) (i : Fin n) :
    ∃ x', x' ≠ x ∧ (∀ j, j ≠ i → A x' j = A x j) ∧
      A x' i ≠ A x i := by
  obtain ⟨x', hx'⟩ := hSurj (upd (A x) i (Bool.not (A x i)))
  have hi : A x' i = Bool.not (A x i) := by
    rw [hx']
    simp [upd]
  have hne : A x' i ≠ A x i := by
    rw [hi]
    cases A x i <;> decide
  refine ⟨x', ?_, ?_, hne⟩
  · intro hEq
    apply hne
    rw [hEq]
  · intro j hj
    rw [hx']
    simp [upd, hj]

/-- A solver whose output does not depend on equation `i`
cannot always recover the secret. Restricted model only: a
solver reading all equations (Gaussian elimination) is
supposed to succeed — that is the capability being loaded. -/
theorem hs_omitting_solver_fails {n : Nat}
    {A : (Fin n → Bool) → (Fin n → Bool)} (hSurj : Surj A)
    (i : Fin n) {solver : (Fin n → Bool) → (Fin n → Bool)}
    (hdep : ∃ f : (Fin n → Bool) → (Fin n → Bool),
      ∀ b, solver b = f (fun j => if j = i then false else b j)) :
    ¬ ∀ x, solver (A x) = x := by
  obtain ⟨f, hf⟩ := hdep
  intro hall
  -- Any x works; pick the countermodel pair around an arbitrary
  -- secret obtained from surjectivity at the zero vector.
  obtain ⟨x, _⟩ := hSurj (fun _ => false)
  obtain ⟨x', hx'ne, hagree, _⟩ := hs_omission_countermodel hSurj x i
  apply hx'ne
  have hviews :
      (fun j => if j = i then false else A x' j) =
        (fun j => if j = i then false else A x j) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, hagree j hj]
  have h1 : solver (A x') = solver (A x) := by
    rw [hf (A x'), hf (A x), hviews]
  rw [hall x', hall x] at h1
  exact h1

/-- Unique preimage (named for what it proves; no distribution
is formalised here): with `A` bijective, every right-hand
side has exactly one preimage secret. -/
theorem hs_unique_preimage {n : Nat}
    {A : (Fin n → Bool) → (Fin n → Bool)}
    (hInj : Inj A) (hSurj : Surj A) (b : Fin n → Bool) :
    ∃ x, A x = b ∧ ∀ y, A y = b → y = x := by
  obtain ⟨x, hx⟩ := hSurj b
  exact ⟨x, hx, fun y hy => hInj y x (by rw [hy, hx])⟩

/-- Elementary row operation as a map on vectors: add
coordinate `i` into coordinate `j` (the Rust generator applies
exactly these operations to the rows of the identity). -/
def hsRowOp {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    Fin n → Bool :=
  upd v j (xor (v j) (v i))

/-- Each elementary operation is its own inverse (`i ≠ j`). -/
theorem hsRowOp_involutive {n : Nat} {i j : Fin n} (hij : i ≠ j)
    (v : Fin n → Bool) :
    hsRowOp i j (hsRowOp i j v) = v := by
  funext k
  by_cases hk : k = j
  · subst hk
    cases h1 : v k <;> cases h2 : v i <;>
      simp [hsRowOp, upd, hij, h1, h2]
  · simp [hsRowOp, upd, hk]

/-- Apply a list of elementary row operations in order. This
is the Lean model of the Rust HS construction: starting from
the identity matrix and applying row operations `row_j ^= row_i`
gives the matrix whose action on a secret is `hsApplyOps ops`. -/
def hsApplyOps {n : Nat} (ops : List (Fin n × Fin n))
    (v : Fin n → Bool) : Fin n → Bool :=
  ops.foldl (fun acc op => hsRowOp op.1 op.2 acc) v

theorem hsApplyOps_singleton_append {n : Nat}
    (ops : List (Fin n × Fin n)) (op : Fin n × Fin n)
    (v : Fin n → Bool) :
    hsApplyOps (ops ++ [op]) v =
      hsRowOp op.1 op.2 (hsApplyOps ops v) := by
  simp [hsApplyOps, List.foldl_append]

/-- The reverse operation list undoes the construction. -/
theorem hs_construction_inverse {n : Nat}
    (ops : List (Fin n × Fin n))
    (hops : ∀ op ∈ ops, op.1 ≠ op.2) (v : Fin n → Bool) :
    hsApplyOps ops.reverse (hsApplyOps ops v) = v := by
  induction ops generalizing v with
  | nil => simp [hsApplyOps]
  | cons op ops ih =>
    have hop : op.1 ≠ op.2 := hops op (by simp)
    have hops' : ∀ o ∈ ops, o.1 ≠ o.2 :=
      fun o ho => hops o (by simp [ho])
    have hcons : hsApplyOps (op :: ops) v =
        hsApplyOps ops (hsRowOp op.1 op.2 v) := rfl
    rw [List.reverse_cons, hsApplyOps_singleton_append, hcons,
      ih hops']
    exact hsRowOp_involutive hop v

/-- Invertibility by construction: the constructed map is
injective and surjective for every operation list with
`i ≠ j` throughout. No rank hypothesis is assumed. -/
theorem hs_construction_invertible {n : Nat}
    (ops : List (Fin n × Fin n))
    (hops : ∀ op ∈ ops, op.1 ≠ op.2) :
    Inj (hsApplyOps ops) ∧ Surj (hsApplyOps ops) := by
  constructor
  · intro a b h
    have h2 := congrArg (hsApplyOps ops.reverse) h
    rwa [hs_construction_inverse ops hops,
      hs_construction_inverse ops hops] at h2
  · intro b
    refine ⟨hsApplyOps ops.reverse b, ?_⟩
    have hops_rev : ∀ op ∈ ops.reverse, op.1 ≠ op.2 := by
      intro op ho
      exact hops op (by simpa using ho)
    have h := hs_construction_inverse ops.reverse hops_rev b
    rwa [List.reverse_reverse] at h

/-- Certificate uniqueness for the constructed system: a
candidate matching the planted right-hand side is the planted
secret, with no injectivity hypothesis. -/
theorem hs_construction_unique_certificate {n : Nat}
    (ops : List (Fin n × Fin n))
    (hops : ∀ op ∈ ops, op.1 ≠ op.2)
    {planted candidate : Fin n → Bool}
    (h : hsApplyOps ops candidate = hsApplyOps ops planted) :
    candidate = planted :=
  (hs_construction_invertible ops hops).1 candidate planted h

/-- Concrete invertible system and its explicit honest solver:
the unrestricted solver succeeds, refuting "the omission bound
applies to unrestricted solvers" and any computational-hardness
reading of HS-PARITY. -/
def hsConcreteA (p : Bool × Bool) : Bool × Bool :=
  (xor p.1 p.2, p.2)

/-- Explicit inverse of the concrete system. -/
def hsConcreteSolver (q : Bool × Bool) : Bool × Bool :=
  (xor q.1 q.2, q.2)

theorem hs_concrete_unique : Inj hsConcreteA := by
  intro a b h
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp_all [hsConcreteA]

theorem hs_unrestricted_solver_succeeds :
    ∀ p : Bool × Bool, hsConcreteSolver (hsConcreteA p) = p := by
  intro p
  obtain ⟨p1, p2⟩ := p
  cases p1 <;> cases p2 <;> rfl

/-- Weakest link (HS): a singleton equation reveals its bit for
free; coupling is exactly what removes this. This is why the
Rust generator plants a dense matrix, not a triangular one
whose row weights would leak a solving order. -/
theorem hs_singleton_equation_reveals_bit {n : Nat}
    {x b : Fin n → Bool} {i : Fin n} (h : x i = b i) :
    ∃ solver : (Fin n → Bool) → Bool, solver b = x i :=
  ⟨fun presented => presented i, h.symm⟩

/-- Ablation separation (HS): on the diagonal (identity)
system the identity solver is always correct, while on the
coupled system an equation-omitting solver fails
(`hs_omitting_solver_fails`). The load is the coupling. -/
theorem hs_ablation_separation {n : Nat}
    {A : (Fin n → Bool) → (Fin n → Bool)} (hSurj : Surj A)
    (i : Fin n) :
    (∀ x : Fin n → Bool, (fun v : Fin n → Bool => v) x = x) ∧
    ∀ solver : (Fin n → Bool) → (Fin n → Bool),
      (∃ f : (Fin n → Bool) → (Fin n → Bool),
        ∀ b, solver b = f (fun j => if j = i then false else b j)) →
      ¬ ∀ x, solver (A x) = x :=
  ⟨fun _ => rfl, fun _ hdep => hs_omitting_solver_fails hSurj i hdep⟩

/-- Generation-vs-guessing gap (HS), concrete locked size:
generation/certificate cost 24*24 against 2^24 secrets, plus
the omission bound. This is a restricted-model gap, NOT a
computational hardness gap: Gaussian elimination is polynomial
(`hs_unrestricted_solver_succeeds` in concrete form). -/
theorem hs_generation_vs_guessing_gap :
    modelGenCost 24 = 576 ∧ modelCertCost 24 = 576 ∧ 576 < 2 ^ 24 := by
  decide

/-! ## 2. PERM-REL: planted order, successor pairs

Model: `succ` is the successor function of the planted order;
the order is its iteration from the start item. -/

/-- The item at position `k` when following successors. -/
def orderAt (succ : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | k + 1 => succ (orderAt succ start k)

/-- Uniqueness / certificate model: any sequence starting at
`start` and following `succ` equals the planted iteration at
every position. -/
theorem perm_order_determined {succ : Nat → Nat} {start : Nat}
    {seq : Nat → Nat} (h0 : seq 0 = start)
    (hstep : ∀ k, seq (k + 1) = succ (seq k)) :
    ∀ k, seq k = orderAt succ start k := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    show seq (k + 1) = succ (orderAt succ start k)
    rw [hstep k, ih]

/-- Bounded-depth countermodel (unconditional, restricted
model): a solver seeing only the first chaining step
(order prefix of length 2) cannot distinguish orders
[0,1,2,3] and [0,1,3,2]. Depth must grow with n; a solver
following the whole chain is supposed to succeed. -/
theorem perm_bounded_depth_solver_fails
    {solver : List Nat → List Nat}
    (hdep : ∃ f : List Nat → List Nat,
      ∀ order, solver order = f (order.take 2)) :
    ¬ ∀ order : List Nat, solver order = order := by
  exact restricted_view_cannot_distinguish
    (view := fun order : List Nat => order.take 2)
    (ans := fun order : List Nat => order)
    (i1 := [0, 1, 2, 3]) (i2 := [0, 1, 3, 2])
    (by decide) (by decide) hdep

/-- Bounded reachable-depth view, defined honestly: a solver
that sees the start item and follows at most `d` successor
steps can reach exactly the first `d+1` elements of the order.
The view is those reachable elements (junk `0` beyond depth
`d`); it is NOT the first `d` presented pairs and NOT an
abstract answer prefix detached from reachability. Declared
limit: `n` and the label set are not part of this view, so a
solver that also uses label-set elimination at `d = n-2` is
not bound by the theorem below (see
`perm_depth_with_label_set_concrete`). -/
def permReachablePrefix (order : Nat → Nat) (d : Nat) :
    Nat → Nat :=
  fun k => if k ≤ d then order k else 0

/-- General countermodel family for bounded reachable depth:
for every `n ≥ 2` and every `d < n-1`, two orders of length
`n` (both injective on positions `< n`) agree on the first
`d+1` reachable elements and differ at the last position.
Order A is `0,1,…,n-1`; order B is `0,1,…,n-2,n`. -/
theorem perm_bounded_reachable_depth_countermodels
    {n d : Nat} (hn : 2 ≤ n) (hd : d < n - 1) :
    ∃ A B : Nat → Nat,
      (∀ k, k ≤ d → A k = B k) ∧ A (n - 1) ≠ B (n - 1) ∧
      (∀ a b, a < n → b < n → A a = A b → a = b) ∧
      (∀ a b, a < n → b < n → B a = B b → a = b) := by
  refine ⟨fun k => k, fun k => if k < n - 1 then k else n,
    ?_, ?_, ?_, ?_⟩
  · intro k hk
    show k = (if k < n - 1 then k else n)
    by_cases h : k < n - 1 <;> simp [h] <;> omega
  · show n - 1 ≠ (if n - 1 < n - 1 then n - 1 else n)
    by_cases h : n - 1 < n - 1 <;> simp [h] <;> omega
  · intro a b _ _ h
    exact h
  · intro a b ha hb h
    by_cases ha' : a < n - 1 <;> by_cases hb' : b < n - 1 <;>
      simp [ha', hb'] at h ⊢ <;> omega

/-- General bounded reachable-depth bound: for every `n ≥ 2`
and `d < n-1`, no solver whose output depends only on the
first `d+1` reachable elements is always correct. A solver
following the whole chain is supposed to succeed. -/
theorem perm_bounded_reachable_depth_solver_fails
    {n d : Nat} (hn : 2 ≤ n) (hd : d < n - 1)
    {solver : (Nat → Nat) → (Nat → Nat)}
    (hdep : ∃ f : (Nat → Nat) → (Nat → Nat),
      ∀ order, solver order = f (permReachablePrefix order d)) :
    ¬ ∀ order, solver order = order := by
  obtain ⟨A, B, hab, hne, _, _⟩ :=
    perm_bounded_reachable_depth_countermodels hn hd
  exact restricted_view_cannot_distinguish
    (view := fun order : Nat → Nat => permReachablePrefix order d)
    (ans := fun order : Nat → Nat => order)
    (i1 := A) (i2 := B)
    (by
      funext k
      by_cases hk : k ≤ d
      · simp [permReachablePrefix, hk, hab k hk]
      · simp [permReachablePrefix, hk])
    (by
      intro h
      apply hne
      rw [h])
    hdep

/-- Adjacency in a list, as a boolean (for decide checks). -/
def adjacent (a b : Nat) : List Nat → Bool
  | [] => false
  | [_] => false
  | x :: y :: rest => (x == a && y == b) || adjacent a b (y :: rest)

/-- Insertions of an element at every position. -/
def inserts (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (inserts x ys).map (fun l => y :: l)

/-- All permutations of a list. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (inserts x)

/-- Declared limit of the depth bound, concrete: with the
label set `{0,1,2,3}` known, the first `n-1 = 3` reachable
elements DO determine the order by elimination. The general
bound binds only solvers factoring through the reachable
prefix alone, as defined above. -/
theorem perm_depth_with_label_set_concrete :
    ∀ o ∈ perms [0, 1, 2, 3], o.take 3 = [0, 1, 2] →
      o = [0, 1, 2, 3] := by
  decide

/-- REFUTATION of the lock's PERM omission claim: with start 0
given, the remaining pairs [(0,1),(2,3)] (edge (1,2) omitted)
still admit exactly ONE consistent order among all
permutations of [0,1,2,3]. In general the two blocks
concatenate in forced order, so "omitting one edge leaves ≥2
consistent orders" is false as stated; the honest PERM bound
is bounded chaining depth (above), not omission. -/
theorem perm_omitted_edge_still_unique_concrete :
    ∀ o ∈ perms [0, 1, 2, 3], o.head? = some 0 →
      adjacent 0 1 o = true → adjacent 2 3 o = true →
      o = [0, 1, 2, 3] := by
  decide

/-- Ablation separation (PERM), concrete: input-order reading
solves pairs given in order and fails on a shuffled
presentation of the same chain. The load is the shuffle /
chaining, not the format. -/
def inputOrder (pairs : List (Nat × Nat)) : List Nat :=
  pairs.map Prod.fst ++
    (match pairs.getLast? with
     | some p => [p.2]
     | none => [])

theorem perm_ablation_separation_concrete :
    inputOrder [(0, 1), (1, 2), (2, 3)] = [0, 1, 2, 3] ∧
    inputOrder [(1, 2), (2, 3), (0, 1)] ≠ [0, 1, 2, 3] := by
  decide

/-- Weakest link (PERM): the first item is given for free (the
prompt states the start); difficulty is in the chaining depth
after it, which the bounded-depth countermodel prices. -/
theorem perm_start_given_free (succ : Nat → Nat) (start : Nat) :
    orderAt succ start 0 = start := rfl

/-- Generation-vs-guessing gap (PERM), concrete locked size:
linear generation against 24! orders. Restricted-model gap
only: following the chain is linear-time honest solving. -/
theorem perm_generation_vs_guessing_gap :
    modelGenCost 24 = 576 ∧ 24 < fact 24 ∧ fact 8 = 40320 := by
  decide

/-! ## 3. PLAN-IRREV: planted path, decoy edges into dead nodes

Concrete miniature (width 2 of the width-3 model): start 0,
layer 1 nodes {1,2}, layer 2 nodes {4,5}, goal 7. Instances A
and B share every edge out of start/layer 1 and differ only in
which layer-2 node reaches the goal. The general width-3
countermodel for any h < L follows the miniature. -/

/-- Edges of plan instance A: planted path [1,4]. -/
def planEdgesA : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 4), (2, 5), (4, 7)]

/-- Edges of plan instance B: planted path [2,5]. -/
def planEdgesB : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 4), (2, 5), (5, 7)]

/-- h-local view: edges whose source is within the first
`h` layers (here sources ≤ 3: start + layer 1). -/
def planLocalView (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  edges.filter (fun e => e.1 ≤ 3)

/-- Edge existence as a boolean. -/
def edgeExists (edges : List (Nat × Nat)) (a b : Nat) : Bool :=
  edges.any (fun e => e.1 == a && e.2 == b)

/-- A two-layer path is valid iff start→x, x→y, y→goal. -/
def planPathValid (edges : List (Nat × Nat)) (p : List Nat) : Bool :=
  match p with
  | [x, y] =>
    edgeExists edges 0 x && edgeExists edges x y &&
      edgeExists edges y 7
  | _ => false

/-- Uniqueness (concrete certificate check): in instance A the
only valid candidate path is [1,4]; in B only [2,5]. -/
theorem plan_unique_concrete :
    (∀ p ∈ [[1, 4], [1, 5], [2, 4], [2, 5]],
      planPathValid planEdgesA p = true → p = [1, 4]) ∧
    (∀ p ∈ [[1, 4], [1, 5], [2, 4], [2, 5]],
      planPathValid planEdgesB p = true → p = [2, 5]) := by
  decide

/-- Lookahead countermodel (unconditional, restricted model):
A and B are identical in the h-local view but require
different first moves, so no h-local solver is always correct.
A solver with full lookahead / reverse reachability is
supposed to succeed. -/
theorem plan_lookahead_countermodel :
    planLocalView planEdgesA = planLocalView planEdgesB ∧
    ([1, 4] : List Nat) ≠ [2, 5] := by
  decide

theorem plan_hlocal_solver_fails
    {solver : List (Nat × Nat) → List Nat}
    (hdep : ∃ f : List (Nat × Nat) → List Nat,
      ∀ edges, solver edges = f (planLocalView edges)) :
    ¬ (solver planEdgesA = [1, 4] ∧ solver planEdgesB = [2, 5]) := by
  obtain ⟨f, hf⟩ := hdep
  rintro ⟨hA, hB⟩
  have hviews : planLocalView planEdgesA = planLocalView planEdgesB :=
    plan_lookahead_countermodel.1
  rw [hf planEdgesA, hviews, ← hf planEdgesB, hB] at hA
  exact plan_lookahead_countermodel.2 hA.symm

/-! ### PLAN general lookahead bound (width 3, any `h < L`)

General countermodel family mirroring the v2 Rust design:
three slot chains per layer (planted slot `s ∈ {0,1}`, forward
decoy slot `1-s`, backward decoy slot `2`), identity chain
edges, START into slots 0 and 1, backward-decoy edges into the
planted slot only from layer `h` onward, GOAL from the planted
and backward-decoy last-layer nodes, SINK from the forward
decoy. Node encoding: layer `i` slot `x` is `i*3+x`,
START is `3*L`, GOAL is `3*L+1`, SINK is `3*L+2`. -/

/-- START terminal encoding for `L` layers. -/
def planStart (L : Nat) : Nat := 3 * L

/-- GOAL terminal encoding for `L` layers. -/
def planGoal (L : Nat) : Nat := 3 * L + 1

/-- SINK terminal encoding for `L` layers. -/
def planSink (L : Nat) : Nat := 3 * L + 2

/-- Edge predicate of the general PLAN countermodel family
with planted slot `s` and decoy-into-planted edges only from
layer `h` onward. -/
def planGeneralEdge (L h s : Nat) (a b : Nat) : Prop :=
  (a = planStart L ∧ (b = 0 ∨ b = 1)) ∨
  (∃ i x, i + 1 < L ∧ x < 3 ∧ a = i * 3 + x ∧
    b = (i + 1) * 3 + x) ∨
  (∃ i, h ≤ i ∧ i + 1 < L ∧ a = i * 3 + 2 ∧
    b = (i + 1) * 3 + s) ∨
  (a = (L - 1) * 3 + s ∧ b = planGoal L) ∨
  (a = (L - 1) * 3 + 2 ∧ b = planGoal L) ∨
  (a = (L - 1) * 3 + (1 - s) ∧ b = planSink L)

/-- `h`-local view: edges whose source is START or lies in a
layer `< h`. -/
def planGeneralLocalView (L h s : Nat) (a b : Nat) : Prop :=
  planGeneralEdge L h s a b ∧
    (a = planStart L ∨ (a < 3 * L ∧ a / 3 < h))

/-- The `h`-local view does not depend on the planted slot:
every `s`-dependent edge (decoy-into-planted from layer `h`
onward, planted-to-GOAL, forward-decoy-to-SINK) has source
layer `≥ h`, so it is outside the view when `h < L`. -/
theorem plan_general_view_independent {L h s t : Nat}
    (hh : h < L) (hs : s < 3) :
    ∀ a b, planGeneralLocalView L h s a b → planGeneralLocalView L h t a b := by
  intro a b hview
  obtain ⟨hedge, hsrc⟩ := hview
  refine ⟨?_, hsrc⟩
  rcases hedge with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exfalso
    obtain ⟨i, hi, hiL, ha, -⟩ := h3
    rcases hsrc with hs' | ⟨-, hdiv⟩
    · unfold planStart at hs'
      omega
    · rw [ha] at hdiv
      have hdiv' : (i * 3 + 2) / 3 = i := by omega
      omega
  · exfalso
    obtain ⟨ha, -⟩ := h4
    rcases hsrc with hs' | ⟨-, hdiv⟩
    · unfold planStart at hs'
      omega
    · rw [ha] at hdiv
      have hdiv' : ((L - 1) * 3 + s) / 3 = L - 1 := by omega
      omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exfalso
    obtain ⟨ha, -⟩ := h6
    rcases hsrc with hs' | ⟨-, hdiv⟩
    · unfold planStart at hs'
      omega
    · rw [ha] at hdiv
      have hdiv' : ((L - 1) * 3 + (1 - s)) / 3 = L - 1 := by
        omega
      omega

/-- Valid one-node-per-layer path in the general family. -/
def planGeneralPathValid (L h s : Nat) (p : Nat → Nat) : Prop :=
  (∀ i, i < L → p i < 3) ∧
  planGeneralEdge L h s (planStart L) (p 0) ∧
  (∀ i, i + 1 < L →
    planGeneralEdge L h s (i * 3 + p i) ((i + 1) * 3 + p (i + 1))) ∧
  planGeneralEdge L h s ((L - 1) * 3 + p (L - 1)) (planGoal L)

/-- Uniqueness in the general family: every valid path stays
on the planted slot at every layer. -/
theorem plan_general_unique_path {L h s : Nat}
    (hL : 1 ≤ L) (hs : s < 2) {p : Nat → Nat}
    (hvalid : planGeneralPathValid L h s p) :
    ∀ i, i < L → p i = s := by
  obtain ⟨hslot, hstart, hstep, hgoal⟩ := hvalid
  have hp0 : p 0 < 2 := by
    rcases hstart with ⟨-, hb⟩ | ⟨i, x, hiL, hx, ha, -⟩ |
      ⟨i, -, hiL, ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩
    · rcases hb with hb | hb <;> omega
    · unfold planStart at ha
      omega
    · unfold planStart at ha
      omega
    · unfold planStart at ha
      omega
    · unfold planStart at ha
      omega
    · unfold planStart at ha
      omega
  have hconst : ∀ i, i < L → p i = p 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      rfl
    | succ i ih =>
      intro hiL
      have hi : i < L := by omega
      have hpi : p i = p 0 := ih hi
      have hpi3 : p i < 3 := hslot i hi
      have hnext3 : p (i + 1) < 3 := hslot (i + 1) hiL
      rcases hstep i hiL with ⟨ha, -⟩ |
        ⟨i', x, -, hx, ha, hb⟩ | ⟨i', -, -, ha, -⟩ |
        ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨-, hb⟩
      · unfold planStart at ha
        omega
      · omega
      · omega
      · unfold planGoal at hb
        omega
      · unfold planGoal at hb
        omega
      · unfold planSink at hb
        omega
  have hlast : p (L - 1) = s := by
    have hlast_const : p (L - 1) = p 0 := hconst (L - 1) (by omega)
    rcases hgoal with ⟨ha, -⟩ | ⟨i, x, hiL, hx, -, hb⟩ |
      ⟨i, -, hiL, -, hb⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨-, hb⟩
    · unfold planStart at ha
      omega
    · unfold planGoal at hb
      omega
    · unfold planGoal at hb
      omega
    · omega
    · omega
    · unfold planSink planGoal at hb
      omega
  intro i hi
  rw [hconst i hi, ← hlast, hconst (L - 1) (by omega)]

/-- General lookahead countermodel: for every `h < L`
(width 3), the instances with planted slot 0 and planted
slot 1 are identical within `h` layers of START and require
different first moves. -/
theorem plan_general_lookahead_countermodel {L h : Nat}
    (hh : h < L) :
    (∀ a b, planGeneralLocalView L h 0 a b ↔ planGeneralLocalView L h 1 a b) ∧
    (∀ p, planGeneralPathValid L h 0 p → p 0 = 0) ∧
    (∀ p, planGeneralPathValid L h 1 p → p 0 = 1) := by
  refine ⟨fun a b => ⟨plan_general_view_independent hh (by decide) a b,
    plan_general_view_independent hh (by decide) a b⟩, ?_, ?_⟩
  · intro p hvalid
    exact plan_general_unique_path (by omega) (by decide) hvalid 0
      (by omega)
  · intro p hvalid
    exact plan_general_unique_path (by omega) (by decide) hvalid 0
      (by omega)

/-- No `h`-local solver (output depending only on the
`h`-local view) is always correct, for any `h < L`. A solver
with full lookahead / reverse reachability is supposed to
succeed. -/
theorem plan_general_hlocal_solver_fails {L h : Nat}
    (hh : h < L) {solver : (Nat → Nat → Prop) → Nat} :
    ¬ (solver (planGeneralLocalView L h 0) = 0 ∧
      solver (planGeneralLocalView L h 1) = 1) := by
  rintro ⟨h0, h1⟩
  have hviews : planGeneralLocalView L h 0 = planGeneralLocalView L h 1 := by
    funext a b
    exact propext ((plan_general_lookahead_countermodel hh).1 a b)
  rw [hviews, h1] at h0
  exact absurd h0 (by decide)

/-- Greedy reverse walking is ambiguous in the general
family: GOAL has both a planted and a backward-decoy
predecessor in the last layer, and START points into two
first-layer slots. This refutes the v1 miniature's
"goal-incoming reveals the last node" as a v2 claim. -/
theorem plan_general_goal_predecessors_ambiguous {L h : Nat} :
    planGeneralEdge L h 0 ((L - 1) * 3 + 0) (planGoal L) ∧
    planGeneralEdge L h 0 ((L - 1) * 3 + 2) (planGoal L) ∧
    planGeneralEdge L h 0 (planStart L) 0 ∧
    planGeneralEdge L h 0 (planStart L) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, Or.inr rfl⟩

/-- Abstract uniqueness / certificate model: if exactly one
node per layer is alive (can reach the goal) and both the
planted path and a candidate path choose alive nodes, they
agree at every layer. The Rust certificate rechecks the dead
set by reachability; a flag is not evidence. -/
theorem plan_unique_of_one_alive_per_layer
    {alive : Nat → Nat → Bool} {planted path : Nat → Nat}
    (huniq : ∀ layer a b, alive layer a = true →
      alive layer b = true → a = b)
    (hplanted : ∀ layer, alive layer (planted layer) = true)
    (hpath : ∀ layer, alive layer (path layer) = true) :
    ∀ layer, path layer = planted layer :=
  fun layer => huniq layer _ _ (hpath layer) (hplanted layer)

/-- Weakest link (PLAN miniature only): in the concrete
two-layer miniature, goal-incoming edges reveal the planted
last node. In the v2 general family this is false — GOAL has
a backward-decoy predecessor too
(`plan_general_goal_predecessors_ambiguous`). -/
theorem plan_goal_incoming_reveals_last :
    (planEdgesA.filter (fun e => e.2 == 7)).map Prod.fst = [4] ∧
    (planEdgesB.filter (fun e => e.2 == 7)).map Prod.fst = [5] := by
  decide

/-- Ablation separation (PLAN), concrete: with decoys removed
the greedy first-edge solver is forced onto the planted path;
with a decoy edge presented first it leaves the path. -/
def greedyFirstTarget (edges : List (Nat × Nat)) (src : Nat) :
    Option Nat :=
  (edges.find? (fun e => e.1 == src)).map Prod.snd

theorem plan_ablation_separation_concrete :
    greedyFirstTarget [(0, 1), (1, 4), (4, 7)] 0 = some 1 ∧
    greedyFirstTarget [(0, 2), (0, 1), (1, 4), (2, 5), (4, 7)] 0 =
      some 2 := by
  decide

/-- Generation-vs-guessing gap (PLAN): linear-in-L generation
against 3^L paths; guessing succeeds with probability at most
(1/3)^L in the abstract uniform model (one guess, 3^L paths).
Restricted-model gap only: reverse reachability is polynomial
honest solving. -/
theorem plan_generation_vs_guessing_gap :
    (∀ L : Nat, L < 3 ^ L) ∧ 3 * 14 < 3 ^ 14 ∧ 3 ^ 6 = 729 := by
  refine ⟨nat_lt_three_pow, by decide, by decide⟩

/-! ## 4. Mandatory refutations (red pre-attack R1, R3, R8,
R12, R14, plus planting-alone). Zero-refutation rounds return. -/

/-- R1 Query ≠ prompt: a table-lookup family where a solver
not depending on entry 1 cannot always answer, yet the
full-prompt solver (read the whole table, copy the entry)
always can, at output-length cost. Query/omission bounds do
not bind a solver handed the full prompt. -/
theorem r1_query_bound_not_prompt_bound :
    (∀ solver : List Nat → Nat,
      (∃ f : List Nat → Nat, ∀ t, solver t = f (t.take 1)) →
      ¬ (solver [10, 20] = 20 ∧ solver [10, 30] = 30)) ∧
    [10, 20].getD 1 0 = 20 ∧ [10, 30].getD 1 0 = 30 := by
  refine ⟨?_, rfl, rfl⟩
  intro solver hdep
  obtain ⟨f, hf⟩ := hdep
  rintro ⟨hA, hB⟩
  rw [hf [10, 20]] at hA
  rw [hf [10, 30]] at hB
  -- Both views are [10]; the two answers differ.
  have hviews : ([10, 20] : List Nat).take 1 = [10, 30].take 1 := rfl
  have hEq : f (([10, 20] : List Nat).take 1) =
      f (([10, 30] : List Nat).take 1) := by rw [hviews]
  rw [hA, hB] at hEq
  exact absurd hEq (by decide)

/-- R3 Schema memorizer: a solver that learned the schema
(follow successors) scores full on fresh instances with zero
instance memorization, while an empty-table memorizer fails.
Fresh instances do not defeat schema learning; difficulty
claims must price the schema solver, which is exactly the
honest solver here. -/
theorem r3_schema_memorizer_full_score :
    (∀ (succ : Nat → Nat) (start : Nat) (seq : Nat → Nat),
      seq 0 = start → (∀ k, seq (k + 1) = succ (seq k)) →
      ∀ k, seq k = orderAt succ start k) ∧
    orderAt (fun x => x + 1) 0 3 = 3 ∧
    (0 : Nat) ≠ 3 := by
  refine ⟨fun _ _ _ h0 hstep => perm_order_determined h0 hstep,
    rfl, by decide⟩

/-- R8 Planted marginal bias: a planted ensemble can leak —
here the mode guess 0 is correct on 3 of 4 planted answers,
beating the uniform bound 1/2 over {0,1}. Planting must be
quiet; HS-PARITY quietness is `hs_unique_preimage`, and the
Rust measurement checks cheap statistics per family. -/
theorem r8_planted_marginal_bias :
    ([0, 0, 0, 1] : List Nat).count 0 = 3 ∧
    2 * ([0, 0, 0, 1] : List Nat).count 0 >
      ([0, 0, 0, 1] : List Nat).length := by
  decide

/-- R12 Alternative solution / convention guessing: public
rules admit two solutions, the scorer accepts one; a perfect
rule-follower choosing the other scores 0. Measured difficulty
would be convention guessing, not capability — hence the
unique-ideal certificate gate in every family above. -/
theorem r12_alternative_solution_convention :
    ∃ x : Nat, (x = 0 ∨ x = 1) ∧ ¬ x = 0 := by
  exact ⟨1, Or.inr rfl, by decide⟩

/-- R14 Easy generation + easy solving, and planting alone
implies no hardness: the identity family is planted,
generated and solved by the same trivial procedure, always
correctly. The overstrong claim "every planted family defeats
every solver somewhere" is refuted. -/
theorem r14_planting_alone_not_hard :
    ¬ ∀ ans solver : Nat → Nat, ∃ i, solver i ≠ ans i := by
  intro h
  obtain ⟨i, hi⟩ := h id id
  exact hi rfl

/-- R14 (generate-and-test): a solver using the prompt's own
verifier over a candidate list finds the planted answer;
hardness claims must price generate-and-test with the supplied
certificate check. Concrete: first valid candidate is [1,4]. -/
theorem r14_generate_and_test_with_verifier :
    ([[1, 5], [2, 4], [1, 4], [2, 5]] : List (List Nat)).find?
        (fun p => planPathValid planEdgesA p) = some [1, 4] := by
  decide

/-! ## 5. Conditional hardness: hypothesis only, never asserted

Noisy-parity (LPN-style) and fixed-depth transformer
(TC0-style) hardness are NOT proven here or anywhere in this
project. They may enter only as an explicit hypothesis
parameter naming the solver class they bind. The theorem below
shows the shape: a class-conditional bound coexists with an
unrestricted solver succeeding everywhere, so the condition is
part of the result and must appear in every claim line. -/

/-- Class-conditional hardness hypothesis shape: every solver
in the named class fails somewhere. Instantiating the class
with "polynomial-time noisy-parity solvers" (hLPN) or
"fixed-depth no-CoT transformers" (hTC0) is an unproven
hypothesis, labelled conditional wherever used. -/
def ClassHardnessHypothesis {Inst Ans : Type}
    (ans : Inst → Ans) (inClass : (Inst → Ans) → Prop) : Prop :=
  ∀ solver, inClass solver → ∃ i, solver i ≠ ans i

/-- Conditional conclusion, hypothesis explicit: IF the class
hypothesis holds, THEN no in-class solver is always correct.
Nothing is claimed about solvers outside the class. -/
theorem conditional_hardness_from_hypothesis
    {Inst Ans : Type} {ans : Inst → Ans}
    {inClass : (Inst → Ans) → Prop}
    (hHyp : ClassHardnessHypothesis ans inClass)
    {solver : Inst → Ans} (hIn : inClass solver) :
    ¬ ∀ i, solver i = ans i := by
  obtain ⟨i, hi⟩ := hHyp solver hIn
  intro hall
  exact hi (hall i)

/-- The condition cannot be dropped: for the identity answer
function, the constant-solver class satisfies the hypothesis
(proved), yet the unrestricted identity solver is always
correct. Conditional hardness ≠ unconditional hardness, and
neither is AI difficulty without measuring real models. -/
theorem conditional_bound_does_not_bind_outside_class :
    ClassHardnessHypothesis (fun i : Nat => i)
      (fun solver => ∃ c, ∀ i, solver i = c) ∧
    (∀ i : Nat, id i = i) := by
  constructor
  · intro solver ⟨c, hc⟩
    refine ⟨c + 1, ?_⟩
    intro hEq
    rw [hc] at hEq
    change c = c + 1 at hEq
    omega
  · intro i
    rfl

/-! ## 6. Gap summary, stated with its limits

Generation is cheap and certificates check cheaply; restricted
solvers (omitting / bounded-depth / h-local) and guessing are
bounded unconditionally; unrestricted honest solvers are
polynomial for all three families. The asymmetry is witness
knowledge plus restricted-model bounds. Whether these families
are hard FOR AI is an empirical question this file does not
answer. -/

theorem difficulty_asymmetry_gap_summary :
    modelGenCost 24 = 576 ∧ 576 < 2 ^ 24 ∧
    24 < fact 24 ∧ 3 * 14 < 3 ^ 14 ∧
    (∀ p : Bool × Bool, hsConcreteSolver (hsConcreteA p) = p) := by
  refine ⟨rfl, by decide, by decide, by decide,
    hs_unrestricted_solver_succeeds⟩

#print axioms restricted_view_cannot_distinguish
#print axioms view_determines_answer_no_countermodel
#print axioms nat_lt_two_pow
#print axioms nat_lt_three_pow
#print axioms hs_unique_of_injective
#print axioms hs_certificate_iff
#print axioms hs_omission_countermodel
#print axioms hs_omitting_solver_fails
#print axioms hs_unique_preimage
#print axioms hsRowOp_involutive
#print axioms hsApplyOps_singleton_append
#print axioms hs_construction_inverse
#print axioms hs_construction_invertible
#print axioms hs_construction_unique_certificate
#print axioms hs_concrete_unique
#print axioms hs_unrestricted_solver_succeeds
#print axioms hs_singleton_equation_reveals_bit
#print axioms hs_ablation_separation
#print axioms hs_generation_vs_guessing_gap
#print axioms perm_order_determined
#print axioms perm_bounded_reachable_depth_countermodels
#print axioms perm_bounded_reachable_depth_solver_fails
#print axioms perm_depth_with_label_set_concrete
#print axioms perm_bounded_depth_solver_fails
#print axioms perm_omitted_edge_still_unique_concrete
#print axioms perm_ablation_separation_concrete
#print axioms perm_start_given_free
#print axioms perm_generation_vs_guessing_gap
#print axioms plan_unique_concrete
#print axioms plan_lookahead_countermodel
#print axioms plan_hlocal_solver_fails
#print axioms plan_general_view_independent
#print axioms plan_general_unique_path
#print axioms plan_general_lookahead_countermodel
#print axioms plan_general_hlocal_solver_fails
#print axioms plan_general_goal_predecessors_ambiguous
#print axioms plan_unique_of_one_alive_per_layer
#print axioms plan_goal_incoming_reveals_last
#print axioms plan_ablation_separation_concrete
#print axioms plan_generation_vs_guessing_gap
#print axioms r1_query_bound_not_prompt_bound
#print axioms r3_schema_memorizer_full_score
#print axioms r8_planted_marginal_bias
#print axioms r12_alternative_solution_convention
#print axioms r14_planting_alone_not_hard
#print axioms r14_generate_and_test_with_verifier
#print axioms conditional_hardness_from_hypothesis
#print axioms conditional_bound_does_not_bind_outside_class
#print axioms difficulty_asymmetry_gap_summary

end DifficultyAsymmetry
