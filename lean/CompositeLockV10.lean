/-
Circular composite lock (difficulty v10, diagnostic only).

Locked design (yellow/LOCK-V10.md, `difficulty-v10`): four
planted layers e (weight w), block permutation pi, rule key
theta, parity layer x, coupled in a closed cycle by five
dense public observations O1-O5. Cells (n,B,w) = (96,24,9),
(112,28,10), (128,32,11). This file proves, in a restricted
Lean model (no Mathlib):

(a) strict success implies every layer exact (projection);
    a layer error with all observations matched is a second
    full solution, contradicting certified uniqueness.
(b) uniform guessing bound: at most one guess in any list
    of distinct candidates equals the planted answer, so
    success over a space of size S is at most 1/S in count.
(c) conditional hardness only: an explicit hypothesis
    CompHard (no solver within budget B succeeds on more
    than the declared bound) implies a budget-B solver
    cannot exceed it. The hypothesis is neither proved nor
    claimed true.
(d) conditional error cascade: pi wrong on a support block
    whose permuted difference lies outside ker H breaks O1;
    without both conditions there is no cascade (R2).

Explicit refutations (seven, at least six as locked):
(R1) Separated composition is solved layer by layer:
     composition alone does not create hardness.
(R2) A difference inside ker H passes O1 silently, so the
     cascade is not absolute.
(R3) A finite CSP is solved exactly by enumeration without
     a budget cap: no absolute computational hardness.
(R4) O5 alone is linear in the permutation matrix and with
     F = 0 pins nothing: every pi gives the same u.
(R5) Quietness of declared scores does not refute a joint
     signature: the planted answer itself is a perfect
     separating score.
(R6) One averaged graded number masks the weakest layer:
     layers (2,0) average to 1 while the minimum is 0.
(R7) A singular A does not determine x from O3: with A = 0
     two different x satisfy the same O3 equation. Full
     rank of A is a real condition, not decoration; in the
     D1 development tasks it failed on 6 of 9 (measured in
     Rust, declared in the fingerprint, not proved here).

No Rust = Lean equality is claimed, no language-model
difficulty follows, and hH remains unproven. Diagnostic
only; headline ruler pass 0/11, fail 11/11, headline
refused.
-/

/-- An answer: four layers, abstractly. -/
structure Answer where
  e : Nat
  pi : Nat
  theta : Nat
  x : Nat
deriving DecidableEq

/-- Strict success: all four layers exact. -/
def Strict (planted cand : Answer) : Prop := cand = planted

/-- (a1) Strict implies e exact. -/
theorem strict_e {planted cand : Answer} (h : Strict planted cand) :
    cand.e = planted.e := by
  rw [h]

/-- (a2) Strict implies pi exact. -/
theorem strict_pi {planted cand : Answer} (h : Strict planted cand) :
    cand.pi = planted.pi := by
  rw [h]

/-- (a3) Strict implies theta exact. -/
theorem strict_theta {planted cand : Answer} (h : Strict planted cand) :
    cand.theta = planted.theta := by
  rw [h]

/-- (a4) Strict implies x exact. -/
theorem strict_x {planted cand : Answer} (h : Strict planted cand) :
    cand.x = planted.x := by
  rw [h]

/-- Observations as an abstract function of the answer. -/
abbrev Obs := Answer → Nat

/-- Certified uniqueness: no second answer matches the
    planted observations. -/
def Unique (obs : Obs) (planted : Answer) : Prop :=
  ∀ cand : Answer, obs cand = obs planted → cand = planted

/-- (a5) A layer error with all observations matched
    contradicts certified uniqueness. -/
theorem layer_error_contradicts_unique
    {obs : Obs} {planted cand : Answer}
    (huniq : Unique obs planted)
    (hmatch : obs cand = obs planted)
    (herr : cand ≠ planted) : False :=
  herr (huniq cand hmatch)

/-- (b) At most one distinct guess equals the planted
    answer: the count of hits in a duplicate-free list is
    at most 1. Uniform guessing over a space of size S
    therefore succeeds with count at most 1 out of S. -/
theorem guess_hits_le_one (planted : Answer) :
    ∀ guesses : List Answer, guesses.Nodup →
      (guesses.filter (fun g => g = planted)).length ≤ 1 := by
  intro guesses
  induction guesses with
  | nil => intro _; simp
  | cons g rest ih =>
    intro hnodup
    rw [List.nodup_cons] at hnodup
    by_cases hg : g = planted
    · subst hg
      have hnotin : g ∉ rest := hnodup.1
      have hfilter : rest.filter (fun x => x = g) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        intro hxp
        exact hnotin (hxp ▸ hx)
      simp [hfilter]
    · have h1 : (rest.filter (fun x => x = planted)).length ≤ 1 :=
        ih hnodup.2
      simp only [List.filter_cons]
      rw [if_neg (by simp [hg])]
      exact h1

/-- Conditional hardness hypothesis: no solver within
    budget `budget` succeeds on more than `bound` of the
    declared tasks. Input only; not proved, not claimed. -/
def CompHard (budget bound : Nat)
    (succeeds : Nat → Nat → Prop) : Prop :=
  ∀ solver tasks, tasks ≤ budget → succeeds solver tasks →
    tasks ≤ bound

/-- (c) Under CompHard, a budget-bounded solver cannot
    exceed the bound. Conditional only. -/
theorem comp_hard_bound {budget bound solver tasks : Nat}
    {succeeds : Nat → Nat → Prop}
    (h : CompHard budget bound succeeds)
    (hbudget : tasks ≤ budget)
    (hsucc : succeeds solver tasks) :
    tasks ≤ bound :=
  h solver tasks hbudget hsucc

/-- Syndrome of a permuted error, abstractly: H applied to
    a difference vector represented as a Nat code. -/
abbrev Syndrome := Nat → Nat

/-- (d) Conditional cascade: if the permuted difference
    `diff` has nonzero syndrome, O1 breaks. Both the pi
    error (diff ≠ 0 on a support block) and diff ∉ ker H
    are needed; see R2. -/
theorem cascade_conditional {H : Syndrome} {diff : Nat}
    (hker : H diff ≠ 0) :
    H diff ≠ H 0 ∨ H 0 ≠ 0 := by
  by_cases h0 : H 0 = 0
  · left
    rw [h0]
    exact hker
  · right
    exact h0

/-- (R1) Separated composition refutation: if layer two is
    a function of layer one alone (no cycle), solving
    layer one determines layer two; composition without
    coupling adds no search. -/
theorem separated_composition {f : Nat → Nat} {a : Nat} :
    ∃ b : Nat, b = f a :=
  ⟨f a, rfl⟩

/-- (R1b) A chain of invertible known layers inverts in
    one step per layer: length is decoration. -/
theorem chain_inverts (f g : Nat → Nat)
    (hf : ∀ a, g (f a) = a) (a : Nat) :
    g (f a) = a :=
  hf a

/-- (R2) Kernel difference passes O1 silently: with
    H = 0 every difference, however large, has the same
    syndrome. The cascade in (d) is conditional. -/
theorem kernel_difference_silent (diff : Nat) :
    (fun _ : Nat => 0) diff = (fun _ : Nat => 0) 0 :=
  rfl

/-- (R3) Finite CSP exact enumeration: if a solution is in
    the enumerated candidate list, exact search finds a
    solution. No absolute hardness without a budget. -/
theorem finite_csp_enumeration {obs : Obs} {target : Nat}
    {candidates : List Answer} {planted : Answer}
    (hmem : planted ∈ candidates)
    (hobs : obs planted = target) :
    ∃ cand ∈ candidates, obs cand = target :=
  ⟨planted, hmem, hobs⟩

/-- (R4) O5 alone pins nothing when F = 0: the O5 value
    (here abstracted as a sum over blocks of F b (pi b)
    with F constantly 0) is the same for every pi. -/
theorem o5_zero_f_pins_nothing (pi1 pi2 : Nat → Nat) (b : Nat) :
    (List.range b).foldl (fun acc blk => acc + 0 * pi1 blk) 0 =
      (List.range b).foldl (fun acc blk => acc + 0 * pi2 blk) 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.range_succ]
    simp [List.foldl_append, ih]

/-- (R5) Quietness of declared scores does not refute a
    joint signature: the identity score separates the
    planted answer from every other answer. -/
theorem joint_signature_exists (planted other : Answer)
    (h : other ≠ planted) :
    (fun a : Answer => a) planted ≠ (fun a : Answer => a) other :=
  fun heq => h heq.symm

/-- (R6) One averaged graded number masks the weakest
    layer: (2 + 0) / 2 = 1 while the
    minimum layer is 0. Hence the graded vector with
    weakest-layer summary, never one average. -/
theorem average_masks_weakest :
    (2 + 0) / 2 = 1 ∧ min 2 0 = 0 :=
  ⟨by decide, by decide⟩

/-- (R7) Singular A does not determine x: with A = 0 the
    O3 equation `A * x = rhs` with rhs = 0 is satisfied
    by two different x. Full rank is a real condition. -/
theorem singular_a_not_unique :
    ∃ x1 x2 : Nat, x1 ≠ x2 ∧ 0 * x1 = 0 ∧ 0 * x2 = 0 :=
  ⟨0, 1, by decide, rfl, rfl⟩

/-- (R7b) Conversely a unit A determines x uniquely in
    this scalar model: 1 * x = rhs forces x = rhs. -/
theorem unit_a_unique {x rhs : Nat} (h : 1 * x = rhs) : x = rhs := by
  simpa using h

#print axioms strict_e
#print axioms strict_pi
#print axioms strict_theta
#print axioms strict_x
#print axioms layer_error_contradicts_unique
#print axioms guess_hits_le_one
#print axioms comp_hard_bound
#print axioms cascade_conditional
#print axioms separated_composition
#print axioms chain_inverts
#print axioms kernel_difference_silent
#print axioms finite_csp_enumeration
#print axioms o5_zero_f_pins_nothing
#print axioms joint_signature_exists
#print axioms average_masks_weakest
#print axioms singular_a_not_unique
#print axioms unit_a_unique
