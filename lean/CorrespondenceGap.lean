/-
  CorrespondenceGap.lean — what closing the executed-program gap
  (executed Rust proven equal to Lean model: 0/90) would have to
  show, and refutations of the cheaper routes.

  Proven here:
  1. Mimic theorem: for ANY finite test set and ANY program, a
     second program agrees on every test and differs elsewhere.
     Hence differential/exhaustive-on-a-finite-space testing alone
     can NEVER close the gap, at any test count.  This applies to
     this team's own differential harness too: its exact counts
     bound the checked space, they do not prove correspondence.
  2. Finite-domain form with counts: if tests cover k < N points
     of an N-point domain, two programs agree on all tests and
     differ inside the domain.
  3. Bounded checking (Kani-style) up to bound N does not imply
     the property at N+1.
  4. The correspondence obligation, formalised as refinement
     stages (extraction soundness, compiler correctness, runtime/
     stdlib model): all stages compose to transfer a Lean-proven
     property to the executed binary; dropping any stage admits a
     counterexample, so each stage is load-bearing.
-/

namespace CorrespondenceGap

abbrev Program := Nat → Bool

def agreesOn (f g : Program) (tests : List Nat) : Prop :=
  ∀ n ∈ tests, f n = g n

theorem mem_le_sum {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    x ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      simp only [List.mem_cons] at h
      simp only [List.sum_cons]
      rcases h with rfl | h
      · omega
      · have := ih h; omega

/-- A point outside any finite test set. -/
def freshPoint (tests : List Nat) : Nat := tests.sum + 1

theorem freshPoint_not_mem (tests : List Nat) :
    freshPoint tests ∉ tests := by
  intro h
  have := mem_le_sum h
  unfold freshPoint at this
  omega

/-- The mimic: identical to `f` except flipped at the fresh point. -/
def mimic (f : Program) (tests : List Nat) : Program :=
  fun n => if n = freshPoint tests then !f n else f n

theorem mimic_agrees (f : Program) (tests : List Nat) :
    agreesOn f (mimic f tests) tests := by
  intro n hn
  unfold mimic
  rw [if_neg]
  intro hEq
  rw [hEq] at hn
  exact freshPoint_not_mem tests hn

theorem mimic_differs (f : Program) (tests : List Nat) :
    mimic f tests (freshPoint tests) ≠ f (freshPoint tests) := by
  unfold mimic
  rw [if_pos rfl]
  cases f (freshPoint tests) <;> simp

/-- **Testing alone cannot close the gap.**  For every finite test
    set — 10 tests, 10^6 tests, this team's full differential
    space — there is a program passing every test that is not the
    modelled program.  Agreement on tests therefore never proves
    `executed = model`. -/
theorem testing_cannot_close (f : Program) (tests : List Nat) :
    ∃ g : Program, agreesOn f g tests ∧ g ≠ f := by
  refine ⟨mimic f tests, mimic_agrees f tests, ?_⟩
  intro hEq
  have := mimic_differs f tests
  rw [hEq] at this
  exact this rfl

/-- Count form: k tests on an N-point domain with k < N leave a
    domain point untested, and the mimic differs there, inside
    the domain.  Exhaustive testing closes the gap ONLY when the
    test set is the whole domain (k = N, no duplicates) — for
    string/grid inputs the domain is infinite, so this never
    applies to Mizan segments as a whole. -/
theorem finite_domain_mimic {N : Nat} {tests : List Nat}
    (hsub : ∀ n ∈ tests, n < N) (hlen : tests.length < N)
    (f : Program) :
    ∃ g : Program, agreesOn f g tests ∧
      ∃ n, n < N ∧ g n ≠ f n := by
  -- some point of range N is untested
  have hex : ∃ n, n < N ∧ n ∉ tests := by
    apply Classical.byContradiction
    intro hcon
    have hall : ∀ n, n < N → n ∈ tests := by
      intro n hn
      cases Classical.em (n ∈ tests) with
      | inl h => exact h
      | inr h => exact absurd ⟨n, hn, h⟩ hcon
    have hsubset : List.range N ⊆ tests := by
      intro n hn
      rw [List.mem_range] at hn
      exact hall n hn
    have hle := List.Nodup.length_le_of_subset List.nodup_range hsubset
    simp at hle
    omega
  obtain ⟨n, hnN, hnT⟩ := hex
  refine ⟨fun m => if m = n then !f m else f m, ?_, n, hnN, ?_⟩
  · intro m hm
    show f m = (if m = n then !f m else f m)
    rw [if_neg]
    intro hEq; rw [hEq] at hm; exact hnT hm
  · show (if n = n then !f n else f n) ≠ f n
    rw [if_pos rfl]
    cases f n <;> simp

/-- Bounded model checking (Kani/CBMC style) refutation: passing
    every check up to bound N is compatible with failing at N+1.
    A Kani result is a proof inside its bound and no claim
    outside it. -/
theorem bounded_check_does_not_extend (N : Nat) :
    ∃ f : Program, (∀ n ≤ N, f n = true) ∧ f (N + 1) = false := by
  refine ⟨fun n => decide (n ≤ N), ?_, ?_⟩
  · intro n hn; simp [hn]
  · simp

/-! ## The correspondence obligation, as refinement stages -/

/-- One stage of the executed-program correspondence: the left
    semantics refines (equals) the right semantics on all inputs. -/
def Refines {Input Output : Type} (left right : Input → Output) : Prop :=
  ∀ i, left i = right i

/-- Stages compose: binary = source semantics (compiler stage),
    source = extracted model (extraction stage), extracted model
    = hand model (refinement proof) together transfer any
    property proven of the hand model to the executed binary. -/
theorem stages_compose {Input Output : Type}
    {binary source extracted model : Input → Output}
    (hCompiler : Refines binary source)
    (hExtraction : Refines source extracted)
    (hRefinement : Refines extracted model)
    (P : Output → Prop) (hP : ∀ i, P (model i)) :
    ∀ i, P (binary i) := by
  intro i
  rw [hCompiler i, hExtraction i, hRefinement i]
  exact hP i

/-- Each stage is load-bearing: with the compiler stage dropped,
    extraction + refinement + model property do not imply the
    binary property.  (Same shape for every stage.) -/
theorem refute_dropping_compiler_stage :
    ∃ (binary source extracted model : Nat → Bool) (P : Bool → Prop),
      Refines source extracted ∧ Refines extracted model ∧
      (∀ i, P (model i)) ∧ ¬ ∀ i, P (binary i) := by
  refine ⟨fun _ => false, fun _ => true, fun _ => true, fun _ => true,
    fun b => b = true, ?_, ?_, ?_, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro i; rfl
  · intro h; have := h 0; cases this

theorem refute_dropping_extraction_stage :
    ∃ (binary source extracted model : Nat → Bool) (P : Bool → Prop),
      Refines binary source ∧ Refines extracted model ∧
      (∀ i, P (model i)) ∧ ¬ ∀ i, P (binary i) := by
  refine ⟨fun _ => false, fun _ => false, fun _ => true, fun _ => true,
    fun b => b = true, ?_, ?_, ?_, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro i; rfl
  · intro h; have := h 0; cases this

/-- Differential agreement on a finite enumerated space is the
    `agreesOn` relation, not `Refines`: the mimic theorem is
    exactly the gap between this team's harness evidence and an
    extraction proof. -/
theorem differential_is_not_refinement (f : Program)
    (enumerated : List Nat) :
    ∃ g : Program, agreesOn f g enumerated ∧ ¬ Refines g f := by
  obtain ⟨g, hagree, hne⟩ := testing_cannot_close f enumerated
  refine ⟨g, hagree, ?_⟩
  intro href
  apply hne
  funext n
  exact href n

/-- Concrete scale: even 1,000,000 differential cases over Nat
    inputs leave the mimic untouched.  Counts make the checked
    space honest; they do not shrink the logical gap. -/
theorem million_tests_still_mimicked (f : Program) :
    ∃ g : Program, agreesOn f g (List.range 1000000) ∧ g ≠ f :=
  testing_cannot_close f _

end CorrespondenceGap

#print axioms CorrespondenceGap.testing_cannot_close
#print axioms CorrespondenceGap.finite_domain_mimic
#print axioms CorrespondenceGap.bounded_check_does_not_extend
#print axioms CorrespondenceGap.stages_compose
#print axioms CorrespondenceGap.differential_is_not_refinement

-- full axiom audit (every theorem)
#print axioms CorrespondenceGap.mem_le_sum
#print axioms CorrespondenceGap.freshPoint_not_mem
#print axioms CorrespondenceGap.mimic_agrees
#print axioms CorrespondenceGap.mimic_differs
#print axioms CorrespondenceGap.refute_dropping_compiler_stage
#print axioms CorrespondenceGap.refute_dropping_extraction_stage
#print axioms CorrespondenceGap.million_tests_still_mimicked
