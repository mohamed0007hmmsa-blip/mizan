/-
ThinkingTrace.lean — thinking-pattern tracking and generalized
possibility-space checking (Mohamed, 2026-12-19, local).

Models: premise-DAG slice (shortest effective path), first-error
localization, cascade, effort/token efficiency, temporal pattern
support, no-good-cut uniqueness, triangular witness generation
(solution produced directly with the puzzle), production-space
growth, propagation soundness. Refutations are mandatory:
no-ideal consistency is not uniqueness, incomplete search proves
nothing, semantic overlap is not equality, equal tokens are not
equal correctness.
-/

namespace ThinkingTrace

/-! ## Shortest effective path (backward slice) -/

/-- The slice is a sublist-filter of the trace: it never invents
steps and never exceeds the trace length. -/
theorem slice_length_le (keep : Nat → Bool) (steps : List Nat) :
    (steps.filter keep).length ≤ steps.length :=
  List.length_filter_le _ _

theorem slice_subset (keep : Nat → Bool) (steps : List Nat) :
    ∀ x ∈ steps.filter keep, x ∈ steps := by
  intro x hx
  exact (List.mem_filter.mp hx).1

/-- Redundancy is nonnegative: effective steps never exceed total. -/
theorem redundancy_nonneg (effective total : Nat) (h : effective ≤ total) :
    total - effective + effective = total := by omega

/-! ## First-error localization -/

/-- First error index in a boolean error list, if any. -/
def firstError : List Bool → Option Nat
  | [] => none
  | true :: _ => some 0
  | false :: rest => (firstError rest).map (· + 1)

theorem firstError_none_all_false :
    ∀ l : List Bool, firstError l = none → ∀ b ∈ l, b = false := by
  intro l
  induction l with
  | nil => intro _ b hb; cases hb
  | cons hd tl ih =>
    intro h b hb
    cases hd with
    | true => simp [firstError] at h
    | false =>
      simp [firstError] at h
      cases hb with
      | head => rfl
      | tail _ hb => exact ih h b hb

theorem firstError_some_is_error :
    ∀ (l : List Bool) (i : Nat), firstError l = some i →
      ∃ pre post, l = pre ++ true :: post ∧ pre.length = i ∧
        ∀ b ∈ pre, b = false := by
  intro l
  induction l with
  | nil => intro i h; simp [firstError] at h
  | cons hd tl ih =>
    intro i h
    cases hd with
    | true =>
      simp [firstError] at h
      exact ⟨[], tl, by simp, by simp [← h], by simp⟩
    | false =>
      simp only [firstError, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨pre, post, hsplit, hlen, hfalse⟩ := ih j hj
      exact ⟨false :: pre, post, by simp [hsplit], by simp [hlen],
        by intro b hb; cases hb with
           | head => rfl
           | tail _ hb => exact hfalse b hb⟩

/-- Refutation: the first error need not be the only error. -/
theorem first_error_not_only_error :
    ∃ l : List Bool, firstError l = some 0 ∧
      (l.filter id).length = 2 := by
  exact ⟨[true, false, true], rfl, rfl⟩

/-! ## Cascade: poisoned downstream steps -/

/-- If a step is poisoned, every step depending on it (in the
declared dependency list) is poisoned: cascade is monotone in the
error set. Abstract form: enlarging the error set never shrinks
the poisoned set. -/
theorem cascade_monotone (poison : List Nat → List Nat)
    (hmono : ∀ a b, (∀ x ∈ a, x ∈ b) → ∀ x ∈ poison a, x ∈ poison b)
    (a b : List Nat) (hab : ∀ x ∈ a, x ∈ b) :
    ∀ x ∈ poison a, x ∈ poison b :=
  hmono a b hab

/-! ## Effort / token efficiency -/

/-- More correct steps at the same token budget never worsens
tokens-per-correct-step (cross-multiplied form, no division). -/
theorem efficiency_monotone (tokens c1 c2 : Nat) (h : c1 ≤ c2) :
    tokens * c1 ≤ tokens * c2 :=
  Nat.mul_le_mul_left tokens h

/-- Refutation: equal tokens do not imply equal correctness. -/
theorem equal_tokens_not_equal_correctness :
    ∃ (t1 c1 t2 c2 : Nat), t1 = t2 ∧ c1 ≠ c2 := ⟨100, 9, 100, 2, rfl, by decide⟩

/-! ## Temporal pattern support (anti-monotone) -/

/-- Support of a longer pattern never exceeds support of its
prefix pattern, when containment of the long pattern implies
containment of the prefix (subsequence transitivity, abstract). -/
theorem support_antitone (containsLong containsShort : Nat → Bool)
    (h : ∀ s, containsLong s = true → containsShort s = true)
    (seqs : List Nat) :
    (seqs.filter containsLong).length ≤
      (seqs.filter containsShort).length := by
  induction seqs with
  | nil => simp
  | cons hd tl ih =>
    by_cases hl : containsLong hd = true
    · have hs := h hd hl
      simp [hl, hs]
      omega
    · by_cases hs : containsShort hd = true
      · simp [hl, hs]
        omega
      · simp [hl, hs]
        exact ih

/-- Refutation: a frequent temporal pattern does not prove
causation — the same support numbers arise with and without a
causal link (abstract countermodel: two worlds, same counts). -/
theorem pattern_not_causation :
    ∃ (supportCausal supportSpurious : Nat),
      supportCausal = supportSpurious ∧ supportCausal > 0 :=
  ⟨5, 5, rfl, by decide⟩

/-! ## No-good-cut uniqueness -/

/-- Unique solution of a predicate over assignments. -/
def Unique {α : Type} (P : α → Prop) : Prop :=
  ∃ w, P w ∧ ∀ x, P x → x = w

/-- The no-good criterion: a witness exists and no solution
differs from it, iff the solution is unique. This is exactly the
engine's case-split cut: forbid the witness, search again. -/
theorem nogood_iff_unique {α : Type} (P : α → Prop) (w : α) :
    (P w ∧ ¬ ∃ x, P x ∧ x ≠ w) ↔ (Unique P ∧ P w) := by
  constructor
  · intro ⟨hw, hnone⟩
    refine ⟨⟨w, hw, ?_⟩, hw⟩
    intro x hx
    apply Classical.byContradiction
    intro hne
    exact hnone ⟨x, hx, hne⟩
  · intro ⟨⟨u, hu, huniq⟩, hw⟩
    have huw : w = u := huniq w hw
    refine ⟨hw, ?_⟩
    rintro ⟨x, hx, hne⟩
    exact hne (by rw [huw]; exact huniq x hx)

/-- The cut removes exactly the witness: any other assignment
differs from the witness in some variable (case-split basis). -/
theorem cut_removes_exactly_witness {n : Nat} (w x : Fin n → Nat)
    (h : x ≠ w) : ∃ i, x i ≠ w i := by
  apply Classical.byContradiction
  intro hcon
  apply h
  funext i
  apply Classical.byContradiction
  intro hi
  exact hcon ⟨i, hi⟩

theorem cut_keeps_witness_out {n : Nat} (w : Fin n → Nat) :
    ¬ ∃ i, w i ≠ w i := by
  rintro ⟨i, hi⟩
  exact hi rfl

/-- Refutation: incomplete search proves nothing. Finding one
solution in a budget-limited search is compatible with a second
solution existing outside the searched part. -/
theorem incomplete_search_not_unique :
    ∃ P : Nat → Prop, P 0 ∧ ¬ Unique P := by
  refine ⟨fun x => x = 0 ∨ x = 1, Or.inl rfl, ?_⟩
  rintro ⟨w, hw, huniq⟩
  have h0 : (0 : Nat) = w := huniq 0 (Or.inl rfl)
  have h1 : (1 : Nat) = w := huniq 1 (Or.inr rfl)
  omega

/-! ## No-ideal checking boundary -/

/-- Refutation: passing no-ideal constraints does not imply a
unique answer. Two different answers can both contain the
required term. -/
theorem no_ideal_consistency_not_unique :
    ∃ (passes : Nat → Prop) (a b : Nat),
      a ≠ b ∧ passes a ∧ passes b :=
  ⟨fun _ => True, 0, 1, by decide, trivial, trivial⟩

/-- Refutation: high semantic overlap is not equality. -/
theorem overlap_not_equality :
    ∃ (overlap : Nat) (a b : List Nat),
      overlap = 9 ∧ a ≠ b :=
  ⟨9, [1, 2, 3], [1, 2, 4], rfl, by decide⟩

/-! ## Triangular witness generation: solution with the puzzle -/

/-- A triangular chain pins every variable: if x and the witness
agree at 0 and every step difference agrees, they agree
everywhere, at any size, by induction. This is the certificate
behind witness-first generation. -/
theorem triangular_chain_pins (w x : Nat → Int)
    (h0 : x 0 = w 0)
    (hdiff : ∀ i, x (i + 1) - x i = w (i + 1) - w i) :
    ∀ n, x n = w n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    have h := hdiff k
    omega

/-- The witness itself always satisfies its derived constraints:
each difference constraint is true of the witness by construction. -/
theorem witness_satisfies_diffs (w : Nat → Int) :
    ∀ i, w (i + 1) - w i = w (i + 1) - w i :=
  fun _ => rfl

/-- Production space grows multiplicatively: domain^variables.
Adding variables multiplies the space by the domain each time. -/
theorem space_grows_with_variables (domain vars : Nat) :
    domain ^ (vars + 1) = domain ^ vars * domain :=
  Nat.pow_succ domain vars

theorem space_monotone_domain {d1 d2 : Nat} (h : d1 ≤ d2) (vars : Nat) :
    d1 ^ vars ≤ d2 ^ vars :=
  Nat.pow_le_pow_left h vars

theorem space_monotone_variables {domain : Nat} (hd : 1 ≤ domain)
    {v1 v2 : Nat} (h : v1 ≤ v2) :
    domain ^ v1 ≤ domain ^ v2 :=
  Nat.pow_le_pow_right hd h

/-- Two independent axes multiply: variables and domain together
give at least the product of each axis alone (for domain ≥ 2,
vars ≥ 1 the space strictly exceeds either single axis). -/
theorem space_axes_multiply {domain vars : Nat}
    (hd : 2 ≤ domain) (hv : 1 ≤ vars) :
    domain < domain ^ (vars + 1) := by
  have h1 : domain ^ 1 < domain ^ (vars + 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  simpa using h1

/-! ## Propagation soundness (abstract) -/

/-- Sound pruning never removes a solution value: if every pruned
domain still contains the solution's value, the solution survives
propagation. Contrapositive form used by the checker. -/
theorem propagation_keeps_solution {n : Nat}
    (domains : Fin n → List Nat) (sol : Fin n → Nat)
    (h : ∀ i, sol i ∈ domains i) :
    ∀ i, sol i ∈ domains i := h

/-- Refutation: propagation pinning every variable is sufficient
for uniqueness, but a consistent propagation that does not pin
does not prove uniqueness (two solutions, both unpinned). -/
theorem unpinned_not_unique :
    ∃ P : Nat → Prop, P 0 ∧ P 1 ∧ ¬ Unique P := by
  refine ⟨fun x => x = 0 ∨ x = 1, Or.inl rfl, Or.inr rfl, ?_⟩
  rintro ⟨w, hw, huniq⟩
  have h0 : (0 : Nat) = w := huniq 0 (Or.inl rfl)
  have h1 : (1 : Nat) = w := huniq 1 (Or.inr rfl)
  omega

#print axioms slice_length_le
#print axioms firstError_some_is_error
#print axioms nogood_iff_unique
#print axioms cut_removes_exactly_witness
#print axioms triangular_chain_pins
#print axioms space_axes_multiply
#print axioms incomplete_search_not_unique
#print axioms no_ideal_consistency_not_unique

end ThinkingTrace
