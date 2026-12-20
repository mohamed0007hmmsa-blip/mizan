import SyndromeWitness
import DualCycleWitness

/-
  UnifiedDeviationWitness.lean — merging the syndrome witness
  with the dual cycle-regret witness (2026-12-19, local only,
  Rust counterpart: `engine-complexity::unified_witness`; Int-to-F_q transfer not formalized). Hypothesis first (Mohamed's rule): the merge
  is stated and proved/refuted here before any Rust code.

  The merged mechanism. One witness permutation (identity after
  relabelling), two certificates over the SAME deviation:

  * Dual certificate (DualCycleWitness): reduced-cost kernel
    r, zero on the witness, positive off it. Regret
    R(sigma) = sum_i r i (sigma i) is the exact deviation:
    zero iff sigma is the witness, additive over relative
    cycles, floored at 2*delta for any wrong permutation.

  * Syndrome certificate (SyndromeWitness), applied to the
    permutation error e_i = sigma i - i: shifted moments
        s_k = sum_i (i+1)^k e_i,   k = 1..r.

  What the merge buys, proved below (not asserted):

  1. FREE CHECK. A permutation error always has sum e_i = 0,
     i.e. its zeroth syndrome moment vanishes for free. So
     r transmitted shifted checks (k = 1..r) plus the free
     moment give r+1 moment conditions: weight-t permutation
     errors are uniquely decodable from the syndrome alone
     whenever 2t <= r+1. In particular 2t-1 transmitted
     checks decode weight t — one check fewer than the
     general syndrome mechanism needs for the same radius
     (and 3 general checks provably cannot decode weight 2,
     SyndromeWitness.refute_weight_above_half_ambiguous,
     while 3 shifted checks decode weight-2 permutation
     errors).

  2. MUTUAL PUNCTURE PROTECTION. A tight cycle punctures the
     dual certificate (zero regret, wrong answer). But if
     the moved support has size <= r+1 and the shifted
     syndrome vanishes, the answer IS the witness: syndrome
     acceptance separates every alternative optimum whose
     moved set fits the radius, even when regret cannot.

  3. ONE DEVIATION, TWO READINGS. Nonzero shifted syndrome
     forces a moved point, hence regret >= 2*delta under a
     floor; zero regret (strict kernel) forces zero
     syndrome. Regret grades how far, syndrome fingerprints
     where; neither determines the other (refuted below:
     equal regret with different syndrome, equal syndrome
     with scaled regret).

  Honest limits: all mathematics is classical (assignment
  duality + Vandermonde/Reed-Solomon parity); the candidate
  novelty is the merged measurement protocol, not a new
  theorem. Syndrome zero alone does NOT imply correctness
  past the radius (refuted), regret magnitude is not
  difficulty, and nothing here proves the deviation measures
  general intelligence (hH remains an explicit premise).
  Arithmetic is over Int, as in both parent files.
-/

namespace UnifiedDeviationWitness

open SyndromeWitness DualCycleWitness

/-- Permutation error of answer `σ` against the identity
witness: `e_i = σ i - i`. -/
def perr (σ : Nat → Nat) (i : Nat) : Int := (σ i : Int) - (i : Int)

/-- Bridge: the two parent files' finite sums agree. -/
theorem sumBelow_eq_dual (f : Nat → Int) (n : Nat) :
    SyndromeWitness.sumBelow f n
      = DualCycleWitness.sumList f (List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SyndromeWitness.sumBelow, ih, List.range_succ]
    -- sumList over range n ++ [n]
    have h : ∀ (g : Nat → Int) (l : List Nat) (a : Nat),
        DualCycleWitness.sumList g (l ++ [a])
          = DualCycleWitness.sumList g l + g a := by
      intro g l a
      induction l with
      | nil => simp [DualCycleWitness.sumList]
      | cons b l ihl =>
        show g b + DualCycleWitness.sumList g (l ++ [a]) = _
        rw [ihl]
        show g b + (DualCycleWitness.sumList g l + g a)
            = (g b + DualCycleWitness.sumList g l) + g a
        omega
    exact (h f (List.range n) n).symm

/-- FREE CHECK: a permutation error's zeroth syndrome moment
vanishes identically. The merge never transmits `s_0`. -/
theorem perm_error_syn_zero {σ : Nat → Nat} {n : Nat}
    (hσ : IsPermOn σ n) : syn n 0 (perr σ) = 0 := by
  unfold syn perr
  have hcong : SyndromeWitness.sumBelow
        (fun i => ((i : Int) + 1) ^ 0 * ((σ i : Int) - (i : Int))) n
      = SyndromeWitness.sumBelow
        (fun i => (σ i : Int) - (i : Int)) n :=
    SyndromeWitness.sumBelow_congr (fun i _ => by simp)
  rw [hcong, SyndromeWitness.sumBelow_sub,
    sumBelow_eq_dual, sumBelow_eq_dual]
  have hperm : DualCycleWitness.sumList (fun i => (σ i : Int))
        (List.range n)
      = DualCycleWitness.sumList (fun i => (i : Int))
        (List.range n) := by
    have h1 : DualCycleWitness.sumList (fun i => (i : Int))
          ((List.range n).map σ)
        = DualCycleWitness.sumList (fun i => (σ i : Int))
          (List.range n) := by
      induction (List.range n) with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, DualCycleWitness.sumList]
        omega
    rw [← h1]
    exact DualCycleWitness.sumList_perm hσ.2.2
  rw [hperm]
  exact Int.sub_self _

/-- Shifted syndrome agreement plus the free moment gives
agreement on all `r+1` moments `0..r`. -/
theorem shifted_eq_all {n r : Nat} {e e' : Nat → Int}
    (h0 : syn n 0 e = syn n 0 e')
    (hshift : ∀ k, k < r → syn n (k + 1) e = syn n (k + 1) e') :
    ∀ k, k < r + 1 → syn n k e = syn n k e' := by
  intro k hk
  cases k with
  | zero => exact h0
  | succ k => exact hshift k (by omega)

/-- HYBRID DECODING: weight-`t` errors with vanishing zeroth
moment (in particular permutation errors) are uniquely
determined by `r` shifted checks whenever `2t <= r + 1`.
The general mechanism needs `2t <= r` for `r` checks; the
permutation structure contributes one free moment. -/
theorem hybrid_decoding_unique {n r t : Nat} {e e' : Nat → Int}
    {l₁ l₂ : List Nat}
    (hnd₁ : SyndromeWitness.NoDup l₁)
    (hnd₂ : SyndromeWitness.NoDup l₂)
    (hlen₁ : l₁.length ≤ t) (hlen₂ : l₂.length ≤ t)
    (hlt₁ : ∀ i, i ∈ l₁ → i < n) (hlt₂ : ∀ i, i ∈ l₂ → i < n)
    (hsupp₁ : SupportedOn e l₁) (hsupp₂ : SupportedOn e' l₂)
    (hrt : 2 * t ≤ r + 1)
    (h0 : syn n 0 e = syn n 0 e')
    (hshift : ∀ k, k < r → syn n (k + 1) e = syn n (k + 1) e') :
    ∀ i, e i = e' i :=
  decoding_unique hnd₁ hnd₂ hlen₁ hlen₂ hlt₁ hlt₂ hsupp₁ hsupp₂
    hrt (shifted_eq_all h0 hshift)

/-- One check fewer: `2t - 1` transmitted shifted checks
decode weight-`t` permutation-type errors (`t >= 1`). -/
theorem hybrid_one_check_fewer {n t : Nat} {e e' : Nat → Int}
    {l₁ l₂ : List Nat} (ht : 1 ≤ t)
    (hnd₁ : SyndromeWitness.NoDup l₁)
    (hnd₂ : SyndromeWitness.NoDup l₂)
    (hlen₁ : l₁.length ≤ t) (hlen₂ : l₂.length ≤ t)
    (hlt₁ : ∀ i, i ∈ l₁ → i < n) (hlt₂ : ∀ i, i ∈ l₂ → i < n)
    (hsupp₁ : SupportedOn e l₁) (hsupp₂ : SupportedOn e' l₂)
    (h0 : syn n 0 e = syn n 0 e')
    (hshift : ∀ k, k < 2 * t - 1 →
      syn n (k + 1) e = syn n (k + 1) e') :
    ∀ i, e i = e' i :=
  hybrid_decoding_unique hnd₁ hnd₂ hlen₁ hlen₂ hlt₁ hlt₂
    hsupp₁ hsupp₂ (by omega) h0 hshift

/-- The gain is real at the first nontrivial radius: three
shifted checks decode weight-2 errors with vanishing zeroth
moment, while three general checks cannot decode weight 2
(SyndromeWitness.refute_weight_above_half_ambiguous). -/
theorem three_shifted_checks_decode_weight_two
    {n : Nat} {e e' : Nat → Int} {l₁ l₂ : List Nat}
    (hnd₁ : SyndromeWitness.NoDup l₁)
    (hnd₂ : SyndromeWitness.NoDup l₂)
    (hlen₁ : l₁.length ≤ 2) (hlen₂ : l₂.length ≤ 2)
    (hlt₁ : ∀ i, i ∈ l₁ → i < n) (hlt₂ : ∀ i, i ∈ l₂ → i < n)
    (hsupp₁ : SupportedOn e l₁) (hsupp₂ : SupportedOn e' l₂)
    (h0 : syn n 0 e = syn n 0 e')
    (hshift : ∀ k, k < 3 → syn n (k + 1) e = syn n (k + 1) e') :
    ∀ i, e i = e' i :=
  hybrid_decoding_unique hnd₁ hnd₂ hlen₁ hlen₂ hlt₁ hlt₂
    hsupp₁ hsupp₂ (by omega) h0 hshift

/-- MUTUAL PUNCTURE PROTECTION: if the moved support fits
`r + 1` and the shifted syndrome vanishes, the answer is
the witness — even if a tight cycle punctured the dual
certificate and regret is zero for a wrong answer. -/
theorem syndrome_separates_tight_cycle
    {σ : Nat → Nat} {n r : Nat} {l : List Nat}
    (hσ : IsPermOn σ n)
    (hnd : SyndromeWitness.NoDup l) (hlen : l.length ≤ r + 1)
    (hlt : ∀ i, i ∈ l → i < n)
    (hsupp : SupportedOn (perr σ) l)
    (hshift : ∀ k, k < r → syn n (k + 1) (perr σ) = 0) :
    ∀ i, i < n → σ i = i := by
  have hsyn0 : ∀ k, k < r + 1 → syn n k (perr σ) = 0 := by
    intro k hk
    cases k with
    | zero => exact perm_error_syn_zero hσ
    | succ k => exact hshift k (by omega)
  have hzero : ∀ i, perr σ i = 0 :=
    syndrome_zero_forces_zero hnd hlen hlt hsupp hsyn0
  intro i _
  have h := hzero i
  unfold perr at h
  omega

/-- Nonzero shifted syndrome forces a moved point, hence
the regret floor `2 * delta`: the syndrome reading and the
regret reading of the same deviation agree on wrongness. -/
theorem nonzero_syndrome_regret_floor
    {r : Nat → Nat → Int} {σ : Nat → Nat} {n : Nat} {δ : Int}
    (hσ : IsPermOn σ n)
    (hdiag : ∀ i, i < n → r i i = 0)
    (hδ : 0 < δ)
    (hoff : ∀ i, i < n → ∀ j, j < n → i ≠ j → δ ≤ r i j)
    {k : Nat} (hk : syn n (k + 1) (perr σ) ≠ 0) :
    2 * δ ≤ regret r σ n := by
  rcases Classical.em (∃ i, i < n ∧ σ i ≠ i) with hmoved | hnone
  · exact regret_ge_two_delta hσ hdiag hδ hoff hmoved
  exfalso
  apply hk
  unfold syn perr
  apply SyndromeWitness.sumBelow_zero
  intro i hi
  have hfix : σ i = i := by
    rcases Classical.em (σ i = i) with h | hne
    · exact h
    · exact absurd ⟨i, hi, hne⟩ hnone
  rw [hfix]
  simp

/-- Zero regret under the strict kernel forces zero
syndrome at every moment: the two readings agree on
correctness. -/
theorem regret_zero_syn_zero
    {r : Nat → Nat → Int} {σ : Nat → Nat} {n k : Nat}
    (hσ : ∀ i, i < n → σ i < n)
    (hdiag : ∀ i, i < n → r i i = 0)
    (hoff : ∀ i, i < n → ∀ j, j < n → i ≠ j → 0 < r i j)
    (hreg : regret r σ n = 0) :
    syn n k (perr σ) = 0 := by
  have hid := (regret_eq_zero_iff hσ hdiag hoff).mp hreg
  unfold syn perr
  apply SyndromeWitness.sumBelow_zero
  intro i hi
  rw [hid i hi]
  simp

/-- Decoding the error recovers the answer: equal
permutation errors on the range give equal answers. -/
theorem decode_recovers_answer {σ τ : Nat → Nat} {_n : Nat}
    (h : ∀ i, perr σ i = perr τ i) :
    ∀ i, σ i = τ i := by
  intro i
  have hi := h i
  unfold perr at hi
  omega

/-- Combined acceptance is unique by either route: strict
regret zero alone, or vanishing shifted syndrome with
support in radius alone, each force the witness. The
hybrid accepts only when both readings pass, so a puncture
of one certificate cannot create a false accept inside the
radius. -/
theorem hybrid_acceptance_unique
    {r : Nat → Nat → Int} {σ : Nat → Nat} {n m : Nat}
    {l : List Nat}
    (hσ : IsPermOn σ n)
    (_hdiag : ∀ i, i < n → r i i = 0)
    (_hoff : ∀ i, i < n → ∀ j, j < n → i ≠ j → 0 < r i j)
    (hnd : SyndromeWitness.NoDup l) (hlen : l.length ≤ m + 1)
    (hlt : ∀ i, i ∈ l → i < n)
    (hsupp : SupportedOn (perr σ) l)
    (_hreg : regret r σ n = 0)
    (hshift : ∀ k, k < m → syn n (k + 1) (perr σ) = 0) :
    ∀ i, i < n → σ i = i :=
  syndrome_separates_tight_cycle hσ hnd hlen hlt hsupp hshift

/-- The witness itself passes both readings. -/
theorem witness_passes_both
    {r : Nat → Nat → Int} {n k : Nat}
    (hdiag : ∀ i, i < n → r i i = 0) :
    regret r id n = 0 ∧ syn n k (perr id) = 0 := by
  constructor
  · unfold regret regretList
    apply (DualCycleWitness.sumList_eq_zero_iff
      (f := fun i => r i (id i)) (l := List.range n) ?_).mpr
    · intro i hi
      have hi' : i < n := List.mem_range.mp hi
      show r i (id i) = 0
      rw [show id i = i from rfl, hdiag i hi']
    · intro i hi
      have hi' : i < n := List.mem_range.mp hi
      show 0 ≤ r i (id i)
      rw [show id i = i from rfl, hdiag i hi']
      omega
  · unfold syn perr
    apply SyndromeWitness.sumBelow_zero
    intro i _
    simp

/-! ## Refutations: what the merge does NOT buy -/

/-- Refutation: vanishing zeroth + two shifted moments does
not force a general error to zero past the radius
(`e = [1,-3,3,-1]`, support 4 > r+1 = 3). The support
bound in syndrome_separates_tight_cycle is essential. -/
theorem refute_syn_zero_past_radius :
    ∃ e : Nat → Int,
      (∃ i, e i ≠ 0) ∧
      syn 4 0 e = 0 ∧ syn 4 1 e = 0 ∧ syn 4 2 e = 0 := by
  refine ⟨fun i => if i = 0 then 1 else if i = 1 then -3
      else if i = 2 then 3 else if i = 3 then -1 else 0,
    ⟨0, by decide⟩, by decide, by decide, by decide⟩

/-- Refutation: equal regret does not determine the
syndrome. Constant off-diagonal kernel: swapping rows
0,1 and swapping rows 0,2 both pay regret 2, but their
first shifted syndromes differ (-1 vs -4). -/
theorem refute_regret_determines_syndrome :
    ∃ (r : Nat → Nat → Int) (σ τ : Nat → Nat),
      regret r σ 3 = regret r τ 3 ∧
      syn 3 1 (perr σ) ≠ syn 3 1 (perr τ) := by
  refine ⟨fun i j => if i = j then 0 else 1,
    fun i => if i = 0 then 1 else if i = 1 then 0 else i,
    fun i => if i = 0 then 2 else if i = 2 then 0 else i,
    by decide, by decide⟩

/-- Refutation: equal syndrome does not determine regret.
Scaling the kernel scales regret, syndrome unchanged:
regret magnitude is a generator choice, not difficulty. -/
theorem refute_syndrome_determines_regret :
    ∃ (r : Nat → Nat → Int) (σ : Nat → Nat) (k : Nat),
      syn 3 k (perr σ) = syn 3 k (perr σ) ∧
      regret (fun i j => 2 * r i j) σ 3 ≠ regret r σ 3 := by
  refine ⟨fun i j => if i = j then 0 else 1,
    fun i => if i = 0 then 1 else if i = 1 then 0 else i,
    1, rfl, by decide⟩

/-- Refutation: the free moment is a permutation fact, not
a general-error fact: a general error can have nonzero
zeroth moment, so the one-check saving does not transfer
outside bijection degrees of freedom. -/
theorem refute_free_moment_general :
    ∃ e : Nat → Int, syn 2 0 e ≠ 0 := by
  exact ⟨fun i => if i = 0 then 1 else 0, by decide⟩

/-- Sharpness, general form: weight-3 errors with equal
zeroth moment can share four shifted moments
(`[1,0,10,0,5,0]` vs `[0,5,0,10,0,1]`, difference the
binomial kernel vector). Past `2t <= r + 1` the shifted
syndrome does not decode in general. -/
theorem refute_past_hybrid_radius :
    ∃ e e' : Nat → Int,
      SupportedOn e [0, 2, 4] ∧ SupportedOn e' [1, 3, 5] ∧
      (∃ i, e i ≠ e' i) ∧
      syn 6 0 e = syn 6 0 e' ∧
      ∀ k, k < 4 → syn 6 (k + 1) e = syn 6 (k + 1) e' := by
  refine ⟨fun i => if i = 0 then 1 else if i = 2 then 10
        else if i = 4 then 5 else 0,
      fun i => if i = 1 then 5 else if i = 3 then 10
        else if i = 5 then 1 else 0,
      ?_, ?_, ⟨0, by decide⟩, by decide, ?_⟩
  · intro i hi
    simp at hi
    simp [hi.1, hi.2.1, hi.2.2]
  · intro i hi
    simp at hi
    simp [hi.1, hi.2.1, hi.2.2]
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Package: the merged certificate. Unique optimum by
the dual reading, free zeroth moment, decoding radius
`2t <= r + 1` from `r` shifted checks, and syndrome
separation of any alternative optimum in radius. -/
theorem hybrid_certificate_package
    {u v : Nat → Int} {r : Nat → Nat → Int} {n m : Nat}
    (hdiag : ∀ i, i < n → r i i = 0)
    (hoff : ∀ i, i < n → ∀ j, j < n → i ≠ j → 0 < r i j) :
    (∀ σ : Nat → Nat, IsPermOn σ n →
      cost (fun i j => u i + v j + r i j) id n
          ≤ cost (fun i j => u i + v j + r i j) σ n ∧
      (cost (fun i j => u i + v j + r i j) σ n
          = cost (fun i j => u i + v j + r i j) id n
        ↔ ∀ i, i < n → σ i = i)) ∧
    (∀ σ : Nat → Nat, IsPermOn σ n → syn n 0 (perr σ) = 0) ∧
    (∀ σ : Nat → Nat, ∀ l : List Nat, IsPermOn σ n →
      SyndromeWitness.NoDup l → l.length ≤ m + 1 →
      (∀ i, i ∈ l → i < n) → SupportedOn (perr σ) l →
      (∀ k, k < m → syn n (k + 1) (perr σ) = 0) →
      ∀ i, i < n → σ i = i) := by
  refine ⟨fun σ hσ => unique_optimum u v r n hdiag hoff σ hσ,
    fun σ hσ => perm_error_syn_zero hσ,
    fun σ l hσ hnd hlen hlt hsupp hshift =>
      syndrome_separates_tight_cycle hσ hnd hlen hlt hsupp
        hshift⟩

#print axioms perm_error_syn_zero
#print axioms hybrid_decoding_unique
#print axioms hybrid_one_check_fewer
#print axioms syndrome_separates_tight_cycle
#print axioms nonzero_syndrome_regret_floor
#print axioms hybrid_acceptance_unique
#print axioms hybrid_certificate_package
#print axioms refute_syn_zero_past_radius
#print axioms refute_past_hybrid_radius

end UnifiedDeviationWitness
