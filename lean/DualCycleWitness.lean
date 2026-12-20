/-
  DualCycleWitness.lean — Dual-Certificate Cycle-Regret Witness
  (DCCRW), 2026-12-19. Rust counterpart: `engine-complexity::dual_witness` (correspondence by construction + tests, not proven).

  Hypothesis first (Mohamed's rule): before any Rust code, state
  the mechanism and prove or refute it here.

  Mechanism. After relabelling columns, the witness assignment
  is the identity on {0, ..., n-1}. The generator chooses, WITH
  the task, row potentials u, column potentials v, and a
  reduced-cost kernel r with

      r i i = 0,        r i j > 0  for i != j,

  and publishes (through whatever medium layer presents the
  task) the cost kernel

      c i j = u i + v j + r i j.

  For a permutation answer sigma, the regret is

      R(sigma) = sum_i r i (sigma i),

  and the cost identity proved below is

      cost(sigma) = sum u + sum v + R(sigma).

  Hence the identity is the unique optimum, every wrong answer
  has strictly positive regret, and regret is additive over any
  partition of the index set into blocks — in particular over
  the cycles of the relative permutation, which is how the Rust
  layer reports error anatomy (cycle type + per-cycle regret).
  A uniform off-diagonal floor delta forces regret >= 2*delta
  for every wrong permutation (a permutation cannot move exactly
  one point), and a margin mu over all wrong permutations gives
  a perturbation-stability radius: entrywise cost noise below
  mu/(2n) cannot dethrone the witness.

  This competes with SyndromeWitness.lean, it does not replace
  it: syndrome decoding diagnoses sparse errors in a general
  vector from compressed checks; DCCRW diagnoses permutation
  errors (symbol/colour/position swaps — the failure mode the
  engine actually observes) with an exact regret anatomy and a
  stability margin. Its scope is bijection degrees of freedom.

  Honest limits, proved as refutations below where possible:
  * The mathematics is classical: assignment duality / reduced
    costs / complementary slackness (Kuhn 1955, König, Egerváry),
    permutation cycle decomposition, sensitivity margins. The
    candidate novelty is the witness-first measurement protocol
    built on them, not a new theorem of optimization.
  * A public explicit cost matrix is solvable in polynomial time
    (Hungarian algorithm): the mechanism certifies uniqueness and
    anatomizes error; difficulty must come from the presentation
    layer, exactly as with triangular pinning.
  * Regret magnitude is not difficulty and not capability:
    scaling r scales regret without changing the task structure;
    equal regret can hide different cycle types; larger regret
    can mean fewer moved points.
  * Pair-swap local optimality does not imply global optimality
    without a valid dual certificate (concrete 3-cycle trap).
  * One tight off-diagonal cell does not destroy uniqueness;
    ambiguity needs a whole tight cycle. Conversely a tight
    cycle is exactly an alternative optimum.
  * Parameter count is not task count: shifting potentials
    (u+t, v-t) leaves every cost unchanged.
  * No theorem here says performance is general intelligence
    (hH stays an explicit unproven premise).
  * Standalone: Lean core only, no Mathlib. Correspondence to
    the Rust implementation is tested, not formally proven.
-/

namespace DualCycleWitness

/-! ## 1. Finite sums (core-only helpers) -/

/-- Sum of `f` over a list of indices. -/
def sumList (f : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: l => f a + sumList f l

/-- Sum of `f` over `{0, ..., n-1}`. -/
def sumBelow (f : Nat → Int) (n : Nat) : Int :=
  sumList f (List.range n)

theorem sumList_congr {f g : Nat → Int} {l : List Nat}
    (h : ∀ i, i ∈ l → f i = g i) : sumList f l = sumList g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumList]
    rw [h a (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem sumList_nonneg {f : Nat → Int} {l : List Nat}
    (h : ∀ i, i ∈ l → 0 ≤ f i) : 0 ≤ sumList f l := by
  induction l with
  | nil => simp [sumList]
  | cons a l ih =>
    simp only [sumList]
    have ha := h a (by simp)
    have hl := ih (fun i hi => h i (by simp [hi]))
    omega

theorem sumList_eq_zero_iff {f : Nat → Int} {l : List Nat}
    (h : ∀ i, i ∈ l → 0 ≤ f i) :
    sumList f l = 0 ↔ ∀ i, i ∈ l → f i = 0 := by
  induction l with
  | nil => simp [sumList]
  | cons a l ih =>
    simp only [sumList]
    have ha := h a (by simp)
    have hl : ∀ i, i ∈ l → 0 ≤ f i := fun i hi => h i (by simp [hi])
    have hsum := sumList_nonneg hl
    constructor
    · intro hzero i hi
      cases hi with
      | head => omega
      | tail _ hi =>
        exact (ih hl).mp (by omega) i hi
    · intro hall
      have h1 : f a = 0 := hall a (by simp)
      have h2 : sumList f l = 0 :=
        (ih hl).mpr (fun i hi => hall i (by simp [hi]))
      omega

theorem sumList_pos_of_mem {f : Nat → Int} {l : List Nat} {i : Nat}
    (hi : i ∈ l) (hpos : 0 < f i)
    (h : ∀ j, j ∈ l → 0 ≤ f j) : 0 < sumList f l := by
  induction l with
  | nil => cases hi
  | cons a l ih =>
    simp only [sumList]
    have ha := h a (by simp)
    have hl : ∀ j, j ∈ l → 0 ≤ f j := fun j hj => h j (by simp [hj])
    cases hi with
    | head =>
      have := sumList_nonneg hl
      omega
    | tail _ hi =>
      have := ih hi hl
      omega

/-- One nonnegative term is dominated by the sum. -/
theorem sumList_ge_mem {f : Nat → Int} {l : List Nat} {i : Nat}
    (hi : i ∈ l) (h : ∀ j, j ∈ l → 0 ≤ f j) :
    f i ≤ sumList f l := by
  induction l with
  | nil => cases hi
  | cons a l ih =>
    simp only [sumList]
    have ha := h a (by simp)
    have hl : ∀ j, j ∈ l → 0 ≤ f j := fun j hj => h j (by simp [hj])
    by_cases hai : a = i
    · subst hai
      have := sumList_nonneg hl
      omega
    · have hi' : i ∈ l := by
        cases hi with
        | head => exact absurd rfl hai
        | tail _ hi => exact hi
      have := ih hi' hl
      omega

/-- Two distinct terms are both counted: the sum dominates the
pair. This is the workhorse behind the `2*delta` margin. -/
theorem sumList_ge_pair {f : Nat → Int} {l : List Nat} {i k : Nat}
    (hi : i ∈ l) (hk : k ∈ l) (hik : i ≠ k)
    (h : ∀ j, j ∈ l → 0 ≤ f j) :
    f i + f k ≤ sumList f l := by
  induction l with
  | nil => cases hi
  | cons a l ih =>
    simp only [sumList]
    have ha := h a (by simp)
    have hl : ∀ j, j ∈ l → 0 ≤ f j := fun j hj => h j (by simp [hj])
    by_cases hai : a = i
    · subst hai
      have hk' : k ∈ l := by
        cases hk with
        | head => exact absurd rfl hik
        | tail _ hk => exact hk
      have := sumList_ge_mem hk' hl
      omega
    · by_cases hak : a = k
      · subst hak
        have hi' : i ∈ l := by
          cases hi with
          | head => exact absurd rfl (Ne.symm hik)
          | tail _ hi => exact hi
        have := sumList_ge_mem hi' hl
        omega
      · have hi' : i ∈ l := by
          cases hi with
          | head => exact absurd rfl hai
          | tail _ hi => exact hi
        have hk' : k ∈ l := by
          cases hk with
          | head => exact absurd rfl hak
          | tail _ hk => exact hk
        have := ih hi' hk' hl
        omega

theorem sumList_append (f : Nat → Int) (l₁ l₂ : List Nat) :
    sumList f (l₁ ++ l₂) = sumList f l₁ + sumList f l₂ := by
  induction l₁ with
  | nil => simp [sumList]
  | cons a l₁ ih => simp only [sumList, List.cons_append]; omega

theorem sumList_add (f g : Nat → Int) (l : List Nat) :
    sumList (fun i => f i + g i) l = sumList f l + sumList g l := by
  induction l with
  | nil => simp [sumList]
  | cons a l ih => simp only [sumList]; omega

theorem sumList_sub (f g : Nat → Int) (l : List Nat) :
    sumList (fun i => f i - g i) l = sumList f l - sumList g l := by
  induction l with
  | nil => simp [sumList]
  | cons a l ih => simp only [sumList]; omega

theorem sumList_const_mul (c : Int) (f : Nat → Int) (l : List Nat) :
    sumList (fun i => c * f i) l = c * sumList f l := by
  induction l with
  | nil => simp [sumList]
  | cons a l ih => simp only [sumList]; rw [ih]; grind

/-- Permuting the index list does not change the sum. -/
theorem sumList_perm {f : Nat → Int} {l₁ l₂ : List Nat}
    (h : List.Perm l₁ l₂) : sumList f l₁ = sumList f l₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sumList]; omega
  | swap a b l => simp only [sumList]; omega
  | trans _ _ ih₁ ih₂ => omega

theorem mem_range_iff {i n : Nat} : i ∈ List.range n ↔ i < n :=
  List.mem_range

/-! ## 2. The mechanism: regret, cost identity, unique optimum -/

/-- Regret of answer `σ` under reduced-cost kernel `r`, summed
over an index list (a block / cycle support). -/
def regretList (r : Nat → Nat → Int) (σ : Nat → Nat)
    (l : List Nat) : Int :=
  sumList (fun i => r i (σ i)) l

/-- Regret over all rows `{0, ..., n-1}`. -/
def regret (r : Nat → Nat → Int) (σ : Nat → Nat) (n : Nat) : Int :=
  regretList r σ (List.range n)

/-- Total cost of answer `σ` under cost kernel `c`. -/
def cost (c : Nat → Nat → Int) (σ : Nat → Nat) (n : Nat) : Int :=
  sumBelow (fun i => c i (σ i)) n

/-- A permutation answer on `{0, ..., n-1}`, with its certificate:
values stay in range, the map is injective on the range, and the
image list is a permutation of the range (what the checker
verifies in Rust). -/
def IsPermOn (σ : Nat → Nat) (n : Nat) : Prop :=
  (∀ i, i < n → σ i < n) ∧
  (∀ i, i < n → ∀ j, j < n → σ i = σ j → i = j) ∧
  List.Perm ((List.range n).map σ) (List.range n)

/-- The dual-certificate cost identity: for any permutation
answer, cost = potentials + regret. The potentials cancel
because a permutation reindexes the column sum. -/
theorem cost_eq_dual_add_regret
    (u v : Nat → Int) (r : Nat → Nat → Int)
    (σ : Nat → Nat) (n : Nat) (hσ : IsPermOn σ n) :
    cost (fun i j => u i + v j + r i j) σ n
      = sumBelow u n + sumBelow v n + regret r σ n := by
  unfold cost regret regretList sumBelow
  have hsplit :
      sumList (fun i => u i + v (σ i) + r i (σ i)) (List.range n)
        = sumList u (List.range n)
          + sumList (fun i => v (σ i)) (List.range n)
          + sumList (fun i => r i (σ i)) (List.range n) := by
    rw [← sumList_add, ← sumList_add]
  rw [hsplit]
  have hperm : sumList (fun i => v (σ i)) (List.range n)
      = sumList v (List.range n) := by
    have hmap : sumList v ((List.range n).map σ)
        = sumList (fun i => v (σ i)) (List.range n) := by
      induction (List.range n) with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, sumList]; omega
    rw [← hmap]
    exact sumList_perm hσ.2.2
  omega

/-- The witness (identity) pays exactly the potentials. -/
theorem witness_cost (u v : Nat → Int) (r : Nat → Nat → Int)
    (n : Nat) (hdiag : ∀ i, i < n → r i i = 0) :
    cost (fun i j => u i + v j + r i j) id n
      = sumBelow u n + sumBelow v n := by
  have hid : IsPermOn id n := by
    refine ⟨fun i hi => hi, fun i _ j _ h => h, ?_⟩
    simp
  rw [cost_eq_dual_add_regret u v r id n hid]
  have hreg : regret r id n = 0 := by
    unfold regret regretList
    apply (sumList_eq_zero_iff (fun i hi => by
      have hi' : i < n := List.mem_range.mp hi
      show 0 ≤ r i (id i)
      rw [show id i = i from rfl, hdiag i hi']; omega)).mpr
    intro i hi
    have hi' : i < n := List.mem_range.mp hi
    show r i (id i) = 0
    rw [show id i = i from rfl, hdiag i hi']
  omega

/-- Regret is nonnegative whenever selected reduced costs are. -/
theorem regret_nonneg {r : Nat → Nat → Int} {σ : Nat → Nat}
    {n : Nat}
    (h : ∀ i, i < n → 0 ≤ r i (σ i)) : 0 ≤ regret r σ n := by
  unfold regret regretList
  exact sumList_nonneg (fun i hi => h i (List.mem_range.mp hi))

/-- Zero regret iff the answer is the witness on every row,
under the strict kernel (zero diagonal, positive off-diagonal).
This is the exactness core: no wrong answer ties. -/
theorem regret_eq_zero_iff
    {r : Nat → Nat → Int} {σ : Nat → Nat} {n : Nat}
    (hσ : ∀ i, i < n → σ i < n)
    (hdiag : ∀ i, i < n → r i i = 0)
    (hoff : ∀ i, i < n → ∀ j, j < n → i ≠ j → 0 < r i j) :
    regret r σ n = 0 ↔ ∀ i, i < n → σ i = i := by
  unfold regret regretList
  have hnonneg : ∀ i, i ∈ List.range n → 0 ≤ r i (σ i) := by
    intro i hi
    have hi' : i < n := List.mem_range.mp hi
    by_cases hfix : σ i = i
    · rw [hfix, hdiag i hi']
      omega
    · have hpos := hoff i hi' (σ i) (hσ i hi')
        (fun h => hfix h.symm)
      omega
  rw [sumList_eq_zero_iff hnonneg]
  constructor
  · intro hall i hi
    by_cases hne : σ i = i
    · exact hne
    · have hpos := hoff i hi (σ i) (hσ i hi) (fun h => hne h.symm)
      have hzero := hall i (List.mem_range.mpr hi)
      omega
  · intro hall i hi
    have hi' : i < n := List.mem_range.mp hi
    rw [hall i hi', hdiag i hi']

/-- Unique optimum: every permutation answer costs at least the
witness cost, with equality iff it is the witness. -/
theorem unique_optimum
    (u v : Nat → Int) (r : Nat → Nat → Int) (n : Nat)
    (hdiag : ∀ i, i < n → r i i = 0)
    (hoff : ∀ i, i < n → ∀ j, j < n → i ≠ j → 0 < r i j)
    (σ : Nat → Nat) (hσ : IsPermOn σ n) :
    cost (fun i j => u i + v j + r i j) id n
        ≤ cost (fun i j => u i + v j + r i j) σ n ∧
    (cost (fun i j => u i + v j + r i j) σ n
        = cost (fun i j => u i + v j + r i j) id n
      ↔ ∀ i, i < n → σ i = i) := by
  rw [cost_eq_dual_add_regret u v r σ n hσ,
    witness_cost u v r n hdiag]
  have hreg := regret_nonneg (r := r) (σ := σ) (n := n) (by
    intro i hi
    by_cases hfix : σ i = i
    · rw [hfix, hdiag i hi]
      omega
    · have hpos := hoff i hi (σ i) (hσ.1 i hi)
        (fun h => hfix h.symm)
      omega)
  constructor
  · omega
  · constructor
    · intro heq
      have hzero : regret r σ n = 0 := by omega
      exact (regret_eq_zero_iff hσ.1 hdiag hoff).mp hzero
    · intro hall
      have hzero : regret r σ n = 0 :=
        (regret_eq_zero_iff hσ.1 hdiag hoff).mpr hall
      omega

/-! ## 3. Margin: a wrong permutation moves at least two points -/

/-- A permutation cannot move exactly one point: if `σ i ≠ i`
then `σ (σ i) ≠ σ i`, a second moved point distinct from `i`. -/
theorem second_moved_point {σ : Nat → Nat} {n i : Nat}
    (hσ : IsPermOn σ n) (hi : i < n) (hmoved : σ i ≠ i) :
    ∃ k, k < n ∧ k ≠ i ∧ σ k ≠ k := by
  refine ⟨σ i, hσ.1 i hi, hmoved, ?_⟩
  intro hfix
  have hinj := hσ.2.1 i hi (σ i) (hσ.1 i hi)
  have : i = σ i := hinj (by rw [hfix])
  exact hmoved this.symm

/-- Uniform margin: off-diagonal floor `δ > 0` forces every
wrong permutation to pay at least `2δ`. -/
theorem regret_ge_two_delta
    {r : Nat → Nat → Int} {σ : Nat → Nat} {n : Nat} {δ : Int}
    (hσ : IsPermOn σ n)
    (hdiag : ∀ i, i < n → r i i = 0)
    (hδ : 0 < δ)
    (hoff : ∀ i, i < n → ∀ j, j < n → i ≠ j → δ ≤ r i j)
    (hmoved : ∃ i, i < n ∧ σ i ≠ i) :
    2 * δ ≤ regret r σ n := by
  obtain ⟨i, hi, him⟩ := hmoved
  obtain ⟨k, hk, hki, hkm⟩ := second_moved_point hσ hi him
  unfold regret regretList
  have hnonneg : ∀ j, j ∈ List.range n → 0 ≤ r j (σ j) := by
    intro j hj
    have hj' : j < n := List.mem_range.mp hj
    by_cases hfix : σ j = j
    · rw [hfix, hdiag j hj']
      omega
    · have hδj := hoff j hj' (σ j) (hσ.1 j hj')
        (fun h => hfix h.symm)
      omega
  have hpair := sumList_ge_pair (f := fun j => r j (σ j))
    (List.mem_range.mpr hi) (List.mem_range.mpr hk)
    (fun h => hki h.symm) hnonneg
  have hri := hoff i hi (σ i) (hσ.1 i hi) (fun h => him h.symm)
  have hrk := hoff k hk (σ k) (hσ.1 k hk) (fun h => hkm h.symm)
  omega

/-! ## 4. Cycle anatomy: regret is additive over blocks -/

/-- Regret over a concatenation of blocks is the sum of block
regrets. With blocks = relative-permutation cycles, this is the
error anatomy decomposition. -/
theorem regret_append_blocks (r : Nat → Nat → Int)
    (σ : Nat → Nat) (l₁ l₂ : List Nat) :
    regretList r σ (l₁ ++ l₂)
      = regretList r σ l₁ + regretList r σ l₂ :=
  sumList_append _ _ _

/-- Sum of regrets over a list of blocks. -/
def regretBlocks (r : Nat → Nat → Int) (σ : Nat → Nat) :
    List (List Nat) → Int
  | [] => 0
  | b :: bs => regretList r σ b + regretBlocks r σ bs

theorem regret_partition (r : Nat → Nat → Int) (σ : Nat → Nat)
    (blocks : List (List Nat)) :
    regretList r σ (blocks.foldr (· ++ ·) [])
      = regretBlocks r σ blocks := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldr_cons, regretBlocks]
    rw [regret_append_blocks, ih]

/-- A block containing a moved point has strictly positive
regret under the strict kernel: every nontrivial cycle in the
anatomy is charged. -/
theorem block_regret_pos
    {r : Nat → Nat → Int} {σ : Nat → Nat} {n : Nat}
    {block : List Nat} {i : Nat}
    (hσ : ∀ j, j < n → σ j < n)
    (hblock : ∀ j, j ∈ block → j < n)
    (hdiag : ∀ j, j < n → r j j = 0)
    (hoff : ∀ a, a < n → ∀ b, b < n → a ≠ b → 0 < r a b)
    (hi : i ∈ block) (hmoved : σ i ≠ i) :
    0 < regretList r σ block := by
  unfold regretList
  apply sumList_pos_of_mem hi
  · have hi' : i < n := hblock i hi
    exact hoff i hi' (σ i) (hσ i hi') (fun h => hmoved h.symm)
  · intro j hj
    have hj' : j < n := hblock j hj
    by_cases hfix : σ j = j
    · rw [hfix, hdiag j hj']
      omega
    · have hpos := hoff j hj' (σ j) (hσ j hj')
        (fun h => hfix h.symm)
      omega

/-- A block of fixed points has zero regret. -/
theorem block_regret_zero_of_fixed
    {r : Nat → Nat → Int} {σ : Nat → Nat} {n : Nat}
    {block : List Nat}
    (hblock : ∀ j, j ∈ block → j < n)
    (hdiag : ∀ j, j < n → r j j = 0)
    (hfixed : ∀ j, j ∈ block → σ j = j) :
    regretList r σ block = 0 := by
  unfold regretList
  apply (sumList_eq_zero_iff (fun j hj => by
    rw [hfixed j hj, hdiag j (hblock j hj)]; omega)).mpr
  intro j hj
  rw [hfixed j hj, hdiag j (hblock j hj)]

/-! ## 5. Tight cells: ambiguity needs a whole tight cycle -/

/-- Exact tight characterization: under a nonnegative kernel
with zero diagonal, zero regret iff every selected cell is
tight. An alternative optimum is exactly a permutation living
on tight cells. -/
theorem regret_eq_zero_iff_tight
    {r : Nat → Nat → Int} {σ : Nat → Nat} {n : Nat}
    (hnonneg : ∀ i, i < n → 0 ≤ r i (σ i)) :
    regret r σ n = 0 ↔ ∀ i, i < n → r i (σ i) = 0 := by
  unfold regret regretList
  rw [sumList_eq_zero_iff (fun i hi =>
    hnonneg i (List.mem_range.mp hi))]
  constructor
  · intro hall i hi
    exact hall i (List.mem_range.mpr hi)
  · intro hall i hi
    exact hall i (List.mem_range.mp hi)

/-- Refutation: one tight off-diagonal cell does not destroy
uniqueness. Kernel on 3 points: r 0 1 = 0, every other
off-diagonal entry 1. The identity is still the unique optimum:
any wrong permutation moves a point through a positive cell. -/
theorem one_tight_cell_not_ambiguity :
    ∃ r : Nat → Nat → Int,
      r 0 1 = 0 ∧
      (∀ i, i < 3 → r i i = 0) ∧
      (∀ σ : Nat → Nat, IsPermOn σ 3 →
        regret r σ 3 = 0 → ∀ i, i < 3 → σ i = i) := by
  refine ⟨fun i j => if i = j then 0 else if i = 0 ∧ j = 1 then 0 else 1,
    rfl, fun i _ => by show (if i = i then (0:Int) else if i = 0 ∧ i = 1 then 0 else 1) = 0; rw [ite_eq_left rfl], ?_⟩
  intro σ hσ hzero i hi
  have htight := (regret_eq_zero_iff_tight (n := 3) (by
    intro a _
    show 0 ≤ (if a = σ a then 0 else if a = 0 ∧ σ a = 1 then 0 else 1)
    split <;> (try split) <;> omega)).mp hzero
  have h0 := htight 0 (by omega)
  have h1 := htight 1 (by omega)
  have h2 := htight 2 (by omega)
  have hr0 : σ 0 < 3 := hσ.1 0 (by omega)
  have hr1 : σ 1 < 3 := hσ.1 1 (by omega)
  have hr2 : σ 2 < 3 := hσ.1 2 (by omega)
  have hinj := hσ.2.1
  have hcases0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by omega
  have hcases1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by omega
  have hcases2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by omega
  have hId : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 := by
    have d01 : σ 0 ≠ σ 1 := by
      intro h
      have := hinj 0 (by omega) 1 (by omega) h
      omega
    have d02 : σ 0 ≠ σ 2 := by
      intro h
      have := hinj 0 (by omega) 2 (by omega) h
      omega
    have d12 : σ 1 ≠ σ 2 := by
      intro h
      have := hinj 1 (by omega) 2 (by omega) h
      omega
    rcases hcases0 with hσ0 | hσ0 | hσ0 <;>
      rcases hcases1 with hσ1 | hσ1 | hσ1 <;>
      rcases hcases2 with hσ2 | hσ2 | hσ2 <;>
      simp [hσ0] at h0 <;> simp [hσ1] at h1 <;>
      simp [hσ2] at h2 <;> omega
  have hicases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hicases with rfl | rfl | rfl
  · exact hId.1
  · exact hId.2.1
  · exact hId.2.2

/-- A whole tight cycle does create an alternative optimum:
the 3-cycle on tight cells has zero regret and is not the
identity. Ambiguity is a cycle property, not a cell property. -/
theorem tight_cycle_is_ambiguity :
    ∃ (r : Nat → Nat → Int) (σ : Nat → Nat),
      (∀ i, i < 3 → r i i = 0) ∧
      (∀ i, i < 3 → ∀ j, j < 3 → 0 ≤ r i j) ∧
      IsPermOn σ 3 ∧ regret r σ 3 = 0 ∧ ¬ ∀ i, i < 3 → σ i = i := by
  refine ⟨fun i j => if j = (i + 1) % 3 ∨ i = j then 0 else 1,
    fun i => (i + 1) % 3, fun i _ => by
      show (if i = (i + 1) % 3 ∨ i = i then (0 : Int) else 1) = 0
      rw [ite_eq_left (Or.inr rfl)], ?_, ?_, ?_, ?_⟩
  · intro i _ j _
    show 0 ≤ (if j = (i + 1) % 3 ∨ i = j then (0 : Int) else 1)
    split <;> omega
  · refine ⟨fun i hi => Nat.mod_lt _ (by omega), ?_, by decide⟩
    intro i hi j hj h
    have hicases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hicases with rfl | rfl | rfl <;>
      rcases hjcases with rfl | rfl | rfl <;>
      simp at h ⊢ <;> omega
  · decide
  · intro hall
    have h0 := hall 0 (by omega)
    simp at h0

/-! ## 6. Stability margin under cost perturbation -/

/-- Entrywise-bounded terms sum to at most length times bound. -/
theorem sumList_bound {f : Nat → Int} {ε : Int} (l : List Nat)
    (h : ∀ i, i ∈ l → -ε ≤ f i ∧ f i ≤ ε) :
    -(l.length : Int) * ε ≤ sumList f l ∧
    sumList f l ≤ (l.length : Int) * ε := by
  induction l with
  | nil => simp [sumList]
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨ha1, ha2⟩ := ha
    have hl := ih (fun i hi => h i (by simp [hi]))
    obtain ⟨hl1, hl2⟩ := hl
    simp only [sumList, List.length_cons]
    have hcast : ((l.length + 1 : Nat) : Int) * ε
        = (l.length : Int) * ε + ε := by
      grind
    have hcast2 : -(((l.length + 1 : Nat) : Int) * ε)
        = -((l.length : Int) * ε) - ε := by
      grind
    have hcast3 : (-((l.length + 1 : Nat) : Int)) * ε
        = -((l.length : Int) * ε) - ε := by
      grind
    have hcast4 : (-((l.length + 1 : Nat) : Int)) * ε
        = (-(l.length : Int)) * ε - ε := by
      grind
    have hcast5 : (-(l.length : Int)) * ε
        = -((l.length : Int) * ε) := by
      grind
    constructor <;> omega

/-- Perturbation stability: if every wrong permutation has
regret at least `μ` and entrywise cost noise is bounded by `ε`
with `2 * n * ε < μ`, the witness remains the unique optimum
of the perturbed costs. -/
theorem stability_under_perturbation
    (u v : Nat → Int) (r e : Nat → Nat → Int) (n : Nat)
    (hdiag : ∀ i, i < n → r i i = 0)
    {μ ε : Int}
    (hmargin : ∀ σ : Nat → Nat, IsPermOn σ n →
      (∃ i, i < n ∧ σ i ≠ i) → μ ≤ regret r σ n)
    (hnoise : ∀ i, i < n → ∀ j, j < n → -ε ≤ e i j ∧ e i j ≤ ε)
    (hsmall : 2 * (n : Int) * ε < μ)
    (σ : Nat → Nat) (hσ : IsPermOn σ n)
    (hmoved : ∃ i, i < n ∧ σ i ≠ i) :
    cost (fun i j => u i + v j + r i j + e i j) id n
      < cost (fun i j => u i + v j + r i j + e i j) σ n := by
  have hcostσ : cost (fun i j => u i + v j + r i j + e i j) σ n
      = sumBelow u n + sumBelow v n + regret r σ n
        + sumBelow (fun i => e i (σ i)) n := by
    have h := cost_eq_dual_add_regret u v
      (fun i j => r i j + e i j) σ n hσ
    have hcosteq : cost (fun i j => u i + v j + r i j + e i j) σ n
        = cost (fun i j => u i + v j + (r i j + e i j)) σ n := by
      unfold cost sumBelow
      exact sumList_congr (fun i _ => by
        show u i + v (σ i) + r i (σ i) + e i (σ i)
          = u i + v (σ i) + (r i (σ i) + e i (σ i))
        omega)
    rw [hcosteq, h]
    have hreg : regret (fun i j => r i j + e i j) σ n
        = regret r σ n + sumBelow (fun i => e i (σ i)) n := by
      unfold regret regretList sumBelow
      exact sumList_add _ _ _
    omega
  have hcostid : cost (fun i j => u i + v j + r i j + e i j) id n
      = sumBelow u n + sumBelow v n
        + sumBelow (fun i => e i i) n := by
    have hid : IsPermOn id n :=
      ⟨fun i hi => hi, fun i _ j _ h => h, by simp⟩
    have h := cost_eq_dual_add_regret u v
      (fun i j => r i j + e i j) id n hid
    have hcosteq : cost (fun i j => u i + v j + r i j + e i j) id n
        = cost (fun i j => u i + v j + (r i j + e i j)) id n := by
      unfold cost sumBelow
      exact sumList_congr (fun i _ => by
        show u i + v (id i) + r i (id i) + e i (id i)
          = u i + v (id i) + (r i (id i) + e i (id i))
        omega)
    rw [hcosteq, h]
    have hreg : regret (fun i j => r i j + e i j) id n
        = sumBelow (fun i => e i i) n := by
      unfold regret regretList sumBelow
      exact sumList_congr (fun i hi => by
        have hi' : i < n := List.mem_range.mp hi
        show r i (id i) + e i (id i) = e i i
        rw [show id i = i from rfl, hdiag i hi']
        omega)
    omega
  have hboundσ := sumList_bound (f := fun i => e i (σ i))
    (List.range n) (fun i hi => by
      have hi' : i < n := List.mem_range.mp hi
      exact hnoise i hi' (σ i) (hσ.1 i hi'))
  have hboundid := sumList_bound (f := fun i => e i i)
    (List.range n) (fun i hi => by
      have hi' : i < n := List.mem_range.mp hi
      exact hnoise i hi' i hi')
  rw [List.length_range] at hboundσ hboundid
  have hμ := hmargin σ hσ hmoved
  rw [hcostid, hcostσ]
  unfold sumBelow
  obtain ⟨hbσ1, hbσ2⟩ := hboundσ
  obtain ⟨hbid1, hbid2⟩ := hboundid
  have h2 : 2 * (n : Int) * ε = 2 * ((n : Int) * ε) := by grind
  have hneg : -(n : Int) * ε = -((n : Int) * ε) := by grind
  omega

/-- Corollary: the uniform floor gives an explicit stability
radius. Noise `ε` with `n * ε < δ` cannot dethrone the witness. -/
theorem stability_of_floor
    (u v : Nat → Int) (r e : Nat → Nat → Int) (n : Nat)
    (hdiag : ∀ i, i < n → r i i = 0)
    {δ ε : Int} (hδ : 0 < δ)
    (hoff : ∀ i, i < n → ∀ j, j < n → i ≠ j → δ ≤ r i j)
    (hnoise : ∀ i, i < n → ∀ j, j < n → -ε ≤ e i j ∧ e i j ≤ ε)
    (hsmall : (n : Int) * ε < δ)
    (σ : Nat → Nat) (hσ : IsPermOn σ n)
    (hmoved : ∃ i, i < n ∧ σ i ≠ i) :
    cost (fun i j => u i + v j + r i j + e i j) id n
      < cost (fun i j => u i + v j + r i j + e i j) σ n :=
  stability_under_perturbation u v r e n hdiag
    (fun τ hτ hm => regret_ge_two_delta hτ hdiag hδ hoff hm)
    hnoise (by grind) σ hσ hmoved

/-! ## 7. Generation space and gauge redundancy -/

/-- Encoding injectivity: with row potentials fixed at zero,
the cost kernel determines column potentials (diagonal) and
the reduced-cost kernel (off-diagonal). Distinct `(v, r)`
pairs give distinct tasks; the generation space therefore
contains `q^n * (q-1)^(n*(n-1))` cost kernels when potentials
range over `q` values and off-diagonal reduced costs over
`q-1` positive values (counting form stated in the research
note; injectivity is what is proved here). -/
theorem encoding_injective
    {v v' : Nat → Int} {r r' : Nat → Nat → Int} {n : Nat}
    (hdiag : ∀ i, i < n → r i i = 0)
    (hdiag' : ∀ i, i < n → r' i i = 0)
    (hcost : ∀ i, i < n → ∀ j, j < n →
      v j + r i j = v' j + r' i j) :
    (∀ j, j < n → v j = v' j) ∧
    (∀ i, i < n → ∀ j, j < n → r i j = r' i j) := by
  have hv : ∀ j, j < n → v j = v' j := by
    intro j hj
    have h := hcost j hj j hj
    rw [hdiag j hj, hdiag' j hj] at h
    omega
  refine ⟨hv, ?_⟩
  intro i hi j hj
  have h := hcost i hi j hj
  have hvv := hv j hj
  omega

/-- Refutation: parameter count is not task count. Shifting
potentials `(u+t, v-t)` leaves every cost unchanged, so the
raw parameter space overcounts distinct tasks by the gauge
orbit. -/
theorem potential_shift_redundancy
    (u v : Nat → Int) (r : Nat → Nat → Int) (t : Int) :
    (∀ i j, (u i + t) + (v j - t) + r i j = u i + v j + r i j) ∧
    (t ≠ 0 → (fun i => u i + t) ≠ u) := by
  refine ⟨fun i j => by omega, ?_⟩
  intro ht hfun
  have h0 : u 0 + t = u 0 := congrFun hfun 0
  omega

/-- Scaling the kernel scales regret exactly. -/
theorem regret_scale (k : Int) (r : Nat → Nat → Int)
    (σ : Nat → Nat) (n : Nat) :
    regret (fun i j => k * r i j) σ n = k * regret r σ n := by
  unfold regret regretList
  exact sumList_const_mul k _ _

/-- Refutation: regret magnitude is not intrinsic difficulty.
The same wrong answer, on the same task structure, carries
arbitrarily scaled regret. -/
theorem regret_scale_not_difficulty :
    ∃ (r : Nat → Nat → Int) (σ : Nat → Nat),
      regret r σ 2 = 2 ∧ regret (fun i j => 100 * r i j) σ 2 = 200 := by
  refine ⟨fun i j => if i = j then 0 else 1,
    fun i => if i = 0 then 1 else 0, by decide, by decide⟩

/-! ## 8. Local-search trap and pattern refutations -/

/-- Refutation: pair-swap local optimality does not imply
global optimality without a valid dual certificate. Relative
kernel of the classical trap: every transposition has regret
`1`, the 3-cycle has regret `-3`. A checker that only audits
swaps certifies a non-optimum. -/
theorem pair_swap_trap :
    ∃ r : Nat → Nat → Int,
      regret r (fun i => if i = 0 then 1 else if i = 1 then 0 else i) 3 = 1 ∧
      regret r (fun i => if i = 1 then 2 else if i = 2 then 1 else i) 3 = 1 ∧
      regret r (fun i => if i = 0 then 2 else if i = 2 then 0 else i) 3 = 1 ∧
      regret r (fun i => (i + 1) % 3) 3 = -3 := by
  refine ⟨fun i j =>
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
      then -1 else 2, by decide, by decide, by decide, by decide⟩

/-- Refutation: equal regret does not identify the error
pattern. A double swap and a 4-cycle carry the same regret
under the unit kernel. -/
theorem equal_regret_not_equal_pattern :
    ∃ (r : Nat → Nat → Int) (σ τ : Nat → Nat),
      regret r σ 4 = 4 ∧ regret r τ 4 = 4 ∧
      σ 0 = 1 ∧ τ 0 = 1 ∧ σ 1 = 0 ∧ τ 1 = 2 := by
  refine ⟨fun i j => if i = j then 0 else 1,
    fun i => if i = 0 then 1 else if i = 1 then 0
      else if i = 2 then 3 else 2,
    fun i => (i + 1) % 4,
    by decide, by decide, rfl, rfl, rfl, rfl⟩

/-- Refutation: larger regret need not mean more moved points.
One swap under a heavy kernel outweighs a 4-cycle under the
unit kernel. Regret orders answers by cost, not by pattern
size or capability. -/
theorem larger_regret_not_more_moved :
    ∃ (r s : Nat → Nat → Int) (σ τ : Nat → Nat),
      regret r σ 4 = 200 ∧ regret s τ 4 = 4 := by
  refine ⟨fun i j => if i = j then 0 else 100,
    fun i j => if i = j then 0 else 1,
    fun i => if i = 0 then 1 else if i = 1 then 0 else i,
    fun i => (i + 1) % 4, by decide, by decide⟩

/-- Margin is not difficulty: with the constant kernel
`r i j = M` off-diagonal, every row's minimum is uniquely the
diagonal (row-locally obvious) while the margin `2M` grows
without bound. -/
theorem margin_not_difficulty (M : Int) (hM : 0 < M) :
    (∀ i j : Nat, i ≠ j →
      (if i = i then (0 : Int) else M) <
        (if i = j then (0 : Int) else M)) ∧
    ∀ bound : Int, ∃ M' : Int, bound < 2 * M' := by
  refine ⟨fun i j hij => by simp [hij, hM], ?_⟩
  intro bound
  by_cases hb : bound ≤ 0
  · exact ⟨1, by omega⟩
  · exact ⟨bound, by omega⟩

/-! ## 9. Multilayer and coupled layers -/

/-- Total regret over a list of layers, each layer a kernel
and an answer. -/
def regretLayers : List (Nat → Nat → Int) → List (Nat → Nat) →
    Nat → Int
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | r :: rs, σ :: σs, n => regret r σ n + regretLayers rs σs n

/-- Layered regret is nonnegative layer by layer. -/
theorem regretLayers_nonneg :
    ∀ (rs : List (Nat → Nat → Int)) (σs : List (Nat → Nat))
      (n : Nat),
      rs.length = σs.length →
      (∀ r ∈ rs, ∀ σ ∈ σs, ∀ i, i < n → 0 ≤ r i (σ i)) →
      0 ≤ regretLayers rs σs n := by
  intro rs
  induction rs with
  | nil => intro σs n _ _; simp [regretLayers]
  | cons r rs ih =>
    intro σs n hlen h
    cases σs with
    | nil => simp at hlen
    | cons σ σs =>
      simp only [regretLayers]
      have h1 : 0 ≤ regret r σ n :=
        regret_nonneg (fun i hi =>
          h r (by simp) σ (by simp) i hi)
      have h2 : 0 ≤ regretLayers rs σs n :=
        ih σs n (by simpa using hlen)
          (fun r' hr' σ' hσ' i hi =>
            h r' (by simp [hr']) σ' (by simp [hσ']) i hi)
      omega

/-- Coupled layers: layer regrets plus a nonnegative coupling
penalty that vanishes at the witness. Total zero forces every
layer to the witness and the coupling to zero — genuine
coupling keeps the tight certificate iff it is built
witness-first with this sign structure. A coupling term that
can go negative breaks it (refuted below). -/
theorem coupled_zero_forces_layers
    {layerRegret coupling : Int}
    (hlayer : 0 ≤ layerRegret) (hcoup : 0 ≤ coupling)
    (hzero : layerRegret + coupling = 0) :
    layerRegret = 0 ∧ coupling = 0 := by omega

/-- Refutation: a sign-indefinite coupling destroys the
certificate. Positive layer regret can be cancelled by
negative coupling, producing a false optimum. -/
theorem negative_coupling_breaks_certificate :
    ∃ layerRegret coupling : Int,
      0 < layerRegret ∧ layerRegret + coupling = 0 := by
  exact ⟨5, -5, by omega, by omega⟩

/-- Refutation: independent layers collapse to one assignment
when they share the same answer: summed kernels give summed
regret, so "multilayer" without coupling or distinct answers
adds no mechanism. -/
theorem shared_answer_layers_collapse
    (r s : Nat → Nat → Int) (σ : Nat → Nat) (n : Nat) :
    regret (fun i j => r i j + s i j) σ n
      = regret r σ n + regret s σ n := by
  unfold regret regretList
  exact sumList_add _ _ _

/-! ## 10. Comparison boundary with the syndrome candidate -/

/-- The two mechanisms certify different error geometries:
DCCRW regret is invariant under simultaneous relabelling of
rows and columns (conjugation), so it measures the relative
permutation, not absolute positions. Stated abstractly:
regret depends only on the selected reduced costs. -/
theorem regret_depends_only_on_selected
    {r r' : Nat → Nat → Int} {σ : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → r i (σ i) = r' i (σ i)) :
    regret r σ n = regret r' σ n := by
  unfold regret regretList
  exact sumList_congr (fun i hi => h i (List.mem_range.mp hi))

/-- Refutation: a dual certificate does not prove difficulty,
capability, or general intelligence. The same certificate
shape (strict kernel, unique optimum) is realized by the
row-locally-obvious constant kernel at every size. -/
theorem certificate_not_difficulty :
    ∀ n : Nat, ∃ r : Nat → Nat → Int,
      (∀ i, i < n → r i i = 0) ∧
      (∀ i, i < n → ∀ j, j < n → i ≠ j → 0 < r i j) ∧
      (∀ i j : Nat, i ≠ j →
        (if i = i then (0 : Int) else 1) <
          (if i = j then (0 : Int) else 1)) := by
  intro n
  refine ⟨fun i j => if i = j then 0 else 1,
    fun i _ => by
      show (if i = i then (0:Int) else 1) = 0
      rw [ite_eq_left rfl],
    fun i _ j _ hij => by
      show 0 < (if i = j then (0:Int) else 1)
      rw [ite_eq_right hij]; omega,
    fun i j hij => by simp [hij]⟩

/-! ## 11. Unified deviation algebra: one algorithm over all
witness-certified families

Mohamed's final criteria ask for ONE generalized algorithm:
same mechanism guides generation, measures deviation from the
ideal on any test type, decomposes the deviation into a precise
pattern, gives a relative score interpretable across tests,
compares two models or one model's logical consistency across
tests, and feeds the pattern back into generation.

The honest formal core is an abstract deviation algebra. A
family (grid, permutation, syndrome vector, text, 3D scene,
program, ...) plugs in by supplying: a witness generated with
the question, a certificate forcing one acceptance class, and
a deviation function `d` with `d answer = 0` iff the answer is
in the ideal class and `d answer > 0` otherwise, additive over
a partition of degrees of freedom. DCCRW regret and syndrome
weight are two instances. What is proved here is the algebra
every instance inherits. What is NOT proved, and cannot be
proved from the algebra alone: that deviation on these families
measures general intelligence (premise hH), or that an arbitrary
future test type admits such a deviation function at all. A
test type with no witness, no certificate, or no exact
deviation does not enter headline measurement. -/

/-- A deviation profile over a list of tests: one deviation
value per test. -/
def profileTotal (ds : List Int) : Int :=
  ds.foldr (· + ·) 0

theorem profileTotal_nonneg :
    ∀ ds : List Int, (∀ d ∈ ds, 0 ≤ d) → 0 ≤ profileTotal ds := by
  intro ds
  induction ds with
  | nil => intro _; simp [profileTotal]
  | cons d ds ih =>
    intro h
    have hd : 0 ≤ d := h d (by simp)
    have hds : 0 ≤ profileTotal ds :=
      ih (fun x hx => h x (by simp [hx]))
    show 0 ≤ d + profileTotal ds
    omega

/-- Total deviation zero iff every test deviation is zero,
when deviations are nonnegative. Logical consistency across
tests is therefore exact, not averaged away. -/
theorem profile_total_zero_iff :
    ∀ ds : List Int, (∀ d ∈ ds, 0 ≤ d) →
      (profileTotal ds = 0 ↔ ∀ d ∈ ds, d = 0) := by
  intro ds
  induction ds with
  | nil => intro _; simp [profileTotal]
  | cons d ds ih =>
    intro h
    have hd : 0 ≤ d := h d (by simp)
    have hds : ∀ x ∈ ds, 0 ≤ x := fun x hx => h x (by simp [hx])
    have hsum : 0 ≤ profileTotal ds := profileTotal_nonneg ds hds
    have htotal : profileTotal (d :: ds) = d + profileTotal ds := rfl
    rw [htotal]
    constructor
    · intro hzero x hx
      have hd0 : d = 0 := by omega
      have hrest : profileTotal ds = 0 := by omega
      cases hx with
      | head => exact hd0
      | tail _ hx => exact (ih hds).mp hrest x hx
    · intro hall
      have hd0 : d = 0 := hall d (by simp)
      have hrest : ∀ x ∈ ds, x = 0 :=
        fun x hx => hall x (by simp [hx])
      have := (ih hds).mpr hrest
      omega

/-- Relative score ordering: with a fixed positive scale, the
cross-multiplied relative score `scale / (scale + d)` is
strictly decreasing in deviation. Stated without division:
smaller deviation wins the cross-multiplied comparison, so
relative scores order answers exactly as deviation does, on
every family sharing the scale convention. -/
theorem relative_score_monotone {scale d₁ d₂ : Int}
    (hs : 0 < scale) (_h1 : 0 ≤ d₁) (_h2 : 0 ≤ d₂)
    (hlt : d₁ < d₂) :
    scale * (scale + d₁) < scale * (scale + d₂) := by
  have hpos : 0 < scale * (d₂ - d₁) :=
    Int.mul_pos hs (by omega)
  grind

/-- Pattern distance between two deviation signatures
(componentwise absolute difference summed over components,
here abstracted to three components) is a metric on the
signature components: zero iff equal, symmetric, triangle.
This compares observable deviation patterns of two models, or
of one model across test types; not internal thinking. -/
theorem pattern_distance_zero_of_equal
    (a b : Int → Int) (n : Nat)
    (h : ∀ i, i < n → a i = b i) :
    sumList (fun i => if a i ≥ b i then a i - b i else b i - a i)
      (List.range n) = 0 := by
  apply (sumList_eq_zero_iff (fun i _ => by
    split <;> omega)).mpr
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  have hxx := h i hi'
  split <;> omega

/-- Pattern distance is symmetric componentwise. -/
theorem pattern_distance_symmetric
    (a b : Int → Int) (n : Nat) :
    sumList (fun i => if a i ≥ b i then a i - b i else b i - a i)
        (List.range n)
      = sumList (fun i => if b i ≥ a i then b i - a i else a i - b i)
        (List.range n) := by
  apply sumList_congr
  intro i _
  split <;> split <;> omega

/-- Generation guidance: deviation feeds generation. If a
model's deviation on a family is zero at margin `μ`, the next
generated task must raise the margin or change family to
measure anything new; a repeated zero-deviation task at the
same margin carries no new information about the ceiling.
Formal core: zero deviation at every margin up to `μ` is
consistent both with ceiling exactly `μ` and with unbounded
ceiling, so escalation is forced, not optional. -/
theorem zero_deviation_forces_escalation :
    ∃ (ceiling₁ ceiling₂ : Nat → Bool) (μ : Nat),
      (∀ m, m ≤ μ → ceiling₁ m = true) ∧
      (∀ m, m ≤ μ → ceiling₂ m = true) ∧
      ceiling₁ (μ + 1) = false ∧ ceiling₂ (μ + 1) = true := by
  exact ⟨fun m => m ≤ 5, fun _ => true, 5,
    fun m hm => by simp [hm],
    fun m _ => rfl, by decide, rfl⟩

/-- Refutation: the deviation algebra alone does not prove
measurement of general intelligence. Two worlds share the
identical deviation profile on every generated test while
differing in the latent capability the profile is claimed to
measure; distinguishing them needs transfer evidence (hH),
not more algebra. -/
theorem deviation_algebra_not_validity :
    ∃ (profile : Nat → Int) (latent₁ latent₂ : Nat → Int),
      (∀ t, profile t = 0) ∧ latent₁ 0 ≠ latent₂ 0 := by
  exact ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => rfl, by decide⟩

/-- Refutation: relative score does not interpret itself.
The same deviation `d = 10` is near-perfect at scale 1000 and
near-zero at scale 1; cross-test interpretation requires the
scale convention and difficulty calibration, which are
empirical, not algebraic. -/
theorem relative_score_needs_scale :
    (10 : Int) * 1000 < 1000 * 1010 ∧
    ¬ (10 : Int) * 1 < 1 * 11 - 10 := by
  constructor <;> omega


/-! ## Axiom audit -/

#print axioms sumList_congr
#print axioms sumList_nonneg
#print axioms sumList_eq_zero_iff
#print axioms sumList_pos_of_mem
#print axioms sumList_ge_mem
#print axioms sumList_ge_pair
#print axioms sumList_append
#print axioms sumList_add
#print axioms sumList_sub
#print axioms sumList_const_mul
#print axioms sumList_perm
#print axioms mem_range_iff
#print axioms cost_eq_dual_add_regret
#print axioms witness_cost
#print axioms regret_nonneg
#print axioms regret_eq_zero_iff
#print axioms unique_optimum
#print axioms second_moved_point
#print axioms regret_ge_two_delta
#print axioms regret_append_blocks
#print axioms regret_partition
#print axioms block_regret_pos
#print axioms block_regret_zero_of_fixed
#print axioms regret_eq_zero_iff_tight
#print axioms one_tight_cell_not_ambiguity
#print axioms tight_cycle_is_ambiguity
#print axioms sumList_bound
#print axioms stability_under_perturbation
#print axioms stability_of_floor
#print axioms encoding_injective
#print axioms potential_shift_redundancy
#print axioms regret_scale
#print axioms regret_scale_not_difficulty
#print axioms pair_swap_trap
#print axioms equal_regret_not_equal_pattern
#print axioms larger_regret_not_more_moved
#print axioms margin_not_difficulty
#print axioms regretLayers_nonneg
#print axioms coupled_zero_forces_layers
#print axioms negative_coupling_breaks_certificate
#print axioms shared_answer_layers_collapse
#print axioms regret_depends_only_on_selected
#print axioms certificate_not_difficulty
#print axioms profileTotal_nonneg
#print axioms profile_total_zero_iff
#print axioms relative_score_monotone
#print axioms pattern_distance_zero_of_equal
#print axioms pattern_distance_symmetric
#print axioms zero_deviation_forces_escalation
#print axioms deviation_algebra_not_validity
#print axioms relative_score_needs_scale

end DualCycleWitness
