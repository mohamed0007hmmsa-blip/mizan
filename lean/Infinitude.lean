/-
  Infinitude.lean — compositional semantic generator
  (Mohamed refinement, 2026-12-18).  Engine:
  engine/compositional.py.

  Mohamed: semantic tasks must not be letters alone -- words and
  full texts intertwined/connected, verified together as ONE
  composition; sometimes single letter, sometimes word/text/
  multi-part per the engine's random request; diversity
  huge/infinite because seeds are infinite; possibilities proven
  infinite.

  What is proven here, exactly:
  §1 An injective family Nat -> CTask (the number/grid-size n
     task: width n+1, ideal = n+1 filled cells).  Distinct n give
     distinct tasks AND distinct ideals.  Hence the task space is
     infinite: no finite list contains every family task.
  §2 Counting bound: for every B there are at least 2^B distinct
     tasks of width exactly B (all binary ideals of length B),
     and 2^B is unbounded in B.  Also B+1 distinct family tasks
     with width <= B+1.  So f(B) = 2^B lower-bounds the number of
     tasks with parameters bounded by B, and f is unbounded.
  §3 Joint verification: the joint verdict over a composition's
     parts is true iff every part is correct; one wrong part
     makes the joint verdict false.  (Per-part diagnostics in
     Python never replace the joint headline.)
  §4 REFUTED, exact scope: "distinct seeds always give distinct
     tasks" is FALSE in general and in fixed-parameter corners.
     Witness: a seed map depending only on seed % 2 sends seeds
     0 and 2 to the same task; and abstractly, ANY seed map whose
     range lies in a finite list (a fixed-parameter corner of
     the Python generator, e.g. n_parts=1, kinds=["letter"])
     sends two distinct seeds to the same task (pigeonhole).
     Distinctness in the full random space is empirical
     (measure_distinctness in Python: 200/200 distinct ideals
     and prompts at time of writing), not a theorem about all
     seed pairs.

  NOT proven here: Python<->Lean correspondence (that the Python
  generator realises this abstract family -- it does by
  construction: number/grid-size/custom-spec parameters are
  unbounded), glyph recognisability, and anything about general
  intelligence (hH remains empirical).

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms.  Every theorem:
  #print axioms.
-/

namespace Inf

/-! ## §0. Abstract compositional task and list lemmas. -/

/-- Abstract task: grid size + flattened ideal cells.  Two tasks
    with different widths or different ideals are different
    tasks. -/
structure CTask where
  width : Nat
  height : Nat
  cells : List Bool
deriving DecidableEq, Repr

/-- Counting lemma: a duplicate-free list contained in another
    list is no longer than it. -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (succ seen : List α) (hnd : succ.Nodup)
    (hsub : ∀ t ∈ succ, t ∈ seen) :
    succ.length ≤ seen.length := by
  induction succ generalizing seen with
  | nil => simp
  | cons t ts ih =>
    have ht : t ∈ seen := hsub t (by simp)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
    have hnd' : ts.Nodup := (List.nodup_cons.mp hnd).2
    have hsub' : ∀ u ∈ ts, u ∈ l₁ ++ l₂ := by
      intro u hu
      have hu' := hsub u (List.mem_cons_of_mem t hu)
      simp only [List.mem_append, List.mem_cons] at hu' ⊢
      rcases hu' with h | rfl | h
      · exact Or.inl h
      · exact absurd hu (List.nodup_cons.mp hnd).1
      · exact Or.inr h
    have := ih (l₁ ++ l₂) hnd' hsub'
    simp only [List.length_cons, List.length_append] at this ⊢
    omega
#print axioms nodup_subset_length_le

/-- Mapping an injective function preserves duplicate-freedom. -/
theorem nodup_map_of_injective {α β : Type} (f : α → β)
    (hf : Function.Injective f) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: l, hnd => by
      have hnd' := (List.nodup_cons.mp hnd)
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        exact hnd'.1 (hf hfb.symm ▸ hb)
      · exact nodup_map_of_injective f hf l hnd'.2
#print axioms nodup_map_of_injective

/-- Appending duplicate-free disjoint lists stays
    duplicate-free. -/
theorem nodup_append_of_disjoint {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup
  | [], ys, _, hy, _ => by simpa using hy
  | x :: xs, ys, hx, hy, hdisj => by
      have hx' := (List.nodup_cons.mp hx)
      simp only [List.cons_append, List.nodup_cons,
        List.mem_append]
      refine ⟨?_, nodup_append_of_disjoint xs ys hx'.2 hy
        (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
      rintro (h | h)
      · exact hx'.1 h
      · exact hdisj x (by simp) h
#print axioms nodup_append_of_disjoint

/-! ## §1. Injective family Nat -> Task: the space is infinite.

  `family n` is the task whose grid is (n+1) x 1 with every cell
  filled -- in the engine, the number n drawn / grid size n /
  n-part corner.  Width alone recovers n. -/

def family (n : Nat) : CTask :=
  ⟨n + 1, 1, List.replicate (n + 1) true⟩

/-- PROVEN: the family is injective -- distinct parameters give
    distinct tasks. -/
theorem family_injective : Function.Injective family := by
  intro a b h
  have hw : a + 1 = b + 1 := congrArg CTask.width h
  omega
#print axioms family_injective

/-- PROVEN: distinct parameters give distinct ideals (the cell
    lists have different lengths). -/
theorem family_distinct_ideals {a b : Nat} (h : a ≠ b) :
    (family a).cells ≠ (family b).cells := by
  intro heq
  have hlen := congrArg List.length heq
  simp [family] at hlen
  exact h (by omega)
#print axioms family_distinct_ideals

/-- PROVEN: the task space is infinite -- no finite list of tasks
    contains the whole family; some family task lies outside any
    given finite list. -/
theorem task_space_infinite (tasks : List CTask) :
    ∃ n : Nat, family n ∉ tasks := by
  by_cases h : ∃ n : Nat, family n ∉ tasks
  · exact h
  · exfalso
    have hsub : ∀ t ∈ (List.range (tasks.length + 1)).map family,
        t ∈ tasks := by
      intro t ht
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp ht
      by_cases hn : family n ∈ tasks
      · exact hn
      · exact absurd ⟨n, hn⟩ h
    have hnd : ((List.range (tasks.length + 1)).map family).Nodup :=
      nodup_map_of_injective family family_injective _
        List.nodup_range
    have hle := nodup_subset_length_le _ tasks hnd hsub
    simp only [List.length_map, List.length_range] at hle
    omega
#print axioms task_space_infinite

/-! ## §2. Counting bound: at least 2^B distinct tasks of width
    exactly B; f(B) = 2^B is unbounded. -/

/-- All binary strings of length B. -/
def allBool : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBool n).map (fun bs => false :: bs)
             ++ (allBool n).map (fun bs => true :: bs)

theorem allBool_length : ∀ n : Nat, (allBool n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allBool, List.length_append, List.length_map,
        allBool_length n]
      rw [Nat.pow_succ]
      omega
#print axioms allBool_length

theorem allBool_nodup : ∀ n : Nat, (allBool n).Nodup
  | 0 => by simp [allBool]
  | n + 1 => by
      apply nodup_append_of_disjoint
      · exact nodup_map_of_injective _
          (fun a b h => by simpa using h) _ (allBool_nodup n)
      · exact nodup_map_of_injective _
          (fun a b h => by simpa using h) _ (allBool_nodup n)
      · intro x hx hx'
        obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨cs, _, hcs⟩ := List.mem_map.mp hx'
        simp at hcs
#print axioms allBool_nodup

theorem allBool_mem_length : ∀ (n : Nat) (bs : List Bool),
    bs ∈ allBool n → bs.length = n
  | 0, bs, h => by
      simp [allBool] at h
      rw [h]; rfl
  | n + 1, bs, h => by
      simp only [allBool, List.mem_append, List.mem_map] at h
      rcases h with ⟨cs, hcs, rfl⟩ | ⟨cs, hcs, rfl⟩ <;>
        simp [allBool_mem_length n cs hcs]
#print axioms allBool_mem_length

/-- The task whose ideal is a given binary string. -/
def taskOfBool (bs : List Bool) : CTask := ⟨bs.length, 1, bs⟩

theorem taskOfBool_injective : Function.Injective taskOfBool := by
  intro a b h
  exact congrArg CTask.cells h
#print axioms taskOfBool_injective

/-- PROVEN counting bound: at least f(B) = 2^B distinct tasks
    with width exactly B (parameters bounded by B). -/
theorem counting_bound (B : Nat) :
    ∃ tasks : List CTask, tasks.Nodup ∧ tasks.length = 2 ^ B
      ∧ ∀ t ∈ tasks, t.width = B ∧ t.height = 1 := by
  refine ⟨(allBool B).map taskOfBool,
    nodup_map_of_injective _ taskOfBool_injective _
      (allBool_nodup B), ?_, ?_⟩
  · simp [allBool_length]
  · intro t ht
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp ht
    exact ⟨allBool_mem_length B bs hbs, rfl⟩
#print axioms counting_bound

/-- PROVEN: f(B) = 2^B is unbounded -- for any M some bound B
    admits more than M distinct tasks. -/
theorem counting_bound_unbounded (M : Nat) :
    ∃ B : Nat, M < 2 ^ B :=
  ⟨M, Nat.lt_two_pow_self⟩
#print axioms counting_bound_unbounded

/-- PROVEN: B+1 distinct family tasks with width <= B+1 (the
    linear shadow of the exponential bound). -/
theorem family_counting_bound (B : Nat) :
    ∃ tasks : List CTask, tasks.Nodup ∧ tasks.length = B + 1
      ∧ ∀ t ∈ tasks, t.width ≤ B + 1 := by
  refine ⟨(List.range (B + 1)).map family,
    nodup_map_of_injective _ family_injective _
      List.nodup_range, by simp, ?_⟩
  intro t ht
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht
  simp [family] at hn ⊢
  omega
#print axioms family_counting_bound

/-! ## §3. Joint verification: one composition, one verdict. -/

/-- Joint verdict over a composition's parts. -/
def jointVerdict (parts : List Bool) : Bool :=
  parts.all (fun b => b)

/-- PROVEN: joint verdict true iff EVERY part is correct. -/
theorem joint_verdict_iff_all (parts : List Bool) :
    jointVerdict parts = true ↔ ∀ b ∈ parts, b = true := by
  induction parts with
  | nil => simp [jointVerdict]
  | cons b bs ih =>
      simp only [jointVerdict, List.all_cons] at ih ⊢
      constructor
      · intro h
        have hb : b = true := by
          cases hb : b with
          | true => rfl
          | false => simp [hb] at h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact (ih.mp (by simpa [hb] using h)) x hx
      · intro h
        have hb : b = true := h b (by simp)
        have hbs : ∀ x ∈ bs, x = true :=
          fun x hx => h x (List.mem_cons_of_mem b hx)
        simp [hb, ih.mpr hbs]
#print axioms joint_verdict_iff_all

/-- PROVEN: one wrong part makes the JOINT verdict false,
    however perfect the other parts are.  Per-part diagnostics
    localise the failure; they never replace this verdict. -/
theorem one_wrong_part_joint_false (parts : List Bool)
    (h : false ∈ parts) : jointVerdict parts = false := by
  cases hj : jointVerdict parts with
  | false => rfl
  | true =>
      have hall := (joint_verdict_iff_all parts).mp hj
      have := hall false h
      simp at this
#print axioms one_wrong_part_joint_false

/-! ## §4. REFUTED: distinct seeds need not give distinct tasks.

  Exact scope: injectivity holds for the constructed family
  (§1, parameter = n itself).  It does NOT hold for arbitrary
  seed maps, nor for the Python generator in fixed-parameter
  corners where only finitely many outcomes exist. -/

/-- A corner seed map: only the seed's parity matters (the
    abstract shape of a fixed-parameter corner). -/
def cornerSeedMap (seed : Nat) : CTask := family (seed % 2)

/-- REFUTATION witness: distinct seeds 0 and 2, same task. -/
theorem distinct_seeds_same_task :
    ∃ a b : Nat, a ≠ b ∧ cornerSeedMap a = cornerSeedMap b :=
  ⟨0, 2, by decide, rfl⟩
#print axioms distinct_seeds_same_task

/-- REFUTATION, general: any seed map with finite range (every
    fixed-parameter corner of the generator) sends two distinct
    seeds to the same task -- pigeonhole.  So "distinct seeds
    => distinct tasks" is unprovable for the generator as a
    whole; it is proven only for the §1 family, and measured
    empirically in the full random space. -/
theorem finite_range_seed_map_collides (seedMap : Nat → CTask)
    (tasks : List CTask)
    (hrange : ∀ seed : Nat, seedMap seed ∈ tasks) :
    ∃ a b : Nat, a ≠ b ∧ seedMap a = seedMap b := by
  by_cases h : ∃ a b : Nat, a ≠ b ∧ seedMap a = seedMap b
  · exact h
  · exfalso
    have hinj : Function.Injective seedMap := by
      intro a b hab
      by_cases hne : a = b
      · exact hne
      · exact absurd ⟨a, b, hne, hab⟩ h
    have hnd : ((List.range (tasks.length + 1)).map seedMap).Nodup :=
      nodup_map_of_injective seedMap hinj _ List.nodup_range
    have hsub : ∀ t ∈ (List.range (tasks.length + 1)).map seedMap,
        t ∈ tasks := by
      intro t ht
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp ht
      exact hrange n
    have hle := nodup_subset_length_le _ tasks hnd hsub
    simp only [List.length_map, List.length_range] at hle
    omega
#print axioms finite_range_seed_map_collides

end Inf
