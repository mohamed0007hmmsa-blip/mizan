/-
  AxesCardinality.lean — orthogonal parameter axes (Mohamed,
  2026-12-18).  Engine: engine/axes.py (script x alphabet x
  non-uniform scale x layout x meeting relations x content,
  chosen randomly per seed).

  What is proven here, exactly:
  §1 The axis-tuple space: for axis option-counts `bounds`, the
     constructed list `tuples bounds` contains exactly the
     bounded tuples (membership iff pointwise bounded), has no
     duplicates, and its length is the PRODUCT of the axis
     counts.  If every axis has >= 2 options and there are k
     axes, the count is >= 2^k.
  §2 Injective encoding into tasks: if the constructed family
     encodes axis tuples into tasks injectively (named premise;
     in Python distinct scale gives distinct grid width and
     distinct content gives distinct ideals -- measured, and the
     width growth is by construction), then there are at least
     prodOptions bounds distinct tasks, hence >= 2^k when every
     axis has >= 2 options.
  §3 Infinitude from ONE unbounded axis: an injective family
     indexed by Nat (unbounded scale, or unbounded content
     length -- concrete instances below) yields arbitrarily many
     distinct tasks; no finite list contains them all.
  §4 REFUTED: finite axes with everything bounded do NOT give
     infinitude.  For fixed bounds the task count is at most the
     product (explicit bound/witness), however many options each
     axis has; k binary axes give exactly 2^k, finite for each
     fixed k.  Infinitude needs at least one unbounded axis
     (or unboundedly many axes).

  NOT proven here: Python<->Lean correspondence, that distinct
  parameter tuples always give distinct Python ideals (measured
  empirically: 200/200 distinct prompts and ideals over 200
  seeds; occasional collisions between different tuples are not
  excluded), and anything about general intelligence (hH
  remains empirical, see Identification.lean).

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms. Every theorem:
  #print axioms at the end.
-/

namespace Axes

/-! ## §1. The axis-tuple space and its product cardinality. -/

/-- Product of axis option counts. -/
def prodOptions : List Nat → Nat
  | [] => 1
  | b :: bs => b * prodOptions bs

/-- All axis tuples: one choice per axis, choice `a` on an axis
with `b` options satisfies `a < b`. -/
def tuples : List Nat → List (List Nat)
  | [] => [[]]
  | b :: bs => (List.range b).flatMap fun a => (tuples bs).map (a :: ·)

/-- Pointwise boundedness of a tuple by axis option counts. -/
def Bounded : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs => a < b ∧ Bounded as bs
  | _, _ => False

/-- PROVEN: `tuples bounds` contains exactly the bounded tuples. -/
theorem mem_tuples_iff {bounds t : List Nat} :
    t ∈ tuples bounds ↔ Bounded t bounds := by
  induction bounds generalizing t with
  | nil =>
      cases t with
      | nil => simp [tuples, Bounded]
      | cons a as => simp [tuples, Bounded]
  | cons b bs ih =>
      constructor
      · intro h
        obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp h
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact ⟨List.mem_range.mp ha, ih.mp ht'⟩
      · intro h
        cases t with
        | nil => exact absurd h (by simp [Bounded])
        | cons a as =>
            obtain ⟨hab, hb⟩ := h
            apply List.mem_flatMap.mpr
            exact ⟨a, List.mem_range.mpr hab,
              List.mem_map.mpr ⟨as, ih.mpr hb, rfl⟩⟩

theorem sum_const_range (b c : Nat) :
    ((List.range b).map fun _ => c).sum = b * c := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Nat.succ_mul, Nat.add_comm]

/-- PROVEN (product formula): the number of axis tuples is the
product of the axis option counts. -/
theorem tuples_length (bounds : List Nat) :
    (tuples bounds).length = prodOptions bounds := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
      simp only [tuples, List.length_flatMap, List.length_map]
      rw [sum_const_range, ih]
      rfl

/-- PROVEN: with >= 2 options on each of k axes, the tuple count
is >= 2^k -- exponential in the number of orthogonal axes. -/
theorem prodOptions_ge_pow_two {bounds : List Nat}
    (h : ∀ b ∈ bounds, 2 ≤ b) :
    2 ^ bounds.length ≤ prodOptions bounds := by
  induction bounds with
  | nil => simp [prodOptions]
  | cons b bs ih =>
      have hb : 2 ≤ b := h b (by simp)
      have hbs : ∀ x ∈ bs, 2 ≤ x :=
        fun x hx => h x (List.mem_cons_of_mem b hx)
      have hmul := Nat.mul_le_mul hb (ih hbs)
      simp only [List.length_cons, prodOptions]
      rw [Nat.pow_succ]
      calc 2 ^ bs.length * 2 = 2 * 2 ^ bs.length := Nat.mul_comm _ _
        _ ≤ b * prodOptions bs := hmul

/-! ### No-duplicate helpers (core Lean has no flatMap nodup). -/

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.nodup_cons]
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      constructor
      · intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        have hba : b = a :=
          hinj b (List.mem_cons_of_mem a hb) a (by simp) hfb
        exact ha (hba ▸ hb)
      · exact ih hl' (fun x hx y hy =>
          hinj x (List.mem_cons_of_mem a hx) y
            (List.mem_cons_of_mem a hy))

theorem nodup_append_disjoint {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l₁ ih =>
      obtain ⟨ha, h₁'⟩ := List.nodup_cons.mp h₁
      rw [List.cons_append, List.nodup_cons]
      constructor
      · intro hmem
        cases List.mem_append.mp hmem with
        | inl h => exact ha h
        | inr h => exact hd a (by simp) h
      · exact ih h₁' (fun x hx => hd x (List.mem_cons_of_mem a hx))

theorem nodup_flatMap_disjoint {α β : Type} {f : α → List β}
    {l : List α} (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hd : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp [List.flatMap]
  | cons a l ih =>
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons]
      apply nodup_append_disjoint (hf a (by simp))
      · exact ih hl'
          (fun x hx => hf x (List.mem_cons_of_mem a hx))
          (fun x hx y hy => hd x (List.mem_cons_of_mem a hx) y
            (List.mem_cons_of_mem a hy))
      · intro x hx hmem
        obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hmem
        have hab : a ≠ b := fun h => ha (h ▸ hb)
        exact hd a (by simp) b (List.mem_cons_of_mem a hb) hab x hx hxb

/-- PROVEN: axis tuples are pairwise distinct (no duplicates in
the constructed enumeration). -/
theorem tuples_nodup (bounds : List Nat) : (tuples bounds).Nodup := by
  induction bounds with
  | nil => simp [tuples]
  | cons b bs ih =>
      apply nodup_flatMap_disjoint List.nodup_range
      · intro a _
        exact nodup_map_inj ih (fun t _ t' _ h => by simpa using h)
      · intro a _ b' _ hab x hx hxb
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t', _, h⟩ := List.mem_map.mp hxb
        injection h with h₁ _
        exact hab h₁.symm

/-! ## §2. Injective encoding of axis tuples into tasks. -/

/-- PROVEN (counting lower bound): an injective encoding of axis
tuples into tasks yields at least `prodOptions bounds` distinct
tasks.  Injectivity on the tuple space is the named premise. -/
theorem task_count_ge_prod {Task : Type} {bounds : List Nat}
    (taskOf : List Nat → Task)
    (hinj : ∀ t ∈ tuples bounds, ∀ t' ∈ tuples bounds,
      taskOf t = taskOf t' → t = t') :
    ∃ tasks : List Task, tasks.Nodup
      ∧ tasks.length = prodOptions bounds
      ∧ ∀ t ∈ tasks, ∃ tuple ∈ tuples bounds, taskOf tuple = t := by
  refine ⟨(tuples bounds).map taskOf, nodup_map_inj (tuples_nodup bounds) hinj,
    ?_, ?_⟩
  · rw [List.length_map, tuples_length]
  · intro t ht
    obtain ⟨tuple, hmem, rfl⟩ := List.mem_map.mp ht
    exact ⟨tuple, hmem, rfl⟩

/-- PROVEN: with >= 2 options per axis, at least 2^k distinct
tasks (k = number of axes), under the same injectivity premise. -/
theorem task_count_ge_pow_two {Task : Type} {bounds : List Nat}
    (taskOf : List Nat → Task)
    (hinj : ∀ t ∈ tuples bounds, ∀ t' ∈ tuples bounds,
      taskOf t = taskOf t' → t = t')
    (h : ∀ b ∈ bounds, 2 ≤ b) :
    ∃ tasks : List Task, tasks.Nodup
      ∧ 2 ^ bounds.length ≤ tasks.length
      ∧ ∀ t ∈ tasks, ∃ tuple ∈ tuples bounds, taskOf tuple = t := by
  obtain ⟨tasks, hnodup, hlen, hmem⟩ := task_count_ge_prod taskOf hinj
  exact ⟨tasks, hnodup, hlen ▸ prodOptions_ge_pow_two h, hmem⟩

/-! ## §3. One unbounded axis gives infinitude. -/

/-- PROVEN: an injective Nat-indexed family (one unbounded axis:
scale, content length, ...) contains arbitrarily many distinct
tasks. -/
theorem unbounded_axis_arbitrarily_many {Task : Type}
    (taskOf : Nat → Task) (hinj : Function.Injective taskOf) :
    ∀ B : Nat, ∃ tasks : List Task, tasks.Nodup
      ∧ tasks.length = B + 1
      ∧ ∀ t ∈ tasks, ∃ n : Nat, taskOf n = t := by
  intro B
  refine ⟨(List.range (B + 1)).map taskOf, ?_, ?_, ?_⟩
  · exact nodup_map_inj List.nodup_range
      (fun a _ b _ h => hinj h)
  · rw [List.length_map, List.length_range]
  · intro t ht
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp ht
    exact ⟨n, rfl⟩

/-- PROVEN: no finite list contains an unbounded injective
family -- the family is infinite. -/
theorem unbounded_axis_not_finite {Task : Type}
    (taskOf : Nat → Task) (hinj : Function.Injective taskOf)
    (L : List Task) (hall : ∀ n : Nat, taskOf n ∈ L) : False := by
  obtain ⟨tasks, hnodup, hlen, hmem⟩ :=
    unbounded_axis_arbitrarily_many taskOf hinj L.length
  have hsubset : tasks ⊆ L := by
    intro t ht
    obtain ⟨n, rfl⟩ := hmem t ht
    exact hall n
  have := hnodup.length_le_of_subset hsubset
  omega

/-- Concrete unbounded axis: scale.  A task drawn at scale `n`
has grid width growing with `n` (here modelled by the width
itself); distinct scales give distinct tasks. -/
def scaleTask (n : Nat) : Nat × Nat := (n + 1, 7)

theorem scaleTask_injective : Function.Injective scaleTask := by
  intro a b h
  have := congrArg Prod.fst h
  simp [scaleTask] at this
  omega

theorem scale_family_infinite (L : List (Nat × Nat))
    (hall : ∀ n : Nat, scaleTask n ∈ L) : False :=
  unbounded_axis_not_finite scaleTask scaleTask_injective L hall

/-- Concrete unbounded axis: content length.  Content of length
`n` (modelled by a list of length `n`) gives distinct tasks. -/
def contentTask (n : Nat) : List Nat := List.replicate n 0

theorem contentTask_injective : Function.Injective contentTask := by
  intro a b h
  have := congrArg List.length h
  simpa [contentTask] using this

theorem content_family_infinite (L : List (List Nat))
    (hall : ∀ n : Nat, contentTask n ∈ L) : False :=
  unbounded_axis_not_finite contentTask contentTask_injective L hall

/-! ## §4. REFUTED: bounded finite axes are finite. -/

/-- PROVEN (the bound/witness): for fixed axis bounds, ANY
duplicate-free collection of encoded tasks has length at most
the product of the axis counts.  Finite axes + bounded
everything = finite family, whatever the encoding. -/
theorem bounded_axes_finite {Task : Type} {bounds : List Nat}
    (taskOf : List Nat → Task) :
    ∃ bound : Nat, ∀ tasks : List Task, tasks.Nodup
      → (∀ t ∈ tasks, ∃ tuple ∈ tuples bounds, taskOf tuple = t)
      → tasks.length ≤ bound := by
  refine ⟨prodOptions bounds, ?_⟩
  intro tasks hnodup hsub
  have hsubset : tasks ⊆ (tuples bounds).map taskOf := by
    intro t ht
    obtain ⟨tuple, hmem, rfl⟩ := hsub t ht
    exact List.mem_map.mpr ⟨tuple, hmem, rfl⟩
  have := hnodup.length_le_of_subset hsubset
  rwa [List.length_map, tuples_length] at this

/-- REFUTED: "the axes each have >= 2 options, therefore the
family is infinite" -- false for any fixed finite bounds; the
arbitrarily-many conclusion fails.  Witness bound: the product. -/
theorem bounded_axes_not_arbitrarily_many {Task : Type}
    {bounds : List Nat} (taskOf : List Nat → Task) :
    ¬ ∀ B : Nat, ∃ tasks : List Task, tasks.Nodup
      ∧ tasks.length = B + 1
      ∧ ∀ t ∈ tasks, ∃ tuple ∈ tuples bounds,
          taskOf tuple = t := by
  intro h
  obtain ⟨bound, hbound⟩ := bounded_axes_finite taskOf
  obtain ⟨tasks, hnodup, hlen, hmem⟩ := h bound
  have := hbound tasks hnodup hmem
  omega

/-- Concrete witness: two axes with 2 and 3 options give
exactly 6 tuples -- finite, with the product as the count. -/
theorem witness_two_axes : (tuples [2, 3]).length = 6 := by
  rw [tuples_length]
  rfl

/-- PROVEN: k binary axes give exactly 2^k tuples -- exponential
growth in k, but finite for each fixed k.  Infinitude needs
unboundedly many axes or one unbounded axis (§3). -/
theorem prodOptions_replicate_two (k : Nat) :
    prodOptions (List.replicate k 2) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ]
      simp only [prodOptions]
      rw [ih, Nat.pow_succ]
      exact Nat.mul_comm _ _

theorem tuples_replicate_two_length (k : Nat) :
    (tuples (List.replicate k 2)).length = 2 ^ k := by
  rw [tuples_length, prodOptions_replicate_two]

end Axes

#print axioms Axes.mem_tuples_iff
#print axioms Axes.sum_const_range
#print axioms Axes.tuples_length
#print axioms Axes.prodOptions_ge_pow_two
#print axioms Axes.nodup_map_inj
#print axioms Axes.nodup_append_disjoint
#print axioms Axes.nodup_flatMap_disjoint
#print axioms Axes.tuples_nodup
#print axioms Axes.task_count_ge_prod
#print axioms Axes.task_count_ge_pow_two
#print axioms Axes.unbounded_axis_arbitrarily_many
#print axioms Axes.unbounded_axis_not_finite
#print axioms Axes.scaleTask_injective
#print axioms Axes.scale_family_infinite
#print axioms Axes.contentTask_injective
#print axioms Axes.content_family_infinite
#print axioms Axes.bounded_axes_finite
#print axioms Axes.bounded_axes_not_arbitrarily_many
#print axioms Axes.witness_two_axes
#print axioms Axes.prodOptions_replicate_two
#print axioms Axes.tuples_replicate_two_length
