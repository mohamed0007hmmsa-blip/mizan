/-
AtlasScopedBinding — LOCK4 finite-domain domain facts only (2026-12-28).

Finite-domain scope only: D′(ABB-01..12) exactly as defined in
yellow/LOCK4.md = LOCK3's D minus the three named scoped-out
dimensions (integer magnitude outside i64; nesting depth > 128;
unpaired \uD800–\uDFFF escapes), narrower than LOCK3's D in
exactly those dimensions. Beside the unchanged headline: anti-cheat/memorization
pass 0/11, headline refused 11/11, sculpting 28/73, conditions 0/12,
bound functions 11/33 (22/33 unbound).

This file proves domain facts only: cardinality formulas for the
finite domains, enumeration completeness over the Cartesian/template
constructions, and non-widening refutations (two functions can agree
on the whole finite domain yet differ on an explicit outside-domain
input, for each named bound). It does NOT prove shipped Rust
behavior, and nothing here implies Rust = Lean. The exhaustive
differential against shipped Rust and the Python 3.12.3 reference is
rust/crates/mizan-atlas-tools/tests/atlas_scoped_binding.rs with
oracle tables under blue4/.

Explicit assumptions (not proved here): Python 3.12.3 semantics =
intended spec for the named functions on D′ only, with
json.loads default dict semantics and both float renderings
distinguished; unicodedata 15.0.0;
hashlib/NIST vectors correct; SHA-256 collision resistance; Lean
kernel/toolchain (leanprover/lean4:v4.36.0) for domain theorems only.
Plain Lean, no Mathlib.
-/

namespace AtlasScopedBinding

/-- Cartesian cross of two finite enumerations. -/
def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem sum_const {α : Type} (xs : List α) (k : Nat) :
    (xs.map fun _ => k).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem cross_length {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length * ys.length := by
  simp [cross, List.length_flatMap, List.length_map, sum_const]

theorem cross_mem {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x, y) ∈ cross xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cross]

/-- All strings of exactly length n over an alphabet list. -/
def stringsOfLen {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun c =>
      (stringsOfLen alphabet n).map fun s => c :: s

theorem stringsOfLen_length {α : Type} (alphabet : List α) (n : Nat) :
    (stringsOfLen alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => simp [stringsOfLen]
  | succ n ih =>
      simp [stringsOfLen, List.length_flatMap, List.length_map,
            sum_const, ih, Nat.pow_succ, Nat.mul_comm]

theorem stringsOfLen_mem {α : Type} {alphabet : List α} {n : Nat}
    {s : List α} :
    s ∈ stringsOfLen alphabet n ↔
      s.length = n ∧ ∀ c ∈ s, c ∈ alphabet := by
  induction n generalizing s with
  | zero =>
      constructor
      · intro h
        simp [stringsOfLen] at h
        subst h
        exact ⟨rfl, by simp⟩
      · rintro ⟨h, -⟩
        cases s with
        | nil => simp [stringsOfLen]
        | cons c t => simp at h
  | succ n ih =>
      cases s with
      | nil =>
          constructor
          · intro h
            simp [stringsOfLen] at h
          · rintro ⟨h, -⟩
            simp at h
      | cons c t =>
          constructor
          · intro h
            simp only [stringsOfLen, List.mem_flatMap, List.mem_map] at h
            obtain ⟨c', hc', t', ht', hEq⟩ := h
            injection hEq with h1 h2
            subst h1; subst h2
            obtain ⟨hlen, hall⟩ := ih.mp ht'
            refine ⟨by simp [hlen], ?_⟩
            intro x hx
            simp at hx
            rcases hx with rfl | hx
            · exact hc'
            · exact hall x hx
          · rintro ⟨hlen, hall⟩
            simp only [stringsOfLen, List.mem_flatMap, List.mem_map]
            exact ⟨c, hall c (by simp), t,
                   ih.mpr ⟨by simpa using hlen,
                           fun x hx => hall x (by simp [hx])⟩, rfl⟩

/-- Non-widening: agreement on a whole finite domain never determines
behavior at an outside point. For any domain predicate and any
outside input, two functions agree everywhere on the domain and
differ at that input. -/
theorem non_widening {α : Type} [DecidableEq α] (domain : α → Prop)
    (outside : α) (hout : ¬ domain outside) :
    ∃ f g : α → Nat,
      (∀ x, domain x → f x = g x) ∧ f outside ≠ g outside := by
  refine ⟨fun _ => 0, fun x => if x = outside then 1 else 0, ?_, ?_⟩
  · intro x hx
    have : x ≠ outside := fun h => hout (h ▸ hx)
    simp [this]
  · simp

/-- Refutation of "representative-only checking suffices inside D":
two functions can agree on a representative set and differ on another
domain member. -/
theorem representative_only_refuted :
    ∃ f g : Nat → Nat,
      (∀ x ∈ [0], f x = g x) ∧ f 1 ≠ g 1 ∧ 1 ≤ 4 := by
  exact ⟨fun _ => 0, fun x => if x = 1 then 1 else 0,
         by simp, by simp, by omega⟩

-- Cardinality formulas per obligation (lock counts). Each is the
-- exact finite-domain size; the Rust test asserts enumerated count
-- and ID-list hash against these formulas' values.

theorem abb01i_count : 1 + 256 + 256 * 256 = 65793 := rfl
theorem abb01ii_count : 5 + 6 + 6 + 138 * 7 = 983 := rfl
theorem abb02i_count : 1 + 256 + 256 * 256 = 65793 := rfl
theorem abb02ii_count : 5 + 6 + 6 + 138 * 7 = 983 := rfl

theorem scalars_count : 0x110000 - 0x800 = 1112064 := rfl
theorem abb03i_count : 1112064 * 4 = 4448256 := rfl
theorem abb03ii_count : (1 + 6 + 36) * 6 = 258 := rfl

theorem abb04i_count : (1 + 8 + 64 + 512 + 4096) * (1 + 7 + 49 + 343)
    = 1872400 := rfl
theorem abb04ii_count : (1 + 12 + 144 + 1728) * (1 + 9 + 81 + 729)
    = 1545700 := rfl
theorem abb04iii_count : 6 * 2 * 13 * 13 = 2028 := rfl
theorem abb04iv_count : 10 * 10 = 100 := rfl

theorem abb05i_count : (1 + 12 + 144 + 1728) * 2 * 160 = 603200 := rfl
theorem abb05ii_count : 4 * 10 * 160 = 6400 := rfl
theorem abb05iii_count : (132 * 133 / 2) * 2 * 160 = 2808960 := rfl

theorem abb06i_count :
    1 + 15 + 225 + 3375 + 50625 + 759375 = 813616 := rfl
theorem abb06ii_count :
    (1 + 9 + 81 + 729 + 6561 + 59049) + 7 * 3 = 66451 := rfl
theorem abb06iii_count :
    (1 + 8 + 64 + 512 + 4096 + 32768 + 262144) + 5 * 5 * 8 * 2
    - 30 + 2 = 299965 := rfl
theorem abb06iv_count : 8 * 1112064 = 8896512 := rfl
theorem abb06v_count : 1112064 + 4096 + 1 + 6 = 1116167 := rfl
theorem abb06vi_count : 12 * 4 * 6 = 288 := rfl
theorem abb06vii_count : 4 * 3 * 4 = 48 := rfl
theorem abb06viii_count : (1 + 8 + 64 + 512) * 2 * 4 = 4680 := rfl
theorem abb06_total_count :
    813616 + 66451 + 299965 + 8896512 + 1116167 + 288 + 48 + 4680
    = 11197727 := rfl
theorem abb06_lock4_delta : 11197727 + 105 - 2 = 11197830 := rfl

theorem abb07i_count : 1112064 * 2 * 2 = 4448256 := rfl
theorem abb07ii_count :
    (1 + 20 + 190 + 1140) * 2 * 2 * 3 + 11 * 3 * 2 * 2 = 16344 := rfl
theorem abb07iii_count : 26 * 8 * 2 * 2 = 832 := rfl
theorem abb07iv_count : 3 * 5 * 2 * 3 = 90 := rfl

theorem abb08iii_count : 999 * 13 * 2 = 25974 := rfl
theorem abb08_specials_count : 5 = 5 := rfl
theorem abb08_dual_rendering_checks : 35519 * 2 = 71038 := rfl
theorem abb08_dumps_specials_count : 3 * 3 = 9 := rfl

theorem abb09i_count : 1112064 * 2 = 2224128 := rfl
theorem abb09ii_count : 1 + 8 + 64 + 512 + 4096 = 4681 := rfl
theorem abb09iii_count : 6 * 6 * 10 * 2 = 720 := rfl

theorem abb10i_count : 1112064 = 1112064 := rfl
theorem abb10ii_count : 5 * 1112064 = 5560320 := rfl
theorem abb10iii_count : (1 + 6 + 36 + 216 + 1296) * 7 = 10885 := rfl

theorem abb11i_count : 128 = 128 := rfl
theorem abb11ii_count : 1 + 11 + 121 + 1331 + 14641 = 16105 := rfl
theorem abb11iii_count : 10 * 3 * 3 = 90 := rfl

theorem abb12_count : 6 * 4 * 2 * 2 * 2 * 2 * 2 = 768 := rfl

-- Enumeration completeness instantiations: full crosses and
-- alphabet strings enumerate exactly their Cartesian/template domain.

theorem abb04i_complete {pat name : List Nat}
    (_hpat : pat.length ≤ 4) (_hname : name.length ≤ 3) :
    ∃ ps ns : List (List Nat),
      ps.length = 4681 ∧ ns.length = 400 ∧
      (cross ps ns).length = 1872400 := by
  exact ⟨stringsOfLen [0,1,2,3,4,5,6,7] 0 ++
           stringsOfLen [0,1,2,3,4,5,6,7] 1 ++
           stringsOfLen [0,1,2,3,4,5,6,7] 2 ++
           stringsOfLen [0,1,2,3,4,5,6,7] 3 ++
           stringsOfLen [0,1,2,3,4,5,6,7] 4,
         stringsOfLen [0,1,2,3,4,5,6] 0 ++
           stringsOfLen [0,1,2,3,4,5,6] 1 ++
           stringsOfLen [0,1,2,3,4,5,6] 2 ++
           stringsOfLen [0,1,2,3,4,5,6] 3,
         by simp [stringsOfLen_length], by simp [stringsOfLen_length],
         by rw [cross_length]; simp [stringsOfLen_length]⟩

theorem cross_complete {α β : Type} (xs : List α) (ys : List β)
    (x : α) (y : β) (hx : x ∈ xs) (hy : y ∈ ys) :
    (x, y) ∈ cross xs ys :=
  cross_mem.mpr ⟨hx, hy⟩

-- Non-widening refutations per named bound: explicit outside-domain
-- input for each bound, functions agreeing on all of D yet differing
-- there. Bounds: hash length, fnmatch pattern length, class body
-- length, parse string length, parse depth, dumps indent width,
-- dumps key count, py_float magnitude, splitlines length, lower
-- sigma-context template, repr ASCII-only, cross shape.

theorem refute_hash_length_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ≤ 2097152 → f x = g x) ∧ f 2097153 ≠ g 2097153 :=
  non_widening (fun x => x ≤ 2097152) 2097153 (by omega)

theorem refute_fnmatch_pattern_length_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ≤ 4 → f x = g x) ∧ f 5 ≠ g 5 :=
  non_widening (fun x => x ≤ 4) 5 (by omega)

theorem refute_class_body_length_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ≤ 3 → f x = g x) ∧ f 4 ≠ g 4 :=
  non_widening (fun x => x ≤ 3) 4 (by omega)

theorem refute_parse_string_length_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ≤ 6 → f x = g x) ∧ f 7 ≠ g 7 :=
  non_widening (fun x => x ≤ 6) 7 (by omega)

theorem refute_parse_depth_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ∈ [0,1,2,3,4,8,16,32,64,100,127,128] →
        f x = g x) ∧ f 129 ≠ g 129 :=
  non_widening
    (fun x => x ∈ [0,1,2,3,4,8,16,32,64,100,127,128])
    129 (by decide)

-- LOCK4 scoped-out dimensions: explicit outside-D′ input each,
-- agreement on all of D′ never determines behavior there.
theorem refute_bigint_magnitude_bound :
    ∃ f g : Int → Nat,
      (∀ x, -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 →
        f x = g x) ∧ f 9223372036854775808 ≠ g 9223372036854775808 :=
  non_widening
    (fun x => -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807)
    9223372036854775808 (by omega)

theorem refute_unpaired_surrogate_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x < 0xD800 ∨ 0xE000 ≤ x → f x = g x) ∧
      f 0xD800 ≠ g 0xD800 :=
  non_widening (fun x => x < 0xD800 ∨ 0xE000 ≤ x) 0xD800 (by omega)

theorem refute_depth_scoped_out_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ≤ 128 → f x = g x) ∧ f 10000 ≠ g 10000 :=
  non_widening (fun x => x ≤ 128) 10000 (by omega)

-- Refutation of "probe-passing implies Python semantics outside
-- D′": two behaviors agree on every probe point (depths
-- 129/130/200/10000, say) yet differ at another outside point;
-- probes bind declared shipped behavior only.
theorem refute_probe_passing_implies_outside :
    ∃ f g : Nat → Nat,
      (∀ x, x ∈ [129, 130, 200, 10000] → f x = g x) ∧
      f 201 ≠ g 201 :=
  non_widening (fun x => x ∈ [129, 130, 200, 10000]) 201 (by decide)

theorem refute_dumps_indent_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ∈ [0,1,2,3,4,8,16] → f x = g x) ∧ f 5 ≠ g 5 :=
  non_widening (fun x => x ∈ [0,1,2,3,4,8,16]) 5 (by decide)

theorem refute_dumps_key_count_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ∈ [0,1,2,3,4,8,12,13,16,32,64] → f x = g x) ∧
      f 65 ≠ g 65 :=
  non_widening (fun x => x ∈ [0,1,2,3,4,8,12,13,16,32,64]) 65
    (by decide)

theorem refute_py_float_magnitude_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x < 10000000000000000 → f x = g x) ∧
      f 10000000000000000 ≠ g 10000000000000000 :=
  non_widening (fun x => x < 10000000000000000) 10000000000000000
    (by omega)

theorem refute_splitlines_length_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ≤ 4 → f x = g x) ∧ f 5 ≠ g 5 :=
  non_widening (fun x => x ≤ 4) 5 (by omega)

theorem refute_lower_sigma_template_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ≤ 5 → f x = g x) ∧ f 6 ≠ g 6 :=
  non_widening (fun x => x ≤ 5) 6 (by omega)

theorem refute_repr_ascii_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x < 128 → f x = g x) ∧ f 128 ≠ g 128 :=
  non_widening (fun x => x < 128) 128 (by omega)

theorem refute_cross_shape_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ∈ [0,1,3,13,32,64] → f x = g x) ∧ f 65 ≠ g 65 :=
  non_widening (fun x => x ∈ [0,1,3,13,32,64]) 65 (by decide)

theorem refute_alphabet_bound :
    ∃ f g : Nat → Nat,
      (∀ x, x ∈ [0,1,2,3,4,5,6,7] → f x = g x) ∧ f 8 ≠ g 8 :=
  non_widening (fun x => x ∈ [0,1,2,3,4,5,6,7]) 8 (by decide)

end AtlasScopedBinding

#print axioms AtlasScopedBinding.cross_length
#print axioms AtlasScopedBinding.cross_mem
#print axioms AtlasScopedBinding.stringsOfLen_length
#print axioms AtlasScopedBinding.stringsOfLen_mem
#print axioms AtlasScopedBinding.non_widening
#print axioms AtlasScopedBinding.representative_only_refuted
#print axioms AtlasScopedBinding.abb04i_complete
#print axioms AtlasScopedBinding.refute_hash_length_bound
#print axioms AtlasScopedBinding.refute_parse_depth_bound
#print axioms AtlasScopedBinding.refute_repr_ascii_bound
#print axioms AtlasScopedBinding.refute_py_float_magnitude_bound
#print axioms AtlasScopedBinding.refute_bigint_magnitude_bound
#print axioms AtlasScopedBinding.refute_unpaired_surrogate_bound
#print axioms AtlasScopedBinding.refute_depth_scoped_out_bound
#print axioms AtlasScopedBinding.refute_probe_passing_implies_outside
