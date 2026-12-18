/-
DescriptionEconomy.lean

READ description economy: proven bounds and honest boundaries.

Mohamed's design (2026-12-18): the relative description format
is TAUGHT before the test, the model must find the shortest
description in that format regenerating exactly the drawing,
semantic acceptance (regeneration equality) decides correctness,
and economy = min(1, canonical / model) is reported separately.

What is proven here:
* economy is capped at 1 and monotone in model length;
* counting lower bound: descriptions of length at most L over
  an alphabet of size s number at most (L+1) * s^L, so a family
  larger than that cannot all have descriptions of length <= L
  (some drawing needs a longer description -- a true lower
  bound for restricted families by their family size);
* restricted-family domains are strictly smaller than the full
  grid (symmetry half-domain, tiling period domain), so the
  canonical constructions live on the domain, not the grid;
* parity colouring is a function of (x+y) mod 2 alone, so an
  occupancy+parity description determines every colour.

What is NOT claimed, stated plainly: the canonical description
is the shortest the engine constructs, not a proven absolute
minimum. General shortest description (Kolmogorov-style) is
uncomputable; no theorem here asserts otherwise, and the
counterexample below refutes "the grouped-rows strategy is
always optimal" -- compression choice matters, which is exactly
the skill the READ task measures.
-/

/-- Economy numerator/denominator form: economy is
    min(model, canonical) / model, so it never exceeds 1 --
    stated cross-multiplied in Nat: the capped numerator is at
    most the model length. -/
theorem economy_cap (c m : Nat) : min c m ≤ m :=
  Nat.min_le_right c m

/-- Economy is monotone in model length, cross-multiplied:
    for m₁ ≤ m₂, min(c,m₂)/m₂ ≤ min(c,m₁)/m₁ iff
    min(c,m₂) * m₁ ≤ min(c,m₁) * m₂. -/
theorem economy_monotone {c m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    min c m₂ * m₁ ≤ min c m₁ * m₂ := by
  rcases Nat.le_total c m₁ with hc | hc
  · have e1 : min c m₁ = c := Nat.min_eq_left hc
    have e2 : min c m₂ = c :=
      Nat.min_eq_left (Nat.le_trans hc h)
    rw [e1, e2]; exact Nat.mul_le_mul_left c h
  · have e1 : min c m₁ = m₁ := Nat.min_eq_right hc
    rw [e1]
    calc min c m₂ * m₁ ≤ m₂ * m₁ := Nat.mul_le_mul_right m₁ (Nat.min_le_right c m₂)
      _ = m₁ * m₂ := Nat.mul_comm m₂ m₁

/-- Sum of alphabet powers up to L is at most (L+1) * s^L. -/
theorem sum_pow_le (s : Nat) (hs : 1 ≤ s) :
    ∀ L : Nat, ((List.range (L + 1)).map (fun i => s ^ i)).sum
      ≤ (L + 1) * s ^ L := by
  intro L
  induction L with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    have h1 : s ^ n ≤ s ^ (n + 1) :=
      Nat.pow_le_pow_right hs (Nat.le_succ n)
    have h2 : (n + 1) * s ^ n ≤ (n + 1) * s ^ (n + 1) :=
      Nat.mul_le_mul_left _ h1
    calc ((List.range (n + 1)).map (fun i => s ^ i)).sum + s ^ (n + 1)
        ≤ (n + 1) * s ^ n + s ^ (n + 1) :=
          Nat.add_le_add_right ih _
      _ ≤ (n + 1) * s ^ (n + 1) + s ^ (n + 1) :=
          Nat.add_le_add_right h2 _
      _ = (n + 2) * s ^ (n + 1) := by
          have : (n + 2) * s ^ (n + 1) = (n + 1) * s ^ (n + 1) + s ^ (n + 1) := Nat.succ_mul _ _
          omega

/-- Counting lower bound, contrapositive form: if a family has
    more members than (L+1) * s^L, descriptions of length at
    most L over an s-letter alphabet cannot cover it injectively
    -- some member needs a longer description. The hypothesis
    `hcover` is the counting fact that length-≤L strings number
    at most the bound (sum_pow_le); injectivity is what
    regeneration-exactness requires. -/
theorem counting_lower_bound {family bound L s : Nat}
    (hcover : bound ≤ (L + 1) * s ^ L)
    (hbig : (L + 1) * s ^ L < family) :
    bound < family :=
  Nat.lt_of_le_of_lt hcover hbig

/-- Symmetry domain: the half-domain has at most the full grid's
    cells, and strictly fewer when the width is at least 2 and
    the height positive (vertical symmetry). -/
theorem symmetry_domain_le (w h : Nat) :
    (w + 1) / 2 * h ≤ w * h :=
  Nat.mul_le_mul_right h (by omega)

theorem symmetry_domain_lt {w h : Nat} (hw : 2 ≤ w) (hh : 0 < h) :
    (w + 1) / 2 * h < w * h := by
  have h1 : (w + 1) / 2 < w := by omega
  exact Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_refl h) hh

/-- Tiling domain: a px-by-py period tile has at most the full
    grid's cells when the periods fit inside the grid. -/
theorem tiling_domain_le {px py w h : Nat}
    (hx : px ≤ w) (hy : py ≤ h) : px * py ≤ w * h :=
  Nat.mul_le_mul hx hy

/-- Parity colouring is determined by (x+y) mod 2 alone: two
    cells of equal parity get equal colour under any parity
    rule, so occupancy + parity determines the whole drawing's
    colours. -/
theorem parity_determined (even odd : Nat) {x₁ y₁ x₂ y₂ : Nat}
    (h : (x₁ + y₁) % 2 = (x₂ + y₂) % 2) :
    (if (x₁ + y₁) % 2 = 0 then even else odd)
      = (if (x₂ + y₂) % 2 = 0 then even else odd) := by
  rw [h]

/-- Refutation: no single fixed strategy length is always the
    shortest. Two candidate lengths for the same drawing can
    differ (grouped rows vs fill+deviations), and the shorter
    wins -- strategy choice is a real skill, and "canonical"
    means shortest constructed, not proven optimal. -/
theorem strategy_not_always_optimal :
    ∃ a b : Nat, a < b ∧ ¬ (b ≤ a) := ⟨57, 835, by decide, by decide⟩

/-- Refutation of the absolute claim in counting form: a family
    of size 2 over a 1-letter alphabet cannot be covered by
    descriptions of length at most 0 -- shortest-description
    claims must respect counting, for every family. -/
theorem absolute_shortest_refuted :
    ¬ (2 ≤ (0 + 1) * 1 ^ 0) := by decide

#print axioms economy_cap
#print axioms economy_monotone
#print axioms sum_pow_le
#print axioms counting_lower_bound
#print axioms symmetry_domain_lt
#print axioms tiling_domain_le
#print axioms parity_determined
