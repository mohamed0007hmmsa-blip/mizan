/-
  Tost.lean — TOST equivalence claim, finite algebraic core.
  Standalone Lean 4.36.0 (product toolchain rust/lean-toolchain),
  core only, no sorry.

  Literature: Schuirmann (1987) two one-sided tests; Lakens (2017)
  equivalence-testing primer. Applied here to Mizan twin/surface
  "no effect" claims.

  Model: scaled integers (e.g. units of 0.0001 of a proportion).
  `claim delta mean h` = the (1-2*alpha) CI [mean-h, mean+h] lies
  strictly inside (-delta, delta), delta the prespecified margin,
  h = z_{1-alpha} * SE >= 0 in use. This file proves what such a
  claim does and does not license. It does NOT prove the sampling
  statement P(claim | |mu| >= delta) <= alpha — that needs the
  distributional premise (normal/t pivot), which the simulation in
  tost.py checks under its declared normal model. Correspondence
  between this predicate and crates/engine-audit/src/tost.rs
  (integration patch, next7) is by differential test vs scipy,
  not extraction. Extended in next7 with the three-way verdict
  and the headline gate.
-/
namespace Tost

/-- TOST equivalence claim: CI strictly inside the margin. -/
def claim (delta mean h : Int) : Prop :=
  -delta < mean - h ∧ mean + h < delta

/-- Naive "no effect" claim: two-sided non-significance, |mean| <= H
    with H = z_{1-alpha/2} * SE, written without abs. -/
def naive (mean H : Int) : Prop :=
  -H ≤ mean ∧ mean ≤ H

/-! ## What a claim licenses -/

/-- A claim bounds the estimate inside the margin — nothing more. -/
theorem claim_bounds_mean (delta mean h : Int) (hh : 0 ≤ h)
    (hc : claim delta mean h) : -delta < mean ∧ mean < delta := by
  obtain ⟨h1, h2⟩ := hc; omega

/-- A claim forces the CI halfwidth below the margin: at low n
    (large SE) equivalence is unprovable, however small mean is. -/
theorem claim_halfwidth_lt (delta mean h : Int)
    (hc : claim delta mean h) : h < delta := by
  obtain ⟨h1, h2⟩ := hc; omega

/-- Contrapositive, the low-power impossibility: h >= delta kills
    every claim, including at mean = 0. The honest verdict there is
    "inconclusive", never "no effect". -/
theorem no_claim_of_halfwidth_ge (delta mean h : Int) (hge : delta ≤ h) :
    ¬ claim delta mean h := by
  intro hc; have := claim_halfwidth_lt delta mean h hc; omega

/-- Boundary: an estimate at or beyond the margin never claims,
    even with h = 0 (infinite precision). -/
theorem no_claim_at_boundary (delta mean h : Int) (hh : 0 ≤ h)
    (hm : delta ≤ mean) : ¬ claim delta mean h := by
  rintro ⟨-, h2⟩; omega

theorem no_claim_at_neg_boundary (delta mean h : Int) (hh : 0 ≤ h)
    (hm : mean ≤ -delta) : ¬ claim delta mean h := by
  rintro ⟨h1, -⟩; omega

/-- Symmetry: swapping the two surfaces negates mean, claim unchanged. -/
theorem claim_symm (delta mean h : Int) :
    claim delta mean h ↔ claim delta (-mean) h := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- Scaling: rescaling units (proportion -> percentage points)
    preserves claims, for positive scale. -/
theorem claim_scale (delta mean h k : Int) (hk : 0 < k)
    (hc : claim delta mean h) : claim (k * delta) (k * mean) (k * h) := by
  obtain ⟨h1, h2⟩ := hc
  constructor
  · have : k * (-delta) < k * (mean - h) :=
      Int.mul_lt_mul_of_pos_left h1 hk
    have e1 : k * (-delta) = -(k * delta) := Int.mul_neg k delta
    have e2 : k * (mean - h) = k * mean - k * h := Int.mul_sub k mean h
    omega
  · have : k * (mean + h) < k * delta :=
      Int.mul_lt_mul_of_pos_left h2 hk
    have e2 : k * (mean + h) = k * mean + k * h := Int.mul_add k mean h
    omega

/-! ## Margin monotonicity — why the margin must be prespecified -/

/-- Widening the margin can only create claims, never destroy them.
    Choosing delta after seeing the data therefore manufactures
    "equivalence" at will (quantified in tost.py P5). -/
theorem claim_mono_margin (d1 d2 mean h : Int) (hd : d1 ≤ d2)
    (hc : claim d1 mean h) : claim d2 mean h := by
  obtain ⟨h1, h2⟩ := hc; constructor <;> omega

/-- Shrinking the CI (more pairs, smaller SE) can only create claims. -/
theorem claim_mono_halfwidth (delta mean h1 h2 : Int) (hh : h2 ≤ h1)
    (hc : claim delta mean h1) : claim delta mean h2 := by
  obtain ⟨h1', h2'⟩ := hc; constructor <;> omega

/-! ## Relation to the naive rule -/

/-- Conditional: if the margin is inside the naive threshold
    (delta <= H), a TOST claim implies naive non-significance.
    The converse is false (refute_naive_not_claim below). -/
theorem claim_implies_naive (delta mean h H : Int) (hh : 0 ≤ h)
    (hdH : delta ≤ H) (hc : claim delta mean h) : naive mean H := by
  have hb := claim_bounds_mean delta mean h hh hc
  constructor <;> omega

/-! ## Refutations (mandatory): absolute readings are false -/

/-- REFUTED: "TOST claim => effect is exactly zero." A claim is
    compatible with mean arbitrarily close to the margin. -/
theorem refute_claim_not_exact_zero :
    ∃ delta mean h : Int, claim delta mean h ∧ mean ≠ 0 := by
  exact ⟨5, 4, 0, by constructor <;> omega, by omega⟩

/-- Stronger: for every margin delta >= 2 there is a claiming mean
    within 1 unit of the margin. The bound is delta, not 0. -/
theorem refute_claim_mean_near_margin (delta : Int) (hd : 2 ≤ delta) :
    ∃ mean h : Int, claim delta mean h ∧ delta - mean = 1 := by
  exact ⟨delta - 1, 0, by constructor <;> omega, by omega⟩

/-- REFUTED: "non-significant => equivalent." Large SE makes the
    naive rule claim "no effect" for a mean beyond the margin,
    exactly where TOST refuses. -/
theorem refute_naive_not_claim :
    ∃ delta mean h H : Int,
      naive mean H ∧ ¬ claim delta mean h ∧ delta < mean := by
  refine ⟨5, 9, 8, 10, by constructor <;> omega, ?_, by omega⟩
  rintro ⟨-, h2⟩; omega

/-- REFUTED: "no TOST claim => effect at least delta." Failure to
    claim is inconclusive: mean = 0 with a wide CI also fails. -/
theorem refute_no_claim_not_large_effect :
    ∃ delta mean h : Int, ¬ claim delta mean h ∧ mean = 0 := by
  refine ⟨5, 0, 5, ?_, rfl⟩
  rintro ⟨-, h2⟩; omega

/-- REFUTED: "claim at some margin => claim at the prespecified
    smaller margin." Margin shopping, as a counterexample. -/
theorem refute_wide_claim_not_narrow :
    ∃ d1 d2 mean h : Int,
      d1 < d2 ∧ claim d2 mean h ∧ ¬ claim d1 mean h := by
  refine ⟨5, 15, 10, 1, by omega, by constructor <;> omega, ?_⟩
  rintro ⟨-, h2⟩; omega

/-- REFUTED: "mean = 0 observed => equivalence established."
    At h >= delta even a perfect zero estimate cannot claim. -/
theorem refute_zero_mean_not_claim :
    ∃ delta h : Int, 0 < delta ∧ ¬ claim delta 0 h := by
  refine ⟨5, 5, by omega, ?_⟩
  rintro ⟨-, h2⟩; omega

/-! ## Three-way verdict (next7 integration patch)

    Mirrors `verdict_of` in tost.rs over interval endpoints
    `lo <= hi` and margin `delta > 0`, scaled integers. -/

/-- Equivalent: interval strictly inside the margin. Same
    content as `claim` with lo = mean-h, hi = mean+h. -/
def equiv (delta lo hi : Int) : Prop := -delta < lo ∧ hi < delta

/-- Different: interval entirely at or beyond one margin. -/
def different (delta lo hi : Int) : Prop := delta ≤ lo ∨ hi ≤ -delta

/-- Inconclusive: neither of the above. Defined negatively
    so exhaustiveness is by construction; the content is
    that it is inhabited at mean 0 (refutation below) and
    disjoint from both others. -/
def inconclusive (delta lo hi : Int) : Prop :=
  ¬ equiv delta lo hi ∧ ¬ different delta lo hi

theorem equiv_not_different (delta lo hi : Int) (hlo : lo ≤ hi)
    (he : equiv delta lo hi) : ¬ different delta lo hi := by
  obtain ⟨h1, h2⟩ := he
  rintro (h | h) <;> omega

theorem equiv_not_inconclusive (delta lo hi : Int)
    (he : equiv delta lo hi) : ¬ inconclusive delta lo hi := by
  rintro ⟨h, -⟩; exact h he

theorem different_not_inconclusive (delta lo hi : Int)
    (hd : different delta lo hi) : ¬ inconclusive delta lo hi := by
  rintro ⟨-, h⟩; exact h hd

/-- Exhaustive: every interval gets exactly one verdict
    (with the three disjointness theorems above). -/
theorem verdict_exhaustive (delta lo hi : Int) :
    equiv delta lo hi ∨ different delta lo hi ∨
      inconclusive delta lo hi := by
  by_cases he : equiv delta lo hi
  · exact Or.inl he
  · by_cases hd : different delta lo hi
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr ⟨he, hd⟩)

/-- Different bounds the whole interval beyond the margin:
    the effect is at least delta in magnitude, with sign. -/
theorem different_bounds (delta lo hi : Int) (hlo : lo ≤ hi)
    (hd : different delta lo hi) :
    (delta ≤ lo ∧ delta ≤ hi) ∨ (hi ≤ -delta ∧ lo ≤ -delta) := by
  rcases hd with h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨h, by omega⟩

/-- Boundary discipline: touching a margin from inside is
    NOT equivalence (strict), touching from outside IS
    different. Mirrors the float comparisons in verdict_of. -/
theorem touching_inside_not_equiv (delta hi : Int) :
    ¬ equiv delta (-delta) hi := by
  rintro ⟨h, -⟩; omega

theorem touching_outside_different (delta hi : Int) :
    different delta delta hi := Or.inl (Int.le_refl delta)

/-- Margin monotonicity for the verdict: widening delta
    can turn different/inconclusive into equiv, never the
    reverse — prespecification is load-bearing. -/
theorem equiv_mono_margin (d1 d2 lo hi : Int) (hd : d1 ≤ d2)
    (he : equiv d1 lo hi) : equiv d2 lo hi := by
  obtain ⟨h1, h2⟩ := he; constructor <;> omega

theorem different_anti_mono_margin (d1 d2 lo hi : Int) (hd : d1 ≤ d2)
    (hdiff : different d2 lo hi) : different d1 lo hi := by
  rcases hdiff with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-! ## Headline gate (mirrors `headline_eligible`) -/

/-- Verdicts as data, mirroring the Rust enum order. -/
inductive Verdict | equivalent | different | inconclusive
deriving DecidableEq

/-- Gate: discharged premise AND equivalent verdict.
    `discharged = false` is every reporting call. -/
def headlineEligible (discharged : Bool) (v : Verdict) : Bool :=
  discharged && decide (v = Verdict.equivalent)

/-- Gate closed under an undischarged premise, every verdict. -/
theorem headline_gate_closed (v : Verdict) :
    headlineEligible false v = false := by
  cases v <;> rfl

/-- Different and inconclusive never gate a no-effect
    claim, even with a discharged premise. -/
theorem headline_only_equivalent (discharged : Bool) (v : Verdict)
    (h : headlineEligible discharged v = true) :
    discharged = true ∧ v = Verdict.equivalent := by
  unfold headlineEligible at h
  cases discharged <;> cases v <;> simp_all

/-! ## Refutations for the verdict/gate layer -/

/-- REFUTED: "inconclusive => effect is large (or nonzero)."
    A zero-centred wide interval is inconclusive. -/
theorem refute_inconclusive_not_large :
    ∃ delta lo hi : Int, 0 < delta ∧ inconclusive delta lo hi ∧
      lo < 0 ∧ 0 < hi := by
  refine ⟨5, -8, 8, by omega, ⟨?_, ?_⟩, by omega, by omega⟩
  · rintro ⟨h, -⟩; omega
  · rintro (h | h) <;> omega

/-- REFUTED: "equivalent => interval excludes zero" and its
    converse direction as a verdict rule: equivalence is
    compatible both with excluding and with containing 0,
    which is why `excludes_zero` is a separate field. -/
theorem refute_equiv_zero_undetermined :
    (∃ delta lo hi : Int, equiv delta lo hi ∧ 0 < lo) ∧
    (∃ delta lo hi : Int, equiv delta lo hi ∧ lo < 0 ∧ 0 < hi) := by
  constructor
  · exact ⟨5, 1, 4, by constructor <;> omega, by omega⟩
  · exact ⟨5, -4, 4, by constructor <;> omega, by omega, by omega⟩

/-- REFUTED: "a claim at the reported delta licenses the
    same claim at any smaller delta a reader prefers." -/
theorem refute_equiv_not_smaller_margin :
    ∃ d1 d2 lo hi : Int, d1 < d2 ∧ equiv d2 lo hi ∧
      ¬ equiv d1 lo hi := by
  refine ⟨5, 15, 9, 11, by omega, by constructor <;> omega, ?_⟩
  rintro ⟨-, h⟩; omega

end Tost

#print axioms Tost.claim_bounds_mean
#print axioms Tost.no_claim_of_halfwidth_ge
#print axioms Tost.claim_mono_margin
#print axioms Tost.refute_claim_not_exact_zero
#print axioms Tost.refute_naive_not_claim
#print axioms Tost.refute_no_claim_not_large_effect
#print axioms Tost.equiv_not_different
#print axioms Tost.verdict_exhaustive
#print axioms Tost.different_bounds
#print axioms Tost.touching_inside_not_equiv
#print axioms Tost.equiv_mono_margin
#print axioms Tost.different_anti_mono_margin
#print axioms Tost.headline_gate_closed
#print axioms Tost.headline_only_equivalent
#print axioms Tost.refute_inconclusive_not_large
#print axioms Tost.refute_equiv_zero_undetermined
#print axioms Tost.refute_equiv_not_smaller_margin
