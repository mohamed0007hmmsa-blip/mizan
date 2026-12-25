/-
Coverage intervals for strict-rate reporting — product integration
(2026-12-23, modern-math integrate round team1-coverage), adapted from the
isolated modern-math team1-coverage `Coverage.lean` (28 theorems there;
this file adds the clamped-interval rendering lemma the Rust reporter uses).
Rust correspondence: `crates/engine-cli/src/analysis.rs`
(`hoeffding_interval`, `empirical_bernstein_interval`, emitted as
`hoeffding95` / `empirical_bernstein95` beside `wilson95`). The Rust code
computes radii with f64 exp/log/sqrt; this file proves the coverage logic
around those radii. It does NOT prove compiled Rust equals this model.
Lean 4.36.0, CORE ONLY (no Mathlib). All arithmetic over Rat.

Honesty contract:
* UNCONDITIONAL: finite-distribution Markov, Chebyshev, complement/coverage,
  union bound, Bernoulli variance <= 1/4, Chernoff core given an MGF value,
  and the concrete refutation examples.
* CONDITIONAL (declared premises, NOT proved here): Hoeffding / Bernstein /
  Empirical-Bernstein exponential tail bounds. Core Lean has no exp/log
  analysis and no Mathlib is assumed, so the tail bound
  `P(bad) <= tailBound` (where tailBound is the Rat value of
  2*exp(-2*n*eps^2) resp. the Bernstein expression, supplied from outside)
  is an explicit hypothesis. What is proved is: premise + tailBound <= alpha
  ==> coverage >= 1 - alpha, plus radius/sample-size algebra.
  Independence itself is likewise a premise wherever it is used
  (variance-of-mean bound, MGF factorisation); it is never smuggled in.
-/

namespace CoverageIntervals

/-- Finite distribution: list of (weight, value). Weights >= 0 stated per theorem. -/
abbrev Dist := List (Rat × Rat)

def wsum : Dist → Rat
  | [] => 0
  | p :: d => p.1 + wsum d

def expect : Dist → Rat
  | [] => 0
  | p :: d => p.1 * p.2 + expect d

/-- Probability (total weight) of values satisfying a decidable predicate. -/
def probWhere (q : Rat → Prop) [DecidablePred q] : Dist → Rat
  | [] => 0
  | p :: d => (if q p.2 then p.1 else 0) + probWhere q d

def absRat (x : Rat) : Rat := if 0 <= x then x else -x

theorem sq_nonneg (a : Rat) : 0 <= a * a := by
  rcases (Rat.le_total (a := 0) (b := a)) with h | h
  · exact Rat.mul_nonneg h h
  · have h2 : 0 <= (-a) * (-a) := Rat.mul_nonneg (by grind) (by grind)
    grind

theorem le_div_of_mul_le (a v c : Rat) (hc : 0 < c) (h : a * c <= v) : a <= v / c := by
  have hcne : c ≠ 0 := by
    intro h0; rw [h0] at hc; grind
  have hinv : 0 <= c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
  have h1 : (a * c) / c <= v / c := Rat.mul_le_mul_of_nonneg_right h hinv
  have h2 : (a * c) / c = a := Rat.mul_div_cancel hcne
  grind

theorem div_le_of_le_mul (a v c : Rat) (hc : 0 < c) (h : a <= v * c) : a / c <= v := by
  have hcne : c ≠ 0 := by
    intro h0; rw [h0] at hc; grind
  have hinv : 0 <= c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
  have h1 : a / c <= (v * c) / c := Rat.mul_le_mul_of_nonneg_right h hinv
  have h2 : (v * c) / c = v := Rat.mul_div_cancel hcne
  grind

/-! ## Markov (unconditional) -/

theorem markov (d : Dist) (eps : Rat) (heps : 0 < eps)
    (hw : ∀ p ∈ d, 0 <= p.1) (hx : ∀ p ∈ d, 0 <= p.2) :
    eps * probWhere (fun x => eps <= x) d <= expect d := by
  induction d with
  | nil => simp [probWhere, expect]
  | cons p d ih =>
    have hpw : 0 <= p.1 := hw p (by simp)
    have hpx : 0 <= p.2 := hx p (by simp)
    have ih' := ih (fun q hq => hw q (by simp [hq])) (fun q hq => hx q (by simp [hq]))
    simp only [probWhere, expect]
    by_cases h : eps <= p.2
    · simp [h]
      have hprod : 0 <= (p.2 - eps) * p.1 := Rat.mul_nonneg (by grind) hpw
      grind
    · simp [h]
      have hprod : 0 <= p.1 * p.2 := Rat.mul_nonneg hpw hpx
      grind

/-! ## Chebyshev (unconditional, via Markov on the squared deviation) -/

/-- Variance as expectation of squared deviation. -/
def variance (d : Dist) (mu : Rat) : Rat :=
  expect (d.map (fun p => (p.1, (p.2 - mu) * (p.2 - mu))))

theorem chebyshev_sq (d : Dist) (mu eps : Rat) (heps : 0 < eps)
    (hw : ∀ p ∈ d, 0 <= p.1) :
    (eps * eps) * probWhere (fun x => eps * eps <= (x - mu) * (x - mu)) d
      <= variance d mu := by
  have h := markov (d.map (fun p => (p.1, (p.2 - mu) * (p.2 - mu)))) (eps * eps)
    (Rat.mul_pos heps heps)
    (by intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hw p hp)
    (by intro q hq; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq; exact sq_nonneg _)
  -- probWhere over the mapped distribution equals probWhere over d
  have hprob : probWhere (fun x => eps * eps <= x)
        (d.map (fun p => (p.1, (p.2 - mu) * (p.2 - mu))))
      = probWhere (fun x => eps * eps <= (x - mu) * (x - mu)) d := by
    clear hw h
    induction d with
    | nil => rfl
    | cons p d ih => simp only [List.map_cons, probWhere]; rw [ih]
  rw [hprob] at h
  exact h

theorem abs_ge_iff_sq_ge (y eps : Rat) (heps : 0 < eps) :
    eps <= absRat y ↔ eps * eps <= y * y := by
  unfold absRat
  by_cases hy : 0 <= y
  · rw [if_pos hy]
    constructor
    · intro h
      have hprod : 0 <= (y - eps) * (y + eps) := Rat.mul_nonneg (by grind) (by grind)
      grind
    · intro h
      rcases (Rat.le_total (a := eps) (b := y)) with hle | hle
      · exact hle
      · have hprod : 0 <= (eps - y) * (eps + y) :=
          Rat.mul_nonneg (by grind) (by grind)
        -- eps^2 <= y^2 and (eps-y)(eps+y) >= 0 force eps = y or contradiction-free bound
        by_cases heq : eps = y
        · grind
        · have hprod2 : 0 < (eps - y) * (eps + y) :=
            Rat.mul_pos (by grind) (by grind)
          grind
  · rw [if_neg hy]
    constructor
    · intro h
      have hprod : 0 <= (-y - eps) * (-y + eps) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    · intro h
      rcases (Rat.le_total (a := eps) (b := -y)) with hle | hle
      · exact hle
      · by_cases heq : eps = -y
        · grind
        · have hprod : 0 < (eps + y) * (eps - y) :=
            Rat.mul_pos (by grind) (by grind)
          grind

theorem probWhere_congr (d : Dist) (q r : Rat → Prop) [DecidablePred q] [DecidablePred r]
    (h : ∀ x, q x ↔ r x) : probWhere q d = probWhere r d := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    simp only [probWhere]
    rw [ih]
    by_cases hq : q p.2
    · simp [hq, (h p.2).mp hq]
    · have hr : ¬ r p.2 := fun hr => hq ((h p.2).mpr hr)
      simp [hq, hr]

theorem chebyshev (d : Dist) (mu eps : Rat) (heps : 0 < eps)
    (hw : ∀ p ∈ d, 0 <= p.1) :
    (eps * eps) * probWhere (fun x => eps <= absRat (x - mu)) d <= variance d mu := by
  have h := chebyshev_sq d mu eps heps hw
  rw [probWhere_congr d (fun x => eps * eps <= (x - mu) * (x - mu))
        (fun x => eps <= absRat (x - mu))
        (fun x => (abs_ge_iff_sq_ge (x - mu) eps heps).symm)] at h
  exact h

/-! ## Complement / coverage / union bound (unconditional) -/

theorem probWhere_add_compl (d : Dist) (q : Rat → Prop) [DecidablePred q] :
    probWhere q d + probWhere (fun x => ¬ q x) d = wsum d := by
  induction d with
  | nil => grind [probWhere, wsum]
  | cons p d ih =>
    simp only [probWhere, wsum]
    by_cases h : q p.2 <;> simp [h] <;> grind

theorem coverage_of_bad_le (d : Dist) (q : Rat → Prop) [DecidablePred q]
    (alpha : Rat) (hsum : wsum d = 1) (hbad : probWhere q d <= alpha) :
    1 - alpha <= probWhere (fun x => ¬ q x) d := by
  have h := probWhere_add_compl d q
  grind

theorem union_bound (d : Dist) (q r : Rat → Prop) [DecidablePred q] [DecidablePred r]
    (hw : ∀ p ∈ d, 0 <= p.1) :
    probWhere (fun x => q x ∨ r x) d <= probWhere q d + probWhere r d := by
  induction d with
  | nil => simp [probWhere]; grind
  | cons p d ih =>
    have hpw : 0 <= p.1 := hw p (by simp)
    have ih' := ih (fun s hs => hw s (by simp [hs]))
    simp only [probWhere]
    by_cases hq : q p.2 <;> by_cases hr : r p.2 <;> simp [hq, hr] <;> grind

/-- Chebyshev coverage: if Var <= v (independence enters ONLY through this
premise, e.g. v = 1/(4n) for a mean of independent [0,1] variables) and
v <= alpha * eps^2, then coverage >= 1 - alpha. -/
theorem chebyshev_coverage (d : Dist) (mu eps alpha v : Rat) (heps : 0 < eps)
    (hw : ∀ p ∈ d, 0 <= p.1) (hsum : wsum d = 1)
    (hvar : variance d mu <= v) (hva : v <= alpha * (eps * eps)) :
    1 - alpha <= probWhere (fun x => ¬ eps <= absRat (x - mu)) d := by
  have hcheb := chebyshev d mu eps heps hw
  have hbad : probWhere (fun x => eps <= absRat (x - mu)) d <= alpha := by
    have h1 : (eps * eps) * probWhere (fun x => eps <= absRat (x - mu)) d
        <= alpha * (eps * eps) := Rat.le_trans hcheb (Rat.le_trans hvar hva)
    have hpos : 0 < eps * eps := Rat.mul_pos heps heps
    have h2 := Rat.le_of_mul_le_mul_left (a := probWhere (fun x => eps <= absRat (x - mu)) d)
      (b := alpha) (c := eps * eps) (by grind) hpos
    exact h2
  exact coverage_of_bad_le d _ alpha hsum hbad

/-- Three-event union bound (iterate union_bound; same for any fixed K).
This is what adaptive peeking / multiple looks must pay for: K looks at
level alpha each only certify 1 - K*alpha without further structure. -/
theorem union_bound_three (d : Dist) (q r s : Rat → Prop)
    [DecidablePred q] [DecidablePred r] [DecidablePred s]
    (hw : ∀ p ∈ d, 0 <= p.1) :
    probWhere (fun x => q x ∨ r x ∨ s x) d
      <= probWhere q d + probWhere r d + probWhere s d := by
  have h1 := union_bound d q (fun x => r x ∨ s x) hw
  have h2 := union_bound d r s hw
  grind

/-! ## Bernoulli variance (unconditional) -/

theorem bernoulli_variance_le (p : Rat) : p * (1 - p) <= 1 / 4 := by
  have h := sq_nonneg (p - 1 / 2)
  grind

/-! ## Chernoff core (unconditional given the MGF value;
independence / MGF factorisation is a declared premise) -/

theorem pow_pos_rat (r : Rat) (hr : 0 < r) : ∀ k : Nat, 0 < r ^ k
  | 0 => by simp; grind
  | k + 1 => by
      have h : r ^ (k + 1) = r ^ k * r := by grind
      rw [h]; exact Rat.mul_pos (pow_pos_rat r hr k) hr

/-- For integer threshold k and r > 0: P(S >= k) <= E[r^S] / r^k.
Here the distribution is over values of S, and `mgf` is E[r^S] supplied as a
premise (for independent summands mgf = product of per-variable MGFs; that
factorisation is NOT proved here). -/
theorem chernoff_core (d : Dist) (r mgf : Rat) (k : Nat) (f : Rat → Nat) (hr : 0 < r)
    (hw : ∀ p ∈ d, 0 <= p.1)
    (hmgf : expect (d.map (fun p => (p.1, r ^ f p.2))) = mgf)
    (hvals : ∀ p ∈ d, (k : Rat) <= p.2 → r ^ k <= r ^ f p.2) :
    probWhere (fun x => (k : Rat) <= x) d <= mgf / r ^ k := by
  -- Markov on Y = r^S with threshold r^k, then divide.
  have hmarkov := markov (d.map (fun p => (p.1, r ^ f p.2))) (r ^ k)
    (pow_pos_rat r hr k)
    (by intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hw p hp)
    (by intro q hq; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
        exact Rat.le_of_lt (pow_pos_rat r hr _))
  rw [hmgf] at hmarkov
  -- event {r^k <= r^S} contains {k <= S} by hvals; bound its probability below
  have hprob : probWhere (fun x => (k : Rat) <= x) d
      <= probWhere (fun x => r ^ k <= x)
           (d.map (fun p => (p.1, r ^ f p.2))) := by
    clear hmgf hmarkov
    induction d with
    | nil => simp [probWhere]
    | cons p d ih =>
      have hpw : 0 <= p.1 := hw p (by simp)
      have ih' := ih (fun s hs => hw s (by simp [hs]))
                   (fun s hs => hvals s (by simp [hs]))
      simp only [List.map_cons, probWhere]
      by_cases h : (k : Rat) <= p.2
      · have h2 : r ^ k <= r ^ f p.2 := hvals p (by simp) h
        simp [h, h2]; grind
      · simp [h]
        by_cases h2 : r ^ k <= r ^ f p.2 <;> simp [h2] <;> grind
  have hle : (r ^ k) * probWhere (fun x => (k : Rat) <= x) d <= mgf :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hprob
      (Rat.le_of_lt (pow_pos_rat r hr k))) hmarkov
  have hle2 : probWhere (fun x => (k : Rat) <= x) d * r ^ k <= mgf := by
    rw [Rat.mul_comm]; exact hle
  exact le_div_of_mul_le _ _ _ (pow_pos_rat r hr k) hle2

/-! ## Conditional Hoeffding / Bernstein / Empirical-Bernstein coverage

DECLARED PREMISE (not proved, no Mathlib/exp): the exponential tail bound.
`tail` stands for the externally computed Rat value of
  Hoeffding:            2 * exp(-2 * n * eps^2)
  Bernstein:            2 * exp(-n*eps^2 / (2*sigma^2 + 2*eps/3))
  Empirical Bernstein:  the Maurer–Pontil bound with plug-in variance.
Independence, boundedness, fixed (non-adaptive) n, and the MGF lemma are all
inside that premise. Everything below the premise is proved. -/

theorem conditional_coverage (d : Dist) (mu eps alpha tail : Rat)
    (hsum : wsum d = 1)
    (htail : probWhere (fun x => eps <= absRat (x - mu)) d <= tail)
    (htail_alpha : tail <= alpha) :
    1 - alpha <= probWhere (fun x => ¬ eps <= absRat (x - mu)) d :=
  coverage_of_bad_le d _ alpha hsum (Rat.le_trans htail htail_alpha)

/-- Sample-size algebra for Hoeffding, conditional form: IF the tail premise
holds with tail <= alpha whenever 2*n*eps^2 >= L (L = log(2/alpha) supplied
externally), and n satisfies that inequality, coverage >= 1-alpha.
The log/exp inversion itself is part of the declared premise. -/
theorem hoeffding_coverage_of_sample_size (d : Dist) (mu eps alpha tail L n : Rat)
    (hsum : wsum d = 1)
    (htail : probWhere (fun x => eps <= absRat (x - mu)) d <= tail)
    (hpremise : L <= 2 * n * (eps * eps) → tail <= alpha)
    (hn : L <= 2 * n * (eps * eps)) :
    1 - alpha <= probWhere (fun x => ¬ eps <= absRat (x - mu)) d :=
  conditional_coverage d mu eps alpha tail hsum htail (hpremise hn)

/-- Bernstein radius algebra (proved): the Bernstein exponent denominator
form. If eps satisfies n*eps^2 >= L*(2*sigma^2 + 2*eps/3) with L>=0 then
eps^2/(2*sigma^2+2*eps/3) >= L/n provided denominators positive — stated in
cross-multiplied form to stay in Rat. -/
theorem bernstein_exponent_algebra (n eps sigma2 L : Rat)
    (hn : 0 < n) (hden : 0 < 2 * sigma2 + 2 * eps / 3)
    (h : L * (2 * sigma2 + 2 * eps / 3) <= n * (eps * eps)) :
    L <= n * (eps * eps) / (2 * sigma2 + 2 * eps / 3) := by
  apply le_div_of_mul_le _ _ _ hden
  grind

/-- Empirical-Bernstein plug-in penalty is not optional (algebra, proved):
radius with penalty term c >= 0 is >= radius without it; dropping the
penalty shrinks the interval, so coverage of the shrunk interval does not
follow from coverage of the penalised one. -/
theorem eb_penalty_monotone (base penalty : Rat) (hp : 0 <= penalty) :
    base <= base + penalty := by grind

/-! ## Refutations (explicit, unconditional)

R1: perfect dependence. Sample mean is 0 or 1 with weight 1/2 each, mu = 1/2.
Hoeffding radius at n=100, alpha=0.05 is sqrt(log 40 / 200) ≈ 0.136 < 1/7.
Coverage of the radius-1/7 interval is exactly 0, not >= 0.95.
Independence is therefore load-bearing, not decorative. -/

def depDist : Dist := [(1/2, 0), (1/2, 1)]

theorem refute_dependence_coverage :
    probWhere (fun x => ¬ (1/7 : Rat) <= absRat (x - 1/2)) depDist = 0 := by
  simp [depDist, probWhere, absRat]
  grind

theorem refute_dependence_not_95 :
    ¬ (1 - (1/20 : Rat) <=
        probWhere (fun x => ¬ (1/7 : Rat) <= absRat (x - 1/2)) depDist) := by
  rw [refute_dependence_coverage]
  grind

/-- R1b: same example kills unpenalised empirical-variance plug-in: within each
realisation all observations are equal, so sample variance = 0 and a
variance-only radius is 0, yet |mean - mu| = 1/2 always. Formalised as:
coverage of radius 0 is 0. -/
theorem refute_eb_no_penalty_dependence :
    probWhere (fun x => ¬ (0 : Rat) < absRat (x - 1/2)) depDist = 0 := by
  simp [depDist, probWhere, absRat]
  grind

/-- R2: adaptive selection. Two candidate statistics, each individually
"covering" with probability 1/2 in this finite example; an adversary who
sees the outcome and reports the non-covering one gets coverage 0.
Formalised: outcome space {0,1} weight 1/2 each; statistic A covers iff
outcome=0, statistic B covers iff outcome=1; adaptive choice reports the
failing one, coverage event is empty. Hence fixed-statistic coverage does
not transfer to data-chosen statistics without a union-bound correction. -/
def adaptDist : Dist := [(1/2, 0), (1/2, 1)]

theorem refute_adaptive_selection :
    probWhere (fun x => (x = 0 ∧ x = 1)) adaptDist = 0 := by
  simp [adaptDist, probWhere]
  grind

/-- R2b: the union bound is the price of adaptivity, and it is tight here:
P(A or B) = 1 while each is 1/2, so no bound below the sum works in general. -/
theorem union_bound_tight :
    probWhere (fun x => x = 0 ∨ x = 1) adaptDist = 1 ∧
    probWhere (fun x => x = 0) adaptDist = 1/2 ∧
    probWhere (fun x => x = 1) adaptDist = 1/2 := by
  simp [adaptDist, probWhere]
  grind

/-- R3 (Lean part): Wald/normal radius can be exactly 0 at the boundary
(p-hat = 0 => Wald half-width z*sqrt(p-hat(1-p-hat)/n) = 0) while mu > 0,
so that realisation never covers. Exact binomial coverage numbers are in
the empirical script. -/
theorem wald_radius_zero_at_boundary (z n : Rat) :
    z * (0 * (1 - 0)) / n = 0 := by grind

/-- R4: Chebyshev/Hoeffding radius must shrink with n; a fixed radius at
fixed alpha cannot be certified from variance alone when Var(mean) does not
shrink (dependence): depDist variance is 1/4 regardless of nominal n. -/
theorem depDist_variance : variance depDist (1/2) = 1/4 := by
  simp [depDist, variance, expect]
  grind

theorem depDist_wsum : wsum depDist = 1 := by
  simp [depDist, wsum]; grind

/-! ## Rendering lemma (matches the Rust reporter)

The reporter clamps `[p - eps, p + eps]` to `[0, 1]`. Clamping never
excludes the estimate itself, and never widens the interval, so a
coverage statement about the unclamped interval around a mean in
`[0, 1]` transfers to the clamped one. -/

def clamp01 (x : Rat) : Rat := if x < 0 then 0 else if 1 < x then 1 else x

theorem clamp01_mem (x : Rat) : 0 <= clamp01 x ∧ clamp01 x <= 1 := by
  unfold clamp01
  by_cases h1 : x < 0
  · simp only [h1, ite_true]; grind
  · simp only [h1, ite_false]
    by_cases h2 : 1 < x
    · simp only [h2, ite_true]; grind
    · simp only [h2, ite_false]; grind

theorem clamped_interval_contains_estimate (p eps : Rat)
    (hp0 : 0 <= p) (hp1 : p <= 1) (heps : 0 <= eps) :
    clamp01 (p - eps) <= p ∧ p <= clamp01 (p + eps) := by
  constructor
  · unfold clamp01
    by_cases h : p - eps < 0
    · simp only [h, ite_true]; exact hp0
    · simp only [h, ite_false]
      by_cases h2 : 1 < p - eps
      · simp only [h2, ite_true]; grind
      · simp only [h2, ite_false]; grind
  · unfold clamp01
    by_cases h : p + eps < 0
    · simp only [h, ite_true]; grind
    · simp only [h, ite_false]
      by_cases h2 : 1 < p + eps
      · simp only [h2, ite_true]; exact hp1
      · simp only [h2, ite_false]; grind

/-- Refutation kept beside the rendering: clamping does not create
coverage. Under perfect dependence (depDist) even the clamped
radius-1/7 interval around the realised mean 0 or 1 excludes mu = 1/2:
clamp01 (0 - 1/7) = 0, clamp01 (0 + 1/7) = 1/7 < 1/2. -/
theorem refute_clamp_creates_coverage :
    clamp01 (0 - 1/7 : Rat) = 0 ∧ clamp01 (0 + 1/7 : Rat) = 1/7 ∧
    (1/7 : Rat) < 1/2 := by
  unfold clamp01
  grind

end CoverageIntervals

#print axioms CoverageIntervals.markov
#print axioms CoverageIntervals.chebyshev
#print axioms CoverageIntervals.chebyshev_coverage
#print axioms CoverageIntervals.coverage_of_bad_le
#print axioms CoverageIntervals.union_bound
#print axioms CoverageIntervals.union_bound_three
#print axioms CoverageIntervals.bernoulli_variance_le
#print axioms CoverageIntervals.chernoff_core
#print axioms CoverageIntervals.conditional_coverage
#print axioms CoverageIntervals.hoeffding_coverage_of_sample_size
#print axioms CoverageIntervals.bernstein_exponent_algebra
#print axioms CoverageIntervals.refute_dependence_not_95
#print axioms CoverageIntervals.refute_adaptive_selection
#print axioms CoverageIntervals.union_bound_tight
#print axioms CoverageIntervals.depDist_variance
#print axioms CoverageIntervals.clamped_interval_contains_estimate
#print axioms CoverageIntervals.refute_clamp_creates_coverage
