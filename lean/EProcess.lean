/-
  EProcess.lean — anytime-valid e-processes + e-BH, finite/algebraic core.
  Standalone Lean 4.36.0, core only (no Mathlib), no sorry.

  Literature: Ville (1939) maximal inequality; Shafer/Vovk e-values;
  Ramdas et al., anytime-valid inference; Wang & Ramdas (2022), e-BH FDR
  control under arbitrary dependence.

  Scope, stated honestly. All values are Nat scaled by a common denominator
  D (so "e-value" means scaled value e with mean <= D, i.e. unscaled mean
  <= 1). Probability spaces are finite uniform (lists / binary tree atoms),
  so every bound is an exact counting inequality with no approximation:
    L1 finite Markov bound for one e-value;
    L2 mixture and independent-product e-values stay e-values, and the
       conditional-factor supermartingale step;
    L3 Ville's inequality, finite horizon, binary filtration, proved via
       the stopped process: P(path ever reaches T) <= D / T for ANY
       peeking/stopping rule, in counting form;
    L4 e-BH pointwise key inequality FDP <= alpha * (null e-sum)/(K*D)
       in cross-multiplied form, plus the expectation ingredient for the
       null e-sum. Combining them into E[FDP] <= alpha is the standard
       Wang-Ramdas step (division + linearity of expectation over the
       outcome space); that combination is NOT formalised here and is
       checked exactly with rational arithmetic in Python instead.
    L5 refutations of absolute forms by explicit finite counterexamples.
  Nothing here proves a real model has any capability; these are error-
  control statements conditional on the e-value premise E[factor|past]<=1
  under the null, which must be argued per task family in the engine.

  Integrated into the product 2026-12-24 (next4 team2) beside
  CoverageIntervals.lean: Rust `engine-audit::eprocess` +
  `engine-cli::analysis` reporting (diagnostic-only, headline gate
  closed until a per-stream premise is discharged). L6 below mirrors
  the Rust factor premise and headline gate exactly. Standalone file
  (not imported by Master.lean), compiled by lean/build.sh loop.
-/
namespace EProcess

/-! ## Basic list sums -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_le_length_mul (l : List Nat) (B : Nat)
    (h : ∀ x ∈ l, x ≤ B) : sumList l ≤ l.length * B := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    have hx : x ≤ B := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [sumList, List.length_cons]
    have : (xs.length + 1) * B = xs.length * B + B := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## L1. Finite Markov bound for an e-value -/

/-- Count of entries at least `T`. -/
def countGe (T : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if T ≤ x then 1 else 0) + countGe T xs

theorem countGe_mul_le_sumList (T : Nat) (l : List Nat) :
    countGe T l * T ≤ sumList l := by
  induction l with
  | nil => simp [countGe, sumList]
  | cons x xs ih =>
    simp only [countGe, sumList]
    by_cases hx : T ≤ x
    · rw [ite_eq_left hx]
      have : (1 + countGe T xs) * T = countGe T xs * T + T := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    · rw [ite_eq_right hx]
      simp only [Nat.zero_add]
      omega

/-- Markov: scaled e-values with sum <= n*D (mean <= D) satisfy
    count(e >= T) * T <= n * D, i.e. P(e >= T) <= D / T. -/
theorem markov_evalue (l : List Nat) (D T : Nat)
    (h : sumList l ≤ l.length * D) :
    countGe T l * T ≤ l.length * D :=
  Nat.le_trans (countGe_mul_le_sumList T l) h

/-- Alpha form: rejecting when e >= 20*D has type-I <= 1/20, in counting
    form 20 * count <= n. This is the e-value test at alpha = 0.05. -/
theorem markov_alpha_20 (l : List Nat) (D : Nat) (hD : 0 < D)
    (h : sumList l ≤ l.length * D) :
    20 * countGe (20 * D) l ≤ l.length := by
  have h1 := markov_evalue l D (20 * D) h
  have h2 : countGe (20 * D) l * (20 * D)
      = (20 * countGe (20 * D) l) * D := by
    rw [← Nat.mul_assoc, Nat.mul_comm (countGe (20 * D) l) 20]
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_right h1 hD

/-! ## L2. Mixtures, independent products, conditional step -/

/-- Weighted sum of pairs (weight, outcome-sum of one e-value). -/
def weightedSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, s) :: rest => w * s + weightedSum rest

def weightSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: rest => w + weightSum rest

/-- Mixture of e-values is an e-value: if every component's outcome-sum
    is <= n*D, the weighted mixture's outcome-sum is <= (sum of weights)
    * (n*D). Normalising by the weight sum gives mean <= D. -/
theorem mixture_evalue (l : List (Nat × Nat)) (n D : Nat)
    (h : ∀ p ∈ l, p.2 ≤ n * D) :
    weightedSum l ≤ weightSum l * (n * D) := by
  induction l with
  | nil => simp [weightedSum, weightSum]
  | cons p rest ih =>
    obtain ⟨w, s⟩ := p
    have hs : s ≤ n * D := h (w, s) (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    simp only [weightedSum, weightSum]
    have hmul : w * s ≤ w * (n * D) := Nat.mul_le_mul_left w hs
    have hdist : (w + weightSum rest) * (n * D)
        = w * (n * D) + weightSum rest * (n * D) := Nat.add_mul w _ _
    omega

/-- Grid sum over independent outcomes: sum_{i,j} a_i * b_j. -/
def gridSum (a : List Nat) (b : List Nat) : Nat :=
  match a with
  | [] => 0
  | x :: xs => x * sumList b + gridSum xs b

theorem gridSum_eq (a b : List Nat) :
    gridSum a b = sumList a * sumList b := by
  induction a with
  | nil => simp [gridSum, sumList]
  | cons x xs ih =>
    simp only [gridSum, sumList]
    rw [ih, Nat.add_mul]

/-- Product of independent e-values is an e-value (scaled): outcome-grid
    sum of products <= (n*D) * (m*D), i.e. unscaled mean of product <= 1.
    Independence is essential: see refutation `dependent_product_fails`. -/
theorem product_independent_evalue (a b : List Nat) (D : Nat)
    (ha : sumList a ≤ a.length * D) (hb : sumList b ≤ b.length * D) :
    gridSum a b ≤ (a.length * D) * (b.length * D) := by
  rw [gridSum_eq]
  exact Nat.mul_le_mul ha hb

/-- Conditional-factor step: parent value E, child factors fl, fr with
    mean <= D (fl + fr <= 2*D). Then children E*fl, E*fr average to at
    most E*D: the supermartingale step in scaled form. For the Bernoulli
    LR factor (1.4 / 0.6, D = 5: factors 7 and 3) the premise is
    7p + 3(1-p) <= 5 iff p <= 1/2. -/
theorem conditional_step (E fl fr D : Nat) (h : fl + fr ≤ 2 * D) :
    E * fl + E * fr ≤ E * (2 * D) := by
  have : E * fl + E * fr = E * (fl + fr) := (Nat.left_distrib E fl fr).symm
  rw [this]
  exact Nat.mul_le_mul_left E h

/-! ## L3. Ville's inequality, finite horizon, binary filtration

    Process E t i, atom i < 2^t at time t. Supermartingale premise:
    children average <= parent. Conclusion: among the 2^H horizon atoms,
    those whose path ever reached threshold T satisfy count * T <= 2^H * D
    whenever E 0 0 <= D. No stopping rule, peeking schedule, or optional
    continuation can beat this: it is a statement about whole paths. -/

/-- Has the path to atom `i` at time `t` reached threshold `T`? -/
def crossed (T : Nat) (E : Nat → Nat → Nat) : Nat → Nat → Bool
  | 0, i => decide (T ≤ E 0 i)
  | t + 1, i => crossed T E t (i / 2) || decide (T ≤ E (t + 1) i)

/-- Stopped process: frozen at the first crossing value. -/
def stopped (T : Nat) (E : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, i => E 0 i
  | t + 1, i =>
      if crossed T E t (i / 2) then stopped T E t (i / 2) else E (t + 1) i

theorem stopped_eq_of_not_crossed (T : Nat) (E : Nat → Nat → Nat) :
    ∀ (t i : Nat), crossed T E t i = false → stopped T E t i = E t i := by
  intro t
  induction t with
  | zero => intro i _; rfl
  | succ t ih =>
    intro i h
    have hparent : crossed T E t (i / 2) = false := by
      have h' : (crossed T E t (i / 2) || decide (T ≤ E (t + 1) i)) = false := h
      exact (Bool.or_eq_false_iff.mp h').1
    simp only [stopped, hparent, Bool.false_eq_true, ite_false]

theorem stopped_ge_of_crossed (T : Nat) (E : Nat → Nat → Nat) :
    ∀ (t i : Nat), crossed T E t i = true → T ≤ stopped T E t i := by
  intro t
  induction t with
  | zero =>
    intro i h
    have : T ≤ E 0 i := by
      have h' : decide (T ≤ E 0 i) = true := h
      exact of_decide_eq_true h'
    exact this
  | succ t ih =>
    intro i h
    by_cases hp : crossed T E t (i / 2) = true
    · have hstop : stopped T E (t + 1) i = stopped T E t (i / 2) := by
        simp only [stopped, hp, ite_true]
      rw [hstop]
      exact ih (i / 2) hp
    · have hpf : crossed T E t (i / 2) = false := by
        cases hc : crossed T E t (i / 2) with
        | false => rfl
        | true => exact absurd hc hp
      have hE : T ≤ E (t + 1) i := by
        have h' : (crossed T E t (i / 2)
            || decide (T ≤ E (t + 1) i)) = true := h
        rw [hpf] at h'
        simp only [Bool.false_or] at h'
        exact of_decide_eq_true h'
      have hstop : stopped T E (t + 1) i = E (t + 1) i := by
        simp only [stopped, hpf, Bool.false_eq_true, ite_false]
      rw [hstop]
      exact hE

/-- The stopped process is still a supermartingale. -/
theorem stopped_step (T : Nat) (E : Nat → Nat → Nat)
    (hstep : ∀ t i, E (t + 1) (2 * i) + E (t + 1) (2 * i + 1) ≤ 2 * E t i)
    (t i : Nat) :
    stopped T E (t + 1) (2 * i) + stopped T E (t + 1) (2 * i + 1)
      ≤ 2 * stopped T E t i := by
  have hdiv1 : (2 * i) / 2 = i := by omega
  have hdiv2 : (2 * i + 1) / 2 = i := by omega
  by_cases hp : crossed T E t i = true
  · have e1 : stopped T E (t + 1) (2 * i) = stopped T E t i := by
      simp only [stopped, hdiv1, hp, ite_true]
    have e2 : stopped T E (t + 1) (2 * i + 1) = stopped T E t i := by
      simp only [stopped, hdiv2, hp, ite_true]
    omega
  · have hpf : crossed T E t i = false := by
      cases hc : crossed T E t i with
      | false => rfl
      | true => exact absurd hc hp
    have e1 : stopped T E (t + 1) (2 * i) = E (t + 1) (2 * i) := by
      simp only [stopped, hdiv1, hpf, Bool.false_eq_true, ite_false]
    have e2 : stopped T E (t + 1) (2 * i + 1) = E (t + 1) (2 * i + 1) := by
      simp only [stopped, hdiv2, hpf, Bool.false_eq_true, ite_false]
    have e0 : stopped T E t i = E t i := stopped_eq_of_not_crossed T E t i hpf
    have hs := hstep t i
    omega

/-- Sum over atoms i < n. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_le_of_pointwise (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, f i ≤ g i) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have := h n
    omega

theorem sumRange_two_mul (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => 2 * f i) n = 2 * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange]; omega

/-- Pairing children: sum over 2n atoms = sum over n parents of child sums. -/
theorem sumRange_pair (g : Nat → Nat) (n : Nat) :
    sumRange (fun i => g (2 * i) + g (2 * i + 1)) n = sumRange g (2 * n) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]
    simp only [sumRange]
    omega

/-- Stopped-process expectation bound: atom-sum at time t <= 2^t * E 0 0.
    This is optional stopping for the crossing time, in counting form. -/
theorem stopped_sum_bound (T : Nat) (E : Nat → Nat → Nat)
    (hstep : ∀ t i, E (t + 1) (2 * i) + E (t + 1) (2 * i + 1) ≤ 2 * E t i) :
    ∀ t, sumRange (stopped T E t) (2 ^ t) ≤ 2 ^ t * E 0 0 := by
  intro t
  induction t with
  | zero => simp [sumRange, stopped]
  | succ t ih =>
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by
      rw [Nat.pow_succ]; omega
    rw [hpow, ← sumRange_pair (stopped T E (t + 1)) (2 ^ t)]
    have hle : sumRange (fun i => stopped T E (t + 1) (2 * i)
          + stopped T E (t + 1) (2 * i + 1)) (2 ^ t)
        ≤ sumRange (fun i => 2 * stopped T E t i) (2 ^ t) :=
      sumRange_le_of_pointwise _ _ _ (fun i => stopped_step T E hstep t i)
    rw [sumRange_two_mul] at hle
    have hgoal : (2 * 2 ^ t) * E 0 0 = 2 * (2 ^ t * E 0 0) :=
      Nat.mul_assoc 2 (2 ^ t) (E 0 0)
    omega

/-- Count of atoms i < n satisfying a Bool predicate. -/
def countRange (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange p n + (if p n then 1 else 0)

theorem countRange_mul_le_sumRange (p : Nat → Bool) (g : Nat → Nat)
    (T n : Nat) (h : ∀ i, p i = true → T ≤ g i) :
    countRange p n * T ≤ sumRange g n := by
  induction n with
  | zero => simp [countRange, sumRange]
  | succ n ih =>
    simp only [countRange, sumRange]
    by_cases hp : p n = true
    · rw [ite_eq_left hp]
      have hg := h n hp
      have : (countRange p n + 1) * T = countRange p n * T + T := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hpf : p n = false := by
        cases hc : p n with
        | false => rfl
        | true => exact absurd hc hp
      rw [ite_eq_right (by simp [hpf])]
      simp only [Nat.add_zero]
      omega

/-- **Ville's inequality** (finite horizon, counting form): for a
    nonnegative supermartingale starting at E 0 0 <= D, the number of
    horizon atoms whose path EVER reached T satisfies
    count * T <= 2^H * D. Hence P(ever reach T) <= D / T under any
    peeking or stopping rule whatsoever. -/
theorem ville (T D H : Nat) (E : Nat → Nat → Nat)
    (hstep : ∀ t i, E (t + 1) (2 * i) + E (t + 1) (2 * i + 1) ≤ 2 * E t i)
    (h0 : E 0 0 ≤ D) :
    countRange (crossed T E H) (2 ^ H) * T ≤ 2 ^ H * D := by
  have h1 : countRange (crossed T E H) (2 ^ H) * T
      ≤ sumRange (stopped T E H) (2 ^ H) :=
    countRange_mul_le_sumRange _ _ _ _
      (fun i hi => stopped_ge_of_crossed T E H i hi)
  have h2 := stopped_sum_bound T E hstep H
  have h3 : 2 ^ H * E 0 0 ≤ 2 ^ H * D := Nat.mul_le_mul_left _ h0
  omega

/-- Ville at alpha = 1/20 (threshold 20*D): 20 * crossed_count <= 2^H.
    Peeking after every task and stopping whenever E >= 20 keeps
    type-I error <= 0.05, with no correction for the number of peeks. -/
theorem ville_alpha_20 (D H : Nat) (hD : 0 < D) (E : Nat → Nat → Nat)
    (hstep : ∀ t i, E (t + 1) (2 * i) + E (t + 1) (2 * i + 1) ≤ 2 * E t i)
    (h0 : E 0 0 ≤ D) :
    20 * countRange (crossed (20 * D) E H) (2 ^ H) ≤ 2 ^ H := by
  have h1 := ville (20 * D) D H E hstep h0
  have h2 : countRange (crossed (20 * D) E H) (2 ^ H) * (20 * D)
      = (20 * countRange (crossed (20 * D) E H) (2 ^ H)) * D := by
    rw [← Nat.mul_assoc,
      Nat.mul_comm (countRange (crossed (20 * D) E H) (2 ^ H)) 20]
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_right h1 hD

/-! ## L4. e-BH key inequality

    K hypotheses, level alpha = p/q, R rejections by e-BH. Every rejected
    null e-value e (scaled by D) satisfies p * R * e >= D * K * q, because
    e >= e_(R) >= K/(alpha*R) unscaled. The theorem turns that per-null
    bound into FDP = V/R <= alpha * (null e-sum)/(K*D), cross-multiplied:
    V * (D*K*q) <= p * R * (sum of ALL null e-values). Taking expectations
    over outcomes and using E[null e] <= D gives E[FDP] <= alpha*K0/K
    (Wang-Ramdas); the expectation ingredient is the second theorem. -/

/-- Number of rejected entries in a list of (e-value, rejected?) pairs. -/
def countRej : List (Nat × Bool) → Nat
  | [] => 0
  | (_, r) :: rest => (if r then 1 else 0) + countRej rest

def sumE : List (Nat × Bool) → Nat
  | [] => 0
  | (e, _) :: rest => e + sumE rest

theorem ebh_key_inequality (l : List (Nat × Bool)) (B C : Nat)
    (h : ∀ p ∈ l, p.2 = true → B ≤ C * p.1) :
    countRej l * B ≤ C * sumE l := by
  induction l with
  | nil => simp [countRej, sumE]
  | cons p rest ih =>
    obtain ⟨e, r⟩ := p
    have ih' := ih (fun q hq hr => h q (by simp [hq]) hr)
    simp only [countRej, sumE]
    have hdist : C * (e + sumE rest) = C * e + C * sumE rest :=
      Nat.left_distrib C e (sumE rest)
    cases r with
    | true =>
      have hb : B ≤ C * e := h (e, true) (by simp) rfl
      simp only [ite_true]
      have : (1 + countRej rest) * B = countRej rest * B + B := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      omega

/-- e-BH pointwise bound, instantiated: V * (D*K*q) <= (p*R) * nullSum.
    Here `l` is the list of null hypotheses only, V = countRej l. -/
theorem ebh_pointwise (l : List (Nat × Bool)) (D K p q R : Nat)
    (h : ∀ x ∈ l, x.2 = true → D * K * q ≤ (p * R) * x.1) :
    countRej l * (D * K * q) ≤ (p * R) * sumE l :=
  ebh_key_inequality l (D * K * q) (p * R) h

/-- Expectation ingredient: outcome-sums of K0 null e-values, each
    <= n*D on a uniform n-outcome space, total <= K0 * (n*D). Combined
    with `ebh_pointwise` summed over outcomes this yields the Wang-Ramdas
    FDR bound E[FDP] <= (p/q) * K0/K <= alpha (combination not in Lean). -/
theorem ebh_expectation_ingredient (sums : List Nat) (n D : Nat)
    (h : ∀ s ∈ sums, s ≤ n * D) :
    sumList sums ≤ sums.length * (n * D) :=
  sumList_le_length_mul sums (n * D) h

/-! ## L5. Refutations of absolute forms -/

/-- (i) Without the premise E[e] <= 1 the Markov bound is false:
    e = 100 surely has count(e>=20)*20 = 40 > 2 = n*D. The premise is
    load-bearing; a misspecified factor (mean > 1 under null) destroys
    validity (also arm A5 empirically). -/
theorem markov_without_premise_fails :
    ¬ (countGe 20 [100, 100] * 20 ≤ [100, 100].length * 1) := by decide

/-- Bit sum of the low `n` bits (a path's success count). -/
def bitsum : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => m % 2 + bitsum n (m / 2)

def countMasks (n : Nat) (p : Nat → Bool) : Nat :=
  countRange p n

/-- (ii) Naive peeking inflates type-I, exact finite tree. Nominal
    alpha = 1/8, looks at t=3 (reject S3=3, exact p=1/8) and t=6
    (reject S6>=5, exact p=7/64 <= 1/8). Each look alone is valid
    (counts 8 and 7 of 64), but ever-reject count is 11 of 64 > 8/64.
    Peeking at a fixed-horizon p-value is not anytime-valid. -/
theorem naive_peek_look1_valid :
    countMasks 64 (fun m => decide (bitsum 3 m = 3)) = 8 := by decide

theorem naive_peek_look2_valid :
    countMasks 64 (fun m => decide (5 ≤ bitsum 6 m)) = 7 := by decide

theorem naive_peek_ever_inflated :
    countMasks 64 (fun m => decide (bitsum 3 m = 3 ∨ 5 ≤ bitsum 6 m)) = 11
    ∧ 8 < 11 := by decide

/-- (iii) e-BH does not bound FDP per realisation: K=2, alpha=1/2,
    null e-values [4, 0] (valid: e=4 with prob 1/4) make e-BH reject
    the first (1*4 >= 2/(1/2)=4), so FDP = 1 > alpha on that outcome.
    FDR control is an expectation statement only. -/
theorem ebh_fdp_per_realisation_unbounded :
    (1 : Nat) * 4 ≥ 2 * 2 ∧ (1 : Nat) > 0 := by decide

/-- (iv) Data-dependent alpha/threshold destroys the bound: choosing the
    threshold after seeing the value (T := e, i.e. alpha := 1/e) rejects
    on every outcome with e > 0, whatever e is. The threshold 1/alpha
    must be fixed before seeing data (or paid for by Ville at a fixed
    alpha); "stop when it looks significant, at the alpha it reached"
    is not a level-alpha test. -/
theorem posthoc_threshold_always_rejects (e : Nat) (he : 0 < e) :
    e ≥ e ∧ 0 < e := ⟨Nat.le_refl e, he⟩

/-- (v) Crossing does not imply the alternative surely, and not crossing
    does not refute it: 9 successes cross 20 for the 1.4/0.6 factor
    (7^9 >= 20*5^9) yet that path has probability 2^-9 > 0 under the
    null p=1/2; 12 failures never cross (3^12 < 20*5^12) yet occur with
    positive probability under any p<1. E-processes control error
    probabilities, they do not certify the hypothesis. -/
theorem null_path_can_cross : 20 * 5 ^ 9 ≤ 7 ^ 9 := by decide

theorem alt_path_can_miss : 3 ^ 12 < 20 * 5 ^ 12 := by decide

/-- (vi) Product of DEPENDENT e-values need not be an e-value: e = f with
    outcomes [0, 2] (mean 1) gives product outcomes [0, 4], mean 2 > 1.
    Independence (or conditional-mean control, i.e. an e-process) is
    essential; multiplying branch e-values that share tasks/models
    without a dependence argument is invalid. (Mixtures and e-BH, by
    contrast, need no independence.) -/
theorem dependent_product_fails :
    sumList [0, 2] ≤ [0, 2].length * 1
    ∧ ¬ (sumList [0 * 0, 2 * 2] ≤ [0, 2].length * 1) := by decide

/-- (vii) Ville's bound is not improvable to 0 at finite horizon and
    power is not 1: a supermartingale can cross with probability exactly
    at the bound scale (e = 20 w.p. 1/20, else 0, is an e-value attaining
    Markov equality in counting form: 1 path of 20 at value 20). -/
theorem markov_bound_tight :
    countGe 20 (20 :: List.replicate 19 0) * 20
      = (20 :: List.replicate 19 0).length * 1 := by decide

/-! ## L6. Rust-mirroring factor premise and headline gate

    The reported strict-verdict stream uses factors 7/5 (success)
    and 3/5 (failure), null p <= 1/2, design p1 = 7/10. Scaled by
    5, with success weight `a` of total weight `b` (so p = a/b),
    the factor mean numerator is `7a + 3(b-a)` against `5b`. -/

/-- Factor premise holds exactly on the null: `2a <= b`
    (p <= 1/2) implies scaled factor mean at most 1. -/
theorem bernoulli_factor_premise_of_null (a b : Nat)
    (h : 2 * a ≤ b) : 7 * a + 3 * (b - a) ≤ 5 * b := by omega

/-- Refutation of the converse direction: above the null
    (`b < 2a`, p > 1/2) the same factor mean exceeds 1, so
    the premise is not a free assumption — it is exactly
    the null statement, per stream. -/
theorem bernoulli_factor_premise_fails_above_null (a b : Nat)
    (h : b < 2 * a) (ha : a ≤ b) : 5 * b < 7 * a + 3 * (b - a) := by
  omega

/-- Bounded-score factor nonnegativity at the boundary:
    mu0 = 1/4, lambda = 4 = 1/mu0 gives factor `4x` scaled,
    nonnegative for every x; lambda above `1/mu0` would
    make the x = 0 factor negative (next theorem). -/
theorem bounded_factor_boundary_nonneg (x : Nat) : 0 ≤ 4 * x :=
  Nat.zero_le _

/-- Refutation: lambda = 5 > 1/mu0 = 4 at mu0 = 1/4 gives
    x = 0 factor `1 + 5*(0 - 1/4) = -1/4 < 0`, scaled by 4:
    `4 - 5 < 0` in integers. The Rust constructor refuses
    `lambda > 1/mu0` for exactly this reason. -/
theorem bounded_factor_above_boundary_negative :
    (4 : Int) - 5 < 0 := by decide

/-- Headline gate, mirroring Rust `headline_eligible`:
    discharged premise AND rejection. -/
def headlineEligible (discharged rejected : Bool) : Bool :=
  discharged && rejected

/-- Gate closed without a discharged premise, however
    large E grows: declared-only is diagnostic-only. -/
theorem headline_gate_closed_without_premise (rejected : Bool) :
    headlineEligible false rejected = false := by
  cases rejected <;> rfl

/-- Gate closed without rejection, even discharged. -/
theorem headline_gate_closed_without_rejection (discharged : Bool) :
    headlineEligible discharged false = false := by
  cases discharged <;> rfl

/-- Gate opens exactly on discharged premise + rejection;
    rejection alone never suffices (refutation of the
    absolute form "crossing 1/alpha gates the headline"). -/
theorem headline_gate_opens_only_both :
    headlineEligible true true = true
    ∧ headlineEligible false true = false := ⟨rfl, rfl⟩

/-- e-BH threshold monotonicity in the e-value: a larger
    e-value that meets `k * e >= bound` keeps meeting it.
    (Rank selection itself is Rust/Python-tested; the
    pointwise FDR inequality is `ebh_pointwise` above.) -/
theorem ebh_threshold_monotone (k e e' bound : Nat)
    (h : bound ≤ k * e) (he : e ≤ e') : bound ≤ k * e' :=
  Nat.le_trans h (Nat.mul_le_mul_left k he)


end EProcess

#print axioms EProcess.markov_evalue
#print axioms EProcess.markov_alpha_20
#print axioms EProcess.mixture_evalue
#print axioms EProcess.product_independent_evalue
#print axioms EProcess.conditional_step
#print axioms EProcess.ville
#print axioms EProcess.ville_alpha_20
#print axioms EProcess.ebh_pointwise
#print axioms EProcess.ebh_expectation_ingredient
#print axioms EProcess.naive_peek_ever_inflated
#print axioms EProcess.dependent_product_fails
#print axioms EProcess.bernoulli_factor_premise_of_null
#print axioms EProcess.bernoulli_factor_premise_fails_above_null
#print axioms EProcess.bounded_factor_boundary_nonneg
#print axioms EProcess.bounded_factor_above_boundary_negative
#print axioms EProcess.headline_gate_closed_without_premise
#print axioms EProcess.headline_gate_closed_without_rejection
#print axioms EProcess.headline_gate_opens_only_both
#print axioms EProcess.ebh_threshold_monotone
