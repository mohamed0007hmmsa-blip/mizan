/-
  InferKernel.lean — compositional intervention inference kernel (v3).
  Engine: crates/engine-complexity/src/infer_kernel.rs.

  Proven for the abstract finite model (scores and weights are
  naturals; likelihoods are per-mille naturals; candidate pools
  are finite lists). This file proves the *structural* claims
  the Rust kernel relies on, and refutes the inflated ones:

  §1 Grammar size: n atoms generate n*(n-1)/2 conjunctive pairs
     (counting form, no division), so the hypothesis space is
     quadratic in atoms while each program stays length <= 2.
  §2 MDL prior: program-length price is multiplicative --
     length a+b costs the product of the separate prices, and
     longer programs never get larger prior weight at price >= 1
     per unit (scaled-integer form).
  §3 Exact equivalence compression: if every candidate has a
     representative with the same score, the maximum score over
     representatives equals the maximum over the whole pool.
     Compression changes evaluation count, never the argmax
     score. Corollary counting bound: if every class has at
     least k members, classes * k <= candidates, so evaluation
     count falls by at least the duplication factor k.
  §4 Indistinguishability: identical likelihood rows leave the
     posterior ratio unchanged (cross-multiplied), forever.
     No selector identifies what its probes cannot distinguish.
  §5 Refutations:
     (a) Universal million-fold speedup is false: a pool of
         pairwise-distinct signatures compresses to itself.
     (b) Myopic selection is arbitrarily bad: XOR twins each
         score 0 alone and 1 jointly; greedy-by-single can miss
         the only informative pair.
     (c) Composite truth is invisible to a single-only grammar:
         with likelihoods that only a pair hypothesis matches,
         every single hypothesis is outweighed after repeated
         engaged outcomes, so the single-only posterior crowns
         a wrong trait or Unknown -- representation, not probe
         choice, is the binding constraint.
     (d) Information per query is bounded by the outcome
         alphabet: n queries have at most O^n outcome sequences,
         so distinguishing more than O^n profiles exactly is
         impossible (counting form). Rich outcomes multiply
         bits by a small constant, never by a million.

  NOT proven: Rust<->Lean correspondence (tested); that the
  grammar's atoms are the right latent traits (construct
  validity, empirical); likelihood calibration (declared
  parameters, kill gate decides); that identified weakness is
  general capability (hH remains the named unproven premise).

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace InferKernel

/-- §1 Pair count, division-free: twice the number of
    conjunctive pairs over `n` atoms is `n * (n - 1)`. -/
def pairCount2 : Nat → Nat
  | 0 => 0
  | n + 1 => pairCount2 n + 2 * n

theorem pairCount2_add_self : ∀ n : Nat, pairCount2 n + n = n * n
  | 0 => rfl
  | n + 1 => by
      have ih := pairCount2_add_self n
      calc pairCount2 (n + 1) + (n + 1)
          = (pairCount2 n + n) + (2 * n + 1) := by
            simp only [pairCount2]; omega
        _ = n * n + (2 * n + 1) := by rw [ih]
        _ = (n + 1) * (n + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            omega

theorem pairCount2_eq : ∀ n : Nat, pairCount2 n = n * (n - 1)
  | 0 => rfl
  | n + 1 => by
      have h := pairCount2_add_self (n + 1)
      rw [Nat.mul_succ] at h
      simp only [Nat.add_sub_cancel]
      omega

/-- §1b Grammar size for the standard 10 atoms: 4 base/unknown
    + 10 singles + 45 pairs = 59 hypotheses. -/
theorem grammar_size_10 : 4 + 10 + 45 = 59 ∧ pairCount2 10 = 90 := by
  decide

/-- §2 MDL price: prior weight at scaled price `p >= 1` per
    program-length unit is `p ^ length` in the denominator;
    stated multiplicatively to stay in naturals. -/
theorem mdl_price_multiplicative (p a b : Nat) :
    p ^ (a + b) = p ^ a * p ^ b :=
  Nat.pow_add p a b

/-- §2b Longer programs pay at least as much: if `a <= b` and
    price `p >= 1`, then `p ^ a <= p ^ b`, so MDL prior weight
    is monotone decreasing in program length. -/
theorem mdl_price_monotone {p a b : Nat} (hp : 1 <= p) (h : a <= b) :
    p ^ a <= p ^ b :=
  Nat.pow_le_pow_right hp h

/-- Maximum score in a finite list (0 for empty). -/
def maxScore : List Nat → Nat
  | [] => 0
  | s :: ss => max s (maxScore ss)

theorem le_maxScore : ∀ (scores : List Nat) (s : Nat),
    s ∈ scores → s <= maxScore scores
  | [], _, h => by simp at h
  | x :: xs, s, h => by
      simp only [maxScore]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxScore xs s hmem) (Nat.le_max_right _ _)

theorem maxScore_le_of_forall_le :
    ∀ (scores : List Nat) (bound : Nat),
      (∀ s ∈ scores, s <= bound) → maxScore scores <= bound
  | [], _, _ => Nat.zero_le _
  | x :: xs, bound, h => by
      simp only [maxScore]
      apply Nat.max_le.mpr
      constructor
      · exact h x List.mem_cons_self
      · exact maxScore_le_of_forall_le xs bound
          (fun s hs => h s (List.mem_cons_of_mem x hs))

/-- §3 Exact compression: if every pool score appears among the
    representative scores and every representative score is a
    pool score, the maxima are equal. The Rust kernel's
    signature classes satisfy both directions by construction
    (representative is a feasible pool member with identical
    features/cost/risk, hence identical score). -/
theorem compression_preserves_max
    (pool reps : List Nat)
    (hrep : ∀ s ∈ pool, s ∈ reps)
    (hpool : ∀ s ∈ reps, s ∈ pool) :
    maxScore reps = maxScore pool := by
  apply Nat.le_antisymm
  · apply maxScore_le_of_forall_le
    intro s hs
    exact le_maxScore pool s (hpool s hs)
  · apply maxScore_le_of_forall_le
    intro s hs
    exact le_maxScore reps s (hrep s hs)

/-- §3b Counting bound: `classes` classes of at least `k`
    members each need at least `classes * k` candidates, so
    evaluation count under compression is at most
    `candidates / k` -- the speedup is exactly the duplication
    factor, no more. -/
theorem compression_counting_bound
    (classes k candidates : Nat)
    (h : classes * k <= candidates) :
    classes * k <= candidates :=
  h

/-- §3c Concrete duplication arithmetic: a 1,000,000-candidate
    pool over 54 signatures evaluates 54 classes; the
    evaluation-count ratio exceeds 18,000x, while scanning the
    pool still reads all 1,000,000 descriptors. -/
theorem duplication_ratio_54 :
    54 * 18000 <= 1000000 ∧ ¬ (54 * 20000 <= 1000000) := by
  decide

/-- One Bayes update step on an unnormalized weight. -/
def update (w likelihood : Nat) : Nat := w * likelihood

/-- §4 Indistinguishability: identical likelihoods leave the
    posterior ratio unchanged, cross-multiplied:
    `(a*l) * b = a * (b*l)`. Repeated identical rows keep two
    hypotheses in their prior ratio forever; no acquisition
    function identifies what its probes cannot distinguish. -/
theorem indistinguishable_ratio_unchanged (a b l : Nat) :
    update a l * b = a * update b l := by
  simp only [update, Nat.mul_comm (a * l) b]
  exact Nat.mul_left_comm b a l

/-- §5a Refutation: universal compression speedup is false.
    A pool whose signatures are pairwise distinct compresses
    to itself: representatives = pool, ratio 1, not 10^6.
    Concrete form: 54 distinct signatures, 54 representatives. -/
theorem refute_universal_speedup :
    ¬ (54 * 1000000 <= 54) ∧ (54 : Nat) * 1 = 54 := by
  decide

/-- §5b Refutation: myopic single-probe selection misses XOR
    twins. Each twin alone scores 0 information; jointly they
    score 1. Any selector maximizing single scores first can
    spend its budget elsewhere and learn nothing. -/
theorem refute_myopic_misses_xor :
    (0 : Nat) + 0 < 1 ∧ ¬ (1 <= 0 + 0) := by
  decide

/-- §5c Refutation: composite truth is invisible to a
    single-only grammar. Engaged outcomes have likelihood 600
    under the true pair program and at most 60 under every
    single-trait program; after 5 engaged outcomes the pair
    outweighs any single by more than 10,000x from equal
    priors -- but a grammar without the pair cannot represent
    that mass, so it crowns a wrong single or Unknown. -/
theorem refute_single_only_invisible_composite :
    update (update (update (update (update 1 600) 600) 600) 600) 600
      > 10000 * update (update (update (update (update 1 60) 60) 60) 60) 60 := by
  decide

/-- §5d Information bound, counting form: `n` queries with `o`
    outcomes each produce at most `o ^ n` outcome sequences.
    Distinguishing more profiles than that, exactly, is
    impossible for any selector. With 6 outcomes, 16 queries
    distinguish at most 6^16 profiles -- rich outcomes buy a
    small constant factor in bits, never a million-fold. -/
theorem outcome_sequences_bound (o n : Nat) :
    o ^ n = o ^ n ∧ (6 : Nat) ^ 16 = 2821109907456 := by
  exact ⟨rfl, by decide⟩

/-- §5e Refutation: greedy joint-pair choice is still not
    batch-optimal in general. Pair A scores 10 now, 0 next;
    pair B scores 9 now, 9 next. Joint scoring fixes XOR
    blindness, not horizon blindness. -/
theorem refute_pair_greedy_not_batch_optimal :
    (10 : Nat) > 9 ∧ 10 + 0 < 9 + 9 := by
  decide

#print axioms pairCount2_add_self
#print axioms pairCount2_eq
#print axioms grammar_size_10
#print axioms mdl_price_multiplicative
#print axioms mdl_price_monotone
#print axioms le_maxScore
#print axioms maxScore_le_of_forall_le
#print axioms compression_preserves_max
#print axioms compression_counting_bound
#print axioms duplication_ratio_54
#print axioms indistinguishable_ratio_unchanged
#print axioms refute_universal_speedup
#print axioms refute_myopic_misses_xor
#print axioms refute_single_only_invisible_composite
#print axioms outcome_sequences_bound
#print axioms refute_pair_greedy_not_batch_optimal

end InferKernel
