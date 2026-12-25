/-
  ClusterRobust.lean — ICC / design effect / effective sample size,
  finite algebraic core. Standalone Lean 4.36.0, core only, no sorry.

  Literature: Kish (1965) design effect DEFF = 1 + (m-1)rho;
  cluster-robust / cluster-mean inference (Liang-Zeger GEE sandwich;
  Cameron-Miller cluster-robust review). Applied here to Mizan: tasks
  grouped in families (clusters), m tasks per family, C families.

  Scope, stated honestly. Scaled Nat/Int algebra conditional on
  equicorrelated second moments: each task variance sigma2 (scaled S),
  within-cluster covariance c, between-cluster covariance 0, rho = r/D
  with D*c = r*S. Var(mean) = varNum / (C*m)^2 where
  varNum = C*m*S + C*m*(m-1)*c. Nothing here proves Mizan families have
  any particular rho; that is empirical and unmeasured in this round.
  Refutations of absolute forms are included (L5).

  Integrated into the product 2026-12-24 (next5 team2):
  `crates/engine-audit/src/cluster.rs` (ANOVA ICC, Kish DEFF,
  n_eff, task-weighted sandwich SE, cluster-t interval) wired
  diagnostic-only into analysis reporting, headline gate
  closed. L6 mirrors that Rust gate/clamping arithmetic.
  Correspondence is tested (Rust tests + differential fuzz),
  not extracted; f64/t-quantiles are not modelled here.
-/
namespace ClusterRobust

/-- Numerator of Var(sum of outcomes); Var(mean) = varNum / (C*m)^2. -/
def varNum (C m S c : Nat) : Nat := C * m * S + C * m * (m - 1) * c

/-- DEFF numerator: DEFF = deffNum / D where rho = r / D. -/
def deffNum (m r D : Nat) : Nat := D + (m - 1) * r

/-! ## L1. Pair counting: where the (m-1) comes from -/

/-- Ordered pairs split into diagonal, within-cluster off-diagonal, and
    between-cluster. Only the first two carry variance/covariance. -/
theorem pair_count (C m : Nat) (hC : 1 ≤ C) (hm : 1 ≤ m) :
    (C * m) * (C * m) = C * m + C * m * (m - 1) + C * (C - 1) * m * m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, C = j + 1 := ⟨C - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  omega

/-! ## L2. Variance numerator special cases -/

theorem varNum_c_zero (C m S : Nat) : varNum C m S 0 = C * m * S := by
  simp [varNum]

/-- Perfect within-cluster correlation (c = S): Var(mean) = S / C.
    Extra tasks per family add nothing; only families count. -/
theorem varNum_perfect (C m S : Nat) (hm : 1 ≤ m) :
    varNum C m S S = C * m * m * S := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [varNum, Nat.add_sub_cancel]
  simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem varNum_mono_c (C m S c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    varNum C m S c₁ ≤ varNum C m S c₂ := by
  unfold varNum
  have : C * m * (m - 1) * c₁ ≤ C * m * (m - 1) * c₂ :=
    Nat.mul_le_mul_left _ h
  omega

theorem varNum_le_perfect (C m S c : Nat) (hm : 1 ≤ m) (hc : c ≤ S) :
    varNum C m S c ≤ C * m * m * S := by
  rw [← varNum_perfect C m S hm]
  exact varNum_mono_c C m S c S hc

/-! ## L3. DEFF identity and special cases -/

/-- The design-effect identity, cross-multiplied:
    D * Var(sum) = (naive Var(sum)) * deffNum, given D*c = r*S. -/
theorem varNum_deff (C m S c r D : Nat) (h : D * c = r * S) :
    D * varNum C m S c = C * m * S * deffNum m r D := by
  unfold varNum deffNum
  have h2 : D * (C * m * (m - 1) * c) = C * m * S * ((m - 1) * r) := by
    calc D * (C * m * (m - 1) * c) = C * m * (m - 1) * (D * c) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = C * m * (m - 1) * (r * S) := by rw [h]
      _ = C * m * S * ((m - 1) * r) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [Nat.mul_add, h2, Nat.mul_add]
  have h3 : D * (C * m * S) = C * m * S * D := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem deff_rho_zero (m D : Nat) : deffNum m 0 D = D := by
  simp [deffNum]

theorem deff_m_one (r D : Nat) : deffNum 1 r D = D := by
  simp [deffNum]

/-- rho = 1 (r = D): DEFF = m, so n_eff = C*m/m = C. -/
theorem deff_rho_one (m D : Nat) (hm : 1 ≤ m) : deffNum m D D = m * D := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold deffNum
  simp only [Nat.add_sub_cancel]
  have h2 : (k + 1) * D = D + k * D := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  omega

theorem deff_ge_one (m r D : Nat) : D ≤ deffNum m r D := by
  unfold deffNum; omega

/-- rho ≤ 1 implies DEFF ≤ m. -/
theorem deff_le_m (m r D : Nat) (hm : 1 ≤ m) (hr : r ≤ D) :
    deffNum m r D ≤ m * D := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold deffNum
  simp only [Nat.add_sub_cancel]
  have : k * r ≤ k * D := Nat.mul_le_mul_left k hr
  have h2 : (k + 1) * D = D + k * D := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  omega

theorem deff_mono_rho (m r₁ r₂ D : Nat) (h : r₁ ≤ r₂) :
    deffNum m r₁ D ≤ deffNum m r₂ D := by
  unfold deffNum
  have : (m - 1) * r₁ ≤ (m - 1) * r₂ := Nat.mul_le_mul_left _ h
  omega

theorem deff_mono_m (m₁ m₂ r D : Nat) (h : m₁ ≤ m₂) :
    deffNum m₁ r D ≤ deffNum m₂ r D := by
  unfold deffNum
  have : (m₁ - 1) * r ≤ (m₂ - 1) * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- Any rho > 0 with m > 1 strictly inflates variance vs naive. -/
theorem deff_gt_one (m r D : Nat) (hm : 1 < m) (hr : 0 < r) :
    D < deffNum m r D := by
  unfold deffNum
  have : 0 < (m - 1) * r := Nat.mul_pos (by omega) hr
  omega

/-! ## L4. Effective-n ceiling and allocation -/

/-- n_eff = C*m/DEFF ≤ C/rho, cross-multiplied (rho = r/D, r ≤ D):
    C*m*r ≤ C*deffNum. Adding tasks per family cannot push effective
    sample size past C/rho; only more families raise the ceiling. -/
theorem eff_ceiling (C m r D : Nat) (hm : 1 ≤ m) (hr : r ≤ D) :
    C * m * r ≤ C * deffNum m r D := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold deffNum
  simp only [Nat.add_sub_cancel]
  have h : C * r ≤ C * D := Nat.mul_le_mul_left C hr
  have h2 : C * (k + 1) * r = C * k * r + C * r := by
    simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  have h3 : C * (D + k * r) = C * D + C * k * r := by
    simp [Nat.mul_add, Nat.mul_assoc]
  omega

/-- n_eff ≤ N always (DEFF ≥ 1), cross-multiplied. -/
theorem eff_le_N (C m r D : Nat) : C * m * D ≤ C * m * deffNum m r D := by
  exact Nat.mul_le_mul_left _ (deff_ge_one m r D)

/-- Allocation: at fixed rho > 0, larger cluster size strictly larger
    DEFF. For fixed total N, more families / fewer tasks each wins. -/
theorem allocation_deff_strict (m₁ m₂ r D : Nat)
    (h1 : 1 ≤ m₁) (h2 : m₁ < m₂) (hr : 0 < r) :
    deffNum m₁ r D < deffNum m₂ r D := by
  unfold deffNum
  obtain ⟨k, rfl⟩ : ∃ k, m₁ = k + 1 := ⟨m₁ - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m₂ = k + 1 + (j + 1) := ⟨m₂ - k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e1 : k + 1 + (j + 1) - 1 = k + (j + 1) := by omega
  rw [e1, Nat.add_mul]
  have : 0 < (j + 1) * r := Nat.mul_pos (by omega) hr
  omega

/-! ## L5. Refutations of absolute forms -/

/-- REFUTATION: naive variance can understate by factor m.
    C=20, m=12, perfect correlation: true Var(sum) numerator 2880
    vs naive 240 — exactly 12x. "N=240 tasks" is really 20 units. -/
theorem refute_naive_perfect : varNum 20 12 1 1 = 12 * (20 * 12 * 1) := by
  decide

/-- REFUTATION: clustering does not always inflate. Antithetic /
    stratified within-cluster outcomes (rho = -1/(m-1), here m=12,
    scaled by 11) give DEFF = 0: cluster mean is constant. -/
theorem refute_always_inflates : (11 : Int) + 11 * (-1) = 0 := by decide

theorem refute_deff_ge_one_signed : (11 : Int) + 11 * (-1) < 11 := by decide

/-- REFUTATION: unweighted cluster mean ≠ task-weighted mean under
    informative cluster size. Clusters (m=4,p=0.8),(m=20,p=0.2):
    task mean 3/10, unweighted cluster mean 1/2 (cross-multiplied). -/
theorem refute_unweighted_cluster_mean : 3 * 2 < 1 * 10 ∧ (3 : Nat) * 10 ≠ 1 * 10 := by
  decide

/-- REFUTATION: rho > 0 alone does not inflate if m = 1
    (one task per family is just independent sampling). -/
theorem refute_rho_alone_inflates (r D : Nat) (_hr : 0 < r) :
    deffNum 1 r D = D := deff_m_one r D

/-- REFUTATION: between-cluster covariance (global shock: provider,
    prompt-format, day effects shared by all families) breaks the
    cluster correction too — true variance exceeds varNum whenever
    C > 1 and global covariance g > 0. Concrete C=20,m=12,S=1,c=0,g=1:
    global Var(sum) = 240 + (240^2-240) = 57600 >> 240. -/
theorem refute_global_shock : varNum 20 12 1 0 < 20 * 12 * 1 + ((20 * 12) * (20 * 12) - 20 * 12) * 1 := by
  decide

theorem global_shock_general (C m S c g : Nat) (hC : 1 < C) (hm : 1 ≤ m)
    (hg : 0 < g) :
    varNum C m S c < varNum C m S c + C * (C - 1) * m * m * g := by
  have h1 : 0 < C * (C - 1) * m * m * g := by
    apply Nat.mul_pos _ hg
    apply Nat.mul_pos _ (by omega : 0 < m)
    apply Nat.mul_pos _ (by omega : 0 < m)
    exact Nat.mul_pos (by omega) (by omega)
  omega

/-! ## L6. Rust-mirroring gate and clamping (cluster.rs) -/

/-- Headline gate mirror: discharged premise AND at least two
    clusters AND a defined interval. -/
def headlineGate (discharged : Bool) (C : Nat) (interval : Bool) : Bool :=
  discharged && decide (2 ≤ C) && interval

theorem gate_closed_declared (C : Nat) (interval : Bool) :
    headlineGate false C interval = false := by
  simp [headlineGate]

theorem gate_closed_one_cluster (discharged interval : Bool) :
    headlineGate discharged 1 interval = false := by
  simp [headlineGate]

theorem gate_closed_no_interval (discharged : Bool) (C : Nat) :
    headlineGate discharged C false = false := by
  simp [headlineGate]

theorem gate_open (C : Nat) (hC : 2 ≤ C) :
    headlineGate true C true = true := by
  simp [headlineGate, hC]

/-- Clamping rho to [0,1] (scaled: r to min r D) keeps
    1 ≤ DEFF: the Rust report never claims more precision
    than naive from a negative/noisy ICC estimate. -/
theorem deff_clamped_ge_one (m r D : Nat) :
    D ≤ deffNum m (min r D) D :=
  deff_ge_one m (min r D) D

theorem deff_clamped_le_m (m r D : Nat) (hm : 1 ≤ m) :
    deffNum m (min r D) D ≤ m * D :=
  deff_le_m m (min r D) D hm (Nat.min_le_right r D)

/-- Positive ICC with m > 1 strictly shrinks effective n
    below N (cross-multiplied strict form of eff_le_N). -/
theorem eff_strict_lt_N (C m r D : Nat) (hC : 0 < C) (hm : 1 < m)
    (hr : 0 < r) :
    C * m * D < C * m * deffNum m r D := by
  have h := deff_gt_one m r D hm hr
  have hpos : 0 < C * m := Nat.mul_pos hC (by omega)
  calc C * m * D < C * m * deffNum m r D :=
        (Nat.mul_lt_mul_left hpos).mpr h

/-- REFUTATION: a DEFF below 1 cannot be claimed from
    clamping either — clamped DEFF at m=12, rho estimate
    negative (scaled r clamped to 0) is exactly 1, not less.
    (True antithetic rho < 0 exists, refute_always_inflates;
    estimating it from noise is what is refused.) -/
theorem refute_clamped_deff_below_one : deffNum 12 0 11 = 11 := by
  decide

#print axioms pair_count
#print axioms varNum_perfect
#print axioms varNum_deff
#print axioms deff_rho_one
#print axioms deff_le_m
#print axioms eff_ceiling
#print axioms allocation_deff_strict
#print axioms refute_naive_perfect
#print axioms refute_always_inflates
#print axioms refute_unweighted_cluster_mean
#print axioms refute_global_shock
#print axioms global_shock_general
#print axioms gate_closed_declared
#print axioms gate_closed_one_cluster
#print axioms gate_closed_no_interval
#print axioms gate_open
#print axioms deff_clamped_ge_one
#print axioms deff_clamped_le_m
#print axioms eff_strict_lt_N
#print axioms refute_clamped_deff_below_one

end ClusterRobust
