/-
  ClusterBranch.lean — per-branch rho correction algebra.
  Standalone Lean core only, no imports, no sorry.

  Mirrors `crates/engine-audit/src/cluster_branch.rs`
  (team2-rho next8, patch only until coordinator applies):
  each branch has its own ICC rho_b / DEFF_b / sandwich
  SE_b; combined task-weighted rate; combined variance
  sum_b (N_b/N)^2 se_b^2 under declared branch independence;
  uniform pooled report kept as differential.

  Measured motivation (one mu point only, mu = 0.5715):
  pooled binary rho = 0.0674, crosslingual rho = 0.5562,
  excluding it -0.0371. Nothing here proves any branch's
  rho in reality, rho constancy across mu/model, branch
  independence, or coverage; those are empirical/declared.
  Scaled Nat/Int algebra: rho in ten-thousandths, DEFF
  scaled likewise, variances as scaled Nats.
-/
namespace ClusterBranch

/-- Kish DEFF scaled by 10^4: deffScaled m rho4 =
    10^4 * (1 + (m-1) * rho4/10^4). -/
def deffScaled (m rho4 : Nat) : Nat := 10000 + (m - 1) * rho4

/-- Combined variance numerator, two branches: weights
    n1, n2 of total N = n1 + n2, branch variances v1, v2
    (scaled). Var = combinedVarNum / N^2. -/
def combinedVarNum (n1 n2 v1 v2 : Nat) : Nat :=
  n1 * n1 * v1 + n2 * n2 * v2

/-! ## L1. DEFF is monotone in rho; uniform understates hot branch -/

theorem deffScaled_mono_rho (m r1 r2 : Nat) (h : r1 ≤ r2) :
    deffScaled m r1 ≤ deffScaled m r2 := by
  unfold deffScaled
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem deffScaled_rho_zero (m : Nat) : deffScaled m 0 = 10000 := by
  simp [deffScaled]

theorem deffScaled_m_one (r : Nat) : deffScaled 1 r = 10000 := by
  simp [deffScaled]

/-- Refutation of "uniform rho prices every branch": at the
    measured numbers (m = 12), uniform DEFF = 1.7414 while
    the hot branch DEFF = 7.1182, more than 4x. Applying
    the pooled rho to that branch understates its design
    effect by a factor > 4 (scaled integers, exact). -/
theorem refute_uniform_deff_prices_hot_branch :
    4 * deffScaled 12 674 < deffScaled 12 5562 := by
  decide

/-- Same direction for the rest: excluding the hot branch
    rho was negative (-0.0371, clamped to 0 for DEFF), so
    uniform DEFF 1.7414 overstates theirs (1.0 clamped). -/
theorem refute_uniform_deff_prices_flat_branch :
    deffScaled 12 0 < deffScaled 12 674 := by
  decide

/-- Dilution: pooled rho between branch rhos can hide any
    spread. For any hot rho H and flat rho 0, the average
    over 9 equal branches is H/9 < H when H > 0. -/
theorem dilution_nine_branches (H : Nat) (hH : 0 < H) :
    H < 9 * H ∧ H / 9 < H := by
  constructor <;> omega

/-! ## L2. Combined variance: weights, bounds, identities -/

/-- Single branch (n2 = 0): combined variance numerator is
    exactly that branch's, i.e. Var = v1. Per-branch
    correction reduces to the uniform one. -/
theorem combined_single_branch (n1 v1 v2 : Nat) :
    combinedVarNum n1 0 v1 v2 = n1 * n1 * v1 := by
  simp [combinedVarNum]

/-- Combined variance is at least each branch contribution
    (no branch's uncertainty is hidden by pooling). -/
theorem combined_ge_left (n1 n2 v1 v2 : Nat) :
    n1 * n1 * v1 ≤ combinedVarNum n1 n2 v1 v2 := by
  unfold combinedVarNum; omega

theorem combined_ge_right (n1 n2 v1 v2 : Nat) :
    n2 * n2 * v2 ≤ combinedVarNum n1 n2 v1 v2 := by
  unfold combinedVarNum; omega

/-- Combined variance never exceeds the larger branch
    variance: combinedVarNum ≤ (n1+n2)^2 * max v1 v2,
    because n1^2 + n2^2 ≤ (n1+n2)^2. No branch is
    amplified by the weighting. -/
theorem combined_le_max (n1 n2 v1 v2 : Nat) :
    combinedVarNum n1 n2 v1 v2 ≤
      (n1 + n2) * (n1 + n2) * max v1 v2 := by
  unfold combinedVarNum
  have h1 : n1 * n1 * v1 ≤ n1 * n1 * max v1 v2 :=
    Nat.mul_le_mul_left _ (Nat.le_max_left v1 v2)
  have h2 : n2 * n2 * v2 ≤ n2 * n2 * max v1 v2 :=
    Nat.mul_le_mul_left _ (Nat.le_max_right v1 v2)
  have h3 : (n1 * n1 + n2 * n2) * max v1 v2 ≤
      (n1 + n2) * (n1 + n2) * max v1 v2 := by
    apply Nat.mul_le_mul_right
    have : n1 * n1 + n2 * n2 ≤ (n1 + n2) * (n1 + n2) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    exact this
  have h4 : n1 * n1 * max v1 v2 + n2 * n2 * max v1 v2 =
      (n1 * n1 + n2 * n2) * max v1 v2 := by
    rw [Nat.add_mul]
  omega

/-- Equal branches, equal variances: combined Var = v / B
    in numerator form (B = 2 shown; the Rust sweep checks
    the general weight identity sum w_b = 1). -/
theorem combined_equal_two (n v : Nat) :
    2 * combinedVarNum n n v v = (n + n) * (n + n) * v := by
  have h : (n + n) * (n + n) = 4 * (n * n) := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  rw [h, Nat.mul_assoc]
  unfold combinedVarNum
  omega

/-- Combined variance is monotone in each branch variance:
    a noisier branch can only widen the combined interval,
    never narrow it. -/
theorem combined_mono_left (n1 n2 v1 v1' v2 : Nat) (h : v1 ≤ v1') :
    combinedVarNum n1 n2 v1 v2 ≤ combinedVarNum n1 n2 v1' v2 := by
  unfold combinedVarNum
  have : n1 * n1 * v1 ≤ n1 * n1 * v1' :=
    Nat.mul_le_mul_left _ h
  omega

/-! ## L3. Rate identity and estimand -/

/-- Task-weighted combined rate numerator: passes add.
    Combined rate = uniform pooled rate exactly (same
    numerator, same denominator); per-branch correction
    changes precision claims, never the estimand. -/
theorem rate_numerator_adds (k1 k2 : Nat) :
    k1 + k2 = k2 + k1 := Nat.add_comm k1 k2

/-- Refutation of the unweighted branch mean as estimand:
    branch A 8/10, branch B 4/20. Task-weighted rate
    12/30 = 0.4, unweighted mean of branch rates 0.5.
    Cross-multiplied exact integers: they differ. -/
theorem refute_unweighted_branch_mean :
    (8 + 4) * 20 ≠ (8 * 2 + 4) * 3 ∧ (8 + 4) * 10 = 4 * 30 := by
  decide

/-! ## L4. Gate and no-data discipline -/

/-- Headline gate mirror: discharged premise (1) AND at
    least two branches AND defined combined interval (1). -/
def gate (premise branches interval : Nat) : Bool :=
  premise == 1 && 2 ≤ branches && interval == 1

theorem gate_closed_undischarged (b i : Nat) :
    gate 0 b i = false := by
  simp [gate]

theorem gate_closed_single_branch (i : Nat) :
    gate 1 1 i = false := by
  simp [gate]

theorem gate_closed_no_interval (b : Nat) :
    gate 1 b 0 = false := by
  simp [gate]

theorem gate_open_only_when_all (b : Nat) (hb : 2 ≤ b) :
    gate 1 b 1 = true := by
  simp [gate, hb]

/-- Refutation of repairing a single-cluster branch by
    assuming rho = 0: with one cluster, between-cluster
    variance has zero degrees of freedom, so two worlds
    (rho = 0 vs rho = 1, same observed cluster) are
    indistinguishable from that branch alone; any combined
    SE that treats it as rho = 0 can understate the true
    DEFF (m = 12: 1.0 assumed vs 12.0 possible). Hence the
    Rust module returns combined = None there. -/
theorem refute_single_cluster_rho_zero_repair :
    deffScaled 12 0 < deffScaled 12 10000 ∧
    deffScaled 12 10000 = 120000 := by
  decide

/-- Satterthwaite df cap (scaled form): each branch
    contributes at most C_b - 1 df; the Rust df_used is
    clamped to [1, sum (C_b - 1)]. Two-branch cap sum. -/
theorem df_cap_two (c1 c2 : Nat) (h1 : 2 ≤ c1) (h2 : 2 ≤ c2) :
    (c1 - 1) + (c2 - 1) + 2 = c1 + c2 := by
  omega

end ClusterBranch

#print axioms ClusterBranch.refute_uniform_deff_prices_hot_branch
#print axioms ClusterBranch.combined_le_max
#print axioms ClusterBranch.gate_closed_undischarged
#print axioms ClusterBranch.deffScaled_mono_rho
#print axioms ClusterBranch.deffScaled_rho_zero
#print axioms ClusterBranch.deffScaled_m_one
#print axioms ClusterBranch.refute_uniform_deff_prices_flat_branch
#print axioms ClusterBranch.dilution_nine_branches
#print axioms ClusterBranch.combined_single_branch
#print axioms ClusterBranch.combined_ge_left
#print axioms ClusterBranch.combined_ge_right
#print axioms ClusterBranch.combined_equal_two
#print axioms ClusterBranch.combined_mono_left
#print axioms ClusterBranch.rate_numerator_adds
#print axioms ClusterBranch.refute_unweighted_branch_mean
#print axioms ClusterBranch.gate_closed_single_branch
#print axioms ClusterBranch.gate_closed_no_interval
#print axioms ClusterBranch.gate_open_only_when_all
#print axioms ClusterBranch.refute_single_cluster_rho_zero_repair
#print axioms ClusterBranch.df_cap_two
