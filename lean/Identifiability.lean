/-
  Identifiability.lean — integrated 2026-12-23 from Team 2, Mizan
  modern-math round (isolated original verified there; theorems unchanged).
  Mirror code + tests: crates/engine-audit/src/identifiability.rs
  (correspondence tested, not extracted; executed Rust = Lean is not
  claimed). Design criteria and registry mapping: docs/IDENTIFIABILITY.md.
  No sculpting leaf moves on this file: no leaf states these abstract
  sufficient conditions, and real branch loadings are unmeasured.
  Lean 4.36.0 core only, no Mathlib. No axioms beyond the standard ones
  (checked by lean/build.sh via #print axioms; sorryAx must be absent).

  MODEL (declared scope). A model under test has latent triple
    theta = (L, m, a)
  L = general capability, m = memorization/contamination component,
  a = shortcut component. A task with loading row (p, q, r) produces
  (noiseless) mean score  p*L + q*m + r*a.  Integers are a scaled grid;
  the linear algebra is over Z (hence also valid over Q/R for the
  implication directions proved here: contrast/determinant sufficiency
  and kernel/collinearity refutations).

  WHAT IS PROVED
  1. Kernel criterion: identifiable iff no nonzero latent direction is
     invisible to every task.
  2. Sufficient rank/loading conditions: existence of contrast weights
     (left inverse: row space contains a nonzero multiple of e_L, resp.
     e_m, e_a) recovers each component; for 3 tasks, det != 0 supplies
     such contrasts (Cramer/adjugate, all 9 identities proved).
     Triangular/anchor loadings with nonzero diagonal also suffice.
     L alone needs only the e_L contrast, not full rank.
  3. Refutations: unconditional identifiability is false; one task never
     identifies 3 latents; if the memorization (or shortcut) loading
     column is proportional to the capability column on every task, then
     L is not identifiable no matter how many such tasks are added;
     L-identifiable does not imply fully identifiable; equal total score
     with different L (mimic) exists.
  4. Le Cam two-point bound (count form) + hybrid/telescoping bound:
     errors e0+e1 >= T-D; if per-step count change <= d over n steps then
     n*d >= T-2E is necessary for both errors <= E. This is the linear
     hybrid bound; the sharper 1/delta^2 scaling is NOT proved here
     (it needs KL/Pinsker machinery); simulation measures it exactly.
  5. Fano counting core: exact identification of M latent combinations
     from outcomes in a set of size B requires M <= B (pigeonhole proved
     from scratch); n binary tasks give B = 2^n.
  6. Finite-sample exact separation is false under overlapping support:
     any decoder misclassifies some positive-weight outcome under one
     hypothesis; concrete 2-outcome instance with error >= 1 somewhere.
  7. Stability: contrast recovery amplifies bounded per-task noise by at
     most the sum of absolute contrast weights (interval form).

  WHAT IS NOT PROVED (declared gaps)
  - That real Mizan branches have any particular loading matrix, anchor
    task, contrast weights, noise bound, or per-task TV bound. Those are
    empirical premises about real models; no leaf of the 12 conditions /
    sculpting 28/73 is discharged by this file.
  - det = 0 => not identifiable over Q (standard linear algebra, not
    formalized; kernel criterion + collinearity are the formalized
    necessity directions), entropy-form Fano, KL/Pinsker bounds,
    asymptotics, nonlinear/interacting latent models.
-/

namespace Identifiability

/-- Latent triple (L, m, a) and loading row (p, q, r) share this type. -/
abbrev Triple := Int × Int × Int

/-- Noiseless mean score of a task with loading row on latent theta. -/
def dot (row theta : Triple) : Int :=
  row.1 * theta.1 + row.2.1 * theta.2.1 + row.2.2 * theta.2.2

/-- Full identifiability from a task list: equal scores on every task
    force all three latent components equal. -/
def Identifiable (tasks : List Triple) : Prop :=
  ∀ L m a L' m' a' : Int,
    (∀ row ∈ tasks, dot row (L, m, a) = dot row (L', m', a')) →
    L = L' ∧ m = m' ∧ a = a'

/-- L-identifiability: equal scores force capability equal (m, a may
    remain entangled). -/
def LIdentifiable (tasks : List Triple) : Prop :=
  ∀ L m a L' m' a' : Int,
    (∀ row ∈ tasks, dot row (L, m, a) = dot row (L', m', a')) → L = L'

/-- No nonzero latent direction is invisible to every task. -/
def KernelFree (tasks : List Triple) : Prop :=
  ∀ dL dm da : Int,
    (∀ row ∈ tasks, dot row (dL, dm, da) = 0) →
    dL = 0 ∧ dm = 0 ∧ da = 0

theorem mul_cancel_left_int {p x y : Int} (hp : p ≠ 0) (h : p * x = p * y) :
    x = y := by
  have h1 : p * (x - y) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hp
  · omega

theorem dot_zero_right (row : Triple) : dot row (0, 0, 0) = 0 := by
  simp [dot]

theorem dot_sub_components (row : Triple) (L m a L' m' a' : Int) :
    dot row (L - L', m - m', a - a')
      = dot row (L, m, a) - dot row (L', m', a') := by
  simp only [dot, Int.mul_sub]
  omega

theorem dot_add_components (row : Triple) (L m a L' m' a' : Int) :
    dot row (L + L', m + m', a + a')
      = dot row (L, m, a) + dot row (L', m', a') := by
  simp only [dot, Int.mul_add]
  omega

/-! ## 1. Kernel criterion -/

theorem kernelFree_of_identifiable {tasks : List Triple}
    (h : Identifiable tasks) : KernelFree tasks := by
  intro dL dm da hd
  have := h dL dm da 0 0 0 (fun row hr => by
    rw [hd row hr, dot_zero_right])
  exact this

theorem identifiable_of_kernelFree {tasks : List Triple}
    (h : KernelFree tasks) : Identifiable tasks := by
  intro L m a L' m' a' hobs
  have hk := h (L - L') (m - m') (a - a') (fun row hr => by
    rw [dot_sub_components, hobs row hr, Int.sub_self])
  obtain ⟨h1, h2, h3⟩ := hk
  exact ⟨by omega, by omega, by omega⟩

theorem kernel_iff_identifiable (tasks : List Triple) :
    KernelFree tasks ↔ Identifiable tasks :=
  ⟨identifiable_of_kernelFree, kernelFree_of_identifiable⟩

/-- A single invisible direction with nonzero L-component kills
    L-identifiability, for any task list, of any length. -/
theorem not_LIdentifiable_of_kernel_direction {tasks : List Triple}
    {dL dm da : Int} (hdL : dL ≠ 0)
    (hd : ∀ row ∈ tasks, dot row (dL, dm, da) = 0) :
    ¬ LIdentifiable tasks := by
  intro h
  have := h dL dm da 0 0 0 (fun row hr => by
    rw [hd row hr, dot_zero_right])
  exact hdL this

theorem not_identifiable_of_kernel_direction {tasks : List Triple}
    {dL dm da : Int} (hdL : dL ≠ 0 ∨ dm ≠ 0 ∨ da ≠ 0)
    (hd : ∀ row ∈ tasks, dot row (dL, dm, da) = 0) :
    ¬ Identifiable tasks := by
  intro h
  obtain ⟨h1, h2, h3⟩ := h dL dm da 0 0 0 (fun row hr => by
    rw [hd row hr, dot_zero_right])
  rcases hdL with hL | hm | ha
  · exact hL h1
  · exact hm h2
  · exact ha h3

/-! ## 2. Refutations: collinearity, one task, mimic, L-only vs full -/

/-- If the memorization loading is k times the capability loading on
    EVERY task (k ≠ 0), L is not identifiable: (k, -1, 0) is invisible.
    Adding more tasks of the same profile never helps. -/
theorem not_LIdentifiable_of_m_collinear {tasks : List Triple} {k : Int}
    (hk : k ≠ 0)
    (hcol : ∀ row ∈ tasks, row.2.1 = k * row.1) :
    ¬ LIdentifiable tasks := by
  apply not_LIdentifiable_of_kernel_direction (dL := k) (dm := -1) (da := 0) hk
  intro row hr
  have hc := hcol row hr
  simp only [dot]
  have hcomm : row.1 * k = k * row.1 := Int.mul_comm _ _
  omega

/-- Same for the shortcut column proportional to the capability column. -/
theorem not_LIdentifiable_of_a_collinear {tasks : List Triple} {k : Int}
    (hk : k ≠ 0)
    (hcol : ∀ row ∈ tasks, row.2.2 = k * row.1) :
    ¬ LIdentifiable tasks := by
  apply not_LIdentifiable_of_kernel_direction (dL := k) (dm := 0) (da := -1) hk
  intro row hr
  have hc := hcol row hr
  simp only [dot]
  have hcomm : row.1 * k = k * row.1 := Int.mul_comm _ _
  omega

/-- If no task loads on capability at all, L is invisible. -/
theorem not_LIdentifiable_of_no_L_loading {tasks : List Triple}
    (hcol : ∀ row ∈ tasks, row.1 = 0) :
    ¬ LIdentifiable tasks := by
  apply not_LIdentifiable_of_kernel_direction (dL := 1) (dm := 0) (da := 0) (by decide : (1 : Int) ≠ 0)
  intro row hr
  have hc := hcol row hr
  simp only [dot]
  omega

/-- One task (one scalar score) never identifies three latents,
    whatever its loadings. -/
theorem single_task_not_identifiable (p q r : Int) :
    ¬ Identifiable [(p, q, r)] := by
  by_cases hpq : p = 0 ∧ q = 0
  · -- L direction (1,0,0) is invisible whatever r is
    apply not_identifiable_of_kernel_direction (dL := 1) (dm := 0) (da := 0)
      (Or.inl (by decide : (1 : Int) ≠ 0))
    intro row hrow
    simp only [List.mem_singleton] at hrow
    subst hrow
    simp [dot, hpq.1, hpq.2]
  · -- direction (q, -p, 0) is invisible and nonzero
    have hne : q ≠ 0 ∨ -p ≠ 0 := by
      by_cases hq : q = 0
      · right
        intro hp
        apply hpq
        constructor <;> omega
      · left; exact hq
    apply not_identifiable_of_kernel_direction (dL := q) (dm := -p) (da := 0)
      (match hne with
       | Or.inl hq => Or.inl hq
       | Or.inr hp => Or.inr (Or.inl hp))
    intro row hrow
    simp only [List.mem_singleton] at hrow
    subst hrow
    simp only [dot]
    have hcomm : p * q = q * p := Int.mul_comm _ _
    have hneg : q * (-p) = -(q * p) := by simp [Int.mul_neg]
    omega

/-- Unconditional identifiability is false. -/
theorem unconditional_identifiability_false :
    ∃ tasks : List Triple, ¬ Identifiable tasks :=
  ⟨[(1, 1, 1)], single_task_not_identifiable 1 1 1⟩

/-- Mimic: same total score, capability 0 vs 20, compensated by
    memorization + shortcut. A scalar headline cannot separate them. -/
theorem mimic_same_score :
    dot (1, 1, 1) (0, 10, 10) = dot (1, 1, 1) (20, 0, 0)
    ∧ (0 : Int) ≠ 20 := by decide

/-- L-identifiable but not fully identifiable: anchor task for L,
    m and a only ever appear as m + a. Full rank is sufficient for L
    but not necessary; the e_L contrast is the exact requirement
    in the contrast theorem below. -/
theorem L_identifiable_not_full_example :
    LIdentifiable [(1, 0, 0), (0, 1, 1), (0, 2, 2)]
    ∧ ¬ Identifiable [(1, 0, 0), (0, 1, 1), (0, 2, 2)] := by
  constructor
  · intro L m a L' m' a' hobs
    have h1 := hobs (1, 0, 0) (by simp)
    simp [dot] at h1
    omega
  · intro h
    obtain ⟨-, hm, -⟩ := h 0 1 0 0 0 1 (by
      intro row hrow
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hrow
      rcases hrow with rfl | rfl | rfl <;> decide)
    exact absurd hm (by decide)

/-! ## 3. Sufficient conditions: contrasts (left inverse / rank),
    determinant, triangular anchors -/

/-- Contrast recovery of L: weights w whose loading combination is
    (t, 0, 0) — row space contains t·e_L — recover t·L from scores.
    Rows are (a,b,c), (d,e,f), (g,h,i); scores y1,y2,y3 are the dots. -/
theorem contrast_recovery_L
    (w1 w2 w3 a b c d e f g h i L m s t : Int)
    (hL : w1 * a + w2 * d + w3 * g = t)
    (hm : w1 * b + w2 * e + w3 * h = 0)
    (hs : w1 * c + w2 * f + w3 * i = 0) :
    w1 * (a * L + b * m + c * s) + w2 * (d * L + e * m + f * s)
      + w3 * (g * L + h * m + i * s) = t * L := by
  have hL' : (w1 * a) * L + (w2 * d) * L + (w3 * g) * L = t * L := by
    have hc := congrArg (fun u => u * L) hL
    simp only [Int.add_mul] at hc
    omega
  have hm' : (w1 * b) * m + (w2 * e) * m + (w3 * h) * m = 0 := by
    have hc := congrArg (fun u => u * m) hm
    simp only [Int.add_mul, Int.zero_mul] at hc
    omega
  have hs' : (w1 * c) * s + (w2 * f) * s + (w3 * i) * s = 0 := by
    have hc := congrArg (fun u => u * s) hs
    simp only [Int.add_mul, Int.zero_mul] at hc
    omega
  simp only [Int.mul_add, ← Int.mul_assoc]
  omega

theorem contrast_recovery_m
    (w1 w2 w3 a b c d e f g h i L m s t : Int)
    (hL : w1 * a + w2 * d + w3 * g = 0)
    (hm : w1 * b + w2 * e + w3 * h = t)
    (hs : w1 * c + w2 * f + w3 * i = 0) :
    w1 * (a * L + b * m + c * s) + w2 * (d * L + e * m + f * s)
      + w3 * (g * L + h * m + i * s) = t * m := by
  have hL' : (w1 * a) * L + (w2 * d) * L + (w3 * g) * L = 0 := by
    have hc := congrArg (fun u => u * L) hL
    simp only [Int.add_mul, Int.zero_mul] at hc
    omega
  have hm' : (w1 * b) * m + (w2 * e) * m + (w3 * h) * m = t * m := by
    have hc := congrArg (fun u => u * m) hm
    simp only [Int.add_mul] at hc
    omega
  have hs' : (w1 * c) * s + (w2 * f) * s + (w3 * i) * s = 0 := by
    have hc := congrArg (fun u => u * s) hs
    simp only [Int.add_mul, Int.zero_mul] at hc
    omega
  simp only [Int.mul_add, ← Int.mul_assoc]
  omega

theorem contrast_recovery_a
    (w1 w2 w3 a b c d e f g h i L m s t : Int)
    (hL : w1 * a + w2 * d + w3 * g = 0)
    (hm : w1 * b + w2 * e + w3 * h = 0)
    (hs : w1 * c + w2 * f + w3 * i = t) :
    w1 * (a * L + b * m + c * s) + w2 * (d * L + e * m + f * s)
      + w3 * (g * L + h * m + i * s) = t * s := by
  have hL' : (w1 * a) * L + (w2 * d) * L + (w3 * g) * L = 0 := by
    have hc := congrArg (fun u => u * L) hL
    simp only [Int.add_mul, Int.zero_mul] at hc
    omega
  have hm' : (w1 * b) * m + (w2 * e) * m + (w3 * h) * m = 0 := by
    have hc := congrArg (fun u => u * m) hm
    simp only [Int.add_mul, Int.zero_mul] at hc
    omega
  have hs' : (w1 * c) * s + (w2 * f) * s + (w3 * i) * s = t * s := by
    have hc := congrArg (fun u => u * s) hs
    simp only [Int.add_mul] at hc
    omega
  simp only [Int.mul_add, ← Int.mul_assoc]
  omega

/-- L-identifiability from a single e_L contrast (scale t ≠ 0).
    No condition on m/a separability is needed. -/
theorem LIdentifiable_of_contrast
    (w1 w2 w3 a b c d e f g h i t : Int) (ht : t ≠ 0)
    (hL : w1 * a + w2 * d + w3 * g = t)
    (hm : w1 * b + w2 * e + w3 * h = 0)
    (hs : w1 * c + w2 * f + w3 * i = 0) :
    LIdentifiable [(a, b, c), (d, e, f), (g, h, i)] := by
  intro L m s L' m' s' hobs
  have y1 := hobs (a, b, c) (by simp)
  have y2 := hobs (d, e, f) (by simp)
  have y3 := hobs (g, h, i) (by simp)
  simp only [dot] at y1 y2 y3
  have r1 := contrast_recovery_L w1 w2 w3 a b c d e f g h i L m s t hL hm hs
  have r2 := contrast_recovery_L w1 w2 w3 a b c d e f g h i L' m' s' t hL hm hs
  have wy1 := congrArg (fun u => w1 * u) y1
  have wy2 := congrArg (fun u => w2 * u) y2
  have wy3 := congrArg (fun u => w3 * u) y3
  apply mul_cancel_left_int ht
  omega

/-- Full identifiability from three contrasts with common scale t ≠ 0
    (left-inverse / rank-3 condition in dual form). -/
theorem identifiable_of_contrasts
    (v1 v2 v3 w1 w2 w3 u1 u2 u3 a b c d e f g h i t : Int) (ht : t ≠ 0)
    (hvL : v1 * a + v2 * d + v3 * g = t)
    (hvm : v1 * b + v2 * e + v3 * h = 0)
    (hvs : v1 * c + v2 * f + v3 * i = 0)
    (hwL : w1 * a + w2 * d + w3 * g = 0)
    (hwm : w1 * b + w2 * e + w3 * h = t)
    (hws : w1 * c + w2 * f + w3 * i = 0)
    (huL : u1 * a + u2 * d + u3 * g = 0)
    (hum : u1 * b + u2 * e + u3 * h = 0)
    (hus : u1 * c + u2 * f + u3 * i = t) :
    Identifiable [(a, b, c), (d, e, f), (g, h, i)] := by
  intro L m s L' m' s' hobs
  have y1 := hobs (a, b, c) (by simp)
  have y2 := hobs (d, e, f) (by simp)
  have y3 := hobs (g, h, i) (by simp)
  simp only [dot] at y1 y2 y3
  have rL := contrast_recovery_L v1 v2 v3 a b c d e f g h i L m s t hvL hvm hvs
  have rL' := contrast_recovery_L v1 v2 v3 a b c d e f g h i L' m' s' t hvL hvm hvs
  have rm := contrast_recovery_m w1 w2 w3 a b c d e f g h i L m s t hwL hwm hws
  have rm' := contrast_recovery_m w1 w2 w3 a b c d e f g h i L' m' s' t hwL hwm hws
  have ra := contrast_recovery_a u1 u2 u3 a b c d e f g h i L m s t huL hum hus
  have ra' := contrast_recovery_a u1 u2 u3 a b c d e f g h i L' m' s' t huL hum hus
  have vy1 := congrArg (fun u => v1 * u) y1
  have vy2 := congrArg (fun u => v2 * u) y2
  have vy3 := congrArg (fun u => v3 * u) y3
  have wy1 := congrArg (fun u => w1 * u) y1
  have wy2 := congrArg (fun u => w2 * u) y2
  have wy3 := congrArg (fun u => w3 * u) y3
  have uy1 := congrArg (fun u => u1 * u) y1
  have uy2 := congrArg (fun u => u2 * u) y2
  have uy3 := congrArg (fun u => u3 * u) y3
  refine ⟨mul_cancel_left_int ht (by omega),
          mul_cancel_left_int ht (by omega),
          mul_cancel_left_int ht (by omega)⟩

/-- Triangular/anchor loadings with nonzero diagonal identify all
    three latents: task 1 loads only on L, task 2 on L,m, task 3 on
    all. This is the design pattern of a pure-capability anchor plus
    progressively contaminated tasks. -/
theorem triangular_identifiable
    (p q s t u v : Int) (hp : p ≠ 0) (hs : s ≠ 0) (hv : v ≠ 0) :
    Identifiable [(p, 0, 0), (q, s, 0), (t, u, v)] := by
  intro L m a L' m' a' hobs
  have y1 := hobs (p, 0, 0) (by simp)
  have y2 := hobs (q, s, 0) (by simp)
  have y3 := hobs (t, u, v) (by simp)
  simp only [dot] at y1 y2 y3
  have hL : L = L' := mul_cancel_left_int hp (by omega)
  subst hL
  have hm : m = m' := mul_cancel_left_int hs (by omega)
  subst hm
  have ha : a = a' := mul_cancel_left_int hv (by omega)
  exact ⟨rfl, rfl, ha⟩

/-- Concrete anchor design used in the simulation. -/
theorem anchor_identifiable :
    Identifiable [(1, 0, 0), (1, 1, 0), (1, 1, 1)] :=
  triangular_identifiable 1 1 1 1 1 1 (by decide) (by decide) (by decide)

/- Rank condition, determinant form: 3 tasks whose loading matrix has
    nonzero determinant identify (L, m, a). The contrasts are the
    adjugate rows; all 9 adjugate identities are proved below. -/

/-- Determinant of the 3x3 loading matrix with rows (a,b,c),(d,e,f),(g,h,i). -/
def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

theorem adjugate_L_L (a b c d e f g h i : Int) :
    (e * i - f * h) * a + (c * h - b * i) * d + (b * f - c * e) * g = det3 a b c d e f g h i := by
  simp only [det3, Int.sub_mul, Int.mul_sub]
  have k1 : (e * i) * a = (a * e) * i := by ac_rfl
  have k2 : (f * h) * a = (a * f) * h := by ac_rfl
  have k3 : (c * h) * d = (c * d) * h := by ac_rfl
  have k4 : (b * i) * d = (b * d) * i := by ac_rfl
  have k5 : (b * f) * g = (b * f) * g := by ac_rfl
  have k6 : (c * e) * g = (c * e) * g := by ac_rfl
  have k7 : a * (e * i) = (a * e) * i := by ac_rfl
  have k8 : a * (f * h) = (a * f) * h := by ac_rfl
  have k9 : b * (d * i) = (b * d) * i := by ac_rfl
  have k10 : b * (f * g) = (b * f) * g := by ac_rfl
  have k11 : c * (d * h) = (c * d) * h := by ac_rfl
  have k12 : c * (e * g) = (c * e) * g := by ac_rfl
  omega

theorem adjugate_L_m (a b c d e f g h i : Int) :
    (e * i - f * h) * b + (c * h - b * i) * e + (b * f - c * e) * h = 0 := by
  simp only [Int.sub_mul]
  have k1 : (e * i) * b = (b * e) * i := by ac_rfl
  have k2 : (f * h) * b = (b * f) * h := by ac_rfl
  have k3 : (c * h) * e = (c * e) * h := by ac_rfl
  have k4 : (b * i) * e = (b * e) * i := by ac_rfl
  have k5 : (b * f) * h = (b * f) * h := by ac_rfl
  have k6 : (c * e) * h = (c * e) * h := by ac_rfl
  omega

theorem adjugate_L_a (a b c d e f g h i : Int) :
    (e * i - f * h) * c + (c * h - b * i) * f + (b * f - c * e) * i = 0 := by
  simp only [Int.sub_mul]
  have k1 : (e * i) * c = (c * e) * i := by ac_rfl
  have k2 : (f * h) * c = (c * f) * h := by ac_rfl
  have k3 : (c * h) * f = (c * f) * h := by ac_rfl
  have k4 : (b * i) * f = (b * f) * i := by ac_rfl
  have k5 : (b * f) * i = (b * f) * i := by ac_rfl
  have k6 : (c * e) * i = (c * e) * i := by ac_rfl
  omega

theorem adjugate_m_L (a b c d e f g h i : Int) :
    (f * g - d * i) * a + (a * i - c * g) * d + (c * d - a * f) * g = 0 := by
  simp only [Int.sub_mul]
  have k1 : (f * g) * a = (a * f) * g := by ac_rfl
  have k2 : (d * i) * a = (a * d) * i := by ac_rfl
  have k3 : (a * i) * d = (a * d) * i := by ac_rfl
  have k4 : (c * g) * d = (c * d) * g := by ac_rfl
  have k5 : (c * d) * g = (c * d) * g := by ac_rfl
  have k6 : (a * f) * g = (a * f) * g := by ac_rfl
  omega

theorem adjugate_m_m (a b c d e f g h i : Int) :
    (f * g - d * i) * b + (a * i - c * g) * e + (c * d - a * f) * h = det3 a b c d e f g h i := by
  simp only [det3, Int.sub_mul, Int.mul_sub]
  have k1 : (f * g) * b = (b * f) * g := by ac_rfl
  have k2 : (d * i) * b = (b * d) * i := by ac_rfl
  have k3 : (a * i) * e = (a * e) * i := by ac_rfl
  have k4 : (c * g) * e = (c * e) * g := by ac_rfl
  have k5 : (c * d) * h = (c * d) * h := by ac_rfl
  have k6 : (a * f) * h = (a * f) * h := by ac_rfl
  have k7 : a * (e * i) = (a * e) * i := by ac_rfl
  have k8 : a * (f * h) = (a * f) * h := by ac_rfl
  have k9 : b * (d * i) = (b * d) * i := by ac_rfl
  have k10 : b * (f * g) = (b * f) * g := by ac_rfl
  have k11 : c * (d * h) = (c * d) * h := by ac_rfl
  have k12 : c * (e * g) = (c * e) * g := by ac_rfl
  omega

theorem adjugate_m_a (a b c d e f g h i : Int) :
    (f * g - d * i) * c + (a * i - c * g) * f + (c * d - a * f) * i = 0 := by
  simp only [Int.sub_mul]
  have k1 : (f * g) * c = (c * f) * g := by ac_rfl
  have k2 : (d * i) * c = (c * d) * i := by ac_rfl
  have k3 : (a * i) * f = (a * f) * i := by ac_rfl
  have k4 : (c * g) * f = (c * f) * g := by ac_rfl
  have k5 : (c * d) * i = (c * d) * i := by ac_rfl
  have k6 : (a * f) * i = (a * f) * i := by ac_rfl
  omega

theorem adjugate_a_L (a b c d e f g h i : Int) :
    (d * h - e * g) * a + (b * g - a * h) * d + (a * e - b * d) * g = 0 := by
  simp only [Int.sub_mul]
  have k1 : (d * h) * a = (a * d) * h := by ac_rfl
  have k2 : (e * g) * a = (a * e) * g := by ac_rfl
  have k3 : (b * g) * d = (b * d) * g := by ac_rfl
  have k4 : (a * h) * d = (a * d) * h := by ac_rfl
  have k5 : (a * e) * g = (a * e) * g := by ac_rfl
  have k6 : (b * d) * g = (b * d) * g := by ac_rfl
  omega

theorem adjugate_a_m (a b c d e f g h i : Int) :
    (d * h - e * g) * b + (b * g - a * h) * e + (a * e - b * d) * h = 0 := by
  simp only [Int.sub_mul]
  have k1 : (d * h) * b = (b * d) * h := by ac_rfl
  have k2 : (e * g) * b = (b * e) * g := by ac_rfl
  have k3 : (b * g) * e = (b * e) * g := by ac_rfl
  have k4 : (a * h) * e = (a * e) * h := by ac_rfl
  have k5 : (a * e) * h = (a * e) * h := by ac_rfl
  have k6 : (b * d) * h = (b * d) * h := by ac_rfl
  omega

theorem adjugate_a_a (a b c d e f g h i : Int) :
    (d * h - e * g) * c + (b * g - a * h) * f + (a * e - b * d) * i = det3 a b c d e f g h i := by
  simp only [det3, Int.sub_mul, Int.mul_sub]
  have k1 : (d * h) * c = (c * d) * h := by ac_rfl
  have k2 : (e * g) * c = (c * e) * g := by ac_rfl
  have k3 : (b * g) * f = (b * f) * g := by ac_rfl
  have k4 : (a * h) * f = (a * f) * h := by ac_rfl
  have k5 : (a * e) * i = (a * e) * i := by ac_rfl
  have k6 : (b * d) * i = (b * d) * i := by ac_rfl
  have k7 : a * (e * i) = (a * e) * i := by ac_rfl
  have k8 : a * (f * h) = (a * f) * h := by ac_rfl
  have k9 : b * (d * i) = (b * d) * i := by ac_rfl
  have k10 : b * (f * g) = (b * f) * g := by ac_rfl
  have k11 : c * (d * h) = (c * d) * h := by ac_rfl
  have k12 : c * (e * g) = (c * e) * g := by ac_rfl
  omega

theorem identifiable_of_det_ne_zero
    (a b c d e f g h i : Int) (hdet : det3 a b c d e f g h i ≠ 0) :
    Identifiable [(a, b, c), (d, e, f), (g, h, i)] :=
  identifiable_of_contrasts
    (e * i - f * h) (c * h - b * i) (b * f - c * e)
    (f * g - d * i) (a * i - c * g) (c * d - a * f)
    (d * h - e * g) (b * g - a * h) (a * e - b * d)
    a b c d e f g h i (det3 a b c d e f g h i) hdet
    (adjugate_L_L a b c d e f g h i) (adjugate_L_m a b c d e f g h i)
    (adjugate_L_a a b c d e f g h i)
    (adjugate_m_L a b c d e f g h i) (adjugate_m_m a b c d e f g h i)
    (adjugate_m_a a b c d e f g h i)
    (adjugate_a_L a b c d e f g h i) (adjugate_a_m a b c d e f g h i)
    (adjugate_a_a a b c d e f g h i)

/-- L-only determinant form is strictly weaker than needed: an e_L
    contrast with nonzero scale already gives L-identifiability even
    when det = 0 (see L_identifiable_not_full_example). -/
theorem LIdentifiable_of_det_ne_zero
    (a b c d e f g h i : Int) (hdet : det3 a b c d e f g h i ≠ 0) :
    LIdentifiable [(a, b, c), (d, e, f), (g, h, i)] :=
  LIdentifiable_of_contrast
    (e * i - f * h) (c * h - b * i) (b * f - c * e)
    a b c d e f g h i (det3 a b c d e f g h i) hdet
    (adjugate_L_L a b c d e f g h i) (adjugate_L_m a b c d e f g h i)
    (adjugate_L_a a b c d e f g h i)

/-! ## 4. Le Cam two-point bound and hybrid (sample complexity) -/

/-- Le Cam two-point bound, count form. Two hypotheses H0, H1 over a
    common outcome space with total count T each (e.g. T = 1000 for
    per-mille probabilities, or T = total weight). c0 = count under H0
    of the region where the decoder says H0; c1 = count under H1 of the
    same region. Errors e0 = T - c0, e1 = c1. If the region counts
    differ by at most D (D/T is the total-variation distance bound for
    this region; D ≤ T·TV in general), then e0 + e1 ≥ T - D, so at
    least one error is ≥ (T-D)/2. No decoder beats this. -/
theorem lecam_two_point (T c0 c1 D e0 e1 : Int)
    (he0 : e0 = T - c0) (he1 : e1 = c1)
    (hD1 : c0 - c1 ≤ D) (_hD2 : c1 - c0 ≤ D) :
    T - D ≤ e0 + e1 ∧ (T - D ≤ 2 * e0 ∨ T - D ≤ 2 * e1) := by
  constructor <;> omega

/-- If both errors are ≤ E then T - D ≤ 2E: distinguishing to error E
    requires region-count separation D ≥ T - 2E. -/
theorem lecam_both_errors_small (T c0 c1 D e0 e1 E : Int)
    (he0 : e0 = T - c0) (he1 : e1 = c1)
    (hD1 : c0 - c1 ≤ D) (_hD2 : c1 - c0 ≤ D)
    (h0 : e0 ≤ E) (h1 : e1 ≤ E) :
    T - 2 * E ≤ D := by omega

/-- Hybrid/telescoping bound: if a count changes by at most d per step
    (replacing one task's distribution changes any region count by at
    most d), after n steps it changes by at most n·d. -/
theorem hybrid_bound (f : Nat → Int) (d : Int) :
    ∀ n : Nat,
      (∀ i : Nat, i < n → -d ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ d) →
      -(n : Int) * d ≤ f n - f 0 ∧ f n - f 0 ≤ (n : Int) * d := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hstep
    have ih' := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep n (Nat.lt_succ_self n)
    have hcast : ((n + 1 : Nat) : Int) * d = (n : Int) * d + d := by
      simp [Int.add_mul]
    have hcast2 : -(((n + 1 : Nat) : Int) * d) = -((n : Int) * d) - d := by
      omega
    have hcast3 : (-(((n + 1 : Nat) : Int))) * d = -((n : Int) * d) - d := by
      have hcc : (-(((n + 1 : Nat) : Int))) * d
          = -(((n + 1 : Nat) : Int) * d) := by simp [Int.neg_mul]
      omega
    have hneg_n : (-((n : Int))) * d = -((n : Int) * d) := by
      simp [Int.neg_mul]
    constructor <;> omega

/-- Sample-complexity lower bound (hybrid form): if per-task replacement
    moves region counts by at most d (count scale T), then achieving
    both errors ≤ E with n tasks requires n·d ≥ T - 2E.
    Example: T=1000, E=50 (5% error), d=50 (per-task TV ≤ 0.05 in count
    units) forces n ≥ 18. This linear bound is NOT tight: the true
    Bernoulli scaling is ~1/delta^2 (simulation, exact); proving the
    sharper bound needs KL/Pinsker, not formalized here. -/
theorem sample_lower_bound_hybrid
    (n : Nat) (T d E c0 c1 e0 e1 : Int)
    (he0 : e0 = T - c0) (he1 : e1 = c1)
    (hD : c0 - c1 ≤ (n : Int) * d)
    (h0 : e0 ≤ E) (h1 : e1 ≤ E) :
    T - 2 * E ≤ (n : Int) * d := by omega

theorem sample_lower_bound_numeric
    (n : Nat) (c0 c1 e0 e1 : Int)
    (he0 : e0 = 1000 - c0) (he1 : e1 = c1)
    (hD : c0 - c1 ≤ (n : Int) * 50)
    (h0 : e0 ≤ 50) (h1 : e1 ≤ 50) :
    18 ≤ n := by
  have h := sample_lower_bound_hybrid n 1000 50 50 c0 c1 e0 e1
    he0 he1 hD h0 h1
  omega

/-! ## 5. Fano counting core (pigeonhole from scratch) -/

/-- Pigeonhole: a duplicate-free list of naturals all < B has length ≤ B. -/
theorem nodup_length_le_of_bound :
    ∀ (B : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < B) → l.length ≤ B := by
  intro B
  induction B with
  | zero =>
    intro l _ hbound
    cases l with
    | nil => simp
    | cons x xs =>
      have := hbound x (by simp)
      omega
  | succ B ih =>
    intro l hnodup hbound
    by_cases hmem : B ∈ l
    · have hlen := List.length_erase_of_mem hmem
      have hle := ih (l.erase B) (hnodup.erase B) (fun x hx => by
        have hx' := (hnodup.mem_erase_iff).mp hx
        have hxlt := hbound x hx'.2
        omega)
      omega
    · have hle := ih l hnodup (fun x hx => by
        have hxlt := hbound x hx
        have hxne : x ≠ B := fun h => hmem (h ▸ hx)
        omega)
      omega

theorem nodup_map_of_injOn {code : Nat → Nat} :
    ∀ (l : List Nat), l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, code x = code y → x = y) →
      (l.map code).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons x xs ih =>
    intro hnodup hinj
    rw [List.nodup_cons] at hnodup
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hy, hcy⟩ := hmem
      have hxy : y = x := hinj y (by simp [hy]) x (by simp) hcy
      exact hnodup.1 (hxy ▸ hy)
    · exact ih hnodup.2 (fun u hu v hv h =>
        hinj u (by simp [hu]) v (by simp [hv]) h)

/-- Fano counting core: exact identification of M latent combinations
    (hypotheses 0..M-1), each producing an outcome code < B, by any
    decoder, requires M ≤ B. With n binary tasks B = 2^n, so
    2^n ≥ M is necessary; e.g. s values each for L, m, a give
    M = s^3 combinations. -/
theorem exact_identification_needs_patterns
    (M B : Nat) (code dec : Nat → Nat)
    (hdec : ∀ h : Nat, h < M → dec (code h) = h)
    (hcode : ∀ h : Nat, h < M → code h < B) :
    M ≤ B := by
  have hnodup : ((List.range M).map code).Nodup := by
    apply nodup_map_of_injOn _ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    have := congrArg dec hxy
    rw [hdec x hx, hdec y hy] at this
    exact this
  have hbound : ∀ x ∈ (List.range M).map code, x < B := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_range] at hy
    exact hcode y hy
  have hle := nodup_length_le_of_bound B _ hnodup hbound
  rwa [List.length_map, List.length_range] at hle

/-- 64 latent combinations cannot be exactly identified from
    5 binary tasks (32 patterns), by any decoder. -/
theorem no_exact_id_64_from_5_binary
    (code dec : Nat → Nat)
    (hdec : ∀ h : Nat, h < 64 → dec (code h) = h)
    (hcode : ∀ h : Nat, h < 64 → code h < 32) :
    False := by
  have h := exact_identification_needs_patterns 64 32 code dec hdec hcode
  omega

/-! ## 6. Finite-sample exact separation is false (overlapping support) -/

/-- If an outcome has positive weight under both hypotheses, any
    decoder misclassifies it under one of them. Hence with overlapping
    support (e.g. Bernoulli tasks with success probability strictly
    between 0 and 1 under both latents, any finite number of tasks),
    zero error under both hypotheses is impossible. Error can shrink
    with more tasks, but exact separation at finite n is false. -/
theorem overlapping_support_no_exact
    (dec : Nat → Bool) (w0 w1 : Nat → Nat) (x : Nat)
    (hw0 : 0 < w0 x) (hw1 : 0 < w1 x) :
    (dec x = false ∧ 0 < w0 x) ∨ (dec x = true ∧ 0 < w1 x) := by
  by_cases h : dec x = false
  · exact Or.inl ⟨h, hw0⟩
  · have h' : dec x = true := by
      cases hdec : dec x with
      | false => exact absurd hdec h
      | true => rfl
    exact Or.inr ⟨h', hw1⟩

/-- Concrete: outcomes {0,1}, weights H0=(3,1), H1=(1,3). Every
    decoder has error count ≥ 1 under H0 or under H1 (total 4 each).
    Optimal decoder has errors (1,1): max error 1/4, matching the
    Le Cam bound (T-D)/2 with T=4, D=2. -/
theorem two_outcome_no_exact_decoder (dec : Nat → Bool) :
    1 ≤ (if dec 0 then 0 else 3) + (if dec 1 then 0 else 1)
    ∨ 1 ≤ (if dec 0 then 1 else 0) + (if dec 1 then 3 else 0) := by
  cases h0 : dec 0 <;> cases h1 : dec 1 <;> simp [h0, h1]

/-! ## 7. Stability: noise amplification by contrast weights -/

theorem mul_interval_bound {w e W E : Int}
    (hw1 : -W ≤ w) (hw2 : w ≤ W) (he1 : -E ≤ e) (he2 : e ≤ E)
    (hW : 0 ≤ W) (hE : 0 ≤ E) :
    -(W * E) ≤ w * e ∧ w * e ≤ W * E := by
  rcases Int.le_total 0 w with hw | hw <;> rcases Int.le_total 0 e with he | he
  · constructor
    · have h1 : 0 ≤ w * e := Int.mul_nonneg hw he
      have h2 : 0 ≤ W * E := Int.mul_nonneg hW hE
      omega
    · exact Int.mul_le_mul hw2 he2 he hW
  · constructor
    · have h1 : w * (-e) ≤ W * E :=
        Int.mul_le_mul hw2 (by omega) (by omega) hW
      simp only [Int.mul_neg] at h1
      omega
    · have h1 : 0 ≤ w * (-e) := Int.mul_nonneg hw (by omega)
      have h2 : 0 ≤ W * E := Int.mul_nonneg hW hE
      simp only [Int.mul_neg] at h1
      omega
  · constructor
    · have h1 : (-w) * e ≤ W * E :=
        Int.mul_le_mul (by omega) he2 he (by omega)
      simp only [Int.neg_mul] at h1
      omega
    · have h1 : 0 ≤ (-w) * e := Int.mul_nonneg (by omega) he
      have h2 : 0 ≤ W * E := Int.mul_nonneg hW hE
      simp only [Int.neg_mul] at h1
      omega
  · constructor
    · have h1 : 0 ≤ w * e := by
        have := Int.mul_nonneg (show 0 ≤ -w by omega) (show 0 ≤ -e by omega)
        simpa [Int.neg_mul, Int.mul_neg] using this
      have h2 : 0 ≤ W * E := Int.mul_nonneg hW hE
      omega
    · have h1 : (-w) * (-e) ≤ W * E :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      simpa [Int.neg_mul, Int.mul_neg] using h1

/-- Contrast recovery under bounded noise: observed scores are
    y_i + e_i with |e_i| ≤ E (interval form) and contrast weights
    |w_i| ≤ W_i. Then the recovered t·L is off by at most
    (W1+W2+W3)·E. Near-collinear loadings force large weights, hence
    large amplification: identifiability in principle ≠ usable
    separation at finite noise. -/
theorem contrast_noise_bound
    (w1 w2 w3 y1 y2 y3 e1 e2 e3 W1 W2 W3 E t L : Int)
    (hrec : w1 * y1 + w2 * y2 + w3 * y3 = t * L)
    (hw1 : -W1 ≤ w1 ∧ w1 ≤ W1) (hw2 : -W2 ≤ w2 ∧ w2 ≤ W2)
    (hw3 : -W3 ≤ w3 ∧ w3 ≤ W3)
    (he1 : -E ≤ e1 ∧ e1 ≤ E) (he2 : -E ≤ e2 ∧ e2 ≤ E)
    (he3 : -E ≤ e3 ∧ e3 ≤ E)
    (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hW3 : 0 ≤ W3) (hE : 0 ≤ E) :
    -((W1 + W2 + W3) * E)
      ≤ (w1 * (y1 + e1) + w2 * (y2 + e2) + w3 * (y3 + e3)) - t * L
    ∧ (w1 * (y1 + e1) + w2 * (y2 + e2) + w3 * (y3 + e3)) - t * L
      ≤ (W1 + W2 + W3) * E := by
  have b1 := mul_interval_bound hw1.1 hw1.2 he1.1 he1.2 hW1 hE
  have b2 := mul_interval_bound hw2.1 hw2.2 he2.1 he2.2 hW2 hE
  have b3 := mul_interval_bound hw3.1 hw3.2 he3.1 he3.2 hW3 hE
  have hexp : (W1 + W2 + W3) * E = W1 * E + W2 * E + W3 * E := by
    simp [Int.add_mul]
  simp only [Int.mul_add]
  constructor <;> omega

end Identifiability

#print axioms Identifiability.kernel_iff_identifiable
#print axioms Identifiability.not_LIdentifiable_of_m_collinear
#print axioms Identifiability.single_task_not_identifiable
#print axioms Identifiability.identifiable_of_contrasts
#print axioms Identifiability.identifiable_of_det_ne_zero
#print axioms Identifiability.triangular_identifiable
#print axioms Identifiability.lecam_two_point
#print axioms Identifiability.hybrid_bound
#print axioms Identifiability.exact_identification_needs_patterns
#print axioms Identifiability.overlapping_support_no_exact
#print axioms Identifiability.contrast_noise_bound
