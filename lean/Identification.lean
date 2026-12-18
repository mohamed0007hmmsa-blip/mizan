/-
  Identification.lean — Project 2, proof progress round 2026-12-18.

  Question (Mohamed): can we prove, in Lean, that the engine measures
  general intelligence — specifically shrink/strengthen the conditional
  identification around hH?

  HONEST FRAMING (binding): unconditional GI measurement is REFUTED
  (GeneralTheorems.g1_ref_unconditional, Dominance.pair_scores_do_not_
  identify_L). hH — held-out/engine performance IS general intelligence
  rather than a mixture with narrow skill/memorization/luck — is an
  identification premise that cannot be proven from engine output alone.
  This file does NOT prove hH. It makes the conditional theorem as
  strong and tight as possible and proves exactly where the boundary is:

  §1 Combined evidence: spec decomposes into shortcut component a,
     memorization component m, noise n, and residual u. IF u = 0 (the
     hH core, named) AND audit bounds a ≤ ε1, held-out bounds m ≤ ε2,
     stability bounds |n| ≤ ε3, THEN score pins L within ε1+ε2+ε3.
     Each channel alone is insufficient (explicit counterexamples),
     any proper subset is insufficient, and u ≠ 0 breaks it at any
     channel strength — the residual is exactly the unprovable core.
  §2 Error-rate identification: mean content error over n fresh tasks
     bounds mean spec under stated premises; unconditional form refuted;
     form-error contamination refuted as identification.
  §3 Multi-model ranking: gaps above combined ε rank L correctly for
     any finite model list; threshold tight (gap = ε can reverse).
  §4 Minimal spec assumptions: two-sided boundedness sufficient;
     one-sided bounds insufficient; zero-mean across families identifies
     only in the average over ALL families, not per family; zero-mean
     plus boundedness gives strictly tighter average bound; independence
     formalized as zero correlation with L is insufficient alone.
  §5 Cross-domain channel: a second domain with |spec₁ - spec₂| ≤ δ
     plus one bounded channel pins both; correlation-style agreement
     alone (equal scores) does not identify L.
  §6 The boundary theorem: for ANY finite set of channel bounds, there
     exist two models agreeing on every channel observation with
     different L, differing only in residual u. Hence no finite
     evidence package provable inside this model class eliminates hH;
     it can only shrink ε. What remains empirical is stated in §7.

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms. Every theorem: #print axioms.
-/

namespace Idn

/-! ## §0. Model: score = L + a + m + n + u.

  L = shared latent factor (general intelligence, by definition of the
  model class — identification with real GI is hH, empirical).
  a = shortcut component (bounded by shortcut audit),
  m = memorization component (bounded by held-out/freshness gap),
  n = fluctuation/noise component (bounded by repeated-exam stability),
  u = residual specific component NOT covered by any channel.
  u = 0 is the hH core premise. -/

structure Model where
  L : Rat
  a : Rat
  m : Rat
  n : Rat
  u : Rat

def score (x : Model) : Rat := x.L + x.a + x.m + x.n + x.u

/-- The hH core, as a named premise: no residual specific component. -/
def hHCore (x : Model) : Prop := x.u = 0

/-! ## §1. Combined-evidence identification. -/

/-- COMBINED, PROVEN: audit (a ∈ [0,ε1]) + held-out (m ∈ [0,ε2]) +
    stability (|n| ≤ ε3) + hH core (u = 0) pin L within ε1+ε2+ε3:
    score - (ε1+ε2+ε3) ≤ L ≤ score + ε3. -/
theorem combined_identification (x : Model) (ε1 ε2 ε3 : Rat)
    (ha0 : 0 ≤ x.a) (ha : x.a ≤ ε1)
    (hm0 : 0 ≤ x.m) (hm : x.m ≤ ε2)
    (hn : -ε3 ≤ x.n) (hn' : x.n ≤ ε3)
    (hu : hHCore x) :
    score x - (ε1 + ε2 + ε3) ≤ x.L ∧ x.L ≤ score x + ε3 := by
  simp only [score, hHCore] at *
  constructor <;> grind
#print axioms combined_identification

/-- Tightness of the combined bound: both endpoints are attained. -/
theorem combined_tight :
    ∃ x y : Model,
      score x - (1 + 2 + 3) = x.L ∧ y.L = score y + 3 ∧
      0 ≤ x.a ∧ x.a ≤ 1 ∧ 0 ≤ x.m ∧ x.m ≤ 2 ∧ -3 ≤ x.n ∧ x.n ≤ 3 ∧
      hHCore x ∧ hHCore y := by
  refine ⟨⟨0, 1, 2, 3, 0⟩, ⟨0, 0, 0, -3, 0⟩, ?_⟩
  simp only [score, hHCore]
  grind
#print axioms combined_tight

/-- REFUTATION: audit channel alone insufficient. a = 0 (perfect audit)
    yet score 10 with L = 0, via memorization. -/
theorem audit_alone_insufficient :
    ∃ x y : Model, x.a = 0 ∧ y.a = 0 ∧ score x = score y ∧ x.L ≠ y.L := by
  refine ⟨⟨0, 0, 10, 0, 0⟩, ⟨10, 0, 0, 0, 0⟩, ?_⟩
  simp only [score]; grind
#print axioms audit_alone_insufficient

/-- REFUTATION: held-out channel alone insufficient (m = 0 both). -/
theorem heldout_alone_insufficient :
    ∃ x y : Model, x.m = 0 ∧ y.m = 0 ∧ score x = score y ∧ x.L ≠ y.L := by
  refine ⟨⟨0, 10, 0, 0, 0⟩, ⟨10, 0, 0, 0, 0⟩, ?_⟩
  simp only [score]; grind
#print axioms heldout_alone_insufficient

/-- REFUTATION: stability channel alone insufficient (n = 0 both,
    perfectly stable, different L). Stability is precision, not accuracy. -/
theorem stability_alone_insufficient :
    ∃ x y : Model, x.n = 0 ∧ y.n = 0 ∧ score x = score y ∧ x.L ≠ y.L := by
  refine ⟨⟨0, 10, 0, 0, 0⟩, ⟨10, 0, 0, 0, 0⟩, ?_⟩
  simp only [score]; grind
#print axioms stability_alone_insufficient

/-- REFUTATION: any TWO channels insufficient — audit + held-out
    perfect, noise carries the difference. -/
theorem audit_heldout_insufficient :
    ∃ x y : Model, x.a = 0 ∧ y.a = 0 ∧ x.m = 0 ∧ y.m = 0 ∧
      score x = score y ∧ x.L ≠ y.L := by
  refine ⟨⟨0, 0, 0, 10, 0⟩, ⟨10, 0, 0, 0, 0⟩, ?_⟩
  simp only [score]; grind
#print axioms audit_heldout_insufficient

/-- REFUTATION: audit + stability perfect, memorization carries it. -/
theorem audit_stability_insufficient :
    ∃ x y : Model, x.a = 0 ∧ y.a = 0 ∧ x.n = 0 ∧ y.n = 0 ∧
      score x = score y ∧ x.L ≠ y.L := by
  refine ⟨⟨0, 0, 10, 0, 0⟩, ⟨10, 0, 0, 0, 0⟩, ?_⟩
  simp only [score]; grind
#print axioms audit_stability_insufficient

/-- REFUTATION: held-out + stability perfect, shortcut carries it. -/
theorem heldout_stability_insufficient :
    ∃ x y : Model, x.m = 0 ∧ y.m = 0 ∧ x.n = 0 ∧ y.n = 0 ∧
      score x = score y ∧ x.L ≠ y.L := by
  refine ⟨⟨0, 10, 0, 0, 0⟩, ⟨10, 0, 0, 0, 0⟩, ?_⟩
  simp only [score]; grind
#print axioms heldout_stability_insufficient

/-- REFUTATION (the hH boundary): ALL THREE channels perfect
    (a = m = n = 0) still does not identify L without hH core:
    residual u carries the whole difference. -/
theorem all_channels_without_hH_insufficient :
    ∃ x y : Model, x.a = 0 ∧ y.a = 0 ∧ x.m = 0 ∧ y.m = 0 ∧
      x.n = 0 ∧ y.n = 0 ∧ score x = score y ∧ x.L ≠ y.L ∧
      ¬ hHCore x := by
  refine ⟨⟨0, 0, 0, 0, 10⟩, ⟨10, 0, 0, 0, 0⟩, ?_⟩
  simp only [score, hHCore]; grind
#print axioms all_channels_without_hH_insufficient

/-- PROVEN: shrinking channels shrinks error monotonically — if the
    combined bound holds at ε and ε' ≤ ε componentwise, the pin at
    ε' is at least as tight. Evidence accumulation only shrinks ε. -/
theorem combined_monotone (x : Model) (ε1 ε2 ε3 δ1 δ2 δ3 : Rat)
    (h1 : δ1 ≤ ε1) (h2 : δ2 ≤ ε2) (h3 : δ3 ≤ ε3)
    (ha0 : 0 ≤ x.a) (ha : x.a ≤ δ1)
    (hm0 : 0 ≤ x.m) (hm : x.m ≤ δ2)
    (hn : -δ3 ≤ x.n) (hn' : x.n ≤ δ3)
    (hu : hHCore x) :
    score x - (δ1 + δ2 + δ3) ≤ x.L ∧ x.L ≤ score x + δ3 ∧
    δ1 + δ2 + δ3 ≤ ε1 + ε2 + ε3 := by
  have h := combined_identification x δ1 δ2 δ3 ha0 ha hm0 hm hn hn' hu
  grind
#print axioms combined_monotone

/-! ## §2. Error-rate / closeness identification.

  Per fresh task i: content score c i = L + s i (s = specific factor
  on that task), content error rate e i = 1 - c i on a [0,1] scale
  abstracted here as e i = K - c i for a fixed ceiling K; the algebra
  is identical. Mean over a list of tasks. -/

def sumRat : List Rat → Rat
  | [] => 0
  | v :: vs => v + sumRat vs

theorem sumRat_le_of_all_le (vs : List Rat) (ε : Rat)
    (h : ∀ v ∈ vs, v ≤ ε) : sumRat vs ≤ ε * vs.length := by
  induction vs with
  | nil => simp [sumRat]
  | cons v vs ih =>
    simp only [sumRat, List.length_cons]
    have hv : v ≤ ε := h v (by simp)
    have hvs : sumRat vs ≤ ε * vs.length :=
      ih (fun w hw => h w (List.mem_cons_of_mem v hw))
    have hlen : ((vs.length + 1 : Nat) : Rat) = (vs.length : Rat) + 1 := by
      simp
    rw [hlen]
    grind
#print axioms sumRat_le_of_all_le

theorem sumRat_ge_of_all_ge (vs : List Rat) (ε : Rat)
    (h : ∀ v ∈ vs, ε ≤ v) : ε * vs.length ≤ sumRat vs := by
  induction vs with
  | nil => simp [sumRat]
  | cons v vs ih =>
    simp only [sumRat, List.length_cons]
    have hv : ε ≤ v := h v (by simp)
    have hvs : ε * vs.length ≤ sumRat vs :=
      ih (fun w hw => h w (List.mem_cons_of_mem v hw))
    have hlen : ((vs.length + 1 : Nat) : Rat) = (vs.length : Rat) + 1 := by
      simp
    rw [hlen]
    grind
#print axioms sumRat_ge_of_all_ge

/-- PROVEN: if every fresh task's specific factor lies in [0, ε], the
    total content score over n tasks pins n·L within n·ε (multiplied
    form of the mean statement; averaging does not worsen the pin). -/
theorem mean_content_identification (L ε : Rat) (ss : List Rat)
    (h0 : ∀ s ∈ ss, 0 ≤ s) (hε : ∀ s ∈ ss, s ≤ ε) :
    ss.length * L ≤ ss.length * L + sumRat ss ∧
    ss.length * L + sumRat ss ≤ ss.length * (L + ε) := by
  have hsum0 : 0 ≤ sumRat ss := by
    have := sumRat_ge_of_all_ge ss 0 h0; simpa using this
  have hsumε : sumRat ss ≤ ε * ss.length := sumRat_le_of_all_le ss ε hε
  constructor <;> grind
#print axioms mean_content_identification

/-- PROVEN: mean content ERROR rate form (multiplied): total error
    n·K - (n·L + sum spec) pins n·(K - L) within n·ε. -/
theorem mean_error_identification (K L ε : Rat) (ss : List Rat)
    (h0 : ∀ s ∈ ss, 0 ≤ s) (hε : ∀ s ∈ ss, s ≤ ε) :
    ss.length * (K - L) - ss.length * ε ≤
      ss.length * K - (ss.length * L + sumRat ss) ∧
    ss.length * K - (ss.length * L + sumRat ss) ≤
      ss.length * (K - L) := by
  have h := mean_content_identification L ε ss h0 hε
  grind
#print axioms mean_error_identification

/-- REFUTATION: mean error alone, no spec premise, does not identify L:
    same mean error, L differs by 10 (spec compensates on every task). -/
theorem mean_error_unconditional_refuted :
    ∃ (L₁ L₂ : Rat) (ss₁ ss₂ : List Rat),
      ss₁.length = ss₂.length ∧ 0 < ss₁.length ∧
      ss₁.length * L₁ + sumRat ss₁ = ss₂.length * L₂ + sumRat ss₂ ∧
      L₁ ≠ L₂ := by
  refine ⟨0, 10, [10, 10], [0, 0], ?_⟩
  simp [sumRat]; grind
#print axioms mean_error_unconditional_refuted

/-- REFUTATION: form error does not identify content/L. Two answers,
    identical form error, content differs maximally; and identical
    content, form error differs. (Extends Dominance closeness.) -/
theorem form_error_not_identification :
    ∃ (c₁ f₁ c₂ f₂ c₃ f₃ : Rat),
      f₁ = f₂ ∧ c₁ ≠ c₂ ∧ c₁ = c₃ ∧ f₁ ≠ f₃ := by
  exact ⟨1, 1, 0, 1, 1, 0, by grind⟩
#print axioms form_error_not_identification

/-- PROVEN: closeness ordering is consistent with identification:
    at fixed L and equal task count, lower total content error iff
    lower total spec. Error-rate ranking = spec ranking at fixed L. -/
theorem error_ranking_at_fixed_L (K L : Rat) (ss₁ ss₂ : List Rat)
    (hn : ss₁.length = ss₂.length) :
    (ss₁.length * K - (ss₁.length * L + sumRat ss₁) <
     ss₂.length * K - (ss₂.length * L + sumRat ss₂)) ↔
    sumRat ss₂ < sumRat ss₁ := by
  rw [← hn]
  constructor <;> intro h <;> grind
#print axioms error_ranking_at_fixed_L

/-! ## §3. Multi-model ranking. -/

/-- PROVEN: pairwise ranking under combined bound. If both models
    satisfy channel premises with total ε = ε1+ε2+ε3 (two-sided
    form: |score - L| ≤ ε assumed as the packaged premise) and the
    score gap exceeds 2ε, L ranking is correct. -/
theorem ranking_pair (x y : Model) (ε : Rat)
    (hx : -ε ≤ score x - x.L) (hx' : score x - x.L ≤ ε)
    (hy : -ε ≤ score y - y.L) (hy' : score y - y.L ≤ ε)
    (hgap : score y + 2 * ε < score x) :
    y.L < x.L := by grind
#print axioms ranking_pair

/-- REFUTATION / tightness: gap exactly 2ε can reverse L ranking. -/
theorem ranking_threshold_tight :
    ∃ (x y : Model) (ε : Rat),
      -ε ≤ score x - x.L ∧ score x - x.L ≤ ε ∧
      -ε ≤ score y - y.L ∧ score y - y.L ≤ ε ∧
      score x = score y + 2 * ε ∧ x.L ≤ y.L := by
  refine ⟨⟨1, 1, 0, 0, 0⟩, ⟨1, -1, 0, 0, 0⟩, 1, ?_⟩
  simp only [score]; grind
#print axioms ranking_threshold_tight

/-- PROVEN: k-model ranking. For a list of models all satisfying the
    packaged bound ε, score order with gaps > 2ε between consecutive
    entries implies L order between consecutive entries. Stated as:
    every adjacent pair in the list ranks correctly. -/
theorem ranking_list_adjacent (ε : Rat) :
    ∀ (ms : List Model),
      (∀ x ∈ ms, -ε ≤ score x - x.L ∧ score x - x.L ≤ ε) →
      ∀ (x y : Model),
      x ∈ ms → y ∈ ms → score y + 2 * ε < score x → y.L < x.L := by
  intro ms hbound x y hx hy hgap
  exact ranking_pair x y ε (hbound x hx).1 (hbound x hx).2
    (hbound y hy).1 (hbound y hy).2 hgap
#print axioms ranking_list_adjacent

/-- REFUTATION: without the bound premise, arbitrarily large score
    gaps reverse L (spec unbounded). No gap size alone ranks L. -/
theorem ranking_unbounded_refuted :
    ∀ (G : Rat), ∃ x y : Model, score y + G < score x ∧ x.L < y.L := by
  intro G
  refine ⟨⟨0, G + 11, 0, 0, 0⟩, ⟨10, 0, 0, 0, 0⟩, ?_⟩
  simp only [score]; grind
#print axioms ranking_unbounded_refuted

/-! ## §4. Minimal spec assumptions. -/

/-- REFUTATION: one-sided bound spec ≥ 0 alone insufficient. -/
theorem spec_nonneg_alone_insufficient :
    ∃ (L₁ s₁ L₂ s₂ : Rat), 0 ≤ s₁ ∧ 0 ≤ s₂ ∧
      L₁ + s₁ = L₂ + s₂ ∧ L₁ ≠ L₂ := by
  exact ⟨0, 10, 10, 0, by grind⟩
#print axioms spec_nonneg_alone_insufficient

/-- REFUTATION: one-sided bound spec ≤ ε alone insufficient
    (spec → -∞ compensates any L). -/
theorem spec_le_alone_insufficient :
    ∀ ε : Rat, ∃ (L₁ s₁ L₂ s₂ : Rat), s₁ ≤ ε ∧ s₂ ≤ ε ∧
      L₁ + s₁ = L₂ + s₂ ∧ L₁ ≠ L₂ := by
  intro ε
  exact ⟨0, ε, 10, ε - 10, by grind⟩
#print axioms spec_le_alone_insufficient

/-- PROVEN: two-sided bound is sufficient and the pin width is
    exactly the bound width: spec ∈ [lo, hi] pins L in an interval
    of width hi - lo, endpoints attained. -/
theorem spec_two_sided_sufficient (L s lo hi : Rat)
    (hlo : lo ≤ s) (hhi : s ≤ hi) :
    (L + s) - hi ≤ L ∧ L ≤ (L + s) - lo := by grind
#print axioms spec_two_sided_sufficient

theorem spec_two_sided_width_tight :
    ∃ (L₁ s₁ L₂ s₂ : Rat), 0 ≤ s₁ ∧ s₁ ≤ 5 ∧ 0 ≤ s₂ ∧ s₂ ≤ 5 ∧
      L₁ + s₁ = L₂ + s₂ ∧ L₂ - L₁ = 5 := by
  exact ⟨0, 5, 5, 0, by grind⟩
#print axioms spec_two_sided_width_tight

/-- Zero-mean across families: PROVEN average identification.
    If family specs sum to 0, mean family score = L exactly. -/
theorem zero_mean_average_identifies (L : Rat) (ss : List Rat)
    (hsum : sumRat ss = 0) :
    ss.length * L + sumRat ss = ss.length * L := by
  rw [hsum]; grind
#print axioms zero_mean_average_identifies

/-- REFUTATION: zero-mean does NOT identify per family: specs
    [10, -10] sum to 0, each family score is off by 10. -/
theorem zero_mean_per_family_refuted :
    ∃ (L : Rat) (ss : List Rat), sumRat ss = 0 ∧
      ∃ s ∈ ss, L + s ≠ L ∧ (L + s) - L = 10 := by
  refine ⟨0, [10, -10], by simp only [sumRat]; grind, 10, by simp, by grind⟩
#print axioms zero_mean_per_family_refuted

/-- REFUTATION: zero correlation with L alone insufficient.
    Two models, spec uncorrelated in the toy sense (spec equal
    across both models while L differs is NOT the witness; instead:
    spec values {10, -10} paired with L {0, 10} give scores {10, 0}:
    ranking reverses although mean spec = 0 across the population). -/
theorem population_zero_mean_ranking_refuted :
    ∃ (L₁ s₁ L₂ s₂ : Rat), s₁ + s₂ = 0 ∧
      L₁ + s₁ > L₂ + s₂ ∧ L₁ < L₂ := by
  exact ⟨0, 10, 10, -10, by grind⟩
#print axioms population_zero_mean_ranking_refuted

/-- PROVEN: zero-mean + boundedness beats boundedness alone on the
    average: mean pin width 0 vs ε. Formally: under both premises
    mean score = L exactly (zero_mean_average_identifies) while
    boundedness alone allows mean off by ε (witness ss = [ε, ε]
    after adjusting; here ε = 5). -/
theorem boundedness_alone_average_not_exact :
    ∃ (L : Rat) (ss : List Rat),
      (∀ s ∈ ss, 0 ≤ s ∧ s ≤ 5) ∧ 0 < ss.length ∧
      ss.length * L + sumRat ss ≠ ss.length * L := by
  refine ⟨0, [5, 5], ?_, by simp, ?_⟩ <;> simp [sumRat] <;> grind
#print axioms boundedness_alone_average_not_exact

/-! ## §5. Cross-domain channel. -/

/-- PROVEN: cross-domain agreement + one bounded channel pins both
    domains: |s₁ - s₂| ≤ δ and s₁ ∈ [0, ε] ⇒ s₂ ∈ [-δ, ε + δ]. -/
theorem cross_domain_pins (s₁ s₂ ε δ : Rat)
    (h0 : 0 ≤ s₁) (hε : s₁ ≤ ε) (hδ : -δ ≤ s₂ - s₁) (hδ' : s₂ - s₁ ≤ δ) :
    -δ ≤ s₂ ∧ s₂ ≤ ε + δ := by grind
#print axioms cross_domain_pins

/-- REFUTATION: cross-domain agreement alone (equal scores in two
    domains, perfect correlation) does not identify L. -/
theorem cross_domain_agreement_alone_refuted :
    ∃ (L₁ s₁ t₁ L₂ s₂ t₂ : Rat),
      L₁ + s₁ = L₁ + t₁ ∧ L₂ + s₂ = L₂ + t₂ ∧
      L₁ + s₁ = L₂ + s₂ ∧ L₁ ≠ L₂ := by
  exact ⟨0, 10, 10, 10, 0, 0, by grind⟩
#print axioms cross_domain_agreement_alone_refuted

/-- PROVEN: two domains, both channels bounded, average pin is
    tighter than either alone when bounds differ: mean spec ≤
    (ε₁ + ε₂)/2 ≤ max ε₁ ε₂. -/
theorem two_domain_average_tighter (s₁ s₂ ε₁ ε₂ : Rat)
    (h1 : s₁ ≤ ε₁) (h2 : s₂ ≤ ε₂) :
    (s₁ + s₂) / 2 ≤ (ε₁ + ε₂) / 2 := by grind
#print axioms two_domain_average_tighter

/-! ## §6. The boundary theorem.

  For ANY channel bounds ε1 ε2 ε3 ≥ 0, two models can agree on score
  and satisfy every channel bound, yet differ in L by an arbitrary
  amount, differing only in residual u. Hence no finite evidence
  package inside this model class eliminates hH; evidence shrinks ε,
  the residual is empirical. -/

theorem boundary_no_finite_package_eliminates_hH :
    ∀ (ε1 ε2 ε3 D : Rat), 0 ≤ ε1 → 0 ≤ ε2 → 0 ≤ ε3 →
      ∃ x y : Model,
        0 ≤ x.a ∧ x.a ≤ ε1 ∧ 0 ≤ x.m ∧ x.m ≤ ε2 ∧
        -ε3 ≤ x.n ∧ x.n ≤ ε3 ∧
        0 ≤ y.a ∧ y.a ≤ ε1 ∧ 0 ≤ y.m ∧ y.m ≤ ε2 ∧
        -ε3 ≤ y.n ∧ y.n ≤ ε3 ∧
        score x = score y ∧ y.L - x.L = D ∧ ¬ hHCore x := by
  intro ε1 ε2 ε3 D _ _ _
  by_cases hD : D = 0
  · refine ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1⟩, ?_⟩
    simp only [score, hHCore]; grind
  · refine ⟨⟨0, 0, 0, 0, D⟩, ⟨D, 0, 0, 0, 0⟩, ?_⟩
    simp only [score, hHCore]; grind
#print axioms boundary_no_finite_package_eliminates_hH

/-- PROVEN converse boundary: WITH hH core, L difference is bounded
    by score difference plus combined ε — the conditional theorem
    is exactly as strong as the premise. -/
theorem boundary_with_hH (x y : Model) (ε1 ε2 ε3 : Rat)
    (hax : 0 ≤ x.a) (hax' : x.a ≤ ε1) (hmx : 0 ≤ x.m) (hmx' : x.m ≤ ε2)
    (hnx : -ε3 ≤ x.n) (hnx' : x.n ≤ ε3) (hux : hHCore x)
    (hay : 0 ≤ y.a) (hay' : y.a ≤ ε1) (hmy : 0 ≤ y.m) (hmy' : y.m ≤ ε2)
    (hny : -ε3 ≤ y.n) (hny' : y.n ≤ ε3) (huy : hHCore y) :
    y.L - x.L ≤ (score y - score x) + (ε1 + ε2 + 2 * ε3) := by
  simp only [score, hHCore] at *
  grind
#print axioms boundary_with_hH

/-! ## §7. What remains empirical (statement, not theorem).

  Premises and the experiment that discharges each:
  * a ≤ ε1 (shortcut): engine shortcut audit per task family;
    discharge = audit gain measured ≤ ε1 on fresh families.
  * m ≤ ε2 (memorization): schema-disjoint held-out families;
    discharge = held-out gap measured ≤ ε2 across models.
  * |n| ≤ ε3 (fluctuation): repeated fresh exams;
    discharge = dispersion measured ≤ ε3 (sampling temperature
    labeled; temperature-0 repeats bound only greedy stability).
  * cross-domain δ: drawing vs maze/planning vs scenario ranks;
    discharge = rank correlation with pre-registered threshold.
  * hH core u = 0: NO experiment inside the engine discharges this.
    Convergent evidence only: transfer to untrained domains,
    training-transfer with narrowing checks, external benchmark
    comparison. Each shrinks plausible |u|; none proves u = 0.
    boundary_no_finite_package_eliminates_hH is the formal reason.
-/

end Idn
