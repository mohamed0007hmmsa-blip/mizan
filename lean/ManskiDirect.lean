/-
  ManskiDirect — direct Lean model of
  `crates/engine-audit/src/manski.rs` (Team5 rocket-fortify,
  2026-12-24; unmapped -> direct prototype).

  Why this segment: proof-map has 97 entries (direct 23 /
  partial 64 / interface 10) but 98 Rust files on disk;
  manski.rs (528 lines, 8 tests) is the one file with no
  proof-map entry. Its abstract algebra already lives in
  lean/Manski.lean (22 theorems); this file mirrors every
  public item step-for-step so the coordinator can add it
  as direct-model (direct 23/97 -> 24/98, denominator +1
  because the file was uncounted, not hidden).

  Representation, named exactly:
  * Counts are Nat (Rust usize; overflow of scored+missing
    and of u128 cross-products is outside the model —
    differential grid stays far below 2^64).
  * f64 rates are exact Rat (s/N etc.); Rust f64 rounding
    is differential-checked, not modelled.
  * render_line / render_json: string skeleton, counts,
    premise name and the closed-gate literals are mirrored;
    the fixed-decimal f64 formatting ({:.4} / {:.6},
    round-half-even on the binary value) is the one declared
    non-algebraic boundary, differential-checked byte-for-byte
    against executed Rust in differential.py.
  * Model != executed Rust (differential-tested, not
    extracted; executed Rust = Lean remains 0 segments).
    No sculpting leaf moves: no leaf states attrition bounds.
-/

namespace ManskiDirect

inductive Premise | declaredUndischarged | discharged
deriving DecidableEq, Repr

def Premise.asStr : Premise → String
  | .declaredUndischarged => "declared_undischarged"
  | .discharged => "discharged"

structure Count where
  strictPasses : Nat
  scored : Nat
  missing : Nat
deriving DecidableEq, Repr

def Count.intended (c : Count) : Nat := c.scored + c.missing
def Count.isValid (c : Count) : Bool :=
  decide (0 < c.intended) && decide (c.strictPasses ≤ c.scored)

structure Report where
  strictPasses : Nat
  scored : Nat
  missing : Nat
  intended : Nat
  naiveRate : Option Rat
  lower : Rat
  upper : Rat
  lowerExact : Nat × Nat
  upperExact : Nat × Nat
  width : Rat
  missingShare : Rat
  premise : Premise
  headlineEligible : Bool
deriving DecidableEq, Repr

inductive Sign | aAboveB | aBelowB
deriving DecidableEq, Repr

def Sign.asStr : Sign → String
  | .aAboveB => "a_above_b"
  | .aBelowB => "a_below_b"

structure DiffReport where
  lower : Rat
  upper : Rat
  width : Rat
  missingShareA : Rat
  missingShareB : Rat
  signIdentified : Option Sign
  tippingPointA : Option Nat
  premise : Premise
  headlineEligible : Bool
deriving DecidableEq, Repr

def headlineEligible (p : Premise) (samplingWideningSealed : Bool) : Bool :=
  decide (p = .discharged) && samplingWideningSealed

def report (c : Count) (p : Premise) : Option Report :=
  if c.isValid then
    let n := c.intended
    let share : Rat := c.missing / n
    some {
      strictPasses := c.strictPasses, scored := c.scored,
      missing := c.missing, intended := n,
      naiveRate := if 0 < c.scored then some (c.strictPasses / c.scored : Rat) else none,
      lower := c.strictPasses / n,
      upper := (c.strictPasses + c.missing) / n,
      lowerExact := (c.strictPasses, n),
      upperExact := (c.strictPasses + c.missing, n),
      width := share, missingShare := share, premise := p,
      headlineEligible := headlineEligible p false }
  else none

/-- Rust: need = ceil((sB+mB)*Na / Nb); k = need - sA (saturating);
    Some k iff k <= mA. Nat ceil-div: (x + Nb - 1) / Nb. -/
def tippingPoint (a b : Count) : Option (Option Nat) :=
  if a.isValid && b.isValid then
    let na := a.intended; let nb := b.intended
    let target := (b.strictPasses + b.missing) * na
    let need := (target + nb - 1) / nb
    let k := need - a.strictPasses
    some (if k ≤ a.missing then some k else none)
  else none

def diffReport (a b : Count) (p : Premise) : Option DiffReport :=
  if a.isValid && b.isValid then
    let na := a.intended; let nb := b.intended
    let shareA : Rat := a.missing / na
    let shareB : Rat := b.missing / nb
    -- exact cross-multiplication, as in Rust (no floats):
    let sign' : Option Sign :=
      if (b.strictPasses + b.missing) * na < a.strictPasses * nb then some .aAboveB
      else if (a.strictPasses + a.missing) * nb < b.strictPasses * na then some .aBelowB
      else none
    some {
      lower := (a.strictPasses : Rat) / na - (b.strictPasses + b.missing) / nb,
      upper := (a.strictPasses + a.missing : Rat) / na - b.strictPasses / nb,
      width := shareA + shareB,
      missingShareA := shareA, missingShareB := shareB,
      signIdentified := sign',
      tippingPointA := (tippingPoint a b).getD none,
      premise := p, headlineEligible := headlineEligible p false }
  else none

/-! ## Theorems -/

theorem intended_eq (c : Count) : c.intended = c.scored + c.missing := rfl

theorem valid_iff (c : Count) :
    c.isValid = true ↔ 0 < c.scored + c.missing ∧ c.strictPasses ≤ c.scored := by
  unfold Count.isValid Count.intended
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem report_none_of_invalid (c : Count) (p : Premise) (h : c.isValid = false) :
    report c p = none := by simp [report, h]

theorem report_some_of_valid (c : Count) (p : Premise) (h : c.isValid = true) :
    (report c p).isSome := by simp [report, h]

theorem report_width_eq_share (c : Count) (p : Premise) (r : Report)
    (h : report c p = some r) : r.width = r.missingShare := by
  simp only [report] at h; split at h
  · injection h with h; rw [← h]
  · contradiction

theorem report_exact_endpoints (c : Count) (p : Premise) (r : Report)
    (h : report c p = some r) :
    r.lowerExact = (c.strictPasses, c.scored + c.missing) ∧
    r.upperExact = (c.strictPasses + c.missing, c.scored + c.missing) ∧
    r.intended = c.scored + c.missing := by
  simp only [report] at h; split at h
  · injection h with h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · contradiction

theorem report_gate_always_closed (c : Count) (p : Premise) (r : Report)
    (h : report c p = some r) : r.headlineEligible = false := by
  simp only [report] at h; split at h
  · injection h with h; rw [← h]; simp [headlineEligible]
  · contradiction

theorem naive_none_iff_no_scored (c : Count) (p : Premise) (r : Report)
    (h : report c p = some r) : r.naiveRate = none ↔ c.scored = 0 := by
  simp only [report] at h; split at h
  · injection h with h; rw [← h]; by_cases hs : 0 < c.scored <;> simp [hs] <;> omega
  · contradiction

theorem all_missing_full_range (m : Nat) (hm : 0 < m) (p : Premise) :
    ∃ r, report ⟨0, 0, m⟩ p = some r ∧ r.lower = 0 ∧ r.upper = 1 ∧
      r.naiveRate = none := by
  have hv : (⟨0, 0, m⟩ : Count).isValid = true := by
    simp [Count.isValid, Count.intended, hm]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (report_some_of_valid _ p hv)
  refine ⟨r, hr, ?_, ?_, ?_⟩ <;>
    · simp only [report, hv, ite_true] at hr
      injection hr with hr; rw [← hr]
      simp only [Count.intended, Nat.zero_add]
      have hmR : (0 : Rat) < m := by exact_mod_cast hm
      grind

theorem no_missing_collapses (s n : Nat) (hn : 0 < n) (hs : s ≤ n) (p : Premise) :
    ∃ r, report ⟨s, n, 0⟩ p = some r ∧ r.lower = r.upper ∧ r.width = 0 := by
  have hv : (⟨s, n, 0⟩ : Count).isValid = true := by
    simp [Count.isValid, Count.intended, hn, hs]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (report_some_of_valid _ p hv)
  refine ⟨r, hr, ?_, ?_⟩ <;>
    · simp only [report, hv, ite_true] at hr
      injection hr with hr; rw [← hr]
      simp only [Count.intended, Nat.add_zero]
      grind

theorem gate_truth_table :
    headlineEligible .discharged true = true ∧
    headlineEligible .discharged false = false ∧
    headlineEligible .declaredUndischarged true = false ∧
    headlineEligible .declaredUndischarged false = false := by
  decide

theorem tipping_none_of_invalid (a b : Count) (h : a.isValid = false) :
    tippingPoint a b = none := by simp [tippingPoint, h]

private theorem ceil_mul_ge (t nb : Nat) (h : 0 < nb) :
    t ≤ (t + nb - 1) / nb * nb := by
  have h1 := Nat.div_add_mod (t + nb - 1) nb
  have h2 := Nat.mod_lt (t + nb - 1) h
  rw [Nat.mul_comm nb] at h1
  omega

private theorem ceil_pred_mul_lt (t nb : Nat) (h : 0 < nb) (ht : 0 < t) :
    ((t + nb - 1) / nb - 1) * nb < t := by
  have h1 := Nat.div_add_mod (t + nb - 1) nb
  have h2 := Nat.mod_lt (t + nb - 1) h
  have h3 : 0 < (t + nb - 1) / nb := Nat.div_pos (by omega) h
  have h4 : ((t + nb - 1) / nb - 1) * nb = (t + nb - 1) / nb * nb - nb := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [Nat.mul_comm nb] at h1
  omega

/-- Tipping point is least: k reaches B's upper bound (cross form)
    and any smaller k' does not. -/
theorem tipping_least (a b : Count) (k : Nat)
    (h : tippingPoint a b = some (some k)) :
    (b.strictPasses + b.missing) * a.intended ≤ (a.strictPasses + k) * b.intended ∧
    ∀ k' < k, (a.strictPasses + k') * b.intended <
      (b.strictPasses + b.missing) * a.intended := by
  by_cases hv : (a.isValid && b.isValid) = true
  · by_cases hk : ((b.strictPasses + b.missing) * a.intended + b.intended - 1)
        / b.intended - a.strictPasses ≤ a.missing
    · simp only [tippingPoint, ite_eq_left hv, ite_eq_left hk] at h
      injection h with h; injection h with h
      have hnb : 0 < b.intended := by
        have hb : b.isValid = true := by
          cases hbv : b.isValid with
          | false => simp [hbv] at hv
          | true => rfl
        exact ((valid_iff b).mp hb).1
      have hreach : (b.strictPasses + b.missing) * a.intended ≤ (((b.strictPasses + b.missing) * a.intended + b.intended - 1) / b.intended) * b.intended := ceil_mul_ge ((b.strictPasses + b.missing) * a.intended) b.intended hnb
      constructor
      · have hle : (((b.strictPasses + b.missing) * a.intended + b.intended - 1) / b.intended) ≤ a.strictPasses + k := by omega
        exact Nat.le_trans hreach (Nat.mul_le_mul_right _ hle)
      · intro k' hk'
        have hlt : a.strictPasses + k' ≤ (((b.strictPasses + b.missing) * a.intended + b.intended - 1) / b.intended) - 1 := by omega
        have htpos : 0 < (b.strictPasses + b.missing) * a.intended := by
          cases Nat.eq_zero_or_pos ((b.strictPasses + b.missing) * a.intended) with
          | inl ht0 =>
            simp [ht0, Nat.div_eq_of_lt (by omega : b.intended - 1 < b.intended)] at h
            omega
          | inr hpos => exact hpos
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hlt)
          (ceil_pred_mul_lt ((b.strictPasses + b.missing) * a.intended) b.intended hnb htpos)
    · simp [tippingPoint, hv, hk] at h
  · simp [tippingPoint, hv] at h

theorem tipping_impossible_iff (a b : Count) (hv : (a.isValid && b.isValid) = true) :
    tippingPoint a b = some none ↔
    (a.strictPasses + a.missing) * b.intended <
      (b.strictPasses + b.missing) * a.intended := by
  simp only [tippingPoint, ite_eq_left hv]
  have hnb : 0 < b.intended := by
    have hb : b.isValid = true := by
      cases hbv : b.isValid with
      | false => simp [hbv] at hv
      | true => rfl
    exact ((valid_iff b).mp hb).1
  by_cases hk : (((b.strictPasses + b.missing) * a.intended + b.intended - 1) / b.intended) - a.strictPasses ≤ a.missing
  · simp [hk]
    have hle : (((b.strictPasses + b.missing) * a.intended + b.intended - 1) / b.intended) ≤ a.strictPasses + a.missing := by omega
    have := Nat.le_trans (ceil_mul_ge ((b.strictPasses + b.missing) * a.intended) b.intended hnb)
      (Nat.mul_le_mul_right _ hle)
    omega
  · simp [hk]
    have hlt : a.strictPasses + a.missing ≤ (((b.strictPasses + b.missing) * a.intended + b.intended - 1) / b.intended) - 1 := by omega
    have htpos : 0 < (b.strictPasses + b.missing) * a.intended := by
      cases Nat.eq_zero_or_pos ((b.strictPasses + b.missing) * a.intended) with
      | inl ht0 =>
        simp [ht0, Nat.div_eq_of_lt (by omega : b.intended - 1 < b.intended)] at hk
      | inr hpos => exact hpos
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hlt)
      (ceil_pred_mul_lt ((b.strictPasses + b.missing) * a.intended) b.intended hnb htpos)

theorem diff_none_of_invalid (a b : Count) (p : Premise) (h : a.isValid = false) :
    diffReport a b p = none := by simp [diffReport, h]

theorem diff_width_eq_shares (a b : Count) (p : Premise) (d : DiffReport)
    (h : diffReport a b p = some d) :
    d.width = d.missingShareA + d.missingShareB ∧ d.headlineEligible = false := by
  simp only [diffReport] at h; split at h
  · injection h with h; rw [← h]; exact ⟨rfl, by simp [headlineEligible]⟩
  · contradiction

/-- Sign soundness, cross form: aAboveB iff lower bound > 0. -/
theorem sign_above_iff (a b : Count) (p : Premise) (d : DiffReport)
    (h : diffReport a b p = some d) :
    d.signIdentified = some .aAboveB ↔
    (b.strictPasses + b.missing) * a.intended < a.strictPasses * b.intended := by
  simp only [diffReport] at h; split at h
  · injection h with h; rw [← h]
    by_cases h1 : (b.strictPasses + b.missing) * (a.scored + a.missing)
        < a.strictPasses * (b.scored + b.missing)
    · simp [h1, Count.intended]
    · by_cases h2 : (a.strictPasses + a.missing) * (b.scored + b.missing)
          < b.strictPasses * (a.scored + a.missing)
      · simp [h1, h2, Count.intended]
      · simp [h1, h2, Count.intended]
  · contradiction

theorem premise_names :
    Premise.asStr .declaredUndischarged = "declared_undischarged" ∧
    Premise.asStr .discharged = "discharged" ∧
    Sign.asStr .aAboveB = "a_above_b" ∧ Sign.asStr .aBelowB = "a_below_b" := by
  decide

/-! ## Refutations -/

/-- REFUTE naive ranking: A 105/168 naive 62.5% > B 110/190 naive
    57.9%, yet sign is not identified (attrition can flip it). -/
theorem refute_naive_ranking :
    ∃ d, diffReport ⟨105, 168, 32⟩ ⟨110, 190, 10⟩ .declaredUndischarged = some d ∧
      d.signIdentified = none := by
  refine ⟨_, rfl, ?_⟩; decide

/-- REFUTE free monotone tightening: upper bound exceeds naive rate
    when missing rows could all pass (50/100 observed, 100 missing). -/
theorem refute_monotone_unconditional :
    ∃ r, report ⟨50, 100, 100⟩ .declaredUndischarged = some r ∧
      r.naiveRate = some (1 / 2) ∧ r.upper = 3 / 4 := by
  refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [Count.intended] <;> grind

/-- REFUTE invalid-as-zero: impossible counts are refused. -/
theorem refute_invalid_zeroed :
    report ⟨5, 3, 0⟩ .declaredUndischarged = none ∧
    report ⟨0, 0, 0⟩ .discharged = none := by decide

/-- REFUTE zero-width opens gate: m=0, discharged premise, still
    closed without sealed sampling widening. -/
theorem refute_gate_zero_width :
    ∃ r, report ⟨7, 10, 0⟩ .discharged = some r ∧
      r.width = 0 ∧ r.headlineEligible = false := by
  refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [Count.intended, headlineEligible] <;> grind

/-- REFUTE sign-when-touching-zero: A s=1,m=2 vs B s=1,m=0 (N=3,1):
    lower cross form touches, sign not identified. -/
theorem refute_sign_touching_zero :
    ∃ d, diffReport ⟨1, 1, 2⟩ ⟨1, 1, 0⟩ .declaredUndischarged = some d ∧
      d.signIdentified = none := by
  refine ⟨_, rfl, ?_⟩; decide

end ManskiDirect

#print axioms ManskiDirect.tipping_least
#print axioms ManskiDirect.tipping_impossible_iff
#print axioms ManskiDirect.sign_above_iff
#print axioms ManskiDirect.refute_naive_ranking
#print axioms ManskiDirect.report_width_eq_share
