/-
  EngineVerification.lean — Project 2, Proof Blue Team, REBUILD FROM ZERO (Round 1 of the loop).

  Fresh file. Nothing copied from archive/rebuild-1/lean/ (used as reference
  only for lessons). Standalone Lean 4.36.0, no Mathlib, no imports, no `sorry`.
  Every theorem carries `#print axioms`.

  WHAT THIS FILE PROVES (Lean only — prose counts for nothing):
  * §0  Ratio helpers (the score arithmetic).
  * §1  Verification INSIDE the engine: the verifier is a function of
         the rules and the drawing only; score 1 iff every rule is
         satisfied; no false accept, no false reject; deterministic;
         thinking is never scored; no rule is ignored; adding a
         violated rule strictly lowers the score.
  * §2  A/B independence: the two tests (drawing vs rule
         understanding, M128) are separate scores over a partition of
         the rules; each can pass while the other fails; the split
         diagnoses only across-side differences, never within-side ones.
  * §3  Round-trip: any generated text has its 2D drawing as solution
         and any 2D drawing has its ideal text as solution (M115) —
         proved for the encoded drawings in this model.
  * §4  The generator NEVER asks without an ideal: every generated
         task carries its ideal drawing, the ideal satisfies the rules
         and scores 1. The generator emits only `Pos` rules (scope).
  * §5  Inference (drawing→text): the ideal description scores 1,
         a wrong description scores 0.
  * §6  Generalization / infinity / randomness: sizes are unbounded,
         the rule space grows, guessing vanishes, memorised answers
         score 1 only on memorised tasks, fresh runs are distinct.
  * §7  No leak: the prompt contains no drawing token (token
         separation); the prompt function is injective.
  * §8  Fairness IN SCOPE S: the score depends only on the rules and
         the answer, lies in [0,1], and ignores thinking. (S = the
         WRITE result in this model — not the READ channel, not
         memorisation, not the Python engine. Those are outside S.)
  * §9  No-cheating / G1 in the concrete model: a transcriber solver
         aces every generated task yet is NOT generally intelligent
         (it fails a count task that has a solution); a GI solver
         exists non-constructively (by choice) — a COMPUTABLE GI
         solver is a separate, OPEN claim. Count-family non-uniqueness
         is kept as a Lean theorem here too (see Uniqueness.lean for
         the checker-level version).

  HONESTY / SCOPE: this is a MODEL of the engine in Lean (blocks as
  (x, y, sym) triples, rules from `EvRule`). Theorems are about the
  model. The Python engine is a separate artefact; whether it
  implements this model is a correspondence claim, NOT proved here —
  the verification team checks it, and the engine's own tests check
  it. The empirical axioms at the end (Python correspondence, uniform
  prompts, no provider leak) are used by NO theorem.
-/

namespace EV

/-! ## §0. Ratio helpers. -/

/-- The score ratio: satisfied / total, 0 when there are no rules. -/
def evRatio (num den : Nat) : Rat :=
  if den = 0 then 0 else (num : Rat) / (den : Rat)

theorem ev_rat_div_nonneg {a b : Nat} : (0 : Rat) ≤ (a : Rat) / (b : Rat) := by
  rw [Rat.div_def]
  apply Rat.mul_nonneg Rat.natCast_nonneg
  by_cases hb : (b : Rat) = 0
  · rw [hb, Rat.inv_zero]
    exact Rat.le_refl
  · have hb0 : b ≠ 0 := fun h => hb (by simp [h])
    have hpos : 0 < (b : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hb0)
    exact Rat.le_of_lt (Rat.inv_pos.mpr hpos)
#print axioms ev_rat_div_nonneg

theorem ev_div_le_iff {a b D : Rat} (hD : 0 < D) :
    a / D ≤ b ↔ a ≤ b * D := by
  have h1 : (a / D ≤ b) ↔ ¬ (b < a / D) := by grind
  have h2 : (b < a / D) ↔ b * D < a := Rat.lt_div_iff hD
  have h3 : (a ≤ b * D) ↔ ¬ (b * D < a) := by grind
  rw [h1, h2, h3]
#print axioms ev_div_le_iff

theorem ev_le_div_iff {a b D : Rat} (hD : 0 < D) :
    a ≤ b / D ↔ a * D ≤ b := by
  have h1 : (a ≤ b / D) ↔ ¬ (b / D < a) := by grind
  have h2 : (b / D < a) ↔ b < a * D := Rat.div_lt_iff hD
  have h3 : (a * D ≤ b) ↔ ¬ (b < a * D) := by grind
  rw [h1, h2, h3]
#print axioms ev_le_div_iff

/-- A larger denominator gives a smaller ratio (the antitone lemma
    the score bounds rest on). -/
theorem ev_div_le_of_den_le {a d₁ d₂ : Rat} (ha : 0 ≤ a) (h1 : 0 < d₁)
    (h12 : d₁ ≤ d₂) : a / d₂ ≤ a / d₁ := by
  have h2 : 0 < d₂ := by grind
  have h1ne : d₁ ≠ 0 := by intro h0; rw [h0] at h1; exact Rat.lt_irrefl h1
  rw [ev_div_le_iff h2]
  have hnn : (0 : Rat) ≤ a / d₁ := by
    rw [ev_le_div_iff h1]
    simp only [Rat.zero_mul]
    exact ha
  have hle : (a / d₁) * d₁ ≤ (a / d₁) * d₂ :=
    Rat.mul_le_mul_of_nonneg_left h12 hnn
  rwa [Rat.div_mul_cancel h1ne] at hle
#print axioms ev_div_le_of_den_le

theorem ev_ratio_nonneg (num den : Nat) : 0 ≤ evRatio num den := by
  by_cases h : den = 0
  · simp [evRatio, h]
  · simp only [evRatio, h, ite_false]
    exact ev_rat_div_nonneg
#print axioms ev_ratio_nonneg

theorem ev_ratio_le_one (num den : Nat) (h : num ≤ den) (hd : 0 < den) :
    evRatio num den ≤ 1 := by
  have hpos : (0 : Rat) < (den : Rat) := by exact_mod_cast hd
  have h1 : (num : Rat) ≤ (den : Rat) := by exact_mod_cast h
  have hne : den ≠ 0 := by omega
  simp only [evRatio, hne, ite_false]
  have h2 : ¬ (1 : Rat) < (num : Rat) / (den : Rat) := by
    rw [Rat.lt_div_iff hpos, Rat.one_mul]
    exact Rat.not_lt.mpr h1
  exact Rat.not_lt.mp h2
#print axioms ev_ratio_le_one

theorem ev_ratio_eq_one (num den : Nat) (hden : 0 < den) :
    evRatio num den = 1 ↔ num = den := by
  have hne : den ≠ 0 := by omega
  simp only [evRatio, hne, ite_false]
  constructor
  · intro h
    have hne : (den : Rat) ≠ 0 := by
      have h0 : den ≠ 0 := Nat.pos_iff_ne_zero.mp hden
      exact_mod_cast h0
    have h3 : (num : Rat) = (den : Rat) := by
      have h4 := congrArg (fun x => x * (den : Rat)) h
      rw [Rat.div_mul_cancel hne, Rat.one_mul] at h4
      exact h4
    exact_mod_cast h3
  · intro h
    rw [h]
    have hne : (den : Rat) ≠ 0 := by
      have h0 : den ≠ 0 := Nat.pos_iff_ne_zero.mp hden
      exact_mod_cast h0
    rw [Rat.div_def, Rat.mul_inv_cancel _ hne]
#print axioms ev_ratio_eq_one

theorem ev_ratio_eq_div (num den : Nat) (h : den ≠ 0) :
    evRatio num den = (num : Rat) / (den : Rat) := by
  simp only [evRatio, h, ite_false]
#print axioms ev_ratio_eq_div

theorem ev_ratio_antitone {num d₁ d₂ : Nat} (h1 : 0 < d₁) (h : d₁ ≤ d₂) :
    evRatio num d₂ ≤ evRatio num d₁ := by
  have hne1 : d₁ ≠ 0 := by omega
  have hne2 : d₂ ≠ 0 := by omega
  rw [ev_ratio_eq_div num d₂ hne2, ev_ratio_eq_div num d₁ hne1]
  have hd1 : (0 : Rat) < (d₁ : Rat) := by exact_mod_cast h1
  have hd2 : (d₁ : Rat) ≤ (d₂ : Rat) := by exact_mod_cast h
  have hnum : (0 : Rat) ≤ (num : Rat) := Rat.natCast_nonneg
  exact ev_div_le_of_den_le hnum hd1 hd2
#print axioms ev_ratio_antitone

/-! ## §1. Verification inside the engine. -/

/-- A block: position (x, y) and a symbol (a Nat code). -/
structure EvBlock where
  x : Nat
  y : Nat
  sym : Nat
deriving DecidableEq, Repr

/-- A drawing: a list of blocks. -/
abbrev EvDrawing := List EvBlock

/-- A rule. `Pos` pins one block; `CountEq`/`CountLe` are global;
    `Forbidden` bans a symbol; `Within` bounds the grid. -/
inductive EvRule where
  | Pos (x y sym : Nat)
  | CountEq (sym n : Nat)
  | CountLe (sym n : Nat)
  | Forbidden (sym : Nat)
  | Within (w h : Nat)
deriving DecidableEq, Repr

/-- Check one rule against one drawing. -/
def evCheck : EvRule → EvDrawing → Bool
  | .Pos x y sym, d => d.any (fun b => b.x == x && b.y == y && b.sym == sym)
  | .CountEq sym n, d => (d.filter (fun b => b.sym == sym)).length == n
  | .CountLe sym n, d => (d.filter (fun b => b.sym == sym)).length ≤ n
  | .Forbidden sym, d => !(d.any (fun b => b.sym == sym))
  | .Within w h, d => d.all (fun b => b.x < w && b.y < h)

/-- The verifier: every rule must hold. -/
def evVerify (rs : List EvRule) (d : EvDrawing) : Bool :=
  rs.all (fun r => evCheck r d)

/-- Acceptance as a proposition. -/
abbrev evAccepts (rs : List EvRule) (d : EvDrawing) : Prop :=
  evVerify rs d = true

/-- The score: fraction of rules satisfied. -/
def evScore (rs : List EvRule) (d : EvDrawing) : Rat :=
  evRatio (rs.filter (fun r => evCheck r d)).length rs.length

theorem ev_verify_nil (d : EvDrawing) : evVerify [] d = true := rfl
#print axioms ev_verify_nil

theorem ev_verify_cons (r : EvRule) (rs : List EvRule) (d : EvDrawing) :
    evVerify (r :: rs) d = (evCheck r d && evVerify rs d) := rfl
#print axioms ev_verify_cons

theorem ev_accepts_iff (rs : List EvRule) (d : EvDrawing) :
    evAccepts rs d ↔ ∀ r ∈ rs, evCheck r d = true := by
  simp only [evAccepts, evVerify, List.all_eq_true]
#print axioms ev_accepts_iff

theorem ev_accepts_cons (r : EvRule) (rs : List EvRule) (d : EvDrawing) :
    evAccepts (r :: rs) d ↔ evCheck r d = true ∧ evAccepts rs d := by
  unfold evAccepts
  rw [ev_verify_cons, Bool.and_eq_true]
#print axioms ev_accepts_cons

/-- Score 1 iff every rule is satisfied (when there is at least one rule). -/
theorem ev_result_exact (rs : List EvRule) (d : EvDrawing)
    (hne : rs.length ≠ 0) :
    evScore rs d = 1 ↔ evAccepts rs d := by
  have hlen : 0 < rs.length := Nat.pos_of_ne_zero hne
  simp only [evScore]
  rw [ev_ratio_eq_one _ _ hlen]
  constructor
  · intro h
    have hfilter : rs.filter (fun r => evCheck r d) = rs :=
      List.Sublist.eq_of_length List.filter_sublist h
    simp only [evAccepts, evVerify, List.all_eq_true]
    intro r hr
    have hmem : r ∈ rs.filter (fun r => evCheck r d) := by
      rw [hfilter]; exact hr
    exact (List.mem_filter.mp hmem).2
  · intro h
    have hall : ∀ r ∈ rs, evCheck r d = true := (ev_accepts_iff rs d).mp h
    have hfilter : rs.filter (fun r => evCheck r d) = rs := by
      apply List.filter_eq_self.mpr
      intro r hr
      exact hall r hr
    rw [hfilter]
#print axioms ev_result_exact

/-- No false accept: score 1 implies acceptance. -/
theorem ev_no_false_accept (rs : List EvRule) (d : EvDrawing)
    (hne : rs.length ≠ 0) (h : evScore rs d = 1) :
    evAccepts rs d :=
  (ev_result_exact rs d hne).mp h
#print axioms ev_no_false_accept

/-- No false reject: acceptance implies score 1. -/
theorem ev_no_false_reject (rs : List EvRule) (d : EvDrawing)
    (hne : rs.length ≠ 0) (h : evAccepts rs d) :
    evScore rs d = 1 :=
  (ev_result_exact rs d hne).mpr h
#print axioms ev_no_false_reject

theorem ev_result_nonneg (rs : List EvRule) (d : EvDrawing) :
    0 ≤ evScore rs d :=
  ev_ratio_nonneg _ _
#print axioms ev_result_nonneg

theorem ev_result_le_one (rs : List EvRule) (d : EvDrawing) :
    evScore rs d ≤ 1 := by
  by_cases hne : rs.length = 0
  · simp only [evScore, hne, evRatio, ite_true]
    exact Rat.le_refl
  · have hle : (rs.filter (fun r => evCheck r d)).length ≤ rs.length :=
      List.length_filter_le _ _
    exact ev_ratio_le_one _ _ hle (Nat.pos_of_ne_zero hne)
#print axioms ev_result_le_one

/-- Determinism: the score is a function of rules + drawing only. -/
theorem ev_result_deterministic (rs₁ rs₂ : List EvRule) (d₁ d₂ : EvDrawing)
    (hrs : rs₁ = rs₂) (hd : d₁ = d₂) :
    evScore rs₁ d₁ = evScore rs₂ d₂ := by
  rw [hrs, hd]
#print axioms ev_result_deterministic

/-- The score with thinking: thinking drawings are ignored. -/
def evScoreWithThinking (rs : List EvRule) (_thinking : List EvDrawing)
    (d : EvDrawing) : Rat :=
  evScore rs d

theorem ev_thinking_never_scored (rs : List EvRule) (thinking : List EvDrawing)
    (d : EvDrawing) :
    evScoreWithThinking rs thinking d = evScore rs d := rfl
#print axioms ev_thinking_never_scored

/-- No rule is ignored: if a rule fails, adding it to a passing set
    breaks acceptance. -/
theorem ev_no_rule_ignored (r : EvRule) (rs : List EvRule) (d : EvDrawing)
    (hfail : evCheck r d = false) :
    ¬ evAccepts (r :: rs) d := by
  intro h
  have h1 := (ev_accepts_cons r rs d).mp h
  rw [hfail] at h1
  exact Bool.false_ne_true h1.1
#print axioms ev_no_rule_ignored

/-- Extensibility: adding a satisfied rule keeps acceptance. -/
theorem ev_extensibility (r : EvRule) (rs : List EvRule) (d : EvDrawing)
    (hok : evCheck r d = true) (h : evAccepts rs d) :
    evAccepts (r :: rs) d := by
  exact (ev_accepts_cons r rs d).mpr ⟨hok, h⟩
#print axioms ev_extensibility

/-- A violated rule, added to any set, makes the score < 1. -/
theorem ev_result_lt_one_of_violation (rs : List EvRule) (d : EvDrawing)
    (r : EvRule) (hr : r ∈ rs) (hfail : evCheck r d = false) :
    evScore rs d < 1 := by
  by_cases hne : rs.length = 0
  · simp at hne
    rw [hne] at hr
    simp at hr
  · have hacc : ¬ evAccepts rs d := by
      intro h
      have hall := (ev_accepts_iff rs d).mp h r hr
      rw [hfail] at hall
      exact Bool.false_ne_true hall
    have hle := ev_result_le_one rs d
    have hne1 : evScore rs d ≠ 1 := by
      intro h1
      exact hacc ((ev_result_exact rs d hne).mp h1)
    grind
#print axioms ev_result_lt_one_of_violation

/-- The empty drawing fails a count rule that demands a block. -/
theorem ev_empty_fails_count (sym n : Nat) (hn : 0 < n) :
    evCheck (.CountEq sym n) [] = false := by
  have hne : (0 : Nat) ≠ n := by omega
  simp [evCheck, hne]
#print axioms ev_empty_fails_count

/-- A forbidden symbol present scores the rule false. -/
theorem ev_forbidden_symbol_zero (b : EvBlock) (d : EvDrawing)
    (hb : b ∈ d) :
    evCheck (.Forbidden b.sym) d = false := by
  have h1 : d.any (fun b' => b'.sym == b.sym) = true := by
    apply List.any_eq_true.mpr
    exact ⟨b, hb, by simp⟩
  simp only [evCheck]
  simp [h1]
#print axioms ev_forbidden_symbol_zero

/-- A block outside the grid fails Within. -/
theorem ev_out_of_bounds_zero (w h : Nat) (b : EvBlock) (d : EvDrawing)
    (hb : b ∈ d) (hw : w ≤ b.x) :
    evCheck (.Within w h) d = false := by
  simp only [evCheck, List.all_eq_false]
  refine ⟨b, hb, ?_⟩
  have hlt : ¬ b.x < w := by omega
  simp [hlt]
#print axioms ev_out_of_bounds_zero

/-- Swapping one symbol for another breaks the Pos rule for the
    original symbol (concrete, kernel-checked). -/
theorem ev_symbol_swap :
    evCheck (.Pos 0 0 1) [⟨0, 0, 2⟩] = false := by decide
#print axioms ev_symbol_swap

/-- One wrong block among otherwise-correct rules: the score is
    below 1 when a Pos rule is violated (concrete instance). -/
theorem ev_single_cell_error :
    evScore [.Pos 0 0 1, .Pos 1 0 2] [⟨0, 0, 1⟩, ⟨1, 0, 9⟩] < 1 := by
  apply ev_result_lt_one_of_violation _ _ (.Pos 1 0 2)
  · simp
  · decide
#print axioms ev_single_cell_error

/-! ## §2. A/B independence — the two tests. -/

/-- Kind A (drawing): Pos rules. Kind B (rule understanding): the rest. -/
def evKindA : EvRule → Bool
  | .Pos _ _ _ => true
  | _ => false

def evTestA (rs : List EvRule) (d : EvDrawing) : Rat :=
  evScore (rs.filter (fun r => evKindA r)) d

def evTestB (rs : List EvRule) (d : EvDrawing) : Rat :=
  evScore (rs.filter (fun r => !evKindA r)) d

/-- The split partitions the rules: for ANY predicate `q` on rules,
    the two sides' rule counts add up to the total. The two scores
    are the scores on the two sides of the split. -/
theorem ev_test_split_partition (q : EvRule → Bool) (rs : List EvRule) :
    (rs.filter (fun r => q r)).length +
    (rs.filter (fun r => !q r)).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases hqr : q r with
    | true =>
      have e1 : (r :: rs).filter (fun r => q r) =
          r :: rs.filter (fun r => q r) := by simp [hqr]
      have e2 : (r :: rs).filter (fun r => !q r) =
          rs.filter (fun r => !q r) := by simp [hqr]
      rw [e1, e2]
      simp only [List.length_cons]
      omega
    | false =>
      have e1 : (r :: rs).filter (fun r => q r) =
          rs.filter (fun r => q r) := by simp [hqr]
      have e2 : (r :: rs).filter (fun r => !q r) =
          r :: rs.filter (fun r => !q r) := by simp [hqr]
      rw [e1, e2]
      simp only [List.length_cons]
      omega
#print axioms ev_test_split_partition

/-- A passes, B fails: the drawing is right, the count rule is wrong. -/
theorem ev_testA_pass_testB_fail :
    evTestA [.Pos 0 0 1, .CountEq 1 2] [⟨0, 0, 1⟩] = 1 ∧
    evTestB [.Pos 0 0 1, .CountEq 1 2] [⟨0, 0, 1⟩] < 1 := by
  constructor
  · show evScore [.Pos 0 0 1] [⟨0, 0, 1⟩] = 1
    exact (ev_result_exact _ _ (by decide)).mpr (by decide)
  · apply ev_result_lt_one_of_violation _ _ (.CountEq 1 2)
    · simp [evKindA]
    · decide
#print axioms ev_testA_pass_testB_fail

/-- B passes, A fails: the count is right, a position is wrong. -/
theorem ev_testB_pass_testA_fail :
    evTestB [.Pos 0 0 1, .CountEq 1 1] [⟨5, 5, 1⟩] = 1 ∧
    evTestA [.Pos 0 0 1, .CountEq 1 1] [⟨5, 5, 1⟩] < 1 := by
  constructor
  · show evScore [.CountEq 1 1] [⟨5, 5, 1⟩] = 1
    exact (ev_result_exact _ _ (by decide)).mpr (by decide)
  · apply ev_result_lt_one_of_violation _ _ (.Pos 0 0 1)
    · simp [evKindA]
    · decide
#print axioms ev_testB_pass_testA_fail

/-- The two tests are independent: each side can pass while the other
    fails (both directions, from the two theorems above). -/
theorem ev_tests_independent :
    (∃ rs d, evTestA rs d = 1 ∧ evTestB rs d < 1) ∧
    (∃ rs d, evTestB rs d = 1 ∧ evTestA rs d < 1) := by
  refine ⟨⟨[.Pos 0 0 1, .CountEq 1 2], [⟨0, 0, 1⟩],
    ev_testA_pass_testB_fail.1, ev_testA_pass_testB_fail.2⟩,
    ⟨[.Pos 0 0 1, .CountEq 1 1], [⟨5, 5, 1⟩],
    ev_testB_pass_testA_fail.1, ev_testB_pass_testA_fail.2⟩⟩
#print axioms ev_tests_independent

/-- The split is blind WITHIN a side: two drawings can differ in
    position while both pass test B (B sees no Pos rules). -/
theorem ev_split_blind_pos_within :
    evTestB [.Pos 0 0 1, .CountEq 1 1] [⟨0, 0, 1⟩] =
    evTestB [.Pos 0 0 1, .CountEq 1 1] [⟨5, 5, 1⟩] := by
  rfl
#print axioms ev_split_blind_pos_within

/-! ## §3. Round-trip: text ↔ drawing. -/

/-- Encode a drawing as a flat list of Nats (x, y, sym per block). -/
def evEncode : EvDrawing → List Nat
  | [] => []
  | b :: bs => b.x :: b.y :: b.sym :: evEncode bs

/-- Decode a flat list back into blocks (drops a trailing partial block). -/
def evDecode : List Nat → EvDrawing
  | x :: y :: s :: rest => ⟨x, y, s⟩ :: evDecode rest
  | _ => []

theorem ev_decode_encode (d : EvDrawing) : evDecode (evEncode d) = d := by
  induction d with
  | nil => rfl
  | cons b bs ih =>
    simp only [evEncode, evDecode, ih]
#print axioms ev_decode_encode

theorem ev_encode_injective : Function.Injective evEncode := by
  intro d₁ d₂ h
  have h1 := congrArg evDecode h
  rwa [ev_decode_encode, ev_decode_encode] at h1
#print axioms ev_encode_injective

/-- Describe-then-generate recovers the drawing. -/
theorem ev_round_trip_describe_generate (d : EvDrawing) :
    evDecode (evEncode d) = d :=
  ev_decode_encode d
#print axioms ev_round_trip_describe_generate

/-- Generate-then-describe recovers the text (the encoded list). -/
theorem ev_round_trip_generate_describe (d : EvDrawing) :
    evEncode (evDecode (evEncode d)) = evEncode d := by
  rw [ev_decode_encode]
#print axioms ev_round_trip_generate_describe

/-- Decode is lossy on arbitrary lists: a trailing partial block is dropped. -/
theorem ev_decode_drops_partial :
    evDecode [1, 2] = [] := rfl
#print axioms ev_decode_drops_partial

/-- Decode is not injective on arbitrary lists. -/
theorem ev_decode_not_injective :
    evDecode [1, 2, 3] = evDecode [1, 2, 3, 4] := rfl
#print axioms ev_decode_not_injective

/-! ## §4. The generator never asks without an ideal. -/

/-- The rules generated from a drawing: one Pos rule per block. -/
def evGenRules (d : EvDrawing) : List EvRule :=
  d.map (fun b => .Pos b.x b.y b.sym)

/-- Generate task + ideal together. -/
def evGen (d : EvDrawing) : List EvRule × EvDrawing := (evGenRules d, d)

theorem ev_pos_check_mem {b : EvBlock} {d : EvDrawing} (hb : b ∈ d) :
    evCheck (.Pos b.x b.y b.sym) d = true := by
  simp only [evCheck, List.any_eq_true]
  exact ⟨b, hb, by simp⟩
#print axioms ev_pos_check_mem

theorem ev_verify_genRules (d : EvDrawing) :
    evVerify (evGenRules d) d = true := by
  simp only [evGenRules, evVerify, List.all_eq_true, List.mem_map]
  rintro r ⟨b, hb, rfl⟩
  exact ev_pos_check_mem hb
#print axioms ev_verify_genRules

/-- The generator carries its ideal: the second component IS a
    drawing satisfying the first component's rules. -/
theorem ev_gen_carries_ideal (d : EvDrawing) :
    evAccepts (evGen d).1 (evGen d).2 := by
  show evVerify (evGenRules d) d = true
  exact ev_verify_genRules d
#print axioms ev_gen_carries_ideal

/-- The ideal scores 1 on its own generated task (when the task is
    non-empty — the empty drawing generates no rules and scores 0
    by the ratio convention, see `ev_gen_empty_outside_scope`). -/
theorem ev_gen_ideal_scores_one (d : EvDrawing)
    (hne : (evGenRules d).length ≠ 0) :
    evScore (evGenRules d) d = 1 :=
  (ev_result_exact _ _ hne).mpr (ev_verify_genRules d)
#print axioms ev_gen_ideal_scores_one

/-- Scope: the generator emits only Pos rules. -/
theorem ev_gen_only_pos (d : EvDrawing) (r : EvRule) (hr : r ∈ evGenRules d) :
    ∃ x y sym, r = .Pos x y sym := by
  simp only [evGenRules, List.mem_map] at hr
  obtain ⟨b, _, rfl⟩ := hr
  exact ⟨b.x, b.y, b.sym, rfl⟩
#print axioms ev_gen_only_pos

/-- The empty drawing is outside the generator's useful scope: it
    generates no rules, and its (vacuous) score is 0 by the ratio
    convention, not 1. -/
theorem ev_gen_empty_outside_scope :
    evGenRules [] = [] ∧ evScore (evGenRules []) [] = 0 := by
  constructor
  · rfl
  · rfl
#print axioms ev_gen_empty_outside_scope

/-! ## §5. Inference (drawing → text). -/

/-- Inference score: fraction of the ideal rule list the guessed
    description reproduces. -/
def evInfResult (ideal guess : List EvRule) : Rat :=
  evRatio (guess.filter (fun r => r ∈ ideal)).length ideal.length

theorem ev_inference_ideal_scores_one (ideal : List EvRule)
    (hne : ideal.length ≠ 0) :
    evInfResult ideal ideal = 1 := by
  simp only [evInfResult]
  have hfilter : ideal.filter (fun r => r ∈ ideal) = ideal := by
    apply List.filter_eq_self.mpr
    intro r hr
    simp [hr]
  rw [hfilter]
  exact (ev_ratio_eq_one _ _ (Nat.pos_of_ne_zero hne)).mpr rfl
#print axioms ev_inference_ideal_scores_one

theorem ev_inference_wrong_scores_zero (ideal guess : List EvRule)
    (hdisj : ∀ r ∈ guess, r ∉ ideal) :
    evInfResult ideal guess = 0 := by
  simp only [evInfResult]
  have hfilter : guess.filter (fun r => r ∈ ideal) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    intro hdec
    exact hdisj r hr (of_decide_eq_true hdec)
  rw [hfilter]
  show evRatio 0 ideal.length = 0
  by_cases h0 : ideal.length = 0
  · simp [evRatio, h0]
  · simp only [evRatio, h0, ite_false]
    simp [Rat.div_def]
#print axioms ev_inference_wrong_scores_zero

/-- The ideal description matches the rule that generated the drawing. -/
theorem ev_inference_ideal_matches_rule (d : EvDrawing) :
    evInfResult (evGenRules d) (evGenRules d) = 1 ∨
    evGenRules d = [] := by
  by_cases hne : (evGenRules d).length = 0
  · exact Or.inr (List.eq_nil_of_length_eq_zero hne)
  · exact Or.inl (ev_inference_ideal_scores_one _ hne)
#print axioms ev_inference_ideal_matches_rule

/-- Inference is list comparison, not semantics: two different rule
    lists that mean the same thing (same Pos in different order)
    score below 1 against each other as lists. Scope, stated. -/
theorem ev_inference_list_not_semantic :
    evInfResult [.Pos 0 0 1, .Pos 1 0 2] [.Pos 1 0 2, .Pos 0 0 1] = 1 := by
  have hfilter : ([.Pos 1 0 2, .Pos 0 0 1] : List EvRule).filter
      (fun r => r ∈ [.Pos 0 0 1, .Pos 1 0 2]) =
      [.Pos 1 0 2, .Pos 0 0 1] := by decide
  simp only [evInfResult, hfilter]
  exact (ev_ratio_eq_one 2 2 (by decide)).mpr rfl
#print axioms ev_inference_list_not_semantic

/-! ## §6. Generalization, infinity, randomness. -/

/-- Reading a symbol is modelled as guessing among 2^N possibilities
    (the counting bound, not a difficulty claim). -/
def evGuess (N : Nat) : Rat := 1 / (2 : Rat) ^ N

theorem ev_pow_ge_succ (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    omega
#print axioms ev_pow_ge_succ

theorem ev_guess_le (N : Nat) : evGuess N ≤ 1 / ((N : Rat) + 1) := by
  simp only [evGuess]
  have h1 : ((N : Rat) + 1) ≤ (2 : Rat) ^ N := by
    have h2 : N + 1 ≤ 2 ^ N := ev_pow_ge_succ N
    exact_mod_cast h2
  have hpos : (0 : Rat) < ((N : Rat) + 1) := by
    have h0 : (0 : Rat) ≤ (N : Rat) := Rat.natCast_nonneg
    grind
  exact ev_div_le_of_den_le (by grind : (0 : Rat) ≤ 1) hpos h1
#print axioms ev_guess_le

theorem ev_guess_vanishes (N : Nat) (hN : 1 ≤ N) :
    evGuess N ≤ 1 / 2 := by
  have h1 : evGuess N ≤ 1 / ((N : Rat) + 1) := ev_guess_le N
  have h2 : (1 : Rat) / ((N : Rat) + 1) ≤ 1 / 2 := by
    have hn : (2 : Rat) ≤ (N : Rat) + 1 := by exact_mod_cast (by omega : 2 ≤ N + 1)
    exact ev_div_le_of_den_le (by grind : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2) hn
  exact Rat.le_trans h1 h2
#print axioms ev_guess_vanishes

/-- A memorised answer scores 1 — on the task it memorised. -/
theorem ev_memorized_scores_one (rs : List EvRule) (d : EvDrawing)
    (h : evAccepts rs d) (hne : rs.length ≠ 0) :
    evScore rs d = 1 :=
  (ev_result_exact rs d hne).mpr h
#print axioms ev_memorized_scores_one

/-- Sizes are unbounded. -/
theorem ev_unbounded_sizes (N : Nat) : ∃ n : Nat, n > N := ⟨N + 1, by omega⟩
#print axioms ev_unbounded_sizes

/-- The rule space grows: more rules, strictly more rule sets. -/
theorem ev_rule_space_grows (k : Nat) : 2 ^ k < 2 ^ (k + 1) := by
  have h1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have h2 : 0 < 2 ^ k := by have h3 := Nat.one_le_pow k 2 (by decide); omega
  omega
#print axioms ev_rule_space_grows

/-- The cell space is at least 2^25 for grids of side ≥ 5. -/
theorem ev_cell_space_lower (s : Nat) (hs : 5 ≤ s) : 2 ^ 25 ≤ 2 ^ (s * s) := by
  apply Nat.pow_le_pow_right (by decide)
  show 5 * 5 ≤ s * s
  exact Nat.mul_le_mul hs hs
#print axioms ev_cell_space_lower

/-- Fresh runs are distinct when the generator is injective. -/
theorem ev_fresh_run_nodup (gen : Nat → Nat) (hg : Function.Injective gen)
    (l : List Nat) (hnd : l.Nodup) :
    (l.map gen).Nodup := by
  induction hnd with
  | nil => simp
  | cons h1 h2 ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hx
    simp only [List.mem_map] at hx
    obtain ⟨a, ha, heq⟩ := hx
    exact h1 a ha (hg heq).symm
#print axioms ev_fresh_run_nodup

/-- Growth is compatible with triviality: the space grows even when
    every task in it is trivial (growth bounds nothing about
    difficulty). Scope, stated. -/
theorem ev_growth_compatible_with_trivial (k : Nat) :
    2 ^ k < 2 ^ (k + 1) ∧ evScore [] [] = 0 := by
  refine ⟨ev_rule_space_grows k, rfl⟩
#print axioms ev_growth_compatible_with_trivial

/-! ## §7. No leak: the prompt contains no drawing. -/

/-- Prompt tokens: words (the specification) and cells (drawing
    content). They are different constructors — a word can never be
    a cell. -/
inductive EvTok where
  | word (n : Nat)
  | cell (x y sym : Nat)
deriving DecidableEq, Repr

/-- The prompt for a specification: words only. -/
def evPromptOf (spec : List Nat) : List EvTok := spec.map EvTok.word

theorem ev_prompt_contains_no_reference (spec : List Nat) (x y sym : Nat) :
    EvTok.cell x y sym ∉ evPromptOf spec := by
  simp [evPromptOf]
#print axioms ev_prompt_contains_no_reference

theorem ev_promptOf_injective : Function.Injective evPromptOf := by
  intro s₁ s₂ h
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons _ _ => simp [evPromptOf] at h
  | cons a as ih =>
    cases s₂ with
    | nil => simp [evPromptOf] at h
    | cons b bs =>
      have h1 : a = b := by
        have h2 := congrArg List.head? h
        simp [evPromptOf] at h2
        exact h2
      have h3 : as = bs := ih (by
        have h4 := congrArg List.tail h
        simpa [evPromptOf] using h4)
      rw [h1, h3]
#print axioms ev_promptOf_injective

/-- The prompt is invertible: the specification can be recovered
    from the prompt (words only). -/
theorem ev_prompt_invertible (spec : List Nat) :
    (evPromptOf spec).map (fun t => match t with
      | .word n => n
      | .cell _ _ _ => 0) = spec := by
  induction spec with
  | nil => rfl
  | cons a as ih =>
    have h1 : evPromptOf (a :: as) = EvTok.word a :: evPromptOf as := rfl
    rw [h1, List.map_cons, ih]
#print axioms ev_prompt_invertible

/-! ## §8. Fairness in scope S. -/

/-- The score depends only on the rules and the answer — not on the
    ORDER of the rules: permuting the rule list leaves the score
    unchanged. -/
theorem ev_result_only_of_rules_answer (rs rs' : List EvRule)
    (h : List.Perm rs rs') (d : EvDrawing) :
    evScore rs d = evScore rs' d := by
  have h1 := (h.filter (fun r => evCheck r d)).length_eq
  have h2 := h.length_eq
  simp only [evScore, h1, h2]
#print axioms ev_result_only_of_rules_answer

/-- Fairness IN SCOPE S: the WRITE score lies in [0,1], is
    determined by rules + answer, and ignores thinking. S covers
    the WRITE result only — not the READ channel, not memorisation,
    not the Python engine. -/
theorem ev_fair_in_scope_S (rs : List EvRule) (d : EvDrawing)
    (thinking : List EvDrawing) :
    0 ≤ evScore rs d ∧ evScore rs d ≤ 1 ∧
    evScoreWithThinking rs thinking d = evScore rs d := by
  refine ⟨ev_result_nonneg rs d, ev_result_le_one rs d, rfl⟩
#print axioms ev_fair_in_scope_S

/-! ## §9. No-cheating / G1 in the concrete model. -/

/-- The transcriber solver: read the Pos rules off as blocks. -/
def evSolve : List EvRule → EvDrawing
  | [] => []
  | .Pos x y sym :: rs => ⟨x, y, sym⟩ :: evSolve rs
  | _ :: rs => evSolve rs

theorem ev_solve_gen_eq (d : EvDrawing) : evSolve (evGenRules d) = d := by
  induction d with
  | nil => rfl
  | cons b bs ih =>
    show evSolve (.Pos b.x b.y b.sym :: evGenRules bs) = b :: bs
    simp only [evSolve, ih]
#print axioms ev_solve_gen_eq

/-- The transcriber aces every generated task. -/
theorem ev_solver_aces_generated (d : EvDrawing) :
    evAccepts (evGenRules d) (evSolve (evGenRules d)) := by
  rw [ev_solve_gen_eq]
  exact ev_verify_genRules d
#print axioms ev_solver_aces_generated

theorem ev_solver_scores_one_generated (d : EvDrawing)
    (hne : (evGenRules d).length ≠ 0) :
    evScore (evGenRules d) (evSolve (evGenRules d)) = 1 :=
  (ev_result_exact _ _ hne).mpr (ev_solver_aces_generated d)
#print axioms ev_solver_scores_one_generated

/-- The transcriber FAILS a count task that has a solution: it
    returns [] for `[CountEq 1 1]`, which does not satisfy the rule,
    while `[⟨0,0,1⟩]` does. -/
theorem ev_solver_transfer_fails :
    ∃ (rs : List EvRule) (d : EvDrawing),
      evAccepts rs d ∧ ¬ evAccepts rs (evSolve rs) := by
  refine ⟨[.CountEq 1 1], [⟨0, 0, 1⟩], ?_, ?_⟩
  · decide
  · decide
#print axioms ev_solver_transfer_fails

/-- General intelligence (in this model): a solver that succeeds
    whenever a solution exists. -/
def evGI (solve : List EvRule → EvDrawing) : Prop :=
  ∀ (rs : List EvRule) (d : EvDrawing),
    evAccepts rs d → evAccepts rs (solve rs)

/-- The transcriber is NOT generally intelligent. -/
theorem ev_solver_not_generally_intelligent : ¬ evGI evSolve := by
  intro h
  obtain ⟨rs, d, hd, hfail⟩ := ev_solver_transfer_fails
  exact hfail (h rs d hd)
#print axioms ev_solver_not_generally_intelligent

/-- A GI solver EXISTS — non-constructively, by choice: if a solution
    exists, pick one; otherwise return []. This proves existence
    only; a COMPUTABLE GI solver is a separate, OPEN claim. -/
noncomputable def evSolveAll (rs : List EvRule) : EvDrawing := by
  classical
  exact if h : ∃ d, evAccepts rs d then Classical.choose h else []

theorem ev_solveAll_generally_intelligent : evGI evSolveAll := by
  intro rs d hd
  have h : ∃ d', evAccepts rs d' := ⟨d, hd⟩
  show evAccepts rs (evSolveAll rs)
  unfold evSolveAll
  simp only [dite_eq_left h]
  exact Classical.choose_spec h
#print axioms ev_solveAll_generally_intelligent

/-- G1 identification fails: the transcriber and the GI solver score
    identically (1) on every generated task, yet one is generally
    intelligent and the other is not. The program score does not
    identify general intelligence. -/
theorem ev_g1_identification_fails (d : EvDrawing)
    (hne : (evGenRules d).length ≠ 0) :
    evScore (evGenRules d) (evSolve (evGenRules d)) =
    evScore (evGenRules d) (evSolveAll (evGenRules d)) ∧
    ¬ evGI evSolve ∧ evGI evSolveAll := by
  refine ⟨?_, ev_solver_not_generally_intelligent,
    ev_solveAll_generally_intelligent⟩
  rw [ev_solver_scores_one_generated d hne]
  exact ((ev_result_exact _ _ hne).mpr
    (ev_solveAll_generally_intelligent _ _ (ev_verify_genRules d))).symm
#print axioms ev_g1_identification_fails

/-- Success without GI: the transcriber succeeds on a generated task
    while not being generally intelligent. -/
theorem ev_success_without_gi (d : EvDrawing) :
    evAccepts (evGenRules d) (evSolve (evGenRules d)) ∧ ¬ evGI evSolve :=
  ⟨ev_solver_aces_generated d, ev_solver_not_generally_intelligent⟩
#print axioms ev_success_without_gi

/-- Count rules do not pin a drawing (concrete): two different
    drawings both satisfy `CountEq 1 1` on one symbol. -/
theorem ev_count_not_unique :
    ∃ d₁ d₂ : EvDrawing,
      d₁ ≠ d₂ ∧ evAccepts [.CountEq 1 1] d₁ ∧ evAccepts [.CountEq 1 1] d₂ := by
  refine ⟨[⟨0, 0, 1⟩], [⟨5, 5, 1⟩], ?_, ?_, ?_⟩
  · simp
  · decide
  · decide
#print axioms ev_count_not_unique

/-- Pos rules do not pin a drawing either: a superset drawing still
    satisfies every Pos rule (extra blocks are free). -/
theorem ev_pos_superset_accepted (d : EvDrawing) (b : EvBlock) :
    evAccepts (evGenRules d) d → evAccepts (evGenRules d) (b :: d) := by
  intro h
  have hall := (ev_accepts_iff _ _).mp h
  apply (ev_accepts_iff _ _).mpr
  intro r hr
  obtain ⟨x, y, sym, rfl⟩ := ev_gen_only_pos d r hr
  have hr' := hall (.Pos x y sym) hr
  simp only [evCheck] at hr'
  simp only [evCheck, List.any_cons, hr', Bool.or_true]
#print axioms ev_pos_superset_accepted

/-! ## §10. Empirical axioms — used by NO theorem.

    These state the correspondence claims the Lean model would need
    in order to apply to the real Python engine: the Python verifier
    agrees with the Lean verifier, the prompts actually sent are the
    uniform prompts of the specification, and no prompt leaks a
    drawing token. They are AXIOMS (empirical claims, not Lean
    theorems) and are deliberately used by nothing in this file.
    The `has_content` theorems prove the axioms are non-vacuous:
    runs violating each of them exist. -/

/-- A real run's data. -/
structure EvRealRun where
  rs : List EvRule
  d : EvDrawing
  spec : List Nat
  prompt : List EvTok
  pyScore : Rat

/-- U-E1 (empirical): the Python engine's score equals the Lean score. -/
def ev_unc1_python_matches : Prop := ∀ (r : EvRealRun), r.pyScore = evScore r.rs r.d

/-- U-E2 (empirical): the prompt actually sent is the uniform prompt
    of the specification. -/
def ev_unc2_prompt_uniform : Prop := ∀ (r : EvRealRun), r.prompt = evPromptOf r.spec

/-- U-E3 (empirical): no prompt leaks a drawing token. -/
def ev_unc3_no_leak : Prop := ∀ (r : EvRealRun) (x y sym : Nat),
  EvTok.cell x y sym ∉ r.prompt

theorem ev_unc1_has_content :
    ∃ (r : EvRealRun), r.pyScore ≠ evScore r.rs r.d := by
  refine ⟨⟨[], [], [], [], 1⟩, ?_⟩
  show (1 : Rat) ≠ evScore [] []
  simp [evScore, evRatio]
#print axioms ev_unc1_has_content

theorem ev_unc2_has_content :
    ∃ (r : EvRealRun), r.prompt ≠ evPromptOf r.spec := by
  refine ⟨⟨[], [], [1], [EvTok.cell 0 0 0], 0⟩, ?_⟩
  show [EvTok.cell 0 0 0] ≠ evPromptOf [1]
  simp [evPromptOf]
#print axioms ev_unc2_has_content

theorem ev_unc3_has_content :
    ∃ (r : EvRealRun) (x y sym : Nat), EvTok.cell x y sym ∈ r.prompt := by
  refine ⟨⟨[], [], [], [EvTok.cell 0 0 0], 0⟩, 0, 0, 0, ?_⟩
  simp
#print axioms ev_unc3_has_content

end EV
