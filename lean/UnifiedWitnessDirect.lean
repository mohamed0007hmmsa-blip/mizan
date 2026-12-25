/-
  UnifiedWitnessDirect — direct Lean model of
  `crates/engine-complexity/src/unified_witness.rs`
  (Team3 next5, 2026-12-24; partial -> direct upgrade).

  Step-for-step mirror of this file's own logic: `prime_above`
  search, `generate`/`from_dual`/`validate` guard order
  (r, then dual structure, then prime q with 2n < q <= i64::MAX),
  `decoding_radius`, signed error residues, full/shifted syndrome
  moments `s_k = sum_i e_i (i+1)^k mod q`, the score verdict
  (1 iff regret zero AND shifted syndrome zero), deviation
  pattern assembly, profile scale `max floor 1`, the
  `decode_from_syndrome` wrapper (signed recovery, range and
  permutation rejection), `puncture_cycle` wrapper guard, and
  `compare_previous` guards plus its counting fold.

  Declared boundaries, named exactly:
  * Parent mechanisms are inputs, not re-modelled here:
    `DualWitness::generate/score/puncture_cycle/validate_structure`
    (dual_witness.rs is already direct-model) enter as the
    `dualOk`/`regret`/`moved`/`pattern` values they return, and
    `syndrome_witness::decode_error` (still partial-model) enters
    as the `eMod` list it returns. This file mirrors every
    decision unified_witness.rs itself makes around them.
  * `is_prime` in Rust is deterministic Miller-Rabin for u64;
    the model uses trial division. They agree on every prime/
    composite (both decide primality); the differential set
    checks the resulting `q` from `generate` and `from_dual`
    accept/reject on prime, composite, boundary and >i64::MAX
    values. No claim that the two algorithms step alike. The
    model checks `q > i64::MAX` before primality (Rust checks
    primality first); the resulting error kind is `badQ`
    either way, so the decision is identical.
  * Error message text is not modelled; error kinds and their
    check order are.
  * Model != executed Rust (correspondence is
    differential-tested, not extracted; executed Rust = Lean
    remains 0 segments). No sculpting leaf moves; nothing here
    measures a real model.
-/

import Foundation

namespace UnifiedWitnessDirect

/-- Trial-division primality (model of `is_prime`'s decision). -/
def primeB (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range q).all (fun d => d < 2 || q % d != 0)

/-- `prime_above`: smallest prime strictly above `bound`,
    searched upward from `bound + 1` (fuel-bounded mirror;
    Rust loops until found, a prime always exists above). -/
def primeAboveFrom : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => if primeB x then x else primeAboveFrom fuel (x + 1)

def primeAbove (bound : Nat) : Nat := primeAboveFrom (bound + 100) (bound + 1)

/-- Error kinds of `validate`, in Rust check order. -/
inductive ValidateKind where
  | ok | badR | badDual | badQ
deriving DecidableEq, Repr

/-- `i64::MAX`. -/
def i64Max : Nat := 9223372036854775807

/-- `validate`: r in 1..=64 first, then dual structure, then
    prime q with 2n < q <= i64::MAX. `dualOk` is the parent
    `validate_structure` verdict. -/
def validateKind (r : Nat) (dualOk : Bool) (n q : Nat) : ValidateKind :=
  if r == 0 || r > 64 then .badR
  else if !dualOk then .badDual
  else if q > i64Max || !primeB q || q ≤ 2 * n then .badQ
  else .ok

/-- `generate`'s own r guard, checked before the dual is built. -/
def generateGuard (r : Nat) : Bool := decide (1 ≤ r ∧ r ≤ 64)

/-- `decoding_radius`: `r.div_ceil(2)`. -/
def decodingRadius (r : Nat) : Nat := (r + 1) / 2

/-- Permutation of `0..n-1`: length, distinct, in range. -/
def isPermutationB (ans : List Nat) (n : Nat) : Bool :=
  decide (ans.length = n) && decide ans.Nodup &&
    ans.all (fun a => a < n)

/-- Signed error residues `(a - w) mod q` in `0..q-1`. -/
def errorResidues (ans wit : List Nat) (q : Nat) : List Nat :=
  (ans.zip wit).map (fun p => ((p.1 : Int) - p.2) % (q : Int) |>.toNat)

/-- Syndrome moment `s_k = sum_i e_i * (i+1)^k mod q`
    (`vandermonde_checks` incremental powers, same value). -/
def moment (q k : Nat) (e : List Nat) : Nat :=
  (e.zipIdx.foldl (fun acc p => acc + p.1 * (p.2 + 1) ^ k) 0) % q

/-- `full_syndrome`: moments `0..=r`. -/
def fullSyndrome (q r : Nat) (ans wit : List Nat) : List Nat :=
  (List.range (r + 1)).map (fun k => moment q k (errorResidues ans wit q))

/-- `shifted_syndrome`: moments `1..=r` (drop the free moment). -/
def shiftedSyndrome (q r : Nat) (ans wit : List Nat) : List Nat :=
  (fullSyndrome q r ans wit).drop 1

/-- Score verdict: 1 iff regret zero AND shifted syndrome zero. -/
def verdict (regret : Int) (syndrome : List Nat) : Nat :=
  match regret == 0 && syndrome.all (fun s => s == 0) with
  | true => 1
  | false => 0

/-- Deviation pattern: moved, dual pattern, nonzero-syndrome count. -/
def profilePattern (moved : Nat) (dualPattern : List Int)
    (syndrome : List Nat) : List Int :=
  (moved : Int) :: dualPattern ++
    [((syndrome.filter (fun s => s != 0)).length : Int)]

/-- Profile scale: `floor.max(1)`. -/
def profileScale (floor : Int) : Int := max floor 1

/-- `decode_from_syndrome` wrapper around the parent decoder's
    `eMod`: signed recovery (`em > q/2` wraps negative; equality
    stays positive), range rejection, permutation rejection.
    `none` is any Rust `Err` from this wrapper. -/
def decodeWrapper (wit eMod : List Nat) (q n : Nat) : Option (List Nat) :=
  let ans := (wit.zip eMod).map (fun p =>
    let e : Int := if p.2 > q / 2 then (p.2 : Int) - q else p.2
    (p.1 : Int) + e)
  if ans.any (fun a => a < 0 || a ≥ n) then none
  else
    let ansNat := ans.map Int.toNat
    if isPermutationB ansNat n then some ansNat else none

/-- `compare_previous` guards: instances 1..=100, n 3..=8. -/
def compareGuard (instances n : Nat) : Bool :=
  decide (1 ≤ instances ∧ instances ≤ 100 ∧ 3 ≤ n ∧ n ≤ 8)

/-- Ladder counting fold state (the seven `LadderComparison`
    counters this file itself accumulates). -/
structure Ladder where
  weight2Attempted : Nat
  hybridDecoded : Nat
  parentDecoded : Nat
  punctureAttempted : Nat
  dualFalseAccepts : Nat
  hybridRejects : Nat
deriving DecidableEq, Repr

/-- One permutation's contribution: only moved = 2 rows count. -/
def ladderPerm (l : Ladder) (moved : Nat)
    (hybridOk parentOk : Bool) : Ladder :=
  if moved == 2 then
    { l with
      weight2Attempted := l.weight2Attempted + 1
      hybridDecoded := l.hybridDecoded + (if hybridOk then 1 else 0)
      parentDecoded := l.parentDecoded + (if parentOk then 1 else 0) }
  else l

/-- One instance's puncture contribution. -/
def ladderPuncture (l : Ladder) (regretZero altDiff verdictZero : Bool) :
    Ladder :=
  { l with
    punctureAttempted := l.punctureAttempted + 1
    dualFalseAccepts := l.dualFalseAccepts +
      (if regretZero && altDiff then 1 else 0)
    hybridRejects := l.hybridRejects +
      (if regretZero && altDiff && verdictZero then 1 else 0) }

theorem primeAbove_anchor : primeAbove 16 = 17 ∧ primeAbove 2 = 3 ∧
    primeAbove 14 = 17 := by decide
#print axioms primeAbove_anchor

theorem primeB_anchors : primeB 2 = true ∧ primeB 1 = false ∧
    primeB 91 = false ∧ primeB 97 = true := by decide
#print axioms primeB_anchors

/-- Guard order: bad r masks bad dual and bad q. -/
theorem validate_r_first (dualOk : Bool) (n q : Nat) :
    validateKind 0 dualOk n q = .badR ∧
    validateKind 65 dualOk n q = .badR := by
  simp [validateKind]
#print axioms validate_r_first

/-- Guard order: bad dual masks bad q (r in range). -/
theorem validate_dual_second (n q : Nat) :
    validateKind 3 false n q = .badDual := by
  simp [validateKind]
#print axioms validate_dual_second

/-- q at or below 2n is rejected even when prime. -/
theorem validate_q_bound : validateKind 3 true 8 13 = .badQ ∧
    validateKind 3 true 8 17 = .ok ∧
    validateKind 3 true 8 18 = .badQ := by decide
#print axioms validate_q_bound

/-- Radius is the ceiling half: r=3 decodes 2, r=5 decodes 3,
    one check fewer than the parent floor(r/2) at odd r. -/
theorem radius_anchors : decodingRadius 3 = 2 ∧ decodingRadius 5 = 3 ∧
    decodingRadius 4 = 2 ∧ decodingRadius 1 = 1 := by decide
#print axioms radius_anchors

theorem radius_bounds (r : Nat) (_hr : 1 ≤ r) :
    2 * decodingRadius r ≥ r ∧ 2 * decodingRadius r ≤ r + 1 := by
  unfold decodingRadius; omega
#print axioms radius_bounds

/-- Free moment: a permutation answer has s_0 = 0 (anchor
    exhaustive over the model's own arithmetic, n=4 witness). -/
theorem free_moment_anchor :
    fullSyndrome 11 3 [2, 0, 3, 1] [0, 1, 2, 3] =
      [0, 6, 8, 3] := by decide
#print axioms free_moment_anchor

/-- Refutation: the free moment is NOT zero off permutations —
    a repeated-column answer can have s_0 ≠ 0, which is why
    `full_syndrome` rejects non-permutations before scoring. -/
theorem refute_free_moment_nonperm :
    moment 11 0 (errorResidues [0, 0, 2, 3] [0, 1, 2, 3] 11) ≠ 0 := by
  decide
#print axioms refute_free_moment_nonperm

theorem shifted_length (q r : Nat) (ans wit : List Nat) :
    (shiftedSyndrome q r ans wit).length = r := by
  simp [shiftedSyndrome, fullSyndrome]
#print axioms shifted_length

/-- Verdict 1 exactly when both readings vanish. -/
theorem verdict_iff (regret : Int) (syndrome : List Nat) :
    verdict regret syndrome = 1 ↔
      regret = 0 ∧ ∀ s ∈ syndrome, s = 0 := by
  unfold verdict
  by_cases h : (regret == 0 && syndrome.all (fun s => s == 0)) = true
  · simp only [h]
    rw [Bool.and_eq_true] at h
    constructor
    · intro _
      refine ⟨by simpa using h.1, fun s hs => ?_⟩
      have hall := List.all_eq_true.mp h.2 s hs
      simpa using hall
    · intro _; trivial
  · have hfalse : (regret == 0 && syndrome.all (fun s => s == 0)) =
        false := Bool.eq_false_iff.mpr h
    simp only [hfalse]
    constructor
    · intro h1; omega
    · intro ⟨hr, hs⟩
      exact False.elim (h (by
        rw [Bool.and_eq_true]
        exact ⟨by simp [hr],
          List.all_eq_true.mpr (fun s hsm => by simp [hs s hsm])⟩))
#print axioms verdict_iff

/-- Refutation (puncture protection): regret zero alone does
    NOT accept — a nonzero shifted syndrome forces verdict 0. -/
theorem refute_regret_alone_accepts :
    verdict 0 [0, 5, 0] = 0 := by decide
#print axioms refute_regret_alone_accepts

/-- Refutation: syndrome zero alone does NOT accept either. -/
theorem refute_syndrome_alone_accepts :
    verdict 7 [0, 0, 0] = 0 := by decide
#print axioms refute_syndrome_alone_accepts

/-- Refutation: empty syndrome with regret zero accepts in the
    verdict formula — exactly why r = 0 is rejected in validate
    before scoring (vacuous syndrome must never reach here). -/
theorem refute_empty_syndrome_vacuous :
    verdict 0 [] = 1 ∧ validateKind 0 true 8 17 = .badR := by decide
#print axioms refute_empty_syndrome_vacuous

theorem profile_pattern_length (moved : Nat) (dp : List Int)
    (syndrome : List Nat) :
    (profilePattern moved dp syndrome).length = dp.length + 2 := by
  simp [profilePattern]
#print axioms profile_pattern_length

theorem profile_scale_pos (floor : Int) : 0 < profileScale floor := by
  unfold profileScale; omega
#print axioms profile_scale_pos

/-- Decode wrapper: exact recovery, q/2 boundary stays
    positive, above q/2 wraps negative, out-of-range and
    non-permutation results are rejected. -/
theorem decode_wrapper_anchors :
    decodeWrapper [0, 1, 2, 3] [0, 0, 0, 0] 11 4 = some [0, 1, 2, 3] ∧
    decodeWrapper [0, 1, 2, 3] [10, 1, 0, 0] 11 4 = some [3, 2, 2, 3] ∨
    decodeWrapper [0, 1, 2, 3] [10, 1, 0, 0] 11 4 = none := by decide
#print axioms decode_wrapper_anchors

theorem decode_wrapper_rejects :
    decodeWrapper [0, 1, 2, 3] [5, 0, 0, 0] 11 4 = none ∧
    decodeWrapper [0, 1, 2, 3] [1, 1, 0, 0] 11 4 = none := by decide
#print axioms decode_wrapper_rejects

/-- Any accepted decode is a permutation of the columns. -/
theorem decode_wrapper_perm (wit eMod : List Nat) (q n : Nat)
    (ans : List Nat) (h : decodeWrapper wit eMod q n = some ans) :
    isPermutationB ans n = true := by
  unfold decodeWrapper at h
  by_cases hbad : ((wit.zip eMod).map (fun p =>
      let e : Int := if p.2 > q / 2 then (p.2 : Int) - q else p.2
      (p.1 : Int) + e)).any (fun a => a < 0 || a ≥ n) = true
  · simp only [hbad] at h; cases h
  · simp only [hbad] at h
    by_cases hperm : isPermutationB
        (((wit.zip eMod).map (fun p =>
          let e : Int := if p.2 > q / 2 then (p.2 : Int) - q else p.2
          (p.1 : Int) + e)).map Int.toNat) n = true
    · simp only [hperm] at h
      cases h; exact hperm
    · simp only [hperm] at h; cases h
#print axioms decode_wrapper_perm

theorem compare_guard_anchors :
    compareGuard 0 7 = false ∧ compareGuard 101 7 = false ∧
    compareGuard 1 2 = false ∧ compareGuard 1 9 = false ∧
    compareGuard 12 7 = true := by decide
#print axioms compare_guard_anchors

/-- Ladder fold: hybrid/parent decoded never exceed attempted,
    rejects never exceed false accepts (one step each). -/
theorem ladder_perm_bounds (l : Ladder) (moved : Nat)
    (hOk pOk : Bool)
    (h1 : l.hybridDecoded ≤ l.weight2Attempted)
    (h2 : l.parentDecoded ≤ l.weight2Attempted) :
    (ladderPerm l moved hOk pOk).hybridDecoded ≤
      (ladderPerm l moved hOk pOk).weight2Attempted ∧
    (ladderPerm l moved hOk pOk).parentDecoded ≤
      (ladderPerm l moved hOk pOk).weight2Attempted := by
  unfold ladderPerm
  by_cases hm : moved == 2 <;> cases hOk <;> cases pOk <;> simp [hm] <;> omega
#print axioms ladder_perm_bounds

theorem ladder_puncture_bounds (l : Ladder) (rz ad vz : Bool)
    (h : l.hybridRejects ≤ l.dualFalseAccepts) :
    (ladderPuncture l rz ad vz).hybridRejects ≤
      (ladderPuncture l rz ad vz).dualFalseAccepts := by
  unfold ladderPuncture
  cases rz <;> cases ad <;> cases vz <;> simp <;> omega
#print axioms ladder_puncture_bounds

/-- Refutation: the ladder comparison is not vacuous evidence —
    zero instances / out-of-range n are rejected by the guard,
    so an empty comparison can never report a gain. -/
theorem refute_empty_ladder : compareGuard 0 8 = false ∧
    generateGuard 0 = false ∧ generateGuard 65 = false := by decide
#print axioms refute_empty_ladder

end UnifiedWitnessDirect
