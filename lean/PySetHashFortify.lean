/-
  Fortification of the hash/probe layer of
  `crates/engine-core/src/pyset.rs`
  (proof-map level at classification: `empirical-only`, 494 lines).

  Why this segment is high-risk: generation builds candidate lists
  by iterating Python sets, then draws `choice`/`shuffle` over
  them, so set iteration order is part of the ruler.  That order
  is determined by CPython's int/tuple hash and the open-addressing
  probe sequence.  A hash error does not crash; it silently
  reorders candidates and changes every downstream draw.

  Scope, honestly: this file mirrors and proves `py_int_hash`,
  the tuple hash's never-`-1` invariant, and probe-index bounds.
  It does not mirror the full set table (resize/copy/merge
  presizing) in Lean.  Exact iteration order against CPython is
  correspondence-tested in `correspondence.py` (hash values
  against the running CPython, probe constants against the Rust
  source); the theorems here pin the invariants a programming
  error would break first — above all that no hash is ever `-1`,
  CPython's error sentinel.
-/

namespace MizanFortify.PySetHash

/-- `2^61 - 1`, CPython's int-hash modulus. -/
def hashMod : Int := 2305843009213693951

/-- Mirror of `py_int_hash`. -/
def pyIntHash (n : Int) : Int :=
  if n = -1 then -2
  else if n < 0 then
    if ((n.natAbs % 2305843009213693951 : Nat) : Int) = 1 then -2
    else -((n.natAbs % 2305843009213693951 : Nat) : Int)
  else
    ((n.natAbs % 2305843009213693951 : Nat) : Int)

theorem pyIntHash_neg_one : pyIntHash (-1) = -2 := rfl
theorem pyIntHash_zero : pyIntHash 0 = 0 := by decide
theorem pyIntHash_one : pyIntHash 1 = 1 := by decide
theorem pyIntHash_neg_two : pyIntHash (-2) = -2 := by decide

/-- Small non-negative ints hash to themselves. -/
theorem pyIntHash_small (n : Int) (h0 : 0 ≤ n) (h1 : n < hashMod) :
    pyIntHash n = n := by
  unfold pyIntHash hashMod at *
  rw [ite_eq_right (by omega : ¬ n = -1), ite_eq_right (by omega : ¬ n < 0)]
  have hnat : n.natAbs % 2305843009213693951 = n.natAbs := by
    apply Nat.mod_eq_of_lt
    have hcast : ((n.natAbs : Nat) : Int) = n := Int.natAbs_of_nonneg h0
    omega
  rw [hnat]
  omega

/-- The central invariant: no int hashes to `-1`.  CPython
reserves `-1` as the error return of `tp_hash`; a hash function
returning it corrupts set behaviour instead of merely
reordering.  Both fixup branches (n = -1, and negative n with
`|n| ≡ 1`) exist for exactly this. -/
theorem pyIntHash_ne_neg_one (n : Int) : pyIntHash n ≠ -1 := by
  unfold pyIntHash
  split
  · decide
  · split
    · split
      · decide
      · rename_i hne hneg hpos
        intro h
        -- -pos = -1 would force pos = 1, the excluded branch
        have : (n.natAbs % 2305843009213693951 : Nat) = 1 := by
          have hcast : ((n.natAbs % 2305843009213693951 : Nat) : Int) = 1 := by
            omega
          exact Int.ofNat.inj hcast
        exact hpos (by rw [this]; rfl)
    · rename_i hne hneg
      intro h
      have : (0 : Int) ≤ (n.natAbs % 2305843009213693951 : Nat) := by
        exact Int.natCast_nonneg _
      omega

/-- Hash values are bounded by the modulus: `|hash| < 2^61 - 1`
except the `-2` fixup, which is also inside the bound.  Probe
arithmetic (`hash & mask`) relies on hashes being small ints,
not arbitrary 64-bit values. -/
theorem pyIntHash_bound (n : Int) :
    -hashMod < pyIntHash n ∧ pyIntHash n < hashMod := by
  unfold pyIntHash hashMod
  have hmod : n.natAbs % 2305843009213693951 < 2305843009213693951 :=
    Nat.mod_lt _ (by decide)
  split
  · constructor <;> decide
  · split
    · split
      · constructor <;> decide
      · constructor <;> omega
    · constructor <;> omega

/-- Non-negative ints hash congruently to themselves modulo
`2^61 - 1`: `hash(n) ≡ n (mod hashMod)`.  This is the property
that makes `hash(n + hashMod) = hash(n)` and pins the home slot
of every non-negative key. -/
theorem pyIntHash_nonneg_mod (n : Int) (hn : 0 ≤ n) :
    pyIntHash n % hashMod = n % hashMod := by
  unfold pyIntHash hashMod
  rw [ite_eq_right (by omega : ¬ n = -1), ite_eq_right (by omega : ¬ n < 0)]
  have hcast0 : ((n.natAbs : Nat) : Int) = n := Int.natAbs_of_nonneg hn
  have hnat : n.natAbs = n.toNat := by omega
  rw [hnat]
  have hcast : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
  omega

theorem pyIntHash_periodic (n : Int) (hn : 0 ≤ n) :
    pyIntHash (n + hashMod) = pyIntHash n := by
  have h1 := pyIntHash_nonneg_mod (n + hashMod) (by unfold hashMod; omega)
  have h2 := pyIntHash_nonneg_mod n hn
  have hb1 := pyIntHash_bound (n + hashMod)
  have hb2 := pyIntHash_bound n
  have hnn1 : 0 ≤ pyIntHash (n + hashMod) := by
    unfold pyIntHash
    rw [ite_eq_right (by unfold hashMod; omega : ¬ n + hashMod = -1),
      ite_eq_right (by unfold hashMod; omega : ¬ n + hashMod < 0)]
    exact Int.natCast_nonneg _
  have hnn2 : 0 ≤ pyIntHash n := by
    unfold pyIntHash
    rw [ite_eq_right (by omega : ¬ n = -1), ite_eq_right (by omega : ¬ n < 0)]
    exact Int.natCast_nonneg _
  unfold hashMod at h1 h2 hb1 hb2 hnn1 hnn2 ⊢
  omega

/-- Sign symmetry away from the fixups: for `n > 0` with
`hash(n) ≠ 1`, `hash(-n) = -hash(n)`. -/
theorem pyIntHash_neg_of_pos (n : Int) (hn : 0 < n)
    (h1 : pyIntHash n ≠ 1) :
    pyIntHash (-n) = -pyIntHash n := by
  have hpos_eq : pyIntHash n =
      ((n.natAbs % 2305843009213693951 : Nat) : Int) := by
    unfold pyIntHash
    rw [ite_eq_right (by omega : ¬ n = -1),
      ite_eq_right (by omega : ¬ n < 0)]
  have hne1 : ((n.natAbs % 2305843009213693951 : Nat) : Int) ≠ 1 := by
    rw [← hpos_eq]; exact h1
  have hn1 : n ≠ 1 := by
    intro h
    apply h1
    rw [h]
    decide
  have hnat : (-n).natAbs = n.natAbs := Int.natAbs_neg n
  rw [hpos_eq]
  unfold pyIntHash
  rw [ite_eq_right (by omega : ¬ -n = -1),
    ite_eq_left (by omega : -n < 0), hnat,
    ite_eq_right hne1]

/- Refutations around the hash. -/

/-- Refuted: the hash is injective.  `0` and `2^61 - 1` collide,
as do `-1` and `-2` (both fixup to `-2`).  Set order therefore
cannot be recovered from hashes alone; probing decides. -/
theorem refute_hash_injective :
    pyIntHash 0 = pyIntHash hashMod ∧ (0 : Int) ≠ hashMod ∧
    pyIntHash (-1) = pyIntHash (-2) ∧ (-1 : Int) ≠ -2 := by
  refine ⟨?_, by decide, rfl, by decide⟩
  have hper := pyIntHash_periodic 0 (by decide)
  simp only [Int.zero_add] at hper
  exact hper.symm

/-- Refuted: unrestricted sign symmetry `hash(-n) = -hash(n)`.
At `n = 1` the left side is the `-2` fixup, not `-1` — which is
the whole point of the fixup. -/
theorem refute_sign_symmetry :
    pyIntHash (-1) ≠ -pyIntHash 1 := by decide

/-- Refuted: `hash(n) = n` for all non-negative `n`.  At the
modulus itself the hash wraps to 0. -/
theorem refute_hash_identity :
    pyIntHash hashMod = 0 ∧ hashMod ≠ 0 := by
  constructor
  · rw [show hashMod = 0 + hashMod from by omega,
      pyIntHash_periodic 0 (by decide)]
    exact pyIntHash_zero
  · decide

/-! ## Tuple hash

Mirror of the `(i64, i64)` lane hash.  The load-bearing
invariant is again never-`-1`: the `acc == u64::MAX` fixup
exists because `u64::MAX as i64 = -1`. -/

/-- Exact mirror: CPython feeds the *signed* hash bit pattern
(`py_int_hash(lane) as u64`, two's complement) into the lane,
not the absolute value.  `tupleHash` above is kept only as a
negative example in the correspondence script; this is the
definition the theorems use. -/
def rotl31 (x : UInt64) : UInt64 := (x <<< 31) ||| (x >>> 33)

def tupleLane (acc : UInt64) (x : Int) : UInt64 :=
  rotl31 (acc + UInt64.ofNat (pyIntHash x % 18446744073709551616).toNat *
    14029467366897019727) * 11400714785074694791

def tupleAcc (a b : Int) : UInt64 :=
  tupleLane (tupleLane 2870177450012600261 a) b +
    (2 ^^^ (2870177450012600261 ^^^ 3527539))

def tupleHashExact (a b : Int) : Int :=
  if tupleAcc a b = UInt64.ofNat 18446744073709551615 then 1546275796
  else if (tupleAcc a b).toNat < 9223372036854775808 then
    ((tupleAcc a b).toNat : Int)
  else
    ((tupleAcc a b).toNat : Int) - 18446744073709551616

/-- The tuple hash is never `-1`: the only accumulator pattern
that would read as `-1` (`u64::MAX`) is replaced by the fixup
constant, and every other pattern reads as a different i64. -/
theorem tupleHashExact_ne_neg_one (a b : Int) :
    tupleHashExact a b ≠ -1 := by
  unfold tupleHashExact
  split
  · decide
  · split
    · have hnn : (0 : Int) ≤ ((tupleAcc a b).toNat : Int) :=
        Int.natCast_nonneg _
      omega
    · intro h
      -- acc.toNat - 2^64 = -1 forces acc.toNat = 2^64 - 1 = u64::MAX,
      -- excluded by the outer branch
      rename_i hne hge
      have hmax : (UInt64.ofNat 18446744073709551615).toNat =
          18446744073709551615 := by decide
      have hnn : (0 : Int) ≤ ((tupleAcc a b).toNat : Int) :=
        Int.natCast_nonneg _
      have htoNat : (tupleAcc a b).toNat = 18446744073709551615 := by
        omega
      apply hne
      rw [← UInt64.toNat_inj, htoNat, hmax]

/-! ## Probe indices

Mirror of the home-slot and perturb-jump arithmetic:
`i = hash & mask`, then `i = (i*5 + perturb + 1) & mask`, with
`mask = 2^k - 1`.  Every probe index must stay inside the table;
an out-of-range index is a panic or, worse, a wrong slot. -/

def homeSlot (hash mask : Nat) : Nat := hash &&& mask

def probeNext (mask i perturb : Nat) : Nat :=
  (i * 5 + perturb + 1) &&& mask

theorem homeSlot_le_mask (hash mask : Nat) :
    homeSlot hash mask ≤ mask :=
  Nat.and_le_right

theorem probeNext_le_mask (mask i perturb : Nat) :
    probeNext mask i perturb ≤ mask :=
  Nat.and_le_right

/-- With `mask = 2^k - 1` every probe index is a valid table
index `< 2^k`, for any hash, any current slot, any perturb. -/
theorem probe_in_table (k hash i perturb : Nat) :
    homeSlot hash (2 ^ k - 1) < 2 ^ k ∧
    probeNext (2 ^ k - 1) i perturb < 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h1 := homeSlot_le_mask hash (2 ^ k - 1)
  have h2 := probeNext_le_mask (2 ^ k - 1) i perturb
  constructor <;> omega

/-- The linear-probe window: slots `i+1 … i+9` are examined
only when `i + 9 ≤ mask` (mirror of the Rust guard), so the
window never reads past the table end. -/
theorem linear_window_in_table (mask i : Nat) (h : i + 9 ≤ mask) :
    ∀ j, 1 ≤ j → j ≤ 9 → i + j ≤ mask := by
  intro j _ hj
  omega

/-- Refuted: probing without the mask stays in the table.
The unmasked jump from slot 7 of an 8-slot table leaves it;
the mask is load-bearing, not cosmetic. -/
theorem refute_unmasked_probe :
    7 * 5 + 0 + 1 = 36 ∧ ¬ (36 < 8) ∧
    probeNext 7 7 0 = 4 ∧ probeNext 7 7 0 < 8 := by
  decide

/-- Refuted: the home slot determines the key.  Distinct hashes
share a home slot (collision), which is why probing exists;
iteration order depends on insertion history, not hash alone. -/
theorem refute_home_slot_unique :
    homeSlot 1 7 = homeSlot 9 7 ∧ (1 : Nat) ≠ 9 := by decide

end MizanFortify.PySetHash

#print axioms MizanFortify.PySetHash.pyIntHash_ne_neg_one
#print axioms MizanFortify.PySetHash.pyIntHash_bound
#print axioms MizanFortify.PySetHash.pyIntHash_periodic
#print axioms MizanFortify.PySetHash.tupleHashExact_ne_neg_one
#print axioms MizanFortify.PySetHash.probe_in_table

-- Integration 2026-12-22: axiom print for every theorem in this file
-- (generated list; standard axioms only, zero sorryAx checked by build.sh).
#print axioms MizanFortify.PySetHash.pyIntHash_neg_one
#print axioms MizanFortify.PySetHash.pyIntHash_zero
#print axioms MizanFortify.PySetHash.pyIntHash_one
#print axioms MizanFortify.PySetHash.pyIntHash_neg_two
#print axioms MizanFortify.PySetHash.pyIntHash_small
#print axioms MizanFortify.PySetHash.pyIntHash_nonneg_mod
#print axioms MizanFortify.PySetHash.pyIntHash_neg_of_pos
#print axioms MizanFortify.PySetHash.refute_hash_injective
#print axioms MizanFortify.PySetHash.refute_sign_symmetry
#print axioms MizanFortify.PySetHash.refute_hash_identity
#print axioms MizanFortify.PySetHash.homeSlot_le_mask
#print axioms MizanFortify.PySetHash.probeNext_le_mask
#print axioms MizanFortify.PySetHash.linear_window_in_table
#print axioms MizanFortify.PySetHash.refute_unmasked_probe
#print axioms MizanFortify.PySetHash.refute_home_slot_unique
