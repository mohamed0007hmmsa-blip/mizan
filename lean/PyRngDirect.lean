/-
  PyRngDirect — direct Lean model of `crates/engine-core/src/pyrng.rs`
  (Team 3, 2026-12-23; partial -> direct upgrade).

  This is a step-by-step mirror of the executed Rust segment, not a
  governing-conditions model: the full 624-word MT19937 state,
  `init_genrand`, `init_by_array` (both mixing loops, including the
  `mt[0] = mt[N-1]` wrap writes), the in-place twist (which reads
  already-overwritten words for `i + M >= N` and for `i = N - 1`,
  exactly as the Rust loop does), tempering, and every public draw
  method (`genrand_uint32`, `getrandbits`, `random` as its exact
  53-bit numerator, `randbelow`, `randrange`/`randrange_range`/
  `randint` over `Int` with Rust truncating division, `choice_index`,
  `shuffle`, `sample_indices` in both the pool and selected-set
  branches, seed normalisation for `new`/`seed_i128`/`seed_words`).

  Declared opaque / not modelled, named exactly:
  * `random()`/`uniform()` floating-point rounding: the model returns
    the exact integer numerator `n` with `random() = n / 2^53`; the
    Rust `f64` operations `(a * 2^26 + b) * 2^-53` are exact in binary
    floating point for `n < 2^53` (a theorem below), so no rounding
    gap remains for `random()`. `uniform(a,b) = a + (b-a)*random()`
    rounding is NOT modelled.
  * Panic paths (`getrandbits k > 128`, empty `randrange`, zero step,
    `choice` on empty, `sample k > n`, unallocatable sample): the
    model is total; `randrangeCount`/`sampleSetSize` expose the exact
    quantities the Rust asserts on, and theorems state the assert
    conditions, but panic behaviour itself is not modelled.
  * `randbelow` rejection loop termination: modelled with fuel.
    `none` means fuel exhausted, never a wrong value (theorem:
    any returned value is `< n`). Rust loops unboundedly; the
    probability of needing more than `t` draws is `< 2^-t` per call
    in the idealised model — that probabilistic statement is NOT
    proven here and is not claimed.
  * HashSet iteration order in the selected-set sample branch: Rust
    uses it for membership only; the model uses a list for membership.
    Result order is therefore modelled exactly; hash order is not
    observable in the result (argued in the Rust source comment and
    matched differentially).

  Correspondence evidence: differential check against the executed
  Rust (`Check.lean` + `harness/`, exact counts in REPORT.md).
  This file does NOT prove compiled Rust = this model; that remains
  the executed-program gap (0/90), attacked separately.
-/

namespace PyRngDirect

def N : Nat := 624
def M : Nat := 397
def matrixA : UInt32 := 0x9908b0df
def upperMask : UInt32 := 0x80000000
def lowerMask : UInt32 := 0x7fffffff

structure Rng where
  mt : Array UInt32
  index : Nat
deriving Repr, DecidableEq

/-- CPython `init_genrand`, mirrored loop-for-loop. -/
def initGenrand (s : UInt32) : Rng :=
  let mt := (List.range (N - 1)).foldl
    (fun mt i =>
      let prev := mt[i]!
      mt.push ((1812433253 : UInt32) * (prev ^^^ (prev >>> 30)) + (i + 1).toUInt32))
    #[s]
  { mt, index := N }

/-- One step of the first `init_by_array` mixing loop.
    State: (mt, i, j); `key` is nonempty (normalised by caller). -/
def mix1Step (key : Array UInt32) (st : Array UInt32 × Nat × Nat) :
    Array UInt32 × Nat × Nat :=
  let (mt, i, j) := st
  let prev := mt[i - 1]!
  let v := (mt[i]! ^^^ ((prev ^^^ (prev >>> 30)) * 1664525))
    + key[j % key.size]! + j.toUInt32
  let mt := mt.set! i v
  let i := i + 1
  let j := j + 1
  let (mt, i) := if i >= N then (mt.set! 0 mt[N - 1]!, 1) else (mt, i)
  let j := if j >= key.size then 0 else j
  (mt, i, j)

/-- One step of the second `init_by_array` mixing loop. -/
def mix2Step (st : Array UInt32 × Nat) : Array UInt32 × Nat :=
  let (mt, i) := st
  let prev := mt[i - 1]!
  let v := (mt[i]! ^^^ ((prev ^^^ (prev >>> 30)) * 1566083941))
    - i.toUInt32
  let mt := mt.set! i v
  let i := i + 1
  if i >= N then (mt.set! 0 mt[N - 1]!, 1) else (mt, i)

/-- First `init_by_array` loop: `max(N, key.len())` iterations.
    Returns the array and the carried index `i`. -/
def mix1All (key : Array UInt32) (mt : Array UInt32) :
    Array UInt32 × Nat :=
  let (mt, i, _) := (List.range (max N key.size)).foldl
    (fun st _ => mix1Step key st) (mt, 1, 0)
  (mt, i)

/-- Second `init_by_array` loop: `N - 1` iterations. -/
def mix2All (mt : Array UInt32) (i : Nat) : Array UInt32 :=
  ((List.range (N - 1)).foldl (fun st _ => mix2Step st) (mt, i)).1

/-- CPython `init_by_array` on a nonempty key, mirrored exactly:
    both mixing loops, final `mt[0] = 0x80000000`, index left at `N`. -/
def initByArray (key : Array UInt32) : Rng :=
  match mix1All key (initGenrand 19650218).mt with
  | (mt, i) => { mt := (mix2All mt i).set! 0 0x80000000, index := N }

/-- Seed-word normalisation of `seed_words`: strip trailing zero
    words (keeping at least one); empty means `[0]`. -/
def normalizeKey : List UInt32 → List UInt32
  | [] => [0]
  | [w] => [w]
  | w :: ws =>
    match normalizeKey ws with
    | [0] => if w = 0 then [0] else [w]
    | ws' => w :: ws'

/-- `seed_words(key)`. -/
def seedWords (key : List UInt32) : Rng :=
  initByArray (normalizeKey key).toArray

/-- Little-endian 32-bit words of a positive int `< 2^128`
    (fuel 3 = four words, the `u128` width). -/
def wordsOfAux : Nat → Nat → List UInt32
  | 0, v => [v.toUInt32]
  | fuel + 1, v =>
    if v < 4294967296 then [v.toUInt32]
    else (v % 4294967296).toUInt32 :: wordsOfAux fuel (v / 4294967296)

/-- Little-endian 32-bit words of a non-negative int; 0 -> `[0]`
    (CPython seed version 2). -/
def wordsOf (v : Nat) : List UInt32 :=
  if v = 0 then [0] else wordsOfAux 3 v

/-- `PyRandom::new(seed)` for `seed : UInt64`. -/
def new (seed : UInt64) : Rng := seedWords (wordsOf seed.toNat)

/-- `PyRandom::seed_i128(seed)`: CPython seeds from `abs(seed)`. -/
def seedI128 (seed : Int) : Rng := seedWords (wordsOf seed.natAbs)

/-- One twist step word at position `i`, reading the array as
    mutated by steps `< i`. -/
def twistWord (mt : Array UInt32) (i : Nat) : UInt32 :=
  let y := (mt[i]! &&& upperMask) ||| (mt[(i + 1) % N]! &&& lowerMask)
  let x := mt[(i + M) % N]! ^^^ (y >>> 1)
  if y &&& 1 != 0 then x ^^^ matrixA else x

/-- The in-place twist, mirrored sequentially: step `i` reads
    `mt[(i+1) % N]` and `mt[(i+M) % N]` from the array as mutated by
    steps `< i`, exactly like the Rust loop. -/
def twist (r : Rng) : Rng :=
  let mt := (List.range N).foldl
    (fun mt i => mt.set! i (twistWord mt i)) r.mt
  { mt, index := 0 }

def temper (y0 : UInt32) : UInt32 :=
  let y := y0 ^^^ (y0 >>> 11)
  let y := y ^^^ ((y <<< 7) &&& 0x9d2c5680)
  let y := y ^^^ ((y <<< 15) &&& 0xefc60000)
  y ^^^ (y >>> 18)

/-- `genrand_uint32`. -/
def genrand (r : Rng) : UInt32 × Rng :=
  let r := if r.index >= N then twist r else r
  (temper r.mt[r.index]!, { r with index := r.index + 1 })

/-- `getrandbits(k)` for `k <= 128` (Rust asserts `k <= 128`;
    the model is total and agrees on the asserted domain).
    Multi-word case is little-endian assembly: first drawn word is
    the low 32 bits, the remaining `k - 32` bits recurse, and the
    most significant partial word is shifted right — exactly the
    Rust loop's value (checked differentially). -/
def getrandbits (r : Rng) (k : Nat) : Nat × Rng :=
  if k = 0 then (0, r)
  else if k ≤ 32 then
    let (w, r) := genrand r
    ((w >>> (32 - k).toUInt32).toNat, r)
  else
    let (w, r) := genrand r
    let (rest, r) := getrandbits r (k - 32)
    (w.toNat + 2 ^ 32 * rest, r)
termination_by k

/-- Exact numerator of `random()`: `random() = randomNum / 2^53`. -/
def randomNum (r : Rng) : Nat × Rng :=
  let (a, r) := genrand r
  let (b, r) := genrand r
  ((a >>> 5).toNat * 67108864 + (b >>> 6).toNat, r)

/-- `_randbelow(n)` with fuel; `none` = fuel exhausted.
    `n = 0` returns 0 drawing nothing, as in Rust. -/
def randbelowFuel : Nat → Rng → Nat → Option (Nat × Rng)
  | _, r, 0 => some (0, r)
  | 0, _, _ => none
  | fuel + 1, r, n =>
    let k := Nat.log2 n + 1
    let (v, r) := getrandbits r k
    if v < n then some (v, r) else randbelowFuel fuel r n

/-- Fuel used by the differential checker: 10000 rejection draws.
    Exhaustion probability per call `< 2^-10000` idealised; any
    exhaustion in checking is reported as a failure, never hidden. -/
def checkerFuel : Nat := 10000

def randbelow (r : Rng) (n : Nat) : Option (Nat × Rng) :=
  randbelowFuel checkerFuel r n

/-- Rust truncating division (toward zero), unlike Lean `Int.ediv`. -/
def truncDiv (a b : Int) : Int :=
  let q := a.natAbs / b.natAbs
  if (a < 0) = (b < 0) then (q : Int) else -(q : Int)

/-- The `n` of `randrange_i128`: number of values in the range.
    Rust asserts `step != 0` and `n > 0`. -/
def randrangeCount (start stop step : Int) : Int :=
  let width := stop - start
  if step > 0 then truncDiv (width + step - 1) step
  else truncDiv (width + step + 1) step

/-- `randrange_range(start, stop, step)`; `none` iff fuel exhausted
    or the Rust assert domain (`step != 0`, count `> 0`) is violated. -/
def randrangeRange (r : Rng) (start stop step : Int) : Option (Int × Rng) :=
  if step = 0 then none
  else
    let n := randrangeCount start stop step
    if n ≤ 0 then none
    else match randbelow r n.toNat with
      | some (i, r) => some (start + step * (i : Int), r)
      | none => none

/-- `randrange(stop)`. -/
def randrange (r : Rng) (stop : Int) : Option (Int × Rng) :=
  randrangeRange r 0 stop 1

/-- `randint(a, b)`, both inclusive. -/
def randint (r : Rng) (a b : Int) : Option (Int × Rng) :=
  randrangeRange r a (b + 1) 1

/-- `choice_index(len)`; Rust asserts `len > 0`. -/
def choiceIndex (r : Rng) (len : Nat) : Option (Nat × Rng) :=
  if len = 0 then none else randbelow r len

/-- `shuffle` on a list of indices: Fisher-Yates from the end,
    `j = randbelow(i+1)`, swap positions `i` and `j`. -/
def shuffleList (r : Rng) (x : List Nat) : Option (List Nat × Rng) :=
  let rec go : Nat → Rng → List Nat → Option (List Nat × Rng)
    | 0, r, x => some (x, r)
    | 1, r, x =>
      match randbelow r 2 with
      | some (j, r) =>
        let xi := x[1]!
        let xj := x[j]!
        some ((x.set 1 xj).set j xi, r)
      | none => none
    | i + 2, r, x =>
      match randbelow r (i + 3) with
      | some (j, r) =>
        let xi := x[i + 2]!
        let xj := x[j]!
        go (i + 1) r ((x.set (i + 2) xj).set j xi)
      | none => none
  if x.length ≤ 1 then some (x, r) else go (x.length - 1) r x

/-- The `setsize` of `sample_indices`, mirrored including the
    saturating power loop (modelled over `Nat`; saturation only
    matters for `k` near `usize::MAX`, outside any feasible sample,
    and the branch decision `n <= setsize` is preserved there
    because both sides saturate to "huge"). -/
def sampleSetSize (k : Nat) : Nat :=
  if k ≤ 5 then 21
  else
    let rec pow : Nat → Nat → Nat
      | 0, p => p
      | fuel + 1, p => if p < k * 3 then pow fuel (p * 4) else p
    21 + pow 64 1

/-- `sample_indices(n, k)`, both branches. Rust asserts `k <= n`. -/
def sampleIndices (r : Rng) (n k : Nat) : Option (List Nat × Rng) :=
  if k > n then none
  else if n ≤ sampleSetSize k then
    -- pool method
    let rec go : Nat → Rng → List Nat → List Nat → Option (List Nat × Rng)
      | 0, r, _, acc => some (acc.reverse, r)
      | fuel + 1, r, pool, acc =>
        match randbelow r pool.length with
        | some (j, r) =>
          let chosen := pool[j]!
          let pool := (pool.set j pool[pool.length - 1]!).dropLast
          go fuel r pool (chosen :: acc)
        | none => none
    go k r (List.range n) []
  else
    -- selected-set method (membership list; order = draw order)
    let rec goSel : Nat → Nat → Rng → List Nat → Option (List Nat × Rng)
      | 0, _, r, acc => some (acc.reverse, r)
      | fuel + 1, tries, r, acc =>
        if tries = 0 then none
        else match randbelow r n with
          | some (j, r) =>
            if j ∈ acc then goSel (fuel + 1) (tries - 1) r acc
            else goSel fuel (tries - 1) r (j :: acc)
          | none => none
    goSel k checkerFuel r []

/-! ## Theorems -/

private theorem foldl_push_size {α : Type} (f : Array UInt32 → α → UInt32)
    (l : List α) (init : Array UInt32) :
    (l.foldl (fun mt i => mt.push (f mt i)) init).size
      = init.size + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp [List.foldl_cons, ih, Array.size_push]; omega

private theorem foldl_set_size {α β : Type} (step : α → β → α)
    (sizeOf : α → Nat) (hstep : ∀ st b, sizeOf (step st b) = sizeOf st)
    (l : List β) (init : α) :
    sizeOf (l.foldl step init) = sizeOf init := by
  induction l generalizing init with
  | nil => rfl
  | cons b l ih => simp [List.foldl_cons, ih, hstep]

theorem initGenrand_mt_size (s : UInt32) :
    (initGenrand s).mt.size = N := by
  unfold initGenrand
  rw [foldl_push_size]
  simp [N]

theorem initGenrand_index (s : UInt32) : (initGenrand s).index = N := rfl

theorem mix1Step_mt_size (key : Array UInt32)
    (st : Array UInt32 × Nat × Nat) :
    (mix1Step key st).1.size = st.1.size := by
  obtain ⟨mt, i, j⟩ := st
  unfold mix1Step
  by_cases h : i + 1 ≥ N <;> simp [h]

theorem mix2Step_mt_size (st : Array UInt32 × Nat) :
    (mix2Step st).1.size = st.1.size := by
  obtain ⟨mt, i⟩ := st
  unfold mix2Step
  by_cases h : i + 1 ≥ N <;> simp [h]

private theorem mix1_fold_size (key : Array UInt32) (l : List Nat)
    (init : Array UInt32 × Nat × Nat) :
    (l.foldl (fun st _ => mix1Step key st) init).1.size = init.1.size :=
  foldl_set_size _ (fun st => st.1.size)
    (fun st _ => mix1Step_mt_size key st) l init

private theorem mix2_fold_size (l : List Nat)
    (init : Array UInt32 × Nat) :
    (l.foldl (fun st _ => mix2Step st) init).1.size = init.1.size :=
  foldl_set_size _ (fun st => st.1.size)
    (fun st _ => mix2Step_mt_size st) l init

theorem mix1All_mt_size (key : Array UInt32) (mt : Array UInt32) :
    (mix1All key mt).1.size = mt.size := by
  unfold mix1All
  exact mix1_fold_size key _ (mt, 1, 0)

theorem mix2All_mt_size (mt : Array UInt32) (i : Nat) :
    (mix2All mt i).size = mt.size := by
  unfold mix2All
  exact mix2_fold_size _ (mt, i)

theorem initByArray_mt_size (key : Array UInt32) :
    (initByArray key).mt.size = N := by
  unfold initByArray
  cases h : mix1All key (initGenrand 19650218).mt with
  | mk mt i =>
    simp only []
    rw [Array.size_set!, mix2All_mt_size]
    have hsz := mix1All_mt_size key (initGenrand 19650218).mt
    rw [h] at hsz
    simp only [] at hsz
    rw [hsz]
    exact initGenrand_mt_size 19650218

theorem initByArray_index (key : Array UInt32) :
    (initByArray key).index = N := by
  unfold initByArray
  cases mix1All key (initGenrand 19650218).mt <;> rfl

/-- After seeding, `mt[0]` is forced to `0x80000000` (the MT19937
    "nonzero state" guarantee), whatever the key. -/
theorem initByArray_mt_zero (key : Array UInt32) :
    (initByArray key).mt[0]! = 0x80000000 := by
  unfold initByArray
  cases h : mix1All key (initGenrand 19650218).mt with
  | mk mt i =>
    simp only []
    apply Array.getElem!_set!_self
    rw [mix2All_mt_size]
    have hsz := mix1All_mt_size key (initGenrand 19650218).mt
    rw [h] at hsz
    simp only [] at hsz
    rw [hsz, initGenrand_mt_size]
    unfold N; omega

theorem seedWords_mt_size (key : List UInt32) :
    (seedWords key).mt.size = N := initByArray_mt_size _

theorem new_index (seed : UInt64) : (new seed).index = N := by
  show (initByArray _).index = N
  exact initByArray_index _

/-- First draw after seeding always twists (index starts at N). -/
theorem genrand_first_index (seed : UInt64) :
    (genrand (new seed)).2.index = 1 := by
  unfold genrand
  rw [new_index]
  simp only [ge_iff_le, Nat.le_refl, ite_true]
  rfl

theorem twist_mt_size (r : Rng) : (twist r).mt.size = r.mt.size := by
  unfold twist
  dsimp only []
  have h : ∀ l : List Nat,
      (l.foldl (fun mt i => mt.set! i (twistWord mt i)) r.mt).size
        = r.mt.size :=
    fun l => foldl_set_size _ Array.size
      (fun mt i => Array.size_set! mt i _) l r.mt
  exact h (List.range N)

theorem twist_index (r : Rng) : (twist r).index = 0 := rfl

theorem genrand_mt_size (r : Rng) :
    (genrand r).2.mt.size = r.mt.size := by
  unfold genrand
  split
  · simp [twist_mt_size]
  · rfl

theorem genrand_index_le (r : Rng) (_h : r.index ≤ N) :
    (genrand r).2.index ≤ N := by
  unfold genrand
  split
  · simp [twist, N]
  · simp; omega

/-- Seed spelling is not injective: trailing zero words and the
    empty key denote the same generator. Refutes "distinct key
    spellings give distinct generators". -/
theorem refute_key_spelling_injective :
    seedWords [0, 0] = seedWords [0] ∧ seedWords [] = seedWords [0]
      ∧ seedWords [5, 0, 64, 0, 0] = seedWords [5, 0, 64] := by
  have h1 : normalizeKey [0, 0] = normalizeKey [0] := rfl
  have h2 : normalizeKey [] = normalizeKey [0] := rfl
  have h3 : normalizeKey [5, 0, 64, 0, 0] = normalizeKey [5, 0, 64] := rfl
  unfold seedWords
  rw [h1, h2, h3]
  exact ⟨rfl, rfl, rfl⟩

/-- Signed seeding is not injective: `seed_i128 (-x) = seed_i128 x`. -/
theorem refute_signed_seed_injective (x : Int) :
    seedI128 (-x) = seedI128 x := by
  unfold seedI128
  rw [Int.natAbs_neg]

theorem wordsOf_zero : wordsOf 0 = [0] := rfl
theorem wordsOf_small (v : Nat) (h : 0 < v) (h2 : v < 4294967296) :
    wordsOf v = [v.toUInt32] := by
  unfold wordsOf wordsOfAux
  simp [show v ≠ 0 by omega, h2]

private theorem shiftRight_toNat_lt (a : UInt32) (s : Nat) (hs : s < 32) :
    (a >>> s.toUInt32).toNat < 2 ^ (32 - s) := by
  have h : (a >>> s.toUInt32).toNat = a.toNat >>> s := by
    rw [UInt32.toNat_shiftRight]
    simp [Nat.mod_eq_of_lt hs]
  rw [h, Nat.shiftRight_eq_div_pow]
  have hlt := UInt32.toNat_lt a
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0:Nat) < 2 by decide))]
  calc a.toNat < 2 ^ 32 := hlt
    _ = 2 ^ (32 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega

theorem getrandbits_zero (r : Rng) : getrandbits r 0 = (0, r) := by
  rw [getrandbits]; simp

/-- `getrandbits(k) < 2^k` for every `k` (hence on the asserted
    domain `k ≤ 128`). -/
theorem getrandbits_lt (r : Rng) (k : Nat) :
    (getrandbits r k).1 < 2 ^ k := by
  have key : ∀ (fuel k : Nat), k ≤ fuel → ∀ r : Rng,
      (getrandbits r k).1 < 2 ^ k := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk r
      have : k = 0 := by omega
      subst this
      rw [getrandbits_zero]; simp
    | succ fuel ih =>
      intro k hk r
      rw [getrandbits]
      by_cases hk0 : k = 0
      · simp [hk0]
      by_cases hk32 : k ≤ 32
      · simp only [hk0, hk32, ite_false, ite_true]
        have := shiftRight_toNat_lt (genrand r).1 (32 - k) (by omega)
        rwa [show 32 - (32 - k) = k by omega] at this
      · simp only [hk0, hk32, ite_false]
        have hrest := ih (k - 32) (by omega) (genrand r).2
        have hw := UInt32.toNat_lt (genrand r).1
        have hpow : (2 : Nat) ^ k = 2 ^ 32 * 2 ^ (k - 32) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow]
        omega
  exact key k k (Nat.le_refl k) r

/-- Any value `randbelow` returns is `< n`; fuel exhaustion is
    `none`, never a wrong value. -/
theorem randbelowFuel_lt (fuel : Nat) (r : Rng) (n v : Nat) (r' : Rng)
    (h : randbelowFuel fuel r n = some (v, r')) : v < n ∨ n = 0 ∧ v = 0 := by
  induction fuel generalizing r with
  | zero =>
    unfold randbelowFuel at h
    by_cases hn : n = 0
    · subst hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨rfl, h.1.symm⟩
    · simp at h
  | succ fuel ih =>
    unfold randbelowFuel at h
    by_cases hn : n = 0
    · subst hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨rfl, h.1.symm⟩
    · simp only [] at h
      by_cases hv : (getrandbits r (Nat.log2 n + 1)).1 < n
      · simp [hv] at h; exact Or.inl (by omega)
      · simp [hv] at h; exact ih _ h

theorem randbelow_zero (r : Rng) : randbelow r 0 = some (0, r) := rfl

/-- `randbelow(1)` returns 0 whenever it returns. -/
theorem randbelow_one (r : Rng) (v : Nat) (r' : Rng)
    (h : randbelow r 1 = some (v, r')) : v = 0 := by
  have := randbelowFuel_lt checkerFuel r 1 v r' h
  omega

/-- Refutation: `randbelow(1)` is not draw-free. On a state whose
    first tempered word is odd (`getrandbits(1) = 1`, rejected) and
    second is even, it consumes exactly two draws. A model that
    special-cases `n = 1` to draw nothing diverges from Rust here
    and on every subsequent draw. -/
theorem refute_randbelow_one_draw_free :
    ∃ r' : Rng,
      randbelow { mt := (Array.replicate N 0).set! 0 0x80000000, index := 0 } 1
        = some (0, r') ∧ r'.index = 2 := by
  refine ⟨{ mt := (Array.replicate N 0).set! 0 0x80000000, index := 2 }, ?_, rfl⟩
  unfold randbelow checkerFuel
  rw [randbelowFuel]
  simp [getrandbits, genrand, temper, N]
  rw [randbelowFuel]
  simp [getrandbits, genrand, temper, N]
  all_goals omega

/-- `randomNum < 2^53`, so `random() = randomNum / 2^53 ∈ [0, 1)`
    and the Rust `f64` computation is exact (numerator and the
    power-of-two scale are both exactly representable). -/
theorem randomNum_lt (r : Rng) : (randomNum r).1 < 2 ^ 53 := by
  unfold randomNum
  dsimp only []
  have ha : ((genrand r).1 >>> 5).toNat < 2 ^ 27 := by
    have h : ((genrand r).1 >>> 5).toNat
        = (genrand r).1.toNat >>> 5 := by
      rw [UInt32.toNat_shiftRight]; simp
    rw [h, Nat.shiftRight_eq_div_pow,
      Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0:Nat) < 2 by decide))]
    have := UInt32.toNat_lt (genrand r).1
    calc (genrand r).1.toNat < 2 ^ 32 := this
      _ = 2 ^ 27 * 2 ^ 5 := by rw [← Nat.pow_add]
  have hb : ((genrand (genrand r).2).1 >>> 6).toNat < 2 ^ 26 := by
    have h : ((genrand (genrand r).2).1 >>> 6).toNat
        = (genrand (genrand r).2).1.toNat >>> 6 := by
      rw [UInt32.toNat_shiftRight]; simp
    rw [h, Nat.shiftRight_eq_div_pow,
      Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0:Nat) < 2 by decide))]
    have := UInt32.toNat_lt (genrand (genrand r).2).1
    calc (genrand (genrand r).2).1.toNat < 2 ^ 32 := this
      _ = 2 ^ 26 * 2 ^ 6 := by rw [← Nat.pow_add]
  omega

/-- Refutation: Rust truncating division is not Lean `Int.ediv`;
    a model using `/` on `Int` miscounts negative-step ranges. -/
theorem refute_truncDiv_ediv :
    truncDiv (-7) 2 = -3 ∧ (-7 : Int) / 2 = -4 := by decide

theorem randrangeCount_examples :
    randrangeCount 0 100 7 = 15
      ∧ randrangeCount 0 100 (-7) = -13
      ∧ randrangeCount 10 0 (-3) = 4
      ∧ randrangeCount 5 5 1 = 0 := by decide

/-- A returned `randrange` value is `start + step * i` for some
    `i` below the count — the exact Rust formula. -/
theorem randrangeRange_spec (r : Rng) (start stop step v : Int)
    (r' : Rng) (h : randrangeRange r start stop step = some (v, r')) :
    step ≠ 0 ∧ 0 < randrangeCount start stop step
      ∧ ∃ i : Nat, (i : Int) < randrangeCount start stop step
        ∧ v = start + step * (i : Int) := by
  unfold randrangeRange at h
  by_cases hs : step = 0
  · simp [hs] at h
  by_cases hn : randrangeCount start stop step ≤ 0
  · simp [hs, hn] at h
  · simp only [hs, hn, ite_false] at h
    cases hb : randbelow r (randrangeCount start stop step).toNat with
    | none => simp [hb] at h
    | some p =>
      obtain ⟨i, r''⟩ := p
      simp [hb] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨hs, by omega, i, ?_, rfl⟩
      have hlt := randbelowFuel_lt checkerFuel r
        (randrangeCount start stop step).toNat i r'' hb
      rcases hlt with hlt | ⟨h0, -⟩
      · have : (i : Int) < ((randrangeCount start stop step).toNat : Int) := by
          exact_mod_cast hlt
        rwa [Int.toNat_of_nonneg (by omega)] at this
      · omega

theorem choiceIndex_lt (r : Rng) (len v : Nat) (r' : Rng)
    (h : choiceIndex r len = some (v, r')) : v < len := by
  unfold choiceIndex at h
  by_cases hl : len = 0
  · simp [hl] at h
  · simp only [hl, ite_false] at h
    have := randbelowFuel_lt checkerFuel r len v r' h
    omega

/-- `sampleSetSize` branch boundary values, mirrored exactly. -/
theorem sampleSetSize_examples :
    sampleSetSize 0 = 21 ∧ sampleSetSize 5 = 21
      ∧ sampleSetSize 6 = 85 ∧ sampleSetSize 10 = 85 := by decide

/-- Refutation: the sample branch is not decided by `n` alone;
    `n = 50` is pool for `k = 10` (setsize 85) but selected-set
    for `k = 5` (setsize 21). -/
theorem refute_sample_branch_n_only :
    50 ≤ sampleSetSize 10 ∧ ¬ 50 ≤ sampleSetSize 5 := by decide

/-- Refutation: shuffle is not the identity and not sorting.
    On the all-zero state every `randbelow` draws 0, so
    `shuffle [0, 1] = [1, 0]`. -/
theorem refute_shuffle_identity :
    (shuffleList { mt := Array.replicate N 0, index := 0 } [0, 1]).map
      Prod.fst = some [1, 0] := by
  have hb : randbelow { mt := Array.replicate N 0, index := 0 } 2
      = some (0, { mt := Array.replicate N 0, index := 1 }) := by
    unfold randbelow checkerFuel
    rw [randbelowFuel]
    simp [getrandbits, genrand, temper, N]
    all_goals omega
  simp [shuffleList, shuffleList.go, hb]

/-- Shuffle preserves length whenever it returns. -/
theorem shuffleList_length (r : Rng) (x y : List Nat) (r' : Rng)
    (h : shuffleList r x = some (y, r')) : y.length = x.length := by
  have key : ∀ (i : Nat) (r : Rng) (x y : List Nat) (r' : Rng),
      shuffleList.go i r x = some (y, r') → y.length = x.length := by
    intro i
    induction i with
    | zero =>
      intro r x y r' h
      simp only [shuffleList.go, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
    | succ i ih =>
      intro r x y r' h
      cases i with
      | zero =>
        simp only [shuffleList.go] at h
        cases hb : randbelow r 2 with
        | none => simp [hb] at h
        | some p =>
          obtain ⟨j, r''⟩ := p
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp [List.length_set]
      | succ i =>
        unfold shuffleList.go at h
        cases hb : randbelow r (i + 3) with
        | none => simp [hb] at h
        | some p =>
          obtain ⟨j, r''⟩ := p
          simp only [hb] at h
          have := ih r'' _ y r' h
          simp [List.length_set] at this ⊢
          exact this
  unfold shuffleList at h
  by_cases hx : x.length ≤ 1
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · simp only [hx, ite_false] at h
    exact key _ r x y r' h

/-- Sample returns exactly `k` indices whenever it returns
    (both branches), for `k ≤ n`. -/
theorem sampleIndices_length (r : Rng) (n k : Nat) (y : List Nat)
    (r' : Rng) (h : sampleIndices r n k = some (y, r')) :
    y.length = k := by
  unfold sampleIndices at h
  by_cases hk : k > n
  · simp [hk] at h
  by_cases hb : n ≤ sampleSetSize k
  · simp only [hk, hb, ite_false, ite_true] at h
    have key : ∀ (fuel : Nat) (r : Rng) (pool acc y : List Nat)
        (r' : Rng), sampleIndices.go fuel r pool acc = some (y, r') →
        y.length = acc.length + fuel := by
      intro fuel
      induction fuel with
      | zero =>
        intro r pool acc y r' h
        simp only [sampleIndices.go, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [List.length_reverse]
      | succ fuel ih =>
        intro r pool acc y r' h
        unfold sampleIndices.go at h
        cases hbd : randbelow r pool.length with
        | none => simp [hbd] at h
        | some p =>
          obtain ⟨j, r''⟩ := p
          simp only [hbd] at h
          have := ih r'' _ _ y r' h
          simp at this ⊢
          omega
    have := key k r (List.range n) [] y r' h
    simpa using this
  · simp only [hk, hb, ite_false] at h
    have key : ∀ (tries fuel : Nat) (r : Rng) (acc y : List Nat)
        (r' : Rng),
        sampleIndices.goSel n fuel tries r acc = some (y, r') →
        y.length = acc.length + fuel := by
      intro tries
      induction tries with
      | zero =>
        intro fuel r acc y r' h
        cases fuel with
        | zero =>
          simp only [sampleIndices.goSel, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp [List.length_reverse]
        | succ fuel => simp [sampleIndices.goSel] at h
      | succ tries ih =>
        intro fuel r acc y r' h
        cases fuel with
        | zero =>
          simp only [sampleIndices.goSel, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp [List.length_reverse]
        | succ fuel =>
          unfold sampleIndices.goSel at h
          simp only [Nat.succ_ne_zero, ite_false] at h
          cases hbd : randbelow r n with
          | none => simp [hbd] at h
          | some p =>
            obtain ⟨j, r''⟩ := p
            simp only [hbd] at h
            by_cases hj : j ∈ acc
            · simp only [hj, ite_true] at h
              exact ih (fuel + 1) r'' acc y r' h
            · simp only [hj, ite_false] at h
              have := ih fuel r'' _ y r' h
              simp at this ⊢
              omega
    have := key checkerFuel k r [] y r' h
    simpa using this

-- Axiom audit (integration 2026-12-23): every theorem printed;
-- build.sh fails on any sorryAx.
#print axioms initGenrand_mt_size
#print axioms initGenrand_index
#print axioms mix1Step_mt_size
#print axioms mix2Step_mt_size
#print axioms mix1All_mt_size
#print axioms mix2All_mt_size
#print axioms initByArray_mt_size
#print axioms initByArray_index
#print axioms initByArray_mt_zero
#print axioms seedWords_mt_size
#print axioms new_index
#print axioms genrand_first_index
#print axioms twist_mt_size
#print axioms twist_index
#print axioms genrand_mt_size
#print axioms genrand_index_le
#print axioms refute_key_spelling_injective
#print axioms refute_signed_seed_injective
#print axioms wordsOf_zero
#print axioms wordsOf_small
#print axioms getrandbits_zero
#print axioms getrandbits_lt
#print axioms randbelowFuel_lt
#print axioms randbelow_zero
#print axioms randbelow_one
#print axioms refute_randbelow_one_draw_free
#print axioms randomNum_lt
#print axioms refute_truncDiv_ediv
#print axioms randrangeCount_examples
#print axioms randrangeRange_spec
#print axioms choiceIndex_lt
#print axioms sampleSetSize_examples
#print axioms refute_sample_branch_n_only
#print axioms refute_shuffle_identity
#print axioms shuffleList_length
#print axioms sampleIndices_length

end PyRngDirect
