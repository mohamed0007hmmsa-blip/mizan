/-
  Fortification of `crates/engine-core/src/pyrng.rs`
  (proof-map level at classification: `empirical-only`, 606 lines).

  Why this segment is high-risk: every generated task is a function
  of the seed through this generator.  A programming error in seed
  encoding, bit extraction, rejection sampling, range counting, or
  shuffling changes the ruler itself while looking like a model
  result.  The existing evidence is CPython test vectors; there
  was no theorem layer at all.

  Scope, honestly: this file mirrors and proves the arithmetic
  layer — seed-word encoding/decoding, `getrandbits` extraction
  from a word stream, `_randbelow` rejection, `randrange` counting,
  the tempering/twist word operations, and shuffle/sample
  invariants.  It does NOT re-prove the full 624-word
  `init_by_array` state evolution in Lean, and it does not prove
  the Rust binary equals this model.  The full-state algorithm is
  correspondence-tested against CPython vectors in
  `correspondence.py`; the theorems here pin the parts where a
  small edit silently biases or shifts every draw.
-/

namespace MizanFortify.PyRng

/-! ## 1. Seed-word encoding (`words_of_u128`, `seed_words`)

CPython seed version 2: `abs(seed)` split into little-endian
32-bit words, seed 0 ↦ `[0]`.  Non-minimal spellings (trailing
zero words) denote the same integer and are normalised in Rust. -/

/-- Little-endian base-2^32 value of a word list. -/
def decodeWords : List Nat → Nat
  | [] => 0
  | w :: ws => w + 4294967296 * decodeWords ws

/-- Fuel-bounded word splitting; fuel = the value itself is
always enough since each step at least halves it. -/
def wordsFuel : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, v => (v % 4294967296) :: wordsFuel fuel (v / 4294967296)

/-- Mirror of `words_of_u128` (0 ↦ `[0]`). -/
def wordsOf (v : Nat) : List Nat :=
  if v = 0 then [0] else wordsFuel v v

theorem decodeWords_append_zero (ws : List Nat) :
    decodeWords (ws ++ [0]) = decodeWords ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [decodeWords, ih]

/-- Trailing zero words never change the seed integer: `[5]`,
`[5, 0]`, `[5, 0, 0]` are the same seed.  This is why Rust
normalises spellings before `init_by_array`. -/
theorem decodeWords_append_zeros (ws : List Nat) (k : Nat) :
    decodeWords (ws ++ List.replicate k 0) = decodeWords ws := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc,
      decodeWords_append_zero, ih]

private theorem decode_wordsFuel (fuel v : Nat)
    (h : v < 4294967296 ^ fuel) :
    decodeWords (wordsFuel fuel v) = v := by
  induction fuel generalizing v with
  | zero =>
    simp only [Nat.pow_zero] at h
    have : v = 0 := by omega
    subst this
    rfl
  | succ fuel ih =>
    match v with
    | 0 => rfl
    | v + 1 =>
      simp only [wordsFuel, decodeWords]
      rw [ih]
      · have hmod := Nat.mod_add_div (v + 1) 4294967296
        omega
      · apply Nat.div_lt_of_lt_mul
        calc v + 1 < 4294967296 ^ (fuel + 1) := h
          _ = 4294967296 * 4294967296 ^ fuel := by
              rw [Nat.pow_succ]; exact Nat.mul_comm _ _

theorem decode_wordsOf (v : Nat) : decodeWords (wordsOf v) = v := by
  unfold wordsOf
  split
  · simp_all [decodeWords]
  · apply decode_wordsFuel
    -- v < (2^32)^v for v ≥ 1
    have h1 : v < 2 ^ v := Nat.lt_two_pow_self
    have h2 : (2 : Nat) ^ v ≤ 4294967296 ^ v :=
      Nat.pow_le_pow_left (by decide) v
    omega

/-- Seed encoding is injective on non-negative integers: distinct
seeds get distinct word lists.  (Over signed seeds it is not —
see the refutation.) -/
theorem wordsOf_injective : Function.Injective wordsOf := by
  intro a b h
  have := congrArg decodeWords h
  rwa [decode_wordsOf, decode_wordsOf] at this

theorem wordsOf_zero : wordsOf 0 = [0] := rfl

/-- Every emitted word fits in 32 bits. -/
theorem wordsFuel_lt (fuel v : Nat) :
    ∀ w ∈ wordsFuel fuel v, w < 4294967296 := by
  induction fuel generalizing v with
  | zero => simp [wordsFuel]
  | succ fuel ih =>
    match v with
    | 0 => simp [wordsFuel]
    | v + 1 =>
      intro w hw
      simp only [wordsFuel, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Nat.mod_lt _ (by decide)
      · exact ih _ w hw

theorem wordsOf_lt (v : Nat) : ∀ w ∈ wordsOf v, w < 4294967296 := by
  unfold wordsOf
  split
  · simp
  · exact wordsFuel_lt v v

/-- A word list of 32-bit words decodes below `2^(32 * length)`:
the seed space of `k` words is exactly bounded, no overflow
into a `(k+1)`-th word. -/
theorem decodeWords_lt (ws : List Nat)
    (h : ∀ w ∈ ws, w < 4294967296) :
    decodeWords ws < 4294967296 ^ ws.length := by
  induction ws with
  | nil => simp [decodeWords]
  | cons w ws ih =>
    have hw : w < 4294967296 := h w (by simp)
    have hws := ih (fun x hx => h x (by simp [hx]))
    simp only [decodeWords, List.length_cons, Nat.pow_succ]
    -- w + M * decode < M * M^len since w < M and decode < M^len
    have hM : (0 : Nat) < 4294967296 := by decide
    have hmul : 4294967296 * decodeWords ws ≤
        4294967296 * (4294967296 ^ ws.length - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hpow : (0 : Nat) < 4294967296 ^ ws.length :=
      Nat.pow_pos hM
    calc w + 4294967296 * decodeWords ws
        ≤ (4294967296 - 1) + 4294967296 * (4294967296 ^ ws.length - 1) := by
          omega
      _ = 4294967296 ^ ws.length * 4294967296 - 1 := by
          rw [Nat.mul_sub, Nat.mul_one]
          have : 4294967296 ^ ws.length * 4294967296 =
              4294967296 * 4294967296 ^ ws.length := Nat.mul_comm _ _
          omega
      _ < 4294967296 ^ ws.length * 4294967296 := by
          have : (0 : Nat) < 4294967296 ^ ws.length * 4294967296 :=
            Nat.mul_pos hpow hM
          omega

/- Refutations around seeds. -/

/-- Refuted: seed spelling is injective.  `[5]` and `[5, 0]`
are different lists denoting the same seed; feeding both to
`init_by_array` unnormalised would give different generators
for one integer — the bug the Rust normalisation prevents. -/
theorem refute_spelling_injective :
    ([5] : List Nat) ≠ [5, 0] ∧ decodeWords [5] = decodeWords [5, 0] := by
  decide

/-- Refuted: signed-seed injectivity.  CPython seeds from
`abs(seed)`, so `Random(-1) = Random(1)`; seed sign is not
entropy. -/
theorem refute_signed_seed_injective :
    Int.natAbs (-1) = Int.natAbs 1 ∧ (-1 : Int) ≠ 1 := by decide

/-! ## 2. Bit extraction (`getrandbits`)

Mirror over an abstract word stream: `k = 0` draws nothing;
otherwise `t = ⌈k/32⌉` words are consumed little-endian and the
excess bits of the most significant word are shifted off (the
top word contributes its TOP `r` bits, where
`k = 32*(t-1) + r`, `1 ≤ r ≤ 32`). -/

def getrandbits (k : Nat) (stream : List Nat) :
    Option (Nat × List Nat) :=
  if k = 0 then
    some (0, stream)
  else if stream.length < (k + 31) / 32 then
    none
  else
    some (decodeWords (stream.take ((k + 31) / 32 - 1)) +
            (stream.getD ((k + 31) / 32 - 1) 0 /
              2 ^ (32 - (k - 32 * ((k + 31) / 32 - 1)))) *
              4294967296 ^ ((k + 31) / 32 - 1),
          stream.drop ((k + 31) / 32))

/-- `getrandbits(0)` is 0 and consumes no draw — shifting the
stream here would desynchronise every later draw. -/
theorem getrandbits_zero (stream : List Nat) :
    getrandbits 0 stream = some (0, stream) := rfl

/-- The result of `getrandbits(k)` is always `< 2^k` (given
32-bit stream words): the bound `_randbelow` rejection relies
on. -/
theorem getrandbits_lt (k : Nat) (stream : List Nat) (v : Nat)
    (rest : List Nat)
    (hwords : ∀ w ∈ stream, w < 4294967296)
    (h : getrandbits k stream = some (v, rest)) :
    v < 2 ^ k := by
  unfold getrandbits at h
  split at h
  · simp at h
    rcases h with ⟨rfl, -⟩
    simp_all
  · rename_i hk
    split at h
    · simp at h
    · rename_i hlen
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, -⟩
      -- abbreviations
      obtain ⟨t, ht⟩ : ∃ t, t = (k + 31) / 32 := ⟨_, rfl⟩
      rw [← ht]
      have ht_pos : 0 < t := by
        rw [ht]
        apply Nat.div_pos <;> omega
      have hr_le : k - 32 * (t - 1) ≤ 32 := by
        have h1 : k + 31 < 32 * (t + 1) := by
          have := Nat.div_add_mod (k + 31) 32
          have hmod : (k + 31) % 32 < 32 := Nat.mod_lt _ (by decide)
          omega
        omega
      have hr_pos : 0 < k - 32 * (t - 1) := by
        have h1 : 32 * t ≤ k + 31 := by
          have := Nat.div_add_mod (k + 31) 32
          have hmod : (k + 31) % 32 < 32 := Nat.mod_lt _ (by decide)
          omega
        omega
      obtain ⟨r, hr⟩ : ∃ r, r = k - 32 * (t - 1) := ⟨_, rfl⟩
      rw [← hr]
      have hk_eq : k = 32 * (t - 1) + r := by omega
      -- low part bound
      have hlow : decodeWords (stream.take (t - 1)) <
          4294967296 ^ (t - 1) := by
        have hlen' : (stream.take (t - 1)).length = t - 1 := by
          rw [List.length_take]
          omega
        have := decodeWords_lt (stream.take (t - 1))
          (fun w hw => hwords w (List.mem_of_mem_take hw))
        rwa [hlen'] at this
      -- top part bound: top < 2^r
      have htop_word : stream.getD (t - 1) 0 < 4294967296 := by
        unfold List.getD
        match hw : stream[t - 1]? with
        | none => decide
        | some w => exact hwords w (List.mem_of_getElem? hw)
      have htop : stream.getD (t - 1) 0 / 2 ^ (32 - r) < 2 ^ r := by
        apply Nat.div_lt_of_lt_mul
        calc stream.getD (t - 1) 0 < 4294967296 := htop_word
          _ = 2 ^ (32 - r) * 2 ^ r := by
              have h32 : (4294967296 : Nat) = 2 ^ 32 := rfl
              rw [h32, ← Nat.pow_add]
              congr 1
              omega
      -- combine
      have hpow32 : (4294967296 : Nat) ^ (t - 1) = 2 ^ (32 * (t - 1)) := by
        rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, ← Nat.pow_mul]
      rw [hk_eq, Nat.pow_add, ← hpow32]
      have hmul : (stream.getD (t - 1) 0 / 2 ^ (32 - r)) *
            4294967296 ^ (t - 1) ≤
          (2 ^ r - 1) * 4294967296 ^ (t - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hpos : (0 : Nat) < 4294967296 ^ (t - 1) :=
        Nat.pow_pos (by decide)
      have h2r : (0 : Nat) < 2 ^ r := Nat.pow_pos (by decide)
      have hj_ge : 4294967296 ^ (t - 1) ≤ 2 ^ r * 4294967296 ^ (t - 1) :=
        Nat.le_mul_of_pos_left _ h2r
      have hcomm2 : 4294967296 ^ (t - 1) * 2 ^ r =
          2 ^ r * 4294967296 ^ (t - 1) := Nat.mul_comm _ _
      calc decodeWords (stream.take (t - 1)) +
              (stream.getD (t - 1) 0 / 2 ^ (32 - r)) *
                4294967296 ^ (t - 1)
          ≤ (4294967296 ^ (t - 1) - 1) +
              (2 ^ r - 1) * 4294967296 ^ (t - 1) :=
            Nat.add_le_add (by omega) hmul
        _ = 4294967296 ^ (t - 1) * 2 ^ r - 1 := by
            rw [Nat.sub_mul, Nat.one_mul,
              Nat.mul_comm (2 ^ r) (4294967296 ^ (t - 1))]
            omega
        _ < 4294967296 ^ (t - 1) * 2 ^ r :=
            Nat.sub_lt (Nat.mul_pos hpos h2r) (by decide)

/-- `getrandbits(k)` for `k > 0` consumes exactly `⌈k/32⌉`
words — never fewer (which would reuse bits) and never more
(which would skip draws). -/
theorem getrandbits_consumes (k : Nat) (stream : List Nat) (v : Nat)
    (rest : List Nat) (hk : 0 < k)
    (h : getrandbits k stream = some (v, rest)) :
    rest.length + (k + 31) / 32 = stream.length := by
  unfold getrandbits at h
  split at h
  · omega
  · split at h
    · simp at h
    · rename_i hlen
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨-, rfl⟩
      rw [List.length_drop]
      omega

/-- Refuted: the top word contributes its low bits.  For
`k = 33` the second word `2^31` contributes 1 (its top bit),
not 0 (its low bit) — a low-bits implementation is a different
generator. -/
theorem refute_getrandbits_low_bits :
    getrandbits 33 [0, 2147483648] = some (4294967296, []) := by
  decide

/-! ## 3. Rejection sampling (`_randbelow`)

Mirror with explicit fuel (the Rust loop is unbounded; fuel
makes termination a hypothesis instead of an assumption).
`_randbelow(0)` draws nothing; `_randbelow(1)` still draws. -/

def bitLength (n : Nat) : Nat := n.log2 + 1

def randbelowFuel : Nat → Nat → List Nat → Option (Nat × List Nat)
  | _, 0, stream => some (0, stream)
  | 0, _ + 1, _ => none
  | fuel + 1, n + 1, stream =>
    match getrandbits (bitLength (n + 1)) stream with
    | none => none
    | some (r, rest) =>
      if r < n + 1 then some (r, rest)
      else randbelowFuel fuel (n + 1) rest

/-- Every accepted `_randbelow(n)` result is `< n`: rejection,
not modulo, is what makes the draw uniform. -/
theorem randbelowFuel_lt (fuel n : Nat) (stream : List Nat)
    (v : Nat) (rest : List Nat)
    (h : randbelowFuel fuel n stream = some (v, rest)) :
    v < n ∨ n = 0 ∧ v = 0 := by
  induction fuel generalizing stream with
  | zero =>
    match n with
    | 0 => simp [randbelowFuel] at h; exact Or.inr ⟨rfl, h.1.symm⟩
    | _ + 1 => simp [randbelowFuel] at h
  | succ fuel ih =>
    match n with
    | 0 => simp [randbelowFuel] at h; exact Or.inr ⟨rfl, h.1.symm⟩
    | n + 1 =>
      unfold randbelowFuel at h
      split at h
      · simp at h
      · rename_i r rest' hdraw
        split at h
        · rename_i hlt
          simp at h
          exact Or.inl (h.1 ▸ hlt)
        · exact ih rest' h

/-- `_randbelow(0)` consumes no draw; the stream is untouched. -/
theorem randbelow_zero (fuel : Nat) (stream : List Nat) :
    randbelowFuel fuel 0 stream = some (0, stream) := by
  cases fuel <;> rfl

/-- `_randbelow(n)` for `n > 0` consumes at least one word on
success — in particular `_randbelow(1)` is not free.  Skipping
its draw desynchronises the whole task stream. -/
theorem randbelow_consumes (fuel n : Nat) (stream : List Nat)
    (v : Nat) (rest : List Nat) (hn : 0 < n)
    (h : randbelowFuel fuel n stream = some (v, rest)) :
    rest.length < stream.length := by
  induction fuel generalizing stream with
  | zero =>
    match n with
    | 0 => omega
    | _ + 1 => simp [randbelowFuel] at h
  | succ fuel ih =>
    match n with
    | 0 => omega
    | n + 1 =>
      unfold randbelowFuel at h
      split at h
      · simp at h
      · rename_i r rest' hdraw
        have hcons : rest'.length + (bitLength (n + 1) + 31) / 32 =
            stream.length :=
          getrandbits_consumes _ _ _ _ (by unfold bitLength; omega) hdraw
        have hpos : 0 < (bitLength (n + 1) + 31) / 32 := by
          apply Nat.div_pos _ (by decide)
          unfold bitLength
          omega
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          have hlen_eq : rest.length + (bitLength (n + 1) + 31) / 32 =
              stream.length := by
            rw [← h.2]
            exact hcons
          omega
        · have hlt := ih rest' h
          omega

/- Refutations around rejection. -/

/-- Refuted: `_randbelow(1)` draws nothing.  With first word
`2^31` the 1-bit draw is 1, rejected, and a second word is
consumed before returning 0. -/
theorem refute_randbelow_one_free :
    randbelowFuel 5 1 [2147483648, 0] = some (0, []) := by decide

/-- Refuted: modulo reduction equals rejection.  For `n = 3`
the stream below rejects the first draw (top two bits `11`)
and returns 2; reducing the first word modulo 3 would return
a different value from a different stream position. -/
theorem refute_randbelow_modulo :
    randbelowFuel 5 3 [3221225473, 2147483648] = some (2, []) ∧
    3221225473 % 3 ≠ 2 := by
  decide

/-! ## 4. Range counting (`randrange` / `randint`)

Mirror of CPython's `n` formula.  The count must include the
last partial step; truncation loses it. -/

def randrangeCount (width step : Int) : Int :=
  if 0 < step then Int.tdiv (width + step - 1) step
  else Int.tdiv (width + step + 1) step

/-- For positive step and width, the count `n` satisfies
`(n-1)*step < width ≤ n*step`: exactly the values
`start, start+step, …, start+(n-1)*step` lie in the range,
no missing last value and no extra one. -/
theorem randrangeCount_pos_spec (width step : Int)
    (hw : 0 < width) (hs : 0 < step) :
    1 ≤ randrangeCount width step ∧
    (randrangeCount width step - 1) * step < width ∧
    width ≤ randrangeCount width step * step := by
  unfold randrangeCount
  rw [ite_eq_left hs,
    Int.tdiv_eq_ediv_of_nonneg (show (0:Int) ≤ width + step - 1 by omega)]
  have hdiv := Int.mul_ediv_add_emod (width + step - 1) step
  have hmod_nonneg := Int.emod_nonneg (width + step - 1)
    (show step ≠ 0 by omega)
  have hmod_lt := Int.emod_lt_of_pos (width + step - 1) hs
  obtain ⟨q, hq⟩ : ∃ q, q = (width + step - 1) / step := ⟨_, rfl⟩
  rw [← hq] at hdiv ⊢
  have hcomm : step * q = q * step := Int.mul_comm _ _
  have hexpand : (q - 1) * step = q * step - step := by
    rw [Int.sub_mul, Int.one_mul]
  have hq1 : 1 ≤ q := by
    by_cases hlt : 1 ≤ q
    · exact hlt
    · have hq0 : q ≤ 0 := by omega
      have hle : q * step ≤ 0 := by
        have h := Int.mul_le_mul_of_nonneg_right hq0
          (show (0:Int) ≤ step by omega)
        simpa using h
      omega
  exact ⟨hq1, by omega, by omega⟩

/-- Every drawn index `i < n` lands inside `[start, stop)`. -/
theorem randrange_value_in_range (start stop step i : Int)
    (hs : 0 < step) (hi : 0 ≤ i)
    (hcount : i < randrangeCount (stop - start) step)
    (hw : 0 < stop - start) :
    start ≤ start + step * i ∧ start + step * i < stop := by
  have hspec := randrangeCount_pos_spec (stop - start) step hw hs
  constructor
  · have : 0 ≤ step * i := Int.mul_nonneg (by omega) hi
    omega
  · have hle : step * i ≤ step * (randrangeCount (stop - start) step - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hcomm : step * (randrangeCount (stop - start) step - 1) =
        (randrangeCount (stop - start) step - 1) * step := Int.mul_comm _ _
    omega

/-- Refuted: truncating `width / step` counts the values.
Width 10, step 7 has values at offsets 0 and 7 (count 2);
truncation gives 1 and the value 7 becomes unreachable. -/
theorem refute_randrange_truncation :
    randrangeCount 10 7 = 2 ∧ (10 : Int) / 7 = 1 := by decide

/-- Negative-step count, concrete mirror check (the general
positive-step theorem above is the load-bearing one; CPython's
formula is symmetric and the correspondence script checks
negative ranges against CPython). -/
theorem randrangeCount_negative_example :
    randrangeCount (-10) (-7) = 2 ∧ randrangeCount (-14) (-7) = 2 ∧
    randrangeCount (-15) (-7) = 3 := by
  decide

/-! ## 5. Tempering and twist word operations

Exact `UInt32` mirrors of the word operations in
`genrand_uint32` and `twist`.  Constants are checked against
the Rust source by `correspondence.py`. -/

def temper (y0 : UInt32) : UInt32 :=
  let y1 := y0 ^^^ (y0 >>> 11)
  let y2 := y1 ^^^ ((y1 <<< 7) &&& 0x9d2c5680)
  let y3 := y2 ^^^ ((y2 <<< 15) &&& 0xefc60000)
  y3 ^^^ (y3 >>> 18)

theorem temper_zero : temper 0 = 0 := by decide

/-- Tempered output is a 32-bit word (by type), so the stream
words fed to `getrandbits` satisfy its hypothesis. -/
theorem temper_lt (y : UInt32) : (temper y).toNat < 4294967296 :=
  UInt32.toNat_lt _

/-- Refuted: tempering is the identity (dropping it would still
"look random" in smoke tests but change every draw). -/
theorem refute_temper_identity : temper 1 ≠ 1 ∧ temper 0x80000000 ≠ 0x80000000 := by
  decide

/-- The twist's combined word: top bit from `mt[i]`, low 31 bits
from `mt[i+1]`. -/
def twistY (mtI mtNext : UInt32) : UInt32 :=
  (mtI &&& 0x80000000) ||| (mtNext &&& 0x7fffffff)

def twistWord (mtI mtNext mtM : UInt32) : UInt32 :=
  let y := twistY mtI mtNext
  let x := mtM ^^^ (y >>> 1)
  if y &&& 1 != 0 then x ^^^ 0x9908b0df else x

/-- The matrix constant is applied exactly when the combined
word is odd — both branches pinned. -/
theorem twistWord_odd (mtI mtNext mtM : UInt32)
    (h : twistY mtI mtNext &&& 1 != 0) :
    twistWord mtI mtNext mtM =
      (mtM ^^^ (twistY mtI mtNext >>> 1)) ^^^ 0x9908b0df := by
  simp [twistWord, h]

theorem twistWord_even (mtI mtNext mtM : UInt32)
    (h : ¬ (twistY mtI mtNext &&& 1 != 0)) :
    twistWord mtI mtNext mtM =
      mtM ^^^ (twistY mtI mtNext >>> 1) := by
  simp [twistWord, h]

/-- Refuted: the matrix constant is always applied.  On an
all-zero state the twist word is 0. -/
theorem refute_twist_always_matrix : twistWord 0 0 0 = 0 := by decide

/-- One `init_genrand` recurrence step, exact wrapping
arithmetic. -/
def initStep (prev : UInt32) (i : UInt32) : UInt32 :=
  (1812433253 : UInt32) * (prev ^^^ (prev >>> 30)) + i

theorem initStep_zero (i : UInt32) : initStep 0 i = i := by
  simp [initStep]

/-! ## 6. Shuffle and sample invariants

Shuffle is a composition of swaps, hence a bijection: no element
is lost or duplicated whatever indices the RNG produces.
Sample (pool method, abstracted to removal of the chosen
element; exact replace-with-last order is correspondence-tested)
returns distinct elements of the pool. -/

def swapIdx (i j x : Nat) : Nat :=
  if x = i then j else if x = j then i else x

theorem swapIdx_involutive (i j x : Nat) :
    swapIdx i j (swapIdx i j x) = x := by
  by_cases h1 : x = i
  · by_cases h2 : j = i
    · simp [swapIdx, h1, h2]
    · simp [swapIdx, h1, h2]
  · by_cases h2 : x = j
    · by_cases h3 : i = j
      · simp [swapIdx, h2, h3]
      · simp [swapIdx, h2]
    · simp [swapIdx, h1, h2]

/-- A shuffle modelled as applying a list of swaps to positions. -/
def shuffleFn : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (i, j) :: rest, x => shuffleFn rest (swapIdx i j x)

/-- After any shuffle, every value is hit exactly once: the
shuffled sequence is a permutation, never a duplication or a
loss, whatever indices the RNG produced. -/
theorem shuffleFn_exists_unique (swaps : List (Nat × Nat)) (a : Nat) :
    ∃ x, shuffleFn swaps x = a ∧
      ∀ y, shuffleFn swaps y = a → y = x := by
  induction swaps with
  | nil =>
    exact ⟨a, rfl, fun y hy => hy⟩
  | cons s rest ih =>
    obtain ⟨i, j⟩ := s
    obtain ⟨y, hy, huniq⟩ := ih
    refine ⟨swapIdx i j y, ?_, ?_⟩
    · show shuffleFn rest (swapIdx i j (swapIdx i j y)) = a
      rw [swapIdx_involutive]
      exact hy
    · intro z hz
      have hz' : shuffleFn rest (swapIdx i j z) = a := hz
      have h1 : swapIdx i j z = y := huniq _ hz'
      have h2 := congrArg (swapIdx i j) h1
      rwa [swapIdx_involutive] at h2

/-- Refuted: shuffle is the identity / sorted order.  One swap
already moves elements; a no-op shuffle would be caught here
and by the CPython vectors. -/
theorem refute_shuffle_identity :
    shuffleFn [(0, 2)] 0 = 2 ∧ shuffleFn [(0, 2)] 2 = 0 ∧
    shuffleFn [(0, 2)] 1 = 1 := by
  decide

/-- Pool sample abstracted to removal of the chosen element.
Indices are the `_randbelow(pool.len())` draws. -/
def samplePool : List Nat → List Nat → List Nat
  | _, [] => []
  | pool, j :: js =>
    match pool[j]? with
    | none => []
    | some v => v :: samplePool (pool.erase v) js

theorem samplePool_subset (pool indices : List Nat) :
    ∀ x ∈ samplePool pool indices, x ∈ pool := by
  induction indices generalizing pool with
  | nil => simp [samplePool]
  | cons j js ih =>
    intro x hx
    unfold samplePool at hx
    split at hx
    · simp at hx
    · rename_i v hv
      simp at hx
      rcases hx with rfl | hx
      · exact List.mem_of_getElem? hv
      · exact List.mem_of_mem_erase (ih (pool.erase v) x hx)

/-- Sampled elements are distinct when the pool is: sampling
without replacement cannot repeat an element, whatever indices
are drawn. -/
theorem samplePool_nodup (pool indices : List Nat)
    (hpool : pool.Nodup) : (samplePool pool indices).Nodup := by
  induction indices generalizing pool with
  | nil => simp [samplePool]
  | cons j js ih =>
    unfold samplePool
    split
    · simp
    · rename_i v hv
      rw [List.nodup_cons]
      constructor
      · intro hmem
        have hmem' := samplePool_subset (pool.erase v) js v hmem
        -- v ∉ pool.erase v when pool is duplicate-free
        have key : ∀ (l : List Nat), l.Nodup → v ∉ l.erase v := by
          intro l
          induction l with
          | nil => intro _; simp [List.erase]
          | cons a l ihl =>
            intro hnd
            rw [List.nodup_cons] at hnd
            unfold List.erase
            split
            · rename_i h
              simp only [beq_iff_eq] at h
              subst h
              exact hnd.1
            · rename_i h
              intro hmem
              rcases List.mem_cons.mp hmem with hv | hmem
              · simp [hv] at h
              · exact ihl hnd.2 hmem
        exact key pool hpool hmem'
      · exact ih (pool.erase v) (List.Nodup.erase v hpool)

/-- Sample length never exceeds the number of draws requested. -/
theorem samplePool_length_le (pool indices : List Nat) :
    (samplePool pool indices).length ≤ indices.length := by
  induction indices generalizing pool with
  | nil => simp [samplePool]
  | cons j js ih =>
    unfold samplePool
    split
    · simp
    · rename_i v _
      simp only [List.length_cons]
      have hle := ih (pool.erase v)
      omega

/-- Refuted: sampling with replacement distinctness — the pool
removal is load-bearing; drawing index 0 twice from the
shrinking pool gives two different elements. -/
theorem refute_sample_with_replacement :
    samplePool [10, 20, 30] [0, 0] = [10, 20] := by decide

end MizanFortify.PyRng

#print axioms MizanFortify.PyRng.decode_wordsOf
#print axioms MizanFortify.PyRng.wordsOf_injective
#print axioms MizanFortify.PyRng.getrandbits_lt
#print axioms MizanFortify.PyRng.getrandbits_consumes
#print axioms MizanFortify.PyRng.randbelowFuel_lt
#print axioms MizanFortify.PyRng.randbelow_consumes
#print axioms MizanFortify.PyRng.randrangeCount_pos_spec
#print axioms MizanFortify.PyRng.shuffleFn_exists_unique
#print axioms MizanFortify.PyRng.samplePool_nodup

-- Integration 2026-12-22: axiom print for every theorem in this file
-- (generated list; standard axioms only, zero sorryAx checked by build.sh).
#print axioms MizanFortify.PyRng.decodeWords_append_zero
#print axioms MizanFortify.PyRng.decodeWords_append_zeros
#print axioms MizanFortify.PyRng.wordsOf_zero
#print axioms MizanFortify.PyRng.wordsFuel_lt
#print axioms MizanFortify.PyRng.wordsOf_lt
#print axioms MizanFortify.PyRng.decodeWords_lt
#print axioms MizanFortify.PyRng.refute_spelling_injective
#print axioms MizanFortify.PyRng.refute_signed_seed_injective
#print axioms MizanFortify.PyRng.getrandbits_zero
#print axioms MizanFortify.PyRng.refute_getrandbits_low_bits
#print axioms MizanFortify.PyRng.randbelow_zero
#print axioms MizanFortify.PyRng.refute_randbelow_one_free
#print axioms MizanFortify.PyRng.refute_randbelow_modulo
#print axioms MizanFortify.PyRng.randrange_value_in_range
#print axioms MizanFortify.PyRng.refute_randrange_truncation
#print axioms MizanFortify.PyRng.randrangeCount_negative_example
#print axioms MizanFortify.PyRng.temper_zero
#print axioms MizanFortify.PyRng.temper_lt
#print axioms MizanFortify.PyRng.refute_temper_identity
#print axioms MizanFortify.PyRng.twistWord_odd
#print axioms MizanFortify.PyRng.twistWord_even
#print axioms MizanFortify.PyRng.refute_twist_always_matrix
#print axioms MizanFortify.PyRng.initStep_zero
#print axioms MizanFortify.PyRng.swapIdx_involutive
#print axioms MizanFortify.PyRng.refute_shuffle_identity
#print axioms MizanFortify.PyRng.samplePool_subset
#print axioms MizanFortify.PyRng.samplePool_length_le
#print axioms MizanFortify.PyRng.refute_sample_with_replacement
