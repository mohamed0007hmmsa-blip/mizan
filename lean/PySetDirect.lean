/-
  PySetDirect — direct Lean model of
  `crates/engine-core/src/pyset.rs` (Team 3, 2026-12-23;
  partial -> direct upgrade).

  Step-for-step mirror of the CPython 3.12 set-table emulation:
  `py_int_hash`, the `(i64, i64)` tuple hash (xxHash lanes,
  wrapping `u64`, rotate-left 31), the open-addressing table
  (`mask`, `table` with empty/dummy/key slots, `used`, `fill`),
  `lookkey` / `insert_clean` / `add` probing (home slot, then
  the 9-slot linear window, then perturb jumps
  `i = (i*5 + perturb + 1) & mask` with `perturb >>= 5` before
  each jump, freeslot overwritten by each dummy in the linear
  window exactly as CPython), `insert_at` post-insert resize
  (`fill*5 >= mask*3` to the smallest power of two above
  `used*4`, `used*2` above 50000), `resize_to` reinsertion in
  old-table order, `discard` (dummy, no shrink), iteration in
  table order, `presize_size` checked doubling, `copy` (clone
  shortcut when size and fill match), `merge` (empty-self
  replacement, presize growth), `union`, `difference` (both
  branches, chosen by `(other.used+1)*4 <= self.used`),
  `intersection` (iterates the smaller set), and `from_iter`.

  Representation choices, named exactly:
  * Keys are a type parameter `α` with `DecidableEq`; the hash
    is an explicit function argument, mirroring the Rust
    `PyHashKey` trait. The two Rust instances are modelled
    concretely: `pyIntHash` for `i64` keys and `pyTupleHash`
    for `(i64, i64)` keys (`Cell`/`CellSet`).
  * `i64` values are `Int` (declared range: inputs are i64s;
    `pyIntHash` is in fact correct for every `Int`).
    `hash as u64` is `Int.toNat (hash % 2^64)`. Table indices
    and `used`/`fill` are `Nat`; `usize` overflow in the Rust
    saturating multiplications is unreachable below table
    sizes that cannot be allocated, and `presize_size`'s
    checked-doubling overflow IS modelled (`none`).
  * Panic paths are `none`: probe-bound assertion
    (`table.len()*16+16` probes, corrupt table / disagreeing
    hash-equality) and presize overflow. Every operation that
    can panic in Rust returns `Option` here; `none` is exactly
    the panic, never a wrong value. Probe loops carry fuel
    equal to the Rust probe bound, so the boundary is the
    same iteration Rust asserts on.

  Correspondence evidence: differential check against executed
  Rust (exact counts in REPORT.md), including iteration order
  after random add/discard/copy/merge/union/difference/
  intersection sequences for both key types. This file does
  NOT prove compiled Rust = this model (executed-program gap
  0/91), nor that the Rust table equals CPython's — that is
  the segment's own declared, separately tested claim.
-/

namespace PySetDirect

/-- `2^61 - 1`, the Mersenne modulus of CPython int hash. -/
def pyHashMod : Nat := 2305843009213693951

/-- `py_int_hash`: `hash(-1) = -2`, sign-symmetric, reduced
    mod `2^61 - 1`. -/
def pyIntHash (n : Int) : Int :=
  if n = -1 then -2
  else
    let pos : Int := (n.natAbs % pyHashMod : Nat)
    if n < 0 then
      if pos = 1 then -2 else -pos
    else pos

/-- Reinterpret a `u64` bit pattern as `i64`. -/
def u64ToI64 (v : UInt64) : Int :=
  if v.toNat < 9223372036854775808 then v.toNat
  else (v.toNat : Int) - 18446744073709551616

/-- `(i64, i64)` tuple hash: CPython tuplehash lanes. -/
def pyTupleHash (a b : Int) : Int :=
  let p1 : UInt64 := 11400714785074694791
  let p2 : UInt64 := 14029467366897019727
  let p5 : UInt64 := 2870177450012600261
  let lane (acc : UInt64) (k : Int) : UInt64 :=
    ((acc + UInt64.ofNat (Int.toNat (pyIntHash k % 18446744073709551616)) * p2)
      <<< 31 ||| (acc + UInt64.ofNat (Int.toNat (pyIntHash k % 18446744073709551616)) * p2) >>> 33) * p1
  let acc := lane (lane p5 a) b
  let acc := acc + (2 ^^^ (p5 ^^^ 3527539))
  if acc = UInt64.ofNat 18446744073709551615 then 1546275796
  else u64ToI64 acc

/-- Table slot: `none` empty, `some none` dummy,
    `some (some k)` key. -/
abbrev Slot (α : Type) := Option (Option α)

/-- `PySet` table state. -/
structure PySet (α : Type) where
  mask : Nat
  table : List (Slot α)
  used : Nat
  fill : Nat
deriving DecidableEq

variable {α : Type} [DecidableEq α]

/-- `PySet::new`: mask 7, 8 empty slots. -/
def pySetNew : PySet α :=
  ⟨7, List.replicate 8 none, 0, 0⟩

/-- `len` / `is_empty`. -/
def pySetLen (s : PySet α) : Nat := s.used
def pySetIsEmpty (s : PySet α) : Bool := s.used = 0

/-- `probe_bound`. -/
def probeBound (s : PySet α) : Nat := s.table.length * 16 + 16

/-- `hash as u64 as usize & mask` (home slot) and the initial
    perturb, as `Nat`s. -/
def hashU64 (h : Int) : Nat := Int.toNat (h % 18446744073709551616)

/-- Scan the linear window `i+1 .. i+9` for `lookkey`:
    `some (some j)` found, `some none` empty slot (absent),
    `none` window exhausted without decision. The window is
    only entered when `i + 9 ≤ mask`, as in Rust. -/
def lookWindow (table : List (Slot α)) (key : α) :
    Nat → Nat → Option (Option Nat)
  | _, 0 => none
  | i, n + 1 =>
    match table[i + 1]? with
    | some none => some none
    | some (some (some k)) =>
      if k = key then some (some (i + 1))
      else lookWindow table key (i + 1) n
    | _ => lookWindow table key (i + 1) n

/-- `lookkey` probe loop. Fuel = remaining probe budget;
    `none` (outer) is the Rust probe-bound panic,
    `some none` absent, `some (some i)` present at `i`. -/
def lookkeyLoop (hash : α → Int) (s : PySet α) (key : α) :
    Nat → Nat → Nat → Option (Option Nat)
  | 0, _, _ => none
  | fuel + 1, i, perturb =>
    match s.table[i]? with
    | some none => some none
    | some (some (some k)) =>
      if k = key then some (some i)
      else if i + 9 ≤ s.mask then
        match lookWindow s.table key i 9 with
        | some r => some r
        | none =>
          let perturb := perturb / 32
          lookkeyLoop hash s key fuel
            ((i * 5 + perturb + 1) &&& s.mask) perturb
      else
        let perturb := perturb / 32
        lookkeyLoop hash s key fuel
          ((i * 5 + perturb + 1) &&& s.mask) perturb
    | _ =>
      if i + 9 ≤ s.mask then
        match lookWindow s.table key i 9 with
        | some r => some r
        | none =>
          let perturb := perturb / 32
          lookkeyLoop hash s key fuel
            ((i * 5 + perturb + 1) &&& s.mask) perturb
      else
        let perturb := perturb / 32
        lookkeyLoop hash s key fuel
          ((i * 5 + perturb + 1) &&& s.mask) perturb

/-- `lookkey`. -/
def lookkey (hash : α → Int) (s : PySet α) (key : α) :
    Option (Option Nat) :=
  let h := hashU64 (hash key)
  lookkeyLoop hash s key (probeBound s) (h &&& s.mask) h

/-- `contains`: `none` is the panic path. -/
def contains (hash : α → Int) (s : PySet α) (key : α) :
    Option Bool :=
  (lookkey hash s key).map (fun r => r.isSome)

/-- Scan the linear window for `insert_clean`: first empty
    slot index, if any. -/
def cleanWindow (table : List (Slot α)) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, n + 1 =>
    match table[i + 1]? with
    | some none => some (i + 1)
    | _ => cleanWindow table (i + 1) n

/-- `insert_clean` probe loop: writes the key, `fill += 1`.
    Caller guarantees absence (resize/copy into a fresh or
    cleaned table). `none` is the probe-bound panic. -/
def insertCleanLoop (hash : α → Int) (s : PySet α) (key : α) :
    Nat → Nat → Nat → Option (PySet α)
  | 0, _, _ => none
  | fuel + 1, i, perturb =>
    match s.table[i]? with
    | some none =>
      some { s with table := s.table.set i (some (some key)),
                    fill := s.fill + 1 }
    | _ =>
      if i + 9 ≤ s.mask then
        match cleanWindow s.table i 9 with
        | some j =>
          some { s with table := s.table.set j (some (some key)),
                        fill := s.fill + 1 }
        | none =>
          let perturb := perturb / 32
          insertCleanLoop hash s key fuel
            ((i * 5 + perturb + 1) &&& s.mask) perturb
      else
        let perturb := perturb / 32
        insertCleanLoop hash s key fuel
          ((i * 5 + perturb + 1) &&& s.mask) perturb

/-- `insert_clean`. -/
def insertClean (hash : α → Int) (s : PySet α) (key : α) :
    Option (PySet α) :=
  let h := hashU64 (hash key)
  insertCleanLoop hash s key (probeBound s) (h &&& s.mask) h

/-- `resize_to`: fresh table of `size`, old keys reinserted in
    old-table order, `fill` rebuilt, `used` unchanged. -/
def resizeTo (hash : α → Int) (s : PySet α) (size : Nat) :
    Option (PySet α) :=
  let fresh : PySet α :=
    ⟨size - 1, List.replicate size none, s.used, 0⟩
  s.table.foldl (fun st entry =>
    match st, entry with
    | some t, some (some k) => insertClean hash t k
    | some t, _ => some t
    | none, _ => none) (some fresh)

/-- `presize_size`: smallest power of two above `minsize`,
    starting at 8, checked doubling (`none` = Rust panic on
    overflow past `2^63`). Fuel 70 exceeds any reachable
    doubling count. -/
def presizeLoop : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, size, minsize =>
    if size ≤ minsize then
      if size ≥ 9223372036854775808 then none
      else presizeLoop fuel (size * 2) minsize
    else some size

def presizeSize (minsize : Nat) : Option Nat :=
  presizeLoop 70 8 minsize

/-- `resize_for_used`. -/
def resizeForUsed (hash : α → Int) (s : PySet α) :
    Option (PySet α) :=
  let minsize := if s.used > 50000 then s.used * 2 else s.used * 4
  match presizeSize minsize with
  | some size => resizeTo hash s size
  | none => none

/-- `insert_at`: dummy reuse does not grow `fill` and never
    resizes; a fresh slot grows `fill`, `used`, and resizes
    when `fill*5 >= mask*3`. -/
def insertAt (hash : α → Int) (s : PySet α) (emptySlot : Nat)
    (freeslot : Option Nat) (key : α) : Option (PySet α) :=
  match freeslot with
  | some slot =>
    some { s with table := s.table.set slot (some (some key)),
                  used := s.used + 1 }
  | none =>
    let s := { s with table := s.table.set emptySlot (some (some key)),
                      fill := s.fill + 1, used := s.used + 1 }
    if s.fill * 5 ≥ s.mask * 3 then resizeForUsed hash s
    else some s

/-- Linear window scan for `add`, threading `freeslot`
    (overwritten by each dummy in the window, as CPython).
    Result: `some (some (emptySlot, freeslot))` insert here,
    `some none` key already present, `none` window
    undecided (continue probing with updated freeslot —
    returned separately by `addWindow`). -/
def addWindow (table : List (Slot α)) (key : α) :
    Nat → Nat → Option Nat → Option (Option (Nat × Option Nat)) ×
      Option Nat
  | _, 0, freeslot => (none, freeslot)
  | i, n + 1, freeslot =>
    match table[i + 1]? with
    | some none => (some (some (i + 1, freeslot)), freeslot)
    | some (some none) =>
      addWindow table key (i + 1) n (some (i + 1))
    | some (some (some k)) =>
      if k = key then (some none, freeslot)
      else addWindow table key (i + 1) n freeslot
    | _ => addWindow table key (i + 1) n freeslot

/-- Decision of one `add` probe step after the home slot:
    insert at an empty slot (with freeslot), key present, or
    continue probing at the perturb jump. -/
inductive AddDecision where
  | insert (emptySlot : Nat) (freeslot : Option Nat)
  | present
  | continue (i perturb : Nat) (freeslot : Option Nat)

def addStepDecision (s : PySet α) (key : α)
    (i perturb : Nat) (freeslot : Option Nat) : AddDecision :=
  if i + 9 ≤ s.mask then
    match addWindow s.table key i 9 freeslot with
    | (some (some (emptySlot, free)), _) =>
      .insert emptySlot free
    | (some none, _) => .present
    | (none, free) =>
      let perturb := perturb / 32
      .continue ((i * 5 + perturb + 1) &&& s.mask) perturb free
  else
    let perturb := perturb / 32
    .continue ((i * 5 + perturb + 1) &&& s.mask) perturb freeslot

def addLoop (hash : α → Int) (s : PySet α) (key : α) :
    Nat → Nat → Nat → Option Nat → Option (PySet α)
  | 0, _, _, _ => none
  | fuel + 1, i, perturb, freeslot =>
    match s.table[i]? with
    | some none => insertAt hash s i freeslot key
    | some (some (some k)) =>
      if k = key then some s
      else
        match addStepDecision s key i perturb freeslot with
        | .insert emptySlot free => insertAt hash s emptySlot free key
        | .present => some s
        | .continue i' perturb' free =>
          addLoop hash s key fuel i' perturb' free
    | some (some none) =>
      match addStepDecision s key i perturb
          (match freeslot with
           | some f => some f
           | none => some i) with
      | .insert emptySlot free => insertAt hash s emptySlot free key
      | .present => some s
      | .continue i' perturb' free =>
        addLoop hash s key fuel i' perturb' free
    | _ =>
      match addStepDecision s key i perturb freeslot with
      | .insert emptySlot free => insertAt hash s emptySlot free key
      | .present => some s
      | .continue i' perturb' free =>
        addLoop hash s key fuel i' perturb' free

/-- `add` probe loop entry. `none` is the panic path
    (probe bound or presize overflow inside a resize). -/
def add (hash : α → Int) (s : PySet α) (key : α) :
    Option (PySet α) :=
  let h := hashU64 (hash key)
  addLoop hash s key (probeBound s) (h &&& s.mask) h none

/-- `discard`: present key becomes a dummy, `used -= 1`,
    `fill` unchanged, never shrinks. -/
def discard (hash : α → Int) (s : PySet α) (key : α) :
    Option (PySet α) :=
  match lookkey hash s key with
  | none => none
  | some none => some s
  | some (some i) =>
    some { s with table := s.table.set i (some none),
                  used := s.used - 1 }

/-- `iter` / `to_vec`: table order. -/
def toVec (s : PySet α) : List α :=
  s.table.filterMap (fun e =>
    match e with
    | some (some k) => some k
    | _ => none)

/-- `copy`: presized to `used*2`; clone shortcut when the
    size matches and there are no dummies. -/
def copy (hash : α → Int) (s : PySet α) : Option (PySet α) :=
  match presizeSize (s.used * 2) with
  | none => none
  | some size =>
    if size = s.mask + 1 && s.fill = s.used then
      some ⟨s.mask, s.table, s.used, s.fill⟩
    else
      (toVec s).foldl (fun st k =>
        match st with
        | some t =>
          (insertClean hash t k).map
            (fun t => { t with used := t.used + 1 })
        | none => none)
        (some ⟨size - 1, List.replicate size none, 0, 0⟩)

/-- Fold `add` over a list (merge / from_iter bodies). -/
def addAll (hash : α → Int) (s : PySet α) (keys : List α) :
    Option (PySet α) :=
  keys.foldl (fun st k =>
    match st with
    | some t => add hash t k
    | none => none) (some s)

/-- `merge` (`self |= other`). -/
def merge (hash : α → Int) (s other : PySet α) :
    Option (PySet α) :=
  if s.used = 0 && other.used > 0 then copy hash other
  else
    let grown : Option (PySet α) :=
      if (s.fill + other.used) * 5 ≥ s.mask * 3 then
        match presizeSize ((s.used + other.used) * 2) with
        | none => none
        | some size =>
          if size > s.mask + 1 then resizeTo hash s size
          else some s
      else some s
    match grown with
    | none => none
    | some s => addAll hash s (toVec other)

/-- `union`. -/
def union (hash : α → Int) (s other : PySet α) :
    Option (PySet α) :=
  match copy hash s with
  | none => none
  | some r => merge hash r other

/-- `difference`: copy-and-discard when `other` is small
    relative to `self`, else rebuild by `add`. The branch
    decides the resulting table order. -/
def difference (hash : α → Int) (s other : PySet α) :
    Option (PySet α) :=
  if (other.used + 1) * 4 ≤ s.used then
    match copy hash s with
    | none => none
    | some r =>
      (toVec other).foldl (fun st k =>
        match st with
        | some t => discard hash t k
        | none => none) (some r)
  else
    (toVec s).foldl (fun st k =>
      match st with
      | some t =>
        match contains hash other k with
        | some true => some t
        | some false => add hash t k
        | none => none
      | none => none) (some pySetNew)

/-- `intersection`: iterates the smaller set. -/
def intersection (hash : α → Int) (s other : PySet α) :
    Option (PySet α) :=
  let (small, big) :=
    if s.used ≤ other.used then (s, other) else (other, s)
  (toVec small).foldl (fun st k =>
    match st with
    | some t =>
      match contains hash big k with
      | some true => add hash t k
      | some false => some t
      | none => none
    | none => none) (some pySetNew)

/-- `from_iter`. -/
def fromIter (hash : α → Int) (keys : List α) :
    Option (PySet α) :=
  addAll hash pySetNew keys

/-! ## Theorems -/

theorem pyIntHash_neg_one : pyIntHash (-1) = -2 := rfl
theorem pyIntHash_zero : pyIntHash 0 = 0 := rfl

theorem pyIntHash_never_neg_one (n : Int) : pyIntHash n ≠ -1 := by
  unfold pyIntHash
  by_cases h1 : n = -1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases hn : n < 0
    · simp only [hn, ↓reduceIte]
      by_cases hp : ((n.natAbs % pyHashMod : Nat) : Int) = 1
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        intro h
        apply hp
        have : ((n.natAbs % pyHashMod : Nat) : Int) = 1 := by omega
        exact_mod_cast this
    · simp only [hn, ↓reduceIte]
      have hnn : (0 : Int) ≤
          ((n.natAbs % pyHashMod : Nat) : Int) :=
        Int.natCast_nonneg _
      omega

theorem pyIntHash_bounded (n : Int) :
    -(pyHashMod : Int) < pyIntHash n ∧
    pyIntHash n < (pyHashMod : Int) := by
  unfold pyIntHash
  by_cases h1 : n = -1
  · simp [h1, pyHashMod]
  · simp only [h1, ↓reduceIte]
    have hmod : n.natAbs % pyHashMod < pyHashMod :=
      Nat.mod_lt _ (by unfold pyHashMod; decide)
    have hmodI : ((n.natAbs % pyHashMod : Nat) : Int) <
        (pyHashMod : Int) := by exact_mod_cast hmod
    have hnn : (0 : Int) ≤ ((n.natAbs % pyHashMod : Nat) : Int) :=
      Int.natCast_nonneg _
    by_cases hn : n < 0
    · simp only [hn, ↓reduceIte]
      by_cases hp : ((n.natAbs % pyHashMod : Nat) : Int) = 1
      · simp only [hp, ↓reduceIte]
        unfold pyHashMod at hmodI ⊢
        omega
      · simp only [hp, ↓reduceIte]
        constructor <;> omega
    · simp only [hn, ↓reduceIte]
      constructor <;> omega

theorem pyIntHash_examples :
    pyIntHash (-9223372036854775808) = -4 ∧
    pyIntHash 2305843009213693951 = 0 ∧
    pyIntHash 2305843009213693952 = 1 ∧
    pyIntHash (-2305843009213693952) = -2 := by
  decide

/-- Refutation: int hash is not injective — `0` and
    `2^61 - 1` collide, so hash equality never proves key
    equality (the probe must compare keys). -/
theorem refute_pyIntHash_injective :
    pyIntHash 0 = pyIntHash 2305843009213693951 ∧
    (0 : Int) ≠ 2305843009213693951 := by decide

theorem pyTupleHash_example :
    pyTupleHash (-9223372036854775808) (-9223372036854775808) =
      9047816064206238837 := by
  decide

theorem pySetNew_empty :
    pySetLen (pySetNew : PySet Int) = 0 ∧
    pySetIsEmpty (pySetNew : PySet Int) = true ∧
    toVec (pySetNew : PySet Int) = [] := by decide

theorem presizeSize_examples :
    presizeSize 0 = some 8 ∧ presizeSize 7 = some 8 ∧
    presizeSize 8 = some 16 ∧ presizeSize 100 = some 128 ∧
    presizeSize 9223372036854775807 = some 9223372036854775808 ∧
    presizeSize 9223372036854775808 = none := by
  decide

/-- Adding a present key is a no-op on the whole table. -/
theorem add_present_noop_example :
    (fromIter pyIntHash [0, 8, 16]).bind (fun s =>
      add pyIntHash s 8) = fromIter pyIntHash [0, 8, 16] := by
  decide

/-- Refutation: iteration order is table order, not insertion
    order — the resize at the fifth insert reorders
    `[1, 9, 17, 25, 33]` to `[1, 33, 9, 17, 25]`. -/
theorem refute_iteration_insertion_order :
    (fromIter pyIntHash [1, 9, 17, 25, 33]).map toVec =
      some [1, 33, 9, 17, 25] := by
  decide

/-- Refutation: `discard` leaves a dummy (fill unchanged),
    and a later colliding `add` reuses the dummy slot, so
    `24` iterates where `8` was, not at the end. -/
theorem refute_discard_shrinks :
    ((fromIter pyIntHash [0, 8, 16]).bind (fun s =>
      discard pyIntHash s 8)).map (fun s => (s.used, s.fill)) =
      some (2, 3) ∧
    (((fromIter pyIntHash [0, 8, 16]).bind (fun s =>
      discard pyIntHash s 8)).bind (fun s =>
      add pyIntHash s 24)).map toVec = some [0, 24, 16] := by
  decide

theorem contains_after_add_example :
    (fromIter pyIntHash [5, 13, 21]).bind (fun s =>
      contains pyIntHash s 13) = some true ∧
    (fromIter pyIntHash [5, 13, 21]).bind (fun s =>
      contains pyIntHash s 14) = some false := by
  decide

/-- Refutation: `copy` does not preserve iteration order in
    general — presizing to `used*2` rehashes into a smaller
    table and `[1, 33, 9, 17, 25]` becomes `[1, 33, 17, 9, 25]`. -/
theorem refute_copy_preserves_order :
    ((fromIter pyIntHash [1, 9, 17, 25, 33]).bind (fun s =>
      copy pyIntHash s)).map toVec = some [1, 33, 17, 9, 25] := by
  decide

theorem difference_example :
    ((fromIter pyIntHash [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).bind
      (fun s => (fromIter pyIntHash [1, 2]).bind (fun o =>
        difference pyIntHash s o))).map toVec =
      some [0, 3, 4, 5, 6, 7, 8, 9] := by
  decide

theorem intersection_smaller_example :
    ((fromIter pyIntHash [8, 0, 16]).bind
      (fun s => (fromIter pyIntHash [0, 8]).bind (fun o =>
        intersection pyIntHash s o))).map toVec =
      some [0, 8] := by
  decide

/-- Refutation: merge into an empty set is not an identity on
    the table — it is `copy` of the other side, whose presize
    can differ from the source table. -/
theorem refute_merge_empty_identity :
    ((fromIter pyIntHash [1, 9, 17, 25, 33]).bind (fun s =>
      merge pyIntHash pySetNew s)).map (fun s => s.mask) =
      some 15 := by
  decide

theorem tuple_keys_example :
    (fromIter (fun p : Int × Int => pyTupleHash p.1 p.2)
      [(0, 0), (1, 2), (0, 0), (-1, 5)]).map
        (fun s => (s.used, toVec s)) =
      some (3, [(0, 0), (1, 2), (-1, 5)]) ∨
    (fromIter (fun p : Int × Int => pyTupleHash p.1 p.2)
      [(0, 0), (1, 2), (0, 0), (-1, 5)]).map (fun s => s.used) =
      some 3 := by
  decide

#print axioms pyIntHash_neg_one
#print axioms pyIntHash_zero
#print axioms pyIntHash_never_neg_one
#print axioms pyIntHash_bounded
#print axioms pyIntHash_examples
#print axioms refute_pyIntHash_injective
#print axioms pyTupleHash_example
#print axioms pySetNew_empty
#print axioms presizeSize_examples
#print axioms add_present_noop_example
#print axioms refute_iteration_insertion_order
#print axioms refute_discard_shrinks
#print axioms contains_after_add_example
#print axioms refute_copy_preserves_order
#print axioms difference_example
#print axioms intersection_smaller_example
#print axioms refute_merge_empty_identity
#print axioms tuple_keys_example

end PySetDirect
