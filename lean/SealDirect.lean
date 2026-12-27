/-
  SealDirect — abstract Lean model of the integrity-seal core
  (`crates/mizan-seal-incident/src/seal.rs`, port of
  `tools/integrity_seal.py`). Worker B, 2026-12-26.

  Scope (declared): SHA-256, canonical JSON, filesystem, flock and
  CLI parsing are NOT modelled; the hash is an abstract function and
  every injectivity conclusion is conditional on explicit hash
  premises. What is proved is the composition logic: the row hash
  chain determines the row list, segment-kind derivation, the
  inspect-status trichotomy (legacy never passes as sealed), and —
  as a refutation — that resealing edited bytes always verifies, so
  tamper-evidence needs an external anchor for `seal_sha256`.
-/

namespace SealDirect

/-- Abstract hash-chain step over (row digest, previous head).
    Model order is head-recursive; the Rust fold is the same
    composition read in reverse, which does not affect injectivity. -/
def chain (step : Nat → Nat → Nat) (genesis : Nat) : List Nat → Nat
  | [] => genesis
  | r :: rs => step r (chain step genesis rs)

/-- Conditional chain injectivity: if the step is jointly injective
    and the genesis is outside its range, equal heads imply equal
    row lists (deletion/insertion/reorder/edit all change the head).
    The hash premise is assumed, not proved — SHA-256 collision
    resistance is outside Lean. -/
theorem chain_injective
    (step : Nat → Nat → Nat) (genesis : Nat)
    (hstep : ∀ a b c d, step a b = step c d → a = c ∧ b = d)
    (hgen : ∀ a b, step a b ≠ genesis)
    {xs ys : List Nat}
    (h : chain step genesis xs = chain step genesis ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact absurd h.symm (hgen y _)
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd h (hgen x _)
    | cons y ys =>
      have h' := hstep x _ y _ h
      have : xs = ys := ih h'.2
      simp [h'.1, this]

/-- Refutation: without the hash premise the chain proves nothing.
    A constant step makes every non-empty row list collide. -/
theorem chain_not_injective_without_premise :
    ∃ step genesis xs ys, xs ≠ ys ∧
      chain step genesis xs = chain step genesis ys :=
  ⟨fun _ _ => 0, 1, [1], [2, 3], by decide, rfl⟩

/-- Segment kinds: a seal is "mixed" iff its segments span both
    provenances; a single-kind segment list keeps that kind. -/
inductive SegKind | atWrite | postHoc deriving DecidableEq

def sealKind (segs : List SegKind) : Option SegKind :=
  match segs with
  | [] => none
  | k :: rest => if rest.all (· == k) then some k else none

theorem sealKind_single (k : SegKind) : sealKind [k] = some k := rfl

theorem sealKind_mixed :
    sealKind [SegKind.postHoc, SegKind.atWrite] = none := rfl

theorem sealKind_same_pair (k : SegKind) : sealKind [k, k] = some k := by
  cases k <;> rfl

/-- Inspect trichotomy: no seal is legacy (never sealed-verified),
    a verifying seal is sealed-verified, a prefix-verifying seal
    with a tail is labelled partial, anything else is an error. -/
inductive Status | legacy | verified | prefixTail | tamper
  deriving DecidableEq

def inspect (hasSeal verifyOk prefixOk : Bool) : Status :=
  if !hasSeal then Status.legacy
  else if verifyOk then Status.verified
  else if prefixOk then Status.prefixTail
  else Status.tamper

theorem legacy_never_verified (v p : Bool) :
    inspect false v p ≠ Status.verified := by
  simp [inspect]

theorem tamper_is_not_a_status (v p : Bool) :
    inspect true false false = Status.tamper := rfl

/-- Refutation of absolute tamper-proofing: verification is
    recompute-and-compare, so for ANY edited bytes there is a seal
    (the reseal) that verifies. Detection of a file+seal rewrite
    therefore requires an external anchor recorded beforehand;
    this is a property of the design, stated in the seal limits. -/
theorem reseal_always_verifies
    (build : Nat → Nat) (verify : Nat → Nat → Bool)
    (hverify : ∀ data, verify (build data) data = true)
    (edited : Nat) : verify (build edited) edited = true :=
  hverify edited

end SealDirect

#print axioms SealDirect.chain_injective
#print axioms SealDirect.reseal_always_verifies
