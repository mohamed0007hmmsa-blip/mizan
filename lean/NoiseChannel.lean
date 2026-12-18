/-
  NoiseChannel.lean — noisy-channel tasks + extension-contract
  invariant preservation (Mohamed order 2026-12-18).

  Engine: rust/crates/engine-extensions (noise.rs: fixed /
  alternating / runs / mirrored / permutation styles, density
  1..=4, languages en/ar/de; extension.rs: registry contract).

  Proven, exactly:
  §1 Encoding is uniquely decodable. `encode noise gap xs`
     interleaves the seed-derived noise run `noise gap` between
     consecutive content characters. Positional decoding (take a
     content character, skip the known run length, repeat)
     satisfies decode(encode(x)) = x for EVERY noise-run
     function and every finite text, at any size. Hence encoding
     is injective: distinct plain answers have distinct encoded
     forms, so the engine's encoded ideal is the only answer
     that can be exact.
  §2 Permutation style: mapping content through a bijection
     before interleaving still round-trips (decode, then apply
     the inverse map).
  §3 Verdict uniqueness: verdict 1 iff the answer is exactly
     the encoded ideal; combined with §1, a verdict-1 answer
     determines the plain answer uniquely.
  §4 Extension invariant preservation: an extension satisfying
     the contract (ideal passes, every non-ideal fails) keeps
     the verdict invariant, and strict-distinct acceptance over
     ANY candidate stream — including streams produced by a new
     extension, alone or mixed with existing families — emits a
     pairwise-distinct battery. Adding an extension therefore
     cannot break seed distinctness or verdict exactness.
  §5 Refutations (honest boundaries): naive strip-the-noise
     decoding is NOT injective when content may contain the
     noise symbol (concrete collision below) — positional
     decoding and the engine's disjointness check are what make
     it safe. Zero-density noise is the identity: no
     obfuscation at all, which is why the engine validates
     density ∈ 1..=4.

  NOT proven: Rust<->Lean correspondence (tested, not proven);
  that a model *can* decode under pressure (that is what the
  task measures); linguistic difficulty calibration (empirical).

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace NoiseChannel

/-! ## §1 Positional encoding/decoding round-trip. -/

/-- Interleave noise runs between consecutive content
characters. `noise gap` is the run inserted at gap `gap`
(0-based); every engine style is an instance: fixed and
alternating use constant run length, runs/mirrored use
gap-dependent lengths, permutation pre-maps the content (§2). -/
def encode {α : Type} (noise : Nat → List α) : Nat → List α → List α
  | _, [] => []
  | _, [x] => [x]
  | gap, x :: y :: ys => x :: (noise gap ++ encode noise (gap + 1) (y :: ys))

/-- Positional decoding with fuel: take a content character,
skip the known run length for this gap, repeat. The run
*contents* are never inspected, only their lengths — that is
why decoding is exact even before disjointness checks. -/
def decode {α : Type} (run : Nat → Nat) : Nat → Nat → List α → List α
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, gap, x :: rest =>
      x :: decode run fuel (gap + 1) (rest.drop (run gap))

/-- Round-trip: positional decoding inverts encoding for every
noise-run function, every starting gap and every finite text,
provided the stated run lengths match the emitted runs. -/
theorem decode_encode {α : Type} (noise : Nat → List α)
    (run : Nat → Nat) (hrun : ∀ i, (noise i).length = run i) :
    ∀ (fuel gap : Nat) (xs : List α),
      (encode noise gap xs).length ≤ fuel →
      decode run fuel gap (encode noise gap xs) = xs := by
  intro fuel
  induction fuel with
  | zero =>
      intro gap xs hlen
      cases xs with
      | nil => rfl
      | cons x xs =>
          cases xs with
          | nil => simp [encode] at hlen
          | cons y ys => simp [encode] at hlen
  | succ fuel ih =>
      intro gap xs hlen
      cases xs with
      | nil => rfl
      | cons x xs =>
          cases xs with
          | nil => cases fuel <;> simp [encode, decode]
          | cons y ys =>
              have hdrop :
                  (noise gap ++ encode noise (gap + 1) (y :: ys)).drop
                      (run gap)
                    = encode noise (gap + 1) (y :: ys) := by
                rw [← hrun gap]
                exact List.drop_left
              have hlen' :
                  (encode noise (gap + 1) (y :: ys)).length ≤ fuel := by
                simp only [encode, List.length_cons, List.length_append,
                  hrun gap] at hlen
                omega
              show x :: decode run fuel (gap + 1)
                  ((noise gap ++ encode noise (gap + 1) (y :: ys)).drop
                    (run gap)) = x :: y :: ys
              rw [hdrop, ih (gap + 1) (y :: ys) hlen']

/-- Encoding is injective at any fixed starting gap: distinct
plain texts never share an encoded form. This is the
uniqueness obligation of the noise-channel extension. -/
theorem encode_injective {α : Type} (noise : Nat → List α)
    (gap : Nat) :
    Function.Injective (encode noise gap) := by
  intro xs ys h
  have hrun : ∀ i, (noise i).length = (noise i).length := fun _ => rfl
  have hx := decode_encode noise (fun i => (noise i).length) hrun
    (encode noise gap xs).length gap xs (Nat.le_refl _)
  have hy := decode_encode noise (fun i => (noise i).length) hrun
    (encode noise gap xs).length gap ys (by simp [h])
  rw [← h] at hy
  exact hx.symm.trans hy

/-! ## §2 Permutation style round-trip. -/

/-- Permutation style: map content through `f`, then interleave.
Decoding positionally and applying a left inverse `g` of `f`
recovers the plain text exactly. -/
theorem decode_encode_permutation {α : Type} (noise : Nat → List α)
    (run : Nat → Nat) (hrun : ∀ i, (noise i).length = run i)
    (f g : α → α) (hgf : Function.LeftInverse g f)
    (fuel gap : Nat) (xs : List α)
    (hlen : (encode noise gap (xs.map f)).length ≤ fuel) :
    (decode run fuel gap (encode noise gap (xs.map f))).map g = xs := by
  rw [decode_encode noise run hrun fuel gap (xs.map f) hlen,
    List.map_map]
  have : g ∘ f = id := funext hgf
  rw [this, List.map_id]

/-! ## §3 Verdict uniqueness. -/

/-- The fixed-core verdict: 1 exactly for the ideal. -/
def verdict {α : Type} [DecidableEq α] (ideal answer : α) : Nat :=
  if answer = ideal then 1 else 0

theorem verdict_eq_one_iff {α : Type} [DecidableEq α]
    (ideal answer : α) :
    verdict ideal answer = 1 ↔ answer = ideal := by
  unfold verdict
  by_cases h : answer = ideal <;> simp [h]

/-- A verdict-1 answer to a noise-channel task determines the
plain answer uniquely: it must be the encoded ideal, and
encoding is injective (§1). -/
theorem verdict_one_determines_plain {α : Type} [DecidableEq (List α)]
    (noise : Nat → List α) (gap : Nat) (plain answer : List α)
    (h : verdict (encode noise gap plain) answer = 1) :
    answer = encode noise gap plain :=
  (verdict_eq_one_iff _ _).mp h

theorem encoded_ideal_unique {α : Type} (noise : Nat → List α)
    (gap : Nat) (plain other : List α)
    (h : encode noise gap other = encode noise gap plain) :
    other = plain :=
  encode_injective noise gap h

/-! ## §4 Extension invariant preservation. -/

/-- The extension contract, abstractly: an extension generates
a task key and an ideal per seed, scores answers, and must
satisfy ideal-passes / non-ideal-fails. Registry validation in
Rust probes exactly these fields before battery admission. -/
structure ExtensionContract (κ α : Type) [DecidableEq α] where
  /-- Task identity key (prompt+ideal) per seed. -/
  taskKey : Nat → κ
  /-- The proven ideal answer per seed. -/
  ideal : Nat → α
  /-- Scoring: verdict for an answer to a seed's task. -/
  score : Nat → α → Nat
  /-- The ideal passes, exactly. -/
  ideal_passes : ∀ seed, score seed (ideal seed) = 1
  /-- Every non-ideal answer fails. -/
  non_ideal_fails : ∀ seed answer, answer ≠ ideal seed →
    score seed answer ≠ 1

/-- Verdict invariant is preserved by any contract extension:
score 1 iff the answer is the seed's ideal. -/
theorem contract_verdict_iff {κ α : Type} [DecidableEq α]
    (ext : ExtensionContract κ α) (seed : Nat) (answer : α) :
    ext.score seed answer = 1 ↔ answer = ext.ideal seed := by
  constructor
  · intro h
    by_cases hne : answer = ext.ideal seed
    · exact hne
    · exact absurd h (ext.non_ideal_fails seed answer hne)
  · intro h
    rw [h]
    exact ext.ideal_passes seed

/-- Strict-distinct acceptance over a candidate key stream
(same builder as SeedDistinctness §1): accept a key only when
not already accepted; duplicates are skipped — in the engine
the seed advances deterministically instead. -/
def strictBuild {κ : Type} [DecidableEq κ] :
    List κ → List κ → List κ
  | seen, [] => seen
  | seen, x :: xs =>
      if x ∈ seen then strictBuild seen xs
      else strictBuild (x :: seen) xs

theorem strictBuild_nodup {κ : Type} [DecidableEq κ]
    (seen : List κ) (hseen : seen.Nodup) (candidates : List κ) :
    (strictBuild seen candidates).Nodup := by
  induction candidates generalizing seen with
  | nil => exact hseen
  | cons x xs ih =>
      unfold strictBuild
      by_cases hx : x ∈ seen
      · simp only [hx, ite_true]; exact ih seen hseen
      · simp only [hx, ite_false]
        exact ih (x :: seen) (List.nodup_cons.mpr ⟨hx, hseen⟩)

/-- Distinctness is preserved when a new extension joins: a
strict-distinct battery over the extension's own candidate
stream is pairwise distinct, whatever the extension generates. -/
theorem extension_battery_nodup {κ α : Type} [DecidableEq κ]
    [DecidableEq α] (ext : ExtensionContract κ α)
    (seeds : List Nat) :
    (strictBuild [] (seeds.map ext.taskKey)).Nodup :=
  strictBuild_nodup [] (List.nodup_nil) _

/-- Distinctness is preserved under mixing: strict acceptance
over existing-family candidates followed by new-extension
candidates (or any interleaving, which is again a stream) is
pairwise distinct. Adding an extension cannot create a
collision in an emitted battery. -/
theorem mixed_battery_nodup {κ : Type} [DecidableEq κ]
    (existing extension : List κ) :
    (strictBuild [] (existing ++ extension)).Nodup :=
  strictBuild_nodup [] (List.nodup_nil) _

/-! ## §5 Refutations: honest boundaries. -/

/-- Naive strip-the-noise decoding is not injective when the
content itself may contain the noise symbol: plain "ab" and
plain "a#b" both strip to "ab" under '#' noise. Positional
decoding (§1) plus the engine's content/noise disjointness
check are what make the channel safe; stripping alone is not. -/
theorem strip_decode_not_injective :
    ¬ Function.Injective
      (fun xs : List Char => xs.filter (fun c => c != '#')) := by
  intro h
  have hcollision := h (a₁ := ['a', 'b']) (a₂ := ['a', '#', 'b']) (by decide)
  simp at hcollision

/-- Zero-density noise is the identity encoding: no obfuscation
whatsoever. Hence density must be at least 1, as the engine
validates (density ∈ 1..=4). -/
theorem encode_zero_density {α : Type} (gap : Nat) :
    ∀ xs : List α, encode (fun _ => []) gap xs = xs := by
  intro xs
  induction xs generalizing gap with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          show x :: ([] ++ encode (fun _ => []) (gap + 1) (y :: ys))
              = x :: y :: ys
          rw [List.nil_append, ih]

end NoiseChannel

#print axioms NoiseChannel.decode_encode
#print axioms NoiseChannel.encode_injective
#print axioms NoiseChannel.decode_encode_permutation
#print axioms NoiseChannel.contract_verdict_iff
#print axioms NoiseChannel.extension_battery_nodup
#print axioms NoiseChannel.mixed_battery_nodup
#print axioms NoiseChannel.strip_decode_not_injective
