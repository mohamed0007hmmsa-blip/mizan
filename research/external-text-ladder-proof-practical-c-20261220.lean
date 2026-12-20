/-
  Track C guessed next step (2026-12-20, isolated, not core):
  the single-character-token escape in separator/noise encoding,
  plus the valid-alternative distortion equivalence.

  Empirical finding (external-text experiment, same date): an answer
  whose whitespace tokens are all one character ("x = y", "a b c",
  "1 2 3", "I a") encodes to itself under noise-channel and
  mixed-language, because encoding only inserts noise BETWEEN
  characters of a token and such tokens have no gaps.  The plain
  answer then scores verdict 1 / "exact": that task measures no
  encoding at all.  Letter distortion does not have the escape
  (every part is distorted).

  Proven here, standalone Lean 4, no Mathlib, no sorry:
  1. encode sep [] = [] and encode sep [c] = [c]  (escape).
  2. length (encode sep xs) >= length xs, and for length xs >= 2
     with sep nonempty, length (encode sep xs) > length xs, hence
     encode sep xs != xs  (no escape once a gap exists).
  3. Insertion distortion: removing at the insertion position
     recovers the plain word, for ANY position, so every insertion
     position lies in one equivalence class over the same plain
     word (why a non-canonical valid distortion must score 1).
  4. Refutation: distinct insertion positions can collide
     (insert 'a' into ['a'] at 0 and at 1), so the class size is
     NOT always length+1; donor/position recovery from the
     distorted word alone is not unique in general.
  5. One-char mutant: replacing the head by a different character
     never yields the original list (exact-ideal discrimination).

  NOT proven: Rust<->Lean correspondence of the engine itself
  (the companion .rs file mirrors these definitions and is tested
  exhaustively on small inputs; that is evidence, not proof).
  Proposed engine guard (next step, not implemented here, core
  untouched): reject or reseed noise/mixed tasks whose plain
  answer has no token of length >= 2, loudly, like the existing
  noise-symbol collision rejection.
-/

namespace PracticalC

/-- Insert `sep` between consecutive characters of a token. -/
def encode (sep : List Char) : List Char -> List Char
  | [] => []
  | [c] => [c]
  | a :: b :: xs => a :: (sep ++ encode sep (b :: xs))

theorem encode_nil (sep : List Char) : encode sep [] = [] := rfl

theorem encode_singleton (sep : List Char) (c : Char) :
    encode sep [c] = [c] := rfl

/-- A whole answer of one-character tokens is a fixed point, token
    by token: the encoding test is vacuous on such answers. -/
theorem encode_all_singletons (sep : List Char) (cs : List Char) :
    (cs.map fun c => encode sep [c]) = cs.map (fun c => [c]) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [encode_singleton]

theorem length_encode_ge (sep : List Char) (xs : List Char) :
    xs.length <= (encode sep xs).length := by
  induction xs with
  | nil => simp [encode]
  | cons a xs ih =>
    cases xs with
    | nil => simp [encode]
    | cons b ys =>
      have h : encode sep (a :: b :: ys)
          = a :: (sep ++ encode sep (b :: ys)) := rfl
      rw [h]
      simp only [List.length_cons, List.length_append]
      have ih' : (b :: ys).length <= (encode sep (b :: ys)).length := ih
      simp only [List.length_cons] at ih'
      omega

theorem encode_ne_of_length_ge_two {sep xs : List Char}
    (hsep : sep ≠ []) (hxs : 2 <= xs.length) :
    encode sep xs ≠ xs := by
  intro h
  have hlen : (encode sep xs).length = xs.length := by rw [h]
  cases xs with
  | nil => simp at hxs
  | cons a xs =>
    cases xs with
    | nil => simp at hxs
    | cons b ys =>
      have henc : encode sep (a :: b :: ys)
          = a :: (sep ++ encode sep (b :: ys)) := rfl
      rw [henc] at hlen
      simp only [List.length_cons, List.length_append] at hlen
      have hge := length_encode_ge sep (b :: ys)
      simp only [List.length_cons] at hge
      have hsep' : 1 <= sep.length := by
        cases sep with
        | nil => exact absurd rfl hsep
        | cons _ _ => simp
      omega

/-- Insert `c` at position `n` (clamped at the end). -/
def insertAt : Nat -> Char -> List Char -> List Char
  | 0, c, xs => c :: xs
  | _ + 1, c, [] => [c]
  | n + 1, c, x :: xs => x :: insertAt n c xs

/-- Remove the character at position `n`. -/
def removeAt : Nat -> List Char -> List Char
  | 0, _ :: xs => xs
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: removeAt n xs
  | _, [] => []

theorem removeAt_insertAt (n : Nat) (c : Char) (xs : List Char)
    (h : n <= xs.length) :
    removeAt n (insertAt n c xs) = xs := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [insertAt, removeAt]
      rw [ih xs (by simpa using h)]

/-- Every insertion position decodes to the same plain word: the
    valid-distortion equivalence class is exactly this fiber. -/
theorem insertion_positions_same_plain (i j : Nat) (c : Char)
    (xs : List Char) (hi : i <= xs.length) (hj : j <= xs.length) :
    removeAt i (insertAt i c xs) = removeAt j (insertAt j c xs) := by
  rw [removeAt_insertAt i c xs hi, removeAt_insertAt j c xs hj]

/-- Refutation: distinct positions, same distorted word. -/
theorem insertion_collision :
    insertAt 0 'a' ['a'] = insertAt 1 'a' ['a'] := rfl

/-- One-character head mutant is never the original. -/
theorem head_mutant_ne {c d : Char} {xs : List Char} (h : c ≠ d) :
    (d :: xs) ≠ (c :: xs) := by
  intro heq
  exact h (by injection heq with h1 _; exact h1.symm)

end PracticalC
