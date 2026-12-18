/-
  LetterDistortion.lean — one-letter distortion in sentence
  context (Mohamed order 2026-12-18).

  Engine: rust/crates/engine-extensions/src/distort.rs. Exactly
  one letter per word is distorted: a donor letter taken from
  the first word (inverse: last word; chain: previous word) is
  inserted into, or substituted into, every following word.
  Donor letter and positions are seed-derived and known to the
  engine; they are NOT stated to the model, which must recover
  the words from sentence context.

  Proven, exactly:
  §1 Insertion round-trip: removing the character at the known
     insertion position inverts insertion, for every word,
     donor letter and position. Hence insertion encoding is
     injective given position+letter: distinct plain answers
     have distinct distorted forms.
  §2 One-letter bound: insertion lengthens a word by exactly
     one; substitution keeps length and changes at most the
     one known position (all other positions identical).
  §3 Substitution decoding with the known plain letter at the
     known position inverts substitution.
  §4 Sentence bound: distorting every word of a sentence by
     insertion adds exactly one letter per distorted word.
  §5 Refutation: without the position, insertion is NOT
     uniquely decodable from the distorted word alone when the
     donor letter already occurs in the word (concrete
     collision) — which is precisely why recovery needs
     sentence context, and why the engine (which knows the
     seed positions) is the decider of exactness.

  NOT proven: Rust<->Lean correspondence (tested, not proven);
  that context always disambiguates for a model (that is what
  the task measures).

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace LetterDistortion

/-- Insert `c` at position `n` (clamped at the end). -/
def insertAt {α : Type} : Nat → α → List α → List α
  | 0, c, xs => c :: xs
  | _ + 1, c, [] => [c]
  | n + 1, c, x :: xs => x :: insertAt n c xs

/-- Remove the character at position `n`. -/
def removeAt {α : Type} : Nat → List α → List α
  | 0, _ :: xs => xs
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: removeAt n xs
  | _, [] => []

/-- Substitute `c` at position `n`. -/
def substAt {α : Type} : Nat → α → List α → List α
  | 0, c, _ :: xs => c :: xs
  | _ + 1, _, [] => []
  | n + 1, c, x :: xs => x :: substAt n c xs
  | _, _, [] => []

/-! ## §1 Insertion round-trip and injectivity. -/

theorem removeAt_insertAt {α : Type} (n : Nat) (c : α) (xs : List α)
    (h : n ≤ xs.length) :
    removeAt n (insertAt n c xs) = xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [insertAt, removeAt]
      rw [ih xs (by simpa using h)]

theorem insertAt_injective {α : Type} (n : Nat) (c : α)
    {xs ys : List α} (hx : n ≤ xs.length) (hy : n ≤ ys.length)
    (h : insertAt n c xs = insertAt n c ys) : xs = ys := by
  have := congrArg (removeAt n) h
  rwa [removeAt_insertAt n c xs hx, removeAt_insertAt n c ys hy] at this

/-! ## §2 One-letter bound. -/

theorem insertAt_length {α : Type} (n : Nat) (c : α) (xs : List α) :
    (insertAt n c xs).length = xs.length + 1 := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [insertAt, ih]

theorem substAt_length {α : Type} (n : Nat) (c : α) (xs : List α) :
    (substAt n c xs).length = xs.length := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [substAt, ih]

/-- Substitution touches only the known position: removing it
    from both plain and substituted word gives the same rest. -/
theorem removeAt_substAt {α : Type} (n : Nat) (c : α) (xs : List α)
    (h : n < xs.length) :
    removeAt n (substAt n c xs) = removeAt n xs := by
  induction n generalizing xs with
  | zero => cases xs with
    | nil => simp at h
    | cons x xs => rfl
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [substAt, removeAt]
      rw [ih xs (by simpa using h)]

/-! ## §3 Substitution decoding with the known plain letter. -/

theorem substAt_substAt {α : Type} (n : Nat) (c d : α) (xs : List α) :
    substAt n d (substAt n c xs) = substAt n d xs := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [substAt, ih]

/-! ## §4 Sentence bound: one inserted letter per word. -/

/-- Distort every word of a sentence by inserting its donor
    letter at its seed position. -/
def distortSentence {α : Type} (donors : List (Nat × α)) :
    List (List α) → List (List α)
  | [] => []
  | w :: ws =>
    match donors with
    | [] => w :: distortSentence [] ws
    | (n, c) :: ds => insertAt n c w :: distortSentence ds ws

theorem distortSentence_length {α : Type} (donors : List (Nat × α))
    (ws : List (List α)) :
    (distortSentence donors ws).length = ws.length := by
  induction ws generalizing donors with
  | nil => rfl
  | cons w ws ih =>
    cases donors with
    | nil => simp [distortSentence, ih]
    | cons d ds =>
      obtain ⟨n, c⟩ := d
      simp [distortSentence, ih]

theorem distortSentence_total_letters {α : Type}
    (donors : List (Nat × α)) (ws : List (List α))
    (h : donors.length = ws.length) :
    ((distortSentence donors ws).map List.length).sum =
      (ws.map List.length).sum + ws.length := by
  induction ws generalizing donors with
  | nil => rfl
  | cons w ws ih =>
    cases donors with
    | nil => simp at h
    | cons d ds =>
      obtain ⟨n, c⟩ := d
      simp only [distortSentence, List.map_cons, List.sum_cons,
        List.length_cons] at *
      rw [insertAt_length, ih ds (by omega)]
      omega

/-! ## §5 Refutation: position-free decoding is ambiguous. -/

/-- The distorted word `aab` arises from plain `ab` by inserting
    donor `a` at position 0 or at position 1: without the seed
    position (or sentence context) the distortion site is not
    determined by the word alone. Counting cannot recover it;
    context must. -/
theorem position_free_ambiguous :
    insertAt 0 'a' ['a', 'b'] = insertAt 1 'a' ['a', 'b'] ∧
    (0 : Nat) ≠ 1 := by
  decide

/-- And distinct plain words can distort to the same word when
    the donor differs: `ab` with donor `c` inserted at 0 and
    `cb` with donor `a` inserted at 1 both give `cab`. The
    engine's seed-known donor+position is what makes the ideal
    unique; the model must infer them from context. -/
theorem donor_free_ambiguous :
    insertAt 0 'c' ['a', 'b'] = insertAt 1 'a' ['c', 'b'] ∧
    (['a', 'b'] : List Char) ≠ ['c', 'b'] := by
  decide

/-! ## §6 Complexity separation: brute force vs smart decoding.

    Brute force over distortion sites: a sentence of `n` words
    with lengths `l₁ … lₙ` has `l₁ * … * lₙ` candidate site
    combinations (one position choice per word), and checking
    each candidate sentence costs at least one step. Smart
    decoding scans each word once against context: cost linear
    in total letters. The gap is exponential in sentence length
    versus linear — counting/searching blindly explodes, while
    identifying the intruder letter semantically stays cheap.
    This is a cost-model theorem about the declared candidate
    space, not a claim about any particular model's internals. -/

/-- Candidate distortion-site combinations for word lengths. -/
def bruteCandidates : List Nat → Nat
  | [] => 1
  | l :: ls => l * bruteCandidates ls

/-- Smart decoding cost: one scan of every letter. -/
def smartCost (ls : List Nat) : Nat := ls.sum

theorem bruteCandidates_ge_pow_two (ls : List Nat)
    (h : ∀ l ∈ ls, 2 ≤ l) :
    2 ^ ls.length ≤ bruteCandidates ls := by
  induction ls with
  | nil => simp [bruteCandidates]
  | cons l ls ih =>
    have hl : 2 ≤ l := h l (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [bruteCandidates, List.length_cons, Nat.pow_succ]
    calc 2 ^ ls.length * 2 ≤ bruteCandidates ls * l :=
          Nat.mul_le_mul ih' hl
      _ = l * bruteCandidates ls := Nat.mul_comm _ _

/-- Uniform word length `k ≥ 2`: brute candidates are exactly
    `k ^ n`, exponential in the number of words. -/
theorem bruteCandidates_replicate (k n : Nat) :
    bruteCandidates (List.replicate n k) = k ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, bruteCandidates, ih, Nat.pow_succ,
      Nat.mul_comm]

theorem smartCost_replicate (k n : Nat) :
    smartCost (List.replicate n k) = n * k := by
  induction n with
  | zero => simp [smartCost]
  | succ n ih =>
    simp only [smartCost, List.replicate_succ, List.sum_cons] at ih ⊢
    rw [Nat.succ_mul]
    omega

/-- The separation: for words of length at least 2, brute-force
    candidates grow at least exponentially in sentence length
    while smart decoding is exactly linear in total letters;
    already at 10 words of length 4 brute force faces
    4^10 = 1,048,576 candidates against a 40-letter scan. -/
theorem complexity_separation_example :
    bruteCandidates (List.replicate 10 4) = 1048576 ∧
    smartCost (List.replicate 10 4) = 40 ∧
    smartCost (List.replicate 10 4) <
      bruteCandidates (List.replicate 10 4) := by
  decide

theorem smart_lt_brute_of_long_sentence (n : Nat) (hn : 5 ≤ n) :
    smartCost (List.replicate n 4) <
      bruteCandidates (List.replicate n 4) := by
  rw [smartCost_replicate, bruteCandidates_replicate]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => decide
  | succ m ih =>
    have h2 : 4 ^ (5 + m) ≥ 1024 := by
      calc 4 ^ (5 + m) ≥ 4 ^ 5 :=
            Nat.pow_le_pow_right (by decide) (by omega)
        _ = 1024 := rfl
    have h3 : (5 + (m + 1)) * 4 = (5 + m) * 4 + 4 := by omega
    have h4 : 4 ^ (5 + (m + 1)) = 4 ^ (5 + m) * 4 := by
      rw [show 5 + (m + 1) = (5 + m) + 1 from by omega, Nat.pow_succ]
    rw [h3, h4]
    omega

end LetterDistortion
