/-
  MixedLanguage.lean — mixed-language noisy tasks: wordwise
  Arabic/English/German rendering, separator-glyph interleaving
  of each word's letters, a procedurally enumerated dataset with
  strict-distinct battery rejection, and verdict uniqueness
  (Mohamed order 2026-12-18).

  Engine context: each question word is rendered in one of
  Arabic/English/German chosen per word by seed; each word's
  letters are interleaved with separator glyph patterns (like
  `_+_`, `-=-`); the answer must be encoded in the specified
  separator pattern. The built-in dataset has ~1000
  procedurally enumerated distinct Q/A entries; batteries are
  accepted strict-distinct.

  Proven, exactly:
  §1 Separator interleaving is uniquely decodable. For ANY
     separator-run function `sep` (gap ↦ run inserted at that
     gap; `_+_`, `-=-`, alternating, seed-derived, ...),
     positional decoding (take a letter, skip the known run
     length, repeat) inverts interleaving for every word and
     every list of words, at any size. Hence interleaving is
     injective: distinct plain words/word-lists never share an
     encoded form.
  §2 Wordwise language rendering. Given each word's three
     language forms and the per-word language choice, the
     rendering is determined (same forms + same choices ⇒ same
     rendering). Rendering is injective CONDITIONALLY, under
     exactly two premises: (a) within each language, distinct
     words have distinct forms; (b) the three languages' form
     sets are pairwise disjoint. Under (a)+(b), distinct
     (word, language-choice) sequences render distinctly, also
     after separator interleaving. Both premises are necessary:
     §5 refutes each one alone and the unconditional claim
     (same surface form in two languages, e.g. 'planet').
  §3 Dataset distinctness. Enumerating indices `< N` through an
     index↦entry map injective on those indices yields exactly
     `N` pairwise-distinct entries (count = N; instantiated at
     N = 1000). Strict-distinct acceptance over any candidate
     stream emits a pairwise-distinct battery. Pigeonhole /
     loud exhaustion boundary: no pairwise-distinct battery
     drawn from the dataset can exceed `N` entries — requesting
     more distinct entries than the dataset holds is impossible,
     however long the candidate stream runs; and `N` itself is
     attainable, so the boundary is exact.
  §4 Verdict uniqueness under contract. Given the plain answer
     known and the (injective, §1) separator encoding, the
     encoded ideal is the unique verdict-1 answer; any
     verdict-1 answer decodes positionally back to the plain
     answer, and no other plain answer's encoding scores 1.
     Same for any scoring function satisfying the contract
     (ideal passes, every non-ideal fails).
  §5 Refutations (honest boundaries): unconditional rendering
     injectivity is false ('planet' in two languages); each of
     premises (a), (b) alone is insufficient; flattening words
     without a boundary marker collides; empty separators are
     the identity (no obfuscation); stripping separator glyphs
     is not injective when content may contain them; decoding
     with the wrong run length need not recover the word;
     positional decodability does NOT imply acceptance — an
     answer in the wrong separator pattern decodes to the plain
     word yet scores verdict 0; without injective encoding,
     verdict 1 does not identify the plain answer; without an
     injective index map, enumeration need not be distinct.

  NOT proven: Rust<->Lean correspondence (tested, not proven);
  that the concrete ~1000-entry dataset's index map is in fact
  injective and its language forms in fact satisfy (a)+(b)
  (engine-side checks/tests, not Lean); that a model *can*
  decode mixed languages under separator noise (that is what
  the task measures); linguistic difficulty calibration
  (empirical).

  Standalone Lean 4.36.0, no Mathlib, no sorry, no native_decide.
-/

namespace MixedLanguage

/-- The three rendering languages. The choice is per word,
derived from the seed in the engine; here it is abstract. -/
inductive Lang where
  | ar : Lang
  | en : Lang
  | de : Lang
  deriving DecidableEq, Repr

/-! ## §1 Separator interleaving: round-trip and injectivity. -/

/-- Interleave separator runs between consecutive letters of a
word. `sep gap` is the separator run inserted at gap `gap`
(0-based): constant patterns (`_+_`, `-=-`), alternating
patterns and seed-derived runs are all instances. -/
def interleave {α : Type} (sep : Nat → List α) : Nat → List α → List α
  | _, [] => []
  | _, [x] => [x]
  | gap, x :: y :: ys => x :: (sep gap ++ interleave sep (gap + 1) (y :: ys))

/-- Positional decoding with fuel: take a letter, skip the known
separator-run length for this gap, repeat. The run *contents*
are never inspected, only their lengths — that is why decoding
is exact for every separator function (and why §5's
wrong-pattern answer still decodes yet is rejected). -/
def decodePos {α : Type} (run : Nat → Nat) : Nat → Nat → List α → List α
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, gap, x :: rest =>
      x :: decodePos run fuel (gap + 1) (rest.drop (run gap))

/-- Round-trip: positional decoding inverts interleaving for
every separator-run function, every starting gap and every
finite word, provided the stated run lengths match the emitted
runs. -/
theorem decodePos_interleave {α : Type} (sep : Nat → List α)
    (run : Nat → Nat) (hrun : ∀ i, (sep i).length = run i) :
    ∀ (fuel gap : Nat) (xs : List α),
      (interleave sep gap xs).length ≤ fuel →
      decodePos run fuel gap (interleave sep gap xs) = xs := by
  intro fuel
  induction fuel with
  | zero =>
      intro gap xs hlen
      cases xs with
      | nil => rfl
      | cons x xs =>
          cases xs with
          | nil => simp [interleave] at hlen
          | cons y ys => simp [interleave] at hlen
  | succ fuel ih =>
      intro gap xs hlen
      cases xs with
      | nil => rfl
      | cons x xs =>
          cases xs with
          | nil => cases fuel <;> simp [interleave, decodePos]
          | cons y ys =>
              have hdrop :
                  (sep gap ++ interleave sep (gap + 1) (y :: ys)).drop
                      (run gap)
                    = interleave sep (gap + 1) (y :: ys) := by
                rw [← hrun gap]
                exact List.drop_left
              have hlen' :
                  (interleave sep (gap + 1) (y :: ys)).length ≤ fuel := by
                simp only [interleave, List.length_cons, List.length_append,
                  hrun gap] at hlen
                omega
              show x :: decodePos run fuel (gap + 1)
                  ((sep gap ++ interleave sep (gap + 1) (y :: ys)).drop
                    (run gap)) = x :: y :: ys
              rw [hdrop, ih (gap + 1) (y :: ys) hlen']

/-- Decode one encoded word, using the specified separator
pattern's run lengths. -/
def decodeWord {α : Type} (sep : Nat → List α) (gap : Nat)
    (encoded : List α) : List α :=
  decodePos (fun i => (sep i).length) encoded.length gap encoded

/-- Word round-trip: decoding an interleaved word with the
specified separator pattern recovers the word exactly, for any
separator function. -/
theorem decodeWord_interleave {α : Type} (sep : Nat → List α)
    (gap : Nat) (xs : List α) :
    decodeWord sep gap (interleave sep gap xs) = xs :=
  decodePos_interleave sep (fun i => (sep i).length) (fun _ => rfl)
    (interleave sep gap xs).length gap xs (Nat.le_refl _)

/-- Interleaving is injective at any fixed starting gap:
distinct plain words never share an encoded form, whatever the
separator pattern. -/
theorem interleave_injective {α : Type} (sep : Nat → List α)
    (gap : Nat) :
    Function.Injective (interleave sep gap) := by
  intro xs ys h
  have hx := decodeWord_interleave sep gap xs
  have hy := decodeWord_interleave sep gap ys
  rw [← h] at hy
  exact hx.symm.trans hy

/-- Encode a list of words: each word's letters interleaved,
the separator gap advancing per word. Words stay a list — no
flattening without a boundary marker (§5 shows why). -/
def encodeWords {α : Type} (sep : Nat → List α) :
    Nat → List (List α) → List (List α)
  | _, [] => []
  | gap, w :: ws => interleave sep gap w :: encodeWords sep (gap + 1) ws

/-- Positionally decode a list of encoded words. -/
def decodeWords {α : Type} (sep : Nat → List α) :
    Nat → List (List α) → List (List α)
  | _, [] => []
  | gap, w :: ws => decodeWord sep gap w :: decodeWords sep (gap + 1) ws

/-- Word-list round-trip for any separator function. -/
theorem decodeWords_encodeWords {α : Type} (sep : Nat → List α) :
    ∀ (gap : Nat) (ws : List (List α)),
      decodeWords sep gap (encodeWords sep gap ws) = ws := by
  intro gap ws
  induction ws generalizing gap with
  | nil => rfl
  | cons w ws ih =>
      show decodeWord sep gap (interleave sep gap w)
          :: decodeWords sep (gap + 1) (encodeWords sep (gap + 1) ws)
        = w :: ws
      rw [decodeWord_interleave, ih]

/-- Encoding a word list is injective: distinct word lists
never share an encoded form. -/
theorem encodeWords_injective {α : Type} (sep : Nat → List α)
    (gap : Nat) :
    Function.Injective (encodeWords sep gap) := by
  intro xs ys h
  have h' := congrArg (decodeWords sep gap) h
  rwa [decodeWords_encodeWords, decodeWords_encodeWords] at h'

/-- Distinct word lists render to distinct encoded forms. -/
theorem encodeWords_ne_of_ne {α : Type} (sep : Nat → List α)
    (gap : Nat) {xs ys : List (List α)} (hne : xs ≠ ys) :
    encodeWords sep gap xs ≠ encodeWords sep gap ys :=
  fun h => hne (encodeWords_injective sep gap h)

/-- Concrete separator patterns: `_+_` between every letter. -/
theorem interleave_underscore_plus_example :
    interleave (fun _ => ['_', '+', '_']) 0 ['a', 'b', 'c']
      = ['a', '_', '+', '_', 'b', '_', '+', '_', 'c'] := by decide

/-- Concrete separator patterns: `-=-` between every letter. -/
theorem interleave_dash_eq_example :
    interleave (fun _ => ['-', '=', '-']) 0 ['a', 'b']
      = ['a', '-', '=', '-', 'b'] := by decide

/-! ## §2 Wordwise language rendering. -/

/-- Render a sequence of (word, language-choice) pairs through
the given per-word language forms: `form w l` is word `w`'s
surface form (letter list) in language `l`. -/
def render {ω α : Type} (form : ω → Lang → List α)
    (pairs : List (ω × Lang)) : List (List α) :=
  pairs.map (fun p => form p.1 p.2)

/-- Render words with a per-position language choice (in the
engine: derived from the seed, one choice per word). -/
def renderWith {ω α : Type} (form : ω → Lang → List α)
    (choice : Nat → Lang) : Nat → List ω → List (List α)
  | _, [] => []
  | i, w :: ws => form w (choice i) :: renderWith form choice (i + 1) ws

/-- Rendering is determined: given the forms, two choice
functions agreeing at every position render every word list
identically. In particular the same seed-derived choices give
the same rendering — the question text is a function of
(forms, words, choices) alone. -/
theorem renderWith_determined {ω α : Type} (form : ω → Lang → List α)
    {c₁ c₂ : Nat → Lang} (hchoice : ∀ i, c₁ i = c₂ i) :
    ∀ (i : Nat) (ws : List ω),
      renderWith form c₁ i ws = renderWith form c₂ i ws := by
  intro i ws
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
      show form w (c₁ i) :: renderWith form c₁ (i + 1) ws
          = form w (c₂ i) :: renderWith form c₂ (i + 1) ws
      rw [hchoice i, ih]

/-- Same seed, same rendering: if the choice function is
derived from a seed, equal derived choices render identically.
(Determinism of the seed derivation itself is engine-side.) -/
theorem renderWith_seed_determined {σ ω α : Type}
    (form : ω → Lang → List α) (choiceOfSeed : σ → Nat → Lang)
    {s₁ s₂ : σ} (hseed : choiceOfSeed s₁ = choiceOfSeed s₂)
    (ws : List ω) :
    renderWith form (choiceOfSeed s₁) 0 ws
      = renderWith form (choiceOfSeed s₂) 0 ws := by
  rw [hseed]

/-- The exact premises for rendering injectivity:
(a) within each language, distinct words have distinct forms;
(b) the three languages' form sets are pairwise disjoint —
no surface form belongs to two languages. §5 shows each
premise alone is insufficient and the unconditional claim is
false, so these premises may not be dropped or weakened to
one of them. -/
def FormSeparated {ω α : Type} (form : ω → Lang → List α) : Prop :=
  (∀ (l : Lang) (w₁ w₂ : ω), form w₁ l = form w₂ l → w₁ = w₂)
    ∧ (∀ (l₁ l₂ : Lang) (w₁ w₂ : ω), l₁ ≠ l₂ → form w₁ l₁ ≠ form w₂ l₂)

/-- Under (a)+(b), a surface form determines both the word and
the language it was rendered in. -/
theorem form_pair_injective_of_separated {ω α : Type}
    {form : ω → Lang → List α} (hsep : FormSeparated form) :
    Function.Injective (fun p : ω × Lang => form p.1 p.2) := by
  intro ⟨w₁, l₁⟩ ⟨w₂, l₂⟩ h
  simp only [] at h
  by_cases hl : l₁ = l₂
  · subst hl
    have hw : w₁ = w₂ := hsep.1 l₁ w₁ w₂ h
    subst hw
    rfl
  · exact absurd h (hsep.2 l₁ l₂ w₁ w₂ hl)

/-- Mapping an injective function over a list is injective. -/
theorem map_injective {α β : Type} {f : α → β}
    (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp at h
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [hf h.1, ih h.2]

/-- Under (a)+(b), rendering is injective: distinct
(word, language-choice) sequences render distinctly. -/
theorem render_injective_of_separated {ω α : Type}
    {form : ω → Lang → List α} (hsep : FormSeparated form) :
    Function.Injective (render form) :=
  map_injective (form_pair_injective_of_separated hsep)

/-- Under (a)+(b), distinct (word, language-choice) sequences
have distinct renderings (contrapositive form). -/
theorem render_ne_of_ne_of_separated {ω α : Type}
    {form : ω → Lang → List α} (hsep : FormSeparated form)
    {ps qs : List (ω × Lang)} (hne : ps ≠ qs) :
    render form ps ≠ render form qs :=
  fun h => hne (render_injective_of_separated hsep h)

/-- Under (a)+(b), rendering followed by separator interleaving
is injective: distinct (word, language-choice) sequences give
distinct encoded question texts, for any separator pattern. -/
theorem encode_render_injective_of_separated {ω α : Type}
    {form : ω → Lang → List α} (hsep : FormSeparated form)
    (sep : Nat → List α) (gap : Nat) :
    Function.Injective (fun pairs => encodeWords sep gap (render form pairs)) :=
  (encodeWords_injective sep gap).comp
    (render_injective_of_separated hsep)

/-! ## §3 Dataset distinctness and the exhaustion boundary. -/

/-- The dataset: entries enumerated by index `< N` through the
procedural index↦entry map. -/
def dataset {ε : Type} (entry : Nat → ε) (N : Nat) : List ε :=
  (List.range N).map entry

/-- Mapping a function injective on the list's elements over a
pairwise-distinct list keeps it pairwise distinct. -/
theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (h : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, hfy⟩ := hmem
        have hxy : x = y :=
          h x List.mem_cons_self y (List.mem_cons_of_mem x hy) hfy.symm
        exact hl.1 (hxy ▸ hy)
      · exact ih (fun a ha b hb hab =>
          h a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)
          hl.2

/-- Enumeration count: the dataset has exactly `N` entries
(counted with multiplicity; distinctness is next). -/
theorem dataset_length {ε : Type} (entry : Nat → ε) (N : Nat) :
    (dataset entry N).length = N := by
  simp [dataset]

/-- Enumeration distinctness: if the index↦entry map is
injective on indices `< N`, the `N` enumerated entries are
pairwise distinct. -/
theorem dataset_nodup {ε : Type} {entry : Nat → ε} {N : Nat}
    (hInj : ∀ i j, i < N → j < N → entry i = entry j → i = j) :
    (dataset entry N).Nodup := by
  unfold dataset
  exact nodup_map_on
    (fun x hx y hy hxy =>
      hInj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy)
    List.nodup_range

/-- Exactly `N` distinct entries: count = N and pairwise
distinct, under injectivity on indices `< N`. -/
theorem dataset_distinct_count {ε : Type} {entry : Nat → ε} {N : Nat}
    (hInj : ∀ i j, i < N → j < N → entry i = entry j → i = j) :
    (dataset entry N).length = N ∧ (dataset entry N).Nodup :=
  ⟨dataset_length entry N, dataset_nodup hInj⟩

/-- The built-in dataset size: injectivity on indices `< 1000`
gives exactly 1000 pairwise-distinct entries. (That the
concrete engine map is injective there is an engine-side
check, not proven here.) -/
theorem dataset_1000_distinct_count {ε : Type} {entry : Nat → ε}
    (hInj : ∀ i j, i < 1000 → j < 1000 → entry i = entry j → i = j) :
    (dataset entry 1000).length = 1000 ∧ (dataset entry 1000).Nodup :=
  dataset_distinct_count hInj

/-- Strict-distinct acceptance over a candidate stream: accept
a candidate only when not already accepted; duplicates are
rejected (in the engine the seed advances deterministically
instead). Same builder as the seed-distinctness rounds. -/
def strictBuild {κ : Type} [DecidableEq κ] :
    List κ → List κ → List κ
  | seen, [] => seen
  | seen, x :: xs =>
      if x ∈ seen then strictBuild seen xs
      else strictBuild (x :: seen) xs

/-- Strict-distinct acceptance always emits a pairwise-distinct
battery, whatever the candidate stream. -/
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

/-- Everything strict acceptance emits came from the seen list
or the candidate stream — it manufactures nothing. -/
theorem strictBuild_subset {κ : Type} [DecidableEq κ]
    (seen candidates : List κ) :
    ∀ x ∈ strictBuild seen candidates, x ∈ seen ∨ x ∈ candidates := by
  induction candidates generalizing seen with
  | nil =>
      intro x hx
      exact Or.inl hx
  | cons c cs ih =>
      intro x hx
      unfold strictBuild at hx
      by_cases hc : c ∈ seen
      · simp only [hc, ite_true] at hx
        rcases ih seen x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem c h)
      · simp only [hc, ite_false] at hx
        rcases ih (c :: seen) x hx with h | h
        · rw [List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem c h)

/-- Pigeonhole: a pairwise-distinct battery drawn from an
`N`-entry dataset has at most `N` entries. -/
theorem battery_length_le_dataset {ε : Type} {entry : Nat → ε}
    {N : Nat} {battery : List ε} (hbattery : battery.Nodup)
    (hsub : ∀ e ∈ battery, e ∈ dataset entry N) :
    battery.length ≤ N := by
  have h := List.Nodup.length_le_of_subset hbattery
    (l₂ := dataset entry N) (fun {a} ha => hsub a ha)
  rwa [dataset_length] at h

/-- Loud exhaustion boundary: requesting more distinct entries
than the dataset holds is impossible — no pairwise-distinct
battery drawn from the dataset exceeds `N`, so the engine
must fail loudly rather than emit a duplicate or wrap around. -/
theorem cannot_exceed_dataset {ε : Type} (entry : Nat → ε) (N : Nat) :
    ¬ ∃ battery : List ε, battery.Nodup
        ∧ (∀ e ∈ battery, e ∈ dataset entry N)
        ∧ N < battery.length := by
  rintro ⟨battery, hbattery, hsub, hgt⟩
  exact absurd (battery_length_le_dataset hbattery hsub)
    (Nat.not_le_of_gt hgt)

/-- Requesting `N + 1` distinct entries from an `N`-entry
dataset is impossible (the first step past the boundary). -/
theorem request_succ_impossible {ε : Type} (entry : Nat → ε) (N : Nat) :
    ¬ ∃ battery : List ε, battery.Nodup
        ∧ (∀ e ∈ battery, e ∈ dataset entry N)
        ∧ battery.length = N + 1 := by
  rintro ⟨battery, hbattery, hsub, hlen⟩
  have hle := battery_length_le_dataset hbattery hsub
  omega

/-- Strict-distinct acceptance over a stream of dataset entries
emits a pairwise-distinct battery of at most `N` entries,
however long the stream runs: seed retries cannot manufacture
distinct entries past exhaustion. -/
theorem strict_battery_from_dataset_le {ε : Type} [DecidableEq ε]
    {entry : Nat → ε} {N : Nat} (candidates : List ε)
    (hcands : ∀ e ∈ candidates, e ∈ dataset entry N) :
    (strictBuild [] candidates).Nodup
      ∧ (strictBuild [] candidates).length ≤ N := by
  refine ⟨strictBuild_nodup [] List.nodup_nil candidates, ?_⟩
  apply battery_length_le_dataset
    (strictBuild_nodup [] List.nodup_nil candidates)
  intro e he
  rcases strictBuild_subset [] candidates e he with h | h
  · simp at h
  · exact hcands e h

/-- The boundary is exact: `N` distinct entries are attainable
(the dataset itself), under injectivity on indices `< N`. So
exhaustion begins precisely at `N + 1`, not earlier. -/
theorem exhaustion_boundary_tight {ε : Type} {entry : Nat → ε}
    {N : Nat}
    (hInj : ∀ i j, i < N → j < N → entry i = entry j → i = j) :
    ∃ battery : List ε, battery.Nodup
        ∧ (∀ e ∈ battery, e ∈ dataset entry N)
        ∧ battery.length = N :=
  ⟨dataset entry N, dataset_nodup hInj, fun _ he => he,
    dataset_length entry N⟩

/-! ## §4 Verdict uniqueness under contract. -/

/-- The fixed-core verdict: 1 exactly for the ideal. -/
def verdict {α : Type} [DecidableEq α] (ideal answer : α) : Nat :=
  if answer = ideal then 1 else 0

theorem verdict_eq_one_iff {α : Type} [DecidableEq α]
    (ideal answer : α) :
    verdict ideal answer = 1 ↔ answer = ideal := by
  unfold verdict
  by_cases h : answer = ideal <;> simp [h]

/-- The encoded ideal: the known plain answer interleaved with
the specified separator pattern. -/
def encodeAnswer {α : Type} (sep : Nat → List α) (gap : Nat)
    (plain : List α) : List α :=
  interleave sep gap plain

/-- Verdict 1 iff the answer is exactly the encoded ideal. -/
theorem verdict_one_iff_encoded_ideal {α : Type} [DecidableEq (List α)]
    (sep : Nat → List α) (gap : Nat) (plain answer : List α) :
    verdict (encodeAnswer sep gap plain) answer = 1
      ↔ answer = encodeAnswer sep gap plain :=
  verdict_eq_one_iff _ _

/-- The encoded ideal is the unique verdict-1 answer: any two
verdict-1 answers are equal (both are the encoded ideal). -/
theorem verdict_one_unique_answer {α : Type} [DecidableEq α]
    {ideal a₁ a₂ : α}
    (h₁ : verdict ideal a₁ = 1) (h₂ : verdict ideal a₂ = 1) :
    a₁ = a₂ := by
  rw [(verdict_eq_one_iff ideal a₁).mp h₁,
    (verdict_eq_one_iff ideal a₂).mp h₂]

/-- A verdict-1 answer decodes positionally, under the
specified separator pattern, back to the known plain answer:
verdict 1 determines the plain answer. -/
theorem verdict_one_decodes_to_plain {α : Type}
    [DecidableEq (List α)] (sep : Nat → List α) (gap : Nat)
    (plain answer : List α)
    (h : verdict (encodeAnswer sep gap plain) answer = 1) :
    decodeWord sep gap answer = plain := by
  rw [(verdict_eq_one_iff _ _).mp h]
  exact decodeWord_interleave sep gap plain

/-- No other plain answer's encoding scores 1: if `other`'s
encoding under the specified pattern is verdict-1 against
`plain`'s ideal, then `other = plain` — this is where
injectivity of the encoding (§1) does the work. -/
theorem verdict_one_other_plain_eq {α : Type}
    [DecidableEq (List α)] (sep : Nat → List α) (gap : Nat)
    (plain other : List α)
    (h : verdict (encodeAnswer sep gap plain)
        (encodeAnswer sep gap other) = 1) :
    other = plain :=
  interleave_injective sep gap ((verdict_eq_one_iff _ _).mp h)

/-- The mixed-language task contract, abstractly: a known plain
answer, the specified separator pattern, and a scoring
function that must pass the encoded ideal and fail every
non-ideal answer. -/
structure MixedContract (α : Type) [DecidableEq α] where
  /-- The specified separator pattern. -/
  sep : Nat → List α
  /-- Starting separator gap. -/
  gap : Nat
  /-- The known plain answer. -/
  plain : List α
  /-- Scoring: verdict for an answer. -/
  score : List α → Nat
  /-- The encoded ideal passes, exactly. -/
  ideal_passes : score (interleave sep gap plain) = 1
  /-- Every non-ideal answer fails. -/
  non_ideal_fails : ∀ answer, answer ≠ interleave sep gap plain →
    score answer ≠ 1

/-- Under the contract, score 1 iff the answer is exactly the
encoded ideal. -/
theorem contract_score_one_iff {α : Type} [DecidableEq α]
    (c : MixedContract α) (answer : List α) :
    c.score answer = 1 ↔ answer = interleave c.sep c.gap c.plain := by
  constructor
  · intro h
    by_cases hne : answer = interleave c.sep c.gap c.plain
    · exact hne
    · exact absurd h (c.non_ideal_fails answer hne)
  · intro h
    rw [h]
    exact c.ideal_passes

/-- Under the contract, the verdict-1 answer is unique. -/
theorem contract_unique_verdict_one {α : Type} [DecidableEq α]
    (c : MixedContract α) {a₁ a₂ : List α}
    (h₁ : c.score a₁ = 1) (h₂ : c.score a₂ = 1) :
    a₁ = a₂ := by
  rw [(contract_score_one_iff c a₁).mp h₁,
    (contract_score_one_iff c a₂).mp h₂]

/-- Under the contract, a verdict-1 answer decodes positionally
to the plain answer. -/
theorem contract_verdict_one_decodes {α : Type} [DecidableEq α]
    (c : MixedContract α) {answer : List α}
    (h : c.score answer = 1) :
    decodeWord c.sep c.gap answer = c.plain := by
  rw [(contract_score_one_iff c answer).mp h]
  exact decodeWord_interleave c.sep c.gap c.plain

/-! ## §5 Refutations: honest boundaries. -/

/-- Unconditional rendering injectivity is FALSE: the same
surface form in two languages (e.g. 'planet' in English and
German) renders two distinct (word, language-choice) sequences
identically. Premises (a)+(b) of §2 are not decoration. -/
theorem render_not_injective_unconditional :
    ¬ ∀ form : Nat → Lang → List Char,
      Function.Injective (render form) := by
  intro h
  have hInj := h (fun _ _ => "planet".toList)
  have hcollision := hInj (a₁ := [(0, Lang.en)]) (a₂ := [(0, Lang.de)])
    (by rfl)
  exact (by decide :
    ([(0, Lang.en)] : List (Nat × Lang)) ≠ [(0, Lang.de)]) hcollision

/-- Premise (b) alone (pairwise-disjoint language form sets) is
insufficient: forms can be disjoint across languages yet two
distinct words share a form within one language, and rendering
collides. Premise (a) is necessary. -/
theorem disjoint_alone_insufficient :
    ∃ form : Nat → Lang → List Char,
      (∀ (l₁ l₂ : Lang) (w₁ w₂ : Nat), l₁ ≠ l₂ →
        form w₁ l₁ ≠ form w₂ l₂)
        ∧ ¬ Function.Injective (render form) := by
  refine ⟨fun _ l => match l with
      | Lang.ar => ['a'] | Lang.en => ['e'] | Lang.de => ['d'], ?_, ?_⟩
  · intro l₁ l₂ w₁ w₂ hne
    cases l₁ <;> cases l₂ <;> simp_all
  · intro hInj
    have hcollision := hInj (a₁ := [(0, Lang.en)]) (a₂ := [(1, Lang.en)])
      (by rfl)
    exact (by decide :
      ([(0, Lang.en)] : List (Nat × Lang)) ≠ [(1, Lang.en)]) hcollision

/-- Premise (a) alone (within-language injectivity) is
insufficient: each language can faithfully render its words
yet the same surface form 'planet' occurs in two languages,
and rendering collides. Premise (b) is necessary. -/
theorem within_alone_insufficient :
    ∃ form : List Char → Lang → List Char,
      (∀ (l : Lang) (w₁ w₂ : List Char), form w₁ l = form w₂ l → w₁ = w₂)
        ∧ ¬ Function.Injective (render form) := by
  refine ⟨fun w _ => w, fun _ _ _ h => h, ?_⟩
  intro hInj
  have hcollision := hInj
    (a₁ := [("planet".toList, Lang.en)])
    (a₂ := [("planet".toList, Lang.de)]) (by rfl)
  exact (by decide :
    ([("planet".toList, Lang.en)] : List (List Char × Lang))
      ≠ [("planet".toList, Lang.de)]) hcollision

/-- Flattening words without a boundary marker is not
injective: ["ab","c"] and ["a","bc"] flatten identically.
Word boundaries must be preserved (list form, §1) or marked. -/
theorem flatten_not_injective :
    ¬ Function.Injective
      (fun ws : List (List Char) => ws.flatten) := by
  intro h
  have hcollision := h (a₁ := [['a', 'b'], ['c']])
    (a₂ := [['a'], ['b', 'c']]) (by decide)
  exact (by decide :
    ([['a', 'b'], ['c']] : List (List Char)) ≠ [['a'], ['b', 'c']])
    hcollision

/-- Empty separators are the identity encoding: no obfuscation
whatsoever. Separator runs must be non-empty for the noise to
exist (engine-side validation). -/
theorem interleave_empty_sep {α : Type} (gap : Nat) :
    ∀ xs : List α, interleave (fun _ => []) gap xs = xs := by
  intro xs
  induction xs generalizing gap with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          show x :: ([] ++ interleave (fun _ => []) (gap + 1) (y :: ys))
              = x :: y :: ys
          rw [List.nil_append, ih]

/-- Naive strip-the-separator decoding is not injective when
content may contain the separator glyph: plain "ab" and plain
"a_b" both strip to "ab" under '_' separators. Positional
decoding (§1) plus content/separator disjointness checks are
what make the channel safe; stripping alone is not. -/
theorem strip_sep_not_injective :
    ¬ Function.Injective
      (fun xs : List Char => xs.filter (fun c => c != '_')) := by
  intro h
  have hcollision := h (a₁ := ['a', 'b']) (a₂ := ['a', '_', 'b'])
    (by decide)
  exact (by decide : (['a', 'b'] : List Char) ≠ ['a', '_', 'b'])
    hcollision

/-- Decoding with the wrong separator run length need not
recover the word: `_+_` encoding decoded as if runs had length
1 yields "a+b", not "ab". The specified pattern's lengths are
part of the task, not a detail. -/
theorem wrong_run_length_decode_fails :
    decodeWord (fun _ => ['_']) 0
        (interleave (fun _ => ['_', '+', '_']) 0 ['a', 'b'])
      ≠ ['a', 'b'] := by decide

/-- Positional decodability does NOT imply acceptance: an
answer encoded in the wrong separator pattern (`-=-` where
`_+_` was specified, same run length) still decodes
positionally to the plain word, yet scores verdict 0. The
verdict checks the exact specified pattern, glyphs included —
decoding is the model's problem, exactness is the ruler's. -/
theorem wrong_pattern_decodes_but_rejected :
    decodeWord (fun _ => ['_', '+', '_']) 0
        (interleave (fun _ => ['-', '=', '-']) 0 ['a', 'b'])
      = ['a', 'b']
    ∧ verdict (interleave (fun _ => ['_', '+', '_']) 0 ['a', 'b'])
        (interleave (fun _ => ['-', '=', '-']) 0 ['a', 'b']) = 0 := by
  decide

/-- Without injective encoding, verdict 1 does not identify
the plain answer: a constant encoding makes two distinct
plains share one verdict-1 form. Injectivity (§1) is what
§4's uniqueness rests on. -/
theorem verdict_without_injective_encoding_not_unique :
    ∃ (enc : List Char → List Char) (p₁ p₂ : List Char),
      p₁ ≠ p₂ ∧ verdict (enc p₁) (enc p₂) = 1 :=
  ⟨fun _ => [], ['a'], ['b'], by decide, by decide⟩

/-- Without an injective index map, enumeration need not be
distinct: a constant entry map enumerates duplicates, so the
distinctness premise of §3 may not be dropped. -/
theorem dataset_not_distinct_without_injective :
    ¬ (dataset (fun _ : Nat => (0 : Nat)) 2).Nodup := by decide

end MixedLanguage

#print axioms MixedLanguage.decodePos_interleave
#print axioms MixedLanguage.decodeWord_interleave
#print axioms MixedLanguage.interleave_injective
#print axioms MixedLanguage.decodeWords_encodeWords
#print axioms MixedLanguage.encodeWords_injective
#print axioms MixedLanguage.renderWith_determined
#print axioms MixedLanguage.form_pair_injective_of_separated
#print axioms MixedLanguage.render_injective_of_separated
#print axioms MixedLanguage.encode_render_injective_of_separated
#print axioms MixedLanguage.dataset_distinct_count
#print axioms MixedLanguage.dataset_1000_distinct_count
#print axioms MixedLanguage.strictBuild_nodup
#print axioms MixedLanguage.strict_battery_from_dataset_le
#print axioms MixedLanguage.cannot_exceed_dataset
#print axioms MixedLanguage.exhaustion_boundary_tight
#print axioms MixedLanguage.verdict_one_unique_answer
#print axioms MixedLanguage.verdict_one_decodes_to_plain
#print axioms MixedLanguage.verdict_one_other_plain_eq
#print axioms MixedLanguage.contract_score_one_iff
#print axioms MixedLanguage.contract_unique_verdict_one
#print axioms MixedLanguage.render_not_injective_unconditional
#print axioms MixedLanguage.disjoint_alone_insufficient
#print axioms MixedLanguage.within_alone_insufficient
#print axioms MixedLanguage.wrong_pattern_decodes_but_rejected
#print axioms MixedLanguage.flatten_not_injective
