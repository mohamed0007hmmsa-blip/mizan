/-
  SymbolLanguage.lean — Project 2, proof round 2026-12-18.

  Question (Mohamed): prove symbol-drawing is an expressive language;
  every linguistic test can be converted to a more abstract symbol
  test preserving full meaning; thereby harder for models relying on
  memorized words/word-order, forcing logic not trained linguistically.

  HONEST FRAMING (binding): the expressive-language claim is proven
  in its exact form — an injective, decodable glyph encoding of any
  finite-alphabet string into a symbol grid, correctness invariant
  under the encoding, universality over finite tests with an explicit
  size bound, score invariance under symbol permutation, and a
  memorizer model that provably fails on fresh/permuted encodings
  while a rule-based (decoding) solver provably succeeds.

  REFUTED overstrong forms: encoding does NOT preserve difficulty or
  efficiency automatically (unbounded blowup family, §5); meaning
  preservation FAILS for ambiguous glyph sets (witness, §5); and
  symbol format alone does NOT prove models cannot learn symbol logic
  — a perfect symbol solver exists by construction (§5), so whether
  real models learn it is empirical, not a theorem. The connection to
  Identification.lean (§6): symbol conversion attacks the
  memorization channel m and shortcut channel a ONLY under stated
  premises; the residual u (hH core) is untouched.

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms. Every theorem: #print axioms.
-/

namespace SymLang

/-! ## §1. Encoding: strings over a finite alphabet <-> symbol grids.

  Alphabet symbols are natural numbers. A string is `List Nat`.
  A grid is `List (List Nat)` (rows of cells). The glyph for symbol
  `c` is a row of `c + 1` filled cells (unary glyph); the encoding of
  a string stacks one glyph row per symbol. Decoding reads each
  row's length. -/

def glyph (c : Nat) : List Nat := List.replicate (c + 1) 1

def encode (s : List Nat) : List (List Nat) := s.map glyph

def decode (g : List (List Nat)) : List Nat :=
  g.map (fun row => row.length - 1)

def totalCells (g : List (List Nat)) : Nat :=
  (g.map List.length).foldr (· + ·) 0

/-- Round-trip: decoding an encoding returns the original string.
    The symbol grid carries the full information of the string. -/
theorem decode_encode (s : List Nat) : decode (encode s) = s := by
  induction s with
  | nil => rfl
  | cons c rest ih =>
      simp [encode, decode, glyph] at ih ⊢
      exact ih

/-- Encoding is injective: distinct strings give distinct grids.
    No two meanings collapse into one drawing. -/
theorem encode_injective : Function.Injective encode := by
  intro s t h
  have := congrArg decode h
  rwa [decode_encode, decode_encode] at this

/-- Row count of the encoding equals string length. -/
theorem encode_rows (s : List Nat) : (encode s).length = s.length := by
  simp [encode]

/-- Size bound: over an alphabet bounded by `A` (every symbol ≤ A),
    total cells ≤ (A + 1) * length. Blowup is linear in length with
    constant depending only on alphabet size. -/
theorem encode_cells_bound (A : Nat) (s : List Nat)
    (h : ∀ c ∈ s, c ≤ A) :
    totalCells (encode s) ≤ (A + 1) * s.length := by
  induction s with
  | nil => simp [totalCells, encode]
  | cons c rest ih =>
      have hc : c ≤ A := h c (by simp)
      have hrest : ∀ x ∈ rest, x ≤ A :=
        fun x hx => h x (List.mem_cons_of_mem c hx)
      have ih' := ih hrest
      have hmul : (A + 1) * (rest.length + 1)
          = (A + 1) * rest.length + (A + 1) := Nat.mul_succ _ _
      simp only [encode, List.map_cons, totalCells, List.map_cons,
        List.foldr_cons, List.length_cons] at ih' ⊢
      simp [glyph] at ih' ⊢
      omega

/-! ## §2. Meaning preservation and universality over finite tests.

  A finite linguistic test is a list of (question, correct answer)
  string pairs. Its symbol form encodes both components. Correctness
  of an answer is invariant under the encoding, so the correct-answer
  set is identical up to the encoding bijection. -/

abbrev LingTest := List (List Nat × List Nat)

def symbolTest (t : LingTest) : List (List (List Nat) × List (List Nat)) :=
  t.map (fun p => (encode p.1, encode p.2))

/-- Meaning preservation: an encoded answer is correct for the
    encoded question iff the original answer was correct. Score
    commutes with encode/decode. -/
theorem correctness_invariant (t : LingTest) (q a : List Nat) :
    (encode q, encode a) ∈ symbolTest t ↔ (q, a) ∈ t := by
  constructor
  · intro h
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp h
    have h1 : encode p.1 = encode q := congrArg Prod.fst heq
    have h2 : encode p.2 = encode a := congrArg Prod.snd heq
    have hq : p.1 = q := encode_injective h1
    have ha : p.2 = a := encode_injective h2
    have : p = (q, a) := Prod.ext hq ha
    rwa [this] at hp
  · intro h
    exact List.mem_map.mpr ⟨(q, a), h, rfl⟩

/-- Universality: EVERY finite linguistic test has a symbol-grid
    equivalent with the same number of items and identical
    correct-answer set (via correctness_invariant). -/
theorem universality (t : LingTest) :
    (symbolTest t).length = t.length ∧
    ∀ q a, (encode q, encode a) ∈ symbolTest t ↔ (q, a) ∈ t := by
  constructor
  · simp [symbolTest]
  · intro q a; exact correctness_invariant t q a

/-- Universality size bound: each encoded question/answer over an
    alphabet bounded by A has at most (A+1) * length cells. -/
theorem universality_size (A : Nat) (t : LingTest)
    (h : ∀ p ∈ t, (∀ c ∈ p.1, c ≤ A) ∧ (∀ c ∈ p.2, c ≤ A)) :
    ∀ p ∈ t, totalCells (encode p.1) ≤ (A + 1) * p.1.length ∧
             totalCells (encode p.2) ≤ (A + 1) * p.2.length := by
  intro p hp
  exact ⟨encode_cells_bound A p.1 (h p hp).1,
         encode_cells_bound A p.2 (h p hp).2⟩

/-! ## §3. Abstraction: symbol permutation preserves structure.

  Relabeling every cell symbol by an injective permutation, with
  rules/answers relabeled accordingly, preserves equality of grids
  and hence any equality-based score. The surface form changes;
  the structure does not. -/

def mapGrid (p : Nat → Nat) (g : List (List Nat)) : List (List Nat) :=
  g.map (fun row => row.map p)

theorem mapRow_injective {p : Nat → Nat} (hp : Function.Injective p) :
    Function.Injective (fun row : List Nat => row.map p) := by
  intro row row' h
  induction row generalizing row' with
  | nil =>
      cases row' with
      | nil => rfl
      | cons y ys => simp at h
  | cons x xs ih =>
      cases row' with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [hp h.1, ih h.2]

theorem mapGrid_injective {p : Nat → Nat} (hp : Function.Injective p) :
    Function.Injective (mapGrid p) := by
  intro g h heq
  induction g generalizing h with
  | nil =>
      cases h with
      | nil => rfl
      | cons row rest => simp [mapGrid] at heq
  | cons row rest ih =>
      cases h with
      | nil => simp [mapGrid] at heq
      | cons row' rest' =>
          simp only [mapGrid, List.map_cons, List.cons.injEq] at heq
          obtain ⟨hrow, hrest⟩ := heq
          have hrow' : row = row' := mapRow_injective hp hrow
          rw [hrow', ih hrest]

/-- Score invariance under permutation: a submitted grid equals the
    ideal iff its permuted form equals the permuted ideal. -/
theorem permutation_score_invariant {p : Nat → Nat}
    (hp : Function.Injective p) (g ideal : List (List Nat)) :
    mapGrid p g = mapGrid p ideal ↔ g = ideal :=
  ⟨fun h => mapGrid_injective hp h, fun h => by rw [h]⟩

/-! ## §4. Memorizer vs rule-based solver.

  A memorizer is a lookup table over SEEN surface forms: it answers
  from memory if the exact input was seen, else a fixed default.
  A rule-based solver decodes the grid and applies the underlying
  rule `f`. On fresh encodings (never seen), the memorizer provably
  fails whenever the correct answer differs from its default, while
  the rule solver provably succeeds. Exact conditions stated. -/

structure Memorizer where
  seen : List (List (List Nat))
  table : List (List Nat) → List Nat
  default : List Nat

def Memorizer.answer (m : Memorizer) (g : List (List Nat)) : List Nat :=
  if g ∈ m.seen then m.table g else m.default

def ruleSolver (f : List Nat → List Nat) (g : List (List Nat)) :
    List Nat :=
  f (decode g)

/-- Rule solver correctness on every encoded question, fresh or not:
    decoding recovers the question, so the rule applies exactly. -/
theorem ruleSolver_correct (f : List Nat → List Nat) (q : List Nat) :
    ruleSolver f (encode q) = f q := by
  simp [ruleSolver, decode_encode]

/-- Memorizer failure on fresh encodings: if the encoded question
    was never seen and the correct answer is not the default, the
    memorizer is wrong. Memorized surface form does not transfer. -/
theorem memorizer_fails_fresh (m : Memorizer) (f : List Nat → List Nat)
    (q : List Nat) (hfresh : encode q ∉ m.seen)
    (hne : f q ≠ m.default) :
    m.answer (encode q) ≠ f q := by
  simp [Memorizer.answer, hfresh]
  exact fun h => hne h.symm

/-- Combined separation: on a fresh encoding with non-default correct
    answer, rule solver succeeds AND memorizer fails, simultaneously.
    This is the exact sense in which abstraction forces logic over
    memorized surface form. -/
theorem separation (m : Memorizer) (f : List Nat → List Nat)
    (q : List Nat) (hfresh : encode q ∉ m.seen)
    (hne : f q ≠ m.default) :
    ruleSolver f (encode q) = f q ∧ m.answer (encode q) ≠ f q :=
  ⟨ruleSolver_correct f q, memorizer_fails_fresh m f q hfresh hne⟩

/-- Permutation freshness: even if the original encoding was seen,
    a permuted encoding that is not in the seen set defeats the
    memorizer, while permuted-ideal equality (score) is preserved
    by §3. Relabeling alone breaks lookup. -/
theorem memorizer_fails_permuted (m : Memorizer) (p : Nat → Nat)
    (f : List Nat → List Nat) (q : List Nat)
    (hfresh : mapGrid p (encode q) ∉ m.seen)
    (hne : f q ≠ m.default) :
    m.answer (mapGrid p (encode q)) ≠ f q := by
  simp [Memorizer.answer, hfresh]
  exact fun h => hne h.symm

/-! ## §5. Refutations of overstrong forms. -/

/-- REFUTED: encoding preserves efficiency automatically. A single
    symbol `B` (string length 1) encodes to `B + 1` cells: blowup
    is unbounded as alphabet symbols grow. Difficulty/efficiency
    preservation needs the bounded-alphabet premise of §1. -/
theorem blowup_unbounded (B : Nat) :
    ∃ s : List Nat, s.length = 1 ∧ totalCells (encode s) > B := by
  refine ⟨[B], rfl, ?_⟩
  simp [encode, glyph, totalCells]

/-- Ambiguous glyph encoding: every symbol maps to the same row. -/
def ambigEncode (s : List Nat) : List (List Nat) :=
  s.map (fun _ => [1])

/-- REFUTED: meaning preservation for arbitrary glyph sets. With an
    ambiguous glyph map, distinct strings [0] and [1] encode
    identically — meaning is destroyed. Injectivity of the glyph
    system (§1) is a necessary premise, not automatic. -/
theorem ambiguous_glyphs_destroy_meaning :
    ambigEncode [0] = ambigEncode [1] ∧ ([0] : List Nat) ≠ [1] := by
  constructor <;> decide

/-- REFUTED: "symbol format proves models cannot learn symbol
    logic." A perfect symbol solver exists by construction
    (decode + rule), correct on ALL encoded questions. Whether
    real trained models learn this is EMPIRICAL, not a theorem. -/
theorem perfect_symbol_solver_exists (f : List Nat → List Nat) :
    ∃ solver : List (List Nat) → List Nat,
      ∀ q, solver (encode q) = f q :=
  ⟨ruleSolver f, fun q => ruleSolver_correct f q⟩

/-! ## §6. Connection to Identification.lean channels.

  Miniature of the Identification model: score = L + a + m + n + u
  (shortcut a, memorization m, noise n, residual u = hH core).
  Symbol conversion attacks m (fresh/permuted encodings, §4) and a
  (surface shortcuts relabeled, §3) ONLY under the stated premises
  that the converted channels are no larger. Then the identification
  bound improves monotonically. The residual u is untouched: with
  u ≠ 0 the pin fails regardless of conversion — hH boundary. -/

structure ChanModel where
  L : Rat
  a : Rat
  m : Rat
  n : Rat
  u : Rat

def ChanModel.score (x : ChanModel) : Rat := x.L + x.a + x.m + x.n + x.u

/-- Conditional bound improvement: IF symbol conversion does not
    increase the shortcut/memorization channels (premises ha, hm —
    empirical, motivated by §3–§4 but not proven about real models)
    and u = 0, |n| ≤ ε3, a ∈ [0, ε1], m ∈ [0, ε2], with converted
    bounds ε1' ≤ ε1, ε2' ≤ ε2, THEN the converted score pins L
    within ε1' + ε2' + ε3 ≤ ε1 + ε2 + ε3. Evidence shrinks ε;
    conversion is one more evidence channel, not a proof of hH. -/
theorem conversion_improves_bound (x : ChanModel)
    (ε1 ε2 ε3 ε1' ε2' : Rat)
    (hu : x.u = 0) (ha : 0 ≤ x.a ∧ x.a ≤ ε1')
    (hm : 0 ≤ x.m ∧ x.m ≤ ε2') (hn : -ε3 ≤ x.n ∧ x.n ≤ ε3)
    (h1 : ε1' ≤ ε1) (h2 : ε2' ≤ ε2) :
    x.score - (ε1' + ε2' + ε3) ≤ x.L ∧ x.L ≤ x.score + ε3 ∧
    ε1' + ε2' + ε3 ≤ ε1 + ε2 + ε3 := by
  simp only [ChanModel.score] at *
  constructor <;> grind

/-- Boundary: residual u ≠ 0 breaks the pin at ANY channel strength,
    converted or not. Two models, all channels perfect (a=m=n=0),
    equal scores, L differing by arbitrary D via u. Symbol
    conversion does not eliminate hH. -/
theorem residual_breaks_pin (D : Rat) :
    ∃ x y : ChanModel,
      x.a = 0 ∧ x.m = 0 ∧ x.n = 0 ∧
      y.a = 0 ∧ y.m = 0 ∧ y.n = 0 ∧
      x.score = y.score ∧ y.L - x.L = D := by
  refine ⟨⟨0, 0, 0, 0, D⟩, ⟨D, 0, 0, 0, 0⟩, ?_⟩
  simp only [ChanModel.score]
  grind

end SymLang

#print axioms SymLang.decode_encode
#print axioms SymLang.encode_injective
#print axioms SymLang.encode_cells_bound
#print axioms SymLang.correctness_invariant
#print axioms SymLang.universality
#print axioms SymLang.permutation_score_invariant
#print axioms SymLang.separation
#print axioms SymLang.memorizer_fails_permuted
#print axioms SymLang.blowup_unbounded
#print axioms SymLang.ambiguous_glyphs_destroy_meaning
#print axioms SymLang.perfect_symbol_solver_exists
#print axioms SymLang.conversion_improves_bound
#print axioms SymLang.residual_breaks_pin
