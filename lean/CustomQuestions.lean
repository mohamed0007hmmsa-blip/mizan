/-
  CustomQuestions.lean — custom-question input (Mohamed,
  2026-12-18, radical generalization + multi-part refinement).

  Engine: engine/custom.py.  ANY external question with a known
  correct answer (number / letter / word / free text, or a
  multi-part answer: parts with spatial relations) is converted
  to a symbol-drawing task.  This file proves, exactly:

  §1 Finite-test conversion preserves the correct-answer set:
     for ANY finite list of (question, answer) pairs and ANY
     injective encoding of answers into drawings, the converted
     test (question, encode answer) contains exactly the
     encodings of the original correct pairs, same length.
     A question with exactly one correct answer has exactly one
     correct drawing.  Score form: a submitted drawing is
     correct iff it is the encoding of a correct answer.
  §2 Multi-part answers: encoding each part (relations kept)
     is injective jointly iff the part encoding is injective;
     relations list and part count are preserved; joint
     correctness is partwise correctness of the whole.
  §3 Uniqueness under private constraints: exclusion of every
     ideal-empty cell + exact filled count pin the ideal
     (abstract form of the private rule set prove_unique
     certifies per task in Python).
  §4 REFUTATIONS, each with a witness:
     (a) ambiguous / non-injective encoding destroys meaning:
         distinct correct/wrong answers encode identically, so
         wrong-perfect is indistinguishable from correct-perfect
         and the correct-answer set collapses.  Injectivity is
         a necessary premise, enforced in Python by rejecting
         ambiguous encodings and duplicate candidates.
     (b) public count + bounding box do NOT pin the drawing:
         diagonal vs anti-diagonal, same count, same bounding
         box (every edge attained), different drawings.  Public
         conditions are measurement conditions, not uniqueness.
     (c) answer-in-question leak: if the prompt carries the
         encoding of the answer, a copy solver (no knowledge of
         the question's rule) succeeds on every leaked task;
         the same solver fails on a non-leaked task whose
         answer differs.  Leak-freedom is necessary for the
         task to measure anything beyond copying; Python
         rejects leaks unless explicitly allowed and flagged.

  NOT proven here: that the supplied answer is in fact correct
  (caller-asserted premise), that the canonical glyph table is
  injective as implemented (checked pairwise in Python tests;
  here injectivity is the named premise), Python<->Lean
  correspondence, recognisability of glyphs, and anything
  about general intelligence (hH remains empirical).

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms.  Every theorem:
  #print axioms.
-/

namespace CustomQ

/-! ## §1. Finite custom test conversion.

  Questions and answers are abstract types `Q`, `A`; drawings
  are `D`.  The encoding `encode : A → D` is the glyph
  composition; its injectivity is the named premise (Python
  rejects ambiguous encodings at input). -/

variable {Q A D : Type}

/-- Converted finite test: same questions, answers encoded. -/
def convertTest (encode : A → D) (t : List (Q × A)) :
    List (Q × D) :=
  t.map (fun p => (p.1, encode p.2))

theorem convertTest_length (encode : A → D) (t : List (Q × A)) :
    (convertTest encode t).length = t.length := by
  simp [convertTest]
#print axioms convertTest_length

/-- PROVEN: correct-answer set preservation.  Under injective
    encoding, `(q, encode a)` is in the converted test iff
    `(q, a)` was in the original finite test.  No correct
    answer is lost, none is invented, for any finite test. -/
theorem correct_set_preserved {encode : A → D}
    (hinj : Function.Injective encode)
    (t : List (Q × A)) (q : Q) (a : A) :
    (q, encode a) ∈ convertTest encode t ↔ (q, a) ∈ t := by
  constructor
  · intro h
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp h
    have hq : p.1 = q := congrArg Prod.fst heq
    have ha : encode p.2 = encode a := congrArg Prod.snd heq
    have : p = (q, a) := Prod.ext hq (hinj ha)
    rwa [this] at hp
  · intro h
    exact List.mem_map.mpr ⟨(q, a), h, rfl⟩
#print axioms correct_set_preserved

/-- A question has exactly one correct answer in the test. -/
def UniqueAnswer (t : List (Q × A)) (q : Q) (a : A) : Prop :=
  (q, a) ∈ t ∧ ∀ b, (q, b) ∈ t → b = a

/-- PROVEN: exactly one correct answer ⇒ exactly one correct
    drawing.  Semantic uniqueness of the converted task. -/
theorem unique_answer_unique_drawing {encode : A → D}
    (hinj : Function.Injective encode)
    {t : List (Q × A)} {q : Q} {a : A}
    (hu : UniqueAnswer t q a) :
    (q, encode a) ∈ convertTest encode t ∧
    ∀ d, (q, d) ∈ convertTest encode t → d = encode a := by
  constructor
  · exact (correct_set_preserved hinj t q a).mpr hu.1
  · intro d hd
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hd
    have hq : p.1 = q := congrArg Prod.fst heq
    have hd' : encode p.2 = d := congrArg Prod.snd heq
    have hp' : (q, p.2) ∈ t := hq ▸ hp
    rw [hu.2 p.2 hp'] at hd'
    exact hd'.symm
#print axioms unique_answer_unique_drawing

/-- PROVEN (score form): a submitted drawing `d` is a correct
    converted answer for `q` iff `d` encodes some originally
    correct answer.  In particular wrong-perfect (d encodes a
    wrong candidate) is never correct, given injectivity and
    a unique correct answer. -/
theorem drawing_correct_iff {encode : A → D}
    (hinj : Function.Injective encode)
    (t : List (Q × A)) (q : Q) (d : D) :
    (q, d) ∈ convertTest encode t ↔
    ∃ a, (q, a) ∈ t ∧ d = encode a := by
  constructor
  · intro h
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp h
    have hq : p.1 = q := congrArg Prod.fst heq
    have hd : encode p.2 = d := congrArg Prod.snd heq
    exact ⟨p.2, hq ▸ hp, hd.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact (correct_set_preserved hinj t q a).mpr ha
#print axioms drawing_correct_iff

theorem wrong_perfect_not_correct {encode : A → D}
    (hinj : Function.Injective encode)
    {t : List (Q × A)} {q : Q} {a wrong : A}
    (hu : UniqueAnswer t q a) (hne : wrong ≠ a) :
    (q, encode wrong) ∉ convertTest encode t := by
  intro h
  have h2 := (unique_answer_unique_drawing hinj hu).2 _ h
  exact hne (hinj h2)
#print axioms wrong_perfect_not_correct

/-! ## §2. Multi-part answers.

  A part is (answer text, relation).  Conversion encodes each
  part's text and keeps its relation; the joint composition is
  the list of encoded parts in order. -/

structure Part (A R : Type) where
  text : A
  relation : R

def convertParts {R : Type} (encode : A → D)
    (parts : List (Part A R)) : List (Part D R) :=
  parts.map (fun p => ⟨encode p.text, p.relation⟩)

theorem convertParts_length {R : Type} (encode : A → D)
    (parts : List (Part A R)) :
    (convertParts encode parts).length = parts.length := by
  simp [convertParts]
#print axioms convertParts_length

/-- PROVEN: relations are preserved exactly, in order. -/
theorem convertParts_relations {R : Type} (encode : A → D)
    (parts : List (Part A R)) :
    (convertParts encode parts).map Part.relation =
    parts.map Part.relation := by
  simp [convertParts, List.map_map]
#print axioms convertParts_relations

/-- List map injectivity from element injectivity. -/
theorem map_injective {f : A → D} (hf : Function.Injective f) :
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
#print axioms map_injective

/-- PROVEN: joint multi-part encoding is injective under
    injective part encoding: distinct part lists (same
    relations) give distinct joint compositions, so joint
    verification of the whole separates every distinct
    multi-part answer. -/
theorem parts_joint_injective {R : Type} {encode : A → D}
    (hinj : Function.Injective encode)
    {ps qs : List (Part A R)}
    (hrel : ps.map Part.relation = qs.map Part.relation)
    (h : convertParts encode ps = convertParts encode qs) :
    ps = qs := by
  have htexts : ps.map Part.text = qs.map Part.text := by
    have h1 : (convertParts encode ps).map Part.text =
        (convertParts encode qs).map Part.text := by rw [h]
    simp only [convertParts, List.map_map, Function.comp_def] at h1
    apply map_injective hinj
    simp only [List.map_map, Function.comp_def]
    exact h1
  clear h
  induction ps generalizing qs with
  | nil =>
      cases qs with
      | nil => rfl
      | cons q qs => simp at htexts
  | cons p ps ih =>
      cases qs with
      | nil => simp at htexts
      | cons q qs =>
          simp only [List.map_cons, List.cons.injEq] at htexts hrel
          have hpq : p = q := by
            have ht : p.text = q.text := htexts.1
            have hr : p.relation = q.relation := hrel.1
            cases p; cases q; simp_all
          rw [hpq, ih hrel.2 htexts.2]
#print axioms parts_joint_injective

/-- PROVEN (joint correctness): the joint composition equals
    the ideal joint composition iff every part text matches,
    given injective encoding and equal relations.  One wrong
    part makes the whole wrong; no part can compensate. -/
theorem joint_correct_iff_partwise {R : Type} {encode : A → D}
    (hinj : Function.Injective encode)
    {ps qs : List (Part A R)}
    (hrel : ps.map Part.relation = qs.map Part.relation) :
    convertParts encode ps = convertParts encode qs ↔ ps = qs :=
  ⟨fun h => parts_joint_injective hinj hrel h,
   fun h => by rw [h]⟩
#print axioms joint_correct_iff_partwise

/-! ## §3. Uniqueness under private constraints.

  Drawings as cell predicates over a grid list.  Private
  constraints: every ideal-empty cell is empty, and the filled
  count equals the ideal's.  (Count lemmas as in
  SemanticDrawing.lean §2.) -/

theorem countP_le_of_le (f g : Nat → Bool) :
    ∀ l : List Nat,
      (∀ x ∈ l, f x = true → g x = true) →
      l.countP f ≤ l.countP g
  | [], _ => by simp
  | a :: l, hle => by
      have ih := countP_le_of_le f g l
        (fun x hx => hle x (List.mem_cons_of_mem a hx))
      simp only [List.countP_cons]
      by_cases ha : f a = true
      · have hg : g a = true := hle a (by simp) ha
        simp [ha, hg]; omega
      · have haf : f a = false := by
            cases hfa : f a with
            | false => rfl
            | true => exact absurd hfa ha
        simp [haf]; omega
#print axioms countP_le_of_le

theorem countP_eq_of_le (f g : Nat → Bool) :
    ∀ l : List Nat,
      (∀ x ∈ l, f x = true → g x = true) →
      l.countP f = l.countP g →
      ∀ x ∈ l, f x = g x
  | [], _, _, x, hx => by simp at hx
  | a :: l, hle, hcount, x, hx => by
      simp only [List.countP_cons] at hcount
      have hle' : ∀ x ∈ l, f x = true → g x = true :=
        fun x hx => hle x (List.mem_cons_of_mem a hx)
      have htail_le : l.countP f ≤ l.countP g :=
        countP_le_of_le f g l hle'
      have hcount_tail : l.countP f = l.countP g := by
        by_cases ha : f a = true
        · have hg : g a = true := hle a (by simp) ha
          simp [ha, hg] at hcount; omega
        · have haf : f a = false := by
                cases hfa : f a with
                | false => rfl
                | true => exact absurd hfa ha
          by_cases hg : g a = true
          · simp [haf, hg] at hcount; omega
          · have hgf : g a = false := by
                  cases hga : g a with
                  | false => rfl
                  | true => exact absurd hga hg
            simp [haf, hgf] at hcount; exact hcount
      cases hx with
      | head =>
          by_cases ha : f a = true
          · rw [ha, hle a (by simp) ha]
          · have haf : f a = false := by
                    cases hfa : f a with
                    | false => rfl
                    | true => exact absurd hfa ha
            by_cases hg : g a = true
            · simp [haf, hg] at hcount; omega
            · have hgf : g a = false := by
                      cases hga : g a with
                      | false => rfl
                      | true => exact absurd hga hg
              rw [haf, hgf]
      | tail _ hx' =>
          exact countP_eq_of_le f g l hle' hcount_tail x hx'
#print axioms countP_eq_of_le

/-- PROVEN: private constraints (exclusion + exact count) pin
    the ideal cell for cell on the grid.  This is the abstract
    form of the private rule set certified per task by
    propagate.prove_unique; unique=True is issued in Python
    only when that certification passes. -/
theorem private_constraints_unique (ideal d : Nat → Bool)
    (grid : List Nat)
    (hexcl : ∀ x ∈ grid, ideal x = false → d x = false)
    (hcount : grid.countP d = grid.countP ideal) :
    ∀ x ∈ grid, d x = ideal x := by
  apply countP_eq_of_le d ideal grid _ hcount
  intro x hx hdx
  by_cases hi : ideal x = true
  · exact hi
  · have hif : ideal x = false := by
      cases h : ideal x with
      | false => rfl
      | true => exact absurd h hi
    rw [hexcl x hx hif] at hdx
    exact absurd hdx (by simp)
#print axioms private_constraints_unique

/-! ## §4. Refutations. -/

/-- Ambiguous encoding: every answer maps to the same drawing. -/
def ambigEncode (_ : Nat) : List Bool := [true]

/-- REFUTED (a): meaning preservation for arbitrary encodings.
    Answers 0 and 1 are distinct but encode identically; a
    perfectly drawn wrong answer IS the correct ideal, so
    classification cannot separate them and the converted
    correct set collapses two answers into one drawing.
    Injectivity (§1 premise) is necessary; Python rejects
    ambiguous encodings / duplicate candidates at input. -/
theorem ambiguous_encoding_destroys_meaning :
    ambigEncode 0 = ambigEncode 1 ∧ (0 : Nat) ≠ 1 ∧
    convertTest ambigEncode [(0, 0)] =
    convertTest ambigEncode [(0, 1)] := by
  refine ⟨rfl, by decide, rfl⟩
#print axioms ambiguous_encoding_destroys_meaning

/-- Diagonal / anti-diagonal on a 2x2 grid, cells 0 1 / 2 3. -/
def diagA : Nat → Bool := fun x => x == 0 || x == 3
def diagB : Nat → Bool := fun x => x == 1 || x == 2

/-- Bounding box = whole 2x2 grid: every edge (top row,
    bottom row, left column, right column) has a filled cell. -/
def FullBBox (d : Nat → Bool) : Prop :=
  (d 0 = true ∨ d 1 = true) ∧ (d 2 = true ∨ d 3 = true) ∧
  (d 0 = true ∨ d 2 = true) ∧ (d 1 = true ∨ d 3 = true)

/-- REFUTED (b): public conditions alone (exact filled count +
    bounding box + one symbol) do NOT uniquely determine the
    drawing.  Witness: diagonal vs anti-diagonal -- same count
    (2), same full bounding box, different drawings.  Public
    conditions are never claimed as a uniqueness proof. -/
theorem public_count_bbox_not_unique :
    [0, 1, 2, 3].countP diagA = [0, 1, 2, 3].countP diagB ∧
    FullBBox diagA ∧ FullBBox diagB ∧ diagA ≠ diagB := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
  · intro h
    have : diagA 0 = diagB 0 := by rw [h]
    simp [diagA, diagB] at this
#print axioms public_count_bbox_not_unique

/-! ### (c) The leak channel.

  A prompt is abstract; a leak means the prompt carries the
  encoding of the answer, formalised as: the prompt IS the
  encoded answer (the extreme of answer-in-question).  The
  copy solver returns its prompt as the drawing; it knows
  nothing about any question. -/

/-- Copy solver: submit the prompt itself as the drawing. -/
def copySolver {D : Type} (prompt : D) : D := prompt

/-- REFUTED (c), success half: on every leaked task (prompt =
    encode answer), the copy solver is correct -- for every
    question and answer, with no reasoning at all.  A leaked
    task measures copying, not the question's capability. -/
theorem leak_copy_solver_succeeds {encode : A → D}
    (a : A) : copySolver (encode a) = encode a := rfl
#print axioms leak_copy_solver_succeeds

/-- REFUTED (c), separation half: the same copy solver fails
    on a non-leaked task whose prompt is a fixed drawing
    different from the answer's encoding.  Leak-freedom is
    exactly what separates measurement from copying; Python
    rejects answer-in-question unless explicitly allowed and
    flagged (allow_answer_in_question). -/
theorem noleak_copy_solver_fails {encode : A → D}
    (prompt : D) (a : A) (hne : prompt ≠ encode a) :
    copySolver prompt ≠ encode a := hne
#print axioms noleak_copy_solver_fails

/-- Combined leak separation: there exist two tasks with the
    same correct answer, one leaked and one not, on which the
    copy solver succeeds and fails respectively. -/
theorem leak_separation :
    ∃ (encode : Nat → List Bool) (a : Nat)
      (leakedPrompt cleanPrompt : List Bool),
      copySolver leakedPrompt = encode a ∧
      copySolver cleanPrompt ≠ encode a := by
  refine ⟨fun n => [n == 0], 0, [true], [false], rfl, ?_⟩
  decide
#print axioms leak_separation

end CustomQ
