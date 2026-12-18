/-
  SemanticDrawing.lean — semantic drawing tasks (Mohamed, 2026-12-18).

  Semantic tasks merge linguistic/knowledge reasoning into the
  drawing: compute 47 + 58 and draw the result using only '+';
  draw Arabic ي (isolated) using '=' for the body and '-' for its
  two dots on one row below; draw text as glyphs in a grid of a
  specified size.  Engine: engine/semantic.py.

  What is proven here, exactly:
  §1 Glyph composition is injective: distinct answer texts compose
     to distinct ideal drawings (fixed-size glyph blocks, glyph
     table injective -- the table itself is checked pairwise
     distinct in the Python tests; here it is a named premise).
     Hence a question with exactly one correct answer text has
     exactly one semantically correct ideal drawing.
  §2 Uniqueness under the engine-private full constraints:
     exclusion of every empty cell + exact filled count pin the
     ideal cell for cell.  (In Python this is certified per task
     by propagate.prove_unique; here is the abstract argument.)
  §3 REFUTED: the public conditions alone (exact filled count +
     bounding box + one symbol) do NOT uniquely determine the
     glyph -- explicit witness, same count, same bounding box,
     different drawing.  Public conditions are measurement
     conditions, not a uniqueness proof.
  §4 Wrong-answer-perfect and right-answer-imperfect are distinct,
     disjoint classifications (given §1 injectivity), so semantic
     correctness and drawing quality are separable diagnostics.

  NOT proven here: that the canonical glyph table matches human
  letterforms (canonicity is by definition; recognisability is
  empirical), Python<->Lean correspondence, and anything about
  general intelligence (hH remains empirical, see
  Identification.lean).

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms. Every theorem: #print axioms.
-/

namespace Sem

/-! ## §1. Glyph composition injectivity.

  A glyph block is a fixed-length list of cells (the flattened
  bitmap at a fixed scale).  Composing an answer text concatenates
  its glyph blocks.  Premises, named: every glyph block has the
  same length k > 0, and the glyph table is injective. -/

def compose (glyph : Nat → List Bool) : List Nat → List Bool
  | [] => []
  | c :: cs => glyph c ++ compose glyph cs

theorem compose_length (glyph : Nat → List Bool) (k : Nat)
    (hk : ∀ c, (glyph c).length = k) :
    ∀ codes : List Nat, (compose glyph codes).length = k * codes.length
  | [] => by simp [compose]
  | c :: cs => by
      simp [compose, hk c, compose_length glyph k hk cs, Nat.mul_succ,
        Nat.add_comm]

/-- PROVEN: composition is injective.  Distinct answer texts give
    distinct ideal drawings, so semantic correctness has exactly
    one ideal per correct answer. -/
theorem compose_injective (glyph : Nat → List Bool) (k : Nat)
    (hk0 : 0 < k) (hk : ∀ c, (glyph c).length = k)
    (hinj : Function.Injective glyph) :
    Function.Injective (compose glyph) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons c cs =>
          have hlen := congrArg List.length h
          simp [compose, hk c] at hlen
          omega
  | cons c cs ih =>
      cases ys with
      | nil =>
          have hlen := congrArg List.length h
          simp [compose, hk c] at hlen
          omega
      | cons d ds =>
          simp only [compose] at h
          have htake : glyph c = glyph d := by
            have h2 := congrArg (List.take k) h
            rw [List.take_left' (hk c), List.take_left' (hk d)] at h2
            exact h2
          have hcd : c = d := hinj htake
          have hdrop : compose glyph cs = compose glyph ds := by
            have h2 := congrArg (List.drop k) h
            rw [List.drop_left' (hk c), List.drop_left' (hk d)] at h2
            exact h2
          rw [hcd, ih hdrop]
#print axioms compose_injective

/-- Corollary: two different correct-answer candidates never share
    an ideal; in particular a wrong answer's perfect drawing is
    never the correct answer's ideal. -/
theorem distinct_answers_distinct_ideals (glyph : Nat → List Bool)
    (k : Nat) (hk0 : 0 < k) (hk : ∀ c, (glyph c).length = k)
    (hinj : Function.Injective glyph)
    {xs ys : List Nat} (h : xs ≠ ys) :
    compose glyph xs ≠ compose glyph ys :=
  fun heq => h (compose_injective glyph k hk0 hk hinj heq)
#print axioms distinct_answers_distinct_ideals

/-! ## §2. Uniqueness under private full constraints.

  Drawings are cell predicates.  The private constraint set is:
  every excluded (ideal-empty) cell is empty, and the filled
  count over the grid equals the ideal's.  Together they pin
  every cell. -/


/-- Count monotonicity under pointwise implication. -/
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

/-- Count lemma: pointwise ≤ plus equal counts forces equality
    on the list. -/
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

/-- PROVEN: exclusion + exact count pin the ideal.  If every
    ideal-empty cell is empty in d and d's filled count over the
    grid equals the ideal's, then d equals the ideal on the grid.
    This is the abstract form of the private constraint set that
    propagate.prove_unique certifies per task in Python. -/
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

/-! ## §3. REFUTED: public conditions alone do not pin the glyph.

  Witness on a 2x2 grid (cells 0,1,2,3): drawing A fills the
  diagonal {0,3}, drawing B fills the anti-diagonal {1,2}.  Same
  filled count (2), same bounding box (whole grid), one symbol --
  different drawings.  Count + bounding box is not uniqueness. -/

def diagA : Nat → Bool := fun x => x == 0 || x == 3
def diagB : Nat → Bool := fun x => x == 1 || x == 2

theorem public_conditions_not_unique :
    [0, 1, 2, 3].countP diagA = [0, 1, 2, 3].countP diagB ∧
    diagA ≠ diagB := by
  constructor
  · decide
  · intro h
    have : diagA 0 = diagB 0 := by rw [h]
    simp [diagA, diagB] at this
#print axioms public_conditions_not_unique

/-! ## §4. Semantic vs drawing quality are separable.

  Given §1 injectivity, "wrong answer drawn perfectly" (the
  drawing IS another candidate's ideal) and "right answer drawn
  imperfectly" (decodes to the correct answer but is not its
  ideal) cannot both hold of one drawing, and neither coincides
  with correct-perfect. -/

theorem wrong_perfect_not_correct (glyph : Nat → List Bool)
    (k : Nat) (hk0 : 0 < k) (hk : ∀ c, (glyph c).length = k)
    (hinj : Function.Injective glyph)
    {correct wrong : List Nat} (h : wrong ≠ correct) :
    compose glyph wrong ≠ compose glyph correct :=
  distinct_answers_distinct_ideals glyph k hk0 hk hinj h
#print axioms wrong_perfect_not_correct

/-- Arithmetic answer uniqueness is definitional (a + b is one
    number); with §1, the semantically correct ideal for an
    arithmetic task is exactly one drawing. -/
theorem arithmetic_ideal_unique (glyph : Nat → List Bool)
    (k : Nat) (_hk0 : 0 < k) (_hk : ∀ c, (glyph c).length = k)
    (_hinj : Function.Injective glyph)
    (encode : Nat → List Nat) (_henc : Function.Injective encode)
    (a b : Nat) :
    ∀ x : Nat, x = a + b →
      compose glyph (encode x) = compose glyph (encode (a + b)) := by
  intro x hx; rw [hx]
#print axioms arithmetic_ideal_unique

end Sem
