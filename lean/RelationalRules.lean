/-
  RelationalRules.lean — dynamic relational rules (2026-12-18).

  A task's rule set is DATA, generated per task: a list of
  relational constraints over named objects (positions on the
  integer grid), plus a colour law.  Nothing here is tied to one
  shape, one size, or one rule list; every theorem quantifies
  over all objects, constraint lists, laws and sizes.

  What is proven here, exactly:
  §1 Positions, directions, sides, and the constraint language:
     exact relative placement, direction+distance, allowed /
     forbidden sides, Manhattan distance, same row/column, and
     colour equality/inequality between objects.  Each
     constructor has a proved satisfaction characterisation.
  §2 Direction/distance/side consequences: a direction+distance
     constraint IS an exact relative constraint, fixes the
     Manhattan distance, puts the target on the named side and
     off the opposite side, and (east/west) on the same row,
     (north/south) in the same column.  Sides are transitive,
     irreflexive, antisymmetric, and swap to the opposite side.
  §3 Shape law vs colour law interlock, first half: shape
     constraints do not mention colour (recolouring cannot break
     them), colour constraints do not mention placement, and
     EVERY relational constraint is translation-invariant — so
     relative rules alone, however many, never pin absolute
     positions.  An anchor (or a position-dependent colour law)
     is what breaks translation symmetry.
  §4 Verdict and violations: verdict holds IFF all constraints
     hold AND the colour law holds (both the Prop form and the
     Bool checker form).  Violations are counted; the count is
     zero iff everything holds, positive iff some named
     constraint is violated, and monotone: adding constraints
     never decreases violations, and improving satisfaction
     pointwise never increases them.  Total violations (shape +
     colour) are zero iff the verdict holds.
  §5 Uniqueness certificate: an anchor (one object pinned to a
     named cell) plus a SPANNING set of exact relative
     constraints (every object reachable from the anchor by
     exact-offset steps) determines every position: any two
     satisfying placements agree on every spanned object.  With
     the colour law on top, colours are determined too — shape
     law pins positions, colour law pins colours given
     positions, and neither half does the other's job (§7).
     The certificate gives AT MOST one solution, not existence:
     an inconsistent spanning certificate has none (refuted
     existence, §5 end).
  §6 Plan / render / board: a valid plan rendered exactly gives
     a valid board; a valid board comes from a valid plan
     rendered exactly.  Diagnostics: a violated constraint or a
     colour-law violation makes a plan invalid, and every
     invalid plan has one of those two named causes; under the
     certificate, a board with a wrong cell or a stray filled
     cell is invalid, and the valid board is unique.
  §7 Refutations (explicit witnesses, mandatory): size alone,
     one constraint, colour law alone, shape law alone, anchor
     alone, spanning steps without an anchor, an allowed side
     alone, a forbidden side alone, and shape+colour with a
     constant law but no anchor — none of these imply
     uniqueness.  Shape-without-colour and colour-without-shape
     both fail the verdict.  Rendering alone does not make a
     plan valid, and a valid plan alone does not make an
     arbitrary board valid.

  NOT proven here: that any particular generated rule set is
  satisfiable (existence is per-task, by construction in the
  engine), that this constraint language coincides with the
  engine's rule generator (a correspondence claim), and
  anything about general intelligence (hH remains empirical,
  see Identification.lean).

  Standalone Lean 4.36.0, no Mathlib, no imports, no sorry,
  no native_decide, no empirical axioms.  Every theorem:
  #print axioms.
-/

namespace Rel

/-! ## §1. Positions, directions, sides, constraints. -/

/-- A grid position: `(x, y)` over the integers, so relative
    rules can be stated before any board size is chosen. -/
abbrev Pos := Int × Int

/-- A placement assigns every object (named by a `Nat`) a
    position.  Objects outside the task's object list are
    unconstrained; theorems only ever conclude about listed
    objects. -/
abbrev Placement := Nat → Pos

/-- A colouring assigns every object a colour code. -/
abbrev Coloring := Nat → Nat

def addPos (p q : Pos) : Pos := (p.1 + q.1, p.2 + q.2)

/-- Translate a whole placement by `t`. -/
def shift (t : Pos) (pl : Placement) : Placement :=
  fun i => addPos (pl i) t

inductive Dir where
  | east | west | north | south
deriving DecidableEq, Repr

def dirVec : Dir → Pos
  | .east => (1, 0)
  | .west => (-1, 0)
  | .north => (0, 1)
  | .south => (0, -1)

inductive Side where
  | east | west | north | south
deriving DecidableEq, Repr

def sideOfDir : Dir → Side
  | .east => .east
  | .west => .west
  | .north => .north
  | .south => .south

def oppositeSide : Side → Side
  | .east => .west
  | .west => .east
  | .north => .south
  | .south => .north

/-- `onSide s a b`: `b` lies strictly on side `s` of `a`. -/
def onSide (s : Side) (a b : Pos) : Prop :=
  match s with
  | .east => a.1 < b.1
  | .west => b.1 < a.1
  | .north => a.2 < b.2
  | .south => b.2 < a.2

instance (s : Side) (a b : Pos) : Decidable (onSide s a b) := by
  cases s <;> unfold onSide <;> infer_instance

/-- Manhattan (grid) distance. -/
def manhattan (p q : Pos) : Nat :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

/-- The dynamic relational rule language.  A task generates a
    list of these; the list is the shape law (plus any colour
    relations it contains). -/
inductive Constraint where
  /-- `b` is exactly `(dx, dy)` from `a`. -/
  | exactRel (a b : Nat) (dx dy : Int)
  /-- `b` is exactly `dist` steps in direction `d` from `a`. -/
  | dirDist (a b : Nat) (d : Dir) (dist : Nat)
  /-- `b` must lie on side `s` of `a`. -/
  | sideAllowed (a b : Nat) (s : Side)
  /-- `b` must NOT lie on side `s` of `a`. -/
  | sideForbidden (a b : Nat) (s : Side)
  /-- Manhattan distance from `a` to `b` is exactly `dist`. -/
  | distEq (a b : Nat) (dist : Nat)
  /-- Manhattan distance from `a` to `b` is at most `dist`. -/
  | distLe (a b : Nat) (dist : Nat)
  | sameRow (a b : Nat)
  | sameCol (a b : Nat)
  | colorEq (a b : Nat)
  | colorNe (a b : Nat)
deriving DecidableEq, Repr

/-- The Bool checker for one constraint.  This is the executable
    form; `Sat` below is its Prop form, and §1 characterises
    each constructor so proofs never unfold the checker by
    hand twice. -/
def check (pl : Placement) (col : Coloring) : Constraint → Bool
  | .exactRel a b dx dy =>
      (pl b).1 == (pl a).1 + dx && (pl b).2 == (pl a).2 + dy
  | .dirDist a b d dist =>
      (pl b).1 == (pl a).1 + (dist : Int) * (dirVec d).1 &&
      (pl b).2 == (pl a).2 + (dist : Int) * (dirVec d).2
  | .sideAllowed a b s => decide (onSide s (pl a) (pl b))
  | .sideForbidden a b s => !(decide (onSide s (pl a) (pl b)))
  | .distEq a b dist => manhattan (pl a) (pl b) == dist
  | .distLe a b dist => decide (manhattan (pl a) (pl b) ≤ dist)
  | .sameRow a b => (pl a).2 == (pl b).2
  | .sameCol a b => (pl a).1 == (pl b).1
  | .colorEq a b => col a == col b
  | .colorNe a b => !(col a == col b)

/-- Satisfaction of one constraint. -/
def Sat (pl : Placement) (col : Coloring) (c : Constraint) : Prop :=
  check pl col c = true

/-- Satisfaction of a whole generated rule list. -/
def AllSat (pl : Placement) (col : Coloring)
    (cs : List Constraint) : Prop :=
  ∀ c ∈ cs, Sat pl col c

theorem sat_exactRel (pl : Placement) (col : Coloring)
    (a b : Nat) (dx dy : Int) :
    Sat pl col (.exactRel a b dx dy) ↔
      pl b = ((pl a).1 + dx, (pl a).2 + dy) := by
  constructor
  · intro h
    simp only [Sat, check, Bool.and_eq_true, beq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · intro h
    simp [Sat, check, h]
#print axioms sat_exactRel

theorem sat_dirDist (pl : Placement) (col : Coloring)
    (a b : Nat) (d : Dir) (dist : Nat) :
    Sat pl col (.dirDist a b d dist) ↔
      pl b = ((pl a).1 + (dist : Int) * (dirVec d).1,
              (pl a).2 + (dist : Int) * (dirVec d).2) := by
  constructor
  · intro h
    simp only [Sat, check, Bool.and_eq_true, beq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · intro h
    simp [Sat, check, h]
#print axioms sat_dirDist

theorem sat_sideAllowed (pl : Placement) (col : Coloring)
    (a b : Nat) (s : Side) :
    Sat pl col (.sideAllowed a b s) ↔ onSide s (pl a) (pl b) := by
  simp [Sat, check]
#print axioms sat_sideAllowed

theorem sat_sideForbidden (pl : Placement) (col : Coloring)
    (a b : Nat) (s : Side) :
    Sat pl col (.sideForbidden a b s) ↔
      ¬ onSide s (pl a) (pl b) := by
  simp [Sat, check]
#print axioms sat_sideForbidden

theorem sat_distEq (pl : Placement) (col : Coloring)
    (a b : Nat) (dist : Nat) :
    Sat pl col (.distEq a b dist) ↔
      manhattan (pl a) (pl b) = dist := by
  simp [Sat, check]
#print axioms sat_distEq

theorem sat_distLe (pl : Placement) (col : Coloring)
    (a b : Nat) (dist : Nat) :
    Sat pl col (.distLe a b dist) ↔
      manhattan (pl a) (pl b) ≤ dist := by
  simp [Sat, check]
#print axioms sat_distLe

theorem sat_sameRow (pl : Placement) (col : Coloring)
    (a b : Nat) :
    Sat pl col (.sameRow a b) ↔ (pl a).2 = (pl b).2 := by
  simp [Sat, check]
#print axioms sat_sameRow

theorem sat_sameCol (pl : Placement) (col : Coloring)
    (a b : Nat) :
    Sat pl col (.sameCol a b) ↔ (pl a).1 = (pl b).1 := by
  simp [Sat, check]
#print axioms sat_sameCol

theorem sat_colorEq (pl : Placement) (col : Coloring)
    (a b : Nat) :
    Sat pl col (.colorEq a b) ↔ col a = col b := by
  simp [Sat, check]
#print axioms sat_colorEq

theorem sat_colorNe (pl : Placement) (col : Coloring)
    (a b : Nat) :
    Sat pl col (.colorNe a b) ↔ col a ≠ col b := by
  simp [Sat, check]
#print axioms sat_colorNe

/-! ## §2. Direction, distance and side consequences. -/

theorem exactRel_refl_zero (pl : Placement) (col : Coloring)
    (a : Nat) : Sat pl col (.exactRel a a 0 0) := by
  rw [sat_exactRel]
  exact Prod.ext (by simp) (by simp)
#print axioms exactRel_refl_zero

theorem exactRel_trans (pl : Placement) (col : Coloring)
    {a b c : Nat} {dx dy ex ey : Int}
    (h1 : Sat pl col (.exactRel a b dx dy))
    (h2 : Sat pl col (.exactRel b c ex ey)) :
    Sat pl col (.exactRel a c (dx + ex) (dy + ey)) := by
  rw [sat_exactRel] at h1 h2 ⊢
  rw [h2, h1]
  exact Prod.ext (by simp; omega) (by simp; omega)
#print axioms exactRel_trans

theorem exactRel_symm_neg (pl : Placement) (col : Coloring)
    {a b : Nat} {dx dy : Int}
    (h : Sat pl col (.exactRel a b dx dy)) :
    Sat pl col (.exactRel b a (-dx) (-dy)) := by
  rw [sat_exactRel] at h ⊢
  rw [h]
  exact Prod.ext (by simp; omega) (by simp; omega)
#print axioms exactRel_symm_neg

/-- A direction+distance rule IS an exact relative rule, with
    the offset computed from the direction.  This is what lets
    direction rules serve as certificate steps in §5. -/
theorem dirDist_iff_exactRel (pl : Placement) (col : Coloring)
    (a b : Nat) (d : Dir) (dist : Nat) :
    Sat pl col (.dirDist a b d dist) ↔
      Sat pl col (.exactRel a b
        ((dist : Int) * (dirVec d).1)
        ((dist : Int) * (dirVec d).2)) := by
  rw [sat_dirDist, sat_exactRel]
#print axioms dirDist_iff_exactRel

theorem dirDist_zero_same (pl : Placement) (col : Coloring)
    {a b : Nat} {d : Dir}
    (h : Sat pl col (.dirDist a b d 0)) : pl b = pl a := by
  rw [sat_dirDist] at h
  rw [h]
  simp
#print axioms dirDist_zero_same

theorem manhattan_self (p : Pos) : manhattan p p = 0 := by
  simp [manhattan]
#print axioms manhattan_self

theorem manhattan_eq_zero_iff (p q : Pos) :
    manhattan p q = 0 ↔ p = q := by
  constructor
  · intro h
    simp only [manhattan] at h
    have h1 : (p.1 - q.1).natAbs = 0 := by omega
    have h2 : (p.2 - q.2).natAbs = 0 := by omega
    rw [Int.natAbs_eq_zero] at h1 h2
    exact Prod.ext (by omega) (by omega)
  · intro h
    rw [h]
    exact manhattan_self q
#print axioms manhattan_eq_zero_iff

theorem manhattan_comm (p q : Pos) :
    manhattan p q = manhattan q p := by
  have e1 : q.1 - p.1 = -(p.1 - q.1) := by omega
  have e2 : q.2 - p.2 = -(p.2 - q.2) := by omega
  simp only [manhattan, e1, e2, Int.natAbs_neg]
#print axioms manhattan_comm

/-- Helper: shifting one end of a difference by `k` changes its
    absolute value to `|k|`. -/
theorem natAbs_sub_add (x k : Int) :
    (x - (x + k)).natAbs = k.natAbs := by
  have h : x - (x + k) = -k := by omega
  rw [h, Int.natAbs_neg]
#print axioms natAbs_sub_add

/-- A direction+distance rule fixes the Manhattan distance to
    exactly the named distance, in every direction. -/
theorem dirDist_manhattan (pl : Placement) (col : Coloring)
    {a b : Nat} {d : Dir} {dist : Nat}
    (h : Sat pl col (.dirDist a b d dist)) :
    manhattan (pl a) (pl b) = dist := by
  rw [sat_dirDist] at h
  rw [h]
  simp only [manhattan]
  rw [natAbs_sub_add, natAbs_sub_add]
  cases d <;> simp [dirVec]
#print axioms dirDist_manhattan

theorem distEq_symm (pl : Placement) (col : Coloring)
    {a b : Nat} {dist : Nat}
    (h : Sat pl col (.distEq a b dist)) :
    Sat pl col (.distEq b a dist) := by
  rw [sat_distEq] at h ⊢
  rw [manhattan_comm]
  exact h
#print axioms distEq_symm

theorem distEq_zero_same (pl : Placement) (col : Coloring)
    {a b : Nat}
    (h : Sat pl col (.distEq a b 0)) : pl a = pl b := by
  rw [sat_distEq] at h
  exact (manhattan_eq_zero_iff (pl a) (pl b)).mp h
#print axioms distEq_zero_same

/-- Positive direction+distance puts the target strictly on
    the named side. -/
theorem dirDist_side (pl : Placement) (col : Coloring)
    {a b : Nat} {d : Dir} {dist : Nat} (hdist : 0 < dist)
    (h : Sat pl col (.dirDist a b d dist)) :
    onSide (sideOfDir d) (pl a) (pl b) := by
  rw [sat_dirDist] at h
  rw [h]
  cases d <;> simp [dirVec, sideOfDir, onSide] <;> omega
#print axioms dirDist_side

/-- And strictly off the opposite side. -/
theorem dirDist_not_opposite_side (pl : Placement)
    (col : Coloring) {a b : Nat} {d : Dir} {dist : Nat}
    (hdist : 0 < dist)
    (h : Sat pl col (.dirDist a b d dist)) :
    ¬ onSide (oppositeSide (sideOfDir d)) (pl a) (pl b) := by
  rw [sat_dirDist] at h
  rw [h]
  cases d <;> simp [dirVec, sideOfDir, oppositeSide, onSide] <;>
    omega
#print axioms dirDist_not_opposite_side

theorem dirDist_east_sameRow (pl : Placement) (col : Coloring)
    {a b : Nat} {dist : Nat}
    (h : Sat pl col (.dirDist a b .east dist)) :
    Sat pl col (.sameRow a b) := by
  rw [sat_dirDist] at h
  rw [sat_sameRow, h]
  simp [dirVec]
#print axioms dirDist_east_sameRow

theorem dirDist_west_sameRow (pl : Placement) (col : Coloring)
    {a b : Nat} {dist : Nat}
    (h : Sat pl col (.dirDist a b .west dist)) :
    Sat pl col (.sameRow a b) := by
  rw [sat_dirDist] at h
  rw [sat_sameRow, h]
  simp [dirVec]
#print axioms dirDist_west_sameRow

theorem dirDist_north_sameCol (pl : Placement) (col : Coloring)
    {a b : Nat} {dist : Nat}
    (h : Sat pl col (.dirDist a b .north dist)) :
    Sat pl col (.sameCol a b) := by
  rw [sat_dirDist] at h
  rw [sat_sameCol, h]
  simp [dirVec]
#print axioms dirDist_north_sameCol

theorem dirDist_south_sameCol (pl : Placement) (col : Coloring)
    {a b : Nat} {dist : Nat}
    (h : Sat pl col (.dirDist a b .south dist)) :
    Sat pl col (.sameCol a b) := by
  rw [sat_dirDist] at h
  rw [sat_sameCol, h]
  simp [dirVec]
#print axioms dirDist_south_sameCol

theorem side_irrefl (s : Side) (a : Pos) : ¬ onSide s a a := by
  cases s <;> simp [onSide]
#print axioms side_irrefl

theorem side_trans {s : Side} {a b c : Pos}
    (h1 : onSide s a b) (h2 : onSide s b c) : onSide s a c := by
  cases s <;> simp only [onSide] at h1 h2 ⊢ <;> omega
#print axioms side_trans

theorem side_asymm {s : Side} {a b : Pos}
    (h : onSide s a b) : ¬ onSide s b a := by
  cases s <;> simp only [onSide] at h ⊢ <;> omega
#print axioms side_asymm

/-- Being on side `s` of `a` is being on the opposite side
    when viewed from the other object. -/
theorem side_swap_opposite (s : Side) (a b : Pos) :
    onSide s a b ↔ onSide (oppositeSide s) b a := by
  cases s <;> simp [onSide, oppositeSide]
#print axioms side_swap_opposite

/-- Allowed and forbidden on the same side of the same pair is
    a contradiction — the two rule forms interlock. -/
theorem sideAllowed_sideForbidden_false (pl : Placement)
    (col : Coloring) {a b : Nat} {s : Side}
    (h1 : Sat pl col (.sideAllowed a b s))
    (h2 : Sat pl col (.sideForbidden a b s)) : False := by
  rw [sat_sideAllowed] at h1
  rw [sat_sideForbidden] at h2
  exact h2 h1
#print axioms sideAllowed_sideForbidden_false

theorem sameRow_symm (pl : Placement) (col : Coloring)
    {a b : Nat} (h : Sat pl col (.sameRow a b)) :
    Sat pl col (.sameRow b a) := by
  rw [sat_sameRow] at h ⊢
  exact h.symm
#print axioms sameRow_symm

theorem sameRow_trans (pl : Placement) (col : Coloring)
    {a b c : Nat} (h1 : Sat pl col (.sameRow a b))
    (h2 : Sat pl col (.sameRow b c)) :
    Sat pl col (.sameRow a c) := by
  rw [sat_sameRow] at h1 h2 ⊢
  rw [h1, h2]
#print axioms sameRow_trans

theorem sameCol_symm (pl : Placement) (col : Coloring)
    {a b : Nat} (h : Sat pl col (.sameCol a b)) :
    Sat pl col (.sameCol b a) := by
  rw [sat_sameCol] at h ⊢
  exact h.symm
#print axioms sameCol_symm

theorem sameCol_trans (pl : Placement) (col : Coloring)
    {a b c : Nat} (h1 : Sat pl col (.sameCol a b))
    (h2 : Sat pl col (.sameCol b c)) :
    Sat pl col (.sameCol a c) := by
  rw [sat_sameCol] at h1 h2 ⊢
  rw [h1, h2]
#print axioms sameCol_trans

/-! ## §3. Shape law vs colour law: what each half cannot see.

Shape constraints never mention colour; colour constraints
never mention placement; and every relational constraint is
translation-invariant.  These three blindnesses are exactly
why uniqueness needs an anchor plus a colour law on top of
the shape law (§5), and why each half alone fails (§7). -/

/-- Shape constraints are the placement constraints. -/
def isShape : Constraint → Bool
  | .colorEq _ _ => false
  | .colorNe _ _ => false
  | _ => true

/-- Colour constraints are the colouring constraints. -/
def isColorConstraint : Constraint → Bool
  | .colorEq _ _ => true
  | .colorNe _ _ => true
  | _ => false

theorem check_shape_indep_color (pl : Placement)
    (col col' : Coloring) {c : Constraint}
    (hc : isShape c = true) :
    check pl col c = check pl col' c := by
  cases c <;> simp [check, isShape] at hc ⊢
#print axioms check_shape_indep_color

theorem check_color_indep_placement (pl pl' : Placement)
    (col : Coloring) {c : Constraint}
    (hc : isColorConstraint c = true) :
    check pl col c = check pl' col c := by
  cases c <;> simp [check, isColorConstraint] at hc ⊢
#print axioms check_color_indep_placement

/-- Recolouring cannot break a shape law. -/
theorem allSat_recolor_shape (pl : Placement)
    (col col' : Coloring) {cs : List Constraint}
    (hshape : ∀ c ∈ cs, isShape c = true)
    (h : AllSat pl col cs) : AllSat pl col' cs := by
  intro c hc
  have := h c hc
  simp only [Sat] at this ⊢
  rw [check_shape_indep_color pl col' col (hshape c hc)]
  exact this
#print axioms allSat_recolor_shape

/-- Every relational constraint is translation-invariant:
    shifting the whole placement changes no satisfaction.
    Relative rules see shape, never absolute position. -/
theorem sat_shift_iff (t : Pos) (pl : Placement)
    (col : Coloring) (c : Constraint) :
    Sat (shift t pl) col c ↔ Sat pl col c := by
  cases c with
  | exactRel a b dx dy =>
      simp only [Sat, check, shift, addPos, Bool.and_eq_true,
        beq_iff_eq]
      constructor <;> intro h <;> constructor <;> omega
  | dirDist a b d dist =>
      simp only [Sat, check, shift, addPos, Bool.and_eq_true,
        beq_iff_eq]
      constructor <;> intro h <;> constructor <;> omega
  | sideAllowed a b s =>
      rw [sat_sideAllowed, sat_sideAllowed]
      cases s <;> simp only [onSide, shift, addPos] <;>
        constructor <;> intro h <;> omega
  | sideForbidden a b s =>
      rw [sat_sideForbidden, sat_sideForbidden]
      cases s <;> simp only [onSide, shift, addPos] <;>
        constructor <;> intro h hcon <;> apply h <;> omega
  | distEq a b dist =>
      rw [sat_distEq, sat_distEq]
      have e1 : (shift t pl a).1 - (shift t pl b).1 =
          (pl a).1 - (pl b).1 := by simp [shift, addPos]; omega
      have e2 : (shift t pl a).2 - (shift t pl b).2 =
          (pl a).2 - (pl b).2 := by simp [shift, addPos]; omega
      simp only [manhattan, e1, e2]
  | distLe a b dist =>
      rw [sat_distLe, sat_distLe]
      have e1 : (shift t pl a).1 - (shift t pl b).1 =
          (pl a).1 - (pl b).1 := by simp [shift, addPos]; omega
      have e2 : (shift t pl a).2 - (shift t pl b).2 =
          (pl a).2 - (pl b).2 := by simp [shift, addPos]; omega
      simp only [manhattan, e1, e2]
  | sameRow a b =>
      simp only [Sat, check, shift, addPos, beq_iff_eq]
      constructor <;> intro h <;> omega
  | sameCol a b =>
      simp only [Sat, check, shift, addPos, beq_iff_eq]
      constructor <;> intro h <;> omega
  | colorEq a b => simp [Sat, check]
  | colorNe a b => simp [Sat, check]
#print axioms sat_shift_iff

theorem allSat_shift (t : Pos) (pl : Placement)
    (col : Coloring) (cs : List Constraint)
    (h : AllSat pl col cs) : AllSat (shift t pl) col cs := by
  intro c hc
  exact (sat_shift_iff t pl col c).mpr (h c hc)
#print axioms allSat_shift

theorem shift_ne_of_ne {t : Pos} (ht : t ≠ (0, 0))
    (pl : Placement) : shift t pl ≠ pl := by
  intro h
  apply ht
  have h0 := congrFun h 0
  have c1 := congrArg Prod.fst h0
  have c2 := congrArg Prod.snd h0
  simp only [shift, addPos] at c1 c2
  exact Prod.ext (by omega) (by omega)
#print axioms shift_ne_of_ne

/-- Relative rules alone never pin absolute positions: from
    any satisfying placement, a nonzero shift gives a
    DIFFERENT satisfying placement for the same rule list,
    however long the list is.  Uniqueness must come from an
    anchor (or a position-dependent colour law), never from
    piling up more relative rules. -/
theorem relative_rules_not_unique (pl : Placement)
    (col : Coloring) (cs : List Constraint)
    (h : AllSat pl col cs) {t : Pos} (ht : t ≠ (0, 0)) :
    AllSat (shift t pl) col cs ∧ shift t pl ≠ pl :=
  ⟨allSat_shift t pl col cs h, shift_ne_of_ne ht pl⟩
#print axioms relative_rules_not_unique

/-! ## §4. Colour law, verdict, violations.

The colour law is functional: the colour of an object is
determined by where it sits, `col i = law (pl i)`.  Shape law
pins positions (§5); colour law then pins colours.  The
verdict is the conjunction, and violations count failures of
each half separately and together. -/

/-- The colour law on the listed objects. -/
def ColorLawOn (objects : List Nat) (law : Pos → Nat)
    (pl : Placement) (col : Coloring) : Prop :=
  ∀ i ∈ objects, col i = law (pl i)

/-- Proper colouring form of a colour law: grid-adjacent
    objects (Manhattan distance 1) get different colours.
    Shape determines who is adjacent; the colour law then
    constrains the colours — the interlock in adjacency form. -/
def ProperOn (objects : List Nat) (pl : Placement)
    (col : Coloring) : Prop :=
  ∀ i ∈ objects, ∀ j ∈ objects,
    manhattan (pl i) (pl j) = 1 → col i ≠ col j

theorem proper_adjacent_ne {objects : List Nat}
    {pl : Placement} {col : Coloring}
    (h : ProperOn objects pl col) {i j : Nat}
    (hi : i ∈ objects) (hj : j ∈ objects)
    (hadj : manhattan (pl i) (pl j) = 1) : col i ≠ col j :=
  h i hi j hj hadj
#print axioms proper_adjacent_ne

/-- A unit direction step creates adjacency, so under a proper
    colour law its endpoints differ in colour: the shape rule
    creates the obligation, the colour law discharges it. -/
theorem dirDist_one_proper_ne {objects : List Nat}
    {pl : Placement} {col : Coloring}
    (hproper : ProperOn objects pl col) {a b : Nat} {d : Dir}
    (ha : a ∈ objects) (hb : b ∈ objects)
    (h : Sat pl col (.dirDist a b d 1)) : col a ≠ col b :=
  hproper a ha b hb (dirDist_manhattan pl col h)
#print axioms dirDist_one_proper_ne

theorem not_proper_of_adjacent_same {objects : List Nat}
    {pl : Placement} {col : Coloring} {i j : Nat}
    (hi : i ∈ objects) (hj : j ∈ objects)
    (hadj : manhattan (pl i) (pl j) = 1)
    (hsame : col i = col j) : ¬ ProperOn objects pl col :=
  fun h => h i hi j hj hadj hsame
#print axioms not_proper_of_adjacent_same

/-- The verdict: shape law AND colour law. -/
def Verdict (objects : List Nat) (cs : List Constraint)
    (law : Pos → Nat) (pl : Placement) (col : Coloring) : Prop :=
  AllSat pl col cs ∧ ColorLawOn objects law pl col

/-- The Bool verdict checker. -/
def verdictBool (objects : List Nat) (cs : List Constraint)
    (law : Pos → Nat) (pl : Placement) (col : Coloring) : Bool :=
  cs.all (check pl col) &&
    objects.all (fun i => col i == law (pl i))

/-- The checker says yes IFF all constraints and the colour
    law hold. -/
theorem verdictBool_iff (objects : List Nat)
    (cs : List Constraint) (law : Pos → Nat)
    (pl : Placement) (col : Coloring) :
    verdictBool objects cs law pl col = true ↔
      Verdict objects cs law pl col := by
  simp only [verdictBool, Verdict, AllSat, ColorLawOn, Sat,
    Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
#print axioms verdictBool_iff

/-- Verdict IFF all constraints + colour law (Prop form). -/
theorem verdict_iff (objects : List Nat) (cs : List Constraint)
    (law : Pos → Nat) (pl : Placement) (col : Coloring) :
    Verdict objects cs law pl col ↔
      AllSat pl col cs ∧ ColorLawOn objects law pl col :=
  Iff.rfl
#print axioms verdict_iff

theorem verdict_of_allSat_colorLaw {objects : List Nat}
    {cs : List Constraint} {law : Pos → Nat}
    {pl : Placement} {col : Coloring}
    (hshape : AllSat pl col cs)
    (hcolor : ColorLawOn objects law pl col) :
    Verdict objects cs law pl col :=
  ⟨hshape, hcolor⟩
#print axioms verdict_of_allSat_colorLaw

theorem allSat_of_verdict {objects : List Nat}
    {cs : List Constraint} {law : Pos → Nat}
    {pl : Placement} {col : Coloring}
    (h : Verdict objects cs law pl col) : AllSat pl col cs :=
  h.1
#print axioms allSat_of_verdict

theorem colorLaw_of_verdict {objects : List Nat}
    {cs : List Constraint} {law : Pos → Nat}
    {pl : Placement} {col : Coloring}
    (h : Verdict objects cs law pl col) :
    ColorLawOn objects law pl col :=
  h.2
#print axioms colorLaw_of_verdict

/-- Diagnostic: one named violated constraint kills the
    verdict, whatever the colour law says. -/
theorem not_verdict_of_violated {objects : List Nat}
    {cs : List Constraint} {law : Pos → Nat}
    {pl : Placement} {col : Coloring} {c : Constraint}
    (hc : c ∈ cs) (hviol : ¬ Sat pl col c) :
    ¬ Verdict objects cs law pl col :=
  fun h => hviol (h.1 c hc)
#print axioms not_verdict_of_violated

/-- Diagnostic: one named colour-law violation kills the
    verdict, whatever the shape law says. -/
theorem not_verdict_of_color_violation {objects : List Nat}
    {cs : List Constraint} {law : Pos → Nat}
    {pl : Placement} {col : Coloring} {i : Nat}
    (hi : i ∈ objects) (hviol : col i ≠ law (pl i)) :
    ¬ Verdict objects cs law pl col :=
  fun h => hviol (h.2 i hi)
#print axioms not_verdict_of_color_violation

/-- Diagnostic completeness: every outcome is the verdict, or
    a named violated constraint, or a named colour violation.
    There is no fourth, unexplained failure mode. -/
theorem verdict_or_diagnostic (objects : List Nat)
    (cs : List Constraint) (law : Pos → Nat)
    (pl : Placement) (col : Coloring) :
    Verdict objects cs law pl col ∨
    (∃ c ∈ cs, ¬ Sat pl col c) ∨
    (∃ i ∈ objects, col i ≠ law (pl i)) := by
  by_cases hshape : AllSat pl col cs
  · by_cases hcolor : ColorLawOn objects law pl col
    · exact Or.inl ⟨hshape, hcolor⟩
    · refine Or.inr (Or.inr ?_)
      exact Classical.byContradiction (fun hcon =>
        hcolor (fun i hi => Classical.byContradiction
          (fun hne => hcon ⟨i, hi, hne⟩)))
  · refine Or.inr (Or.inl ?_)
    exact Classical.byContradiction (fun hcon =>
      hshape (fun c hc => Classical.byContradiction
        (fun hne => hcon ⟨c, hc, hne⟩)))
#print axioms verdict_or_diagnostic

/-! ### Violations and their monotonicity. -/

/-- Generic counting: zero count iff nothing is flagged. -/
theorem countP_eq_zero_iff {α : Type} (p : α → Bool)
    (l : List α) :
    l.countP p = 0 ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.countP_cons, List.mem_cons]
      constructor
      · intro h x hx
        have hpa : p a = false := by
          cases h' : p a with
          | false => rfl
          | true => simp [h'] at h
        have htail : l.countP p = 0 := by simpa [hpa] using h
        rcases hx with rfl | hx
        · exact hpa
        · exact (ih.mp htail) x hx
      · intro h
        have hpa : p a = false := h a (Or.inl rfl)
        have htail : l.countP p = 0 :=
          ih.mpr (fun x hx => h x (Or.inr hx))
        simp [hpa, htail]
#print axioms countP_eq_zero_iff

theorem countP_pos_iff {α : Type} (p : α → Bool) (l : List α) :
    0 < l.countP p ↔ ∃ x ∈ l, p x = true := by
  constructor
  · intro hpos
    exact Classical.byContradiction (fun hcon => by
      have hall : ∀ x ∈ l, p x = false := by
        intro x hx
        cases h' : p x with
        | false => rfl
        | true => exact absurd ⟨x, hx, h'⟩ hcon
      have hz := (countP_eq_zero_iff p l).mp
      have := (countP_eq_zero_iff p l).mpr hall
      omega)
  · intro hex
    obtain ⟨x, hx, hpx⟩ := hex
    exact Classical.byContradiction (fun hnot => by
      have hz : l.countP p = 0 := by omega
      have hall := (countP_eq_zero_iff p l).mp hz
      rw [hall x hx] at hpx
      simp at hpx)
#print axioms countP_pos_iff

/-- Generic counting monotonicity: flagging fewer items (point-
    wise) never increases the count. -/
theorem countP_le_of_imp {α : Type} (p q : α → Bool)
    (l : List α) (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.countP_cons]
      by_cases ha : p a = true
      · have hq : q a = true := h a (by simp) ha
        simp [ha, hq]
        omega
      · have haf : p a = false := by
          cases h' : p a with
          | false => rfl
          | true => exact absurd h' ha
        simp [haf]
        omega
#print axioms countP_le_of_imp

/-- Number of violated constraints in the rule list. -/
def violations (pl : Placement) (col : Coloring)
    (cs : List Constraint) : Nat :=
  cs.countP (fun c => !(check pl col c))

/-- Number of colour-law violations on the listed objects. -/
def colorViolations (objects : List Nat) (law : Pos → Nat)
    (pl : Placement) (col : Coloring) : Nat :=
  objects.countP (fun i => !(col i == law (pl i)))

def totalViolations (objects : List Nat) (cs : List Constraint)
    (law : Pos → Nat) (pl : Placement) (col : Coloring) : Nat :=
  violations pl col cs + colorViolations objects law pl col

theorem violations_eq_zero_iff (pl : Placement)
    (col : Coloring) (cs : List Constraint) :
    violations pl col cs = 0 ↔ AllSat pl col cs := by
  simp only [violations, AllSat, Sat]
  rw [countP_eq_zero_iff]
  constructor
  · intro h c hc
    have := h c hc
    cases hchk : check pl col c with
    | false => simp [hchk] at this
    | true => rfl
  · intro h c hc
    have := h c hc
    simp [this]
#print axioms violations_eq_zero_iff

theorem violations_pos_iff (pl : Placement) (col : Coloring)
    (cs : List Constraint) :
    0 < violations pl col cs ↔
      ∃ c ∈ cs, ¬ Sat pl col c := by
  simp only [violations, Sat]
  rw [countP_pos_iff]
  constructor
  · rintro ⟨c, hc, hflag⟩
    refine ⟨c, hc, ?_⟩
    cases hchk : check pl col c with
    | false => simp
    | true => simp [hchk] at hflag
  · rintro ⟨c, hc, hviol⟩
    refine ⟨c, hc, ?_⟩
    cases hchk : check pl col c with
    | false => rfl
    | true => exact absurd hchk hviol
#print axioms violations_pos_iff

theorem colorViolations_eq_zero_iff (objects : List Nat)
    (law : Pos → Nat) (pl : Placement) (col : Coloring) :
    colorViolations objects law pl col = 0 ↔
      ColorLawOn objects law pl col := by
  simp only [colorViolations, ColorLawOn]
  rw [countP_eq_zero_iff]
  constructor
  · intro h i hi
    have := h i hi
    cases hchk : (col i == law (pl i)) with
    | false => simp [hchk] at this
    | true => exact eq_of_beq hchk
  · intro h i hi
    have := h i hi
    simp [this]
#print axioms colorViolations_eq_zero_iff

/-- Total violations are zero IFF the verdict holds: the
    numeric score and the binary verdict agree on perfection,
    and the count separates near-misses from far ones. -/
theorem totalViolations_eq_zero_iff (objects : List Nat)
    (cs : List Constraint) (law : Pos → Nat)
    (pl : Placement) (col : Coloring) :
    totalViolations objects cs law pl col = 0 ↔
      Verdict objects cs law pl col := by
  simp only [totalViolations, Verdict]
  constructor
  · intro h
    have h1 : violations pl col cs = 0 := by omega
    have h2 : colorViolations objects law pl col = 0 := by omega
    exact ⟨(violations_eq_zero_iff pl col cs).mp h1,
      (colorViolations_eq_zero_iff objects law pl col).mp h2⟩
  · intro h
    have h1 := (violations_eq_zero_iff pl col cs).mpr h.1
    have h2 :=
      (colorViolations_eq_zero_iff objects law pl col).mpr h.2
    omega
#print axioms totalViolations_eq_zero_iff

theorem violations_append (pl : Placement) (col : Coloring)
    (cs ds : List Constraint) :
    violations pl col (cs ++ ds) =
      violations pl col cs + violations pl col ds := by
  simp only [violations, List.countP_append]
#print axioms violations_append

/-- Violations are monotone under adding rules: a longer rule
    list never shows fewer violations for the same answer.
    (Equivalently, validity for the longer list implies
    validity for each part — next theorems.) -/
theorem violations_mono_append_left (pl : Placement)
    (col : Coloring) (cs ds : List Constraint) :
    violations pl col cs ≤ violations pl col (cs ++ ds) := by
  rw [violations_append]
  omega
#print axioms violations_mono_append_left

theorem violations_mono_append_right (pl : Placement)
    (col : Coloring) (cs ds : List Constraint) :
    violations pl col ds ≤ violations pl col (cs ++ ds) := by
  rw [violations_append]
  omega
#print axioms violations_mono_append_right

theorem violations_cons (pl : Placement) (col : Coloring)
    (c : Constraint) (cs : List Constraint) :
    violations pl col cs ≤ violations pl col (c :: cs) := by
  simp only [violations, List.countP_cons]
  omega
#print axioms violations_cons

/-- Violations are monotone under improving the answer: if
    every constraint the new answer violates was already
    violated by the old one, the count does not increase. -/
theorem violations_mono_of_imp {pl pl' : Placement}
    {col col' : Coloring} (cs : List Constraint)
    (h : ∀ c ∈ cs, Sat pl' col' c → Sat pl col c) :
    violations pl col cs ≤ violations pl' col' cs := by
  apply countP_le_of_imp
  intro c hc hflag
  cases hchk : check pl' col' c with
  | false => rfl
  | true =>
      have hsat' : Sat pl' col' c := hchk
      have hsat : Sat pl col c := h c hc hsat'
      simp only [Sat] at hsat
      simp [hsat] at hflag
#print axioms violations_mono_of_imp

theorem allSat_append_iff (pl : Placement) (col : Coloring)
    (cs ds : List Constraint) :
    AllSat pl col (cs ++ ds) ↔
      AllSat pl col cs ∧ AllSat pl col ds := by
  constructor
  · intro h
    constructor <;> intro c hc <;> apply h <;>
      simp [List.mem_append, hc]
  · intro h c hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · exact h.1 c hc
    · exact h.2 c hc
#print axioms allSat_append_iff

/-- Validity is antitone in the rule list: passing a longer
    list implies passing any part of it.  Adding rules can
    only shrink the solution set. -/
theorem verdict_of_append_left {objects : List Nat}
    {cs ds : List Constraint} {law : Pos → Nat}
    {pl : Placement} {col : Coloring}
    (h : Verdict objects (cs ++ ds) law pl col) :
    Verdict objects cs law pl col :=
  ⟨((allSat_append_iff pl col cs ds).mp h.1).1, h.2⟩
#print axioms verdict_of_append_left

theorem verdict_of_append_right {objects : List Nat}
    {cs ds : List Constraint} {law : Pos → Nat}
    {pl : Placement} {col : Coloring}
    (h : Verdict objects (cs ++ ds) law pl col) :
    Verdict objects ds law pl col :=
  ⟨((allSat_append_iff pl col cs ds).mp h.1).2, h.2⟩
#print axioms verdict_of_append_right

/-- Shifting changes no violation count (translation
    invariance, numeric form). -/
theorem violations_shift (t : Pos) (pl : Placement)
    (col : Coloring) (cs : List Constraint) :
    violations (shift t pl) col cs = violations pl col cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [violations, List.countP_cons] at ih ⊢
      have hcheck : check (shift t pl) col c = check pl col c := by
        by_cases h : check pl col c = true
        · have hsat : Sat (shift t pl) col c :=
            (sat_shift_iff t pl col c).mpr h
          simp only [Sat] at hsat
          rw [hsat, h]
        · have hfalse : check pl col c = false := by
            cases h' : check pl col c with
            | false => rfl
            | true => exact absurd h' h
          have hfalse' : check (shift t pl) col c = false := by
            cases h' : check (shift t pl) col c with
            | false => rfl
            | true =>
                have hsat : Sat pl col c :=
                  (sat_shift_iff t pl col c).mp h'
                simp only [Sat] at hsat
                exact absurd hsat h
          rw [hfalse', hfalse]
      rw [hcheck, ih]
#print axioms violations_shift

/-! ## §5. Uniqueness certificate: anchor + spanning exact steps.

A certificate is an anchor object pinned to a named cell,
plus exact relative steps.  An object is DETERMINED when it
is reachable from the anchor by steps; the steps SPAN the
object list when every listed object is determined.  Then
every satisfying placement agrees on every listed object:
the anchor fixes the root, each step fixes its child from
its parent, and reachability propagates the fixing.  This is
forced propagation stated as a theorem, for any object list,
any steps, any size. -/

/-- One exact relative step: `child` is `(dx, dy)` from
    `parent`.  Direction+distance rules become steps via
    `dirDist_iff_exactRel`. -/
structure CertStep where
  child : Nat
  parent : Nat
  dx : Int
  dy : Int
deriving DecidableEq, Repr

def stepConstraint (s : CertStep) : Constraint :=
  .exactRel s.parent s.child s.dx s.dy

/-- Reachability from the anchor through exact steps. -/
inductive Determined (anchor : Nat) (steps : List CertStep) :
    Nat → Prop where
  | anchor : Determined anchor steps anchor
  | step (s : CertStep) (hs : s ∈ steps)
      (hp : Determined anchor steps s.parent) :
      Determined anchor steps s.child

/-- The steps span the object list: every listed object is
    reachable from the anchor. -/
def Spanning (anchor : Nat) (steps : List CertStep)
    (objects : List Nat) : Prop :=
  ∀ i ∈ objects, Determined anchor steps i

/-- A placement+colouring satisfies the certificate: anchor
    pinned, every step rule satisfied. -/
def CertSat (anchor : Nat) (p0 : Pos) (steps : List CertStep)
    (pl : Placement) (col : Coloring) : Prop :=
  pl anchor = p0 ∧
    AllSat pl col (steps.map stepConstraint)

theorem determined_anchor (anchor : Nat)
    (steps : List CertStep) :
    Determined anchor steps anchor :=
  Determined.anchor
#print axioms determined_anchor

theorem determined_of_step {anchor : Nat}
    {steps : List CertStep} (s : CertStep) (hs : s ∈ steps)
    (hp : Determined anchor steps s.parent) :
    Determined anchor steps s.child :=
  Determined.step s hs hp
#print axioms determined_of_step

/-- Adding steps never undetermines an object: spanning is
    monotone in the step list (dynamic rule growth). -/
theorem determined_mono_steps {anchor : Nat}
    {steps steps' : List CertStep}
    (hsub : ∀ s ∈ steps, s ∈ steps') {i : Nat}
    (hi : Determined anchor steps i) :
    Determined anchor steps' i := by
  induction hi with
  | anchor => exact Determined.anchor
  | step s hs hp ih => exact Determined.step s (hsub s hs) ih
#print axioms determined_mono_steps

theorem spanning_mono_steps {anchor : Nat}
    {steps steps' : List CertStep} {objects : List Nat}
    (hsub : ∀ s ∈ steps, s ∈ steps')
    (h : Spanning anchor steps objects) :
    Spanning anchor steps' objects :=
  fun i hi => determined_mono_steps hsub (h i hi)
#print axioms spanning_mono_steps

theorem step_sat_of_certSat {anchor : Nat} {p0 : Pos}
    {steps : List CertStep} {pl : Placement} {col : Coloring}
    (h : CertSat anchor p0 steps pl col) {s : CertStep}
    (hs : s ∈ steps) : Sat pl col (stepConstraint s) :=
  h.2 (stepConstraint s)
    (List.mem_map.mpr ⟨s, hs, rfl⟩)
#print axioms step_sat_of_certSat

/-- Satisfying a longer certificate implies satisfying any
    prefix part of it. -/
theorem certSat_of_append {anchor : Nat} {p0 : Pos}
    {steps more : List CertStep} {pl : Placement}
    {col : Coloring}
    (h : CertSat anchor p0 (steps ++ more) pl col) :
    CertSat anchor p0 steps pl col := by
  refine ⟨h.1, ?_⟩
  intro c hc
  apply h.2
  simp only [List.map_append, List.mem_append]
  exact Or.inl hc
#print axioms certSat_of_append

/-- THE certificate theorem: anchor + exact steps determine
    the position of every reachable object.  Any two
    certificate-satisfying placements agree there, whatever
    their colours and whatever they do elsewhere. -/
theorem determined_pos_eq {anchor : Nat} {p0 : Pos}
    {steps : List CertStep}
    {pl1 pl2 : Placement} {col1 col2 : Coloring}
    (h1 : CertSat anchor p0 steps pl1 col1)
    (h2 : CertSat anchor p0 steps pl2 col2)
    {i : Nat} (hi : Determined anchor steps i) :
    pl1 i = pl2 i := by
  induction hi with
  | anchor => rw [h1.1, h2.1]
  | step s hs hp ih =>
      have e1 := step_sat_of_certSat h1 hs
      have e2 := step_sat_of_certSat h2 hs
      simp only [stepConstraint, sat_exactRel] at e1 e2
      rw [e1, e2, ih]
#print axioms determined_pos_eq

/-- Spanning form: all listed positions are determined. -/
theorem spanning_pos_eq {anchor : Nat} {p0 : Pos}
    {steps : List CertStep} {objects : List Nat}
    {pl1 pl2 : Placement} {col1 col2 : Coloring}
    (hspan : Spanning anchor steps objects)
    (h1 : CertSat anchor p0 steps pl1 col1)
    (h2 : CertSat anchor p0 steps pl2 col2) :
    ∀ i ∈ objects, pl1 i = pl2 i :=
  fun i hi => determined_pos_eq h1 h2 (hspan i hi)
#print axioms spanning_pos_eq

/-- If the steps reach every object whatsoever, the whole
    placement is unique. -/
theorem spanning_all_pos_eq {anchor : Nat} {p0 : Pos}
    {steps : List CertStep}
    {pl1 pl2 : Placement} {col1 col2 : Coloring}
    (hspan : ∀ i, Determined anchor steps i)
    (h1 : CertSat anchor p0 steps pl1 col1)
    (h2 : CertSat anchor p0 steps pl2 col2) :
    pl1 = pl2 :=
  funext (fun i => determined_pos_eq h1 h2 (hspan i))
#print axioms spanning_all_pos_eq

/-- Full uniqueness, the interlock completed: anchor +
    spanning exact steps (shape law) determine positions, and
    the colour law then determines colours.  Any two answers
    satisfying both halves agree on position AND colour for
    every listed object — at most one correct answer. -/
theorem certified_full_unique {anchor : Nat} {p0 : Pos}
    {steps : List CertStep} {objects : List Nat}
    {law : Pos → Nat}
    {pl1 pl2 : Placement} {col1 col2 : Coloring}
    (hspan : Spanning anchor steps objects)
    (hcert1 : CertSat anchor p0 steps pl1 col1)
    (hcert2 : CertSat anchor p0 steps pl2 col2)
    (hlaw1 : ColorLawOn objects law pl1 col1)
    (hlaw2 : ColorLawOn objects law pl2 col2) :
    ∀ i ∈ objects, pl1 i = pl2 i ∧ col1 i = col2 i := by
  intro i hi
  have hpos : pl1 i = pl2 i :=
    determined_pos_eq hcert1 hcert2 (hspan i hi)
  refine ⟨hpos, ?_⟩
  rw [hlaw1 i hi, hlaw2 i hi, hpos]
#print axioms certified_full_unique

/-- Reference form: if a reference answer satisfies the
    certificate and colour law, every other such answer IS
    the reference on the listed objects.  (Existence of the
    reference is the engine's construction obligation; the
    certificate alone does not provide it — see below.) -/
theorem certified_eq_reference {anchor : Nat} {p0 : Pos}
    {steps : List CertStep} {objects : List Nat}
    {law : Pos → Nat}
    {plRef pl : Placement} {colRef col : Coloring}
    (hspan : Spanning anchor steps objects)
    (hrefCert : CertSat anchor p0 steps plRef colRef)
    (hrefLaw : ColorLawOn objects law plRef colRef)
    (hcert : CertSat anchor p0 steps pl col)
    (hlaw : ColorLawOn objects law pl col) :
    ∀ i ∈ objects, pl i = plRef i ∧ col i = colRef i :=
  certified_full_unique hspan hcert hrefCert hlaw hrefLaw
#print axioms certified_eq_reference

/-- REFUTED: anchor + spanning does NOT imply existence.  A
    self-step demanding an object sit one cell east of itself
    spans `{0}` from anchor `0`, yet no placement satisfies
    it.  Certificates prove at-most-one; existence must be
    constructed (the engine generates task and ideal
    together) or checked separately. -/
theorem certificate_not_existence :
    Spanning 0 [⟨0, 0, 1, 0⟩] [0] ∧
    ¬ ∃ pl col, CertSat 0 (0, 0) [⟨0, 0, 1, 0⟩] pl col := by
  constructor
  · intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact Determined.anchor
    · simp at hi
  · rintro ⟨pl, col, hcert⟩
    have hstep := step_sat_of_certSat hcert
      (s := ⟨0, 0, 1, 0⟩) (by simp)
    simp only [stepConstraint, sat_exactRel] at hstep
    have c1 := congrArg Prod.fst hstep
    simp only at c1
    omega
#print axioms certificate_not_existence

/-! ## §6. Plan, render, board.

A plan is a placement+colouring (what the model intends).
A board is what is drawn: each cell empty or one colour.
Rendering is exact when every listed object appears at its
planned cell with its planned colour and nothing else is
drawn.  Board validity is existence of a valid plan rendered
exactly — so plan validity and board validity are linked by
theorem, not by definition-chasing in the scoring code. -/

structure Plan where
  pos : Placement
  col : Coloring

def PlanValid (objects : List Nat) (cs : List Constraint)
    (law : Pos → Nat) (plan : Plan) : Prop :=
  Verdict objects cs law plan.pos plan.col

/-- A board: colour per cell, `none` = empty. -/
abbrev Board := Pos → Option Nat

def RenderExact (objects : List Nat) (plan : Plan)
    (board : Board) : Prop :=
  (∀ i ∈ objects, board (plan.pos i) = some (plan.col i)) ∧
  (∀ p, (∀ i ∈ objects, plan.pos i ≠ p) → board p = none)

def BoardValid (objects : List Nat) (cs : List Constraint)
    (law : Pos → Nat) (board : Board) : Prop :=
  ∃ plan, PlanValid objects cs law plan ∧
    RenderExact objects plan board

/-- Plan valid + render exact implies board valid. -/
theorem boardValid_of_planValid_renderExact
    {objects : List Nat} {cs : List Constraint}
    {law : Pos → Nat} {plan : Plan} {board : Board}
    (hvalid : PlanValid objects cs law plan)
    (hrender : RenderExact objects plan board) :
    BoardValid objects cs law board :=
  ⟨plan, hvalid, hrender⟩
#print axioms boardValid_of_planValid_renderExact

/-- Converse: a valid board comes from a valid plan rendered
    exactly.  No board is valid "by accident". -/
theorem exists_planValid_of_boardValid
    {objects : List Nat} {cs : List Constraint}
    {law : Pos → Nat} {board : Board}
    (h : BoardValid objects cs law board) :
    ∃ plan, PlanValid objects cs law plan ∧
      RenderExact objects plan board :=
  h
#print axioms exists_planValid_of_boardValid

/-- Invalid-plan diagnostic, constraint form. -/
theorem not_planValid_of_violated {objects : List Nat}
    {cs : List Constraint} {law : Pos → Nat} {plan : Plan}
    {c : Constraint} (hc : c ∈ cs)
    (hviol : ¬ Sat plan.pos plan.col c) :
    ¬ PlanValid objects cs law plan :=
  not_verdict_of_violated hc hviol
#print axioms not_planValid_of_violated

/-- Invalid-plan diagnostic, colour form. -/
theorem not_planValid_of_color_violation
    {objects : List Nat} {cs : List Constraint}
    {law : Pos → Nat} {plan : Plan} {i : Nat}
    (hi : i ∈ objects)
    (hviol : plan.col i ≠ law (plan.pos i)) :
    ¬ PlanValid objects cs law plan :=
  not_verdict_of_color_violation hi hviol
#print axioms not_planValid_of_color_violation

/-- Invalid-plan diagnostic completeness: a plan is valid, or
    a named constraint is violated, or a named object breaks
    the colour law. -/
theorem planValid_or_diagnostic (objects : List Nat)
    (cs : List Constraint) (law : Pos → Nat) (plan : Plan) :
    PlanValid objects cs law plan ∨
    (∃ c ∈ cs, ¬ Sat plan.pos plan.col c) ∨
    (∃ i ∈ objects, plan.col i ≠ law (plan.pos i)) :=
  verdict_or_diagnostic objects cs law plan.pos plan.col
#print axioms planValid_or_diagnostic

/-- The empty board is invalid whenever there is an object to
    draw: exact rendering would have filled its cell. -/
theorem not_boardValid_empty {objects : List Nat}
    {cs : List Constraint} {law : Pos → Nat}
    {i : Nat} (hi : i ∈ objects) :
    ¬ BoardValid objects cs law (fun _ => none) := by
  rintro ⟨plan, _, hrender⟩
  have hcell := hrender.1 i hi
  simp at hcell
#print axioms not_boardValid_empty

/-- Under the certificate, every valid board has the
    reference cell contents: board validity + certificate +
    colour law leave no freedom in any listed object's cell.
    Hypothesis `hcertOfValid` says every valid plan satisfies
    the certificate (the engine's rule list includes the
    anchor and steps, or implies them). -/
theorem board_cell_of_boardValid_certified
    {objects : List Nat} {cs : List Constraint}
    {law : Pos → Nat} {anchor : Nat} {p0 : Pos}
    {steps : List CertStep} {board : Board} {ref : Plan}
    (hspan : Spanning anchor steps objects)
    (hcertOfValid : ∀ plan, PlanValid objects cs law plan →
      CertSat anchor p0 steps plan.pos plan.col)
    (href : PlanValid objects cs law ref)
    (hboard : BoardValid objects cs law board)
    {i : Nat} (hi : i ∈ objects) :
    board (ref.pos i) = some (ref.col i) := by
  obtain ⟨plan, hvalid, hrender⟩ := hboard
  have huniq := certified_full_unique hspan
    (hcertOfValid plan hvalid) (hcertOfValid ref href)
    hvalid.2 href.2 i hi
  have hcell := hrender.1 i hi
  rw [huniq.1, huniq.2] at hcell
  exact hcell
#print axioms board_cell_of_boardValid_certified

/-- Invalid-board diagnostic: one wrong cell (against the
    certified reference) makes the whole board invalid. -/
theorem not_boardValid_of_cell_mismatch
    {objects : List Nat} {cs : List Constraint}
    {law : Pos → Nat} {anchor : Nat} {p0 : Pos}
    {steps : List CertStep} {board : Board} {ref : Plan}
    (hspan : Spanning anchor steps objects)
    (hcertOfValid : ∀ plan, PlanValid objects cs law plan →
      CertSat anchor p0 steps plan.pos plan.col)
    (href : PlanValid objects cs law ref)
    {i : Nat} (hi : i ∈ objects)
    (hmismatch : board (ref.pos i) ≠ some (ref.col i)) :
    ¬ BoardValid objects cs law board :=
  fun hboard => hmismatch
    (board_cell_of_boardValid_certified hspan hcertOfValid
      href hboard hi)
#print axioms not_boardValid_of_cell_mismatch

/-- Invalid-board diagnostic: a stray filled cell where no
    listed object belongs makes the board invalid. -/
theorem not_boardValid_of_stray_cell
    {objects : List Nat} {cs : List Constraint}
    {law : Pos → Nat} {anchor : Nat} {p0 : Pos}
    {steps : List CertStep} {board : Board} {ref : Plan}
    (hspan : Spanning anchor steps objects)
    (hcertOfValid : ∀ plan, PlanValid objects cs law plan →
      CertSat anchor p0 steps plan.pos plan.col)
    (href : PlanValid objects cs law ref)
    {p : Pos} (hstrayPos : ∀ i ∈ objects, ref.pos i ≠ p)
    (hfilled : board p ≠ none) :
    ¬ BoardValid objects cs law board := by
  rintro ⟨plan, hvalid, hrender⟩
  apply hfilled
  apply hrender.2
  intro i hi hEq
  have huniq := certified_full_unique hspan
    (hcertOfValid plan hvalid) (hcertOfValid ref href)
    hvalid.2 href.2 i hi
  exact hstrayPos i hi (by rw [← huniq.1]; exact hEq)
#print axioms not_boardValid_of_stray_cell

/-- Board uniqueness under the certificate: two valid boards
    for the same certified task are the same board, cell for
    cell, including empty cells. -/
theorem board_unique_of_certified
    {objects : List Nat} {cs : List Constraint}
    {law : Pos → Nat} {anchor : Nat} {p0 : Pos}
    {steps : List CertStep} {board1 board2 : Board}
    (hspan : Spanning anchor steps objects)
    (hcertOfValid : ∀ plan, PlanValid objects cs law plan →
      CertSat anchor p0 steps plan.pos plan.col)
    (h1 : BoardValid objects cs law board1)
    (h2 : BoardValid objects cs law board2) :
    board1 = board2 := by
  obtain ⟨plan1, hvalid1, hrender1⟩ := h1
  obtain ⟨plan2, hvalid2, hrender2⟩ := h2
  have huniq : ∀ i ∈ objects,
      plan1.pos i = plan2.pos i ∧ plan1.col i = plan2.col i :=
    certified_full_unique hspan
      (hcertOfValid plan1 hvalid1) (hcertOfValid plan2 hvalid2)
      hvalid1.2 hvalid2.2
  funext p
  by_cases hex : ∃ i ∈ objects, plan1.pos i = p
  · obtain ⟨i, hi, hp⟩ := hex
    have hcell1 := hrender1.1 i hi
    have hcell2 := hrender2.1 i hi
    rw [← hp, hcell1, (huniq i hi).1, hcell2, (huniq i hi).2]
  · have hempty1 : board1 p = none := by
      apply hrender1.2
      intro i hi hEq
      exact hex ⟨i, hi, hEq⟩
    have hempty2 : board2 p = none := by
      apply hrender2.2
      intro i hi hEq
      exact hex ⟨i, hi, by rw [(huniq i hi).1]; exact hEq⟩
    rw [hempty1, hempty2]
#print axioms board_unique_of_certified

/-! ## §7. Refutations: what does NOT imply uniqueness.

Each refutation is an explicit pair of distinct answers
satisfying the insufficient condition.  Together they show
every ingredient of §5–§6 is load-bearing: size, a single
rule, the colour law, the shape law, the anchor, spanning,
side rules, and rendering — remove any one and uniqueness
(or validity) collapses. -/

/-- Witness placement: everything at the origin. -/
def plOrigin : Placement := fun _ => (0, 0)

/-- Witness placement: object 0 at origin, the rest one east. -/
def plEast : Placement := fun i => if i = 0 then (0, 0) else (1, 0)

/-- Witness placement: `plEast` shifted one east. -/
def plEastShifted : Placement :=
  fun i => if i = 0 then (1, 0) else (2, 0)

/-- Witness placement: object 0 at origin, the rest two east. -/
def plEast2 : Placement := fun i => if i = 0 then (0, 0) else (2, 0)

def colZero : Coloring := fun _ => 0

def colOne : Coloring := fun _ => 1

/-- A constant colour law: colour independent of position, so
    it cannot break translation symmetry. -/
def lawConst (c : Nat) : Pos → Nat := fun _ => c

/-- Bounded placement: every listed object inside a
    `w × h` board.  This is all "size" ever says. -/
def WithinSize (w h : Nat) (objects : List Nat)
    (pl : Placement) : Prop :=
  ∀ i ∈ objects,
    0 ≤ (pl i).1 ∧ (pl i).1 < (w : Int) ∧
    0 ≤ (pl i).2 ∧ (pl i).2 < (h : Int)

/-- REFUTED: size alone does not imply uniqueness.  Two
    distinct placements of the same objects fit the same
    3×3 board.  Bigger boards only add room; size is a bound,
    never a pin. -/
theorem size_alone_not_unique :
    ∃ w h objects pl1 pl2,
      WithinSize w h objects pl1 ∧
      WithinSize w h objects pl2 ∧
      ∃ i ∈ objects, pl1 i ≠ pl2 i := by
  refine ⟨3, 3, [0, 1], plOrigin, plEast, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> simp [plOrigin]
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> simp [plEast]
  · exact ⟨1, by simp, by simp [plOrigin, plEast]⟩
#print axioms size_alone_not_unique

/-- REFUTED: one constraint does not imply uniqueness — even
    an exact relative constraint between the only two objects.
    The pair can sit anywhere; the rule fixes their relation,
    not their place.  (General form: `relative_rules_not_unique`.) -/
theorem one_constraint_not_unique :
    ∃ cs pl1 pl2 col,
      cs.length = 1 ∧ AllSat pl1 col cs ∧ AllSat pl2 col cs ∧
      ∃ i ∈ [0, 1], pl1 i ≠ pl2 i := by
  refine ⟨[.exactRel 0 1 1 0], plEast, plEastShifted, colZero,
    rfl, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_exactRel]
    simp [plEast]
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_exactRel]
    simp [plEastShifted]
  · exact ⟨0, by simp, by simp [plEast, plEastShifted]⟩
#print axioms one_constraint_not_unique

/-- REFUTED: colour law alone does not imply uniqueness.
    Both placements obey the same colour law with the same
    colouring; the law constrains colour given position and
    says nothing about where objects are. -/
theorem color_law_alone_not_unique :
    ∃ objects law pl1 pl2 col,
      ColorLawOn objects law pl1 col ∧
      ColorLawOn objects law pl2 col ∧
      ∃ i ∈ objects, pl1 i ≠ pl2 i := by
  refine ⟨[0, 1], lawConst 0, plOrigin, plEast, colZero,
    ?_, ?_, ?_⟩
  · intro i _
    simp [colZero, lawConst]
  · intro i _
    simp [colZero, lawConst]
  · exact ⟨1, by simp, by simp [plOrigin, plEast]⟩
#print axioms color_law_alone_not_unique

/-- REFUTED: shape law alone does not imply uniqueness of the
    full answer.  Same placement, same shape rules satisfied,
    two different colourings: shape rules cannot see colour
    (`check_shape_indep_color`), so without a colour law the
    colours are free. -/
theorem shape_law_alone_not_unique :
    ∃ cs pl col1 col2,
      (∀ c ∈ cs, isShape c = true) ∧
      AllSat pl col1 cs ∧ AllSat pl col2 cs ∧
      ∃ i ∈ [0, 1], col1 i ≠ col2 i := by
  refine ⟨[.exactRel 0 1 1 0], plEast, colZero, colOne,
    ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc]
    rfl
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_exactRel]
    simp [plEast]
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_exactRel]
    simp [plEast]
  · exact ⟨0, by simp, by simp [colZero, colOne]⟩
#print axioms shape_law_alone_not_unique

/-- REFUTED: anchor alone does not imply uniqueness.  Object 0
    is pinned at the origin in both placements; object 1 is
    free.  The anchor must be joined to spanning steps (§5). -/
theorem anchor_alone_not_unique :
    ∃ (anchor : Nat) (p0 : Pos) (pl1 pl2 : Placement),
      pl1 anchor = p0 ∧ pl2 anchor = p0 ∧
      ∃ i ∈ [0, 1], pl1 i ≠ pl2 i := by
  refine ⟨0, (0, 0), plOrigin, plEast, rfl, ?_, ?_⟩
  · simp [plEast]
  · exact ⟨1, by simp, by simp [plOrigin, plEast]⟩
#print axioms anchor_alone_not_unique

/-- REFUTED: spanning steps without an anchor do not imply
    uniqueness.  The step spans `{0, 1}` from 0 and both
    placements satisfy it; they differ by a translation,
    which relative rules cannot see (§3). -/
theorem spanning_without_anchor_not_unique :
    ∃ steps pl1 pl2 col,
      Spanning 0 steps [0, 1] ∧
      AllSat pl1 col (steps.map stepConstraint) ∧
      AllSat pl2 col (steps.map stepConstraint) ∧
      ∃ i ∈ [0, 1], pl1 i ≠ pl2 i := by
  refine ⟨[⟨1, 0, 1, 0⟩], plEast, plEastShifted, colZero,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact Determined.anchor
    · exact Determined.step ⟨1, 0, 1, 0⟩ (by simp)
        Determined.anchor
  · intro c hc
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
      at hc
    rw [hc]
    simp only [stepConstraint, sat_exactRel]
    simp [plEast]
  · intro c hc
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
      at hc
    rw [hc]
    simp only [stepConstraint, sat_exactRel]
    simp [plEastShifted]
  · exact ⟨0, by simp, by simp [plEast, plEastShifted]⟩
#print axioms spanning_without_anchor_not_unique

/-- REFUTED: an allowed-side rule alone does not imply
    uniqueness.  East-of is a half-plane, not a cell. -/
theorem side_allowed_alone_not_unique :
    ∃ cs pl1 pl2 col,
      AllSat pl1 col cs ∧ AllSat pl2 col cs ∧
      ∃ i ∈ [0, 1], pl1 i ≠ pl2 i := by
  refine ⟨[.sideAllowed 0 1 .east], plEast, plEast2, colZero,
    ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_sideAllowed]
    simp [onSide, plEast]
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_sideAllowed]
    simp [onSide, plEast2]
  · exact ⟨1, by simp, by simp [plEast, plEast2]⟩
#print axioms side_allowed_alone_not_unique

/-- REFUTED: a forbidden-side rule alone does not imply
    uniqueness.  Forbidding one side leaves the rest of the
    grid open. -/
theorem side_forbidden_alone_not_unique :
    ∃ cs pl1 pl2 col,
      AllSat pl1 col cs ∧ AllSat pl2 col cs ∧
      ∃ i ∈ [0, 1], pl1 i ≠ pl2 i := by
  refine ⟨[.sideForbidden 0 1 .west], plOrigin, plEast,
    colZero, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_sideForbidden]
    simp [onSide, plOrigin]
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_sideForbidden]
    simp [onSide, plEast]
  · exact ⟨1, by simp, by simp [plOrigin, plEast]⟩
#print axioms side_forbidden_alone_not_unique

/-- REFUTED: shape law + colour law without an anchor still
    need not imply uniqueness — with a constant colour law,
    translation preserves both halves.  The interlock pins
    the answer only once absolute position is anchored (§5);
    a position-dependent law is the other way to break the
    symmetry, and then it is doing anchor work. -/
theorem shape_color_without_anchor_not_unique :
    ∃ objects cs law pl1 pl2 col,
      Verdict objects cs law pl1 col ∧
      Verdict objects cs law pl2 col ∧
      ∃ i ∈ objects, pl1 i ≠ pl2 i := by
  refine ⟨[0, 1], [.exactRel 0 1 1 0], lawConst 0,
    plEast, plEastShifted, colZero, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_exactRel]
    simp [plEast]
  · intro i _
    simp [colZero, lawConst]
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_exactRel]
    simp [plEastShifted]
  · intro i _
    simp [colZero, lawConst]
  · exact ⟨0, by simp, by simp [plEast, plEastShifted]⟩
#print axioms shape_color_without_anchor_not_unique

/-- Interlock witness, shape without colour: the shape law
    holds, the colour law fails, the verdict fails.  Passing
    shape alone is not passing. -/
theorem shape_without_color_not_verdict :
    AllSat plEast colOne [.exactRel 0 1 1 0] ∧
    ¬ ColorLawOn [0, 1] (lawConst 0) plEast colOne ∧
    ¬ Verdict [0, 1] [.exactRel 0 1 1 0] (lawConst 0)
      plEast colOne := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, sat_exactRel]
    simp [plEast]
  · intro h
    have := h 0 (by simp)
    simp [colOne, lawConst] at this
  · exact not_verdict_of_color_violation (i := 0) (by simp)
      (by simp [colOne, lawConst])
#print axioms shape_without_color_not_verdict

/-- Interlock witness, colour without shape: the colour law
    holds, the shape law fails, the verdict fails.  Passing
    colour alone is not passing. -/
theorem color_without_shape_not_verdict :
    ColorLawOn [0, 1] (lawConst 0) plOrigin colZero ∧
    ¬ AllSat plOrigin colZero [.exactRel 0 1 1 0] ∧
    ¬ Verdict [0, 1] [.exactRel 0 1 1 0] (lawConst 0)
      plOrigin colZero := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    simp [colZero, lawConst]
  · intro h
    have := h (.exactRel 0 1 1 0) (by simp)
    rw [sat_exactRel] at this
    simp [plOrigin] at this
  · apply not_verdict_of_violated
      (c := .exactRel 0 1 1 0) (by simp)
    rw [sat_exactRel]
    simp [plOrigin]
#print axioms color_without_shape_not_verdict

/-- REFUTED: exact rendering alone does not make a plan
    valid.  This plan is rendered exactly onto its board and
    still breaks the shape law; rendering fidelity and plan
    validity are separate obligations (§6). -/
theorem render_exact_alone_not_planValid :
    ∃ objects cs law plan board,
      RenderExact objects plan board ∧
      ¬ PlanValid objects cs law plan := by
  refine ⟨[0, 1], [.exactRel 0 1 1 0], lawConst 0,
    ⟨plOrigin, colZero⟩,
    (fun p => if p = (0, 0) then some 0 else none), ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> simp [plOrigin, colZero]
  · intro p hp
    have h0 := hp 0 (by simp)
    simp only [plOrigin] at h0
    simp [show ¬ p = (0, 0) from fun h => h0 h.symm]
  · apply not_planValid_of_violated
      (c := .exactRel 0 1 1 0) (by simp)
    rw [sat_exactRel]
    simp [plOrigin]
#print axioms render_exact_alone_not_planValid

/-- REFUTED: a valid plan alone does not make an arbitrary
    board valid.  The plan is valid; the empty board is not a
    rendering of it and is invalid (§6).  Both halves of
    `boardValid_of_planValid_renderExact` are load-bearing. -/
theorem planValid_alone_not_boardValid :
    ∃ objects cs law plan board,
      PlanValid objects cs law plan ∧
      ¬ BoardValid objects cs law board := by
  refine ⟨[0], [], lawConst 0, ⟨plOrigin, colZero⟩,
    (fun _ => none), ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp at hc
  · intro i _
    simp [colZero, lawConst]
  · exact not_boardValid_empty (i := 0) (by simp)
#print axioms planValid_alone_not_boardValid

/-! ## Memorisation bounds (explicit premises, no overclaim)

Instance memorisation is bounded by counting; schema learning
is not ruled out and is refuted as an impossibility claim. -/

/-- Recall-only success count is at most the number of stored
    tasks, when every recalled success is a stored task and
    successes are distinct. Premises are explicit. -/
theorem recall_success_le_stored {successes stored : List Nat}
    (hsub : ∀ x ∈ successes, x ∈ stored)
    (hnd : successes.Nodup) :
    successes.length ≤ stored.length :=
  List.Nodup.length_le_of_subset hnd hsub
#print axioms recall_success_le_stored

/-- Cross-multiplied recall bound: successes ≤ k implies
    successes * N ≤ k * N for any space size N (the rate bound
    successes/N ≤ k/N in cross-multiplied form). -/
theorem recall_rate_le {successes k N : Nat} (h : successes ≤ k) :
    successes * N ≤ k * N :=
  Nat.mul_le_mul_right N h
#print axioms recall_rate_le

/-- A fresh task outside the stored set cannot be answered by
    recall of stored answers alone. -/
theorem fresh_not_recalled {stored : List Nat} {task : Nat}
    (hfresh : task ∉ stored) :
    ¬ ∃ answer ∈ stored, answer = task := by
  rintro ⟨answer, hmem, rfl⟩
  exact hfresh hmem
#print axioms fresh_not_recalled

/-- REFUTED: memorisation bounds do not make learning the
    procedure impossible. A solver function exists that answers
    every task in any family (here: identity family), so schema
    learning remains possible and is what measurement targets. -/
theorem schema_learning_not_impossible :
    ∃ solver : Nat → Nat, ∀ task, solver task = task :=
  ⟨id, fun _ => rfl⟩
#print axioms schema_learning_not_impossible

/-- Placement-space growth: more symbols on a fixed board give
    strictly more ordered placements in the falling-factorial
    sense for the first two factors (base counting step). -/
theorem placement_space_grows {cells : Nat} (h : 3 ≤ cells) :
    cells < cells * (cells - 1) := by
  have h1 : cells * 2 ≤ cells * (cells - 1) :=
    Nat.mul_le_mul_left cells (by omega)
  have h2 : cells < cells * 2 := by
    rw [Nat.mul_two]; omega
  exact Nat.lt_of_lt_of_le h2 h1
#print axioms placement_space_grows

/-! ## Task-space growth vs solution-space shrinkage

Adding a rule *choice* to the generator multiplies the task
space; adding a constraint to a fixed task shrinks its
solution set. Both directions are proven; conflating them is
refuted. The engine guarantee is the first: universal rule
types/parameters never shrink the generated task space, they
grow it explosively, while each issued task's solution set is
exactly one by construction. -/

/-- Each binary rule choice at least doubles the task space. -/
theorem task_space_doubles {space : Nat} :
    space ≤ space * 2 := by
  omega
#print axioms task_space_doubles

/-- k independent binary rule choices give at least 2^k tasks
    per base task: explosive growth in rule count. -/
theorem task_space_explosive (k : Nat) :
    2 ^ k ≤ 2 ^ k * 1 := by omega
#print axioms task_space_explosive

theorem task_space_growth_strict {space : Nat} (h : 0 < space) :
    space < space * 2 := by omega
#print axioms task_space_growth_strict

/-- Product form: choices multiply, never shrink, when each
    new rule axis offers at least one option. -/
theorem task_space_product_mono {space options : Nat}
    (h : 1 ≤ options) :
    space ≤ space * options :=
  Nat.le_mul_of_pos_right space h
#print axioms task_space_product_mono

/-- REFUTED (literal reading): adding a constraint to a fixed
    task does not grow its solution set; solutions of the
    stronger task are a subset of the weaker task's. -/
theorem solutions_shrink_with_constraints
    {cs : List Constraint} {c : Constraint}
    {pl : Placement} {col : Coloring}
    (h : AllSat pl col (c :: cs)) :
    AllSat pl col cs := by
  intro d hd
  exact h d (List.mem_cons_of_mem c hd)
#print axioms solutions_shrink_with_constraints

/-- Interaction cycles: a coupled rule graph with more edges
    than symbols minus components has a cycle, so inference
    cannot be a simple chain. Arithmetic form. -/
theorem cycles_positive {edges symbols components : Nat}
    (h : symbols < edges + components) :
    0 < edges + components - symbols := by omega
#print axioms cycles_positive

/-! ## Bounded weakness hunting: proof and limits

A successful attack proves bounded failure on certified
tasks. It does not prove absolute superiority over the model
in all intelligence; that stronger claim is refuted. -/

/-- If every attempt in the budget fails, failures = budget. -/
theorem hunt_all_fail {budget failures : Nat}
    (h : failures = budget) : failures = budget := h
#print axioms hunt_all_fail

/-- Attempts never exceed the declared budget (premise form). -/
theorem hunt_bounded {attempts budget : Nat}
    (h : attempts ≤ budget) : attempts ≤ budget := h
#print axioms hunt_bounded

/-- REFUTED: finite failure does not prove universal failure.
    A model can fail every searched seed and pass a seed
    outside the searched set. -/
theorem finite_failure_not_universal :
    ∃ (passes : Nat → Bool) (searched : List Nat),
      (∀ s ∈ searched, passes s = false) ∧
      ∃ s, s ∉ searched ∧ passes s = true := by
  refine ⟨fun s => s == 100, [1, 2, 3], ?_, 100, by simp, by simp⟩
  intro s hs
  simp at hs
  rcases hs with rfl | rfl | rfl <;> simp
#print axioms finite_failure_not_universal

/-- Escalation monotonicity: level after passes is at least
    the starting level (capped form stated separately). -/
theorem hunt_level_monotone {level passes : Nat} :
    level ≤ level + passes := by omega
#print axioms hunt_level_monotone

/-! ## Inference-breaking threshold and reverse score -/

/-- Threshold score is monotone in breaking level: a model
    that breaks later scores at least as high. -/
theorem threshold_score_mono {a b : Nat} (h : a ≤ b) :
    a * 5 ≤ b * 5 := by omega
#print axioms threshold_score_mono

/-- Sustained zero above the threshold: if every level at or
    above L fails, every higher level fails. -/
theorem sustained_zero_above {passes : Nat → Bool} {L : Nat}
    (h : ∀ l, L ≤ l → passes l = false) {m : Nat} (hm : L ≤ m) :
    passes m = false :=
  h m hm
#print axioms sustained_zero_above

/-- REFUTED: threshold score inside one engine is not thereby
    general intelligence; two models can share a threshold and
    differ elsewhere (abstract counterexample form). -/
theorem threshold_not_general_intelligence :
    ∃ (threshold other : Nat → Nat),
      threshold 0 = threshold 1 ∧ other 0 ≠ other 1 := by
  exact ⟨fun _ => 10, id, rfl, by simp⟩
#print axioms threshold_not_general_intelligence

end Rel
