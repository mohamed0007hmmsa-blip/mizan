/-
Description language v2: semantics, expressiveness, and
optimality *within the declared language / strategy space*.

Mohamed's principle: the format need not be the theoretically
shortest over all languages; it must be a smart, clear language
covering all shapes, taught to the model, and then the shortest
description *inside that language's bounds* is a provable notion.
Absolute shortest outside a language is refuted below: for any
drawing there is a language where its description has length 1,
so "shortest" without a fixed language is meaningless.
-/

/-- A region over the grid, as a predicate. -/
abbrev Region := Nat → Nat → Bool

/-- Region expressions of the DSL (boolean + transform core;
    primitives rect/circle/poly/... are base regions, and
    `cell` is the single-cell fallback primitive). -/
inductive Expr where
  | base : Region → Expr
  | cell : Nat → Nat → Expr
  | union : Expr → Expr → Expr
  | inter : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | xor : Expr → Expr → Expr
  | not : Expr → Expr
  | shift : Expr → Nat → Nat → Expr
  | mx : Expr → Nat → Expr
  | my : Expr → Nat → Expr

/-- DSL semantics. -/
def eval : Expr → Region
  | .base r => r
  | .cell cx cy => fun x y => x == cx && y == cy
  | .union a b => fun x y => eval a x y || eval b x y
  | .inter a b => fun x y => eval a x y && eval b x y
  | .sub a b => fun x y => eval a x y && !(eval b x y)
  | .xor a b => fun x y => xor (eval a x y) (eval b x y)
  | .not a => fun x y => !(eval a x y)
  | .shift a dx dy => fun x y =>
      if dx ≤ x ∧ dy ≤ y then eval a (x - dx) (y - dy) else false
  | .mx a w => fun x y => if x < w then eval a (w - 1 - x) y else false
  | .my a h => fun x y => if y < h then eval a x (h - 1 - y) else false

theorem eval_union (a b : Expr) (x y : Nat) :
    eval (.union a b) x y = (eval a x y || eval b x y) := rfl

theorem eval_sub_self (a : Expr) (x y : Nat) :
    eval (.sub a a) x y = false := by simp [eval]

theorem eval_xor_self (a : Expr) (x y : Nat) :
    eval (.xor a a) x y = false := by simp [eval]

theorem eval_not_not (a : Expr) (x y : Nat) :
    eval (.not (.not a)) x y = eval a x y := by simp [eval]

theorem eval_union_comm (a b : Expr) (x y : Nat) :
    eval (.union a b) x y = eval (.union b a) x y := by
  simp [eval, Bool.or_comm]

theorem eval_mx_mx (a : Expr) (w x y : Nat) (hx : x < w) :
    eval (.mx (.mx a w) w) x y = eval a x y := by
  have h1 : w - 1 - (w - 1 - x) = x := by omega
  have h2 : w - 1 - x < w := by omega
  simp [eval, hx, h2, h1]

theorem eval_shift_cell (cx cy dx dy : Nat) :
    eval (.shift (.cell cx cy) dx dy) (cx + dx) (cy + dy) = true := by
  simp [eval]

/-- Rows/cells fallback: union of single cells. -/
def cellsEncode : List (Nat × Nat) → Expr
  | [] => .base (fun _ _ => false)
  | (cx, cy) :: rest => .union (.cell cx cy) (cellsEncode rest)

theorem cellsEncode_correct (pts : List (Nat × Nat)) (x y : Nat) :
    eval (cellsEncode pts) x y = decide ((x, y) ∈ pts) := by
  induction pts with
  | nil => rfl
  | cons p pts ih =>
    obtain ⟨cx, cy⟩ := p
    simp only [cellsEncode, eval, ih, List.mem_cons, Prod.mk.injEq]
    congr 1

/-- A finite drawing (filled/empty abstraction; value classes
    ride along per paint in the encoder). -/
structure Drawing where
  w : Nat
  h : Nat
  cell : Nat → Nat → Bool

/-- Expressiveness: every finite drawing is describable.
    The filled-cell list inside bounds is the witness. -/
theorem every_drawing_describable (d : Drawing) :
    ∃ e : Expr, ∀ x y, x < d.w → y < d.h →
      eval e x y = d.cell x y := by
  let pts := ((List.range d.h).flatMap fun y =>
    (List.range d.w).map fun x => (x, y)).filter
      (fun p => d.cell p.1 p.2)
  refine ⟨cellsEncode pts, fun x y hx hy => ?_⟩
  rw [cellsEncode_correct]
  by_cases hc : d.cell x y = true
  · have hmem : (x, y) ∈ pts := by
      simp only [pts, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨⟨y, hy, x, hx, rfl⟩, hc⟩
    simp [hmem, hc]
  · have hf : d.cell x y = false := by
      cases h : d.cell x y with
      | true => exact absurd h hc
      | false => rfl
    have hmem : (x, y) ∉ pts := by
      simp [pts, hf]
    simp [hmem, hf]

/-- A description candidate with its length in the language. -/
structure Candidate where
  text : String
  len : Nat

/-- Optimum over a finite declared strategy space: the encoder
    enumerates the space and returns a shortest candidate. -/
def optimum : List Candidate → Option Candidate
  | [] => none
  | c :: cs =>
    match optimum cs with
    | none => some c
    | some o => if c.len ≤ o.len then some c else some o

theorem optimum_mem : ∀ (cs : List Candidate) (o : Candidate),
    optimum cs = some o → o ∈ cs := by
  intro cs
  induction cs with
  | nil => intro o h; cases h
  | cons c cs ih =>
    intro o h
    simp only [optimum] at h
    cases ho : optimum cs with
    | none =>
      rw [ho] at h
      injection h with h
      simp [← h]
    | some o' =>
      rw [ho] at h
      by_cases hle : c.len ≤ o'.len
      · simp [hle] at h
        simp [← h]
      · simp [hle] at h
        subst h
        exact List.mem_cons_of_mem c (ih o' ho)

theorem optimum_le : ∀ (cs : List Candidate) (o c : Candidate),
    optimum cs = some o → c ∈ cs → o.len ≤ c.len := by
  intro cs
  induction cs with
  | nil => intro o c h; cases h
  | cons a cs ih =>
    intro o c h hc
    simp only [optimum] at h
    cases ho : optimum cs with
    | none =>
      rw [ho] at h
      injection h with h
      subst h
      have : cs = [] := by
        cases cs with
        | nil => rfl
        | cons b bs =>
          exfalso
          simp only [optimum] at ho
          cases hb : optimum bs with
          | none => simp [hb] at ho
          | some v =>
            rw [hb] at ho
            by_cases hle : b.len ≤ v.len <;> simp [hle] at ho
      subst this
      simp at hc
      simp [← hc]
    | some o' =>
      rw [ho] at h
      by_cases hle : a.len ≤ o'.len
      · simp [hle] at h
        subst h
        cases hc with
        | head => exact Nat.le_refl _
        | tail _ hc' => exact Nat.le_trans hle (ih o' c ho hc')
      · simp [hle] at h
        subst h
        have hlt : o'.len ≤ a.len := Nat.le_of_not_le hle
        cases hc with
        | head => exact hlt
        | tail _ hc' => exact ih o' c ho hc'

/-- Optimality within the declared space: no candidate in the
    space is shorter than the encoder's answer. This is the
    exact, provable form of "shortest in this language". -/
theorem no_shorter_in_space (cs : List Candidate) (o c : Candidate)
    (h : optimum cs = some o) (hc : c ∈ cs) : ¬ c.len < o.len :=
  fun hlt => Nat.not_lt.mpr (optimum_le cs o c h hc) hlt

/-- Refutation of language-independent shortest: for any
    drawing there exists a "language" (decoder) in which a
    length-1 description denotes it. Hence shortest is only
    meaningful relative to a fixed taught language. -/
theorem no_absolute_shortest (d : Drawing) :
    ∃ decode : String → Drawing,
      decode "x" = d ∧ "x".length = 1 :=
  ⟨fun _ => d, rfl, rfl⟩

#print axioms cellsEncode_correct
#print axioms every_drawing_describable
#print axioms no_shorter_in_space
#print axioms no_absolute_shortest
