/-
  PropagatorCompleteness.lean — declared completeness scope of
  propagation certificates (integrated 2026-12-23 from the
  modern-math team4 proof-complexity round; plain Lean 4.36.0
  core, no Mathlib, standalone: compiled by lean/build.sh in its
  loop, not imported by Master.lean).

  THE DECLARATION. Propagation completeness is claimed ONLY inside
  the definite-Horn / forced-cell class: every clause has at most
  one positive literal (body cells force one head cell, or force a
  contradiction). Inside that class unit-propagation /
  forward-chaining closure is SOUND and COMPLETE: the closure is
  the least model, a cell is forced true in every model iff it is
  derived (or unsatisfiability is derived), and the derivation
  itself is the certificate — no branching is ever needed.

  OUTSIDE that class completeness is REFUTED, minimally: two
  cells, three clauses [(x0 or x1), (not x0 or x1), (x0 or not x1)]
  have the unique solution (true, true), both cells forced, yet
  unit propagation derives nothing; the single non-Horn clause is
  the breaker, and deleting any clause leaves exactly two
  solutions. A 2-cell unsat formula and an odd XOR triangle make
  the same point. In general UP derives nothing from any formula
  with no unit seed, however forced the answer is semantically.

  CERTIFICATE READING for the engine (crates/engine-uniqueness):
  the general drawing propagator is sound, not complete
  (Propagation.lean refutation R1: a unique solution it stalls
  on; percentage/mixed rules are not propagated at all). A
  "stalled" result therefore never means "not unique", and a
  propagation certificate proves uniqueness only by actually
  forcing every cell and re-checking every rule — never by a
  completeness claim over entangled rule sets. Where a family is
  beyond Horn, uniqueness evidence is the construction
  certificate or exhaustive search, different evidence that must
  not be conflated with a derivation certificate. The executable
  declaration is `propagate::declare_clause_encoding_scope`.

  BRANCHING BOUND, NAMED PROOF SYSTEM ONLY: any tree-like
  branching refutation (branch on a cell, leaf = falsified
  clause; no clause learning, no DAG sharing) of a formula whose
  clauses are duplicate-free of width at least n has at least
  2^n leaves and at least 2^n nodes; tight. LIMITS: the all-sign
  family realising width n already has 2^n clauses, so the bound
  is exponential in variables but only linear in that family's
  input size; it bounds neither DAG resolution, cutting planes,
  CDCL with learning, Gaussian elimination, nor construction
  certificates. Entanglement alone is not hardness (XOR cycle:
  one branch closes it).

  Model boundary: theorems about the abstract Horn/CNF models
  below. No Rust extraction is claimed; the Rust scope
  declaration is tested against these boundary cases, not proved
  equal to this file. Nothing here closes a measurement
  condition or moves sculpting.
-/

namespace PropagatorCompleteness

/- ================================================================
   Part 1. Horn rules and forward-chaining (unit propagation) closure
   A Horn clause is  body -> head,  head = none meaning body -> False.
   Facts are clauses with body = [].  In CNF this is a clause with at
   most one positive literal (proved below for the translation).
   ================================================================ -/

structure HornClause where
  body : List Nat
  head : Option Nat
deriving DecidableEq

/-- Assignment `a` satisfies a Horn clause: if every body cell is true
    then the head (if any) is true, and a goal clause body cannot be
    all true. -/
abbrev HornSat (a : Nat -> Bool) (c : HornClause) : Prop :=
  (∀ v ∈ c.body, a v = true) ->
    (∀ h, c.head = some h -> a h = true) /\ (c.head = none -> False)

abbrev HornSatAll (a : Nat -> Bool) (rules : List HornClause) : Prop :=
  ∀ c ∈ rules, HornSat a c

/-- Forward-chaining derivation: the unit-propagation closure, as an
    inductive predicate. A derivation is a finite certificate tree. -/
inductive Derives (rules : List HornClause) : Nat -> Prop where
  | step {c : HornClause} (hc : c ∈ rules) {h : Nat}
      (hhead : c.head = some h)
      (hbody : ∀ v ∈ c.body, Derives rules v) :
      Derives rules h

/-- The closure derives a contradiction: some goal clause body is
    fully derived. -/
abbrev DerivesFalse (rules : List HornClause) : Prop :=
  ∃ c ∈ rules, c.head = none /\ ∀ v ∈ c.body, Derives rules v

/-- Soundness: everything derived is true in every satisfying
    assignment. -/
theorem derives_sound {rules : List HornClause} {a : Nat -> Bool}
    (hsat : HornSatAll a rules) {v : Nat} (hd : Derives rules v) :
    a v = true := by
  induction hd with
  | step hc hhead hbody ih =>
    exact (hsat _ hc (fun v hv => ih v hv)).1 _ hhead

/-- The closure assignment: true exactly on derived cells. -/
noncomputable def closureAssign (rules : List HornClause) : Nat -> Bool :=
  fun v => @ite Bool (Derives rules v) (Classical.propDecidable _) true false

theorem closureAssign_true_iff {rules : List HornClause} {v : Nat} :
    closureAssign rules v = true <-> Derives rules v := by
  by_cases h : Derives rules v <;> simp [closureAssign, h]

/-- Completeness, model form: if no contradiction is derived, the
    closure assignment itself satisfies every rule. Hence it is a
    model, and by soundness the least one. -/
theorem horn_complete {rules : List HornClause}
    (h : ¬ DerivesFalse rules) :
    HornSatAll (closureAssign rules) rules := by
  intro c hc hbody
  constructor
  · intro h hhead_eq
    rw [closureAssign_true_iff]
    exact Derives.step hc hhead_eq
      (fun v hv => closureAssign_true_iff.mp (hbody v hv))
  · intro hnone
    exact h ⟨c, hc, hnone,
      fun v hv => closureAssign_true_iff.mp (hbody v hv)⟩

/-- Completeness, unsatisfiability form: rules have no model iff the
    closure derives a contradiction. Propagation alone decides Horn
    satisfiability; no branching is ever needed inside this class. -/
theorem horn_unsat_iff {rules : List HornClause} :
    (¬ ∃ a, HornSatAll a rules) <-> DerivesFalse rules := by
  constructor
  · intro h
    by_cases hf : DerivesFalse rules
    · exact hf
    · exact absurd ⟨closureAssign rules, horn_complete hf⟩ h
  · intro hf ⟨a, hsat⟩
    obtain ⟨c, hc, hnone, hbody⟩ := hf
    exact (hsat c hc
      (fun v hv => derives_sound hsat (hbody v hv))).2 hnone

/-- Forced-cell characterisation: a cell is true in every model iff
    it is derived or the rules are unsatisfiable-by-derivation.
    So inside Horn, propagation finds ALL forced cells, exactly. -/
theorem forced_iff_derives {rules : List HornClause} {v : Nat} :
    (∀ a, HornSatAll a rules -> a v = true) <->
      Derives rules v \/ DerivesFalse rules := by
  constructor
  · intro hforced
    by_cases hf : DerivesFalse rules
    · exact Or.inr hf
    · left
      have := hforced (closureAssign rules) (horn_complete hf)
      exact closureAssign_true_iff.mp this
  · intro h a hsat
    cases h with
    | inl hd => exact derives_sound hsat hd
    | inr hf =>
      obtain ⟨c, hc, hnone, hbody⟩ := hf
      exact absurd hnone
        (fun hn => (hsat c hc
          (fun u hu => derives_sound hsat (hbody u hu))).2 hn)

/-- Least model: closure-true cells are true in every model. -/
theorem closure_least {rules : List HornClause} {a : Nat -> Bool}
    (hsat : HornSatAll a rules) {v : Nat}
    (hv : closureAssign rules v = true) : a v = true :=
  derives_sound hsat (closureAssign_true_iff.mp hv)

/- ================================================================
   Part 2. General CNF, unit propagation, and its incompleteness
   Literal = (variable, polarity); polarity true = positive.
   ================================================================ -/

abbrev Lit := Nat × Bool

def negLit (l : Lit) : Lit := (l.1, !l.2)

def LitTrue (a : Nat -> Bool) (l : Lit) : Prop := a l.1 = l.2

abbrev ClauseSat (a : Nat -> Bool) (c : List Lit) : Prop :=
  ∃ l ∈ c, LitTrue a l

abbrev FormulaSat (a : Nat -> Bool) (cs : List (List Lit)) : Prop :=
  ∀ c ∈ cs, ClauseSat a c

/-- Unit propagation derivations: a literal is derived if it is a unit
    clause, or some clause containing it has every other literal
    falsified by earlier derivations. -/
inductive UPDerives (cs : List (List Lit)) : Lit -> Prop where
  | unit {c : List Lit} (hc : c ∈ cs) {l : Lit} (h : c = [l]) :
      UPDerives cs l
  | step {c : List Lit} {l : Lit} (hc : c ∈ cs) (hl : l ∈ c)
      (hothers : ∀ l' ∈ c, l' ≠ l -> UPDerives cs (negLit l')) :
      UPDerives cs l

theorem negLit_true_iff {a : Nat -> Bool} {l : Lit} :
    LitTrue a (negLit l) <-> ¬ LitTrue a l := by
  cases h : a l.1 <;> cases hp : l.2 <;> simp [LitTrue, negLit, h, hp]

/-- UP is sound for general CNF (completeness is what fails). -/
theorem up_sound {cs : List (List Lit)} {a : Nat -> Bool}
    (hsat : FormulaSat a cs) {l : Lit} (hd : UPDerives cs l) :
    LitTrue a l := by
  induction hd with
  | unit hc h =>
    obtain ⟨l', hl', htrue⟩ := hsat _ hc
    rw [h] at hl'
    simp at hl'
    rw [← hl']; exact htrue
  | step hc hl hothers ih =>
    rename_i c' lder
    obtain ⟨l', hl', htrue⟩ := hsat _ hc
    by_cases heq : l' = lder
    · rw [← heq]; exact htrue
    · exact absurd htrue
        (negLit_true_iff.mp (ih l' hl' heq))

/-- REFUTATION ENGINE: if every clause contains, for each of its
    literals, another literal distinct from it (in particular: no unit
    clause and no clause of repeated copies of one literal), then UP
    derives NOTHING — no seed, no first step, ever. This holds no
    matter how forced the solution is semantically. -/
theorem up_derives_nothing_of_no_unit {cs : List (List Lit)}
    (h : ∀ c ∈ cs, ∀ l ∈ c, ∃ l' ∈ c, l' ≠ l)
    {l : Lit} : ¬ UPDerives cs l := by
  intro hd
  induction hd with
  | unit hc hcl =>
    rename_i c' lder
    obtain ⟨l', hl', hne⟩ := h _ hc lder (by rw [hcl]; simp)
    rw [hcl] at hl'
    simp at hl'
    exact hne hl'
  | step hc hl hothers ih =>
    obtain ⟨l', hl', hne⟩ := h _ hc _ hl
    exact ih l' hl' hne

/-- Horn-ness of a CNF clause: at most one positive literal
    (stated as: any two positive literals in it are equal). -/
abbrev IsHornClause (c : List Lit) : Prop :=
  ∀ l ∈ c, ∀ l' ∈ c, l.2 = true -> l'.2 = true -> l = l'

/-- Translation of a Horn rule to CNF: body cells negative, head (if
    any) the single positive literal. -/
def hornToCNF (c : HornClause) : List Lit :=
  c.body.map (fun v => (v, false)) ++
    (match c.head with | some h => [(h, true)] | none => [])

theorem hornToCNF_isHorn (c : HornClause) : IsHornClause (hornToCNF c) := by
  intro l hl l' hl' hpos hpos'
  simp only [hornToCNF, List.mem_append, List.mem_map] at hl hl'
  cases hhead : c.head with
  | none =>
    rw [hhead] at hl hl'
    simp at hl hl'
    obtain ⟨v, -, rfl⟩ := hl
    simp at hpos
  | some h =>
    rw [hhead] at hl hl'
    simp at hl hl'
    rcases hl with ⟨v, -, rfl⟩ | rfl
    · simp at hpos
    · rcases hl' with ⟨v, -, rfl⟩ | rfl
      · simp at hpos'
      · rfl

/- ---- Minimal counterexamples outside Horn ---- -/

/-- Unique solution (true, true), no unit clause. The clause
    [(0,true),(1,true)] has two positive literals: the single
    non-Horn clause that breaks propagation completeness. -/
def uniqueCounter : List (List Lit) :=
  [[(0, true), (1, true)], [(0, false), (1, true)],
   [(0, true), (1, false)]]

theorem clauseSat_pair {a : Nat -> Bool} {l1 l2 : Lit} {c : List Lit}
    (hc : c = [l1, l2]) (h : ClauseSat a c) :
    LitTrue a l1 \/ LitTrue a l2 := by
  obtain ⟨l, hl, htrue⟩ := h
  rw [hc] at hl
  simp at hl
  rcases hl with rfl | rfl
  · exact Or.inl htrue
  · exact Or.inr htrue

theorem uniqueCounter_unique {a : Nat -> Bool}
    (hsat : FormulaSat a uniqueCounter) :
    a 0 = true /\ a 1 = true := by
  have h1 := clauseSat_pair (c := [(0, true), (1, true)]) rfl
    (hsat _ (by simp [uniqueCounter]))
  have h2 := clauseSat_pair (c := [(0, false), (1, true)]) rfl
    (hsat _ (by simp [uniqueCounter]))
  have h3 := clauseSat_pair (c := [(0, true), (1, false)]) rfl
    (hsat _ (by simp [uniqueCounter]))
  simp only [LitTrue] at h1 h2 h3
  cases h0 : a 0 <;> cases h1' : a 1 <;> simp [h0, h1'] at h1 h2 h3 ⊢

theorem uniqueCounter_sat : FormulaSat (fun _ => true) uniqueCounter := by
  intro c hc
  simp [uniqueCounter] at hc
  rcases hc with rfl | rfl | rfl <;> simp [ClauseSat, LitTrue]

/-- UP derives nothing on the unique-solution counterexample, although
    both cells are forced. Propagation completeness does NOT extend
    beyond Horn. -/
theorem uniqueCounter_up_nothing (l : Lit) :
    ¬ UPDerives uniqueCounter l :=
  up_derives_nothing_of_no_unit (by decide) 

theorem uniqueCounter_not_horn :
    ¬ IsHornClause [(0, true), (1, true)] := by
  intro h
  have := h (0, true) (by simp) (1, true) (by simp) rfl rfl
  simp at this

theorem uniqueCounter_other_clauses_horn :
    IsHornClause [(0, false), (1, true)] /\
    IsHornClause [(0, true), (1, false)] := by
  constructor <;> intro l hl l' hl' hp hp' <;>
    simp at hl hl' <;>
    rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl <;>
    simp_all

/-- Minimality: deleting any one clause of uniqueCounter admits a
    second solution distinct from (true, true). Exhibited explicitly:
    delete clause 1 -> (false,false); delete clause 2 -> (true,false);
    delete clause 3 -> (false,true). -/
theorem uniqueCounter_minimal :
    FormulaSat (fun v => if v = 0 then false else false)
        [[(0, false), (1, true)], [(0, true), (1, false)]] /\
    FormulaSat (fun v => if v = 0 then true else false)
        [[(0, true), (1, true)], [(0, true), (1, false)]] /\
    FormulaSat (fun v => if v = 0 then false else true)
        [[(0, true), (1, true)], [(0, false), (1, true)]] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro c hc <;>
    simp at hc <;>
    rcases hc with rfl | rfl <;> simp [ClauseSat, LitTrue]

/-- Unsat, no unit clause: all four sign combinations on two cells. -/
def unsatCounter : List (List Lit) :=
  [[(0, true), (1, true)], [(0, false), (1, true)],
   [(0, true), (1, false)], [(0, false), (1, false)]]

theorem unsatCounter_unsat (a : Nat -> Bool) :
    ¬ FormulaSat a unsatCounter := by
  intro hsat
  have h1 := clauseSat_pair (c := [(0, true), (1, true)]) rfl
    (hsat _ (by simp [unsatCounter]))
  have h2 := clauseSat_pair (c := [(0, false), (1, true)]) rfl
    (hsat _ (by simp [unsatCounter]))
  have h3 := clauseSat_pair (c := [(0, true), (1, false)]) rfl
    (hsat _ (by simp [unsatCounter]))
  have h4 := clauseSat_pair (c := [(0, false), (1, false)]) rfl
    (hsat _ (by simp [unsatCounter]))
  simp only [LitTrue] at h1 h2 h3 h4
  cases h0 : a 0 <;> cases h1' : a 1 <;> simp [h0, h1'] at h1 h2 h3 h4

theorem unsatCounter_up_nothing (l : Lit) :
    ¬ UPDerives unsatCounter l :=
  up_derives_nothing_of_no_unit (by decide)

/-- Entanglement alone is not hardness (Lean half; the small DPLL
    count is empirical P4): the odd XOR triangle is unsat with no unit
    clause and UP derives nothing, yet one branch closes it. -/
def xorTriangle : List (List Lit) :=
  [[(0, true), (1, true)], [(0, false), (1, false)],
   [(1, true), (2, true)], [(1, false), (2, false)],
   [(2, true), (0, true)], [(2, false), (0, false)]]

theorem xorTriangle_unsat (a : Nat -> Bool) :
    ¬ FormulaSat a xorTriangle := by
  intro hsat
  have key : ∀ i j : Nat, [(i, true), (j, true)] ∈ xorTriangle ->
      [(i, false), (j, false)] ∈ xorTriangle -> a i ≠ a j := by
    intro i j hpos hneg heq
    have hp := clauseSat_pair (c := [(i, true), (j, true)]) rfl (hsat _ hpos)
    have hn := clauseSat_pair (c := [(i, false), (j, false)]) rfl (hsat _ hneg)
    simp only [LitTrue] at hp hn
    cases hi : a i <;> cases hj : a j <;> simp [hi, hj] at hp hn heq
  have h01 := key 0 1 (by simp [xorTriangle]) (by simp [xorTriangle])
  have h12 := key 1 2 (by simp [xorTriangle]) (by simp [xorTriangle])
  have h20 := key 2 0 (by simp [xorTriangle]) (by simp [xorTriangle])
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [h0, h1, h2] at h01 h12 h20

theorem xorTriangle_up_nothing (l : Lit) :
    ¬ UPDerives xorTriangle l :=
  up_derives_nothing_of_no_unit (by decide)

/- ================================================================
   Part 3. Tree-like branching refutation certificates: lower bound
   A certificate is a binary tree; internal node branches on a cell
   (true/false), leaf must exhibit a clause falsified by the path
   assignment. No learning, no sharing between branches (tree-like).
   ================================================================ -/

inductive BTree where
  | leaf : BTree
  | node : BTree -> BTree -> BTree

def leaves : BTree -> Nat
  | .leaf => 1
  | .node l r => leaves l + leaves r

def treeSize : BTree -> Nat
  | .leaf => 1
  | .node l r => 1 + treeSize l + treeSize r

theorem leaves_pos (t : BTree) : 1 ≤ leaves t := by
  induction t with
  | leaf => simp [leaves]
  | node l r ihl ihr => simp [leaves]; omega

theorem leaves_le_size (t : BTree) : leaves t ≤ treeSize t := by
  induction t with
  | leaf => simp [leaves, treeSize]
  | node l r ihl ihr => simp [leaves, treeSize]; omega

/-- Every root-to-leaf path has length at least n. -/
def AllPathsAtLeast : Nat -> BTree -> Prop
  | 0, _ => True
  | _ + 1, .leaf => False
  | n + 1, .node l r => AllPathsAtLeast n l /\ AllPathsAtLeast n r

/-- Counting bound: depth-at-least-n everywhere forces >= 2^n leaves.
    This is the resolution/cutting-planes-style counting core: each
    added forced branching level at least doubles the certificate. -/
theorem leaves_ge_pow_of_depth {n : Nat} {t : BTree}
    (h : AllPathsAtLeast n t) : 2 ^ n ≤ leaves t := by
  induction n generalizing t with
  | zero => simp; exact leaves_pos t
  | succ n ih =>
    cases t with
    | leaf => exact False.elim h
    | node l r =>
      have hl := ih h.1
      have hr := ih h.2
      simp only [leaves]
      rw [Nat.pow_succ]
      omega

/-- Tightness: the full tree of depth n has exactly 2^n leaves. -/
def fullTree : Nat -> BTree
  | 0 => .leaf
  | n + 1 => .node (fullTree n) (fullTree n)

theorem fullTree_leaves (n : Nat) : leaves (fullTree n) = 2 ^ n := by
  induction n with
  | zero => simp [fullTree, leaves]
  | succ n ih => simp [fullTree, leaves, ih, Nat.pow_succ]; omega

/-- A clause is falsified by a partial assignment (list of literals
    set true) if the negation of each of its literals is assigned. -/
abbrev ClauseFalsifiedBy (p : List Lit) (c : List Lit) : Prop :=
  ∀ l ∈ c, negLit l ∈ p

theorem negLit_injective : Function.Injective negLit := by
  intro l l' h
  cases l with | mk v b =>
  cases l' with | mk v' b' =>
  simp [negLit] at h
  obtain ⟨rfl, hb⟩ := h
  cases b <;> cases b' <;> simp_all

/-- Falsifying a duplicate-free width-w clause needs at least w
    assigned literals: a leaf shallower than the clause width cannot
    close a branch. -/
theorem falsified_length_le {p c : List Lit} (hnd : c.Nodup)
    (h : ClauseFalsifiedBy p c) : c.length ≤ p.length := by
  induction c generalizing p with
  | nil => simp
  | cons l c ih =>
    have hmem : negLit l ∈ p := h l (by simp)
    have hnd' : c.Nodup := (List.nodup_cons.mp hnd).2
    have hnotmem : l ∉ c := (List.nodup_cons.mp hnd).1
    have h' : ClauseFalsifiedBy (p.erase (negLit l)) c := by
      intro l' hl'
      apply (List.mem_erase_of_ne ?_).mpr (h l' (by simp [hl']))
      intro heq
      apply hnotmem
      have hll : l' = l := negLit_injective heq
      rw [← hll]; exact hl'
    have ih' := ih hnd' h'
    have herase : (p.erase (negLit l)).length = p.length - 1 :=
      List.length_erase_of_mem hmem
    simp only [List.length_cons]
    have hple : 1 ≤ p.length := List.length_pos_of_mem hmem
    omega

/-- Tree-like branching refutation of a formula from partial
    assignment p: leaf = falsified clause; node = branch on a cell. -/
inductive Refutes (cs : List (List Lit)) : List Lit -> BTree -> Prop where
  | leaf {p : List Lit}
      (h : ∃ c ∈ cs, ClauseFalsifiedBy p c) :
      Refutes cs p .leaf
  | node {p : List Lit} {l r : BTree} {v : Nat}
      (hl : Refutes cs ((v, true) :: p) l)
      (hr : Refutes cs ((v, false) :: p) r) :
      Refutes cs p (.node l r)

/-- Soundness of branching certificates: a refutation from the empty
    assignment certifies unsatisfiability. -/
theorem refutes_sound {cs : List (List Lit)} {p : List Lit} {t : BTree}
    (href : Refutes cs p t) {a : Nat -> Bool}
    (hext : ∀ l ∈ p, LitTrue a l) : ¬ FormulaSat a cs := by
  induction href with
  | leaf h =>
    intro hsat
    obtain ⟨c, hc, hfalse⟩ := h
    obtain ⟨l, hl, htrue⟩ := hsat c hc
    exact negLit_true_iff.mp (hext _ (hfalse l hl)) htrue
  | node hl hr ihl ihr =>
    cases hv : a _ with
    | true =>
      apply ihl
      intro l hlmem
      simp at hlmem
      rcases hlmem with rfl | hlmem
      · exact hv
      · exact hext l hlmem
    | false =>
      apply ihr
      intro l hlmem
      simp at hlmem
      rcases hlmem with rfl | hlmem
      · exact hv
      · exact hext l hlmem

/-- MAIN LOWER BOUND: if every clause is duplicate-free of width at
    least n, any tree-like branching refutation from a partial
    assignment of length k has at least 2^(n-k) leaves. From the empty
    assignment: at least 2^n leaves, hence at least 2^n nodes of
    certificate. Each branch can falsify a width-n clause only after
    n assignments on its path, and both children must be certified. -/
theorem refutes_leaves_lower {cs : List (List Lit)} {n : Nat}
    (hwidth : ∀ c ∈ cs, c.Nodup /\ n ≤ c.length)
    {p : List Lit} {t : BTree} (href : Refutes cs p t) :
    2 ^ (n - p.length) ≤ leaves t := by
  induction href with
  | leaf h =>
    rename_i p'
    obtain ⟨c, hc, hfalse⟩ := h
    have hle := falsified_length_le (hwidth c hc).1 hfalse
    have hn : n ≤ p'.length := Nat.le_trans (hwidth c hc).2 hle
    have : n - p'.length = 0 := Nat.sub_eq_zero_of_le hn
    rw [this]
    simp [leaves]
  | node hl hr ihl ihr =>
    rename_i p' lt rt v'
    simp only [List.length_cons] at ihl ihr
    by_cases hn : n ≤ p'.length
    · have : n - p'.length = 0 := Nat.sub_eq_zero_of_le hn
      rw [this]
      simp
      exact leaves_pos _
    · have hn : p'.length < n := Nat.lt_of_not_le hn
      have hexp : n - p'.length = (n - (p'.length + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      simp only [leaves]
      omega

theorem refutes_size_lower {cs : List (List Lit)} {n : Nat}
    (hwidth : ∀ c ∈ cs, c.Nodup /\ n ≤ c.length)
    {t : BTree} (href : Refutes cs [] t) :
    2 ^ n ≤ treeSize t := by
  have h := refutes_leaves_lower hwidth href
  simp at h
  exact Nat.le_trans h (leaves_le_size t)

/-- REFUTATION of "short branching certificates always exist": for
    width-n duplicate-free clause families, no tree-like branching
    refutation certificate has fewer than 2^n leaves — e.g. at n = 20
    that is 1,048,576 leaves minimum, while a Horn derivation
    certificate for n forced cells can have length n (Part 1).
    Scope limit: tree-like, leaf = falsified clause only; DAG
    resolution, cutting planes, CDCL learning, and construction
    certificates are NOT bounded by this theorem. -/
theorem no_short_branching_certificate {cs : List (List Lit)} {n : Nat}
    (hwidth : ∀ c ∈ cs, c.Nodup /\ n ≤ c.length)
    {t : BTree} (href : Refutes cs [] t) :
    ¬ leaves t < 2 ^ n := by
  have h := refutes_leaves_lower hwidth href
  simp at h
  omega

theorem bound_at_20 : 2 ^ 20 = 1048576 := by decide

end PropagatorCompleteness

#print axioms PropagatorCompleteness.derives_sound
#print axioms PropagatorCompleteness.horn_complete
#print axioms PropagatorCompleteness.horn_unsat_iff
#print axioms PropagatorCompleteness.forced_iff_derives
#print axioms PropagatorCompleteness.closure_least
#print axioms PropagatorCompleteness.up_sound
#print axioms PropagatorCompleteness.up_derives_nothing_of_no_unit
#print axioms PropagatorCompleteness.hornToCNF_isHorn
#print axioms PropagatorCompleteness.uniqueCounter_unique
#print axioms PropagatorCompleteness.uniqueCounter_up_nothing
#print axioms PropagatorCompleteness.uniqueCounter_minimal
#print axioms PropagatorCompleteness.unsatCounter_unsat
#print axioms PropagatorCompleteness.unsatCounter_up_nothing
#print axioms PropagatorCompleteness.xorTriangle_unsat
#print axioms PropagatorCompleteness.xorTriangle_up_nothing
#print axioms PropagatorCompleteness.leaves_ge_pow_of_depth
#print axioms PropagatorCompleteness.fullTree_leaves
#print axioms PropagatorCompleteness.falsified_length_le
#print axioms PropagatorCompleteness.refutes_sound
#print axioms PropagatorCompleteness.refutes_leaves_lower
#print axioms PropagatorCompleteness.refutes_size_lower
#print axioms PropagatorCompleteness.no_short_branching_certificate
#print axioms PropagatorCompleteness.closureAssign_true_iff
#print axioms PropagatorCompleteness.negLit_true_iff
#print axioms PropagatorCompleteness.clauseSat_pair
#print axioms PropagatorCompleteness.uniqueCounter_sat
#print axioms PropagatorCompleteness.uniqueCounter_not_horn
#print axioms PropagatorCompleteness.uniqueCounter_other_clauses_horn
#print axioms PropagatorCompleteness.leaves_pos
#print axioms PropagatorCompleteness.leaves_le_size
#print axioms PropagatorCompleteness.negLit_injective
#print axioms PropagatorCompleteness.bound_at_20
