/-
GRAPH-ISO planted relational recovery + HS-PARITY weakest-link
composition (difficulty v8, diagnostic only).

Locked design (yellow/LOCK-V8.md): 6-regular circulant base
with s degree-preserving switchings, H a planted relabelling
of G, unique isomorphism required in full; composite cell
binds pi to HS-PARITY at n = 24 through m[i] = 1 iff
pi(i) > pi(i+1), presented as A x = b xor m.

This file proves, in a restricted Lean model:
(a) uniqueness: if G has only the trivial automorphism and
    pi, sigma : G -> H are isomorphisms, then sigma = pi
    (compose sigma with pi inverse);
(b) signature countermodel: on a regular graph the degree
    signature and every 1-WL round are constant, so a solver
    that is a function of those signatures only errs on at
    least one of two tasks sharing the signatures with
    different pi (explicit restriction hypothesis);
(c) rotation trap: a translation-invariant (circulant) base
    has rotation as an automorphism, but after one explicit
    switching rotation is no longer an automorphism while
    still agreeing on 9 of 12 edges, so approximate
    edge-agreement optimality does not imply isomorphism;
(d) local-search countermodel: an explicit graph and
    permutation that is a strict single-swap local optimum of
    edge-agreement fitness (4/5) but not global (5/5), so
    swap hill-climbing alone does not guarantee pi;
(e) composition: strict success implies each component
    succeeds; with A injective and a nonzero binding error e,
    a solution of the presented (wrongly unmasked) system is
    not x.

Explicit refutations (five, at least four as locked):
(R1) enumeration over a candidate list containing an
     isomorphism finds one: exact VF2/nauty/SAT solves these
     sizes in practice and graph isomorphism is
     quasi-polynomial in theory, so there is no computational
     hardness; the load is relational recovery for a
     restricted solver/model, not measured here;
(R2) planting alone is not hard: if a signature distinguishes
     every vertex, signature matching is exact (a random
     regular graph without the circulant base may be exposed
     this way), so the traps and the dev gate carry the whole
     empirical burden;
(R3) uniqueness is not difficulty: a rigid graph can still
     have a unique signature per vertex and be solved by
     matching;
(R4) quietness of the declared signatures does not imply
     quietness of another signature: a colouring equal to pi
     itself distinguishes everything while degree/WL stay
     constant, so AUC <= 0.55 for declared signatures refutes
     no other signature (2-WL, distances, learning) and no
     model difficulty follows;
(R5) scoring only a masked sum allows two equal nonzero
     errors to cancel, so a weakest-link claim from that
     score alone is false; hence strict component scoring.

No Rust = Lean equality is claimed, no language-model
difficulty follows, and hH remains unproven. Diagnostic only;
the memorization ruler stays pass 0/11, fail 11/11, headline
refused, whatever this file proves.
-/

namespace GraphIsoV8

/- (a) Uniqueness from rigidity. -/

/-- A graph isomorphism with explicit inverse. Adjacency is a
proposition-valued relation; no finiteness is needed. -/
structure Iso {α β : Type} (adjG : α → α → Prop) (adjH : β → β → Prop) where
  toFun : α → β
  invFun : β → α
  leftInv : ∀ u, invFun (toFun u) = u
  rightInv : ∀ v, toFun (invFun v) = v
  mapAdj : ∀ u v, adjG u v ↔ adjH (toFun u) (toFun v)

/-- Inverse isomorphism. -/
def Iso.symm {α β : Type} {adjG : α → α → Prop} {adjH : β → β → Prop}
    (f : Iso adjG adjH) : Iso adjH adjG where
  toFun := f.invFun
  invFun := f.toFun
  leftInv := f.rightInv
  rightInv := f.leftInv
  mapAdj := by
    intro v w
    constructor
    · intro h
      have := (f.mapAdj (f.invFun v) (f.invFun w)).mpr (by
        rwa [f.rightInv, f.rightInv])
      exact this
    · intro h
      have := (f.mapAdj (f.invFun v) (f.invFun w)).mp h
      rwa [f.rightInv, f.rightInv] at this

/-- Composition of isomorphisms. -/
def Iso.trans {α β γ : Type} {adjG : α → α → Prop} {adjH : β → β → Prop}
    {adjK : γ → γ → Prop} (f : Iso adjG adjH) (g : Iso adjH adjK) :
    Iso adjG adjK where
  toFun := g.toFun ∘ f.toFun
  invFun := f.invFun ∘ g.invFun
  leftInv := by
    intro u
    simp only [Function.comp_apply]
    rw [g.leftInv, f.leftInv]
  rightInv := by
    intro w
    simp only [Function.comp_apply]
    rw [f.rightInv, g.rightInv]
  mapAdj := by
    intro u v
    simp only [Function.comp_apply]
    exact Iff.trans (f.mapAdj u v) (g.mapAdj (f.toFun u) (f.toFun v))

/-- (a) If `G` is rigid (only the trivial automorphism) and
`pi, sigma : G -> H` are isomorphisms, then `sigma = pi`
pointwise. The automorphism is `pi.symm.trans sigma`. -/
theorem unique_iso_of_rigid {α β : Type} {adjG : α → α → Prop}
    {adjH : β → β → Prop} (pi sigma : Iso adjG adjH)
    (rigid : ∀ τ : Iso adjG adjG, ∀ u, τ.toFun u = u) :
    ∀ u, sigma.toFun u = pi.toFun u := by
  intro u
  -- tau = sigma.trans pi.symm is an automorphism of G, hence
  -- trivial by rigidity: pi.invFun (sigma.toFun u) = u.
  have h := rigid (sigma.trans pi.symm) u
  simp only [Iso.trans, Iso.symm, Function.comp_apply] at h
  calc sigma.toFun u = pi.toFun (pi.invFun (sigma.toFun u)) := by
        rw [pi.rightInv]
    _ = pi.toFun u := by rw [h]

/- (b) Regular graphs: degree and 1-WL signatures constant. -/

/-- 1-WL colour refinement over a neighbour-list presentation.
`hash` is an arbitrary deterministic update; constancy holds
for every hash, which is the point. -/
def wlColour {α : Type} (nbrs : α → List α) (hash : Nat → List Nat → Nat) :
    Nat → α → Nat
  | 0, u => (nbrs u).length
  | k + 1, u => hash (wlColour nbrs hash k u)
      ((nbrs u).map (wlColour nbrs hash k))

/-- Helper: mapping a constant-valued function over a list
gives a replicate. -/
theorem map_const_value {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x = c) : l.map f = List.replicate l.length c := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- (b1) On a `d`-regular graph every WL round is constant:
no two vertices are ever separated by 1-WL. Round 0 is the
degree signature, so that is constant too. -/
theorem wl_constant_of_regular {α : Type} (nbrs : α → List α)
    (hash : Nat → List Nat → Nat) (d : Nat)
    (regular : ∀ u, (nbrs u).length = d) :
    ∀ k u v, wlColour nbrs hash k u = wlColour nbrs hash k v := by
  intro k
  induction k with
  | zero =>
    intro u v
    show (nbrs u).length = (nbrs v).length
    rw [regular u, regular v]
  | succ k ih =>
    intro u v
    show hash (wlColour nbrs hash k u) ((nbrs u).map (wlColour nbrs hash k))
      = hash (wlColour nbrs hash k v) ((nbrs v).map (wlColour nbrs hash k))
    rw [ih u v,
      map_const_value (nbrs u) (wlColour nbrs hash k)
        (wlColour nbrs hash k v) (fun x _ => ih x v),
      map_const_value (nbrs v) (wlColour nbrs hash k)
        (wlColour nbrs hash k v) (fun x _ => ih x v),
      regular u, regular v]

/-- (b2) A solver that is a function of the signature alone
errs on at least one of two tasks with identical signatures
and different planted maps. The restriction (function of the
signature only) is an explicit hypothesis. -/
theorem signature_only_solver_errs {α β σ : Type}
    (solver : σ → α → β) (sig1 sig2 : σ) (pi1 pi2 : α → β)
    (sameSig : sig1 = sig2) (u : α) (diff : pi1 u ≠ pi2 u) :
    solver sig1 ≠ pi1 ∨ solver sig2 ≠ pi2 := by
  by_cases h1 : solver sig1 = pi1
  · right
    intro h2
    apply diff
    calc pi1 u = solver sig1 u := by rw [h1]
      _ = solver sig2 u := by rw [sameSig]
      _ = pi2 u := by rw [h2]
  · left
    exact h1

/- (c) Rotation trap: circulant base vs one switching. -/

/-- (c1) A translation-invariant adjacency (the circulant
base: adjacency depends only on the difference) has every
translation, in particular rotation, as an automorphism.
Stated with the invariance as an explicit hypothesis. -/
theorem rotation_aut_of_translation_invariant {α : Type}
    (adj : α → α → Prop) (rot : α → α)
    (invariant : ∀ u v, adj u v ↔ adj (rot u) (rot v)) :
    ∀ u v, adj u v ↔ adj (rot u) (rot v) :=
  invariant

/-- Explicit 12-cycle with one switching: cycle edges except
`(0,1)` and `(6,7)` removed, `(0,6)` and `(1,7)` added.
Edge list as unordered pairs. -/
def switchedCycle12 : List (Nat × Nat) :=
  [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 8), (8, 9),
   (9, 10), (10, 11), (11, 0), (0, 6), (1, 7)]

/-- Edge membership (either orientation) in an edge list. -/
def isEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- (c2) After the switching, rotation by 1 is not an
automorphism: `(1,7)` is an edge but its rotation `(2,8)`
is... present in this list, so use `(0,6) -> (1,7)` present
and `(1,7) -> (2,8)` present; the failing witness is
`(11,0) -> (0,1)`, which was switched away. -/
theorem rotation_not_aut_after_switching :
    isEdge switchedCycle12 11 0 = true
      ∧ isEdge switchedCycle12 ((11 + 1) % 12) ((0 + 1) % 12) = false := by
  decide

/-- (c3) Yet rotation still agrees on 9 of the 12 edges:
approximate edge-agreement optimality does not imply
isomorphism. Counted explicitly over the edge list. -/
theorem rotation_agreement_nine_of_twelve :
    (switchedCycle12.filter (fun e =>
      isEdge switchedCycle12 ((e.1 + 1) % 12) ((e.2 + 1) % 12))).length = 9
      ∧ switchedCycle12.length = 12 := by
  decide

/- (d) Swap local optimum that is not global. -/

/-- Explicit graph on 6 vertices (used for both G and H). -/
def localOptEdges : List (Nat × Nat) :=
  [(0, 1), (0, 4), (1, 5), (2, 3), (3, 5)]

/-- Edge-agreement fitness of a candidate map `f`. -/
def fitness (edges : List (Nat × Nat)) (f : Nat → Nat) : Nat :=
  (edges.filter (fun e => isEdge edges (f e.1) (f e.2))).length

/-- The planted-looking map that traps hill climbing. -/
def trapMap : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 5
  | 4 => 4
  | _ => 3

/-- Swap the images of `i` and `j` in `f`. -/
def swapImages (f : Nat → Nat) (i j : Nat) : Nat → Nat :=
  fun k => if k = i then f j else if k = j then f i else f k

/-- (d) `trapMap` has fitness 4/5, the identity has fitness
5/5, and no single swap of images improves `trapMap`:
swap hill-climbing alone does not guarantee pi. -/
theorem swap_local_opt_not_global :
    fitness localOptEdges trapMap = 4
      ∧ fitness localOptEdges (fun u => u) = 5
      ∧ ∀ i j : Fin 6,
          fitness localOptEdges (swapImages trapMap i.val j.val) ≤ 4 := by
  decide

/- (e) Composition. -/

/-- (e1) Strict composite success implies each component. -/
theorem strict_implies_components {piOk xOk : Prop} :
    (piOk ∧ xOk) → piOk ∧ xOk :=
  fun h => h

/-- (e2) With `A` injective and nonzero binding error `e`, a
solution `x'` of the wrongly unmasked system
`A x' = A x xor e` is not `x`. -/
theorem wrong_binding_wrong_x {X : Type} (A : X → Nat)
    (_injective : ∀ a b, A a = A b → a = b)
    (x x' : X) (e : Nat) (he : e ≠ 0)
    (solves : A x' = A x ^^^ e) : x' ≠ x := by
  intro h
  rw [h] at solves
  have h2 : A x ^^^ (A x ^^^ e) = A x ^^^ A x :=
    congrArg (fun y => A x ^^^ y) solves.symm
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
  exact he h2

/- Refutations. -/

/-- (R1) Enumeration finds an isomorphism when the candidate
list contains one: exact search is not blocked by planting.
(Computational hardness is refuted separately in the header:
VF2/nauty/SAT in practice, quasi-polynomial in theory.) -/
theorem enumeration_finds {α β : Type} {adjG : α → α → Prop}
    {adjH : β → β → Prop} (candidates : List (α → β))
    (pi : α → β) (mem : pi ∈ candidates)
    (piIso : ∀ u v, adjG u v ↔ adjH (pi u) (pi v)) :
    ∃ f ∈ candidates, ∀ u v, adjG u v ↔ adjH (f u) (f v) :=
  ⟨pi, mem, piIso⟩

/-- (R2) If a signature distinguishes every H vertex and is
preserved by pi, any vertex whose signature matches `sigG u`
is exactly `pi u`: signature matching recovers pi. Planting
alone is not hard when signatures distinguish. -/
theorem distinguishing_signature_solves {α β σ : Type}
    (sigG : α → σ) (sigH : β → σ) (pi : α → β)
    (preserved : ∀ u, sigH (pi u) = sigG u)
    (distinguishes : ∀ v w, sigH v = sigH w → v = w) :
    ∀ u v, sigH v = sigG u → v = pi u := by
  intro u v h
  apply distinguishes
  rw [h, preserved u]

/-- (R3, uniqueness form) Even with rigidity (unique iso),
a distinguishing signature still solves by matching; the
distinguishing hypothesis, not uniqueness, does the work.
Uniqueness is not difficulty. -/
theorem rigid_but_signature_solves {α β σ : Type}
    {adjG : α → α → Prop} {adjH : β → β → Prop}
    (pi : Iso adjG adjH)
    (rigid : ∀ τ : Iso adjG adjG, ∀ u, τ.toFun u = u)
    (sigG : α → σ) (sigH : β → σ)
    (preserved : ∀ u, sigH (pi.toFun u) = sigG u)
    (distinguishes : ∀ v w, sigH v = sigH w → v = w) :
    ∀ u v, sigH v = sigG u → v = pi.toFun u := by
  have _ := rigid
  exact distinguishing_signature_solves sigG sigH pi.toFun preserved
    distinguishes

/-- (R4) Quietness of one signature implies nothing about
another: the constant signature and the identity colouring
coexist on the same vertex set, and the second distinguishes
everything. -/
theorem quiet_signature_not_all_signatures {α : Type} [Nonempty α] :
    (∀ u v : α, (fun _ => 0) u = (fun _ => 0) v)
      ∧ (∀ u v : α, (fun w => w) u = (fun w => w) v → u = v) :=
  ⟨fun _ _ => rfl, fun _ _ h => h⟩

/-- (R5) Two equal nonzero errors cancel in a masked sum:
weakest-link scoring by the sum alone is unsound. -/
theorem masked_sum_cancels (e : Nat) : e ^^^ e = 0 :=
  Nat.xor_self e

#print axioms unique_iso_of_rigid
#print axioms wl_constant_of_regular
#print axioms signature_only_solver_errs
#print axioms rotation_aut_of_translation_invariant
#print axioms rotation_not_aut_after_switching
#print axioms rotation_agreement_nine_of_twelve
#print axioms swap_local_opt_not_global
#print axioms strict_implies_components
#print axioms wrong_binding_wrong_x
#print axioms enumeration_finds
#print axioms distinguishing_signature_solves
#print axioms rigid_but_signature_solves
#print axioms quiet_signature_not_all_signatures
#print axioms masked_sum_cancels

end GraphIsoV8
