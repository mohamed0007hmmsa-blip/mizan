/-
  CodeCertificate.lean — executable certificate checking bridge
  (Mizan, 2026-12-19).

  Standalone: no imports, no Mathlib.  One owner: this file only
  (plus its composition into Master.lean / INDEX.md).

  Question.  The engine's constructive generation produces, per
  task, a recipe (the choices that determine the task), a prompt /
  spec text shown to the model, and an ideal grid.  A certificate
  checker is the executable gate that is supposed to accept a task
  into the headline measurement only when the certificate is
  exactly right.  What does checker acceptance actually prove,
  under exactly which premises, and what does it not prove?

  Model (§1).  A `System` is three types (Recipe, Grid, Prompt)
  with two deterministic functions: `reconstruct : Recipe → Grid`
  and `encode : Recipe → Prompt`.  The checker accepts a triple
  (recipe, ideal, prompt) iff BOTH equalities hold:
  `reconstruct recipe = ideal` and `encode recipe = prompt`.
  Nothing else is in the checker — in particular injectivity of
  `encode` is NOT built in; it is an explicit premise wherever
  uniqueness of the recipe behind a prompt is claimed (§2).

  What is proven:
    §2 acceptance iff reconstruction equals the ideal AND the
       prompt encodes the recipe; soundness and completeness
       separately; ideal uniqueness for a fixed recipe; recipe
       AND ideal uniqueness for a fixed prompt under the explicit
       premise that `encode` is injective; semantic uniqueness
       under the further explicit coverage premise (every grid
       satisfying the prompt semantics is certified by some
       recipe); mutation rejection (wrong grid, wrong prompt,
       mutated recipe under injectivity of `encode` or of
       `reconstruct`).
    §3 composition: injective encodings compose; a composed
       system (outer grid/prompt transforms) and a pair of
       certificates keep acceptance-iff and uniqueness under the
       same explicit injectivity premises; inner mutation stays
       rejected after composition.
    §4 a concrete executable instance: recipes are `List Nat`,
       the grid is built cell-pair by cell-pair
       (`a ↦ a, a+1`), the prompt is the length-prefixed recipe.
       Both functions are proven injective, lengths are exact,
       the concrete checker inherits iff / uniqueness / mutation
       rejection, and small examples accept/reject by kernel
       computation (`decide`, never native-code evaluation).
    §5 the implementation bridge, conditional form: IF an
       implementation function agrees with the abstract checker
       on every input (the correspondence premise, stated in the
       theorem), THEN its acceptance is exactly the two
       equalities and uniqueness transfers.

  Mandatory refutations (§6) — the boundaries, as theorems:
    * Acceptance WITHOUT injectivity does not prove prompt
      uniqueness: a constant system accepts two different
      recipes for the same prompt and ideal; the universal
      uniqueness claim without the injectivity premise is false.
      The same witness shows a mutated recipe can be accepted
      when `encode` collapses recipes, so mutation rejection
      needs its premise too.
    * Acceptance alone does not prove semantic uniqueness: with
      no coverage premise, an unrelated satisfaction relation
      can allow a second grid for an accepted prompt.
    * Injectivity alone does not prove acceptance, and neither
      half of the checker (grid match alone, prompt match alone)
      proves acceptance: both halves are load-bearing.
    * Composition without injectivity of the OUTER encoding
      loses uniqueness even when the inner encoding is injective.
    * The abstract checker does not prove anything about a Rust
      binary (or any implementation): a constant-true
      implementation accepts a bad certificate and a
      constant-false one rejects a good certificate, while the
      abstract checker does the opposite.  Stronger: agreement
      on ANY finite list of test certificates does not prove
      agreement on all inputs — for every finite test list there
      is an implementation agreeing on every test and disagreeing
      on a fresh certificate.  The correspondence premise in §5
      therefore cannot be discharged by finite testing alone; it
      must come from proof, verified compilation, or an
      explicitly stated testing assumption.  This file does not
      claim that premise for any real binary.
    * Sampling distinctness does not prove distribution
      non-stereotypy: for EVERY finite duplicate-free sample of
      seeds there is a sampler whose outputs on that sample are
      pairwise distinct, yet whose range is contained in the
      sample plus one extra value, which maps every seed outside
      the sample to that one value, which collides outside the
      sample, is not injective, and never outputs some value.
      A distinct finite sample is thus compatible with a
      maximally stereotyped sampler; non-stereotypy of a
      distribution needs distributional evidence, not a distinct
      sample.  (No probability model is formalised here; the
      formal content is range / collision / injectivity.)

  Scope, stated once: these are theorems about the explicit
  model above.  They do not prove that any Rust code implements
  `check`, that the engine's real prompt encoding is injective,
  that its sampler is non-stereotyped, or anything about general
  intelligence.  Each of those is a premise or an empirical
  question, named where it is used.  No empirical axioms are
  declared in this file, and every theorem carries an
  axioms-print line.
-/

namespace CodeCert

/-! ## §1 The model: recipe, reconstruction, encoding, checker -/

/-- Injectivity, spelled out (no library dependency): equal
outputs force equal inputs.  This is a premise to be supplied,
never a fact the checker manufactures. -/
def Inj {α β : Type} (f : α → β) : Prop :=
  ∀ a b, f a = f b → a = b

/-- A certificate system: recipes deterministically reconstruct
to grids and encode to prompts/specs. -/
structure System (Recipe Grid Prompt : Type) where
  reconstruct : Recipe → Grid
  encode : Recipe → Prompt

/-- The executable checker: accept iff the reconstruction equals
the claimed ideal AND the prompt is exactly the encoding of the
recipe.  Both halves, nothing else. -/
def check {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P]
    (r : R) (ideal : G) (prompt : P) : Bool :=
  decide (S.reconstruct r = ideal) && decide (S.encode r = prompt)

/-- Reconstruction is deterministic: one recipe, one grid. -/
theorem reconstruct_deterministic {R G P : Type} (S : System R G P) (r : R)
    (g₁ g₂ : G) (h₁ : g₁ = S.reconstruct r)
    (h₂ : g₂ = S.reconstruct r) : g₁ = g₂ := by
  rw [h₁, h₂]
#print axioms reconstruct_deterministic

/-- Encoding is deterministic: one recipe, one prompt. -/
theorem encode_deterministic {R G P : Type} (S : System R G P) (r : R)
    (p₁ p₂ : P) (h₁ : p₁ = S.encode r)
    (h₂ : p₂ = S.encode r) : p₁ = p₂ := by
  rw [h₁, h₂]
#print axioms encode_deterministic

/-! ## §2 Acceptance iff, uniqueness, mutation rejection -/

/-- THE checker characterisation: acceptance iff reconstruction
equals the ideal and the prompt encodes the recipe. -/
theorem check_accepts_iff {R G P : Type} (S : System R G P) [DecidableEq G]
    [DecidableEq P] (r : R) (ideal : G)
    (prompt : P) :
    check S r ideal prompt = true ↔
      S.reconstruct r = ideal ∧ S.encode r = prompt := by
  simp [check]
#print axioms check_accepts_iff

/-- Soundness, grid half: acceptance proves the ideal is the
reconstruction of the recipe. -/
theorem check_sound_grid {R G P : Type} (S : System R G P) [DecidableEq G]
    [DecidableEq P] (r : R) (ideal : G)
    (prompt : P) (h : check S r ideal prompt = true) :
    S.reconstruct r = ideal :=
  ((check_accepts_iff S r ideal prompt).mp h).1
#print axioms check_sound_grid

/-- Soundness, prompt half: acceptance proves the prompt is the
encoding of the recipe. -/
theorem check_sound_prompt {R G P : Type} (S : System R G P) [DecidableEq G]
    [DecidableEq P] (r : R) (ideal : G)
    (prompt : P) (h : check S r ideal prompt = true) :
    S.encode r = prompt :=
  ((check_accepts_iff S r ideal prompt).mp h).2
#print axioms check_sound_prompt

/-- Completeness: a correct certificate is accepted.  In
particular the engine's own (recipe, reconstruction, encoding)
triple always passes its checker. -/
theorem check_complete {R G P : Type} (S : System R G P) [DecidableEq G]
    [DecidableEq P] (r : R) (ideal : G)
    (prompt : P) (hg : S.reconstruct r = ideal)
    (hp : S.encode r = prompt) :
    check S r ideal prompt = true :=
  (check_accepts_iff S r ideal prompt).mpr ⟨hg, hp⟩
#print axioms check_complete

/-- Mutation rejection, grid: any ideal different from the
reconstruction is rejected, whatever the prompt. -/
theorem check_rejects_mutated_ideal {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P] (r : R)
    (ideal : G) (prompt : P)
    (h : ideal ≠ S.reconstruct r) :
    check S r ideal prompt = false := by
  cases hc : check S r ideal prompt with
  | false => rfl
  | true =>
    exact absurd (check_sound_grid S r ideal prompt hc).symm h
#print axioms check_rejects_mutated_ideal

/-- Mutation rejection, prompt: any prompt different from the
encoding is rejected, whatever the ideal. -/
theorem check_rejects_mutated_prompt {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P] (r : R)
    (ideal : G) (prompt : P)
    (h : prompt ≠ S.encode r) :
    check S r ideal prompt = false := by
  cases hc : check S r ideal prompt with
  | false => rfl
  | true =>
    exact absurd (check_sound_prompt S r ideal prompt hc).symm h
#print axioms check_rejects_mutated_prompt

/-- Ideal uniqueness for a fixed recipe and prompt: two accepted
ideals are equal.  No injectivity premise needed here. -/
theorem accepts_ideal_unique {R G P : Type} (S : System R G P) [DecidableEq G]
    [DecidableEq P] (r : R) (g₁ g₂ : G)
    (prompt : P) (h₁ : check S r g₁ prompt = true)
    (h₂ : check S r g₂ prompt = true) : g₁ = g₂ := by
  rw [← check_sound_grid S r g₁ prompt h₁,
    ← check_sound_grid S r g₂ prompt h₂]
#print axioms accepts_ideal_unique

/-- Recipe AND ideal uniqueness for a fixed prompt, under the
explicit premise that the prompt encoding is injective.  This is
the exact point where injectivity is load-bearing (§6 refutes
the claim without it). -/
theorem accepts_unique_of_inj_encode {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P]
    (hinj : Inj S.encode) (r₁ r₂ : R)
    (g₁ g₂ : G) (prompt : P)
    (h₁ : check S r₁ g₁ prompt = true)
    (h₂ : check S r₂ g₂ prompt = true) :
    r₁ = r₂ ∧ g₁ = g₂ := by
  have hr : r₁ = r₂ :=
    hinj r₁ r₂ (by
      rw [check_sound_prompt S r₁ g₁ prompt h₁,
        check_sound_prompt S r₂ g₂ prompt h₂])
  refine ⟨hr, ?_⟩
  rw [← check_sound_grid S r₁ g₁ prompt h₁,
    ← check_sound_grid S r₂ g₂ prompt h₂, hr]
#print axioms accepts_unique_of_inj_encode

/-- Exactly one certified pair per prompt: acceptance plus
injective encoding gives existence and uniqueness of the
(recipe, ideal) pair the prompt certifies. -/
theorem exactly_one_of_accepts_of_inj_encode {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P]
    (hinj : Inj S.encode) (r : R) (ideal : G)
    (prompt : P) (h : check S r ideal prompt = true) :
    ∃ r₀ ideal₀, check S r₀ ideal₀ prompt = true ∧
      ∀ r' ideal', check S r' ideal' prompt = true →
        r' = r₀ ∧ ideal' = ideal₀ := by
  refine ⟨r, ideal, h, fun r' ideal' h' => ?_⟩
  exact accepts_unique_of_inj_encode S hinj r' r ideal' ideal
    prompt h' h
#print axioms exactly_one_of_accepts_of_inj_encode

/-- Semantic uniqueness needs a coverage premise on top of
acceptance and injectivity: if every grid satisfying the prompt
semantics `Sat prompt` is certified by some recipe, then the
accepted ideal is the only satisfying grid.  §6 shows acceptance
without coverage proves no such thing. -/
theorem semantic_unique_of_accepts {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P]
    (Sat : P → G → Prop)
    (hinj : Inj S.encode)
    (hcover : ∀ (prompt : P) (g : G),
      Sat prompt g → ∃ r', check S r' g prompt = true)
    (r : R) (ideal : G) (prompt : P)
    (h : check S r ideal prompt = true) :
    ∀ g, Sat prompt g → g = ideal := by
  intro g hg
  obtain ⟨r', hr'⟩ := hcover prompt g hg
  exact (accepts_unique_of_inj_encode S hinj r' r g ideal
    prompt hr' h).2
#print axioms semantic_unique_of_accepts

/-- Mutation rejection, recipe (prompt side): under injective
encoding, a mutated recipe is rejected against the original
prompt, whatever ideal is claimed. -/
theorem check_rejects_mutated_recipe_of_inj_encode
    {R G P : Type} (S : System R G P) [DecidableEq G]
    [DecidableEq P]
    (hinj : Inj S.encode) (r r' : R) (ideal : G)
    (hne : r' ≠ r) :
    check S r' ideal (S.encode r) = false := by
  apply check_rejects_mutated_prompt
  intro hp
  exact hne (hinj r' r hp.symm)
#print axioms check_rejects_mutated_recipe_of_inj_encode

/-- Mutation rejection, recipe (grid side): under injective
reconstruction, a mutated recipe is rejected against the
original ideal, whatever prompt is claimed. -/
theorem check_rejects_mutated_recipe_of_inj_reconstruct
    {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P]
    (hinj : Inj S.reconstruct) (r r' : R)
    (prompt : P) (hne : r' ≠ r) :
    check S r' (S.reconstruct r) prompt = false := by
  apply check_rejects_mutated_ideal
  intro hg
  exact hne (hinj r' r hg.symm)
#print axioms check_rejects_mutated_recipe_of_inj_reconstruct

/-! ## §3 Composition -/

/-- Injective encodings compose. -/
theorem inj_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hg : Inj g) (hf : Inj f) : Inj (g ∘ f) := by
  intro a b h
  exact hf a b (hg (f a) (f b) h)
#print axioms inj_comp

/-- A composed system: outer transforms on grids and prompts
(e.g. a rendering layer over the core system). -/
def composeSystem {R G P Grid₂ Prompt₂ : Type}
    (S : System R G P) (f : G → Grid₂) (g : P → Prompt₂) :
    System R Grid₂ Prompt₂ where
  reconstruct := f ∘ S.reconstruct
  encode := g ∘ S.encode

/-- Composed acceptance iff the transformed reconstruction and
transformed encoding match the claimed outer ideal/prompt. -/
theorem compose_check_accepts_iff {R G P Grid₂ Prompt₂ : Type}
    (S : System R G P) [DecidableEq Grid₂]
    [DecidableEq Prompt₂] (f : G → Grid₂)
    (g : P → Prompt₂) (r : R) (ideal₂ : Grid₂)
    (prompt₂ : Prompt₂) :
    check (composeSystem S f g) r ideal₂ prompt₂ = true ↔
      f (S.reconstruct r) = ideal₂ ∧ g (S.encode r) = prompt₂ := by
  exact check_accepts_iff (composeSystem S f g) r ideal₂ prompt₂
#print axioms compose_check_accepts_iff

/-- Composition preserves acceptance forward: an accepted inner
certificate, transformed, is accepted by the composed checker. -/
theorem compose_check_of_check {R G P Grid₂ Prompt₂ : Type}
    (S : System R G P) [DecidableEq G] [DecidableEq P]
    [DecidableEq Grid₂]
    [DecidableEq Prompt₂] (f : G → Grid₂)
    (g : P → Prompt₂) (r : R) (ideal : G)
    (prompt : P) (h : check S r ideal prompt = true) :
    check (composeSystem S f g) r (f ideal) (g prompt) = true := by
  obtain ⟨hg, hp⟩ := (check_accepts_iff S r ideal prompt).mp h
  exact (compose_check_accepts_iff S f g r (f ideal)
    (g prompt)).mpr ⟨by rw [hg], by rw [hp]⟩
#print axioms compose_check_of_check

/-- Composed uniqueness: injective inner encoding AND injective
outer prompt transform give recipe/ideal uniqueness for a fixed
outer prompt.  §6 refutes this with a collapsing outer transform. -/
theorem compose_unique_of_inj {R G P Grid₂ Prompt₂ : Type}
    (S : System R G P) [DecidableEq Grid₂]
    [DecidableEq Prompt₂] (f : G → Grid₂)
    (g : P → Prompt₂) (hg : Inj g) (hinj : Inj S.encode)
    (r₁ r₂ : R) (g₁ g₂ : Grid₂) (prompt₂ : Prompt₂)
    (h₁ : check (composeSystem S f g) r₁ g₁ prompt₂ = true)
    (h₂ : check (composeSystem S f g) r₂ g₂ prompt₂ = true) :
    r₁ = r₂ ∧ g₁ = g₂ := by
  exact accepts_unique_of_inj_encode (composeSystem S f g)
    (inj_comp (f := S.encode) (g := g) hg hinj)
    r₁ r₂ g₁ g₂ prompt₂ h₁ h₂
#print axioms compose_unique_of_inj

/-- Inner recipe mutation stays rejected after composition,
under the two injectivity premises. -/
theorem compose_rejects_mutated_recipe {R G P Grid₂ Prompt₂ : Type}
    (S : System R G P) [DecidableEq Grid₂]
    [DecidableEq Prompt₂] (f : G → Grid₂)
    (g : P → Prompt₂) (hg : Inj g) (hinj : Inj S.encode)
    (r r' : R) (ideal₂ : Grid₂) (hne : r' ≠ r) :
    check (composeSystem S f g) r' ideal₂ (g (S.encode r)) =
      false := by
  exact check_rejects_mutated_recipe_of_inj_encode
    (composeSystem S f g)
    (inj_comp (f := S.encode) (g := g) hg hinj) r r' ideal₂ hne
#print axioms compose_rejects_mutated_recipe

/-- Pair checker: two certificates (e.g. two layers / two
tracks) checked together. -/
def checkPair {R₁ G₁ P₁ R₂ G₂ P₂ : Type}
    (S : System R₁ G₁ P₁) (T : System R₂ G₂ P₂)
    [DecidableEq G₁] [DecidableEq P₁] [DecidableEq G₂]
    [DecidableEq P₂] (r₁ : R₁) (ideal₁ : G₁)
    (prompt₁ : P₁) (r₂ : R₂) (ideal₂ : G₂)
    (prompt₂ : P₂) : Bool :=
  check S r₁ ideal₁ prompt₁ && check T r₂ ideal₂ prompt₂

/-- Pair acceptance iff both components accept. -/
theorem checkPair_accepts_iff {R₁ G₁ P₁ R₂ G₂ P₂ : Type}
    (S : System R₁ G₁ P₁) (T : System R₂ G₂ P₂)
    [DecidableEq G₁] [DecidableEq P₁]
    [DecidableEq G₂] [DecidableEq P₂]
    (r₁ : R₁) (ideal₁ : G₁) (prompt₁ : P₁)
    (r₂ : R₂) (ideal₂ : G₂) (prompt₂ : P₂) :
    checkPair S T r₁ ideal₁ prompt₁ r₂ ideal₂ prompt₂ = true ↔
      check S r₁ ideal₁ prompt₁ = true ∧
        check T r₂ ideal₂ prompt₂ = true := by
  simp [checkPair]
#print axioms checkPair_accepts_iff

/-- Pair uniqueness: injective encodings on both sides give
uniqueness of both recipes and both ideals for fixed prompts. -/
theorem checkPair_unique_of_inj {R₁ G₁ P₁ R₂ G₂ P₂ : Type}
    (S : System R₁ G₁ P₁) (T : System R₂ G₂ P₂)
    [DecidableEq G₁] [DecidableEq P₁]
    [DecidableEq G₂] [DecidableEq P₂]
    (hinjS : Inj S.encode) (hinjT : Inj T.encode)
    (r₁ r₁' : R₁) (g₁ g₁' : G₁) (prompt₁ : P₁)
    (r₂ r₂' : R₂) (g₂ g₂' : G₂) (prompt₂ : P₂)
    (h : checkPair S T r₁ g₁ prompt₁ r₂ g₂ prompt₂ = true)
    (h' : checkPair S T r₁' g₁' prompt₁ r₂' g₂' prompt₂ = true) :
    r₁ = r₁' ∧ g₁ = g₁' ∧ r₂ = r₂' ∧ g₂ = g₂' := by
  obtain ⟨hS, hT⟩ :=
    (checkPair_accepts_iff S T r₁ g₁ prompt₁ r₂ g₂ prompt₂).mp h
  obtain ⟨hS', hT'⟩ :=
    (checkPair_accepts_iff S T r₁' g₁' prompt₁ r₂' g₂'
      prompt₂).mp h'
  obtain ⟨ha, hb⟩ := accepts_unique_of_inj_encode S hinjS
    r₁ r₁' g₁ g₁' prompt₁ hS hS'
  obtain ⟨hc, hd⟩ := accepts_unique_of_inj_encode T hinjT
    r₂ r₂' g₂ g₂' prompt₂ hT hT'
  exact ⟨ha, hb, hc, hd⟩
#print axioms checkPair_unique_of_inj

/-! ## §4 Concrete executable instance -/

/-- Concrete reconstruction: each recipe choice `a` lays down the
cell pair `a, a+1`, in order.  Deterministic by construction. -/
def buildGrid : List Nat → List Nat
  | [] => []
  | a :: r => a :: (a + 1) :: buildGrid r

/-- Concrete prompt encoding: length-prefixed recipe. -/
def encodeRecipe (r : List Nat) : List Nat :=
  r.length :: r

/-- The concrete system. -/
def concreteSystem : System (List Nat) (List Nat) (List Nat) where
  reconstruct := buildGrid
  encode := encodeRecipe

/-- The concrete executable checker. -/
def checkCert (r ideal prompt : List Nat) : Bool :=
  check concreteSystem r ideal prompt

/-- Grid length is exactly twice the recipe length, all sizes. -/
theorem buildGrid_length (r : List Nat) :
    (buildGrid r).length = 2 * r.length := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [buildGrid, ih]; omega
#print axioms buildGrid_length

/-- Prompt length is exactly recipe length plus the prefix. -/
theorem encodeRecipe_length (r : List Nat) :
    (encodeRecipe r).length = r.length + 1 := rfl
#print axioms encodeRecipe_length

/-- Concrete reconstruction is injective: distinct recipes give
distinct grids (proven from the recursion, no premise). -/
theorem buildGrid_inj : Inj buildGrid := by
  intro r₁
  induction r₁ with
  | nil =>
    intro r₂ h
    cases r₂ with
    | nil => rfl
    | cons b r₂ => simp [buildGrid] at h
  | cons a r₁ ih =>
    intro r₂ h
    cases r₂ with
    | nil => simp [buildGrid] at h
    | cons b r₂ =>
      simp only [buildGrid, List.cons.injEq] at h
      obtain ⟨rfl, -, htail⟩ := h
      rw [ih r₂ htail]
#print axioms buildGrid_inj

/-- Concrete prompt encoding is injective: the prompt determines
the recipe (its tail IS the recipe). -/
theorem encodeRecipe_inj : Inj encodeRecipe := by
  intro r₁ r₂ h
  simp only [encodeRecipe, List.cons.injEq] at h
  exact h.2
#print axioms encodeRecipe_inj

/-- Distinct recipes give distinct grids and distinct prompts. -/
theorem concrete_distinct_recipes {r r' : List Nat}
    (h : r ≠ r') :
    buildGrid r ≠ buildGrid r' ∧
      encodeRecipe r ≠ encodeRecipe r' :=
  ⟨fun hg => h (buildGrid_inj r r' hg),
   fun hp => h (encodeRecipe_inj r r' hp)⟩
#print axioms concrete_distinct_recipes

/-- Concrete checker characterisation. -/
theorem checkCert_accepts_iff (r ideal prompt : List Nat) :
    checkCert r ideal prompt = true ↔
      buildGrid r = ideal ∧ encodeRecipe r = prompt := by
  exact check_accepts_iff concreteSystem r ideal prompt
#print axioms checkCert_accepts_iff

/-- The engine's own concrete certificate is accepted. -/
theorem checkCert_accepts_own (r : List Nat) :
    checkCert r (buildGrid r) (encodeRecipe r) = true :=
  (checkCert_accepts_iff r (buildGrid r)
    (encodeRecipe r)).mpr ⟨rfl, rfl⟩
#print axioms checkCert_accepts_own

/-- Concrete prompt uniqueness, unconditional (injectivity was
proven above, not assumed): two accepted certificates for one
prompt have the same recipe and the same ideal. -/
theorem checkCert_unique (r r' ideal ideal' prompt : List Nat)
    (h : checkCert r ideal prompt = true)
    (h' : checkCert r' ideal' prompt = true) :
    r = r' ∧ ideal = ideal' := by
  exact accepts_unique_of_inj_encode concreteSystem
    encodeRecipe_inj r r' ideal ideal' prompt h h'
#print axioms checkCert_unique

/-- Concrete mutation rejection, recipe: a mutated recipe is
rejected against the original prompt for every claimed ideal. -/
theorem checkCert_rejects_mutated_recipe {r r' : List Nat}
    (hne : r' ≠ r) (ideal : List Nat) :
    checkCert r' ideal (encodeRecipe r) = false := by
  exact check_rejects_mutated_recipe_of_inj_encode concreteSystem
    encodeRecipe_inj r r' ideal hne
#print axioms checkCert_rejects_mutated_recipe

/-- Concrete mutation rejection, ideal: a mutated ideal is
rejected for every claimed prompt. -/
theorem checkCert_rejects_mutated_ideal {r ideal : List Nat}
    (hne : ideal ≠ buildGrid r) (prompt : List Nat) :
    checkCert r ideal prompt = false := by
  exact check_rejects_mutated_ideal concreteSystem r ideal
    prompt hne
#print axioms checkCert_rejects_mutated_ideal

/-- Concrete mutation rejection, prompt: a mutated prompt is
rejected for every claimed ideal. -/
theorem checkCert_rejects_mutated_prompt {r prompt : List Nat}
    (hne : prompt ≠ encodeRecipe r) (ideal : List Nat) :
    checkCert r ideal prompt = false := by
  exact check_rejects_mutated_prompt concreteSystem r ideal
    prompt hne
#print axioms checkCert_rejects_mutated_prompt

/-- Worked example, accepted (kernel computation). -/
theorem checkCert_example_accepts :
    checkCert [1, 2] [1, 2, 2, 3] [2, 1, 2] = true := by decide
#print axioms checkCert_example_accepts

/-- Worked examples, each single mutation rejected: recipe,
ideal, and prompt mutations respectively. -/
theorem checkCert_example_rejects_mutations :
    checkCert [1, 3] [1, 2, 2, 3] [2, 1, 2] = false ∧
    checkCert [1, 2] [1, 2, 2, 4] [2, 1, 2] = false ∧
    checkCert [1, 2] [1, 2, 2, 3] [2, 1, 3] = false := by
  decide
#print axioms checkCert_example_rejects_mutations

/-! ## §5 Implementation bridge (conditional) -/

/-- THE bridge, with its premise visible: IF an implementation
agrees with the abstract checker on every input, THEN its
acceptance is exactly reconstruction-equals-ideal plus
prompt-encodes-recipe.  §6 proves the premise cannot be dropped
or replaced by finite testing. -/
theorem impl_bridge_of_correspondence {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P]
    (impl : R → G → P → Bool)
    (hcorr : ∀ r ideal prompt,
      impl r ideal prompt = check S r ideal prompt)
    (r : R) (ideal : G) (prompt : P) :
    impl r ideal prompt = true ↔
      S.reconstruct r = ideal ∧ S.encode r = prompt := by
  rw [hcorr r ideal prompt]
  exact check_accepts_iff S r ideal prompt
#print axioms impl_bridge_of_correspondence

/-- Uniqueness transfers to an implementation under the same
correspondence premise plus injective encoding. -/
theorem impl_unique_of_correspondence {R G P : Type} (S : System R G P)
    [DecidableEq G] [DecidableEq P]
    (impl : R → G → P → Bool)
    (hcorr : ∀ r ideal prompt,
      impl r ideal prompt = check S r ideal prompt)
    (hinj : Inj S.encode)
    (r₁ r₂ : R) (g₁ g₂ : G) (prompt : P)
    (h₁ : impl r₁ g₁ prompt = true)
    (h₂ : impl r₂ g₂ prompt = true) :
    r₁ = r₂ ∧ g₁ = g₂ := by
  rw [hcorr] at h₁ h₂
  exact accepts_unique_of_inj_encode S hinj r₁ r₂ g₁ g₂ prompt
    h₁ h₂
#print axioms impl_unique_of_correspondence

/-! ## §6 Refutations — what acceptance does not prove -/

/-- The collapsing witness system: every recipe reconstructs to
`0` and encodes to `0`. -/
def constSystem : System Bool Nat Nat where
  reconstruct := fun _ => 0
  encode := fun _ => 0

/-- REFUTATION: checker acceptance without injectivity does not
prove prompt uniqueness.  The universal claim (any system, two
accepted recipes for one prompt are equal) is false: the
collapsing system accepts both `true` and `false` for prompt
`0`, ideal `0`, and neither its encoding nor its reconstruction
is injective. -/
theorem refute_acceptance_without_inj_proves_uniqueness :
    ¬ (∀ {R G P : Type} (S : System R G P) [DecidableEq G]
        [DecidableEq P] (r₁ r₂ : R)
        (g₁ g₂ : G) (prompt : P),
        check S r₁ g₁ prompt = true →
        check S r₂ g₂ prompt = true → r₁ = r₂) ∧
    check constSystem true 0 0 = true ∧
    check constSystem false 0 0 = true ∧
    (true : Bool) ≠ false ∧
    ¬ Inj constSystem.encode ∧
    ¬ Inj constSystem.reconstruct := by
  refine ⟨?_, rfl, rfl, by decide, ?_, ?_⟩
  · intro h
    have := h constSystem true false 0 0 0 rfl rfl
    cases this
  · intro hinj
    have := hinj true false rfl
    cases this
  · intro hinj
    have := hinj true false rfl
    cases this
#print axioms refute_acceptance_without_inj_proves_uniqueness

/-- REFUTATION: mutation rejection also needs its premise — in
the collapsing system the mutated recipe `false` is accepted
against the original recipe `true`'s prompt and ideal. -/
theorem refute_mutation_rejection_without_inj :
    check constSystem true 0 0 = true ∧
    check constSystem false 0 (constSystem.encode true) = true ∧
    (false : Bool) ≠ true := by
  exact ⟨rfl, rfl, by decide⟩
#print axioms refute_mutation_rejection_without_inj

/-- REFUTATION: acceptance alone does not prove semantic
uniqueness.  Without the coverage premise of
`semantic_unique_of_accepts`, a satisfaction relation can allow
a second grid for an accepted prompt. -/
theorem refute_acceptance_proves_semantic_uniqueness :
    ∃ Sat : List Nat → List Nat → Prop,
      checkCert [1, 2] [1, 2, 2, 3] [2, 1, 2] = true ∧
      Sat [2, 1, 2] [1, 2, 2, 3] ∧
      ∃ g, g ≠ [1, 2, 2, 3] ∧ Sat [2, 1, 2] g :=
  ⟨fun _ _ => True, checkCert_example_accepts, trivial,
   [0], by decide, trivial⟩
#print axioms refute_acceptance_proves_semantic_uniqueness

/-- REFUTATION: injectivity alone does not prove acceptance —
the concrete encoding is injective, yet a wrong ideal for that
very prompt is rejected.  Injectivity is about uniqueness, not
correctness. -/
theorem refute_inj_alone_proves_acceptance :
    Inj encodeRecipe ∧
    checkCert [1] [9] (encodeRecipe [1]) = false := by
  exact ⟨encodeRecipe_inj, by decide⟩
#print axioms refute_inj_alone_proves_acceptance

/-- REFUTATION: neither half of the checker alone proves
acceptance — grid match with wrong prompt rejects, and prompt
match with wrong grid rejects.  Both halves are load-bearing. -/
theorem refute_one_half_proves_acceptance :
    (buildGrid [1] = [1, 2] ∧ checkCert [1] [1, 2] [9] = false) ∧
    (encodeRecipe [1] = [1, 1] ∧
      checkCert [1] [9] [1, 1] = false) := by
  decide
#print axioms refute_one_half_proves_acceptance

/-- REFUTATION: composition without injectivity of the OUTER
prompt transform loses uniqueness, even with the proven-injective
inner encoding: collapsing every prompt to `[]` lets two distinct
recipes accept under one outer prompt. -/
theorem refute_composition_without_outer_inj :
    Inj encodeRecipe ∧
    ¬ Inj ((fun _ : List Nat => ([] : List Nat)) ∘ encodeRecipe) ∧
    check (composeSystem concreteSystem id
        (fun _ : List Nat => ([] : List Nat)))
        [0] (buildGrid [0]) [] = true ∧
    check (composeSystem concreteSystem id
        (fun _ : List Nat => ([] : List Nat)))
        [1] (buildGrid [1]) [] = true ∧
    ([0] : List Nat) ≠ [1] := by
  refine ⟨encodeRecipe_inj, ?_, ?_, ?_, by decide⟩
  · intro hinj
    have := hinj [0] [1] rfl
    cases this
  · exact (compose_check_accepts_iff concreteSystem id
      (fun _ : List Nat => ([] : List Nat)) [0] (buildGrid [0])
      []).mpr ⟨rfl, rfl⟩
  · exact (compose_check_accepts_iff concreteSystem id
      (fun _ : List Nat => ([] : List Nat)) [1] (buildGrid [1])
      []).mpr ⟨rfl, rfl⟩
#print axioms refute_composition_without_outer_inj

/-- REFUTATION: the abstract checker does not prove anything
about an implementation (e.g. a Rust binary).  A constant-true
implementation accepts a certificate the abstract checker
rejects, and a constant-false implementation rejects one it
accepts.  Without the correspondence premise of §5, abstract
acceptance and binary behaviour are unrelated. -/
theorem refute_abstract_checker_proves_impl :
    (∃ impl : List Nat → List Nat → List Nat → Bool,
      impl [0] [0] [0] = true ∧ checkCert [0] [0] [0] = false) ∧
    (∃ impl : List Nat → List Nat → List Nat → Bool,
      impl [1, 2] [1, 2, 2, 3] [2, 1, 2] = false ∧
      checkCert [1, 2] [1, 2, 2, 3] [2, 1, 2] = true) := by
  exact ⟨⟨fun _ _ _ => true, rfl, by decide⟩,
    ⟨fun _ _ _ => false, rfl, checkCert_example_accepts⟩⟩
#print axioms refute_abstract_checker_proves_impl

/-- Helper: a member of a list of naturals is at most the sum. -/
theorem mem_le_sum_nat {a : Nat} {l : List Nat} (h : a ∈ l) :
    a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.sum_cons]
    cases h with
    | head => omega
    | tail _ h => have := ih h; omega
#print axioms mem_le_sum_nat

/-- Helper: every finite list of naturals misses a natural. -/
theorem exists_nat_not_mem (l : List Nat) : ∃ n, n ∉ l :=
  ⟨l.sum + 1, fun h => by have := mem_le_sum_nat h; omega⟩
#print axioms exists_nat_not_mem

/-- The test-flipping implementation: agrees with the abstract
checker on the listed tests, flips its answer elsewhere. -/
def flipImpl (tests : List (List Nat × List Nat × List Nat))
    (t : List Nat × List Nat × List Nat) : Bool :=
  if t ∈ tests then checkCert t.1 t.2.1 t.2.2
  else !(checkCert t.1 t.2.1 t.2.2)

/-- REFUTATION (strong form): agreement on any finite list of
test certificates does not prove implementation correspondence.
For every finite test list there is an implementation agreeing
with the abstract checker on every test and disagreeing on a
fresh certificate.  Finite testing alone therefore cannot
discharge the §5 premise. -/
theorem refute_finite_tests_prove_impl
    (tests : List (List Nat × List Nat × List Nat)) :
    ∃ impl : (List Nat × List Nat × List Nat) → Bool,
      (∀ t ∈ tests,
        impl t = checkCert t.1 t.2.1 t.2.2) ∧
      ∃ t, impl t ≠ checkCert t.1 t.2.1 t.2.2 := by
  refine ⟨flipImpl tests, ?_, ?_⟩
  · intro t ht
    simp [flipImpl, ht]
  · -- A fresh certificate: recipe longer than any tested recipe.
    generalize hbound :
      (tests.map (fun t => t.1.length)).sum = bound
    refine ⟨(List.replicate (bound + 1) 0, [], []), ?_⟩
    have hnot : (List.replicate (bound + 1) 0, ([] : List Nat),
        ([] : List Nat)) ∉ tests := by
      intro hmem
      have hlen : (List.replicate (bound + 1) 0).length ∈
          tests.map (fun t => t.1.length) :=
        List.mem_map_of_mem (f := fun t => t.1.length) hmem
      rw [List.length_replicate] at hlen
      have := mem_le_sum_nat hlen
      omega
    simp [flipImpl, hnot]
#print axioms refute_finite_tests_prove_impl

/-- The stereotyped sampler: identity on the sample, one fixed
value everywhere else. -/
def stereotypedSampler (sample : List Nat) (n : Nat) : Nat :=
  if n ∈ sample then n else sample.sum + 1

/-- REFUTATION: sampling distinctness does not prove distribution
non-stereotypy.  For every finite duplicate-free sample of seeds
there is a sampler that is pairwise distinct ON the sample, yet
maps every seed outside the sample to one single value, has
range contained in the sample plus that value, collides outside
the sample, is not injective, and never outputs `sample.sum + 2`.
A distinct sample is compatible with a stereotyped sampler. -/
theorem refute_sample_distinctness_proves_nonstereotypy
    (sample : List Nat) (hnd : sample.Nodup) :
    ∃ sampler : Nat → Nat,
      (sample.map sampler).Nodup ∧
      (∀ n, n ∉ sample → sampler n = sample.sum + 1) ∧
      (∀ n, sampler n ∈ sample ∨ sampler n = sample.sum + 1) ∧
      sampler (sample.sum + 1) = sampler (sample.sum + 2) ∧
      sample.sum + 1 ≠ sample.sum + 2 ∧
      ¬ Inj sampler ∧
      ¬ ∃ n, sampler n = sample.sum + 2 := by
  have hmap_id : ∀ (l : List Nat) (f : Nat → Nat),
      (∀ x ∈ l, f x = x) → l.map f = l := by
    intro l
    induction l with
    | nil => intro f _; rfl
    | cons a l ih =>
      intro f hf
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨hf a (by simp),
        ih f (fun x hx => hf x (List.mem_cons_of_mem a hx))⟩
  have hnot1 : sample.sum + 1 ∉ sample :=
    fun h => by have := mem_le_sum_nat h; omega
  have hnot2 : sample.sum + 2 ∉ sample :=
    fun h => by have := mem_le_sum_nat h; omega
  refine ⟨stereotypedSampler sample,
    ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩
  · rw [hmap_id sample _
      (fun x hx => by simp [stereotypedSampler, hx])]
    exact hnd
  · intro n hn
    simp [stereotypedSampler, hn]
  · intro n
    by_cases hn : n ∈ sample
    · exact Or.inl (by simp [stereotypedSampler, hn])
    · exact Or.inr (by simp [stereotypedSampler, hn])
  · simp [stereotypedSampler, hnot1, hnot2]
  · intro hinj
    have hcoll : stereotypedSampler sample (sample.sum + 1) =
        stereotypedSampler sample (sample.sum + 2) := by
      simp [stereotypedSampler, hnot1, hnot2]
    have := hinj _ _ hcoll
    omega
  · rintro ⟨n, hn⟩
    by_cases hmem : n ∈ sample
    · simp [stereotypedSampler, hmem] at hn
      have := mem_le_sum_nat hmem
      omega
    · simp [stereotypedSampler, hmem] at hn
#print axioms refute_sample_distinctness_proves_nonstereotypy

/-- REFUTATION (corollary form): distinct outputs on a sample do
not prove the sampler injective — the universal claim is false. -/
theorem refute_distinct_sample_proves_injective_sampler :
    ¬ ∀ (sampler : Nat → Nat) (sample : List Nat),
      sample.Nodup → (sample.map sampler).Nodup → Inj sampler := by
  intro h
  obtain ⟨sampler, hdist, -, -, -, -, hnotinj, -⟩ :=
    refute_sample_distinctness_proves_nonstereotypy [0, 1] (by
      decide)
  exact hnotinj (h sampler [0, 1] (by decide) hdist)
#print axioms refute_distinct_sample_proves_injective_sampler

/-! ## §7 Master theorem of this file -/

/-- Assembled bridge: concrete acceptance iff, concrete prompt
uniqueness, concrete mutation rejection, the conditional
implementation bridge, and the three boundary refutations
(no injectivity ⇒ no uniqueness; finite tests ⇏ binary
correspondence; distinct sample ⇏ non-stereotypy). -/
theorem code_certificate_master :
    (∀ r ideal prompt : List Nat,
      checkCert r ideal prompt = true ↔
        buildGrid r = ideal ∧ encodeRecipe r = prompt) ∧
    (∀ r r' ideal ideal' prompt : List Nat,
      checkCert r ideal prompt = true →
      checkCert r' ideal' prompt = true →
      r = r' ∧ ideal = ideal') ∧
    (∀ (r r' : List Nat) (ideal : List Nat), r' ≠ r →
      checkCert r' ideal (encodeRecipe r) = false) ∧
    (∀ {R G P : Type} (S : System R G P) [DecidableEq G]
        [DecidableEq P] (impl : R → G → P → Bool),
        (∀ r ideal prompt,
          impl r ideal prompt = check S r ideal prompt) →
        ∀ r ideal prompt,
          impl r ideal prompt = true ↔
            S.reconstruct r = ideal ∧ S.encode r = prompt) ∧
    ¬ (∀ {R G P : Type} (S : System R G P) [DecidableEq G]
        [DecidableEq P] (r₁ r₂ : R)
        (g₁ g₂ : G) (prompt : P),
        check S r₁ g₁ prompt = true →
        check S r₂ g₂ prompt = true → r₁ = r₂) ∧
    (∀ tests : List (List Nat × List Nat × List Nat),
      ∃ impl : (List Nat × List Nat × List Nat) → Bool,
        (∀ t ∈ tests, impl t = checkCert t.1 t.2.1 t.2.2) ∧
        ∃ t, impl t ≠ checkCert t.1 t.2.1 t.2.2) ∧
    (∀ sample : List Nat, sample.Nodup →
      ∃ sampler : Nat → Nat,
        (sample.map sampler).Nodup ∧
        (∀ n, n ∉ sample → sampler n = sample.sum + 1) ∧
        ¬ Inj sampler) := by
  refine ⟨fun r ideal prompt => checkCert_accepts_iff r ideal
      prompt,
    fun r r' ideal ideal' prompt h h' =>
      checkCert_unique r r' ideal ideal' prompt h h',
    fun r r' ideal hne => checkCert_rejects_mutated_recipe hne
      ideal,
    fun S _ _ impl hcorr r ideal prompt =>
      impl_bridge_of_correspondence S impl hcorr r ideal prompt,
    refute_acceptance_without_inj_proves_uniqueness.1,
    fun tests => refute_finite_tests_prove_impl tests,
    fun sample hnd => ?_⟩
  obtain ⟨sampler, hdist, hout, -, -, -, hnotinj, -⟩ :=
    refute_sample_distinctness_proves_nonstereotypy sample hnd
  exact ⟨sampler, hdist, hout, hnotinj⟩
#print axioms code_certificate_master

end CodeCert
