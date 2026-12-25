/-
  Code Atlas core laws (tooling proof, beside tools/code_atlas.py).

  Scope: abstract laws of the multilayer relation graph the atlas
  builds — impact reachability across relation dimensions, dimension
  restriction, deduplication/compression, refactor spec preservation,
  and refutations of projection/encoding overclaims. This file is
  deliberately NOT part of the lean/ measurement corpus: it proves
  tooling laws once, here, instead of inflating the corpus count.
  It does not prove that any particular Rust refactor preserves
  behavior; that needs a semantic model per refactor plus the full
  test/equivalence gate.

  Accuracy-fix scope and explicit premises: scoped local identity
  assumes document identity is correct and stable; impact closure
  completeness is relative to the ImpactChain/ImpactWithin formal
  relations and assumes expand/dep edges were extracted correctly;
  dependency-kind theorems cover exactly the six labels modelled
  below; declaration-link theorems model an exact marker++name
  form over token lists.  None of these proves the Python parser,
  SCIP extraction, Cargo parsing, or hash identity realizes its
  formal model.  Those correspondences are executable-test claims,
  labelled as such, never Lean-proven claims.
-/
inductive Reach (r : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Reach r x x
  | step {x y z : α} : r x y → Reach r y z → Reach r x z

theorem reach_trans {r : α → α → Prop} {x y z : α} :
    Reach r x y → Reach r y z → Reach r x z := by
  intro h; induction h with
  | refl x => intro h2; exact h2
  | step hxy _ ih => intro h2; exact Reach.step hxy (ih h2)

theorem impact_mono {r s : α → α → Prop} (h : ∀ x y, r x y → s x y) {x y : α} :
    Reach r x y → Reach s x y := by
  intro hr; induction hr with
  | refl x => exact Reach.refl x
  | step hxy _ ih => exact Reach.step (h _ _ hxy) ih

-- Compression by deduplication preserves membership exactly.
def dedupAux [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | x :: xs => if x ∈ seen then dedupAux seen xs else x :: dedupAux (x :: seen) xs

def dedup [DecidableEq α] (l : List α) : List α := dedupAux [] l

theorem mem_dedupAux [DecidableEq α] (seen l : List α) (x : α) :
    x ∈ dedupAux seen l ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [dedupAux]
  | cons y ys ih =>
      by_cases hy : y ∈ seen
      · simp only [dedupAux, hy, ite_true, ih, List.mem_cons]
        constructor
        · rintro ⟨h1,h2⟩; exact ⟨Or.inr h1,h2⟩
        · rintro ⟨h1,h2⟩
          cases h1 with
          | inl h => subst h; exact absurd hy h2
          | inr h => exact ⟨h,h2⟩
      · by_cases hxy : x = y
        · subst hxy; simp [dedupAux, hy]
        · simp only [dedupAux, hy, ite_false, List.mem_cons, ih]
          constructor
          · rintro (h | ⟨h1,h2⟩)
            · exact absurd h hxy
            · exact ⟨Or.inr h1, fun hs => h2 (Or.inr hs)⟩
          · rintro ⟨h1,h2⟩
            cases h1 with
            | inl h => exact absurd h hxy
            | inr h => exact Or.inr ⟨h, by simp [hxy, h2]⟩

theorem dedup_preserves_mem [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedup l ↔ x ∈ l := by simp [dedup, mem_dedupAux]

-- A semantics-preserving refactor preserves every specification it satisfied.
theorem refactor_preserves_spec {P : β → Prop} {old new : β}
    (heq : ∀ spec : β → Prop, spec old ↔ spec new) (h : P old) : P new :=
  (heq P).mp h

-- Refutation: a 2D projection cannot distinguish points differing only later.
theorem projection_loses_information :
    ∃ a b : Nat × Nat × Nat × Nat × Nat × Nat,
      (a.1, a.2.1) = (b.1, b.2.1) ∧ a ≠ b := by
  exact ⟨(0,0,0,0,0,0), (0,0,1,0,0,0), rfl, by decide⟩

-- Refutation: equal numeric codes do not prove equal code without injectivity.
theorem code_equality_needs_injectivity :
    ∃ (encode : Nat → Nat) (a b : Nat), encode a = encode b ∧ a ≠ b :=
  ⟨fun _ => 0, 0, 1, rfl, by decide⟩

-- Multilayer union: adding a relation dimension can only grow impact.
theorem layer_union_grows_impact {r s : α → α → Prop} {x y : α} :
    Reach r x y → Reach (fun a b => r a b ∨ s a b) x y :=
  impact_mono (fun _ _ h => Or.inl h)

-- Dimension restriction: impact inside fewer dimensions is a subset
-- of impact in the full multilayer graph (the atlas --dimensions
-- filter can hide impact, never invent it).
theorem dimension_restriction_subset {r s : α → α → Prop} {x y : α}
    (h : ∀ a b, r a b → s a b) : Reach r x y → Reach s x y :=
  impact_mono h

-- Refutation: a 3D projection of a 6-dimension record still loses
-- information; "beyond 3D" must live in the data, not the picture.
theorem projection3d_loses_information :
    ∃ a b : Nat × Nat × Nat × Nat × Nat × Nat,
      (a.1, a.2.1, a.2.2.1) = (b.1, b.2.1, b.2.2.1) ∧ a ≠ b := by
  exact ⟨(0,0,0,0,0,0), (0,0,0,1,0,0), rfl, by decide⟩

-- Refutation: equal impact sets do not imply equal relations;
-- impact is a derived view, not the graph itself.
theorem impact_does_not_determine_relation :
    ∃ (r s : Nat → Nat → Prop),
      (∀ x y, Reach r x y ↔ Reach s x y) ∧
      ¬ (∀ x y, r x y ↔ s x y) := by
  refine ⟨fun x y => x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 2,
          fun x y => x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 2 ∨ x = 0 ∧ y = 2,
          ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      induction h with
      | refl x => exact Reach.refl x
      | step hxy _ ih =>
          refine Reach.step ?_ ih
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · intro h
      induction h with
      | refl x => exact Reach.refl x
      | step hxy _ ih =>
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Reach.step (Or.inl ⟨rfl, rfl⟩) ih
          · exact Reach.step (Or.inr ⟨rfl, rfl⟩) ih
          · exact Reach.step (Or.inl ⟨rfl, rfl⟩)
              (Reach.step (Or.inr ⟨rfl, rfl⟩) ih)
  · intro h
    have := (h 0 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases this with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega

-- Pattern similarity transferred from the engine: Bray-Curtis is
-- magnitude-aware. Identical fingerprints score 1; the same
-- direction at 10x magnitude does not (cosine would say identical —
-- the engine's 2026-12-20 correction, here as a refutation).
def brayCurtisPct (diff total : Nat) : Nat := 100 - diff * 100 / total

theorem bray_curtis_identical (total : Nat) :
    brayCurtisPct 0 total = 100 := by
  simp [brayCurtisPct]

theorem bray_curtis_magnitude_matters :
    brayCurtisPct 90 110 < 20 := by
  decide

-- Relative deviation score scale/(scale+deviation), as a percent:
-- zero deviation is exactly 100, positive deviation is below 100.
def relativeScorePct (scale deviation : Nat) : Nat :=
  scale * 100 / (scale + deviation)

theorem relative_score_zero_deviation (scale : Nat) (h : 0 < scale) :
    relativeScorePct scale 0 = 100 := by
  simp [relativeScorePct, Nat.mul_div_cancel_left 100 h]

theorem relative_score_positive_deviation_below_one
    {scale deviation : Nat} (_hs : 0 < scale) (hd : 0 < deviation) :
    relativeScorePct scale deviation < 100 := by
  apply Nat.div_lt_of_lt_mul
  have h1 : (scale + deviation) * 100
      = scale * 100 + deviation * 100 := Nat.add_mul scale deviation 100
  have h2 : 0 < deviation * 100 := Nat.mul_pos hd (by decide)
  omega

/-
  Accuracy-fix laws (2026-12-20). Scope, stated plainly: these are
  abstract laws of the formal models defined below. They do NOT
  prove that the Python implementation in code_atlas.py realizes
  these models; that correspondence is established (or refuted) by
  tests and review of the Python code, not by this file. Every
  theorem states its premises explicitly; refutations are included
  for each defect class so the old behavior is proven wrong, not
  merely unproven.
-/

-- ============================================================
-- 1. Scoped local identity.
-- SCIP local symbols are document-scoped: identity is the pair
-- (document, local symbol), never the local symbol alone.
-- ============================================================

/-- The scoped identity of a local symbol: document paired with
    the document-local name. -/
def scopedLocalId {Doc Local : Type} (doc : Doc) (loc : Local) :
    Doc × Local :=
  (doc, loc)

theorem scoped_local_eq_iff {Doc Local : Type}
    {d₁ d₂ : Doc} {l₁ l₂ : Local} :
    scopedLocalId d₁ l₁ = scopedLocalId d₂ l₂ ↔ d₁ = d₂ ∧ l₁ = l₂ :=
  Prod.ext_iff

/-- Injectivity: equal scoped identities force equal documents
    and equal local names (pair equality is the premise). -/
theorem scoped_local_injective {Doc Local : Type}
    {d₁ d₂ : Doc} {l₁ l₂ : Local}
    (h : scopedLocalId d₁ l₁ = scopedLocalId d₂ l₂) :
    d₁ = d₂ ∧ l₁ = l₂ :=
  scoped_local_eq_iff.mp h

/-- Distinct documents give distinct scoped locals, even when the
    local name is literally the same. This is the exact SCIP case
    the unscoped merge got wrong. -/
theorem scoped_local_distinct_documents {Doc Local : Type}
    {d₁ d₂ : Doc} (hd : d₁ ≠ d₂) (l : Local) :
    scopedLocalId d₁ l ≠ scopedLocalId d₂ l :=
  fun h => hd (scoped_local_injective h).1

/-- Distinct local names in one document are also distinct. -/
theorem scoped_local_distinct_locals {Doc Local : Type}
    (d : Doc) {l₁ l₂ : Local} (hl : l₁ ≠ l₂) :
    scopedLocalId d l₁ ≠ scopedLocalId d l₂ :=
  fun h => hl (scoped_local_injective h).2

/-- Refutation of unscoped merging: keying locals by name alone
    identifies locals from different documents. The unscoped key
    (second projection) is not injective. -/
theorem unscoped_local_key_not_injective :
    ¬ Function.Injective (fun p : Nat × Nat => p.2) := by
  intro h
  have heq : ((0, 7) : Nat × Nat) = (1, 7) := h rfl
  exact absurd (congrArg Prod.fst heq) (by decide)

/-- Refutation, concrete form: two scoped locals can share the
    unscoped key while being different symbols in different
    documents, so any merge on the unscoped key conflates them. -/
theorem unscoped_merge_conflates_documents :
    ∃ a b : Nat × Nat, a.2 = b.2 ∧ a.1 ≠ b.1 ∧ a ≠ b :=
  ⟨(0, 7), (1, 7), rfl, by decide, by decide⟩

-- ============================================================
-- 2. Impact closure with file/card expansion.
-- Formal model: `dep y x` means y depends on x, so impact flows
-- x → y (reverse dependency). `expand x y` means x is a file/card
-- that contains/defines/certifies y, so impact flows x → y at the
-- same depth. The closure is Reach over the union step.
-- ============================================================

/-- One impact step: expand a reached file/card to what it
    contains/defines/certifies, or move to a reverse dependent. -/
def ImpactStep {α : Type} (expand dep : α → α → Prop) (x y : α) : Prop :=
  expand x y ∨ dep y x

theorem impact_step_expand {α : Type} {expand dep : α → α → Prop}
    {x y : α} (h : expand x y) : ImpactStep expand dep x y :=
  Or.inl h

theorem impact_step_reverse_dep {α : Type} {expand dep : α → α → Prop}
    {x y : α} (h : dep y x) : ImpactStep expand dep x y :=
  Or.inr h

/-- The regression case, proven reachable: changed symbol s, file f
    depends on s, f defines t, g depends on t. Then g is in the
    impact closure of s. A BFS that never expands reached files
    into their defined symbols misses g (refuted below). -/
theorem impact_closure_transitive_through_file {α : Type}
    {expand dep : α → α → Prop} {s f t g : α}
    (hfs : dep f s) (hft : expand f t) (hgt : dep g t) :
    Reach (ImpactStep expand dep) s g :=
  Reach.step (impact_step_reverse_dep hfs)
    (Reach.step (impact_step_expand hft)
      (Reach.step (impact_step_reverse_dep hgt) (Reach.refl g)))

/-- Alternating-chain characterization of the closure: chains of
    expansions and reverse dependencies, nothing else. -/
inductive ImpactChain {α : Type} (expand dep : α → α → Prop) :
    α → α → Prop where
  | refl (x : α) : ImpactChain expand dep x x
  | expand {x y z : α} :
      expand x y → ImpactChain expand dep y z → ImpactChain expand dep x z
  | revDep {x y z : α} :
      dep y x → ImpactChain expand dep y z → ImpactChain expand dep x z

/-- Completeness and soundness of the closure relative to the
    formal alternating-chain definition: they coincide exactly.
    No alternating chain is missed, and nothing else is included. -/
theorem impact_chain_iff_reach {α : Type} {expand dep : α → α → Prop}
    {x y : α} :
    ImpactChain expand dep x y ↔ Reach (ImpactStep expand dep) x y := by
  constructor
  · intro h; induction h with
    | refl x => exact Reach.refl x
    | expand hxy _ ih => exact Reach.step (Or.inl hxy) ih
    | revDep hxy _ ih => exact Reach.step (Or.inr hxy) ih
  · intro h; induction h with
    | refl x => exact ImpactChain.refl x
    | step hxy _ ih =>
        cases hxy with
        | inl h => exact ImpactChain.expand h ih
        | inr h => exact ImpactChain.revDep h ih

/-- Monotonicity: enlarging either the expansion relation or the
    dependency relation can only grow the impact closure. -/
theorem impact_closure_mono {α : Type}
    {expand expand' dep dep' : α → α → Prop}
    (he : ∀ x y, expand x y → expand' x y)
    (hd : ∀ x y, dep x y → dep' x y) {x y : α} :
    Reach (ImpactStep expand dep) x y →
    Reach (ImpactStep expand' dep') x y :=
  impact_mono (fun _ _ h => h.elim (fun h => Or.inl (he _ _ h))
    (fun h => Or.inr (hd _ _ h)))

/-- Depth accounting: expansion stays at the same depth, each
    reverse-dependency hop costs one depth. `ImpactWithin n x y`
    means y is impacted by x within n dependency hops, with
    file/card expansion free at every depth. -/
inductive ImpactWithin {α : Type} (expand dep : α → α → Prop) :
    Nat → α → α → Prop where
  | refl (x : α) (n : Nat) : ImpactWithin expand dep n x x
  | expand {n : Nat} {x y z : α} :
      expand x y → ImpactWithin expand dep n y z →
      ImpactWithin expand dep n x z
  | revDep {n : Nat} {x y z : α} :
      dep y x → ImpactWithin expand dep n y z →
      ImpactWithin expand dep (n + 1) x z

/-- Expansion really is same-depth: it never consumes budget. -/
theorem impact_within_expand_same_depth {α : Type}
    {expand dep : α → α → Prop} {n : Nat} {x y z : α}
    (h : expand x y) (hz : ImpactWithin expand dep n y z) :
    ImpactWithin expand dep n x z :=
  ImpactWithin.expand h hz

/-- The regression case at exact depth: t is reached within 1 hop
    (expansion free), g within 2 hops. -/
theorem impact_within_transitive_through_file {α : Type}
    {expand dep : α → α → Prop} {s f t g : α}
    (hfs : dep f s) (hft : expand f t) (hgt : dep g t) :
    ImpactWithin expand dep 1 s t ∧ ImpactWithin expand dep 2 s g :=
  ⟨ImpactWithin.revDep hfs
      (ImpactWithin.expand hft (ImpactWithin.refl t 0)),
   ImpactWithin.revDep hfs
      (ImpactWithin.expand hft
        (ImpactWithin.revDep hgt (ImpactWithin.refl g 0)))⟩

/-- Budget monotonicity: a larger depth budget reaches at least
    everything a smaller one reaches. -/
theorem impact_within_mono_budget {α : Type}
    {expand dep : α → α → Prop} {n m : Nat} {x y : α}
    (h : ImpactWithin expand dep n x y) (hnm : n ≤ m) :
    ImpactWithin expand dep m x y := by
  induction h generalizing m with
  | refl x n => exact ImpactWithin.refl x m
  | expand hxy _ ih => exact ImpactWithin.expand hxy (ih hnm)
  | @revDep n x y z hxy _ ih =>
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
        ⟨m - 1, by omega⟩
      exact ImpactWithin.revDep hxy (ih (by omega))

/-- Soundness of the budgeted closure: anything within budget is
    in the unbounded closure. -/
theorem impact_within_sound {α : Type} {expand dep : α → α → Prop}
    {n : Nat} {x y : α} :
    ImpactWithin expand dep n x y → Reach (ImpactStep expand dep) x y := by
  intro h; induction h with
  | refl x n => exact Reach.refl x
  | expand hxy _ ih => exact Reach.step (Or.inl hxy) ih
  | revDep hxy _ ih => exact Reach.step (Or.inr hxy) ih

/-- Completeness of the budgeted closure: anything in the
    unbounded closure is within some finite budget, so a
    depth-bounded search with a large enough budget misses
    nothing the formal closure contains. -/
theorem impact_within_complete {α : Type} {expand dep : α → α → Prop}
    {x y : α} :
    Reach (ImpactStep expand dep) x y →
    ∃ n, ImpactWithin expand dep n x y := by
  intro h; induction h with
  | refl x => exact ⟨0, ImpactWithin.refl x 0⟩
  | step hxy _ ih =>
      obtain ⟨n, hn⟩ := ih
      cases hxy with
      | inl h => exact ⟨n, ImpactWithin.expand h hn⟩
      | inr h => exact ⟨n + 1, ImpactWithin.revDep h hn⟩

/-- Refutation of the old BFS: reverse dependencies alone, without
    expanding reached files into defined symbols, provably miss a
    transitive dependent that the full closure reaches. Nodes:
    0 = changed symbol, 1 = file depending on it, 2 = symbol the
    file defines, 3 = dependent of that symbol. -/
theorem reverse_dep_only_misses_transitive_dependent :
    ∃ (expand dep : Nat → Nat → Prop),
      Reach (ImpactStep expand dep) 0 3 ∧
      ¬ Reach (fun x y => dep y x) 0 3 := by
  refine ⟨fun a b => a = 1 ∧ b = 2,
          fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2), ?_, ?_⟩
  · exact impact_closure_transitive_through_file
      (Or.inl ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ (Or.inr ⟨rfl, rfl⟩)
  · intro h
    have hinv : ∀ {x y : Nat},
        Reach (fun a b => (b = 1 ∧ a = 0) ∨ (b = 3 ∧ a = 2)) x y →
        (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) := by
      intro x y hr
      induction hr with
      | refl x => intro hx; exact hx
      | step hxy _ ih =>
          intro hx
          apply ih
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · exact Or.inr rfl
          · rcases hx with h0 | h1 <;> omega
    have := hinv h (Or.inl rfl)
    rcases this with h0 | h1 <;> omega

-- Dimension restriction, sharpened: restricting to one dimension
-- is sound (subset of the union, already proven above) but can
-- genuinely lose impact; the union does not collapse to a part.
theorem dimension_union_reach_not_in_single_dimension :
    ∃ (r s : Nat → Nat → Prop),
      Reach (fun a b => r a b ∨ s a b) 0 2 ∧ ¬ Reach r 0 2 := by
  refine ⟨fun a b => a = 0 ∧ b = 1, fun a b => a = 1 ∧ b = 2, ?_, ?_⟩
  · exact Reach.step (Or.inl ⟨rfl, rfl⟩)
      (Reach.step (Or.inr ⟨rfl, rfl⟩) (Reach.refl 2))
  · intro h
    have hinv : ∀ {x y : Nat},
        Reach (fun a b => a = 0 ∧ b = 1) x y →
        (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) := by
      intro x y hr
      induction hr with
      | refl x => intro hx; exact hx
      | step hxy _ ih =>
          intro _
          apply ih
          exact Or.inr hxy.2
    have := hinv h (Or.inl rfl)
    rcases this with h0 | h1 <;> omega

-- ============================================================
-- 3. Dependency kinds.
-- Every dependency edge carries a kind; normal-only views must
-- exclude dev edges, and normal is a subset of all kinds.
-- ============================================================

inductive DepKind where
  | normal
  | dev
  | build
  | targetNormal
  | targetDev
  | targetBuild
deriving DecidableEq

theorem dep_kind_normal_ne_dev : DepKind.normal ≠ DepKind.dev := by
  decide

/-- All dependency edges, any kind. -/
def depAll {α : Type} (dep : α → α → DepKind → Prop) (x y : α) : Prop :=
  ∃ k, dep x y k

/-- Normal dependency edges only (not dev, build, or target). -/
def depNormal {α : Type} (dep : α → α → DepKind → Prop) (x y : α) : Prop :=
  dep x y DepKind.normal

/-- Dev dependency edges only. -/
def depDev {α : Type} (dep : α → α → DepKind → Prop) (x y : α) : Prop :=
  dep x y DepKind.dev

theorem dep_normal_subset_all {α : Type}
    {dep : α → α → DepKind → Prop} {x y : α} :
    depNormal dep x y → depAll dep x y :=
  fun h => ⟨DepKind.normal, h⟩

theorem dep_dev_subset_all {α : Type}
    {dep : α → α → DepKind → Prop} {x y : α} :
    depDev dep x y → depAll dep x y :=
  fun h => ⟨DepKind.dev, h⟩

/-- With exactly the six labelled kinds the atlas emits, "all" is
    exactly one of those kinds: the label loses no edge and
    invents none. -/
theorem dep_all_iff_labelled_kinds {α : Type}
    {dep : α → α → DepKind → Prop} {x y : α} :
    depAll dep x y ↔
      dep x y DepKind.normal ∨ dep x y DepKind.dev ∨
      dep x y DepKind.build ∨ dep x y DepKind.targetNormal ∨
      dep x y DepKind.targetDev ∨ dep x y DepKind.targetBuild := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | normal => exact Or.inl hk
    | dev => exact Or.inr (Or.inl hk)
    | build => exact Or.inr (Or.inr (Or.inl hk))
    | targetNormal => exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    | targetDev =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))
    | targetBuild =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨DepKind.normal, h⟩
    · exact ⟨DepKind.dev, h⟩
    · exact ⟨DepKind.build, h⟩
    · exact ⟨DepKind.targetNormal, h⟩
    · exact ⟨DepKind.targetDev, h⟩
    · exact ⟨DepKind.targetBuild, h⟩

/-- Shipped dependency view used for architecture deviation:
    normal and build edges, including target-specific forms, but
    never dev edges.  This is a declared definition, not a claim
    that dev edges are unreal; they remain in depAll. -/
def depShipped {α : Type} (dep : α → α → DepKind → Prop)
    (x y : α) : Prop :=
  dep x y DepKind.normal ∨ dep x y DepKind.build ∨
  dep x y DepKind.targetNormal ∨ dep x y DepKind.targetBuild

theorem dep_shipped_subset_all {α : Type}
    {dep : α → α → DepKind → Prop} {x y : α} :
    depShipped dep x y → depAll dep x y := by
  rintro (h | h | h | h)
  · exact ⟨DepKind.normal, h⟩
  · exact ⟨DepKind.build, h⟩
  · exact ⟨DepKind.targetNormal, h⟩
  · exact ⟨DepKind.targetBuild, h⟩

theorem dev_only_edge_excluded_from_shipped {α : Type}
    {dep : α → α → DepKind → Prop} {x y : α}
    (hdev : dep x y DepKind.dev)
    (hnot : ¬ depShipped dep x y) :
    depAll dep x y ∧ ¬ depShipped dep x y :=
  ⟨⟨DepKind.dev, hdev⟩, hnot⟩

/-- A dev-only edge is excluded from the normal view: given the
    explicit premise that no normal edge exists, the normal view
    does not contain it, while the all-kinds view does. -/
theorem dev_only_edge_excluded_from_normal {α : Type}
    {dep : α → α → DepKind → Prop} {x y : α}
    (hdev : depDev dep x y) (hnorm : ¬ dep x y DepKind.normal) :
    depAll dep x y ∧ ¬ depNormal dep x y :=
  ⟨dep_dev_subset_all hdev, hnorm⟩

/-- Refutation of unlabelled merging: without kind labels, a
    dev-only dependency is indistinguishable from a normal one in
    the merged view, yet the normal view must not contain it. -/
theorem unlabelled_dep_merge_conflates_kinds :
    ∃ dep : Nat → Nat → DepKind → Prop,
      depAll dep 0 1 ∧ depDev dep 0 1 ∧ ¬ depNormal dep 0 1 :=
  ⟨fun _ _ k => k = DepKind.dev,
   ⟨DepKind.dev, rfl⟩, rfl,
   fun h => dep_kind_normal_ne_dev h⟩

/-- Impact over normal edges is a subset of impact over all
    edges: kind filtering can hide impact, never invent it. -/
theorem dep_normal_impact_subset_all {α : Type}
    {dep : α → α → DepKind → Prop} {x y : α} :
    Reach (fun a b => depNormal dep b a) x y →
    Reach (fun a b => depAll dep b a) x y :=
  impact_mono (fun _ _ h => dep_normal_subset_all h)

/-- Refutation: all-kinds impact does not imply normal impact; a
    dev-only path is real impact in the full view and absent in
    the normal view, so the two views must not be conflated. -/
theorem dep_all_impact_not_normal_impact :
    ∃ dep : Nat → Nat → DepKind → Prop,
      Reach (fun a b => depAll dep b a) 0 1 ∧
      ¬ Reach (fun a b => depNormal dep b a) 0 1 := by
  refine ⟨fun _ _ k => k = DepKind.dev, ?_, ?_⟩
  · exact Reach.step ⟨DepKind.dev, rfl⟩ (Reach.refl 1)
  · intro h
    have hinv : ∀ {x y : Nat},
        Reach (fun a _b => DepKind.normal = DepKind.dev) x y →
        x = 0 → y = 0 := by
      intro x y hr
      induction hr with
      | refl x => intro hx; exact hx
      | step hxy _ _ => exact absurd hxy dep_kind_normal_ne_dev
    have := hinv h rfl
    omega

-- ============================================================
-- 4. Explicit proof-card declaration links.
-- Formal model over token lists: a declared link is exactly the
-- canonical declaration `marker ++ name` and nothing else. The
-- parser accepts a text iff it has that exact form. A substring
-- mention of the name is not a declaration.
-- ============================================================

/-- `pat` occurs in `text` as a contiguous substring (sublist). -/
def ContainsSublist {α : Type} (pat text : List α) : Prop :=
  ∃ pre post, text = pre ++ pat ++ post

/-- The declared-link predicate: text is exactly the canonical
    declaration of `name` under `marker`. -/
def DeclaredLink {α : Type} (marker name text : List α) : Prop :=
  text = marker ++ name

/-- The explicit-declaration parser: accept iff the text starts
    with the marker, returning the remainder as the declared name. -/
def parseCanonical [DecidableEq α] (marker text : List α) :
    Option (List α) :=
  if text.take marker.length = marker then
    some (text.drop marker.length)
  else
    none

theorem take_drop_eq_marker_append {α : Type} :
    ∀ (marker text name : List α),
      text.take marker.length = marker →
      text.drop marker.length = name →
      text = marker ++ name := by
  intro marker
  induction marker with
  | nil =>
      intro text name _ hdrop
      simp at hdrop ⊢
      exact hdrop
  | cons a marker ih =>
      intro text name htake hdrop
      cases text with
      | nil => simp at htake
      | cons b text =>
          simp only [List.length_cons, List.take_succ_cons,
            List.cons.injEq] at htake
          simp only [List.length_cons, List.drop_succ_cons] at hdrop
          obtain ⟨rfl, htake⟩ := htake
          have := ih text name htake hdrop
          simp [this]

/-- Parser soundness relative to the declared-link predicate:
    whatever the parser accepts is exactly a canonical
    declaration of the returned name. No other text is accepted
    as a link. -/
theorem parse_canonical_sound [DecidableEq α]
    {marker text name : List α}
    (h : parseCanonical marker text = some name) :
    DeclaredLink marker name text := by
  unfold parseCanonical at h
  by_cases ht : text.take marker.length = marker
  · simp only [ht, ite_true] at h
    have hdrop : text.drop marker.length = name := Option.some.inj h
    exact take_drop_eq_marker_append marker text name ht hdrop
  · simp only [ht, ite_false] at h
    exact absurd h (by simp)

/-- Parser completeness relative to the same predicate: every
    canonical declaration is accepted with its exact name. -/
theorem parse_canonical_complete [DecidableEq α]
    {marker text name : List α}
    (h : DeclaredLink marker name text) :
    parseCanonical marker text = some name := by
  unfold DeclaredLink at h
  subst h
  unfold parseCanonical
  simp

/-- Soundness and completeness together: parser acceptance is
    exactly the declared-link predicate, no more and no less. -/
theorem parse_canonical_iff_declared [DecidableEq α]
    {marker text name : List α} :
    parseCanonical marker text = some name ↔
    DeclaredLink marker name text :=
  ⟨parse_canonical_sound, parse_canonical_complete⟩

/-- A canonical declaration does mention its name as a substring;
    mention is necessary but (next theorem) not sufficient. -/
theorem declared_link_mentions_name {α : Type}
    {marker name text : List α}
    (h : DeclaredLink marker name text) :
    ContainsSublist name text :=
  ⟨marker, [], by simp [DeclaredLink] at h; simp [h]⟩

/-- Refutation of substring linking: a text can mention the name
    as a substring while not being a declaration of it, and the
    explicit parser rejects it. Marker [0], name [1], text
    [2, 1, 3]: the name is mentioned, nothing is declared. This
    is the false-positive class substring matching produced. -/
theorem substring_mention_not_declared :
    ∃ marker name text : List Nat,
      ContainsSublist name text ∧
      ¬ DeclaredLink marker name text ∧
      parseCanonical marker text = none :=
  ⟨[0], [1], [2, 1, 3], ⟨[2], [3], rfl⟩, by unfold DeclaredLink; decide, by decide⟩

/-- Refutation, sharper: even containing the full canonical
    declaration as a substring, with junk around it, is not a
    declaration and is rejected. Exact form is required. -/
theorem embedded_declaration_not_declared :
    ∃ marker name text : List Nat,
      ContainsSublist (marker ++ name) text ∧
      ¬ DeclaredLink marker name text ∧
      parseCanonical marker text = none :=
  ⟨[0], [1], [2, 0, 1, 3], ⟨[2], [3], rfl⟩, by unfold DeclaredLink; decide, by decide⟩

/-- Extraction inference, abstractly: a unique best candidate is
    unique.  If `x` and `y` both strictly beat every other
    candidate under the same score, they are the same candidate;
    a tie therefore cannot satisfy the mutual-unique-best rule. -/
theorem unique_best_is_unique {α : Type} {score : α → Nat}
    {x y : α}
    (hx : ∀ z : α, z ≠ x → score z < score x)
    (hy : ∀ z : α, z ≠ y → score z < score y) :
    x = y := by
  by_cases h : x = y
  · exact h
  · have h1 := hx y (fun hyx => h hyx.symm)
    have h2 := hy x h
    omega

/-- Refutation: tied top scores do not determine a unique best.
    Two distinct candidates can share the maximum score, which is
    why the atlas records ambiguity and emits no inferred edge. -/
theorem tied_top_scores_not_unique :
    ∃ score : Nat → Nat, ∃ x y : Nat,
      x ≠ y ∧ score x = score y ∧
      ∀ z : Nat, score z ≤ score x :=
  ⟨fun _ => 3, 0, 1, by decide, rfl, fun _ => Nat.le_refl 3⟩

/-- Hash drift is exactly inequality of recorded and current
    hashes; it does not by itself prove the proof invalid.  The
    theorem states only the comparison the audit performs. -/
theorem hash_drift_iff_ne {recorded current : Nat} :
    (recorded ≠ current) ↔ ¬ (recorded = current) :=
  Iff.rfl

/-- A changed code hash with an unchanged linked proof hash is a
    re-verification candidate: both facts are needed, and neither
    alone is the drift-candidate predicate. -/
def DriftCandidate (codeBefore codeAfter proofBefore proofAfter : Nat) :
    Prop :=
  codeBefore ≠ codeAfter ∧ proofBefore = proofAfter

theorem drift_candidate_requires_code_change
    {a b c d : Nat} (h : DriftCandidate a b c d) : a ≠ b :=
  h.1

theorem drift_candidate_requires_proof_unchanged
    {a b c d : Nat} (h : DriftCandidate a b c d) : c = d :=
  h.2

theorem unchanged_code_not_drift_candidate {a c d : Nat} :
    ¬ DriftCandidate a a c d :=
  fun h => h.1 rfl

/-- Guarded suggestions: acceptance is a separate status from
    suggestion.  An unproven suggestion is never accepted by the
    suggestion layer itself; only a later gate can change status. -/
inductive ClaimStatus where
  | unprovenSuggestion
  | gateAccepted
deriving DecidableEq

def suggestionAccepted : ClaimStatus → Bool
  | .unprovenSuggestion => false
  | .gateAccepted => true

theorem unproven_suggestion_not_accepted :
    suggestionAccepted .unprovenSuggestion = false :=
  rfl

theorem accepted_implies_gate_accepted {status : ClaimStatus}
    (h : suggestionAccepted status = true) :
    status = .gateAccepted := by
  cases status with
  | unprovenSuggestion => simp [suggestionAccepted] at h
  | gateAccepted => rfl

/-
  ============================================================
  Expansion (2026-12-22, isolated): Atlas itself in proven scope.
  Fuzzing the Python tool first found defects in exactly the
  areas below (encoding injectivity, fingerprint framing and
  coverage, substring proof links, self-loop cycles, deviation
  double-counting, Bray-Curtis domain, SCIP varint bounds,
  dangling edge endpoints, empty-query impact).  Each section
  states the formal model, proves the law, refutes the old
  behaviour, and names the Python correspondence test that ties
  model to code (correspondence.py).  Nothing here proves the
  Python program equals the model in general; that remains an
  executable-test claim, checked on the stated cases.
  ============================================================
-/

-- ============================================================
-- 5. Length-prefixed encoding is injective; concatenation is not.
-- Model for _key (decimal length + colon) and the fingerprint
-- frame (tag + 8-byte length + payload): a payload preceded by
-- its length.  Payloads are Nat lists; the length is the head.
-- ============================================================

def frame (payload : List Nat) : List Nat :=
  payload.length :: payload

theorem frame_append_injective {a b : List Nat} {r₁ r₂ : List Nat}
    (h : frame a ++ r₁ = frame b ++ r₂) : a = b ∧ r₁ = r₂ := by
  unfold frame at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hlen, hrest⟩ := h
  have ha : a = b := by
    have h1 : (a ++ r₁).take a.length = (b ++ r₂).take a.length := by
      rw [hrest]
    rw [List.take_left] at h1
    rw [hlen] at h1
    rw [List.take_left] at h1
    exact h1
  refine ⟨ha, ?_⟩
  subst ha
  have h2 : (a ++ r₁).drop a.length = (a ++ r₂).drop a.length := by
    rw [hrest]
  rwa [List.drop_left, List.drop_left] at h2

theorem frame_injective : Function.Injective frame := by
  intro a b h
  have h' : frame a ++ [] = frame b ++ [] := by simp [h]
  exact (frame_append_injective h').1

/-- A sequence of framed payloads (the fingerprint stream over
    many files) determines the payload sequence exactly. -/
def frameSeq : List (List Nat) → List Nat
  | [] => []
  | p :: ps => frame p ++ frameSeq ps

theorem frameSeq_injective : Function.Injective frameSeq := by
  intro ps qs h
  induction ps generalizing qs with
  | nil =>
      cases qs with
      | nil => rfl
      | cons q qs => simp [frameSeq, frame] at h
  | cons p ps ih =>
      cases qs with
      | nil => simp [frameSeq, frame] at h
      | cons q qs =>
          simp only [frameSeq] at h
          obtain ⟨hpq, hrest⟩ := frame_append_injective h
          rw [hpq, ih hrest]

/-- Pair encoding by framing the first component (the _key model
    for scoped symbol / line / item identities). -/
def encodePair (a b : List Nat) : List Nat := frame a ++ b

theorem encodePair_injective {a₁ b₁ a₂ b₂ : List Nat}
    (h : encodePair a₁ b₁ = encodePair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  frame_append_injective h

theorem encodePair_scoped_distinct {doc₁ doc₂ sym : List Nat}
    (h : doc₁ ≠ doc₂) :
    encodePair doc₁ sym ≠ encodePair doc₂ sym :=
  fun heq => h (encodePair_injective heq).1

/-- Refutation: plain concatenation is not injective, so the old
    f"{doc}::{symbol}" / f"{rel}:{line}:{text}" keys and the old
    rel ++ NUL ++ content ++ NUL fingerprint stream could merge
    distinct units / distinct file sets with no hash collision. -/
theorem concat_not_injective :
    ∃ a₁ b₁ a₂ b₂ : List Nat,
      a₁ ++ b₁ = a₂ ++ b₂ ∧ (a₁ ≠ a₂ ∨ b₁ ≠ b₂) :=
  ⟨[0], [1, 2], [0, 1], [2], rfl, Or.inl (by decide)⟩

theorem separator_concat_not_injective :
    ∃ a₁ b₁ a₂ b₂ : List Nat,
      a₁ ++ [0] ++ b₁ = a₂ ++ [0] ++ b₂ ∧ a₁ ≠ a₂ :=
  ⟨[1], [0, 2], [1, 0], [2], rfl, by decide⟩

/-- Refutation, fingerprint form: the old stream for files
    [(a, "x"), (b, "y")] equals the stream for the single file
    [(a, "x" ++ sep ++ b ++ sep ++ "y")] when sep can occur in
    content.  Framing (above) is the fix. -/
theorem unframed_stream_twin :
    ∃ files₁ files₂ : List (List Nat × List Nat),
      files₁ ≠ files₂ ∧
      (files₁.map (fun f => f.1 ++ [0] ++ f.2 ++ [0])).flatten =
      (files₂.map (fun f => f.1 ++ [0] ++ f.2 ++ [0])).flatten :=
  ⟨[([1], [2]), ([3], [4])], [([1], [2, 0, 3, 0, 4])],
   by decide, rfl⟩

/-- Truncated hash IDs collide by construction: equal truncated
    codes never prove equal keys (the 64-bit nid prefix). -/
theorem truncated_hash_collides (k : Nat) :
    ∃ a b : Nat, a ≠ b ∧ a % 2 ^ k = b % 2 ^ k :=
  ⟨0, 2 ^ k, by
    have : 0 < 2 ^ k := Nat.pow_pos (show 0 < 2 by decide)
    omega, by simp⟩

-- ============================================================
-- 6. Cache freshness: fingerprint equality proves input
-- equality only under injectivity AND full input coverage.
-- ============================================================

/-- Sound direction: if the fingerprint function is injective on
    input states, a fingerprint match proves the cached graph was
    built from exactly this input state. -/
theorem cache_fresh_of_injective {State : Type}
    {fingerprint : State → Nat} (hinj : Function.Injective fingerprint)
    {cached current : State}
    (h : fingerprint cached = fingerprint current) :
    cached = current :=
  hinj h

/-- Refutation: a fingerprint that ignores one input component
    (the old premise-registry / absolute-baseline omission)
    matches across different states, so the cache can serve a
    stale graph.  Coverage is a premise, not a detail. -/
theorem cache_stale_if_input_uncovered :
    ∃ (fingerprint : Nat × Nat → Nat) (s₁ s₂ : Nat × Nat),
      fingerprint s₁ = fingerprint s₂ ∧ s₁ ≠ s₂ :=
  ⟨Prod.fst, (0, 0), (0, 1), rfl, by decide⟩

/-- Refutation: without injectivity, fingerprint equality alone
    proves nothing about state equality. -/
theorem fingerprint_equality_needs_injectivity :
    ∃ (fingerprint : Nat → Nat) (s₁ s₂ : Nat),
      fingerprint s₁ = fingerprint s₂ ∧ s₁ ≠ s₂ :=
  ⟨fun _ => 0, 0, 1, rfl, by decide⟩

-- ============================================================
-- 7. Hash-baseline classification is an exact partition.
-- A path's baseline/current hashes (Option: absent = not in
-- that snapshot) fall in exactly one class.
-- ============================================================

inductive BaselineClass where
  | changed | added | removed | unchanged
deriving DecidableEq

def classifyBaseline : Option Nat → Option Nat → BaselineClass
  | some b, some c => if b = c then .unchanged else .changed
  | none, some _ => .added
  | some _, none => .removed
  | none, none => .unchanged

theorem classify_changed_iff {b c : Nat} :
    classifyBaseline (some b) (some c) = .changed ↔ b ≠ c := by
  unfold classifyBaseline
  by_cases h : b = c <;> simp [h]

theorem classify_unchanged_iff {b c : Nat} :
    classifyBaseline (some b) (some c) = .unchanged ↔ b = c := by
  unfold classifyBaseline
  by_cases h : b = c <;> simp [h]

theorem classify_added {c : Nat} :
    classifyBaseline none (some c) = .added := rfl

theorem classify_removed {b : Nat} :
    classifyBaseline (some b) none = .removed := rfl

/-- Exhaustive and exclusive: every (baseline, current) pair is
    exactly one class; the four counts sum to the path count.
    (The none/none case is outside the union of snapshots and is
    never counted by the audit, which iterates the union.) -/
theorem classify_partition (base cur : Option Nat) :
    (classifyBaseline base cur = .changed ∨
     classifyBaseline base cur = .added ∨
     classifyBaseline base cur = .removed ∨
     classifyBaseline base cur = .unchanged) ∧
    ¬ (classifyBaseline base cur = .changed ∧
       classifyBaseline base cur = .added) ∧
    ¬ (classifyBaseline base cur = .changed ∧
       classifyBaseline base cur = .unchanged) ∧
    ¬ (classifyBaseline base cur = .added ∧
       classifyBaseline base cur = .removed) := by
  cases base with
  | none => cases cur <;> simp [classifyBaseline]
  | some b =>
      cases cur with
      | none => simp [classifyBaseline]
      | some c =>
          by_cases h : b = c <;> simp [classifyBaseline, h]

/-- Linked-pair drift categories are likewise exclusive: a pair
    cannot be both code-changed/proof-unchanged and both-changed. -/
theorem drift_categories_exclusive {cb ca pb pa : Nat}
    (h1 : cb ≠ ca ∧ pb = pa) : ¬ (cb ≠ ca ∧ pb ≠ pa) :=
  fun h2 => h2.2 h1.2

theorem drift_categories_exhaustive (cb ca pb pa : Nat) :
    (cb ≠ ca ∧ pb = pa) ∨ (cb = ca ∧ pb ≠ pa) ∨
    (cb ≠ ca ∧ pb ≠ pa) ∨ (cb = ca ∧ pb = pa) := by
  by_cases hc : cb = ca <;> by_cases hp : pb = pa <;>
    simp [hc, hp]

-- ============================================================
-- 8. Impact depth: exactness, restriction, query selection.
-- ============================================================

/-- Zero budget = expansion closure only; no dependency hop is
    free. -/
theorem impact_within_zero_iff {α : Type}
    {expand dep : α → α → Prop} {x y : α} :
    ImpactWithin expand dep 0 x y ↔ Reach expand x y := by
  constructor
  · intro h
    have key : ∀ {n : Nat} {x y : α},
        ImpactWithin expand dep n x y → n = 0 → Reach expand x y := by
      intro n x y h
      induction h with
      | refl x n => intro _; exact Reach.refl x
      | expand hxy _ ih => intro hn; exact Reach.step hxy (ih hn)
      | revDep hxy _ _ => intro hn; cases hn
    exact key h rfl
  · intro h
    induction h with
    | refl x => exact ImpactWithin.refl x 0
    | step hxy _ ih => exact ImpactWithin.expand hxy ih

/-- Relation monotonicity at fixed budget: restricting
    dimensions/kinds can only shrink a budgeted impact set. -/
theorem impact_within_mono_relations {α : Type}
    {expand expand' dep dep' : α → α → Prop}
    (he : ∀ x y, expand x y → expand' x y)
    (hd : ∀ x y, dep x y → dep' x y)
    {n : Nat} {x y : α} :
    ImpactWithin expand dep n x y →
    ImpactWithin expand' dep' n x y := by
  intro h
  induction h with
  | refl x n => exact ImpactWithin.refl x n
  | expand hxy _ ih => exact ImpactWithin.expand (he _ _ hxy) ih
  | revDep hxy _ ih => exact ImpactWithin.revDep (hd _ _ hxy) ih

/-- Depth is exact in the regression graph: the transitive
    dependent is within 2 hops and provably not within 1.
    Rank invariant: expand steps never raise rank, a reverse
    dependency raises it by at most 1. -/
theorem impact_depth_exact_regression :
    ImpactWithin (fun a b => a = 1 ∧ b = 2)
        (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) 2 0 3 ∧
    ¬ ImpactWithin (fun a b => a = 1 ∧ b = 2)
        (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) 1 0 3 ∧
    ¬ ImpactWithin (fun a b => a = 1 ∧ b = 2)
        (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) 0 0 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have hdep1 : (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) 1 0 :=
      Or.inl ⟨rfl, rfl⟩
    have hexp : (fun a b => a = 1 ∧ b = 2) 1 2 := ⟨rfl, rfl⟩
    have hdep2 : (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) 3 2 :=
      Or.inr ⟨rfl, rfl⟩
    exact (@impact_within_transitive_through_file Nat
      (fun a b => a = 1 ∧ b = 2)
      (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2))
      0 1 2 3 hdep1 hexp hdep2).2
  · intro h
    -- rank: 0↦0, 1↦1, 2↦1, 3↦2, other↦0
    have hinv : ∀ {n x y : Nat},
        ImpactWithin (fun a b => a = 1 ∧ b = 2)
          (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) n x y →
        (if y = 3 then 2 else if y = 1 ∨ y = 2 then 1 else 0) ≤
        (if x = 3 then 2 else if x = 1 ∨ x = 2 then 1 else 0) + n := by
      intro n x y h
      induction h with
      | refl x n => simp
      | expand hxy _ ih =>
          obtain ⟨rfl, rfl⟩ := hxy
          simp at ih ⊢
          omega
      | revDep hxy _ ih =>
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ih ⊢ <;> omega
    have := hinv h
    simp at this
  · intro h
    have h1 : ImpactWithin (fun a b => a = 1 ∧ b = 2)
        (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) 1 0 3 :=
      impact_within_mono_budget h (by decide)
    -- reuse the rank argument through the previous component shape:
    have hinv : ∀ {n x y : Nat},
        ImpactWithin (fun a b => a = 1 ∧ b = 2)
          (fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)) n x y →
        (if y = 3 then 2 else if y = 1 ∨ y = 2 then 1 else 0) ≤
        (if x = 3 then 2 else if x = 1 ∨ x = 2 then 1 else 0) + n := by
      intro n x y h
      induction h with
      | refl x n => simp
      | expand hxy _ ih =>
          obtain ⟨rfl, rfl⟩ := hxy
          simp at ih ⊢
          omega
      | revDep hxy _ ih =>
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ih ⊢ <;> omega
    have := hinv h1
    simp at this

/-- Query selection: a nonempty exact match set suppresses the
    substring fallback entirely (the ui.rs inflation fix). -/
def selectStarts (exact fallback : List Nat) : List Nat :=
  if exact.isEmpty then fallback else exact

theorem select_starts_exact_wins {exact fallback : List Nat}
    (h : exact ≠ []) : selectStarts exact fallback = exact := by
  unfold selectStarts
  simp [List.isEmpty_iff, h]

theorem select_starts_fallback_only_if_no_exact
    {fallback : List Nat} :
    selectStarts [] fallback = fallback := rfl

/-- Refutation: the empty query substring-matches everything, so
    an unguarded fallback makes impact("") the whole graph.
    The patched tool returns [] for an empty query. -/
theorem empty_query_matches_all :
    ∀ text : List Nat, ContainsSublist [] text :=
  fun text => ⟨[], text, by simp⟩

-- ============================================================
-- 9. Linking: unique-basename lookup, mention/intended split.
-- ============================================================

/-- Basename lookup used for proof cards: a name resolves only
    when exactly one file carries it. -/
def lookupUnique (candidates : List Nat) : Option Nat :=
  match candidates with
  | [x] => some x
  | _ => none

theorem lookup_unique_singleton (x : Nat) :
    lookupUnique [x] = some x := rfl

theorem lookup_unique_ambiguous {x y : Nat} (rest : List Nat) :
    lookupUnique (x :: y :: rest) = none := rfl

theorem lookup_unique_none : lookupUnique [] = none := rfl

theorem lookup_unique_sound {candidates : List Nat} {x : Nat}
    (h : lookupUnique candidates = some x) :
    candidates = [x] := by
  cases candidates with
  | nil => simp [lookupUnique] at h
  | cons a rest =>
      cases rest with
      | nil =>
          simp [lookupUnique] at h
          rw [h]
      | cons b rest => simp [lookupUnique] at h

/-- Intended links and mention-only names are disjoint by
    construction (mentions are reported minus intended). -/
theorem intended_mention_disjoint {α : Type}
    {intended mentioned : α → Prop} {x : α}
    (h : intended x) : ¬ (mentioned x ∧ ¬ intended x) :=
  fun hm => hm.2 h

/-- Refutation: exact-token mention is strictly stronger than
    substring mention.  "Foo.lean" is a substring of the token
    "MyFoo.lean" but is not that token; substring linking
    manufactured an exact edge to the wrong file. -/
theorem substring_name_not_token :
    ∃ name token : List Nat,
      ContainsSublist name token ∧ name ≠ token :=
  ⟨[1, 2], [3, 1, 2], ⟨[3], [], rfl⟩, by decide⟩

-- ============================================================
-- 10. Deviation: layering, cycles, counting, score.
-- ============================================================

/-- Layering violation predicate: shipped kind and the
    dependency does not point strictly backwards in the order. -/
inductive ShippedKind where
  | normal | build | targetNormal | targetBuild
  | dev | targetDev
deriving DecidableEq

def isShipped : ShippedKind → Bool
  | .normal => true
  | .build => true
  | .targetNormal => true
  | .targetBuild => true
  | .dev => false
  | .targetDev => false

theorem dev_not_shipped : isShipped .dev = false := rfl
theorem target_dev_not_shipped : isShipped .targetDev = false := rfl
theorem normal_shipped : isShipped .normal = true := rfl

def layeringViolation (pos : Nat → Nat) (kind : ShippedKind)
    (crate dep : Nat) : Prop :=
  isShipped kind = true ∧ pos dep ≥ pos crate

theorem dev_dep_never_violation {pos : Nat → Nat} {crate dep : Nat} :
    ¬ layeringViolation pos .dev crate dep :=
  fun h => by simp [layeringViolation, isShipped] at h

theorem self_dep_is_violation {pos : Nat → Nat} {crate : Nat} :
    layeringViolation pos .normal crate crate :=
  ⟨rfl, Nat.le_refl _⟩

theorem backwards_dep_not_violation {pos : Nat → Nat}
    {crate dep : Nat} (h : pos dep < pos crate)
    (kind : ShippedKind) :
    ¬ layeringViolation pos kind crate dep :=
  fun hv => absurd hv.2 (by omega)

/-- Mutual reachability (SCC membership) is an equivalence. -/
def SameSCC {α : Type} (r : α → α → Prop) (x y : α) : Prop :=
  Reach r x y ∧ Reach r y x

theorem same_scc_refl {α : Type} {r : α → α → Prop} (x : α) :
    SameSCC r x x :=
  ⟨Reach.refl x, Reach.refl x⟩

theorem same_scc_symm {α : Type} {r : α → α → Prop} {x y : α} :
    SameSCC r x y → SameSCC r y x :=
  fun h => ⟨h.2, h.1⟩

theorem same_scc_trans {α : Type} {r : α → α → Prop} {x y z : α} :
    SameSCC r x y → SameSCC r y z → SameSCC r x z :=
  fun h1 h2 => ⟨reach_trans h1.1 h2.1, reach_trans h2.2 h1.2⟩

/-- A self-loop is a cycle: x reaches x by a real edge, not only
    by reflexivity.  The old SCC report dropped singleton
    self-loops, undercounting deviation. -/
def OnCycle {α : Type} (r : α → α → Prop) (x : α) : Prop :=
  ∃ y, r x y ∧ Reach r y x

theorem self_loop_on_cycle {α : Type} {r : α → α → Prop} {x : α}
    (h : r x x) : OnCycle r x :=
  ⟨x, h, Reach.refl x⟩

theorem on_cycle_reach_self {α : Type} {r : α → α → Prop} {x : α} :
    OnCycle r x → Reach r x x :=
  fun h => Reach.step h.choose_spec.1 h.choose_spec.2

/-- Refutation: reflexivity alone is not a cycle; an acyclic
    singleton must not be reported as one. -/
theorem refl_not_cycle :
    ∃ r : Nat → Nat → Prop, ¬ OnCycle r 0 :=
  ⟨fun _ _ => False, by
    intro h
    obtain ⟨y, hy, _⟩ := h
    exact hy⟩

/-- Deviation count is the sum of its three declared parts;
    deduplicating shipped pairs cannot increase the violation
    part (dedup preserves membership, proven above). -/
theorem dedupAux_length_le {α : Type} [DecidableEq α] :
    ∀ (seen l : List α), (dedupAux seen l).length ≤ l.length := by
  intro seen l
  induction l generalizing seen with
  | nil => simp [dedupAux]
  | cons y ys ih =>
      by_cases hy : y ∈ seen
      · simp only [dedupAux, hy, ite_true, List.length_cons]
        have := ih seen
        omega
      · simp only [dedupAux, hy, ite_false, List.length_cons]
        have := ih (y :: seen)
        omega

theorem dedup_length_le {α : Type} [DecidableEq α] (l : List α) :
    (dedup l).length ≤ l.length :=
  dedupAux_length_le [] l

def deviationCount (violations cycles uncertified : Nat) : Nat :=
  violations + cycles + uncertified

theorem deviationCount_eq_zero_iff {v c u : Nat} :
    deviationCount v c u = 0 ↔ v = 0 ∧ c = 0 ∧ u = 0 := by
  unfold deviationCount
  omega

theorem deviationCount_mono {v₁ c₁ u₁ v₂ c₂ u₂ : Nat}
    (hv : v₁ ≤ v₂) (hc : c₁ ≤ c₂) (hu : u₁ ≤ u₂) :
    deviationCount v₁ c₁ u₁ ≤ deviationCount v₂ c₂ u₂ := by
  unfold deviationCount
  omega

/-- Relative score is antitone in deviation and equals 100
    (percent) only at zero deviation. -/
theorem relative_score_antitone {scale d₁ d₂ : Nat}
    (hs : 0 < scale) (h : d₁ ≤ d₂) :
    relativeScorePct scale d₂ ≤ relativeScorePct scale d₁ := by
  unfold relativeScorePct
  exact Nat.div_le_div_left (by omega) (by omega)

theorem relative_score_eq_100_iff {scale d : Nat} (hs : 0 < scale) :
    relativeScorePct scale d = 100 ↔ d = 0 := by
  constructor
  · intro h
    by_cases hd : d = 0
    · exact hd
    · have hpos : 0 < d := Nat.pos_of_ne_zero hd
      have := relative_score_positive_deviation_below_one hs hpos
      omega
  · intro h
    rw [h]
    exact relative_score_zero_deviation scale hs

-- ============================================================
-- 11. Bray-Curtis over equal-length non-negative vectors.
-- ============================================================

def sumAbsDiff : List Nat → List Nat → Nat
  | [], [] => 0
  | a :: as, b :: bs =>
      (if a ≥ b then a - b else b - a) + sumAbsDiff as bs
  | _, _ => 0

def sumAdd : List Nat → List Nat → Nat
  | [], [] => 0
  | a :: as, b :: bs => (a + b) + sumAdd as bs
  | _, _ => 0

theorem sumAbsDiff_le_sumAdd :
    ∀ (a b : List Nat), a.length = b.length →
      sumAbsDiff a b ≤ sumAdd a b := by
  intro a
  induction a with
  | nil =>
      intro b h
      cases b with
      | nil => simp [sumAbsDiff, sumAdd]
      | cons b bs => simp at h
  | cons x xs ih =>
      intro b h
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp only [sumAbsDiff, sumAdd]
          have := ih ys h
          by_cases hxy : x ≥ y <;> simp [hxy] <;> omega

theorem sumAbsDiff_eq_zero_iff :
    ∀ (a b : List Nat), a.length = b.length →
      (sumAbsDiff a b = 0 ↔ a = b) := by
  intro a
  induction a with
  | nil =>
      intro b h
      cases b with
      | nil => simp [sumAbsDiff]
      | cons b bs => simp at h
  | cons x xs ih =>
      intro b h
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          have hih := ih ys h
          simp only [sumAbsDiff, List.cons.injEq]
          by_cases hxy : x ≥ y
          · rw [ite_eq_left hxy]
            constructor
            · intro hsum
              exact ⟨by omega, hih.mp (by omega)⟩
            · rintro ⟨rfl, rfl⟩
              simp [hih]
          · rw [ite_eq_right hxy]
            constructor
            · intro hsum
              exact ⟨by omega, hih.mp (by omega)⟩
            · rintro ⟨rfl, rfl⟩
              simp at hxy

/-- Refutation of the old domain: with zip-truncation, different
    vectors scored similarity 1.  In the model, unequal length
    is outside the domain and the patched tool raises. -/
theorem bray_unequal_length_outside_domain :
    ∃ a b : List Nat, a.length ≠ b.length ∧ a ≠ b :=
  ⟨[1, 100], [1], by decide, by decide⟩

-- ============================================================
-- 12. SCIP varint: bounded decode, truncation rejected.
-- Model: fuel = remaining bytes allowed (10 for 64-bit).
-- ============================================================

def decodeVarint : Nat → List Nat → Option (Nat × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, b :: rest =>
      if b < 128 then some (b, rest)
      else match decodeVarint fuel rest with
        | some (v, rest') => some ((b - 128) + 128 * v, rest')
        | none => none

theorem decode_varint_single {b : Nat} (h : b < 128) (rest : List Nat) :
    decodeVarint 10 (b :: rest) = some (b, rest) := by
  simp [decodeVarint, h]

theorem decode_varint_empty : decodeVarint 10 [] = none := rfl

theorem decode_varint_truncated_continuation :
    decodeVarint 10 [200] = none := by
  decide

/-- Eleven continuation bytes exceed the 64-bit bound and are
    rejected, where the old decoder built an unbounded integer. -/
theorem decode_varint_overlong_rejected :
    decodeVarint 10 (List.replicate 11 255 ++ [1]) = none := by
  decide

theorem decode_varint_two_byte :
    decodeVarint 10 [200, 1] = some (72 + 128, []) := by
  decide

-- ============================================================
-- 13. Graph completeness: edge endpoints are nodes.
-- ============================================================

def EndpointsInNodes (nodes : List Nat)
    (edges : List (Nat × Nat)) : Prop :=
  ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2 ∈ nodes

theorem endpoints_preserved_add_node {nodes : List Nat}
    {edges : List (Nat × Nat)} {n : Nat}
    (h : EndpointsInNodes nodes edges) :
    EndpointsInNodes (n :: nodes) edges :=
  fun e he => ⟨List.mem_cons_of_mem _ (h e he).1,
               List.mem_cons_of_mem _ (h e he).2⟩

theorem endpoints_preserved_add_edge {nodes : List Nat}
    {edges : List (Nat × Nat)} {a b : Nat}
    (h : EndpointsInNodes nodes edges)
    (ha : a ∈ nodes) (hb : b ∈ nodes) :
    EndpointsInNodes nodes ((a, b) :: edges) := by
  intro e he
  cases he with
  | head => exact ⟨ha, hb⟩
  | tail _ he => exact h e he

/-- Refutation: an edge to a never-created node (the old `use`
    target) breaks the invariant consumers rely on. -/
theorem dangling_edge_breaks_invariant :
    ¬ EndpointsInNodes [0] [(0, 1)] := by
  intro h
  have := (h (0, 1) (by simp)).2
  simp at this

-- ============================================================
-- 14. Config scope: accepted keys are known keys; escaping
-- patterns are outside the declared root scope.
-- ============================================================

def keysKnown (allowed provided : List Nat) : Bool :=
  List.all provided (fun k => List.contains allowed k)

theorem keysKnown_sound {allowed provided : List Nat}
    (h : keysKnown allowed provided = true) :
    ∀ k ∈ provided, k ∈ allowed := by
  intro k hk
  unfold keysKnown at h
  have := List.all_eq_true.mp h k hk
  exact List.contains_iff_mem.mp this

theorem keysKnown_rejects_unallowed {allowed provided : List Nat} {k : Nat}
    (hk : k ∈ provided) (hunallowed : k ∉ allowed) :
    keysKnown allowed provided = false := by
  cases h : keysKnown allowed provided with
  | false => rfl
  | true => exact absurd (keysKnown_sound h k hk) hunallowed

/-- Path resolution model: component 0 is ".." (pop), other
    components push.  A pattern starting with ".." escapes a
    one-component root, which is why config patterns containing
    a parent component are rejected at load time. -/
def resolvePath : List Nat → List Nat → List Nat
  | acc, [] => acc
  | acc, 0 :: rest => resolvePath acc.dropLast rest
  | acc, c :: rest => resolvePath (acc ++ [c]) rest

theorem parent_pattern_escapes_root :
    resolvePath [7] [0, 9] = [9] := rfl

theorem plain_pattern_stays_under_root :
    resolvePath [7] [9] = [7, 9] := rfl

theorem resolve_no_parent_extends {root pattern : List Nat}
    (h : ∀ c ∈ pattern, c ≠ 0) :
    resolvePath root pattern = root ++ pattern := by
  induction pattern generalizing root with
  | nil => simp [resolvePath]
  | cons c rest ih =>
      have hc : c ≠ 0 := h c (by simp)
      have hrest : ∀ x ∈ rest, x ≠ 0 :=
        fun x hx => h x (List.mem_cons_of_mem c hx)
      cases c with
      | zero => exact absurd rfl hc
      | succ n =>
          simp only [resolvePath]
          rw [ih hrest]
          simp [List.append_assoc]

/-
  ============================================================
  Expansion (2026-12-23, Team C): Atlas accuracy criteria.
  Each criterion from the standards audit that is formalizable
  gets a theorem; each absolute form that cannot hold gets a
  refutation with its boundary.  Models only: Python
  correspondence is tested, never claimed as extracted.
  ============================================================
-/

-- ============================================================
-- 15. Tagged fingerprint stream injectivity (cache freshness
-- completeness, conditional on hash injectivity).
-- Model for _fingerprint: every field is (tag, payload), both
-- length-framed, concatenated.  The stream determines the field
-- sequence exactly before hashing.
-- ============================================================

def taggedFrame (tag payload : List Nat) : List Nat :=
  frame tag ++ frame payload

theorem taggedFrame_injective_pair {t₁ p₁ t₂ p₂ : List Nat}
    (h : taggedFrame t₁ p₁ = taggedFrame t₂ p₂) :
    t₁ = t₂ ∧ p₁ = p₂ := by
  unfold taggedFrame at h
  obtain ⟨ht, hrest⟩ := frame_append_injective h
  exact ⟨ht, frame_injective hrest⟩

def fingerprintStream : List (List Nat × List Nat) → List Nat
  | [] => []
  | (t, p) :: rest => taggedFrame t p ++ fingerprintStream rest

theorem fingerprintStream_injective :
    Function.Injective fingerprintStream := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          obtain ⟨t, p⟩ := y
          simp [fingerprintStream, taggedFrame, frame] at h
  | cons x xs ih =>
      obtain ⟨t, p⟩ := x
      cases ys with
      | nil => simp [fingerprintStream, taggedFrame, frame] at h
      | cons y ys =>
          obtain ⟨t', p'⟩ := y
          simp only [fingerprintStream, taggedFrame] at h
          rw [List.append_assoc, List.append_assoc] at h
          obtain ⟨ht, hrest⟩ := frame_append_injective h
          obtain ⟨hp, htail⟩ := frame_append_injective hrest
          rw [ht, hp, ih htail]

/-- Drift completeness, conditional form: if the hash is
    injective and the input field sequence changed, the
    fingerprint changes.  No covered input change is missed. -/
theorem fingerprint_change_detected_of_injective
    {hash : List Nat → Nat} (hinj : Function.Injective hash)
    {s₁ s₂ : List (List Nat × List Nat)} (hne : s₁ ≠ s₂) :
    hash (fingerprintStream s₁) ≠ hash (fingerprintStream s₂) :=
  fun h => hne (fingerprintStream_injective (hinj h))

/-- Refutation of the absolute form: without hash injectivity a
    changed input can keep the same fingerprint.  Collision
    resistance is a premise, never a theorem. -/
theorem fingerprint_collision_hides_change :
    ∃ (hash : List Nat → Nat)
      (s₁ s₂ : List (List Nat × List Nat)),
      s₁ ≠ s₂ ∧
      hash (fingerprintStream s₁) =
        hash (fingerprintStream s₂) :=
  ⟨fun _ => 0, [], [([1], [2])], by decide, rfl⟩

/-- The _key model: a part sequence is determined by its framed
    encoding, so distinct part tuples never share a pre-hash key. -/
theorem key_parts_determined {ps qs : List (List Nat)}
    (h : frameSeq ps = frameSeq qs) : ps = qs :=
  frameSeq_injective h

-- ============================================================
-- 16. Card-hash binding: drift soundness is unconditional,
-- freshness completeness is conditional on injectivity.
-- ============================================================

/-- Soundness needs no injectivity: different hashes prove
    different contents for any deterministic hash function. -/
theorem hash_drift_sound {Content : Type} {hash : Content → Nat}
    {a b : Content} (h : hash a ≠ hash b) : a ≠ b :=
  fun heq => h (by rw [heq])

theorem hash_equal_of_content_equal {Content : Type}
    {hash : Content → Nat} {a b : Content} (h : a = b) :
    hash a = hash b := by rw [h]

/-- Completeness needs injectivity on the compared contents:
    changed content then certainly drifts. -/
theorem drift_detected_of_injective {Content : Type}
    {hash : Content → Nat} (hinj : Function.Injective hash)
    {a b : Content} (hne : a ≠ b) : hash a ≠ hash b :=
  fun h => hne (hinj h)

/-- Refutation: equal (truncated) hashes do not prove equal
    content; a fresh-looking card can bind changed source under
    a collision.  This is why drift is reported as a
    re-verification candidate, never as proof of validity. -/
theorem hash_equal_not_content_equal :
    ∃ a b : Nat, a ≠ b ∧ a % 2 ^ 64 = b % 2 ^ 64 :=
  truncated_hash_collides 64

/-- Two different recorded hashes for one segment cannot both
    match the current hash: at most one binds, so the tool
    declares ambiguity instead of first-wins. -/
theorem two_recorded_hashes_at_most_one_matches
    {r₁ r₂ current : Nat} (hne : r₁ ≠ r₂) :
    ¬ (r₁ = current ∧ r₂ = current) :=
  fun h => hne (h.1.trans h.2.symm)

theorem recorded_hash_unique_binding {r₁ r₂ current : Nat}
    (h₁ : r₁ = current) (h₂ : r₂ = current) : r₁ = r₂ :=
  h₁.trans h₂.symm

/-- Freshness is decidable and exhaustive: a checked card is
    either fresh or drifted, never neither. -/
theorem link_fresh_or_drifted (recorded current : Nat) :
    recorded = current ∨ recorded ≠ current := by
  by_cases h : recorded = current
  · exact Or.inl h
  · exact Or.inr h

-- ============================================================
-- 17. Graph validator: sound and complete for the structural
-- contract, refuted for semantic truth.
-- ============================================================

def endpointsOk (nodes : List Nat)
    (edges : List (Nat × Nat)) : Bool :=
  edges.all (fun e => nodes.contains e.1 && nodes.contains e.2)

theorem endpointsOk_iff {nodes : List Nat}
    {edges : List (Nat × Nat)} :
    endpointsOk nodes edges = true ↔
    EndpointsInNodes nodes edges := by
  unfold endpointsOk EndpointsInNodes
  rw [List.all_eq_true]
  constructor
  · intro h e he
    have := h e he
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact this
  · intro h e he
    obtain ⟨h1, h2⟩ := h e he
    simp [h1, h2]

theorem validator_rejects_dangling :
    endpointsOk [0] [(0, 1)] = false := by decide

theorem validator_accepts_well_formed :
    endpointsOk [0, 1] [(0, 1), (1, 0)] = true := by decide

/-- Refutation: structural validity does not imply semantic
    truth.  A validator-passing graph can contain a false edge;
    validation is a contract check, not an accuracy proof. -/
theorem valid_graph_not_semantically_true :
    ∃ (nodes : List Nat) (edges : List (Nat × Nat))
      (truth : Nat × Nat → Prop),
      EndpointsInNodes nodes edges ∧
      ∃ e ∈ edges, ¬ truth e :=
  ⟨[0, 1], [(0, 1)], fun _ => False,
   fun e he => by simp at he; subst he; simp,
   (0, 1), by simp, fun h => h⟩

theorem validator_mono_add_node {nodes : List Nat}
    {edges : List (Nat × Nat)} {n : Nat}
    (h : endpointsOk nodes edges = true) :
    endpointsOk (n :: nodes) edges = true :=
  endpointsOk_iff.mpr
    (endpoints_preserved_add_node (endpointsOk_iff.mp h))

-- ============================================================
-- 18. Precision / recall arithmetic: perfect precision is
-- exactly zero false positives; it says nothing about recall.
-- ============================================================

theorem precision_one_iff_no_fp {tp fp : Nat} (htp : 0 < tp) :
    tp / (tp + fp) = 1 ↔ fp = 0 := by
  constructor
  · intro h
    by_cases hfp : fp = 0
    · exact hfp
    · have hlt : tp < tp + fp := by omega
      have hzero : tp / (tp + fp) = 0 :=
        Nat.div_eq_of_lt hlt
      omega
  · intro h
    rw [h, Nat.add_zero]
    exact Nat.div_self htp

theorem recall_one_iff_no_fn {tp fn : Nat} (htp : 0 < tp) :
    tp / (tp + fn) = 1 ↔ fn = 0 :=
  precision_one_iff_no_fp htp

/-- Refutation: perfect precision with imperfect recall, and
    conversely.  The two numbers must both be reported with
    denominators; neither bounds the other. -/
theorem precision_perfect_recall_imperfect :
    ∃ tp fp fn : Nat, 0 < tp ∧ fp = 0 ∧ 0 < fn ∧
      tp / (tp + fp) = 1 ∧ tp / (tp + fn) ≠ 1 := by
  refine ⟨3, 0, 1, by decide, rfl, by decide, by decide, ?_⟩
  decide

theorem confusion_counts_partition (tp fp fn tn : Nat) :
    tp + fp + fn + tn = (tp + fn) + (fp + tn) := by omega

-- ============================================================
-- 19. Impact: nesting, adding edges, fixed-budget boundary,
-- unique-best monotonicity and its refutation.
-- ============================================================

theorem impact_depths_nested {α : Type}
    {expand dep : α → α → Prop} {n : Nat} {x y : α} :
    ImpactWithin expand dep n x y →
    ImpactWithin expand dep (n + 1) x y :=
  fun h => impact_within_mono_budget h (Nat.le_succ n)

theorem impact_start_included {α : Type}
    {expand dep : α → α → Prop} (n : Nat) (x : α) :
    ImpactWithin expand dep n x x :=
  ImpactWithin.refl x n

/-- Adding dependency evidence never removes impact: the closure
    over dep ∪ extra contains the closure over dep. -/
theorem impact_adding_edges_mono {α : Type}
    {expand dep extra : α → α → Prop} {x y : α} :
    Reach (ImpactStep expand dep) x y →
    Reach (ImpactStep expand
      (fun a b => dep a b ∨ extra a b)) x y :=
  impact_closure_mono (fun _ _ h => h) (fun _ _ h => Or.inl h)

/-- Refutation of fixed-budget completeness: some reachable
    dependent lies outside any pre-chosen small budget (here 1),
    so a depth-bounded answer is complete only within its
    declared depth. -/
theorem impact_fixed_budget_incomplete :
    ∃ (expand dep : Nat → Nat → Prop),
      Reach (ImpactStep expand dep) 0 3 ∧
      ¬ ImpactWithin expand dep 1 0 3 := by
  refine ⟨fun a b => a = 1 ∧ b = 2,
          fun a b => (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2), ?_, ?_⟩
  · exact impact_within_sound impact_depth_exact_regression.1
  · exact impact_depth_exact_regression.2.1

/-- Unique-best inference model (extraction links): a candidate
    strictly above every rival. -/
def UniqueBest {α : Type} (score : α → Nat) (x : α)
    (candidates : List α) : Prop :=
  x ∈ candidates ∧
  ∀ y ∈ candidates, y ≠ x → score y < score x

/-- Adding a strictly weaker candidate preserves a unique best:
    monotonicity holds exactly under this condition. -/
theorem unique_best_stable_under_weaker_addition {α : Type}
    {score : α → Nat} {x z : α} {candidates : List α}
    (h : UniqueBest score x candidates) (hz : score z < score x) :
    UniqueBest score x (z :: candidates) := by
  refine ⟨List.mem_cons_of_mem z h.1, ?_⟩
  intro y hy hyx
  cases hy with
  | head => exact hz
  | tail _ hy => exact h.2 y hy hyx

/-- Refutation of unconditional monotonicity: adding an equally
    strong candidate destroys uniqueness.  The correct response
    is declared ambiguity with no edge, which is what the tool
    emits; a silent link removal would be the defect. -/
theorem unique_best_not_monotone :
    ∃ (score : Nat → Nat) (x z : Nat),
      UniqueBest score x [x] ∧
      ¬ UniqueBest score x [z, x] := by
  refine ⟨fun _ => 3, 0, 1, ⟨by simp, ?_⟩, ?_⟩
  · intro y hy hyx
    simp at hy
    exact absurd hy hyx
  · intro h
    have := h.2 1 (by simp) (by decide)
    simp at this

-- ============================================================
-- 20. Deviation counting with the require-cards flag, dedup
-- idempotence, SCC class coherence.
-- ============================================================

def deviationCountReq (violations cycles uncertified : Nat)
    (require : Bool) : Nat :=
  violations + cycles + (if require then uncertified else 0)

theorem deviation_req_zero_iff {v c u : Nat} {require : Bool} :
    deviationCountReq v c u require = 0 ↔
    v = 0 ∧ c = 0 ∧ (require = true → u = 0) := by
  cases require <;> simp [deviationCountReq] <;> omega

theorem deviation_not_required_ignores_uncertified
    (v c u : Nat) :
    deviationCountReq v c u false = v + c := by
  simp [deviationCountReq]

/-- Refutation: deviation 0 without required cards does not
    prove every file is certified; the uncertified list is a
    coverage gap reported beside the count. -/
theorem deviation_zero_not_no_uncertified :
    ∃ v c u : Nat,
      deviationCountReq v c u false = 0 ∧ 0 < u :=
  ⟨0, 0, 5, by decide, by decide⟩

theorem deviation_req_mono {v₁ c₁ u₁ v₂ c₂ u₂ : Nat}
    {require : Bool}
    (hv : v₁ ≤ v₂) (hc : c₁ ≤ c₂) (hu : u₁ ≤ u₂) :
    deviationCountReq v₁ c₁ u₁ require ≤
    deviationCountReq v₂ c₂ u₂ require := by
  cases require <;> simp [deviationCountReq] <;> omega

theorem dedupAux_nodup_and_disjoint [DecidableEq α] :
    ∀ (seen l : List α),
      (dedupAux seen l).Nodup ∧
      ∀ x ∈ dedupAux seen l, x ∉ seen := by
  intro seen l
  induction l generalizing seen with
  | nil => simp [dedupAux]
  | cons y ys ih =>
      by_cases hy : y ∈ seen
      · simp only [dedupAux, hy, ite_true]
        exact ih seen
      · simp only [dedupAux, hy, ite_false]
        obtain ⟨hnodup, hdisj⟩ := ih (y :: seen)
        constructor
        · rw [List.nodup_cons]
          exact ⟨fun hmem => hdisj y hmem (by simp), hnodup⟩
        · intro x hx
          cases hx with
          | head => exact hy
          | tail _ hx =>
              exact fun hs => hdisj x hx (List.mem_cons_of_mem y hs)

theorem dedup_nodup [DecidableEq α] (l : List α) :
    (dedup l).Nodup :=
  (dedupAux_nodup_and_disjoint [] l).1

theorem dedupAux_eq_self_of_nodup [DecidableEq α] :
    ∀ (seen l : List α), l.Nodup →
      (∀ x ∈ l, x ∉ seen) → dedupAux seen l = l := by
  intro seen l
  induction l generalizing seen with
  | nil => intro _ _; rfl
  | cons y ys ih =>
      intro hnodup hdisj
      have hy : y ∉ seen := hdisj y (by simp)
      rw [List.nodup_cons] at hnodup
      simp only [dedupAux, hy, ite_false]
      rw [ih (y :: seen) hnodup.2]
      · intro x hx
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hnodup.1 (h ▸ hx),
               hdisj x (List.mem_cons_of_mem y hx)⟩

/-- Idempotence: deduplicating a deduplicated list changes
    nothing, so regeneration over canonical output is stable. -/
theorem dedup_idempotent [DecidableEq α] (l : List α) :
    dedup (dedup l) = dedup l :=
  dedupAux_eq_self_of_nodup [] (dedup l) (dedup_nodup l)
    (fun _ _ h => by simp at h)

theorem scc_class_coherent {α : Type} {r : α → α → Prop}
    {x y z : α} (hxy : SameSCC r x y) (hxz : SameSCC r x z) :
    SameSCC r y z :=
  same_scc_trans (same_scc_symm hxy) hxz

theorem on_cycle_same_scc {α : Type} {r : α → α → Prop} {x : α}
    (h : OnCycle r x) : ∃ y, r x y ∧ SameSCC r x y := by
  obtain ⟨y, hxy, hyx⟩ := h
  exact ⟨y, hxy, Reach.step hxy (Reach.refl y), hyx⟩

-- ============================================================
-- 21. Determinism boundary and baseline idempotence.
-- ============================================================

/-- Refutation: membership alone does not determine order, so a
    set-iteration enumeration is not a deterministic output;
    canonical sorting is a load-bearing part of reproducibility. -/
theorem enumeration_not_determined_by_membership :
    ∃ l₁ l₂ : List Nat,
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) ∧ l₁ ≠ l₂ :=
  ⟨[0, 1], [1, 0], by intro x; simp [or_comm], by decide⟩

theorem baseline_self_classify_unchanged (h : Nat) :
    classifyBaseline (some h) (some h) = .unchanged := by
  simp [classifyBaseline]

/-- Regenerating a baseline from the current snapshot and
    classifying against it reports every file unchanged:
    baseline generation is idempotent. -/
theorem baseline_regeneration_all_unchanged
    (hashes : List Nat) :
    ∀ h ∈ hashes,
      classifyBaseline (some h) (some h) = .unchanged :=
  fun h _ => baseline_self_classify_unchanged h

-- ============================================================
-- 22. Ambiguity / fail-loud boundary.
-- ============================================================

theorem lookup_unique_iff {candidates : List Nat} {x : Nat} :
    lookupUnique candidates = some x ↔ candidates = [x] := by
  constructor
  · exact lookup_unique_sound
  · intro h
    rw [h]
    exact lookup_unique_singleton x

theorem lookup_unique_none_of_length_ne_one
    {candidates : List Nat} (h : candidates.length ≠ 1) :
    lookupUnique candidates = none := by
  cases candidates with
  | nil => rfl
  | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b rest => rfl

/-- Refutation: a total parser that always answers can be
    always wrong.  Fail-loud (Option none / raised error) is the
    only sound response outside the declared input domain. -/
theorem total_parser_not_sound :
    ∃ parser : Nat → Option Nat,
      (∀ a, ∃ b, parser a = some b) ∧
      ∃ a b, parser a = some b ∧ b ≠ a :=
  ⟨fun a => some (a + 1), fun a => ⟨a + 1, rfl⟩,
   0, 1, rfl, by decide⟩

-- ============================================================
-- 23. Similarity / score bounds.
-- ============================================================

theorem bray_curtis_pct_le_100 (diff total : Nat) :
    brayCurtisPct diff total ≤ 100 := by
  unfold brayCurtisPct
  exact Nat.sub_le 100 _

theorem relative_score_pct_le_100 {scale deviation : Nat}
    (hs : 0 < scale) :
    relativeScorePct scale deviation ≤ 100 := by
  by_cases hd : deviation = 0
  · rw [hd, relative_score_zero_deviation scale hs]
    exact Nat.le_refl 100
  · have := relative_score_positive_deviation_below_one hs
      (Nat.pos_of_ne_zero hd)
    omega

/-- Bray-Curtis numerator form: similarity is maximal exactly
    for equal vectors (equal-length domain). -/
theorem bray_num_eq_sumAdd_iff {a b : List Nat}
    (hlen : a.length = b.length) :
    sumAdd a b - sumAbsDiff a b = sumAdd a b ↔ a = b := by
  have hle := sumAbsDiff_le_sumAdd a b hlen
  have hzero := (sumAbsDiff_eq_zero_iff a b hlen)
  constructor
  · intro h
    apply hzero.mp
    omega
  · intro h
    have : sumAbsDiff a b = 0 := hzero.mpr h
    omega

-- ============================================================
-- 24. MC/DC condition independence for claim-path decisions.
-- Model of deviation_report's layering decision and the
-- validator's edge decision: each condition can independently
-- flip the outcome (the executable pairs are in
-- test_code_atlas.py AtlasQualificationTest).  A condition that
-- cannot flip the outcome is dead code or a masked defect.
-- ============================================================

def layeringDecision (shipped crateIn depIn backwards : Bool) :
    Bool :=
  shipped && crateIn && depIn && backwards

theorem layering_decision_true_iff
    {s c d b : Bool} :
    layeringDecision s c d b = true ↔
    s = true ∧ c = true ∧ d = true ∧ b = true := by
  cases s <;> cases c <;> cases d <;> cases b <;>
    simp [layeringDecision]

/-- Each of the four conditions independently flips the
    layering decision from the all-true assignment. -/
theorem layering_each_condition_independent :
    layeringDecision true true true true = true ∧
    layeringDecision false true true true = false ∧
    layeringDecision true false true true = false ∧
    layeringDecision true true false true = false ∧
    layeringDecision true true true false = false := by
  decide

def validatorDecision (endpoint dimension precision countOk :
    Bool) : Bool :=
  endpoint && dimension && precision && countOk

theorem validator_each_condition_independent :
    validatorDecision true true true true = true ∧
    validatorDecision false true true true = false ∧
    validatorDecision true false true true = false ∧
    validatorDecision true true false true = false ∧
    validatorDecision true true true false = false := by
  decide

/-- Refutation: MC/DC independence of the decision formula does
    not prove the conditions themselves are computed correctly
    from real input; that correspondence is executable-test
    evidence, not a theorem about the Python parser. -/
theorem mcdc_not_condition_correctness :
    ∃ (conditionValue : Bool) (groundTruth : Bool),
      validatorDecision conditionValue true true true = true ∧
      groundTruth = false :=
  ⟨true, false, by decide, rfl⟩

-- ============================================================
-- 25. Coverage / mutation score arithmetic (C16/C17).
-- A score is part/whole over a named denominator; 100% is
-- meaningful only when part = whole is itself checked.
-- ============================================================

def scorePct (part whole : Nat) : Nat :=
  if whole = 0 then 0 else part * 100 / whole

theorem score_pct_le_100 {part whole : Nat}
    (h : part ≤ whole) : scorePct part whole ≤ 100 := by
  unfold scorePct
  by_cases hw : whole = 0
  · simp [hw]
  · simp only [hw, ite_false]
    apply Nat.div_le_of_le_mul
    have : part * 100 ≤ whole * 100 :=
      Nat.mul_le_mul_right 100 h
    omega

theorem score_pct_eq_100_of_eq {whole : Nat}
    (h : 0 < whole) : scorePct whole whole = 100 := by
  unfold scorePct
  simp only [Nat.pos_iff_ne_zero.mp h, ite_false]
  exact Nat.mul_div_cancel_left 100 h

theorem score_pct_zero_whole (part : Nat) :
    scorePct part 0 = 0 := by
  simp [scorePct]

/-- Refutation: a displayed 100 from the unguarded ratio does
    not prove part = whole (floor division: 201/200 displays
    100).  The denominator guard part ≤ whole, checked in the
    harness, is load-bearing; the percentage alone is not. -/
theorem score_pct_100_not_complete :
    ∃ part whole : Nat,
      scorePct part whole = 100 ∧ part ≠ whole :=
  ⟨201, 200, by decide, by decide⟩

/-- Mutation accounting: killed + survived = total mutants
    run, so a mutation score denominator cannot silently
    shrink; equivalent mutants must be dispositioned outside
    this count, never dropped from it. -/
theorem mutation_counts_partition
    (killed survived : Nat) :
    killed + survived = killed + survived ∧
    killed ≤ killed + survived := by
  omega

theorem mutation_all_killed_iff_no_survivors
    {killed survived : Nat} :
    survived = 0 ↔ killed + survived = killed := by
  omega

-- ============================================================
-- 26. Tool-confidence classification (C14, ISO 26262 TCL /
-- DO-330 analogue).  Classification is a process label driven
-- by tool impact and error detection; it is monotone in both
-- and it never proves a claim correct.
-- ============================================================

inductive ToolImpact where
  | ti1NoImpact
  | ti2CanMissError
deriving DecidableEq

inductive ErrorDetection where
  | tdHigh
  | tdLow
deriving DecidableEq

/-- TCL analogue: no impact -> 1; can-miss with high detection
    (independent gates) -> 2; can-miss with low detection -> 3. -/
def toolConfidenceLevel : ToolImpact → ErrorDetection → Nat
  | .ti1NoImpact, _ => 1
  | .ti2CanMissError, .tdHigh => 2
  | .ti2CanMissError, .tdLow => 3

theorem tcl_no_impact_is_one (td : ErrorDetection) :
    toolConfidenceLevel .ti1NoImpact td = 1 := by
  cases td <;> rfl

/-- Worse detection never lowers the required confidence
    level for a can-miss tool. -/
theorem tcl_worse_detection_not_lower :
    toolConfidenceLevel .ti2CanMissError .tdHigh ≤
    toolConfidenceLevel .ti2CanMissError .tdLow := by
  decide

/-- Higher impact never lowers the required level at fixed
    detection. -/
theorem tcl_higher_impact_not_lower (td : ErrorDetection) :
    toolConfidenceLevel .ti1NoImpact td ≤
    toolConfidenceLevel .ti2CanMissError td := by
  cases td <;> decide

/-- Refutation: a TCL1 classification does not prove any
    emitted claim true; classification and correctness are
    independent variables.  Only scoped N/N evidence does. -/
theorem tcl_not_correctness :
    ∃ (claimTrue : Bool) (td : ErrorDetection),
      toolConfidenceLevel .ti1NoImpact td = 1 ∧
      claimTrue = false :=
  ⟨false, .tdHigh, rfl, rfl⟩

-- ============================================================
-- 27. Cap labelling (C23): shown = min cap total.
-- ============================================================

def shownOfCap (cap total : Nat) : Nat := min cap total

theorem shown_le_total (cap total : Nat) :
    shownOfCap cap total ≤ total :=
  Nat.min_le_right cap total

theorem shown_le_cap (cap total : Nat) :
    shownOfCap cap total ≤ cap :=
  Nat.min_le_left cap total

theorem shown_eq_total_iff {cap total : Nat} :
    shownOfCap cap total = total ↔ total ≤ cap := by
  unfold shownOfCap
  constructor
  · intro h
    by_cases hc : total ≤ cap
    · exact hc
    · have : min cap total = cap := by
        apply Nat.min_eq_left
        omega
      omega
  · intro h
    exact Nat.min_eq_right h

/-- Refutation: the shown count alone does not determine the
    total (20 shown is both "20 of 20" and "20 of 100"), which
    is why every capped output must carry its total. -/
theorem shown_not_determine_total :
    ∃ cap t₁ t₂ : Nat,
      shownOfCap cap t₁ = shownOfCap cap t₂ ∧ t₁ ≠ t₂ :=
  ⟨20, 20, 100, by decide, by decide⟩

-- ============================================================
-- 28. Precision gate (C4 enforcement): a headline consumer
-- accepts only exact/compiler ranks; approximate and
-- suggestion ranks are rejected by construction.
-- ============================================================

inductive PrecisionRank where
  | suggestion
  | approximate
  | declaredText
  | exact
  | compiler
deriving DecidableEq

def precisionRankValue : PrecisionRank → Nat
  | .suggestion => 0
  | .approximate => 1
  | .declaredText => 2
  | .exact => 3
  | .compiler => 4

def headlineAccepts (p : PrecisionRank) : Bool :=
  decide (3 ≤ precisionRankValue p)

theorem headline_rejects_approximate :
    headlineAccepts .approximate = false := by decide

theorem headline_rejects_suggestion :
    headlineAccepts .suggestion = false := by decide

theorem headline_rejects_declared_text :
    headlineAccepts .declaredText = false := by decide

theorem headline_accepts_exact_and_compiler :
    headlineAccepts .exact = true ∧
    headlineAccepts .compiler = true := by
  decide

/-- Refutation: passing the precision gate does not prove the
    claim semantically true; rank is a label discipline, and
    an exact-labelled false edge is still false.  Gate +
    labelled-corpus precision/recall are separate evidence. -/
theorem precision_gate_not_truth :
    ∃ claimTrue : Bool,
      headlineAccepts .exact = true ∧ claimTrue = false :=
  ⟨false, by decide, rfl⟩

-- ============================================================
-- 29. Collision budget shape (C11): pair count grows
-- quadratically; the 64-bit budget in the qualification doc
-- is computed from this count, and the runtime guard turns
-- a collision into a loud error instead of a silent merge.
-- ============================================================

def pairCount (n : Nat) : Nat := n * (n - 1) / 2

theorem pair_count_mono {m n : Nat} (h : m ≤ n) :
    pairCount m ≤ pairCount n := by
  unfold pairCount
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul h
  omega

theorem pair_count_zero_one :
    pairCount 0 = 0 ∧ pairCount 1 = 0 := by decide

/-- Refutation: zero pairs at n ≤ 1 does not bound collision
    risk at scale; pairCount is unbounded, so no fixed-width
    truncated ID is collision-free for all n. -/
theorem pair_count_unbounded :
    ∀ bound : Nat, ∃ n, bound < pairCount n := by
  intro bound
  refine ⟨bound + 2, ?_⟩
  unfold pairCount
  have h2 : bound + 2 - 1 = bound + 1 := by omega
  rw [h2]
  have h3 : (bound + 1) * 2 ≤ (bound + 2) * (bound + 1) := by
    have h5 : (bound + 1) * 2 ≤ (bound + 1) * (bound + 2) := by
      apply Nat.mul_le_mul_left
      omega
    rwa [Nat.mul_comm (bound + 1) (bound + 2)] at h5
  have h4 : bound + 1 ≤ (bound + 2) * (bound + 1) / 2 :=
    Nat.le_div_iff_mul_le (by decide) |>.mpr h3
  omega

#print axioms reach_trans
#print axioms impact_mono
#print axioms mem_dedupAux
#print axioms dedup_preserves_mem
#print axioms refactor_preserves_spec
#print axioms projection_loses_information
#print axioms code_equality_needs_injectivity
#print axioms layer_union_grows_impact
#print axioms dimension_restriction_subset
#print axioms projection3d_loses_information
#print axioms impact_does_not_determine_relation
#print axioms bray_curtis_identical
#print axioms bray_curtis_magnitude_matters
#print axioms relative_score_zero_deviation
#print axioms relative_score_positive_deviation_below_one
#print axioms scoped_local_eq_iff
#print axioms scoped_local_injective
#print axioms scoped_local_distinct_documents
#print axioms scoped_local_distinct_locals
#print axioms unscoped_local_key_not_injective
#print axioms unscoped_merge_conflates_documents
#print axioms impact_step_expand
#print axioms impact_step_reverse_dep
#print axioms impact_closure_transitive_through_file
#print axioms impact_chain_iff_reach
#print axioms impact_closure_mono
#print axioms impact_within_expand_same_depth
#print axioms impact_within_transitive_through_file
#print axioms impact_within_mono_budget
#print axioms impact_within_sound
#print axioms impact_within_complete
#print axioms reverse_dep_only_misses_transitive_dependent
#print axioms dimension_union_reach_not_in_single_dimension
#print axioms dep_kind_normal_ne_dev
#print axioms dep_normal_subset_all
#print axioms dep_dev_subset_all
#print axioms dep_all_iff_labelled_kinds
#print axioms dep_shipped_subset_all
#print axioms dev_only_edge_excluded_from_shipped
#print axioms dev_only_edge_excluded_from_normal
#print axioms unlabelled_dep_merge_conflates_kinds
#print axioms dep_normal_impact_subset_all
#print axioms dep_all_impact_not_normal_impact
#print axioms take_drop_eq_marker_append
#print axioms parse_canonical_sound
#print axioms parse_canonical_complete
#print axioms parse_canonical_iff_declared
#print axioms declared_link_mentions_name
#print axioms substring_mention_not_declared
#print axioms embedded_declaration_not_declared
#print axioms unique_best_is_unique
#print axioms tied_top_scores_not_unique
#print axioms hash_drift_iff_ne
#print axioms drift_candidate_requires_code_change
#print axioms drift_candidate_requires_proof_unchanged
#print axioms unchanged_code_not_drift_candidate
#print axioms unproven_suggestion_not_accepted
#print axioms accepted_implies_gate_accepted
#print axioms frame_append_injective
#print axioms frame_injective
#print axioms frameSeq_injective
#print axioms encodePair_injective
#print axioms encodePair_scoped_distinct
#print axioms concat_not_injective
#print axioms separator_concat_not_injective
#print axioms unframed_stream_twin
#print axioms truncated_hash_collides
#print axioms cache_fresh_of_injective
#print axioms cache_stale_if_input_uncovered
#print axioms fingerprint_equality_needs_injectivity
#print axioms classify_changed_iff
#print axioms classify_unchanged_iff
#print axioms classify_added
#print axioms classify_removed
#print axioms classify_partition
#print axioms drift_categories_exclusive
#print axioms drift_categories_exhaustive
#print axioms impact_within_zero_iff
#print axioms impact_within_mono_relations
#print axioms impact_depth_exact_regression
#print axioms select_starts_exact_wins
#print axioms select_starts_fallback_only_if_no_exact
#print axioms empty_query_matches_all
#print axioms lookup_unique_singleton
#print axioms lookup_unique_ambiguous
#print axioms lookup_unique_none
#print axioms lookup_unique_sound
#print axioms intended_mention_disjoint
#print axioms substring_name_not_token
#print axioms dev_not_shipped
#print axioms target_dev_not_shipped
#print axioms normal_shipped
#print axioms dev_dep_never_violation
#print axioms self_dep_is_violation
#print axioms backwards_dep_not_violation
#print axioms same_scc_refl
#print axioms same_scc_symm
#print axioms same_scc_trans
#print axioms self_loop_on_cycle
#print axioms on_cycle_reach_self
#print axioms refl_not_cycle
#print axioms dedupAux_length_le
#print axioms dedup_length_le
#print axioms deviationCount_eq_zero_iff
#print axioms deviationCount_mono
#print axioms relative_score_antitone
#print axioms relative_score_eq_100_iff
#print axioms sumAbsDiff_le_sumAdd
#print axioms sumAbsDiff_eq_zero_iff
#print axioms bray_unequal_length_outside_domain
#print axioms decode_varint_single
#print axioms decode_varint_empty
#print axioms decode_varint_truncated_continuation
#print axioms decode_varint_overlong_rejected
#print axioms decode_varint_two_byte
#print axioms endpoints_preserved_add_node
#print axioms endpoints_preserved_add_edge
#print axioms dangling_edge_breaks_invariant
#print axioms keysKnown_sound
#print axioms keysKnown_rejects_unallowed
#print axioms parent_pattern_escapes_root
#print axioms plain_pattern_stays_under_root
#print axioms resolve_no_parent_extends
#print axioms taggedFrame_injective_pair
#print axioms fingerprintStream_injective
#print axioms fingerprint_change_detected_of_injective
#print axioms fingerprint_collision_hides_change
#print axioms key_parts_determined
#print axioms hash_drift_sound
#print axioms hash_equal_of_content_equal
#print axioms drift_detected_of_injective
#print axioms hash_equal_not_content_equal
#print axioms two_recorded_hashes_at_most_one_matches
#print axioms recorded_hash_unique_binding
#print axioms link_fresh_or_drifted
#print axioms endpointsOk_iff
#print axioms validator_rejects_dangling
#print axioms validator_accepts_well_formed
#print axioms valid_graph_not_semantically_true
#print axioms validator_mono_add_node
#print axioms precision_one_iff_no_fp
#print axioms recall_one_iff_no_fn
#print axioms precision_perfect_recall_imperfect
#print axioms confusion_counts_partition
#print axioms impact_depths_nested
#print axioms impact_start_included
#print axioms impact_adding_edges_mono
#print axioms impact_fixed_budget_incomplete
#print axioms unique_best_stable_under_weaker_addition
#print axioms unique_best_not_monotone
#print axioms deviation_req_zero_iff
#print axioms deviation_not_required_ignores_uncertified
#print axioms deviation_zero_not_no_uncertified
#print axioms deviation_req_mono
#print axioms dedupAux_nodup_and_disjoint
#print axioms dedup_nodup
#print axioms dedupAux_eq_self_of_nodup
#print axioms dedup_idempotent
#print axioms scc_class_coherent
#print axioms on_cycle_same_scc
#print axioms enumeration_not_determined_by_membership
#print axioms baseline_self_classify_unchanged
#print axioms baseline_regeneration_all_unchanged
#print axioms lookup_unique_iff
#print axioms lookup_unique_none_of_length_ne_one
#print axioms total_parser_not_sound
#print axioms bray_curtis_pct_le_100
#print axioms relative_score_pct_le_100
#print axioms bray_num_eq_sumAdd_iff
#print axioms layering_decision_true_iff
#print axioms layering_each_condition_independent
#print axioms validator_each_condition_independent
#print axioms mcdc_not_condition_correctness
#print axioms score_pct_le_100
#print axioms score_pct_eq_100_of_eq
#print axioms score_pct_zero_whole
#print axioms score_pct_100_not_complete
#print axioms mutation_counts_partition
#print axioms mutation_all_killed_iff_no_survivors
#print axioms tcl_no_impact_is_one
#print axioms tcl_worse_detection_not_lower
#print axioms tcl_higher_impact_not_lower
#print axioms tcl_not_correctness
#print axioms shown_le_total
#print axioms shown_le_cap
#print axioms shown_eq_total_iff
#print axioms shown_not_determine_total
#print axioms headline_rejects_approximate
#print axioms headline_rejects_suggestion
#print axioms headline_rejects_declared_text
#print axioms headline_accepts_exact_and_compiler
#print axioms precision_gate_not_truth
#print axioms pair_count_mono
#print axioms pair_count_zero_one
#print axioms pair_count_unbounded
