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

#print axioms reach_trans
#print axioms impact_mono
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
#print axioms mem_dedupAux
#print axioms unique_best_is_unique
#print axioms tied_top_scores_not_unique
#print axioms hash_drift_iff_ne
#print axioms drift_candidate_requires_code_change
#print axioms drift_candidate_requires_proof_unchanged
#print axioms unchanged_code_not_drift_candidate
#print axioms unproven_suggestion_not_accepted
#print axioms accepted_implies_gate_accepted
