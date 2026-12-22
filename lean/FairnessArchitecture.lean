/-
  FairnessArchitecture.lean — single-source fairness for task
  specs (Mizan, 2026-12-21).

  Mohamed's rule (2026-12-21): the printed description must match
  the final answer completely and leave nothing to guessing;
  every scorer strictness (blank lines, leading space,
  separators, order, extra text) must be explicitly stated in
  the prompt, and a whitespace-only difference is a form defect,
  not a verdict zero, unless exact whitespace was stated as part
  of the task.  The fix ordered was architectural, not a patch:
  a single-source spec from which prompt, ideal, scorer, and
  equivalence are derived mechanically, so any added family
  inherits fairness instead of re-earning it by hand.

  This file formalises that architecture abstractly and proves
  exactly what it buys, under exactly which premises, and what
  breaks when each premise is dropped.

  Model (§1).  A `Spec κ α` carries:
    * `holds c a` — constraint `c` (an identifier from `κ`)
      checked against answer `a`;
    * `stated` — the constraint list the prompt states;
    * `scorer` — the constraint list the scorer actually uses;
    * `equiv` — the declared equivalence on answers (answers
      differing only in unstated form are equivalent);
    * `ideal` — the designated ideal answer.
  The verdict is DEFINED from the scorer list and nothing else:
  `verdict S a = S.scorer.all (fun c => S.holds c a)`.  There is
  no other channel through which a constraint could act; that
  is the single-source point, made definitional.

  Fairness is two explicit premises, each shown load-bearing:
    * prompt completeness — the stated list and the scorer list
      have exactly the same members: no hidden constraint the
      scorer uses but the prompt omits, and no phantom
      constraint the prompt states but the scorer ignores;
    * constraint invariance — every scorer constraint gives the
      same result on equivalent answers, so the verdict depends
      only on the equivalence class.

  What is proven (§2–§4):
    * equivalent answers get equal verdicts (§2);
    * the verdict is determined by the stated-constraint
      profile alone: two answers agreeing on every stated
      constraint get equal verdicts, whatever any unstated
      predicate says about them — no hidden constraint can
      change a verdict, because under completeness every
      scorer constraint is stated (§2);
    * satisfying every stated constraint is exactly passing,
      and violating a stated constraint is exactly failing:
      the prompt is a complete description of the verdict (§2);
    * declared equivalence preserves uniqueness in class form:
      given the ideal passes, exactly one equivalence class
      passes iff every non-equivalent answer fails; passing
      answers are unique up to equivalence, not literally (§3);
    * a concrete fair spec discharges all premises, so the
      architecture is not vacuous (§4).

  Mandatory refutations (§5) — each premise is load-bearing:
    * hidden constraint: the scorer uses an unstated predicate;
      two answers satisfying every stated constraint receive
      different verdicts, even though equivalence-invariance
      holds — completeness is load-bearing;
    * hand-diverged prompt: stated list ≠ scorer list; an
      answer satisfying everything stated fails, and an answer
      violating the stated constraint passes — divergence
      breaks fairness in both directions;
    * unstated whitespace-exactness (the nested-task incident,
      abstracted): content-equivalent answers, both satisfying
      every stated constraint, split verdict true/false solely
      on a leading-space flag the prompt never mentioned;
    * completeness without invariance: even with stated =
      scorer, if a scorer constraint distinguishes equivalent
      answers, equivalent answers split — invariance is
      load-bearing independently;
    * literal uniqueness fails under a nontrivial equivalence:
      two distinct equivalent answers both pass, so uniqueness
      must be stated up to the declared class.

  Scope, stated once: these are theorems about the explicit
  model above.  They do not prove that any real generator
  derives its prompt, scorer, and equivalence from one source,
  that a rendered prompt faithfully encodes the stated list,
  or that a chosen equivalence matches human judgement of
  "same content"; those are the named premises, to be
  discharged by construction, correspondence tests, or audit
  elsewhere.  Nothing here is about general intelligence.  No
  empirical axioms are declared, and every theorem carries an
  axioms-print line.
-/

namespace FairnessArchitecture

/-! ## §1 The model: spec, verdict, fairness premises -/

/-- A task spec: constraint checker, the constraint list the
prompt states, the constraint list the scorer uses, the
declared equivalence on answers, and the ideal answer.  In the
single-source architecture all five come from one definition;
here they are fields so that divergence between them can be
stated — and refuted — precisely. -/
structure Spec (κ α : Type) where
  holds : κ → α → Bool
  stated : List κ
  scorer : List κ
  equiv : α → α → Prop
  ideal : α

/-- An equivalence relation, spelled out (reflexive, symmetric,
transitive); a premise to be supplied for `S.equiv`, never
manufactured by the architecture. -/
def IsEquivRel {α : Type} (r : α → α → Prop) : Prop :=
  (∀ a, r a a) ∧ (∀ a b, r a b → r b a) ∧
    (∀ a b c, r a b → r b c → r a c)

/-- The scorer verdict: every scorer constraint holds.  Defined
from the scorer list and nothing else — there is no side
channel for an unlisted constraint to act through. -/
def verdict {κ α : Type} (S : Spec κ α) (a : α) : Bool :=
  S.scorer.all fun c => S.holds c a

/-- The verdict the prompt describes: every stated constraint
holds.  Fairness (§2) is exactly that this coincides with the
scorer verdict. -/
def statedVerdict {κ α : Type} (S : Spec κ α) (a : α) : Bool :=
  S.stated.all fun c => S.holds c a

/-- The answer satisfies every constraint the prompt states. -/
def SatisfiesStated {κ α : Type} (S : Spec κ α) (a : α) : Prop :=
  ∀ c ∈ S.stated, S.holds c a = true

/-- Two answers agree on every stated constraint: from the
prompt's point of view they are indistinguishable. -/
def SameStatedProfile {κ α : Type} (S : Spec κ α) (a b : α) :
    Prop :=
  ∀ c ∈ S.stated, S.holds c a = S.holds c b

/-- Prompt completeness: stated and scorer lists have exactly
the same members.  Left-to-right is "no hidden constraint";
right-to-left is "no phantom constraint".  Order and repetition
in the lists are irrelevant; membership is what matters. -/
def PromptComplete {κ α : Type} (S : Spec κ α) : Prop :=
  ∀ c, c ∈ S.scorer ↔ c ∈ S.stated

/-- Constraint invariance: every scorer constraint is constant
on equivalence classes, so the verdict can depend only on the
class, never on which representative was submitted. -/
def ConstraintsInvariant {κ α : Type} (S : Spec κ α) : Prop :=
  ∀ c ∈ S.scorer, ∀ a b, S.equiv a b →
    S.holds c a = S.holds c b

/-- A fair spec: the prompt states exactly what the scorer
uses, and what the scorer uses respects the declared
equivalence.  Both halves are load-bearing (§5). -/
def Fair {κ α : Type} (S : Spec κ α) : Prop :=
  PromptComplete S ∧ ConstraintsInvariant S

/-- Exactly one equivalence class passes, in representative
form: some answer passes, and every passing answer is
equivalent to it.  (Well-definedness of "class passes" is
`class_pass_well_defined` in §3.) -/
def ExactlyOneClassPasses {κ α : Type} (S : Spec κ α) : Prop :=
  ∃ a, verdict S a = true ∧
    ∀ b, verdict S b = true → S.equiv b a

/-! ## §2 Fairness: equal verdicts, no hidden constraint -/

/-- List helper: if two answers agree on every constraint in a
list, the all-check over that list agrees on them. -/
theorem all_agree {κ α : Type} (holds : κ → α → Bool)
    (cs : List κ) (a b : α)
    (h : ∀ c ∈ cs, holds c a = holds c b) :
    cs.all (fun c => holds c a) = cs.all (fun c => holds c b) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : holds c a = holds c b := h c (by simp)
    have hcs : ∀ d ∈ cs, holds d a = holds d b :=
      fun d hd => h d (by simp [hd])
    simp [hc, ih hcs]
#print axioms all_agree

/-- List helper: the all-check passes iff every listed
constraint holds. -/
theorem all_eq_true_iff {κ α : Type} (holds : κ → α → Bool)
    (cs : List κ) (a : α) :
    cs.all (fun c => holds c a) = true ↔
      ∀ c ∈ cs, holds c a = true := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons, List.mem_cons, Bool.and_eq_true]
    constructor
    · rintro ⟨hc, hcs⟩ d (rfl | hd)
      · exact hc
      · exact (ih.mp hcs) d hd
    · intro h
      exact ⟨h c (Or.inl rfl),
        ih.mpr (fun d hd => h d (Or.inr hd))⟩
#print axioms all_eq_true_iff

/-- Bool helper: two booleans that are true under the same
condition are equal. -/
theorem bool_eq_of_true_iff {x y : Bool} (h : x = true ↔ y = true) :
    x = y := by
  cases x <;> cases y <;> simp_all
#print axioms bool_eq_of_true_iff

/-- Classical double-negation elimination, named once so the
proofs below need no tactic library beyond core Lean. -/
theorem not_not {p : Prop} (h : ¬¬p) : p :=
  Classical.byContradiction h
#print axioms not_not

/-- No hidden constraint, membership form: under prompt
completeness every constraint the scorer uses is stated in the
prompt.  A scorer constraint absent from the prompt cannot
exist in a fair spec. -/
theorem no_hidden_constraint {κ α : Type} (S : Spec κ α)
    (h : PromptComplete S) (c : κ) (hc : c ∈ S.scorer) :
    c ∈ S.stated :=
  (h c).mp hc
#print axioms no_hidden_constraint

/-- No phantom constraint, membership form: under prompt
completeness every stated constraint is actually used by the
scorer; the prompt does not demand anything the scorer ignores
in a way that could mislead. -/
theorem no_phantom_constraint {κ α : Type} (S : Spec κ α)
    (h : PromptComplete S) (c : κ) (hc : c ∈ S.stated) :
    c ∈ S.scorer :=
  (h c).mpr hc
#print axioms no_phantom_constraint

/-- The scorer verdict IS the stated verdict under prompt
completeness: the prompt is a complete description of how the
answer will be judged, constraint for constraint. -/
theorem verdict_eq_statedVerdict {κ α : Type} (S : Spec κ α)
    (h : PromptComplete S) (a : α) :
    verdict S a = statedVerdict S a := by
  apply bool_eq_of_true_iff
  rw [verdict, statedVerdict, all_eq_true_iff, all_eq_true_iff]
  constructor
  · intro hall c hc
    exact hall c ((h c).mpr hc)
  · intro hall c hc
    exact hall c ((h c).mp hc)
#print axioms verdict_eq_statedVerdict

/-- Satisfying every stated constraint is exactly passing,
under prompt completeness.  An answer that does everything
the prompt asked cannot be failed. -/
theorem pass_iff_satisfies_stated {κ α : Type} (S : Spec κ α)
    (h : PromptComplete S) (a : α) :
    verdict S a = true ↔ SatisfiesStated S a := by
  rw [verdict_eq_statedVerdict S h a, statedVerdict,
    all_eq_true_iff]
  rfl
#print axioms pass_iff_satisfies_stated

/-- Violating a stated constraint is exactly failing, under
prompt completeness: the prompt also does not promise passage
to answers that break its stated rules. -/
theorem fail_iff_violates_stated {κ α : Type} (S : Spec κ α)
    (h : PromptComplete S) (a : α) :
    verdict S a = false ↔
      ∃ c ∈ S.stated, S.holds c a = false := by
  constructor
  · intro hv
    apply not_not; intro hcon
    have hsat : SatisfiesStated S a := by
      intro c hc
      cases hc' : S.holds c a with
      | true => rfl
      | false => exact absurd ⟨c, hc, hc'⟩ hcon
    rw [(pass_iff_satisfies_stated S h a).mpr hsat] at hv
    cases hv
  · rintro ⟨c, hc, hfalse⟩
    cases hv : verdict S a with
    | false => rfl
    | true =>
      have hsat := (pass_iff_satisfies_stated S h a).mp hv
      rw [hsat c hc] at hfalse
      cases hfalse
#print axioms fail_iff_violates_stated

/-- Equivalent answers get equal verdicts, from constraint
invariance alone: the verdict depends only on the equivalence
class. -/
theorem equivalent_equal_verdict {κ α : Type} (S : Spec κ α)
    (h : ConstraintsInvariant S) {a b : α}
    (hab : S.equiv a b) :
    verdict S a = verdict S b :=
  all_agree S.holds S.scorer a b
    (fun c hc => h c hc a b hab)
#print axioms equivalent_equal_verdict

/-- Fair spec, headline form: equivalent answers get equal
verdicts. -/
theorem fair_equivalent_equal_verdict {κ α : Type}
    (S : Spec κ α) (h : Fair S) {a b : α}
    (hab : S.equiv a b) :
    verdict S a = verdict S b :=
  equivalent_equal_verdict S h.2 hab
#print axioms fair_equivalent_equal_verdict

/-- The verdict is determined by the stated-constraint profile
alone, under prompt completeness: answers the prompt cannot
distinguish, the scorer cannot distinguish either.  This is
the precise sense in which no hidden constraint can change a
verdict — anything that could separate the answers is, by
completeness, stated, and on stated constraints they agree. -/
theorem verdict_determined_by_stated_profile {κ α : Type}
    (S : Spec κ α) (h : PromptComplete S) {a b : α}
    (hab : SameStatedProfile S a b) :
    verdict S a = verdict S b :=
  all_agree S.holds S.scorer a b
    (fun c hc => hab c ((h c).mp hc))
#print axioms verdict_determined_by_stated_profile

/-- No hidden constraint can change a verdict, predicate form:
under prompt completeness, an unstated predicate `p` — however
it separates two answers with the same stated profile — has no
effect on their verdicts, because `p` is not consulted: the
verdict is a function of the scorer list, and every member of
that list is stated. -/
theorem hidden_predicate_irrelevant {κ α : Type}
    (S : Spec κ α) (h : PromptComplete S)
    (p : α → Bool) {a b : α}
    (hab : SameStatedProfile S a b)
    (_hp : p a ≠ p b) :
    verdict S a = verdict S b :=
  verdict_determined_by_stated_profile S h hab
#print axioms hidden_predicate_irrelevant

/-- An unstated constraint identifier cannot be a scorer
constraint under completeness: adding it to the scorer would
break completeness, which is exactly the gate a new family
must pass. -/
theorem unstated_not_in_scorer {κ α : Type} (S : Spec κ α)
    (h : PromptComplete S) (c : κ) (hc : c ∉ S.stated) :
    c ∉ S.scorer :=
  fun hsc => hc ((h c).mp hsc)
#print axioms unstated_not_in_scorer

/-! ## §3 Declared equivalence preserves uniqueness -/

/-- "The class passes" is well-defined under invariance: any
two representatives of one class pass or fail together. -/
theorem class_pass_well_defined {κ α : Type} (S : Spec κ α)
    (h : ConstraintsInvariant S) {a b : α}
    (hab : S.equiv a b) :
    verdict S a = true ↔ verdict S b = true := by
  rw [equivalent_equal_verdict S h hab]
#print axioms class_pass_well_defined

/-- Every answer equivalent to a passing ideal passes: the
whole ideal class receives the ideal's verdict.  Form variants
inside the declared equivalence are never failed for form. -/
theorem equivalent_to_ideal_passes {κ α : Type} (S : Spec κ α)
    (h : ConstraintsInvariant S)
    (hideal : verdict S S.ideal = true) {a : α}
    (ha : S.equiv a S.ideal) :
    verdict S a = true := by
  rw [equivalent_equal_verdict S h ha]
  exact hideal
#print axioms equivalent_to_ideal_passes

/-- Uniqueness up to the declared equivalence: if every
non-equivalent answer fails, any two passing answers are
equivalent to each other.  Uniqueness is a property of the
class, and this is the strongest form available once a
nontrivial equivalence is declared (§5 refutes the literal
form). -/
theorem passing_unique_up_to_equiv {κ α : Type} (S : Spec κ α)
    (hr : IsEquivRel S.equiv)
    (hothers : ∀ b, ¬ S.equiv b S.ideal →
      verdict S b = false)
    {a b : α} (ha : verdict S a = true)
    (hb : verdict S b = true) :
    S.equiv a b := by
  have ha' : S.equiv a S.ideal := by
    apply not_not; intro hcon
    rw [hothers a hcon] at ha
    cases ha
  have hb' : S.equiv b S.ideal := by
    apply not_not; intro hcon
    rw [hothers b hcon] at hb
    cases hb
  exact hr.2.2 a S.ideal b ha' (hr.2.1 b S.ideal hb')
#print axioms passing_unique_up_to_equiv

/-- Declared equivalence preserves uniqueness, anchored form:
the ideal passes and every passing answer lies in the ideal
class, iff the ideal passes and every answer outside the
ideal class fails.  Declaring an equivalence neither creates
nor destroys the unique passing class; it only changes what
"the unique answer" means, from a point to a class. -/
theorem unique_class_iff_ideal_and_others {κ α : Type}
    (S : Spec κ α) :
    (verdict S S.ideal = true ∧
      ∀ b, verdict S b = true → S.equiv b S.ideal) ↔
    (verdict S S.ideal = true ∧
      ∀ b, ¬ S.equiv b S.ideal → verdict S b = false) := by
  constructor
  · rintro ⟨hideal, huniq⟩
    refine ⟨hideal, fun b hb => ?_⟩
    cases hv : verdict S b with
    | false => rfl
    | true => exact absurd (huniq b hv) hb
  · rintro ⟨hideal, hothers⟩
    refine ⟨hideal, fun b hb => ?_⟩
    apply not_not; intro hcon
    rw [hothers b hcon] at hb
    cases hb
#print axioms unique_class_iff_ideal_and_others

/-- Declared equivalence preserves uniqueness, class-count
form: given the ideal passes and the declared relation really
is an equivalence, exactly one equivalence class passes iff
every answer outside the ideal class fails.  (Without the
ideal passing, "exactly one class passes" could name some
other class; the anchor is what ties the count to the ideal,
and §5 shows the anchor cannot be dropped.) -/
theorem exactly_one_class_iff {κ α : Type} (S : Spec κ α)
    (hr : IsEquivRel S.equiv)
    (hideal : verdict S S.ideal = true) :
    ExactlyOneClassPasses S ↔
      ∀ b, ¬ S.equiv b S.ideal → verdict S b = false := by
  constructor
  · rintro ⟨a, ha, huniq⟩ b hb
    cases hv : verdict S b with
    | false => rfl
    | true =>
      have hba : S.equiv b a := huniq b hv
      have hai : S.equiv a S.ideal := by
        apply not_not; intro hcon
        -- a passes and is not in the ideal class; but then the
        -- ideal, which passes, must lie in a's class, forcing
        -- a into the ideal class after all.
        have hia : S.equiv S.ideal a := huniq S.ideal hideal
        exact hcon (hr.2.1 S.ideal a hia)
      exact absurd (hr.2.2 b a S.ideal hba hai) hb
  · intro hothers
    refine ⟨S.ideal, hideal, fun b hb => ?_⟩
    apply not_not; intro hcon
    rw [hothers b hcon] at hb
    cases hb
#print axioms exactly_one_class_iff

/-- Fair + unique ideal class, assembled: in a fair spec whose
ideal passes and whose non-equivalent answers fail, exactly
one class passes, every member of the ideal class passes, and
every answer satisfying the stated constraints lies in the
ideal class.  Fairness and uniqueness compose: the prompt
describes exactly the unique passing class. -/
theorem fair_unique_class_compose {κ α : Type} (S : Spec κ α)
    (hfair : Fair S) (hr : IsEquivRel S.equiv)
    (hideal : verdict S S.ideal = true)
    (hothers : ∀ b, ¬ S.equiv b S.ideal →
      verdict S b = false) :
    ExactlyOneClassPasses S ∧
    (∀ a, S.equiv a S.ideal → verdict S a = true) ∧
    (∀ a, SatisfiesStated S a → S.equiv a S.ideal) := by
  refine ⟨(exactly_one_class_iff S hr hideal).mpr hothers,
    fun a ha => equivalent_to_ideal_passes S hfair.2 hideal ha,
    fun a ha => ?_⟩
  have hv : verdict S a = true :=
    (pass_iff_satisfies_stated S hfair.1 a).mpr ha
  apply not_not; intro hcon
  rw [hothers a hcon] at hv
  cases hv
#print axioms fair_unique_class_compose

/-! ## §4 A concrete fair spec: the premises are satisfiable -/

/-- Content/whitespace answers: content identifier plus a
leading-space flag.  Constraint 0 checks content (must be 1);
constraint 1 checks exact whitespace (no leading space). -/
def wsHolds : Nat → Nat × Bool → Bool :=
  fun c a => if c = 0 then a.1 == 1 else !a.2

/-- The fair whitespace spec: only content is stated AND only
content is scored; equivalence is same content.  Whitespace
variation is form, declared equivalent, and not scored —
exactly Mohamed's rule when exact whitespace is not stated. -/
def fairWsSpec : Spec Nat (Nat × Bool) where
  holds := wsHolds
  stated := [0]
  scorer := [0]
  equiv := fun a b => a.1 = b.1
  ideal := (1, false)

/-- The concrete equivalence really is an equivalence
relation. -/
theorem fairWsSpec_equiv_rel : IsEquivRel fairWsSpec.equiv :=
  ⟨fun _ => rfl, fun _ _ h => h.symm,
   fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
#print axioms fairWsSpec_equiv_rel

/-- The concrete spec is fair: completeness and invariance
both hold, proven, not assumed. -/
theorem fairWsSpec_fair : Fair fairWsSpec := by
  constructor
  · intro c
    rfl
  · intro c hc a b hab
    simp only [fairWsSpec, List.mem_singleton] at hc
    subst hc
    have hab' : a.1 = b.1 := hab
    show wsHolds 0 a = wsHolds 0 b
    simp [wsHolds, hab']
#print axioms fairWsSpec_fair

/-- The concrete ideal passes. -/
theorem fairWsSpec_ideal_passes :
    verdict fairWsSpec fairWsSpec.ideal = true := rfl
#print axioms fairWsSpec_ideal_passes

/-- Every answer outside the ideal class fails in the concrete
spec: wrong content fails however clean its whitespace. -/
theorem fairWsSpec_others_fail :
    ∀ b, ¬ fairWsSpec.equiv b fairWsSpec.ideal →
      verdict fairWsSpec b = false := by
  intro b hb
  have h1 : b.1 ≠ 1 := hb
  show verdict fairWsSpec b = false
  simp [verdict, fairWsSpec, wsHolds, h1]
#print axioms fairWsSpec_others_fail

/-- The concrete fair spec has exactly one passing class, by
the composed theorem with every premise discharged above.
The architecture is not vacuous. -/
theorem fairWsSpec_exactly_one_class :
    ExactlyOneClassPasses fairWsSpec :=
  (fair_unique_class_compose fairWsSpec fairWsSpec_fair
    fairWsSpec_equiv_rel fairWsSpec_ideal_passes
    fairWsSpec_others_fail).1
#print axioms fairWsSpec_exactly_one_class

/-- In the concrete fair spec the leading-space variant of the
ideal passes: declared-equivalent form is not failed. -/
theorem fairWsSpec_space_variant_passes :
    verdict fairWsSpec (1, true) = true := rfl
#print axioms fairWsSpec_space_variant_passes

/-! ## §5 Refutations — every premise is load-bearing -/

/-- Hidden-constraint witness: constraint 0 always holds (the
stated content rule); constraint 1 demands the answer be
exactly 0.  The prompt states only constraint 0; the scorer
also uses constraint 1.  Equivalence is literal equality, so
invariance holds — completeness alone is what fails. -/
def hiddenSpec : Spec Nat Nat where
  holds := fun c a => if c = 1 then a == 0 else true
  stated := [0]
  scorer := [0, 1]
  equiv := fun a b => a = b
  ideal := 0

/-- The hidden witness really does satisfy invariance: with
literal-equality equivalence every constraint is invariant.
So the failure below isolates completeness. -/
theorem hiddenSpec_invariant :
    ConstraintsInvariant hiddenSpec := by
  intro c _ a b hab
  rw [hab]
#print axioms hiddenSpec_invariant

/-- REFUTATION (hidden constraint): a scorer using an unstated
predicate breaks fairness.  Answers 0 and 1 both satisfy every
stated constraint, yet their verdicts differ, and the
separating constraint is in the scorer list but not the stated
list.  Invariance holds, so prompt completeness is
load-bearing for stated-profile determination. -/
theorem refute_hidden_constraint :
    ∃ (S : Spec Nat Nat) (a b : Nat),
      ConstraintsInvariant S ∧
      SatisfiesStated S a ∧ SatisfiesStated S b ∧
      verdict S a = true ∧ verdict S b = false ∧
      ∃ c, c ∈ S.scorer ∧ c ∉ S.stated := by
  refine ⟨hiddenSpec, 0, 1, hiddenSpec_invariant,
    ?_, ?_, rfl, rfl, 1, by simp [hiddenSpec],
    by simp [hiddenSpec]⟩
  · intro c hc
    simp only [hiddenSpec, List.mem_singleton] at hc
    subst hc
    rfl
  · intro c hc
    simp only [hiddenSpec, List.mem_singleton] at hc
    subst hc
    rfl
#print axioms refute_hidden_constraint

/-- REFUTATION, universal form: without prompt completeness,
"satisfies everything stated" does not determine the verdict,
even under invariance. -/
theorem refute_stated_determines_without_completeness :
    ¬ ∀ {κ α : Type} (S : Spec κ α),
        ConstraintsInvariant S →
        ∀ a b, SatisfiesStated S a → SatisfiesStated S b →
          verdict S a = verdict S b := by
  intro h
  obtain ⟨S, a, b, hinv, ha, hb, hva, hvb, -⟩ :=
    refute_hidden_constraint
  have := h S hinv a b ha hb
  rw [hva, hvb] at this
  cases this
#print axioms refute_stated_determines_without_completeness

/-- Hand-diverged witness: the prompt states constraint 0
(answer must be 0); the scorer uses constraint 1 (answer must
be 1).  The two lists were edited by hand and diverged — the
failure mode single-source derivation exists to prevent. -/
def divergedSpec : Spec Nat Nat where
  holds := fun c a => if c = 0 then a == 0 else a == 1
  stated := [0]
  scorer := [1]
  equiv := fun a b => a = b
  ideal := 1

/-- REFUTATION (hand-diverged prompt): stated ≠ scorer breaks
fairness in BOTH directions.  Answer 0 satisfies everything
stated and fails; answer 1 violates the stated constraint and
passes.  A prompt maintained separately from the scorer can
simultaneously fail the obedient and pass the disobedient. -/
theorem refute_hand_diverged_prompt :
    ∃ (S : Spec Nat Nat) (a b : Nat),
      S.stated ≠ S.scorer ∧
      SatisfiesStated S a ∧ verdict S a = false ∧
      (¬ SatisfiesStated S b) ∧ verdict S b = true := by
  refine ⟨divergedSpec, 0, 1, by decide, ?_, rfl, ?_, rfl⟩
  · intro c hc
    simp only [divergedSpec, List.mem_singleton] at hc
    subst hc
    rfl
  · intro hsat
    have := hsat 0 (by simp [divergedSpec])
    cases this
#print axioms refute_hand_diverged_prompt

/-- Unstated-whitespace witness: same content/whitespace
answers as §4, but now the scorer ALSO uses constraint 1
(exact whitespace: no leading space) while the prompt still
states only content.  This is the nested-task incident
abstracted: byte-exact scoring of a form detail the prompt
never stated. -/
def unstatedWsSpec : Spec Nat (Nat × Bool) where
  holds := wsHolds
  stated := [0]
  scorer := [0, 1]
  equiv := fun a b => a.1 = b.1
  ideal := (1, false)

/-- REFUTATION (whitespace-exact unstated): the ideal (1,
no leading space) and its content-equivalent variant (1,
leading space) both satisfy every stated constraint, are
equivalent under the declared content equivalence, and yet
split verdict true/false — solely on the unstated whitespace
constraint.  Unstated exact-whitespace scoring zeroes a
content-perfect answer; that is the unfairness the
architecture forbids by construction. -/
theorem refute_unstated_whitespace_exact :
    ∃ (S : Spec Nat (Nat × Bool)) (a b : Nat × Bool),
      S.equiv a b ∧ a ≠ b ∧
      SatisfiesStated S a ∧ SatisfiesStated S b ∧
      verdict S a = true ∧ verdict S b = false ∧
      ∃ c, c ∈ S.scorer ∧ c ∉ S.stated := by
  refine ⟨unstatedWsSpec, (1, false), (1, true), rfl,
    by decide, ?_, ?_, rfl, rfl, 1,
    by simp [unstatedWsSpec], by simp [unstatedWsSpec]⟩
  · intro c hc
    simp only [unstatedWsSpec, List.mem_singleton] at hc
    subst hc
    rfl
  · intro c hc
    simp only [unstatedWsSpec, List.mem_singleton] at hc
    subst hc
    rfl
#print axioms refute_unstated_whitespace_exact

/-- Completeness-without-invariance witness: stated = scorer =
[content, exact whitespace], so the prompt DOES state the
whitespace rule; but equivalence is still content-only.  The
prompt is complete, yet equivalent answers split. -/
def statedWsSpec : Spec Nat (Nat × Bool) where
  holds := wsHolds
  stated := [0, 1]
  scorer := [0, 1]
  equiv := fun a b => a.1 = b.1
  ideal := (1, false)

/-- REFUTATION (completeness alone insufficient): prompt
completeness without constraint invariance does not give
equivalent answers equal verdicts.  Stating a form rule does
not reconcile it with a declared equivalence that ignores
form; the architecture must either score only
equivalence-invariant constraints or narrow the equivalence —
invariance is load-bearing independently of completeness. -/
theorem refute_completeness_without_invariance :
    ∃ (S : Spec Nat (Nat × Bool)) (a b : Nat × Bool),
      PromptComplete S ∧ S.equiv a b ∧
      verdict S a = true ∧ verdict S b = false := by
  refine ⟨statedWsSpec, (1, false), (1, true), ?_, rfl, rfl, rfl⟩
  intro c
  rfl
#print axioms refute_completeness_without_invariance

/-- REFUTATION, universal form: completeness alone does not
imply equivalent answers get equal verdicts. -/
theorem refute_complete_implies_class_verdict :
    ¬ ∀ {κ α : Type} (S : Spec κ α), PromptComplete S →
        ∀ a b, S.equiv a b → verdict S a = verdict S b := by
  intro h
  obtain ⟨S, a, b, hcomp, hab, hva, hvb⟩ :=
    refute_completeness_without_invariance
  have := h S hcomp a b hab
  rw [hva, hvb] at this
  cases this
#print axioms refute_complete_implies_class_verdict

/-- REFUTATION (literal uniqueness): under a nontrivial
declared equivalence, two DISTINCT answers both pass in a
fair spec.  Uniqueness survives only in class form (§3);
any headline claim of a literally unique passing answer is
false once form equivalence is declared. -/
theorem refute_literal_uniqueness_under_equiv :
    ∃ (S : Spec Nat (Nat × Bool)) (a b : Nat × Bool),
      Fair S ∧ a ≠ b ∧ S.equiv a b ∧
      verdict S a = true ∧ verdict S b = true :=
  ⟨fairWsSpec, (1, false), (1, true), fairWsSpec_fair,
   by decide, rfl, rfl, rfl⟩
#print axioms refute_literal_uniqueness_under_equiv

/-- REFUTATION (unanchored class count): exactly one class
passing does not, by itself, say the IDEAL class passes — the
unique passing class can be a different one.  This is why
`exactly_one_class_iff` carries the ideal-passes anchor; the
anchor is load-bearing, not decoration. -/
theorem refute_unanchored_exactly_one_class :
    ∃ S : Spec Nat Nat,
      ExactlyOneClassPasses S ∧ verdict S S.ideal = false := by
  refine ⟨{ holds := fun _ a => a == 1
            stated := [0]
            scorer := [0]
            equiv := fun a b => a = b
            ideal := 0 }, ⟨1, rfl, ?_⟩, rfl⟩
  intro b hb
  show b = 1
  cases b with
  | zero => cases hb
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => cases hb
#print axioms refute_unanchored_exactly_one_class

/-! ## §6 Master theorem of this file -/

/-- Assembled fairness architecture: (1) in a fair spec,
equivalent answers get equal verdicts, the verdict is
determined by the stated profile (no hidden constraint can
change it), and satisfying the stated constraints is exactly
passing; (2) declared equivalence preserves uniqueness in
class form, anchored at the ideal; (3) the three boundary
refutations — hidden constraint, hand-diverged prompt,
unstated whitespace-exactness — plus completeness-without-
invariance.  Every premise stays visible. -/
theorem fairness_architecture_master :
    (∀ {κ α : Type} (S : Spec κ α), Fair S →
        ∀ a b, S.equiv a b → verdict S a = verdict S b) ∧
    (∀ {κ α : Type} (S : Spec κ α), PromptComplete S →
        ∀ a b, SameStatedProfile S a b →
          verdict S a = verdict S b) ∧
    (∀ {κ α : Type} (S : Spec κ α), PromptComplete S →
        ∀ a, verdict S a = true ↔ SatisfiesStated S a) ∧
    (∀ {κ α : Type} (S : Spec κ α), IsEquivRel S.equiv →
        verdict S S.ideal = true →
        (ExactlyOneClassPasses S ↔
          ∀ b, ¬ S.equiv b S.ideal →
            verdict S b = false)) ∧
    (∃ (S : Spec Nat Nat) (a b : Nat),
        ConstraintsInvariant S ∧
        SatisfiesStated S a ∧ SatisfiesStated S b ∧
        verdict S a = true ∧ verdict S b = false ∧
        ∃ c, c ∈ S.scorer ∧ c ∉ S.stated) ∧
    (∃ (S : Spec Nat Nat) (a b : Nat),
        S.stated ≠ S.scorer ∧
        SatisfiesStated S a ∧ verdict S a = false ∧
        (¬ SatisfiesStated S b) ∧ verdict S b = true) ∧
    (∃ (S : Spec Nat (Nat × Bool)) (a b : Nat × Bool),
        S.equiv a b ∧ a ≠ b ∧
        SatisfiesStated S a ∧ SatisfiesStated S b ∧
        verdict S a = true ∧ verdict S b = false ∧
        ∃ c, c ∈ S.scorer ∧ c ∉ S.stated) ∧
    ¬ (∀ {κ α : Type} (S : Spec κ α), PromptComplete S →
        ∀ a b, S.equiv a b → verdict S a = verdict S b) :=
  ⟨fun S h _a _b hab => fair_equivalent_equal_verdict S h hab,
   fun S h _a _b hab =>
     verdict_determined_by_stated_profile S h hab,
   fun S h a => pass_iff_satisfies_stated S h a,
   fun S hr hideal => exactly_one_class_iff S hr hideal,
   refute_hidden_constraint,
   refute_hand_diverged_prompt,
   refute_unstated_whitespace_exact,
   refute_complete_implies_class_verdict⟩
#print axioms fairness_architecture_master

end FairnessArchitecture
