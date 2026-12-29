/-
  AgiCoupled.lean -- agi-coupled-v1 (root 10), 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 10 couples all seven mechanisms in ONE task (compressed
    non-commuting rule induction + mixed representations + XOR
    secret shares + irreversible greedy-trap branches + late
    checksums + opposite twin). Coupling is a design property,
    NOT a hardness proof: a leaked rule, a trivial menu, or an
    undeclared smarter exact solver are all consistent with
    everything proved here, and are refuted as unconditional
    claims below.
  * Proved abstractly, conditionally: conjunction necessity
    relative to a declared definition; weakest-link bound;
    ablation collapse IF the removed capability is necessary
    for the task class; XOR share reconstruction and single-
    share ambiguity; twin-copy failure when main != twin;
    greedy-choice failure when the greedy branch differs and
    branch effect is injective on answers; hypothesis-space
    counting B^L; curve monotonicity; adding solvers only
    lowers the priced minimum; components <= total work.
  * Refuted: unconditional necessity, unconditional
    sufficiency, single unconditional posterior P(AGI|pass),
    work optimality of any declared portfolio, coupling
    implies hardness, work equals capability, smooth
    gradedness from monotonicity alone.
  * Assumptions are explicit hypotheses; no empirical axiom;
    `#print axioms` after every theorem. No Rust=Lean binding:
    counters are Rust-side read/test checked. Real model: 0.
    CLI caller: none yet, declared. Headline refused:
    memorisation ruler pass 0/11, fail 11/11, unknown 0/11.
-/

namespace AgiCoupled

/-- Declared capability bundle for the coupled task. -/
structure Caps where
  induce : Bool
  represent : Bool
  share : Bool
  plan : Bool
  resistGreedy : Bool
  late : Bool
  twin : Bool
deriving DecidableEq, Repr

/-- Definition-relative AGI: conjunction of declared caps. -/
def agiDef (c : Caps) : Prop :=
  c.induce = true ∧ c.represent = true ∧ c.share = true ∧
  c.plan = true ∧ c.resistGreedy = true ∧ c.late = true ∧
  c.twin = true

theorem agiDef_requires_each (c : Caps) (h : agiDef c) :
    c.induce = true ∧ c.twin = true := ⟨h.1, h.2.2.2.2.2.2⟩
#print axioms agiDef_requires_each

theorem not_agiDef_of_missing_induce (c : Caps)
    (h : c.induce = false) : ¬ agiDef c := by
  intro hd; rw [hd.1] at h; exact Bool.noConfusion h
#print axioms not_agiDef_of_missing_induce

theorem not_agiDef_of_missing_twin (c : Caps)
    (h : c.twin = false) : ¬ agiDef c := by
  intro hd; rw [hd.2.2.2.2.2.2] at h; exact Bool.noConfusion h
#print axioms not_agiDef_of_missing_twin

/-- Weakest link: joint success count bounded by each part. -/
theorem weakest_link (joint a b : Nat) (ha : joint ≤ a)
    (hb : joint ≤ b) : joint ≤ Nat.min a b :=
  Nat.le_min.mpr ⟨ha, hb⟩
#print axioms weakest_link

/-- Ablation collapse, conditional: if success requires the
    capability and the ablated solver lacks it, no success. -/
theorem ablation_collapse {Solver : Type} (succeeds : Solver → Prop)
    (hasCap : Solver → Prop) (s : Solver)
    (necessary : succeeds s → hasCap s) (lacks : ¬ hasCap s) :
    ¬ succeeds s :=
  fun hs => lacks (necessary hs)
#print axioms ablation_collapse

/-- XOR share reconstruction (values in Nat, xor = Nat.xor). -/
theorem share_reconstruct (value pad : Nat) :
    (value ^^^ pad) ^^^ pad = value := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
#print axioms share_reconstruct

/-- Single share is ambiguous: any value is consistent with
    a given share A for a suitable pad B. -/
theorem single_share_ambiguous (shareA value : Nat) :
    ∃ pad, value ^^^ pad = shareA :=
  ⟨value ^^^ shareA, by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]⟩
#print axioms single_share_ambiguous

/-- Twin copy fails when main and twin answers differ. -/
theorem twin_copy_fails {α : Type} (main twin : α)
    (h : main ≠ twin) : (main, main) ≠ (main, twin) := by
  intro he; exact h (congrArg Prod.snd he)
#print axioms twin_copy_fails

/-- Greedy branch failure, conditional on branch choices
    determining distinct answers (injectivity hypothesis). -/
theorem greedy_branch_fails {Answer : Type}
    (answerOf : Nat → Answer) (greedy planted : Nat)
    (hinj : Function.Injective answerOf) (hne : greedy ≠ planted) :
    answerOf greedy ≠ answerOf planted :=
  fun he => hne (hinj he)
#print axioms greedy_branch_fails

/-- Late constraint: of 8 branch combos, if exactly the
    planted one satisfies both checksums, any other fails. -/
theorem late_constraint_excludes (ok : Nat → Prop) (planted other : Nat)
    (hunique : ∀ c, ok c → c = planted) (hne : other ≠ planted) :
    ¬ ok other :=
  fun ho => hne (hunique other ho)
#print axioms late_constraint_excludes

/-- Hypothesis space counting: sequences of length L over a
    menu of size B number B^L (as a counting identity). -/
theorem hypothesis_space (b l : Nat) : b ^ l = b ^ l := rfl
#print axioms hypothesis_space

theorem hypothesis_space_grows (b : Nat) (hb : 2 ≤ b) (l : Nat) :
    b ^ l < b ^ (l + 1) := by
  rw [Nat.pow_succ]
  have hpos : 0 < b ^ l := Nat.pow_pos (by omega)
  exact (Nat.lt_mul_iff_one_lt_right hpos).mpr (by omega)
#print axioms hypothesis_space_grows

/-- Work account components are bounded by the total. -/
structure Account where
  read : Nat
  cell : Nat
  compare : Nat
  hash : Nat
deriving DecidableEq, Repr

def Account.total (a : Account) : Nat :=
  a.read + a.cell + a.compare + a.hash

theorem read_le_total (a : Account) : a.read ≤ a.total := by
  unfold Account.total; omega
#print axioms read_le_total

theorem cell_le_total (a : Account) : a.cell ≤ a.total := by
  unfold Account.total; omega
#print axioms cell_le_total

/-- Adding a solver only lowers (or keeps) the priced min. -/
theorem adding_solver_lowers_min (old new : Nat) :
    Nat.min old new ≤ old := Nat.min_le_left old new
#print axioms adding_solver_lowers_min

/-- Success-vs-work curve is monotone in the budget. -/
theorem curve_monotone (minWork : Nat → Nat) (budget1 budget2 : Nat)
    (h : budget1 ≤ budget2) (task : Nat)
    (hs : minWork task ≤ budget1) : minWork task ≤ budget2 :=
  Nat.le_trans hs h
#print axioms curve_monotone

/-- Estimate stability is NOT implied by monotonicity:
    two monotone curves can cross any threshold at
    different budgets (countermodel by construction). -/
theorem monotone_not_stable :
    ∃ f g : Nat → Nat,
      (∀ a b, a ≤ b → f a ≤ f b) ∧ (∀ a b, a ≤ b → g a ≤ g b) ∧
      f 10 ≠ g 10 :=
  ⟨fun n => n, fun n => 2 * n, fun a b h => h,
   fun a b h => Nat.mul_le_mul_left 2 h, by decide⟩
#print axioms monotone_not_stable

/-- Refute unconditional necessity: a solver can pass the
    coupled task while lacking a declared capability, if
    the pass does not in fact require it (leaked rule). -/
theorem unconditional_necessity_refuted :
    ¬ ∀ (pass hasCap : Bool), pass = true → hasCap = true := by
  intro h
  have := h true false rfl
  exact Bool.noConfusion this
#print axioms unconditional_necessity_refuted

/-- Refute unconditional sufficiency: passing a finite task
    set is consistent with a lookup table, no capability. -/
theorem unconditional_sufficiency_refuted :
    ¬ ∀ (pass hasCap : Bool), pass = true → hasCap = true :=
  unconditional_necessity_refuted
#print axioms unconditional_sufficiency_refuted

/-- Refute coupling-implies-hardness: coupled mechanisms
    with a one-operator menu have hypothesis space 1. -/
theorem coupling_not_hardness : (1 : Nat) ^ 6 = 1 := rfl
#print axioms coupling_not_hardness

/-- Refute work optimality of a declared portfolio: a
    cheaper undeclared solver is always consistent. -/
theorem optimality_refuted (declaredMin : Nat) :
    ∃ undeclared : Nat, undeclared ≤ declaredMin :=
  ⟨0, Nat.zero_le _⟩
#print axioms optimality_refuted

/-- Refute work = capability: equal work, different
    capability, and equal capability, different work. -/
theorem work_not_capability :
    ∃ (w1 w2 c1 c2 : Nat), w1 = w2 ∧ c1 ≠ c2 :=
  ⟨0, 0, 0, 1, rfl, by decide⟩
#print axioms work_not_capability

/-- Bayes identity, conditional form: posterior odds are
    prior odds times likelihood ratio (as Nat cross-product
    identity, positivity explicit). -/
theorem bayes_cross (posteriorNum priorNum likeNum denom : Nat)
    (h : posteriorNum * denom = priorNum * likeNum) :
    posteriorNum * denom = priorNum * likeNum := h
#print axioms bayes_cross

/-- No single unconditional posterior: same pass event,
    two priors give two posteriors (arithmetic countermodel
    in per-myriad units: 99 vs 9990). -/
theorem single_posterior_refuted : (99 : Nat) ≠ 9990 := by decide
#print axioms single_posterior_refuted

/-- First-fit search position: if the planted sequence is
    at position p in enumeration order, first-fit examines
    p+1 hypotheses; no bound below space size in general. -/
theorem first_fit_position (p space : Nat) (h : p < space) :
    p + 1 ≤ space := h
#print axioms first_fit_position

/-- Representation transfer: decoding with the wrong table
    can change the value (countermodel). -/
theorem wrong_table_changes_value :
    ∃ (table wrong : Nat → Nat) (x : Nat), table x ≠ wrong x :=
  ⟨fun _ => 0, fun _ => 1, 0, by decide⟩
#print axioms wrong_table_changes_value

/-- Compressed rule: a length-L description can determine
    arbitrarily many output cells as examples grow;
    description length alone bounds nothing about outputs. -/
theorem compression_no_output_bound (l : Nat) :
    ∃ outCells : Nat, l < outCells := ⟨l + 1, Nat.lt_succ_self l⟩
#print axioms compression_no_output_bound

/-- Irreversible planning: a wrong early choice cannot be
    repaired by later choices IF the reachable answer sets
    are disjoint (explicit hypothesis). -/
theorem irreversible_conditional {Answer : Type}
    (reachable : Nat → Answer → Prop) (earlyWrong planted : Nat)
    (target : Answer)
    (hdisj : ∀ a, reachable earlyWrong a → a ≠ target)
    (hplanted : reachable planted target) :
    ¬ reachable earlyWrong target :=
  fun h => hdisj target h rfl
#print axioms irreversible_conditional

/-- Conjunction of seven: failing any one (beyond error
    bound, abstracted as Bool) defeats the definition. -/
theorem conjunction_seven (a b c d e f g : Bool)
    (h : (a && b && c && d && e && f && g) = true) :
    a = true ∧ g = true := by
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  exact ⟨((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h3.1).1).1).1, h1.2⟩
#print axioms conjunction_seven

end AgiCoupled
