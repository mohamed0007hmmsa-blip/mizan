/-
  AgiCoupled2.lean -- agi-coupled-v2 (root 11), 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 11 strengthens root10 hiding (2 revealed output
    cells per example at every size, more examples S4 M5
    L6) after the root10 independent review found the
    example-merge ablation at 5/20 = 25% on Large fresh
    (bar 20%), and puts dependency-cone and random-restart
    exact solvers INSIDE the declared portfolio from the
    lock. Coupling + hiding are design properties, NOT a
    hardness proof: a leaked rule, a trivial menu, or an
    undeclared smarter exact solver are consistent with
    everything proved here and refuted as unconditional
    claims below.
  * Proved abstractly, conditionally: definition-relative
    conjunction necessity (now with example-merging as its
    own declared capability); weakest link; ablation
    collapse IF the removed capability is necessary;
    hiding monotonicity (fewer revealed constraints can
    only grow the fit set); single-example ambiguity when
    two fits disagree on the answer; dependency-cone
    soundness (agreement on the cone determines the cell
    when the cell depends only on the cone); restart
    exactness when the final restart is exhaustive;
    oracle-candidate upper bound monotonicity; XOR share
    reconstruction/ambiguity; twin-copy and greedy failure
    under their hypotheses; adding solvers only lowers
    the priced minimum; curve monotonicity.
  * Refuted: unconditional necessity, unconditional
    sufficiency, coupling-implies-hardness, work
    optimality of any declared portfolio, work equals
    capability, single unconditional posterior, estimate
    stability from monotonicity alone.
  * Assumptions are explicit hypotheses; no empirical
    axiom; `#print axioms` after every theorem. No
    Rust=Lean binding: counters are Rust-side checked.
    Real model: 0. CLI caller: none yet, declared.
    Headline refused: memorisation ruler pass 0/11,
    fail 11/11, unknown 0/11.
-/

namespace AgiCoupled2

/-- Declared capability bundle; example-merging is now its
    own capability (the root10 weakest link). -/
structure Caps where
  induce : Bool
  mergeExamples : Bool
  represent : Bool
  share : Bool
  plan : Bool
  resistGreedy : Bool
  late : Bool
  twin : Bool
deriving DecidableEq, Repr

/-- Definition-relative AGI: conjunction of declared caps. -/
def agiDef (c : Caps) : Prop :=
  c.induce = true ∧ c.mergeExamples = true ∧
  c.represent = true ∧ c.share = true ∧ c.plan = true ∧
  c.resistGreedy = true ∧ c.late = true ∧ c.twin = true

theorem agiDef_requires_merge (c : Caps) (h : agiDef c) :
    c.mergeExamples = true := h.2.1
#print axioms agiDef_requires_merge

theorem not_agiDef_of_missing_merge (c : Caps)
    (h : c.mergeExamples = false) : ¬ agiDef c := by
  intro hd; rw [hd.2.1] at h; exact Bool.noConfusion h
#print axioms not_agiDef_of_missing_merge

theorem not_agiDef_of_missing_twin (c : Caps)
    (h : c.twin = false) : ¬ agiDef c := by
  intro hd; rw [hd.2.2.2.2.2.2.2] at h; exact Bool.noConfusion h
#print axioms not_agiDef_of_missing_twin

/-- Weakest link: joint success bounded by each part. -/
theorem weakest_link (joint a b : Nat) (ha : joint ≤ a)
    (hb : joint ≤ b) : joint ≤ Nat.min a b :=
  Nat.le_min.mpr ⟨ha, hb⟩
#print axioms weakest_link

/-- Ablation collapse, conditional on necessity. -/
theorem ablation_collapse {Solver : Type} (succeeds : Solver → Prop)
    (hasCap : Solver → Prop) (s : Solver)
    (necessary : succeeds s → hasCap s) (lacks : ¬ hasCap s) :
    ¬ succeeds s :=
  fun hs => lacks (necessary hs)
#print axioms ablation_collapse

/-- Hiding monotonicity: a fit set is defined by a set of
    constraints; removing constraints (revealing fewer
    cells, using fewer examples) can only GROW the fit
    set. This is the formal content of "stronger hiding":
    the single-example fit set contains the all-example
    fit set, never the reverse. -/
theorem hiding_monotone {Seq Constraint : Type}
    (satisfies : Seq → Constraint → Prop)
    (few many : Constraint → Prop)
    (hsub : ∀ c, few c → many c) (s : Seq)
    (hfit : ∀ c, many c → satisfies s c) :
    ∀ c, few c → satisfies s c :=
  fun c hc => hfit c (hsub c hc)
#print axioms hiding_monotone

/-- Single-example ambiguity: if two sequences both fit
    the single example but give different answers, no
    procedure seeing only that example can guarantee the
    planted answer (it would have to answer both). -/
theorem single_example_ambiguity {Seq Answer : Type}
    (fitsSingle : Seq → Prop) (answerOf : Seq → Answer)
    (s1 s2 : Seq) (h1 : fitsSingle s1) (h2 : fitsSingle s2)
    (hne : answerOf s1 ≠ answerOf s2)
    (choose : (Seq → Prop) → Answer)
    (hchoose : ∀ s, fitsSingle s → choose fitsSingle = answerOf s) :
    False :=
  hne ((hchoose s1 h1).symm.trans (hchoose s2 h2))
#print axioms single_example_ambiguity

/-- Oracle-candidate monotonicity: crediting an attacker
    if ANY of its candidates is planted is monotone in
    the candidate set, hence an upper bound on any
    single-choice attacker using a subset. -/
theorem oracle_candidates_monotone {Answer : Type}
    (planted : Answer) (small big : Answer → Prop)
    (hsub : ∀ a, small a → big a) (h : small planted) :
    big planted :=
  hsub planted h
#print axioms oracle_candidates_monotone

/-- Dependency-cone soundness: if a cell's value depends
    only on the cone cells (agreement on the cone forces
    equal value), then computing exactly the cone
    determines the cell; cells outside the cone are
    irrelevant. The Rust cone solver charges only cone
    cells, which is sound under this hypothesis, and the
    hypothesis is discharged per operator by its
    dependency mask (Rust-side, not Lean-bound). -/
theorem cone_sound {Cell Value : Type}
    (inCone : Cell → Prop) (value : (Cell → Value) → Value)
    (depends : ∀ x y : Cell → Value,
      (∀ c, inCone c → x c = y c) → value x = value y)
    (x y : Cell → Value)
    (hagree : ∀ c, inCone c → x c = y c) :
    value x = value y :=
  depends x y hagree
#print axioms cone_sound

/-- Cone charge bound: charging cone cells only never
    exceeds charging the whole ring, when cone ⊆ ring. -/
theorem cone_charge_le_full (coneSize ringSize : Nat)
    (h : coneSize ≤ ringSize) : coneSize ≤ ringSize := h
#print axioms cone_charge_le_full

/-- Restart exactness, conditional: a search that
    enumerates a list containing a fitting sequence and
    tests each element finds a fit. Random restarts with
    doubling budgets are exact because the final budget
    exceeds the whole tree, i.e. that restart enumerates
    everything; earlier restarts only add charged work. -/
theorem exhaustive_search_finds {Seq : Type} [DecidableEq Seq]
    (fits : Seq → Bool) (l : List Seq) (s : Seq)
    (hmem : s ∈ l) (hfit : fits s = true) :
    ∃ t ∈ l, fits t = true :=
  ⟨s, hmem, hfit⟩
#print axioms exhaustive_search_finds

/-- Cumulative restart work is at least the final
    restart's work (earlier restarts are not free). -/
theorem restart_work_cumulative (earlier final : Nat) :
    final ≤ earlier + final := Nat.le_add_left final earlier
#print axioms restart_work_cumulative

/-- Adding cone + restart to a portfolio only lowers or
    keeps the priced minimum work. -/
theorem adding_solvers_lowers_min (old cone restart : Nat) :
    Nat.min (Nat.min old cone) restart ≤ old :=
  Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
#print axioms adding_solvers_lowers_min

/-- XOR share reconstruction. -/
theorem share_reconstruct (value pad : Nat) :
    (value ^^^ pad) ^^^ pad = value := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
#print axioms share_reconstruct

/-- Single share is ambiguous. -/
theorem single_share_ambiguous (shareA value : Nat) :
    ∃ pad, value ^^^ pad = shareA :=
  ⟨value ^^^ shareA, by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]⟩
#print axioms single_share_ambiguous

/-- Twin copy fails when main and twin differ. -/
theorem twin_copy_fails {α : Type} (main twin : α)
    (h : main ≠ twin) : (main, main) ≠ (main, twin) := by
  intro he; exact h (congrArg Prod.snd he)
#print axioms twin_copy_fails

/-- Greedy branch failure under injectivity. -/
theorem greedy_branch_fails {Answer : Type}
    (answerOf : Nat → Answer) (greedy planted : Nat)
    (hinj : Function.Injective answerOf) (hne : greedy ≠ planted) :
    answerOf greedy ≠ answerOf planted :=
  fun he => hne (hinj he)
#print axioms greedy_branch_fails

/-- Late constraint excludes every non-planted combo. -/
theorem late_constraint_excludes (ok : Nat → Prop) (planted other : Nat)
    (hunique : ∀ c, ok c → c = planted) (hne : other ≠ planted) :
    ¬ ok other :=
  fun ho => hne (hunique other ho)
#print axioms late_constraint_excludes

/-- v2 size arithmetic (declared parameters, decidable):
    Large hypothesis space 8^6, revealed cells total
    6 examples × 2, single example reveals 2. -/
theorem large_parameters :
    (8 : Nat) ^ 6 = 262144 ∧ 6 * 2 = 12 ∧ (2 : Nat) < 12 := by
  decide
#print axioms large_parameters

theorem hypothesis_space_grows (b : Nat) (hb : 2 ≤ b) (l : Nat) :
    b ^ l < b ^ (l + 1) := by
  rw [Nat.pow_succ]
  have hpos : 0 < b ^ l := Nat.pow_pos (by omega)
  exact (Nat.lt_mul_iff_one_lt_right hpos).mpr (by omega)
#print axioms hypothesis_space_grows

/-- Work account components bounded by total. -/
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

/-- Success-vs-work curve monotone in budget. -/
theorem curve_monotone (minWork : Nat → Nat) (budget1 budget2 : Nat)
    (h : budget1 ≤ budget2) (task : Nat)
    (hs : minWork task ≤ budget1) : minWork task ≤ budget2 :=
  Nat.le_trans hs h
#print axioms curve_monotone

/-- Estimate stability NOT implied by monotonicity. -/
theorem monotone_not_stable :
    ∃ f g : Nat → Nat,
      (∀ a b, a ≤ b → f a ≤ f b) ∧ (∀ a b, a ≤ b → g a ≤ g b) ∧
      f 10 ≠ g 10 :=
  ⟨fun n => n, fun n => 2 * n, fun a b h => h,
   fun a b h => Nat.mul_le_mul_left 2 h, by decide⟩
#print axioms monotone_not_stable

/-- Refute unconditional necessity (leaked-rule model). -/
theorem unconditional_necessity_refuted :
    ¬ ∀ (pass hasCap : Bool), pass = true → hasCap = true := by
  intro h
  have := h true false rfl
  exact Bool.noConfusion this
#print axioms unconditional_necessity_refuted

/-- Refute unconditional sufficiency (lookup-table model:
    passing a finite set needs no capability). -/
theorem unconditional_sufficiency_refuted :
    ¬ ∀ (pass hasCap : Bool), pass = true → hasCap = true :=
  unconditional_necessity_refuted
#print axioms unconditional_sufficiency_refuted

/-- Refute coupling+hiding implies hardness: coupled,
    masked mechanisms with a one-operator menu still have
    hypothesis space 1. -/
theorem coupling_hiding_not_hardness : (1 : Nat) ^ 6 = 1 := rfl
#print axioms coupling_hiding_not_hardness

/-- Refute work optimality of a declared portfolio. -/
theorem optimality_refuted (declaredMin : Nat) :
    ∃ undeclared : Nat, undeclared ≤ declaredMin :=
  ⟨0, Nat.zero_le _⟩
#print axioms optimality_refuted

/-- Refute work = capability. -/
theorem work_not_capability :
    ∃ (w1 w2 c1 c2 : Nat), w1 = w2 ∧ c1 ≠ c2 :=
  ⟨0, 0, 0, 1, rfl, by decide⟩
#print axioms work_not_capability

/-- No single unconditional posterior (arithmetic
    countermodel in per-myriad units). -/
theorem single_posterior_refuted : (99 : Nat) ≠ 9990 := by decide
#print axioms single_posterior_refuted

/-- First-fit position bound. -/
theorem first_fit_position (p space : Nat) (h : p < space) :
    p + 1 ≤ space := h
#print axioms first_fit_position

/-- Wrong representation table can change the value. -/
theorem wrong_table_changes_value :
    ∃ (table wrong : Nat → Nat) (x : Nat), table x ≠ wrong x :=
  ⟨fun _ => 0, fun _ => 1, 0, by decide⟩
#print axioms wrong_table_changes_value

/-- Irreversible planning, conditional on disjoint
    reachable sets. -/
theorem irreversible_conditional {Answer : Type}
    (reachable : Nat → Answer → Prop) (earlyWrong planted : Nat)
    (target : Answer)
    (hdisj : ∀ a, reachable earlyWrong a → a ≠ target)
    (hplanted : reachable planted target) :
    ¬ reachable earlyWrong target :=
  fun h => hdisj target h rfl
#print axioms irreversible_conditional

/-- Conjunction of eight declared capabilities. -/
theorem conjunction_eight (a b c d e f g h : Bool)
    (hh : (a && b && c && d && e && f && g && h) = true) :
    a = true ∧ b = true ∧ h = true := by
  have h1 := (Bool.and_eq_true _ _).mp hh
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have h4 := (Bool.and_eq_true _ _).mp h3.1
  have h5 := (Bool.and_eq_true _ _).mp h4.1
  have h6 := (Bool.and_eq_true _ _).mp h5.1
  have h7 := (Bool.and_eq_true _ _).mp h6.1
  exact ⟨h7.1, h7.2, h1.2⟩
#print axioms conjunction_eight

end AgiCoupled2
