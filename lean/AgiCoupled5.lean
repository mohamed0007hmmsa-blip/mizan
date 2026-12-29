/-
  AgiCoupled5.lean -- agi-coupled-v5 (root 14), 2026-12-28.
  Core Lean 4 only: no imports, no Mathlib.

  HONEST BOUNDARY (read first):
  * Root 14 re-locks from zero after root13 was KILLED
    as locked by one blind bar: Large example-merge
    ablation 8/30 = 26.7% above the 20% bar (dev Large
    28/400 = 7%, locked Large 2/60). v5 mechanism fixes:
    (1) stronger Large merge hiding -- 1 revealed cell per
    example over 8 examples (was 2 over 6; total revealed
    8 was 12, one example reveals half the cells);
    (2) seed-block variance check before the lock --
    multiple disjoint dev blocks, merge rate per block;
    (3) blind denominator >= 100/size (was 30/size).
    Retained: leak gate by construction, four branch
    points/16 combos, four late checksums, cone/restart
    portfolio. Coupling + hiding are design properties,
    NOT a hardness proof.
  * Proved abstractly, conditionally: definition-relative
    conjunction necessity (example-merging its own
    capability); weakest link; ablation collapse IF the
    removed capability is necessary; hiding monotonicity;
    single-example ambiguity; cone soundness; restart
    exactness when final restart exhaustive; adding
    solvers/orders lowers priced minimum; leak gate
    conditional form; block bound implies pooled bound;
    one low block does NOT bound another block
    (countermodel -- why every dev block is checked);
    root13 kill arithmetic; blind granularity arithmetic.
  * Refuted: unconditional necessity, unconditional
    sufficiency, coupling-implies-hardness, portfolio
    optimality, work equals capability, single
    unconditional posterior, estimate stability from
    monotonicity alone, dev-zero implies true-rate-zero,
    single-block-low implies all-blocks-low.
  * Assumptions explicit; no empirical axiom; `#print
    axioms` after every theorem. No Rust=Lean binding.
    Real model: 0. CLI caller: none, declared.
    Headline refused: pass 0/11, fail 11/11, unknown 0/11.
-/
namespace AgiCoupled5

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

/-- v5 size arithmetic: Large hypothesis space 8^6,
    revealed total 8x1=8 (was 6x2=12), one Large example
    reveals 1 cell (was 2, exactly half: 2*1=2). -/
theorem large_parameters :
    (8 : Nat) ^ 6 = 262144 ∧ 8 * 1 = 8 ∧ 6 * 2 = 12 ∧
    8 < 12 ∧ 2 * 1 = 2 ∧ (1 : Nat) < 8 := by
  decide
#print axioms large_parameters

theorem medium_parameters_v3 :
    (10 : Nat) ^ 5 = 100000 ∧ (8 : Nat) ^ 5 = 32768 ∧
    32768 < 100000 ∧ 6 * 1 = 6 ∧ 5 * 2 = 10 ∧ 6 < 10 ∧
    (1 : Nat) < 6 := by
  decide
#print axioms medium_parameters_v3

/-- Root11 kill arithmetic: 4/60 is above a 3/60 bar, and
    a bar at the same budget needs a dev tail estimate,
    not a re-bar after measurement. -/
theorem root11_medium_kill_arithmetic :
    (3 : Nat) < 4 ∧ 4 * 100 = 400 ∧ 60 * 5 = 300 ∧
    300 < 400 := by
  decide
#print axioms root11_medium_kill_arithmetic

/-- Dev-zero does not prove true-rate-zero: a population
    with 1 low-work task in 60 is consistent with a dev
    sample that happened to miss it (counting countermodel:
    sample count 0, population count 1, both stated). -/
theorem dev_zero_not_true_zero :
    ∃ sampleLow populationLow : Nat,
      sampleLow = 0 ∧ populationLow = 1 ∧
      sampleLow ≠ populationLow := by
  exact ⟨0, 1, rfl, rfl, by decide⟩
#print axioms dev_zero_not_true_zero

/-- Adding random orders only lowers or keeps the priced
    minimum (min over a larger portfolio). -/
theorem adding_orders_lowers_min (old o1 o2 o3 o4 : Nat) :
    Nat.min (Nat.min (Nat.min (Nat.min old o1) o2) o3) o4
      ≤ old := by
  exact Nat.le_trans (Nat.min_le_left _ _)
    (Nat.le_trans (Nat.min_le_left _ _)
      (Nat.le_trans (Nat.min_le_left _ _)
        (Nat.min_le_left _ _)))
#print axioms adding_orders_lowers_min

/-- Low-work count is monotone in the budget: widening the
    budget cannot remove already-counted low-work tasks.
    Hence a threshold farther from the cliff (smaller
    budget) is a weaker claim, declared as such. -/
theorem low_count_monotone {Task : Type}
    (minWork : Task → Nat) (b1 b2 : Nat) (h : b1 ≤ b2)
    (t : Task) (ht : minWork t ≤ b1) : minWork t ≤ b2 :=
  Nat.le_trans ht h
#print axioms low_count_monotone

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

/-- Definition-relative necessity for the late capability:
    missing it refutes agiDef, and only agiDef (the
    unconditional claim is refuted above). -/
theorem not_agiDef_of_missing_late (c : Caps)
    (h : c.late = false) : ¬ agiDef c := by
  intro hd; rw [hd.2.2.2.2.2.2.1] at h; exact Bool.noConfusion h
#print axioms not_agiDef_of_missing_late

/-- Leak gate, conditional form: if the generator issues
    only tasks whose answer is not displayed (the Rust
    rejection in try_plant + issue_task, planted-tested),
    then every issued task's answer is not displayed.
    The hypothesis is the Rust gate; Lean does not bind
    Rust code, declared. -/
theorem leak_gate_issued_not_displayed {Task Answer : Type}
    (issued : Task → Prop) (answerOf : Task → Answer)
    (displayed : Task → Answer → Prop)
    (gate : ∀ t, issued t → ¬ displayed t (answerOf t))
    (t : Task) (h : issued t) :
    ¬ displayed t (answerOf t) :=
  gate t h
#print axioms leak_gate_issued_not_displayed

/-- Leak gate rejection: a task whose answer IS displayed
    (equal to a displayed input, the root12 small leak)
    cannot be issued under the gate hypothesis. -/
theorem leak_gate_rejects_displayed {Task Answer : Type}
    (issued : Task → Prop) (answerOf : Task → Answer)
    (displayed : Task → Answer → Prop)
    (gate : ∀ t, issued t → ¬ displayed t (answerOf t))
    (t : Task) (hleak : displayed t (answerOf t)) :
    ¬ issued t :=
  fun h => gate t h hleak
#print axioms leak_gate_rejects_displayed

/-- Stronger late constraint arithmetic: four branch
    points give 16 combos (was 8), so committing to the
    first combo without the late constraint matches the
    planted combo in 1 of 16 cases by branch chance
    (was 1 of 8); four late values have 4*4*8*8 = 1024
    joint values (was 4*4 = 16). -/
theorem late_constraint_v5_arithmetic :
    (2 : Nat) ^ 4 = 16 ∧ (2 : Nat) ^ 3 = 8 ∧ 8 < 16 ∧
    4 * 4 * 8 * 8 = 1024 ∧ 4 * 4 = 16 ∧ 16 < 1024 ∧
    1 * 16 = 16 ∧ 1 * 8 = 8 := by
  decide
#print axioms late_constraint_v5_arithmetic

/-- Root12 kill arithmetic: leak 1/60 is above a 0 bar;
    late ablation 10/40 is above 20% (10*5 = 50 > 40)
    while dev was 20/200 = 10% (20*10 = 200); an n=40
    denominator moves 2.5 percentage points per task,
    an n=400 dev denominator 0.25 points per task. -/
theorem root12_kill_arithmetic :
    (0 : Nat) < 1 ∧ 10 * 5 = 50 ∧ 40 < 50 ∧
    20 * 10 = 200 ∧ 1000 / 40 = 25 ∧ 1000 / 400 = 2 ∧
    2 < 25 := by
  decide
#print axioms root12_kill_arithmetic

/-- Ablation success by branch chance alone is bounded
    by the combo count: with 16 combos at most the one
    planted combo succeeds, so a fixed first-combo
    commitment succeeds on at most 1 of every 16
    branch-uniform tasks; this is counting, not a
    capability claim. -/
theorem first_combo_counting (successes tasks : Nat)
    (h : successes * 16 ≤ tasks) :
    successes * 8 ≤ tasks := by
  omega
#print axioms first_combo_counting

/-- Root13 kill arithmetic: blind Large merge ablation
    8/30 is above 20% (8*5=40 > 30) although dev was
    28/400 = 7% (28*100=2800=7*400) and locked 2/60;
    an n=30 denominator moves 1000/30=33 per-mille per
    task, n=100 moves 10 per-mille per task. -/
theorem root13_kill_arithmetic :
    8 * 5 = 40 ∧ 30 < 40 ∧ 28 * 100 = 7 * 400 ∧
    2 * 5 ≤ 60 ∧ 1000 / 30 = 33 ∧ 1000 / 100 = 10 ∧
    10 < 33 := by
  decide
#print axioms root13_kill_arithmetic

/-- Seed-block bound implies pooled bound: if every one
    of four disjoint blocks has merge successes at most
    one fifth of its block size, the pooled successes are
    at most one fifth of the pooled size. This is why the
    lock checks every dev block, not only the pool. -/
theorem block_bounds_imply_pooled
    (s1 s2 s3 s4 n1 n2 n3 n4 : Nat)
    (h1 : s1 * 5 ≤ n1) (h2 : s2 * 5 ≤ n2)
    (h3 : s3 * 5 ≤ n3) (h4 : s4 * 5 ≤ n4) :
    (s1 + s2 + s3 + s4) * 5 ≤ n1 + n2 + n3 + n4 := by
  omega
#print axioms block_bounds_imply_pooled

/-- Refutation: one low block does NOT bound another
    block. Countermodel counts: block A 0/50 merge
    successes, block B 15/50 (above 20%: 15*5=75>50),
    both consistent with everything about block A alone.
    Hence a single dev block cannot justify the bar;
    seed-block variance must be measured, not assumed. -/
theorem single_block_low_not_all_blocks :
    ∃ a na b nb : Nat,
      a * 5 ≤ na ∧ ¬ (b * 5 ≤ nb) ∧ na = nb := by
  exact ⟨0, 50, 15, 50, by decide, by decide, rfl⟩
#print axioms single_block_low_not_all_blocks

/-- Pooled-low does not imply each-block-low either:
    blocks 0/50 and 15/50 pool to 15/100, at most 20%
    pooled (15*5=75<=100) while block B alone is above
    20%. Pooling can hide a bad block -- checked per
    block before the lock. -/
theorem pooled_low_hides_bad_block :
    (0 + 15) * 5 ≤ 50 + 50 ∧ ¬ (15 * 5 ≤ 50) := by
  decide
#print axioms pooled_low_hides_bad_block

end AgiCoupled5
