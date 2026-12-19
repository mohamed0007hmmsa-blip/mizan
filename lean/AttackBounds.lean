/-
  AttackBounds.lean — attack-algorithm lower bounds against a
  proven-unique task family (Mizan, 2026-12-19).

  Standalone: no imports, no Mathlib.  One owner: this file only.

  Model.  A task family is a duplicate-free list of task ids
  (equivalently: of their unique correct answers — the
  proven-uniqueness premise of the engine is exactly what lets
  one id stand for one task with one right answer; §6 refutes
  the bounds when distinct tasks share an answer).  The family
  is huge: `2^n ≤ family.length` for the exponent `n` at hand
  (the explosion itself is proven elsewhere; here it is a
  premise, and every bound is conditional on it).

  Attackers formalised, in increasing strength:
    §2  a guessing attacker with a budget of `B` guesses
        (a list; repetitions waste budget).  Counting form of
        the uniform-guess success bound: distinct tasks covered
        `≤ B`, and cross-multiplied
        `covered * 2^n ≤ B * family.length`, i.e. the success
        fraction over a uniform task is at most `B / 2^n`
        without needing rationals.  Tight: `B` guesses really
        can cover `B` distinct tasks.
    §3  an adaptive attacker asking yes/no questions: a binary
        decision tree (each node is one yes/no query, the
        oracle answers truthfully for the unknown task, leaves
        output an answer).  Depth `≤ k` ⇒ at most `2^k` leaves
        ⇒ solving a `2^n` family forces `n ≤ k`.  Tight: a
        full depth-`n` tree solves the `2^n` range family.
    §4  a template/table attacker: a stored table whose every
        entry costs at least `unit > 0`; covering the family
        forces `2^n * unit ≤ budget`.  Also the index-bits
        form: a table of `≤ 2^b` entries covering the family
        forces `n ≤ b`.

  §5 master theorem assembling §2–§4.
  §6 mandatory refutations / honest limits:
    * a full-answer oracle collapses everything: ONE query
      whose answer is a natural number (not yes/no) solves
      every task — the yes/no restriction is load-bearing;
    * an attacker who knows the seed solves its task with one
      guess, and a schema-knower (one fixed solver function)
      solves every task at every `n` — explosion is not
      hardness, and these bounds say nothing against an
      attacker who understands the generating rule;
    * repeated tasks break the occurrence-count form: one
      guess solves arbitrarily many occurrences of one task —
      the bound counts DISTINCT tasks only;
    * position-pinned cells shrink the effective exponent:
      with `p` of `n` cells pinned the family has `2^(n-p)`
      tasks and that many guesses suffice — the bound scales
      with the UNPINNED cells, not the nominal grid size;
    * shared answers break distinctness: if two tasks have
      the same correct answer, one guess solves both.
-/

/-! ## §1 Counting infrastructure (duplicate-free lists) -/

/-- Membership in `erase` for a different element. -/
theorem mem_erase_of_ne_of_mem_nat {x a : Nat} {l : List Nat}
    (hxa : x ≠ a) (hx : x ∈ l) : x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons b l ih =>
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head]
      cases hx with
      | head => exact absurd rfl hxa
      | tail _ hx => exact hx
    · have hbeq : (b == a) = false := by
        simp [BEq.beq, hba]
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false,
        List.mem_cons]
      cases hx with
      | head => exact Or.inl rfl
      | tail _ hx => exact Or.inr (ih hx)

/-- A duplicate-free list contained in another list is no longer.
    This is the single counting fact behind every bound below:
    distinct covered tasks inject into guesses / leaves / table
    entries. -/
theorem nodup_subset_length_le {l g : List Nat} (hl : l.Nodup)
    (hsub : ∀ x ∈ l, x ∈ g) : l.length ≤ g.length := by
  induction l generalizing g with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    have hag : a ∈ g := hsub a List.mem_cons_self
    have hlen : (g.erase a).length = g.length - 1 :=
      List.length_erase_of_mem hag
    have hgpos : 0 < g.length := by
      cases g with
      | nil => cases hag
      | cons _ _ => simp
    have ih' : l.length ≤ (g.erase a).length := by
      apply ih hl
      intro x hx
      apply mem_erase_of_ne_of_mem_nat _ (hsub x (List.mem_cons_of_mem a hx))
      intro hxa
      exact ha (hxa ▸ hx)
    simp only [List.length_cons]
    omega

/-- Filtering preserves duplicate-freeness. -/
theorem nodup_filter_nat (p : Nat → Bool) {l : List Nat}
    (hl : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ite_true]
      rw [List.nodup_cons]
      refine ⟨?_, ih hl⟩
      intro hmem
      exact ha (List.mem_filter.mp hmem).1
    · have hp' : p a = false := by
        cases h : p a with
        | false => rfl
        | true => exact absurd h hp
      simp only [List.filter_cons, hp', Bool.false_eq_true, ite_false]
      exact ih hl

theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- `2^k < 2^n` forces `k < n` (contrapositive of monotonicity). -/
theorem lt_of_pow_two_lt {k n : Nat} (h : 2 ^ k < 2 ^ n) : k < n := by
  by_cases hkn : k < n
  · exact hkn
  · have hle : 2 ^ n ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ## §2 The guessing attacker -/

/-- Distinct family tasks the guess list gets right.  Because the
    family is duplicate-free and each task has exactly one correct
    answer, this is also the number of distinct tasks solved. -/
def covered (family guesses : List Nat) : List Nat :=
  family.filter (fun t => decide (t ∈ guesses))

theorem mem_covered {family guesses : List Nat} {t : Nat} :
    t ∈ covered family guesses ↔ t ∈ family ∧ t ∈ guesses := by
  simp [covered]

theorem covered_nodup {family guesses : List Nat}
    (hf : family.Nodup) : (covered family guesses).Nodup :=
  nodup_filter_nat _ hf

/-- **Guessing bound.**  `B` guesses cover at most `B` distinct
    tasks, however large the family is.  Repeated guesses only
    waste budget: the bound is by the list length, and the covered
    list is duplicate-free. -/
theorem guessing_covers_le_budget {family guesses : List Nat}
    (hf : family.Nodup) :
    (covered family guesses).length ≤ guesses.length :=
  nodup_subset_length_le (covered_nodup hf)
    (fun _ ht => (mem_covered.mp ht).2)

/-- **Uniform-guess success bound, counting form.**  If the family
    has at least `2^n` tasks, then
    `covered * 2^n ≤ budget * family.length`,
    i.e. (dividing) the fraction of the family a `budget`-guess
    attacker can cover — its success probability on a uniform
    task — is at most `budget / 2^n`. -/
theorem guessing_success_fraction {family guesses : List Nat}
    (hf : family.Nodup) {n : Nat} (hbig : 2 ^ n ≤ family.length) :
    (covered family guesses).length * 2 ^ n
      ≤ guesses.length * family.length := by
  calc (covered family guesses).length * 2 ^ n
      ≤ guesses.length * 2 ^ n :=
        Nat.mul_le_mul_right _ (guessing_covers_le_budget hf)
    _ ≤ guesses.length * family.length :=
        Nat.mul_le_mul_left _ hbig

/-- One guess against a `2^n` family: success fraction `≤ 1 / 2^n`
    in counting form. -/
theorem single_guess_fraction {family : List Nat} (hf : family.Nodup)
    {n g : Nat} (hbig : 2 ^ n ≤ family.length) :
    (covered family [g]).length * 2 ^ n ≤ family.length := by
  have h := guessing_success_fraction hf (guesses := [g]) hbig
  simpa using h

/-- A budget below the family size provably misses a task. -/
theorem guessing_budget_misses_task {family guesses : List Nat}
    (hf : family.Nodup) {n : Nat} (hbig : 2 ^ n ≤ family.length)
    (hsmall : guesses.length < 2 ^ n) :
    ∃ t ∈ family, t ∉ guesses := by
  by_cases hex : ∃ t ∈ family, t ∉ guesses
  · exact hex
  · exfalso
    have hcon : ∀ t ∈ family, t ∈ guesses := by
      intro t ht
      by_cases hg : t ∈ guesses
      · exact hg
      · exact absurd ⟨t, ht, hg⟩ hex
    have hle : family.length ≤ guesses.length :=
      nodup_subset_length_le hf hcon
    omega

/-- Zero guesses cover nothing (nonempty family or not). -/
theorem zero_guesses_cover_none (family : List Nat) :
    covered family [] = [] := by
  simp [covered]

/-- Budgets add across rounds: two guess lists cover at most the
    sum of their lengths — splitting the attack gains nothing. -/
theorem guessing_rounds_add {family g₁ g₂ : List Nat}
    (hf : family.Nodup) :
    (covered family (g₁ ++ g₂)).length ≤ g₁.length + g₂.length := by
  have h := guessing_covers_le_budget hf (guesses := g₁ ++ g₂)
  rwa [List.length_append] at h

/-- **Tightness.**  The guessing bound is exact: against the range
    family of `2^n` tasks, `B ≤ 2^n` well-chosen guesses cover
    exactly `B` distinct tasks.  No stronger bound in terms of
    budget alone exists. -/
theorem guessing_bound_tight (n B : Nat) (hB : B ≤ 2 ^ n) :
    (covered (List.range (2 ^ n)) (List.range B)).length = B := by
  apply Nat.le_antisymm
  · have h := guessing_covers_le_budget (List.nodup_range)
      (family := List.range (2 ^ n)) (guesses := List.range B)
    rwa [List.length_range] at h
  · have hle : (List.range B).length
        ≤ (covered (List.range (2 ^ n)) (List.range B)).length := by
      apply nodup_subset_length_le List.nodup_range
      intro t ht
      rw [List.mem_range] at ht
      exact mem_covered.mpr
        ⟨List.mem_range.mpr (by omega), List.mem_range.mpr ht⟩
    rwa [List.length_range] at hle

/-! ## §3 The adaptive yes/no attacker (decision trees) -/

/-- A binary decision tree: each internal node asks one yes/no
    question; leaves output an answer.  Which question a node asks
    is irrelevant to the counting bound — only that its answer is
    one bit.  The oracle below answers the question at the node
    reached by a given answer-path, truthfully for the unknown
    task; adaptivity (the next question may depend on previous
    answers) is exactly the tree shape. -/
inductive DTree where
  | leaf (answer : Nat) : DTree
  | query (no yes : DTree) : DTree

/-- Worst-case number of yes/no queries. -/
def DTree.depth : DTree → Nat
  | .leaf _ => 0
  | .query no yes => max no.depth yes.depth + 1

/-- All answers the tree can output (one per leaf, with repetition). -/
def DTree.leafAnswers : DTree → List Nat
  | .leaf a => [a]
  | .query no yes => no.leafAnswers ++ yes.leafAnswers

/-- Run the tree against a truthful oracle.  `path` records the
    answers so far, so the oracle's reply may depend on the whole
    history — the most general adaptive yes/no attacker. -/
def DTree.runAux : DTree → (List Bool → Bool) → List Bool → Nat
  | .leaf a, _, _ => a
  | .query no yes, oracle, path =>
      if oracle path then yes.runAux oracle (path ++ [true])
      else no.runAux oracle (path ++ [false])

def DTree.run (t : DTree) (oracle : List Bool → Bool) : Nat :=
  t.runAux oracle []

/-- Whatever the oracle says, the output is some leaf's answer. -/
theorem DTree.runAux_mem_leafAnswers (t : DTree)
    (oracle : List Bool → Bool) (path : List Bool) :
    t.runAux oracle path ∈ t.leafAnswers := by
  induction t generalizing path with
  | leaf a => simp [DTree.runAux, DTree.leafAnswers]
  | query no yes ihno ihyes =>
    simp only [DTree.runAux, DTree.leafAnswers]
    by_cases h : oracle path = true
    · simp only [h, ite_true]
      exact List.mem_append_right _ (ihyes _)
    · have h' : oracle path = false := by
        cases hb : oracle path with
        | false => rfl
        | true => exact absurd hb h
      simp only [h', Bool.false_eq_true, ite_false]
      exact List.mem_append_left _ (ihno _)

/-- Congruence: a run only consults the oracle at paths extending
    its starting path, so oracles agreeing there give equal runs. -/
theorem DTree.runAux_congr_extends {t : DTree}
    {o₁ o₂ : List Bool → Bool} {path : List Bool}
    (h : ∀ p suffix, p = path ++ suffix → o₁ p = o₂ p) :
    t.runAux o₁ path = t.runAux o₂ path := by
  induction t generalizing path with
  | leaf a => rfl
  | query no yes ihno ihyes =>
    simp only [DTree.runAux]
    have hpath : o₁ path = o₂ path := h path [] (by simp)
    rw [hpath]
    by_cases hb : o₂ path = true
    · simp only [hb, ite_true]
      apply ihyes
      intro p suffix hp
      apply h p (true :: suffix)
      rw [hp, List.append_assoc]
      rfl
    · have hb' : o₂ path = false := by
        cases hbb : o₂ path with
        | false => rfl
        | true => exact absurd hbb hb
      simp only [hb', Bool.false_eq_true, ite_false]
      apply ihno
      intro p suffix hp
      apply h p (false :: suffix)
      rw [hp, List.append_assoc]
      rfl

/-- Every leaf is reachable: for each leaf answer there is an
    oracle (some task's truthful answers) making the tree output
    it.  So leaf-counting loses nothing. -/
theorem DTree.exists_oracle_runAux_eq {t : DTree} {a : Nat}
    (ha : a ∈ t.leafAnswers) (path : List Bool) :
    ∃ oracle : List Bool → Bool, t.runAux oracle path = a := by
  induction t generalizing path with
  | leaf b =>
    simp only [DTree.leafAnswers, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    exact ⟨fun _ => false, by simp [DTree.runAux, ha]⟩
  | query no yes ihno ihyes =>
    simp only [DTree.leafAnswers, List.mem_append] at ha
    cases ha with
    | inl ha =>
      obtain ⟨oracle, horacle⟩ := ihno ha (path ++ [false])
      refine ⟨fun p => if p = path then false else oracle p, ?_⟩
      simp only [DTree.runAux, ite_true, Bool.false_eq_true, ite_false]
      rw [← horacle]
      apply DTree.runAux_congr_extends
      intro p suffix hp
      have hne : p ≠ path := by
        intro hcon
        have hlen := congrArg List.length hp
        rw [hcon] at hlen
        simp at hlen
      simp [hne]
    | inr ha =>
      obtain ⟨oracle, horacle⟩ := ihyes ha (path ++ [true])
      refine ⟨fun p => if p = path then true else oracle p, ?_⟩
      simp only [DTree.runAux, ite_true]
      rw [← horacle]
      apply DTree.runAux_congr_extends
      intro p suffix hp
      have hne : p ≠ path := by
        intro hcon
        have hlen := congrArg List.length hp
        rw [hcon] at hlen
        simp at hlen
      simp [hne]

/-- **Decision-tree leaf bound.**  A tree of depth `≤ k` has at
    most `2^k` leaves: each yes/no query at most doubles the
    number of distinguishable answer-paths. -/
theorem DTree.leafAnswers_length_le (t : DTree) :
    t.leafAnswers.length ≤ 2 ^ t.depth := by
  induction t with
  | leaf a => simp [DTree.leafAnswers, DTree.depth]
  | query no yes ihno ihyes =>
    simp only [DTree.leafAnswers, List.length_append, DTree.depth]
    have hno : 2 ^ no.depth ≤ 2 ^ max no.depth yes.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hyes : 2 ^ yes.depth ≤ 2 ^ max no.depth yes.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [Nat.pow_succ]
    omega

/-- A tree *solves* a family if every task has a truthful oracle
    making the tree output that task's (unique) answer. -/
def DTree.Solves (t : DTree) (family : List Nat) : Prop :=
  ∀ task ∈ family, ∃ oracle : List Bool → Bool, t.run oracle = task

/-- **Adaptive bound.**  Solving a duplicate-free family with a
    depth-`≤ k` yes/no tree forces `family.length ≤ 2^k`:
    distinct tasks must reach distinct leaves, because a leaf
    outputs one answer and answers are unique per task. -/
theorem adaptive_solving_bounds_family {t : DTree} {family : List Nat}
    (hf : family.Nodup) (hsolves : t.Solves family) {k : Nat}
    (hdepth : t.depth ≤ k) : family.length ≤ 2 ^ k := by
  have hsub : family.length ≤ t.leafAnswers.length := by
    apply nodup_subset_length_le hf
    intro task htask
    obtain ⟨oracle, horacle⟩ := hsolves task htask
    rw [← horacle]
    exact DTree.runAux_mem_leafAnswers t oracle []
  calc family.length ≤ t.leafAnswers.length := hsub
    _ ≤ 2 ^ t.depth := DTree.leafAnswers_length_le t
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hdepth

/-- **Query lower bound.**  Against a family of at least `2^n`
    tasks, any adaptive yes/no attacker that always succeeds asks
    at least `n` queries in the worst case — adaptivity does not
    beat the exponent. -/
theorem adaptive_queries_at_least_exponent {t : DTree}
    {family : List Nat} (hf : family.Nodup) (hsolves : t.Solves family)
    {n : Nat} (hbig : 2 ^ n ≤ family.length) : n ≤ t.depth := by
  by_cases hcon : n ≤ t.depth
  · exact hcon
  · exfalso
    have hle := adaptive_solving_bounds_family hf hsolves (Nat.le_refl t.depth)
    have hlt : 2 ^ t.depth < 2 ^ n :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega

/-- No depth-`k` yes/no tree solves a `2^n` family when `k < n`. -/
theorem no_shallow_tree_solves {t : DTree} {family : List Nat}
    (hf : family.Nodup) {n k : Nat} (hbig : 2 ^ n ≤ family.length)
    (hdepth : t.depth ≤ k) (hk : k < n) : ¬ t.Solves family := by
  intro hsolves
  have hle := adaptive_solving_bounds_family hf hsolves hdepth
  have hlt : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by omega) hk
  omega

/-- The full binary tree of depth `n` whose leaves are
    `lo, lo+1, …, lo + 2^n - 1`. -/
def fullTree : Nat → Nat → DTree
  | lo, 0 => .leaf lo
  | lo, n + 1 => .query (fullTree lo n) (fullTree (lo + 2 ^ n) n)

theorem fullTree_depth (lo n : Nat) : (fullTree lo n).depth = n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [fullTree, DTree.depth, ih]
    omega

theorem fullTree_leafAnswers_length (lo n : Nat) :
    (fullTree lo n).leafAnswers.length = 2 ^ n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [fullTree, DTree.leafAnswers, List.length_append, ih]
    rw [Nat.pow_succ]
    omega

theorem mem_fullTree_leafAnswers {lo n t : Nat} :
    t ∈ (fullTree lo n).leafAnswers ↔ lo ≤ t ∧ t < lo + 2 ^ n := by
  induction n generalizing lo with
  | zero =>
    simp only [fullTree, DTree.leafAnswers, List.mem_cons,
      List.not_mem_nil, or_false]
    omega
  | succ n ih =>
    have hpos := pow_two_pos n
    simp only [fullTree, DTree.leafAnswers, List.mem_append, ih,
      Nat.pow_succ]
    omega

/-- **Tightness.**  Depth `n` really suffices for `2^n` tasks:
    the full tree solves the whole range family.  The query lower
    bound is exact, not an artefact of the counting. -/
theorem adaptive_bound_tight (n : Nat) :
    (fullTree 0 n).Solves (List.range (2 ^ n))
      ∧ (fullTree 0 n).depth = n := by
  refine ⟨?_, fullTree_depth 0 n⟩
  intro task htask
  rw [List.mem_range] at htask
  have hmem : task ∈ (fullTree 0 n).leafAnswers :=
    mem_fullTree_leafAnswers.mpr ⟨Nat.zero_le _, by simpa using htask⟩
  obtain ⟨oracle, horacle⟩ :=
    DTree.exists_oracle_runAux_eq hmem []
  exact ⟨oracle, horacle⟩

/-! ## §4 The template/table attacker -/

/-- **Storage bound.**  A table covering the whole family, each
    entry costing at least `unit`, with total cost within
    `budget`, forces `2^n * unit ≤ budget`.  Memorising the
    family costs at least one entry per distinct task. -/
theorem table_storage_bound {family table : List Nat}
    (hf : family.Nodup) {n unit budget : Nat}
    (hbig : 2 ^ n ≤ family.length)
    (hcovers : ∀ t ∈ family, t ∈ table)
    (hcost : table.length * unit ≤ budget) :
    2 ^ n * unit ≤ budget := by
  have hle : family.length ≤ table.length :=
    nodup_subset_length_le hf hcovers
  calc 2 ^ n * unit ≤ family.length * unit :=
        Nat.mul_le_mul_right unit hbig
    _ ≤ table.length * unit := Nat.mul_le_mul_right unit hle
    _ ≤ budget := hcost

/-- Contrapositive: a storage budget below `2^n * unit` (with
    `unit > 0`) provably misses a task.  The positivity matters:
    at `unit = 0` the bound is vacuous (see refutations in
    MosaicExplosion for the zero-cost collapse). -/
theorem table_budget_misses_task {family table : List Nat}
    (hf : family.Nodup) {n unit budget : Nat} (_hunit : 0 < unit)
    (hbig : 2 ^ n ≤ family.length)
    (hcost : table.length * unit ≤ budget)
    (hsmall : budget < 2 ^ n * unit) :
    ∃ t ∈ family, t ∉ table := by
  by_cases hex : ∃ t ∈ family, t ∉ table
  · exact hex
  · exfalso
    have hcon : ∀ t ∈ family, t ∈ table := by
      intro t ht
      by_cases hg : t ∈ table
      · exact hg
      · exact absurd ⟨t, ht, hg⟩ hex
    have := table_storage_bound hf hbig hcon hcost
    omega

/-- **Index-bits form.**  A table with at most `2^b` entries that
    covers a `2^n` family forces `n ≤ b`: `b` bits of index
    cannot address more distinct tasks than `2^b`. -/
theorem table_index_bits_bound {family table : List Nat}
    (hf : family.Nodup) {n b : Nat}
    (hbig : 2 ^ n ≤ family.length)
    (hcovers : ∀ t ∈ family, t ∈ table)
    (hsize : table.length ≤ 2 ^ b) : n ≤ b := by
  have hle : family.length ≤ table.length :=
    nodup_subset_length_le hf hcovers
  by_cases hcon : n ≤ b
  · exact hcon
  · exfalso
    have hlt : 2 ^ b < 2 ^ n :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega

/-! ## §5 Master theorem -/

/-- **Attack-bounds master.**  Against a duplicate-free family of
    at least `2^n` proven-unique tasks, simultaneously:
    (1) `B` guesses cover at most `B` distinct tasks, with
        success fraction `≤ B / 2^n` in counting form, and
        `B < 2^n` misses a task;
    (2) an adaptive yes/no attacker solving the family asks
        `≥ n` queries in the worst case;
    (3) a covering table at unit cost per entry needs budget
        `≥ 2^n * unit`.
    All three are tight (§2/§3 tightness theorems) and all three
    collapse under the refuted premises of §6. -/
theorem attack_bounds_master {family guesses table : List Nat}
    {tree : DTree} (hf : family.Nodup) {n unit budget : Nat}
    (hbig : 2 ^ n ≤ family.length) :
    (covered family guesses).length ≤ guesses.length
    ∧ (covered family guesses).length * 2 ^ n
        ≤ guesses.length * family.length
    ∧ (guesses.length < 2 ^ n → ∃ t ∈ family, t ∉ guesses)
    ∧ (tree.Solves family → n ≤ tree.depth)
    ∧ ((∀ t ∈ family, t ∈ table) →
        table.length * unit ≤ budget → 2 ^ n * unit ≤ budget) := by
  refine ⟨guessing_covers_le_budget hf,
    guessing_success_fraction hf hbig,
    fun h => guessing_budget_misses_task hf hbig h,
    fun h => adaptive_queries_at_least_exponent hf h hbig,
    fun hcovers hcost => table_storage_bound hf hbig hcovers hcost⟩

/-! ## §6 Refutations and honest limits -/

/-- A tree whose single query returns a natural number (a
    full-answer oracle), not one bit.  Depth is a predicate
    because the branching is infinite. -/
inductive ATree where
  | leaf (answer : Nat) : ATree
  | ask (branch : Nat → ATree) : ATree

inductive ATree.DepthLE : ATree → Nat → Prop where
  | leaf (a : Nat) (k : Nat) : DepthLE (.leaf a) k
  | ask {branch : Nat → ATree} {k : Nat} :
      (∀ m, DepthLE (branch m) k) → DepthLE (.ask branch) (k + 1)

def ATree.run : ATree → Nat → Nat
  | .leaf a, _ => a
  | .ask branch, oracleAnswer => (branch oracleAnswer).run oracleAnswer

/-- **Refutation: full-answer oracle.**  ONE query whose answer is
    the whole solution collapses the adaptive bound completely:
    a depth-1 natural-answer tree solves every task at every
    exponent `n`.  The yes/no (one-bit) restriction in §3 is
    load-bearing; these bounds measure information per query,
    not cleverness. -/
theorem full_answer_oracle_collapses_bound (n : Nat) :
    ∃ tree : ATree, tree.DepthLE 1
      ∧ ∀ t ∈ List.range (2 ^ n), tree.run t = t := by
  refine ⟨.ask (fun m => .leaf m), ?_, ?_⟩
  · exact ATree.DepthLE.ask (fun m => ATree.DepthLE.leaf m 0)
  · intro t _
    rfl

/-- **Refutation: seed knowledge.**  An attacker who knows the
    seed (hence the task) solves it with a single guess, however
    huge the family.  The guessing bound is about an attacker
    who does not know which task was drawn; seed secrecy /
    freshness is a premise, not a conclusion. -/
theorem seed_knower_one_guess (family : List Nat) {seed : Nat}
    (hseed : seed ∈ family) :
    seed ∈ covered family [seed] :=
  mem_covered.mpr ⟨hseed, by simp⟩

/-- **Refutation: schema knowledge / explosion ≠ hardness.**  One
    fixed solver function solves every task at every exponent:
    knowing the generating rule is not bounded by family size at
    all.  These attack bounds therefore do NOT show the tasks are
    hard for an attacker who understands the schema — they bound
    guessing, yes/no querying, and memorisation only. -/
theorem schema_knower_solves_all :
    ∃ solver : Nat → Nat, ∀ n t, t < 2 ^ n → solver t = t :=
  ⟨fun t => t, fun _ _ _ => rfl⟩

/-- **Refutation: repeated tasks.**  Counting occurrences instead
    of distinct tasks breaks the guessing bound outright: one
    guess solves arbitrarily many occurrences of the same task.
    Fresh, distinct tasks are a load-bearing premise. -/
theorem repeated_tasks_break_occurrence_bound (m : Nat) :
    ((List.replicate m 0).filter
      (fun t => decide (t ∈ [0]))).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.filter_cons]
    simp

/-- The distinct-task count in the repeated case is still `1`:
    the bound survives exactly in its distinct form. -/
theorem repeated_tasks_distinct_still_bounded (m : Nat) (_hm : 0 < m) :
    (covered [0] [0]).length = 1 ∧ (List.replicate m 0).length = m := by
  constructor
  · decide
  · exact List.length_replicate

/-- A family with `p` of `n` cells pinned: only the `n - p`
    unpinned cells vary, giving `2^(n-p)` distinct tasks (the
    offset stands for the pinned part). -/
def pinnedFamily (p n : Nat) : List Nat :=
  (List.range (2 ^ (n - p))).map (fun free => free + 2 ^ (n - p))

theorem pinnedFamily_length (p n : Nat) :
    (pinnedFamily p n).length = 2 ^ (n - p) := by
  simp [pinnedFamily]

theorem nodup_map_add (c : Nat) {l : List Nat} (hl : l.Nodup) :
    (l.map (fun free => free + c)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    simp only [List.map_cons]
    rw [List.nodup_cons]
    refine ⟨?_, ih hl⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have hab : a = b := by omega
    exact ha (hab ▸ hb)

theorem pinnedFamily_nodup (p n : Nat) : (pinnedFamily p n).Nodup :=
  nodup_map_add _ List.nodup_range

/-- The pinned family still obeys the lower bound at its true
    exponent `n - p`: fewer than `2^(n-p)` guesses miss a task. -/
theorem pinned_family_lower_bound_at_true_exponent {p n : Nat}
    {guesses : List Nat} (hsmall : guesses.length < 2 ^ (n - p)) :
    ∃ t ∈ pinnedFamily p n, t ∉ guesses :=
  guessing_budget_misses_task (pinnedFamily_nodup p n)
    (Nat.le_of_eq (pinnedFamily_length p n).symm) hsmall

theorem covered_self (l : List Nat) : covered l l = l := by
  unfold covered
  rw [List.filter_eq_self]
  intro x hx
  simp [hx]

/-- **Refutation / honest limit: pinned cells.**  With `p > 0`
    cells pinned, `2^(n-p)` guesses — strictly fewer than `2^n` —
    already cover the whole family.  The effective exponent is
    the number of UNPINNED cells; quoting the nominal grid size
    `n` would overstate the bound.  (The matching lower bound at
    exponent `n - p` is `guessing_budget_misses_task` applied to
    this family once its duplicate-freeness is noted.) -/
theorem pinned_cells_shrink_exponent {p n : Nat}
    (hp : 0 < p) (hpn : p ≤ n) :
    (covered (pinnedFamily p n) (pinnedFamily p n)).length
        = 2 ^ (n - p)
    ∧ 2 ^ (n - p) < 2 ^ n := by
  constructor
  · rw [covered_self, pinnedFamily_length]
  · exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- **Refutation: shared answers.**  If two distinct tasks share
    one correct answer, a single guess solves both — the
    distinct-answers (proven-uniqueness) premise is load-bearing
    for every bound in this file. -/
theorem shared_answer_one_guess_solves_both :
    ∃ answer : Nat → Nat, answer 0 = answer 1
      ∧ (covered [answer 0, answer 1] [0]).length = 2 := by
  exact ⟨fun _ => 0, rfl, by decide⟩

/-- **Refutation: non-uniform attacker.**  An attacker allowed a
    different guess list per task (advice depending on the task)
    trivially solves everything with budget 1 per task.  The
    bounds require ONE strategy fixed before the task is drawn. -/
theorem nonuniform_attacker_trivial (family : List Nat) :
    ∀ t ∈ family, t ∈ covered family [t] :=
  fun t ht => mem_covered.mpr ⟨ht, by simp⟩

#print axioms guessing_covers_le_budget
#print axioms guessing_success_fraction
#print axioms guessing_bound_tight
#print axioms adaptive_queries_at_least_exponent
#print axioms adaptive_bound_tight
#print axioms table_storage_bound
#print axioms attack_bounds_master
#print axioms full_answer_oracle_collapses_bound
#print axioms schema_knower_solves_all
#print axioms repeated_tasks_break_occurrence_bound
#print axioms pinned_cells_shrink_exponent
