/-
  UniqueAdmission.lean — the unique-ideal admission gate
  (Mizan, 2026-12-19).

  Mohamed's rule: every measurement task admitted to the headline
  measurement must carry a unique-ideal certificate, no
  exceptions.  This file formalises that gate and proves exactly
  what it buys, under exactly which premises, and what it does
  not buy.

  Model (§1).  A `Gate` has certificates, prompts, and answers;
  each certificate names a prompt (`promptOf`) and an ideal
  answer (`idealOf`); `satisfies prompt answer` is the task's
  rule relation; `verify cert prompt answer` is the executable
  certificate check; `claimedUnique cert` is a mere boolean flag
  a task may carry.  Admission is defined as BOTH halves and
  nothing else:

      Admitted G c p ideal  :=  verify c p ideal = true
                                ∧ satisfies p ideal

  The flag is deliberately NOT consulted by admission
  (`admitted_iff`): a flag is a claim, not a certificate.

  The premises, each explicit and each shown load-bearing in §5:
    * cert soundness — a verified certificate really ties the
      prompt and the ideal to that certificate
      (`p = promptOf c`, `ideal = idealOf c`);
    * injectivity — the prompt determines the certificate
      (`Inj promptOf`), so one prompt cannot hide two ideals;
    * coverage at the prompt — every answer satisfying the rules
      is certified by some certificate, so no satisfying answer
      escapes the certificate system;
    * the admitted ideal itself satisfies the rules (second half
      of admission), which is what gives existence, not just
      uniqueness.

  What is proven (§2–§4): under those premises an admitted task
  has EXACTLY ONE rule-passing answer (satisfies + clean form):
  the ideal passes, every passing answer equals the ideal with
  clean form, the numeric verdict against the ideal is 1 iff the
  answer passes the rules, two admitted certificates for one
  prompt are the same certificate with the same ideal, a task
  with a second satisfying answer cannot be admitted at all, and
  a whole battery of admitted tasks has exactly one passing
  answer per task — no exceptions (`battery_no_exceptions`).
  A concrete identity gate (§4) shows the premises are jointly
  satisfiable, so the gate is not vacuous.

  Mandatory refutations (§5) — each premise is load-bearing:
    * the `claimedUnique` flag alone proves nothing: flag true,
      ideal satisfying, yet a second answer satisfies;
    * a verified certificate + satisfying ideal + soundness +
      coverage WITHOUT injectivity still admits two passing
      answers (two certificates collapse onto one prompt);
    * certificate + soundness + injectivity WITHOUT coverage
      admits a task with a second, uncertified satisfying answer;
    * certificate + injectivity + coverage WITHOUT cert
      soundness admits a non-unique task (verify says true to
      everything, so it ties nothing to anything);
    * verify + soundness + injectivity + coverage WITHOUT the
      ideal satisfying gives zero passing answers, not one —
      existence needs that half of admission;
    * a non-unique task admitted anyway breaks determinism: two
      distinct rule-passing answers exist, no single ideal
      captures rule-pass, and for every choice of ideal some
      rule-satisfying answer scores verdict 0 against it.

  Scope, stated once: these are theorems about the explicit
  model above.  They do not prove that any real engine's checker
  is sound, that its prompt encoding is injective, or that its
  certificate system covers every satisfying answer; those are
  the named premises, to be discharged by construction, proof,
  or tested correspondence elsewhere.  Nothing here is about
  general intelligence.  No empirical axioms are declared, and
  every theorem carries an axioms-print line.
-/

namespace UniqueAdmission

/-! ## §1 The model: gate, admission, premises, verdict -/

/-- Injectivity, spelled out: equal outputs force equal inputs.
A premise to be supplied, never manufactured by the gate. -/
def Inj {α β : Type} (f : α → β) : Prop :=
  ∀ a b, f a = f b → a = b

/-- An admission-gate system: certificates name a prompt and an
ideal; `satisfies` is the task's rule relation; `verify` is the
executable certificate check; `claimedUnique` is a flag a task
may carry — a claim, consulted by nothing below. -/
structure Gate (Cert Prompt Answer : Type) where
  promptOf : Cert → Prompt
  idealOf : Cert → Answer
  satisfies : Prompt → Answer → Prop
  verify : Cert → Prompt → Answer → Bool
  claimedUnique : Cert → Bool

/-- Admission to the headline measurement: the certificate
verifies AND the ideal satisfies the rules.  Both halves, no
exceptions, and the uniqueness flag plays no part. -/
def Admitted {C P A : Type} (G : Gate C P A)
    (c : C) (p : P) (ideal : A) : Prop :=
  G.verify c p ideal = true ∧ G.satisfies p ideal

/-- Cert soundness premise: a verified certificate ties the
prompt and the ideal to that very certificate. -/
def CertSound {C P A : Type} (G : Gate C P A) : Prop :=
  ∀ c p a, G.verify c p a = true →
    p = G.promptOf c ∧ a = G.idealOf c

/-- Coverage premise at one prompt: every answer satisfying the
rules is certified by some certificate.  No satisfying answer
escapes the certificate system. -/
def CoverageAt {C P A : Type} (G : Gate C P A) (p : P) : Prop :=
  ∀ a, G.satisfies p a → ∃ c, G.verify c p a = true

/-- Rule-pass: satisfies the rules with a clean form.  This is
the property whose uniqueness the gate must deliver. -/
def Pass {C P A : Type} (G : Gate C P A)
    (p : P) (a : A) (formIssues : Nat) : Prop :=
  G.satisfies p a ∧ formIssues = 0

/-- Exactly one element satisfies a predicate (spelled out;
no library notation). -/
def ExactlyOne {A : Type} (P : A → Prop) : Prop :=
  ∃ a, P a ∧ ∀ b, P b → b = a

/-- The numeric verdict scored against a chosen ideal: 1 iff the
answer is the ideal with a clean form.  §3 proves this coincides
with rule-pass exactly under the gate premises. -/
def verdictAgainst {A : Type} [DecidableEq A]
    (ideal a : A) (formIssues : Nat) : Nat :=
  if a = ideal ∧ formIssues = 0 then 1 else 0

/-- Admission is exactly its two halves; in particular the
`claimedUnique` flag is not consulted. -/
theorem admitted_iff {C P A : Type} (G : Gate C P A)
    (c : C) (p : P) (ideal : A) :
    Admitted G c p ideal ↔
      G.verify c p ideal = true ∧ G.satisfies p ideal :=
  Iff.rfl
#print axioms admitted_iff

/-- Admission, certificate half. -/
theorem admitted_verify {C P A : Type} (G : Gate C P A)
    (c : C) (p : P) (ideal : A) (h : Admitted G c p ideal) :
    G.verify c p ideal = true :=
  h.1
#print axioms admitted_verify

/-- Admission, ideal-satisfies half. -/
theorem admitted_satisfies {C P A : Type} (G : Gate C P A)
    (c : C) (p : P) (ideal : A) (h : Admitted G c p ideal) :
    G.satisfies p ideal :=
  h.2
#print axioms admitted_satisfies

/-- No verified certificate, no admission — whatever the flag
says and whatever the ideal does. -/
theorem not_admitted_of_verify_not_true {C P A : Type}
    (G : Gate C P A) (c : C) (p : P) (ideal : A)
    (h : G.verify c p ideal ≠ true) :
    ¬ Admitted G c p ideal :=
  fun hadm => h hadm.1
#print axioms not_admitted_of_verify_not_true

/-- Ideal does not satisfy the rules, no admission — whatever
the certificate check says. -/
theorem not_admitted_of_not_satisfies {C P A : Type}
    (G : Gate C P A) (c : C) (p : P) (ideal : A)
    (h : ¬ G.satisfies p ideal) :
    ¬ Admitted G c p ideal :=
  fun hadm => h hadm.2
#print axioms not_admitted_of_not_satisfies

/-! ## §2 The gate theorem: exactly one verdict-1 answer -/

/-- Under cert soundness, admission ties the prompt and the
ideal to the admitted certificate. -/
theorem admitted_ties_to_cert {C P A : Type} (G : Gate C P A)
    (hsound : CertSound G) (c : C) (p : P) (ideal : A)
    (h : Admitted G c p ideal) :
    p = G.promptOf c ∧ ideal = G.idealOf c :=
  hsound c p ideal h.1
#print axioms admitted_ties_to_cert

/-- Two admitted certificates for one prompt are the same
certificate with the same ideal, under soundness + injectivity.
One prompt cannot hide two ideals behind two certificates. -/
theorem admitted_unique_cert_and_ideal {C P A : Type}
    (G : Gate C P A) (hsound : CertSound G)
    (hinj : Inj G.promptOf)
    (c₁ c₂ : C) (p : P) (ideal₁ ideal₂ : A)
    (h₁ : Admitted G c₁ p ideal₁)
    (h₂ : Admitted G c₂ p ideal₂) :
    c₁ = c₂ ∧ ideal₁ = ideal₂ := by
  obtain ⟨hp₁, hi₁⟩ := admitted_ties_to_cert G hsound c₁ p ideal₁ h₁
  obtain ⟨hp₂, hi₂⟩ := admitted_ties_to_cert G hsound c₂ p ideal₂ h₂
  have hc : c₁ = c₂ := hinj c₁ c₂ (by rw [← hp₁, ← hp₂])
  exact ⟨hc, by rw [hi₁, hi₂, hc]⟩
#print axioms admitted_unique_cert_and_ideal

/-- THE core uniqueness step: under soundness + injectivity +
coverage, every answer satisfying the rules of an admitted task
IS the admitted ideal.  Coverage certifies the answer, soundness
ties its certificate to the prompt, injectivity identifies that
certificate with the admitted one, soundness again identifies
the answer with the ideal. -/
theorem satisfying_eq_admitted_ideal {C P A : Type}
    (G : Gate C P A) (hsound : CertSound G)
    (hinj : Inj G.promptOf)
    (c : C) (p : P) (ideal : A)
    (hadm : Admitted G c p ideal)
    (hcover : CoverageAt G p)
    (a : A) (ha : G.satisfies p a) :
    a = ideal := by
  obtain ⟨c', hc'⟩ := hcover a ha
  obtain ⟨hp', ha'⟩ := hsound c' p a hc'
  obtain ⟨hp, hi⟩ := admitted_ties_to_cert G hsound c p ideal hadm
  have hc : c' = c := hinj c' c (by rw [← hp', ← hp])
  rw [ha', hi, hc]
#print axioms satisfying_eq_admitted_ideal

/-- Every rule-passing answer to an admitted task is the ideal
with a clean form. -/
theorem pass_eq_admitted_ideal {C P A : Type}
    (G : Gate C P A) (hsound : CertSound G)
    (hinj : Inj G.promptOf)
    (c : C) (p : P) (ideal : A)
    (hadm : Admitted G c p ideal)
    (hcover : CoverageAt G p)
    (a : A) (formIssues : Nat) (ha : Pass G p a formIssues) :
    a = ideal ∧ formIssues = 0 :=
  ⟨satisfying_eq_admitted_ideal G hsound hinj c p ideal hadm
     hcover a ha.1, ha.2⟩
#print axioms pass_eq_admitted_ideal

/-- The admitted ideal itself passes: existence, from the
ideal-satisfies half of admission. -/
theorem admitted_ideal_pass {C P A : Type} (G : Gate C P A)
    (c : C) (p : P) (ideal : A) (h : Admitted G c p ideal) :
    Pass G p ideal 0 :=
  ⟨h.2, rfl⟩
#print axioms admitted_ideal_pass

/-- EXACTLY ONE verdict-1 answer: under cert soundness +
injectivity + coverage, an admitted task has exactly one
rule-passing answer, and it is the ideal. -/
theorem exactly_one_pass_answer {C P A : Type}
    (G : Gate C P A) (hsound : CertSound G)
    (hinj : Inj G.promptOf)
    (c : C) (p : P) (ideal : A)
    (hadm : Admitted G c p ideal)
    (hcover : CoverageAt G p) :
    ExactlyOne (fun a => Pass G p a 0) :=
  ⟨ideal, admitted_ideal_pass G c p ideal hadm,
   fun a ha => satisfying_eq_admitted_ideal G hsound hinj c p
     ideal hadm hcover a ha.1⟩
#print axioms exactly_one_pass_answer

/-- Exactly one passing (answer, form) pair: the unique passing
answer comes with a clean form and no other pair passes. -/
theorem exactly_one_pass_pair {C P A : Type}
    (G : Gate C P A) (hsound : CertSound G)
    (hinj : Inj G.promptOf)
    (c : C) (p : P) (ideal : A)
    (hadm : Admitted G c p ideal)
    (hcover : CoverageAt G p) :
    ∃ a₀, Pass G p a₀ 0 ∧
      ∀ a formIssues, Pass G p a formIssues →
        a = a₀ ∧ formIssues = 0 :=
  ⟨ideal, admitted_ideal_pass G c p ideal hadm,
   fun a formIssues ha => pass_eq_admitted_ideal G hsound hinj
     c p ideal hadm hcover a formIssues ha⟩
#print axioms exactly_one_pass_pair

/-- A task with a second satisfying answer cannot be admitted
at all under the gate premises: the gate excludes non-unique
tasks rather than scoring them ambiguously. -/
theorem gate_excludes_second_satisfying {C P A : Type}
    (G : Gate C P A) (hsound : CertSound G)
    (hinj : Inj G.promptOf)
    (c : C) (p : P) (ideal : A)
    (hcover : CoverageAt G p)
    (hsecond : ∃ a, G.satisfies p a ∧ a ≠ ideal) :
    ¬ Admitted G c p ideal := by
  intro hadm
  obtain ⟨a, ha, hne⟩ := hsecond
  exact hne (satisfying_eq_admitted_ideal G hsound hinj c p
    ideal hadm hcover a ha)
#print axioms gate_excludes_second_satisfying

/-- NO EXCEPTIONS, battery form: if every task in a battery is
admitted (and covered at its prompt) under one sound, injective
gate, then every task in the battery has exactly one
rule-passing answer.  There is no admitted task left over. -/
theorem battery_no_exceptions {C P A : Type}
    (G : Gate C P A) (hsound : CertSound G)
    (hinj : Inj G.promptOf)
    (tasks : List (C × P × A))
    (hall : ∀ t ∈ tasks,
      Admitted G t.1 t.2.1 t.2.2 ∧ CoverageAt G t.2.1) :
    ∀ t ∈ tasks, ExactlyOne (fun a => Pass G t.2.1 a 0) := by
  intro t ht
  obtain ⟨hadm, hcover⟩ := hall t ht
  exact exactly_one_pass_answer G hsound hinj t.1 t.2.1 t.2.2
    hadm hcover
#print axioms battery_no_exceptions

/-! ## §3 The numeric verdict coincides with rule-pass -/

/-- The verdict against an ideal is 1 iff the answer is that
ideal with a clean form — by definition, for any ideal.  The
gate is what makes this ideal the unique rule-passing answer. -/
theorem verdictAgainst_eq_one_iff {A : Type} [DecidableEq A]
    (ideal a : A) (formIssues : Nat) :
    verdictAgainst ideal a formIssues = 1 ↔
      a = ideal ∧ formIssues = 0 := by
  by_cases h : a = ideal ∧ formIssues = 0 <;>
    simp [verdictAgainst, h]
#print axioms verdictAgainst_eq_one_iff

/-- Under the gate premises, verdict 1 against the admitted
ideal is EXACTLY rule-pass: no rule-satisfying answer scores 0
and no non-satisfying answer scores 1. -/
theorem verdict_eq_one_iff_pass {C P A : Type} [DecidableEq A]
    (G : Gate C P A) (hsound : CertSound G)
    (hinj : Inj G.promptOf)
    (c : C) (p : P) (ideal : A)
    (hadm : Admitted G c p ideal)
    (hcover : CoverageAt G p)
    (a : A) (formIssues : Nat) :
    verdictAgainst ideal a formIssues = 1 ↔
      Pass G p a formIssues := by
  rw [verdictAgainst_eq_one_iff]
  constructor
  · rintro ⟨rfl, hf⟩
    exact ⟨hadm.2, hf⟩
  · intro ha
    exact pass_eq_admitted_ideal G hsound hinj c p ideal hadm
      hcover a formIssues ha
#print axioms verdict_eq_one_iff_pass

/-- The admitted ideal scores verdict 1 with a clean form. -/
theorem admitted_ideal_verdict_one {C P A : Type} [DecidableEq A]
    (G : Gate C P A) (c : C) (p : P) (ideal : A)
    (_hadm : Admitted G c p ideal) :
    verdictAgainst ideal ideal 0 = 1 :=
  (verdictAgainst_eq_one_iff ideal ideal 0).mpr ⟨rfl, rfl⟩
#print axioms admitted_ideal_verdict_one

/-- Any answer different from the ideal scores verdict 0, clean
form or not. -/
theorem nonideal_verdict_zero {A : Type} [DecidableEq A]
    {ideal a : A} (hne : a ≠ ideal) (formIssues : Nat) :
    verdictAgainst ideal a formIssues = 0 := by
  simp [verdictAgainst, hne]
#print axioms nonideal_verdict_zero

/-- Any form issue scores verdict 0, even for the ideal itself:
content and form are both required for the full grade. -/
theorem form_issue_verdict_zero {A : Type} [DecidableEq A]
    (ideal a : A) {formIssues : Nat} (hf : formIssues ≠ 0) :
    verdictAgainst ideal a formIssues = 0 := by
  simp [verdictAgainst, hf]
#print axioms form_issue_verdict_zero

/-! ## §4 A concrete gate: the premises are jointly satisfiable -/

/-- Concrete gate: certificate = prompt = ideal = a natural;
the rules demand the answer equal the prompt; the checker
accepts exactly the matching triple. -/
def identityGate : Gate Nat Nat Nat where
  promptOf := id
  idealOf := id
  satisfies := fun p a => a = p
  verify := fun c p a => decide (c = p ∧ a = c)
  claimedUnique := fun _ => true

/-- The concrete checker's soundness, proven, not assumed. -/
theorem identityGate_sound : CertSound identityGate := by
  intro c p a h
  simp only [identityGate] at h
  rw [decide_eq_true_eq] at h
  exact ⟨h.1.symm, h.2⟩
#print axioms identityGate_sound

/-- The concrete prompt encoding is injective, proven. -/
theorem identityGate_inj : Inj identityGate.promptOf :=
  fun _ _ h => h
#print axioms identityGate_inj

/-- The concrete gate covers every satisfying answer: the
answer itself is its certificate. -/
theorem identityGate_coverage (p : Nat) :
    CoverageAt identityGate p := by
  intro a ha
  refine ⟨a, ?_⟩
  show decide (a = p ∧ a = a) = true
  rw [decide_eq_true_eq]
  exact ⟨ha, rfl⟩
#print axioms identityGate_coverage

/-- A concrete admitted task. -/
theorem identityGate_admitted_example :
    Admitted identityGate 3 3 3 :=
  ⟨by decide, rfl⟩
#print axioms identityGate_admitted_example

/-- The concrete admitted task has exactly one passing answer,
by the gate theorem with all premises discharged above. -/
theorem identityGate_exactly_one :
    ExactlyOne (fun a => Pass identityGate 3 a 0) :=
  exactly_one_pass_answer identityGate identityGate_sound
    identityGate_inj 3 3 3 identityGate_admitted_example
    (identityGate_coverage 3)
#print axioms identityGate_exactly_one

/-! ## §5 Refutations — every premise is load-bearing -/

/-- Collapsing witness: two certificates, one prompt, every
answer satisfies, flag claims unique.  Soundness and coverage
hold; injectivity fails. -/
def collapsedGate : Gate Bool Nat Bool where
  promptOf := fun _ => 0
  idealOf := id
  satisfies := fun _ _ => True
  verify := fun c p a => decide (p = 0 ∧ a = c)
  claimedUnique := fun _ => true

/-- Expanding witness: injective, sound, but every answer
satisfies while only the prompt itself is certified.  Coverage
fails. -/
def noCoverageGate : Gate Nat Nat Nat where
  promptOf := id
  idealOf := id
  satisfies := fun _ _ => True
  verify := fun c p a => decide (c = p ∧ a = c)
  claimedUnique := fun _ => true

/-- Rubber-stamp witness: verify accepts everything, so it ties
nothing to anything.  Injectivity and coverage hold; cert
soundness fails, and two answers satisfy. -/
def unsoundGate : Gate Nat Nat Nat where
  promptOf := id
  idealOf := id
  satisfies := fun p a => a = p ∨ a = p + 1
  verify := fun _ _ _ => true
  claimedUnique := fun _ => true

/-- Empty witness: sound, injective, covered — vacuously,
because nothing satisfies the rules.  Existence fails. -/
def emptyGate : Gate Nat Nat Nat where
  promptOf := id
  idealOf := id
  satisfies := fun _ _ => False
  verify := fun c p a => decide (c = p ∧ a = c)
  claimedUnique := fun _ => true

/-- REFUTATION: the uniqueness flag alone proves nothing.  A
true flag plus a satisfying ideal does not force uniqueness —
the collapsing gate carries the flag and admits a second
satisfying answer.  Admission therefore cannot consult the
flag; it must check the certificate. -/
theorem refute_flag_alone_proves_unique :
    ¬ ∀ {C P A : Type} (G : Gate C P A) (c : C) (p : P) (a : A),
        G.claimedUnique c = true → G.satisfies p a →
        ∀ b, G.satisfies p b → b = a := by
  intro h
  have := h collapsedGate true 0 true rfl trivial false trivial
  cases this
#print axioms refute_flag_alone_proves_unique

/-- REFUTATION: a verified certificate, a satisfying ideal,
cert soundness, and coverage WITHOUT injectivity do not prove
uniqueness.  Two certificates collapse onto one prompt, each
with its own ideal, and both answers pass.  Injectivity is
load-bearing. -/
theorem refute_cert_without_injectivity :
    ¬ ∀ {C P A : Type} (G : Gate C P A) (c : C) (p : P)
        (ideal : A),
        CertSound G → CoverageAt G p →
        Admitted G c p ideal →
        ∀ b, G.satisfies p b → b = ideal := by
  intro h
  have hsound : CertSound collapsedGate := by
    intro c p a hc
    simp only [collapsedGate] at hc
    rw [decide_eq_true_eq] at hc
    exact ⟨hc.1, hc.2⟩
  have hcover : CoverageAt collapsedGate 0 := by
    intro a _
    exact ⟨a, by simp [collapsedGate]⟩
  have hadm : Admitted collapsedGate true 0 true :=
    ⟨by decide, trivial⟩
  have := h collapsedGate true 0 true hsound hcover hadm
    false trivial
  cases this
#print axioms refute_cert_without_injectivity

/-- REFUTATION: a verified certificate, a satisfying ideal,
cert soundness, and injectivity WITHOUT coverage do not prove
uniqueness: an uncertified second answer satisfies the rules
and escapes the certificate system.  Coverage is load-bearing. -/
theorem refute_cert_without_coverage :
    ¬ ∀ {C P A : Type} (G : Gate C P A) (c : C) (p : P)
        (ideal : A),
        CertSound G → Inj G.promptOf →
        Admitted G c p ideal →
        ∀ b, G.satisfies p b → b = ideal := by
  intro h
  have hsound : CertSound noCoverageGate := by
    intro c p a hc
    simp only [noCoverageGate] at hc
    rw [decide_eq_true_eq] at hc
    exact ⟨hc.1.symm, hc.2⟩
  have hadm : Admitted noCoverageGate 0 0 0 :=
    ⟨by decide, trivial⟩
  have := h noCoverageGate 0 0 0 hsound (fun _ _ hab => hab)
    hadm 1 trivial
  cases this
#print axioms refute_cert_without_coverage

/-- REFUTATION: a verified certificate, a satisfying ideal,
injectivity, and coverage WITHOUT cert soundness do not prove
uniqueness: a rubber-stamp verifier accepts every triple, so
acceptance ties the ideal to nothing.  Soundness is
load-bearing. -/
theorem refute_cert_without_soundness :
    ¬ ∀ {C P A : Type} (G : Gate C P A) (c : C) (p : P)
        (ideal : A),
        Inj G.promptOf → CoverageAt G p →
        Admitted G c p ideal →
        ∀ b, G.satisfies p b → b = ideal := by
  intro h
  have hcover : CoverageAt unsoundGate 0 := by
    intro a _
    exact ⟨0, rfl⟩
  have hadm : Admitted unsoundGate 0 0 0 :=
    ⟨rfl, Or.inl rfl⟩
  have := h unsoundGate 0 0 0 (fun _ _ hab => hab) hcover
    hadm 1 (Or.inr rfl)
  cases this
#print axioms refute_cert_without_soundness

/-- REFUTATION: verify + soundness + injectivity + coverage
WITHOUT the ideal satisfying the rules do not give exactly one
passing answer — they can give zero.  The ideal-satisfies half
of admission is what supplies existence. -/
theorem refute_verify_without_ideal_satisfies :
    ¬ ∀ {C P A : Type} (G : Gate C P A) (c : C) (p : P)
        (ideal : A),
        CertSound G → Inj G.promptOf → CoverageAt G p →
        G.verify c p ideal = true →
        ExactlyOne (fun a => Pass G p a 0) := by
  intro h
  have hsound : CertSound emptyGate := by
    intro c p a hc
    simp only [emptyGate] at hc
    rw [decide_eq_true_eq] at hc
    exact ⟨hc.1.symm, hc.2⟩
  have hcover : CoverageAt emptyGate 0 := by
    intro a ha
    exact absurd ha (by simp [emptyGate])
  obtain ⟨a, ha, -⟩ := h emptyGate 0 0 0 hsound
    (fun _ _ hab => hab) hcover (by decide)
  exact ha.1
#print axioms refute_verify_without_ideal_satisfies

/-- REFUTATION, witness form: a task can carry the uniqueness
flag, pass a certificate check, have a satisfying ideal — and
still have a second, distinct rule-passing answer — when the
gate premises are not all in force.  Flag + check + satisfies
is not the gate. -/
theorem refute_flag_and_check_admit_nonunique :
    ∃ (G : Gate Bool Nat Bool) (c : Bool) (p : Nat)
        (ideal b : Bool),
      G.claimedUnique c = true ∧ Admitted G c p ideal ∧
      b ≠ ideal ∧ Pass G p ideal 0 ∧ Pass G p b 0 :=
  ⟨collapsedGate, true, 0, true, false, rfl,
   ⟨by decide, trivial⟩, by decide,
   ⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩
#print axioms refute_flag_and_check_admit_nonunique

/-- Non-uniqueness breaks determinism, in general: if two
distinct answers satisfy one prompt, NO choice of ideal
captures rule-pass — the verdict cannot be a deterministic
function of rule satisfaction. -/
theorem nonunique_no_deterministic_ideal {C P A : Type}
    (G : Gate C P A) (p : P) {a b : A} (hne : a ≠ b)
    (ha : G.satisfies p a) (hb : G.satisfies p b) :
    ¬ ∃ ideal, ∀ x, Pass G p x 0 → x = ideal := by
  rintro ⟨ideal, hdet⟩
  have ha' := hdet a ⟨ha, rfl⟩
  have hb' := hdet b ⟨hb, rfl⟩
  exact hne (by rw [ha', hb'])
#print axioms nonunique_no_deterministic_ideal

/-- Non-uniqueness breaks scoring, in general: if two distinct
answers satisfy one prompt, then for EVERY choice of ideal some
rule-satisfying, rule-passing answer scores verdict 0 against
that ideal.  A correct answer is marked wrong, whichever ideal
is picked — that is the ambiguity the gate exists to exclude. -/
theorem nonunique_some_satisfying_scores_zero {C P A : Type}
    [DecidableEq A] (G : Gate C P A) (p : P) {a b : A}
    (hne : a ≠ b) (ha : G.satisfies p a)
    (hb : G.satisfies p b) (ideal : A) :
    ∃ x, G.satisfies p x ∧ Pass G p x 0 ∧
      verdictAgainst ideal x 0 = 0 := by
  by_cases hai : a = ideal
  · refine ⟨b, hb, ⟨hb, rfl⟩, ?_⟩
    apply nonideal_verdict_zero
    intro hbi
    exact hne (by rw [hai, hbi])
  · exact ⟨a, ha, ⟨ha, rfl⟩, nonideal_verdict_zero hai 0⟩
#print axioms nonunique_some_satisfying_scores_zero

/-- REFUTATION, assembled: a non-unique task admitted anyway
(flag true, certificate check passed, ideal satisfying) breaks
determinism both ways — a second answer passes the rules, no
ideal captures rule-pass, and a rule-passing answer scores
verdict 0 against the admitted ideal. -/
theorem nonunique_admitted_breaks_determinism :
    ∃ (G : Gate Bool Nat Bool) (c : Bool) (p : Nat)
        (ideal : Bool),
      G.claimedUnique c = true ∧ Admitted G c p ideal ∧
      (∃ b, b ≠ ideal ∧ Pass G p b 0) ∧
      ¬ (∃ ideal', ∀ x, Pass G p x 0 → x = ideal') ∧
      ∃ x, Pass G p x 0 ∧ verdictAgainst ideal x 0 = 0 := by
  refine ⟨collapsedGate, true, 0, true, rfl,
    ⟨by decide, trivial⟩, ⟨false, by decide, ⟨trivial, rfl⟩⟩,
    ?_, ⟨false, ⟨trivial, rfl⟩, by decide⟩⟩
  exact nonunique_no_deterministic_ideal collapsedGate 0
    (a := true) (b := false) (by decide) trivial trivial
#print axioms nonunique_admitted_breaks_determinism

/-! ## §6 Master theorem of this file -/

/-- Assembled gate: exactly one passing answer for every
admitted task in any battery (no exceptions), verdict 1 iff
rule-pass, and the three boundary refutations — flag alone,
certificate without injectivity, and non-unique admission
breaking determinism.  Every premise stays visible. -/
theorem unique_admission_master :
    (∀ {C P A : Type} (G : Gate C P A), CertSound G →
        Inj G.promptOf → ∀ (tasks : List (C × P × A)),
        (∀ t ∈ tasks,
          Admitted G t.1 t.2.1 t.2.2 ∧ CoverageAt G t.2.1) →
        ∀ t ∈ tasks, ExactlyOne (fun a => Pass G t.2.1 a 0)) ∧
    (∀ {C P A : Type} [DecidableEq A] (G : Gate C P A),
        CertSound G → Inj G.promptOf → ∀ (c : C) (p : P)
        (ideal : A), Admitted G c p ideal → CoverageAt G p →
        ∀ (a : A) (formIssues : Nat),
          verdictAgainst ideal a formIssues = 1 ↔
            Pass G p a formIssues) ∧
    ¬ (∀ {C P A : Type} (G : Gate C P A) (c : C) (p : P)
        (a : A),
        G.claimedUnique c = true → G.satisfies p a →
        ∀ b, G.satisfies p b → b = a) ∧
    ¬ (∀ {C P A : Type} (G : Gate C P A) (c : C) (p : P)
        (ideal : A),
        CertSound G → CoverageAt G p →
        Admitted G c p ideal →
        ∀ b, G.satisfies p b → b = ideal) ∧
    (∀ {C P A : Type} [DecidableEq A] (G : Gate C P A)
        (p : P) {a b : A}, a ≠ b → G.satisfies p a →
        G.satisfies p b → ∀ ideal : A,
        ∃ x, G.satisfies p x ∧ Pass G p x 0 ∧
          verdictAgainst ideal x 0 = 0) :=
  ⟨fun G hsound hinj tasks hall =>
     battery_no_exceptions G hsound hinj tasks hall,
   fun G hsound hinj c p ideal hadm hcover a formIssues =>
     verdict_eq_one_iff_pass G hsound hinj c p ideal hadm
       hcover a formIssues,
   refute_flag_alone_proves_unique,
   refute_cert_without_injectivity,
   by
     intro C P A _inst G p a b hne ha hb ideal
     exact nonunique_some_satisfying_scores_zero G p hne ha hb
       ideal⟩
#print axioms unique_admission_master

end UniqueAdmission
