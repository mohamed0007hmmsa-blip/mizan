# Lean conditional identification — Team C, 2026-12-21

Verdict: **partially present before, now integrated** as one new
self-contained file `rust/lean/ConditionalIdentification.lean`
(582 lines, 26 theorems). No existing file was edited.

Disclosure: Team B's earlier-today experimental file (reported 417
lines / 22 theorems) was in `/tmp` and is lost (2026-12-21), so its
content could not be checked or recovered; this round re-derived the
result from the claim as stated in the task. (Coincidence noted while
checking: `Master.lean` is also 417 lines, but it is the composition
file, not a 5-condition theorem.)

## What was already present (checked in canonical `rust/lean/`)

Greps run over all `lean/*.lean` for `diversity-cancell*`,
`transfer similar*`, `measured hH`, `hH remainder`, `five/5-condition`,
`conditional-identification`, `unified*condition`: no hits except
`Master.lean:96` (a comment describing Identification's theorem).
Mapping of the claimed 5 conditions to existing content:

1. **Certified uniqueness** — present as standalone results, NOT as a
   condition of an identification theorem: e.g.
   `GeneralWitnessKernel.certified_unique_class`,
   `UniqueAdmission` / `Uniqueness.lean` admission theorems,
   `CodeCertificate.accepts_ideal_unique`,
   `DiverseGeneration.generated_never_without_unique_ideal`.
   `Master.mizan_master` composes certified uniqueness (component 2)
   and conditional identification (component 6) as separate conjuncts
   of one conjunction, but no theorem makes uniqueness a premise
   whose failure breaks the identification bound.
2. **Shortcut/memorization bound** — present:
   `Identification.combined_identification` (audit `a ≤ ε1`, held-out
   `m ≤ ε2`, stability `|n| ≤ ε3`, exact hH core `u = 0` ⇒ L pinned
   within ε1+ε2+ε3), with necessity counterexamples
   `audit_alone_insufficient`, `heldout_alone_insufficient`,
   `all_channels_without_hH_insufficient`, etc.
3. **Diversity-cancellation bound** — **missing** as an identification
   condition. `DiverseGeneration.diversity_alone_not_validity` /
   `diversity_alone_not_uniqueness` refute diversity-alone claims, but
   no theorem bounds a mean family bias by a cancellation premise
   inside an identification bound.
4. **Transfer similarity** — **missing** in this form. Closest:
   `Identification.cross_domain_pins` (|s₁−s₂| ≤ δ plus one bounded
   channel pins both domains) and
   `cross_domain_agreement_alone_refuted`. No engine-vs-target
   specific-component similarity premise in a unified bound.
5. **Measured hH remainder** — present only in exact form:
   `Identification.hHCore` is `u = 0`, with
   `boundary_no_finite_package_eliminates_hH` and `boundary_with_hH`.
   A bounded remainder `|u| ≤ ε5` as an explicit premise of a unified
   theorem was missing.

So: 2 of 5 conditions existed in identification form (2, and 5 in
exact-zero form), 1 existed only standalone (1), 2 were missing
(3, 4), and there was no unified 5-condition theorem with per-
condition necessity. Integration was needed; done below.

## New file: `rust/lean/ConditionalIdentification.lean`

Self-contained, core Lean only, **no imports** (existing files import
`Foundation` only / each other; no Mathlib anywhere in `lean/`), Rat
arithmetic, two-sided bounds in the `Identification.lean` style.
Namespace `CondIdn`. 582 lines (`wc -l`), 26 theorems
(`grep -c '^theorem'`), 26 `#print axioms` lines (one per theorem).

Model: latent `L`; shortcut gain `s`, memorization gain `m`; two
family biases `b1, b2` entering via mean `(b1+b2)/2`; engine-specific
`e` and target-specific `t`; hH remainder `u`; ambiguity credit
`amb` earned only by an accepted non-ideal answer (`accepted :
Nat → Bool`, `ideal`, `answer`, `bonus`).
`engineScore = L + amb + s + m + (b1+b2)/2 + e + u`,
`targetScore = L + t`.

Five conditions, each a property of named components:
(1) `CertifiedUnique`: every accepted answer equals the ideal;
(2) `ShortcutMemBound εs εm`: `|s| ≤ εs ∧ |m| ≤ εm` (two-sided);
(3) `DiversityCancellation ε3`: `|b1+b2| ≤ 2ε3` (neither bias
individually bounded);
(4) `TransferSimilarity ε4`: `|e−t| ≤ ε4` (neither component
individually small);
(5) `MeasuredHHRemainder ε5`: `|u| ≤ ε5` — **explicit premise, not
proven**; "measured" names the empirical obligation.

Main theorem `unified_conditional_identification`: all five ⇒
`−(εs+εm+ε3+ε4+ε5) ≤ engineScore − targetScore ≤ εs+εm+ε3+ε4+ε5`.
Plus: `zero_eps_exact`, `hH_exact_special_case`
(`MeasuredHHRemainder x 0 ↔ u = 0`, i.e. Identification's exact hH
core is the ε5=0 case), `pins_latent_of_target_is_latent` (pinning
`L` itself needs the extra premise `t = 0`, stated explicitly),
`unified_monotone`, `unified_tight_upper` / `unified_tight_lower`
(bound attained on both sides, ε's ≥ 0), `ranking_pair` (gap above
2× bound forces target order), `ranking_threshold_tight`.

### Necessity / refutations (mandatory, 10)

Each counterexample satisfies the other four conditions at ε = 0,
violates the dropped one, and has gap exactly 10 — genuine models
perturbing one named component of `zeroModel`:

- `necessity_certified_uniqueness` (accepted ≡ true, answer 1 ≠
  ideal 0, bonus 10)
- `necessity_shortcut_bound` (s = 10)
- `necessity_memorization_bound` (m = 10; bounding one gain only is
  not enough)
- `necessity_diversity_cancellation` (b1 = b2 = 10, same-sign)
- `necessity_transfer_similarity` (e = 10, t = 0)
- `necessity_hH_remainder` (u = 10)
- `no_proper_subset_suffices` (the five packaged)
- `unconditional_identification_refuted`
  (¬ ∀ x, engineScore x = targetScore x)
- `arbitrary_gap_without_hH_bound` (∀ D, model with (1)–(4) exact
  and gap D — no condition-free bound)
- `hH_remainder_not_eliminated` ((1)–(4) exact + equal engine scores
  still allow any target difference D, differing only in `u` vs `L`)

Supporting anti-vacuity lemmas: `equal_biases_do_not_cancel`
(diversity in count ≠ cancellation), `opposite_biases_cancel`
(cancellation needs no smallness), `transfer_similarity_not_smallness`
(e = t ⇒ transfer term 0 at any magnitude),
`amb_eq_zero_of_certified` (uniqueness kills ambiguity credit at any
bonus size).

### Where this could be tautological, and the guard

Honest limit: `engineScore` is *defined* as L plus the named
components, so the main theorem is conditional arithmetic inside an
explicit decomposition model — the same status as
`Identification.combined_identification`. It is not an empirical
discovery and proves none of (1)–(5) for a real engine/model. The
guards against vacuity: (a) no condition is defined as "the
conclusion holds" — (1) is about the acceptance predicate, (3) about
the sum of two biases, (4) about a difference of two components
neither of which is bounded; (b) each condition is shown
load-bearing by a concrete model of the other four violating the
conclusion; (c) the bound is tight on both sides, so no smaller
function of the ε's is being smuggled; (d) pinning L (vs the target
score) is NOT claimed without the extra `t = 0` premise. What
remains empirical: discharging (1)–(5) with small ε for real tasks
and models, and hH itself — engine performance being general
capability / قدرات عامة is **not** proven here or anywhere in this
file; condition (5) is the named unproven premise.

## Verification (exact commands and outputs)

Compile, Lean 4.36.0 exactly, from `rust/lean/`:

```
$ ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean ConditionalIdentification.lean
'CondIdn.gap_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.amb_eq_zero_of_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.divRes_bound_of_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.equal_biases_do_not_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.opposite_biases_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.transfer_similarity_not_smallness' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.unified_conditional_identification' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.zero_eps_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.hH_exact_special_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.pins_latent_of_target_is_latent' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.unified_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.zeroModel_satisfies_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.unified_tight_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.unified_tight_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.necessity_certified_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.necessity_shortcut_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.necessity_memorization_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.necessity_diversity_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.necessity_transfer_similarity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.necessity_hH_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.no_proper_subset_suffices' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.unconditional_identification_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.arbitrary_gap_without_hH_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.hH_remainder_not_eliminated' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.ranking_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'CondIdn.ranking_threshold_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
```

Only the standard three axioms (propext, Classical.choice,
Quot.sound); zero `sorryAx`, no empirical axioms, no
sorry/admit/native_decide in the file (grep hits only the header
comment saying so). Counts: `wc -l` = 582;
`grep -c '^theorem'` = 26; `grep -c '^#print axioms'` = 26.

## Later round (not done here, one-file-one-owner)

- `rust/lean/INDEX.md` needs an entry for
  `ConditionalIdentification.lean` (26 theorems) — not edited here.
- `Master.lean` does not import it; composing the 5-condition
  theorem into the master conjunction is a later-round decision
  (would also need build.sh / count updates by their owners).
- The two-family mean is the minimal cancellation model; an n-family
  version (mean bias over a list, pairwise-cancellation premises) is
  a possible strengthening, not claimed here.
