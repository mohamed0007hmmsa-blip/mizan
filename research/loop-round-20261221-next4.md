# Loop round 2026-12-21 next4 — namespace-aware duplicate counting

Local only. No publish/push, freeze snapshot untouched, no model/provider
calls, no headline ruler/task/scoring change, infer_kernel unchanged and
still disabled diagnostic-only. No Lean file and no Rust source touched;
the change is `tools/check_organization.py`, its new test file, and
`docs/CODE_ORGANIZATION.md`.

## What changed

`check_organization.py` previously identified a Lean statement by exact
text after stripping comments and anonymizing the theorem name. It now
also rewrites, inside the statement, every identifier that resolves to a
definition declared earlier in the same file
(def/structure/inductive/abbrev/instance, plus inductive constructors) to
its fully qualified name. Resolution uses the enclosing namespace stack
(nested and dotted namespaces, sections are not namespaces), `open`
namespaces, and partial qualification (`B.foo` inside `A` and `foo`
inside `A.B` both become `A.B.foo`). Bound variables, named-argument and
field names, and string literals are never rewritten. The rule is fully
general: no name, namespace, or file is special-cased.

One adjacent fix, found by a failing test: statement extraction split at
the first `:=`, truncating statements at a named argument or structure
update inside brackets. It now splits at the first `:=` at bracket depth
zero. 14 real statements were truncated by the old split; fixing it did
not move the duplicate counts (62/31 before and after that fix).

## Exact counts (from checker output, before and after)

Before: 56 Lean files, 2710 theorems, 86 duplicate groups, extra copies
109 vs baseline 106, 46 short aliases, full re-proof groups 67 vs
baseline 66, exit 1.

After: 56 Lean files, 2710 theorems, 44 duplicate groups, extra copies
62 vs baseline 106, 32 short aliases, full re-proof groups 31 vs
baseline 66, exit 0.

Items 3/4 from the previous round are gone as intended:
`InferKernel.le_maxScore` / `maxScore_le_of_forall_le` no longer collide
with the `RowMerge` copies, because the statements are now about
`InferKernel.maxScore` vs `RowMerge.maxScore`. Item 1 remains a counted
duplicate group (`BayesSelect.refute_greedy_not_batch_optimal` vs
`InferKernel.refute_pair_greedy_not_batch_optimal`, statement
`(10 : Nat) > 9 ∧ 10 + 0 < 9 + 9`, no local definition involved); it was
not absorbed, deleted, or baseline-adjusted.

## The drop is larger than items 3/4 — explained, not hidden

Expected drop from items 3/4 alone was extra 109→107, full groups
67→65, exit still 1. The honest general rule instead gives 62/31 and
exit 0, because the same phenomenon is everywhere: 44 previously counted
duplicate groups split under namespace qualification, enumerated by
recomputation against the old algorithm (alignment 2710/2710 theorems).
By family: AuditConditional vs RedCounterexamples (Red1) 19 groups,
Bridge vs Red1 3, ComplexityMechanisms/NecessaryGate/SymbolLanguage/
Foundation/Identification helper copies 7, DualCycleWitness vs
SyndromeWitness 3, Foundation/MixedLanguage/NoiseChannel/
SeedDistinctness `strictBuild`/`sumRat` copies 4, InferKernel vs
RowMerge 2, MixedLanguage vs NoiseChannel `verdict` 1, and 5 groups
inside RedCounterexamples itself across Red1/Red7/Red8. Every split was
inspected: each is a statement about a same-named definition under a
different namespace, in several cases a verbatim copy (Red1 restates the
AuditConditional definitions word for word).

Consequence, stated plainly: namespace-distinct identity is semantically
honest, but it loosens this ratchet as a copy-paste debt measure. Exit 0
now means only "below the old baseline", with 44 extra copies and 35
full groups of headroom; it does not mean item 1 or the verbatim copies
were resolved. The baseline was left at 106/66 on purpose: recalibrating
it to the new counting method is a reviewed decision (it must not
silently absorb item 1), and that decision is still owed. No baseline
raise, no theorem deleted.

## Tests

New `tools/test_check_organization.py`, existing plain-assert style:
11/11 passed (plain runner; pytest is not installed in this environment).
Covered: same statement same namespace still duplicate; same text under
different namespace definitions not duplicate; root definitions still
collide; nested namespaces distinct, partial qualification and dotted
namespace normalize to the same identity; bound-variable shadowing,
string literals, and named arguments not rewritten; constructor identity
namespace-qualified; `open` and section resolution; definition declared
after the theorem not used; alias classification unchanged.

Adversarial case (d), honest negative: a renamed copy of a definition
(same body, different name) is NOT detected, and a test asserts that.
Catching it by body fingerprint would re-merge namespace-distinct
definitions with identical bodies — exactly what this change splits — so
it stays a documented limit, along with structure fields, `open ... in`,
and unqualified references to imported definitions.

Also run: `tools/test_publish_corrections.py` 17 tests OK (it invokes
the checker in the publish path), `py_compile` on both Python files OK.
No cargo/fmt: no Rust source changed. No Lean compile: no Lean touched.

## Incidents

Two test-first failures, both fixed generally, none affecting counts:
the constructor test used one-line `inductive Color | red | blue`, which
the first implementation only parsed in `where`-block form; constructor
parsing now accepts both. The named-argument test exposed the
statement-truncation bug described above.

## Verdicts / limits / next queue

- TESTED: namespace qualification removes the InferKernel/RowMerge false
  positives and 42 further namespace-distinct groups; true duplicates
  about the same qualified definition still collide (11/11 tests, item 1
  still counted).
- PARTIAL: ratchet semantics changed without baseline recalibration;
  exit 0 is headroom under an old baseline, not debt repaid. Renamed
  definitions remain undetected by design.
- Limits: exact-text floor, not semantic equivalence; no headline,
  scoring, or model claim; publish parked 11/15, 18/573 missing.
- Next queue: (1) reviewed baseline recalibration decision for the
  organization ratchet, explicitly deciding item 1; (2) twin/hybrid
  successor pre-registration or park infer_kernel robustness for external
  reproduction; (3) external-reproduction packet completion after
  publish; (4) Copilot final review owed, no route; (5) publish
  completion only with Mohamed pressing approval cards, then readback
  and CI. Never a competing publish.
