# Stale "thinking-pattern" wording finish (2026-12-20, local only)

Follow-up to `stale-claim-sweep-20261220.md`. Rule applied:
rename only claims that present observable error/deviation-pattern
similarity as thinking-pattern similarity. Legitimate uses about
DECLARED reasoning steps / thinking trace stay. Comment/doc-only
edits; no logic, formula, field-name, identifier, or
theorem-statement changes; legacy serialized names stay. Line
counts preserved exactly in every edited file. No upload, no
model/provider calls.

Search scope: `rust/README.md`, `lean/`, `rust/lean/`,
`rust/crates/` (`*.rs`, `*.lean`, `*.md`, `*.html`) for
thinking-pattern / patterned-thinking / thinking-similarity /
models' thinking / internal-thinking phrasings, each hit read in
context.

## Renamed — 3 distinct claims in 5 files (owned, edited)

1. `lean/DualCycleWitness.lean:1021` and identical copy
   `rust/lean/DualCycleWitness.lean:1021` — RENAMED.
   Was: "This is the comparison of two models' thinking patterns,
   or of one model against itself across test types."
   Now: "This compares observable deviation patterns of two
   models, or of one model across test types; not internal
   thinking." The theorem is a metric on deviation-signature
   components; it never measured thinking.
2. `lean/ErrorPatternAttack.lean:229` and identical copy
   `rust/lean/ErrorPatternAttack.lean:229` — RENAMED.
   Was: "Thinking similarity is a weighted percentage of three
   components..."
   Now: "Observable error-pattern similarity (not internal
   thinking) is a weighted percentage of three components..."
   Residual, deliberately kept: the definition's second
   parameter is still named `cosine`. Renaming an identifier is
   outside the comment/doc-only rule for this sweep; the theorems
   are abstract over any three components in `[0,100]`, so no
   statement is false, but the parameter name is stale relative
   to the current Bray-Curtis pattern-rate component in
   `error_patterns.rs`. A future identifier-rename pass (with
   theorem statements untouched) can fix it.
3. `rust/crates/engine-complexity/src/dual_witness.rs:649-652`
   (`ModelComparison` doc) — RENAMED.
   Was: "Similarity measures patterned thinking on these tasks,
   not a proven internal mechanism."
   Now: "The similarity is over observable deviation patterns,
   not internal thinking or a proven mechanism."

## Kept — verified in context, with reasons

Declared-trace feature (declared reasoning steps / premise DAG /
effort / tokens, diagnostic, not headline; no claim about
internal thinking, and not the cross-model similarity claim):

- `rust/crates/engine-complexity/src/thinking_trace.rs:1` module
  header and `:1396` JSON note ("thinking-pattern tracking over
  declared reasoning steps, effort and tokens; diagnostic, not
  headline") — KEPT: explicitly bounded to declared steps.
- `lean/ThinkingTrace.lean:2` and `rust/lean/ThinkingTrace.lean:2`
  header — KEPT: same declared-trace feature; body models
  premise-DAG slice, first error, effort/token efficiency.
- `lean/Master.lean:387` and `rust/lean/Master.lean:387` —
  KEPT: composition doc for the same declared-trace results.
- `lean/INDEX.md:128` and `rust/lean/INDEX.md:127` — KEPT:
  declared-trace summary; also lists "pattern implies causation"
  among REFUTED claims (anti-overclaim).
- `rust/crates/engine-cli/src/main.rs:309` — KEPT: comment over
  `cmd_trace`, premise DAG / first error / effort, diagnostic.
- `rust/README.md:609,635-636` "thinking traces" — KEPT: says
  traces track declared premise graphs, first error, effort.

Legacy serialized names, honestly labelled as deprecated aliases
of the observable value (compatibility for stored runs, not a
claim; field names must stay):

- `rust/README.md:785-786` — KEPT: already corrected in the
  previous sweep; states observable-only + deprecated alias.
- `rust/crates/engine-complexity/src/error_patterns.rs:1729-1730`
  (`ThinkingSimilarity` alias), `:1808-1810`
  (`thinking_similarity` wrapper), `:1904,1957,2022`
  (`thinking_similarity_pct` JSON + test) — KEPT: each documented
  as the old overclaiming name / deprecated alias, emitted only
  beside the observable name and interpretation string.
  Negations at `:1588,1902,2203` ("not internal thinking") —
  KEPT: anti-overclaim.
- `rust/crates/engine-complexity/src/manual_tests.rs:852,
  1008-1009` — KEPT: "not internal thinking" / legacy-naming
  comment on the alias assertion.
- `rust/crates/engine-cli/src/ui.html:232-233` — KEPT: Arabic UI
  label already says observable error-pattern similarity; legacy
  field is fallback only, with explanatory comment.

Identifiers, not claims:

- `rust/crates/engine-complexity/src/dual_witness.rs:997` local
  test variable `patterned` — KEPT: identifier, no claim.
- `similarityMilli` parameter `cosine` (both
  `ErrorPatternAttack.lean` copies) — KEPT per comment-only rule;
  see residual note under Renamed #2.

Historical research notes were out of scope for rewriting
(previous sweep listed them; history is not edited).

## Verification (exact)

- Post-edit grep: zero remaining "patterned thinking",
  "thinking similarity", or "models' thinking" claims in scope.
  Remaining "thinking-pattern" hits are exactly the 9 declared-
  trace occurrences listed above (thinking_trace.rs x2,
  ThinkingTrace.lean x2, Master.lean x2, INDEX.md x2, main.rs x1).
- Lean: each edited file compiled singly with
  `~/.elan/bin/lean` (Lean 4.37.1; note the project gate in
  AGENTS.md names 4.36.0 — this check used the installed
  toolchain): `lean/DualCycleWitness.lean` exit 0,
  `rust/lean/DualCycleWitness.lean` exit 0,
  `lean/ErrorPatternAttack.lean` exit 0,
  `rust/lean/ErrorPatternAttack.lean` exit 0; `sorryAx` count 0
  in all four outputs. The two copies of each file remain
  byte-identical (`diff` clean).
- Corpus counts unchanged (line counts preserved):
  `lean/count.sh` and `rust/lean/count.sh` both exit 0, both
  report 52 files / 2,637 theorems / 55,701 lines, INDEX tables
  match.
- Rust: `cargo test -p engine-complexity` exit 0 —
  126 + 7 + 4 + 0 doc-tests = 137 passed, 0 failed.
- Owned/edited files (5 + this report):
  `lean/DualCycleWitness.lean`,
  `rust/lean/DualCycleWitness.lean`,
  `lean/ErrorPatternAttack.lean`,
  `rust/lean/ErrorPatternAttack.lean`,
  `rust/crates/engine-complexity/src/dual_witness.rs`,
  `rust/research/stale-wording-finish-20261220.md`.
  Nothing else modified; nothing uploaded.

## Limits

- Grep-based over the named phrasings; a differently worded
  overclaim outside these terms would not be caught.
- Single-file Lean compilation only (files have no imports);
  the full `verify_all.sh` gate was not run in this sweep.
- The `cosine` parameter name and legacy `thinking_*` serialized
  names remain by design/rule, documented above.
