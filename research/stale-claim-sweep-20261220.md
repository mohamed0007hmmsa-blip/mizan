# Stale-claim sweep — observable error-pattern rename (2026-12-20, local only)

Scope: grep of `rust/` and top-level `lean/` for
thinking-pattern / patterned-thinking / thinking-similarity /
pattern = thinking-or-causation claims in user-facing docs and UI
strings. No upload, no model/provider calls, no full test run.
Owned files only: `rust/README.md` (edited) and this report.
Everything else below is reported, not edited.

## Fixed in README

Old `rust/README.md:773-781` claimed "thinking-pattern similarity %
(0.4 outcome agreement + 0.3 pattern-rate cosine + 0.3
systematic-weakness Jaccard ...)" and "one general
patterned-thinking law candidate". Both were stale and overclaimed:
the code no longer weights cosine, and observable error patterns
are not internal thinking.

New `rust/README.md:772-794` states, matching
`crates/engine-complexity/src/error_patterns.rs` exactly
(`observable_error_pattern_similarity`, `pattern_rate_similarity`,
JSON emitter):

- `observable_error_pattern_similarity_pct =
  100 * (0.4*agreement + 0.3*pattern_rate_similarity + 0.3*jaccard)`
- pattern-rate component = magnitude-aware Bray-Curtis
  `2*sum(min(x_i,y_i))/sum(x_i+y_i)` over the union of pattern keys
- direction-only cosine = labelled diagnostic, zero weight
- weights are a declared reporting choice, not a measured quantity
- observable replies only; not internal thinking, reasoning
  process, or mechanism
- legacy JSON `thinking_similarity_pct` = deprecated alias of the
  same observable value, retained for stored runs
- modality-general candidate renamed to "general observable
  error-pattern law candidate, not evidence of a shared internal
  mechanism"

`manual_tests.rs` was checked too: it reuses
`full_comparison_json` unchanged and already says "observable
error-pattern similarity ... observable errors only, not internal
thinking" (module doc and `manual_from_json` doc). No separate
formula there to drift.

## Local-only flag (important)

The Bray-Curtis component, the observable-error-pattern rename,
and this README wording are local fixes made after the 2026-12-19
upload. They are NOT in the published GitHub version yet, and the
README does not claim they are. Until Mohamed orders an upload,
the local README describes local behavior that a reader of the
published repo will not find there (published compare output still
carries the old cosine-weighted thinking-similarity naming). Do
not present the new formula/name as published.

## Hits classified

### Current claims outside owned files — reported, not edited

1. `rust/lean/ErrorPatternAttack.lean:229-233` and identical
   `lean/ErrorPatternAttack.lean:229-233`: "Thinking similarity is
   a weighted percentage..." with `similarityMilli (agreement
   cosine jaccard)`. The arithmetic theorems (identical = 100,
   bounded, disjoint = 40) remain true for any three components,
   but the name and the `cosine` component are stale vs the
   Bray-Curtis code. Lean-owner fix: rename doc/parameter to
   observable error-pattern similarity / pattern-rate similarity;
   no theorem statement needs to change.
2. `rust/lean/DualCycleWitness.lean:1021` and `lean/` copy:
   "This is the comparison of two models' thinking patterns" —
   doc comment overclaims; it is a deviation-signature distance.
   Lean-owner wording fix.
3. `rust/crates/engine-complexity/src/dual_witness.rs:650`:
   "Similarity measures patterned thinking on these tasks, not a
   proven internal mechanism." Half-hedged but still
   "patterned thinking"; should say observable deviation-pattern
   similarity. Code-owner wording fix (doc comment only).

### Intentional, honestly labelled — leave

- `error_patterns.rs`: deprecated `ThinkingSimilarity` type alias
  and `thinking_similarity()` wrapper, both documented as old
  overclaiming names; JSON `thinking_similarity_pct` emitted only
  alongside `observable_error_pattern_similarity_pct`,
  `thinking_similarity_pct_deprecated_alias_of`, and
  `"interpretation":"observable error patterns only; not internal
  thinking or mechanism"`. Compatibility for stored runs, not a
  claim.
- `crates/engine-cli/src/ui.html:232-233`: Arabic UI label already
  "تشابه أنماط الأخطاء الظاهرة" (observable error-pattern
  similarity); legacy field only as fallback with an explanatory
  comment. Correct.
- `manual_tests.rs:1008-1009`: test asserting the legacy alias is
  present, commented as legacy naming, not thinking. Correct.
- `lean/INDEX.md:127` / `rust/lean/INDEX.md:127`: lists
  "pattern implies causation" among REFUTED claims. Anti-overclaim,
  correct.
- `rust/docs/CORRESPONDENCE-STEREOTYPY.md:154-157`: thinking-cost
  proxies with explicit "do not measure a model's internal
  thinking cost". Correctly bounded.

### Declared-trace naming — bounded, watch wording

- `thinking_trace.rs:1,1396`, `engine-cli/src/main.rs:309`,
  `lean/ThinkingTrace.lean:2`, `lean/Master.lean:387`,
  `rust/CHANGELOG.md:30`, README "thinking traces" section:
  "thinking-pattern tracking" over DECLARED reasoning steps,
  premise graphs, effort/tokens, diagnostic and not headline.
  This is a different feature from cross-model similarity and is
  bounded to declared traces; it does not claim access to internal
  thinking. Left as is; any future wording must keep "declared".

### Historical research notes — leave, listed

- `rust/research/loop-log.md:6915`: dated log entry saying
  "two-model error-pattern/thinking-similarity comparison".
  Historical record of the old name; do not rewrite history.
- `rust/research/k1-k7-dynamic-attack-20261220.md:21-23,149-170`:
  cosine analysis that KILLED coarse-label cosine as the
  similarity component (0.9701 despite a 12x rate gap). This is
  the evidence for the Bray-Curtis change, correctly framed.
- `rust/research/syndrome-witness-prior-art-20261219.md:492`:
  K7 cross-model error-pattern similarity validity — already uses
  the observable naming.

No other user-facing doc (`CHANGELOG.md`, `ROADMAP.md`,
`ARCHITECTURE.md`, crate READMEs, `rust/docs/`) contains a
thinking-pattern/thinking-similarity claim; remaining "thinking"
hits are "no thinking limits" fairness rules or the declared-trace
feature above.

## Counts check

README states (`rust/README.md:563-564`): 52 Lean files, 2,637
theorems, 55,701 lines. Verified exactly by running the existing
`lean/count.sh` in both `rust/lean/` and top-level `lean/`:
files 52, theorems 2637, lines 55701, INDEX tables match, exit 0.
Per-file counts named in README also verified by `grep -c
'^theorem'`: RustCorrespondence 163, UnboundedEngine 41,
SyndromeWitness 80, DualCycleWitness 51, UnifiedDeviationWitness
18, ErrorPatternAttack 29, DescriptionDSL 13 — all match.

Not verified: README states no cargo test count (the known local
figure 380 does not appear in it), and per instructions the full
workspace test suite was not run. Other README numbers (proptest
32,768 cases/run, fuzz 4,160 cases) were not re-measured in this
sweep.

## Limits

- Grep-based sweep over the named patterns; a differently worded
  overclaim could exist outside these terms.
- Lean files were read for wording only; no Lean compilation was
  run in this sweep, so theorem validity rests on the existing
  gate, not on this check.
- Nothing here was uploaded; published version still differs as
  flagged above.
