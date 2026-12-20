# CLI aggregation/reporting fairness audit — 2026-12-20 (heartbeat, local only, no upload)

Scope owned: `crates/engine-cli/src/{analysis,battery,leaderboard,ui,main}.rs`.
No task generation, prompts, ideals, or seeds were changed (battery.rs gained
one leak test only; preset-easy count=6 seed_start=424242 prompt+ideal
SHA-256 before: `b8e8d85c8cede39299f6fa64e75637ac132bcb41dc05a8bf2d07d5bd413f2120`).

## Reproduced before fixing (exact counts, real CLI binary)

Leaderboard, 9-row adversarial file (duplicate id with different
track/form=9/economy=99; error+verdict row; error+verdict-without-content row;
error row without id; verdict-only row; content-only row; non-object row;
boolean-verdict row) plus a 1-row model:

- Output: BAD overall n=2 strict=1, provider_errors=0,
  duplicates_collapsed=1; SMALL n=1. I.e. 3 error rows produced 0 provider
  errors (one scored as a model failure, two silently dropped), 4 corrupt
  rows silently dropped from every denominator, the differing duplicate
  collapsed keeping the first row, and no comparability warning for
  n=2 vs n=1 on different task sets. Duplicate labels and orphan `--note`
  were also accepted silently (exit 0).

Analysis, 6-row adversarial file (same id twice with verdicts 1 and 0, no
attempt; error+verdict with content_error_rate=2.5; verdict=0.5; flagged
partial; verdict without content):

- Output: total=6, scored=6, strict 3/6, error=0, partial=2,
  content-error mean 0.7 over n=5. I.e. one task double-counted as a pass
  and a fail, a provider error scored as a model failure, a fractional
  verdict scored, and a 250% content error averaged in.
- Empty file was already correct: n=0, rate null, Wilson null.

UI run state (code + new test): empty/all-provider-error run reported
`mean_content_error: 0.0000` (a perfect score for no data), provider-only
families vanished from `per_family`, transcript rows for provider errors
carried verdict 0 / content_error 1.0, and a relational engine scoring
error was recorded as verdict 0 / content error 1 (model failure).

Battery prompts: 6/6 entries, prompt and prompt_symbol contain no "seed",
no "task_id", and not the seed value (the word "task" appears generically);
now pinned by a test with seed_start=987654321.

## Fixes

- leaderboard.rs: non-object rows, error+scored rows, half-scored rows
  (only one of verdict/content_error), non-numeric verdict/content/form/
  economy, form_error outside [0,1], negative economy, and duplicates
  differing in ANY scored field (family/track/verdict/content/form/
  economy) are loud errors naming label+line. Error rows without id and
  raw rows are counted (`provider_errors_without_id`, `unscored_rows`)
  and always printed, including zeros. Empty leaderboard renders explicit
  no-data. New comparability block (Markdown warning + JSON
  `comparability`): same/different scored task-id sets, common tasks,
  per-model n and tasks unique to that model; unequal denominators are
  named NOT directly comparable. Scored task ids are emitted in JSON.
- analysis.rs: verdict must be exactly 0 or 1; content/form rates must be
  in [0,1]; economy must be finite and >= 0; error+verdict is loud;
  differing rows for the same (id, attempt) are loud instead of
  double-counted (distinct attempts still retained). Render gains the
  same comparability block across labels. Historical accounting kept:
  flagged-partial / missing-content rows carrying a verdict stay in the
  strict denominator and are named in `partial` — changing that would
  silently break comparability with earlier reports.
- ui.rs: mean content error is null when scored=0; provider-only families
  stay in per_family with total=0, null mean, provider_errors count;
  transcript verdict/content_error are null on provider-error rows;
  relational engine scoring errors go to the separate error bucket.
  NOTE: ui.html (not owned here) renders `100*mean_content_error`, so a
  null still displays as 0.0% in the page; the JSON is correct and the
  page needs the matching null check by its owner.
- main.rs: leaderboard refuses duplicate labels, duplicate/orphan notes,
  unknown flags, valueless --format, empty label/path (analyze already
  refused duplicate labels).
- battery.rs: leak test only, no generation change.

## Comparability warning

Reports produced before this change may undercount provider errors, drop
corrupt/half-scored rows silently, collapse differing duplicates, and
(analysis) double-count same-attempt duplicates or average out-of-range
rates. Numbers before/after are not the same ruler for files containing
such rows; clean files (binary verdicts, paired verdict+content, no
error+verdict rows, identical duplicates) aggregate identically. The new
comparability block makes unequal denominators explicit instead of
merging them into one headline.

## Remaining limits

- Comparability is by task id only; same id with different seeds/ideals
  across files cannot be detected from result rows alone.
- Analysis still trusts a present numeric verdict on flagged-partial rows
  (counted in `partial`, kept in denominator, historical semantics).
- Economy has no upper bound (scale not fixed by the format); only
  negative/non-finite is refused.
- ui.html null-mean display (above) is outside the owned files.
- Verification: `cargo test -p engine-cli` 50 lib + 5 bin tests pass
  (8 new adversarial tests); clippy clean for engine-cli (3 pre-existing
  doc warnings in engine-complexity, not owned); rustfmt applied to the
  five owned files; battery fingerprint identical before/after
  (`b8e8d85c…2120`, 6 entries). The adversarial files now fail loudly:
  leaderboard `BAD line 2: form_error_rate 9 outside [0, 1]`, analysis
  `duplicate scored rows for id "a" … refusing to double-count`.
