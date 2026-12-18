# runs/ — raw measurement evidence

This directory holds the **raw evidence** behind the numbers in
`research/leaderboard-20261218.md` and
`research/final-benchmark-evaluation.md`: the exact task batteries,
the prompts as presented, the models' verbatim replies, the scored
rows, the small run logs, and the runner scripts that produced them.
The full selection (with per-file purpose and byte sizes) is listed in
`research/UPLOAD-MANIFEST.md`. Nothing here is a summary: if a number
in the leaderboard is disputed, recount it from these rows.

## What is in each group

- **Final Rust battery (30 tasks)** — `final-rust-battery-20261218.json`
  is the identical battery (prompts + proven ideals) for Sol, Astra and
  DeepSeek 1214. Each `final-rust-<model>-20261218.jsonl` holds raw
  replies (`reply_verbatim`) plus scored rows. Row counts exceed 30
  because streaming + batch scoring and retries append rows; the
  leaderboard states how duplicates were collapsed and that
  provider-error rows were never scored. **Astra is PARTIAL** (quota
  stopped it after 13/30 scored; see `final-rust-astra.log`).
- **Noise / multilingual ladder (40 tasks)** and **one-letter
  distortion ladder (30 tasks)** — `*-tasks-*.json` (seeds, params,
  prompts), `*-prompts-*.jsonl` (prompts only), `*-muse-answers-*.jsonl`
  (Muse raw answers), and per-model scored JSONL for Muse, DeepSeek
  1214 and (noise only) Sol. Same seeds across models.
- **READ direction** — `read-sol-20261218.jsonl` (Sol taught-format,
  15 tasks, 11/15), the three DeepSeek READ raw segments
  (`deepseekv41flash-read-rebuild8-*.jsonl`, 3+1+14 rows), and
  `deepseek-read-rescored-20261218.jsonl` (semantic-acceptance rescore:
  a description counts correct iff it deterministically regenerates the
  drawing, whatever its format).
- **Muse battery (30 tasks)** — battery, prompts, combined raw answers
  (`muse-answers.jsonl`; the `muse-answers-part*.jsonl` shards are
  exact duplicates by id and are not shipped), scored results, and the
  offline scorer. Muse was measured **in-agent, not API-isolated**, so
  prior engine knowledge may contaminate it: an internal indicator, not
  a clean isolated comparison (see leaderboard).
- **Gemini partial** — spatial battery (fresh seeds), raw/scored/error
  rows and log. **PARTIAL: only 8/30 scored**; 22 tasks were
  provider-error/unattempted after 503/429 responses and were never
  scored. The noise ladder was not reached.
- **Final-benchmark raw evidence (2026-12-11, rebuild-8)** — the exact
  transfer/Mercury/20b files cited as sources in
  `research/final-benchmark-evaluation.md`. Historical engine build;
  not the final Rust engine.

## How to verify offline (no provider, no key)

1. Pick a battery/tasks file: it contains each task's prompt and its
   proven ideal, so the correct answer is checkable without trusting
   the scored rows.
2. Pick the model's JSONL: compare `reply_verbatim`/`answer` against
   the ideal, or read the scored fields (`verdict`, `content_score`,
   `form_score`, `content_error_rate`). Strict = verdict 1 (exact
   proven ideal); content-perfect = content error 0.
3. Count only scored rows: rows with provider errors / null verdict
   are evidence of an interrupted run, never zeros. Empty replies that
   were scored 0 are labelled as such in the leaderboard.
4. To rescore Muse answers against the battery:
   `python3 runs/muse_score.py` (defaults to the shipped battery,
   answers and results paths; already-scored ids are skipped).
   **Copy the results file first** — the scorer appends.
   Likewise `python3 runs/final_rust_battery.py batch <copy-of-jsonl>`
   batch-rescores a final-Rust JSONL **by appending** to it; always run
   it on a copy, never on the shipped raw evidence.

## How to rerun live (your own provider access)

The runners are the original measurement scripts, shipped for
transparency. They are **not turnkey** and contain **no credentials**:

- They call local provider helper scripts under
  `~/workspace/custom-connectors/custom.<provider>/bin/` (TokenRouter,
  OpenMinds, Gemini) and a locally built Rust CLI
  (`rust/target/release/symbol-engine` or `rust/target/debug/symbol-engine`,
  depending on the script). Adapt `HELPER`/`BIN`/`ROOT` paths and supply
  your own provider key through your own helper; never commit a key.
- Entry points: `final_rust_battery.py prep|batch <file>|<model>`,
  `noise_ladder_20261218.py prep|deepseek|score-muse`,
  `distort_ladder_20261218.py prep|deepseek|score-muse`,
  `sol_noise_read_20261218.py noise|read`,
  `gemini_measure_20261218.py prep|run`.
- The DeepSeek READ runners are legacy Python-engine scripts: they need
  `engine/` plus `runs/mercury_larger_rebuild8_run.py` and
  `research/shortcut_variant.py` (both shipped for that reason).
- Runners are append-only and resumable: valid scored rows are skipped
  on rerun. To measure fresh, point outputs at new filenames instead of
  overwriting shipped evidence. Respect provider rate limits: a 429 is
  a hard stop, and partial runs must be reported as partial.
- Identity caveat: relay/free-route results measure model + relay as
  the provider claims the identity; see the leaderboard header notes.

## Integrity rules

- Raw rows are never edited after the fact; corrections arrive as new
  rescored files (e.g. `deepseek-read-rescored-20261218.jsonl`) with the
  old score preserved beside the new one.
- Every headline number must be recountable from these files; a number
  that cannot be recounted does not ship.
