# runs/ — raw measurement evidence

This directory holds the **raw evidence** behind the numbers in
`research/leaderboard-20261218.md` and
`research/final-benchmark-evaluation.md`: the exact task batteries,
the prompts as presented, the models' verbatim replies, the scored
rows, and the small run logs. The runner scripts that produced
them were archived 2026-12-26 outside the shipped tree with a
SHA-256 manifest; evidence files stay here and living runner
rules survive in `crates/mizan-runner-core`.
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
4. Rescoring Muse answers against the battery used the archived
   `muse_score.py` / `final_rust_battery.py batch` scripts (removed
   from the shipped tree 2026-12-26; see the archive manifest).
   They append through the at-write auto-seal, so never run them
   on the shipped raw evidence — copy first, use a new results
   filename, or post-hoc seal the copy so appends chain as an
   explicit mixed seal. The pure scoring rules they used are in
   `crates/mizan-runner-core`.

## How to rerun live (your own provider access)

The runners were the original measurement scripts, shipped for
transparency until 2026-12-26, when all Python was archived out
of the tree (SHA-256 manifest in the archive; evidence stays).
They are **not turnkey** and contain **no credentials**:

- They call local provider helper scripts under
  `~/workspace/custom-connectors/custom.<provider>/bin/` (TokenRouter,
  OpenMinds, Gemini) and a locally built Rust CLI
  (`rust/target/release/symbol-engine` or `rust/target/debug/symbol-engine`,
  depending on the script). Adapt `HELPER`/`BIN`/`ROOT` paths and supply
  your own provider key through your own helper; never commit a key.
- Archived entry points: `final_rust_battery.py prep|batch <file>|<model>`,
  `noise_ladder_20261218.py prep|deepseek|score-muse`,
  `distort_ladder_20261218.py prep|deepseek|score-muse`,
  `sol_noise_read_20261218.py noise|read`,
  `gemini_measure_20261218.py prep|run`.
- The DeepSeek READ runners are legacy Python-engine scripts: they
  needed `engine/` plus the archived `mercury_larger_rebuild8_run.py`
  and `shortcut_variant.py`.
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
- Run files are auto-sealed at write time (2026-12-21): every runner
  appends rows only through `append_sealed_row` in
  the Rust seal (`crates/mizan-seal-incident`, bin `integrity_seal`;
  prep prompt files through
  `write_sealed_rows`), which fsyncs each row -- provider-error rows
  included, no-data stays no-data -- then atomically replaces the
  sidecar seal `<file>.seal.json` over the whole file, under a file
  lock so concurrent writers serialize. `verify-run --file F`
  discovers the sidecar: exit 0 `sealed-verified`, exit 3
  `legacy-unsealed` (no seal, never passes as sealed), exit 4
  `sealed-prefix-plus-unsealed-tail` (crash between row write and
  seal update; the tail is labelled, never adopted), exit 1
  tamper/failure. Appending after a tamper, after seal deletion, or
  onto an unsealed tail is refused without modifying the file.
  Provenance is per segment inside the seal: appending to a legacy
  unsealed file is refused (old rows are never retroactively
  labelled at-write); explicitly post-hoc seal it first
  (`seal-run --kind post-hoc --out <file>.seal.json`) and appends
  then chain as `kind: mixed` -- old segment `post-hoc`, new rows
  `at-write`. That is the resume path for the shipped Sol
  all-branches file. `research/run-seals-posthoc-20261221.json` is a
  post-hoc manifest over all 32 shipped `runs/*.jsonl` files (1,228
  rows): it proves those bytes are unchanged since 2026-12-21, not
  that they were honest when written. At-write sealing likewise
  proves unchanged-since-sealed, not honest-when-composed. Rewriting
  a run file together with its seal is undetectable without an
  external anchor for the seal digest (publish evidence packet).
- Semantic tasks in batteries built after 2026-12-21 save
  `semantic_spec` (kind + a/b/op, ch, or word) in the task file so
  they regenerate from saved artifacts alone. The spec is
  engine-private file data and never appears in the model-visible
  prompt. The 12 semantic tasks in the 2026-12-18/20 batteries have
  no saved spec and stay labelled non-regenerable from the task file
  (their ideals are saved, so re-scoring still reproduces).
- Extension tasks in batteries built after 2026-12-21 save `ideal`,
  `ideal_sha256`, `prompt_sha256`, and `extension_spec`
  (extension/seed/params) in the task file; READ tasks save
  `canonical_description` (+ sha256) and `read_spec`
  (family/size/seed) — the canonical description is a reference, not
  a unique ideal. These are engine-private file data, never in the
  model-visible prompt, so a third party can prove the regenerated
  ideal is the scored one. Historical extension/READ task files
  (Sol waves, noise/distort ladders) save no ideal and stay labelled
  ideal-not-saved by the Rust `independent_reproduction` bin
  (`crates/mizan-small-tools`); they are
  not back-filled.
- Distort seed policy `advance-1000-recorded-v1` (2026-12-21):
  a `noise-distort-letter` seed that cannot issue (ineligible
  dataset entry — 98/1638 multiplication questions have one
  eligible word — certificate refusal, or worked-example leak
  refusal) advances by a fixed +1000 step, same mode/languages,
  and the task file saves `seed_selection` {policy,
  requested_seed, skipped: [{seed, refusal_class, reason}]}.
  Skips are never silent and unknown errors fail closed; the
  certificate gate is never weakened to make a seed issue, and
  the pool is not filtered (that would change every seed's
  entry and break regeneration). Applied in
  the archived distort ladder and Sol all-branches writer; the
  policy itself now lives in `crates/mizan-runner-core`.
  Known bias, disclosed in
  `research/distort-seed-policy-20261221.md`: multiplication
  entries never enter the distort branch, and reseeds from that
  block land in the sequence block.
