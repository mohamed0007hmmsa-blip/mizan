# At-write auto-sealing wired into run writers — 2026-12-21

Local iteration only: no publish/push, no model/API calls, historical
run/task files not modified. It closes limit (2) of
`research/run-integrity-semantic-regen-20261221.md` ("runners do NOT
auto-seal yet; rule only in runs/README.md"). Limit (1) — rewriting
file + seal together needs an external anchor — remains open and is
pinned by tests, below.

## What changed

One shared helper in `tools/integrity_seal.py`, no copies:

- `append_sealed_row(path, row)` — the only append path for
  measurement rows. Under an exclusive lock on the run file
  (concurrent thread/process writers serialize): verify the existing
  sidecar seal `<file>.seal.json` over the existing bytes, append
  the row, flush + fsync, then atomically replace the sidecar
  (temp file + fsync + `os.replace` + dir fsync) with a fresh seal
  over the whole file. Provider-error rows seal exactly like scored
  rows; no-data stays no-data.
- `write_sealed_rows(path, rows)` — prep prompt files only
  (deterministic regeneration, not evidence): create or overwrite a
  verified at-write file and reseal; overwriting legacy/post-hoc/
  mixed/tampered/partial files is refused.
- Provenance segments inside the sealed body: each segment is
  `{kind, row_start, row_end, chain_head_sha256}` with the boundary
  chain head recomputed at verify. Seal `kind` is `at-write`,
  `post-hoc`, or `mixed` (both segment kinds present; `mixed`
  without explicit segments is refused at build and verify).
  Pre-segment seals (the 2026-12-21 post-hoc manifest) still verify
  as one implicit segment.
- `inspect_run_file` classifies: `sealed-verified`,
  `legacy-unsealed`, `sealed-prefix-plus-unsealed-tail` (seal
  verifies over an exact byte prefix, extra bytes follow), else
  raises (tamper is a failure, not a status). `verify-run --file F`
  now discovers the sidecar automatically; exit codes 0 verified,
  3 legacy, 4 sealed-prefix-plus-unsealed-tail, 1 tamper/failure.

Wired writers — every JSONL writer in `rust/runs/*.py` (12 files,
21 append sites + 2 prep-prompt sites; verified by grep: the only
remaining `"w"` opens are battery/tasks `.json`, not JSONL):

- `sol_all_branches_20261220.py`, `retest_current_20261220.py`
  (append closures), `final_rust_battery.py` (3 streaming + 1 batch
  rescore sites), `gemini_measure_20261218.py`,
  `noise_ladder_20261218.py`, `distort_ladder_20261218.py`,
  `sol_noise_read_20261218.py` (`append_row` helpers; noise/distort
  prep prompts via `write_sealed_rows`), `muse_score.py`
  (4 result sites), and the legacy `deepseekv41flash_read_run.py`
  (2), `deepseekv41flash_read_resume_run.py` (1),
  `mercury_larger_rebuild8_run.py` (1 emit site),
  `mercury_rebuilt_rebuild8_run.py` (3).
- Seal label: rust-relative (`runs/x.jsonl`) inside the tree, bare
  basename outside it (legacy parent `runs/`, temp dirs); the
  exact-byte digest binds content either way.

## Semantics, honestly

- Crash between row fsync and seal replace: old seal over a
  verifiable prefix + labelled unsealed tail (whole-rows or
  partial-line), exit 4, never a false "complete". Appending onto
  that tail is refused — its provenance is unknown, so it is never
  silently adopted as at-write. Recovery is explicit: truncate to
  the sealed prefix, or post-hoc seal the whole file.
- Append after tamper (incl. consistent reply+score edit and
  edited-history resume), after seal deletion, with a corrupt
  sidecar, or to a deleted run file whose seal remains: refused,
  file byte-identical afterwards (asserted in tests).
- Legacy unsealed file: append refused, so old rows are never
  retroactively labelled at-write. The explicit resume path (e.g.
  Sol wave 2 on the shipped file): operator post-hoc seals it first
  (`seal-run --kind post-hoc --out <file>.seal.json`), then appends
  chain as `kind: mixed` — old segment stays `post-hoc`, only new
  rows are `at-write`. No sidecar was created for any shipped file
  this round.
- What at-write proves: rows unchanged since each append was
  sealed, in order, with the stated per-segment provenance. What it
  does not prove: a row was honest when composed, the model
  identity, freshness/non-contamination, or anything about rows
  written before their segment's sealing.

## Refutations — attacks on this implementation

12 new tests in `tools/test_integrity_seal.py` (`AutoSealTests`),
attacks simulated by direct byte manipulation:

Detected/refused (11): crash whole-row tail (labelled partial,
append refused, file unmodified); crash partial-line tail;
append-after-consistent-tamper; seal deletion (legacy again, append
refused, never silently resealed); deleted run file with surviving
seal (refused, not recreated); corrupt sidecar; legacy append
(refused) then mixed chaining after explicit post-hoc seal, with
tamper in either segment detected; segment-boundary forgery with
recomputed `seal_sha256` but stale chain heads; kind/segments
disagreement and segment-less `mixed` refused at build; legacy and
post-hoc prep overwrite refused; CLI exit codes 0/4/1/3 through
sidecar discovery. Concurrent writers: 4 threads × 10 rows + 2
processes × 15 rows = 70/70 rows, all ids present once, final seal
verifies.

Open boundary, pinned (1): rewriting BOTH the run file and its
sidecar seal (recomputing digests, relabelling provenance) passes
locally — `test_rewriting_file_and_sidecar_is_open_boundary`.
Detection still requires an external anchor for `seal_sha256`
recorded before tampering (publish evidence packet / public
commit). This is limit (1) from the previous round, unchanged.

## Simulated fake run (real runner path, stub replies, no API)

Sol all-branches runner with stub `call_model`/`score`, 4 tasks,
max_workers=1: phase 1 wrote 5 rows (2 raw + 2 scored + 1
provider-error 503, verdict null), seal `kind: at-write`, one
segment rows 0–5, inspect `sealed-verified`; resume wrote 4 more
rows (9 total, scored ids t-0..t-3), seal at-write row_count 9,
CLI `verify-run` exit 0; consistent reply tamper then CLI exit 1.

## Gates (exact counts)

- `python3 tools/test_integrity_seal.py` — 26/26 pass (14
  pre-existing + 12 new), exit 0.
- `python3 runs/test_sol_all_branches_runner.py` — 4/4 pass, exit 0
  (provider-stop behavior unchanged; its rows now auto-seal).
- `python3 tools/test_independent_reproduction.py` — 12/12 pass,
  exit 0.
- `verify-manifest` over `runs/*.jsonl` — 32/32 files, 1,228 rows,
  0 uncovered, exit 0 (historical evidence untouched; no sidecars
  or lock files created in `runs/`).
- `python3 tools/check_organization.py` — exit 0, ratchet OK.
- All 12 wired runner files `py_compile` clean; the 8 non-legacy
  runners import cleanly with the helper bound. Legacy
  mercury/deepseek-read scripts were compile-checked only (they
  execute measurement code at import; not run, no model calls).
- No Rust crate and no Lean file touched; fmt/clippy/cargo/Lean
  gates do not apply.

## Limits / next publish

- External anchor still open (above). Next publish must anchor the
  post-hoc manifest digest and, for any auto-sealed run files, their
  sidecar `seal_sha256` values.
- `research/publish-evidence-20261221.json` is staler still (this
  round on top of bayes/K/difficulty/reproduction/integrity); not
  refreshed this round, per instructions. No publish attempted
  (detached GitHub approval unavailable).
- Battery/tasks `.json` prep files still overwrite unsealed
  (deterministic inputs, covered by the publish seal's
  task-generation category, not JSONL row evidence).
- A writer that bypasses the helper (direct file append) produces
  exactly the labelled partial/legacy states above — visible, not
  silent — but nothing can force a future script to use the helper;
  the grep audit for JSONL writers must be re-run when runners are
  added.
