# Extension ideal/spec saving — 2026-12-21

Local iteration only: no publish/push, no model/provider calls.
Historical task/run files are not modified by this round.

## Gap verified from files/code (before any edit)

The gap named in `research/independent-reproduction-20261221.md`
("Extension task files do not save ideals") and left open in
`research/run-integrity-semantic-regen-20261221.md` still exists.
Counted directly from the saved task files:

| task file | tasks | `ideal` saved | `ideal_sha256` | `prompt_sha256` (all correct) | extension/seed/params saved |
|---|---|---|---|---|---|
| sol-all-branches wave1 | 108 (96 extension + 12 READ) | 0 | 0 | 108/108 | 108/108 |
| sol-all-branches wave2 | 108 (96 extension + 12 READ) | 0 | 0 | 108/108 | 108/108 |
| sol-all-branches (writer's live file, byte-identical to wave2) | 108 | 0 | 0 | 108/108 | 108/108 |
| noise-ladder | 40 | 0 | 0 | 0 | 40/40 |
| distort-ladder | 30 | 0 | 0 | 0 | 30/30 |

So the generation spec (extension + seed + params; family/size/seed
for READ) was already saved, but the ideal was not: a third party
could regenerate a task yet had no saved ideal (or its hash) to
prove the regenerated ideal is the one that was scored. READ tasks
likewise save no canonical description. No saved prompt in these
5 files contains a `TASK <id>` / `SEED <n>` leak (0/394).

Writers affected (the only `extension gen` task-file writers in
`runs/`): `runs/sol_all_branches_20261220.py` (8 extension branches
+ READ), `runs/noise_ladder_20261218.py` (noise-channel,
mixed-language), `runs/distort_ladder_20261218.py`
(noise-distort-letter). Each already receives `g["ideal"]` from the
engine and uses it for the synthetic scorer check, then discards it.

## Plan

1. Writers save, per extension task: `ideal`, `ideal_sha256`,
   `prompt_sha256` (ladders lacked it), and an explicit
   `extension_spec` {extension, seed, params} mirroring the flat
   fields; ladders also save unique/certificate/checker/
   answer_domain/equivalence like the Sol writer already does.
   READ tasks save `canonical_description` (+ sha256) and
   `read_spec` {family, size, seed} — canonical description is a
   reference, not a unique ideal: READ equivalence stays
   any-description-regenerating-drawing.
2. `tools/independent_reproduction.py` verifies saved ideal/hash/
   spec when present; a task without a saved ideal is labelled
   ideal-not-saved (never counted as ideal-checked), a task without
   spec fields is non-regenerable-from-task-file, and an
   inconsistent spec/hash fails closed.
3. Historical files untouched: their ideals remain not-saved and
   labelled as such; nothing is back-filled into sealed evidence.
4. Tests + attacks: tampered ideal, tampered spec, tampered hash,
   missing fields, prompt leak check.

## What changed

- `runs/sol_all_branches_20261220.py`: extension tasks now save
  `ideal`, `ideal_sha256`, `extension_spec`; READ tasks save
  `canonical_description`, `canonical_description_sha256`,
  `read_spec`. Prep asserts the engine's returned
  extension/seed/params equal the requested spec, and that no
  `TASK <id>` / `SEED <n>` / saved-field name leaks into any prompt
  (`prompt_sha256` was already saved).
- `runs/noise_ladder_20261218.py`, `runs/distort_ladder_20261218.py`:
  same ideal/hash/spec fields, plus `prompt_sha256`, `unique`,
  `certificate_method`, `checker_id`, `answer_domain`, `equivalence`
  (which the Sol writer already saved), and the same leak asserts.
  Incidental verified bug fixed: both ladders pointed `BIN` at
  `rust/rust/target/debug/symbol-engine` (ROOT is already `rust/`
  since the move into the product tree), a path that does not exist;
  now `target/release/symbol-engine`, like the Sol writer/harness.
- `tools/independent_reproduction.py`: `regen_extension_task` /
  `regen_read_task` verify saved ideal/canonical, hashes, spec
  consistency, and equivalence when present. Missing ideal =
  `ideal_saved: false`, counted as `ideal_not_saved`, never as
  ideal-checked; hash-only saving still identity-checks; missing or
  malformed spec fields = `non-regenerable-from-task-file`;
  inconsistent spec or malformed ideal = `refused-by-current-gate`.
  Two tamper tests added (11 total, was 9).
- `runs/README.md`: rule recorded beside the semantic_spec rule.
- No Rust crate and no Lean file touched; uniqueness/equivalence
  handling unchanged (equivalence is now also compared, never
  redefined).

## Verification (exact counts)

Fresh batteries built into `/tmp` only — historical files never
overwritten (their sha256 are unchanged after this round):

- Sol writer, 1 round (9 branches): prompts byte-identical to
  wave1 for 9/9; extension ideal saved 8/8, READ canonical saved
  1/1, TASK/SEED leaks 0/9. Harness regeneration of the fresh file:
  9/9 regenerated, ideal identical 8/8, canonical identical 1/1,
  prompt identical 9/9, ideal_not_saved 0, mismatches 0.
- Noise ladder `build_tasks()`: 40/40 built, ideal saved 40/40,
  ideal/prompt hashes correct 40/40, leaks 0/40; prompts identical
  to the 2026-12-18 file 0/40 (known wording change, ideals were
  never saved so no historical ideal comparison exists). Harness
  regeneration: 40/40, ideal identical 40/40, prompt identical
  40/40 (against the fresh file), mismatches 0.
- Distort ladder `build_tasks()`: fails at the first task,
  `L1-93100`, refused by the current certificate gate
  (`plain_question` metadata) — the known historical refusal, not
  this change; the writer has no reseed path, so a fresh distort
  battery cannot be built from the 2026-12-18 seeds until seed
  policy is decided. The other 29/30 specs regenerate with ideal
  identity 29/29 when the regenerated ideal is supplied; prompt
  identity vs 2026-12-18 is 0/29 (known wording change).
- Full harness re-run, exit 0, output sha256
  `6b9bbcaadff8fbad3e5434a0a328f6245e51da730ec7d78e4a635b6ad2590814`:
  regeneration/re-scoring counts unchanged (393/406 regenerated,
  1 refused, 12 semantic non-regenerable, 0 unexplained), tamper
  tests 11/11 detected, and historical extension files now report
  ideal_not_saved exactly: wave1 108, wave2 108, noise 40,
  distort 29 regenerated + 1 refused.

## Refutations — attacks on the new mechanism

Detected (4 new tests in `tools/test_independent_reproduction.py`,
16/16 pass; plus harness tamper tests 10–11):

1. Tampered ideal with hash recomputed to match the fake — flagged
   `ideal_identical: false` against the regenerated ideal.
2. Tampered `ideal_sha256` / `prompt_sha256` / equivalence —
   flagged, and listed in summary mismatches.
3. `extension_spec`/`read_spec` disagreeing with the flat fields,
   malformed spec, empty/non-string ideal — refused, fail-closed.
4. Missing ideal (historical shape) — labelled ideal-not-saved,
   `ideal_checked` stays 0; missing extension/seed/params/prompt or
   family — non-regenerable, never guessed or passed.
5. Prompt leak: saved-field names and `TASK `/`SEED ` absent from
   fresh prompts (9/9 Sol round, 40/40 noise; asserted in writers).

Open boundary, not overclaimed: someone who rewrites a task file's
spec, prompt, ideal, and hashes consistently produces a different
self-consistent battery; detecting that needs the same external
anchor as run seals (publish packet / public commit). Saving the
ideal proves regenerated == saved, not that the saved battery is
the one originally presented.

## Gates

- `python3 tools/test_independent_reproduction.py` — 16/16, exit 0.
- `python3 runs/test_sol_all_branches_runner.py` — 4/4, exit 0.
- `python3 tools/test_integrity_seal.py` — 26/26, exit 0.
- `python3 tools/check_organization.py` — exit 0, ratchet OK
  (53 Lean files / 2,650 theorems; 78 Rust files).
- Full independent-reproduction harness — exit 0 (above).
- No Rust/Lean tree touched, so cargo/fmt/clippy/Lean gates do not
  apply; engine binary unchanged.

## Limits / next publish

- Historical extension ideals remain not-saved (286 tasks across
  wave1+wave2+noise+distort, of which 285 regenerated + 1 refused):
  labelled, not back-filled into sealed evidence. The gap is closed
  for future batteries only.
- Distort fresh-build seed policy (above) is undecided.
- `research/publish-evidence-20261221.json` is staler after this
  round (writers, harness, tests, README, this note changed). Next
  publish must refresh the evidence packet covering this round,
  chained-reseal, anchor seal digests, claims audit on a quiet
  tree, live approval, file-by-file readback. No publish attempted.

