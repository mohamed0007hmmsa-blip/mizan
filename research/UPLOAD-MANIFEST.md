# Mizan — research + runs upload manifest (staging list)

Status: **uploaded 2026-12-18.** Update 2026-12-26: every `.py` row below was archived out of the shipped tree (29 Python files total, SHA-256 manifest in the archive, preserving paths); the evidence JSONL/JSON/log files stay in `runs/` and `research/`, living runner rules survive in `crates/mizan-runner-core`, and the byte totals below are the historical 2026-12-18 selection, not current tree contents.

Original status: **uploaded 2026-12-18.** Prepared 2026-12-18 from `~/workspace/symbol-intelligence-2`. This manifest lists exactly which `research/` and `runs/` files are selected as claim-verifying evidence for the GitHub upload, with byte sizes read from disk. The manifest itself is not counted in the evidence totals below.

## Inventory (before selection)

- `research/`: 131 top-level entries (125 files + 6 directories); 431 files recursively, 5,147,768 bytes recursively.
- `runs/`: 158 top-level entries (155 files + 3 directories); 173 files recursively, 20,443,320 bytes recursively. (Counts are before creating this manifest and `runs/README.md`.)

## Selection principle

Ship what verifies a stated claim: the claim documents themselves, plus the raw batteries/prompts/verbatim replies/scored rows/logs/runners behind the leaderboard and final-benchmark numbers. Exclude caches, backups, debate drafts, superseded round artifacts, duplicate shards, and runs that no shipped claim cites. Partial runs (Astra, Gemini) ship labelled partial, with their provider-error logs.

## Secret scan (selected files, 2026-12-18)

Scanned all 55 selected evidence files for: `sk-` tokens, `api_key`/`apikey` assignment values, `Bearer <value>`, Google `AIza…` keys, GitHub `ghp_/github_pat_` tokens, AWS `AKIA…`, Slack `xox…`, private-key headers, token/secret/password assignment values, Authorization header values, and `?key=`/`?api_key=`/`?token=` URL parameters.

**Result: 0 secret-pattern hits. No selected file is secret-bearing; none had to be excluded for secrets.** Two descriptive keyword mentions exist in `research/loop-log.md` (line 4678 "credential path"; line 5670 "Bearer" as an auth scheme name) — neither carries a value. Runner scripts reference local provider helper paths only; no key material is in the selection. Re-run a dedicated scanner (e.g. gitleaks) over the final upload tree before publishing, since this scan covers only the patterns above and only this selection. Note: `runs/final-rust-astra.log` contains provider quota/balance text (not a credential); keep or redact at upload time by owner decision.

## Research — claim documents — 8 files, 475,057 bytes

| File | Bytes | Purpose |
|---|---:|---|
| `research/quality-certificate.md` | 5,024 | Quality certificate: what is Lean-proven (unbounded model), Kani-bounded, fuzz/property-tested, with exact counts and stated limits. |
| `research/verification-matrix.md` | 6,586 | Verification matrix mapping each criterion to Lean / Kani / tested evidence and the explicit unproven boundary (incl. hH, float boundary). |
| `research/leaderboard-20261218.md` | 4,714 | Leaderboard by capability track for Sol, Astra (partial), DeepSeek, Muse, Gemini (partial); source of the headline 2026-12-18 numbers and their caveats. |
| `research/final-benchmark-evaluation.md` | 8,770 | Final historical benchmark evaluation (2026-12-11, rebuild-8): ranking, transfer verdict, external comparison, limits. Its cited raw runs are selected below. |
| `research/loop-log.md` | 422,629 | Full process/decision/incident log; provenance for design changes, fairness fixes, measurement rounds and disclosed incidents behind the claims. |
| `research/pcg-irt-concepts-20261218.md` | 4,213 | PCG/IRT concepts mapped to concrete Mizan features/proofs, with honest limits (no fitted IRT model yet). |
| `research/custom-question-format.md` | 12,259 | Custom-question input format spec (single/multi-part answers, leak rule, validation) backing the custom-question track. |
| `research/shortcut_variant.py` | 10,862 | Legacy dependency of the DeepSeek READ runner chain (shortcut-removed variant builder imported by runs/mercury_larger_rebuild8_run.py); reference implementation, not the engine. |

## Runs — final Rust battery (30 tasks) — 8 files, 1,317,239 bytes

| File | Bytes | Purpose |
|---|---:|---|
| `runs/final-rust-battery-20261218.json` | 408,530 | The identical 30-task battery (prompts + proven ideals) given to Sol/Astra/DeepSeek; enables offline rescoring. |
| `runs/final-rust-sol-20261218.jsonl` | 375,013 | Sol raw replies + streaming/batch scored rows (60 rows incl. duplicate scored rows noted in leaderboard). |
| `runs/final-rust-sol.log` | 933 | Sol per-task verdict log (30 tasks, DONE). |
| `runs/final-rust-astra-20261218.jsonl` | 137,414 | Astra raw replies + scored/error rows; PARTIAL run (quota stopped after 13/30 scored). |
| `runs/final-rust-astra.log` | 18,360 | Astra log incl. provider quota (403) error text evidencing why the run is partial. Contains provider balance text, no credential. |
| `runs/final-rust-deepseek1214-20261218.jsonl` | 360,958 | DeepSeek 1214 raw replies + scored rows (91 rows incl. retries/duplicates collapsed in leaderboard). |
| `runs/final-rust-deepseek1214.log` | 1,624 | DeepSeek per-task verdict log incl. HTTP 524 retry rows. |
| `runs/final_rust_battery.py` | 14,407 | Battery builder + runner + batch rescorer (prep | batch <file> | <model>); also imported by muse_score.py and gemini_measure_20261218.py. |

## Runs — noise / multilingual ladder (40 tasks) — 9 files, 172,229 bytes

| File | Bytes | Purpose |
|---|---:|---|
| `runs/noise-ladder-tasks-20261218.json` | 29,279 | 40 noise-ladder tasks (L1-L4, seeds/params/prompts) shared by Muse/DeepSeek/Sol. |
| `runs/noise-ladder-prompts-20261218.jsonl` | 23,254 | Prompts-only view of the 40 tasks as presented for in-agent answering. |
| `runs/noise-ladder-muse-answers-20261218.jsonl` | 1,846 | Muse raw answers (in-agent; contamination caveat in leaderboard). |
| `runs/noise-ladder-muse-20261218.jsonl` | 13,296 | Muse scored rows (37/40 strict). |
| `runs/noise-ladder-deepseek1214-20261218.jsonl` | 27,179 | DeepSeek 1214 raw answers + scored rows (37/40 strict). |
| `runs/noise-ladder-sol-20261218.jsonl` | 62,831 | Sol raw answers + scored rows (32/40 strict). |
| `runs/noise_ladder_20261218.py` | 7,354 | Ladder builder/runner/scorer (prep | deepseek | score-muse). |
| `runs/noise-ladder-deepseek.log` | 1,132 | DeepSeek noise-ladder run log. |
| `runs/sol_noise_read_20261218.py` | 6,058 | Sol runner for both the noise ladder (noise) and READ taught-format (read); listed once, serves two groups. |

## Runs — one-letter distortion ladder (30 tasks) — 6 files, 111,603 bytes

| File | Bytes | Purpose |
|---|---:|---|
| `runs/distort-ladder-tasks-20261218.json` | 39,236 | 30 distortion tasks (insert/substitute/chain-insert, seeds/params/prompts) shared by Muse/DeepSeek. |
| `runs/distort-ladder-prompts-20261218.jsonl` | 35,264 | Prompts-only view of the 30 distortion tasks. |
| `runs/distort-ladder-muse-answers-20261218.jsonl` | 1,107 | Muse raw answers (29/30 after disclosed fairness fix). |
| `runs/distort-ladder-muse-20261218.jsonl` | 9,177 | Muse scored rows. |
| `runs/distort-ladder-deepseek1214-20261218.jsonl` | 19,812 | DeepSeek 1214 raw answers + scored rows (23/30; L3 chain misses). |
| `runs/distort_ladder_20261218.py` | 7,007 | Distortion ladder builder/runner/scorer (prep | deepseek | score-muse). |

## Runs — READ direction — 8 files, 342,920 bytes

| File | Bytes | Purpose |
|---|---:|---|
| `runs/read-sol-20261218.jsonl` | 40,077 | Sol READ taught-format raw answers + scored rows (15 tasks, 11/15; leaderboard READ track). |
| `runs/deepseek-read-rescored-20261218.jsonl` | 3,149 | DeepSeek READ semantic-acceptance rescore (16 rows incl. 1 error row): old canonical score vs exact-regeneration correctness/economy. |
| `runs/deepseekv41flash-read-rebuild8-20261218T050707Z.jsonl` | 36,623 | DeepSeek READ raw rows, first segment (3 rows; stopped on error). |
| `runs/deepseekv41flash-read-rebuild8-resume-20261218T052828Z.jsonl` | 10,537 | DeepSeek READ raw rows, resume segment (1 row). |
| `runs/deepseekv41flash-read-rebuild8-resume-20261218T053901Z.jsonl` | 219,785 | DeepSeek READ raw rows, final resume segment (14 rows). Together the 3 segments are the primary READ evidence behind the rescore. |
| `runs/deepseekv41flash_read_run.py` | 3,506 | DeepSeek READ runner (legacy Python engine; seeds 4001-4016). |
| `runs/deepseekv41flash_read_resume_run.py` | 3,633 | DeepSeek READ resume runner. |
| `runs/mercury_larger_rebuild8_run.py` | 25,610 | Shared legacy driver imported by the DeepSeek READ runners (call/scoring helpers); requires engine/ + research/shortcut_variant.py. |

## Runs — Muse battery (30 tasks) — 5 files, 598,056 bytes

| File | Bytes | Purpose |
|---|---:|---|
| `runs/muse-battery-20261218.json` | 413,507 | Muse 30-task battery (fresh seeds; prompts + proven ideals) for offline rescoring. |
| `runs/muse-prompts-20261218.jsonl` | 45,593 | Prompts-only view as presented in-agent. |
| `runs/muse-answers.jsonl` | 124,658 | Muse combined raw answers (30 rows). The 6 muse-answers-part*.jsonl files are exact duplicates by id and are excluded. |
| `runs/muse-results-20261218.jsonl` | 9,169 | Muse scored rows (30). |
| `runs/muse_score.py` | 5,129 | Offline streaming scorer for Muse answers against the battery (resumable; appends to results file). |

## Runs — Gemini partial — 4 files, 462,771 bytes

| File | Bytes | Purpose |
|---|---:|---|
| `runs/gemini-spatial-battery-20261218.json` | 428,239 | Gemini spatial battery: same families/sizes as final-Rust 30, fresh seeds (+81000), stratified order. |
| `runs/gemini-spatial-20261218.jsonl` | 23,326 | Gemini raw replies + scored/error rows (30 rows; only 8 scored, PARTIAL — quota/503/429). |
| `runs/gemini-measure-20261218.log` | 1,861 | Gemini log evidencing 503/429 provider errors and the rate-limit stop (22 unscored). |
| `runs/gemini_measure_20261218.py` | 9,345 | Gemini runner (prep | run); imports final_rust_battery.py + noise_ladder_20261218.py. Noise ladder was not reached. |

## Runs — final-benchmark raw evidence (2026-12-11, rebuild-8) — 7 files, 1,260,312 bytes

| File | Bytes | Purpose |
|---|---:|---|
| `runs/transfer-phase2-groq-20261210T030204.jsonl` | 458,977 | Round 1 transfer raw rows via Groq route (48 rows), cited in final-benchmark-evaluation.md. |
| `runs/transfer-phase2-inception-20261210T030204.jsonl` | 70,488 | Round 1 transfer raw rows via Inception route (12 rows), cited in final-benchmark-evaluation.md. |
| `runs/transfer-phase2-groq-20261210T184402.jsonl` | 452,700 | Repeat-round transfer raw rows via Groq route (48 rows), cited in final-benchmark-evaluation.md. |
| `runs/transfer-phase2-inception-20261210T184402.jsonl` | 72,049 | Repeat-round transfer raw rows via Inception route (12 rows), cited in final-benchmark-evaluation.md. |
| `runs/mercury-rebuilt-REBUILD8-20261210.jsonl` | 34,168 | Mercury independent rebuild-8 run (4 confirmed tasks), cited in final-benchmark-evaluation.md. |
| `runs/transfer-20b-stabilize-groq-20261211T084031.jsonl` | 159,704 | gpt-oss-20b stabilization diagnostic raw rows (9 rows) behind its exclusion from the final ranking. |
| `runs/transfer-20b-stabilize-pass2-groq-20261211T092148.jsonl` | 12,226 | gpt-oss-20b stabilization pass-2 raw rows (4 rows). |

## Staging documents created with this selection

| File | Bytes | Purpose |
|---|---:|---|
| `runs/README.md` | 5,533 | Explains the raw evidence groups, offline verification, and live-rerun requirements/caveats. |
| `research/UPLOAD-MANIFEST.md` | (this file) | This staging list; size excluded from totals to avoid self-reference. |

## Totals

- Research evidence: **8 files, 475,057 bytes**.
- Runs evidence: **47 files, 4,265,130 bytes**.
- Evidence total: **55 files, 4,740,187 bytes**.
- Plus `runs/README.md` (5,533 bytes): **56 files, 4,745,720 bytes**, excluding this manifest itself.

## Excluded (not selected, with reasons)

- `__pycache__/` in both directories (research 4 files / 77,150 bytes; runs 10 files / 146,242 bytes) — build cache.
- Backup candidates/scans: `research/backup-*`, `research/backup_scan_round8.py` (7 files) — superseded working artifacts.
- Debate material: `research/debate/` (15 files), `research/debate-log.md` — internal drafts; conclusions that matter are in `loop-log.md` / claim documents.
- Superseded round artifacts in `research/`: `live-run-preparation*.md` (7 files, 525,356 bytes), `prompts-round*.json` (6), `verify-round*` (13), `shortcut-*` audit JSON/logs (39), `reverify*` (4), `build_prep_round*.py`, `final-benchmark-evaluation-draft.md` (draft of the shipped final), and the remaining design/red/blue-team working notes not cited by a shipped claim.
- `research/proof-verification/` (255 files, 1,607,135 bytes), `research/proof-red/`, `research/chunks/`, `research/readers/` — working corpora; the Lean proof corpus ships (or not) as its own upload decision, not as research evidence here.
- Runs no shipped claim cites, including the largest files: generality (Astra/DeepSeek, ~1.5-1.7 MB each), multicap, maxcap, irregular/symbol-format, gpt-oss/Mercury/GLM exploratory runs, and their runner scripts — historical exploration, not evidence for the leaderboard/final-benchmark numbers. If a future claim cites them, add them by name with a fresh secret scan.
- `runs/muse-answers-part1..6.jsonl` (6 files, 124,611 bytes) — exact duplicates by id of shipped `runs/muse-answers.jsonl` (verified 30/30 identical rows).
- `runs/archive-flawed-prompt/` (6 files) — flawed-prompt archive, excluded by design; `runs/frozen-transfer-phase2/` (2 files) — superseded by the cited transfer raw files.
- Logs other than the small selected evidence logs (final-Rust x3, noise-DeepSeek, Gemini): excluded as bulk diagnostics.
- Any secret-bearing file: none found in the selection (see scan above); credentials/keys are never part of the upload.

## Caveats that travel with this evidence

- Astra (13/30) and Gemini (8/30) are partial; provider-error tasks were never scored.
- Sol/Astra/DeepSeek/Gemini identities are as the relay/free route claims; relay routes may inject hidden instructions, so those rows measure model + relay.
- Muse was measured in-agent (possible context contamination), not API-isolated.
- `final-benchmark-evaluation.md` and its raw files are the historical rebuild-8 engine (2026-12-11), not the final Rust engine.
- Runners reference local helper/binary paths and need the user's own provider access to rerun live; offline verification from batteries + verbatim replies needs no key. See `runs/README.md`.
