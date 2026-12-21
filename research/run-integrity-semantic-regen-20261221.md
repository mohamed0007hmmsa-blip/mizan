# Run-file integrity + semantic regeneration — 2026-12-21

Local iteration only: no publish/push, no model/API calls, historical
run/task files not modified. It closes (for future batteries) or
measurably narrows (for historical files) the two gaps named by
`research/independent-reproduction-20261221.md`:

1. 12 semantic tasks not regenerable from the task file alone
   (generation inputs not saved).
2. A consistent reply+score edit inside a run file undetectable
   (run files had no integrity seal).

## What the existing seals actually covered (verified from files)

4 seal files exist (`research/integrity-seal-*.json`, sequences 1–4).
The heavyweight publish seal binds battery + whole Lean ruler + raw
records + report + README section, so it was only ever made for 2
runs: its `raw_records` cover **3 of the 32** `runs/*.jsonl` files
(current-retest Sol, current-retest DeepSeek, Sol all-branches).
The other 29 run files had no seal of any kind — that is why a
consistent edit was undetectable.

Current verification state of the latest seals, re-run this round:
both **fail** (`verify` exit 1) because `lean/BayesSelect.lean`
changed after sealing (bayes wiring round): lean_ruler 53/54 files
match in each of seq3/seq4. Their other categories still match
exactly: task_generation 1/1, raw_records 2/2 (seq3) and 1/1 (seq4),
published_results 1/1. So the sealed run bytes are unchanged; the
ruler moved, which is exactly what a chained reseal in the next
evidence packet must record. (seq1 additionally has raw_records 1/2:
the DeepSeek probe row was appended after it; seq2 was superseded
when `lean/Master.lean` changed.)

## Gap 2 — per-run-file seals (reusing the seal machinery)

`tools/integrity_seal.py` gained a lightweight per-file seal built on
the same canonical-JSON / SHA-256 / Merkle primitives and the same
per-row digest derivation as `raw_records`:

- `seal-run --file F --kind at-write|post-hoc --out S` binds the
  file's exact bytes, every row digest, a Merkle root over rows, and
  an order-binding hash chain over the rows. Sealing a truncated or
  non-JSONL file fails closed (SealError), never seals silently.
- `verify-run --file F [--seal S]`: exit 0 = `sealed-verified`,
  exit 3 = `legacy-unsealed` (no seal: labelled, no digest claim,
  never passes as sealed), exit 1 = tamper/invalid.
- `seal-manifest` / `verify-manifest` bind many per-file seals in
  one manifest and report uncovered files as legacy (exit 3).
- `kind` is inside the sealed body: `at-write` (sealed when the run
  finished) vs `post-hoc` (sealed later over historical bytes;
  proves unchanged-since-that-date only, never honesty at write).
  Relabelling post-hoc as at-write without recomputing the seal
  digest is detected.

Applied post-hoc to history, honestly labelled:
`research/run-seals-posthoc-20261221.json` (file sha256
`7630ce3058d4a02b90a29655cd1cd28b6e06fe11b5a2fa90b4d4ec82c6b04200`,
manifest_sha256
`9ef2aa1e0c4be22a875f49e13722b3b4962201d110370dee80febb0297fb993b`)
covers **32/32** `runs/*.jsonl` files, **1,228 rows**, 619 of them
with a verbatim reply, all 32 entries `kind: post-hoc`.
`verify-manifest --glob 'runs/*.jsonl'` exit 0, uncovered legacy
files: 0. This proves those bytes are unchanged since 2026-12-21.
It does **not** prove they were honest when written, and no
historical file was rewritten to fake an at-write seal.

Remaining wiring, stated: the runner scripts do not yet auto-seal
at finish; the rule is recorded in `runs/README.md` (seal-run
--kind at-write when a run finishes). Until a runner does it
automatically, a future run that forgets the step is legacy-unsealed
and will be reported as such — visible, not silent.

## Gap 1 — semantic_spec saved in the task file

The 3 battery builders that create semantic tasks
(`runs/final_rust_battery.py`, `runs/retest_current_20261220.py`,
`runs/gemini_measure_20261218.py`) now save `semantic_spec`
(`{"kind":"arithmetic","a":…,"b":…,"op":…}` /
`{"kind":"glyph","ch":…}` / `{"kind":"word","word":…}`) in the task
file. The spec is engine-private file data; it is never inserted
into the model-visible prompt.

Proof the prompt did not change: a fresh battery built with the
updated retest builder into `/tmp` (the sealed battery file was not
overwritten) has prompts byte-identical to the saved
current-retest battery for **30/30 tasks**, semantic 3/3;
`semantic_spec` appears in 0/30 prompts; no `TASK `/`SEED ` leak.
Regenerating the 3 fresh semantic tasks from the saved spec alone
(`tools/independent_reproduction.py`, now spec-aware): **3/3**
regenerated, ideal identical 3/3, prompt identical 3/3, answer_text
identical 3/3.

Historical batteries are untouched: their 12 semantic tasks still
have no saved spec and still report
`non-regenerable-from-task-file`. The gap is closed for future
batteries, and remains exactly as labelled for history — not
retro-faked by copying inputs out of the runner scripts into old
task files (that would rewrite sealed evidence).

Spec validation fails closed: unknown kind, missing field, extra
field, unsupported op (engine supports only `+ - *`), bool-as-int,
and empty ch/word are all `refused-by-current-gate` (7/7 cases in
tests); a wrong-but-valid spec (a=48 instead of 47) regenerates a
different task and is flagged ideal/prompt mismatch, not a pass.

## Refutations — attacks on the new mechanism

Detected (unit tests in `tools/test_integrity_seal.py`, 7 new
run-seal tests; CLI demo on a `/tmp` copy of
`read-sol-20261218.jsonl`, verify exit 1):

1. Consistent reply+score edit (reply, verdict, content error all
   rewritten together) — detected.
2. Row deletion — detected.
3. Row reordering — detected (hash chain + row list).
4. Row insertion and row duplication — detected.
5. Truncated file vs seal — detected; sealing a truncated file —
   refused.
6. Seal-file tampering without recomputing digests (kind relabel
   post-hoc→at-write, row digest edit, row_count edit, path edit) —
   detected; a seal presented for a different file — detected.
7. Legacy unsealed file presented for verification — classified
   `legacy-unsealed`, exit 3, never `sealed-verified`.
8. Manifest tampering (entry bytes, manifest file_count) and
   duplicate-path manifest construction — detected/refused.
9. Semantic regeneration with wrong inputs — mismatch flagged;
   missing inputs — labelled non-regenerable; invalid inputs —
   refused (above).

**Open boundary, not overclaimed:** an attacker who rewrites BOTH
the run file and its seal, recomputing every digest, passes this
tool. That is pinned by an explicit test
(`test_rewriting_both_file_and_seal_is_open_boundary`) so the claim
can never silently grow. Detection of that attack requires an
external anchor for `seal_sha256` / `manifest_sha256` recorded
before the tampering (publish evidence packet, public commit,
transparency log). The manifest digest above is the value a future
publish must anchor; until it is published, the post-hoc manifest
is tamper-evident only against someone who cannot also rewrite the
manifest.

## Re-run of independent reproduction (exact counts)

Full harness re-run (exit 0, ~90 s): regeneration and re-scoring
sections **identical** to the saved
`research/independent-reproduction-20261221.json` — 393/406 tasks
regenerated, 1 refused by current gate, 12 semantic
non-regenerable (historical, unchanged), unexplained discrepancies
0. The only output change is the tamper section: **9/9 detected**
(was 7/7), adding consistent-reply+score-edit-vs-run-seal and
legacy-not-presented-as-sealed. New harness output sha256
`566265ac0e6e77d552153a46520520d3e77c2606d7d9ce94cdffb296dfd3f5f3`
(saved file remains the 7-test version, sha256 `609da25a…`, as
dated evidence).

## Gates

- `python3 tools/test_integrity_seal.py` — 14/14 pass (7 pre-existing
  incl. publish-gate binding + 7 new run-seal), exit 0.
- `python3 tools/test_independent_reproduction.py` — 12/12 pass
  (10 pre-existing + 2 new semantic-spec), exit 0.
- `python3 tools/check_organization.py` — exit 0, ratchet OK.
- `verify-manifest` over `runs/*.jsonl` — 32/32 files, 1,228 rows,
  0 uncovered, exit 0. `verify-run` on an unsealed file — exit 3
  legacy. CLI consistent-edit demo — exit 1.
- No Rust crate and no Lean file touched, so fmt/clippy/cargo/Lean
  gates do not apply; engine binary unchanged (harness
  binary_sha256 identical to saved run).

## Limits / next publish

- Post-hoc seals prove unchanged-since-2026-12-21 only. At-write
  sealing is available and documented but not yet automatic in
  runners.
- Both-files rewrite needs an external anchor (above).
- Extension task files still do not save ideals (named in the
  reproduction note); unchanged this round.
- `research/publish-evidence-20261221.json` is now staler still
  (bayes/K/difficulty/reproduction + this round). Next publish must
  refresh the evidence packet, chained-reseal seq3/seq4 for the
  BayesSelect ruler change, anchor the post-hoc manifest digest,
  and re-run the claims audit on a quiet tree. No publish attempted
  this round (detached approval unavailable).
