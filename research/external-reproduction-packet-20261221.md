# External reproduction packet — PARTIAL checkpoint (2026-12-21)

Status: PARTIAL, not a completed third-party reproduction. This
packet assembles what an outsider needs and names exactly what is
still missing. No model/provider calls anywhere in it. Numbers
below are from the saved reports named; this round did not rerun
the two harnesses end-to-end (only the proof-map gate and
engine-complexity tests were rerun).

## What an outsider can already run (from a full source tree)

Prerequisites: Rust toolchain (workspace builds `symbol-engine`
from crates/engine-cli), Python 3, Lean 4.36.0 for the proof
corpus. No network, no API keys.

1. Build: `cargo build --release` (binary
   `target/release/symbol-engine`; difficulty calibration and
   independent reproduction both shell out to it).
2. Proof map gate: `python3 tools/check_proof_map.py`
   Expected at this checkpoint: exit 0, 85 segments
   (direct-model=6, partial-model=42, empirical-only=27,
   interface-only=10), 115,054 lines, 3,092 functions,
   710 inline tests, "PROOF MAP OK".
3. Lean corpus: `sh lean/build.sh` and `sh lean/count.sh`.
   Expected at previous round's rerun: 56 files, 2,710 theorems,
   57,255 lines, 2,412 print-axioms lines, zero sorryAx.
4. Independent reproduction: `python3 tools/independent_reproduction.py`
   plus `python3 tools/test_independent_reproduction.py`.
   Saved result (research/independent-reproduction-20261221.md):
   regeneration 394/406 tasks after the distort fix (12 historical
   semantic tasks non-regenerable from task file alone),
   rescoring 425/442 exact + 15 explained + 2 unscorable +
   0 unexplained, tamper 11/11 detected.
5. Difficulty calibration: `python3 tools/difficulty_calibration.py`
   plus `python3 tools/test_difficulty_calibration.py` (5/5).
   Saved result (research/difficulty-calibration-20261221.md):
   mosaic/nested/distort ladders order, noise ladder does not
   order for DeepSeek or Sol, pooled spatial size refuted,
   relational level is a bundle dial (fixed size+symbols+rules
   changes nothing), 48/108 Sol tasks have no declared axis.
   Proposal only; headline ruler unchanged.
6. Run-file seals: `python3 tools/integrity_seal.py verify-manifest
   --manifest research/run-seals-posthoc-20261221.json`
   (32/32 files,
   1,228 rows at sealing). Post-hoc seals prove unchanged-since
   only, never honesty at write.

## What blocks a true third-party reproduction today

- No named published commit contains this tree: publish is
  parked at 11/15 batches, 18/573 files missing from the remote,
  completion needs Mohamed pressing approval cards, then
  file-by-file readback + CI. An outsider cloning the remote
  today does NOT get this code.
- Seal/manifest digests have no external anchor until publish;
  rewriting a run file and its seal together is undetectable
  locally (pinned by test, stated in the harness).
- 12 historical semantic tasks and historical extension ideals
  (0/286 saved at the time) cannot be regenerated from their
  task files; future batteries save semantic_spec / ideal+spec.
- Provider identity and prompt presentation for saved replies
  are taken from the rows; reproduction re-derives scores, it
  cannot re-derive that a named model produced a reply.
- Difficulty calibration is proposal-only with small n; it is
  not a calibrated ruler and must not be cited as one.
- check_organization.py currently FAILS (rerun this round):
  Lean exact-duplicate extra copies 110 vs baseline 106 and
  full re-proof groups 68 vs baseline 66. Pre-existing from
  recent Lean additions, not fixed here; raising the baseline
  without reviewing the duplicates would be dishonest.

## Next steps to complete (in order)

1. Publish completion (Mohamed approval cards) -> named commit,
   readback, CI; anchor seal manifest digest in that commit.
2. Fresh-clone dry run by a clean environment following only
   this packet; record every step that needed undocumented
   local state.
3. Review the 4 extra duplicate copies / 2 extra re-proof
   groups; deduplicate or re-baseline with named justification.
4. Only then claim third-party reproduction, with exact counts.
