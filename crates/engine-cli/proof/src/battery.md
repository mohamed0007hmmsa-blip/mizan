# Proof certificate card — `crates/engine-cli/src/battery.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/battery.rs` (3697 lines, 80 functions, 36 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `4c74d52570a8a1180846ca35a972603f84350bfed36bad9748df593dbed383dd`

## Canonical Lean file(s)

- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/Leaderboard.lean`](../../../../lean/Leaderboard.lean)

## Capability covered

Distinct battery/admission/track separation; mandatory shortcut-gate admission accounting with gate-rejection cache (2026-12-21).

## Explicit gap / refutation boundary

CLI orchestration/provider behavior tested; gate bounds named baselines only.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
