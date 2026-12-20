# Proof certificate card — `crates/engine-complexity/src/levels.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/levels.rs` (311 lines, 13 functions, 5 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `9c6d0bf80019ea73487bbbf9dccae706a5c05e0a7e7e654c4017320023daaa0e`

## Canonical Lean file(s)

- [`lean/AdaptiveDifficulty.lean`](../../../../lean/AdaptiveDifficulty.lean)
- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)

## Capability covered

Ladder bracket/distinctness conditions.

## Explicit gap / refutation boundary

Difficulty calibration empirical.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
