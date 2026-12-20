# Proof certificate card — `crates/engine-core/src/pyrng.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/pyrng.rs` (606 lines, 28 functions, 6 inline tests at snapshot)
- **Crate:** `engine-core`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `2cbb123c5ad95a35ea9afea689fee27d7a9a010b563ffb055c35dc6e342fc21b`

## Canonical Lean file(s)

- [`lean/SeedCoverage.lean`](../../../../lean/SeedCoverage.lean)
- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)

## Capability covered

Seed coverage/distinctness consequences.

## Explicit gap / refutation boundary

CPython bit-exact RNG equivalence is tested, not Lean-proven.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-core
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
