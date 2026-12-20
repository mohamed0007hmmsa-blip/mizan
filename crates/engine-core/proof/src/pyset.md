# Proof certificate card — `crates/engine-core/src/pyset.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/pyset.rs` (494 lines, 29 functions, 3 inline tests at snapshot)
- **Crate:** `engine-core`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `915f9c3f43807f36bc20c6139b20b2397abbcad01e882853443b1dfd3a94346e`

## Canonical Lean file(s)

- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)

## Capability covered

Distinctness consequences.

## Explicit gap / refutation boundary

CPython set-order equivalence is tested, not Lean-proven.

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
