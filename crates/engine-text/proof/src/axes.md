# Proof certificate card — `crates/engine-text/src/axes.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/axes.rs` (4434 lines, 108 functions, 14 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `5925d970d3415aa9bb0fd9240a75954fe2b6f11c64ad3b76b0da6568b11ca3f0`

## Canonical Lean file(s)

- [`lean/AxesCardinality.lean`](../../../../lean/AxesCardinality.lean)
- [`lean/SeedCoverage.lean`](../../../../lean/SeedCoverage.lean)

## Capability covered

Orthogonal axes multiply; coverage.

## Explicit gap / refutation boundary

Concrete axis feasibility/rendering tested.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-text
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
