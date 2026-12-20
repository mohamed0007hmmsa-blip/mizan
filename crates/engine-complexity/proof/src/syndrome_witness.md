# Proof certificate card — `crates/engine-complexity/src/syndrome_witness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/syndrome_witness.rs` (1891 lines, 72 functions, 18 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `15ad52a0751314c1e2c3a05f9260759ed18e376d4a3314eeed059cca97d61de8`

## Canonical Lean file(s)

- [`lean/SyndromeWitness.lean`](../../../../lean/SyndromeWitness.lean)

## Capability covered

Triangular uniqueness and syndrome decoding radius.

## Explicit gap / refutation boundary

Lean Int vs Rust prime field; presentation difficulty empirical.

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
