# Proof certificate card — `crates/engine-complexity/src/complexity.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/complexity.rs` (6189 lines, 140 functions, 16 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `68d25e15e9648e0357dc8e99efb15103a52efc20a84a5953aa33835e60d603fd`

## Canonical Lean file(s)

- [`lean/ComplexityMechanisms.lean`](../../../../lean/ComplexityMechanisms.lean)
- [`lean/MosaicExplosion.lean`](../../../../lean/MosaicExplosion.lean)

## Capability covered

Complexity mechanism bounds/refutations.

## Explicit gap / refutation boundary

Concrete mechanisms and difficulty empirical.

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
