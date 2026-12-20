# Proof certificate card — `crates/engine-uniqueness/src/propagate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-uniqueness/src/propagate.rs` (1323 lines, 36 functions, 4 inline tests at snapshot)
- **Crate:** `engine-uniqueness`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `583583a7b340ccea9530113c680c33d3136549452adc4994ea7f2efd45eb5dce`

## Canonical Lean file(s)

- [`lean/Propagation.lean`](../../../../lean/Propagation.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)

## Capability covered

Sound contracting propagation forcing uniqueness.

## Explicit gap / refutation boundary

Every Rust propagator branch not extracted.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-uniqueness
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
