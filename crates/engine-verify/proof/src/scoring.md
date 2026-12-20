# Proof certificate card — `crates/engine-verify/src/scoring.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/src/scoring.rs` (1962 lines, 54 functions, 19 inline tests at snapshot)
- **Crate:** `engine-verify`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `3627f1bac87abcbf00079247d7576167b26d2ea0a5dc37bfcd8bef7952e966f3`

## Canonical Lean file(s)

- [`lean/EvaluationSoundness.lean`](../../../../lean/EvaluationSoundness.lean)
- [`lean/ConfigurableScoring.lean`](../../../../lean/ConfigurableScoring.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)

## Capability covered

Fixed verdict and configurable relative scoring.

## Explicit gap / refutation boundary

f64 arithmetic and profile parsing tested.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-verify
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
