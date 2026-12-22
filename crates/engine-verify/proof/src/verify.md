# Proof certificate card — `crates/engine-verify/src/verify.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/src/verify.rs` (1748 lines, 48 functions, 10 inline tests at snapshot)
- **Crate:** `engine-verify`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `6294c837a748d0d4985d4a406e93e7125c4b7b330b621d6cc852081d62baf8a0`

## Canonical Lean file(s)

- [`lean/EngineVerification.lean`](../../../../lean/EngineVerification.lean)
- [`lean/EvaluationSoundness.lean`](../../../../lean/EvaluationSoundness.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Verdict/content/form and parser models; declared line-whitespace equivalence (blank lines/edge whitespace = form defect, not verdict zero, 2026-12-21).

## Explicit gap / refutation boundary

f64/string/Rust control flow correspondence tested; concrete whitespace normalization tested, abstract equivalence invariance modelled in FairnessArchitecture.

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
