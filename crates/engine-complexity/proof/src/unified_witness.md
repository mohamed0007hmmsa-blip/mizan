# Proof certificate card — `crates/engine-complexity/src/unified_witness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/unified_witness.rs` (474 lines, 18 functions, 6 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `f70573b420f994fcdbf0753f1e7d187531d29b701ed0a35ab4fa52a19b83125d`

## Canonical Lean file(s)

- [`lean/UnifiedDeviationWitness.lean`](../../../../lean/UnifiedDeviationWitness.lean)
- [`lean/SyndromeWitness.lean`](../../../../lean/SyndromeWitness.lean)
- [`lean/DualCycleWitness.lean`](../../../../lean/DualCycleWitness.lean)

## Capability covered

Merged decoding/mutual puncture protection.

## Explicit gap / refutation boundary

Field/presentation/calibration boundaries remain.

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
