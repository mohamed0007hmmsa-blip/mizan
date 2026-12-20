# Proof certificate card — `crates/engine-core/src/program.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/program.rs` (769 lines, 25 functions, 4 inline tests at snapshot)
- **Crate:** `engine-core`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `bd4418366b89fdd5d0a551794dce0ac3a74101d7065253503980ec543104c321`

## Canonical Lean file(s)

- [`lean/EngineVerification.lean`](../../../../lean/EngineVerification.lean)
- [`lean/SymbolLanguage.lean`](../../../../lean/SymbolLanguage.lean)

## Capability covered

Task/program vocabulary.

## Explicit gap / refutation boundary

Public-field forgery and Rust behavior outside model.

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
