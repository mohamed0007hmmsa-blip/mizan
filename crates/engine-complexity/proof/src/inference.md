# Proof certificate card — `crates/engine-complexity/src/inference.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/inference.rs` (795 lines, 25 functions, 8 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `4c532e10396f5c8479d8ae71cd03ddca9580af5f66ac5feb427bd4abf10b222b`

## Canonical Lean file(s)

- [`lean/Identification.lean`](../../../../lean/Identification.lean)
- [`lean/SymbolLanguage.lean`](../../../../lean/SymbolLanguage.lean)

## Capability covered

Reverse-inference identification conditions.

## Explicit gap / refutation boundary

Concrete inference families/prompt leakage tested.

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
