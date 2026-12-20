# Proof certificate card — `crates/engine-extensions/src/dataset.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/dataset.rs` (712 lines, 15 functions, 4 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `fc7264206818126587f2fd3d51da7ccf1520093da6387447f5b7488de6c5be3b`

## Canonical Lean file(s)

- [`lean/MixedLanguage.lean`](../../../../lean/MixedLanguage.lean)

## Capability covered

Dataset distinctness boundary.

## Explicit gap / refutation boundary

Dataset content correctness is data audit, not theorem.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
