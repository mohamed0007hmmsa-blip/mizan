# Proof certificate card — `crates/engine-extensions/src/crosslingual.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/crosslingual.rs` (847 lines, 27 functions, 9 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `8540a5a68220620a1c0f9789e7c14c760cbda096e9663fabf619249157ccecda`

## Canonical Lean file(s)

- [`lean/SymbolLanguage.lean`](../../../../lean/SymbolLanguage.lean)
- [`lean/MixedLanguage.lean`](../../../../lean/MixedLanguage.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Encoding invariance under injective rendering; certificate re-checks fairness raw prompt (2026-12-21).

## Explicit gap / refutation boundary

Translation equivalence empirical.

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
