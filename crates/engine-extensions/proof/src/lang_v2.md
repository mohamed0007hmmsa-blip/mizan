# Proof certificate card — `crates/engine-extensions/src/lang_v2.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/lang_v2.rs` (2307 lines, 85 functions, 5 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `9bce3a91f761e39d64091e5a5b3c5a7296c5e47e62b8e718402c49864b50262b`

## Canonical Lean file(s)

- [`lean/MixedLanguage.lean`](../../../../lean/MixedLanguage.lean)
- [`lean/NoiseChannel.lean`](../../../../lean/NoiseChannel.lean)
- [`lean/LetterDistortion.lean`](../../../../lean/LetterDistortion.lean)
- [`lean/SymbolLanguage.lean`](../../../../lean/SymbolLanguage.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Four redesigned language families (noise/mixed/crosslingual/distort v2), diagnostic headline=false: single spec struct deriving prompt body, ideal, certificate re-parse/re-render and exactly-one hypothesis where inferred; exact-ideal scoring modulo declared line-whitespace equivalence.

## Explicit gap / refutation boundary

Concrete pseudo-lexicon generation, rendering and cheap-baseline resistance tested; no word-meaning knowledge required and no GI claim; real-model twin-arm evidence absent.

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
