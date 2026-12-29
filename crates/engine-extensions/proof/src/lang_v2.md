# Proof certificate card — `crates/engine-extensions/src/lang_v2.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/lang_v2.rs` (2307 lines, 85 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `d106a204271de9ef2ae34203a22954da0f75e8c2ab8892c5feb8e17fdf462021`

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

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
