# Proof certificate card — `crates/engine-extensions/src/mosaic.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/mosaic.rs` (5249 lines, 151 functions, 33 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `c77881eae632c75f51c4e820e2cf985db8f28da4fd2f6675885a10ad08c5e58e`

## Canonical Lean file(s)

- [`lean/MosaicExplosion.lean`](../../../../lean/MosaicExplosion.lean)
- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)

## Capability covered

Mosaic constructive generation core: Mechanism/MechanismRegistry, eight mechanism families (tiling, symmetry-orbit, path/thread, region-partition, word-weave, glyph stamp, arithmetic lattice, nested frame) with interlocked colour+weave laws, mounts (NoiseMount, RelationalMount, GlyphWordMount), and independent certificate verification (verify_core_certificate with independently written independent_grid) gating every unique:true emission. File grew 4778->5200 lines.

## Explicit gap / refutation boundary

Lean (MosaicExplosion/DiverseGeneration) proves explosion/interlocking-law bounds only; concrete mechanisms, surface diversity and the independent-verifier correspondence are empirical/tested, not mirrored. Headline 0/11 refused.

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
