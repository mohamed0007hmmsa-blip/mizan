# Proof certificate card — `crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs` (2703 lines, 44 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `3bf472955d44ba57d5975123d791d3ab34aaaef1ac298cdbe790d5d2b6c0e8ef`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../../lean/AtlasSelfBind.lean)

## Capability covered

Atlas self-binding gate: deterministic regeneration and byte-for-byte verification of registry, explanation and lean/AtlasSelfBind.lean for the 36 named denominator segments (33 mizan-atlas-tools + reproduce_atlas x2 in mizan-small-tools items 34-35 + this gate segment as item 36 of 36; denominator lock v2 rung10 expansion 2026-12-28 superseding the 26-segment lock v1), 230 registered behavioral obligations (at least 4 per segment, at least 8 in each segment with at least 50 extracted fn, distinct body-named target fn floor 90 with naming-inflation guard, obligations lock v3; redo2 history 15/52) validated against executable tests and planted faults, strict-schema append-only hash-chain anchor in proof-map/atlas-anchor.json verified fail-closed on every gate run (a non-null external_anchor object is refused whatever root it claims, pending Mohamed external-anchor decision; the anchor note is pinned to the exact canonical text (pre-expansion 26-segment note accepted as exact historical string until the rung10 append), historical entries keep their own denominator size in segments/root and the latest must match the current denominator, a forged or missing note refuses), wired in CI traceability.

## Explicit gap / refutation boundary

Model-level binding plus sampled behavioral obligations plus local hash-chain anchor only: syntactic extraction scope declared in the registry (option A; a string/comment line matching the shape would count as a phantom, rung8 inventory over the then-26 found exactly 4 and all were removed by byte-identical string reflow, 0 known phantoms in those 26; the 10 rung10 expansion segments have not had that phantom inventory), no Rust=Lean execution proof, no code-correctness proof, obligations are sampled checks not completeness; the anchor detects a coordinated rewrite of the bound set only while the anchor file is intact, no external root is verified against any outside system, and external publication of an anchor root is pending Mohamed decision (no key generated in his identity).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-gates-a
  cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
