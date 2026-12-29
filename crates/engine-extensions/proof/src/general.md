# Proof certificate card — `crates/engine-extensions/src/general.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/general.rs` (7619 lines, 169 functions, 18 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `dd255f29b657c1daed1519a26d71c9e224127e51e2fd0c82ee107aa9dedde072`

## Canonical Lean file(s)

- [`lean/GeneralWitnessKernel.lean`](../../../../lean/GeneralWitnessKernel.lean)

## Capability covered

Witness-first certified generation kernel (sample recipe, construct witness with public task, compact uniqueness certificate, cheap verification, admit only if every obligation passes) with two production adapters mounted 2026-12-28: spatial-coupled and semantic-transform registered in Registry::with_builtins, issuing through the real registry path (certified generation, fairness gate, headline=false, ungated and headline-excluded). File grew 1324->3001 lines.

## Explicit gap / refutation boundary

Witness possession/hash does not by itself prove uniqueness; many-to-one renderer can destroy it — separate obligations, tested not proven for the new adapters. Image/3D/Blender/audio/video/interactive adapters not implemented/proven. Headline pass 0/11, fail 11/11, refused.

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
