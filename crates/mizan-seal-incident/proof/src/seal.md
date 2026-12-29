# Proof certificate card — `crates/mizan-seal-incident/src/seal.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-seal-incident/src/seal.rs` (1903 lines, 45 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-seal-incident`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `2f311c86ff543cbe02ca7164c5652be8b1e2b34010c3da8219d46907925d3325`

## Canonical Lean file(s)

- [`lean/SealDirect.lean`](../../../../lean/SealDirect.lean)

## Capability covered

Integrity seal/verify/tamper logic and run-seal appends; differential vs archived Python 185/186 exact (sole declared bool segment-bound difference), cross-verification both ways, in-tree label append to the real 535-row sealed file; SealDirect.lean proves conditional chain injectivity, segment-kind derivation and inspect trichotomy under explicit hash premises.

## Explicit gap / refutation boundary

SHA-256, canonical JSON, filesystem/flock and CLI not Lean-modelled; hash premises assumed, not discharged; bool segment bounds normalize to ints (declared); traceback frames differ from Python; model is not extracted Rust.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-seal-incident
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
