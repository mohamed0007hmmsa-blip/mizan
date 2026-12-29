# Proof certificate card — `crates/engine-complexity/tests/diversity_adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/tests/diversity_adversarial.rs` (788 lines, 14 functions, 10 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `a75a81bc31ed24f9b3ff5acc7aa1974316bca8f6fd392e48cfeae9fd58b36157`

## Canonical Lean file(s)

- [`lean/AdversarialGateFortify2.lean`](../../../../lean/AdversarialGateFortify2.lean)

## Capability covered

Governing gate/diversity laws model-proven in Lean (gate admission/rejection, opt-out cannot disable gate, batch accounting partitions, variant re-prove-or-report, Jaccard/HHI bounds, no-data Option discipline; 8 refutations across the file); adversarial tests sample the executed Rust.

## Explicit gap / refutation boundary

Executed Rust not proven equal to the Lean model; tests sample behavior, they do not prove the whole program.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
