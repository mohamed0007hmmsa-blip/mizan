# Proof certificate card — `crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs` (370 lines, 9 functions, 2 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-generation`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `93cf13c616774996979fe7afded3bddc88c90e24dd60e029653914bd86b0e30c`

## Canonical Lean file(s)

- [`lean/K6dSeedGrindingDirect.lean`](../../../../lean/K6dSeedGrindingDirect.lean)
- [`lean/SeedGrindingFortify2.lean`](../../../../lean/SeedGrindingFortify2.lean)

## Capability covered

Governing seed-grinding laws model-proven in Lean (confirmation-seed range/disjointness from discovery seeds, counter injectivity across u32 wrap, 200x20 accounting, best-of-n dose monotonicity, grinding gain bounded by spread; 5 refutations); adversarial tests sample the executed Rust Direct mirror K6dSeedGrindingDirect.lean integrated next33, differential-verified (team2-binding report)..

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; stub-oracle scope declared in source report. Executed Rust not proven equal to the Lean model; hash distinctness measured, not proven; tests sample behavior, they do not prove the whole program.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-generation
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
