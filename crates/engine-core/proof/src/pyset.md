# Proof certificate card — `crates/engine-core/src/pyset.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/pyset.rs` (499 lines, 29 functions, 3 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-core`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `3a3872f410fa96b4eaa0c922b94eb688eb4f8d22dbb2a361ff2bbc914f849f1f`

## Canonical Lean file(s)

- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)
- [`lean/PySetHashFortify.lean`](../../../../lean/PySetHashFortify.lean)
- [`lean/PySetDirect.lean`](../../../../lean/PySetDirect.lean)

## Capability covered

Direct step-for-step model in PySetDirect.lean (int/tuple hash, full set table probe/resize/discard/copy/merge/union/difference/intersection, table-order iteration, panic paths as none).

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differentially tested (random op sequences, i64 + cell keys, 3,000-key churn), not extracted; CPython equivalence separately tested, not extracted; used>50000 resize branch modelled, not differentially exercised.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-core
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
