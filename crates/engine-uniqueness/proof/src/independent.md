# Proof certificate card — `crates/engine-uniqueness/src/independent.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-uniqueness/src/independent.rs` (1464 lines, 38 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-uniqueness`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `274f161e61bf1684bd22664fc2a2b05ce34779e845031b3555b990504a8c27c0`

## Canonical Lean file(s)

- [`lean/Uniqueness.lean`](../../../../lean/Uniqueness.lean)
- [`lean/CodeCertificate.lean`](../../../../lean/CodeCertificate.lean)
- [`lean/IndependentFortify.lean`](../../../../lean/IndependentFortify.lean)
- [`lean/GateDirect.lean`](../../../../lean/GateDirect.lean)

## Capability covered

Independent checker concept; decision points modelled in IndependentFortify.lean (headline gate iff, method labelling, percent rounding, neighbour geometry, brute-force domain count). Direct-decision note (2026-12-23): proof-level labels/headline eligibility iff confirmed fields modelled in lean/GateDirect.lean; stays partial-model because full spec_satisfies is not mirrored.

## Explicit gap / refutation boundary

Model != executed Rust: full spec_satisfies not mirrored, correspondence by transcribed vectors/source constants + differential/fuzz tests, not extraction; not itself headline proof.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-uniqueness
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
