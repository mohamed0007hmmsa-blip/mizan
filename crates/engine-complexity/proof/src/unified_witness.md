# Proof certificate card — `crates/engine-complexity/src/unified_witness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/unified_witness.rs` (474 lines, 18 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `f70573b420f994fcdbf0753f1e7d187531d29b701ed0a35ab4fa52a19b83125d`

## Canonical Lean file(s)

- [`lean/UnifiedDeviationWitness.lean`](../../../../lean/UnifiedDeviationWitness.lean)
- [`lean/SyndromeWitness.lean`](../../../../lean/SyndromeWitness.lean)
- [`lean/DualCycleWitness.lean`](../../../../lean/DualCycleWitness.lean)
- [`lean/UnifiedWitnessDirect.lean`](../../../../lean/UnifiedWitnessDirect.lean)

## Capability covered

Merged decoding/mutual puncture protection; direct model of file own logic in lean/UnifiedWitnessDirect.lean (2026-12-24 team3-next5, 23 theorems): validate order, radius, residues/syndrome moments, verdict iff regret zero AND syndrome zero, decode wrapper, ladder counting; differential vs executed Rust 984 checks shared 0 diffs (840 score rows).

## Explicit gap / refutation boundary

Parent dual/syndrome mechanisms are inputs (syndrome decoder still partial), trial-division vs Miller-Rabin primality decision, error kinds not text; field/presentation/calibration boundaries remain; model != executed Rust.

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
