# Proof certificate card — `crates/engine-complexity/src/algebraic_cert_v11.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/algebraic_cert_v11.rs` (2217 lines, 57 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `ef52ac18fa8ab2a2c731f0abf14042ba7c8ea9c2733b36aa45059f0e809ea182`

## Canonical Lean file(s)

- [`lean/AlgebraicCertV11.lean`](../../../../lean/AlgebraicCertV11.lean)

## Capability covered

Difficulty v11 diagnostic: four planted layers (e, block perm pi, theta, x) with observations mixing >=2 layers (BCH syndrome, RS/S-box, assignment dual margin), uniqueness implication chain checked on private certificate bundle.

## Explicit gap / refutation boundary

Diagnostic only, certificate private (publishing exposes trapdoor), redraw-until-unique-optimum declared; Lean restricted model with explicit hypotheses, uniform-guessing bound only. No model/locked seed/headline. Headline refused (memorization ruler pass 0/11, fail 11/11); .

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
