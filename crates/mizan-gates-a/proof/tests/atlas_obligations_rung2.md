# Proof certificate card — `crates/mizan-gates-a/tests/atlas_obligations_rung2.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/tests/atlas_obligations_rung2.rs` (704 lines, 26 functions, 11 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `a7b6f6f3d76e74d034810d0e4673db074ff0a43dc1752050736c615c3d4b2676`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

11 rung-2 behavioral obligation tests for segments 34-36 with target fn names and named planted faults.

## Explicit gap / refutation boundary

Sampled checks, not completeness over the extracted-fn denominator; no matching Lean; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-gates-a
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
