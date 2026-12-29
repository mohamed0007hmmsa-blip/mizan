# Proof certificate card — `crates/mizan-atlas-tools/tests/atlas_obligations_rung2.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/atlas_obligations_rung2.rs` (3151 lines, 179 functions, 160 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `a2aac442e0d2d9c03ff4bf9dd91f41cf9d194d26ef27d803e38660870ff5a643`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

112 rung-2 behavioral obligation tests beyond rung-1 two-per-segment plus 40 rung10 tests for segments 24-29 and 32-33, registered with target fn names and named planted fault per obligation, concrete expected values; rung10 expansion 2026-12-28: denominator item 31 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json).

## Explicit gap / refutation boundary

Sampled checks, explicitly not completeness over the extracted-fn denominator; AtlasSelfBind count/presence binding at model level only, no Lean match for test logic; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
