# Proof certificate card — `crates/engine-complexity/src/bayes_select.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/bayes_select.rs` (2108 lines, 62 functions, 15 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `cdc6a8928828c2c01b9a89661405a6668f1cee0e70844fd2bb38909a55b1d5ba`

## Canonical Lean file(s)

- [`lean/BayesSelect.lean`](../../../../lean/BayesSelect.lean)

## Capability covered

Deviation-outcome Bayesian probe selection with mandatory Unknown, intent-aware templates model-averaged over a strength grid, optional forgetting discount, prequential calibration, purpose separation (headline/locked-confirmation rejected in every mode), optional-experimental diagnostic ordering on explicit opt-in, and a fail-closed kill gate (enabled implies held-out and simulation clauses passed, Lean BayesSelect).

## Explicit gap / refutation boundary

Wired into diagnostic attack loop only and DISABLED by measured kill evidence 2026-12-21: probe reduction 10.21%/11.60% below 15% bar, held-out log-loss 1.578 vs base-rate 1.011; intent/strength improvements do not pass the kill gate, templates uncalibrated, Rust-Lean correspondence tested not proven.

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
