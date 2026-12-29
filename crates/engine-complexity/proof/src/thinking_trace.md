# Proof certificate card — `crates/engine-complexity/src/thinking_trace.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/thinking_trace.rs` (2416 lines, 58 functions, 17 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `73b23ed5588337e62f584f0e2b86cee6959ffe52287c49a36edd954a4724d415`

## Canonical Lean file(s)

- [`lean/ThinkingTrace.lean`](../../../../lean/ThinkingTrace.lean)

## Capability covered

First-error/effective-path/possibility-space models.

## Explicit gap / refutation boundary

Visible trace is not hidden mechanism; semantics approximate.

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
