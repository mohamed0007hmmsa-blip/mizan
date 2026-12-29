# Proof certificate card — `crates/engine-audit/src/audit.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/audit.rs` (1348 lines, 43 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `52c627e91b5dc8746c66877947e993e3bca4f3432a9a80cc6585c41fb1ab86ce`

## Canonical Lean file(s)

- [`lean/AuditConditional.lean`](../../../../lean/AuditConditional.lean)
- [`lean/NecessaryGate.lean`](../../../../lean/NecessaryGate.lean)

## Capability covered

Shortcut-gain conditional identification bounds.

## Explicit gap / refutation boundary

Nine baselines do not cover all shortcuts.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
