# Proof certificate card — `crates/gates-b/src/no_jump.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/gates-b/src/no_jump.rs` (1050 lines, 20 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `gates-b`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `b5897eb48b0018a75103e5ee7f7f1da619c8c9c93eb794d7ac7c306a2a524d00`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

No-jump claim checker: corpus extraction plus named rejection codes incl. undisclosed hypothesis, polarity mismatch, premise-is-claim.

## Explicit gap / refutation boundary

Definition unfolding, structured steps, empirical-leaf registry binding, Arabic normalization remain open.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p gates-b
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
