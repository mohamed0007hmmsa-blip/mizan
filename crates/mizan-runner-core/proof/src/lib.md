# Proof certificate card — `crates/mizan-runner-core/src/lib.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-runner-core/src/lib.rs` (606 lines, 26 functions, 10 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-runner-core`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `971eae43ed0d8e244a1466a5692a5bf386ad056c0c381e5db2a6a684aeabca1a`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Living pure rules extracted from archived runs/research Python drivers; differential 930/930 vs original Python functions, 8 unit tests mirroring the two archived regression suites.

## Explicit gap / refutation boundary

No Lean model; executable tests/differential evidence only, correspondence not extracted.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-runner-core
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
