# Proof certificate card — `crates/mizan-runner-core/src/bin/diff_check.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-runner-core/src/bin/diff_check.rs` (224 lines, 4 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-runner-core`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `0f25895350f09c25c90aebfcd0555d38bdbc487c42a8cdd4bb040ae595fb4418`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Differential checker bin: recomputes 930 generated Python cases in Rust (930/930 matched before archiving).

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
