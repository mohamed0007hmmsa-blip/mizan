# Proof certificate card — `crates/mizan-seal-incident/tests/ported_incident_protocol.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-seal-incident/tests/ported_incident_protocol.rs` (285 lines, 19 functions, 12 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-seal-incident`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `b3b5904be519c9c9d6e5df840f6edd71a3a79c3bfd25123abfb8a6112133edb9`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Ported incident-protocol tests (12) from archived test_incident_protocol.py against the real registry with Rust evidence paths.

## Explicit gap / refutation boundary

No Lean model; executable tests/differential evidence only, correspondence not extracted.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-seal-incident
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
