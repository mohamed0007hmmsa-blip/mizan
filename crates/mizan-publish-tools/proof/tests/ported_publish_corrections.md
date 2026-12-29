# Proof certificate card — `crates/mizan-publish-tools/tests/ported_publish_corrections.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-publish-tools/tests/ported_publish_corrections.rs` (403 lines, 23 functions, 17 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-publish-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `d4b902d426002b6fc6834fe803ba76516d8eb141bb1c05ca6c1269ccd46356b4`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Ported publish corrections/evidence tests (17) from archived test_publish_corrections.py against the lib API; two declared adaptations in file header.

## Explicit gap / refutation boundary

No Lean model; executable tests/differential evidence only, correspondence not extracted.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-publish-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
