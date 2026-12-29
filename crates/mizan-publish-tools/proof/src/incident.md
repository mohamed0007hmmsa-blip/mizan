# Proof certificate card — `crates/mizan-publish-tools/src/incident.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-publish-tools/src/incident.rs` (593 lines, 6 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-publish-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `ca6d176032228ca1a0e3a4515cef4ab7d0622a896fdb7a25bd4e025ee79be4d3`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Rust conversion of publish_evidence and publish_corrections; differential-tested vs Python original.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup.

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
