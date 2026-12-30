# Proof certificate card — `crates/mizan-publish-tools/src/audit.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-publish-tools/src/audit.rs` (660 lines, 13 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-publish-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `8deb3de6bab51a4c81bf8c59d40ae44ea796d1aabea7df2b5771a8925612977c`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Publish audit library: port of audit_claims audit()/compute_facts() (path publish_corrections calls before any write), incl. declared #[test] marker-line counting with named residuals; differential-tested vs Python original. File grew 553->655 lines.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only — real audit logic, not an interface segment. Shared Python-semantics helpers partly unified in mizan-tools-shared; remaining duplication pending dedup.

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
