# Proof certificate card — `crates/gates-b/src/bin/audit_claims.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/gates-b/src/bin/audit_claims.rs` (966 lines, 15 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `gates-b`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `ec814903970a2419a1c267389e84fb983c802225086d4f06693f15ff87f3913d`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Claim-audit gate binary: inventories every publishable manifest file line by line, computes ground-truth facts from code (Rust/Lean file/line/theorem/function counts and declared #[test] marker-line counts with named counter residuals, crate count, direct external deps, licence) for docs/FACTS.json, scans for refuted/stale wordings, numeric claims contradicting computed facts and unqualified absolute claims; exit 0 only with zero blocking contradictions. Differential-tested vs Python original. File grew 864->966 lines.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only — an executable audit binary, not an interface/boundary segment. Programmatic line scan, not human semantic reading; proves checked claim classes match code, not that every sentence is true.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p gates-b
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
