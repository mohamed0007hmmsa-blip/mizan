# Proof certificate card — `crates/engine-audit/src/degeneracy.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/degeneracy.rs` (745 lines, 30 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `8f6fbff31f30534ef709ba1a690afd3ed5a0d21972aab2782e243bb5dae21a5b`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Degeneracy gate v2: task/branch answer-concentration checks; missing canonical/surface declaration or short sample refuses as UNKNOWN, never silent pass.

## Explicit gap / refutation boundary

No Lean mirror yet; planted-attack unit tests only. False canonical/surface declarations and low C2 coverage remain open (red re-attack); headline refused 0/11 so no headline exposure.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
