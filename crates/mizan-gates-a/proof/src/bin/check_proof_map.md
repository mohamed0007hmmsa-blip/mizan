# Proof certificate card — `crates/mizan-gates-a/src/bin/check_proof_map.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/src/bin/check_proof_map.rs` (4906 lines, 73 functions, 24 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `a483728e84438c9cb2d82336fecc8805a7a1482fbb6a868e570dde0798192e75`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Proof-map gate over proof-map/proof-map.json, now including strict whole-manifest schema (unknown/missing/duplicate/wrong-typed keys at top/levels/entry level named FAILs without masking, legacy tests key, schema pinned to integer token 1), card-path containment, declared #[test] marker-line counts, test-denominator lock and stale-hash detection (this review's 29 stale entries). File grew 2261->2991 lines since card; 2026-12-29: semantic mapping enumerates atlas_fragment12.rs and atlas_depth16_targets.rs as empirical-only with no Lean claim.

## Explicit gap / refutation boundary

No Lean model of this gate; executable tests/differential evidence only — not an interface segment. Syntactic counters carry declared residuals (marker-line and fn-shape counters; phantom string/comment lines matching fn shape count); strict-schema type scope is JSON type plus integer sign/form only; level unchanged at 2026-12-29 re-read.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-gates-a
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
