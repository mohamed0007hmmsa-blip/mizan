# Proof certificate card — `crates/mizan-gates-a/src/axiom_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/src/axiom_gate.rs` (1309 lines, 27 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `80cf6925284d1ace4c163de66ca9d350def048e5c479e6bfc180cb245f36a8a6`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Checker-hole axiom gate: generated #print axioms for every extracted declaration, fail-closed on sorryAx/undeclared axiom/native_decide outside exact allowlist; full corpus 7885/7885 PASS 2026-12-26.

## Explicit gap / refutation boundary

Syntactic extraction, not elaborator-based; anonymous instance/example and macro-generated declarations have warning backstop only; 47 allowlist entries need human review.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-gates-a
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
