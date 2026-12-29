# Proof certificate card — `crates/mizan-gates-a/tests/axiom_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/tests/axiom_gate.rs` (358 lines, 19 functions, 16 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `9cd66f14d8e92966dfcea2da9bcbb290c18c50d54b08c24bd9cfe569246a964b`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Planted-fault axiom-gate tests with real Lean: unprinted/transitive sorry, custom/unused axiom, unlisted native_decide, Unicode/char-quote evasion; silent-green gate (2026-12-28): missing Lean binary FAILS LOUDLY instead of silently skipping.

## Explicit gap / refutation boundary

Tests only; no theorem claim. Lean-dependent: results require a Lean binary present (absence is now a loud failure/declared skip, never a silent pass).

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
