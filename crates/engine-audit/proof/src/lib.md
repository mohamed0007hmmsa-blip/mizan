# Proof certificate card — `crates/engine-audit/src/lib.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/lib.rs` (96 lines, 1 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `39bd3886fa29724ff9636c51dfe464d91474dd9992dc579ebbd9851b32b50efd`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Crate boundary/responsibility documentation (shortcut audit, anti-cheat/headline, branch_validity, degeneracy, cluster/DIF/e-process/identifiability diagnostics); re-exports only the validity-leg-including headline evaluation at crate root, raw anti-cheat-only evaluation stays pub(crate). No independent theorem; 2026-12-29: Responsibility names anticheat_gate/dif_twin/identifiability/premise_sims/tier_b_mirrors with pub/pub(crate) boundary, doc-gate test enforces every pub mod is named.

## Explicit gap / refutation boundary

Modules below carry their own cards; audit reports remain forgeable plain data (public fields) and an empty battery is zeroed fields plus a flag, so numeric-only consumers can mistake no-data for measured zero; level unchanged interface-only at 2026-12-29 re-read.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
