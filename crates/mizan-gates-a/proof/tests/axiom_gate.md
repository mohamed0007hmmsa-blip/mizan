# Proof certificate card — `crates/mizan-gates-a/tests/axiom_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/tests/axiom_gate.rs` (350 lines, 19 functions, 16 inline tests at snapshot)
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `1a451570b5a1059b8b141405fcd0f1a0a893513fc2fbf8ed745aee40a9b1c2e1`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Planted-fault axiom-gate tests with real Lean: unprinted/transitive sorry, custom/unused axiom, unlisted native_decide, Unicode/char-quote evasion.

## Explicit gap / refutation boundary

Tests only; no theorem claim.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
