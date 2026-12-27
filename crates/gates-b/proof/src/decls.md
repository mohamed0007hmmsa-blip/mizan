# Proof certificate card — `crates/gates-b/src/decls.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/gates-b/src/decls.rs` (510 lines, 14 functions, 0 inline tests at snapshot)
- **Crate:** `gates-b`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `7a8fb4fd79eb75f5278b672a367be27c86903f10c9c93ab2b6ab02587a17dd87`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Rust conversion of check_premise_registry and audit_claims gates; differential-tested vs Python original.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
