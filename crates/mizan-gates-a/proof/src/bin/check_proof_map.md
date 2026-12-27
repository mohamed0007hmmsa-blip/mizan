# Proof certificate card — `crates/mizan-gates-a/src/bin/check_proof_map.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/src/bin/check_proof_map.rs` (577 lines, 11 functions, 1 inline tests at snapshot)
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `afc56391625f3749e03cca94d66691aa35f9f0a8af3ec9d5c6bf857d1f7d73e5`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Rust conversion of check_proof_map and check_organization gates; differential-tested vs Python original.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
