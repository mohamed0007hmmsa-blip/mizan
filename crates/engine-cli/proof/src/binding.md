# Proof certificate card — `crates/engine-cli/src/binding.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/binding.rs` (1329 lines, 27 functions, 5 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `c58d38907ff73dafae54f1f17296bcb95f416e041ec0da7e7cf8f9e6baeda20b`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Schema-3 executor/scorer battery views: executor carries no seed/ideal/answer, binding hash cross-check, legacy schema-2 refused as executor and still scorable; crosslingual secret-mapped seeds + shuffled presentation.

## Explicit gap / refutation boundary

Binding hash is tamper-evidence, not a signature; finite crosslingual prompt space (4680) not closed by this layer; branch headline=false.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
