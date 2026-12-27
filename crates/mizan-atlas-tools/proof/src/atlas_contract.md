# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_contract.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_contract.rs` (1940 lines, 57 functions, 8 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `62826678236349e605a90bd2b4061c5ab8dbb1f4f512e09b04b3441d997bef90`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Atlas contract checker kernel: requires/ensures/effects/panics/overflow contract, directional proof obligations on change, strict canonical bytecode decode and exhaustive declared-domain validation, 7-field segment binding (code, contract, IR, bytes, proof, explanation, target/flags); planted attacks rejected in inline tests.

## Explicit gap / refutation boundary

Bytes are canonical Atlas bytecode, not x86-64 machine code; no rustc/LLVM correctness, no Rust-source extraction, kernel not Lean-proven in product, not wired into code_atlas segment verification; acceptance is exact only on the declared finite domain.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
