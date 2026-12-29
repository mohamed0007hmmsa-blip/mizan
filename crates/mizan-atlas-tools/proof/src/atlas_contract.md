# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_contract.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_contract.rs` (1940 lines, 57 functions, 8 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `62826678236349e605a90bd2b4061c5ab8dbb1f4f512e09b04b3441d997bef90`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

Atlas contract checker kernel: requires/ensures/effects/panics/overflow contract, directional proof obligations on change, strict canonical bytecode decode and exhaustive declared-domain validation, 7-field segment binding (code, contract, IR, bytes, proof, explanation, target/flags); planted attacks rejected in inline tests.

## Explicit gap / refutation boundary

Bytes are canonical Atlas bytecode, not x86-64 machine code; no rustc/LLVM correctness, no Rust-source extraction, kernel not Lean-proven in product, not wired into code_atlas segment verification; acceptance is exact only on the declared finite domain; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
