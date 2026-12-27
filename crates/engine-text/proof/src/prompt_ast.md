# Proof certificate card — `crates/engine-text/src/prompt_ast.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/prompt_ast.rs` (1191 lines, 21 functions, 5 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `94ea6951e424d03b5869f73e313a3db1a05b531100524870d146c4d8658eaa55`

## Canonical Lean file(s)

- [`lean/CodeCertificate.lean`](../../../../lean/CodeCertificate.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)

## Capability covered

Prompt-to-certificate correspondence conditions.

## Explicit gap / refutation boundary

Parser coverage/English semantics executable-tested.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-text
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
