# Proof certificate card — `crates/engine-text/src/prompt_ast.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/prompt_ast.rs` (1209 lines, 21 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `3f5f7fb959b9b020ea80e78b4cb872dff167e94ccac5751c42604b1f024b09b1`

## Canonical Lean file(s)

- [`lean/CodeCertificate.lean`](../../../../lean/CodeCertificate.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)

## Capability covered

Prompt-to-certificate correspondence conditions; 2026-12-29 D2: empty stored prompt fails correspondence (not vacuously equal), planted test.

## Explicit gap / refutation boundary

Parser coverage/English semantics executable-tested; level unchanged partial-model at 2026-12-29 re-read.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
