# Proof certificate card — `crates/mizan-atlas-tools/src/bin/gen_code_map.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/bin/gen_code_map.rs` (815 lines, 17 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `bd7f66aceac317c9a93d9db43d9bc01842bf0d116fa55ef961d6ad59dacdc5c5`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../../lean/AtlasSelfBind.lean)

## Capability covered

Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor.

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
