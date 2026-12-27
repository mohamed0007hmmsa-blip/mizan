# Proof certificate card — `crates/engine-extensions/src/drawing_anticheat.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/drawing_anticheat.rs` (333 lines, 12 functions, 5 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `6ce18c3823e4a45491e8421cce09ac8fa7a1fca1e79251a553185ae7389af087`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Drawing multiplicity floors, over-budget refusal, certificate validation.

## Explicit gap / refutation boundary

No Lean mirror yet; executable tests + measured remeasurement only, headline diagnostic/refused per anticheat gate.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
