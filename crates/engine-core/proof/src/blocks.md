# Proof certificate card — `crates/engine-core/src/blocks.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/blocks.rs` (700 lines, 32 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-core`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `4d72c7cf354f03f11a0afe4cb47c32a8ab6783675c751a179588f8825a05655d`

## Canonical Lean file(s)

- [`lean/Foundation.lean`](../../../../lean/Foundation.lean)
- [`lean/SymbolLanguage.lean`](../../../../lean/SymbolLanguage.lean)
- [`lean/BlocksDirect.lean`](../../../../lean/BlocksDirect.lean)

## Capability covered

Direct step-for-step model in BlocksDirect.lean (palettes, token validity, saturating neighbours, Block/Drawing constructors with validation order and exact errors, corrupt hand-built drawings, symmetry, rows/JSON); py_repr_str/json_str parameters instantiated by HelpersDirect.

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differentially tested (3,579 rows shared with pyset, exhaustive single-codepoint token closure), not extracted; allocation behaviour below the enforced cap not modelled.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-core
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
