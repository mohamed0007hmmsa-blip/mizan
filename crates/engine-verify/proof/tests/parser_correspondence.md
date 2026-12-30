# Proof certificate card — `crates/engine-verify/tests/parser_correspondence.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/tests/parser_correspondence.rs` (698 lines, 21 functions, 11 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-verify`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `e364cce841929b48f409b11a4a9e335dcb7e1867ac27ca6137a95cf384c3ad74`

## Canonical Lean file(s)

- [`lean/ParserCorrespondenceFortify2.lean`](../../../../lean/ParserCorrespondenceFortify2.lean)

## Capability covered

Governing parser laws model-proven in Lean (token/cell parser shape exactness under adversarial counts, vocab closure, wrong-count issue, format/parse round-trip; 6 refutations); correspondence tests sample the executed Rust.

## Explicit gap / refutation boundary

Executed Rust not proven equal to the Lean model; string mechanics are the stated boundary; tests sample behavior, they do not prove the whole program.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-verify
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
