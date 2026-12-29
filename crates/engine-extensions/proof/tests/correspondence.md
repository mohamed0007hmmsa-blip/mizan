# Proof certificate card — `crates/engine-extensions/tests/correspondence.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/tests/correspondence.rs` (649 lines, 21 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `026fc667e18e6c5b1b930efedbfda153300d85e5772589352231725f5c8db73f`

## Canonical Lean file(s)

- [`lean/AdversarialGateFortify2.lean`](../../../../lean/AdversarialGateFortify2.lean)
- [`lean/CorrespondenceDirect.lean`](../../../../lean/CorrespondenceDirect.lean)
- [`lean/WhitespaceTranslationValidation.lean`](../../../../lean/WhitespaceTranslationValidation.lean)

## Capability covered

Governing correspondence/break laws model-proven in Lean (break-report/allocation laws, no-data Option discipline, batch accounting partitions; 8 refutations across the file); correspondence tests sample the executed Rust; whitespace_tv differential fuzz: independent declarative spec vs executed product normalize, 40,140 cases x 3 declarations = 120,420 comparisons, exhaustive 25-codepoint whitespace set, refutation spot checks (WhitespaceTranslationValidation.lean) Direct mirror CorrespondenceDirect.lean integrated next33, differential-verified (team2-binding report)..

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; stub-oracle scope declared in source report. Executed Rust not proven equal to the Lean model; tests sample behavior, they do not prove the whole program; finite differential evidence only, executed Rust = Lean still 0/93 files.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
