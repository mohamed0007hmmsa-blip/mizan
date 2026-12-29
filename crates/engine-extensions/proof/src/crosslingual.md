# Proof certificate card — `crates/engine-extensions/src/crosslingual.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/crosslingual.rs` (834 lines, 27 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `0ef0ba9ecf38f98e092c7b28a4d710070d85d235fd8aa4f3d3ae6bdc20a5c2d2`

## Canonical Lean file(s)

- [`lean/CrosslingualDirect.lean`](../../../../lean/CrosslingualDirect.lean)
- [`lean/SymbolLanguage.lean`](../../../../lean/SymbolLanguage.lean)
- [`lean/MixedLanguage.lean`](../../../../lean/MixedLanguage.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Crosslingual-invariance direct mirror (next13 team3): option parsing/custom-triple validation, parity-excluded eligible pool over supplied entries, basis%pool_size selection, FNV-1a pair_id, exact prompt/metadata assembly, rotate=variant-triple theorem, pair extraction, certificate conjunction, delta/spread over Rat, exact-verdict scoring with Levenshtein similarity and known-ink form rule; differential 1842 checks 0 failures.

## Explicit gap / refutation boundary

Model != executed Rust (differential-tested, not extracted; executed Rust = Lean 0/101): built-in dataset rendering (dataset.rs; pool 1560 differential-checked), fairness prefix/raw_task/JSON/registry gate and line-whitespace equivalence, Unicode trim/alphanumeric tables are named boundaries; translation equivalence of the three renderings empirical/asserted, not proven; paired-delta language-dependence validity on real models unproven, no GI claim.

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
