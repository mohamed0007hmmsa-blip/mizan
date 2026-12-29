# Proof certificate card — `crates/engine-extensions/src/mixed.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/mixed.rs` (919 lines, 28 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `c3426b6ebf1acf3c41510c5c9a2d683118cd65c32a777bc50bb7c094a2b93356`

## Canonical Lean file(s)

- [`lean/MixedDirect.lean`](../../../../lean/MixedDirect.lean)
- [`lean/MixedLanguage.lean`](../../../../lean/MixedLanguage.lean)
- [`lean/PyRngDirect.lean`](../../../../lean/PyRngDirect.lean)

## Capability covered

Mixed-language direct mirror (next14 team4): option parsing in Rust validation order, answer-avoiding separator pool shuffled via PyRngDirect, separator_at/encode/decode/stripped/rule text, language plan with two-language guarantee, seed%pool_size selection over supplied entries, exact prompt/metadata, certificate conjunction, exact-verdict Rat scoring with boundary-ink rule; differential 1808 checks 0 failures.

## Explicit gap / refutation boundary

Model != executed Rust (differential-tested, not extracted; executed Rust = Lean 0/101): built-in dataset/user-file loading supplied (dataset.rs; pool 1638 differential-checked), fairness prefix/JSON/registry gate and line-whitespace equivalence, Unicode whitespace tables are named boundaries; translation equivalence and answer correctness empirical/asserted, not proven; no GI claim.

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
