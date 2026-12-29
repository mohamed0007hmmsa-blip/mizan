# Proof certificate card — `crates/engine-extensions/src/chained.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/chained.rs` (856 lines, 25 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `be00653b3523c03a516ca248f6dc4fe0774412dd39dee2a23b8dc977d9ceb4f1`

## Canonical Lean file(s)

- [`lean/ChainedDirect.lean`](../../../../lean/ChainedDirect.lean)
- [`lean/NestedAttack.lean`](../../../../lean/NestedAttack.lean)
- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)

## Capability covered

Chained nested v5 diagnostic direct mirror (next12 team3): option decision, coefficient drawing over supplied randbelow stream, derive derangement/injectivity, grid coupling q*((x*y) mod n) + deranged pi, ideal chaining, exact prompt/ideal rendering, parsed-field validation, certificate conjunction, Rat scoring; depth 3-6, headline=false; differential 2409 checks 0 failures (115/120 admitted, 5 gate-refused).

## Explicit gap / refutation boundary

Model != executed Rust (differential-tested, not extracted; executed Rust = Lean 0/101): PyRandom stream, prompt marker extraction, param text parsing, fairness unwrap/JSON/registry gate (22 baselines in extension_gate) and line-whitespace equivalence are named boundaries; stamina/per-cell load and sustained-binding validity on real models unproven, no headline or GI claim.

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
