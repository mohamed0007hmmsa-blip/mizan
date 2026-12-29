# Proof certificate card — `crates/engine-core/src/program.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/program.rs` (826 lines, 28 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-core`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `685621e65e1e4cb3a601920e4f9320ffbe195e7d01ad09d12ae470247568d6ca`

## Canonical Lean file(s)

- [`lean/EngineVerification.lean`](../../../../lean/EngineVerification.lean)
- [`lean/SymbolLanguage.lean`](../../../../lean/SymbolLanguage.lean)
- [`lean/ProgramDirect.lean`](../../../../lean/ProgramDirect.lean)

## Capability covered

Direct Lean mirror of every public item (ProgramDirect.lean, 24 theorems, axiom print for every one): RULE_KINDS/SHAPE_KINDS, rule_param_order, try_rule_params/rule_params, rule_sort_key, Rule try_new/new/from_pairs/get/get_opt/to_json, Task equality, Task::try_new validation in Rust exact order with exact error strings, accessors, to_json; instantiates BlocksDirect/HelpersDirect. Differential vs executed Rust 3,217/3,217 rows byte-for-byte, exhaustive plain-token 1,112,064 scalars (team6 2026-12-23 report).

## Explicit gap / refutation boundary

Model != executed Rust (0/93 files): correspondence differential-tested, not extracted; seed/width/height Nat, fraction finite Display is HelpersDirect parameter (non-finite null proven), sort stability unobservable and sortedness differential + permutation theorems only; public-field forgery remains (hand-built Rule/Task modelled, certificate gate rejects).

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
