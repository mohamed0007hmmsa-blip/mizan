# Proof certificate card — `crates/engine-cli/src/main.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/main.rs` (2821 lines, 56 functions, 14 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `1ddf368a4870a732d7047877b986e2abfedd911ced40f64cae8fbb92883d673b`

## Canonical Lean file(s)

- [`lean/EmpiricalCliUi.lean`](../../../../lean/EmpiricalCliUi.lean)

## Capability covered

CLI governing laws in lean/EmpiricalCliUi.lean (caps, answer bounds, strict-JSON discipline, capped-read bound) with Rust empirical_laws/fuzz_round2 correspondence tests; fuzz round 2 fixed /dev/zero capped-read bypass, quadratic duplicate-key check, duplicate leaderboard flags, Unicode JSON whitespace.

## Explicit gap / refutation boundary

Model is the pure decision layer only; IO, downstream generators/scorers, and provider behaviour are tested, not proven; 1e999 re-serialises as null by pinned design and is rejected at the profile layer.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
