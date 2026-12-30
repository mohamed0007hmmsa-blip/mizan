# Proof certificate card — `crates/engine-text/src/description.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/description.rs` (1436 lines, 20 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `17336ab7959c3fd915501d481dcf162e3515b1ef9a63da066923ca555cca7d2d`

## Canonical Lean file(s)

- [`lean/DescriptionEconomy.lean`](../../../../lean/DescriptionEconomy.lean)
- [`lean/DescriptionDSL.lean`](../../../../lean/DescriptionDSL.lean)

## Capability covered

Taught relative READ description format with READ ruler v2 scorer: accepts exactly the taught DSL grammar (dsl::gate_read_description), economy2 = min(1.25, search_reference/model) if correct else 0, gated count (economy>=tau and length beats dumb-transcription by >1%) on the discriminating denominator, diagnostic headline=false until anti-cheat gate passes; canonical description/length and semantic verification. File grew 1260->1437 lines.

## Explicit gap / refutation boundary

Reference is the shortest the declared search constructs, NOT a proven absolute minimum (uncomputable in general; restricted-family counting bounds in DescriptionEconomy.lean only). Old economy scores are history. Headline 0/11 refused.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-text
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
