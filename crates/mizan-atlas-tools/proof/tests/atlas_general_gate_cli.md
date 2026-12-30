# Proof certificate card — `crates/mizan-atlas-tools/tests/atlas_general_gate_cli.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/atlas_general_gate_cli.rs` (538 lines, 20 functions, 14 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `c3869632a6e837cf7cd73ea691fb4231971e7de5abd0f7e42f343bf95cbc6f5b`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

13 CLI tests: argument and exit-code behavior of atlas_general_gate binary on temp-dir fixture trees; rung10 expansion 2026-12-28: denominator item 27 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json).

## Explicit gap / refutation boundary

Fixture-based empirical checks only; no Lean model of CLI logic (AtlasSelfBind model-level binding only); fixture sources assembled from fragments to stay clean under own scan; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
