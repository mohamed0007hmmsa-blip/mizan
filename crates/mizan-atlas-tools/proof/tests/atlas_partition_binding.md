# Proof certificate card — `crates/mizan-atlas-tools/tests/atlas_partition_binding.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/atlas_partition_binding.rs` (17392 lines, 30 functions, 12 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `c7e02843038bfba4bb997059f3b2466bb94fa27d2ada8b382dc7c18ab921bed6`

## Canonical Lean file(s)

- [`lean/AtlasPartitionBinding.lean`](../../../../lean/AtlasPartitionBinding.lean)
- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

12 tests, ABB-01..ABB-12 complete-partition binding on hash/globmatch/json/py: finite spaces exhaustive (all 1,112,064 Unicode scalars etc.), grammar spaces partitioned by production classes x bounds; Lean counterpart verified compiling 2026-12-28 (exit 0, 49 theorems, no sorryAx) proving partition completeness/disjointness+spec decisions/refutations; bound functions 11/33; rung10 expansion 2026-12-28: denominator item 32 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json).

## Explicit gap / refutation boundary

Test file is empirical exhaustive differential vs shipped Rust+Python reference; grammar obligations complete only over locked production classes x declared bounds, not all strings; 22/33 functions unbound, no segment-wide claim; assumes Python 3.12.3/unicodedata 15.0.0 = intended spec, SHA collision resistance; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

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
