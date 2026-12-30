# Proof certificate card — `crates/mizan-atlas-tools/tests/atlas_behavioral_binding.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/atlas_behavioral_binding.rs` (3041 lines, 33 functions, 11 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `0185f6ee18073bca18369cd48e049683f08f4e81f8198d7895b14c62a6ccb401`

## Canonical Lean file(s)

- [`lean/AtlasBehavioralBinding.lean`](../../../../lean/AtlasBehavioralBinding.lean)
- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

11 differential tests, obligations ABB-01..ABB-12 on hash/globmatch/json/py vs NIST/Python known-answer vectors and naive spec models; deterministic enumeration, no RNG/saved files/skip-if-absent; Lean counterpart verified compiling 2026-12-28 (Lean 4.36.0 exit 0, 109 theorems, #print axioms no sorryAx) with shared glob vector table; rung10 expansion 2026-12-28: denominator item 26 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json).

## Explicit gap / refutation boundary

Test file itself is empirical differential evidence, not proof; Lean JSON is canonical subset only (rejects floats/whitespace/\u shipped accepts, accepts raw controls shipped rejects), Lean encode != Rust canonical dumps; declared subsets only (i64 integers etc.), NOT other 21 Atlas segments, NOT Rust=Lean for all inputs; assumes SHA collision resistance, NIST vectors, Python semantics as spec; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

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
