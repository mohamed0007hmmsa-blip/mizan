# Proof certificate card — `crates/engine-verify/src/kani_proofs.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/src/kani_proofs.rs` (862 lines, 20 functions, 0 inline tests at snapshot)
- **Crate:** `engine-verify`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `de72ff730bc48d1d583c2bedb676ce04a639fdf40b29221dfd2e381a26a42228`

## Canonical Lean file(s)

- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)

## Capability covered

Bounded harness statements beside Lean scoring model.

## Explicit gap / refutation boundary

Kani harnesses edited 2026-12-20 and not rerun in this audit; do not cite as proven.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-verify
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
