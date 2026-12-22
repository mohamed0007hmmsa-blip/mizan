# Proof certificate card — `crates/engine-complexity/examples/row_merge_library_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/row_merge_library_measure.rs` (262 lines, 6 functions, 0 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `00966f619ffe8376c7464c63c93cbf62917789a873834f568a86eb925e6857da`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Library canonical-key row merging measurement: adversarial all-distinct and near-identical overhead, row-collapse speedups at 10/44 atoms, twin-pair quadratic pair-count reduction, exact chosen id/pair asserted against uncompressed selection.

## Explicit gap / refutation boundary

Wall timings machine/load dependent; class and pair counts exact; synthetic pools only, no real-model claim.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
