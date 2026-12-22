# Proof certificate card — `crates/engine-complexity/examples/row_merge_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/row_merge_measure.rs` (875 lines, 27 functions, 0 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `e895c11ba6943cb98c45fba220ea50dcfa707029ef5572123a5caeeaabab1175`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Exact row-merging verification harness: in-example row-literal (bit-identical full row matrix) and row-canonical (sufficient-statistic key) variants compared against raw and library selection on identical pools, identical chosen id and score within 1e-12 asserted in every pool and trial, with witness/tie/feasibility cases.

## Explicit gap / refutation boundary

Abstract merging theorem lives on the infer_kernel card (RowMerge.lean); this harness, its replicated EIG arithmetic and wall timings are empirical and machine/load dependent; canonical key is sufficient not necessary (saturation collisions merge only under row-literal); header notes the signature scheme now measures the integrated library canonical path.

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
