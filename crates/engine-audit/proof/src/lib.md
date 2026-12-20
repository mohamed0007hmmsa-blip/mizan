# Proof certificate card — `crates/engine-audit/src/lib.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/lib.rs` (26 lines, 0 functions, 0 inline tests at snapshot)
- **Crate:** `engine-audit`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `1c5be7106b67f67c351c5d16e501ec439a8c424abddd440ba0184c10c73ad30e`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Crate boundary/responsibility documentation; no independent theorem.

## Explicit gap / refutation boundary

Modules below carry their own cards; facade types remain forgeable plain data.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
