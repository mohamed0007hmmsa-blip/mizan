# Proof certificate card — `crates/engine-extensions/src/lib.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/lib.rs` (82 lines, 0 functions, 0 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `c005ffb7c5ed0d34fff763e5e3df65d12d2386b7abdff6619b3f9ff6de28c425`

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
  cargo test -p engine-extensions
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
