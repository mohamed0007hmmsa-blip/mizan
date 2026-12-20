# Proof certificate card — `crates/engine-cli/examples/legacy_dump.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/examples/legacy_dump.rs` (589 lines, 29 functions, 4 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `17b9ffde4b261027b68d6f88a7d62b93186a834e645377002afd8477701a9ad3`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Internal executable dump/measure tool.

## Explicit gap / refutation boundary

Example output may contain private task data; not headline evidence.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
