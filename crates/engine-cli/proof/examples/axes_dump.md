# Proof certificate card — `crates/engine-cli/examples/axes_dump.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/examples/axes_dump.rs` (649 lines, 14 functions, 1 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `cfea7d501c9844503168d2370af3c302b3adb2a13357ad76c731067fed87f982`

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
