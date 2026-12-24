# Proof certificate card — `crates/engine-complexity/examples/shortcut_gate_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/shortcut_gate_measure.rs` (494 lines, 15 functions, 5 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `d9856a162934ebf5f0a2af80e89593e12b50caf1997bfd80ab70e59cadaab1ed`

## Canonical Lean file(s)

- [`lean/EmpiricalExamples.lean`](../../../../lean/EmpiricalExamples.lean)

## Capability covered

Governing laws of its pure helpers in lean/EmpiricalExamples.lean with Rust empirical_laws correspondence tests and fuzz round 2 fixes; the measurement/dump output itself remains empirical.

## Explicit gap / refutation boundary

Example output may contain private task data and is not headline evidence; f64 arithmetic, wall timings, downstream library behaviour and simulation outcomes are empirical, not proven.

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
