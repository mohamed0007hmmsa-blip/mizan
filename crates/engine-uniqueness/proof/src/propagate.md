# Proof certificate card — `crates/engine-uniqueness/src/propagate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-uniqueness/src/propagate.rs` (1926 lines, 47 functions, 8 inline tests at snapshot)
- **Crate:** `engine-uniqueness`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `9b8a31bb108ee8f231ff1093029e9d30305b1c6d2285166d8907321d73170c57`

## Canonical Lean file(s)

- [`lean/Propagation.lean`](../../../../lean/Propagation.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)
- [`lean/PropagatorCompleteness.lean`](../../../../lean/PropagatorCompleteness.lean)

## Capability covered

Sound contracting propagation forcing uniqueness; declared completeness scope (2026-12-23): completeness claimed only for Horn/forced-cell encodings (PropagatorCompleteness.lean), outside Horn sound but incomplete, stalled never means non-unique; scope classifier fuzz-tested against its spec Setup caps + deterministic work budget typed refusal (next16 team4)..

## Explicit gap / refutation boundary

Every Rust propagator branch not extracted; Horn completeness is about the abstract clause model, not a claim that drawing rule kinds encode as Horn clauses Grids >1,048,576 cells now stalled+refusal (safe direction)..

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-uniqueness
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
