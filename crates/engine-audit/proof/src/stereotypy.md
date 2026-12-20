# Proof certificate card — `crates/engine-audit/src/stereotypy.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/stereotypy.rs` (1183 lines, 51 functions, 8 inline tests at snapshot)
- **Crate:** `engine-audit`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `4edd5d0cca3f4e5243ef64f198a28f690b1ef967e58d4c21d4b3612bdc867ffc`

## Canonical Lean file(s)

- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)

## Capability covered

Diversity metrics and counting bounds.

## Explicit gap / refutation boundary

Surface stereotypy/difficulty empirical; classifier kill stands.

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
