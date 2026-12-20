# Proof certificate card — `crates/engine-complexity/src/pcas_lc.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/pcas_lc.rs` (1926 lines, 57 functions, 13 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `de9f34b68601ffd82ca896a50f7caad4221ef315b3afe9f4bce7a24a791b8ba1`

## Canonical Lean file(s)

- [`lean/SyndromeWitness.lean`](../../../../lean/SyndromeWitness.lean)
- [`lean/Identification.lean`](../../../../lean/Identification.lean)

## Capability covered

Locked confirmation/selection-bias bounds.

## Explicit gap / refutation boundary

Pre-lock grinding/external randomness not solved.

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
