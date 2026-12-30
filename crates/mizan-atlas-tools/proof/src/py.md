# Proof certificate card — `crates/mizan-atlas-tools/src/py.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/py.rs` (2456 lines, 18 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `727c4c04bbd75de63ce874eb4a215c297f00da866ae612af14f44d4990dfeefe`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

Python-semantics helpers for atlas_remote_diff, gen_code_map, code_atlas: repr/OSError strings, splitlines, str.lower pinned to Unicode 15.0.0 (Python 3.12.3) generated tables + final-sigma rule, char slicing, approximate datetime.fromisoformat validation, UTC stamps, expanduser, lexical relpath/abspath/normalize; differential-tested vs Python original.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only. Declared limits in source: lower reverts post-Unicode-15.0 casing changes until spec upgrade under a new lock; isoformat_valid rejects week dates and compact forms; expanduser handles only ~ and ~/; relpath/abspath are lexical. Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
