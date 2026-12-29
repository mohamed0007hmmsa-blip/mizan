# Proof certificate card — `crates/mizan-atlas-tools/src/json.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/json.rs` (616 lines, 26 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `f3c0ff70451b09ee925257603fecca5dc9cc395c8248469113fe562aa816c1fb`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

Python-semantics JSON for atlas_remote_diff, gen_code_map, code_atlas: order-preserving Value with int/float distinction, parser with Python json error strings for common defects, duplicate keys replace at first insertion position, dumps with indent/sort_keys/ensure_ascii and Python float rendering (py_float specials Infinity/NaN for JSON, py_float_repr inf/nan for repr/str contexts), nesting capped at MAX_DEPTH 128 as typed error; differential-tested vs Python original.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only. Declared scoped-out limits in source (LOCK4 D'): integer-syntax outside i64 refused with a typed error (never degraded to float, saturated, or wrapped), nesting depth over 128 refused typed, unpaired surrogate escapes substitute U+FFFD; values built programmatically deeper than the cap are the builder's responsibility (dumps/drop recursion residual, unreachable from parsed input); declared partial wiring: repr/str-context callers outside json.rs still call py_float and render specials as Infinity/NaN until a future lock migrates them. Shared Python-semantics helpers duplicated across tool crates pending dedup. Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor.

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
