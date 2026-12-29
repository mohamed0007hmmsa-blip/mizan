# Proof certificate card — `crates/engine-complexity/src/seq_erase_v4.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/seq_erase_v4.rs` (1715 lines, 51 functions, 8 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `b8b53e68a8b1543eea57156cd6d195c20b6a03864e5d03c2a2be70af7bd764f0`

## Canonical Lean file(s)

- [`lean/SeqEraseV4.lean`](../../../../lean/SeqEraseV4.lean)

## Capability covered

SEQ-ERASE diagnostic: 8 registers mod 8, given initial state, T shuffled operations incl. irreversible ERASE-ADD/FOLD and COND, full final state asked, certificate re-parsed from prompt.

## Explicit gap / refutation boundary

Diagnostic only; exact simulator solves deterministically, no computational hardness claimed, load is coupled state without intermediate writing. Lean restricted model. Headline refused (memorization ruler pass 0/11, fail 11/11); .

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
