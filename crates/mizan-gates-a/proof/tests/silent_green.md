# Proof certificate card — `crates/mizan-gates-a/tests/silent_green.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/tests/silent_green.rs` (1857 lines, 20 functions, 2 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `52d437ffa6726bcb164ed3fcd1246eb927e3c6f77ed404f24b4fba54ce086a44`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

52 tests: silent-green registry gate scanning .rs under crates/ only, fails loudly on named forms only (short-reason ignore attributes, empty/print-only bodies, unregistered skips etc. per header).

## Explicit gap / refutation boundary

Detection claim explicitly narrowed: forms not named not claimed caught; crates/ scope only; no Lean model; reason checked for length only in named ignore forms; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-gates-a
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
