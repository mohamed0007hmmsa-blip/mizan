# Proof certificate card — `crates/mizan-tools-shared/src/regex/mod.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-tools-shared/src/regex/mod.rs` (1755 lines, 58 functions, 4 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-tools-shared`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `3cf5f0a970c8fe3f44f62adb9ec464c8c79ef2782398e728fc5bcb90b1fd7f28`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Shared backtracking regex engine with Python re semantics (leftmost-first alternation, greedy quantifiers, ^/$ multiline, \b, character classes, capturing/non-capturing groups), now with fullmatch, find_count, find_iter/for_each_match variants and an explicit-stack matcher (silent-green rung 6 cliff fix). File grew 1216->1755 lines since card.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only — real engine logic, not an interface segment. Card's differential count (8055/8055 vs five crate copies) predates the new APIs/stack rewrite and must be re-measured before reuse.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-tools-shared
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
