# Proof certificate card — `crates/mizan-gates-a/tests/denominator_lock.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/tests/denominator_lock.rs` (3285 lines, 61 functions, 10 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `72c0736e8491d12916cbf95ab7ec2c6a44f8af9cf913205859aa9733aa9b1771`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

14 tests: denominator lock by exact test-identifier set for all 18/18 workspace members all-targets (doctests excluded by name), fails loudly naming missing/extra identifiers; source scan retained only for quiet-5 subset (152 identifiers).

## Explicit gap / refutation boundary

No Lean model; lock update requires named diff + non-executor approval (process control, not proof); no workspace source-scan claim; identifier lock proves set equality vs lock file, not test quality/correctness; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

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
