# Proof certificate card — `crates/mizan-gates-a/src/bin/check_axiom_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/src/bin/check_axiom_gate.rs` (179 lines, 1 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `0a21ef258ab3b4bc41be089731ae8c451b1175a8ea38a1a2b4d4fe7fcd87902b`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

CLI for axiom gate (--dir/--file, mandatory --allowlist, pinned Lean); wired in CI lean job 2026-12-26.

## Explicit gap / refutation boundary

Full-corpus run is minutes-scale; subset runs must declare --no-stale-check.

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
