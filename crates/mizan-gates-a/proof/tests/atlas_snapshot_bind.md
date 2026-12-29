# Proof certificate card — `crates/mizan-gates-a/tests/atlas_snapshot_bind.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/tests/atlas_snapshot_bind.rs` (738 lines, 24 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `c3f8a404e8a3978b39ef7f0e30368973795edba7caa40676b8bcd062706e9064`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Integration tests for atlas_snapshot_bind on a synthetic 42-file bound set: honest create/verify/integrate-check, every tamper class refused by name (byte flip, missing, extra, symlink, manifest edit, writable, fingerprint rename, hardlink), drift/missing/symlink live files refused and enumerated, forged external_anchor and shrunk registry refused at create, deterministic call-graph generation byte-identical across runs, and verify-flips honest counted derivation plus forged-record classes refused by name (survivor-as-counted, compile-error-as-fail, unflipped, hash-mismatch, output-hash-mismatch, unknown-id, duplicate-record, renamed-duplicate, forged-id, baseline-excluded-counted); headline pass 0/11 fail 11/11 refused.

## Explicit gap / refutation boundary

Synthetic bound set only; no Lean model, no proof the tool is correct on the real bound set beyond the rung measurements recorded in the rung directories, and no Rust=Lean claim.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-gates-a --test atlas_snapshot_bind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
