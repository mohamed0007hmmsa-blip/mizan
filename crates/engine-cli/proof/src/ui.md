# Proof certificate card — `crates/engine-cli/src/ui.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/ui.rs` (3538 lines, 91 functions, 33 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `77d25091c341704ceb9779fab97cbfed58f6514b0ae3cc6648c525766d15b284`

## Canonical Lean file(s)

- [`lean/EmpiricalCliUi.lean`](../../../../lean/EmpiricalCliUi.lean)

## Capability covered

UI governing laws in lean/EmpiricalCliUi.lean (token comparison, authority/userinfo parsing, metadata-host gate, run-count/cancel guards, header/body caps, scoring bounds) with Rust empirical_laws/fuzz_round2 correspondence tests; fuzz round 2 fixed metadata spellings (zone-id, v4-compatible, percent/non-ASCII host), malformed header lines, duplicate token parameter.

## Explicit gap / refutation boundary

Model is the pure gate layer only; HTTP transport, curl/provider behaviour (a cancelled in-flight request may still bill), DNS rebinding via public hostname, token-in-URL and plain-HTTP LAN limits remain empirical/declared.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
