# Proof certificate card — `crates/engine-cli/src/main.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/main.rs` (2349 lines, 52 functions, 11 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `a0871f91cfbe6e8a212f1f41bf1b30144ce0daa7901decf64cd6a2ec477c53b7`

## Canonical Lean file(s)

- [`lean/EmpiricalCliUi.lean`](../../../../lean/EmpiricalCliUi.lean)

## Capability covered

CLI governing laws in lean/EmpiricalCliUi.lean (caps, answer bounds, strict-JSON discipline, capped-read bound) with Rust empirical_laws/fuzz_round2 correspondence tests; fuzz round 2 fixed /dev/zero capped-read bypass, quadratic duplicate-key check, duplicate leaderboard flags, Unicode JSON whitespace.

## Explicit gap / refutation boundary

Model is the pure decision layer only; IO, downstream generators/scorers, and provider behaviour are tested, not proven; 1e999 re-serialises as null by pinned design and is rejected at the profile layer.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
