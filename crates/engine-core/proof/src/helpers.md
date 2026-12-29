# Proof certificate card — `crates/engine-core/src/helpers.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/helpers.rs` (800 lines, 39 functions, 8 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-core`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `41783e7af52129d03337588c9aedc91b2845fd7d6fc5aee58f210b74bb3159cd`

## Canonical Lean file(s)

- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)
- [`lean/HelpersDirect.lean`](../../../../lean/HelpersDirect.lean)

## Capability covered

Direct Lean mirror of every public helper (HelpersDirect.lean, 54 theorems): json_escape/json_str, py_repr_str/list/tuple, fnv1a/fnv1a_of, py_splitlines, rule_int_param (lookup+parse), finite_opt, json_opt_f64, json_f64_prec/json_opt_f64_prec, summary_f64/summary_f64_signed, fmt_f64 decision, full streaming sha256_hex (schedule/rounds/padding/wrapping bit length/hex), splitmix64_next, sentinel_token, argmax_f64 tie/NaN-panic decisions, softmax/entropy structure; differential vs executed Rust 587/587 rows shared with identifiability (team4-direct REPORT).

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; finite f64 Display/{:.prec$} formatting and exp/ln are parameters matched differentially (formatPrecRat exact for rationals equal to the f64), panic message text unmodelled, signed-zero of f64 entropy sum outside term model (differential-found -0.000000), py_repr_str != CPython for non-printable Unicode (declared in source).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-core
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
