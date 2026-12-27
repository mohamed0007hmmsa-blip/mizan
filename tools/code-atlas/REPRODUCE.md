# Reproduce Atlas qualification evidence (C25)

For an independent party: no Mizan-internal state is needed.
Requirements: Rust toolchain (workspace `rust-version` in
`Cargo.toml`), Lean 4.36.0 (`leanprover/lean4:v4.36.0`) for the
proof files. No Python is required: the former Python Atlas
(`tools/code_atlas.py`, 183-test suite) was archived 2026-12-26
with a SHA-256 manifest after differential conversion to Rust.

Sealed bundle: 8 files, layout preserved, plus a
`MANIFEST.sha256.json` of SHA-256 hashes:

- `crates/mizan-atlas-tools/src/bin/code_atlas.rs`
- `crates/mizan-atlas-tools/tests/atlas_cli.rs`
- `crates/gates-b/src/bin/check_premise_registry.rs` (premise_stats delegate)
- `tools/code-atlas/CodeAtlasProofs.lean`
- `tools/code-atlas/AtlasCriteriaProofs.lean`
- `tools/code-atlas/ATLAS_QUALIFICATION.md`
- `tools/code-atlas/REPRODUCE.md` (this file)
- `crates/mizan-small-tools/src/reproduce_atlas.rs` (turnkey runner)

Turnkey run (verifies the manifest, runs the Rust CLI regression
tests in a clean environment, compiles both Lean files, emits one
JSON report; a missing Lean toolchain is reported incomplete,
never a pass):

```sh
cargo run --locked -p mizan-small-tools --bin reproduce_atlas -- \
  --manifest MANIFEST.sha256.json --report report.json
# expect: exit 0, "ok": true, tests ran > 0, Lean sorryAx 0 in
# both files. Any mismatch/missing file in the manifest means
# the bundle is not the sealed bundle.
```

Manual equivalent:

```sh
cargo test --locked -p mizan-atlas-tools --test atlas_cli
# expect: test result ok (failures = report)

lean tools/code-atlas/AtlasCriteriaProofs.lean
lean tools/code-atlas/CodeAtlasProofs.lean
# expect: exit 0, every #print axioms line free of sorryAx

cargo run --locked -p mizan-atlas-tools --bin code_atlas -- \
  --root <any-rust-tree> --no-cache --audit
# expect: JSON security_audit with exact denominators;
# deviation/drift are measurements, not proof claims
```

Please report: the JSON report (or test count + pass/failures,
Lean exit codes, axiom-print counts, sorryAx count), your Rust
and Lean versions, and that you are outside the project. The
runner cannot certify its own externality; the reporting party
declares it.

C25 closes only when a party outside the project runs the above
and reports the result. Until then C25 stays partial, declared.
The 183-test Python suite is not claimed as ported test-for-test;
the Rust CLI tests plus the 2026-12-26 differential evidence
(64/73 fixture cases equal modulo Python tracebacks, 9 declared
divergences) are the current regression evidence, declared as
narrower than the archived suite.
