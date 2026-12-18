# Dependency vulnerability scan status

Date: 2026-12-18.

- Runtime dependencies: zero external crates (std only). The
  engine binary links no third-party code.
- External packages in `Cargo.lock`: 16, all development-only,
  pulled in by `proptest` 1.12.0 (property tests in
  `engine-verify`); none is linked into the engine.
- `cargo audit` could not be completed in the preparation
  environment (tool installation did not finish; an OSV batch
  query timed out), so no "zero vulnerabilities" claim is made.
- Spot check: `rand` 0.10.5 is past the RUSTSEC-2026-0097 fix
  (patched in 0.10.1).
- The live CI workflow (`.github/workflows/ci.yml`, three jobs:
  Rust, equivalence, Lean) has no dependency-audit job, so the
  scan is a local check only:
  `cargo install cargo-audit && cargo audit`.
