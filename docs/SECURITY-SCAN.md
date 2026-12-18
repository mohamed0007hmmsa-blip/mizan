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
- The prepared CI workflow includes a `cargo audit` job; its
  upload is blocked by GitHub App workflow permission, so the
  scan will run in CI once that permission is granted, or
  locally with `cargo install cargo-audit && cargo audit`.
