# gates-b

Rust conversion of check_premise_registry and audit_claims gates. Std-only Rust, no external crates. Converted 2026-12-25 (next30) and differential-tested against the Python original in `tools/`; see the round synthesis for exact case counts and declared differences. The Python original remains until CI/docs switch to these binaries.

2026-12-26 (worker C): `check_never_again` (never-again registry gate; bundled `registry/never_again_registry.json`, 13 classes / 9 denominators; claim-line and headline-wiring checks) and `check_no_jump` (no-jump claim checker: every assumption in Lean or a declared empirical leaf; hypothesis discharge, polarity, axiom-gate coverage). See `src/never_again.rs`, `src/no_jump.rs`, `tests/never_again_no_jump.rs`.
