# mizan-gates-a

Rust conversion of check_proof_map and check_organization gates. Std-only Rust, no external crates. Converted 2026-12-25 (next30) and differential-tested against the Python original in `tools/`; see the round synthesis for exact case counts and declared differences. The Python original remains until CI/docs switch to these binaries.

2026-12-26 (worker C): `check_axiom_gate` — full-corpus Lean axiom gate closing the unprinted-theorem sorryAx hole (generated `#print axioms` for every extracted declaration; fail on sorryAx, undeclared axioms, native_decide outside `allowlist/corpus_allowlist.json`, stale/duplicate allowlist entries, `import Lean`). See `src/axiom_gate.rs` for declared limits and `tests/axiom_gate.rs` for planted-fault regressions.
