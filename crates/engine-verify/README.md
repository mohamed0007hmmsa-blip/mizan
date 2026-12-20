# engine-verify

Scoring: binary verdict, content score, form score, answer parsing.

**Responsibility.** Scoring a model's answer against a task: binary verdict (exact), content score and form score reported separately, canonical answer parsing/formatting, task completeness validation.

**Modules.** `verify`, `scoring` (adjustable relative scoring
profiles over the fixed verdict).

**Property tests.** `tests/proptest_scoring.rs` checks the
scoring core with proptest 1.12.0 (MIT OR Apache-2.0,
dev-dependency only, default-features off; exact version
pinned in the workspace `Cargo.lock`): `score_violations`
invariants, monotonicity, the `exact_ideal` characterisation,
parser robustness on arbitrary strings, and closeness-key
verdict-first dominance, at 2048-4096 generated cases per
property (`PROPTEST_CASES` overrides).

**Depends on.** `engine-core`, `engine-rules`. `engine-core` for the task model; `engine-rules` because a verdict is defined by rule satisfaction, not by string equality with the ideal.

**Must not.** Must NOT generate tasks or decide uniqueness. It judges a given drawing/answer; it never invents one.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- the workspace's only direct external crate is proptest
(MIT OR Apache-2.0), a dev-dependency of engine-verify's
property tests, never linked into the engine. Cargo.lock also lists its transitive test-only crates.
