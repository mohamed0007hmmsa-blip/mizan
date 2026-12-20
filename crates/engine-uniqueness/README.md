# engine-uniqueness

Uniqueness proofs: forced propagation and exhaustive solution counting.

**Responsibility.** Proving a task has exactly one solution: deterministic forced propagation (`propagate::prove_unique`, scales to any size) and the exhaustive counter with discriminator loop (`uniqueness::check_uniqueness`/`enforce_uniqueness`, legacy path). Core drawing headline tasks are issued only with a proof from here; other families carry their own specialized certificate checkers.

**Modules.** `propagate`, `uniqueness`.

**Depends on.** `engine-core`, `engine-rules`, `engine-verify`. `engine-core` for the task model; `engine-rules` because propagation/counting are driven by rule semantics; `engine-verify` because the difficulty floor checks one-cell mutants through the real scorer.

**Must not.** Must NOT generate candidate tasks or write prompts. Generators above it propose; this crate only certifies or refutes.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- proptest is the workspace's sole *direct* external
dependency, a dev-dependency of engine-verify's property tests,
never linked into the engine. Its authors offer it under either
MIT or Apache-2.0; that choice applies to proptest only, and
Mizan itself is Apache-2.0 only.
