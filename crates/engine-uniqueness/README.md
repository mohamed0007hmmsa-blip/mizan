# engine-uniqueness

Uniqueness proofs: forced propagation and exhaustive solution counting.

**Responsibility.** Proving a task has exactly one solution: deterministic forced propagation (`propagate::prove_unique`, scales to any size) and the exhaustive counter with discriminator loop (`uniqueness::check_uniqueness`/`enforce_uniqueness`, legacy path). Headline tasks are issued only with a proof from here.

**Modules.** `propagate`, `uniqueness`.

**Depends on.** `engine-core`, `engine-rules`, `engine-verify`. `engine-core` for the task model; `engine-rules` because propagation/counting are driven by rule semantics; `engine-verify` because the difficulty floor checks one-cell mutants through the real scorer.

**Must not.** Must NOT generate candidate tasks or write prompts. Generators above it propose; this crate only certifies or refutes.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- the workspace's sole external crate is proptest
(MIT OR Apache-2.0), a dev-dependency of engine-verify's
property tests, never linked into the engine.
