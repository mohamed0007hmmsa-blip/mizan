# engine-generation

Drawing task generators: propagation path and legacy exhaustive path.

**Responsibility.** The headline generators: `generate_propagation_task` (witness-first candidates, issued only when propagation proves uniqueness) and the legacy `generate_task`/`generate_full_task`/`generate_tasks` (shape -> fill -> derived rules -> uniqueness loop). Same seed = same task as Python, RNG call order exact.

**Modules.** `drawing`.

**Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-uniqueness`, `engine-text`. `engine-core` for model/RNG/`PySet`; `engine-rules` for rule derivation/checking; `engine-verify` for task completeness; `engine-uniqueness` for the proof that gates issuing; `engine-text` because a `Task` is not finished until its description/prompt text is filled in by `textgen`.

**Must not.** Must NOT score model answers or audit shortcuts; and headline admission must re-prove uniqueness downstream; the legacy path can return `unique == false` candidates that must never enter headline measurement.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- proptest is the workspace's sole *direct* external
dependency, a dev-dependency of engine-verify's property tests,
never linked into the engine. Its authors offer it under either
MIT or Apache-2.0; that choice applies to proptest only, and
Mizan itself is Apache-2.0 only.
