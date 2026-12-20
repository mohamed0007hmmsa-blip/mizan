# engine-cli

CLI binary `symbol-engine` plus the `engine` facade re-exporting every crate.

**Responsibility.** The only binary crate: `symbol-engine` (gen/semantic/custom/compositional/score, one JSON object on stdout), the equivalence-dump examples, and the `engine` library facade that re-exports every workspace crate's modules under their old single-crate paths (`engine::drawing`, `engine::levels`, ...).

**Modules.** facade + binary + examples.

**Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-uniqueness`, `engine-text`, `engine-generation`, `engine-audit`, `engine-complexity`, `engine-extensions`. Depends on all nine other crates because it is the composition root: it wires generators, text, scoring and audit into commands. Nothing depends on it.

**Must not.** Must NOT contain engine logic. If a command needs new behaviour, it goes in the owning crate and the CLI only calls it.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- proptest is the workspace's sole *direct* external
dependency, a dev-dependency of engine-verify's property tests,
never linked into the engine. Its authors offer it under either
MIT or Apache-2.0; that choice applies to proptest only, and
Mizan itself is Apache-2.0 only.
