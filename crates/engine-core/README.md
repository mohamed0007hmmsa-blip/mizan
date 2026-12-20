# engine-core

Core vocabulary of the symbol engine: blocks, task model, CPython-exact RNG and set table.

**Responsibility.** The shared vocabulary every other layer speaks: `Block`/`Drawing` (one cell = colour + symbol), `Rule`/`Task` (the task model), `PyRandom` (bit-exact CPython `random.Random`), `PySet`/`CellSet` (CPython set-table order, which is part of the ruler), and the Python/JSON string helpers.

**Modules.** `pyrng`, `blocks`, `program`, `pyset`, `helpers`.

**Depends on.** none (std only). No dependencies: this is the bottom of the graph. Everything else depends on it, so it must depend on nothing (std only).

**Must not.** Must NOT know what a rule means, how a task is generated, scored or described. If it needs a checker or a generator, it belongs in a higher crate.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- proptest is the workspace's sole *direct* external
dependency, a dev-dependency of engine-verify's property tests,
never linked into the engine. Its authors offer it under either
MIT or Apache-2.0; that choice applies to proptest only, and
Mizan itself is Apache-2.0 only.
