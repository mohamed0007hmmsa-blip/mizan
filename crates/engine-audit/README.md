# engine-audit

Shortcut audit: nine no-global-planning baselines and their gain.

**Responsibility.** The shortcut audit: nine baselines that solve without global planning (template, local, greedy, ...), their scores, and the gain a task gives them. Shortcut gain is a lower bound, never a claim about all shortcuts.

**Modules.** `audit`.

**Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-text` (plus dev-dependency `engine-generation` for tests). `engine-core` for the model/`CellSet`; `engine-rules` and `engine-verify` to run baselines through the real checker/scorer; `engine-text` (`textgen`) because some baselines read the task description like a model would.

**Must not.** Must NOT generate the tasks it audits (that would let the auditor choose its own exam) -- it takes tasks from above.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- proptest is the workspace's sole *direct* external
dependency, a dev-dependency of engine-verify's property tests,
never linked into the engine. Its authors offer it under either
MIT or Apache-2.0; that choice applies to proptest only, and
Mizan itself is Apache-2.0 only.
