# engine-complexity

Complexity, held-out measurement, inference, levels and planning.

**Responsibility.** The measurement-design layer: `complexity` (creative-complexity mechanisms with measured parameters), `held_out` (specification gap as a measured number), `inference` (reverse-inference tasks), `levels` (difficulty ladder + per-model level; the ladder calls `generate_task`), `diversity` (generator entropy/coverage/concentration, duplicates/rejection, structural similarity, held-out combinations, stratified diverse batches), `planning` (non-spatial planning: text maze, blocksworld-lite).

**Modules.** `complexity`, `held_out`, `inference`, `levels`, `diversity`, `planning`.

**Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-uniqueness`, `engine-text`, `engine-generation`, `engine-audit`. It sits on top of the stack by design: it composes generators (`engine-generation`, `engine-text`), proofs (`engine-uniqueness`), scoring (`engine-verify`), rule text (`engine-rules`), the audit (`engine-audit`) and core vocabulary into measurement instruments.

**Must not.** Must NOT be depended on by anything except the CLI facade; new low-level machinery belongs in the lower crate that owns it, not here.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- the workspace's sole external crate is proptest
(MIT OR Apache-2.0), a dev-dependency of engine-verify's
property tests, never linked into the engine.
