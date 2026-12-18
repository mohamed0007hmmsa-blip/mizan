# engine-text

Text layer: task description/prompt, semantic, custom, compositional and axes tasks.

**Responsibility.** Everything where text and drawing meet: `textgen` (describe/prompt/prompt_symbol/read_prompt/parse -- the exact text a model sees), `semantic` (know the answer, then draw it; glyphs incl. Arabic), `custom` (any external question with a known answer), `compositional` (several parts in one grid), `axes` (orthogonal parameter axes).

**Modules.** `textgen`, `semantic`, `custom`, `compositional`, `axes`.

**Depends on.** `engine-core`, `engine-verify`, `engine-uniqueness`. `engine-core` for the task model and `CellSet`; `engine-verify` to score/validate what it builds and to parse symbol answers; `engine-uniqueness` (`propagate`) to prove its tasks unique before issuing them.

**Must not.** Must NOT depend on `engine-generation`: generation depends on this crate for task descriptions, so a back-edge would be a cycle. Shared types it needs from generation (`CellSet`) live in `engine-core` instead.

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- the workspace's sole external crate is proptest
(MIT OR Apache-2.0), a dev-dependency of engine-verify's
property tests, never linked into the engine.
