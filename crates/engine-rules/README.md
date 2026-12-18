# engine-rules

The one rule system: checkers, canonical rule text, feasibility.

**Responsibility.** Semantics of rules: `check_rule`/`check_rules`, canonical description/parsing of rule text, direction/pyramid cell geometry, feasibility validation of a rule set.

**Modules.** `rules`.

**Depends on.** `engine-core`. `engine-core` for `Block`/`Drawing`/`Rule`/`Task` and the string helpers used in evidence messages.

**Must not.** Must NOT generate tasks, score answers, or prove uniqueness. It answers only: does this drawing satisfy these rules, and how is a rule written?

Part of the symbol-engine workspace; see `../../ARCHITECTURE.md`
for the dependency graph, module map and data flow. Runtime
std only -- the workspace's sole external crate is proptest
(MIT OR Apache-2.0), a dev-dependency of engine-verify's
property tests, never linked into the engine.
