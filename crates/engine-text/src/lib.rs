//! Text layer: task description/prompt, semantic, custom, compositional and axes tasks.
//!
//! **Responsibility.** Everything where text and drawing meet: `textgen` (describe/prompt/prompt_symbol/read_prompt/parse -- the exact text a model sees), `semantic` (know the answer, then draw it; glyphs incl. Arabic; seed-dependent composition-block placement, seed 0 centred -- exact duplication ~58x rarer in expectation, not impossible, K4(iii-a) kill stands, and pre/post-placement semantic scores are not the same ruler), `custom` (any external question with a known answer), `compositional` (several parts in one grid), `axes` (orthogonal parameter axes), `description`/`dsl` (READ description language: canonical descriptions and regeneration -- canonical is the shortest the engine constructs, NOT a proven absolute minimum), `prompt_ast` (independent parse-back of the printed prompt and prompt-to-rules correspondence checks). (`prompt_ast` was missing from this list until the 2026-12-20 audit; the crate has 8 public modules.)
//!
//! **Depends on.** `engine-core`, `engine-verify`, `engine-uniqueness`. `engine-core` for the task model and `CellSet`; `engine-verify` to score/validate what it builds and to parse symbol answers; `engine-uniqueness` (`propagate`) to prove its tasks unique before issuing them.
//!
//! **Must not.** Must NOT depend on `engine-generation`: generation depends on this crate for task descriptions, so a back-edge would be a cycle. Shared types it needs from generation (`CellSet`) live in `engine-core` instead.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.
//!
//! **Trust boundary (audit 2026-12-20).** Tasks and result/
//! correspondence reports here are plain public-field data
//! and forgeable by literal (including a `unique` flag or a
//! clean correspondence report). Admission must re-run the
//! certificate/correspondence checks on the exact task and
//! prompt text, never trust supplied flags or reports.

#![warn(missing_docs)]

pub mod axes;
pub mod compositional;
pub mod custom;
pub mod description;
#[allow(clippy::needless_range_loop)] // grid coordinates index multiple grids
pub mod dsl;
pub mod prompt_ast;
pub mod semantic;
pub mod textgen;
