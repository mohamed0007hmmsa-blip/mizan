//! Drawing task generators: propagation path and legacy exhaustive path.
//!
//! **Responsibility.** The headline generators: `generate_propagation_task` (witness-first candidates, issued only when propagation proves uniqueness) and the legacy `generate_task`/`generate_full_task`/`generate_tasks` (shape -> fill -> derived rules -> uniqueness loop). Same seed = same task as Python, RNG call order exact.
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-uniqueness`, `engine-text`. `engine-core` for model/RNG/`PySet`; `engine-rules` for rule derivation/checking; `engine-verify` for task completeness; `engine-uniqueness` for the proof that gates issuing; `engine-text` because a `Task` is not finished until its description/prompt text is filled in by `textgen`.
//!
//! **Must not.** Must NOT score model answers or audit shortcuts; and it must never issue a headline task without a uniqueness proof from `engine-uniqueness`.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.

#![warn(missing_docs)]

pub mod drawing;
