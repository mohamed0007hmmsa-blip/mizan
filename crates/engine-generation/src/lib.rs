//! Drawing task generators: propagation path and legacy exhaustive path.
//!
//! **Responsibility.** The headline generators: `generate_propagation_task` (witness-first candidates, issued only when propagation proves uniqueness) and the legacy `generate_task`/`generate_full_task`/`generate_tasks` (shape -> fill -> derived rules -> uniqueness loop). Same seed = same task as Python, RNG call order exact.
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-uniqueness`, `engine-text`. `engine-core` for model/RNG/`PySet`; `engine-rules` for rule derivation/checking; `engine-verify` for task completeness; `engine-uniqueness` for the proof that gates issuing; `engine-text` because a `Task` is not finished until its description/prompt text is filled in by `textgen`.
//!
//! **Must not.** Must NOT score model answers or audit shortcuts. `generate_propagation_task` never issues a non-unique task; the legacy path CAN return a task with `unique == false` (uniqueness loop skipped by the caller, or the check not attemptable at that size -- method `not-checked`/`unproven`). Such a task is not headline-eligible: headline admission re-proves the certificate downstream (`verify_task_certificate` / the battery gate) and must refuse it. An earlier "never issue a headline task without a proof" line hid that legacy return path. Returned tasks are plain public-field data (see `engine-core` trust boundary).
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.

#![warn(missing_docs)]

pub mod drawing;

/// Re-exported saturation observability (per-call exhaustion count).
pub use drawing::propagation_saturation_count;
