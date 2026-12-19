//! Complexity, held-out measurement, inference, levels and planning.
//!
//! **Responsibility.** The measurement-design layer: `complexity` (creative-complexity mechanisms with measured parameters), `held_out` (specification gap as a measured number), `inference` (reverse-inference tasks), `levels` (difficulty ladder + per-model level; the ladder calls `generate_task`), `diversity` (generator entropy/coverage/concentration, duplicates/rejection, structural similarity, held-out combinations, stratified diverse batches), `planning` (non-spatial planning: text maze, blocksworld-lite), `error_patterns` (open-ended ceiling escalation past 100% + error-pattern attack design + two-model pattern comparison), `shortcut_gate` (anti-shortcut admission gate over named cheap baselines + variant-drop audit with re-proven uniqueness).
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-uniqueness`, `engine-text`, `engine-generation`, `engine-audit`. It sits on top of the stack by design: it composes generators (`engine-generation`, `engine-text`), proofs (`engine-uniqueness`), scoring (`engine-verify`), rule text (`engine-rules`), the audit (`engine-audit`) and core vocabulary into measurement instruments.
//!
//! **Must not.** Must NOT be depended on by anything except the CLI facade; new low-level machinery belongs in the lower crate that owns it, not here.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.

#![warn(missing_docs)]

pub mod adaptive;
pub mod adversarial;
pub mod complexity;
pub mod diagnostic;
pub mod diversity;
pub mod error_patterns;
pub mod held_out;
pub mod inference;
pub mod levels;
pub mod planning;
pub mod shortcut_gate;
