//! Shortcut audit: nine no-global-planning baselines and their gain.
//!
//! **Responsibility.** The shortcut audit: nine baselines that solve without global planning (template, local, greedy, ...), their scores, and the gain a task gives them. Shortcut gain is a lower bound, never a claim about all shortcuts.
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-text`. `engine-core` for the model/`CellSet`; `engine-rules` and `engine-verify` to run baselines through the real checker/scorer; `engine-text` (`textgen`) because some baselines read the task description like a model would.
//!
//! **Must not.** Must NOT generate the tasks it audits (that would let the auditor choose its own exam) -- it takes tasks from above.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.

#![warn(missing_docs)]

pub mod audit;
pub mod stereotypy;
