//! Shortcut audit: nine no-global-planning baselines and their gain.
//!
//! **Responsibility.** The shortcut audit (`audit`: nine baselines that solve without global planning -- template, local, greedy, ... -- their scores, and the gain a task gives them; shortcut gain is a lower bound over exactly that named class, never a claim about all shortcuts) and `stereotypy` (distribution/collapse metrics over a battery: entropy, duplicates, pairwise similarity).
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-text` (plus dev-dependency `engine-generation` for tests). `engine-core` for the model/`CellSet`; `engine-rules` and `engine-verify` to run baselines through the real checker/scorer; `engine-text` (`textgen`) because some baselines read the task description like a model would.
//!
//! **Must not.** Must NOT generate the tasks it audits (that would let the auditor choose its own exam) -- it takes tasks from above.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.
//!
//! **Empty evidence / trust boundary (audit 2026-12-20).**
//! Unlike the newer `no_data`/NaN reports in
//! `engine-complexity::diversity`, an empty battery here is
//! zeroed numeric fields plus an explicit flag ("empty
//! battery: no distribution to measure"); a consumer that
//! reads only the numbers can still mistake "nothing
//! measured" for a measured zero, so check `n_tasks`/flags.
//! Reports are plain data with public fields and are forgeable
//! by literal; they are evidence only when this crate produced
//! them for that exact input.

#![warn(missing_docs)]

pub mod audit;
pub mod stereotypy;
