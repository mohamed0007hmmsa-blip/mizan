//! The one rule system: checkers, canonical rule text, feasibility.
//!
//! **Responsibility.** Semantics of rules: `check_rule`/`check_rules`, canonical description/parsing of rule text, direction/pyramid cell geometry, feasibility validation of a rule set.
//!
//! **Depends on.** `engine-core`. `engine-core` for `Block`/`Drawing`/`Rule`/`Task` and the string helpers used in evidence messages.
//!
//! **Must not.** Must NOT generate tasks, score answers, or prove uniqueness. It answers only: does this drawing satisfy these rules, and how is a rule written?
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.

#![warn(missing_docs)]

pub mod rules;
