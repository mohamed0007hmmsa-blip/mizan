//! Scoring: binary verdict, content score, form score, answer parsing.
//!
//! **Responsibility.** Scoring a model's answer against a task: binary verdict (exact), content score and form score reported separately, canonical answer parsing/formatting, task completeness validation. Plus `scoring`: user-adjustable relative scoring profiles over the fixed verdict (Mohamed, 2026-12-18) -- the proven unique solution and deterministic right/wrong verdict never move; only the relative points for imperfect replies are configurable.
//!
//! **Depends on.** `engine-core`, `engine-rules`. `engine-core` for the task model; `engine-rules` because a verdict is defined by rule satisfaction, not by string equality with the ideal.
//!
//! **Must not.** Must NOT generate tasks or decide uniqueness. It judges a given drawing/answer; it never invents one.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Runtime std only; proptest
//! (MIT OR Apache-2.0) is a dev-dependency used solely by
//! `tests/proptest_scoring.rs`.

#![warn(missing_docs)]

pub mod scoring;
pub mod verify;

/// Bounded model checking harnesses; compiled only by Kani
/// (`cargo kani -p engine-verify -Z stubbing`), never in normal builds.
#[cfg(kani)]
mod kani_proofs;
