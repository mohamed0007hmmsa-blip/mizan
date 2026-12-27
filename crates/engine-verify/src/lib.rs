//! Scoring: binary verdict, content score, form score, answer parsing.
//!
//! **Responsibility.** Scoring a model's answer against a task: binary verdict (exact), content score and form score reported separately, canonical answer parsing/formatting, task completeness validation. Plus `closeness` (the verdict+raw+filled-F1+baselines+excess vector, published whole, never raw alone; empty candidate F1 = 0 on any ideal with a filled cell) and `scoring`: user-adjustable relative scoring profiles over the fixed verdict (Mohamed, 2026-12-18) -- the proven unique solution and deterministic right/wrong verdict never move; only the relative points for imperfect replies are configurable.
//!
//! **Depends on.** `engine-core`, `engine-rules`. `engine-core` for the task model; `engine-rules` because a verdict is defined by rule satisfaction AND, on a task flagged unique, equality with the ideal drawing (`verify_drawing`: all rules satisfied and not (unique and drawing != ideal)) -- it is not rule satisfaction alone, and it trusts the task's forgeable `unique` flag, so admission must re-prove uniqueness before scoring (see trust boundary).
//!
//! **Must not.** Must NOT generate tasks or decide uniqueness. It judges a given drawing/answer; it never invents one.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Runtime std only; proptest is the
//! sole direct external dependency, a dev-dependency used
//! solely by `tests/proptest_scoring.rs` and never linked in.
//! Its authors offer it under either MIT or Apache-2.0; that
//! choice applies to proptest only, and Mizan itself is
//! Apache-2.0 only.
//!
//! **Trust boundary (audit 2026-12-20).** `ProfileScore`,
//! `Violations` and `WriteResult` are plain data with public
//! fields, and `score_violations` takes the verdict as a
//! caller-supplied argument: any caller can mint a
//! verdict-1.0 / exact-ideal score without a task or an
//! answer. Scores are evidence only when produced by
//! `verify_answer`/`score_with_profile` on the real reply;
//! downstream code must not accept caller-built scores.
//! Hand-built inconsistent `Violations` (e.g. form-issue map
//! non-empty but `form_issue_count == 0`) are now REJECTED
//! loudly: `Violations::validate` runs inside both
//! `exact_ideal()` and `score_violations`, so a contradiction
//! can never read as exact-ideal or take the full grade
//! (audit 2026-12-20; an earlier version of this paragraph
//! said the opposite and was stale). What validation cannot
//! fix is a consistently forged all-zero `Violations` or a
//! forged verdict argument -- those remain caller-mintable,
//! which is why scores count only when produced here from
//! the real reply. The Kani harnesses (11, `kani_proofs.rs`)
//! are bounded, were edited 2026-12-20 (cover checks, a
//! rejection harness, contract-sync fixes, overflow/fallback
//! harnesses) and have NOT been
//! re-run since -- Kani is not installed in the current
//! environment -- and the parser harnesses were never
//! verified to completion; do not cite them as proven.

#![warn(missing_docs)]

pub mod closeness;
pub mod scoring;
pub mod verify;

/// Bounded model checking harnesses; compiled only by Kani
/// (`cargo kani -p engine-verify -Z stubbing`), never in normal builds.
#[cfg(kani)]
mod kani_proofs;
