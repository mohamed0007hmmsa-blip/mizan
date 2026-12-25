//! Uniqueness proofs: forced propagation and exhaustive solution counting.
//!
//! **Responsibility.** Proving a task has exactly one solution: deterministic forced propagation (`propagate::prove_unique` -- declared setup/work caps with typed refusals, and it can fail to prove; not a guarantee at any size) and the exhaustive counter with discriminator loop (`uniqueness::check_uniqueness`/`enforce_uniqueness`, legacy path; `*_expanded` variants decide the unconstrained any-symbol domain over palette + every rule-mentioned symbol + one fresh representative for all other symbols), plus `independent` (a second, deliberately non-reusing semantics implementation and brute-force counter for audit/fuzz evidence -- never itself a headline confirmation). Core drawing headline tasks are admitted only with a proof re-run from here (`verify_task_certificate`); extension families carry their own certificates verified in `engine-extensions`, so "only with a proof from here" is not universal.
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`. `engine-core` for the task model; `engine-rules` because propagation/counting are driven by rule semantics; `engine-verify` because the difficulty floor checks one-cell mutants through the real scorer.
//!
//! **Must not.** Must NOT generate candidate tasks or write prompts. Generators above it propose; this crate only certifies or refutes.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.
//!
//! **Trust boundary (audit 2026-12-20).** `UniquenessReport`
//! and friends are plain data with public fields: a caller
//! can literal-construct `unique: true`. A report is evidence
//! only when this crate produced it for that exact task;
//! admission must call `verify_task_certificate` (or the
//! prover) itself rather than trusting a supplied report or
//! a task's `unique` flag.

#![warn(missing_docs)]

pub mod independent;
pub mod propagate;
pub mod uniqueness;
