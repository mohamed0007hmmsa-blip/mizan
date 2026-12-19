//! Uniqueness proofs: forced propagation and exhaustive solution counting.
//!
//! **Responsibility.** Proving a task has exactly one solution: deterministic forced propagation (`propagate::prove_unique`, scales to any size) and the exhaustive counter with discriminator loop (`uniqueness::check_uniqueness`/`enforce_uniqueness`, legacy path; `*_expanded` variants decide the unconstrained any-symbol domain via one fresh representative). Headline tasks are issued only with a proof from here.
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`. `engine-core` for the task model; `engine-rules` because propagation/counting are driven by rule semantics; `engine-verify` because the difficulty floor checks one-cell mutants through the real scorer.
//!
//! **Must not.** Must NOT generate candidate tasks or write prompts. Generators above it propose; this crate only certifies or refutes.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.

#![warn(missing_docs)]

pub mod independent;
pub mod propagate;
pub mod uniqueness;
