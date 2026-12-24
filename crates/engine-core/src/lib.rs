//! Core vocabulary of the symbol engine: blocks, task model, CPython-exact RNG and set table.
//!
//! **Responsibility.** The shared vocabulary every other layer speaks: `Block`/`Drawing` (one cell = colour + symbol), `Rule`/`Task` (the task model), `PyRandom` (bit-exact CPython `random.Random`), `PySet`/`CellSet` (CPython set-table order, which is part of the ruler), and the Python/JSON string helpers.
//!
//! **Depends on.** none (std only). No dependencies: this is the bottom of the graph. Everything else depends on it, so it must depend on nothing (std only).
//!
//! **Must not.** Must NOT know what a rule means, how a task is generated, scored or described. If it needs a checker or a generator, it belongs in a higher crate.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.
//!
//! **Trust boundary (audit 2026-12-20).** `Task` and friends
//! are plain operator-side data with public fields: a library
//! caller can construct or mutate `unique`, `seed`, `task_id`
//! or `ideal` freely (verified by an external probe, 5/5
//! forge paths). They are not unforgeable certificates.
//! Anything admitting a task into a headline battery must
//! re-verify it (e.g. `engine_uniqueness::uniqueness::
//! verify_task_certificate`) instead of trusting its flags,
//! and `task_id`/`seed`/`ideal` must never reach the model.

#![warn(missing_docs)]

pub mod blocks;
/// String helpers; only the root re-exports below are
/// public (audit 2026-12-20: the duplicate
/// `engine_core::helpers::*` path was tightened away; the
/// functions themselves are unchanged at the crate root).
mod helpers;
pub mod program;
pub mod pyrng;
pub mod pyset;

/// Test-support only (see `helpers::json_has_bare_nonfinite_token`);
/// absent from production builds.
#[cfg(any(test, feature = "test-support"))]
pub use helpers::json_has_bare_nonfinite_token;
pub use helpers::{
    argmax_f64, entropy_nats, finite_opt, fmt_f64, fnv1a, fnv1a_of, json_escape, json_f64,
    json_f64_prec, json_opt_f64, json_opt_f64_prec, json_str, mean_f64, py_repr_str,
    py_repr_str_list, py_repr_tuple, py_splitlines, rule_int_param, sample_var_f64, sentinel_token,
    sha256_hex, softmax_from_log_weights, splitmix64_next, summary_f64, summary_f64_signed,
    try_argmax_f64, try_rule_int_param, under_thousand, valid_json_number,
};
