//! Facade for the symbol-engine workspace: re-exports every
//! crate's modules under their old single-crate paths, so
//! `engine::drawing::generate_task`, `engine::levels::ladder_tasks`,
//! `engine::json_str` etc. keep working exactly as before the
//! workspace split (the CLI binary and the equivalence-dump
//! examples are written against this facade).
//!
//! **Responsibility.** Composition root only: the `symbol-engine`
//! binary, the examples, and this re-export surface.
//!
//! **Depends on.** All workspace crates, because it wires them
//! together. Nothing depends on this crate.
//!
//! **Must not.** Contain engine logic; new behaviour goes in the
//! owning crate and is re-exported here.
//!
//! The engine is a fixed-ruler, proof-first measurement tool for
//! language-model general capabilities: tasks are generated fresh
//! from a seed, the ideal solution is constructed with the task,
//! and a headline task is issued only when its solution is proven
//! unique. Divergence from the Python engine (`../../engine/`
//! relative to the workspace root) is a bug; Lean proofs stay in
//! `../lean/`. Std only, no external crates.
//!
//! Conventions mirroring Python: where Python raises `ValueError`
//! for an invalid construction, the plain Rust constructor panics
//! with the same message and a `try_*` variant returns
//! `Result<_, String>`. `to_dict()` becomes `to_json()` --
//! hand-rolled JSON, same keys in the same order. Remaining
//! `unwrap`/`expect` sites are proven invariants only;
//! user-supplied text goes through total parsers.
//!
//! See `../../ARCHITECTURE.md` for the dependency graph, module
//! map and data flow.

#![warn(missing_docs)]

pub use engine_audit::{audit, stereotypy};
pub use engine_complexity::{
    adaptive, adversarial, complexity, diagnostic, error_patterns, held_out, inference, levels,
    manual_tests, planning, thinking_trace,
};
pub use engine_core::{blocks, helpers, program, pyrng, pyset};
pub use engine_core::{json_escape, json_str};
pub use engine_extensions::{
    crosslingual, dataset, distort, extension, glyph, mixed, mosaic, nested, noise, relational,
};
pub use engine_generation::drawing;
pub use engine_rules::rules;
pub use engine_text::{axes, compositional, custom, prompt_ast, semantic, textgen};
pub use engine_uniqueness::{independent, propagate, uniqueness};
pub use engine_verify::{scoring, verify};

/// Provider-neutral offline replay/report analysis of result
/// JSONL (descriptive only; headline ruler unchanged).
pub mod analysis;

/// Customizable task/difficulty profiles + stratified batteries.
pub mod battery;

/// Leaderboard by capability track, never one merged number alone.
pub mod leaderboard;

/// Easy local web UI for non-programmers (key in memory only).
pub mod ui;
