//! Facade for the symbol-engine workspace: re-exports a subset
//! of the crates' modules under their old single-crate paths,
//! so `engine::drawing::generate_task`,
//! `engine::levels::ladder_tasks`, `engine::json_str` etc. keep
//! working exactly as before the workspace split (the CLI
//! binary and the equivalence-dump examples are written
//! against this facade).
//!
//! Audit 2026-12-20 (recounted later that day; an earlier
//! count of 41/50 was stale by one): this facade re-exports
//! 40 of the 49 public modules of the other crates. The 9
//! not re-exported
//! (`engine_complexity::{diversity, dual_witness, pcas_lc,
//! shortcut_gate, syndrome_witness, unified_witness}`,
//! `engine_extensions::general`,
//! `engine_text::{description, dsl}`) stay reachable only
//! through their owning crates; the old text claimed "every
//! crate's modules", which was false. They were deliberately
//! NOT added here: several carry certificate/verdict types,
//! and widening the facade would widen the forge surface
//! below for no caller.
//!
//! **Trust boundary.** Everything re-exported here is
//! operator-side plain data with public fields (tasks,
//! scores, uniqueness reports): a caller can forge
//! `unique=true`, a verdict or a certificate report by struct
//! literal (external probe, 5/5 paths). The issuance gates
//! hold only for code that re-verifies instead of trusting
//! flags. Example dumps under `examples/` print
//! `task_id`/`seed`/ideal rows and are internal only.
//!
//! **Responsibility.** Composition root only: the `symbol-engine`
//! binary, the examples, and this re-export surface.
//!
//! **Depends on.** All workspace crates, because it wires them
//! together. Nothing depends on this crate.
//!
//! **Must not.** Grow new measurement logic in the facade
//! itself; new behaviour goes in the owning crate and is
//! re-exported here. (This crate does own composition/report
//! logic in its four modules `analysis`, `battery`,
//! `leaderboard`, `ui` plus the binary -- an earlier "contain
//! no engine logic" line was false as written.)
//!
//! The engine is a fixed-ruler, proof-first measurement tool for
//! language-model general capabilities: tasks are generated fresh
//! from a seed, the ideal solution is constructed with the task,
//! and a headline task is issued only when its solution is proven
//! unique -- the battery gate re-proves the certificate
//! (`verify_task_certificate`) instead of trusting the flag;
//! legacy generators can still return non-unique, non-headline
//! tasks. Divergence from the Python engine (`../engine/`
//! relative to the workspace root) is a bug; Lean proofs stay in
//! `lean/` under the workspace root. Std only, no external
//! crates at runtime.
//!
//! **Empty / non-finite evidence (audit 2026-12-20).** The
//! report paths here (`analysis`, `leaderboard`, `ui`, the
//! binary) render empty or non-finite aggregates as explicit
//! `no_data`/`null`, never a bare NaN/Infinity JSON token and
//! never a numeric default. That is a rendering contract, not
//! a type guarantee: the underlying `f64` fields can still
//! carry NaN, which is weaker than `Option` -- consumers of
//! the structs must check finiteness/`no_data` themselves.
//!
//! Conventions mirroring Python: where Python raises `ValueError`
//! for an invalid construction, the plain Rust constructor panics
//! with the same message and, where a `try_*` variant exists
//! (19 at audit time, not everywhere), it returns
//! `Result<_, String>`. `to_dict()` becomes `to_json()` --
//! hand-rolled JSON, same keys in the same order. "Remaining
//! `unwrap`/`expect` sites are proven invariants only" is a
//! convention, not an audited guarantee (over a thousand sites
//! including tests); user-supplied text is meant to go through
//! total parsers, and any panic on user text is a bug.
//!
//! See `../../ARCHITECTURE.md` for the dependency graph, module
//! map and data flow.

#![warn(missing_docs)]

pub use engine_audit::{audit, stereotypy};
pub use engine_complexity::{
    adaptive, adversarial, complexity, diagnostic, error_patterns, held_out, inference, levels,
    manual_tests, planning, thinking_trace,
};
pub use engine_core::{blocks, program, pyrng, pyset};
pub use engine_core::{json_escape, json_str};
pub use engine_extensions::{
    crosslingual, dataset, distort, extension, glyph, lang_v2, mixed, mosaic, nested, noise,
    relational,
};
pub use engine_generation::drawing;
pub use engine_rules::rules;
pub use engine_text::{axes, compositional, custom, prompt_ast, semantic, textgen};
pub use engine_uniqueness::{independent, propagate, uniqueness};
pub use engine_verify::{scoring, verify};

/// Provider-neutral offline replay/report analysis of result
/// JSONL (descriptive only; headline ruler unchanged).
pub mod analysis;

/// Customizable task/difficulty profiles + stratified
/// batteries. Core-battery `strict_distinct` (default)
/// checks prompt, non-empty symbol prompt, ideal and actual
/// seed separately within one emitted battery (exact
/// equality only; near-duplicates and cross-battery repeats
/// not covered), and the output states its
/// `distinctness_guarantee` in words; opting out
/// (`strict_distinct: false` / `--allow-collisions`) is
/// stated as `none: ...` with duplicates counted.
pub mod battery;

/// Leaderboard by capability track, never one merged number alone.
pub mod leaderboard;

/// Executor/scorer battery views (schema 3: executor file
/// carries no seed/ideal/answer), cross-lingual mapped-seed
/// shuffle breaking the 4680 period, and the scorer-file
/// registry official leaderboard admission binds to.
pub mod binding;

/// Easy local web UI for non-programmers (key in memory only).
pub mod ui;
