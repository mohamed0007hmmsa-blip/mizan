//! Rust conversions of the small Python tools (next31 team4).
#[allow(
    clippy::type_complexity,
    clippy::collapsible_if,
    clippy::collapsible_match
)]
pub mod bayes;
pub mod common;
#[allow(
    clippy::type_complexity,
    clippy::collapsible_if,
    clippy::collapsible_match
)]
pub mod difficulty;
pub mod independent;
pub mod infer;
pub mod k_audit;
pub mod reproduce_atlas;
// Helpers unified into mizan-tools-shared (next32 migration,
// Flavor::SmallTools preserves declared differences incl. the
// float-repr infinity panic); domain modules stay local.
pub use mizan_tools_shared::compat::small_tools::{json, sha256};
