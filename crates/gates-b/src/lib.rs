//! Rust conversions of check_premise_registry and audit_claims.
//! Helpers unified into mizan-tools-shared (next31 dedup,
//! differential 8055/8055); decls stays local (single-copy).

pub use mizan_tools_shared::compat::gates_b::{argparse, json, pytext, regex, sha256};
pub mod decls;
pub mod never_again;
pub mod no_jump;
