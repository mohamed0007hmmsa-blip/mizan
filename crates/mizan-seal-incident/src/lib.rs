//! Rust std-only conversion of Mizan `tools/integrity_seal.py`
//! (1166 lines) and `tools/incident_protocol.py` (419 lines),
//! next30 team3. Binaries: `integrity_seal`, `incident_protocol`,
//! matching the Python CLI args, exit codes and output.
//! Helpers unified into mizan-tools-shared (next32 migration,
//! Flavor::Seal preserves declared differences incl. the
//! dumps_default leading-space bug D-J7); incident/seal stay local.

pub use mizan_tools_shared::compat::seal::{argparse, json, pyutil, sha256};
pub mod incident;
pub mod seal;
