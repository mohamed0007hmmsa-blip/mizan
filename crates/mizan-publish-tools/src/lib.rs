//! Std-only Rust port of Mizan's `tools/publish_evidence.py` (340 lines)
//! and `tools/publish_corrections.py` (620 lines), including the
//! behaviour they pull in from `tools/incident_protocol.py`,
//! `tools/integrity_seal.py` (verify path) and `tools/audit_claims.py`
//! (audit path), because the CLI output depends on all three.
//! Differential-tested against the Python originals; see REPORT.md.

pub mod audit;
pub mod evidence;
pub mod incident;
pub mod publish;
pub mod seal;
// Helpers unified into mizan-tools-shared (next32 migration,
// Flavor::Publish preserves declared differences incl. the
// empty-repeat regex bug D-RE2); domain modules stay local.
pub use mizan_tools_shared::compat::publish::{hash, json, re};

use json::Value;
use std::collections::BTreeMap;

/// Frozen manifest contents: rel path -> bytes (sorted, like the
/// Python dict built from sorted manifest paths).
pub type Contents = BTreeMap<String, Vec<u8>>;

pub fn require(cond: bool, message: String) -> Result<(), String> {
    if cond {
        Ok(())
    } else {
        Err(message)
    }
}

/// Python `_text`: non-empty stripped string.
pub fn text_value(value: Option<&Value>, what: &str) -> Result<String, String> {
    match value {
        Some(Value::Str(s)) if !s.trim().is_empty() => Ok(s.trim().to_string()),
        _ => Err(format!("{what} must be a non-empty string")),
    }
}

/// Python `_list`.
pub fn list_value<'a>(value: Option<&'a Value>, what: &str) -> Result<&'a Vec<Value>, String> {
    match value {
        Some(Value::Arr(a)) => Ok(a),
        _ => Err(format!("{what} must be a list")),
    }
}

pub fn manifest_text(contents: &Contents, rel: &str, what: &str) -> Result<String, String> {
    match contents.get(rel) {
        Some(data) => Ok(String::from_utf8_lossy(data).into_owned()),
        None => Err(format!(
            "{what}: {} is not in the frozen manifest",
            json::py_repr_str(rel)
        )),
    }
}
