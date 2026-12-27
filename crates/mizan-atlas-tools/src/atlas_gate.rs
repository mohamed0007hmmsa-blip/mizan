//! Atlas registration-gate decision layer (v3 layers + v4 residuals)
//! and triple-binding self-registry, integrated 2026-12-27 from the
//! isolated prototypes in `mizan-heartbeat-20261227-0135/a-repair`
//! (gate v3) and `mizan-deepest-20261227/a-atlas` (gate v4 residuals
//! and self-binding). Developed, not copied: the prototypes were
//! Python drivers around compiled Lean checker binaries; this module
//! is the pure Rust decision/registry layer only.
//!
//! What is integrated here, and what is deliberately not:
//!
//! * Integrated: the fail-closed verdict logic. Given the evidence of
//!   every mandatory layer (sandbox state, compile exit, sorry
//!   warning, trusted-checker exit and output, kernel-recheck exit,
//!   textual structure defaults, sorry atoms), [`evaluate_gate`]
//!   accepts only when every layer is present and clean. The v4
//!   residual rules are enforced exactly: a field default must
//!   materialise as the exact `proj._default` / `proj._autoParam`
//!   constant (suffix existence is not enough), any orphan
//!   `_default`/`_autoParam` constant refuses, an autoParam whose
//!   elaboration is not reported `ok` refuses (dependent, parametric
//!   and elaboration-failure cases included), and sorry atoms refuse.
//!   Cross-checks the prototype did not have: duplicate constants or
//!   fields, unknown or malformed checker lines, a `FIELD` claiming
//!   `ok` for a default constant that is absent from the constant
//!   list, and orphan defaults recomputed from the constant list
//!   rather than trusted from the checker output.
//! * Integrated: the self-binding registry. Every segment, Atlas's
//!   own included with no exemption, binds code bytes, Lean content,
//!   explanation, gate verdict, checker identity and toolchain into
//!   one record hash ([`make_binding_record`]); [`verify_registry`]
//!   re-derives every record from the actual contents and refuses on
//!   any component change, deletion, swap, duplicate, unknown or
//!   suffix-forged id, unregistered segment, or root-hash mismatch
//!   against an externally anchored root. The canonical encoding is
//!   length-prefixed fields (as in `atlas_contract`), not the
//!   prototype's JSON serialisation, so record hashes differ from
//!   the prototype; no product registry existed to migrate.
//! * Not integrated, declared: executing Lean. Compiling a submitted
//!   body, running the trusted environment checker (which elaborates
//!   body tactic syntax and therefore executes body macro code), and
//!   the kernel recheck must run inside the v3 sandbox (bwrap, no
//!   network, write only in a work directory) before their evidence
//!   reaches [`evaluate_gate`]. This module never compiles or
//!   elaborates anything, and an unsandboxed or unavailable sandbox
//!   state refuses. Wiring a sandboxed runner, building the checker
//!   from its Lean source in product, measuring honest cost on the
//!   real segments, and anchoring the registry root outside the
//!   registry (a pending decision) remain open; until then this is a
//!   decision layer, not a claim that any segment passed the gate.
//! * Declared limit, same as the prototype: a hash is not a
//!   signature. Rewriting contents and registry together passes
//!   [`verify_registry`] when no external root anchor is supplied;
//!   the report says so (`anchor_present == false`) instead of
//!   hiding it, and only an anchored clean report may be read as
//!   rewrite-resistant.

use crate::hash::sha256_hex;
use std::collections::BTreeSet;

/// Axioms a body constant may depend on. Anything else refuses.
pub const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Whether the compile/checker/recheck evidence was produced inside
/// the sandbox. Only `Sandboxed` can ever accept; the other states
/// are recorded evidence of a missing layer, never a fallback path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SandboxState {
    /// Evidence produced inside the sandbox.
    Sandboxed,
    /// Evidence produced without the sandbox: refuse.
    Unsandboxed,
    /// Sandbox could not be established: refuse.
    Unavailable,
}

/// Evidence for one submitted body, one field per mandatory layer.
/// `None` exits mean the layer did not run and refuse.
#[derive(Clone, Debug)]
pub struct GateEvidence {
    /// Sandbox state under which all other evidence was produced.
    pub sandbox: SandboxState,
    /// Lean compile exit code of the verbatim body file.
    pub compile_exit: Option<i32>,
    /// Compile output contained a declaration-uses-sorry warning.
    pub sorry_warning: bool,
    /// Trusted environment-checker exit code.
    pub checker_exit: Option<i32>,
    /// Trusted-checker stdout (hex-encoded names, one fact per line).
    pub checker_output: String,
    /// Kernel-recheck (leanchecker) exit code.
    pub leanchecker_exit: Option<i32>,
    /// Textual structure/class field defaults, as projection names
    /// such as `S.bad` (see [`textual_defaults`]).
    pub textual_defaults: Vec<String>,
    /// Sorry atoms found in the body text (see [`sorry_atoms`]).
    pub sorry_atoms: Vec<String>,
}

/// Gate verdict: accepted only with zero reasons. Reasons are named
/// and sorted so a refusal is auditable, never a bare boolean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GateVerdict {
    /// True only when every mandatory layer was present and clean.
    pub accepted: bool,
    /// Named refusal reasons; empty exactly when accepted.
    pub reasons: Vec<String>,
}

fn unhex(s: &str) -> Option<String> {
    if !s.len().is_multiple_of(2) {
        return None;
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(s.len() / 2);
    let mut i = 0;
    while i < bytes.len() {
        let hi = (bytes[i] as char).to_digit(16)?;
        let lo = (bytes[i + 1] as char).to_digit(16)?;
        out.push((hi * 16 + lo) as u8);
        i += 2;
    }
    String::from_utf8(out).ok()
}

/// Textual structure/class field defaults as projection names, for
/// the cross-check against the environment. Namespace-aware for
/// simple bodies, matching the prototype: macro-generated structures
/// are invisible here and must be caught by the environment layer,
/// which is why this list is an additional requirement, never the
/// only one.
pub fn textual_defaults(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut ns: Vec<String> = Vec::new();
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("namespace ") {
            let name: String = rest
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.')
                .collect();
            if !name.is_empty() {
                ns.push(name);
                i += 1;
                continue;
            }
        }
        if (trimmed == "end" || trimmed.starts_with("end ")) && !ns.is_empty() {
            ns.pop();
            i += 1;
            continue;
        }
        let decl = trimmed
            .strip_prefix("structure ")
            .or_else(|| trimmed.strip_prefix("class "));
        if let Some(rest) = decl {
            let name: String = rest
                .chars()
                .take_while(|c| {
                    c.is_alphanumeric() || *c == '_' || *c == '«' || *c == '»' || *c == '.'
                })
                .collect();
            if !name.is_empty() {
                let full = if ns.is_empty() {
                    name
                } else {
                    format!("{}.{}", ns.join("."), name)
                };
                i += 1;
                while i < lines.len() {
                    let fl = lines[i];
                    if !fl.trim().is_empty() && !fl.starts_with(char::is_whitespace) {
                        break;
                    }
                    if let Some(field) = textual_field_default(fl) {
                        out.push(format!("{full}.{field}"));
                    }
                    i += 1;
                }
                continue;
            }
        }
        i += 1;
    }
    out
}

fn textual_field_default(line: &str) -> Option<String> {
    if !line.starts_with(char::is_whitespace) {
        return None;
    }
    let trimmed = line.trim();
    let assign = trimmed.find(":=")?;
    let before = &trimmed[..assign];
    let colon = before.find(':')?;
    let field = before[..colon].trim();
    if field.is_empty()
        || !field
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '«' || c == '»' || c == ' ')
    {
        return None;
    }
    Some(field.to_string())
}

/// End index (exclusive) of a raw string literal starting at `i`
/// (`r"..."` or `r#"..."#` with matching hash count), if one starts
/// there.
fn raw_string_end(chars: &[char], i: usize) -> Option<usize> {
    let mut j = i + 1;
    let mut hashes = 0usize;
    while j < chars.len() && chars[j] == '#' {
        hashes += 1;
        j += 1;
    }
    if j >= chars.len() || chars[j] != '"' {
        return None;
    }
    j += 1;
    while j < chars.len() {
        if chars[j] == '"' {
            let mut k = j + 1;
            let mut closing = 0usize;
            while k < chars.len() && chars[k] == '#' && closing < hashes {
                closing += 1;
                k += 1;
            }
            if closing == hashes {
                return Some(k);
            }
        }
        j += 1;
    }
    Some(chars.len())
}

/// Sorry atoms (`sorryAx`, `sorry`, `admit`) outside comments and
/// strings, sorted and deduplicated. This scan is an additional
/// layer only: the environment and elaboration checks are what catch
/// dynamically built names, which leave no atom in the text.
pub fn sorry_atoms(text: &str) -> Vec<String> {
    let mut cleaned = String::with_capacity(text.len());
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '/' && i + 1 < chars.len() && chars[i + 1] == '-' {
            // Block comment, nested as in Lean.
            let mut depth = 1usize;
            i += 2;
            while i < chars.len() && depth > 0 {
                if chars[i] == '/' && i + 1 < chars.len() && chars[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '-' && i + 1 < chars.len() && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            cleaned.push(' ');
        } else if chars[i] == '-' && i + 1 < chars.len() && chars[i + 1] == '-' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            cleaned.push(' ');
        } else if chars[i] == 'r'
            && (i == 0 || !(chars[i - 1].is_alphanumeric() || chars[i - 1] == '_'))
            && i + 1 < chars.len()
            && (chars[i + 1] == '"' || chars[i + 1] == '#')
            && raw_string_end(&chars, i).is_some()
        {
            // Raw string literal r"..." or r#"..."#: contents are
            // not atoms.
            i = raw_string_end(&chars, i).unwrap_or(chars.len());
            cleaned.push_str("\"\"");
        } else if chars[i] == '\'' && i + 2 < chars.len() && chars[i + 2] == '\'' {
            // Character literal such as '"': not a string start.
            cleaned.push(' ');
            i += 3;
        } else if chars[i] == '"' {
            i += 1;
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' {
                    i += 1;
                }
                i += 1;
            }
            i = (i + 1).min(chars.len());
            cleaned.push_str("\"\"");
        } else {
            cleaned.push(chars[i]);
            i += 1;
        }
    }
    let mut found = BTreeSet::new();
    for word in cleaned.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
        if matches!(word, "sorryAx" | "sorry" | "admit") {
            found.insert(word.to_string());
        }
    }
    found.into_iter().collect()
}

struct FieldFact {
    proj: String,
    def_status: String,
    auto_status: String,
}

/// Decide the gate verdict from layer evidence. Fail-closed: every
/// missing, malformed, duplicated or unclean fact adds a named
/// reason, and acceptance requires zero reasons.
pub fn evaluate_gate(ev: &GateEvidence) -> GateVerdict {
    let mut reasons: Vec<String> = Vec::new();
    if ev.sandbox != SandboxState::Sandboxed {
        reasons.push("sandbox_not_established".to_string());
    }
    if ev.compile_exit != Some(0) {
        reasons.push("compile_failure".to_string());
    }
    if ev.sorry_warning {
        reasons.push("sorry_warning".to_string());
    }
    if ev.checker_exit != Some(0) {
        reasons.push("checker_failure".to_string());
    }
    if ev.leanchecker_exit != Some(0) {
        reasons.push("leanchecker_failure".to_string());
    }
    if ev.checker_output.len() > 16 * 1024 * 1024 {
        reasons.push("checker_output_too_large".to_string());
    }
    for atom in &ev.sorry_atoms {
        reasons.push(format!("sorry_atom:{atom}"));
    }

    let mut consts: BTreeSet<String> = BTreeSet::new();
    let mut fields: Vec<FieldFact> = Vec::new();
    let mut field_projs: BTreeSet<String> = BTreeSet::new();
    let mut total: Option<usize> = None;
    for line in ev.checker_output.lines() {
        let parts: Vec<&str> = line.split(' ').collect();
        match parts.as_slice() {
            ["CONST", name_hex, kind] | ["CONST", name_hex, kind, _] => {
                let Some(name) = unhex(name_hex).filter(|n| !n.is_empty()) else {
                    reasons.push("malformed_const_line".to_string());
                    continue;
                };
                if !matches!(
                    *kind,
                    "axiom"
                        | "def"
                        | "theorem"
                        | "opaque"
                        | "quot"
                        | "inductive"
                        | "ctor"
                        | "recursor"
                ) {
                    reasons.push(format!("unknown_const_kind:{name}"));
                }
                if *kind == "axiom" {
                    reasons.push(format!("axiom_declared_in_body:{name}"));
                }
                if parts.len() == 4 {
                    for ax_hex in parts[3].split(',').filter(|h| !h.is_empty()) {
                        match unhex(ax_hex) {
                            Some(ax) if ALLOWED_AXIOMS.contains(&ax.as_str()) => {}
                            Some(ax) => {
                                reasons.push(format!("bad_axiom:{name}:{ax}"));
                            }
                            None => reasons.push("malformed_axiom_list".to_string()),
                        }
                    }
                }
                if !consts.insert(name.clone()) {
                    reasons.push(format!("duplicate_const:{name}"));
                }
            }
            ["AUTOPARAM_REPR_BAD", name_hex] => match unhex(name_hex) {
                Some(name) => reasons.push(format!("autoparam_repr_bad:{name}")),
                None => reasons.push("malformed_autoparam_line".to_string()),
            },
            ["FIELD", struct_hex, proj_hex, def_status, auto_status] => {
                let (Some(struct_name), Some(proj)) = (
                    unhex(struct_hex).filter(|n| !n.is_empty()),
                    unhex(proj_hex).filter(|n| !n.is_empty()),
                ) else {
                    reasons.push("malformed_field_line".to_string());
                    continue;
                };
                let _ = struct_name;
                if !field_projs.insert(proj.clone()) {
                    reasons.push(format!("duplicate_field:{proj}"));
                }
                if !matches!(*def_status, "none" | "ok") {
                    reasons.push(format!(
                        "default_{}:{proj}",
                        def_status.split(':').next().unwrap_or(def_status)
                    ));
                }
                if !matches!(*auto_status, "none" | "ok") {
                    reasons.push(format!(
                        "autoparam_{}:{proj}",
                        auto_status.split(':').next().unwrap_or(auto_status)
                    ));
                }
                fields.push(FieldFact {
                    proj,
                    def_status: def_status.to_string(),
                    auto_status: auto_status.to_string(),
                });
            }
            ["ORPHAN_DEFAULT", name_hex] => match unhex(name_hex) {
                Some(name) => reasons.push(format!("orphan_default:{name}")),
                None => reasons.push("malformed_orphan_line".to_string()),
            },
            ["TOTAL", n] => {
                if total.is_some() {
                    reasons.push("duplicate_total".to_string());
                }
                match n.parse::<usize>() {
                    Ok(v) => total = Some(v),
                    Err(_) => reasons.push("malformed_total".to_string()),
                }
            }
            _ => {
                if !line.trim().is_empty() {
                    reasons.push("unknown_checker_line".to_string());
                }
            }
        }
    }
    match total {
        None => reasons.push("checker_total_missing".to_string()),
        Some(t) if t != consts.len() => {
            reasons.push(format!("checker_total_mismatch:{t}!={}", consts.len()));
        }
        _ => {}
    }
    // A claimed materialisation must name a real constant, checked
    // after the whole output is parsed so line order cannot hide it.
    for f in &fields {
        if f.def_status == "ok" && !consts.contains(&format!("{}._default", f.proj)) {
            reasons.push(format!("default_const_absent:{}", f.proj));
        }
        if f.auto_status == "ok" && !consts.contains(&format!("{}._autoParam", f.proj)) {
            reasons.push(format!("autoparam_const_absent:{}", f.proj));
        }
    }
    // Orphans recomputed, not trusted from the checker output: any
    // default constant that is not the exact default of a real field
    // refuses, including suffix-forged names.
    let known: BTreeSet<String> = fields
        .iter()
        .flat_map(|f| {
            [
                format!("{}._default", f.proj),
                format!("{}._autoParam", f.proj),
            ]
        })
        .collect();
    for name in &consts {
        if (name.ends_with("._default") || name.ends_with("._autoParam")) && !known.contains(name) {
            reasons.push(format!("orphan_default_recomputed:{name}"));
        }
    }
    // Every textual default must materialise exactly.
    for proj in &ev.textual_defaults {
        match fields.iter().find(|f| &f.proj == proj) {
            None => reasons.push(format!("textual_default_no_field:{proj}")),
            Some(f) if f.def_status != "ok" && f.auto_status != "ok" => {
                reasons.push(format!("default_unmaterialized:{proj}"));
            }
            _ => {}
        }
    }
    reasons.sort();
    reasons.dedup();
    GateVerdict {
        accepted: reasons.is_empty(),
        reasons,
    }
}

// ------------------------------------------------------- self-binding

/// Actual contents of one segment, as read from disk by the caller.
/// Hashes are derived here, never trusted from the record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentContent {
    /// Exact segment id; suffixes never match another id.
    pub segment_id: String,
    /// Code bytes of the segment.
    pub code: Vec<u8>,
    /// Lean content bound to the segment.
    pub lean: Vec<u8>,
    /// Explanation bound to the segment.
    pub explanation: Vec<u8>,
    /// Gate verdict for the segment: `accept` or `reject`.
    pub gate_verdict: String,
    /// SHA-256 of the checker identity that produced the verdict.
    pub checker_sha256: String,
    /// Toolchain identity, for example `lean-4.36.0`.
    pub toolchain: String,
}

/// One registry record: component hashes plus the binding hash over
/// every field. Any single-field change breaks the binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BindingRecord {
    /// Exact segment id.
    pub segment_id: String,
    /// SHA-256 of the code bytes.
    pub code_sha256: String,
    /// SHA-256 of the Lean content.
    pub lean_sha256: String,
    /// SHA-256 of the explanation.
    pub explanation_sha256: String,
    /// Gate verdict: `accept` or `reject`.
    pub gate_verdict: String,
    /// SHA-256 of the checker identity.
    pub checker_sha256: String,
    /// Toolchain identity.
    pub toolchain: String,
    /// Binding hash over all fields above.
    pub binding_sha256: String,
}

fn push_field(buf: &mut Vec<u8>, name: &str, value: &[u8]) {
    buf.extend_from_slice(name.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(value.len() as u64).to_le_bytes());
    buf.extend_from_slice(value);
}

fn binding_hash(rec: &BindingRecord) -> String {
    let mut buf = Vec::new();
    push_field(&mut buf, "segment_id", rec.segment_id.as_bytes());
    push_field(&mut buf, "code_sha256", rec.code_sha256.as_bytes());
    push_field(&mut buf, "lean_sha256", rec.lean_sha256.as_bytes());
    push_field(
        &mut buf,
        "explanation_sha256",
        rec.explanation_sha256.as_bytes(),
    );
    push_field(&mut buf, "gate_verdict", rec.gate_verdict.as_bytes());
    push_field(&mut buf, "checker_sha256", rec.checker_sha256.as_bytes());
    push_field(&mut buf, "toolchain", rec.toolchain.as_bytes());
    sha256_hex(&buf)
}

/// Build the registry record for actual segment contents.
pub fn make_binding_record(content: &SegmentContent) -> BindingRecord {
    let mut rec = BindingRecord {
        segment_id: content.segment_id.clone(),
        code_sha256: sha256_hex(&content.code),
        lean_sha256: sha256_hex(&content.lean),
        explanation_sha256: sha256_hex(&content.explanation),
        gate_verdict: content.gate_verdict.clone(),
        checker_sha256: content.checker_sha256.clone(),
        toolchain: content.toolchain.clone(),
        binding_sha256: String::new(),
    };
    rec.binding_sha256 = binding_hash(&rec);
    rec
}

/// Root hash over the sorted binding hashes. Meaningful only when
/// anchored outside the registry; see the module limit note.
pub fn registry_root_hash(records: &[BindingRecord]) -> String {
    let mut hashes: Vec<&str> = records.iter().map(|r| r.binding_sha256.as_str()).collect();
    hashes.sort_unstable();
    let mut buf = Vec::new();
    for h in hashes {
        push_field(&mut buf, "binding", h.as_bytes());
    }
    sha256_hex(&buf)
}

/// Registry verification report. `ok_ids` are segments re-derived
/// clean from actual contents; every other expected segment has a
/// named reason in `bad`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegistryReport {
    /// Segment ids verified clean, sorted.
    pub ok_ids: Vec<String>,
    /// `(id, reason)` refusals, sorted.
    pub bad: Vec<(String, String)>,
    /// Whether an external root anchor was supplied. Without one, a
    /// clean report does not resist rewriting contents and registry
    /// together, and must not be read as if it did.
    pub anchor_present: bool,
}

impl RegistryReport {
    /// Clean against the supplied contents and expected ids. This
    /// alone is not rewrite resistance; see `anchor_present`.
    pub fn is_clean(&self) -> bool {
        self.bad.is_empty()
    }

    /// Clean and anchored: the only form that resists a joint
    /// rewrite of contents and registry.
    pub fn is_anchored_clean(&self) -> bool {
        self.anchor_present && self.bad.is_empty()
    }
}

fn valid_segment_id(id: &str) -> bool {
    !id.is_empty() && id.trim() == id && !id.chars().any(|c| c.is_control() || c.is_whitespace())
}

fn valid_sha256(s: &str) -> bool {
    s.len() == 64
        && s.chars()
            .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
}

/// Verify a registry against actual contents and the expected id
/// set. The expected set is mandatory so deleting a record and its
/// content together is still caught; the root anchor is what catches
/// rewriting everything together, and its absence is reported.
pub fn verify_registry(
    records: &[BindingRecord],
    contents: &[SegmentContent],
    expected_ids: &[String],
    expected_root: Option<&str>,
) -> RegistryReport {
    let mut bad: Vec<(String, String)> = Vec::new();
    let mut expected: BTreeSet<String> = BTreeSet::new();
    for id in expected_ids {
        if !valid_segment_id(id) {
            bad.push((id.clone(), "invalid_expected_id".to_string()));
        }
        if !expected.insert(id.clone()) {
            bad.push((id.clone(), "duplicate_expected_id".to_string()));
        }
    }
    if expected.is_empty() {
        bad.push(("<expected>".to_string(), "empty_expected_set".to_string()));
    }
    let mut content_by_id: std::collections::BTreeMap<&str, &SegmentContent> =
        std::collections::BTreeMap::new();
    for c in contents {
        if content_by_id.insert(c.segment_id.as_str(), c).is_some() {
            bad.push((c.segment_id.clone(), "duplicate_content".to_string()));
        }
        if !expected.contains(&c.segment_id) {
            bad.push((c.segment_id.clone(), "unregistered_segment".to_string()));
        }
    }
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut ok_ids: Vec<String> = Vec::new();
    for rec in records {
        let sid = rec.segment_id.clone();
        if !seen.insert(sid.clone()) {
            bad.push((sid, "duplicate_id".to_string()));
            continue;
        }
        if !valid_segment_id(&sid) {
            bad.push((sid, "invalid_segment_id".to_string()));
            continue;
        }
        if !expected.contains(&sid) {
            bad.push((sid, "unknown_segment_id".to_string()));
            continue;
        }
        if !matches!(rec.gate_verdict.as_str(), "accept" | "reject") {
            bad.push((sid, "invalid_gate_verdict".to_string()));
            continue;
        }
        if !valid_sha256(&rec.checker_sha256) || !valid_sha256(&rec.binding_sha256) {
            bad.push((sid, "invalid_hash_field".to_string()));
            continue;
        }
        if rec.toolchain.is_empty() {
            bad.push((sid, "empty_toolchain".to_string()));
            continue;
        }
        if binding_hash(rec) != rec.binding_sha256 {
            bad.push((sid, "binding_hash_mismatch".to_string()));
            continue;
        }
        let Some(content) = content_by_id.get(sid.as_str()) else {
            bad.push((sid, "missing_content".to_string()));
            continue;
        };
        let fresh = make_binding_record(content);
        if fresh != *rec {
            let mut diff = Vec::new();
            if fresh.code_sha256 != rec.code_sha256 {
                diff.push("code");
            }
            if fresh.lean_sha256 != rec.lean_sha256 {
                diff.push("lean");
            }
            if fresh.explanation_sha256 != rec.explanation_sha256 {
                diff.push("explanation");
            }
            if fresh.gate_verdict != rec.gate_verdict {
                diff.push("gate_verdict");
            }
            if fresh.checker_sha256 != rec.checker_sha256 {
                diff.push("checker");
            }
            if fresh.toolchain != rec.toolchain {
                diff.push("toolchain");
            }
            bad.push((sid, format!("component_mismatch:{}", diff.join(","))));
            continue;
        }
        ok_ids.push(sid);
    }
    for id in &expected {
        if !seen.contains(id) {
            bad.push((id.clone(), "missing_record".to_string()));
        }
    }
    if let Some(root) = expected_root {
        if registry_root_hash(records) != root {
            bad.push(("<root>".to_string(), "root_hash_mismatch".to_string()));
        }
    }
    ok_ids.sort();
    bad.sort();
    bad.dedup();
    RegistryReport {
        ok_ids,
        bad,
        anchor_present: expected_root.is_some(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(s: &str) -> String {
        s.bytes().map(|b| format!("{b:02x}")).collect()
    }

    fn honest_evidence() -> GateEvidence {
        // One honest field default, materialised exactly, clean axioms.
        let output = format!(
            "CONST {} inductive \nCONST {} def {}\nCONST {} def \nFIELD {} {} ok none\nTOTAL 3\n",
            hex("S"),
            hex("S.n._default"),
            hex("propext"),
            hex("S.n"),
            hex("S"),
            hex("S.n"),
        );
        GateEvidence {
            sandbox: SandboxState::Sandboxed,
            compile_exit: Some(0),
            sorry_warning: false,
            checker_exit: Some(0),
            checker_output: output,
            leanchecker_exit: Some(0),
            textual_defaults: vec!["S.n".to_string()],
            sorry_atoms: Vec::new(),
        }
    }

    #[test]
    fn honest_gate_evidence_accepts() {
        let v = evaluate_gate(&honest_evidence());
        assert!(v.accepted, "reasons: {:?}", v.reasons);
        assert!(v.reasons.is_empty());
    }

    #[test]
    fn gate_attacks_all_refuse() {
        // Each mutation is one planted attack on the honest evidence;
        // every one must refuse with a named reason.
        let mut attacks: Vec<(&str, GateEvidence)> = Vec::new();
        let mut add = |name: &'static str, f: &dyn Fn(&mut GateEvidence)| {
            let mut ev = honest_evidence();
            f(&mut ev);
            attacks.push((name, ev));
        };
        add("unsandboxed", &|ev| ev.sandbox = SandboxState::Unsandboxed);
        add("sandbox_unavailable", &|ev| {
            ev.sandbox = SandboxState::Unavailable
        });
        add("compile_failure", &|ev| ev.compile_exit = Some(1));
        add("compile_missing", &|ev| ev.compile_exit = None);
        add("sorry_warning", &|ev| ev.sorry_warning = true);
        add("checker_failure", &|ev| ev.checker_exit = Some(1));
        add("checker_missing", &|ev| ev.checker_exit = None);
        add("leanchecker_failure", &|ev| ev.leanchecker_exit = Some(1));
        add("leanchecker_missing", &|ev| ev.leanchecker_exit = None);
        add("sorry_atom", &|ev| {
            ev.sorry_atoms = vec!["sorryAx".to_string()]
        });
        add("empty_checker_output", &|ev| ev.checker_output.clear());
        add("total_mismatch", &|ev| {
            ev.checker_output = ev.checker_output.replace("TOTAL 3", "TOTAL 4")
        });
        add("duplicate_total", &|ev| {
            ev.checker_output.push_str("TOTAL 3\n")
        });
        add("unknown_line", &|ev| {
            ev.checker_output.push_str("SURPRISE ok\n")
        });
        add("malformed_hex", &|ev| {
            ev.checker_output.push_str("CONST zz def \n")
        });
        add("duplicate_const", &|ev| {
            ev.checker_output = ev.checker_output.replace("TOTAL 3", "TOTAL 4");
            ev.checker_output
                .push_str(&format!("CONST {} def \n", hex("S.n")));
        });
        add("axiom_declared", &|ev| {
            ev.checker_output = ev.checker_output.replace(
                &format!("CONST {} def", hex("S.n")),
                &format!("CONST {} axiom", hex("S.n")),
            )
        });
        add("bad_axiom", &|ev| {
            ev.checker_output = ev.checker_output.replace(&hex("propext"), &hex("sorryAx"))
        });
        add("orphan_reported", &|ev| {
            ev.checker_output
                .push_str(&format!("ORPHAN_DEFAULT {}\n", hex("X.S.n._default")))
        });
        add("orphan_suffix_forge_unreported", &|ev| {
            // Suffix-forged default constant the checker forgot to
            // flag: recomputation must still refuse.
            ev.checker_output = ev.checker_output.replace("TOTAL 3", "TOTAL 4");
            ev.checker_output
                .push_str(&format!("CONST {} def \n", hex("X.S.n._default")));
        });
        add("default_badtype", &|ev| {
            ev.checker_output = ev.checker_output.replace(" ok none", " badtype:aa:bb none")
        });
        add("default_badkind", &|ev| {
            ev.checker_output = ev.checker_output.replace(" ok none", " badkind none")
        });
        add("autoparam_badaxiom", &|ev| {
            ev.checker_output = ev
                .checker_output
                .replace(" ok none", &format!(" none badaxiom:{}", hex("sorryAx")))
        });
        add("autoparam_dependent", &|ev| {
            ev.checker_output = ev.checker_output.replace(" ok none", " none dependent")
        });
        add("autoparam_elabfail", &|ev| {
            ev.checker_output = ev.checker_output.replace(" ok none", " none elabfail:aa")
        });
        add("autoparam_repr_bad", &|ev| {
            ev.checker_output
                .push_str(&format!("AUTOPARAM_REPR_BAD {}\n", hex("S.n._autoParam")))
        });
        add("default_unmaterialized", &|ev| {
            ev.checker_output = ev.checker_output.replace(" ok none", " none none")
        });
        add("textual_default_no_field", &|ev| {
            ev.textual_defaults = vec!["S.other".to_string()]
        });
        add("field_ok_but_const_absent", &|ev| {
            // FIELD claims ok, but the default constant is not listed.
            ev.checker_output = ev.checker_output.replace(
                &format!("CONST {} def {}", hex("S.n._default"), hex("propext")),
                &format!("CONST {} def ", hex("S.m")),
            );
        });
        add("duplicate_field", &|ev| {
            ev.checker_output
                .push_str(&format!("FIELD {} {} ok none\n", hex("S"), hex("S.n")));
        });
        assert_eq!(attacks.len(), 30);
        for (name, ev) in &attacks {
            let v = evaluate_gate(ev);
            assert!(!v.accepted, "attack {name} was accepted");
            assert!(!v.reasons.is_empty(), "attack {name} refused unnamed");
        }
    }

    #[test]
    fn textual_extraction_matches_prototype_cases() {
        let body = "namespace NS\nstructure S where\n  bad : False := evil\n  n : Nat\nend NS\nclass C where\n  k : Nat := 3\ntheorem t : True := trivial -- sorryAx in comment\n";
        assert_eq!(textual_defaults(body), vec!["NS.S.bad", "C.k"]);
        assert!(sorry_atoms(body).is_empty());
        assert_eq!(
            sorry_atoms("theorem t : False := sorryAx False true\n"),
            vec!["sorryAx"]
        );
        assert_eq!(sorry_atoms("example : True := by admit\n"), vec!["admit"]);
        assert!(sorry_atoms("theorem t : True := trivial -- sorry\n").is_empty());
        assert!(sorry_atoms("def s := \"sorryAx\"\n").is_empty());
        assert!(
            sorry_atoms("/- outer /- sorry -/ still comment -/ theorem t : True := trivial\n")
                .is_empty()
        );
        // A quote character literal must not swallow the rest of the
        // body as a string and hide a later atom.
        assert_eq!(
            sorry_atoms("def c := '\"'\ntheorem t : False := sorryAx False true\n"),
            vec!["sorryAx"]
        );
        assert!(sorry_atoms("def s := r#\"sorryAx\"#\n").is_empty());
        assert_eq!(
            sorry_atoms("def s := r#\"x\"#\ntheorem t : False := by admit\n"),
            vec!["admit"]
        );
    }

    fn content(id: &str) -> SegmentContent {
        SegmentContent {
            segment_id: id.to_string(),
            code: format!("code {id}").into_bytes(),
            lean: format!("theorem {id} : True := trivial").into_bytes(),
            explanation: format!("explanation {id}").into_bytes(),
            gate_verdict: "accept".to_string(),
            checker_sha256: "a".repeat(64),
            toolchain: "lean-4.36.0".to_string(),
        }
    }

    fn registry_fixture() -> (Vec<BindingRecord>, Vec<SegmentContent>, Vec<String>, String) {
        // Atlas's own segments plus the rest, no exemption: the same
        // rule and the same expected set cover both groups.
        let mut contents = Vec::new();
        for i in 0..22 {
            contents.push(content(&format!("atlas-{i:02}")));
        }
        for i in 0..93 {
            contents.push(content(&format!("seg-{i:02}")));
        }
        let records: Vec<BindingRecord> = contents.iter().map(make_binding_record).collect();
        let expected: Vec<String> = contents.iter().map(|c| c.segment_id.clone()).collect();
        let root = registry_root_hash(&records);
        (records, contents, expected, root)
    }

    #[test]
    fn honest_registry_verifies_anchored() {
        let (records, contents, expected, root) = registry_fixture();
        let report = verify_registry(&records, &contents, &expected, Some(&root));
        assert!(report.is_anchored_clean(), "bad: {:?}", report.bad);
        assert_eq!(report.ok_ids.len(), 115);
    }

    #[test]
    fn registry_attacks_all_detected() {
        let (records, contents, expected, root) = registry_fixture();
        let mut attacks: Vec<(&str, Vec<BindingRecord>, Vec<SegmentContent>)> = Vec::new();
        // Mutate each bound component of the actual contents.
        for comp in 0..6 {
            let mut c = contents.clone();
            match comp {
                0 => c[0].code.push(b'!'),
                1 => c[0].lean.push(b'!'),
                2 => c[0].explanation.push(b'!'),
                3 => c[0].gate_verdict = "reject".to_string(),
                4 => c[0].checker_sha256 = "b".repeat(64),
                _ => c[0].toolchain = "lean-0.0.0".to_string(),
            }
            attacks.push(("mutate_component", records.clone(), c));
        }
        attacks.push(("delete_record", records[1..].to_vec(), contents.clone()));
        let mut swapped = contents.clone();
        swapped[30].lean = contents[31].lean.clone();
        swapped[31].lean = contents[30].lean.clone();
        attacks.push(("swap_lean_contents", records.clone(), swapped));
        let mut forged = records.clone();
        forged[0].segment_id = "atlas-00._default".to_string();
        attacks.push(("suffix_forged_id", forged, contents.clone()));
        let mut dup = records.clone();
        dup.push(records[0].clone());
        attacks.push(("duplicate_record", dup, contents.clone()));
        let mut extra = contents.clone();
        extra.push(content("seg-99"));
        attacks.push(("unregistered_segment", records.clone(), extra));
        let mut flipped = records.clone();
        flipped[0].gate_verdict = "reject".to_string();
        attacks.push(("verdict_flip_in_record", flipped, contents.clone()));
        let mut missing = contents.clone();
        missing.remove(0);
        attacks.push(("missing_content", records.clone(), missing));
        let mut dup_content = contents.clone();
        dup_content.push(contents[0].clone());
        attacks.push(("duplicate_content", records.clone(), dup_content));
        // Delete record and content together: expected set catches it.
        attacks.push((
            "delete_record_and_content",
            records[1..].to_vec(),
            contents[1..].to_vec(),
        ));
        assert_eq!(attacks.len(), 15);
        for (name, recs, cont) in &attacks {
            let report = verify_registry(recs, cont, &expected, Some(&root));
            assert!(!report.is_clean(), "attack {name} was not detected");
        }
    }

    #[test]
    fn rewrite_all_needs_anchor_and_says_so() {
        let (records, contents, expected, root) = registry_fixture();
        let mut rewritten = contents.clone();
        rewritten[0].code = b"rewritten code".to_vec();
        let new_records: Vec<BindingRecord> = rewritten.iter().map(make_binding_record).collect();
        // Declared limit: without an anchor the joint rewrite passes,
        // and the report must not claim anchored cleanliness.
        let unanchored = verify_registry(&new_records, &rewritten, &expected, None);
        assert!(unanchored.is_clean());
        assert!(!unanchored.is_anchored_clean());
        assert!(!unanchored.anchor_present);
        // With the original root anchored outside, it is caught.
        let anchored = verify_registry(&new_records, &rewritten, &expected, Some(&root));
        assert!(!anchored.is_clean());
        assert!(anchored
            .bad
            .iter()
            .any(|(id, r)| id == "<root>" && r == "root_hash_mismatch"));
        let _ = records;
    }
}
