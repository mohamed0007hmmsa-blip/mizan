//! Never-again registry gate (2026-12-26 red/blue): every discovered
//! problem class is registered with a permanent fail-closed gate, a
//! planted-fault regression test, an inseparable claim line
//! (n/N + scope + baseline + date + denominator), and a canonical
//! denominator locked before results. Ported from the isolated
//! validator prototype and developed further: structured-binding
//! checks the red team forced (gate must name a check that exists
//! as a command/evidence, headline wiring fail-closed, unknown
//! branch refused, claim-line fingerprint token required).
//!
//! Declared limits: this validates the registry's structure and the
//! claim-line form. It cannot prove a registered gate actually
//! catches its class in the product, nor that the registry is
//! complete for undiscovered classes; that is the red re-attack's
//! job, with planted faults at the product boundary.

use crate::json::Value;

pub const DOMAINS: [&str; 6] = [
    "engine",
    "proofs",
    "atlas",
    "publish",
    "promotion",
    "measurement",
];
pub const SEVERITIES: [&str; 3] = ["critical", "high", "medium"];
pub const SCOPES: [&str; 5] = [
    "product",
    "prototype",
    "diagnostic",
    "simulation",
    "historical",
];
const REQUIRED_FIELDS: [&str; 11] = [
    "id",
    "class",
    "domain",
    "root_cause",
    "gate",
    "regression",
    "claim_line",
    "denominator",
    "owner",
    "severity",
    "recurrence_test",
];
const GATE_FIELDS: [&str; 4] = ["name", "check", "fail_closed", "evidence"];
const REGRESSION_FIELDS: [&str; 4] = ["name", "command", "planted_fault", "expected"];
const DENOM_FIELDS: [&str; 4] = ["id", "definition", "unit", "source"];
const CLAIM_PLACEHOLDERS: [&str; 6] = [
    "{n}",
    "{N}",
    "{scope}",
    "{baseline}",
    "{date}",
    "{denominator}",
];

fn nonempty(v: Option<&Value>) -> bool {
    matches!(v, Some(Value::Str(s)) if !s.trim().is_empty())
}
fn as_str(v: Option<&Value>) -> &str {
    v.and_then(Value::as_str).unwrap_or("")
}
fn truthy_present(v: Option<&Value>) -> bool {
    match v {
        None | Some(Value::Null) => false,
        Some(Value::Str(s)) => !s.is_empty(),
        Some(Value::Arr(a)) => !a.is_empty(),
        Some(Value::Obj(o)) => !o.is_empty(),
        Some(_) => true,
    }
}

pub fn validate_claim_line_template(tpl: &str, where_: &str, errors: &mut Vec<String>) {
    if tpl.trim().is_empty() {
        errors.push(format!("{where_}: claim_line missing/empty"));
        return;
    }
    for ph in CLAIM_PLACEHOLDERS {
        if !tpl.contains(ph) {
            errors.push(format!("{where_}: claim_line missing placeholder {ph}"));
        }
    }
    for token in ["scope=", "baseline=", "date=", "denominator="] {
        if !tpl.contains(token) {
            errors.push(format!("{where_}: claim_line missing token {token}"));
        }
    }
}

/// Denominator ids registered in the bundled never-again
/// registry. A rendered claim line naming any other denominator
/// is rejected (red re-attack E7: unknown denominator passed).
/// Registering a new denominator means adding it here and to the
/// registry in the same reviewed change; `validate_registry`
/// checks claim examples against that registry's own ids.
/// Registered baseline names for rendered claim lines (red
/// measure 2026-12-26, H4: `baseline=nonexistent-baseline` and
/// `baseline=x` passed). A claim's baseline token is
/// `name` or `name:detail`; the name must be registered here.
/// Registering a new baseline means adding it here in the same
/// reviewed change that first uses it, like denominators.
pub const KNOWN_BASELINES: [&str; 13] = [
    "all-pass-required",
    "allow-list",
    "anticheat-gate",
    "attempted",
    "discharged",
    "drafted",
    "empty-reply",
    "frozen",
    "full-corpus",
    "generated-count",
    "issued",
    "registry",
    "unstratified",
];

/// Canonical sizes for denominators whose size is fixed by the
/// registry itself. A rendered claim naming one of these must
/// carry at least one fraction with exactly this N (H4:
/// `1/1 denominator=DEN-BRANCHES` passed although branches =
/// 11). Variable denominators (tasks, calls, files, ...) have
/// no canonical size and are not size-bound; extra fractions
/// beside the claim fraction (e.g. a baseline fraction) are
/// not size-bound either -- declared residual.
pub const DENOMINATOR_SIZES: [(&str, u64); 3] = [
    ("DEN-BRANCHES", 11),
    ("DEN-LEAVES", 73),
    ("DEN-SEGMENTS", 192),
];

pub const KNOWN_DENOMINATORS: [&str; 9] = [
    "DEN-BRANCHES",
    "DEN-CALLS",
    "DEN-CLAIMS",
    "DEN-CONTRACTS",
    "DEN-FILES",
    "DEN-LEAVES",
    "DEN-SEGMENTS",
    "DEN-TASKS",
    "DEN-THEOREMS",
];

/// Every `n/N` fraction in the line, as (n, N) pairs.
fn fractions(line: &str) -> Vec<(u64, u64)> {
    let b = line.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i].is_ascii_digit() {
            let start = i;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            if i < b.len() && b[i] == b'/' && i + 1 < b.len() && b[i + 1].is_ascii_digit() {
                let n: u64 = line[start..i].parse().unwrap_or(u64::MAX);
                let dstart = i + 1;
                let mut j = dstart;
                while j < b.len() && b[j].is_ascii_digit() {
                    j += 1;
                }
                let d: u64 = line[dstart..j].parse().unwrap_or(u64::MAX);
                out.push((n, d));
                i = j;
                continue;
            }
        } else {
            i += 1;
        }
    }
    out
}

/// Value of a `token=` field, only at a token boundary (start of
/// line or after whitespace/`|`): `xscope=product` does not count
/// as `scope=` (red re-attack E4).
fn token_value<'a>(line: &'a str, token: &str) -> Option<&'a str> {
    let mut from = 0;
    while let Some(rel) = line[from..].find(token) {
        let idx = from + rel;
        let boundary = idx == 0
            || line[..idx]
                .chars()
                .last()
                .is_some_and(|c| c.is_whitespace() || c == '|');
        if boundary {
            let rest = &line[idx + token.len()..];
            let end = rest
                .find(|c: char| c.is_whitespace() || c == '|' || c == ',')
                .unwrap_or(rest.len());
            return Some(&rest[..end]);
        }
        from = idx + token.len();
    }
    None
}

/// How many times a `token=` field occurs at a token boundary.
/// Duplicate scope/baseline/date/denominator tokens are
/// ambiguous (first wins in `token_value`) and reject (H4:
/// `scope=diagnostic scope=product` passed).
fn token_count(line: &str, token: &str) -> usize {
    let mut count = 0;
    let mut from = 0;
    while let Some(rel) = line[from..].find(token) {
        let idx = from + rel;
        let boundary = idx == 0
            || line[..idx]
                .chars()
                .last()
                .is_some_and(|c| c.is_whitespace() || c == '|');
        if boundary {
            count += 1;
        }
        from = idx + token.len();
    }
    count
}

/// Every percentage in the line as (value, decimal_places):
/// a number (integer or decimal) immediately before `%`.
fn percents(line: &str) -> Vec<(f64, usize)> {
    let b = line.as_bytes();
    let mut out = Vec::new();
    for i in 0..b.len() {
        if b[i] != b'%' || i == 0 {
            continue;
        }
        let mut start = i;
        while start > 0 && (b[start - 1].is_ascii_digit() || b[start - 1] == b'.') {
            start -= 1;
        }
        if start == i {
            continue;
        }
        let text = &line[start..i];
        if let Ok(v) = text.parse::<f64>() {
            let decimals = text
                .split_once('.')
                .map(|(_, frac)| frac.len())
                .unwrap_or(0);
            out.push((v, decimals));
        }
    }
    out
}

/// Real calendar date (leap years included), not merely shaped
/// like one: 9999-99-99 and 2026-02-30 reject (E1/E3).
fn parse_date(s: &str) -> Option<(i64, u32, u32)> {
    let b = s.as_bytes();
    if b.len() != 10
        || b[4] != b'-'
        || b[7] != b'-'
        || !b
            .iter()
            .enumerate()
            .all(|(i, c)| i == 4 || i == 7 || c.is_ascii_digit())
    {
        return None;
    }
    let year: i64 = s[0..4].parse().ok()?;
    let month: u32 = s[5..7].parse().ok()?;
    let day: u32 = s[8..10].parse().ok()?;
    if !(1970..=2100).contains(&year) || !(1..=12).contains(&month) {
        return None;
    }
    let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
    let days_in_month = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        _ => {
            if leap {
                29
            } else {
                28
            }
        }
    };
    if day == 0 || day > days_in_month {
        return None;
    }
    Some((year, month, day))
}

/// Today (UTC) as (year, month, day), from the system clock.
fn today_utc() -> (i64, u32, u32) {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    // Civil-from-days (Howard Hinnant's algorithm).
    let z = secs.div_euclid(86_400) + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    (if m <= 2 { y + 1 } else { y }, m, d)
}

/// A rendered (quotable) claim line, denominators checked against
/// `known_denominators`. Empty vec = valid. Every fraction must
/// satisfy 0 <= n <= N and N > 0 (999/1 and 5/0 reject, E1/E2);
/// the date must be a real calendar date not in the future
/// (9999-99-99 and 2999-01-01 reject, E1/E3); scope/baseline/
/// date/denominator tokens must sit at token boundaries
/// (xscope= rejects, E4); the denominator must be non-empty and
/// registered (E1/E7).
pub fn validate_rendered_claim_with_denominators(
    line: &str,
    known_denominators: &[&str],
) -> Vec<String> {
    let mut errors = Vec::new();
    if line.trim().is_empty() {
        return vec!["claim line empty".into()];
    }
    let fracs = fractions(line);
    if fracs.is_empty() {
        errors.push("claim line missing n/N fraction".into());
    }
    for (n, d) in &fracs {
        if *d == 0 {
            errors.push(format!("claim line fraction {n}/0 has zero denominator"));
        } else if n > d {
            errors.push(format!("claim line fraction {n}/{d} has n > N"));
        }
    }
    match token_value(line, "scope=") {
        None => errors.push("claim line missing scope=".into()),
        Some(s) => {
            if !SCOPES.contains(&s) {
                errors.push(format!("claim line scope not allowed: {s}"));
            }
        }
    }
    match token_value(line, "baseline=") {
        None => errors.push("claim line missing named baseline=".into()),
        Some("" | "none" | "None" | "-") => {
            errors.push("claim line missing named baseline=".into())
        }
        Some(b) => {
            let name = b.split(':').next().unwrap_or("");
            if !KNOWN_BASELINES.contains(&name) {
                errors.push(format!(
                    "claim line baseline not registered: {b} (register the baseline name in KNOWN_BASELINES in the same reviewed change)"
                ));
            }
        }
    }
    // Duplicate tokens: ambiguous, first-wins is not a meaning.
    for token in ["scope=", "baseline=", "date=", "denominator="] {
        if token_count(line, token) > 1 {
            errors.push(format!("claim line has duplicate {token} token"));
        }
    }
    // Percent binding: every % must be the rounded value of
    // some n/N fraction in the line (H4: `99% 1/100` and
    // `100% proven 0/11` passed). Tolerance is half a unit of
    // the last written decimal place.
    for (pct, decimals) in percents(line) {
        let tol = 0.5 * 10f64.powi(-(decimals as i32)) + 1e-9;
        let bound = fracs
            .iter()
            .any(|(n, d)| *d > 0 && (100.0 * *n as f64 / *d as f64 - pct).abs() <= tol);
        if !bound {
            errors.push(format!(
                "claim line percent {pct}% does not match any n/N fraction in the line"
            ));
        }
    }
    match token_value(line, "date=") {
        None => errors.push("claim line missing date=".into()),
        Some(d) => match parse_date(d) {
            None => errors.push(format!("claim line date not a real YYYY-MM-DD date: {d}")),
            Some(date) if date > today_utc() => {
                errors.push(format!("claim line date is in the future: {d}"))
            }
            _ => {}
        },
    }
    match token_value(line, "denominator=") {
        None => errors.push("claim line missing denominator=".into()),
        Some("") => errors.push("claim line denominator empty".into()),
        Some(d) if !known_denominators.contains(&d) => {
            errors.push(format!("claim line denominator not registered: {d}"))
        }
        Some(d) => {
            // Canonical-size binding for fixed denominators.
            if let Some((_, size)) = DENOMINATOR_SIZES.iter().find(|(id, _)| *id == d) {
                if !fracs.iter().any(|(_, n)| n == size) {
                    errors.push(format!(
                        "claim line denominator {d} has canonical size {size} but no fraction in the line has N={size}"
                    ));
                }
            }
        }
    }
    if line.contains('%') && fracs.is_empty() {
        errors.push("claim line has bare % without n/N".into());
    }
    errors
}

/// A rendered (quotable) claim line against the bundled
/// denominator registry ([`KNOWN_DENOMINATORS`]). Empty = valid.
pub fn validate_rendered_claim(line: &str) -> Vec<String> {
    validate_rendered_claim_with_denominators(line, &KNOWN_DENOMINATORS)
}

/// Validate a never-again registry. Empty vec = valid.
pub fn validate_registry(reg: &Value) -> Vec<String> {
    let mut errors = Vec::new();
    if reg.as_obj().is_none() {
        return vec!["registry is not an object".into()];
    }
    let denominators = reg.get("denominators");
    let denom_obj: Vec<(String, Value)> = match denominators.and_then(Value::as_obj) {
        Some(o) if !o.is_empty() => o.clone(),
        _ => {
            errors.push("denominator registry missing/empty".into());
            Vec::new()
        }
    };
    for (did, d) in &denom_obj {
        if d.as_obj().is_none() {
            errors.push(format!("denominator {did}: not an object"));
            continue;
        }
        for f in DENOM_FIELDS {
            if !nonempty(d.get(f)) {
                errors.push(format!("denominator {did}: missing {f}"));
            }
        }
        if as_str(d.get("id")) != did {
            errors.push(format!("denominator {did}: id field does not match key"));
        }
        if d.get("fingerprint_required") != Some(&Value::Bool(true)) {
            errors.push(format!(
                "denominator {did}: fingerprint_required must be true"
            ));
        }
    }
    let entries: Vec<Value> = match reg.get("entries").and_then(Value::as_arr) {
        Some(a) if !a.is_empty() => a.clone(),
        _ => {
            errors.push("entries missing/empty".into());
            return errors;
        }
    };
    let mut seen_ids: Vec<String> = Vec::new();
    let mut seen_classes: Vec<String> = Vec::new();
    for (i, e) in entries.iter().enumerate() {
        let where_ = format!("entry[{i}] {}", {
            let id = as_str(e.get("id"));
            if id.is_empty() {
                "?"
            } else {
                id
            }
        });
        if e.as_obj().is_none() {
            errors.push(format!("{where_}: not an object"));
            continue;
        }
        for f in REQUIRED_FIELDS {
            if !truthy_present(e.get(f)) {
                errors.push(format!("{where_}: missing required field {f}"));
            }
        }
        let eid = as_str(e.get("id")).to_string();
        if !eid.trim().is_empty() {
            if seen_ids.contains(&eid) {
                errors.push(format!("{where_}: duplicate id {eid}"));
            }
            seen_ids.push(eid);
        }
        let cls = as_str(e.get("class")).to_string();
        if !cls.trim().is_empty() {
            if seen_classes.contains(&cls) {
                errors.push(format!("{where_}: duplicate class {cls}"));
            }
            seen_classes.push(cls);
        }
        if !DOMAINS.contains(&as_str(e.get("domain"))) {
            errors.push(format!(
                "{where_}: domain not allowed: {:?}",
                as_str(e.get("domain"))
            ));
        }
        if !SEVERITIES.contains(&as_str(e.get("severity"))) {
            errors.push(format!(
                "{where_}: severity not allowed: {:?}",
                as_str(e.get("severity"))
            ));
        }
        if !nonempty(e.get("root_cause")) {
            errors.push(format!("{where_}: root_cause empty"));
        }
        if !nonempty(e.get("owner")) {
            errors.push(format!("{where_}: owner empty"));
        }
        if !nonempty(e.get("recurrence_test")) {
            errors.push(format!("{where_}: recurrence_test (kill/recurrence) empty"));
        }
        match e.get("gate") {
            Some(g) if g.as_obj().is_some() => {
                for f in GATE_FIELDS {
                    if f == "fail_closed" {
                        if g.get(f) != Some(&Value::Bool(true)) {
                            errors.push(format!("{where_}: gate.fail_closed must be true"));
                        }
                    } else if !nonempty(g.get(f)) {
                        errors.push(format!("{where_}: gate missing {f}"));
                    }
                }
            }
            _ => errors.push(format!("{where_}: gate missing/not an object")),
        }
        match e.get("regression") {
            Some(r) if r.as_obj().is_some() => {
                for f in REGRESSION_FIELDS {
                    if !nonempty(r.get(f)) {
                        errors.push(format!("{where_}: regression missing {f}"));
                    }
                }
            }
            _ => errors.push(format!("{where_}: regression missing/not an object")),
        }
        match e.get("denominator") {
            Some(d) if d.as_obj().is_some() => {
                let did = as_str(d.get("id"));
                if did.trim().is_empty() {
                    errors.push(format!("{where_}: denominator.id missing"));
                } else if !denom_obj.iter().any(|(k, _)| k == did) {
                    errors.push(format!(
                        "{where_}: denominator {did} not in denominator registry"
                    ));
                }
                if !nonempty(d.get("definition")) {
                    errors.push(format!("{where_}: denominator.definition missing"));
                }
            }
            _ => errors.push(format!("{where_}: denominator missing/not an object")),
        }
        validate_claim_line_template(as_str(e.get("claim_line")), &where_, &mut errors);
        if let Some(example) = e.get("claim_example") {
            if let Some(s) = example.as_str() {
                let known: Vec<&str> = denom_obj.iter().map(|(k, _)| k.as_str()).collect();
                for err in validate_rendered_claim_with_denominators(s, &known) {
                    errors.push(format!("{where_}: claim_example: {err}"));
                }
            } else if !matches!(example, Value::Null) {
                errors.push(format!("{where_}: claim_example not a string"));
            }
        }
    }
    errors
}

/// One branch's gate status as attested by a gate runner.
/// Private fields: caller-supplied `(branch, "pass")` pairs
/// cannot construct one, so a fabricated pass list mints nothing
/// (red re-attack E9, same family as headline permit C1/C2).
/// Only code inside this crate (the gate runner wiring) can mint
/// an attestation; until that wiring exists,
/// [`current_attested_branch_statuses`] attests nothing and
/// headline refuses. The engine-audit headline permit is the
/// product authority; this is the never-again wiring check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AttestedBranchStatus {
    branch: String,
    status: GateOutcome,
}

impl AttestedBranchStatus {
    /// Mint an attestation. Crate-private on purpose: only a gate
    /// runner inside this crate may attest a branch status. No
    /// runner is wired yet, so outside tests this is intentionally
    /// unused -- the mint point exists, the wiring does not.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn attest(branch: String, status: GateOutcome) -> Self {
        Self { branch, status }
    }
    /// Branch this attestation covers.
    pub fn branch(&self) -> &str {
        &self.branch
    }
    /// Attested status.
    pub fn status(&self) -> GateOutcome {
        self.status
    }
}

/// Branch statuses attested by the current gate runner wiring.
/// gates-b has no runner connected to the product gate yet, so
/// this attests no branch: headline refuses until the integrator
/// wires real attestation (never a caller-supplied pass list).
pub fn current_attested_branch_statuses() -> Vec<AttestedBranchStatus> {
    Vec::new()
}

/// The 11 branches a headline requires, mirroring
/// `engine_audit::anticheat_gate::REQUIRED_BRANCHES` (gates-b
/// does not depend on engine-audit; keep the two lists
/// identical -- a branch present in one and absent in the
/// other would let the wiring check and the product gate
/// disagree about what "all branches" means).
pub const REQUIRED_HEADLINE_BRANCHES: [&str; 11] = [
    "noise",
    "mixed",
    "glyph",
    "distortion",
    "crosslingual",
    "relational",
    "nested",
    "mosaic",
    "READ",
    "spatial",
    "semantic",
];

/// Headline wiring, fail-closed: allowed only when *every*
/// required branch is attested exactly once with Pass (red
/// measure 2026-12-26, H5: one attested passing branch used to
/// allow headline with the other 10 missing, contradicting
/// this function's own doc). Missing, duplicate, unknown,
/// unknown-status, or fail all refuse; un-attested caller
/// claims cannot reach this function at all.
pub fn headline_allowed(branch_status: &[AttestedBranchStatus]) -> bool {
    branch_status.len() == REQUIRED_HEADLINE_BRANCHES.len()
        && REQUIRED_HEADLINE_BRANCHES.iter().all(|required| {
            branch_status
                .iter()
                .filter(|s| s.branch == *required)
                .count()
                == 1
        })
        && branch_status.iter().all(|s| s.status == GateOutcome::Pass)
}

/// Gate composition is AND only: every gate must pass; timeout,
/// crash, or unknown is a rejection, never a pass. Returns the
/// names of gates that did not pass (empty = composition passes).
pub fn compose_and(gates: &[(String, GateOutcome)]) -> Vec<String> {
    gates
        .iter()
        .filter(|(_, o)| *o != GateOutcome::Pass)
        .map(|(n, _)| n.clone())
        .collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GateOutcome {
    Pass,
    Fail,
    Unknown,
    Timeout,
    Crash,
}

impl GateOutcome {
    pub fn parse(s: &str) -> GateOutcome {
        match s {
            "pass" => GateOutcome::Pass,
            "fail" => GateOutcome::Fail,
            "timeout" => GateOutcome::Timeout,
            "crash" => GateOutcome::Crash,
            _ => GateOutcome::Unknown,
        }
    }
}

/// Escape bound for a 0/n observed-escape claim at 95% confidence:
/// smallest n with (1-p)^n <= 0.05. For p=1% that is 299
/// (298 fails, 299 passes at the boundary). Returns None for
/// degenerate p.
pub fn escapes_needed_for_bound(p: f64) -> Option<usize> {
    if !(p > 0.0 && p < 1.0) {
        return None;
    }
    let n = (0.05f64.ln() / (1.0 - p).ln()).ceil();
    if n.is_finite() && n >= 1.0 {
        Some(n as usize)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sealed_headline_logic_and_fabrication_surface() {
        // Logic preserved for genuinely attested statuses (minted
        // only inside this crate).
        // H5: one/two attested passing branches do NOT allow
        // headline; all 11 required branches must attest Pass.
        let pass = vec![
            AttestedBranchStatus::attest("a".into(), GateOutcome::Pass),
            AttestedBranchStatus::attest("b".into(), GateOutcome::Pass),
        ];
        assert!(!headline_allowed(&pass));
        let one = vec![AttestedBranchStatus::attest(
            REQUIRED_HEADLINE_BRANCHES[0].into(),
            GateOutcome::Pass,
        )];
        assert!(!headline_allowed(&one));
        let all: Vec<AttestedBranchStatus> = REQUIRED_HEADLINE_BRANCHES
            .iter()
            .map(|b| AttestedBranchStatus::attest(b.to_string(), GateOutcome::Pass))
            .collect();
        assert!(headline_allowed(&all));
        // 10/11 (one missing) refuses.
        assert!(!headline_allowed(&all[..10]));
        // Duplicate branch + missing branch (still 11 entries)
        // refuses; unknown branch name refuses.
        let mut dup = all.clone();
        dup[10] =
            AttestedBranchStatus::attest(REQUIRED_HEADLINE_BRANCHES[0].into(), GateOutcome::Pass);
        assert!(!headline_allowed(&dup));
        let mut unknown = all.clone();
        unknown[10] = AttestedBranchStatus::attest("no-such-branch".into(), GateOutcome::Pass);
        assert!(!headline_allowed(&unknown));
        // 11/11 present but one Unknown refuses.
        let mut unknown_status = all.clone();
        unknown_status[10] = AttestedBranchStatus::attest(
            REQUIRED_HEADLINE_BRANCHES[10].into(),
            GateOutcome::Unknown,
        );
        assert!(!headline_allowed(&unknown_status));
        let mixed = vec![
            AttestedBranchStatus::attest("a".into(), GateOutcome::Pass),
            AttestedBranchStatus::attest("b".into(), GateOutcome::Unknown),
        ];
        assert!(!headline_allowed(&mixed));
        assert!(!headline_allowed(&[]));
        // No runner wired: nothing attested, headline refuses.
        assert!(!headline_allowed(&current_attested_branch_statuses()));
    }

    #[test]
    fn claim_line_red_reattack_cases_reject() {
        for bad in [
            // E1: n > N, impossible date, empty denominator.
            "999/1 scope=product baseline=x date=9999-99-99 denominator=",
            // E2: zero denominator.
            "5/0 scope=product baseline=x date=2026-12-26 denominator=DEN-TASKS",
            // E3: future date.
            "5/5 scope=product baseline=x date=2999-01-01 denominator=DEN-TASKS",
            // E4: substring token is not a token.
            "5/5 xscope=product baseline=x date=2026-12-26 denominator=DEN-TASKS",
            // E7: unregistered denominator.
            "5/5 scope=product baseline=x date=2026-12-26 denominator=DEN-NOPE",
            // Impossible calendar dates.
            "5/5 scope=product baseline=x date=2026-02-30 denominator=DEN-TASKS",
            "5/5 scope=product baseline=x date=2025-02-29 denominator=DEN-TASKS",
            // Empty denominator with trailing fields.
            "5/5 scope=product baseline=x date=2026-12-26 denominator= ruler=declared",
            // Second fraction also checked (baseline fraction n>N).
            "5/5 scope=product baseline=old:9/2 date=2026-12-26 denominator=DEN-TASKS",
        ] {
            assert!(
                !validate_rendered_claim(bad).is_empty(),
                "should reject: {bad}"
            );
        }
        // Honest lines pass, leap day included.
        for good in [
            "0/11 scope=product baseline=anticheat-gate date=2026-12-26 denominator=DEN-BRANCHES",
            "4/4 scope=diagnostic baseline=registry date=2024-02-29 denominator=DEN-CLAIMS",
        ] {
            assert!(validate_rendered_claim(good).is_empty(), "{good}");
        }
    }

    #[test]
    fn claim_line_semantic_binding_planted() {
        // H4 planted faults (before: 5/5 accepted).
        for bad in [
            // Percent unrelated to the fraction.
            "99% 1/100 scope=product baseline=registry date=2026-12-26 denominator=DEN-TASKS",
            // Headline-shaped percent beside a true fraction.
            "100% proven 0/11 scope=product baseline=anticheat-gate date=2026-12-26 denominator=DEN-BRANCHES",
            // N never checked against canonical denominator size.
            "1/1 scope=product baseline=registry date=2026-12-26 denominator=DEN-BRANCHES",
            "38/168 scope=diagnostic baseline=registry date=2026-12-26 denominator=DEN-SEGMENTS",
            "28/67 scope=diagnostic baseline=discharged date=2026-12-26 denominator=DEN-LEAVES",
            // Duplicate tokens, first wins.
            "11/11 scope=diagnostic scope=product baseline=registry date=2026-12-26 denominator=DEN-BRANCHES",
            "0/11 scope=product baseline=registry baseline=registry date=2026-12-26 denominator=DEN-BRANCHES",
            // Unregistered baseline.
            "5/5 scope=product baseline=nonexistent-baseline date=2026-12-26 denominator=DEN-TASKS",
            "5/5 scope=product baseline=x date=2026-12-26 denominator=DEN-TASKS",
        ] {
            assert!(
                !validate_rendered_claim(bad).is_empty(),
                "should reject: {bad} -> {:?}",
                validate_rendered_claim(bad)
            );
        }
        // Honest semantic lines pass: percent is the rounded
        // fraction, canonical N present, registered baseline
        // with detail.
        for good in [
            "0% 0/11 scope=product baseline=anticheat-gate date=2026-12-26 denominator=DEN-BRANCHES",
            "38.36% 28/73 scope=diagnostic baseline=discharged:28/73 date=2026-12-26 denominator=DEN-LEAVES",
            "19.8% 38/192 scope=diagnostic baseline=registry:192 date=2026-12-26 denominator=DEN-SEGMENTS",
            "100% 11/11 scope=product baseline=all-pass-required:11/11 date=2026-12-26 denominator=DEN-BRANCHES",
        ] {
            assert!(
                validate_rendered_claim(good).is_empty(),
                "{good} -> {:?}",
                validate_rendered_claim(good)
            );
        }
        println!("H4 planted: semantic attacks rejected 9/9, honest 4/4");
    }
}
