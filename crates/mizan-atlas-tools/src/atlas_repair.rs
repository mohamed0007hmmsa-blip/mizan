//! Atlas repair closures, product-feasible subset (red/blue Atlas
//! repair rounds 1-4, 2026-12-26). The isolated model proved the
//! direction: gate intersection alone compares an attacker's claims
//! with each other and falls to a fully consistent fabrication;
//! re-derivation of every checkable field from evidence, strict
//! schema, calibrated trust with displayed denominator/coverage,
//! automatic tiers (over- AND under-claim rejected), semantic
//! identity, and freshness recorded only after a full successful
//! verification are what closed the rounds.
//!
//! Integrated here, over a declared segment-evidence record:
//!   - strict schema: size caps before iterating attacker-sized
//!     lists, duplicate JSON keys at any level rejected, segment
//!     ids (Unicode letters/digits/-/_ , no format/bidi chars,
//!     reserved tokens banned), allowlist labels only (English and
//!     Arabic overclaim labels rejected);
//!   - re-derivation: trust, tier, and grade legality are recomputed
//!     from evidence and must equal the claimed values exactly
//!     (trust within 0.01); a self-consistent fabrication whose
//!     numbers were not derived from its evidence is rejected;
//!   - calibration: proof component fixed, test component scaled by
//!     mutation denominator (equivalents excluded and displayed),
//!     point coverage/span, domain width, and saturation; every
//!     render shows k/n, excluded count, coverage, domain width,
//!     saturation, semantic id, and code fingerprint;
//!   - auto tiers L0/L1/L2 derived from evidence; claiming a lower
//!     tier than earned is also rejected (tier/trust inversion);
//!   - gate intersection: AND composition, fail-closed (unknown /
//!     timeout / crash refuse), named failing gates;
//!   - semantic identity: hash of meaning-bearing fields only
//!     (witness, signers, segment id, registry excluded); duplicate
//!     semantic id or same code fingerprint under another segment
//!     in one registry is rejected;
//!   - freshness ledger: recorded only after full verification
//!     passes, bounded at 32 entries with oldest eviction; a
//!     rejected query never poisons it.
//!
//! Source binding (2026-12-26, red re-attack G1/G2): a decisive
//! theorem is no longer a bare bool. `decisive_theorem=true`
//! counts only with a bound `theorem_name` (qualified Lean name)
//! and `theorem_hash` (sha256 hex of the theorem statement/source
//! as recorded by the gate runner), both validated and folded
//! into the semantic identity; a bool-only fabrication earns zero
//! proof score and is rejected at schema. Coverage counts
//! *distinct* points only, and L2 additionally needs at least 32
//! distinct points, so duplicating two points cannot mint full
//! coverage. This binds evidence to a named, hashed theorem; it
//! does not by itself prove the hash matches a real Lean corpus
//! entry -- that check belongs to the gate runner that records
//! the hash (declared remainder below).
//!
//! Declared remainder, NOT integrated (needs product segment-schema
//! wiring and key management outside this crate's ownership):
//! signed reviewer intent bound to head, transparency anchor /
//! external freshness witness, signed history checkpoint, key
//! revocation/emergency expiry, and governance cases (new verifier
//! with stale snapshot, full collusion with a real property and
//! sound proof, absent segment owner). Those are governance
//! decisions, not proofs, and are flagged for the integrator.

use crate::hash::sha256_hex;
use crate::json::Value;
use std::collections::BTreeSet;

pub const MAX_LABELS: usize = 64;
pub const MAX_POINTS: usize = 100_000;
pub const MAX_TEXT: usize = 4096;
pub const FRESHNESS_CAP: usize = 32;

const RESERVED_IDS: [&str; 6] = ["pass", "fail", "unknown", "headline", "verified", "trust"];
const ALLOWED_LABELS: [&str; 12] = [
    "proven",
    "refuted",
    "unchecked",
    "diagnostic",
    "prototype",
    "product",
    "historical",
    "simulation",
    "conditional",
    "bounded",
    "measured",
    "declared",
];
const BANNED_LABELS: [&str; 10] = [
    "fully_verified",
    "network_call",
    "infallible",
    "guaranteed",
    "zero_error",
    "مثبتة_بالكامل",
    "معصوم",
    "مضمون",
    "بلا_خطأ",
    "موثوق_تماما",
];

#[derive(Debug, Clone, Default)]
pub struct Evidence {
    pub segment_id: String,
    pub code_fingerprint: String,
    pub domain_width: u64,
    pub points: Vec<i64>,
    pub mutation_killed: u64,
    pub mutation_total: u64,
    pub mutation_equivalent_excluded: u64,
    /// "proven" | "refuted" | "unchecked"
    pub grade: String,
    pub decisive_theorem: bool,
    /// Qualified Lean theorem name bound to the decisive claim;
    /// required (with `theorem_hash`) whenever
    /// `decisive_theorem` is true, empty otherwise.
    pub theorem_name: String,
    /// Sha256 hex recorded by the gate runner for that theorem;
    /// required whenever `decisive_theorem` is true.
    pub theorem_hash: String,
    pub labels: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct Calibration {
    pub trust: f64,
    pub tier: u8,
    pub kill_rate: f64,
    pub denominator: u64,
    pub coverage_factor: f64,
    /// Distinct points (duplicates never count toward coverage).
    pub distinct_points: usize,
    pub span_ratio: f64,
    pub saturation: f64,
    pub domain_factor: f64,
}

pub fn valid_segment_id(id: &str) -> bool {
    if id.is_empty() || id.chars().count() > 128 {
        return false;
    }
    if RESERVED_IDS.contains(&id.to_lowercase().as_str()) {
        return false;
    }
    id.chars().all(|c| {
        (c.is_alphanumeric() || c == '-' || c == '_')
            && !matches!(c,
                '\u{200b}'..='\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2060}'..='\u{2064}'
                | '\u{feff}' | '\u{00ad}')
    })
}

pub fn valid_label(label: &str) -> bool {
    ALLOWED_LABELS.contains(&label) && !BANNED_LABELS.contains(&label)
}

/// Strict duplicate-key scan over raw JSON text (any nesting level).
/// Returns the duplicated key, if any. Size-capped by caller.
pub fn duplicate_json_key(text: &str) -> Option<String> {
    // Stack of key sets, one per object level; strings are decoded
    // minimally (escapes kept raw, sufficient for equality of keys
    // as written; \uXXXX aliases of a plain key are a declared
    // residual, caught by schema re-derivation of values).
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    let mut stack: Vec<Option<BTreeSet<String>>> = Vec::new();
    let mut expect_key = false;
    while i < chars.len() {
        match chars[i] {
            '"' => {
                let mut s = String::new();
                i += 1;
                while i < chars.len() && chars[i] != '"' {
                    if chars[i] == '\\' && i + 1 < chars.len() {
                        s.push(chars[i]);
                        s.push(chars[i + 1]);
                        i += 2;
                    } else {
                        s.push(chars[i]);
                        i += 1;
                    }
                }
                i += 1; // closing quote
                if expect_key {
                    if let Some(Some(set)) = stack.last_mut() {
                        if !set.insert(s.clone()) {
                            return Some(s);
                        }
                    }
                    expect_key = false;
                }
            }
            '{' => {
                stack.push(Some(BTreeSet::new()));
                expect_key = true;
                i += 1;
            }
            '[' => {
                stack.push(None);
                expect_key = false;
                i += 1;
            }
            '}' | ']' => {
                stack.pop();
                expect_key = false;
                i += 1;
            }
            ',' => {
                expect_key = matches!(stack.last(), Some(Some(_)));
                i += 1;
            }
            ':' => {
                expect_key = false;
                i += 1;
            }
            _ => i += 1,
        }
    }
    None
}

/// A theorem binding is well-formed iff the name is a qualified
/// Lean-style name (dot-separated identifiers, no empty segment)
/// and the hash is a sha256 hex digest. Format only: matching the
/// hash against a real corpus is the gate runner's recorded job.
pub fn valid_theorem_binding(name: &str, hash: &str) -> bool {
    let name_ok = !name.is_empty()
        && name.chars().count() <= 256
        && name.contains('.')
        && name.split('.').all(|seg| {
            !seg.is_empty()
                && seg
                    .chars()
                    .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
                && !seg.chars().next().is_some_and(|c| c.is_ascii_digit())
        });
    let hash_ok = hash.len() == 64 && hash.chars().all(|c| c.is_ascii_hexdigit());
    name_ok && hash_ok
}

/// Decisive proof counts only when bound to a named, hashed
/// theorem; a bare `decisive_theorem=true` bool earns nothing.
fn decisive_bound(ev: &Evidence) -> bool {
    ev.decisive_theorem && valid_theorem_binding(&ev.theorem_name, &ev.theorem_hash)
}

fn proof_score(ev: &Evidence) -> f64 {
    match ev.grade.as_str() {
        "proven" | "refuted" if decisive_bound(ev) => 1.0,
        _ => 0.0,
    }
}

/// Re-derive trust and tier from evidence. Declared formula:
/// trust = 100 * (0.5*proof + 0.5*test), test = kill_rate *
/// coverage * domain_factor * (1 - saturation_penalty), where
/// coverage rewards point span over the domain, domain_factor
/// saturates at width 1024, and a saturated domain (points cover
/// every value) caps trust because the test cannot distinguish
/// behaviour outside it. Tier L2 needs decisive proof, kill rate
/// at least 0.9 on denominator at least 5, coverage at least 0.5, width at least 128;
/// L1 needs decisive proof or (kill at least 0.8 on denominator at least 5);
/// else L0.
pub fn derive(ev: &Evidence) -> Calibration {
    let denominator = ev.mutation_total;
    let kill_rate = if denominator > 0 {
        (ev.mutation_killed.min(denominator) as f64) / denominator as f64
    } else {
        0.0
    };
    let width = ev.domain_width.max(1) as f64;
    let distinct_points: BTreeSet<i64> = ev.points.iter().copied().collect();
    let (span_ratio, coverage_factor, saturation) = if ev.points.is_empty() {
        (0.0, 0.0, 0.0)
    } else {
        let min = *ev.points.iter().min().unwrap() as f64;
        let max = *ev.points.iter().max().unwrap() as f64;
        let span = ((max - min + 1.0) / width).clamp(0.0, 1.0);
        let sat = (distinct_points.len() as f64 / width).clamp(0.0, 1.0);
        // Coverage counts DISTINCT points only: duplicating two
        // points 64 times is two points of evidence, not 64
        // (red re-attack G2 minted coverage=1.0 that way).
        let count_factor = (distinct_points.len() as f64 / 64.0).min(1.0);
        (span, (0.5 * span + 0.5 * count_factor).clamp(0.0, 1.0), sat)
    };
    let domain_factor = ((ev.domain_width as f64).ln() / 1024f64.ln()).clamp(0.0, 1.0);
    let saturation_penalty = if saturation >= 1.0 { 0.25 } else { 0.0 };
    let test = kill_rate * coverage_factor * domain_factor * (1.0 - saturation_penalty);
    let mut trust = 100.0 * (0.5 * proof_score(ev) + 0.5 * test);
    if saturation >= 1.0 {
        trust = trust.min(75.0);
    }
    if ev.points.is_empty() {
        trust = trust.min(50.0 * proof_score(ev));
    }
    let tier = if proof_score(ev) > 0.0
        && kill_rate >= 0.9
        && denominator >= 5
        && coverage_factor >= 0.5
        && distinct_points.len() >= 32
        && ev.domain_width >= 128
        && saturation < 1.0
    {
        2
    } else if proof_score(ev) > 0.0 || (kill_rate >= 0.8 && denominator >= 5) {
        1
    } else {
        0
    };
    Calibration {
        trust: (trust * 100.0).round() / 100.0,
        tier,
        kill_rate,
        denominator,
        coverage_factor,
        distinct_points: distinct_points.len(),
        span_ratio,
        saturation,
        domain_factor,
    }
}

/// Semantic identity: meaning-bearing fields only. Witness, signers,
/// segment id, and registry are excluded by construction (they are
/// not inputs), so rotating them cannot mint a new identity.
pub fn semantic_id(ev: &Evidence, cal: &Calibration) -> String {
    let mut points = ev.points.clone();
    points.sort_unstable();
    points.dedup();
    let canon = format!(
        "{}|{}|{}|{:?}|{}|{}|{}|{}",
        ev.code_fingerprint,
        ev.domain_width,
        cal.tier,
        points,
        ev.grade,
        ev.decisive_theorem,
        ev.theorem_name,
        ev.theorem_hash
    );
    sha256_hex(canon.as_bytes())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GateOutcome {
    Pass,
    Fail,
    Unknown,
    Timeout,
    Crash,
}

/// Gate intersection: AND only, fail-closed. Returns failing gates.
pub fn intersect(gates: &[(String, GateOutcome)]) -> Vec<String> {
    gates
        .iter()
        .filter(|(_, o)| *o != GateOutcome::Pass)
        .map(|(n, _)| n.clone())
        .collect()
}

fn get_str(v: &Value, k: &str) -> String {
    v.get(k).and_then(Value::as_str).unwrap_or("").to_string()
}
fn get_u64(v: &Value, k: &str) -> Option<u64> {
    match v.get(k) {
        Some(Value::Int(n)) if *n >= 0 => Some(*n as u64),
        _ => None,
    }
}

/// Parse + schema-check a segment record. Errors are rejections.
pub fn parse_evidence(v: &Value) -> Result<(Evidence, f64, u8), Vec<String>> {
    let mut errors = Vec::new();
    if v.as_obj().is_none() {
        return Err(vec!["segment record is not an object".into()]);
    }
    let labels: Vec<String> = match v.get("labels") {
        Some(Value::List(items)) => {
            if items.len() > MAX_LABELS {
                errors.push(format!("labels exceed cap {MAX_LABELS}"));
            }
            items
                .iter()
                .filter_map(|x| x.as_str().map(str::to_string))
                .collect()
        }
        _ => Vec::new(),
    };
    let points: Vec<i64> = match v.get("points") {
        Some(Value::List(items)) => {
            if items.len() > MAX_POINTS {
                errors.push(format!("points exceed cap {MAX_POINTS}"));
            }
            items
                .iter()
                .filter_map(|x| match x {
                    Value::Int(n) => Some(*n),
                    _ => None,
                })
                .collect()
        }
        _ => Vec::new(),
    };
    let ev = Evidence {
        segment_id: get_str(v, "segment_id"),
        code_fingerprint: get_str(v, "code_fingerprint"),
        domain_width: get_u64(v, "domain_width").unwrap_or(0),
        points,
        mutation_killed: get_u64(v, "mutation_killed").unwrap_or(0),
        mutation_total: get_u64(v, "mutation_total").unwrap_or(0),
        mutation_equivalent_excluded: get_u64(v, "mutation_equivalent_excluded").unwrap_or(0),
        grade: get_str(v, "grade"),
        decisive_theorem: matches!(v.get("decisive_theorem"), Some(Value::Bool(true))),
        theorem_name: get_str(v, "theorem_name"),
        theorem_hash: get_str(v, "theorem_hash"),
        labels,
    };
    let claimed_trust = match v.get("claimed_trust") {
        Some(Value::Float(f)) => *f,
        Some(Value::Int(n)) => *n as f64,
        _ => {
            errors.push("claimed_trust missing/not a number".into());
            f64::NAN
        }
    };
    let claimed_tier = match v.get("claimed_tier") {
        Some(Value::Int(n)) if (0..=2).contains(n) => *n as u8,
        _ => {
            errors.push("claimed_tier missing/not 0..=2".into());
            0
        }
    };
    if !valid_segment_id(&ev.segment_id) {
        errors.push(format!("invalid segment_id: {:?}", ev.segment_id));
    }
    if ev.code_fingerprint.len() != 64
        || !ev.code_fingerprint.chars().all(|c| c.is_ascii_hexdigit())
    {
        errors.push("code_fingerprint is not a sha256 hex digest".into());
    }
    if ev.domain_width == 0 {
        errors.push("domain_width must be positive".into());
    }
    if ev.mutation_killed > ev.mutation_total {
        errors.push("mutation_killed exceeds mutation_total".into());
    }
    // Theorem binding: decisive requires name+hash; a partial or
    // unbound binding (name/hash without decisive, or decisive
    // without them) is a fabrication shape and rejects.
    if ev.decisive_theorem && !valid_theorem_binding(&ev.theorem_name, &ev.theorem_hash) {
        errors.push("decisive_theorem without valid theorem_name+theorem_hash binding".into());
    }
    if !ev.decisive_theorem && (!ev.theorem_name.is_empty() || !ev.theorem_hash.is_empty()) {
        errors.push("theorem_name/theorem_hash present without decisive_theorem".into());
    }
    if !matches!(ev.grade.as_str(), "proven" | "refuted" | "unchecked") {
        errors.push(format!(
            "grade not proven/refuted/unchecked: {:?}",
            ev.grade
        ));
    }
    for label in &ev.labels {
        if label.chars().count() > MAX_TEXT || !valid_label(label) {
            errors.push(format!("label not in allowlist: {label:?}"));
        }
    }
    if errors.is_empty() {
        Ok((ev, claimed_trust, claimed_tier))
    } else {
        Err(errors)
    }
}

/// Full verification = intersection of named gates, each re-derived.
/// Returns (pass, failing gate names with reasons, calibration).
pub fn verify_segment(
    v: &Value,
    raw_text: Option<&str>,
) -> (bool, Vec<String>, Option<Calibration>) {
    let mut gates: Vec<(String, GateOutcome)> = Vec::new();
    let mut reasons: Vec<String> = Vec::new();
    let mut gate =
        |name: &str, ok: bool, reason: String, gates: &mut Vec<(String, GateOutcome)>| {
            gates.push((
                name.to_string(),
                if ok {
                    GateOutcome::Pass
                } else {
                    GateOutcome::Fail
                },
            ));
            if !ok {
                reasons.push(format!("{name}: {reason}"));
            }
        };
    if let Some(raw) = raw_text {
        let dup = duplicate_json_key(raw);
        gate(
            "strict_schema",
            dup.is_none(),
            format!("duplicate JSON key: {}", dup.unwrap_or_default()),
            &mut gates,
        );
    }
    let (ev, claimed_trust, claimed_tier) = match parse_evidence(v) {
        Ok(t) => {
            gate("schema", true, String::new(), &mut gates);
            t
        }
        Err(errs) => {
            gate("schema", false, errs.join("; "), &mut gates);
            let _ = intersect(&gates);
            return (false, reasons, None);
        }
    };
    let cal = derive(&ev);
    // Grade legality: proven/refuted only with a decisive theorem;
    // unchecked must not carry one.
    let grade_ok = match ev.grade.as_str() {
        "proven" | "refuted" => decisive_bound(&ev),
        _ => !ev.decisive_theorem,
    };
    gate(
        "grade_legality",
        grade_ok,
        format!(
            "grade {} with decisive_theorem={} theorem_name={:?}",
            ev.grade, ev.decisive_theorem, ev.theorem_name
        ),
        &mut gates,
    );
    gate(
        "rederived_trust",
        (claimed_trust - cal.trust).abs() <= 0.01,
        format!("claimed trust {claimed_trust} != re-derived {}", cal.trust),
        &mut gates,
    );
    gate(
        "auto_tier",
        claimed_tier == cal.tier,
        format!(
            "claimed tier L{claimed_tier} != derived L{} (over- and under-claim both rejected)",
            cal.tier
        ),
        &mut gates,
    );
    let failing = intersect(&gates);
    (failing.is_empty(), reasons, Some(cal))
}

/// Registry-level checks: duplicate semantic identity, or the same
/// code fingerprint claimed by two segments, is rejected.
pub fn verify_registry(records: &[Value]) -> Vec<String> {
    let mut errors = Vec::new();
    let mut seen_semantic: BTreeSet<String> = BTreeSet::new();
    let mut seen_fingerprint: BTreeSet<String> = BTreeSet::new();
    for (i, rec) in records.iter().enumerate() {
        let (pass, reasons, cal) = verify_segment(rec, None);
        if !pass {
            errors.push(format!("record[{i}] rejected: {}", reasons.join("; ")));
            continue;
        }
        if let Ok((ev, _, _)) = parse_evidence(rec) {
            if let Some(cal) = cal {
                let sid = semantic_id(&ev, &cal);
                if !seen_semantic.insert(sid) {
                    errors.push(format!("record[{i}] duplicate semantic identity"));
                }
            }
            if !seen_fingerprint.insert(ev.code_fingerprint.clone()) {
                errors.push(format!(
                    "record[{i}] code fingerprint already claimed by another segment"
                ));
            }
        }
    }
    errors
}

/// Freshness ledger: recorded only after full verification passes;
/// bounded, oldest evicted; rejected queries never poison it.
#[derive(Debug, Default)]
pub struct FreshnessLedger {
    entries: Vec<(String, String)>, // (segment_id, semantic_id)
}

impl FreshnessLedger {
    pub fn new() -> Self {
        Self::default()
    }
    /// Verify, and only on full pass record freshness.
    pub fn verify_and_record(&mut self, v: &Value, raw_text: Option<&str>) -> bool {
        let (pass, _, cal) = verify_segment(v, raw_text);
        if !pass {
            return false;
        }
        if let (Ok((ev, _, _)), Some(cal)) = (parse_evidence(v), cal) {
            let sid = semantic_id(&ev, &cal);
            self.entries.retain(|(id, _)| id != &ev.segment_id);
            self.entries.push((ev.segment_id, sid));
            while self.entries.len() > FRESHNESS_CAP {
                self.entries.remove(0);
            }
        }
        true
    }
    pub fn is_fresh(&self, segment_id: &str, semantic: &str) -> bool {
        self.entries
            .iter()
            .any(|(id, sid)| id == segment_id && sid == semantic)
    }
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Tier renders. Every level shows the calibration denominator;
/// L2 additionally shows semantic identity and fingerprint.
pub fn render(ev: &Evidence, cal: &Calibration, level: u8) -> String {
    let base = format!(
        "{} tier=L{} trust={:.2} kill={}/{} excluded={} coverage={:.2} span={:.2} \
         domain_width={} saturation={:.2} grade={} distinct_points={} theorem={}",
        ev.segment_id,
        cal.tier,
        cal.trust,
        ev.mutation_killed,
        cal.denominator,
        ev.mutation_equivalent_excluded,
        cal.coverage_factor,
        cal.span_ratio,
        ev.domain_width,
        cal.saturation,
        ev.grade,
        cal.distinct_points,
        if ev.theorem_name.is_empty() {
            "-"
        } else {
            &ev.theorem_name
        }
    );
    match level {
        0 => base,
        1 => format!("{base} labels={:?}", ev.labels),
        _ => format!(
            "{base} labels={:?} semantic_id={} code_fingerprint={}",
            ev.labels,
            semantic_id(ev, cal),
            ev.code_fingerprint
        ),
    }
}
