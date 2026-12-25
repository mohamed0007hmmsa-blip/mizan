//! General rules: the ONE rule system, checking, canonical text,
//! feasibility. Faithful port of `engine/rules.py`.
//!
//! The rule is the reference: a drawing is judged only against the
//! rules of its task, never by matching cells to a picture. There
//! is exactly ONE rule type ([`engine_core::program::Rule`]) with exactly
//! ONE checker in this module. One semantics per kind, frozen here
//! (see `engine/rules.py` module docstring for the full statement):
//! count, percentage (half-up exact integer arithmetic; over an
//! empty drawing satisfied only when p == 0), mixed, equal_division,
//! adjacency_ban, adjacency_require ("next to" = sharing a side,
//! never diagonal; radius 2 horizontal only), position, symmetry,
//! tiling (empty cells unconstrained), exclusion, construction
//! (pyramid cells must be filled).
//!
//! Feasibility: [`validate_rule_set`] checks a rule set against the
//! drawing bounds at generation time. A rule set that cannot be
//! satisfied is never issued: provable infeasibility is
//! [`FeasibilityError::Infeasible`]; without a witness a bounded
//! search is attempted, and if it cannot settle the question it is
//! [`FeasibilityError::Unproven`] instead of guessing.
//!
//! Canonical rule text (`RULE <kind> k=v ...` in declaration order)
//! is spelled here exactly as `engine/textgen.describe_rule` spells
//! it, because every `RuleResult.rule_id` carries it; the textgen
//! module owns the same spelling for descriptions. The two must
//! agree byte for byte -- divergence is a bug.

use engine_core::blocks::{is_valid_token, Block, Drawing, MAX_DRAWING_CELLS};
use engine_core::program::{rule_param_order, try_rule_params, Rule, RULE_KINDS};
use engine_core::{py_repr_str, py_repr_str_list, rule_int_param as int_param};
use std::collections::BTreeSet;

/// TEST A -- executing the drawing precisely (structural rules).
pub const TEST_A_KINDS: [&str; 5] = [
    "position",
    "symmetry",
    "tiling",
    "exclusion",
    "construction",
];

/// TEST B -- executing the GLOBAL rules for the drawing.
pub const TEST_B_KINDS: [&str; 6] = [
    "count",
    "percentage",
    "mixed",
    "equal_division",
    "adjacency_ban",
    "adjacency_require",
];

/// Feasibility failures, mirroring Python's exception types:
/// `InfeasibleRuleSet`, `FeasibilityUnproven`, `UnknownRuleKind`
/// (all `ValueError` subclasses in Python).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FeasibilityError {
    /// A rule set that cannot be satisfied within the given bounds.
    /// Such a set must never be issued as a task.
    Infeasible(String),
    /// Feasibility could not be settled within the search budget.
    Unproven(String),
    /// A rule kind with no checker. Fail loudly: a rule the engine
    /// cannot check must never be silently ignored.
    UnknownKind(String),
}

impl std::fmt::Display for FeasibilityError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FeasibilityError::Infeasible(m)
            | FeasibilityError::Unproven(m)
            | FeasibilityError::UnknownKind(m) => write!(f, "{m}"),
        }
    }
}

impl std::error::Error for FeasibilityError {}

// ---------------------------------------------------------------------------
// Exact integer helpers
// ---------------------------------------------------------------------------

/// Half-up rounding: floor(x + 0.5). 3.5 -> 4, 2.5 -> 3.
/// Panics on a non-finite or out-of-`i64` input (Python
/// `math.floor` raises there too): the saturating float-to-int
/// cast silently turned NaN into 0 and infinity into
/// `i64::MAX`, a plausible-looking count from corrupt input.
pub fn half_up(x: f64) -> i64 {
    let y = (x + 0.5).floor();
    assert!(
        y.is_finite() && y >= i64::MIN as f64 && y < -(i64::MIN as f64),
        "half_up({x}) is not a finite i64 count"
    );
    y as i64
}

/// Required count for `p` percent of `total`, half-up, in exact
/// integer arithmetic: `(2*p*total + 100) // 200`. The float form
/// disagrees at some (p, total) pairs, so it is never used.
pub fn percent_to_count(p: i64, total: i64) -> i64 {
    if total <= 0 {
        return 0;
    }
    // i128: a corrupt huge `p` must not overflow (panic in debug,
    // wrap to a passable small required count in release).
    let required = (2i128 * p as i128 * total as i128 + 100).div_euclid(200);
    required.clamp(i64::MIN as i128, i64::MAX as i128) as i64
}

// ---------------------------------------------------------------------------
// Results
// ---------------------------------------------------------------------------

/// One value in a [`RuleResult`]'s machine-readable `detail`,
/// mirroring the Python dict values (ints, bools, strings, cell
/// lists, count dicts).
#[derive(Clone, Debug, PartialEq)]
pub enum DetailValue {
    /// Integer variant.
    Int(i64),
    /// Boolean variant.
    Bool(bool),
    /// String variant.
    Str(String),
    /// Cells variant.
    Cells(Vec<(i64, i64)>),
    /// Python list of ((x, y), (nx, ny)) pairs (tiling mismatches).
    CellPairs(Vec<((i64, i64), (i64, i64))>),
    /// Python dict of value -> count, insertion order preserved.
    Counts(Vec<(String, i64)>),
}

impl DetailValue {
    /// Value as an integer, if it is one.
    pub fn as_int(&self) -> Option<i64> {
        match self {
            DetailValue::Int(n) => Some(*n),
            _ => None,
        }
    }

    /// JSON rendering (for `to_dict`-like serialisation).
    pub fn to_json(&self) -> String {
        match self {
            DetailValue::Int(n) => n.to_string(),
            DetailValue::Bool(b) => b.to_string(),
            DetailValue::Str(s) => engine_core::json_str(s),
            DetailValue::Cells(cells) => {
                let inner: Vec<String> = cells.iter().map(|(x, y)| format!("[{x}, {y}]")).collect();
                format!("[{}]", inner.join(", "))
            }
            DetailValue::CellPairs(pairs) => {
                let inner: Vec<String> = pairs
                    .iter()
                    .map(|((x, y), (nx, ny))| format!("[[{x}, {y}], [{nx}, {ny}]]"))
                    .collect();
                format!("[{}]", inner.join(", "))
            }
            DetailValue::Counts(counts) => {
                // Hand-built duplicate keys: keep the first, as
                // `detail_get` does, never emit duplicate JSON
                // keys a parser would resolve to the last.
                let mut seen: Vec<&str> = Vec::new();
                let mut inner: Vec<String> = Vec::new();
                for (k, v) in counts {
                    if seen.contains(&k.as_str()) {
                        continue;
                    }
                    seen.push(k.as_str());
                    inner.push(format!("{}: {v}", engine_core::json_str(k)));
                }
                format!("{{{}}}", inner.join(", "))
            }
        }
    }
}

/// One rule's verdict. Verification is exact: a rule is satisfied
/// or it is not; there is no partial credit per rule. `detail` is
/// machine-readable evidence (Python dict, insertion order kept);
/// `evidence` is one human-readable sentence, byte-identical to
/// Python's. `rule_id` is the rule's canonical text.
#[derive(Clone, Debug, PartialEq)]
pub struct RuleResult {
    /// Rule id.
    pub rule_id: String,
    /// Rule kind.
    pub rule_kind: String,
    /// Whether the rule is satisfied.
    pub satisfied: bool,
    /// Detail record.
    pub detail: Vec<(String, DetailValue)>,
    /// Evidence strings.
    pub evidence: String,
}

impl RuleResult {
    /// Detail value by key, if present.
    pub fn detail_get(&self, key: &str) -> Option<&DetailValue> {
        self.detail.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    /// `detail["observed"]` where the kind records one
    /// (count/percentage).
    pub fn observed(&self) -> Option<i64> {
        self.detail_get("observed").and_then(|v| v.as_int())
    }

    /// `detail["required"]` where the kind records one
    /// (count/percentage).
    pub fn required(&self) -> Option<i64> {
        self.detail_get("required").and_then(|v| v.as_int())
    }

    /// Python dict shape as JSON.
    pub fn to_json(&self) -> String {
        // Duplicate detail keys (hand-built only; checkers emit
        // unique keys): keep the first, matching `detail_get`.
        let mut seen: Vec<&str> = Vec::new();
        let mut detail: Vec<String> = Vec::new();
        for (k, v) in &self.detail {
            if seen.contains(&k.as_str()) {
                continue;
            }
            seen.push(k.as_str());
            detail.push(format!("{}: {}", engine_core::json_str(k), v.to_json()));
        }
        format!(
            "{{\"rule_id\": {}, \"rule_kind\": {}, \"satisfied\": {}, \
             \"detail\": {{{}}}, \"evidence\": {}}}",
            engine_core::json_str(&self.rule_id),
            engine_core::json_str(&self.rule_kind),
            self.satisfied,
            detail.join(", "),
            engine_core::json_str(&self.evidence)
        )
    }
}

// ---------------------------------------------------------------------------
// Canonical text
// ---------------------------------------------------------------------------

/// The canonical one-line text stating `rule` exactly, in the
/// unified vocabulary (`RULE <kind> <params>` in declaration
/// order). Identical spelling to `engine/textgen.describe_rule`
/// for every valid rule.
///
/// A hand-built corrupt rule (unknown kind, missing / extra /
/// duplicated parameters) never panics here and never collides
/// with a valid rule's identity: it renders every stored
/// parameter in sorted order, which is visibly non-canonical
/// (wrong parameter set) and `parse_rule_line` rejects it.
/// Before this, unknown/missing panicked (so the certificate
/// gate panicked on a corrupt rule instead of refusing it) and
/// an extra/duplicated parameter silently shared the clean
/// rule's identity. Parameter order alone is not corruption:
/// a rule whose parameter set is exact renders canonically
/// whatever its storage order, so identity still catches
/// duplicates across storage orders.
pub fn describe_rule(rule: &Rule) -> String {
    if RULE_KINDS.contains(&rule.kind.as_str()) {
        let order = rule_param_order(&rule.kind);
        let exact = rule.params.len() == order.len()
            && order
                .iter()
                .all(|k| rule.params.iter().filter(|(pk, _)| pk == k).count() == 1);
        if exact {
            let params: Vec<String> = order
                .iter()
                .map(|k| format!("{k}={}", rule.get(k)))
                .collect();
            return format!("RULE {} {}", rule.kind, params.join(" "))
                .trim_end()
                .to_string();
        }
    }
    let mut params = rule.params.clone();
    params.sort();
    let rendered: Vec<String> = params.iter().map(|(k, v)| format!("{k}={v}")).collect();
    format!("RULE {} {}", rule.kind, rendered.join(" "))
        .trim_end()
        .to_string()
}

/// Parse one canonical rule line back into a Rule. Accepts the line
/// with or without the leading `RULE ` word. One trailing `.` or
/// `;` (sentence punctuation) is not part of the rule.
/// `describe_rule(parse_rule_text(t)) == t` for every canonical
/// line (round-trip); a non-canonical spelling is an error, as in
/// `engine/textgen.parse_rule_line`. Semantically invalid rules
/// (bad target/op/integer, duplicate equal-division values,
/// corrupt tokens, out-of-range counts/percents) are errors too:
/// parsing must not issue a rule the checker would refuse.
///
/// The exact text is tried first, so a canonical line whose last
/// value legitimately ends in `.` (a position symbol) round-trips
/// unchanged; only when the exact text is not a valid rule is one
/// trailing sentence punctuation stripped and the parse retried
/// (`... op===.` is `op` `==` plus a full stop, because `==.`
/// is not a valid op).
pub fn parse_rule_text(text: &str) -> Result<Rule, FeasibilityError> {
    let text = text.trim();
    if text.is_empty() {
        return Err(FeasibilityError::Infeasible("empty rule text".into()));
    }
    let candidate = if text.starts_with("RULE ") {
        text.to_string()
    } else {
        format!("RULE {text}")
    };
    match parse_rule_line(&candidate) {
        Ok(rule) => Ok(rule),
        Err(exact_err) => {
            if candidate.ends_with('.') || candidate.ends_with(';') {
                let stripped = candidate[..candidate.len() - 1].trim_end();
                if let Ok(rule) = parse_rule_line(stripped) {
                    return Ok(rule);
                }
            }
            // First word (after optional "RULE ") must be a known
            // kind, reported as UnknownKind as before.
            let first = text
                .strip_prefix("RULE ")
                .unwrap_or(text)
                .split_whitespace()
                .next()
                .unwrap_or("");
            if !RULE_KINDS.contains(&first) {
                return Err(FeasibilityError::UnknownKind(format!(
                    "no checker registered for rule kind {}",
                    py_repr_str(first)
                )));
            }
            Err(exact_err)
        }
    }
}

/// `engine/textgen.parse_rule_line`: strict canonical `RULE ...`
/// line; re-serialising must reproduce the line exactly, and the
/// rule must be semantically valid ([`validate_rule_params`]).
pub fn parse_rule_line(line: &str) -> Result<Rule, FeasibilityError> {
    let line = line.trim();
    let rest = line.strip_prefix("RULE ").ok_or_else(|| {
        FeasibilityError::Infeasible(format!("bad RULE line: {}", py_repr_str(line)))
    })?;
    let mut parts = rest.splitn(2, ' ');
    let kind = parts.next().unwrap_or("");
    if kind.is_empty() || kind.contains(char::is_whitespace) {
        return Err(FeasibilityError::Infeasible(format!(
            "bad RULE line: {}",
            py_repr_str(line)
        )));
    }
    if !RULE_KINDS.contains(&kind) {
        return Err(FeasibilityError::Infeasible(format!(
            "unknown rule kind {}",
            py_repr_str(kind)
        )));
    }
    let param_text = parts.next().unwrap_or("");
    // Python _PARAM_RE = ([A-Za-z_][A-Za-z0-9_]*)=(\S+), findall,
    // later duplicates overwrite earlier ones in the dict. The
    // canonical re-serialisation check below then rejects any
    // line that carried a duplicate or junk token.
    let mut params: Vec<(String, String)> = Vec::new();
    for token in param_text.split_whitespace() {
        if let Some(eq) = token.find('=') {
            let (key, value) = (&token[..eq], &token[eq + 1..]);
            if is_param_key(key) && !value.is_empty() {
                params.retain(|(k, _)| k != key);
                params.push((key.to_string(), value.to_string()));
            }
        }
    }
    let pairs: Vec<(&str, &str)> = params
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    let rule = Rule::try_new(
        kind,
        try_rule_params(kind, &pairs).map_err(FeasibilityError::Infeasible)?,
    )
    .map_err(FeasibilityError::Infeasible)?;
    if describe_rule(&rule) != line {
        return Err(FeasibilityError::Infeasible(format!(
            "RULE line is not canonical: {}",
            py_repr_str(line)
        )));
    }
    validate_rule_params(&rule).map_err(FeasibilityError::Infeasible)?;
    Ok(rule)
}

fn is_param_key(key: &str) -> bool {
    let mut chars = key.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Canonical identity of a rule for exact comparison: its canonical
/// text. Two rules state the same content iff their identities are
/// equal.
pub fn rule_identity(rule: &Rule) -> String {
    describe_rule(rule)
}

// ---------------------------------------------------------------------------
// Shared helpers for the checkers
// ---------------------------------------------------------------------------

fn compare(op: &str, observed: i64, required: i64) -> Result<bool, String> {
    match op {
        "==" => Ok(observed == required),
        ">=" => Ok(observed >= required),
        "<=" => Ok(observed <= required),
        other => Err(format!("unknown comparison op {}", py_repr_str(other))),
    }
}

// Typed, not a panic: the only callers (`check_count` /
// `check_percentage`) already return `Result`, so an unknown
// op propagates as the same `Err` `compare` above produces
// instead of panicking. A silent default word would falsify
// rule detail text, so there is still no default.
fn op_word(op: &str) -> Result<&'static str, String> {
    match op {
        "==" => Ok("exactly"),
        ">=" => Ok("at least"),
        "<=" => Ok("at most"),
        other => Err(format!("unknown comparison op {}", py_repr_str(other))),
    }
}

fn pick<'a>(block: &'a Block, target: &str) -> Result<&'a str, String> {
    match target {
        "color" => Ok(&block.color),
        "symbol" => Ok(&block.symbol),
        other => Err(format!("unknown rule target {}", py_repr_str(other))),
    }
}

fn matches_side(side: &str, block: &Block) -> Result<bool, String> {
    let (kind, value) = match side.split_once(':') {
        Some((k, v)) => (k, v),
        None => (side, ""),
    };
    if kind != "color" && kind != "symbol" {
        return Err(format!("bad adjacency side {}", py_repr_str(side)));
    }
    Ok(pick(block, kind)? == value)
}

/// Cells that count as "next to" `(x, y)` under the rule. Radius 1,
/// any direction: the four side-sharing neighbours. Radius 1,
/// left/right: the immediate neighbour on that side. Radius 2:
/// horizontal only (same row, one or two block-steps away); the
/// direction restricts the side, "any" takes both. Order matches
/// Python `_cells_in_direction` exactly. Non-positive bounds, a
/// radius other than 1/2, and an unknown direction are errors,
/// never an empty neighbour list a ban would vacuously pass.
/// Neighbour coordinates use checked arithmetic: a cell at the
/// `i64` extreme has no neighbour beyond it, not a saturated
/// duplicate of itself.
pub fn cells_in_direction(
    width: i64,
    height: i64,
    x: i64,
    y: i64,
    radius: i64,
    direction: &str,
) -> Result<Vec<(i64, i64)>, String> {
    if width <= 0 || height <= 0 {
        return Err(format!(
            "adjacency bounds must be positive, got {width}x{height}"
        ));
    }
    if radius != 1 && radius != 2 {
        return Err(format!("adjacency radius must be 1 or 2, got {radius}"));
    }
    if !matches!(direction, "any" | "left" | "right") {
        return Err(format!(
            "unknown adjacency direction {}",
            py_repr_str(direction)
        ));
    }
    let mut out: Vec<(i64, i64)> = Vec::new();
    let mut push = |cx: Option<i64>, cy: Option<i64>| {
        if let (Some(cx), Some(cy)) = (cx, cy) {
            out.push((cx, cy));
        }
    };
    if radius == 1 {
        if direction == "any" || direction == "left" {
            push(x.checked_sub(1), Some(y));
        }
        if direction == "any" || direction == "right" {
            push(x.checked_add(1), Some(y));
        }
        if direction == "any" {
            push(Some(x), y.checked_sub(1));
            push(Some(x), y.checked_add(1));
        }
    } else {
        if direction == "any" || direction == "left" {
            for step in [1, 2] {
                push(x.checked_sub(step), Some(y));
            }
        }
        if direction == "any" || direction == "right" {
            for step in [1, 2] {
                push(x.checked_add(step), Some(y));
            }
        }
    }
    Ok(out
        .into_iter()
        .filter(|(cx, cy)| *cx >= 0 && *cx < width && *cy >= 0 && *cy < height)
        .collect())
}

/// Pyramid cells below apex `(apex_x, apex_y)` for `rows` rows
/// (widths 1, 3, 5, ...), Python `_pyramid_cells` order.
/// `rows <= 0` is the empty pyramid. A pyramid larger than
/// [`MAX_DRAWING_CELLS`] cells (the bound every engine gate
/// already refuses above; a pyramid that fits a valid grid has
/// at most that many cells) or one whose coordinates overflow
/// `i64` panics with a message instead of hanging / exhausting
/// memory materialising a corrupt rule's cell list -- callers
/// that must refuse such rules cleanly gate on
/// [`validate_rule_params`] first, which bounds `rows`, or
/// call [`try_pyramid_cells`] for the same refusal as `Err`.
pub fn pyramid_cells(apex_x: i64, apex_y: i64, rows: i64) -> Vec<(i64, i64)> {
    try_pyramid_cells(apex_x, apex_y, rows).unwrap_or_else(|e| panic!("{e}"))
}

/// Checked [`pyramid_cells`]: over-bound, coordinate-overflow
/// and unmaterialisable pyramids are clean `Err`s (same
/// messages), decided before allocating -- for corrupt
/// hand-built construction rules that bypass
/// [`validate_rule_params`].
pub fn try_pyramid_cells(apex_x: i64, apex_y: i64, rows: i64) -> Result<Vec<(i64, i64)>, String> {
    if rows <= 0 {
        return Ok(Vec::new());
    }
    let total = (rows as i128) * (rows as i128);
    if total > MAX_DRAWING_CELLS as i128 {
        return Err(format!(
            "pyramid of {rows} rows has {total} cells, above the {MAX_DRAWING_CELLS} engine bound"
        ));
    }
    let span = rows - 1;
    if apex_x.checked_sub(span).is_none()
        || apex_x.checked_add(span).is_none()
        || apex_y.checked_add(span).is_none()
    {
        return Err(format!(
            "pyramid apex ({apex_x}, {apex_y}) with {rows} rows overflows i64 coordinates"
        ));
    }
    let mut cells = Vec::new();
    cells
        .try_reserve_exact(total as usize)
        .map_err(|_| format!("pyramid of {rows} rows too large to materialise"))?;
    for i in 0..rows {
        let y = apex_y + i;
        for x in (apex_x - i)..=(apex_x + i) {
            cells.push((x, y));
        }
    }
    Ok(cells)
}

/// Semantic parameter validation shared by the feasibility gate,
/// the checker dispatcher, and rule-text parsing: known kind,
/// exactly the required parameters in canonical sorted storage
/// (no missing / extra / duplicated / unsorted parameters, plain
/// token values), integer parameters in canonical decimal
/// spelling, enum parameters holding a documented value, and
/// value tokens that are usable alphabet units. A hand-built
/// rule failing this
/// is rejected cleanly instead of panicking a checker, passing
/// vacuously on an empty drawing (an unknown target/op/side was
/// never consulted there), or being silently reinterpreted
/// (e.g. an unknown symmetry axis as horizontal, a duplicated
/// equal-division value inflating the required total, `n=01`
/// duplicating `n=1` under a different identity).
///
/// Deliberately NOT range-checked here, because the checker
/// defines their meaning (the independent spec in
/// engine-uniqueness encodes the same quirks and compares
/// against this checker on degenerate rules): negative counts,
/// percents outside 0..=100, mixed rules with equal values,
/// duplicated equal-division values, inverted exclusion
/// rectangles (vacuous), construction `rows <= 0` (false),
/// tiling periods (0 is one-axis tiling, negative shifts the
/// other way), and out-of-grid position / apex coordinates.
/// Those degenerate forms are rejected at issuance by
/// [`validate_rule_set`]'s static feasibility, never issued as
/// tasks, but their checker verdicts stay exactly as documented
/// so scores and the independent audit remain comparable.
pub fn validate_rule_params(rule: &Rule) -> Result<(), String> {
    if !RULE_KINDS.contains(&rule.kind.as_str()) {
        return Err(format!(
            "no checker registered for rule kind {}",
            py_repr_str(&rule.kind)
        ));
    }
    // Exact parameter set, plain tokens, canonical sorted
    // storage -- the same contract Rule::try_new enforces,
    // re-checked because struct literals bypass it.
    let pairs: Vec<(&str, &str)> = rule
        .params
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    let canonical = try_rule_params(&rule.kind, &pairs)?;
    if canonical != rule.params {
        return Err(format!(
            "rule {} parameters are not in canonical sorted storage",
            py_repr_str(&rule.kind)
        ));
    }
    fn int(rule: &Rule, key: &str) -> Result<i64, String> {
        let raw = rule.get_opt(key).unwrap_or("");
        let value = raw.parse::<i64>().map_err(|_| {
            format!(
                "invalid literal for int() with base 10: {}",
                py_repr_str(raw)
            )
        })?;
        if value.to_string() != raw {
            return Err(format!(
                "rule {} parameter {key}={} is not canonical decimal",
                rule.kind,
                py_repr_str(raw)
            ));
        }
        Ok(value)
    }
    fn token<'a>(rule: &'a Rule, key: &str) -> Result<&'a str, String> {
        let value = rule.get_opt(key).unwrap_or("");
        if !is_valid_token(value) {
            return Err(format!(
                "rule {} parameter {key}={} is not a valid token",
                rule.kind,
                py_repr_str(value)
            ));
        }
        Ok(value)
    }
    fn target(rule: &Rule) -> Result<(), String> {
        match rule.get_opt("target") {
            Some("color" | "symbol") => Ok(()),
            other => Err(format!(
                "unknown rule target {}",
                py_repr_str(other.unwrap_or(""))
            )),
        }
    }
    fn op(rule: &Rule) -> Result<(), String> {
        match rule.get_opt("op") {
            Some("==" | ">=" | "<=") => Ok(()),
            other => Err(format!(
                "unknown comparison op {}",
                py_repr_str(other.unwrap_or(""))
            )),
        }
    }
    match rule.kind.as_str() {
        "count" => {
            target(rule)?;
            op(rule)?;
            token(rule, "value")?;
            int(rule, "n")?;
        }
        "percentage" => {
            target(rule)?;
            op(rule)?;
            token(rule, "value")?;
            int(rule, "p")?;
        }
        "mixed" => {
            target(rule)?;
            token(rule, "value1")?;
            token(rule, "value2")?;
            int(rule, "n1")?;
            int(rule, "p2")?;
        }
        "equal_division" => {
            target(rule)?;
            for value in rule.get_opt("values").unwrap_or("").split(',') {
                if !is_valid_token(value) {
                    return Err(format!(
                        "equal division value {} is not a valid token",
                        py_repr_str(value)
                    ));
                }
            }
            int(rule, "each")?;
        }
        "adjacency_ban" | "adjacency_require" => {
            for key in ["first", "second"] {
                let side = rule.get_opt(key).unwrap_or("");
                match side.split_once(':') {
                    Some(("color" | "symbol", v)) if is_valid_token(v) => {}
                    _ => return Err(format!("bad adjacency side {}", py_repr_str(side))),
                }
            }
            match rule.get_opt("direction") {
                Some("any" | "left" | "right") => {}
                other => {
                    return Err(format!(
                        "unknown adjacency direction {}",
                        py_repr_str(other.unwrap_or(""))
                    ))
                }
            }
            match int(rule, "radius")? {
                1 | 2 => {}
                r => return Err(format!("adjacency radius must be 1 or 2, got {r}")),
            }
        }
        "position" => {
            int(rule, "x")?;
            int(rule, "y")?;
            token(rule, "color")?;
            token(rule, "symbol")?;
        }
        "symmetry" => match rule.get_opt("axis") {
            Some("vertical" | "horizontal" | "both") => {}
            other => {
                return Err(format!(
                    "unknown symmetry axis {}",
                    py_repr_str(other.unwrap_or(""))
                ))
            }
        },
        "tiling" => {
            int(rule, "period_x")?;
            int(rule, "period_y")?;
        }
        "exclusion" => {
            for k in ["x0", "y0", "x1", "y1"] {
                int(rule, k)?;
            }
        }
        "construction" => {
            if rule.get_opt("shape") != Some("pyramid") {
                return Err(format!(
                    "unknown construction shape {}",
                    py_repr_str(rule.get_opt("shape").unwrap_or(""))
                ));
            }
            int(rule, "apex_x")?;
            int(rule, "apex_y")?;
            int(rule, "rows")?;
        }
        // Kind was checked against RULE_KINDS at entry; this
        // arm is the same typed refusal, not a panic, if the
        // two lists ever drift apart.
        other => {
            return Err(format!(
                "no checker registered for rule kind {}",
                py_repr_str(other)
            ))
        }
    }
    Ok(())
}

fn try_int_param(rule: &Rule, key: &str) -> Result<i64, String> {
    let raw = rule.get_opt(key).ok_or_else(|| {
        format!(
            "rule {} has no parameter {}",
            py_repr_str(&rule.kind),
            py_repr_str(key)
        )
    })?;
    raw.parse::<i64>().map_err(|_| {
        format!(
            "invalid literal for int() with base 10: {}",
            py_repr_str(raw)
        )
    })
}

// ---------------------------------------------------------------------------
// Checkers: one function per kind, one semantics per kind.
// ---------------------------------------------------------------------------

fn result(
    rule: &Rule,
    satisfied: bool,
    detail: Vec<(String, DetailValue)>,
    evidence: String,
) -> RuleResult {
    RuleResult {
        rule_id: describe_rule(rule),
        rule_kind: rule.kind.clone(),
        satisfied,
        detail,
        evidence,
    }
}

fn detail(pairs: Vec<(&str, DetailValue)>) -> Vec<(String, DetailValue)> {
    pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect()
}

/// Cell lookup that never panics on a hand-built ragged drawing
/// (storage shorter than the declared dimensions): a missing
/// cell is empty. Valid drawings are unaffected.
fn cell_at(drawing: &Drawing, x: usize, y: usize) -> Option<&Block> {
    drawing
        .cells
        .get(y)
        .and_then(|row| row.get(x))
        .and_then(|cell| cell.as_ref())
}

fn check_count(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let (target, value) = (rule.get("target"), rule.get("value"));
    let n = try_int_param(rule, "n")?;
    let op = rule.get("op");
    let mut observed = 0i64;
    for b in drawing.filled_cells() {
        if pick(b, target)? == value {
            observed += 1;
        }
    }
    let ok = compare(op, observed, n)?;
    Ok(result(
        rule,
        ok,
        detail(vec![
            ("observed", DetailValue::Int(observed)),
            ("required", DetailValue::Int(n)),
            ("op", DetailValue::Str(op.into())),
        ]),
        format!(
            "count of {target} {value} is {observed}, required {} {n}",
            op_word(op)?
        ),
    ))
}

fn check_percentage(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let (target, value) = (rule.get("target"), rule.get("value"));
    let p = try_int_param(rule, "p")?;
    let op = rule.get("op");
    let total = drawing.n_filled() as i64;
    let mut observed = 0i64;
    for b in drawing.filled_cells() {
        if pick(b, target)? == value {
            observed += 1;
        }
    }
    let (ok, required) = if total == 0 {
        (p == 0, 0)
    } else {
        let required = percent_to_count(p, total);
        (compare(op, observed, required)?, required)
    };
    Ok(result(
        rule,
        ok,
        detail(vec![
            ("observed", DetailValue::Int(observed)),
            ("required", DetailValue::Int(required)),
            ("p", DetailValue::Int(p)),
            ("op", DetailValue::Str(op.into())),
            ("total_filled", DetailValue::Int(total)),
        ]),
        format!(
            "{p}% of {total} filled cells holding {target} {value} is \
             {observed}, required {} {required}",
            op_word(op)?
        ),
    ))
}

fn check_mixed(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let target = rule.get("target");
    let (value1, n1) = (rule.get("value1"), try_int_param(rule, "n1")?);
    let (value2, p2) = (rule.get("value2"), try_int_param(rule, "p2")?);
    let filled = drawing.filled_cells();
    let mut observed1 = 0i64;
    let mut rest: Vec<&Block> = Vec::new();
    for b in &filled {
        if pick(b, target)? == value1 {
            observed1 += 1;
        } else {
            rest.push(b);
        }
    }
    let need2 = if rest.is_empty() {
        0
    } else {
        percent_to_count(p2, rest.len() as i64)
    };
    let mut observed2 = 0i64;
    for b in &rest {
        if pick(b, target)? == value2 {
            observed2 += 1;
        }
    }
    let ok = observed1 == n1 && observed2 == need2;
    Ok(result(
        rule,
        ok,
        detail(vec![
            ("observed1", DetailValue::Int(observed1)),
            ("required1", DetailValue::Int(n1)),
            ("observed2", DetailValue::Int(observed2)),
            ("required2", DetailValue::Int(need2)),
            ("rest", DetailValue::Int(rest.len() as i64)),
        ]),
        format!(
            "mixed: {observed1} blocks hold {target} {value1} (required \
             exactly {n1}); {observed2} of the {} remaining hold {target} \
             {value2} (required {need2})",
            rest.len()
        ),
    ))
}

fn check_equal_division(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let target = rule.get("target");
    let values: Vec<String> = rule
        .get("values")
        .split(',')
        .map(|s| s.to_string())
        .collect();
    let each = try_int_param(rule, "each")?;
    let filled = drawing.filled_cells();
    // Python dict comprehension: duplicate values collapse, first
    // insertion order kept.
    let mut counts: Vec<(String, i64)> = Vec::new();
    for v in &values {
        if counts.iter().any(|(k, _)| k == v) {
            continue;
        }
        let mut c = 0i64;
        for b in &filled {
            if pick(b, target)? == v.as_str() {
                c += 1;
            }
        }
        counts.push((v.clone(), c));
    }
    let total_wide = values.len() as i128 * each as i128;
    let total = total_wide.clamp(i64::MIN as i128, i64::MAX as i128) as i64;
    let ok = drawing.n_filled() as i128 == total_wide && counts.iter().all(|(_, c)| *c == each);
    let counts_repr = format!(
        "{{{}}}",
        counts
            .iter()
            .map(|(k, v)| format!("{}: {v}", py_repr_str(k)))
            .collect::<Vec<_>>()
            .join(", ")
    );
    Ok(result(
        rule,
        ok,
        detail(vec![
            ("counts", DetailValue::Counts(counts)),
            ("each", DetailValue::Int(each)),
            ("total", DetailValue::Int(total)),
            ("total_filled", DetailValue::Int(drawing.n_filled() as i64)),
        ]),
        format!(
            "equal division of {total} among {target}s {}: counts \
             {counts_repr}, each must be {each} and total filled must be \
             {total}",
            py_repr_str_list(&values)
        ),
    ))
}

fn check_adjacency(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let (first, second) = (rule.get("first"), rule.get("second"));
    let direction = rule.get("direction");
    let radius = try_int_param(rule, "radius")?;
    let mut a_cells: Vec<(i64, i64)> = Vec::new();
    for b in drawing.filled_cells() {
        if matches_side(first, b)? {
            a_cells.push((b.x as i64, b.y as i64));
        }
    }
    let has_neighbour = |x: i64, y: i64| -> Result<bool, String> {
        for (cx, cy) in cells_in_direction(
            drawing.width as i64,
            drawing.height as i64,
            x,
            y,
            radius,
            direction,
        )? {
            if (cx, cy) == (x, y) {
                continue;
            }
            if let Some(other) = cell_at(drawing, cx as usize, cy as usize) {
                if matches_side(second, other)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    };
    if rule.kind == "adjacency_ban" {
        let mut bad = Vec::new();
        for (x, y) in &a_cells {
            if has_neighbour(*x, *y)? {
                bad.push((*x, *y));
            }
        }
        let ok = bad.is_empty();
        let evidence = format!(
            "adjacency ban: {} cell(s) holding {first} have {second} next \
             to them (radius {radius}, {direction})",
            bad.len()
        );
        Ok(result(
            rule,
            ok,
            detail(vec![("violating_cells", DetailValue::Cells(bad))]),
            evidence,
        ))
    } else {
        let mut missing = Vec::new();
        for (x, y) in &a_cells {
            if !has_neighbour(*x, *y)? {
                missing.push((*x, *y));
            }
        }
        let ok = missing.is_empty();
        let evidence = format!(
            "adjacency requirement: {} cell(s) holding {first} lack \
             {second} next to them (radius {radius}, {direction})",
            missing.len()
        );
        Ok(result(
            rule,
            ok,
            detail(vec![(
                "cells_without_neighbour",
                DetailValue::Cells(missing),
            )]),
            evidence,
        ))
    }
}

fn check_position(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let (x, y) = (try_int_param(rule, "x")?, try_int_param(rule, "y")?);
    let (color, symbol) = (rule.get("color"), rule.get("symbol"));
    if x < 0 || x >= drawing.width as i64 || y < 0 || y >= drawing.height as i64 {
        return Ok(result(
            rule,
            false,
            detail(vec![("out_of_bounds", DetailValue::Bool(true))]),
            format!("position ({x}, {y}) is outside the grid"),
        ));
    }
    let block = cell_at(drawing, x as usize, y as usize);
    let ok = matches!(block, Some(b) if b.color == color && b.symbol == symbol);
    let holds = match block {
        Some(b) => format!("{}:{}", b.color, b.symbol),
        None => "nothing".to_string(),
    };
    Ok(result(
        rule,
        ok,
        detail(vec![("x", DetailValue::Int(x)), ("y", DetailValue::Int(y))]),
        format!("position ({x}, {y}) must hold {color} {symbol}; it holds {holds}"),
    ))
}

fn check_symmetry(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let axis = rule.get("axis");
    let symmetric = match axis {
        "both" => drawing.is_symmetric("vertical") && drawing.is_symmetric("horizontal"),
        "vertical" | "horizontal" => drawing.is_symmetric(axis),
        other => return Err(format!("unknown symmetry axis {}", py_repr_str(other))),
    };
    Ok(result(
        rule,
        symmetric,
        detail(vec![
            ("symmetric", DetailValue::Bool(symmetric)),
            ("axis", DetailValue::Str(axis.into())),
        ]),
        format!(
            "drawing is {} across the {axis} axis",
            if symmetric {
                "symmetric"
            } else {
                "not symmetric"
            }
        ),
    ))
}

fn check_tiling(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let (px, py) = (
        try_int_param(rule, "period_x")?,
        try_int_param(rule, "period_y")?,
    );
    let mut mismatches: Vec<((i64, i64), (i64, i64))> = Vec::new();
    for b in drawing.filled_cells() {
        for (ox, oy) in [(px, 0), (0, py), (px, py)] {
            let Some((nx, ny)) = (b.x as i64)
                .checked_add(ox)
                .zip((b.y as i64).checked_add(oy))
            else {
                continue;
            };
            if nx >= 0 && nx < drawing.width as i64 && ny >= 0 && ny < drawing.height as i64 {
                if let Some(other) = cell_at(drawing, nx as usize, ny as usize) {
                    if (other.color.as_str(), other.symbol.as_str())
                        != (b.color.as_str(), b.symbol.as_str())
                    {
                        mismatches.push(((b.x as i64, b.y as i64), (nx, ny)));
                    }
                }
            }
        }
    }
    let ok = mismatches.is_empty();
    let n_mismatches = mismatches.len();
    Ok(result(
        rule,
        ok,
        detail(vec![(
            "mismatched_pairs",
            DetailValue::CellPairs(mismatches),
        )]),
        format!(
            "tiling with period ({px}, {py}): {n_mismatches} mismatched \
             shifted pair(s)"
        ),
    ))
}

fn check_exclusion(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let (x0, y0) = (try_int_param(rule, "x0")?, try_int_param(rule, "y0")?);
    let (x1, y1) = (try_int_param(rule, "x1")?, try_int_param(rule, "y1")?);
    // Iterate the stored cells, not the rectangle: a corrupt
    // huge rectangle (or huge declared dimensions over ragged
    // storage) must not iterate / hang on cells that do not
    // exist. Row-major storage order gives the identical filled
    // list for every valid drawing.
    let mut filled = Vec::new();
    for (y, row) in drawing.cells.iter().enumerate() {
        if y >= drawing.height {
            break;
        }
        let y = y as i64;
        if y < y0 || y > y1 {
            continue;
        }
        for (x, cell) in row.iter().enumerate() {
            if x >= drawing.width {
                break;
            }
            let x = x as i64;
            if x >= x0 && x <= x1 && cell.is_some() {
                filled.push((x, y));
            }
        }
    }
    let ok = filled.is_empty();
    let rect = format!("({x0}, {y0}, {x1}, {y1})");
    let evidence = if filled.is_empty() {
        format!("exclusion zone {rect} is empty as required")
    } else {
        format!("exclusion zone {rect} has {} filled cell(s)", filled.len())
    };
    Ok(result(
        rule,
        ok,
        detail(vec![("filled_cells", DetailValue::Cells(filled))]),
        evidence,
    ))
}

fn check_construction(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let shape = rule.get("shape");
    let (apex_x, apex_y) = (
        try_int_param(rule, "apex_x")?,
        try_int_param(rule, "apex_y")?,
    );
    let rows = try_int_param(rule, "rows")?;
    if shape != "pyramid" {
        return Err(format!("unknown construction shape {}", py_repr_str(shape)));
    }
    // rows <= 0 is degenerate (vacuously true before); a pyramid
    // that cannot fit the grid fails without materialising a
    // corrupt huge cell list. Exact enumeration only when the
    // pyramid fits the grid bounds (every valid task).
    let fits = rows > 0
        && apex_y >= 0
        && apex_y.saturating_add(rows - 1) < drawing.height as i64
        && apex_x.saturating_sub(rows - 1) >= 0
        && apex_x.saturating_add(rows - 1) < drawing.width as i64;
    let empty_cells: Vec<(i64, i64)> = if fits {
        // Checked twin, not the panicking wrapper: a hand-built
        // drawing with huge literal dimensions passes the
        // `fits` test with a pyramid above the engine cell
        // bound, and that must be a typed `Err`, not a panic.
        try_pyramid_cells(apex_x, apex_y, rows)?
            .into_iter()
            .filter(|(x, y)| cell_at(drawing, *x as usize, *y as usize).is_none())
            .collect()
    } else {
        vec![(apex_x, apex_y)]
    };
    let ok = empty_cells.is_empty();
    let evidence = format!(
        "pyramid apex ({apex_x}, {apex_y}), {rows} rows: {} empty cell(s)",
        empty_cells.len()
    );
    Ok(result(
        rule,
        ok,
        detail(vec![(
            "empty_pyramid_cells",
            DetailValue::Cells(empty_cells),
        )]),
        evidence,
    ))
}

// ---------------------------------------------------------------------------
// Dispatcher
// ---------------------------------------------------------------------------

/// Checked [`check_rule`]: Python raises `UnknownRuleKind` /
/// `ValueError` for a kind with no checker or malformed params;
/// here that is `Err` with the same message. The rule is
/// validated ([`validate_rule_params`]) before checking, so an
/// invalid rule is `Err` on every drawing, empty included.
pub fn try_check_rule(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    // Fail closed on a semantically invalid rule before any
    // checker runs: several checkers only consult target / op /
    // sides when a filled cell exists, so an invalid rule over
    // an empty drawing used to pass vacuously, and a missing
    // parameter panicked instead of erroring.
    validate_rule_params(rule)?;
    if drawing.width == 0
        || drawing.height == 0
        || drawing.width > i64::MAX as usize
        || drawing.height > i64::MAX as usize
    {
        // Zero dimensions have no cells to judge; dimensions
        // above i64::MAX wrap negative in the checkers'
        // coordinate arithmetic and made structural rules pass
        // vacuously over a hand-built literal.
        return Err(format!(
            "drawing dimensions {}x{} are not a positive i64 grid",
            drawing.width, drawing.height
        ));
    }
    match rule.kind.as_str() {
        "count" => check_count(rule, drawing),
        "percentage" => check_percentage(rule, drawing),
        "mixed" => check_mixed(rule, drawing),
        "equal_division" => check_equal_division(rule, drawing),
        "adjacency_ban" | "adjacency_require" => check_adjacency(rule, drawing),
        "position" => check_position(rule, drawing),
        "symmetry" => check_symmetry(rule, drawing),
        "tiling" => check_tiling(rule, drawing),
        "exclusion" => check_exclusion(rule, drawing),
        "construction" => check_construction(rule, drawing),
        other => Err(format!(
            "no checker registered for rule kind {}",
            py_repr_str(other)
        )),
    }
}

/// Check one rule against a drawing. Panics on a kind with no
/// checker or malformed params -- never a silent pass (Python
/// raises).
pub fn check_rule(rule: &Rule, drawing: &Drawing) -> RuleResult {
    try_check_rule(rule, drawing).unwrap_or_else(|e| panic!("{e}"))
}

/// Check every rule against a drawing, in order.
pub fn check_rules(rules: &[Rule], drawing: &Drawing) -> Vec<RuleResult> {
    rules.iter().map(|r| check_rule(r, drawing)).collect()
}

// ---------------------------------------------------------------------------
// Contentful satisfaction: non-vacuous rule satisfaction
// ---------------------------------------------------------------------------
//
// Raw "rules satisfied" is inflated by vacuous satisfaction: an
// EMPTY drawing satisfies most negative/conditional rules. A rule
// counts as contentfully satisfied only when it is satisfied AND
// the drawing holds a witness cell for the rule's subject:
// count/percentage: a filled cell holding the target value; mixed:
// value1 or value2; equal_division: a listed value; adjacency: a
// first-side cell; position: the pinned cell filled; symmetry /
// tiling / construction: any filled cell; exclusion: always
// contentful when satisfied (the kept-empty rectangle IS the
// content).

/// True iff `drawing` holds a witness cell for `rule`'s subject.
/// Says nothing about satisfaction.
pub fn rule_has_witness(rule: &Rule, drawing: &Drawing) -> bool {
    // An invalid rule has no witness (never contentful) instead
    // of panicking on a missing parameter.
    if validate_rule_params(rule).is_err() {
        return false;
    }
    let filled = drawing.filled_cells();
    let any_pick = |target: &str, values: &[&str]| -> bool {
        filled.iter().any(|b| {
            pick(b, target)
                .map(|v| values.contains(&v))
                .unwrap_or(false)
        })
    };
    match rule.kind.as_str() {
        "count" | "percentage" => any_pick(rule.get("target"), &[rule.get("value")]),
        "mixed" => any_pick(
            rule.get("target"),
            &[rule.get("value1"), rule.get("value2")],
        ),
        "equal_division" => {
            let values: Vec<&str> = rule.get("values").split(',').collect();
            any_pick(rule.get("target"), &values)
        }
        "adjacency_ban" | "adjacency_require" => filled
            .iter()
            .any(|b| matches_side(rule.get("first"), b).unwrap_or(false)),
        "position" => {
            // Out-of-grid pin has no witness cell (was a panic via
            // drawing.at on a wrapped negative coordinate).
            match (try_int_param(rule, "x"), try_int_param(rule, "y")) {
                (Ok(x), Ok(y))
                    if x >= 0
                        && y >= 0
                        && x < drawing.width as i64
                        && y < drawing.height as i64 =>
                {
                    cell_at(drawing, x as usize, y as usize).is_some()
                }
                _ => false,
            }
        }
        "symmetry" | "tiling" | "construction" => drawing.n_filled() > 0,
        "exclusion" => true,
        // Unknown kind: no witness, never contentful (was a panic).
        _ => false,
    }
}

/// True iff `rule` is satisfied by `drawing` AND the satisfaction
/// is non-vacuous.
pub fn rule_is_contentful(rule: &Rule, drawing: &Drawing) -> bool {
    // Invalid rule: not contentful, never a panic.
    matches!(try_check_rule(rule, drawing), Ok(v) if v.satisfied) && rule_has_witness(rule, drawing)
}

/// How many of `rules` are contentfully satisfied by `drawing`.
pub fn contentful_rules_satisfied(rules: &[Rule], drawing: &Drawing) -> usize {
    rules
        .iter()
        .filter(|r| rule_is_contentful(r, drawing))
        .count()
}

// ---------------------------------------------------------------------------
// Feasibility vs bounds
// ---------------------------------------------------------------------------

/// Outcome of [`validate_rule_set`]. `feasible` is true only when
/// proven (a witness drawing was checked against every rule). A
/// returned report always has a proven witness; the search path
/// without a witness errors instead of returning.
#[derive(Clone, Debug, PartialEq)]
pub struct FeasibilityReport {
    /// Whether the rule set is feasible.
    pub feasible: bool,
    /// Whether this was proven.
    pub proven: bool,
    /// Witness drawing, when one was found.
    pub witness: Option<Drawing>,
    /// Reasons.
    pub reasons: Vec<String>,
}

/// Rectangle cells clamped to the grid: a corrupt huge rectangle
/// must not materialise billions of out-of-grid cells (OOM).
/// Callers that must detect out-of-grid rectangles check the
/// rectangle bounds separately.
fn rect_cells(rect: (i64, i64, i64, i64), width: i64, height: i64) -> Vec<(i64, i64)> {
    let (x0, y0, x1, y1) = rect;
    let mut out = Vec::new();
    for y in y0.max(0)..=y1.min(height - 1) {
        for x in x0.max(0)..=x1.min(width - 1) {
            out.push((x, y));
        }
    }
    out
}

/// Exact static contradictions. Returns reasons; empty means no
/// contradiction was found statically (not a proof of feasibility
/// -- that needs a witness). Port of Python `_static_feasibility`,
/// reason strings identical, order identical.
fn static_feasibility(rules: &[Rule], width: i64, height: i64) -> Vec<String> {
    let mut reasons: Vec<String> = Vec::new();
    let n_cells = width * height;
    let mut exclusion_cells: BTreeSet<(i64, i64)> = BTreeSet::new();
    // Python dict: insertion order kept, value updated in place.
    let mut positions: Vec<((i64, i64), String)> = Vec::new();
    let mut adjacency_pairs: BTreeSet<(String, String, String, String, String)> = BTreeSet::new();
    let mut exact_counts: Vec<((String, String), i64)> = Vec::new();
    let in_bounds = |x: i64, y: i64| x >= 0 && x < width && y >= 0 && y < height;

    for rule in rules {
        match rule.kind.as_str() {
            "count" => {
                // Degenerate-but-defined checker semantics are
                // refused at issuance (see validate_rule_params).
                if int_param(rule, "n") < 0 {
                    reasons.push(format!("count {} must not be negative", rule.get("n")));
                }
                if rule.get("op") == "==" {
                    let n = int_param(rule, "n");
                    if n > n_cells {
                        reasons.push(format!(
                            "count of {} {} == {n} exceeds {n_cells} cells",
                            rule.get("target"),
                            rule.get("value")
                        ));
                        continue;
                    }
                    exact_counts.push((
                        (
                            rule.get("target").to_string(),
                            rule.get("value").to_string(),
                        ),
                        n,
                    ));
                }
            }
            "percentage" => {
                let p = int_param(rule, "p");
                if !(0..=100).contains(&p) {
                    reasons.push(format!("percent {p} is outside 0..=100"));
                }
            }
            "mixed" => {
                if int_param(rule, "n1") < 0 {
                    reasons.push(format!(
                        "mixed count {} must not be negative",
                        rule.get("n1")
                    ));
                }
                if !(0..=100).contains(&int_param(rule, "p2")) {
                    reasons.push(format!(
                        "mixed percent {} is outside 0..=100",
                        rule.get("p2")
                    ));
                }
                if rule.get("value1") == rule.get("value2") {
                    reasons.push(format!(
                        "mixed values must differ, both are {}",
                        rule.get("value1")
                    ));
                }
                if int_param(rule, "n1") > n_cells {
                    reasons.push(format!(
                        "mixed count {} exceeds {n_cells} cells",
                        rule.get("n1")
                    ));
                }
            }
            "equal_division" => {
                if int_param(rule, "each") < 0 {
                    reasons.push(format!(
                        "equal division each {} must not be negative",
                        rule.get("each")
                    ));
                }
                {
                    let values: Vec<&str> = rule.get("values").split(',').collect();
                    let mut seen: Vec<&str> = Vec::new();
                    for value in &values {
                        if seen.contains(value) {
                            reasons.push(format!("equal division value {value} is duplicated"));
                            break;
                        }
                        seen.push(value);
                    }
                }
                let total =
                    int_param(rule, "each") as i128 * rule.get("values").split(',').count() as i128;
                if total > n_cells as i128 {
                    reasons.push(format!(
                        "equal division total {total} exceeds {n_cells} cells"
                    ));
                }
            }
            "position" => {
                let (x, y) = (int_param(rule, "x"), int_param(rule, "y"));
                if !in_bounds(x, y) {
                    reasons.push(format!(
                        "position ({x}, {y}) is outside the {width}x{height} grid"
                    ));
                } else {
                    let want = format!("{}:{}", rule.get("color"), rule.get("symbol"));
                    if let Some((_, existing)) = positions.iter_mut().find(|(k, _)| *k == (x, y)) {
                        if *existing != want {
                            reasons.push(format!(
                                "two position rules disagree at ({x}, {y}): \
                                 {existing} vs {want}"
                            ));
                        }
                        *existing = want;
                    } else {
                        positions.push(((x, y), want));
                    }
                }
            }
            "exclusion" => {
                let rect = (
                    int_param(rule, "x0"),
                    int_param(rule, "y0"),
                    int_param(rule, "x1"),
                    int_param(rule, "y1"),
                );
                if rect.0 > rect.2 || rect.1 > rect.3 {
                    reasons.push(format!(
                        "exclusion zone ({}, {}, {}, {}) has inverted corners",
                        rect.0, rect.1, rect.2, rect.3
                    ));
                }
                let cells = rect_cells(rect, width, height);
                if rect.0 < 0 || rect.1 < 0 || rect.2 >= width || rect.3 >= height {
                    // (only when the rectangle is non-empty)
                    if rect.0 <= rect.2 && rect.1 <= rect.3 {
                        reasons.push(format!(
                            "exclusion zone ({}, {}, {}, {}) exceeds the \
                         {width}x{height} grid",
                            rect.0, rect.1, rect.2, rect.3
                        ));
                    }
                }
                exclusion_cells.extend(cells);
            }
            "symmetry" => {
                let axis = rule.get("axis");
                if (axis == "vertical" || axis == "both") && width == 1 {
                    reasons.push("vertical symmetry forced on a 1-wide grid is vacuous".into());
                }
                if (axis == "horizontal" || axis == "both") && height == 1 {
                    reasons.push("horizontal symmetry forced on a 1-high grid is vacuous".into());
                }
            }
            "adjacency_ban" | "adjacency_require" => {
                let key = (
                    rule.get("first").to_string(),
                    rule.get("second").to_string(),
                    rule.get("radius").to_string(),
                    rule.get("direction").to_string(),
                );
                let opposite_kind = if rule.kind == "adjacency_ban" {
                    "adjacency_require"
                } else {
                    "adjacency_ban"
                };
                let opposite = (
                    opposite_kind.to_string(),
                    key.0.clone(),
                    key.1.clone(),
                    key.2.clone(),
                    key.3.clone(),
                );
                if adjacency_pairs.contains(&opposite) {
                    reasons.push(format!(
                        "adjacency on ('{}', '{}', '{}', '{}') is both banned \
                         and required",
                        key.0, key.1, key.2, key.3
                    ));
                }
                adjacency_pairs.insert((rule.kind.clone(), key.0, key.1, key.2, key.3));
            }
            "tiling" => {
                let (px, py) = (int_param(rule, "period_x"), int_param(rule, "period_y"));
                if px < 1 || py < 1 {
                    reasons.push(format!("tiling period ({px}, {py}) must be positive"));
                } else if px >= width && py >= height {
                    reasons.push(format!(
                        "tiling period ({px}, {py}) has no shifted partner \
                         cell on a {width}x{height} grid and is vacuous"
                    ));
                }
            }
            "construction" => {
                let (apex_x, apex_y, rows) = (
                    int_param(rule, "apex_x"),
                    int_param(rule, "apex_y"),
                    int_param(rule, "rows"),
                );
                let fits = rows > 0
                    && apex_y >= 0
                    && apex_y.saturating_add(rows - 1) < height
                    && apex_x.saturating_sub(rows - 1) >= 0
                    && apex_x.saturating_add(rows - 1) < width;
                if !fits {
                    reasons.push(format!(
                        "pyramid apex ({}, {}) rows {} exceeds the \
                         {width}x{height} grid",
                        rule.get("apex_x"),
                        rule.get("apex_y"),
                        rule.get("rows")
                    ));
                }
            }
            _ => {}
        }
    }

    // Two exact counts of the same target/value must agree.
    for i in 0..exact_counts.len() {
        for j in (i + 1)..exact_counts.len() {
            let (key_a, n_a) = &exact_counts[i];
            let (key_b, n_b) = &exact_counts[j];
            if key_a == key_b && n_a != n_b {
                reasons.push(format!(
                    "exact counts of {} {} disagree: {n_a} vs {n_b}",
                    key_a.0, key_a.1
                ));
            }
        }
    }

    // Disjoint exact counts must fit in the grid together.
    for i in 0..exact_counts.len() {
        for j in (i + 1)..exact_counts.len() {
            let (key_a, n_a) = &exact_counts[i];
            let (key_b, n_b) = &exact_counts[j];
            if key_a.0 == key_b.0
                && key_a.1 != key_b.1
                && *n_a as i128 + *n_b as i128 > n_cells as i128
            {
                reasons.push(format!(
                    "disjoint exact counts {n_a} + {n_b} exceed {n_cells} cells"
                ));
            }
        }
    }

    // Any exact count must fit outside the exclusion zones, and so
    // must any equal division total.
    let free_cells = n_cells - exclusion_cells.len() as i64;
    for (_, n) in &exact_counts {
        if *n > free_cells {
            reasons.push(format!(
                "exact count {n} cannot fit in {free_cells} cells outside \
                 the exclusion zones"
            ));
        }
    }
    for rule in rules {
        if rule.kind == "equal_division" {
            let total =
                int_param(rule, "each") as i128 * rule.get("values").split(',').count() as i128;
            if total > free_cells as i128 {
                reasons.push(format!(
                    "equal division total {total} cannot fit in {free_cells} \
                     cells outside the exclusion zones"
                ));
            }
        }
    }

    // Position demands inside an exclusion zone.
    for ((x, y), want) in &positions {
        if exclusion_cells.contains(&(*x, *y)) {
            reasons.push(format!(
                "position ({x}, {y}) demands {want} inside an exclusion zone"
            ));
        }
    }
    reasons
}

/// (colour, symbol) pairs a rule mentions, for the witness search's
/// candidate values. Port of Python `_mentioned_pairs`.
fn mentioned_pairs(rule: &Rule, alphabet: &[String], colors: &[String]) -> Vec<(String, String)> {
    let mut pairs = Vec::new();
    let extend = |target: &str, value: &str, pairs: &mut Vec<(String, String)>| {
        if target == "color" {
            for s in alphabet {
                pairs.push((value.to_string(), s.clone()));
            }
        } else {
            for c in colors {
                pairs.push((c.clone(), value.to_string()));
            }
        }
    };
    match rule.kind.as_str() {
        "count" | "percentage" => extend(rule.get("target"), rule.get("value"), &mut pairs),
        "mixed" => {
            for value in [rule.get("value1"), rule.get("value2")] {
                extend(rule.get("target"), value, &mut pairs);
            }
        }
        "equal_division" => {
            for value in rule.get("values").split(',') {
                extend(rule.get("target"), value, &mut pairs);
            }
        }
        "adjacency_ban" | "adjacency_require" => {
            for side in [rule.get("first"), rule.get("second")] {
                let (skind, value) = match side.split_once(':') {
                    Some((k, v)) => (k, v),
                    None => (side, ""),
                };
                extend(skind, value, &mut pairs);
            }
        }
        "position" => pairs.push((
            rule.get("color").to_string(),
            rule.get("symbol").to_string(),
        )),
        _ => {}
    }
    pairs
}

/// Candidate cell values for the witness search: empty, plus every
/// (colour, symbol) pair a rule mentions (sorted), plus one
/// representative pair for unconstrained content.
fn candidate_values(
    rules: &[Rule],
    alphabet: &[String],
    colors: &[String],
) -> Vec<Option<(String, String)>> {
    let mut values: BTreeSet<(String, String)> = BTreeSet::new();
    for rule in rules {
        values.extend(mentioned_pairs(rule, alphabet, colors));
    }
    // Only pairs the alphabets actually allow may witness
    // feasibility. A rule mentioning a value outside the
    // alphabets (count of red with colours=[blue]) used to
    // "prove" feasibility with an undeclared red block no
    // issued task could contain.
    values.retain(|(color, symbol)| colors.contains(color) && alphabet.contains(symbol));
    let mut ordered: Vec<Option<(String, String)>> = vec![None];
    ordered.extend(values.iter().cloned().map(Some));
    if !colors.is_empty() && !alphabet.is_empty() {
        let rep = (colors[0].clone(), alphabet[0].clone());
        if !values.contains(&rep) {
            ordered.push(Some(rep));
        }
    }
    ordered
}

type Assignment = Vec<Option<Option<(String, String)>>>;

/// Filled cells of a partial assignment: ((x, y), (colour, symbol)).
type FilledCells<'a> = Vec<((i64, i64), &'a (String, String))>;

/// `Ok(true)` iff the partial assignment cannot already be
/// ruled out; `Err` on a malformed rule the validation gate
/// should have refused (typed propagation, never a panic).
/// Only monotone checks; percentage/mixed are NOT pruned (their
/// required count depends on the final total), exactly as Python
/// `_partial_ok`. `assignment` is row-major, `None` = unassigned,
/// `Some(None)` = assigned empty.
fn partial_ok(
    assignment: &Assignment,
    rules: &[Rule],
    width: i64,
    height: i64,
) -> Result<bool, String> {
    let n_cells = (width * height) as usize;
    let n_assigned = assignment.iter().filter(|a| a.is_some()).count();
    let n_remaining = (n_cells - n_assigned) as i64;
    let idx = |x: i64, y: i64| (y * width + x) as usize;
    let filled: FilledCells = assignment
        .iter()
        .enumerate()
        .filter_map(|(i, a)| match a {
            Some(Some(val)) => Some((((i as i64) % width, (i as i64) / width), val)),
            _ => None,
        })
        .collect();
    // Typed, not a panic: `partial_ok` is only called from
    // `find_witness` after `validate_rules` ->
    // `validate_rule_params`, which restricts `target` to
    // color/symbol for every kind that reaches here, so this
    // `Err` is unreachable through that gate. If the gate ever
    // changes, the error propagates to the caller instead of
    // panicking; treating an unknown target as either side
    // would corrupt the feasibility search silently, so
    // there is still no default.
    fn pick_val<'a>(val: &'a (String, String), target: &str) -> Result<&'a str, String> {
        if target == "color" {
            Ok(&val.0)
        } else if target == "symbol" {
            Ok(&val.1)
        } else {
            Err(format!("unknown rule target {}", py_repr_str(target)))
        }
    }

    for rule in rules {
        match rule.kind.as_str() {
            "position" => {
                let pos = (int_param(rule, "x"), int_param(rule, "y"));
                if pos.0 >= 0 && pos.0 < width && pos.1 >= 0 && pos.1 < height {
                    if let Some(assigned) = &assignment[idx(pos.0, pos.1)] {
                        match assigned {
                            None => return Ok(false),
                            Some((c, s)) => {
                                if c != rule.get("color") || s != rule.get("symbol") {
                                    return Ok(false);
                                }
                            }
                        }
                    }
                }
            }
            "exclusion" => {
                for pos in rect_cells(
                    (
                        int_param(rule, "x0"),
                        int_param(rule, "y0"),
                        int_param(rule, "x1"),
                        int_param(rule, "y1"),
                    ),
                    width,
                    height,
                ) {
                    if pos.0 >= 0 && pos.0 < width && pos.1 >= 0 && pos.1 < height {
                        if let Some(Some(_)) = &assignment[idx(pos.0, pos.1)] {
                            return Ok(false);
                        }
                    }
                }
            }
            "count" => {
                let mut observed = 0i64;
                for (_, val) in &filled {
                    if pick_val(val, rule.get("target"))? == rule.get("value") {
                        observed += 1;
                    }
                }
                let n = int_param(rule, "n");
                match rule.get("op") {
                    "==" => {
                        if observed > n || observed + n_remaining < n {
                            return Ok(false);
                        }
                    }
                    "<=" => {
                        if observed > n {
                            return Ok(false);
                        }
                    }
                    ">=" if observed + n_remaining < n => {
                        return Ok(false);
                    }
                    _ => {}
                }
            }
            "equal_division" => {
                let target = rule.get("target");
                let values: Vec<&str> = rule.get("values").split(',').collect();
                let each = int_param(rule, "each");
                let mut counts: Vec<(&str, i64)> = values.iter().map(|v| (*v, 0)).collect();
                for (_, val) in &filled {
                    let picked = pick_val(val, target)?;
                    if let Some(entry) = counts.iter_mut().find(|(k, _)| *k == picked) {
                        entry.1 += 1;
                    }
                }
                if counts.iter().any(|(_, c)| *c > each) {
                    return Ok(false);
                }
                // i128: a corrupt huge `each` overflowed i64
                // here (panic in debug, wrap in release) when
                // find_witness was called directly, bypassing
                // static feasibility.
                let total = values.len() as i128 * each as i128;
                let sum: i64 = counts.iter().map(|(_, c)| *c).sum();
                if (sum as i128) + (n_remaining as i128) < total {
                    return Ok(false);
                }
                if (filled.len() as i128) + (n_remaining as i128) < total {
                    return Ok(false);
                }
            }
            "adjacency_ban" => {
                for (pos, val) in &filled {
                    let block =
                        Block::new(pos.0 as usize, pos.1 as usize, val.0.clone(), val.1.clone());
                    if !matches_side(rule.get("first"), &block)? {
                        continue;
                    }
                    let neighbours = cells_in_direction(
                        width,
                        height,
                        pos.0,
                        pos.1,
                        int_param(rule, "radius"),
                        rule.get("direction"),
                    )?;
                    for (cx, cy) in neighbours {
                        if (cx, cy) == *pos {
                            continue;
                        }
                        if let Some(Some(nb)) = &assignment[idx(cx, cy)] {
                            let nb_block =
                                Block::new(cx as usize, cy as usize, nb.0.clone(), nb.1.clone());
                            if matches_side(rule.get("second"), &nb_block)? {
                                return Ok(false);
                            }
                        }
                    }
                }
            }
            "symmetry" => {
                let axis = rule.get("axis");
                if !matches!(axis, "vertical" | "horizontal" | "both") {
                    return Ok(false);
                }
                let axes: Vec<&str> = if axis == "both" {
                    vec!["vertical", "horizontal"]
                } else {
                    vec![axis]
                };
                for (pos, val) in &filled {
                    for ax in &axes {
                        let mirror = if *ax == "vertical" {
                            (width - 1 - pos.0, pos.1)
                        } else {
                            (pos.0, height - 1 - pos.1)
                        };
                        if let Some(assigned) = &assignment[idx(mirror.0, mirror.1)] {
                            match assigned {
                                None => return Ok(false),
                                Some(other) => {
                                    if other != *val {
                                        return Ok(false);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            "tiling" => {
                let (px, py) = (int_param(rule, "period_x"), int_param(rule, "period_y"));
                for (ox, oy) in [(px, 0), (0, py), (px, py)] {
                    for (pos, val) in &filled {
                        let Some(other) = pos.0.checked_add(ox).zip(pos.1.checked_add(oy)) else {
                            continue;
                        };
                        if other.0 >= 0 && other.0 < width && other.1 >= 0 && other.1 < height {
                            if let Some(assigned) = &assignment[idx(other.0, other.1)] {
                                match assigned {
                                    None => return Ok(false),
                                    Some(other_val) => {
                                        if other_val != *val {
                                            return Ok(false);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            "construction" => {
                // Prune only on an assigned-empty pyramid cell.
                // Test the assigned cells against the pyramid
                // equation instead of enumerating the pyramid:
                // a corrupt huge `rows` / far apex cannot make
                // this materialise cells outside the grid.
                let (apex_x, apex_y, rows) = (
                    int_param(rule, "apex_x"),
                    int_param(rule, "apex_y"),
                    int_param(rule, "rows"),
                );
                for (i, assigned) in assignment.iter().enumerate() {
                    if !matches!(assigned, Some(None)) {
                        continue;
                    }
                    let (x, y) = ((i as i64) % width, (i as i64) / width);
                    let dy = y as i128 - apex_y as i128;
                    if dy >= 0 && dy < rows as i128 && (x as i128 - apex_x as i128).abs() <= dy {
                        return Ok(false);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(true)
}

/// Alphabets are sets of usable tokens: empty, duplicated, or
/// corrupt entries are refused cleanly. A corrupt token used to
/// reach `Block::new` inside the witness search and panic; a
/// duplicate inflates the domain and can panic downstream
/// freedom analysis.
fn validate_alphabets(alphabet: &[String], colors: &[String]) -> Result<(), FeasibilityError> {
    if alphabet.is_empty() || colors.is_empty() {
        return Err(FeasibilityError::Infeasible(
            "alphabet and colours must be non-empty".into(),
        ));
    }
    for (name, values) in [("alphabet", alphabet), ("colours", colors)] {
        let mut sorted = values.to_vec();
        sorted.sort();
        sorted.dedup();
        if sorted.len() != values.len() {
            return Err(FeasibilityError::Infeasible(format!(
                "{name} must not contain duplicates"
            )));
        }
        for token in values {
            if !is_valid_token(token) {
                return Err(FeasibilityError::Infeasible(format!(
                    "{name} token {} is not a valid token",
                    py_repr_str(token)
                )));
            }
        }
    }
    Ok(())
}

/// Unknown kinds are `UnknownKind`, other invalid parameters
/// `Infeasible` -- in that order, so the classification the
/// error type promises is the one callers actually get.
fn validate_rules(rules: &[Rule]) -> Result<(), FeasibilityError> {
    for rule in rules {
        if !RULE_KINDS.contains(&rule.kind.as_str()) {
            return Err(FeasibilityError::UnknownKind(format!(
                "no checker registered for rule kind {}",
                py_repr_str(&rule.kind)
            )));
        }
    }
    for rule in rules {
        validate_rule_params(rule).map_err(FeasibilityError::Infeasible)?;
    }
    Ok(())
}

/// Bounded backtracking search for a drawing satisfying every rule.
/// Returns the witness, or `None` if the search space was exhausted
/// without finding one (proven unsatisfiable within the candidate
/// values). Errors [`FeasibilityError::Unproven`] if the node
/// budget runs out first. Deterministic: fixed cell order, fixed
/// value order. Port of Python `find_witness` (default budget
/// 200000 at call sites that mirror Python's default).
pub fn find_witness(
    rules: &[Rule],
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    budget: u64,
) -> Result<Option<Drawing>, FeasibilityError> {
    if rules.is_empty() || width == 0 || height == 0 {
        return Err(FeasibilityError::Infeasible(
            "witness search needs rules, positive bounds and non-empty alphabets".into(),
        ));
    }
    validate_alphabets(alphabet, colors)?;
    if width.checked_mul(height).is_none() || width * height > 16_777_216 {
        return Err(FeasibilityError::Unproven(
            "witness search grid too large to enumerate".into(),
        ));
    }
    validate_rules(rules)?;
    let values = candidate_values(rules, alphabet, colors);
    let cells: Vec<(i64, i64)> = (0..height as i64)
        .flat_map(|y| (0..width as i64).map(move |x| (x, y)))
        .collect();
    let n_cells = cells.len();
    let mut assignment: Assignment = vec![None; n_cells];
    let mut nodes: u64 = 0;

    // Recursive search state threaded explicitly (mirrors the
    // Python closure); a context struct would obscure the port.
    #[allow(clippy::too_many_arguments)]
    fn search(
        i: usize,
        cells: &[(i64, i64)],
        values: &[Option<(String, String)>],
        assignment: &mut Assignment,
        rules: &[Rule],
        width: usize,
        height: usize,
        budget: u64,
        nodes: &mut u64,
    ) -> Result<Option<Drawing>, FeasibilityError> {
        *nodes += 1;
        if *nodes > budget {
            return Err(FeasibilityError::Unproven(format!(
                "witness search exceeded the budget of {budget} nodes"
            )));
        }
        if i == cells.len() {
            let filled: Vec<Block> = assignment
                .iter()
                .enumerate()
                .filter_map(|(idx, a)| match a {
                    Some(Some((c, s))) => {
                        Some(Block::new(idx % width, idx / width, c.clone(), s.clone()))
                    }
                    _ => None,
                })
                .collect();
            let drawing = Drawing::from_cells(width, height, filled);
            // Checked form, not the panicking wrapper: rules
            // were validated at entry, so `Err` here would mean
            // the gate and the checker drifted apart; surface
            // it as `Infeasible`, never panic or silently pass.
            let mut satisfied = true;
            for r in rules {
                if !try_check_rule(r, &drawing)
                    .map_err(FeasibilityError::Infeasible)?
                    .satisfied
                {
                    satisfied = false;
                    break;
                }
            }
            if satisfied {
                return Ok(Some(drawing));
            }
            return Ok(None);
        }
        let (x, y) = cells[i];
        let pos = (y as usize) * width + x as usize;
        for val in values {
            assignment[pos] = Some(val.clone());
            if partial_ok(assignment, rules, width as i64, height as i64)
                .map_err(FeasibilityError::Infeasible)?
            {
                if let Some(found) = search(
                    i + 1,
                    cells,
                    values,
                    assignment,
                    rules,
                    width,
                    height,
                    budget,
                    nodes,
                )? {
                    return Ok(Some(found));
                }
            }
            assignment[pos] = None;
        }
        Ok(None)
    }

    search(
        0,
        &cells,
        &values,
        &mut assignment,
        rules,
        width,
        height,
        budget,
        &mut nodes,
    )
}

/// Check a rule set against the drawing bounds at generation time.
/// Errors [`FeasibilityError::Infeasible`] on a proven contradiction
/// (or a supplied witness that violates the rules),
/// [`FeasibilityError::Unproven`] when the search cannot settle the
/// question, [`FeasibilityError::UnknownKind`] for a kind with no
/// checker. Returns a report with a proven witness otherwise. A
/// rule set that fails here must never be issued as a task.
pub fn validate_rule_set(
    rules: &[Rule],
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    witness: Option<&Drawing>,
    budget: u64,
) -> Result<FeasibilityReport, FeasibilityError> {
    if rules.is_empty() {
        return Err(FeasibilityError::Infeasible(
            "a task needs at least one rule".into(),
        ));
    }
    if width == 0 || height == 0 {
        return Err(FeasibilityError::Infeasible(format!(
            "drawing bounds must be positive, got {width}x{height}"
        )));
    }
    validate_alphabets(alphabet, colors)?;
    if width.checked_mul(height).is_none() || width * height > 16_777_216 {
        return Err(FeasibilityError::Unproven(
            "drawing bounds too large to validate".into(),
        ));
    }
    validate_rules(rules)?;
    // No duplicate rules in an issued set: a duplicate dilutes
    // the position-rule fraction and the audit denominator
    // while adding no constraint. Identity is canonical here
    // (parameters were just validated), so semantic duplicates
    // under a different spelling cannot slip past either --
    // non-canonical spellings were refused above.
    {
        let mut identities: Vec<String> = rules.iter().map(rule_identity).collect();
        identities.sort();
        let n = identities.len();
        identities.dedup();
        if identities.len() != n {
            return Err(FeasibilityError::Infeasible(
                "rule set contains duplicate rules".into(),
            ));
        }
    }
    let reasons = static_feasibility(rules, width as i64, height as i64);
    if !reasons.is_empty() {
        return Err(FeasibilityError::Infeasible(reasons.join("; ")));
    }
    if let Some(witness) = witness {
        if witness.width != width || witness.height != height {
            return Err(FeasibilityError::Infeasible(format!(
                "witness is {}x{}, bounds are {width}x{height}",
                witness.width, witness.height
            )));
        }
        // The witness must be a real drawing of the bounds over
        // the declared alphabets: ragged storage, a block
        // claiming a different cell than it sits in, or an
        // undeclared colour/symbol used to "prove" feasibility
        // no issued task could realise.
        if witness.cells.len() != height || witness.cells.iter().any(|row| row.len() != width) {
            return Err(FeasibilityError::Infeasible(
                "witness cells do not match its declared dimensions".into(),
            ));
        }
        for (y, row) in witness.cells.iter().enumerate() {
            for (x, cell) in row.iter().enumerate() {
                if let Some(block) = cell {
                    if block.x != x || block.y != y {
                        return Err(FeasibilityError::Infeasible(format!(
                            "witness block at ({x}, {y}) claims position ({}, {})",
                            block.x, block.y
                        )));
                    }
                    if !colors.contains(&block.color) || !alphabet.contains(&block.symbol) {
                        return Err(FeasibilityError::Infeasible(format!(
                            "witness block at ({x}, {y}) uses undeclared {}:{}",
                            block.color, block.symbol
                        )));
                    }
                }
            }
        }
        let results = check_rules(rules, witness);
        let bad: Vec<&RuleResult> = results.iter().filter(|r| !r.satisfied).collect();
        if !bad.is_empty() {
            return Err(FeasibilityError::Infeasible(format!(
                "supplied witness violates: {}",
                bad.iter()
                    .map(|r| format!("{}: {}", r.rule_id, r.evidence))
                    .collect::<Vec<_>>()
                    .join("; ")
            )));
        }
        return Ok(FeasibilityReport {
            feasible: true,
            proven: true,
            witness: Some(witness.clone()),
            reasons: vec![],
        });
    }
    match find_witness(rules, width, height, alphabet, colors, budget)? {
        None => Err(FeasibilityError::Infeasible(
            "no drawing satisfies the rule set within the bounds".into(),
        )),
        Some(found) => Ok(FeasibilityReport {
            feasible: true,
            proven: true,
            witness: Some(found),
            reasons: vec![],
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn drawing() -> Drawing {
        // red=* . red=* / . blue=# .
        Drawing::from_cells(
            3,
            2,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
                Block::new(1, 1, "blue", "#"),
            ],
        )
    }

    #[test]
    fn helpers_and_canonical_text() {
        assert_eq!(half_up(2.5), 3);
        assert_eq!(half_up(3.5), 4);
        assert_eq!(percent_to_count(50, 3), 2);
        assert_eq!(percent_to_count(0, 0), 0);
        let rule = Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "2"),
                ("op", "=="),
            ],
        );
        assert_eq!(
            describe_rule(&rule),
            "RULE count target=color value=red n=2 op==="
        );
        assert_eq!(parse_rule_text(&describe_rule(&rule)).unwrap(), rule);
        assert_eq!(
            parse_rule_text("count target=color value=red n=2 op===.").unwrap(),
            rule
        );
        assert!(parse_rule_text("RULE bogus x=1").is_err());
        assert_eq!(rule_identity(&rule), describe_rule(&rule));
        assert_eq!(TEST_A_KINDS.len() + TEST_B_KINDS.len(), 11);
    }

    #[test]
    fn all_eleven_kinds() {
        let d = drawing();
        let cases: Vec<(Rule, bool)> = vec![
            (
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "2"),
                        ("op", "=="),
                    ],
                ),
                true,
            ),
            (
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "3"),
                        ("op", ">="),
                    ],
                ),
                false,
            ),
            (
                Rule::from_pairs(
                    "percentage",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("p", "67"),
                        ("op", "=="),
                    ],
                ),
                true,
            ),
            (
                Rule::from_pairs(
                    "mixed",
                    &[
                        ("target", "color"),
                        ("value1", "red"),
                        ("n1", "2"),
                        ("value2", "blue"),
                        ("p2", "100"),
                    ],
                ),
                true,
            ),
            (
                Rule::from_pairs(
                    "equal_division",
                    &[("target", "color"), ("values", "red,blue"), ("each", "1")],
                ),
                false,
            ),
            (
                Rule::from_pairs(
                    "adjacency_ban",
                    &[
                        ("first", "color:red"),
                        ("second", "color:blue"),
                        ("direction", "any"),
                        ("radius", "1"),
                    ],
                ),
                true,
            ),
            (
                Rule::from_pairs(
                    "adjacency_require",
                    &[
                        ("first", "color:blue"),
                        ("second", "color:red"),
                        ("direction", "any"),
                        ("radius", "2"),
                    ],
                ),
                false,
            ), // diagonal reds do not count
            (
                Rule::from_pairs(
                    "position",
                    &[("x", "1"), ("y", "1"), ("color", "blue"), ("symbol", "#")],
                ),
                true,
            ),
            (
                Rule::from_pairs(
                    "position",
                    &[("x", "9"), ("y", "1"), ("color", "blue"), ("symbol", "#")],
                ),
                false,
            ),
            (Rule::from_pairs("symmetry", &[("axis", "vertical")]), true),
            (
                Rule::from_pairs("tiling", &[("period_x", "2"), ("period_y", "1")]),
                true,
            ),
            (
                Rule::from_pairs(
                    "exclusion",
                    &[("x0", "0"), ("y0", "1"), ("x1", "0"), ("y1", "1")],
                ),
                true,
            ),
            (
                Rule::from_pairs(
                    "construction",
                    &[
                        ("shape", "pyramid"),
                        ("apex_x", "1"),
                        ("apex_y", "0"),
                        ("rows", "2"),
                    ],
                ),
                false,
            ),
        ];
        for (rule, want) in &cases {
            let r = check_rule(rule, &d);
            assert_eq!(r.satisfied, *want, "{}: {}", r.rule_id, r.evidence);
            assert_eq!(r.rule_id, describe_rule(rule));
        }
        let count = check_rule(&cases[0].0, &d);
        assert_eq!(count.observed(), Some(2));
        assert_eq!(count.required(), Some(2));
        assert_eq!(
            count.evidence,
            "count of color red is 2, required exactly 2"
        );
        // Percentage over empty drawing: satisfied only when p == 0.
        let empty = Drawing::empty(2, 2);
        let p0 = Rule::from_pairs(
            "percentage",
            &[
                ("target", "color"),
                ("value", "red"),
                ("p", "0"),
                ("op", "=="),
            ],
        );
        assert!(check_rule(&p0, &empty).satisfied);
        // Contentful: empty drawing vacuously satisfies a ban but
        // has no witness; exclusion is always contentful.
        let ban = &cases[5].0;
        assert!(check_rule(ban, &empty).satisfied);
        assert!(!rule_is_contentful(ban, &empty));
        assert!(rule_is_contentful(&cases[11].0, &empty));
    }

    #[test]
    fn feasibility_and_witness() {
        let alphabet = vec!["*".to_string(), "#".to_string()];
        let colors = vec!["red".to_string(), "blue".to_string()];
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "2"),
                ("op", "=="),
            ],
        )];
        let report = validate_rule_set(&rules, 2, 2, &alphabet, &colors, None, 200000).unwrap();
        assert!(report.feasible && report.proven);
        let witness = report.witness.unwrap();
        assert!(check_rules(&rules, &witness).iter().all(|r| r.satisfied));
        // Static infeasibility: count exceeds cells.
        let bad = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "99"),
                ("op", "=="),
            ],
        )];
        match validate_rule_set(&bad, 2, 2, &alphabet, &colors, None, 200000) {
            Err(FeasibilityError::Infeasible(msg)) => {
                assert!(msg.contains("exceeds 4 cells"), "{msg}")
            }
            other => panic!("expected infeasible, got {other:?}"),
        }
        // Witness that violates.
        let empty = Drawing::empty(2, 2);
        assert!(matches!(
            validate_rule_set(&rules, 2, 2, &alphabet, &colors, Some(&empty), 200000),
            Err(FeasibilityError::Infeasible(_))
        ));
        // Budget exhaustion is Unproven, never a guess.
        assert!(matches!(
            find_witness(&rules, 3, 3, &alphabet, &colors, 1),
            Err(FeasibilityError::Unproven(_))
        ));
    }

    #[test]
    fn adversarial_degenerate_and_overflow() {
        // Overflow: huge p / each must not wrap to a passable count.
        assert!(percent_to_count(i64::MAX / 2, 100) > 1_000_000);
        let eq = Rule::from_pairs(
            "equal_division",
            &[
                ("target", "color"),
                ("values", "red,blue"),
                ("each", "9223372036854775807"),
            ],
        );
        assert!(!check_rule(&eq, &Drawing::empty(2, 2)).satisfied);
        // Tiling period overflow: partner outside, no panic.
        let tiling = Rule::from_pairs(
            "tiling",
            &[("period_x", "9223372036854775807"), ("period_y", "0")],
        );
        let d = Drawing::from_cells(2, 1, [Block::new(1, 0, "red", "*")]);
        assert!(check_rule(&tiling, &d).satisfied);
        // Huge exclusion rectangle: clamped, exact verdict.
        let excl = Rule::from_pairs(
            "exclusion",
            &[
                ("x0", "0"),
                ("y0", "0"),
                ("x1", "100000000"),
                ("y1", "100000000"),
            ],
        );
        assert!(!check_rule(&excl, &d).satisfied);
        assert!(check_rule(&excl, &Drawing::empty(2, 2)).satisfied);
        // Construction rows=0 degenerate: not vacuously satisfied.
        let cons = Rule::from_pairs(
            "construction",
            &[
                ("shape", "pyramid"),
                ("apex_x", "0"),
                ("apex_y", "0"),
                ("rows", "0"),
            ],
        );
        assert!(!check_rule(&cons, &Drawing::empty(2, 2)).satisfied);
        // Witness for out-of-grid pin: false, not panic.
        let pin = Rule::from_pairs(
            "position",
            &[("x", "-1"), ("y", "0"), ("color", "red"), ("symbol", "*")],
        );
        assert!(!rule_has_witness(&pin, &Drawing::empty(2, 2)));
        // Bad integer is Err from try_check_rule, not panic.
        let bad = Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "x"),
                ("op", "=="),
            ],
        );
        assert!(try_check_rule(&bad, &d).is_err());
        assert!(validate_rule_params(&bad).is_err());
        // Empty witness search / duplicate alphabets rejected.
        assert!(find_witness(&[], 0, 0, &[], &[], 100).is_err());
        let alphabet = vec!["*".to_string(), "*".to_string()];
        let colors = vec!["red".to_string()];
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "1"),
                ("op", "=="),
            ],
        )];
        assert!(validate_rule_set(&rules, 2, 2, &alphabet, &colors, None, 1000).is_err());
    }

    #[test]
    fn adversarial_invalid_rules_fail_closed() {
        // Audit 2026-12-20: invalid rules passed vacuously on an
        // empty drawing (target/op/sides never consulted) or
        // panicked on missing parameters. All are Err now, on
        // empty and filled drawings alike.
        let empty = Drawing::empty(2, 2);
        let lit = |kind: &str, pairs: &[(&str, &str)]| Rule {
            kind: kind.into(),
            params: pairs
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect(),
        };
        let invalid = [
            Rule::from_pairs(
                "count",
                &[
                    ("target", "bogus"),
                    ("value", "red"),
                    ("n", "0"),
                    ("op", "=="),
                ],
            ),
            Rule::from_pairs(
                "percentage",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("p", "0"),
                    ("op", "!="),
                ],
            ),
            Rule::from_pairs(
                "adjacency_ban",
                &[
                    ("first", "bogus"),
                    ("second", "color:red"),
                    ("direction", "any"),
                    ("radius", "1"),
                ],
            ),
            Rule::from_pairs(
                "adjacency_ban",
                &[
                    ("first", "color:red"),
                    ("second", "color:blue"),
                    ("direction", "up"),
                    ("radius", "3"),
                ],
            ),
            Rule::from_pairs(
                "equal_division",
                &[("target", "color"), ("values", ",red"), ("each", "0")],
            ),
            Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "001"),
                    ("op", "=="),
                ],
            ),
            lit("count", &[("n", "0"), ("op", "=="), ("target", "color")]),
            lit("symmetry", &[("axis", "vertical"), ("zzz", "1")]),
            lit("symmetry", &[("axis", "vertical"), ("axis", "horizontal")]),
            lit(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "0"),
                    ("op", "=="),
                ],
            ),
        ];
        for rule in &invalid {
            assert!(validate_rule_params(rule).is_err(), "{rule:?}");
            assert!(try_check_rule(rule, &empty).is_err(), "{rule:?}");
            assert!(!rule_has_witness(rule, &empty), "{rule:?}");
            assert!(!rule_is_contentful(rule, &empty), "{rule:?}");
        }
        assert_eq!(contentful_rules_satisfied(&invalid, &empty), 0);
        // Degenerate-but-defined checker semantics are frozen
        // (independent spec agrees); issuance rejects them below.
        let inverted = Rule::from_pairs(
            "exclusion",
            &[("x0", "1"), ("y0", "1"), ("x1", "0"), ("y1", "0")],
        );
        assert!(check_rule(&inverted, &empty).satisfied);
        // Describe/identity never panic and never collide.
        let clean = Rule::from_pairs("symmetry", &[("axis", "vertical")]);
        assert_ne!(
            describe_rule(&lit("symmetry", &[("axis", "vertical"), ("zzz", "1")])),
            describe_rule(&clean)
        );
        assert_ne!(
            describe_rule(&lit(
                "symmetry",
                &[("axis", "vertical"), ("axis", "horizontal")]
            )),
            describe_rule(&clean)
        );
        assert_eq!(describe_rule(&lit("bogus", &[])), "RULE bogus");
        // Parse rejects semantically invalid rules; a canonical
        // symbol "." round-trips, sentence punctuation still works.
        assert!(parse_rule_text("RULE count target=color value=red n=x op===").is_err());
        assert!(parse_rule_text("RULE count target=bogus value=red n=1 op===").is_err());
        let dot = Rule::from_pairs(
            "position",
            &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", ".")],
        );
        assert_eq!(parse_rule_text(&describe_rule(&dot)).unwrap(), dot);
        assert_eq!(
            parse_rule_text("count target=color value=red n=2 op===.")
                .unwrap()
                .get("op"),
            "=="
        );
        // Ragged / huge-dimension drawings: clean verdict or Err.
        let ragged = Drawing {
            width: 2,
            height: 2,
            cells: vec![vec![Some(Block::new(0, 0, "red", "*"))]],
        };
        let pin = Rule::from_pairs(
            "position",
            &[("x", "1"), ("y", "1"), ("color", "red"), ("symbol", "*")],
        );
        assert!(!try_check_rule(&pin, &ragged).unwrap().satisfied);
        let huge = Drawing {
            width: usize::MAX,
            height: 1,
            cells: vec![vec![Some(Block::new(0, 0, "red", "*"))]],
        };
        assert!(try_check_rule(&pin, &huge).is_err());
        assert!(cells_in_direction(-5, 10, 0, 0, 1, "any").is_err());
    }

    #[test]
    fn adversarial_issuance_gate() {
        // Duplicate / degenerate rule sets and undeclared or
        // inconsistent witnesses used to prove feasibility.
        let alphabet = vec!["*".to_string(), "#".to_string()];
        let colors = vec!["red".to_string(), "blue".to_string()];
        let count_red = Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "1"),
                ("op", "=="),
            ],
        );
        assert!(validate_rule_set(
            &[count_red.clone(), count_red.clone()],
            2,
            2,
            &alphabet,
            &colors,
            None,
            200000
        )
        .is_err());
        for degenerate in [
            Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "-1"),
                    ("op", ">="),
                ],
            ),
            Rule::from_pairs(
                "percentage",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("p", "101"),
                    ("op", "<="),
                ],
            ),
            Rule::from_pairs(
                "mixed",
                &[
                    ("target", "color"),
                    ("value1", "red"),
                    ("n1", "1"),
                    ("value2", "red"),
                    ("p2", "0"),
                ],
            ),
            Rule::from_pairs(
                "equal_division",
                &[("target", "color"), ("values", "red,red"), ("each", "1")],
            ),
            Rule::from_pairs(
                "exclusion",
                &[("x0", "1"), ("y0", "1"), ("x1", "0"), ("y1", "0")],
            ),
        ] {
            assert!(
                validate_rule_set(&[degenerate], 2, 2, &alphabet, &colors, None, 200000).is_err()
            );
        }
        // Witness outside the alphabets, searched or supplied.
        let blue_only = vec!["blue".to_string()];
        assert!(matches!(
            find_witness(
                std::slice::from_ref(&count_red),
                2,
                2,
                &alphabet,
                &blue_only,
                200000
            ),
            Ok(None)
        ));
        let one_red = Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]);
        assert!(validate_rule_set(
            std::slice::from_ref(&count_red),
            2,
            2,
            &alphabet,
            &blue_only,
            Some(&one_red),
            200000
        )
        .is_err());
        // Ragged witness / block claiming another cell.
        let ragged = Drawing {
            width: 2,
            height: 1,
            cells: vec![vec![Some(Block::new(0, 0, "red", "*"))]],
        };
        assert!(validate_rule_set(
            std::slice::from_ref(&count_red),
            2,
            1,
            &alphabet,
            &colors,
            Some(&ragged),
            200000
        )
        .is_err());
        let wrong_pos = Drawing {
            width: 1,
            height: 1,
            cells: vec![vec![Some(Block::new(5, 5, "red", "*"))]],
        };
        assert!(validate_rule_set(
            &[count_red],
            1,
            1,
            &alphabet,
            &colors,
            Some(&wrong_pos),
            200000
        )
        .is_err());
        // Corrupt alphabet token and unknown kind: clean errors,
        // correctly classified, never a panic in the search.
        assert!(validate_rule_set(
            &[Rule::from_pairs("symmetry", &[("axis", "vertical")])],
            2,
            2,
            &["a b".to_string()],
            &colors,
            None,
            200000
        )
        .is_err());
        assert!(matches!(
            validate_rule_set(
                &[Rule {
                    kind: "bogus".into(),
                    params: vec![]
                }],
                2,
                2,
                &alphabet,
                &colors,
                None,
                100
            ),
            Err(FeasibilityError::UnknownKind(_))
        ));
        // Huge equal-division each: infeasible, no overflow panic
        // when find_witness is called directly.
        let huge_each = Rule::from_pairs(
            "equal_division",
            &[
                ("target", "color"),
                ("values", "red,blue"),
                ("each", "9223372036854775807"),
            ],
        );
        assert!(matches!(
            find_witness(&[huge_each], 2, 2, &alphabet, &colors, 200000),
            Ok(None)
        ));
    }

    #[test]
    #[should_panic(expected = "not a finite i64 count")]
    fn half_up_nan_panics() {
        let _ = half_up(f64::NAN);
    }

    #[test]
    #[should_panic(expected = "above the")]
    fn pyramid_huge_rows_panics_cleanly() {
        let _ = pyramid_cells(0, 0, i64::MAX);
    }

    #[test]
    fn op_word_unknown_op_is_typed_err() {
        assert_eq!(op_word("=="), Ok("exactly"));
        assert_eq!(op_word(">="), Ok("at least"));
        assert_eq!(op_word("<="), Ok("at most"));
        assert!(op_word("!=").unwrap_err().contains("unknown comparison op"));
    }

    #[test]
    fn try_pyramid_cells_checked_twin() {
        assert_eq!(try_pyramid_cells(2, 0, 2), Ok(pyramid_cells(2, 0, 2)));
        assert_eq!(try_pyramid_cells(0, 0, 0), Ok(Vec::new()));
        assert!(try_pyramid_cells(0, 0, i64::MAX)
            .unwrap_err()
            .contains("above the"));
        assert!(try_pyramid_cells(i64::MAX, 0, 2)
            .unwrap_err()
            .contains("overflows i64"));
    }
}
