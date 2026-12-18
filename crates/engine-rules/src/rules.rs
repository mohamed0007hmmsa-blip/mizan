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

use engine_core::blocks::{Block, Drawing};
use engine_core::program::{rule_param_order, Rule, RULE_KINDS};
use engine_core::{py_repr_str, py_repr_str_list};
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
pub fn half_up(x: f64) -> i64 {
    (x + 0.5).floor() as i64
}

/// Required count for `p` percent of `total`, half-up, in exact
/// integer arithmetic: `(2*p*total + 100) // 200`. The float form
/// disagrees at some (p, total) pairs, so it is never used.
pub fn percent_to_count(p: i64, total: i64) -> i64 {
    if total <= 0 {
        return 0;
    }
    (2 * p * total + 100) / 200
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
                let inner: Vec<String> = counts
                    .iter()
                    .map(|(k, v)| format!("{}: {v}", engine_core::json_str(k)))
                    .collect();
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
        let detail: Vec<String> = self
            .detail
            .iter()
            .map(|(k, v)| format!("{}: {}", engine_core::json_str(k), v.to_json()))
            .collect();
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
/// order). Identical spelling to `engine/textgen.describe_rule`.
pub fn describe_rule(rule: &Rule) -> String {
    let order = rule_param_order(&rule.kind);
    let params: Vec<String> = order
        .iter()
        .map(|k| format!("{k}={}", rule.get(k)))
        .collect();
    format!("RULE {} {}", rule.kind, params.join(" "))
        .trim_end()
        .to_string()
}

/// Parse one canonical rule line back into a Rule. Accepts the line
/// with or without the leading `RULE ` word. One trailing `.` or
/// `;` (sentence punctuation) is not part of the rule.
/// `describe_rule(parse_rule_text(t)) == t` for every canonical
/// line (round-trip); a non-canonical spelling is an error, as in
/// `engine/textgen.parse_rule_line`.
pub fn parse_rule_text(text: &str) -> Result<Rule, FeasibilityError> {
    let mut text = text.trim().to_string();
    if text.is_empty() {
        return Err(FeasibilityError::Infeasible("empty rule text".into()));
    }
    if text.ends_with('.') || text.ends_with(';') {
        text = text[..text.len() - 1].trim_end().to_string();
    }
    // First word (after optional "RULE ") must be a known kind.
    let first = text
        .strip_prefix("RULE ")
        .unwrap_or(&text)
        .split_whitespace()
        .next()
        .unwrap_or("");
    if !RULE_KINDS.contains(&first) {
        return Err(FeasibilityError::UnknownKind(format!(
            "no checker registered for rule kind {}",
            py_repr_str(first)
        )));
    }
    if !text.starts_with("RULE ") {
        text = format!("RULE {text}");
    }
    parse_rule_line(&text)
}

/// `engine/textgen.parse_rule_line`: strict canonical `RULE ...`
/// line; re-serialising must reproduce the line exactly.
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
    // later duplicates overwrite earlier ones in the dict.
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
        engine_core::program::try_rule_params(kind, &pairs)
            .map_err(FeasibilityError::Infeasible)?,
    )
    .map_err(FeasibilityError::Infeasible)?;
    if describe_rule(&rule) != line {
        return Err(FeasibilityError::Infeasible(format!(
            "RULE line is not canonical: {}",
            py_repr_str(line)
        )));
    }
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

fn op_word(op: &str) -> &'static str {
    match op {
        "==" => "exactly",
        ">=" => "at least",
        "<=" => "at most",
        other => panic!("unknown comparison op {}", py_repr_str(other)),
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
/// Python `_cells_in_direction` exactly.
pub fn cells_in_direction(
    width: i64,
    height: i64,
    x: i64,
    y: i64,
    radius: i64,
    direction: &str,
) -> Result<Vec<(i64, i64)>, String> {
    let mut out: Vec<(i64, i64)> = Vec::new();
    if radius == 1 {
        if direction == "any" || direction == "left" {
            out.push((x - 1, y));
        }
        if direction == "any" || direction == "right" {
            out.push((x + 1, y));
        }
        if direction == "any" {
            out.push((x, y - 1));
            out.push((x, y + 1));
        }
    } else if radius == 2 {
        if direction == "any" || direction == "left" {
            out.extend([1, 2].iter().map(|s| (x - s, y)));
        }
        if direction == "any" || direction == "right" {
            out.extend([1, 2].iter().map(|s| (x + s, y)));
        }
    } else {
        return Err(format!("adjacency radius must be 1 or 2, got {radius}"));
    }
    if !matches!(direction, "any" | "left" | "right") {
        return Err(format!(
            "unknown adjacency direction {}",
            py_repr_str(direction)
        ));
    }
    Ok(out
        .into_iter()
        .filter(|(cx, cy)| *cx >= 0 && *cx < width && *cy >= 0 && *cy < height)
        .collect())
}

/// Pyramid cells below apex `(apex_x, apex_y)` for `rows` rows
/// (widths 1, 3, 5, ...), Python `_pyramid_cells` order.
pub fn pyramid_cells(apex_x: i64, apex_y: i64, rows: i64) -> Vec<(i64, i64)> {
    let mut cells = Vec::new();
    for i in 0..rows {
        let y = apex_y + i;
        for x in (apex_x - i)..=(apex_x + i) {
            cells.push((x, y));
        }
    }
    cells
}

fn int_param(rule: &Rule, key: &str) -> i64 {
    let raw = rule.get(key);
    raw.parse::<i64>().unwrap_or_else(|_| {
        panic!(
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

fn check_count(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let (target, value) = (rule.get("target"), rule.get("value"));
    let n = int_param(rule, "n");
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
            op_word(op)
        ),
    ))
}

fn check_percentage(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let (target, value) = (rule.get("target"), rule.get("value"));
    let p = int_param(rule, "p");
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
            op_word(op)
        ),
    ))
}

fn check_mixed(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
    let target = rule.get("target");
    let (value1, n1) = (rule.get("value1"), int_param(rule, "n1"));
    let (value2, p2) = (rule.get("value2"), int_param(rule, "p2"));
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
    let each = int_param(rule, "each");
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
    let total = values.len() as i64 * each;
    let ok = drawing.n_filled() as i64 == total && counts.iter().all(|(_, c)| *c == each);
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
    let radius = int_param(rule, "radius");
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
            if let Some(other) = drawing.at(cx as usize, cy as usize) {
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
    let (x, y) = (int_param(rule, "x"), int_param(rule, "y"));
    let (color, symbol) = (rule.get("color"), rule.get("symbol"));
    if x < 0 || x >= drawing.width as i64 || y < 0 || y >= drawing.height as i64 {
        return Ok(result(
            rule,
            false,
            detail(vec![("out_of_bounds", DetailValue::Bool(true))]),
            format!("position ({x}, {y}) is outside the grid"),
        ));
    }
    let block = drawing.at(x as usize, y as usize);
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
    let (px, py) = (int_param(rule, "period_x"), int_param(rule, "period_y"));
    let mut mismatches: Vec<((i64, i64), (i64, i64))> = Vec::new();
    for b in drawing.filled_cells() {
        for (ox, oy) in [(px, 0), (0, py), (px, py)] {
            let (nx, ny) = (b.x as i64 + ox, b.y as i64 + oy);
            if nx >= 0 && nx < drawing.width as i64 && ny >= 0 && ny < drawing.height as i64 {
                if let Some(other) = drawing.at(nx as usize, ny as usize) {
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
    let (x0, y0) = (int_param(rule, "x0"), int_param(rule, "y0"));
    let (x1, y1) = (int_param(rule, "x1"), int_param(rule, "y1"));
    let mut filled = Vec::new();
    for y in y0..=y1 {
        for x in x0..=x1 {
            if x >= 0
                && x < drawing.width as i64
                && y >= 0
                && y < drawing.height as i64
                && drawing.at(x as usize, y as usize).is_some()
            {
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
    let (apex_x, apex_y) = (int_param(rule, "apex_x"), int_param(rule, "apex_y"));
    let rows = int_param(rule, "rows");
    if shape != "pyramid" {
        return Err(format!("unknown construction shape {}", py_repr_str(shape)));
    }
    let cells = pyramid_cells(apex_x, apex_y, rows);
    let empty_cells: Vec<(i64, i64)> = cells
        .into_iter()
        .filter(|(x, y)| {
            *x < 0
                || *x >= drawing.width as i64
                || *y < 0
                || *y >= drawing.height as i64
                || drawing.at(*x as usize, *y as usize).is_none()
        })
        .collect();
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
/// here that is `Err` with the same message.
pub fn try_check_rule(rule: &Rule, drawing: &Drawing) -> Result<RuleResult, String> {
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
    let filled = drawing.filled_cells();
    let any_pick = |target: &str, values: &[&str]| -> bool {
        filled.iter().any(|b| {
            pick(b, target)
                .map(|v| values.contains(&v))
                .unwrap_or_else(|e| panic!("{e}"))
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
            .any(|b| matches_side(rule.get("first"), b).unwrap_or_else(|e| panic!("{e}"))),
        "position" => {
            // Python drawing.at(x, y) raises outside the grid.
            drawing
                .at(int_param(rule, "x") as usize, int_param(rule, "y") as usize)
                .is_some()
        }
        "symmetry" | "tiling" | "construction" => drawing.n_filled() > 0,
        "exclusion" => true,
        other => panic!("no witness rule for rule kind {}", py_repr_str(other)),
    }
}

/// True iff `rule` is satisfied by `drawing` AND the satisfaction
/// is non-vacuous.
pub fn rule_is_contentful(rule: &Rule, drawing: &Drawing) -> bool {
    check_rule(rule, drawing).satisfied && rule_has_witness(rule, drawing)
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

fn rect_cells(rect: (i64, i64, i64, i64)) -> Vec<(i64, i64)> {
    let (x0, y0, x1, y1) = rect;
    let mut out = Vec::new();
    for y in y0..=y1 {
        for x in x0..=x1 {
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
                if rule.get("op") == "==" && int_param(rule, "p") > 100 {
                    reasons.push(format!("percent {} exceeds 100", rule.get("p")));
                }
            }
            "mixed" => {
                if int_param(rule, "n1") > n_cells {
                    reasons.push(format!(
                        "mixed count {} exceeds {n_cells} cells",
                        rule.get("n1")
                    ));
                }
                if int_param(rule, "p2") > 100 {
                    reasons.push(format!("mixed percent {} exceeds 100", rule.get("p2")));
                }
            }
            "equal_division" => {
                let total = int_param(rule, "each") * rule.get("values").split(',').count() as i64;
                if total > n_cells {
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
                let cells = rect_cells(rect);
                if cells.iter().any(|(x, y)| !in_bounds(*x, *y)) {
                    reasons.push(format!(
                        "exclusion zone ({}, {}, {}, {}) exceeds the \
                         {width}x{height} grid",
                        rect.0, rect.1, rect.2, rect.3
                    ));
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
                let cells = pyramid_cells(
                    int_param(rule, "apex_x"),
                    int_param(rule, "apex_y"),
                    int_param(rule, "rows"),
                );
                if cells.iter().any(|(x, y)| !in_bounds(*x, *y)) {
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

    // Disjoint exact counts must fit in the grid together.
    for i in 0..exact_counts.len() {
        for j in (i + 1)..exact_counts.len() {
            let (key_a, n_a) = &exact_counts[i];
            let (key_b, n_b) = &exact_counts[j];
            if key_a.0 == key_b.0 && key_a.1 != key_b.1 && n_a + n_b > n_cells {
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
            let total = int_param(rule, "each") * rule.get("values").split(',').count() as i64;
            if total > free_cells {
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

/// True iff the partial assignment cannot already be ruled out.
/// Only monotone checks; percentage/mixed are NOT pruned (their
/// required count depends on the final total), exactly as Python
/// `_partial_ok`. `assignment` is row-major, `None` = unassigned,
/// `Some(None)` = assigned empty.
fn partial_ok(assignment: &Assignment, rules: &[Rule], width: i64, height: i64) -> bool {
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
    fn pick_val<'a>(val: &'a (String, String), target: &str) -> &'a str {
        if target == "color" {
            &val.0
        } else if target == "symbol" {
            &val.1
        } else {
            panic!("unknown rule target {}", py_repr_str(target))
        }
    }

    for rule in rules {
        match rule.kind.as_str() {
            "position" => {
                let pos = (int_param(rule, "x"), int_param(rule, "y"));
                if pos.0 >= 0 && pos.0 < width && pos.1 >= 0 && pos.1 < height {
                    if let Some(assigned) = &assignment[idx(pos.0, pos.1)] {
                        match assigned {
                            None => return false,
                            Some((c, s)) => {
                                if c != rule.get("color") || s != rule.get("symbol") {
                                    return false;
                                }
                            }
                        }
                    }
                }
            }
            "exclusion" => {
                for pos in rect_cells((
                    int_param(rule, "x0"),
                    int_param(rule, "y0"),
                    int_param(rule, "x1"),
                    int_param(rule, "y1"),
                )) {
                    if pos.0 >= 0 && pos.0 < width && pos.1 >= 0 && pos.1 < height {
                        if let Some(Some(_)) = &assignment[idx(pos.0, pos.1)] {
                            return false;
                        }
                    }
                }
            }
            "count" => {
                let observed = filled
                    .iter()
                    .filter(|(_, val)| pick_val(val, rule.get("target")) == rule.get("value"))
                    .count() as i64;
                let n = int_param(rule, "n");
                match rule.get("op") {
                    "==" => {
                        if observed > n || observed + n_remaining < n {
                            return false;
                        }
                    }
                    "<=" => {
                        if observed > n {
                            return false;
                        }
                    }
                    ">=" if observed + n_remaining < n => {
                        return false;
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
                    let picked = pick_val(val, target);
                    if let Some(entry) = counts.iter_mut().find(|(k, _)| *k == picked) {
                        entry.1 += 1;
                    }
                }
                if counts.iter().any(|(_, c)| *c > each) {
                    return false;
                }
                let total = values.len() as i64 * each;
                let sum: i64 = counts.iter().map(|(_, c)| *c).sum();
                if sum + n_remaining < total {
                    return false;
                }
                if filled.len() as i64 + n_remaining < total {
                    return false;
                }
            }
            "adjacency_ban" => {
                for (pos, val) in &filled {
                    let block =
                        Block::new(pos.0 as usize, pos.1 as usize, val.0.clone(), val.1.clone());
                    if !matches_side(rule.get("first"), &block).unwrap_or_else(|e| panic!("{e}")) {
                        continue;
                    }
                    let neighbours = cells_in_direction(
                        width,
                        height,
                        pos.0,
                        pos.1,
                        int_param(rule, "radius"),
                        rule.get("direction"),
                    )
                    .unwrap_or_else(|e| panic!("{e}"));
                    for (cx, cy) in neighbours {
                        if (cx, cy) == *pos {
                            continue;
                        }
                        if let Some(Some(nb)) = &assignment[idx(cx, cy)] {
                            let nb_block =
                                Block::new(cx as usize, cy as usize, nb.0.clone(), nb.1.clone());
                            if matches_side(rule.get("second"), &nb_block)
                                .unwrap_or_else(|e| panic!("{e}"))
                            {
                                return false;
                            }
                        }
                    }
                }
            }
            "symmetry" => {
                let axis = rule.get("axis");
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
                                None => return false,
                                Some(other) => {
                                    if other != *val {
                                        return false;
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
                        let other = (pos.0 + ox, pos.1 + oy);
                        if other.0 >= 0 && other.0 < width && other.1 >= 0 && other.1 < height {
                            if let Some(assigned) = &assignment[idx(other.0, other.1)] {
                                match assigned {
                                    None => return false,
                                    Some(other_val) => {
                                        if other_val != *val {
                                            return false;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            "construction" => {
                for pos in pyramid_cells(
                    int_param(rule, "apex_x"),
                    int_param(rule, "apex_y"),
                    int_param(rule, "rows"),
                ) {
                    if pos.0 >= 0 && pos.0 < width && pos.1 >= 0 && pos.1 < height {
                        if let Some(None) = &assignment[idx(pos.0, pos.1)] {
                            return false;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    true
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
            if rules.iter().all(|r| check_rule(r, &drawing).satisfied) {
                return Ok(Some(drawing));
            }
            return Ok(None);
        }
        let (x, y) = cells[i];
        let pos = (y as usize) * width + x as usize;
        for val in values {
            assignment[pos] = Some(val.clone());
            if partial_ok(assignment, rules, width as i64, height as i64) {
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
    if alphabet.is_empty() || colors.is_empty() {
        return Err(FeasibilityError::Infeasible(
            "alphabet and colours must be non-empty".into(),
        ));
    }
    for rule in rules {
        if !RULE_KINDS.contains(&rule.kind.as_str()) {
            return Err(FeasibilityError::UnknownKind(format!(
                "no checker registered for rule kind {}",
                py_repr_str(&rule.kind)
            )));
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
}
