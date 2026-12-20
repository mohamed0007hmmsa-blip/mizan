//! Independent uniqueness/semantics audit + adversarial fuzz.
//!
//! This module deliberately does NOT reuse the engine's rule
//! checker, neighbour geometry, pyramid geometry, percentage
//! rounding, symmetry test, reduced domain, symmetry classes or
//! pruning. [`spec_satisfies`] is a second implementation written
//! from the documented semantics in `engine-rules` (one semantics
//! per kind), and [`brute_count`] enumerates the FULL domain
//! (`EMPTY + colours x symbols` per cell, no collapse of
//! unmentioned values). Agreement between this module and
//! `check_rule` / `count_solutions` / `prove_unique` /
//! `check_uniqueness` is therefore evidence about the engine, not
//! the engine grading itself. Disagreement is reported as a
//! mismatch with a reproducible case, never silently normalised.
//!
//! Proof levels are labelled honestly ([`ProofLevel`]): exhaustive
//! enumeration and a propagation certificate can confirm a task
//! under the existing headline policy; independent small-case
//! exhaustion, property/fuzz runs and distribution metrics are
//! audit evidence only and NEVER upgrade a task to confirmed.
//! A fuzz run that finds no counterexample is empirical evidence
//! bounded by its seed/case budget, not a proof.

use crate::propagate::prove_unique;
use crate::uniqueness::{check_uniqueness, count_solutions};
use engine_core::blocks::{Block, Drawing};
use engine_core::program::Rule;
use engine_rules::rules::try_check_rule;
use std::collections::BTreeMap;
use std::panic::{catch_unwind, AssertUnwindSafe};

/// How strong a piece of evidence is. The label travels with every
/// report this module (and the adversarial suite above it) emits,
/// so a fuzz pass can never be read as a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofLevel {
    /// Abstract theorem proven in Lean (about the model, not by
    /// itself about this binary).
    LeanAbstractTheorem,
    /// Whole search space enumerated by the engine counter.
    ExhaustiveEnumeration,
    /// Deterministic forced-propagation certificate.
    PropagationCertificate,
    /// Whole small search space enumerated by this independent
    /// implementation (audit evidence).
    IndependentExhaustiveSmall,
    /// Randomised property/fuzz attack found no counterexample
    /// within its stated seed/case budget (empirical only).
    PropertyFuzzEmpirical,
    /// Distribution/stereotypy measurement (descriptive only).
    DiagnosticMetric,
    /// Not settled: budget exhausted, propagation stalled, or no
    /// check ran.
    Unproven,
    /// Settled negatively (e.g. a second solution exists).
    RefutedNotUnique,
}

impl ProofLevel {
    /// Stable machine-readable label.
    pub fn label(self) -> &'static str {
        match self {
            ProofLevel::LeanAbstractTheorem => "lean-abstract-theorem",
            ProofLevel::ExhaustiveEnumeration => "exhaustive-enumeration",
            ProofLevel::PropagationCertificate => "propagation-certificate",
            ProofLevel::IndependentExhaustiveSmall => "independent-exhaustive-small",
            ProofLevel::PropertyFuzzEmpirical => "property-fuzz-empirical",
            ProofLevel::DiagnosticMetric => "diagnostic-metric",
            ProofLevel::Unproven => "unproven",
            ProofLevel::RefutedNotUnique => "refuted-not-unique",
        }
    }

    /// Whether this level may confirm a headline task under the
    /// existing policy (`CONFIRMED_UNIQUENESS_METHODS`). Fuzz,
    /// metrics, Lean-abstract alone and independent audit
    /// exhaustion do NOT confirm issuance.
    pub fn headline_eligible(self) -> bool {
        matches!(
            self,
            ProofLevel::ExhaustiveEnumeration | ProofLevel::PropagationCertificate
        )
    }
}

/// Label an engine uniqueness `(unique, method)` pair. Unknown or
/// non-proof methods are [`ProofLevel::Unproven`], never upgraded.
pub fn label_uniqueness_method(unique: bool, method: &str) -> ProofLevel {
    match (unique, method) {
        (true, "exhaustive") => ProofLevel::ExhaustiveEnumeration,
        (true, "propagation") | (true, "propagation(private-constraints)") => {
            ProofLevel::PropagationCertificate
        }
        (false, "not-unique") => ProofLevel::RefutedNotUnique,
        _ => ProofLevel::Unproven,
    }
}

// ---------------------------------------------------------------------------
// Independent semantics (second implementation, from the documented spec)
// ---------------------------------------------------------------------------

fn int_of(rule: &Rule, key: &str) -> Result<i64, String> {
    rule.get_opt(key)
        .ok_or_else(|| format!("rule {} missing parameter {key}", rule.kind))?
        .parse::<i64>()
        .map_err(|_| format!("rule {} parameter {key} is not an integer", rule.kind))
}

fn attr<'a>(block: &'a Block, target: &str) -> Result<&'a str, String> {
    match target {
        "color" => Ok(&block.color),
        "symbol" => Ok(&block.symbol),
        other => Err(format!("unknown rule target {other:?}")),
    }
}

fn count_value(drawing: &Drawing, target: &str, value: &str) -> Result<i64, String> {
    let mut n = 0i64;
    for b in drawing.filled_cells() {
        if attr(b, target)? == value {
            n += 1;
        }
    }
    Ok(n)
}

fn cmp_op(op: &str, observed: i64, required: i64) -> Result<bool, String> {
    match op {
        "==" => Ok(observed == required),
        ">=" => Ok(observed >= required),
        "<=" => Ok(observed <= required),
        other => Err(format!("unknown comparison op {other:?}")),
    }
}

/// Half-up rounding of `p` percent of `total`, derived as
/// `floor(p*total/100 + 1/2)` in exact rational arithmetic.
fn percent_required(p: i64, total: i64) -> i64 {
    if total <= 0 {
        return 0;
    }
    // floor((2*p*total + 100) / 200), i128 so no overflow corner.
    ((2i128 * p as i128 * total as i128 + 100).div_euclid(200)) as i64
}

fn side_matches(side: &str, block: &Block) -> Result<bool, String> {
    let (kind, value) = side
        .split_once(':')
        .ok_or_else(|| format!("bad adjacency side {side:?}"))?;
    Ok(attr(block, kind)? == value)
}

/// Neighbour offsets from the documented geometry: radius 1 `any`
/// is the four side-sharing cells, `left`/`right` the immediate
/// horizontal cell; radius 2 is horizontal only, one or two steps,
/// on the named side (`any` = both sides).
fn neighbour_offsets(radius: i64, direction: &str) -> Result<Vec<(i64, i64)>, String> {
    if !matches!(direction, "any" | "left" | "right") {
        return Err(format!("unknown adjacency direction {direction:?}"));
    }
    let mut out = Vec::new();
    match radius {
        1 => {
            if direction != "right" {
                out.push((-1, 0));
            }
            if direction != "left" {
                out.push((1, 0));
            }
            if direction == "any" {
                out.push((0, -1));
                out.push((0, 1));
            }
        }
        2 => {
            for step in [1i64, 2] {
                if direction != "right" {
                    out.push((-step, 0));
                }
                if direction != "left" {
                    out.push((step, 0));
                }
            }
        }
        other => return Err(format!("adjacency radius must be 1 or 2, got {other}")),
    }
    Ok(out)
}

fn cell(drawing: &Drawing, x: i64, y: i64) -> Option<&Block> {
    if x < 0 || y < 0 || x >= drawing.width as i64 || y >= drawing.height as i64 {
        None
    } else {
        drawing.at(x as usize, y as usize)
    }
}

/// Independent verdict: does `drawing` satisfy `rule` under the
/// documented semantics? Written from the spec, not by calling
/// the engine checker. Malformed rules are `Err`, never a pass.
///
/// Documented quirks encoded faithfully (each is a candidate
/// prompt/semantics gap, flagged by the prompt-AST layer):
/// percentage over an empty drawing holds iff `p == 0` (op
/// ignored); tiling constrains only filled-vs-filled shifted
/// pairs (empty cells unconstrained); construction requires the
/// pyramid cells filled and constrains nothing else; exclusion
/// with a reversed rectangle is vacuous.
pub fn spec_satisfies(rule: &Rule, drawing: &Drawing) -> Result<bool, String> {
    if drawing.width == 0 || drawing.height == 0 {
        return Ok(false);
    }
    match rule.kind.as_str() {
        "count" => {
            let observed = count_value(drawing, rule.get("target"), rule.get("value"))?;
            cmp_op(rule.get("op"), observed, int_of(rule, "n")?)
        }
        "percentage" => {
            let p = int_of(rule, "p")?;
            let total = drawing.n_filled() as i64;
            if total == 0 {
                return Ok(p == 0);
            }
            let observed = count_value(drawing, rule.get("target"), rule.get("value"))?;
            cmp_op(rule.get("op"), observed, percent_required(p, total))
        }
        "mixed" => {
            let target = rule.get("target");
            let (v1, v2) = (rule.get("value1"), rule.get("value2"));
            let mut observed1 = 0i64;
            let mut rest = 0i64;
            let mut observed2 = 0i64;
            for b in drawing.filled_cells() {
                if attr(b, target)? == v1 {
                    observed1 += 1;
                } else {
                    rest += 1;
                    if attr(b, target)? == v2 {
                        observed2 += 1;
                    }
                }
            }
            let need2 = percent_required(int_of(rule, "p2")?, rest);
            Ok(observed1 == int_of(rule, "n1")? && observed2 == need2)
        }
        "equal_division" => {
            let target = rule.get("target");
            let values: Vec<&str> = rule.get("values").split(',').collect();
            let each = int_of(rule, "each")?;
            if drawing.n_filled() as i128 != values.len() as i128 * each as i128 {
                return Ok(false);
            }
            // Duplicate listed values collapse for counting but not
            // for the total above (documented checker behaviour).
            let mut seen: Vec<&str> = Vec::new();
            for v in values {
                if seen.contains(&v) {
                    continue;
                }
                seen.push(v);
                if count_value(drawing, target, v)? != each {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        "adjacency_ban" | "adjacency_require" => {
            let offsets = neighbour_offsets(int_of(rule, "radius")?, rule.get("direction"))?;
            for b in drawing.filled_cells() {
                if !side_matches(rule.get("first"), b)? {
                    continue;
                }
                let mut found = false;
                for (dx, dy) in &offsets {
                    if let Some(other) = cell(drawing, b.x as i64 + dx, b.y as i64 + dy) {
                        if side_matches(rule.get("second"), other)? {
                            found = true;
                            break;
                        }
                    }
                }
                if rule.kind == "adjacency_ban" && found {
                    return Ok(false);
                }
                if rule.kind == "adjacency_require" && !found {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        "position" => {
            let (x, y) = (int_of(rule, "x")?, int_of(rule, "y")?);
            Ok(matches!(cell(drawing, x, y),
                Some(b) if b.color == rule.get("color") && b.symbol == rule.get("symbol")))
        }
        "symmetry" => {
            let axis = rule.get("axis");
            let axes: &[&str] = match axis {
                "vertical" => &["vertical"],
                "horizontal" => &["horizontal"],
                "both" => &["vertical", "horizontal"],
                other => return Err(format!("unknown symmetry axis {other:?}")),
            };
            for y in 0..drawing.height as i64 {
                for x in 0..drawing.width as i64 {
                    for ax in axes {
                        let (mx, my) = if *ax == "vertical" {
                            (drawing.width as i64 - 1 - x, y)
                        } else {
                            (x, drawing.height as i64 - 1 - y)
                        };
                        let a = cell(drawing, x, y).map(|b| (&b.color, &b.symbol));
                        let b = cell(drawing, mx, my).map(|b| (&b.color, &b.symbol));
                        if a != b {
                            return Ok(false);
                        }
                    }
                }
            }
            Ok(true)
        }
        "tiling" => {
            let (px, py) = (int_of(rule, "period_x")?, int_of(rule, "period_y")?);
            for b in drawing.filled_cells() {
                for (dx, dy) in [(px, 0), (0, py), (px, py)] {
                    let Some((nx, ny)) = (b.x as i64)
                        .checked_add(dx)
                        .zip((b.y as i64).checked_add(dy))
                    else {
                        continue;
                    };
                    if let Some(other) = cell(drawing, nx, ny) {
                        if (other.color.as_str(), other.symbol.as_str())
                            != (b.color.as_str(), b.symbol.as_str())
                        {
                            return Ok(false);
                        }
                    }
                }
            }
            Ok(true)
        }
        "exclusion" => {
            let (x0, y0, x1, y1) = (
                int_of(rule, "x0")?,
                int_of(rule, "y0")?,
                int_of(rule, "x1")?,
                int_of(rule, "y1")?,
            );
            // Clamp to the grid (corrupt huge rectangle).
            for y in y0.max(0)..=y1.min(drawing.height as i64 - 1) {
                for x in x0.max(0)..=x1.min(drawing.width as i64 - 1) {
                    if cell(drawing, x, y).is_some() {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        }
        "construction" => {
            if rule.get("shape") != "pyramid" {
                return Err(format!(
                    "unknown construction shape {:?}",
                    rule.get("shape")
                ));
            }
            let (apex_x, apex_y, rows) = (
                int_of(rule, "apex_x")?,
                int_of(rule, "apex_y")?,
                int_of(rule, "rows")?,
            );
            if rows <= 0 {
                return Ok(false);
            }
            // A pyramid that cannot fit fails without iterating a
            // corrupt huge row count.
            if apex_y < 0
                || apex_y.saturating_add(rows - 1) >= drawing.height as i64
                || apex_x.saturating_sub(rows - 1) < 0
                || apex_x.saturating_add(rows - 1) >= drawing.width as i64
            {
                return Ok(false);
            }
            for i in 0..rows {
                for x in (apex_x - i)..=(apex_x + i) {
                    // Out-of-grid pyramid cells cannot be filled.
                    if x < 0
                        || apex_y + i < 0
                        || x >= drawing.width as i64
                        || apex_y + i >= drawing.height as i64
                        || cell(drawing, x, apex_y + i).is_none()
                    {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        }
        other => Err(format!("no checker registered for rule kind {other:?}")),
    }
}

/// All rules under the independent semantics.
pub fn spec_satisfies_all(rules: &[Rule], drawing: &Drawing) -> Result<bool, String> {
    for rule in rules {
        if !spec_satisfies(rule, drawing)? {
            return Ok(false);
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// Full-domain brute force (no reduced domain, no pruning, no classes)
// ---------------------------------------------------------------------------

/// Result of [`brute_count`]. `exhausted` is true only when every
/// drawing in the full domain was examined.
#[derive(Clone, Debug)]
pub struct BruteOutcome {
    /// Solutions found, capped at the requested cap.
    pub count_capped: usize,
    /// Up to `cap` satisfying drawings.
    pub solutions: Vec<Drawing>,
    /// Drawings examined.
    pub states_examined: u64,
    /// Whole domain examined within the state budget.
    pub exhausted: bool,
    /// Evidence level of this count.
    pub proof_level: ProofLevel,
}

fn domain_values(colors: &[String], symbols: &[String]) -> Vec<Option<(String, String)>> {
    let mut values = vec![None];
    for c in colors {
        for s in symbols {
            values.push(Some((c.clone(), s.clone())));
        }
    }
    values
}

fn drawing_from_indices(
    width: usize,
    height: usize,
    values: &[Option<(String, String)>],
    indices: &[usize],
) -> Drawing {
    let mut blocks = Vec::new();
    for (i, &vi) in indices.iter().enumerate() {
        if let Some((color, symbol)) = &values[vi] {
            blocks.push(Block::new(
                i % width,
                i / width,
                color.clone(),
                symbol.clone(),
            ));
        }
    }
    Drawing::from_cells(width, height, blocks)
}

/// Enumerate every drawing over `EMPTY + colors x symbols`,
/// counting those satisfying all rules under the INDEPENDENT
/// semantics. Stops after `max_states` drawings (then
/// `exhausted=false` and the count is a lower bound).
pub fn brute_count(
    rules: &[Rule],
    width: usize,
    height: usize,
    colors: &[String],
    symbols: &[String],
    cap: usize,
    max_states: u64,
) -> Result<BruteOutcome, String> {
    if width == 0 || height == 0 {
        return Err("brute_count needs a positive grid".to_string());
    }
    if colors.is_empty() || symbols.is_empty() {
        return Err("brute_count needs non-empty alphabets".to_string());
    }
    if cap == 0 {
        return Err("brute_count cap must be at least 1".to_string());
    }
    let n = width
        .checked_mul(height)
        .ok_or_else(|| "brute_count grid too large".to_string())?;
    let values = domain_values(colors, symbols);
    let mut indices = vec![0usize; n];
    let mut outcome = BruteOutcome {
        count_capped: 0,
        solutions: Vec::new(),
        states_examined: 0,
        exhausted: false,
        // Upgraded only when the whole domain was examined; a
        // budget/cap stop is Unproven, never exhaustive-labelled.
        proof_level: ProofLevel::Unproven,
    };
    loop {
        if outcome.states_examined >= max_states {
            return Ok(outcome);
        }
        let drawing = drawing_from_indices(width, height, &values, &indices);
        outcome.states_examined += 1;
        if spec_satisfies_all(rules, &drawing)? {
            outcome.count_capped = (outcome.count_capped + 1).min(cap.max(1));
            if outcome.solutions.len() < cap {
                outcome.solutions.push(drawing);
            }
            if cap > 0 && outcome.count_capped >= cap {
                // Cap reached: count is a lower bound, not exhausted
                // (unless this was the last state, which the caller
                // cannot distinguish -- labelled honestly).
                return Ok(outcome);
            }
        }
        // Odometer increment over the full domain.
        let mut pos = n;
        loop {
            if pos == 0 {
                outcome.exhausted = true;
                outcome.proof_level = ProofLevel::IndependentExhaustiveSmall;
                return Ok(outcome);
            }
            pos -= 1;
            indices[pos] += 1;
            if indices[pos] < values.len() {
                break;
            }
            indices[pos] = 0;
        }
    }
}

// ---------------------------------------------------------------------------
// Cross-check one rule set against every engine path
// ---------------------------------------------------------------------------

/// Cross-check report for one rule set + ideal.
#[derive(Clone, Debug)]
pub struct AuditReport {
    /// Drawings examined in the full domain.
    pub states_examined: u64,
    /// Full domain exhausted.
    pub exhausted: bool,
    /// Independent solution count (capped at 2).
    pub brute_count_capped: usize,
    /// Engine reduced-domain count (capped at 2).
    pub engine_count_capped: usize,
    /// True when brute force found >=2 but the reduced domain
    /// collapsed them to 1 (by design; `check_uniqueness` must
    /// still catch it via the freedom witness).
    pub reduced_domain_collapse: bool,
    /// `check_uniqueness` verdict, when it returned one.
    pub engine_unique: Option<bool>,
    /// `check_uniqueness` method label, when it returned one.
    pub engine_method: Option<String>,
    /// Propagation status (`proven`/`stalled`/`contradiction`).
    pub propagation_status: String,
    /// Hard disagreements (empty = agreement on this case).
    pub mismatches: Vec<String>,
    /// Allowed incompleteness (e.g. propagation stalled on a
    /// unique set), recorded so it is not mistaken for agreement
    /// of the strong kind.
    pub notes: Vec<String>,
    /// Evidence level of this audit.
    pub proof_level: ProofLevel,
}

fn rule_set_text(rules: &[Rule]) -> String {
    rules
        .iter()
        .map(engine_rules::rules::describe_rule)
        .collect::<Vec<_>>()
        .join("; ")
}

/// Audit one rule set exhaustively (small grids): independent
/// semantics vs `try_check_rule` on EVERY drawing, brute count vs
/// `count_solutions`, `prove_unique` soundness, and
/// `check_uniqueness` verdict vs brute truth. Engine panics are
/// caught and recorded as mismatches, never propagated.
#[allow(clippy::too_many_arguments)]
pub fn audit_small(
    rules: &[Rule],
    ideal: &Drawing,
    colors: &[String],
    symbols: &[String],
    max_states: u64,
) -> AuditReport {
    let (width, height) = (ideal.width, ideal.height);
    if width == 0 || height == 0 || colors.is_empty() || symbols.is_empty() {
        return AuditReport {
            states_examined: 0,
            exhausted: false,
            brute_count_capped: 0,
            engine_count_capped: 0,
            reduced_domain_collapse: false,
            engine_unique: None,
            engine_method: None,
            propagation_status: "contradiction".to_string(),
            mismatches: vec!["degenerate audit input: zero grid or empty alphabets".to_string()],
            notes: Vec::new(),
            proof_level: ProofLevel::Unproven,
        };
    }
    let mut mismatches: Vec<String> = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    let values = domain_values(colors, symbols);
    let n = width * height;
    let mut indices = vec![0usize; n];
    let mut states = 0u64;
    let mut exhausted = false;
    let mut brute_solutions = 0usize;
    let mut first_solution: Option<Drawing> = None;
    'enumerate: loop {
        if states >= max_states {
            break;
        }
        let drawing = drawing_from_indices(width, height, &values, &indices);
        states += 1;
        let mut spec_all = true;
        for rule in rules {
            let spec = spec_satisfies(rule, &drawing);
            let engine = catch_unwind(AssertUnwindSafe(|| {
                try_check_rule(rule, &drawing).map(|r| r.satisfied)
            }));
            match (spec, engine) {
                (Ok(s), Ok(Ok(e))) => {
                    if s != e && mismatches.len() < 20 {
                        mismatches.push(format!(
                            "semantics: {} on {:?}: spec={s} engine={e}",
                            engine_rules::rules::describe_rule(rule),
                            drawing.rows_as_text()
                        ));
                    }
                    spec_all &= s;
                }
                (Err(se), Ok(Err(_))) => {
                    spec_all = false;
                    let _ = se;
                }
                (spec, engine) => {
                    if mismatches.len() < 20 {
                        mismatches.push(format!(
                            "semantics-error: {} on {:?}: spec={spec:?} engine={}",
                            engine_rules::rules::describe_rule(rule),
                            drawing.rows_as_text(),
                            match engine {
                                Ok(r) => format!("{r:?}"),
                                Err(_) => "PANIC".to_string(),
                            }
                        ));
                    }
                    spec_all = false;
                }
            }
        }
        if spec_all {
            brute_solutions += 1;
            if first_solution.is_none() {
                first_solution = Some(drawing.clone());
            }
        }
        let mut pos = n;
        loop {
            if pos == 0 {
                exhausted = true;
                break 'enumerate;
            }
            pos -= 1;
            indices[pos] += 1;
            if indices[pos] < values.len() {
                break;
            }
            indices[pos] = 0;
        }
    }
    let brute_capped = brute_solutions.min(2);

    // Engine reduced-domain counter.
    let engine_count = catch_unwind(AssertUnwindSafe(|| {
        count_solutions(
            rules,
            width,
            height,
            symbols,
            colors,
            2,
            30_000,
            10.0,
            Some(ideal),
        )
    }));
    let (engine_count_capped, engine_exhausted) = match &engine_count {
        Ok(outcome) => (outcome.count.min(2), outcome.exhausted),
        Err(_) => {
            mismatches.push(format!(
                "count_solutions PANICKED on [{}]",
                rule_set_text(rules)
            ));
            (0, false)
        }
    };
    let collapse = exhausted && brute_capped >= 2 && engine_count_capped == 1;
    if collapse {
        notes.push(
            "reduced-domain collapse: brute>=2, reduced count=1 \
             (freedom witness must catch it)"
                .to_string(),
        );
    }
    if exhausted && engine_exhausted {
        // The reduced count may collapse >=2 to 1, but never the
        // other way, and 0/1 must match exactly.
        let ok = match brute_capped {
            0 => engine_count_capped == 0,
            1 => engine_count_capped == 1,
            _ => engine_count_capped >= 1,
        };
        if !ok {
            mismatches.push(format!(
                "count: brute={brute_capped} engine={engine_count_capped} on [{}]",
                rule_set_text(rules)
            ));
        }
    }

    // Propagation soundness: proven => brute unique and == ideal.
    let propagation = catch_unwind(AssertUnwindSafe(|| {
        prove_unique(
            rules,
            ideal,
            width,
            height,
            colors,
            symbols,
            width * height <= 6,
        )
    }));
    let propagation_status = match &propagation {
        Ok(result) => {
            if result.status == "proven" {
                if exhausted && brute_solutions != 1 {
                    mismatches.push(format!(
                        "propagation proven but brute solutions={brute_solutions} on [{}]",
                        rule_set_text(rules)
                    ));
                }
                if result.assignment.as_ref() != Some(ideal) {
                    mismatches.push("propagation proven with assignment != ideal".to_string());
                }
            } else if exhausted && brute_solutions == 1 && first_solution.as_ref() == Some(ideal) {
                notes.push(format!(
                    "propagation {} on a brute-unique set (incompleteness, allowed)",
                    result.status
                ));
            }
            result.status.clone()
        }
        Err(_) => {
            mismatches.push(format!(
                "prove_unique PANICKED on [{}]",
                rule_set_text(rules)
            ));
            "panic".to_string()
        }
    };

    // Whole verdict vs brute truth.
    let ideal_ok = spec_satisfies_all(rules, ideal).unwrap_or(false);
    let verdict = catch_unwind(AssertUnwindSafe(|| {
        check_uniqueness(
            rules, ideal, width, height, symbols, colors, 2, 30_000, 10.0,
        )
    }));
    let (engine_unique, engine_method) = match verdict {
        Ok(Ok(report)) => {
            if !ideal_ok {
                mismatches
                    .push("check_uniqueness accepted an ideal violating its rules".to_string());
            }
            if exhausted && ideal_ok && report.method == "unproven" && brute_solutions == 1 {
                notes.push(
                    "check_uniqueness unproven on a brute-unique set                      (budget incompleteness, allowed; never issued as unique)"
                        .to_string(),
                );
            } else if exhausted && ideal_ok && report.unique != (brute_solutions == 1) {
                mismatches.push(format!(
                    "verdict: engine unique={} method={} but brute solutions={} on [{}]",
                    report.unique,
                    report.method,
                    brute_solutions,
                    rule_set_text(rules)
                ));
            }
            if report.unique && !label_uniqueness_method(true, &report.method).headline_eligible() {
                mismatches.push(format!(
                    "verdict: unique=true with non-proof method {:?}",
                    report.method
                ));
            }
            (Some(report.unique), Some(report.method))
        }
        Ok(Err(e)) => {
            if ideal_ok {
                mismatches.push(format!(
                    "check_uniqueness errored on a satisfying ideal: {e} on [{}]",
                    rule_set_text(rules)
                ));
            }
            (None, None)
        }
        Err(_) => {
            mismatches.push(format!(
                "check_uniqueness PANICKED on [{}]",
                rule_set_text(rules)
            ));
            (None, None)
        }
    };

    AuditReport {
        states_examined: states,
        exhausted,
        brute_count_capped: brute_capped,
        engine_count_capped,
        reduced_domain_collapse: collapse,
        engine_unique,
        engine_method,
        propagation_status,
        mismatches,
        notes,
        proof_level: if exhausted {
            ProofLevel::IndependentExhaustiveSmall
        } else {
            ProofLevel::Unproven
        },
    }
}

// ---------------------------------------------------------------------------
// Adversarial property/fuzz attack (deterministic, seeded, reproducible)
// ---------------------------------------------------------------------------

/// SplitMix64: tiny deterministic RNG for the attack suite. The
/// seed + case index reproduce any counterexample exactly; this
/// RNG is test machinery, never part of the ruler.
#[derive(Clone, Debug)]
pub struct AttackRng(u64);

impl AttackRng {
    /// New generator from a seed.
    pub fn new(seed: u64) -> AttackRng {
        AttackRng(seed ^ 0x9E37_79B9_7F4A_7C15)
    }

    /// Next 64-bit value.
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform value in `0..n` (n > 0).
    pub fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            return 0;
        }
        (self.next_u64() % n as u64) as usize
    }

    /// Uniform value in `lo..=hi`.
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        if hi < lo {
            return lo;
        }
        lo + self.below((hi - lo + 1) as usize) as i64
    }

    /// Pick one element.
    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }

    /// True with probability `num/den`.
    pub fn chance(&mut self, num: usize, den: usize) -> bool {
        self.below(den) < num
    }
}

const ATTACK_COLORS: [&str; 4] = ["red", "blue", "green", "purple"];
const ATTACK_SYMBOLS: [&str; 4] = ["*", "#", "+", "@"];
const ATTACK_KINDS: [&str; 11] = [
    "count",
    "percentage",
    "mixed",
    "equal_division",
    "adjacency_ban",
    "adjacency_require",
    "position",
    "symmetry",
    "tiling",
    "exclusion",
    "construction",
];

fn attack_rule(rng: &mut AttackRng, kind: &str, width: i64, height: i64) -> Rule {
    let target = *rng.pick(&["color", "symbol"]);
    let value = |rng: &mut AttackRng| -> String {
        if target == "color" {
            rng.pick(&ATTACK_COLORS).to_string()
        } else {
            rng.pick(&ATTACK_SYMBOLS).to_string()
        }
    };
    let cells = width * height;
    let pairs: Vec<(&str, String)> = match kind {
        "count" => vec![
            ("target", target.into()),
            ("value", value(rng)),
            // Edge-biased: 0, cells, cells+1 all occur.
            ("n", rng.range(0, cells + 1).to_string()),
            ("op", rng.pick(&["==", ">=", "<="]).to_string()),
        ],
        "percentage" => vec![
            ("target", target.into()),
            ("value", value(rng)),
            (
                "p",
                rng.pick(&[0i64, 1, 25, 33, 50, 67, 99, 100]).to_string(),
            ),
            ("op", rng.pick(&["==", ">=", "<="]).to_string()),
        ],
        "mixed" => {
            let v1 = value(rng);
            // Sometimes value1 == value2 (degenerate rest).
            let v2 = if rng.chance(1, 5) {
                v1.clone()
            } else {
                value(rng)
            };
            vec![
                ("target", target.into()),
                ("value1", v1),
                ("n1", rng.range(0, cells).to_string()),
                ("value2", v2),
                ("p2", rng.pick(&[0i64, 33, 50, 67, 100]).to_string()),
            ]
        }
        "equal_division" => {
            let pool: &[&str] = if target == "color" {
                &ATTACK_COLORS
            } else {
                &ATTACK_SYMBOLS
            };
            let k = rng.range(1, 3) as usize;
            let mut values: Vec<String> = (0..k).map(|_| rng.pick(pool).to_string()).collect();
            if rng.chance(1, 5) && !values.is_empty() {
                values.push(values[0].clone()); // duplicate listed value
            }
            vec![
                ("target", target.into()),
                ("values", values.join(",")),
                ("each", rng.range(0, 3).to_string()),
            ]
        }
        "adjacency_ban" | "adjacency_require" => {
            let side = |rng: &mut AttackRng| -> String {
                if rng.chance(1, 2) {
                    format!("color:{}", rng.pick(&ATTACK_COLORS))
                } else {
                    format!("symbol:{}", rng.pick(&ATTACK_SYMBOLS))
                }
            };
            let first = side(rng);
            let second = if rng.chance(1, 5) {
                first.clone()
            } else {
                side(rng)
            };
            vec![
                ("first", first),
                ("second", second),
                ("direction", rng.pick(&["any", "left", "right"]).to_string()),
                ("radius", rng.pick(&[1i64, 2]).to_string()),
            ]
        }
        "position" => vec![
            // Sometimes out of bounds on purpose.
            ("x", rng.range(-1, width).to_string()),
            ("y", rng.range(-1, height).to_string()),
            ("color", rng.pick(&ATTACK_COLORS).to_string()),
            ("symbol", rng.pick(&ATTACK_SYMBOLS).to_string()),
        ],
        "symmetry" => vec![(
            "axis",
            rng.pick(&["vertical", "horizontal", "both"]).to_string(),
        )],
        "tiling" => vec![
            ("period_x", rng.range(-1, 3).to_string()),
            ("period_y", rng.range(-1, 3).to_string()),
        ],
        "exclusion" => vec![
            ("x0", rng.range(-1, width).to_string()),
            ("y0", rng.range(-1, height).to_string()),
            ("x1", rng.range(-1, width).to_string()),
            ("y1", rng.range(-1, height).to_string()),
        ],
        _ => vec![
            ("shape", "pyramid".into()),
            ("apex_x", rng.range(-1, width).to_string()),
            ("apex_y", rng.range(-1, height).to_string()),
            ("rows", rng.range(0, height + 1).to_string()),
        ],
    };
    let refs: Vec<(&str, &str)> = pairs.iter().map(|(k, v)| (*k, v.as_str())).collect();
    Rule::from_pairs(kind, &refs)
}

/// One randomised attack case: small grid, edge-biased rules over
/// a palette that sometimes leaves values unmentioned (the
/// freedom-collapse surface), and an ideal that is either random
/// or a real brute-force solution when one exists.
pub struct AttackCase {
    /// Grid width.
    pub width: usize,
    /// Grid height.
    pub height: usize,
    /// Palette colours (the uniqueness domain).
    pub colors: Vec<String>,
    /// Palette symbols (the uniqueness domain).
    pub symbols: Vec<String>,
    /// Attack rules.
    pub rules: Vec<Rule>,
    /// Candidate ideal.
    pub ideal: Drawing,
}

/// Generate the `index`-th attack case for `seed` deterministically.
pub fn attack_case(seed: u64, index: u64) -> AttackCase {
    let mut rng = AttackRng::new(seed ^ index.wrapping_mul(0xD1B5_4A32_D192_ED03));
    // Keep the full domain exhaustible: states <= ~20k per case.
    let (width, height, n_colors, n_symbols) = *rng.pick(&[
        (1usize, 1usize, 3usize, 3usize),
        (2, 1, 3, 3),
        (2, 2, 2, 2),
        (2, 2, 3, 1),
        (3, 2, 2, 1),
        (3, 2, 1, 2),
        (3, 3, 1, 1),
        (3, 3, 1, 1),
        (3, 3, 1, 1),
        (4, 2, 1, 1),
        (4, 3, 1, 1),
    ]);
    let colors: Vec<String> = ATTACK_COLORS[..n_colors]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let symbols: Vec<String> = ATTACK_SYMBOLS[..n_symbols]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let n_rules = rng.range(1, 4) as usize;
    // Cycle kinds by index so every kind is covered even in a
    // short run, then fill the rest randomly.
    let mut kinds: Vec<&str> = vec![ATTACK_KINDS[(index as usize) % ATTACK_KINDS.len()]];
    while kinds.len() < n_rules {
        kinds.push(*rng.pick(&ATTACK_KINDS));
    }
    let rules: Vec<Rule> = kinds
        .iter()
        .map(|k| attack_rule(&mut rng, k, width as i64, height as i64))
        .collect();
    let values = domain_values(&colors, &symbols);
    let random_drawing = |rng: &mut AttackRng| -> Drawing {
        let indices: Vec<usize> = (0..width * height)
            .map(|_| rng.below(values.len()))
            .collect();
        drawing_from_indices(width, height, &values, &indices)
    };
    let mut ideal = random_drawing(&mut rng);
    if ideal.n_filled() == 0 {
        ideal = Drawing::from_cells(
            width,
            height,
            [Block::new(0, 0, colors[0].clone(), symbols[0].clone())],
        );
    }
    // Half the time, aim the ideal at a real solution so the
    // unique / not-unique verdict paths are exercised, not only
    // the violating-ideal error path.
    if rng.chance(1, 2) {
        if let Ok(brute) = brute_count(&rules, width, height, &colors, &symbols, 8, 60_000) {
            let filled: Vec<&Drawing> = brute
                .solutions
                .iter()
                .filter(|d| d.n_filled() > 0)
                .collect();
            if !filled.is_empty() {
                ideal = (*rng.pick(&filled)).clone();
            }
        }
    }
    AttackCase {
        width,
        height,
        colors,
        symbols,
        rules,
        ideal,
    }
}

/// Aggregate result of a fuzz attack run.
#[derive(Clone, Debug)]
pub struct FuzzReport {
    /// Seed used (reproduces every case).
    pub seed: u64,
    /// Cases run.
    pub cases: usize,
    /// Drawings examined across all cases.
    pub states_examined: u64,
    /// Cases whose full domain was exhausted.
    pub exhausted_cases: usize,
    /// Brute-unique cases.
    pub unique_cases: usize,
    /// Brute zero-solution cases.
    pub zero_solution_cases: usize,
    /// Reduced-domain collapse cases.
    pub collapse_cases: usize,
    /// Propagation-proven cases.
    pub propagation_proven_cases: usize,
    /// Rule-kind coverage (kind -> times generated).
    pub kind_coverage: BTreeMap<String, usize>,
    /// Mismatches with reproducible `seed/index` prefixes.
    pub mismatches: Vec<String>,
    /// Evidence level: empirical, never a proof.
    pub proof_level: ProofLevel,
}

impl FuzzReport {
    /// True iff no mismatch was found in this run. This is a
    /// bounded empirical statement, not a correctness proof.
    pub fn passed(&self) -> bool {
        // Zero cases is no evidence, never a pass.
        self.cases > 0 && self.exhausted_cases > 0 && self.mismatches.is_empty()
    }

    /// JSON rendering (stable keys).
    pub fn to_json(&self) -> String {
        let coverage: Vec<String> = self
            .kind_coverage
            .iter()
            .map(|(k, v)| format!("{}: {v}", engine_core::json_str(k)))
            .collect();
        let mismatches: Vec<String> = self
            .mismatches
            .iter()
            .map(|m| engine_core::json_str(m))
            .collect();
        format!(
            "{{\"seed\": {}, \"cases\": {}, \"states_examined\": {}, \
             \"exhausted_cases\": {}, \"unique_cases\": {}, \
             \"zero_solution_cases\": {}, \"collapse_cases\": {}, \
             \"propagation_proven_cases\": {}, \"kind_coverage\": {{{}}}, \
             \"mismatches\": [{}], \"proof_level\": {}}}",
            self.seed,
            self.cases,
            self.states_examined,
            self.exhausted_cases,
            self.unique_cases,
            self.zero_solution_cases,
            self.collapse_cases,
            self.propagation_proven_cases,
            coverage.join(", "),
            mismatches.join(", "),
            engine_core::json_str(self.proof_level.label())
        )
    }
}

/// Run `cases` deterministic adversarial cases from `seed`. Each
/// case is audited exhaustively against the independent semantics
/// ([`audit_small`]); the run itself is labelled
/// [`ProofLevel::PropertyFuzzEmpirical`].
pub fn fuzz_audit(seed: u64, cases: usize) -> FuzzReport {
    let mut report = FuzzReport {
        seed,
        cases,
        states_examined: 0,
        exhausted_cases: 0,
        unique_cases: 0,
        zero_solution_cases: 0,
        collapse_cases: 0,
        propagation_proven_cases: 0,
        kind_coverage: BTreeMap::new(),
        mismatches: Vec::new(),
        proof_level: ProofLevel::PropertyFuzzEmpirical,
    };
    for index in 0..cases as u64 {
        let case = attack_case(seed, index);
        for rule in &case.rules {
            *report.kind_coverage.entry(rule.kind.clone()).or_insert(0) += 1;
        }
        let audit = audit_small(
            &case.rules,
            &case.ideal,
            &case.colors,
            &case.symbols,
            60_000,
        );
        report.states_examined += audit.states_examined;
        if audit.exhausted {
            report.exhausted_cases += 1;
            match audit.brute_count_capped {
                0 => report.zero_solution_cases += 1,
                1 => report.unique_cases += 1,
                _ => {}
            }
        }
        if audit.reduced_domain_collapse {
            report.collapse_cases += 1;
        }
        if audit.propagation_status == "proven" {
            report.propagation_proven_cases += 1;
        }
        for mismatch in audit.mismatches {
            if report.mismatches.len() < 50 {
                report
                    .mismatches
                    .push(format!("seed={seed} index={index}: {mismatch}"));
            }
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strings(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn proof_levels_never_upgrade_fuzz() {
        assert!(ProofLevel::ExhaustiveEnumeration.headline_eligible());
        assert!(ProofLevel::PropagationCertificate.headline_eligible());
        for level in [
            ProofLevel::LeanAbstractTheorem,
            ProofLevel::IndependentExhaustiveSmall,
            ProofLevel::PropertyFuzzEmpirical,
            ProofLevel::DiagnosticMetric,
            ProofLevel::Unproven,
            ProofLevel::RefutedNotUnique,
        ] {
            assert!(!level.headline_eligible(), "{}", level.label());
        }
        assert_eq!(
            label_uniqueness_method(true, "exhaustive"),
            ProofLevel::ExhaustiveEnumeration
        );
        assert_eq!(label_uniqueness_method(true, "fuzz"), ProofLevel::Unproven);
        assert_eq!(
            label_uniqueness_method(false, "not-unique"),
            ProofLevel::RefutedNotUnique
        );
    }

    #[test]
    fn spec_semantics_spot_checks() {
        // Percentage half-up: 50% of 3 filled requires 2.
        let rule = Rule::from_pairs(
            "percentage",
            &[
                ("target", "color"),
                ("value", "red"),
                ("p", "50"),
                ("op", "=="),
            ],
        );
        let two_red = Drawing::from_cells(
            3,
            1,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(1, 0, "red", "*"),
                Block::new(2, 0, "blue", "*"),
            ],
        );
        assert!(spec_satisfies(&rule, &two_red).unwrap());
        // Tiling: empty shifted partner is unconstrained.
        let tiling = Rule::from_pairs("tiling", &[("period_x", "1"), ("period_y", "0")]);
        let one = Drawing::from_cells(2, 1, [Block::new(0, 0, "red", "*")]);
        assert!(spec_satisfies(&tiling, &one).unwrap());
        // Radius-2 adjacency is horizontal only: a vertical
        // neighbour two rows away does not count.
        let adj = Rule::from_pairs(
            "adjacency_require",
            &[
                ("first", "color:red"),
                ("second", "color:blue"),
                ("direction", "any"),
                ("radius", "2"),
            ],
        );
        let vertical = Drawing::from_cells(
            1,
            3,
            [Block::new(0, 0, "red", "*"), Block::new(0, 2, "blue", "*")],
        );
        assert!(!spec_satisfies(&adj, &vertical).unwrap());
    }

    #[test]
    fn audit_small_unique_and_collapse() {
        let colors = strings(&["red", "blue"]);
        let symbols = strings(&["*", "#"]);
        // Pinned cell + exclusion: brute-unique.
        let rules = vec![
            Rule::from_pairs(
                "position",
                &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
            ),
            Rule::from_pairs(
                "exclusion",
                &[("x0", "1"), ("y0", "0"), ("x1", "1"), ("y1", "0")],
            ),
        ];
        let ideal = Drawing::from_cells(2, 1, [Block::new(0, 0, "red", "*")]);
        let report = audit_small(&rules, &ideal, &colors, &symbols, 10_000);
        assert!(report.exhausted);
        assert_eq!(report.brute_count_capped, 1);
        assert_eq!(report.engine_unique, Some(true));
        assert!(report.mismatches.is_empty(), "{:?}", report.mismatches);

        // Unmentioned colour+symbol freedom: not unique, and the
        // verdict must say so even if the reduced count collapses.
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "1"),
                ("op", "=="),
            ],
        )];
        let report = audit_small(&rules, &ideal, &colors, &symbols, 10_000);
        assert_eq!(report.brute_count_capped, 2);
        assert_eq!(report.engine_unique, Some(false));
        assert!(report.mismatches.is_empty(), "{:?}", report.mismatches);
    }

    #[test]
    fn fuzz_attack_agrees_on_seeded_cases() {
        // Bounded in the unit suite; the adversarial example runs
        // the large budget. Every kind must be covered.
        let report = fuzz_audit(0x5EED, 44);
        assert_eq!(report.exhausted_cases, 44);
        assert_eq!(report.kind_coverage.len(), 11, "{:?}", report.kind_coverage);
        assert!(
            report.passed(),
            "mismatches: {:?}",
            &report.mismatches[..report.mismatches.len().min(5)]
        );
        // Deterministic: same seed, same report.
        let again = fuzz_audit(0x5EED, 44);
        assert_eq!(report.states_examined, again.states_examined);
        assert_eq!(report.to_json(), again.to_json());
    }

    #[test]
    fn adversarial_empty_evidence_never_passes() {
        let colors = strings(&["red"]);
        let symbols = strings(&["*"]);
        // Zero fuzz cases: no evidence, not a pass.
        assert!(!fuzz_audit(1, 0).passed());
        // Degenerate brute force is Err; cap 0 is Err.
        assert!(brute_count(&[], 0, 0, &colors, &symbols, 2, 100).is_err());
        assert!(brute_count(&[], 1, 1, &colors, &symbols, 0, 100).is_err());
        assert!(brute_count(&[], 1, 1, &[], &symbols, 2, 100).is_err());
        // Budget-stopped count is labelled unproven, not exhaustive.
        let outcome = brute_count(&[], 2, 2, &colors, &symbols, 100, 1).unwrap();
        assert!(!outcome.exhausted);
        assert_eq!(outcome.proof_level, ProofLevel::Unproven);
        // Zero-budget audit: unproven label, zero states.
        let ideal = Drawing::from_cells(1, 1, [Block::new(0, 0, "red", "*")]);
        let report = audit_small(&[], &ideal, &colors, &symbols, 0);
        assert_eq!(report.states_examined, 0);
        assert_eq!(report.proof_level, ProofLevel::Unproven);
        // Construction rows=0 agrees with the engine checker: false.
        let cons = Rule::from_pairs(
            "construction",
            &[
                ("shape", "pyramid"),
                ("apex_x", "0"),
                ("apex_y", "0"),
                ("rows", "0"),
            ],
        );
        assert!(!spec_satisfies(&cons, &ideal).unwrap());
    }

    fn nested_fnv(s: &str) -> (usize, u64) {
        let mut h: u64 = 14695981039346656037;
        for b in s.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(1099511628211);
        }
        (s.len(), h)
    }

    #[test]
    fn nested_json_fuzz_has_no_float_fields() {
        // FuzzReport carries only integers, strings and a fixed
        // label: corrupt-looking words stay quoted, never bare.
        let mut coverage = BTreeMap::new();
        coverage.insert("NaN".to_string(), 1usize);
        coverage.insert("inf".to_string(), 2usize);
        let report = FuzzReport {
            seed: 7,
            cases: 3,
            states_examined: 100,
            exhausted_cases: 2,
            unique_cases: 1,
            zero_solution_cases: 1,
            collapse_cases: 0,
            propagation_proven_cases: 1,
            kind_coverage: coverage,
            mismatches: vec!["NaN inf -inf".to_string()],
            proof_level: ProofLevel::PropertyFuzzEmpirical,
        };
        let json = report.to_json();
        eprintln!("fuzz quoted-words json={json}");
        assert!(json.contains("\"NaN inf -inf\""), "{json}");
        for bare in [": NaN", ": inf", ": -inf", "[NaN", "[inf", "[-inf"] {
            assert!(!json.contains(bare), "{bare} in {json}");
        }
    }

    #[test]
    fn nested_json_valid_fingerprint() {
        let mut coverage = BTreeMap::new();
        coverage.insert("count".to_string(), 4usize);
        coverage.insert("position".to_string(), 2usize);
        let report = FuzzReport {
            seed: 7,
            cases: 3,
            states_examined: 100,
            exhausted_cases: 2,
            unique_cases: 1,
            zero_solution_cases: 1,
            collapse_cases: 0,
            propagation_proven_cases: 1,
            kind_coverage: coverage,
            mismatches: vec!["seed=7 index=1: gap".to_string()],
            proof_level: ProofLevel::PropertyFuzzEmpirical,
        };
        let json = report.to_json();
        assert_eq!(
            nested_fnv(&json),
            (293, 0x9690ebab8cffef8e),
            "actual fingerprint for {json}"
        );
    }
}
