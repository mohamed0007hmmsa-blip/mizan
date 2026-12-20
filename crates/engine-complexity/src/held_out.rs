//! Held-out measurement: make premise X a MEASURED number.
//! Faithful port of `engine/held_out.py` (see that module's
//! docstring for the full rationale; the binding decisions
//! preserved here):
//!
//! * A task SCHEMA is (shape family, rule kinds, symbol
//!   alphabet, colour alphabet); families are schema-disjoint
//!   when EVERY issued/held-out pair is disjoint, checked on
//!   the ACTUAL tasks.
//! * `measure_held_out` reports issued/held-out verdict-sums,
//!   measured_spec = issued - held-out, audit_gain_total =
//!   SUM of per-task audit gains over the issued family (the
//!   single aggregation in `audit::family_audit_gain`), and
//!   `x_holds` = schema-disjoint AND `0 <= spec <= gain_total`. X is measured,
//!   never assumed. hH (held-out total = latent L) stays an
//!   explicit named premise; nothing here proves it.
//! * Equal family lengths are ENFORCED (the Lean
//!   biconditional needs `hlen`); rule-free tasks are
//!   rejected/discarded (empty schema is "disjoint" with
//!   everything -- degenerate).
//! * Repeated exams measure fluctuation: per-exam totals,
//!   mean, population variance, standard error, and the
//!   Chebyshev `luck_bound` -- a VARIANCE statistic, not a
//!   measured luck bound (no luck list, hInd not discharged;
//!   a zero bound states zero variance, not zero luck).
//!   n = 1 degenerates honestly (None bounds, not a
//!   fluctuation measurement).
//!
//! Families are generated with the legacy
//! `drawing::generate_task` (now ported); the `*_with`
//! variants carry the same construction (seed derivation,
//! disjointness checks, attempt budget) with the generator
//! supplied by the caller.

use engine_audit::audit::family_audit_gain;
use engine_core::blocks::Drawing;
use engine_core::program::Task;
use engine_core::pyrng::PyRandom;
use engine_generation::drawing::{fresh_seed, generate_task, GenerateOptions};
use engine_verify::verify::verify_drawing;
use std::cmp::Ordering;
use std::collections::BTreeSet;

/// A generation specification (Python dict): the issued /
/// held-out family specs below, or a caller's own.
#[derive(Clone, Debug, PartialEq)]
pub struct FamilySpec {
    /// Grid width in cells.
    pub width: usize,
    /// Grid height in cells.
    pub height: usize,
    /// Shape kind tag.
    pub shape_kind: String,
    /// Rule kinds.
    pub rule_kinds: Vec<String>,
    /// Number of rules.
    pub n_rules: usize,
    /// Symbol mode (constrained/unconstrained).
    pub symbol_mode: String,
    /// Colours.
    pub colors: Vec<String>,
    /// Symbols.
    pub symbols: Vec<String>,
}

/// Issued family: 3x3 cross, count/percentage, red/blue, -/*.
pub fn issued_family_spec() -> FamilySpec {
    FamilySpec {
        width: 3,
        height: 3,
        shape_kind: "cross".to_string(),
        rule_kinds: vec!["count".to_string(), "percentage".to_string()],
        n_rules: 2,
        symbol_mode: "constrained".to_string(),
        colors: vec!["red".to_string(), "blue".to_string()],
        symbols: vec!["-".to_string(), "*".to_string()],
    }
}

/// Held-out family: 5x5 solid rectangle, tiling/equal-division
/// (equal division is the non-vacuous anchor: the empty
/// drawing fails it), green/yellow, #/+.
pub fn held_out_family_spec() -> FamilySpec {
    FamilySpec {
        width: 5,
        height: 5,
        shape_kind: "rectangle_solid".to_string(),
        rule_kinds: vec!["tiling".to_string(), "equal_division".to_string()],
        n_rules: 2,
        symbol_mode: "constrained".to_string(),
        colors: vec!["green".to_string(), "yellow".to_string()],
        symbols: vec!["#".to_string(), "+".to_string()],
    }
}

/// A task's schema: (shape family, rule kinds, symbol
/// alphabet, colour alphabet) as sets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskSchema {
    /// Shape kind tag.
    pub shape_kind: String,
    /// Rule kinds.
    pub rule_kinds: BTreeSet<String>,
    /// Symbols.
    pub symbols: BTreeSet<String>,
    /// Colours.
    pub colors: BTreeSet<String>,
}

/// Task schema.
pub fn task_schema(task: &Task) -> TaskSchema {
    TaskSchema {
        shape_kind: task.shape_kind.clone(),
        rule_kinds: task.rules.iter().map(|r| r.kind.clone()).collect(),
        symbols: task.allowed_symbols.iter().cloned().collect(),
        colors: task.allowed_colors.iter().cloned().collect(),
    }
}

/// True iff two schemas are disjoint: different shape
/// families, disjoint rule-kind sets, disjoint symbol
/// alphabets, disjoint colour alphabets. Every component must
/// be non-empty on both sides: an empty component is corrupt
/// evidence, not "disjoint with everything" (2026-12-20
/// adversarial audit).
pub fn schemas_disjoint(a: &TaskSchema, b: &TaskSchema) -> bool {
    let complete = |s: &TaskSchema| {
        !s.shape_kind.is_empty()
            && !s.rule_kinds.is_empty()
            && !s.symbols.is_empty()
            && !s.colors.is_empty()
    };
    complete(a)
        && complete(b)
        && a.shape_kind != b.shape_kind
        && a.rule_kinds.is_disjoint(&b.rule_kinds)
        && a.symbols.is_disjoint(&b.symbols)
        && a.colors.is_disjoint(&b.colors)
}

/// True iff both families are non-empty and EVERY
/// issued/held-out pair is schema-disjoint. An empty family is
/// no evidence and never a vacuous pass.
pub fn families_schema_disjoint(issued: &[Task], held_out: &[Task]) -> bool {
    if issued.is_empty() || held_out.is_empty() {
        return false;
    }
    let issued_schemas: Vec<TaskSchema> = issued.iter().map(task_schema).collect();
    let held_schemas: Vec<TaskSchema> = held_out.iter().map(task_schema).collect();
    issued_schemas
        .iter()
        .all(|a| held_schemas.iter().all(|b| schemas_disjoint(a, b)))
}

fn family_schema(spec: &FamilySpec) -> TaskSchema {
    TaskSchema {
        shape_kind: spec.shape_kind.clone(),
        rule_kinds: spec.rule_kinds.iter().cloned().collect(),
        symbols: spec.symbols.iter().cloned().collect(),
        colors: spec.colors.iter().cloned().collect(),
    }
}

/// Options for building a held-out pair (Python kwargs).
#[derive(Clone, Debug)]
pub struct BuildOptions {
    /// Number of issued tasks.
    pub n_issued: i64,
    /// Number of held-out tasks.
    pub n_held_out: i64,
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: Option<i64>,
    /// Maximum generation attempts.
    pub max_attempts: i64,
    /// Whether the uniqueness loop runs.
    pub unique_loop: bool,
    /// Issued specification.
    pub issued_spec: Option<FamilySpec>,
    /// Held-out specification.
    pub held_out_spec: Option<FamilySpec>,
}

impl Default for BuildOptions {
    fn default() -> Self {
        BuildOptions {
            n_issued: 2,
            n_held_out: 2,
            seed: None,
            max_attempts: 40,
            unique_loop: false,
            issued_spec: None,
            held_out_spec: None,
        }
    }
}

fn validate_build_sizes(opts: &BuildOptions) -> Result<(), String> {
    if opts.n_issued < 1 || opts.n_held_out < 1 {
        return Err(format!(
            "families must be non-empty: n_issued={}, n_held_out={}",
            opts.n_issued, opts.n_held_out
        ));
    }
    if opts.n_issued != opts.n_held_out {
        return Err(format!(
            "families must have equal lengths (Round 7, §R30: \
             the Lean biconditional needs hlen): \
             n_issued={}, n_held_out={}",
            opts.n_issued, opts.n_held_out
        ));
    }
    Ok(())
}

/// Content identity of a task for duplicate-evidence checks:
/// shape, alphabets, rules with parameters, ideal rows.
/// Provenance (id/seed/text) is excluded, so the same task
/// reached twice is a duplicate.
fn task_content_identity(task: &Task) -> String {
    let mut rules: Vec<String> = task
        .rules
        .iter()
        .map(|r| {
            let params: Vec<String> = r.params.iter().map(|(k, v)| format!("{k}={v}")).collect();
            format!("{}({})", r.kind, params.join(","))
        })
        .collect();
    rules.sort();
    format!(
        "{}|{}x{}|sym={}|col={}|rules={}|ideal={}",
        task.shape_kind,
        task.width,
        task.height,
        task.allowed_symbols.join(","),
        task.allowed_colors.join(","),
        rules.join(";"),
        task.ideal.rows_as_text().join("/")
    )
}

/// A candidate/family task is usable evidence only with a
/// shape, non-empty alphabets, and rules that pass the checked
/// constructor (hand-built corrupt rules are refused, never
/// scored).
fn task_evidence_valid(task: &Task) -> bool {
    !task.shape_kind.is_empty()
        && task.width > 0
        && task.height > 0
        && !task.allowed_symbols.is_empty()
        && !task.allowed_colors.is_empty()
        && !task.rules.is_empty()
        && task
            .rules
            .iter()
            .all(|r| engine_core::program::Rule::try_new(r.kind.clone(), r.params.clone()).is_ok())
}

/// Build a schema-disjoint pair with the task generator
/// supplied. `generate(seed, unique_loop, spec)` mirrors
/// Python `generate_task(seed=rng.randrange(2**31),
/// unique_loop=..., **spec)`. Every candidate is CHECKED for
/// disjointness before acceptance; rule-free candidates are
/// discarded; exceeding `max_attempts` raises (Err) -- never
/// a silently non-disjoint family. `seed=None` draws fresh
/// random seeds, as Python does.
pub fn build_held_out_pair_with<F>(
    opts: &BuildOptions,
    mut generate: F,
) -> Result<(Vec<Task>, Vec<Task>), String>
where
    F: FnMut(u64, bool, &FamilySpec) -> Result<Task, String>,
{
    validate_build_sizes(opts)?;
    let issued_spec = opts.issued_spec.clone().unwrap_or_else(issued_family_spec);
    let held_out_spec = opts
        .held_out_spec
        .clone()
        .unwrap_or_else(held_out_family_spec);
    let mut rng = match opts.seed {
        Some(seed) => PyRandom::seed_i128(seed as i128),
        None => PyRandom::new(fresh_seed()),
    };
    let held_spec_schema = family_schema(&held_out_spec);

    let mut issued: Vec<Task> = Vec::new();
    let mut attempts = 0i64;
    while (issued.len() as i64) < opts.n_issued {
        attempts += 1;
        if attempts > opts.max_attempts {
            return Err(format!(
                "could not build {} issued tasks \
                 schema-disjoint from the held-out specification \
                 within {} attempts (got {}); the generator's repair rules \
                 may be leaking held-out schema components",
                opts.n_issued,
                opts.max_attempts,
                issued.len()
            ));
        }
        let candidate = generate(
            rng.randrange(1 << 31) as u64,
            opts.unique_loop,
            &issued_spec,
        )?;
        if !task_evidence_valid(&candidate)
            || issued
                .iter()
                .any(|t| task_content_identity(t) == task_content_identity(&candidate))
        {
            continue;
        }
        if schemas_disjoint(&task_schema(&candidate), &held_spec_schema) {
            issued.push(candidate);
        }
    }

    let mut held_out: Vec<Task> = Vec::new();
    let mut attempts = 0i64;
    while (held_out.len() as i64) < opts.n_held_out {
        attempts += 1;
        if attempts > opts.max_attempts {
            return Err(format!(
                "could not build {} held-out tasks \
                 schema-disjoint from the issued family within \
                 {} attempts (got {}); the generator's repair rules \
                 may be leaking issued schema components",
                opts.n_held_out,
                opts.max_attempts,
                held_out.len()
            ));
        }
        let candidate = generate(
            rng.randrange(1 << 31) as u64,
            opts.unique_loop,
            &held_out_spec,
        )?;
        if !task_evidence_valid(&candidate)
            || held_out
                .iter()
                .any(|t| task_content_identity(t) == task_content_identity(&candidate))
        {
            continue;
        }
        if issued
            .iter()
            .all(|t| schemas_disjoint(&task_schema(&candidate), &task_schema(t)))
        {
            held_out.push(candidate);
        }
    }
    Ok((issued, held_out))
}

/// The `generate_task` call for one family candidate:
/// Python `generate_task(seed=..., unique_loop=..., **spec)`.
fn generate_from_spec(seed: u64, unique_loop: bool, spec: &FamilySpec) -> Result<Task, String> {
    generate_task(&GenerateOptions {
        seed: Some(seed),
        width: Some(spec.width as i64),
        height: Some(spec.height as i64),
        shape_kind: Some(spec.shape_kind.clone()),
        rule_kinds: Some(spec.rule_kinds.clone()),
        n_rules: Some(spec.n_rules as i64),
        symbol_mode: Some(spec.symbol_mode.clone()),
        colors: Some(spec.colors.clone()),
        symbols: Some(spec.symbols.clone()),
        unique_loop,
        ..GenerateOptions::default()
    })
}

/// Build a schema-disjoint (issued, held-out) pair (Python
/// `build_held_out_pair`).
pub fn build_held_out_pair(opts: &BuildOptions) -> Result<(Vec<Task>, Vec<Task>), String> {
    build_held_out_pair_with(opts, generate_from_spec)
}

// ---------------------------------------------------------------------------
// Measuring a solver on both families
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
/// Held out measurement record (see the module documentation).
pub struct HeldOutMeasurement {
    /// Issued total.
    pub issued_total: f64,
    /// Held-out total.
    pub held_out_total: f64,
    /// Measured specification (issued minus held-out).
    pub measured_spec: f64,
    /// Total audit gain.
    pub audit_gain_total: f64,
    /// Whether premise X holds (0 <= spec <= gain).
    pub x_holds: bool,
    /// Whether the schemas are disjoint.
    pub schema_disjoint: bool,
    /// Issued count.
    pub issued_n: usize,
    /// Held-out count.
    pub held_out_n: usize,
    /// Issued scores.
    pub issued_scores: Vec<f64>,
    /// Held-out scores.
    pub held_out_scores: Vec<f64>,
    /// Errors found.
    pub errors: Vec<String>,
}

/// JSON number rendering: finite values keep their exact
/// `Display` form; non-finite renders `null`, never bare
/// `NaN`/`inf` (invalid JSON).
fn json_f64(x: f64) -> String {
    if x.is_finite() {
        format!("{x}")
    } else {
        "null".to_string()
    }
}
fn json_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) => json_f64(x),
        None => "null".to_string(),
    }
}

impl HeldOutMeasurement {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let scores = |v: &[f64]| -> String {
            v.iter()
                .map(|s| json_f64(*s))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let errors: Vec<String> = self
            .errors
            .iter()
            .map(|e| engine_core::json_str(e))
            .collect();
        format!(
            "{{\"issued_total\": {}, \"held_out_total\": {}, \
             \"measured_spec\": {}, \"audit_gain_total\": {}, \
             \"x_holds\": {}, \"schema_disjoint\": {}, \
             \"issued_n\": {}, \"held_out_n\": {}, \
             \"issued_scores\": [{}], \"held_out_scores\": [{}], \
             \"errors\": [{}]}}",
            json_f64(self.issued_total),
            json_f64(self.held_out_total),
            json_f64(self.measured_spec),
            json_f64(self.audit_gain_total),
            self.x_holds,
            self.schema_disjoint,
            self.issued_n,
            self.held_out_n,
            scores(&self.issued_scores),
            scores(&self.held_out_scores),
            errors.join(", ")
        )
    }
}

/// Run `solver` (task -> Drawing, or Err for a solver failure,
/// recorded in `errors` and scored 0.0 -- never faked) on both
/// families and measure premise X. Raises (Err) for empty or
/// unequal-length families and for any rule-free task.
pub fn measure_held_out<F>(
    mut solver: F,
    issued: &[Task],
    held_out: &[Task],
) -> Result<HeldOutMeasurement, String>
where
    F: FnMut(&Task) -> Result<Drawing, String>,
{
    if issued.is_empty() || held_out.is_empty() {
        return Err(format!(
            "held-out measurement needs non-empty families: \
             issued={}, held_out={}",
            issued.len(),
            held_out.len()
        ));
    }
    if issued.len() != held_out.len() {
        return Err(format!(
            "held-out measurement needs equal-length families \
             (Round 7, §R30: the Lean biconditional needs hlen): \
             issued={}, held_out={}",
            issued.len(),
            held_out.len()
        ));
    }
    if issued
        .iter()
        .chain(held_out.iter())
        .any(|t| !task_evidence_valid(t))
    {
        return Err("held-out measurement rejects rule-free or corrupt tasks \
             (Round 7, §R30: a task with no rules has empty \
             schema and is 'disjoint' with everything)"
            .to_string());
    }
    // Duplicate task content inside one family is duplicate
    // evidence: refused, never double-counted.
    for family in [issued, held_out] {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        if family
            .iter()
            .any(|t| !seen.insert(task_content_identity(t)))
        {
            return Err(
                "held-out measurement rejects duplicate task content within a family".to_string(),
            );
        }
    }

    let mut run = |tasks: &[Task]| -> (Vec<f64>, Vec<String>) {
        let mut scores = Vec::new();
        let mut errors = Vec::new();
        for task in tasks {
            match solver(task) {
                Ok(drawing) => scores.push(verify_drawing(task, &drawing).verdict),
                Err(exc) => {
                    // Python records f"{task_id}: {type}: {exc}";
                    // the Rust solver's Err string carries the
                    // type+message as the caller formatted it.
                    errors.push(format!("{}: {}", task.task_id, exc));
                    scores.push(0.0);
                }
            }
        }
        (scores, errors)
    };
    let (issued_scores, issued_errors) = run(issued);
    let (held_scores, held_errors) = run(held_out);
    let issued_total: f64 = issued_scores.iter().sum();
    let held_total: f64 = held_scores.iter().sum();
    let spec = issued_total - held_total;
    let gain_total = family_audit_gain(issued);
    if !gain_total.is_finite() || !spec.is_finite() {
        return Err(format!(
            "held-out measurement produced non-finite totals: spec={spec}, gain={gain_total}"
        ));
    }
    let schema_disjoint = families_schema_disjoint(issued, held_out);
    Ok(HeldOutMeasurement {
        issued_total,
        held_out_total: held_total,
        measured_spec: spec,
        audit_gain_total: gain_total,
        // X is a claim about a schema-disjoint pair: without
        // disjointness it does not hold, whatever the totals say.
        x_holds: schema_disjoint && 0.0 <= spec && spec <= gain_total,
        schema_disjoint,
        issued_n: issued.len(),
        held_out_n: held_out.len(),
        issued_scores,
        held_out_scores: held_scores,
        errors: [issued_errors, held_errors].concat(),
    })
}

/// Build a pair (with generator supplied) and measure.
pub fn measure_held_out_pair_with<F, G>(
    solver: F,
    opts: &BuildOptions,
    generate: G,
) -> Result<(HeldOutMeasurement, Vec<Task>, Vec<Task>), String>
where
    F: FnMut(&Task) -> Result<Drawing, String>,
    G: FnMut(u64, bool, &FamilySpec) -> Result<Task, String>,
{
    let (issued, held_out) = build_held_out_pair_with(opts, generate)?;
    let measurement = measure_held_out(solver, &issued, &held_out)?;
    Ok((measurement, issued, held_out))
}

/// Build a pair and measure (Python `measure_held_out_pair`).
pub fn measure_held_out_pair<F>(
    solver: F,
    opts: &BuildOptions,
) -> Result<(HeldOutMeasurement, Vec<Task>, Vec<Task>), String>
where
    F: FnMut(&Task) -> Result<Drawing, String>,
{
    measure_held_out_pair_with(solver, opts, generate_from_spec)
}

// ---------------------------------------------------------------------------
// Repeated exams: fluctuation as a MEASURED number
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq)]
/// Repeated exam stats record (see the module documentation).
pub struct RepeatedExamStats {
    /// Count n.
    pub n: usize,
    /// Mean value.
    pub mean: f64,
    /// Population variance.
    pub variance: f64,
    /// Standard error.
    pub std_error: Option<f64>,
    /// Chebyshev luck bound (variance statistic), when defined.
    pub luck_bound: Option<f64>,
}

impl RepeatedExamStats {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let opt = json_opt_f64;
        format!(
            "{{\"n\": {}, \"mean\": {}, \"variance\": {}, \
             \"std_error\": {}, \"luck_bound\": {}}}",
            self.n,
            json_f64(self.mean),
            json_f64(self.variance),
            opt(self.std_error),
            opt(self.luck_bound)
        )
    }
}

/// Pure statistics of per-exam held-out totals: mean,
/// population variance, std_error = sqrt(var/n), luck_bound =
/// var/(n*delta^2) -- a VARIANCE statistic, not a measured
/// luck bound. Fewer than 2 exams: std_error/luck_bound None.
pub fn repeated_exam_stats(totals: &[f64], delta: f64) -> Result<RepeatedExamStats, String> {
    let n = totals.len();
    if n == 0 {
        return Err("repeated-exam statistics need at least one exam".to_string());
    }
    if delta.partial_cmp(&0.0) != Some(Ordering::Greater) || !delta.is_finite() {
        return Err(format!(
            "luck-bound deviation threshold must be positive and finite: delta={}",
            py_float_repr(delta)
        ));
    }
    if totals.iter().any(|v| !v.is_finite()) {
        return Err("repeated-exam totals must all be finite".to_string());
    }
    let mean: f64 = totals.iter().sum::<f64>() / n as f64;
    let variance: f64 = totals.iter().map(|v| (v - mean).powi(2)).sum::<f64>() / n as f64;
    if !mean.is_finite() || !variance.is_finite() {
        return Err("repeated-exam statistics overflowed to a non-finite value".to_string());
    }
    let (std_error, luck_bound) = if n < 2 {
        (None, None)
    } else {
        (
            Some((variance / n as f64).sqrt()),
            Some(variance / (n as f64 * delta.powi(2))),
        )
    };
    Ok(RepeatedExamStats {
        n,
        mean,
        variance,
        std_error,
        luck_bound,
    })
}

/// Python `repr(float)` for the values error messages carry
/// (integral floats print as `1.0`, not `1`).
pub(crate) fn py_float_repr(x: f64) -> String {
    if x == x.trunc() && x.is_finite() && x.abs() < 1e16 {
        format!("{x:.1}")
    } else {
        format!("{x}")
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Repeated held out measurement record (see the module documentation).
pub struct RepeatedHeldOutMeasurement {
    /// Count n.
    pub n: usize,
    /// Seeds.
    pub seeds: Vec<u64>,
    /// Exam totals.
    pub exams: Vec<HeldOutMeasurement>,
    /// Held-out totals.
    pub held_out_totals: Vec<f64>,
    /// Issued totals.
    pub issued_totals: Vec<f64>,
    /// Mean held-out score.
    pub mean_held_out: f64,
    /// Held-out variance.
    pub variance_held_out: f64,
    /// Held-out standard error.
    pub std_error_held_out: Option<f64>,
    /// Deviation threshold.
    pub delta: f64,
    /// Chebyshev luck bound (variance statistic), when defined.
    pub luck_bound: Option<f64>,
    /// Whether fluctuation was measured (at least 2 exams).
    pub fluctuation_measured: bool,
}

impl RepeatedHeldOutMeasurement {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let opt = json_opt_f64;
        let seeds: Vec<String> = self.seeds.iter().map(|s| s.to_string()).collect();
        let exams: Vec<String> = self.exams.iter().map(|e| e.to_json()).collect();
        let totals = |v: &[f64]| -> String {
            v.iter()
                .map(|s| json_f64(*s))
                .collect::<Vec<_>>()
                .join(", ")
        };
        format!(
            "{{\"n\": {}, \"seeds\": [{}], \"exams\": [{}], \
             \"held_out_totals\": [{}], \"issued_totals\": [{}], \
             \"mean_held_out\": {}, \"variance_held_out\": {}, \
             \"std_error_held_out\": {}, \"delta\": {}, \
             \"luck_bound\": {}, \"fluctuation_measured\": {}}}",
            self.n,
            seeds.join(", "),
            exams.join(", "),
            totals(&self.held_out_totals),
            totals(&self.issued_totals),
            json_f64(self.mean_held_out),
            json_f64(self.variance_held_out),
            opt(self.std_error_held_out),
            json_f64(self.delta),
            opt(self.luck_bound),
            self.fluctuation_measured
        )
    }
}

/// Options for repeated exams (Python kwargs).
#[derive(Clone, Debug)]
pub struct RepeatedOptions {
    /// Count n.
    pub n: i64,
    /// Number of issued tasks.
    pub n_issued: i64,
    /// Number of held-out tasks.
    pub n_held_out: i64,
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: Option<i64>,
    /// Deviation threshold.
    pub delta: f64,
    /// Maximum generation attempts.
    pub max_attempts: i64,
    /// Whether the uniqueness loop runs.
    pub unique_loop: bool,
}

impl Default for RepeatedOptions {
    fn default() -> Self {
        RepeatedOptions {
            n: 5,
            n_issued: 2,
            n_held_out: 2,
            seed: None,
            delta: 1.0,
            max_attempts: 40,
            unique_loop: false,
        }
    }
}

fn validate_repeated(opts: &RepeatedOptions) -> Result<(), String> {
    if opts.n < 1 {
        return Err(format!(
            "repeated exams need at least one exam: n={}",
            opts.n
        ));
    }
    if opts.delta.partial_cmp(&0.0) != Some(Ordering::Greater) || !opts.delta.is_finite() {
        return Err(format!(
            "luck-bound deviation threshold must be positive and finite: delta={}",
            py_float_repr(opts.delta)
        ));
    }
    Ok(())
}

/// Repeated exams with the generator supplied: n fresh pairs
/// from distinct seeds drawn from one seeded stream (Python
/// order exactly), each measured, fluctuation statistics over
/// the held-out totals.
pub fn measure_held_out_repeated_with<F, G>(
    mut solver: F,
    opts: &RepeatedOptions,
    mut generate: G,
) -> Result<RepeatedHeldOutMeasurement, String>
where
    F: FnMut(&Task) -> Result<Drawing, String>,
    G: FnMut(u64, bool, &FamilySpec) -> Result<Task, String>,
{
    validate_repeated(opts)?;
    let mut rng = match opts.seed {
        Some(seed) => PyRandom::seed_i128(seed as i128),
        None => PyRandom::new(fresh_seed()),
    };
    let mut seeds: Vec<u64> = Vec::new();
    let mut seen: BTreeSet<u64> = BTreeSet::new();
    while (seeds.len() as i64) < opts.n {
        let candidate = rng.randrange(1 << 31) as u64;
        if seen.insert(candidate) {
            seeds.push(candidate);
        }
    }
    let mut exams: Vec<HeldOutMeasurement> = Vec::new();
    for &exam_seed in &seeds {
        let build_opts = BuildOptions {
            n_issued: opts.n_issued,
            n_held_out: opts.n_held_out,
            seed: Some(exam_seed as i64),
            max_attempts: opts.max_attempts,
            unique_loop: opts.unique_loop,
            issued_spec: None,
            held_out_spec: None,
        };
        let (issued, held_out) = build_held_out_pair_with(&build_opts, &mut generate)?;
        exams.push(measure_held_out(&mut solver, &issued, &held_out)?);
    }
    let held_totals: Vec<f64> = exams.iter().map(|e| e.held_out_total).collect();
    let issued_totals: Vec<f64> = exams.iter().map(|e| e.issued_total).collect();
    let stats = repeated_exam_stats(&held_totals, opts.delta)?;
    Ok(RepeatedHeldOutMeasurement {
        n: opts.n as usize,
        seeds,
        exams,
        held_out_totals: held_totals,
        issued_totals,
        mean_held_out: stats.mean,
        variance_held_out: stats.variance,
        std_error_held_out: stats.std_error,
        delta: opts.delta,
        luck_bound: stats.luck_bound,
        fluctuation_measured: opts.n >= 2,
    })
}

/// Repeated exams (Python `measure_held_out_repeated`).
pub fn measure_held_out_repeated<F>(
    solver: F,
    opts: &RepeatedOptions,
) -> Result<RepeatedHeldOutMeasurement, String>
where
    F: FnMut(&Task) -> Result<Drawing, String>,
{
    measure_held_out_repeated_with(solver, opts, generate_from_spec)
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::blocks::Block;
    use engine_core::program::Rule;

    fn task(id: &str, shape: &str, colors: &[&str], symbols: &[&str], rules: Vec<Rule>) -> Task {
        let ideal = Drawing::from_cells(3, 3, [Block::new(0, 0, colors[0], symbols[0])]);
        Task::new(
            id,
            0,
            3,
            3,
            shape,
            "constrained",
            symbols.iter().map(|s| s.to_string()).collect(),
            colors.iter().map(|s| s.to_string()).collect(),
            rules,
            ideal,
        )
    }

    fn count_rule() -> Rule {
        Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "1"),
                ("op", "=="),
            ],
        )
    }

    #[test]
    fn schemas_disjoint_components() {
        let issued = task(
            "i",
            "cross",
            &["red", "blue"],
            &["-", "*"],
            vec![count_rule()],
        );
        let held = task(
            "h",
            "rectangle_solid",
            &["green", "yellow"],
            &["#", "+"],
            vec![Rule::from_pairs(
                "tiling",
                &[("period_x", "2"), ("period_y", "2")],
            )],
        );
        assert!(schemas_disjoint(&task_schema(&issued), &task_schema(&held)));
        assert!(families_schema_disjoint(
            std::slice::from_ref(&issued),
            &[held]
        ));
        assert!(!families_schema_disjoint(
            &[],
            std::slice::from_ref(&issued)
        ));
        // Same shape: not disjoint.
        let same = task("s", "cross", &["green"], &["#"], vec![count_rule()]);
        assert!(!schemas_disjoint(
            &task_schema(&issued),
            &task_schema(&same)
        ));
        // Specs are disjoint by construction.
        assert!(schemas_disjoint(
            &family_schema(&issued_family_spec()),
            &family_schema(&held_out_family_spec())
        ));
    }

    #[test]
    fn measure_ideal_solver_x_holds() {
        let issued = vec![task("i1", "cross", &["red"], &["*"], vec![count_rule()])];
        let held = vec![task(
            "h1",
            "rectangle_solid",
            &["green"],
            &["#"],
            vec![Rule::from_pairs(
                "tiling",
                &[("period_x", "3"), ("period_y", "3")],
            )],
        )];
        let m = measure_held_out(|t| Ok(t.ideal.clone()), &issued, &held).unwrap();
        assert_eq!(m.issued_total, 1.0);
        assert_eq!(m.held_out_total, 1.0);
        assert_eq!(m.measured_spec, 0.0);
        assert!(m.x_holds);
        assert!(m.schema_disjoint);
        // Solver failure recorded, scored 0.
        let m =
            measure_held_out(|_| Err("RuntimeError: boom".to_string()), &issued, &held).unwrap();
        assert_eq!(m.issued_total, 0.0);
        assert_eq!(m.errors.len(), 2);
        assert!(m.errors[0].contains("boom"));
        // Unequal / rule-free rejected.
        assert!(measure_held_out(|t| Ok(t.ideal.clone()), &issued, &[]).is_err());
        let rule_free = vec![task("r", "cross", &["red"], &["*"], vec![])];
        assert!(measure_held_out(|t| Ok(t.ideal.clone()), &rule_free, &held).is_err());
    }

    #[test]
    fn repeated_stats_and_degenerate_n1() {
        let stats = repeated_exam_stats(&[1.0, 2.0, 3.0], 1.0).unwrap();
        assert_eq!(stats.mean, 2.0);
        assert!((stats.variance - 2.0 / 3.0).abs() < 1e-15);
        let one = repeated_exam_stats(&[2.0], 1.0).unwrap();
        assert_eq!(one.variance, 0.0);
        assert_eq!(one.std_error, None);
        assert_eq!(one.luck_bound, None);
        assert!(repeated_exam_stats(&[], 1.0).is_err());
        assert!(repeated_exam_stats(&[1.0], 0.0).is_err());
        // Constant scorer: bound 0.0 is variance, not luck.
        let constant = repeated_exam_stats(&[2.0, 2.0, 2.0], 1.0).unwrap();
        assert_eq!(constant.luck_bound, Some(0.0));
    }

    #[test]
    fn build_validation_and_pair() {
        let opts = BuildOptions {
            n_issued: 3,
            ..BuildOptions::default()
        };
        assert!(build_held_out_pair(&opts)
            .unwrap_err()
            .contains("equal lengths"));
        // Real build, seeded: schema-disjoint by construction.
        let opts = BuildOptions {
            seed: Some(41),
            ..BuildOptions::default()
        };
        let (issued, held_out) = build_held_out_pair(&opts).unwrap();
        assert_eq!(issued.len(), 2);
        assert_eq!(held_out.len(), 2);
        assert!(families_schema_disjoint(&issued, &held_out));
        assert!(issued
            .iter()
            .chain(held_out.iter())
            .all(|t| !t.rules.is_empty()));
    }

    #[test]
    fn empty_or_degenerate_schemas_are_not_disjoint_evidence() {
        let issued = task("i", "cross", &["red"], &["*"], vec![count_rule()]);
        // Empty family: no evidence, not a vacuous pass.
        assert!(!families_schema_disjoint(
            &[],
            std::slice::from_ref(&issued)
        ));
        assert!(!families_schema_disjoint(
            std::slice::from_ref(&issued),
            &[]
        ));
        assert!(!families_schema_disjoint(&[], &[]));
        // Empty alphabets are corrupt, not "disjoint with everything".
        let mut a = task_schema(&issued);
        let mut b = task_schema(&issued);
        a.shape_kind = "cross".into();
        b.shape_kind = "rectangle_solid".into();
        a.rule_kinds = ["count".to_string()].into_iter().collect();
        b.rule_kinds = ["tiling".to_string()].into_iter().collect();
        a.symbols.clear();
        b.symbols.clear();
        a.colors.clear();
        b.colors.clear();
        assert!(!schemas_disjoint(&a, &b));
    }

    #[test]
    fn nonfinite_exam_stats_are_errors_not_zero_bounds() {
        assert!(repeated_exam_stats(&[f64::NAN, 1.0], 1.0).is_err());
        assert!(repeated_exam_stats(&[f64::INFINITY, 1.0], 1.0).is_err());
        // delta=inf used to report luck_bound exactly 0.0.
        assert!(repeated_exam_stats(&[1.0, 2.0], f64::INFINITY).is_err());
        assert!(repeated_exam_stats(&[1.0, 2.0], f64::NAN).is_err());
        // Finite inputs whose variance overflows are refused too.
        assert!(repeated_exam_stats(&[1e308, -1e308], 1.0).is_err());
    }

    #[test]
    fn x_holds_requires_disjointness_and_distinct_tasks() {
        // Same schema both sides: spec 0 <= gain, but X must not
        // hold without schema disjointness.
        let issued = vec![task("i1", "cross", &["red"], &["*"], vec![count_rule()])];
        let held = vec![task("h1", "cross", &["red"], &["*"], vec![count_rule()])];
        let m = measure_held_out(|t| Ok(t.ideal.clone()), &issued, &held).unwrap();
        assert!(!m.schema_disjoint);
        assert!(!m.x_holds);
        // The same task content twice in one family is duplicate
        // evidence, refused rather than double-counted.
        let dup = vec![
            task("i1", "cross", &["red"], &["*"], vec![count_rule()]),
            task("i2", "cross", &["red"], &["*"], vec![count_rule()]),
        ];
        let held2 = vec![
            task(
                "h1",
                "rectangle_solid",
                &["green"],
                &["#"],
                vec![Rule::from_pairs(
                    "tiling",
                    &[("period_x", "3"), ("period_y", "3")],
                )],
            ),
            task(
                "h2",
                "rectangle_solid",
                &["yellow"],
                &["+"],
                vec![Rule::from_pairs(
                    "tiling",
                    &[("period_x", "2"), ("period_y", "2")],
                )],
            ),
        ];
        assert!(measure_held_out(|t| Ok(t.ideal.clone()), &dup, &held2).is_err());
    }

    fn fnv_20261220(s: &str) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for b in s.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h
    }
    fn bare_nonfinite_20261220(s: &str) -> bool {
        s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'))
            .any(|t| t == "NaN" || t == "inf" || t == "-inf")
    }

    fn held_fixture_20261220() -> HeldOutMeasurement {
        HeldOutMeasurement {
            issued_total: 3.5,
            held_out_total: 2.5,
            measured_spec: 1.0,
            audit_gain_total: 1.5,
            x_holds: true,
            schema_disjoint: true,
            issued_n: 4,
            held_out_n: 4,
            issued_scores: vec![1.0, 0.5],
            held_out_scores: vec![0.5, 0.0],
            errors: vec![],
        }
    }
    #[test]
    fn valid_output_fingerprint_20261220() {
        let s = format!(
            "{}{}{}",
            held_fixture_20261220().to_json(),
            RepeatedExamStats {
                n: 3,
                mean: 2.5,
                variance: 0.25,
                std_error: Some(0.28867513459481287),
                luck_bound: Some(0.08333333333333333)
            }
            .to_json(),
            RepeatedHeldOutMeasurement {
                n: 1,
                seeds: vec![7],
                exams: vec![held_fixture_20261220()],
                held_out_totals: vec![2.5],
                issued_totals: vec![3.5],
                mean_held_out: 2.5,
                variance_held_out: 0.0,
                std_error_held_out: None,
                delta: 1.0,
                luck_bound: None,
                fluctuation_measured: false
            }
            .to_json()
        );
        assert_eq!(
            (s.len(), fnv_20261220(&s)),
            (796, 7148874010806059046),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_json_renders_null_20261220() {
        let mut m = held_fixture_20261220();
        m.issued_total = f64::NAN;
        m.measured_spec = f64::INFINITY;
        m.issued_scores = vec![f64::NAN, 1.0];
        m.held_out_scores = vec![f64::NEG_INFINITY];
        let s = m.to_json();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("\"issued_total\": null"), "{s}");
        assert!(s.contains("\"issued_scores\": [null, 1]"), "{s}");
        let s = RepeatedExamStats {
            n: 2,
            mean: f64::NAN,
            variance: f64::INFINITY,
            std_error: Some(f64::NAN),
            luck_bound: Some(f64::INFINITY),
        }
        .to_json();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("\"mean\": null"), "{s}");
        let s = RepeatedHeldOutMeasurement {
            n: 1,
            seeds: vec![7],
            exams: vec![m],
            held_out_totals: vec![f64::NAN],
            issued_totals: vec![f64::INFINITY],
            mean_held_out: f64::NAN,
            variance_held_out: f64::INFINITY,
            std_error_held_out: Some(f64::NAN),
            delta: f64::INFINITY,
            luck_bound: Some(f64::NEG_INFINITY),
            fluctuation_measured: false,
        }
        .to_json();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("\"delta\": null"), "{s}");
    }
}
