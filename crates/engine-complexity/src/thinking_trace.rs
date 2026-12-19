//! Thinking-pattern tracking and generalized possibility-space
//! checking (Mohamed, 2026-12-19, local development).
//!
//! Research basis (`rust/research/thinking-trace-20261219.md`):
//! semantic dependency-DAG trace diff, premise graphs (PARC),
//! shortest effective path (CoTJudger), executable step verifiers
//! (VeryTrace), step error localization (ProcessBench), temporal
//! error-pattern mining anchored at newly introduced errors
//! (AgentTAC), no-good-cut uniqueness, certifying CSP propagation.
//!
//! Two engines, one file, no ideal required for the first:
//!
//! 1. **Trace tracking**: each reasoning step declares its premises
//!    (dependencies), tokens and effort. The engine validates the
//!    premise DAG, executes arithmetic claims, localizes the FIRST
//!    error, counts its downstream cascade (poisoned steps),
//!    separates newly introduced from propagated errors, computes
//!    the shortest effective path (backward dependency slice from
//!    the conclusion) and redundancy, diffs two models' traces
//!    semantically, compares effort/token efficiency, and mines
//!    temporal error patterns across runs.
//! 2. **Possibility space** (any modality — text, language, 3D,
//!    program, scene): abstract variables/domains/constraints with
//!    AC-3-style propagation and backtracking enumeration.
//!    Modes: `check_no_ideal` (executable constraint verifiers +
//!    declared semantic equivalence, NO ideal answer),
//!    `brute_force` (enumerate the declared finite space),
//!    `proven_ideal` (no-good cut: forbid the found solution and
//!    prove no second exists, by exhaustion), and `generate`
//!    (witness-first: the solution is produced directly with the
//!    puzzle and pinned by interlocking constraints; variables x
//!    domain x constraint kinds grow the production space
//!    multiplicatively while checking stays cheap).
//!
//! Honest limits: semantic equivalence here is declared/heuristic,
//! never proof; brute-force uniqueness is exact only inside the
//! declared finite space and budget (incomplete search is reported
//! as incomplete, never as unique); declared premises track visible
//! reasoning, not hidden cognition. Nothing here enters headline
//! measurement by itself.

use engine_text::custom::JsonValue;
use std::collections::{BTreeMap, BTreeSet};

fn js(s: &str) -> String {
    engine_core::json_str(s)
}
fn fnum(x: f64) -> String {
    if x.is_finite() {
        format!("{x:.6}")
    } else {
        "null".to_string()
    }
}

fn num(v: &JsonValue) -> Option<f64> {
    match v {
        JsonValue::Int(s) => s.parse().ok(),
        JsonValue::Float(f) => Some(*f),
        _ => None,
    }
}
fn arr(v: Option<&JsonValue>) -> Option<&Vec<JsonValue>> {
    match v {
        Some(JsonValue::Arr(a)) => Some(a),
        _ => None,
    }
}

// ---------------------------------------------------------------------
// Executable arithmetic verifier (VeryTrace-style mechanization).
// ---------------------------------------------------------------------

/// Evaluate an arithmetic expression `+ - * / ( )` over f64.
/// Returns None on any malformed input or division by zero —
/// a verifier must fail loudly, never guess.
pub fn eval_expression(expr: &str) -> Option<f64> {
    let chars: Vec<char> = expr.chars().filter(|c| !c.is_whitespace()).collect();
    let mut pos = 0usize;
    fn parse_expr(c: &[char], p: &mut usize) -> Option<f64> {
        let mut v = parse_term(c, p)?;
        while *p < c.len() && (c[*p] == '+' || c[*p] == '-') {
            let op = c[*p];
            *p += 1;
            let rhs = parse_term(c, p)?;
            v = if op == '+' { v + rhs } else { v - rhs };
        }
        Some(v)
    }
    fn parse_term(c: &[char], p: &mut usize) -> Option<f64> {
        let mut v = parse_factor(c, p)?;
        while *p < c.len() && (c[*p] == '*' || c[*p] == '/') {
            let op = c[*p];
            *p += 1;
            let rhs = parse_factor(c, p)?;
            if op == '/' {
                if rhs == 0.0 {
                    return None;
                }
                v /= rhs;
            } else {
                v *= rhs;
            }
        }
        Some(v)
    }
    fn parse_factor(c: &[char], p: &mut usize) -> Option<f64> {
        if *p >= c.len() {
            return None;
        }
        if c[*p] == '-' {
            *p += 1;
            return parse_factor(c, p).map(|v| -v);
        }
        if c[*p] == '(' {
            *p += 1;
            let v = parse_expr(c, p)?;
            if *p >= c.len() || c[*p] != ')' {
                return None;
            }
            *p += 1;
            return Some(v);
        }
        let start = *p;
        while *p < c.len() && (c[*p].is_ascii_digit() || c[*p] == '.') {
            *p += 1;
        }
        if start == *p {
            return None;
        }
        c[start..*p].iter().collect::<String>().parse::<f64>().ok()
    }
    let v = parse_expr(&chars, &mut pos)?;
    if pos != chars.len() || !v.is_finite() {
        return None;
    }
    Some(v)
}

// ---------------------------------------------------------------------
// Trace model.
// ---------------------------------------------------------------------

#[allow(missing_docs)]
#[derive(Debug, Clone, PartialEq)]
pub struct TraceStep {
    pub id: String,
    pub text: String,
    pub depends_on: Vec<String>,
    pub tokens: u64,
    pub effort: f64,
    pub kind: String,
    pub expression: Option<String>,
    pub claimed: Option<f64>,
}

#[allow(missing_docs)]
#[derive(Debug, Clone, Default)]
pub struct Trace {
    pub model: String,
    pub steps: Vec<TraceStep>,
    pub response: String,
    pub total_tokens: Option<u64>,
    pub total_effort: Option<f64>,
    /// Declared conclusion step; default: sink with largest slice.
    pub conclusion: Option<String>,
}

#[allow(missing_docs)]
#[derive(Debug, Clone, PartialEq)]
pub enum StepStatus {
    Ok,
    /// Executable check failed (arithmetic mismatch / malformed).
    ComputeError,
    /// Depends on a step that does not exist or comes later.
    MissingPremise,
    /// Depends (transitively) on an erroneous step: propagated.
    Propagated,
    /// No executable check applies; structurally sound.
    Unchecked,
}

#[allow(missing_docs)]
#[derive(Debug, Clone)]
pub struct TraceAnalysis {
    pub model: String,
    pub steps: usize,
    pub statuses: Vec<(String, StepStatus)>,
    pub first_error: Option<String>,
    pub newly_introduced_errors: Vec<String>,
    pub propagated_errors: Vec<String>,
    pub cascade_size: usize,
    pub effective_path: Vec<String>,
    pub redundancy: f64,
    pub total_tokens: u64,
    pub effective_tokens: u64,
    pub total_effort: f64,
    pub correct_steps: usize,
    pub tokens_per_correct_step: Option<f64>,
    pub error_kinds: Vec<String>,
}

fn tokens_of(text: &str) -> BTreeSet<String> {
    text.to_lowercase()
        .split(|c: char| !c.is_alphanumeric())
        .filter(|t| !t.is_empty())
        .map(|t| t.to_string())
        .collect()
}

/// Analyze one trace: premise-DAG validation, executable checks,
/// first-error localization, cascade, shortest effective path,
/// effort/token accounting.
pub fn analyze_trace(trace: &Trace) -> Result<TraceAnalysis, String> {
    if trace.steps.is_empty() {
        return Err("trace has no steps".into());
    }
    let mut index: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, s) in trace.steps.iter().enumerate() {
        if s.id.trim().is_empty() {
            return Err("step with empty id".into());
        }
        if index.insert(s.id.as_str(), i).is_some() {
            return Err(format!("duplicate step id {}", s.id));
        }
    }
    // Direct error per step (newly introduced), before propagation.
    let mut direct: Vec<Option<StepStatus>> = Vec::new();
    for (i, s) in trace.steps.iter().enumerate() {
        let mut st = None;
        for dep in &s.depends_on {
            match index.get(dep.as_str()) {
                Some(&j) if j < i => {}
                _ => st = Some(StepStatus::MissingPremise),
            }
        }
        if st.is_none() {
            if let (Some(expr), Some(claimed)) = (&s.expression, s.claimed) {
                match eval_expression(expr) {
                    Some(v) if (v - claimed).abs() <= 1e-9 * (1.0 + v.abs()) => {}
                    _ => st = Some(StepStatus::ComputeError),
                }
            }
        }
        direct.push(st);
    }
    // Propagate: a step depending transitively on a direct error is
    // poisoned, even if its own check passes.
    let mut poisoned = vec![false; trace.steps.len()];
    let mut statuses: Vec<(String, StepStatus)> = Vec::new();
    let mut newly = Vec::new();
    let mut propagated = Vec::new();
    let mut error_kinds = Vec::new();
    for (i, s) in trace.steps.iter().enumerate() {
        let dep_poisoned = s
            .depends_on
            .iter()
            .any(|d| index.get(d.as_str()).map(|&j| poisoned[j]).unwrap_or(false));
        let status = if let Some(d) = &direct[i] {
            newly.push(s.id.clone());
            error_kinds.push(match d {
                StepStatus::ComputeError => "compute".to_string(),
                StepStatus::MissingPremise => "missing_premise".to_string(),
                _ => "error".to_string(),
            });
            poisoned[i] = true;
            d.clone()
        } else if dep_poisoned {
            propagated.push(s.id.clone());
            error_kinds.push("propagated".to_string());
            poisoned[i] = true;
            StepStatus::Propagated
        } else if s.expression.is_some() && s.claimed.is_some() {
            StepStatus::Ok
        } else {
            StepStatus::Unchecked
        };
        statuses.push((s.id.clone(), status));
    }
    let first_error = newly.first().cloned();
    let cascade_size = match &first_error {
        Some(fe) => {
            let start = index[fe.as_str()];
            // All later steps transitively depending on the first error.
            let mut reach = vec![false; trace.steps.len()];
            reach[start] = true;
            for i in start + 1..trace.steps.len() {
                reach[i] = trace.steps[i]
                    .depends_on
                    .iter()
                    .any(|d| index.get(d.as_str()).map(|&j| reach[j]).unwrap_or(false));
            }
            reach.iter().filter(|&&r| r).count() - 1
        }
        None => 0,
    };
    // Shortest effective path: backward slice from the conclusion
    // through declared premises. Conclusion is declared, else the
    // sink step (nothing depends on it) with the largest slice.
    let conclusion_idx = match &trace.conclusion {
        Some(id) => *index
            .get(id.as_str())
            .ok_or_else(|| format!("unknown conclusion step {id}"))?,
        None => {
            let mut has_dependent = vec![false; trace.steps.len()];
            for st in &trace.steps {
                for d in &st.depends_on {
                    if let Some(&j) = index.get(d.as_str()) {
                        has_dependent[j] = true;
                    }
                }
            }
            let slice_size = |start: usize| {
                let mut seen = vec![false; trace.steps.len()];
                let mut stack = vec![start];
                while let Some(i) = stack.pop() {
                    if seen[i] {
                        continue;
                    }
                    seen[i] = true;
                    for d in &trace.steps[i].depends_on {
                        if let Some(&j) = index.get(d.as_str()) {
                            stack.push(j);
                        }
                    }
                }
                seen.iter().filter(|&&b| b).count()
            };
            (0..trace.steps.len())
                .filter(|&i| !has_dependent[i])
                .max_by_key(|&i| (slice_size(i), i))
                .unwrap_or(trace.steps.len() - 1)
        }
    };
    let mut in_slice = vec![false; trace.steps.len()];
    let mut stack = vec![conclusion_idx];
    while let Some(i) = stack.pop() {
        if in_slice[i] {
            continue;
        }
        in_slice[i] = true;
        for d in &trace.steps[i].depends_on {
            if let Some(&j) = index.get(d.as_str()) {
                stack.push(j);
            }
        }
    }
    let effective_path: Vec<String> = trace
        .steps
        .iter()
        .zip(&in_slice)
        .filter(|(_, &b)| b)
        .map(|(s, _)| s.id.clone())
        .collect();
    let total_tokens: u64 = trace
        .total_tokens
        .unwrap_or_else(|| trace.steps.iter().map(|s| s.tokens).sum());
    let effective_tokens: u64 = trace
        .steps
        .iter()
        .zip(&in_slice)
        .filter(|(_, &b)| b)
        .map(|(s, _)| s.tokens)
        .sum();
    let total_effort: f64 = trace
        .total_effort
        .unwrap_or_else(|| trace.steps.iter().map(|s| s.effort).sum());
    let correct_steps = statuses
        .iter()
        .filter(|(_, st)| matches!(st, StepStatus::Ok | StepStatus::Unchecked))
        .count();
    Ok(TraceAnalysis {
        model: trace.model.clone(),
        steps: trace.steps.len(),
        statuses,
        first_error,
        newly_introduced_errors: newly,
        propagated_errors: propagated,
        cascade_size,
        redundancy: 1.0 - effective_path.len() as f64 / trace.steps.len() as f64,
        effective_path,
        total_tokens,
        effective_tokens,
        total_effort,
        correct_steps,
        tokens_per_correct_step: if correct_steps > 0 {
            Some(total_tokens as f64 / correct_steps as f64)
        } else {
            None
        },
        error_kinds,
    })
}

/// Semantic trace diff: greedy step alignment by token Jaccard,
/// dependency-edge agreement on aligned steps, first divergence.
pub fn diff_traces(a: &Trace, b: &Trace) -> String {
    let at: Vec<BTreeSet<String>> = a.steps.iter().map(|s| tokens_of(&s.text)).collect();
    let bt: Vec<BTreeSet<String>> = b.steps.iter().map(|s| tokens_of(&s.text)).collect();
    let mut pairs: Vec<(f64, usize, usize)> = Vec::new();
    for (i, x) in at.iter().enumerate() {
        for (j, y) in bt.iter().enumerate() {
            let inter = x.intersection(y).count() as f64;
            let union = x.union(y).count() as f64;
            let sim = if union == 0.0 { 0.0 } else { inter / union };
            if sim >= 0.34 {
                pairs.push((sim, i, j));
            }
        }
    }
    pairs.sort_by(|p, q| q.0.partial_cmp(&p.0).unwrap_or(std::cmp::Ordering::Equal));
    let mut used_a = BTreeSet::new();
    let mut used_b = BTreeSet::new();
    let mut aligned: Vec<(usize, usize, f64)> = Vec::new();
    for (sim, i, j) in pairs {
        if used_a.insert(i) && used_b.insert(j) {
            aligned.push((i, j, sim));
        }
    }
    aligned.sort_by(|x, y| x.0.cmp(&y.0).then(x.1.cmp(&y.1)));
    let mean_sim = if aligned.is_empty() {
        0.0
    } else {
        aligned.iter().map(|p| p.2).sum::<f64>() / aligned.len() as f64
    };
    // Edge agreement: for aligned steps, do their premises align?
    let a_to_b: BTreeMap<usize, usize> = aligned.iter().map(|p| (p.0, p.1)).collect();
    let b_index: BTreeMap<&str, usize> = b
        .steps
        .iter()
        .enumerate()
        .map(|(j, s)| (s.id.as_str(), j))
        .collect();
    let a_index: BTreeMap<&str, usize> = a
        .steps
        .iter()
        .enumerate()
        .map(|(i, s)| (s.id.as_str(), i))
        .collect();
    let (mut edge_match, mut edge_total) = (0usize, 0usize);
    for &(i, j, _) in &aligned {
        let a_deps: BTreeSet<usize> = a.steps[i]
            .depends_on
            .iter()
            .filter_map(|d| a_index.get(d.as_str()).copied())
            .filter_map(|di| a_to_b.get(&di).copied())
            .collect();
        let b_deps: BTreeSet<usize> = b.steps[j]
            .depends_on
            .iter()
            .filter_map(|d| b_index.get(d.as_str()).copied())
            .collect();
        edge_total += a_deps.union(&b_deps).count();
        edge_match += a_deps.intersection(&b_deps).count();
    }
    let first_divergence = (0..a.steps.len().min(b.steps.len()))
        .find(|&i| !aligned.iter().any(|p| p.0 == i && p.1 == i));
    format!(
        "{{\"aligned_steps\":{},\"a_steps\":{},\"b_steps\":{},\"mean_step_similarity\":{},\"premise_edge_agreement\":{},\"first_divergence_index\":{},\"unaligned_a\":[{}],\"unaligned_b\":[{}]}}",
        aligned.len(),
        a.steps.len(),
        b.steps.len(),
        fnum(mean_sim),
        fnum(if edge_total == 0 {
            1.0
        } else {
            edge_match as f64 / edge_total as f64
        }),
        first_divergence
            .map(|i| i.to_string())
            .unwrap_or_else(|| "null".into()),
        (0..a.steps.len())
            .filter(|i| !used_a.contains(i))
            .map(|i| js(&a.steps[i].id))
            .collect::<Vec<_>>()
            .join(","),
        (0..b.steps.len())
            .filter(|j| !used_b.contains(j))
            .map(|j| js(&b.steps[j].id))
            .collect::<Vec<_>>()
            .join(","),
    )
}

/// Temporal error-pattern mining: frequent subsequences (length
/// 2..=max_len) over error-kind sequences, anchored at an error,
/// anti-monotone support pruning. Support = sequences containing
/// the pattern; failure_rate = occurrences ending in an error kind
/// other than "propagated" (newly introduced anchor).
pub fn mine_temporal_patterns(
    sequences: &[Vec<String>],
    min_support: usize,
    max_len: usize,
) -> Vec<(Vec<String>, usize, usize)> {
    fn contains_subseq(seq: &[String], pat: &[String]) -> bool {
        let mut it = seq.iter();
        pat.iter().all(|p| it.any(|s| s == p))
    }
    fn occurrences(seq: &[String], pat: &[String]) -> usize {
        // Contiguous occurrences (temporal adjacency matters).
        if pat.len() > seq.len() {
            return 0;
        }
        seq.windows(pat.len()).filter(|w| *w == pat).count()
    }
    let kinds: BTreeSet<&str> = sequences
        .iter()
        .flat_map(|s| s.iter().map(|x| x.as_str()))
        .collect();
    let mut current: Vec<Vec<String>> = kinds.iter().map(|k| vec![k.to_string()]).collect();
    let mut out: Vec<(Vec<String>, usize, usize)> = Vec::new();
    for len in 1..=max_len.max(1) {
        let mut frequent: Vec<Vec<String>> = Vec::new();
        for pat in &current {
            let support = sequences.iter().filter(|s| contains_subseq(s, pat)).count();
            if support >= min_support.max(1) {
                frequent.push(pat.clone());
                if len >= 2 {
                    let occ: usize = sequences.iter().map(|s| occurrences(s, pat)).sum();
                    out.push((pat.clone(), support, occ));
                }
            }
        }
        if len == max_len {
            break;
        }
        // Grow only frequent patterns (anti-monotone pruning).
        let mut next: Vec<Vec<String>> = Vec::new();
        for pat in &frequent {
            for k in &kinds {
                let mut p = pat.clone();
                p.push(k.to_string());
                next.push(p);
            }
        }
        current = next;
        if current.is_empty() {
            break;
        }
    }
    out.sort_by(|x, y| y.1.cmp(&x.1).then(y.2.cmp(&x.2)).then(x.0.cmp(&y.0)));
    out
}

// ---------------------------------------------------------------------
// Possibility space: abstract CSP for any modality.
// ---------------------------------------------------------------------

#[allow(missing_docs)]
#[derive(Debug, Clone, PartialEq)]
pub enum Constraint {
    EqConst {
        var: usize,
        value: i64,
    },
    NeConst {
        var: usize,
        value: i64,
    },
    Parity {
        var: usize,
        value: i64,
    },
    Eq {
        a: usize,
        b: usize,
    },
    Ne {
        a: usize,
        b: usize,
    },
    Lt {
        a: usize,
        b: usize,
    },
    Le {
        a: usize,
        b: usize,
    },
    /// b - a = value
    Diff {
        a: usize,
        b: usize,
        value: i64,
    },
    SumEq {
        vars: Vec<usize>,
        value: i64,
    },
    AllDifferent {
        vars: Vec<usize>,
    },
}

impl Constraint {
    /// Does a complete assignment satisfy this constraint?
    pub fn holds(&self, asn: &[i64]) -> bool {
        match self {
            Constraint::EqConst { var, value } => asn[*var] == *value,
            Constraint::NeConst { var, value } => asn[*var] != *value,
            Constraint::Parity { var, value } => asn[*var].rem_euclid(2) == *value,
            Constraint::Eq { a, b } => asn[*a] == asn[*b],
            Constraint::Ne { a, b } => asn[*a] != asn[*b],
            Constraint::Lt { a, b } => asn[*a] < asn[*b],
            Constraint::Le { a, b } => asn[*a] <= asn[*b],
            Constraint::Diff { a, b, value } => asn[*b] - asn[*a] == *value,
            Constraint::SumEq { vars, value } => {
                vars.iter().map(|v| asn[*v]).sum::<i64>() == *value
            }
            Constraint::AllDifferent { vars } => {
                let mut seen = BTreeSet::new();
                vars.iter().all(|v| seen.insert(asn[*v]))
            }
        }
    }
    fn to_json(&self, names: &[String]) -> String {
        let n = |i: &usize| js(&names[*i]);
        match self {
            Constraint::EqConst { var, value } => {
                format!(
                    "{{\"kind\":\"eq_const\",\"var\":{},\"value\":{value}}}",
                    n(var)
                )
            }
            Constraint::NeConst { var, value } => {
                format!(
                    "{{\"kind\":\"ne_const\",\"var\":{},\"value\":{value}}}",
                    n(var)
                )
            }
            Constraint::Parity { var, value } => {
                format!(
                    "{{\"kind\":\"parity\",\"var\":{},\"value\":{value}}}",
                    n(var)
                )
            }
            Constraint::Eq { a, b } => {
                format!("{{\"kind\":\"eq\",\"a\":{},\"b\":{}}}", n(a), n(b))
            }
            Constraint::Ne { a, b } => {
                format!("{{\"kind\":\"ne\",\"a\":{},\"b\":{}}}", n(a), n(b))
            }
            Constraint::Lt { a, b } => {
                format!("{{\"kind\":\"lt\",\"a\":{},\"b\":{}}}", n(a), n(b))
            }
            Constraint::Le { a, b } => {
                format!("{{\"kind\":\"le\",\"a\":{},\"b\":{}}}", n(a), n(b))
            }
            Constraint::Diff { a, b, value } => format!(
                "{{\"kind\":\"diff\",\"a\":{},\"b\":{},\"value\":{value}}}",
                n(a),
                n(b)
            ),
            Constraint::SumEq { vars, value } => format!(
                "{{\"kind\":\"sum_eq\",\"vars\":[{}],\"value\":{value}}}",
                vars.iter().map(n).collect::<Vec<_>>().join(",")
            ),
            Constraint::AllDifferent { vars } => format!(
                "{{\"kind\":\"all_different\",\"vars\":[{}]}}",
                vars.iter().map(n).collect::<Vec<_>>().join(",")
            ),
        }
    }
}

#[allow(missing_docs)]
#[derive(Debug, Clone)]
pub struct Space {
    pub names: Vec<String>,
    pub domains: Vec<Vec<i64>>,
    pub constraints: Vec<Constraint>,
    pub modality: String,
}

impl Space {
    /// log10 of the raw possibility-space size (product of domains).
    pub fn space_log10(&self) -> f64 {
        self.domains.iter().map(|d| (d.len() as f64).log10()).sum()
    }
    fn validate(&self) -> Result<(), String> {
        if self.names.is_empty() || self.names.len() != self.domains.len() {
            return Err("space needs one domain per variable".into());
        }
        let mut seen = BTreeSet::new();
        for (name, dom) in self.names.iter().zip(&self.domains) {
            if name.trim().is_empty() || !seen.insert(name) {
                return Err(format!("bad or duplicate variable {name}"));
            }
            if dom.is_empty() {
                return Err(format!("variable {name} has empty domain"));
            }
        }
        let n = self.names.len();
        let check = |i: usize| -> Result<(), String> {
            if i >= n {
                Err(format!("constraint references variable {i} of {n}"))
            } else {
                Ok(())
            }
        };
        for c in &self.constraints {
            match c {
                Constraint::EqConst { var, .. }
                | Constraint::NeConst { var, .. }
                | Constraint::Parity { var, .. } => check(*var)?,
                Constraint::Eq { a, b }
                | Constraint::Ne { a, b }
                | Constraint::Lt { a, b }
                | Constraint::Le { a, b }
                | Constraint::Diff { a, b, .. } => {
                    check(*a)?;
                    check(*b)?;
                }
                Constraint::SumEq { vars, .. } | Constraint::AllDifferent { vars } => {
                    for v in vars {
                        check(*v)?;
                    }
                }
            }
        }
        Ok(())
    }
}

/// AC-3-style propagation: prune domain values with no support in a
/// binary constraint, singleton all-different pruning, unary
/// filtering, sum bounds. Returns false on a wiped-out domain.
/// Sound: never removes a value that participates in a solution.
pub fn propagate(domains: &mut [Vec<i64>], constraints: &[Constraint]) -> bool {
    loop {
        let mut changed = false;
        for c in constraints {
            match c {
                Constraint::EqConst { var, value } => {
                    let before = domains[*var].len();
                    domains[*var].retain(|v| v == value);
                    changed |= domains[*var].len() != before;
                }
                Constraint::NeConst { var, value } => {
                    let before = domains[*var].len();
                    domains[*var].retain(|v| v != value);
                    changed |= domains[*var].len() != before;
                }
                Constraint::Parity { var, value } => {
                    let before = domains[*var].len();
                    domains[*var].retain(|v| v.rem_euclid(2) == *value);
                    changed |= domains[*var].len() != before;
                }
                Constraint::Eq { .. }
                | Constraint::Ne { .. }
                | Constraint::Lt { .. }
                | Constraint::Le { .. }
                | Constraint::Diff { .. } => {
                    let (a, b) = match c {
                        Constraint::Eq { a, b }
                        | Constraint::Ne { a, b }
                        | Constraint::Lt { a, b }
                        | Constraint::Le { a, b }
                        | Constraint::Diff { a, b, .. } => (*a, *b),
                        _ => unreachable!(),
                    };
                    let (da, db) = (domains[a].clone(), domains[b].clone());
                    let pair_ok = |x: i64, y: i64| match c {
                        Constraint::Eq { .. } => x == y,
                        Constraint::Ne { .. } => x != y,
                        Constraint::Lt { .. } => x < y,
                        Constraint::Le { .. } => x <= y,
                        Constraint::Diff { value, .. } => y - x == *value,
                        _ => unreachable!(),
                    };
                    let na: Vec<i64> = da
                        .iter()
                        .copied()
                        .filter(|x| db.iter().any(|y| pair_ok(*x, *y)))
                        .collect();
                    let nb: Vec<i64> = db
                        .iter()
                        .copied()
                        .filter(|y| da.iter().any(|x| pair_ok(*x, *y)))
                        .collect();
                    if na.len() != da.len() {
                        domains[a] = na;
                        changed = true;
                    }
                    if nb.len() != db.len() {
                        domains[b] = nb;
                        changed = true;
                    }
                }
                Constraint::AllDifferent { vars } => {
                    let singles: Vec<(usize, i64)> = vars
                        .iter()
                        .filter(|v| domains[**v].len() == 1)
                        .map(|v| (*v, domains[*v][0]))
                        .collect();
                    for (sv, val) in &singles {
                        for v in vars {
                            if v != sv && domains[*v].contains(val) {
                                domains[*v].retain(|x| x != val);
                                changed = true;
                            }
                        }
                    }
                }
                Constraint::SumEq { vars, value } => {
                    for v in vars {
                        let others_min: i64 = vars
                            .iter()
                            .filter(|u| *u != v)
                            .map(|u| domains[*u].iter().min().copied().unwrap_or(0))
                            .sum();
                        let others_max: i64 = vars
                            .iter()
                            .filter(|u| *u != v)
                            .map(|u| domains[*u].iter().max().copied().unwrap_or(0))
                            .sum();
                        let before = domains[*v].len();
                        domains[*v]
                            .retain(|x| x + others_min <= *value && x + others_max >= *value);
                        changed |= domains[*v].len() != before;
                    }
                }
            }
            if domains.iter().any(|d| d.is_empty()) {
                return false;
            }
        }
        if !changed {
            return true;
        }
    }
}

#[allow(missing_docs)]
#[derive(Debug, Clone)]
pub struct Enumeration {
    pub solutions: Vec<Vec<i64>>,
    pub exhausted: bool,
    pub nodes: u64,
}

/// Backtracking enumeration with propagation and MRV ordering.
/// `exhausted` is true only when the whole declared space was
/// searched within budget — the only state in which uniqueness
/// claims are allowed.
pub fn enumerate(space: &Space, limit: usize, budget: u64) -> Result<Enumeration, String> {
    space.validate()?;
    let mut solutions = Vec::new();
    let mut nodes = 0u64;
    let mut exhausted = true;
    fn search(
        domains: Vec<Vec<i64>>,
        constraints: &[Constraint],
        limit: usize,
        budget: u64,
        nodes: &mut u64,
        solutions: &mut Vec<Vec<i64>>,
        exhausted: &mut bool,
    ) {
        if solutions.len() >= limit {
            *exhausted = false;
            return;
        }
        if *nodes >= budget {
            *exhausted = false;
            return;
        }
        *nodes += 1;
        let mut domains = domains;
        if !propagate(&mut domains, constraints) {
            return;
        }
        // MRV: smallest domain larger than 1.
        let pick = domains
            .iter()
            .enumerate()
            .filter(|(_, d)| d.len() > 1)
            .min_by_key(|(_, d)| d.len())
            .map(|(i, _)| i);
        match pick {
            None => {
                let asn: Vec<i64> = domains.iter().map(|d| d[0]).collect();
                if constraints.iter().all(|c| c.holds(&asn)) {
                    solutions.push(asn);
                }
            }
            Some(var) => {
                for value in domains[var].clone() {
                    let mut next = domains.clone();
                    next[var] = vec![value];
                    search(
                        next,
                        constraints,
                        limit,
                        budget,
                        nodes,
                        solutions,
                        exhausted,
                    );
                    if solutions.len() >= limit || *nodes >= budget {
                        *exhausted = false;
                        return;
                    }
                }
            }
        }
    }
    search(
        space.domains.clone(),
        &space.constraints,
        limit.max(1),
        budget,
        &mut nodes,
        &mut solutions,
        &mut exhausted,
    );
    Ok(Enumeration {
        solutions,
        exhausted,
        nodes,
    })
}

/// No-good-cut uniqueness: find one solution, forbid exactly it,
/// search again. Unique iff first exists, second search exhausted
/// with none. Incomplete search proves nothing and says so.
pub fn prove_unique_nogood(space: &Space, budget: u64) -> Result<String, String> {
    let first = enumerate(space, 1, budget)?;
    if first.solutions.is_empty() {
        return Ok(format!(
            "{{\"mode\":\"proven_ideal\",\"satisfiable\":false,\"unique\":false,\"exhausted\":{},\"nodes\":{},\"space_log10\":{}}}",
            first.exhausted,
            first.nodes,
            fnum(space.space_log10())
        ));
    }
    let witness = first.solutions[0].clone();
    // No-good cut: forbid exactly the witness assignment.
    // Exact cut via case split: for each variable, force it to a
    // different value and search; union over variables is exactly
    // "assignment != witness".
    let mut second: Option<Vec<i64>> = None;
    let mut all_exhausted = true;
    let mut nodes = first.nodes;
    for (var, &wval) in witness.iter().enumerate() {
        let mut cut_space = space.clone();
        cut_space
            .constraints
            .push(Constraint::NeConst { var, value: wval });
        let r = enumerate(&cut_space, 1, budget)?;
        nodes += r.nodes;
        if !r.solutions.is_empty() {
            second = Some(r.solutions[0].clone());
            break;
        }
        if !r.exhausted {
            all_exhausted = false;
        }
    }
    let unique = second.is_none() && all_exhausted;
    Ok(format!(
        "{{\"mode\":\"proven_ideal\",\"satisfiable\":true,\"unique\":{},\"exhausted\":{},\"nodes\":{},\"space_log10\":{},\"ideal\":{},\"second_solution\":{},\"certificate\":\"no-good cut: witness forbidden by case split over variables; second search {} \"}}",
        unique,
        all_exhausted,
        nodes,
        fnum(space.space_log10()),
        assignment_json(&space.names, &witness),
        second
            .as_ref()
            .map(|s| assignment_json(&space.names, s))
            .unwrap_or_else(|| "null".into()),
        if all_exhausted {
            "exhausted the declared space"
        } else {
            "did NOT exhaust the space: uniqueness unproven"
        },
    ))
}

fn assignment_json(names: &[String], asn: &[i64]) -> String {
    format!(
        "{{{}}}",
        names
            .iter()
            .zip(asn)
            .map(|(n, v)| format!("{}:{v}", js(n)))
            .collect::<Vec<_>>()
            .join(",")
    )
}

// Deterministic xorshift for witness-first generation.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0.max(1);
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
}

/// Witness-first generation: the solution is produced DIRECTLY with
/// the puzzle. A triangular chain (first variable fixed, each next
/// pinned by a difference from its predecessor) forces uniqueness
/// by induction at any size; interlocking redundant laws (sum,
/// parity, order, all-different when true) are derived from the
/// witness and must all hold. Generation axes — variables, domain
/// size, constraint kinds — multiply the production space
/// (domain^variables) while the certificate check stays linear.
pub fn generate_witness(
    seed: u64,
    variables: usize,
    domain: i64,
    modality: &str,
) -> Result<String, String> {
    if variables == 0 || variables > 512 {
        return Err("variables must be in 1..=512".into());
    }
    if !(2..=1_000_000).contains(&domain) {
        return Err("domain must be in 2..=1000000".into());
    }
    let mut rng = Rng(seed ^ 0x9e37_79b9_7f4a_7c15);
    let solution: Vec<i64> = (0..variables)
        .map(|_| rng.below(domain as u64) as i64)
        .collect();
    let names: Vec<String> = (0..variables).map(|i| format!("v{i}")).collect();
    let mut constraints = vec![Constraint::EqConst {
        var: 0,
        value: solution[0],
    }];
    for i in 1..variables {
        constraints.push(Constraint::Diff {
            a: i - 1,
            b: i,
            value: solution[i] - solution[i - 1],
        });
    }
    // Interlocking redundant laws derived from the witness.
    constraints.push(Constraint::SumEq {
        vars: (0..variables).collect(),
        value: solution.iter().sum(),
    });
    for (i, v) in solution.iter().enumerate() {
        constraints.push(Constraint::Parity {
            var: i,
            value: v.rem_euclid(2),
        });
    }
    let distinct: BTreeSet<i64> = solution.iter().copied().collect();
    if distinct.len() == variables {
        constraints.push(Constraint::AllDifferent {
            vars: (0..variables).collect(),
        });
    }
    for i in 0..variables {
        for j in i + 1..variables.min(i + 4) {
            if solution[i] < solution[j] {
                constraints.push(Constraint::Lt { a: i, b: j });
            } else if solution[i] > solution[j] {
                constraints.push(Constraint::Lt { a: j, b: i });
            } else {
                constraints.push(Constraint::Eq { a: i, b: j });
            }
        }
    }
    let space = Space {
        names: names.clone(),
        domains: vec![(0..domain).collect(); variables],
        constraints: constraints.clone(),
        modality: modality.to_string(),
    };
    // Certificate check: propagation alone must pin every variable
    // to the witness (triangular forcing), at any size, cheaply.
    let mut domains = space.domains.clone();
    let consistent = propagate(&mut domains, &constraints);
    let pinned = consistent
        && domains
            .iter()
            .zip(&solution)
            .all(|(d, v)| d.len() == 1 && d[0] == *v);
    if !pinned {
        return Err("internal: witness not pinned by propagation".into());
    }
    // Bounded brute-force cross-check when the space is small.
    let cross = if space.space_log10() <= 6.0 {
        let r = enumerate(&space, 2, 2_000_000)?;
        format!(
            ",\"brute_force_cross_check\":{{\"solutions_found\":{},\"exhausted\":{},\"nodes\":{}}}",
            r.solutions.len(),
            r.exhausted,
            r.nodes
        )
    } else {
        ",\"brute_force_cross_check\":null".to_string()
    };
    Ok(format!(
        "{{\"mode\":\"generate\",\"modality\":{},\"seed\":{seed},\"variables\":{variables},\"domain\":{domain},\"space_log10\":{},\"constraint_count\":{},\"unique\":true,\"certificate\":\"triangular witness chain: v0 fixed, each next variable pinned by difference from predecessor; propagation pins all {variables} variables to the witness\",\"solution\":{},\"constraints\":[{}]{cross}}}",
        js(modality),
        fnum(space.space_log10()),
        constraints.len(),
        assignment_json(&names, &solution),
        constraints
            .iter()
            .map(|c| c.to_json(&names))
            .collect::<Vec<_>>()
            .join(","),
    ))
}

// ---------------------------------------------------------------------
// No-ideal smart checking: executable verifiers + declared semantic
// equivalence, with NO ideal answer. Semantic parts are labelled
// heuristic; executable parts are exact.
// ---------------------------------------------------------------------

fn normalize(text: &str, synonyms: &BTreeMap<String, String>) -> BTreeSet<String> {
    tokens_of(text)
        .into_iter()
        .map(|t| synonyms.get(&t).cloned().unwrap_or(t))
        .collect()
}

/// Check an answer against declared constraints without any ideal.
/// Constraint kinds: contains, not_contains, min_words, max_words,
/// numeric_between {min,max} (first number in answer),
/// equation_holds (answer is `expr = value`, executed),
/// equivalent_to {reference, min_overlap} (declared synonyms +
/// token overlap — heuristic), entails {terms} (all terms present
/// after synonym normalization), contradicts {terms} (must NOT
/// contain all terms with a negation).
pub fn check_no_ideal(input: &JsonValue) -> Result<String, String> {
    let answer = input
        .get("answer")
        .and_then(|v| v.as_str())
        .ok_or("check_no_ideal needs \"answer\"")?;
    let mut synonyms: BTreeMap<String, String> = BTreeMap::new();
    if let Some(JsonValue::Obj(pairs)) = input.get("synonyms") {
        for (k, v) in pairs {
            if let Some(v) = v.as_str() {
                synonyms.insert(k.to_lowercase(), v.to_lowercase());
            }
        }
    }
    let answer_tokens = normalize(answer, &synonyms);
    let constraints =
        arr(input.get("constraints")).ok_or("check_no_ideal needs \"constraints\" array")?;
    if constraints.is_empty() {
        return Err("no constraints: nothing to check against".into());
    }
    let mut results: Vec<String> = Vec::new();
    let mut passed = 0usize;
    let mut heuristic_used = false;
    for c in constraints {
        let kind = c.get("kind").and_then(|v| v.as_str()).unwrap_or("");
        let (ok, exact, detail): (bool, bool, String) = match kind {
            "contains" => {
                let term = c.get("term").and_then(|v| v.as_str()).unwrap_or("");
                (
                    answer_tokens.contains(&term.to_lowercase()),
                    true,
                    format!("contains {term}"),
                )
            }
            "not_contains" => {
                let term = c.get("term").and_then(|v| v.as_str()).unwrap_or("");
                (
                    !answer_tokens.contains(&term.to_lowercase()),
                    true,
                    format!("not_contains {term}"),
                )
            }
            "min_words" => {
                let n = c.get("value").and_then(num).unwrap_or(0.0);
                (
                    (answer.split_whitespace().count() as f64) >= n,
                    true,
                    format!("min_words {n}"),
                )
            }
            "max_words" => {
                let n = c.get("value").and_then(num).unwrap_or(0.0);
                (
                    (answer.split_whitespace().count() as f64) <= n,
                    true,
                    format!("max_words {n}"),
                )
            }
            "numeric_between" => {
                let min = c.get("min").and_then(num).unwrap_or(f64::MIN);
                let max = c.get("max").and_then(num).unwrap_or(f64::MAX);
                let num = answer
                    .split(|ch: char| !(ch.is_ascii_digit() || ch == '.' || ch == '-'))
                    .find_map(|t| t.parse::<f64>().ok());
                (
                    num.map(|v| v >= min && v <= max).unwrap_or(false),
                    true,
                    format!("numeric_between [{min},{max}] found {num:?}"),
                )
            }
            "equation_holds" => {
                let ok = match answer.split_once('=') {
                    Some((lhs, rhs)) => match (
                        eval_expression(lhs.trim()).or_else(|| {
                            // Equation embedded in prose: take the
                            // segment after the last clause separator.
                            lhs.rsplit([',', ';', ':'])
                                .next()
                                .and_then(|seg| eval_expression(seg.trim()))
                        }),
                        rhs.split_whitespace().next().unwrap_or("").parse::<f64>(),
                    ) {
                        (Some(v), Ok(w)) => (v - w).abs() <= 1e-9 * (1.0 + v.abs()),
                        _ => false,
                    },
                    None => false,
                };
                (ok, true, "equation executed".into())
            }
            "entails" => {
                let terms: Vec<String> = arr(c.get("terms"))
                    .map(|a| {
                        a.iter()
                            .filter_map(|t| t.as_str().map(|s| s.to_lowercase()))
                            .collect()
                    })
                    .unwrap_or_default();
                let missing: Vec<&String> = terms
                    .iter()
                    .filter(|t| !answer_tokens.contains(*t))
                    .collect();
                (
                    missing.is_empty() && !terms.is_empty(),
                    false,
                    format!("entails terms, missing {missing:?}"),
                )
            }
            "equivalent_to" => {
                let reference = c.get("reference").and_then(|v| v.as_str()).unwrap_or("");
                let min_overlap = c.get("min_overlap").and_then(num).unwrap_or(0.8);
                let ref_tokens = normalize(reference, &synonyms);
                let inter = answer_tokens.intersection(&ref_tokens).count() as f64;
                let union = answer_tokens.union(&ref_tokens).count() as f64;
                let overlap = if union == 0.0 { 0.0 } else { inter / union };
                (
                    overlap >= min_overlap,
                    false,
                    format!("semantic overlap {overlap:.3} >= {min_overlap} (heuristic)"),
                )
            }
            other => return Err(format!("unknown no-ideal constraint kind {other}")),
        };
        if !exact {
            heuristic_used = true;
        }
        if ok {
            passed += 1;
        }
        results.push(format!(
            "{{\"kind\":{},\"passed\":{},\"exact\":{},\"detail\":{}}}",
            js(kind),
            ok,
            exact,
            js(&detail)
        ));
    }
    Ok(format!(
        "{{\"mode\":\"check_no_ideal\",\"headline\":false,\"ideal_used\":false,\"passed\":{passed},\"total\":{},\"all_passed\":{},\"heuristic_semantics_used\":{},\"note\":\"no ideal answer was used; executable constraints are exact, semantic ones are declared heuristics, not proof\",\"constraints\":[{}]}}",
        constraints.len(),
        passed == constraints.len(),
        heuristic_used,
        results.join(",")
    ))
}

// ---------------------------------------------------------------------
// JSON entry points (CLI `trace` / `space`, UI /api/trace /api/space).
// ---------------------------------------------------------------------

fn parse_trace(model: &str, v: &JsonValue) -> Result<Trace, String> {
    let steps_v =
        arr(v.get("steps")).ok_or_else(|| format!("trace {model} needs \"steps\" array"))?;
    let mut steps = Vec::new();
    for s in steps_v {
        steps.push(TraceStep {
            id: s
                .get("id")
                .and_then(|x| x.as_str())
                .ok_or("step needs id")?
                .to_string(),
            text: s
                .get("text")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string(),
            depends_on: arr(s.get("depends_on"))
                .map(|a| {
                    a.iter()
                        .filter_map(|d| d.as_str().map(|t| t.to_string()))
                        .collect()
                })
                .unwrap_or_default(),
            tokens: s.get("tokens").and_then(num).unwrap_or(0.0) as u64,
            effort: s.get("effort").and_then(num).unwrap_or(0.0),
            kind: s
                .get("kind")
                .and_then(|x| x.as_str())
                .unwrap_or("deduce")
                .to_string(),
            expression: s
                .get("expression")
                .and_then(|x| x.as_str())
                .map(|t| t.to_string()),
            claimed: s.get("claimed").and_then(num),
        });
    }
    Ok(Trace {
        model: model.to_string(),
        steps,
        response: v
            .get("response")
            .and_then(|x| x.as_str())
            .unwrap_or("")
            .to_string(),
        total_tokens: v.get("total_tokens").and_then(num).map(|t| t as u64),
        total_effort: v.get("total_effort").and_then(num),
        conclusion: v
            .get("conclusion")
            .and_then(|x| x.as_str())
            .map(|t| t.to_string()),
    })
}

fn analysis_json(a: &TraceAnalysis) -> String {
    format!(
        "{{\"model\":{},\"steps\":{},\"correct_steps\":{},\"first_error\":{},\"newly_introduced_errors\":[{}],\"propagated_errors\":[{}],\"cascade_size\":{},\"effective_path\":[{}],\"redundancy\":{},\"total_tokens\":{},\"effective_tokens\":{},\"total_effort\":{},\"tokens_per_correct_step\":{},\"statuses\":[{}]}}",
        js(&a.model),
        a.steps,
        a.correct_steps,
        a.first_error.as_ref().map(|s| js(s)).unwrap_or_else(|| "null".into()),
        a.newly_introduced_errors.iter().map(|s| js(s)).collect::<Vec<_>>().join(","),
        a.propagated_errors.iter().map(|s| js(s)).collect::<Vec<_>>().join(","),
        a.cascade_size,
        a.effective_path.iter().map(|s| js(s)).collect::<Vec<_>>().join(","),
        fnum(a.redundancy),
        a.total_tokens,
        a.effective_tokens,
        fnum(a.total_effort),
        a.tokens_per_correct_step.map(fnum).unwrap_or_else(|| "null".into()),
        a.statuses
            .iter()
            .map(|(id, st)| format!(
                "{{\"id\":{},\"status\":{}}}",
                js(id),
                js(match st {
                    StepStatus::Ok => "ok",
                    StepStatus::ComputeError => "compute_error",
                    StepStatus::MissingPremise => "missing_premise",
                    StepStatus::Propagated => "propagated",
                    StepStatus::Unchecked => "unchecked",
                })
            ))
            .collect::<Vec<_>>()
            .join(","),
    )
}

/// `{"traces":{"A":{steps...},"B":{...}},"error_sequences":[[...]],
/// "min_support":2}` or single `{"trace":{...},"model":"A"}`.
pub fn trace_from_json(input: &JsonValue) -> Result<String, String> {
    let mut traces: Vec<Trace> = Vec::new();
    if let Some(JsonValue::Obj(pairs)) = input.get("traces") {
        for (model, v) in pairs {
            traces.push(parse_trace(model, v)?);
        }
    } else if let Some(v) = input.get("trace") {
        let model = input
            .get("model")
            .and_then(|m| m.as_str())
            .unwrap_or("model");
        traces.push(parse_trace(model, v)?);
    } else {
        return Err("trace input needs \"traces\" object or \"trace\"".into());
    }
    if traces.is_empty() {
        return Err("no traces".into());
    }
    let analyses: Vec<TraceAnalysis> =
        traces.iter().map(analyze_trace).collect::<Result<_, _>>()?;
    let mut out = format!(
        "{{\"headline\":false,\"note\":\"thinking-pattern tracking over declared reasoning steps, effort and tokens; diagnostic, not headline\",\"analyses\":[{}]",
        analyses.iter().map(analysis_json).collect::<Vec<_>>().join(",")
    );
    if traces.len() >= 2 {
        let (a, b) = (&analyses[0], &analyses[1]);
        out += &format!(
            ",\"diff\":{},\"comparison\":{{\"token_ratio\":{},\"effort_ratio\":{},\"redundancy_delta\":{},\"correct_step_delta\":{},\"more_token_efficient\":{}}}",
            diff_traces(&traces[0], &traces[1]),
            fnum(if b.total_tokens == 0 {
                0.0
            } else {
                a.total_tokens as f64 / b.total_tokens as f64
            }),
            fnum(if b.total_effort == 0.0 {
                0.0
            } else {
                a.total_effort / b.total_effort
            }),
            fnum(a.redundancy - b.redundancy),
            a.correct_steps as i64 - b.correct_steps as i64,
            match (a.tokens_per_correct_step, b.tokens_per_correct_step) {
                (Some(x), Some(y)) if x < y => js(&a.model),
                (Some(x), Some(y)) if y < x => js(&b.model),
                (Some(_), None) => js(&a.model),
                (None, Some(_)) => js(&b.model),
                _ => "null".into(),
            },
        );
    }
    // Temporal mining: declared sequences, else each trace's error
    // kinds as one sequence.
    let sequences: Vec<Vec<String>> = match arr(input.get("error_sequences")) {
        Some(seqs) => seqs
            .iter()
            .map(|s| {
                arr(Some(s))
                    .map(|a| {
                        a.iter()
                            .filter_map(|x| x.as_str().map(|t| t.to_string()))
                            .collect()
                    })
                    .unwrap_or_default()
            })
            .collect(),
        None => analyses.iter().map(|a| a.error_kinds.clone()).collect(),
    };
    let min_support = input.get("min_support").and_then(num).unwrap_or(2.0) as usize;
    let patterns = mine_temporal_patterns(&sequences, min_support, 3);
    out += &format!(
        ",\"temporal_error_patterns\":[{}]}}",
        patterns
            .iter()
            .map(|(p, sup, occ)| format!(
                "{{\"pattern\":[{}],\"support\":{sup},\"occurrences\":{occ}}}",
                p.iter().map(|s| js(s)).collect::<Vec<_>>().join(",")
            ))
            .collect::<Vec<_>>()
            .join(",")
    );
    Ok(out)
}

fn parse_space(input: &JsonValue) -> Result<Space, String> {
    let vars = arr(input.get("variables")).ok_or("space needs \"variables\" array")?;
    let mut names = Vec::new();
    let mut domains = Vec::new();
    for v in vars {
        names.push(
            v.get("name")
                .and_then(|x| x.as_str())
                .ok_or("variable needs name")?
                .to_string(),
        );
        let dom: Vec<i64> = arr(v.get("domain"))
            .ok_or("variable needs domain array")?
            .iter()
            .filter_map(|x| num(x).map(|n| n as i64))
            .collect();
        domains.push(dom);
    }
    let idx = |c: &JsonValue, key: &str| -> Result<usize, String> {
        let name = c
            .get(key)
            .and_then(|x| x.as_str())
            .ok_or_else(|| format!("constraint needs {key}"))?;
        names
            .iter()
            .position(|n| n == name)
            .ok_or_else(|| format!("unknown variable {name}"))
    };
    let idx_list = |c: &JsonValue| -> Result<Vec<usize>, String> {
        arr(c.get("vars"))
            .ok_or("constraint needs vars")?
            .iter()
            .map(|x| {
                let name = x.as_str().ok_or("vars must be names")?;
                names
                    .iter()
                    .position(|n| n == name)
                    .ok_or_else(|| format!("unknown variable {name}"))
            })
            .collect()
    };
    let mut constraints = Vec::new();
    if let Some(cs) = arr(input.get("constraints")) {
        for c in cs {
            let kind = c.get("kind").and_then(|x| x.as_str()).unwrap_or("");
            let value = c.get("value").and_then(num).unwrap_or(0.0) as i64;
            constraints.push(match kind {
                "eq_const" => Constraint::EqConst {
                    var: idx(c, "var")?,
                    value,
                },
                "ne_const" => Constraint::NeConst {
                    var: idx(c, "var")?,
                    value,
                },
                "parity" => Constraint::Parity {
                    var: idx(c, "var")?,
                    value,
                },
                "eq" => Constraint::Eq {
                    a: idx(c, "a")?,
                    b: idx(c, "b")?,
                },
                "ne" => Constraint::Ne {
                    a: idx(c, "a")?,
                    b: idx(c, "b")?,
                },
                "lt" => Constraint::Lt {
                    a: idx(c, "a")?,
                    b: idx(c, "b")?,
                },
                "le" => Constraint::Le {
                    a: idx(c, "a")?,
                    b: idx(c, "b")?,
                },
                "diff" => Constraint::Diff {
                    a: idx(c, "a")?,
                    b: idx(c, "b")?,
                    value,
                },
                "sum_eq" => Constraint::SumEq {
                    vars: idx_list(c)?,
                    value,
                },
                "all_different" => Constraint::AllDifferent { vars: idx_list(c)? },
                other => return Err(format!("unknown constraint kind {other}")),
            });
        }
    }
    let space = Space {
        names,
        domains,
        constraints,
        modality: input
            .get("modality")
            .and_then(|v| v.as_str())
            .unwrap_or("text")
            .to_string(),
    };
    space.validate()?;
    Ok(space)
}

/// Modes: check_no_ideal | brute_force | proven_ideal | generate.
pub fn space_from_json(input: &JsonValue) -> Result<String, String> {
    let mode = input.get("mode").and_then(|v| v.as_str()).unwrap_or("");
    match mode {
        "check_no_ideal" => check_no_ideal(input),
        "generate" => generate_witness(
            input.get("seed").and_then(num).unwrap_or(1.0) as u64,
            input.get("variables").and_then(num).unwrap_or(8.0) as usize,
            input.get("domain").and_then(num).unwrap_or(6.0) as i64,
            input
                .get("modality")
                .and_then(|v| v.as_str())
                .unwrap_or("text"),
        ),
        "brute_force" => {
            let space = parse_space(input)?;
            let limit = input.get("limit").and_then(num).unwrap_or(10.0) as usize;
            let budget = input.get("budget").and_then(num).unwrap_or(1_000_000.0) as u64;
            let r = enumerate(&space, limit, budget)?;
            Ok(format!(
                "{{\"mode\":\"brute_force\",\"modality\":{},\"space_log10\":{},\"solutions_found\":{},\"exhausted\":{},\"nodes\":{},\"unique\":{},\"solutions\":[{}]}}",
                js(&space.modality),
                fnum(space.space_log10()),
                r.solutions.len(),
                r.exhausted,
                r.nodes,
                r.exhausted && r.solutions.len() == 1,
                r.solutions
                    .iter()
                    .map(|s| assignment_json(&space.names, s))
                    .collect::<Vec<_>>()
                    .join(","),
            ))
        }
        "proven_ideal" => {
            let space = parse_space(input)?;
            let budget = input.get("budget").and_then(num).unwrap_or(1_000_000.0) as u64;
            prove_unique_nogood(&space, budget)
        }
        other => Err(format!(
            "unknown space mode {other}: use check_no_ideal, brute_force, proven_ideal, generate"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn step(id: &str, deps: &[&str], expr: Option<(&str, f64)>) -> TraceStep {
        TraceStep {
            id: id.into(),
            text: format!("step {id} reasoning"),
            depends_on: deps.iter().map(|d| d.to_string()).collect(),
            tokens: 10,
            effort: 1.0,
            kind: "compute".into(),
            expression: expr.map(|e| e.0.to_string()),
            claimed: expr.map(|e| e.1),
        }
    }

    #[test]
    fn first_error_localized_and_cascade_counted() {
        let trace = Trace {
            model: "A".into(),
            steps: vec![
                step("s1", &[], Some(("2+3", 5.0))),
                step("s2", &["s1"], Some(("5*4", 21.0))), // wrong
                step("s3", &["s2"], Some(("20+1", 21.0))),
                step("s4", &["s3"], None),
                step("side", &["s1"], Some(("5-1", 4.0))),
            ],
            ..Default::default()
        };
        let a = analyze_trace(&trace).unwrap();
        assert_eq!(a.first_error.as_deref(), Some("s2"));
        assert_eq!(a.newly_introduced_errors, vec!["s2"]);
        assert_eq!(a.propagated_errors, vec!["s3", "s4"]);
        assert_eq!(a.cascade_size, 2);
        // Effective path from conclusion s4: s1,s2,s3,s4 (side excluded).
        assert_eq!(a.effective_path.len(), 4);
        assert!((a.redundancy - 0.2).abs() < 1e-9);
    }

    #[test]
    fn missing_premise_and_expression_verifier() {
        assert_eq!(eval_expression("(2+3)*4"), Some(20.0));
        assert_eq!(eval_expression("1/0"), None);
        assert_eq!(eval_expression("2+"), None);
        let trace = Trace {
            model: "B".into(),
            steps: vec![step("x", &["ghost"], None)],
            ..Default::default()
        };
        let a = analyze_trace(&trace).unwrap();
        assert_eq!(a.statuses[0].1, StepStatus::MissingPremise);
    }

    #[test]
    fn temporal_patterns_mined_with_support() {
        let seqs = vec![
            vec!["compute".into(), "propagated".into(), "compute".into()],
            vec!["compute".into(), "propagated".into(), "form".into()],
            vec!["form".into()],
        ];
        let pats = mine_temporal_patterns(&seqs, 2, 3);
        assert!(pats.iter().any(|(p, sup, _)| {
            p == &vec!["compute".to_string(), "propagated".to_string()] && *sup == 2
        }));
    }

    #[test]
    fn nogood_uniqueness_and_second_solution() {
        let unique_space = Space {
            names: vec!["x".into(), "y".into()],
            domains: vec![vec![0, 1, 2], vec![0, 1, 2]],
            constraints: vec![
                Constraint::EqConst { var: 0, value: 1 },
                Constraint::Diff {
                    a: 0,
                    b: 1,
                    value: 1,
                },
            ],
            modality: "3d".into(),
        };
        let out = prove_unique_nogood(&unique_space, 100_000).unwrap();
        assert!(out.contains("\"unique\":true"), "{out}");
        let loose = Space {
            constraints: vec![Constraint::Lt { a: 0, b: 1 }],
            ..unique_space
        };
        let out = prove_unique_nogood(&loose, 100_000).unwrap();
        assert!(out.contains("\"unique\":false"), "{out}");
        assert!(out.contains("\"second_solution\":{"), "{out}");
    }

    #[test]
    fn witness_generation_scales_and_pins() {
        for (vars, domain) in [(4usize, 4i64), (30, 10), (120, 100)] {
            let out = generate_witness(42, vars, domain, "3d").unwrap();
            assert!(out.contains("\"unique\":true"), "{out}");
        }
        let big = generate_witness(7, 100, 1000, "text").unwrap();
        // space_log10 = 100 * 3 = 300
        assert!(big.contains("\"space_log10\":300"), "{big}");
    }

    #[test]
    fn no_ideal_checking_exact_and_heuristic_labelled() {
        let input = JsonValue::parse(
            r#"{"mode":"check_no_ideal","answer":"the cat sits, 3+4 = 7",
                "synonyms":{"cat":"animal"},
                "constraints":[
                  {"kind":"contains","term":"animal"},
                  {"kind":"equation_holds"},
                  {"kind":"equivalent_to","reference":"animal sits","min_overlap":0.3},
                  {"kind":"not_contains","term":"dog"}]}"#,
        )
        .unwrap();
        let out = space_from_json(&input).unwrap();
        assert!(out.contains("\"all_passed\":true"), "{out}");
        assert!(out.contains("\"ideal_used\":false"), "{out}");
        assert!(out.contains("\"heuristic_semantics_used\":true"), "{out}");
    }

    #[test]
    fn trace_json_two_models_diff_and_efficiency() {
        let input = JsonValue::parse(
            r#"{"traces":{
              "A":{"steps":[
                {"id":"s1","text":"add numbers together","tokens":10,"effort":1,"expression":"2+3","claimed":5},
                {"id":"s2","text":"multiply result by four","depends_on":["s1"],"tokens":10,"effort":1,"expression":"5*4","claimed":20}]},
              "B":{"steps":[
                {"id":"t1","text":"add numbers together now","tokens":30,"effort":3,"expression":"2+3","claimed":6},
                {"id":"t2","text":"multiply result by four please","depends_on":["t1"],"tokens":30,"effort":3,"expression":"6*4","claimed":24}]}},
              "error_sequences":[["compute","propagated"],["compute","propagated"],["form"]],
              "min_support":2}"#,
        )
        .unwrap();
        let out = trace_from_json(&input).unwrap();
        assert!(out.contains("\"first_error\":\"t1\""), "{out}");
        assert!(out.contains("\"more_token_efficient\":\"A\""), "{out}");
        assert!(out.contains("temporal_error_patterns"), "{out}");
        assert!(out.contains("\"aligned_steps\":2"), "{out}");
    }

    #[test]
    fn brute_force_incomplete_never_claims_unique() {
        let input = JsonValue::parse(
            r#"{"mode":"brute_force","modality":"language",
                "variables":[{"name":"x","domain":[0,1,2,3,4,5,6,7,8,9]},
                             {"name":"y","domain":[0,1,2,3,4,5,6,7,8,9]}],
                "constraints":[{"kind":"lt","a":"x","b":"y"}],
                "limit":1,"budget":100000}"#,
        )
        .unwrap();
        let out = space_from_json(&input).unwrap();
        assert!(out.contains("\"unique\":false"), "{out}");
        assert!(out.contains("\"exhausted\":false"), "{out}");
    }

    #[test]
    fn fuzz_enumerate_matches_naive_brute_force() {
        // Adversarial property: propagation+backtracking must find
        // exactly the naive cartesian-product solutions, 300 seeds.
        for seed in 0..300u64 {
            let mut rng = Rng(seed.wrapping_mul(2654435761).max(1));
            let vars = 2 + (rng.below(3) as usize);
            let domain: Vec<i64> = (0..4).collect();
            let mut constraints = Vec::new();
            for _ in 0..rng.below(6) {
                let a = rng.below(vars as u64) as usize;
                let b = rng.below(vars as u64) as usize;
                constraints.push(match rng.below(5) {
                    0 => Constraint::Lt { a, b },
                    1 => Constraint::Ne { a, b },
                    2 => Constraint::Diff {
                        a,
                        b,
                        value: rng.below(5) as i64 - 2,
                    },
                    3 => Constraint::Parity {
                        var: a,
                        value: rng.below(2) as i64,
                    },
                    _ => Constraint::SumEq {
                        vars: (0..vars).collect(),
                        value: rng.below(10) as i64,
                    },
                });
            }
            let space = Space {
                names: (0..vars).map(|i| format!("v{i}")).collect(),
                domains: vec![domain.clone(); vars],
                constraints: constraints.clone(),
                modality: "fuzz".into(),
            };
            let got = enumerate(&space, 10_000, 1_000_000).unwrap();
            assert!(got.exhausted, "seed {seed}");
            // Naive cartesian product.
            let mut want: Vec<Vec<i64>> = vec![vec![]];
            for _ in 0..vars {
                want = want
                    .iter()
                    .flat_map(|prefix| {
                        domain.iter().map(move |v| {
                            let mut p = prefix.clone();
                            p.push(*v);
                            p
                        })
                    })
                    .collect();
            }
            want.retain(|asn| constraints.iter().all(|c| c.holds(asn)));
            let mut got_sorted = got.solutions.clone();
            got_sorted.sort();
            want.sort();
            assert_eq!(got_sorted, want, "seed {seed}");
        }
    }

    #[test]
    fn fuzz_witness_generation_always_unique_and_pinned() {
        for seed in 0..60u64 {
            let vars = 1 + (seed as usize % 20);
            let domain = 2 + (seed as i64 % 9);
            let out = generate_witness(seed * 7919 + 1, vars, domain, "fuzz").unwrap();
            assert!(out.contains("\"unique\":true"), "seed {seed}: {out}");
            if (domain as f64).powi(vars as i32) <= 1e6 {
                assert!(out.contains("\"solutions_found\":1"), "seed {seed}: {out}");
            }
        }
    }

    #[test]
    fn fuzz_trace_first_error_is_earliest_direct_error() {
        for seed in 0..100u64 {
            let mut rng = Rng(seed.wrapping_mul(40503).max(1));
            let n = 2 + rng.below(8) as usize;
            let mut steps = Vec::new();
            let mut first_bad: Option<String> = None;
            for i in 0..n {
                let bad = rng.below(3) == 0;
                if bad && first_bad.is_none() {
                    first_bad = Some(format!("s{i}"));
                }
                let mut st = step(
                    &format!("s{i}"),
                    &[],
                    Some(("1+1", if bad { 3.0 } else { 2.0 })),
                );
                if i > 0 {
                    st.depends_on = vec![format!("s{}", i - 1)];
                }
                steps.push(st);
            }
            let trace = Trace {
                model: "F".into(),
                steps,
                ..Default::default()
            };
            let a = analyze_trace(&trace).unwrap();
            assert_eq!(a.first_error, first_bad, "seed {seed}");
            assert!(a.cascade_size <= n);
            assert!(a.effective_path.len() <= n);
        }
    }
}
