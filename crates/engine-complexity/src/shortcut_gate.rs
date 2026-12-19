//! Anti-shortcut admission gate and variant-drop audit for a
//! batch of tasks: coverage/diversity of a batch is not
//! difficulty, so a headline task must also resist named cheap
//! shortcuts, and its resistance must survive surface variants.
//!
//! What is measured (executable, deterministic, std only):
//!
//! * **Cheap baselines.** Thirteen no-search, prompt-only
//!   strategies (see [`CHEAP_BASELINE_NAMES`]): two reused from
//!   `engine-audit` (`greedy`, `template`) and eleven local
//!   fills/copies. "Cheap" is defined operationally: each
//!   baseline is a single deterministic pass over the grid
//!   reading only prompt-visible information (palettes, shape
//!   label, position pins, exclusion rectangles, count demand,
//!   symmetry/tiling parameters). None reads the ideal, none
//!   searches, none maximises satisfied rules. The search
//!   family in `engine-audit` (`local_search`, `lookahead`,
//!   `beam8/16/20`, `beam_repair`, `exhaustive`) is deliberately
//!   NOT in the cheap set: those repeatedly re-check all rules
//!   over candidate grids, i.e. they spend solver-like compute,
//!   so they bound a different (stronger) attacker class and
//!   remain available via `engine_audit::audit::audit_task`.
//! * **Admission.** A task is admitted iff no cheap baseline
//!   reproduces the ideal exactly. On a proven-unique task that
//!   is the same as verdict 1.0; the gate also flags the
//!   alarming case `all rules satisfied but drawing != ideal`
//!   on a task claiming uniqueness, which would break the
//!   uniqueness claim itself. Violations are listed by task id
//!   and baseline, never hidden. Near-misses (best cheap
//!   content score / rule share) are reported as distributions;
//!   no content threshold is part of admission, because choosing
//!   one is a policy decision, not a measurement.
//! * **Variant drop.** Each task is re-issued under surface
//!   variants and re-audited: colour/symbol permutation
//!   (`relabel`, reused from `engine-audit`) and layout
//!   transforms ([`LayoutTransform`]). A layout variant is only
//!   constructed when every rule kind's semantics is exactly
//!   representable after the transform; otherwise the variant
//!   is reported inapplicable with the reason (see
//!   [`transform_task`]). For applicable variants the audit
//!   verifies the transformed ideal satisfies every transformed
//!   rule, re-proves uniqueness with the propagation prover
//!   (the copied `unique` flag is never trusted), and measures
//!   whether cheap-baseline success jumps relative to the
//!   original task.
//!
//! Honest scope: this bounds capture by exactly the named cheap
//! class and the named variants. It does not bound a model that
//! actually plans, a stronger search, or memorisation of a
//! schema; a clean gate is necessary evidence against trivial
//! capture, not a proof of difficulty or validity.

use engine_audit::audit::{greedy_local_drawing, relabel_task, template_drawing};
use engine_core::blocks::{Block, Drawing};
use engine_core::program::{Rule, Task};
use engine_rules::rules::check_rules;
use engine_uniqueness::propagate::prove_unique;
use engine_verify::verify::verify_drawing;
use std::collections::BTreeMap;

/// The cheap baseline class, in report order. `greedy` and
/// `template` are the `engine-audit` baselines of those names;
/// the rest are defined in this module. Every one is a single
/// deterministic prompt-only pass: no ideal access, no search,
/// no rule maximisation.
pub const CHEAP_BASELINE_NAMES: [&str; 13] = [
    "all_empty",
    "all_filled_first",
    "greedy",
    "template",
    "position_only",
    "position_plus_fill_first",
    "exclusion_fill_first",
    "count_majority_fill",
    "checkerboard_phase0",
    "checkerboard_phase1",
    "position_symmetry_copy",
    "position_tiling_copy",
    "position_closure_copy",
];

type Grid = Vec<Vec<Option<Block>>>;

fn empty_grid(task: &Task) -> Grid {
    vec![vec![None; task.width]; task.height]
}

fn first_pair(task: &Task) -> Option<(String, String)> {
    match (task.allowed_colors.first(), task.allowed_symbols.first()) {
        (Some(c), Some(s)) => Some((c.clone(), s.clone())),
        _ => None,
    }
}

fn fill_grid(task: &Task, pair: &Option<(String, String)>) -> Grid {
    let mut grid = empty_grid(task);
    if let Some((color, symbol)) = pair {
        for (y, row) in grid.iter_mut().enumerate() {
            for (x, cell) in row.iter_mut().enumerate() {
                *cell = Some(Block::new(x, y, color.clone(), symbol.clone()));
            }
        }
    }
    grid
}

/// Position pins stated in the prompt: `(x, y, colour, symbol)`.
fn position_pins(task: &Task) -> Vec<(usize, usize, String, String)> {
    let mut pins = Vec::new();
    for rule in &task.rules {
        if rule.kind != "position" {
            continue;
        }
        let (Ok(x), Ok(y)) = (
            rule.get("x").parse::<usize>(),
            rule.get("y").parse::<usize>(),
        ) else {
            continue;
        };
        if x < task.width && y < task.height {
            pins.push((
                x,
                y,
                rule.get("color").to_string(),
                rule.get("symbol").to_string(),
            ));
        }
    }
    pins
}

fn place(grid: &mut Grid, x: usize, y: usize, color: &str, symbol: &str) {
    // First writer wins: a later conflicting copy is exactly the
    // kind of inconsistency a cheap copier cannot resolve.
    if grid[y][x].is_none() {
        grid[y][x] = Some(Block::new(x, y, color.to_string(), symbol.to_string()));
    }
}

fn position_only(task: &Task) -> Drawing {
    let mut grid = empty_grid(task);
    for (x, y, color, symbol) in position_pins(task) {
        // Pins are stated facts; a repeated pin overwrites.
        grid[y][x] = Some(Block::new(x, y, color, symbol));
    }
    Drawing::new(task.width, task.height, grid)
}

fn position_plus_fill_first(task: &Task) -> Drawing {
    let mut grid = fill_grid(task, &first_pair(task));
    for (x, y, color, symbol) in position_pins(task) {
        grid[y][x] = Some(Block::new(x, y, color, symbol));
    }
    Drawing::new(task.width, task.height, grid)
}

fn exclusion_fill_first(task: &Task) -> Drawing {
    let mut grid = fill_grid(task, &first_pair(task));
    for rule in &task.rules {
        if rule.kind != "exclusion" {
            continue;
        }
        let parse = |key: &str| rule.get(key).parse::<i64>().unwrap_or(0);
        for y in parse("y0")..=parse("y1") {
            for x in parse("x0")..=parse("x1") {
                if x >= 0 && y >= 0 && (x as usize) < task.width && (y as usize) < task.height {
                    grid[y as usize][x as usize] = None;
                }
            }
        }
    }
    Drawing::new(task.width, task.height, grid)
}

/// Most-demanded value of one target from exact count-like rules
/// (`count` with `==`/`>=`, `equal_division` each, `mixed`
/// first value). Percentages are ignored: their cell demand
/// depends on the unknown filled total, and inventing one would
/// smuggle in a guess. Ties break by palette order; no demand
/// falls back to the first palette value.
fn majority_value(task: &Task, target: &str, palette: &[String]) -> Option<String> {
    let mut demand: BTreeMap<&str, i64> = BTreeMap::new();
    for rule in &task.rules {
        match rule.kind.as_str() {
            "count" if rule.get("target") == target && rule.get("op") != "<=" => {
                if let Ok(n) = rule.get("n").parse::<i64>() {
                    *demand.entry(rule.get("value")).or_default() += n;
                }
            }
            "equal_division" if rule.get("target") == target => {
                if let Ok(each) = rule.get("each").parse::<i64>() {
                    for value in rule.get("values").split(',') {
                        *demand.entry(value).or_default() += each;
                    }
                }
            }
            "mixed" if rule.get("target") == target => {
                if let Ok(n1) = rule.get("n1").parse::<i64>() {
                    *demand.entry(rule.get("value1")).or_default() += n1;
                }
            }
            _ => {}
        }
    }
    palette
        .iter()
        .max_by_key(|value| demand.get(value.as_str()).copied().unwrap_or(0))
        .cloned()
}

fn count_majority_fill(task: &Task) -> Drawing {
    let pair = match (
        majority_value(task, "color", &task.allowed_colors),
        majority_value(task, "symbol", &task.allowed_symbols),
    ) {
        (Some(c), Some(s)) => Some((c, s)),
        _ => None,
    };
    Drawing::new(task.width, task.height, fill_grid(task, &pair))
}

fn checkerboard(task: &Task, phase: usize) -> Drawing {
    let mut grid = empty_grid(task);
    if task.allowed_colors.is_empty() || task.allowed_symbols.is_empty() {
        return Drawing::new(task.width, task.height, grid);
    }
    let n_colors = task.allowed_colors.len().min(2);
    let n_symbols = task.allowed_symbols.len().min(2);
    for (y, row) in grid.iter_mut().enumerate() {
        for (x, cell) in row.iter_mut().enumerate() {
            let i = (x + y + phase) % 2;
            *cell = Some(Block::new(
                x,
                y,
                task.allowed_colors[i % n_colors].clone(),
                task.allowed_symbols[i % n_symbols].clone(),
            ));
        }
    }
    Drawing::new(task.width, task.height, grid)
}

/// Mirror images of a cell under the task's symmetry rules
/// (the cell itself included).
fn symmetry_images(task: &Task, x: usize, y: usize) -> Vec<(usize, usize)> {
    let mut images = vec![(x, y)];
    for rule in &task.rules {
        if rule.kind != "symmetry" {
            continue;
        }
        match rule.get("axis") {
            "vertical" => images.push((task.width - 1 - x, y)),
            "horizontal" => images.push((x, task.height - 1 - y)),
            "both" => {
                images.push((task.width - 1 - x, y));
                images.push((x, task.height - 1 - y));
                images.push((task.width - 1 - x, task.height - 1 - y));
            }
            _ => {}
        }
    }
    images.sort_unstable();
    images.dedup();
    images
}

/// Tiling periods stated in the prompt, if any (first tiling
/// rule wins; generated tasks carry at most one).
fn tiling_periods(task: &Task) -> Option<(usize, usize)> {
    task.rules
        .iter()
        .find(|r| r.kind == "tiling")
        .and_then(|r| {
            match (
                r.get("period_x").parse::<usize>(),
                r.get("period_y").parse::<usize>(),
            ) {
                (Ok(px), Ok(py)) if px > 0 && py > 0 => Some((px, py)),
                _ => None,
            }
        })
}

fn position_symmetry_copy(task: &Task) -> Drawing {
    let mut grid = empty_grid(task);
    for (x, y, color, symbol) in position_pins(task) {
        for (ix, iy) in symmetry_images(task, x, y) {
            place(&mut grid, ix, iy, &color, &symbol);
        }
    }
    Drawing::new(task.width, task.height, grid)
}

fn tiling_copy_into(task: &Task, grid: &mut Grid, seeds: &[(usize, usize, String, String)]) {
    if let Some((px, py)) = tiling_periods(task) {
        for (x, y, color, symbol) in seeds {
            for cy in 0..task.height {
                if cy % py != y % py {
                    continue;
                }
                for cx in 0..task.width {
                    if cx % px == x % px {
                        place(grid, cx, cy, color, symbol);
                    }
                }
            }
        }
    } else {
        for (x, y, color, symbol) in seeds {
            place(grid, *x, *y, color, symbol);
        }
    }
}

fn position_tiling_copy(task: &Task) -> Drawing {
    let mut grid = empty_grid(task);
    tiling_copy_into(task, &mut grid, &position_pins(task));
    Drawing::new(task.width, task.height, grid)
}

/// Closure of the pins under both symmetry mirrors and tiling
/// translations: the strongest pure-copy strategy in the set.
fn position_closure_copy(task: &Task) -> Drawing {
    let mut seeds: Vec<(usize, usize, String, String)> = Vec::new();
    for (x, y, color, symbol) in position_pins(task) {
        for (ix, iy) in symmetry_images(task, x, y) {
            seeds.push((ix, iy, color.clone(), symbol.clone()));
        }
    }
    let mut grid = empty_grid(task);
    tiling_copy_into(task, &mut grid, &seeds);
    // Mirroring the tiled copies once more closes the group
    // generated by mirrors + translations on a finite grid for
    // the axis-aligned cases generated here; conflicts keep the
    // first writer, as everywhere in this module.
    let filled: Vec<(usize, usize, String, String)> = grid
        .iter()
        .enumerate()
        .flat_map(|(y, row)| {
            row.iter().enumerate().filter_map(move |(x, cell)| {
                cell.as_ref()
                    .map(|b| (x, y, b.color.clone(), b.symbol.clone()))
            })
        })
        .collect();
    for (x, y, color, symbol) in filled {
        for (ix, iy) in symmetry_images(task, x, y) {
            place(&mut grid, ix, iy, &color, &symbol);
        }
    }
    Drawing::new(task.width, task.height, grid)
}

/// Every cheap baseline's drawing for `task`, in
/// [`CHEAP_BASELINE_NAMES`] order.
pub fn cheap_baseline_drawings(task: &Task) -> Vec<(&'static str, Drawing)> {
    let template = if first_pair(task).is_some() {
        template_drawing(task)
    } else {
        Drawing::empty(task.width, task.height)
    };
    vec![
        ("all_empty", Drawing::empty(task.width, task.height)),
        (
            "all_filled_first",
            Drawing::new(task.width, task.height, fill_grid(task, &first_pair(task))),
        ),
        ("greedy", greedy_local_drawing(task)),
        ("template", template),
        ("position_only", position_only(task)),
        ("position_plus_fill_first", position_plus_fill_first(task)),
        ("exclusion_fill_first", exclusion_fill_first(task)),
        ("count_majority_fill", count_majority_fill(task)),
        ("checkerboard_phase0", checkerboard(task, 0)),
        ("checkerboard_phase1", checkerboard(task, 1)),
        ("position_symmetry_copy", position_symmetry_copy(task)),
        ("position_tiling_copy", position_tiling_copy(task)),
        ("position_closure_copy", position_closure_copy(task)),
    ]
}

/// One cheap baseline scored on one task by the real verifier.
#[derive(Clone, Debug, PartialEq)]
pub struct BaselineScore {
    /// Baseline name (see [`CHEAP_BASELINE_NAMES`]).
    pub name: &'static str,
    /// Drawing equals the ideal exactly (the admission event).
    pub solves_exact: bool,
    /// Every rule satisfied, whether or not the drawing is the
    /// ideal. On a proven-unique task, `all_rules_satisfied &&
    /// !solves_exact` would break the uniqueness claim.
    pub all_rules_satisfied: bool,
    /// Binary verdict from the verifier.
    pub verdict: f64,
    /// Rules satisfied (raw).
    pub rules_satisfied: usize,
    /// Total rules.
    pub rules_total: usize,
    /// Contentful (witnessed) rules satisfied.
    pub contentful_rules_satisfied: usize,
    /// Cells matching the ideal (content, empties included).
    pub cells_matching: usize,
    /// Total cells.
    pub cells_total: usize,
    /// `cells_matching / cells_total`.
    pub content_score: f64,
}

impl BaselineScore {
    /// Raw rules share in `[0, 1]` (0 when there are no rules).
    pub fn rules_share(&self) -> f64 {
        if self.rules_total == 0 {
            0.0
        } else {
            self.rules_satisfied as f64 / self.rules_total as f64
        }
    }

    /// Contentful rules share in `[0, 1]`.
    pub fn contentful_share(&self) -> f64 {
        if self.rules_total == 0 {
            0.0
        } else {
            self.contentful_rules_satisfied as f64 / self.rules_total as f64
        }
    }
}

/// Score every cheap baseline on `task`.
pub fn cheap_baseline_scores(task: &Task) -> Vec<BaselineScore> {
    cheap_baseline_drawings(task)
        .into_iter()
        .map(|(name, drawing)| {
            let result = verify_drawing(task, &drawing);
            BaselineScore {
                name,
                solves_exact: drawing == task.ideal,
                all_rules_satisfied: result.all_satisfied,
                verdict: result.verdict,
                rules_satisfied: result.rules_satisfied,
                rules_total: result.rules_total,
                contentful_rules_satisfied: result.contentful_rules_satisfied,
                cells_matching: result.cells_matching,
                cells_total: result.cells_total,
                content_score: result.content_score,
            }
        })
        .collect()
}

/// Admission-gate outcome for one task.
#[derive(Clone, Debug)]
pub struct TaskGate {
    /// Task id.
    pub task_id: String,
    /// Grid width.
    pub width: usize,
    /// Grid height.
    pub height: usize,
    /// Whether the task claims proven uniqueness.
    pub proven_unique_claimed: bool,
    /// Admitted iff no cheap baseline solves it exactly.
    pub admitted: bool,
    /// Cheap baselines that reproduce the ideal exactly.
    pub violations: Vec<&'static str>,
    /// Cheap baselines satisfying every rule without equalling
    /// the ideal on a uniqueness-claiming task: each one breaks
    /// the uniqueness claim and must be investigated, not
    /// averaged away.
    pub uniqueness_broken_by: Vec<&'static str>,
    /// Baseline with the highest content score.
    pub best_content_baseline: &'static str,
    /// Highest cheap content score.
    pub best_content_score: f64,
    /// Highest cheap raw rules share.
    pub best_rules_share: f64,
    /// Highest cheap contentful rules share.
    pub best_contentful_share: f64,
    /// All cheap scores, in [`CHEAP_BASELINE_NAMES`] order.
    pub scores: Vec<BaselineScore>,
}

/// Run the admission gate on one task.
pub fn gate_task(task: &Task) -> TaskGate {
    let scores = cheap_baseline_scores(task);
    let violations: Vec<&'static str> = scores
        .iter()
        .filter(|s| s.solves_exact)
        .map(|s| s.name)
        .collect();
    let uniqueness_broken_by: Vec<&'static str> = if task.unique {
        scores
            .iter()
            .filter(|s| s.all_rules_satisfied && !s.solves_exact)
            .map(|s| s.name)
            .collect()
    } else {
        Vec::new()
    };
    let best = scores
        .iter()
        .max_by(|a, b| a.content_score.total_cmp(&b.content_score));
    TaskGate {
        task_id: task.task_id.clone(),
        width: task.width,
        height: task.height,
        proven_unique_claimed: task.unique,
        admitted: violations.is_empty(),
        violations,
        uniqueness_broken_by,
        best_content_baseline: best.map_or("none", |s| s.name),
        best_content_score: best.map_or(0.0, |s| s.content_score),
        best_rules_share: scores.iter().map(|s| s.rules_share()).fold(0.0, f64::max),
        best_contentful_share: scores
            .iter()
            .map(|s| s.contentful_share())
            .fold(0.0, f64::max),
        scores,
    }
}

/// Per-baseline aggregate over a gated batch.
#[derive(Clone, Debug)]
pub struct BaselineAggregate {
    /// Baseline name.
    pub name: &'static str,
    /// Tasks solved exactly.
    pub solves: usize,
    /// Mean content score.
    pub mean_content_score: f64,
    /// Maximum content score.
    pub max_content_score: f64,
    /// Mean raw rules share.
    pub mean_rules_share: f64,
    /// Maximum raw rules share.
    pub max_rules_share: f64,
    /// Mean contentful rules share.
    pub mean_contentful_share: f64,
}

/// Admission-gate report over a batch.
#[derive(Clone, Debug)]
pub struct BatchGateReport {
    /// Tasks gated.
    pub n_tasks: usize,
    /// Tasks claiming proven uniqueness (the headline subset
    /// the admission claim is about).
    pub n_proven_unique_claimed: usize,
    /// Tasks admitted (no cheap exact solve).
    pub admitted: usize,
    /// Tasks rejected (at least one cheap exact solve).
    pub rejected: usize,
    /// Every `(task_id, baseline)` exact-solve violation.
    pub violations: Vec<(String, &'static str)>,
    /// Every `(task_id, baseline)` uniqueness-breaking event.
    pub uniqueness_broken: Vec<(String, &'static str)>,
    /// Per-baseline aggregates, in [`CHEAP_BASELINE_NAMES`] order.
    pub per_baseline: Vec<BaselineAggregate>,
    /// Mean over tasks of the best cheap content score.
    pub mean_best_content_score: f64,
    /// Maximum over tasks of the best cheap content score.
    pub max_best_content_score: f64,
    /// Tasks whose best cheap content score is at least 0.90
    /// (near-miss count; reported, not an admission rule).
    pub tasks_best_content_ge_090: usize,
    /// Tasks whose best cheap content score is at least 0.75.
    pub tasks_best_content_ge_075: usize,
    /// Mean over tasks of the best cheap raw rules share.
    pub mean_best_rules_share: f64,
    /// Maximum over tasks of the best cheap raw rules share.
    pub max_best_rules_share: f64,
    /// Per-task gate outcomes, input order.
    pub task_gates: Vec<TaskGate>,
}

impl BatchGateReport {
    /// One-line summary.
    pub fn summary(&self) -> String {
        format!(
            "gate: tasks={} proven_unique_claimed={} admitted={} rejected={} violations={} uniqueness_broken={} mean_best_content={:.4} max_best_content={:.4} best_content>=0.90:{} >=0.75:{} mean_best_rules_share={:.4} max_best_rules_share={:.4}",
            self.n_tasks,
            self.n_proven_unique_claimed,
            self.admitted,
            self.rejected,
            self.violations.len(),
            self.uniqueness_broken.len(),
            self.mean_best_content_score,
            self.max_best_content_score,
            self.tasks_best_content_ge_090,
            self.tasks_best_content_ge_075,
            self.mean_best_rules_share,
            self.max_best_rules_share,
        )
    }
}

/// Run the admission gate over a batch.
pub fn gate_batch(tasks: &[Task]) -> BatchGateReport {
    let task_gates: Vec<TaskGate> = tasks.iter().map(gate_task).collect();
    let n = task_gates.len();
    let mean = |values: &[f64]| {
        if values.is_empty() {
            0.0
        } else {
            values.iter().sum::<f64>() / values.len() as f64
        }
    };
    let per_baseline = CHEAP_BASELINE_NAMES
        .iter()
        .map(|name| {
            let scores: Vec<&BaselineScore> = task_gates
                .iter()
                .filter_map(|g| g.scores.iter().find(|s| s.name == *name))
                .collect();
            BaselineAggregate {
                name,
                solves: scores.iter().filter(|s| s.solves_exact).count(),
                mean_content_score: mean(
                    &scores.iter().map(|s| s.content_score).collect::<Vec<_>>(),
                ),
                max_content_score: scores.iter().map(|s| s.content_score).fold(0.0, f64::max),
                mean_rules_share: mean(&scores.iter().map(|s| s.rules_share()).collect::<Vec<_>>()),
                max_rules_share: scores.iter().map(|s| s.rules_share()).fold(0.0, f64::max),
                mean_contentful_share: mean(
                    &scores
                        .iter()
                        .map(|s| s.contentful_share())
                        .collect::<Vec<_>>(),
                ),
            }
        })
        .collect();
    BatchGateReport {
        n_tasks: n,
        n_proven_unique_claimed: task_gates
            .iter()
            .filter(|g| g.proven_unique_claimed)
            .count(),
        admitted: task_gates.iter().filter(|g| g.admitted).count(),
        rejected: task_gates.iter().filter(|g| !g.admitted).count(),
        violations: task_gates
            .iter()
            .flat_map(|g| {
                g.violations
                    .iter()
                    .map(|b| (g.task_id.clone(), *b))
                    .collect::<Vec<_>>()
            })
            .collect(),
        uniqueness_broken: task_gates
            .iter()
            .flat_map(|g| {
                g.uniqueness_broken_by
                    .iter()
                    .map(|b| (g.task_id.clone(), *b))
                    .collect::<Vec<_>>()
            })
            .collect(),
        per_baseline,
        mean_best_content_score: mean(
            &task_gates
                .iter()
                .map(|g| g.best_content_score)
                .collect::<Vec<_>>(),
        ),
        max_best_content_score: task_gates
            .iter()
            .map(|g| g.best_content_score)
            .fold(0.0, f64::max),
        tasks_best_content_ge_090: task_gates
            .iter()
            .filter(|g| g.best_content_score >= 0.90)
            .count(),
        tasks_best_content_ge_075: task_gates
            .iter()
            .filter(|g| g.best_content_score >= 0.75)
            .count(),
        mean_best_rules_share: mean(
            &task_gates
                .iter()
                .map(|g| g.best_rules_share)
                .collect::<Vec<_>>(),
        ),
        max_best_rules_share: task_gates
            .iter()
            .map(|g| g.best_rules_share)
            .fold(0.0, f64::max),
        task_gates,
    }
}

// ---------------------------------------------------------------------------
// Layout variants
// ---------------------------------------------------------------------------

/// A layout transform of the whole task: ideal cells and every
/// rule are mapped together, so the variant is the same task in
/// a different orientation -- when the rule vocabulary can say
/// so exactly (see [`transform_task`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutTransform {
    /// Mirror left-right: `(x, y) -> (W-1-x, y)`.
    MirrorHorizontal,
    /// Mirror top-bottom: `(x, y) -> (x, H-1-y)`.
    MirrorVertical,
    /// Rotate 180 degrees: `(x, y) -> (W-1-x, H-1-y)`.
    Rotate180,
    /// Transpose: `(x, y) -> (y, x)`, dimensions swap.
    Transpose,
    /// Rotate 90 degrees clockwise: `(x, y) -> (H-1-y, x)`,
    /// dimensions swap.
    Rotate90Clockwise,
}

impl LayoutTransform {
    /// Short variant name used in ids and reports.
    pub fn name(&self) -> &'static str {
        match self {
            LayoutTransform::MirrorHorizontal => "mirror_h",
            LayoutTransform::MirrorVertical => "mirror_v",
            LayoutTransform::Rotate180 => "rotate180",
            LayoutTransform::Transpose => "transpose",
            LayoutTransform::Rotate90Clockwise => "rotate90",
        }
    }

    /// Whether the transform swaps the grid dimensions.
    fn swaps_axes(&self) -> bool {
        matches!(
            self,
            LayoutTransform::Transpose | LayoutTransform::Rotate90Clockwise
        )
    }

    fn map(&self, x: usize, y: usize, width: usize, height: usize) -> (usize, usize) {
        match self {
            LayoutTransform::MirrorHorizontal => (width - 1 - x, y),
            LayoutTransform::MirrorVertical => (x, height - 1 - y),
            LayoutTransform::Rotate180 => (width - 1 - x, height - 1 - y),
            LayoutTransform::Transpose => (y, x),
            LayoutTransform::Rotate90Clockwise => (height - 1 - y, x),
        }
    }

    fn new_dims(&self, width: usize, height: usize) -> (usize, usize) {
        if self.swaps_axes() {
            (height, width)
        } else {
            (width, height)
        }
    }
}

fn rule_with(rule: &Rule, changes: &[(&str, String)]) -> Rule {
    let params: Vec<(&str, &str)> = rule
        .params
        .iter()
        .map(|(k, v)| {
            let value = changes
                .iter()
                .find(|(key, _)| key == k)
                .map_or(v.as_str(), |(_, new)| new.as_str());
            (k.as_str(), value)
        })
        .collect();
    Rule::from_pairs(&rule.kind, &params)
}

/// Map one rule under a layout transform, or explain why its
/// semantics is not representable afterwards:
///
/// * `count`/`percentage`/`mixed`/`equal_division` are
///   position-free: unchanged under every transform.
/// * `adjacency_*`: direction vocabulary is `any`/`left`/
///   `right` and radius 2 is horizontal-only, so a horizontal
///   neighbour relation has no vertical spelling. Mirror/
///   rotate-180 keep it horizontal (`left`/`right` swap where
///   the x axis flips); transpose/rotate-90 are representable
///   only for radius 1, direction `any` (the 4-neighbourhood
///   is invariant as a set).
/// * `position`/`exclusion`: coordinates map directly.
/// * `symmetry`: axis unchanged under mirrors/rotate-180,
///   `vertical`/`horizontal` swap under transpose/rotate-90.
/// * `tiling`: periods swap exactly when the axes swap.
/// * `construction` (pyramid: apex, widening downward) is
///   representable only under mirror-horizontal, which maps a
///   downward pyramid to a downward pyramid. Every other
///   transform yields an upward/sideways pyramid the vocabulary
///   cannot state, so those variants are inapplicable rather
///   than silently redefined.
fn transform_rule(task: &Task, rule: &Rule, transform: LayoutTransform) -> Result<Rule, String> {
    let (w, h) = (task.width, task.height);
    let coord = |x: usize, y: usize| transform.map(x, y, w, h);
    match rule.kind.as_str() {
        "count" | "percentage" | "mixed" | "equal_division" => Ok(rule.clone()),
        "adjacency_ban" | "adjacency_require" => {
            let direction = rule.get("direction");
            let radius = rule.get("radius");
            if transform.swaps_axes() {
                if radius == "1" && direction == "any" {
                    Ok(rule.clone())
                } else {
                    Err(format!(
                        "{} radius={radius} direction={direction} is horizontal-only; {} would need a vertical spelling the rule vocabulary does not have",
                        rule.kind,
                        transform.name()
                    ))
                }
            } else if matches!(
                transform,
                LayoutTransform::MirrorHorizontal | LayoutTransform::Rotate180
            ) {
                let flipped = match direction {
                    "left" => "right",
                    "right" => "left",
                    other => other,
                };
                Ok(rule_with(rule, &[("direction", flipped.to_string())]))
            } else {
                Ok(rule.clone())
            }
        }
        "position" => {
            let x: usize = rule.get("x").parse().map_err(|_| "bad position x")?;
            let y: usize = rule.get("y").parse().map_err(|_| "bad position y")?;
            let (nx, ny) = coord(x, y);
            Ok(rule_with(
                rule,
                &[("x", nx.to_string()), ("y", ny.to_string())],
            ))
        }
        "symmetry" => {
            if transform.swaps_axes() {
                let axis = match rule.get("axis") {
                    "vertical" => "horizontal",
                    "horizontal" => "vertical",
                    other => other,
                };
                Ok(rule_with(rule, &[("axis", axis.to_string())]))
            } else {
                Ok(rule.clone())
            }
        }
        "tiling" => {
            if transform.swaps_axes() {
                Ok(rule_with(
                    rule,
                    &[
                        ("period_x", rule.get("period_y").to_string()),
                        ("period_y", rule.get("period_x").to_string()),
                    ],
                ))
            } else {
                Ok(rule.clone())
            }
        }
        "exclusion" => {
            let parse = |key: &str| -> Result<usize, String> {
                rule.get(key)
                    .parse::<usize>()
                    .map_err(|_| format!("bad exclusion {key}"))
            };
            let (ax, ay) = coord(parse("x0")?, parse("y0")?);
            let (bx, by) = coord(parse("x1")?, parse("y1")?);
            Ok(rule_with(
                rule,
                &[
                    ("x0", ax.min(bx).to_string()),
                    ("y0", ay.min(by).to_string()),
                    ("x1", ax.max(bx).to_string()),
                    ("y1", ay.max(by).to_string()),
                ],
            ))
        }
        "construction" => {
            if transform == LayoutTransform::MirrorHorizontal {
                let apex_x: usize = rule
                    .get("apex_x")
                    .parse()
                    .map_err(|_| "bad construction apex_x")?;
                Ok(rule_with(rule, &[("apex_x", (w - 1 - apex_x).to_string())]))
            } else {
                Err(format!(
                    "construction pyramid (apex, widening downward) under {} is not a downward pyramid; the rule vocabulary cannot state it",
                    transform.name()
                ))
            }
        }
        other => Err(format!("unknown rule kind {other}")),
    }
}

/// Build the layout variant of `task`, or return the reason it
/// is not representable. The returned task carries
/// `unique = false`: uniqueness of the variant must be
/// re-proven by the caller, never inherited. The shape label is
/// carried over (it is prompt metadata; for `pyramid` only
/// mirror-horizontal is applicable, matching the construction
/// rule), and description/prompt are regenerated so the variant
/// is a complete, issuable task once re-proven.
pub fn transform_task(task: &Task, transform: LayoutTransform) -> Result<Task, String> {
    if task.shape_kind == "pyramid" && transform != LayoutTransform::MirrorHorizontal {
        return Err(format!(
            "shape_kind pyramid under {} is not a downward pyramid",
            transform.name()
        ));
    }
    let rules: Vec<Rule> = task
        .rules
        .iter()
        .map(|rule| transform_rule(task, rule, transform))
        .collect::<Result<_, _>>()?;
    let (new_width, new_height) = transform.new_dims(task.width, task.height);
    let ideal = Drawing::from_cells(
        new_width,
        new_height,
        task.ideal.filled_cells().into_iter().map(|b| {
            let (nx, ny) = transform.map(b.x, b.y, task.width, task.height);
            Block::new(nx, ny, b.color.clone(), b.symbol.clone())
        }),
    );
    let mut variant = Task::new(
        format!("{}-{}", task.task_id, transform.name()),
        task.seed,
        new_width,
        new_height,
        task.shape_kind.clone(),
        task.symbol_mode.clone(),
        task.allowed_symbols.clone(),
        task.allowed_colors.clone(),
        rules,
        ideal,
    );
    variant.position_rule_fraction = task.position_rule_fraction;
    variant.description = engine_text::textgen::describe(&variant);
    variant.prompt = engine_text::textgen::prompt(&variant);
    Ok(variant)
}

// ---------------------------------------------------------------------------
// Variant-drop audit
// ---------------------------------------------------------------------------

/// Which variants to audit.
#[derive(Clone, Debug)]
pub struct VariantOptions {
    /// Include the colour/symbol permutation variant.
    pub relabel: bool,
    /// Layout transforms to include.
    pub transforms: Vec<LayoutTransform>,
    /// Base seed for relabel permutations (per-task seed is
    /// derived deterministically from it and the task index).
    pub relabel_seed: u64,
}

impl Default for VariantOptions {
    fn default() -> Self {
        VariantOptions {
            relabel: true,
            transforms: vec![
                LayoutTransform::MirrorHorizontal,
                LayoutTransform::Transpose,
                LayoutTransform::Rotate90Clockwise,
            ],
            relabel_seed: 20261219,
        }
    }
}

/// One task under one variant.
#[derive(Clone, Debug)]
pub struct VariantOutcome {
    /// Original task id.
    pub task_id: String,
    /// Variant name (`relabel`, `mirror_h`, ...).
    pub variant: String,
    /// Whether the variant is representable for this task.
    pub applicable: bool,
    /// Why not, when inapplicable.
    pub invalid_reason: Option<String>,
    /// Transformed ideal satisfies every transformed rule.
    pub ideal_satisfies_all: bool,
    /// Propagation prover status on the variant
    /// (`proven`/`stalled`/`contradiction`/`not_run`).
    pub prove_status: String,
    /// Uniqueness re-proven for the variant (never inherited).
    pub uniqueness_reproven: bool,
    /// Cheap baselines solving the variant exactly.
    pub cheap_solves: Vec<&'static str>,
    /// Best cheap content score on the variant.
    pub best_content_score: f64,
    /// Best cheap raw rules share on the variant.
    pub best_rules_share: f64,
    /// Best cheap content score on the original task.
    pub original_best_content_score: f64,
    /// Best cheap raw rules share on the original task.
    pub original_best_rules_share: f64,
    /// `best_content_score - original_best_content_score`;
    /// positive means the shortcut got stronger on the variant.
    pub content_delta: f64,
    /// `best_rules_share - original_best_rules_share`.
    pub rules_share_delta: f64,
}

/// Aggregate over one variant kind.
#[derive(Clone, Debug)]
pub struct VariantAggregate {
    /// Variant name.
    pub variant: String,
    /// Tasks attempted.
    pub attempted: usize,
    /// Variants representable.
    pub applicable: usize,
    /// Variants not representable.
    pub inapplicable: usize,
    /// Inapplicability reasons with counts, sorted.
    pub invalid_reasons: Vec<(String, usize)>,
    /// Applicable variants whose ideal satisfies all rules.
    pub ideal_satisfies_all: usize,
    /// Applicable variants with uniqueness re-proven.
    pub uniqueness_reproven: usize,
    /// Applicable variants a cheap baseline solves exactly.
    pub cheap_solve_tasks: usize,
    /// Of those, variants whose original task no cheap baseline
    /// solved: shortcut success created by the variant.
    pub new_cheap_solve_tasks: usize,
    /// Mean content delta over applicable variants.
    pub mean_content_delta: f64,
    /// Maximum content delta (largest shortcut jump).
    pub max_content_delta: f64,
    /// Applicable variants with content delta above 0.10.
    pub content_jumps_gt_010: usize,
    /// Mean rules-share delta over applicable variants.
    pub mean_rules_share_delta: f64,
    /// Maximum rules-share delta.
    pub max_rules_share_delta: f64,
}

impl VariantAggregate {
    /// One-line summary.
    pub fn summary(&self) -> String {
        format!(
            "variant {}: attempted={} applicable={} inapplicable={} ideal_ok={}/{} reproven={}/{} cheap_solves={} new_cheap_solves={} mean_content_delta={:.6} max_content_delta={:.6} jumps>0.10:{} mean_rules_delta={:.6} max_rules_delta={:.6}",
            self.variant,
            self.attempted,
            self.applicable,
            self.inapplicable,
            self.ideal_satisfies_all,
            self.applicable,
            self.uniqueness_reproven,
            self.applicable,
            self.cheap_solve_tasks,
            self.new_cheap_solve_tasks,
            self.mean_content_delta,
            self.max_content_delta,
            self.content_jumps_gt_010,
            self.mean_rules_share_delta,
            self.max_rules_share_delta,
        )
    }
}

/// Variant-drop report over a batch.
#[derive(Clone, Debug)]
pub struct VariantReport {
    /// Per-variant aggregates, in option order.
    pub aggregates: Vec<VariantAggregate>,
    /// Every per-task outcome.
    pub outcomes: Vec<VariantOutcome>,
}

fn audit_one_variant(
    task: &Task,
    original: &TaskGate,
    variant_name: &str,
    variant: Result<Task, String>,
) -> VariantOutcome {
    let base = VariantOutcome {
        task_id: task.task_id.clone(),
        variant: variant_name.to_string(),
        applicable: false,
        invalid_reason: None,
        ideal_satisfies_all: false,
        prove_status: "not_run".to_string(),
        uniqueness_reproven: false,
        cheap_solves: Vec::new(),
        best_content_score: 0.0,
        best_rules_share: 0.0,
        original_best_content_score: original.best_content_score,
        original_best_rules_share: original.best_rules_share,
        content_delta: 0.0,
        rules_share_delta: 0.0,
    };
    let mut variant = match variant {
        Ok(variant) => variant,
        Err(reason) => {
            return VariantOutcome {
                invalid_reason: Some(reason),
                ..base
            }
        }
    };
    let ideal_satisfies_all = check_rules(&variant.rules, &variant.ideal)
        .iter()
        .all(|r| r.satisfied);
    let proof = prove_unique(
        &variant.rules,
        &variant.ideal,
        variant.width,
        variant.height,
        &variant.allowed_colors,
        &variant.allowed_symbols,
        true,
    );
    let reproven = proof.status == "proven";
    // Score the variant under its own proven status: the unique
    // flag is set from the re-proof, and text regenerated so
    // the variant task is internally consistent.
    variant.unique = reproven;
    variant.uniqueness_method = if reproven {
        "propagation".to_string()
    } else {
        "variant-unproven".to_string()
    };
    variant.description = engine_text::textgen::describe(&variant);
    variant.prompt = engine_text::textgen::prompt(&variant);
    let gate = gate_task(&variant);
    VariantOutcome {
        applicable: true,
        ideal_satisfies_all,
        prove_status: proof.status,
        uniqueness_reproven: reproven,
        cheap_solves: gate.violations,
        best_content_score: gate.best_content_score,
        best_rules_share: gate.best_rules_share,
        content_delta: gate.best_content_score - original.best_content_score,
        rules_share_delta: gate.best_rules_share - original.best_rules_share,
        ..base
    }
}

/// Audit every task under every requested variant. Original
/// cheap scores are computed once per task and reused as the
/// delta baseline.
pub fn audit_variants(tasks: &[Task], options: &VariantOptions) -> VariantReport {
    let originals: Vec<TaskGate> = tasks.iter().map(gate_task).collect();
    let mut variant_names: Vec<String> = Vec::new();
    if options.relabel {
        variant_names.push("relabel".to_string());
    }
    for transform in &options.transforms {
        variant_names.push(transform.name().to_string());
    }
    let mut outcomes: Vec<VariantOutcome> = Vec::new();
    for (index, task) in tasks.iter().enumerate() {
        if options.relabel {
            let seed = options
                .relabel_seed
                .wrapping_add((index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let mut variant = relabel_task(task, seed);
            // relabel_task copies the uniqueness claim; strip it
            // so the audit re-proves rather than inherits.
            variant.unique = false;
            outcomes.push(audit_one_variant(
                task,
                &originals[index],
                "relabel",
                Ok(variant),
            ));
        }
        for transform in &options.transforms {
            outcomes.push(audit_one_variant(
                task,
                &originals[index],
                transform.name(),
                transform_task(task, *transform),
            ));
        }
    }
    let aggregates = variant_names
        .iter()
        .map(|name| {
            let mine: Vec<&VariantOutcome> =
                outcomes.iter().filter(|o| &o.variant == name).collect();
            let applicable: Vec<&&VariantOutcome> = mine.iter().filter(|o| o.applicable).collect();
            let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
            for outcome in mine.iter().filter(|o| !o.applicable) {
                if let Some(reason) = &outcome.invalid_reason {
                    *reasons.entry(reason.clone()).or_default() += 1;
                }
            }
            let mean = |values: Vec<f64>| {
                if values.is_empty() {
                    0.0
                } else {
                    values.iter().sum::<f64>() / values.len() as f64
                }
            };
            VariantAggregate {
                variant: name.clone(),
                attempted: mine.len(),
                applicable: applicable.len(),
                inapplicable: mine.len() - applicable.len(),
                invalid_reasons: reasons.into_iter().collect(),
                ideal_satisfies_all: applicable.iter().filter(|o| o.ideal_satisfies_all).count(),
                uniqueness_reproven: applicable.iter().filter(|o| o.uniqueness_reproven).count(),
                cheap_solve_tasks: applicable
                    .iter()
                    .filter(|o| !o.cheap_solves.is_empty())
                    .count(),
                new_cheap_solve_tasks: applicable
                    .iter()
                    .filter(|o| {
                        !o.cheap_solves.is_empty()
                            && originals
                                .iter()
                                .find(|g| g.task_id == o.task_id)
                                .is_some_and(|g| g.admitted)
                    })
                    .count(),
                mean_content_delta: mean(applicable.iter().map(|o| o.content_delta).collect()),
                max_content_delta: applicable
                    .iter()
                    .map(|o| o.content_delta)
                    .fold(f64::NEG_INFINITY, f64::max),
                content_jumps_gt_010: applicable.iter().filter(|o| o.content_delta > 0.10).count(),
                mean_rules_share_delta: mean(
                    applicable.iter().map(|o| o.rules_share_delta).collect(),
                ),
                max_rules_share_delta: applicable
                    .iter()
                    .map(|o| o.rules_share_delta)
                    .fold(f64::NEG_INFINITY, f64::max),
            }
        })
        .collect();
    VariantReport {
        aggregates,
        outcomes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::program::Rule;

    fn task_with(
        shape: &str,
        width: usize,
        height: usize,
        rules: Vec<Rule>,
        ideal: Drawing,
    ) -> Task {
        Task::new(
            "TEST",
            0,
            width,
            height,
            shape,
            "constrained",
            vec!["*".into(), "#".into()],
            vec!["red".into(), "blue".into()],
            rules,
            ideal,
        )
    }

    fn rule(kind: &str, pairs: &[(&str, &str)]) -> Rule {
        Rule::from_pairs(kind, pairs)
    }

    #[test]
    fn gate_rejects_task_a_cheap_fill_solves_and_names_it() {
        // Ideal is the all-filled first pair: admission must fail
        // and the violating baselines must be named.
        let ideal = Drawing::from_cells(
            2,
            2,
            (0..2).flat_map(|y| (0..2).map(move |x| Block::new(x, y, "red", "*"))),
        );
        let task = task_with(
            "rectangle_solid",
            2,
            2,
            vec![
                rule(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "4"),
                        ("op", "=="),
                    ],
                ),
                rule(
                    "count",
                    &[
                        ("target", "symbol"),
                        ("value", "*"),
                        ("n", "4"),
                        ("op", "=="),
                    ],
                ),
            ],
            ideal,
        );
        let gate = gate_task(&task);
        assert!(!gate.admitted);
        assert!(gate.violations.contains(&"all_filled_first"));
        assert!(gate.violations.contains(&"count_majority_fill"));
        assert_eq!(gate.best_content_score, 1.0);
        let report = gate_batch(std::slice::from_ref(&task));
        assert_eq!(report.rejected, 1);
        assert!(!report.violations.is_empty());
    }

    #[test]
    fn gate_flags_all_satisfied_but_not_ideal_on_unique_claim() {
        // Exclusion-only task claiming uniqueness: all_empty
        // satisfies every rule but is not the ideal, which would
        // break the uniqueness claim. The gate must flag it even
        // though no baseline solves exactly.
        let ideal = Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]);
        let mut task = task_with(
            "irregular",
            2,
            2,
            vec![rule(
                "exclusion",
                &[("x0", "1"), ("y0", "0"), ("x1", "1"), ("y1", "1")],
            )],
            ideal,
        );
        task.unique = true;
        let gate = gate_task(&task);
        assert!(gate.uniqueness_broken_by.contains(&"all_empty"));
    }

    #[test]
    fn empty_batch_gate_is_zeroed_not_panic() {
        let report = gate_batch(&[]);
        assert_eq!(report.n_tasks, 0);
        assert_eq!(report.admitted, 0);
        assert_eq!(report.per_baseline.len(), CHEAP_BASELINE_NAMES.len());
        let variants = audit_variants(&[], &VariantOptions::default());
        assert!(variants.outcomes.is_empty());
        assert_eq!(variants.aggregates.len(), 4);
    }

    #[test]
    fn construction_and_horizontal_adjacency_limit_layout_variants() {
        // Pyramid construction: only mirror_h is representable.
        let ideal = Drawing::from_cells(
            3,
            2,
            [
                Block::new(1, 0, "red", "*"),
                Block::new(0, 1, "red", "*"),
                Block::new(1, 1, "red", "*"),
                Block::new(2, 1, "red", "*"),
            ],
        );
        let task = task_with(
            "pyramid",
            3,
            2,
            vec![rule(
                "construction",
                &[
                    ("shape", "pyramid"),
                    ("apex_x", "1"),
                    ("apex_y", "0"),
                    ("rows", "2"),
                ],
            )],
            ideal,
        );
        let mirrored = transform_task(&task, LayoutTransform::MirrorHorizontal).unwrap();
        assert!(check_rules(&mirrored.rules, &mirrored.ideal)
            .iter()
            .all(|r| r.satisfied));
        for transform in [
            LayoutTransform::MirrorVertical,
            LayoutTransform::Rotate180,
            LayoutTransform::Transpose,
            LayoutTransform::Rotate90Clockwise,
        ] {
            assert!(
                transform_task(&task, transform).is_err(),
                "{} must be inapplicable for a pyramid",
                transform.name()
            );
        }

        // Radius-2 adjacency is horizontal-only: transpose and
        // rotate90 inapplicable, mirror_h swaps left/right.
        let ideal = Drawing::from_cells(3, 1, [Block::new(0, 0, "red", "*")]);
        let task = task_with(
            "line",
            3,
            1,
            vec![rule(
                "adjacency_ban",
                &[
                    ("first", "color:red"),
                    ("second", "color:blue"),
                    ("direction", "left"),
                    ("radius", "2"),
                ],
            )],
            ideal,
        );
        assert!(transform_task(&task, LayoutTransform::Transpose).is_err());
        assert!(transform_task(&task, LayoutTransform::Rotate90Clockwise).is_err());
        let mirrored = transform_task(&task, LayoutTransform::MirrorHorizontal).unwrap();
        assert_eq!(mirrored.rules[0].get("direction"), "right");
        // Radius-1 any-direction adjacency transposes fine.
        let task = task_with(
            "line",
            3,
            1,
            vec![rule(
                "adjacency_require",
                &[
                    ("first", "color:red"),
                    ("second", "symbol:*"),
                    ("direction", "any"),
                    ("radius", "1"),
                ],
            )],
            Drawing::from_cells(
                3,
                1,
                [Block::new(0, 0, "red", "*"), Block::new(1, 0, "blue", "*")],
            ),
        );
        assert!(check_rules(&task.rules, &task.ideal)
            .iter()
            .all(|r| r.satisfied));
        let transposed = transform_task(&task, LayoutTransform::Transpose).unwrap();
        assert_eq!((transposed.width, transposed.height), (1, 3));
        assert!(check_rules(&transposed.rules, &transposed.ideal)
            .iter()
            .all(|r| r.satisfied));
    }

    #[test]
    fn layout_transforms_are_involutions_or_order_four() {
        // A task exercising position, exclusion, symmetry,
        // tiling and count together.
        let ideal = Drawing::from_cells(
            4,
            3,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(3, 0, "red", "*"),
                Block::new(1, 2, "blue", "#"),
                Block::new(2, 2, "blue", "#"),
            ],
        );
        let task = task_with(
            "irregular",
            4,
            3,
            vec![
                rule(
                    "position",
                    &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
                ),
                rule(
                    "exclusion",
                    &[("x0", "0"), ("y0", "1"), ("x1", "0"), ("y1", "1")],
                ),
                rule("symmetry", &[("axis", "vertical")]),
                rule("tiling", &[("period_x", "3"), ("period_y", "2")]),
                rule(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "2"),
                        ("op", "=="),
                    ],
                ),
            ],
            ideal,
        );
        // Transpose swaps symmetry axis and tiling periods, and
        // the transformed ideal still satisfies everything.
        let transposed = transform_task(&task, LayoutTransform::Transpose).unwrap();
        assert_eq!((transposed.width, transposed.height), (3, 4));
        assert!(transposed
            .rules
            .iter()
            .any(|r| r.kind == "symmetry" && r.get("axis") == "horizontal"));
        assert!(transposed
            .rules
            .iter()
            .any(|r| r.kind == "tiling" && r.get("period_x") == "2" && r.get("period_y") == "3"));
        assert!(check_rules(&transposed.rules, &transposed.ideal)
            .iter()
            .all(|r| r.satisfied));
        // Involutions return the original ideal and rule set.
        for transform in [
            LayoutTransform::MirrorHorizontal,
            LayoutTransform::MirrorVertical,
            LayoutTransform::Rotate180,
            LayoutTransform::Transpose,
        ] {
            let once = transform_task(&task, transform).unwrap();
            let twice = transform_task(&once, transform).unwrap();
            assert_eq!(twice.ideal, task.ideal, "{}", transform.name());
            assert_eq!(twice.rules, task.rules, "{}", transform.name());
        }
        // Rotate90 has order four.
        let mut rotated = task.clone();
        for _ in 0..4 {
            rotated = transform_task(&rotated, LayoutTransform::Rotate90Clockwise).unwrap();
        }
        assert_eq!(rotated.ideal, task.ideal);
        assert_eq!(rotated.rules, task.rules);
        // Variants never inherit the uniqueness claim.
        let mut claimed = task.clone();
        claimed.unique = true;
        assert!(
            !transform_task(&claimed, LayoutTransform::MirrorHorizontal)
                .unwrap()
                .unique
        );
    }

    #[test]
    fn position_closure_copy_can_solve_and_gate_catches_it() {
        // Pins in one tiling period + tiling rule: the closure
        // copier reconstructs the whole ideal, so admission must
        // reject. This is the shortcut class the gate exists for.
        let mut cells = Vec::new();
        for y in 0..4 {
            for x in 0..4 {
                let (color, symbol) = if (x + y) % 2 == 0 {
                    ("red", "*")
                } else {
                    ("blue", "#")
                };
                cells.push(Block::new(x, y, color, symbol));
            }
        }
        let task = task_with(
            "checker",
            4,
            4,
            vec![
                rule("tiling", &[("period_x", "2"), ("period_y", "2")]),
                rule(
                    "position",
                    &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
                ),
                rule(
                    "position",
                    &[("x", "1"), ("y", "0"), ("color", "blue"), ("symbol", "#")],
                ),
                rule(
                    "position",
                    &[("x", "0"), ("y", "1"), ("color", "blue"), ("symbol", "#")],
                ),
                rule(
                    "position",
                    &[("x", "1"), ("y", "1"), ("color", "red"), ("symbol", "*")],
                ),
            ],
            Drawing::from_cells(4, 4, cells),
        );
        let gate = gate_task(&task);
        assert!(!gate.admitted);
        assert!(gate.violations.contains(&"position_tiling_copy"));
        assert!(gate.violations.contains(&"position_closure_copy"));
    }
}
