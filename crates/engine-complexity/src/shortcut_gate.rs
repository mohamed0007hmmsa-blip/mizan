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
//!
//! Corrupt input fails closed, never panics (2026-12-20 audit):
//! a hand-built task that is not structurally gateable (see
//! `gateable`) yields named 0x0 empty baseline drawings, no
//! scores, and a non-admitted gate outcome; layout transforms
//! return `Err` and variants are inapplicable with a reason.
//! The gate is the component meant to reject corrupt evidence,
//! so crashing on it would invert its purpose.

use engine_audit::audit::{greedy_local_drawing, relabel_task, template_drawing};
use engine_core::blocks::{is_valid_token, Block, Drawing, MAX_DRAWING_CELLS};
use engine_core::program::{Rule, Task};
use engine_rules::rules::{check_rules, validate_rule_params};
use engine_uniqueness::propagate::prove_unique;
use engine_uniqueness::uniqueness::verify_task_certificate;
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
        let (Some(x), Some(y), Some(color), Some(symbol)) = (
            rule.get_opt("x").and_then(|v| v.parse::<usize>().ok()),
            rule.get_opt("y").and_then(|v| v.parse::<usize>().ok()),
            rule.get_opt("color"),
            rule.get_opt("symbol"),
        ) else {
            continue;
        };
        if x < task.width && y < task.height {
            pins.push((x, y, color.to_string(), symbol.to_string()));
        }
    }
    pins
}

fn place(grid: &mut Grid, x: usize, y: usize, color: &str, symbol: &str) {
    // First writer wins: a later conflicting copy is exactly the
    // kind of inconsistency a cheap copier cannot resolve.
    // Bounds-checked: callers only pass in-grid cells on a
    // gateable task, but a copy helper must never be the panic.
    if let Some(cell) = grid.get_mut(y).and_then(|row| row.get_mut(x)) {
        if cell.is_none() {
            *cell = Some(Block::new(x, y, color.to_string(), symbol.to_string()));
        }
    }
}

fn position_only(task: &Task) -> Drawing {
    let mut grid = empty_grid(task);
    for (x, y, color, symbol) in position_pins(task) {
        // Pins are stated facts; a repeated pin overwrites.
        // Pins are filtered in-bounds; the checked access keeps
        // this helper panic-free even if that ever drifts.
        if let Some(cell) = grid.get_mut(y).and_then(|row| row.get_mut(x)) {
            *cell = Some(Block::new(x, y, color, symbol));
        }
    }
    Drawing::new(task.width, task.height, grid)
}

fn position_plus_fill_first(task: &Task) -> Drawing {
    let mut grid = fill_grid(task, &first_pair(task));
    for (x, y, color, symbol) in position_pins(task) {
        if let Some(cell) = grid.get_mut(y).and_then(|row| row.get_mut(x)) {
            *cell = Some(Block::new(x, y, color, symbol));
        }
    }
    Drawing::new(task.width, task.height, grid)
}

fn exclusion_fill_first(task: &Task) -> Drawing {
    let mut grid = fill_grid(task, &first_pair(task));
    for rule in &task.rules {
        if rule.kind != "exclusion" {
            continue;
        }
        let parse = |key: &str| rule.get_opt(key).and_then(|v| v.parse::<i64>().ok());
        let (Some(x0), Some(y0), Some(x1), Some(y1)) =
            (parse("x0"), parse("y0"), parse("x1"), parse("y1"))
        else {
            continue;
        };
        // Clamp the rectangle to the grid before iterating: a
        // corrupt exclusion spanning i64::MIN..=i64::MAX must not
        // loop (or allocate) forever.
        let (x0, x1) = (x0.max(0), x1.min(task.width.saturating_sub(1) as i64));
        let (y0, y1) = (y0.max(0), y1.min(task.height.saturating_sub(1) as i64));
        for y in y0..=y1 {
            for x in x0..=x1 {
                if x >= 0 && y >= 0 && (x as usize) < task.width && (y as usize) < task.height {
                    if let Some(cell) = grid
                        .get_mut(y as usize)
                        .and_then(|row| row.get_mut(x as usize))
                    {
                        *cell = None;
                    }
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
            "count"
                if rule.get_opt("target") == Some(target) && rule.get_opt("op") != Some("<=") =>
            {
                if let (Some(value), Some(n)) = (
                    rule.get_opt("value"),
                    rule.get_opt("n").and_then(|v| v.parse::<i64>().ok()),
                ) {
                    *demand.entry(value).or_default() =
                        demand.get(value).copied().unwrap_or(0).saturating_add(n);
                }
            }
            "equal_division" if rule.get_opt("target") == Some(target) => {
                if let (Some(values), Some(each)) = (
                    rule.get_opt("values"),
                    rule.get_opt("each").and_then(|v| v.parse::<i64>().ok()),
                ) {
                    for value in values.split(',') {
                        *demand.entry(value).or_default() =
                            demand.get(value).copied().unwrap_or(0).saturating_add(each);
                    }
                }
            }
            "mixed" if rule.get_opt("target") == Some(target) => {
                if let (Some(value), Some(n1)) = (
                    rule.get_opt("value1"),
                    rule.get_opt("n1").and_then(|v| v.parse::<i64>().ok()),
                ) {
                    *demand.entry(value).or_default() =
                        demand.get(value).copied().unwrap_or(0).saturating_add(n1);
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
    if task.width == 0 || task.height == 0 || x >= task.width || y >= task.height {
        return vec![(x, y)];
    }
    let mut images = vec![(x, y)];
    for rule in &task.rules {
        if rule.kind != "symmetry" {
            continue;
        }
        match rule.get_opt("axis").unwrap_or("") {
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
                r.get_opt("period_x").and_then(|v| v.parse::<usize>().ok()),
                r.get_opt("period_y").and_then(|v| v.parse::<usize>().ok()),
            ) {
                (Some(px), Some(py)) if px > 0 && py > 0 => Some((px, py)),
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

/// Largest grid the gate will materialise baselines for
/// (512x512, far above any issued task). A hand-built task
/// claiming more is corrupt for gating purposes: baselines are
/// refused rather than allocating unbounded grids.
pub const MAX_GATE_CELLS: usize = 262_144;

/// Largest alphabet pair count (`allowed_colors.len() *
/// allowed_symbols.len()`) the gate will score, and the
/// largest equal-division value list it will check. Issued
/// tasks use at most 8x8=64 pairs; the bound exists because
/// the variant prover materialises one domain bit per pair
/// per cell and the equal-division checker scans every filled
/// cell per listed value, so an unbounded hand-built alphabet
/// or value list is allocation/time amplification, not
/// evidence.
pub const MAX_GATE_ALPHABET_PAIRS: usize = 4096;

/// A token every downstream constructor accepts: a valid
/// alphabet token with no whitespace or control characters.
/// `is_valid_token` alone allows e.g. vertical-tab inside a
/// token, which `Block::new` accepts but the plain-token rule
/// constructor refuses -- a relabelled rule carrying such a
/// token panicked inside `Rule::from_pairs`.
fn plain_token(token: &str) -> bool {
    is_valid_token(token) && !token.chars().any(|c| c.is_whitespace() || c.is_control())
}

/// Alphabets are non-empty sets of plain tokens within the
/// pair bound. Duplicates are corrupt: they inflate the
/// prover domain and panic the checked task constructor a
/// relabelled variant is built through.
fn alphabets_gateable(task: &Task) -> bool {
    // Length bounds first: the duplicate scan below is
    // quadratic, so it must never run on an unbounded
    // hand-built alphabet.
    if task.allowed_colors.is_empty()
        || task.allowed_symbols.is_empty()
        || task.allowed_colors.len() > MAX_GATE_ALPHABET_PAIRS
        || task.allowed_symbols.len() > MAX_GATE_ALPHABET_PAIRS
        || task
            .allowed_colors
            .len()
            .saturating_mul(task.allowed_symbols.len())
            > MAX_GATE_ALPHABET_PAIRS
    {
        return false;
    }
    let set_ok = |alphabet: &[String]| {
        alphabet.iter().all(|t| plain_token(t))
            && alphabet
                .iter()
                .enumerate()
                .all(|(i, t)| !alphabet[..i].contains(t))
    };
    set_ok(&task.allowed_colors) && set_ok(&task.allowed_symbols)
}

/// The ideal is a real drawing of the declared size: storage
/// shape matches `width`/`height` exactly, every block sits
/// at its own cell, and its tokens are plain. A ragged ideal
/// was previously admitted whenever no baseline reproduced it
/// exactly, because the verifier reads missing cells as
/// mismatches instead of rejecting the evidence.
fn ideal_storage_ok(task: &Task) -> bool {
    task.ideal.width == task.width
        && task.ideal.height == task.height
        && task.ideal.cells.len() == task.height
        && task.ideal.cells.iter().all(|row| row.len() == task.width)
        && task.ideal.cells.iter().enumerate().all(|(y, row)| {
            row.iter().enumerate().all(|(x, cell)| match cell {
                Some(block) => {
                    block.x == x
                        && block.y == y
                        && plain_token(&block.color)
                        && plain_token(&block.symbol)
                }
                None => true,
            })
        })
}

/// One rule is safe to score: semantically valid in canonical
/// sorted storage, position pins inside the grid, and any
/// equal-division value list within the gate bound.
///
/// `validate_rule_params` is the load-bearing check, not
/// `Rule::try_new`: `try_new` sorts a copy of the params and
/// accepts a rule whose stored params are unsorted (or whose
/// target/op/axis/integers are semantically invalid), and the
/// original rule then panicked `check_rules` -- a gate meant
/// to reject corrupt input crashing on it (2026-12-20 audit).
/// Degenerate-but-defined ranges (negative counts, tiling
/// period 0, inverted exclusion, construction not fitting)
/// stay gateable: the checker defines their meaning and no
/// path here panics on them.
fn rule_gateable(task: &Task, rule: &Rule) -> bool {
    if validate_rule_params(rule).is_err() {
        return false;
    }
    match rule.kind.as_str() {
        "position" => match (
            rule.get_opt("x").and_then(|v| v.parse::<i64>().ok()),
            rule.get_opt("y").and_then(|v| v.parse::<i64>().ok()),
        ) {
            (Some(x), Some(y)) => {
                x >= 0 && y >= 0 && (x as usize) < task.width && (y as usize) < task.height
            }
            _ => false,
        },
        "equal_division" => rule
            .get_opt("values")
            .map(|values| values.split(',').count() <= MAX_GATE_ALPHABET_PAIRS)
            .unwrap_or(false),
        _ => true,
    }
}

/// Structural validity for gating (2026-12-20 adversarial
/// audit): identified task, known symbol mode, positive
/// bounded dims, ideal storage exact for those dims,
/// alphabets plain-token sets within the pair bound,
/// non-empty rule set with every rule semantically valid in
/// canonical sorted storage and position pins inside the
/// grid. Anything else is corrupt evidence and is never
/// admitted, however the baselines would have scored.
///
/// Deliberately still gateable, because the baselines define
/// their meaning and existing hand-built controls rely on
/// being scored: an empty ideal (rejected by name when
/// `all_empty` solves it) and an unknown shape label (the
/// template baseline is empty for it). Variant construction
/// is stricter; see `transformable`.
fn gateable(task: &Task) -> bool {
    !task.task_id.is_empty()
        && matches!(task.symbol_mode.as_str(), "constrained" | "unconstrained")
        && task.width > 0
        && task.height > 0
        && task
            .width
            .checked_mul(task.height)
            .is_some_and(|cells| cells <= MAX_GATE_CELLS)
        && ideal_storage_ok(task)
        && alphabets_gateable(task)
        && !task.rules.is_empty()
        && task.rules.iter().all(|rule| rule_gateable(task, rule))
}

/// Structural validity for building a fresh variant task
/// (layout transform, or the relabel path in
/// `audit_variants`): everything the checked constructors a
/// variant is built through require -- known shape and mode,
/// non-empty ideal with exact storage, plain-token alphabet
/// sets, identified task -- plus every rule semantically
/// valid in canonical sorted storage. An empty rule set is
/// transformable (a layout mapping needs no rules) even
/// though it is not gateable.
///
/// The checked-constructor backstop (`Task::try_new` on the
/// same fields) is deliberate: if a future constructor check
/// is added there, variants fail closed here instead of
/// panicking inside `Task::new`/`relabel_task`.
fn transformable(task: &Task) -> bool {
    task.width > 0
        && task.height > 0
        && task
            .width
            .checked_mul(task.height)
            .is_some_and(|cells| cells <= MAX_DRAWING_CELLS)
        && ideal_storage_ok(task)
        && task.ideal.n_filled() > 0
        && alphabets_gateable(task)
        && task.rules.iter().all(|rule| {
            validate_rule_params(rule).is_ok()
                && (rule.kind != "equal_division"
                    || rule
                        .get_opt("values")
                        .is_some_and(|v| v.split(',').count() <= MAX_GATE_ALPHABET_PAIRS))
        })
        && Task::try_new(
            task.task_id.clone(),
            task.seed,
            task.width,
            task.height,
            task.shape_kind.clone(),
            task.symbol_mode.clone(),
            task.allowed_symbols.clone(),
            task.allowed_colors.clone(),
            task.rules.clone(),
            task.ideal.clone(),
        )
        .is_ok()
}

/// The corrupt-task baseline drawing: a 0x0 empty sentinel,
/// distinguishable from every real baseline (valid dims are
/// positive). Built as a struct literal because
/// `Drawing::empty(0, 0)` panics -- that panic, in the branch
/// meant to handle corrupt tasks, is the 2026-12-20 audit
/// bug. The sentinel is evidence of rejection, not a drawing
/// to feed to a checker; scores and the gate refuse corrupt
/// tasks before any verification.
fn empty_sentinel() -> Drawing {
    Drawing {
        width: 0,
        height: 0,
        cells: Vec::new(),
    }
}

/// Every cheap baseline's drawing for `task`, in
/// [`CHEAP_BASELINE_NAMES`] order. A structurally corrupt task
/// (see `gateable`) yields named 0x0 empty sentinel drawings,
/// never a panic or an unbounded allocation.
pub fn cheap_baseline_drawings(task: &Task) -> Vec<(&'static str, Drawing)> {
    if !gateable(task) {
        return CHEAP_BASELINE_NAMES
            .iter()
            .map(|name| (*name, empty_sentinel()))
            .collect();
    }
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
    /// Binary verdict from the verifier. This can be 0 even
    /// when `solves_exact` is true on a degenerate task (no
    /// rules or an empty ideal): no drawing passes such a task,
    /// while the gate still rejects it as cheap-solved.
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
    /// Raw rules share in `[0, 1]`; `NaN` when there are no
    /// rules (denominator `rules_total` is zero: no share was
    /// measured, never a measured 0).
    pub fn rules_share(&self) -> f64 {
        if self.rules_total == 0 {
            f64::NAN
        } else {
            self.rules_satisfied as f64 / self.rules_total as f64
        }
    }

    /// `rules_share` as `Option`: `None` iff no rules.
    pub fn rules_share_opt(&self) -> Option<f64> {
        let share = self.rules_share();
        if share.is_finite() {
            Some(share)
        } else {
            None
        }
    }

    /// Contentful rules share in `[0, 1]`; `NaN` when there
    /// are no rules.
    pub fn contentful_share(&self) -> f64 {
        if self.rules_total == 0 {
            f64::NAN
        } else {
            self.contentful_rules_satisfied as f64 / self.rules_total as f64
        }
    }

    /// `contentful_share` as `Option`: `None` iff no rules.
    pub fn contentful_share_opt(&self) -> Option<f64> {
        let share = self.contentful_share();
        if share.is_finite() {
            Some(share)
        } else {
            None
        }
    }
}

/// Score every cheap baseline on `task`. A structurally
/// corrupt task (see `gateable`) yields no scores at all --
/// the same empty-evidence rejection `gate_task` reports --
/// rather than fabricated zero measurements or a verifier
/// panic on the corrupt rules.
pub fn cheap_baseline_scores(task: &Task) -> Vec<BaselineScore> {
    if !gateable(task) {
        return Vec::new();
    }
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

/// The prompt-visible fill baselines: the only cheap baselines
/// that read nothing but grid dimensions and the first alphabet
/// pair. The other nine read the task's rules (position pins,
/// exclusion rectangles, count demand, symmetry/tiling
/// parameters), which is prompt-visible information only when
/// the printed prompt states the rules (propagation families,
/// correspondence-checked). For semantic/compositional/custom
/// tasks the retained rules are PRIVATE constraints pinning the
/// ideal and are never printed, so a rule-reading baseline has
/// privileged access a model never gets: measured 2026-12-21,
/// `greedy` solves 30/30 semantic and 30/30 compositional battery
/// tasks by reading those private pins. The full gate is
/// therefore invalid, not merely strict, on such tasks; only
/// this fill subset may gate them, and the result must be
/// labelled partial wherever it is reported.
pub const PROMPT_VISIBLE_FILL_BASELINES: [&str; 4] = [
    "all_empty",
    "all_filled_first",
    "checkerboard_phase0",
    "checkerboard_phase1",
];

/// Fill baselines (see [`PROMPT_VISIBLE_FILL_BASELINES`]) that
/// reproduce `task`'s ideal exactly. A structurally corrupt
/// task yields `["not_gateable"]`: fail closed, never a silent
/// pass. This is a partial gate for private-constraint tasks;
/// it bounds degenerate fill capture only.
pub fn fill_baseline_violations(task: &Task) -> Vec<&'static str> {
    if !gateable(task) {
        return vec!["not_gateable"];
    }
    cheap_baseline_drawings(task)
        .into_iter()
        .filter(|(name, _)| PROMPT_VISIBLE_FILL_BASELINES.contains(name))
        .filter(|(_, drawing)| *drawing == task.ideal)
        .map(|(name, _)| name)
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
    /// Admitted iff structurally valid, the ideal satisfies
    /// every rule, no cheap baseline solves it exactly, and no
    /// baseline breaks a claimed uniqueness.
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
    /// True iff no baseline was scored (structurally corrupt
    /// task): the `best_*` fields are `NaN`, never measured
    /// zeros (2026-12-20 empty-evidence rule).
    pub no_data: bool,
}

impl TaskGate {
    fn opt(&self, value: f64) -> Option<f64> {
        if self.no_data || self.scores.is_empty() || !value.is_finite() {
            None
        } else {
            Some(value)
        }
    }
    /// `best_content_score` as `Option`: `None` iff no data.
    pub fn best_content_score_opt(&self) -> Option<f64> {
        self.opt(self.best_content_score)
    }
    /// `best_rules_share` as `Option`: `None` iff no data.
    pub fn best_rules_share_opt(&self) -> Option<f64> {
        self.opt(self.best_rules_share)
    }
    /// `best_contentful_share` as `Option`: `None` iff no
    /// data.
    pub fn best_contentful_share_opt(&self) -> Option<f64> {
        self.opt(self.best_contentful_share)
    }
}

/// Run the admission gate on one task. Admission requires, in
/// addition to no cheap exact solve: a structurally valid task
/// (see `gateable`), an ideal satisfying every rule, and no
/// uniqueness-breaking baseline on a uniqueness-claiming task.
/// A corrupt, rule-free, self-contradictory or
/// uniqueness-broken task is never admitted (2026-12-20
/// adversarial audit). Admission additionally requires the
/// uniqueness certificate to re-prove here (2026-12-21 audit:
/// previously a genuinely non-unique task with `unique=false`
/// was `admitted`, so the flag could be misread as
/// headline-ready). Cheap-resistance alone is reported via
/// `violations.is_empty()`, never as admission.
pub fn gate_task(task: &Task) -> TaskGate {
    if !gateable(task) {
        return TaskGate {
            task_id: task.task_id.clone(),
            width: task.width,
            height: task.height,
            proven_unique_claimed: task.unique,
            admitted: false,
            violations: Vec::new(),
            uniqueness_broken_by: Vec::new(),
            best_content_baseline: "none",
            best_content_score: f64::NAN,
            best_rules_share: f64::NAN,
            best_contentful_share: f64::NAN,
            scores: Vec::new(),
            no_data: true,
        };
    }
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
    let ideal_satisfies_all = check_rules(&task.rules, &task.ideal)
        .iter()
        .all(|r| r.satisfied);
    TaskGate {
        task_id: task.task_id.clone(),
        width: task.width,
        height: task.height,
        proven_unique_claimed: task.unique,
        admitted: violations.is_empty()
            && uniqueness_broken_by.is_empty()
            && ideal_satisfies_all
            && verify_task_certificate(task).is_ok(),
        violations,
        uniqueness_broken_by,
        best_content_baseline: best.map_or("none", |s| s.name),
        best_content_score: best.map_or(f64::NAN, |s| s.content_score),
        best_rules_share: scores.iter().map(|s| s.rules_share()).fold(0.0, f64::max),
        best_contentful_share: scores
            .iter()
            .map(|s| s.contentful_share())
            .fold(0.0, f64::max),
        no_data: scores.is_empty(),
        scores,
    }
}

/// Per-baseline aggregate over a gated batch.
///
/// Empty-evidence rule (2026-12-20): with zero scored tasks
/// `no_data` is true and every mean/max below is `NaN`
/// (summary `no_data`), never a measured zero shortcut
/// score. `solves` stays a factual count.
#[derive(Clone, Debug)]
pub struct BaselineAggregate {
    /// Baseline name.
    pub name: &'static str,
    /// Tasks actually scored for this baseline (the named
    /// denominator of the means below).
    pub n_scored: usize,
    /// True iff `n_scored == 0`.
    pub no_data: bool,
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

impl BaselineAggregate {
    fn opt(&self, value: f64) -> Option<f64> {
        if self.no_data || self.n_scored == 0 || !value.is_finite() {
            None
        } else {
            Some(value)
        }
    }
    /// `mean_content_score` as `Option`: `None` iff no data.
    pub fn mean_content_score_opt(&self) -> Option<f64> {
        self.opt(self.mean_content_score)
    }
    /// `max_content_score` as `Option`: `None` iff no data.
    pub fn max_content_score_opt(&self) -> Option<f64> {
        self.opt(self.max_content_score)
    }
    /// `mean_rules_share` as `Option`: `None` iff no data.
    pub fn mean_rules_share_opt(&self) -> Option<f64> {
        self.opt(self.mean_rules_share)
    }
    /// `max_rules_share` as `Option`: `None` iff no data.
    pub fn max_rules_share_opt(&self) -> Option<f64> {
        self.opt(self.max_rules_share)
    }
    /// `mean_contentful_share` as `Option`: `None` iff no
    /// data.
    pub fn mean_contentful_share_opt(&self) -> Option<f64> {
        self.opt(self.mean_contentful_share)
    }
}

/// Admission-gate report over a batch.
///
/// Empty-evidence rule (2026-12-20): the mean/max fields are
/// over scored tasks only (`n_scored_tasks`, the named
/// denominator); corrupt tasks contribute no fabricated zero.
/// With zero scored tasks `no_data` is true and those fields
/// are `NaN` (summary `no_data`), never measured zeros.
/// Counts stay factual.
#[derive(Clone, Debug)]
pub struct BatchGateReport {
    /// Tasks gated.
    pub n_tasks: usize,
    /// Tasks actually scored (denominator of the mean/max
    /// fields below).
    pub n_scored_tasks: usize,
    /// True iff `n_scored_tasks == 0`.
    pub no_data: bool,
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

/// Summary number rendering at fixed precision: finite values
/// keep their exact formatted form; non-finite renders the
/// explicit `no_data` marker, never bare `NaN`/`inf`.
fn summary_f64(x: f64, prec: usize) -> String {
    if x.is_finite() {
        format!("{x:.prec$}")
    } else {
        "no_data".to_string()
    }
}

impl BatchGateReport {
    fn opt(&self, value: f64) -> Option<f64> {
        if self.no_data || self.n_scored_tasks == 0 || !value.is_finite() {
            None
        } else {
            Some(value)
        }
    }
    /// `mean_best_content_score` as `Option`: `None` iff no
    /// scored task.
    pub fn mean_best_content_score_opt(&self) -> Option<f64> {
        self.opt(self.mean_best_content_score)
    }
    /// `max_best_content_score` as `Option`: `None` iff no
    /// scored task.
    pub fn max_best_content_score_opt(&self) -> Option<f64> {
        self.opt(self.max_best_content_score)
    }
    /// `mean_best_rules_share` as `Option`: `None` iff no
    /// scored task.
    pub fn mean_best_rules_share_opt(&self) -> Option<f64> {
        self.opt(self.mean_best_rules_share)
    }
    /// `max_best_rules_share` as `Option`: `None` iff no
    /// scored task.
    pub fn max_best_rules_share_opt(&self) -> Option<f64> {
        self.opt(self.max_best_rules_share)
    }

    /// One-line summary. An all-scored batch renders exactly
    /// as before; when some (or all) tasks were not scored
    /// the named denominator is appended, and zero scored
    /// tasks render every mean/max as `no_data`.
    pub fn summary(&self) -> String {
        let has = !(self.no_data || self.n_scored_tasks == 0);
        let render = |x: f64| {
            if has {
                summary_f64(x, 4)
            } else {
                "no_data".to_string()
            }
        };
        let denominator = if self.n_scored_tasks == self.n_tasks && has {
            String::new()
        } else if has {
            format!(" scored_tasks={}/{}", self.n_scored_tasks, self.n_tasks)
        } else {
            format!(" no_data scored_tasks=0/{}", self.n_tasks)
        };
        format!(
            "gate: tasks={} proven_unique_claimed={} admitted={} rejected={} violations={} uniqueness_broken={} mean_best_content={} max_best_content={} best_content>=0.90:{} >=0.75:{} mean_best_rules_share={} max_best_rules_share={}{}",
            self.n_tasks,
            self.n_proven_unique_claimed,
            self.admitted,
            self.rejected,
            self.violations.len(),
            self.uniqueness_broken.len(),
            render(self.mean_best_content_score),
            render(self.max_best_content_score),
            self.tasks_best_content_ge_090,
            self.tasks_best_content_ge_075,
            render(self.mean_best_rules_share),
            render(self.max_best_rules_share),
            denominator,
        )
    }
}

/// Run the admission gate over a batch.
pub fn gate_batch(tasks: &[Task]) -> BatchGateReport {
    let task_gates: Vec<TaskGate> = tasks.iter().map(gate_task).collect();
    let n = task_gates.len();
    // Empty evidence is NaN, never a measured zero; corrupt
    // (unscored) tasks are excluded from every mean/max
    // denominator instead of diluting it with fabricated 0.
    let mean = |values: &[f64]| {
        if values.is_empty() {
            f64::NAN
        } else {
            values.iter().sum::<f64>() / values.len() as f64
        }
    };
    let max_or_nan = |values: &[f64]| {
        if values.is_empty() {
            f64::NAN
        } else {
            values.iter().copied().fold(f64::NEG_INFINITY, f64::max)
        }
    };
    let scored: Vec<&TaskGate> = task_gates
        .iter()
        .filter(|g| !g.no_data && !g.scores.is_empty())
        .collect();
    let per_baseline = CHEAP_BASELINE_NAMES
        .iter()
        .map(|name| {
            let scores: Vec<&BaselineScore> = task_gates
                .iter()
                .filter_map(|g| g.scores.iter().find(|s| s.name == *name))
                .collect();
            BaselineAggregate {
                name,
                n_scored: scores.len(),
                no_data: scores.is_empty(),
                solves: scores.iter().filter(|s| s.solves_exact).count(),
                mean_content_score: mean(
                    &scores.iter().map(|s| s.content_score).collect::<Vec<_>>(),
                ),
                max_content_score: max_or_nan(
                    &scores.iter().map(|s| s.content_score).collect::<Vec<_>>(),
                ),
                mean_rules_share: mean(&scores.iter().map(|s| s.rules_share()).collect::<Vec<_>>()),
                max_rules_share: max_or_nan(
                    &scores.iter().map(|s| s.rules_share()).collect::<Vec<_>>(),
                ),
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
        n_scored_tasks: scored.len(),
        no_data: scored.is_empty(),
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
            &scored
                .iter()
                .map(|g| g.best_content_score)
                .collect::<Vec<_>>(),
        ),
        max_best_content_score: max_or_nan(
            &scored
                .iter()
                .map(|g| g.best_content_score)
                .collect::<Vec<_>>(),
        ),
        tasks_best_content_ge_090: task_gates
            .iter()
            .filter(|g| g.best_content_score >= 0.90)
            .count(),
        tasks_best_content_ge_075: task_gates
            .iter()
            .filter(|g| g.best_content_score >= 0.75)
            .count(),
        mean_best_rules_share: mean(
            &scored
                .iter()
                .map(|g| g.best_rules_share)
                .collect::<Vec<_>>(),
        ),
        max_best_rules_share: max_or_nan(
            &scored
                .iter()
                .map(|g| g.best_rules_share)
                .collect::<Vec<_>>(),
        ),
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

fn rule_with(rule: &Rule, changes: &[(&str, String)]) -> Result<Rule, String> {
    // Checked constructor, never `Rule::from_pairs`: a corrupt
    // stored rule (missing/extra/non-plain params) is an `Err`
    // here, not a panic. Callers already require validated
    // rules, so this is the structural backstop.
    let params: Vec<(String, String)> = rule
        .params
        .iter()
        .map(|(k, v)| {
            let value = changes
                .iter()
                .find(|(key, _)| key == k)
                .map_or(v.as_str(), |(_, new)| new.as_str());
            (k.clone(), value.to_string())
        })
        .collect();
    Rule::try_new(rule.kind.clone(), params)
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
            let direction = rule.get_opt("direction").unwrap_or("");
            let radius = rule.get_opt("radius").unwrap_or("");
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
                rule_with(rule, &[("direction", flipped.to_string())])
            } else {
                Ok(rule.clone())
            }
        }
        "position" => {
            let x: usize = rule
                .get_opt("x")
                .and_then(|v| v.parse().ok())
                .ok_or("bad position x")?;
            let y: usize = rule
                .get_opt("y")
                .and_then(|v| v.parse().ok())
                .ok_or("bad position y")?;
            if x >= w || y >= h {
                return Err(format!("position pin ({x},{y}) outside {w}x{h} grid"));
            }
            let (nx, ny) = coord(x, y);
            rule_with(rule, &[("x", nx.to_string()), ("y", ny.to_string())])
        }
        "symmetry" => {
            if transform.swaps_axes() {
                let axis = match rule.get_opt("axis").unwrap_or("") {
                    "vertical" => "horizontal",
                    "horizontal" => "vertical",
                    other => other,
                };
                rule_with(rule, &[("axis", axis.to_string())])
            } else {
                Ok(rule.clone())
            }
        }
        "tiling" => {
            if transform.swaps_axes() {
                rule_with(
                    rule,
                    &[
                        (
                            "period_x",
                            rule.get_opt("period_y").unwrap_or("").to_string(),
                        ),
                        (
                            "period_y",
                            rule.get_opt("period_x").unwrap_or("").to_string(),
                        ),
                    ],
                )
            } else {
                Ok(rule.clone())
            }
        }
        "exclusion" => {
            let parse = |key: &str| -> Result<usize, String> {
                rule.get_opt(key)
                    .and_then(|v| v.parse::<usize>().ok())
                    .ok_or_else(|| format!("bad exclusion {key}"))
            };
            let (x0, y0, x1, y1) = (parse("x0")?, parse("y0")?, parse("x1")?, parse("y1")?);
            if x0 > x1 || y0 > y1 {
                // Inverted corners are vacuous for the checker;
                // mapping the corners and taking min/max would
                // silently redefine the variant as a real
                // exclusion rectangle.
                return Err("exclusion rectangle has inverted corners".into());
            }
            if x0 >= w || x1 >= w || y0 >= h || y1 >= h {
                return Err("exclusion rectangle outside grid".into());
            }
            let (ax, ay) = coord(x0, y0);
            let (bx, by) = coord(x1, y1);
            rule_with(
                rule,
                &[
                    ("x0", ax.min(bx).to_string()),
                    ("y0", ay.min(by).to_string()),
                    ("x1", ax.max(bx).to_string()),
                    ("y1", ay.max(by).to_string()),
                ],
            )
        }
        "construction" => {
            if transform == LayoutTransform::MirrorHorizontal {
                let apex_x: usize = rule
                    .get_opt("apex_x")
                    .and_then(|v| v.parse().ok())
                    .ok_or("bad construction apex_x")?;
                if apex_x >= w {
                    return Err("construction apex_x outside grid".into());
                }
                rule_with(rule, &[("apex_x", (w - 1 - apex_x).to_string())])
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
/// is not representable. A structurally corrupt task (see
/// `transformable`: unknown shape/mode, empty or ragged ideal,
/// corrupt alphabets, rules not semantically valid in
/// canonical sorted storage) is `Err`, never a constructor
/// panic. The returned task carries `unique = false`:
/// uniqueness of the variant must be re-proven by the caller,
/// never inherited. The shape label is carried over (it is
/// prompt metadata; for `pyramid` only mirror-horizontal is
/// applicable, matching the construction rule), and
/// description/prompt are regenerated so the variant is a
/// complete, issuable task once re-proven.
pub fn transform_task(task: &Task, transform: LayoutTransform) -> Result<Task, String> {
    if !transformable(task) {
        return Err("structurally corrupt task cannot be transformed".into());
    }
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
    // Checked constructors throughout: `transformable` has
    // already established every precondition, and if that
    // ever drifts the failure is this `Err`, not a panic.
    let ideal = Drawing::try_from_cells(
        new_width,
        new_height,
        task.ideal.filled_cells().into_iter().map(|b| {
            let (nx, ny) = transform.map(b.x, b.y, task.width, task.height);
            Block::new(nx, ny, b.color.clone(), b.symbol.clone())
        }),
    )?;
    let mut variant = Task::try_new(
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
    )?;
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
    /// True iff the variant was not measured (`!applicable`):
    /// `best_*` and the deltas are `NaN`, never measured
    /// zeros (2026-12-20 empty-evidence rule). The
    /// `original_*` fields mirror the original gate, `NaN`
    /// iff that gate itself had no data.
    pub no_data: bool,
}

impl VariantOutcome {
    fn opt(&self, value: f64) -> Option<f64> {
        if self.no_data || !self.applicable || !value.is_finite() {
            None
        } else {
            Some(value)
        }
    }
    /// `best_content_score` as `Option`: `None` iff no data.
    pub fn best_content_score_opt(&self) -> Option<f64> {
        self.opt(self.best_content_score)
    }
    /// `best_rules_share` as `Option`: `None` iff no data.
    pub fn best_rules_share_opt(&self) -> Option<f64> {
        self.opt(self.best_rules_share)
    }
    /// `content_delta` as `Option`: `None` iff no data.
    pub fn content_delta_opt(&self) -> Option<f64> {
        self.opt(self.content_delta)
    }
    /// `rules_share_delta` as `Option`: `None` iff no data.
    pub fn rules_share_delta_opt(&self) -> Option<f64> {
        self.opt(self.rules_share_delta)
    }
    /// `original_best_content_score` as `Option`: `None` iff
    /// the original gate had no data.
    pub fn original_best_content_score_opt(&self) -> Option<f64> {
        if self.original_best_content_score.is_finite() {
            Some(self.original_best_content_score)
        } else {
            None
        }
    }
    /// `original_best_rules_share` as `Option`.
    pub fn original_best_rules_share_opt(&self) -> Option<f64> {
        if self.original_best_rules_share.is_finite() {
            Some(self.original_best_rules_share)
        } else {
            None
        }
    }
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
    /// True iff `applicable == 0` (the named denominator):
    /// the mean/max deltas are `NaN` (summary `no_data`),
    /// never measured zeros.
    pub no_data: bool,
}

impl VariantAggregate {
    fn opt(&self, value: f64) -> Option<f64> {
        if self.no_data || self.applicable == 0 || !value.is_finite() {
            None
        } else {
            Some(value)
        }
    }
    /// `mean_content_delta` as `Option`: `None` iff no
    /// applicable variant.
    pub fn mean_content_delta_opt(&self) -> Option<f64> {
        self.opt(self.mean_content_delta)
    }
    /// `max_content_delta` as `Option`: `None` iff no data.
    pub fn max_content_delta_opt(&self) -> Option<f64> {
        self.opt(self.max_content_delta)
    }
    /// `mean_rules_share_delta` as `Option`: `None` iff no
    /// data.
    pub fn mean_rules_share_delta_opt(&self) -> Option<f64> {
        self.opt(self.mean_rules_share_delta)
    }
    /// `max_rules_share_delta` as `Option`: `None` iff no
    /// data.
    pub fn max_rules_share_delta_opt(&self) -> Option<f64> {
        self.opt(self.max_rules_share_delta)
    }

    /// One-line summary. With applicable variants it renders
    /// exactly as before; with none, deltas read `no_data`
    /// and the empty denominator is named.
    pub fn summary(&self) -> String {
        let has = !(self.no_data || self.applicable == 0);
        let render = |x: f64| {
            if has {
                summary_f64(x, 6)
            } else {
                "no_data".to_string()
            }
        };
        format!(
            "variant {}: attempted={} applicable={} inapplicable={} ideal_ok={}/{} reproven={}/{} cheap_solves={} new_cheap_solves={} mean_content_delta={} max_content_delta={} jumps>0.10:{} mean_rules_delta={} max_rules_delta={}{}",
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
            render(self.mean_content_delta),
            render(self.max_content_delta),
            self.content_jumps_gt_010,
            render(self.mean_rules_share_delta),
            render(self.max_rules_share_delta),
            if has { "" } else { " no_data" },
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
        best_content_score: f64::NAN,
        best_rules_share: f64::NAN,
        original_best_content_score: original.best_content_score,
        original_best_rules_share: original.best_rules_share,
        content_delta: f64::NAN,
        rules_share_delta: f64::NAN,
        no_data: true,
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
    if !gateable(&variant) {
        // Backstop: relabel/transform of a variant-safe task
        // always produce a gateable variant, but a corrupt
        // variant must be inapplicable here, never a
        // check_rules/prover panic.
        return VariantOutcome {
            invalid_reason: Some("structurally corrupt variant".into()),
            ..base
        };
    }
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
        no_data: false,
        ..base
    }
}

/// Audit every task under every requested variant. Original
/// cheap scores are computed once per task and reused as the
/// delta baseline. A task that is not both gateable and
/// transformable (e.g. an empty ideal or unknown shape label,
/// which the gate scores but variant construction refuses)
/// is inapplicable under every variant with a reason, never
/// a relabel/transform constructor panic.
pub fn audit_variants(tasks: &[Task], options: &VariantOptions) -> VariantReport {
    let originals: Vec<TaskGate> = tasks.iter().map(gate_task).collect();
    // Duplicate transforms are audited once, never double-counted.
    let mut transforms: Vec<LayoutTransform> = Vec::new();
    for transform in &options.transforms {
        if !transforms.contains(transform) {
            transforms.push(*transform);
        }
    }
    let mut variant_names: Vec<String> = Vec::new();
    if options.relabel {
        variant_names.push("relabel".to_string());
    }
    for transform in &transforms {
        variant_names.push(transform.name().to_string());
    }
    let mut outcomes: Vec<VariantOutcome> = Vec::new();
    for (index, task) in tasks.iter().enumerate() {
        if !gateable(task) || !transformable(task) {
            for name in &variant_names {
                outcomes.push(audit_one_variant(
                    task,
                    &originals[index],
                    name,
                    Err("structurally corrupt task".into()),
                ));
            }
            continue;
        }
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
        for transform in &transforms {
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
                    f64::NAN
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
                // Outcomes for one variant are in task order, so
                // zip by index: duplicate task ids cannot
                // misattribute a new cheap solve.
                new_cheap_solve_tasks: mine
                    .iter()
                    .zip(originals.iter())
                    .filter(|(o, g)| o.applicable && !o.cheap_solves.is_empty() && g.admitted)
                    .count(),
                mean_content_delta: mean(applicable.iter().map(|o| o.content_delta).collect()),
                // NaN when nothing was applicable (no
                // evidence); a negative maximum over applicable
                // variants is reported as measured.
                max_content_delta: if applicable.is_empty() {
                    f64::NAN
                } else {
                    applicable
                        .iter()
                        .map(|o| o.content_delta)
                        .fold(f64::NEG_INFINITY, f64::max)
                },
                content_jumps_gt_010: applicable.iter().filter(|o| o.content_delta > 0.10).count(),
                mean_rules_share_delta: mean(
                    applicable.iter().map(|o| o.rules_share_delta).collect(),
                ),
                max_rules_share_delta: if applicable.is_empty() {
                    f64::NAN
                } else {
                    applicable
                        .iter()
                        .map(|o| o.rules_share_delta)
                        .fold(f64::NEG_INFINITY, f64::max)
                },
                no_data: applicable.is_empty(),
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
    fn empty_batch_gate_is_no_data_not_panic() {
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

    #[test]
    fn broken_uniqueness_and_rule_free_tasks_are_not_admitted() {
        // Uniqueness claimed but a cheap baseline satisfies every
        // rule without equalling the ideal: flagged AND rejected.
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
        assert!(!gate.uniqueness_broken_by.is_empty());
        assert!(!gate.admitted);
        // No rules at all: every drawing satisfies everything, so
        // shortcut resistance is meaningless; never admitted.
        let rule_free = task_with(
            "irregular",
            2,
            2,
            Vec::new(),
            Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]),
        );
        assert!(!gate_task(&rule_free).admitted);
        // Ideal violating its own rules: not admitted either.
        let lying = task_with(
            "irregular",
            2,
            2,
            vec![rule(
                "count",
                &[
                    ("target", "color"),
                    ("value", "blue"),
                    ("n", "4"),
                    ("op", "=="),
                ],
            )],
            Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]),
        );
        assert!(!gate_task(&lying).admitted);
    }

    #[test]
    fn corrupt_tasks_gate_and_transform_without_panic() {
        // Rule with missing params (hand-built past the checked
        // constructor) must not panic the gate or the transform.
        // Mutated past the checked constructors, as a corrupt
        // hand-built task would be.
        let mut task = task_with(
            "irregular",
            2,
            2,
            vec![rule(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "1"),
                    ("op", "=="),
                ],
            )],
            Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]),
        );
        task.rules = vec![Rule {
            kind: "position".into(),
            params: Vec::new(),
        }];
        assert!(!gate_task(&task).admitted);
        assert!(transform_task(&task, LayoutTransform::MirrorHorizontal).is_err());
        // Out-of-bounds pin coordinates: Err, not underflow panic.
        task.rules = vec![rule(
            "position",
            &[("x", "9"), ("y", "0"), ("color", "red"), ("symbol", "*")],
        )];
        assert!(transform_task(&task, LayoutTransform::MirrorHorizontal).is_err());
        assert!(!gate_task(&task).admitted);
        // Ideal dimensions disagreeing with the task: not admitted.
        let mut mismatched = task_with(
            "irregular",
            3,
            3,
            vec![rule(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "1"),
                    ("op", "=="),
                ],
            )],
            Drawing::from_cells(3, 3, [Block::new(0, 0, "red", "*")]),
        );
        mismatched.ideal = Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]);
        assert!(!gate_task(&mismatched).admitted);
    }

    #[test]
    fn empty_variant_audit_has_no_data_deltas_and_no_duplicate_variants() {
        let report = audit_variants(&[], &VariantOptions::default());
        for agg in &report.aggregates {
            assert!(agg.no_data, "{}", agg.summary());
            assert!(agg.max_content_delta.is_nan(), "{}", agg.summary());
            assert!(agg.max_rules_share_delta.is_nan(), "{}", agg.summary());
            assert_eq!(agg.mean_content_delta_opt(), None);
            assert!(agg.summary().contains("no_data"), "{}", agg.summary());
        }
        // Duplicate transforms in options are audited once.
        let task = task_with(
            "irregular",
            2,
            2,
            vec![rule(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "1"),
                    ("op", "=="),
                ],
            )],
            Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]),
        );
        let options = VariantOptions {
            relabel: false,
            transforms: vec![
                LayoutTransform::MirrorHorizontal,
                LayoutTransform::MirrorHorizontal,
            ],
            relabel_seed: 1,
        };
        let report = audit_variants(&[task], &options);
        assert_eq!(report.aggregates.len(), 1);
        assert_eq!(report.outcomes.len(), 1);
    }

    // --- Corrupt-input regression (2026-12-20 audit) ---
    //
    // A gate meant to reject corrupt evidence must never panic
    // on it. Each case is exercised through every public entry
    // point separately (catch_unwind per entry point) so one
    // panic cannot mask the state of the others, and the
    // failure message names every broken case/entry pair.

    fn corrupt_base() -> Task {
        task_with(
            "irregular",
            2,
            2,
            vec![rule(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "1"),
                    ("op", "=="),
                ],
            )],
            Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]),
        )
    }

    fn raw_rule(kind: &str, pairs: &[(&str, &str)]) -> Rule {
        Rule {
            kind: kind.into(),
            params: pairs
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect(),
        }
    }

    /// Every way `task` breaks the corrupt-rejection contract:
    /// named 0x0 empty baseline drawings, no scores, gate
    /// rejection with no scores, every layout transform `Err`,
    /// every variant inapplicable with a reason. Empty = clean.
    fn corrupt_failures(task: &Task) -> Vec<String> {
        use std::panic::{catch_unwind, AssertUnwindSafe};
        let mut failures = Vec::new();
        match catch_unwind(AssertUnwindSafe(|| cheap_baseline_drawings(task))) {
            Ok(drawings) => {
                let names: Vec<&str> = drawings.iter().map(|(name, _)| *name).collect();
                if names != CHEAP_BASELINE_NAMES {
                    failures.push(format!("drawings names {names:?}"));
                }
                if drawings.iter().any(|(_, d)| {
                    d.width != 0 || d.height != 0 || !d.cells.is_empty() || d.n_filled() != 0
                }) {
                    failures.push("drawings not all 0x0 empty".into());
                }
            }
            Err(_) => failures.push("drawings panic".into()),
        }
        match catch_unwind(AssertUnwindSafe(|| cheap_baseline_scores(task))) {
            Ok(scores) if scores.is_empty() => {}
            Ok(scores) => failures.push(format!("scores len {}", scores.len())),
            Err(_) => failures.push("scores panic".into()),
        }
        match catch_unwind(AssertUnwindSafe(|| gate_task(task))) {
            Ok(gate) => {
                if gate.admitted
                    || !gate.scores.is_empty()
                    || !gate.violations.is_empty()
                    || !gate.uniqueness_broken_by.is_empty()
                    || gate.best_content_baseline != "none"
                {
                    failures.push(format!(
                        "gate admitted={} scores={} violations={:?}",
                        gate.admitted,
                        gate.scores.len(),
                        gate.violations
                    ));
                }
            }
            Err(_) => failures.push("gate panic".into()),
        }
        match catch_unwind(AssertUnwindSafe(|| gate_batch(std::slice::from_ref(task)))) {
            Ok(report) if report.admitted == 0 && report.rejected == 1 => {}
            Ok(report) => failures.push(format!(
                "batch admitted={} rejected={}",
                report.admitted, report.rejected
            )),
            Err(_) => failures.push("batch panic".into()),
        }
        let transforms = [
            LayoutTransform::MirrorHorizontal,
            LayoutTransform::MirrorVertical,
            LayoutTransform::Rotate180,
            LayoutTransform::Transpose,
            LayoutTransform::Rotate90Clockwise,
        ];
        match catch_unwind(AssertUnwindSafe(|| {
            transforms
                .iter()
                .filter(|t| transform_task(task, **t).is_ok())
                .count()
        })) {
            Ok(0) => {}
            Ok(n) => failures.push(format!("{n} transforms accepted")),
            Err(_) => failures.push("transform panic".into()),
        }
        match catch_unwind(AssertUnwindSafe(|| {
            audit_variants(std::slice::from_ref(task), &VariantOptions::default())
        })) {
            Ok(report) => {
                if report.outcomes.len() != 4
                    || report
                        .outcomes
                        .iter()
                        .any(|o| o.applicable || o.invalid_reason.is_none())
                {
                    failures.push(format!(
                        "variants applicable={}",
                        report.outcomes.iter().filter(|o| o.applicable).count()
                    ));
                }
            }
            Err(_) => failures.push("audit_variants panic".into()),
        }
        failures
    }

    fn assert_all_corrupt(cases: Vec<(&str, Task)>) {
        let broken: Vec<String> = cases
            .iter()
            .filter_map(|(label, task)| {
                let failures = corrupt_failures(task);
                (!failures.is_empty()).then(|| format!("{label}: {}", failures.join(", ")))
            })
            .collect();
        assert!(
            broken.is_empty(),
            "{}/{} corrupt cases broken:\n{}",
            broken.len(),
            cases.len(),
            broken.join("\n")
        );
    }

    #[test]
    fn corrupt_dimensions_and_identity_rejected_without_panic() {
        let mut cases: Vec<(&str, Task)> = Vec::new();
        let mut task = corrupt_base();
        task.width = 0;
        cases.push(("width_zero", task));
        let mut task = corrupt_base();
        task.height = 0;
        cases.push(("height_zero", task));
        let mut task = corrupt_base();
        task.width = usize::MAX;
        cases.push(("width_usize_max", task));
        let mut task = corrupt_base();
        task.width = MAX_GATE_CELLS + 1;
        task.height = 1;
        cases.push(("cells_over_gate_bound", task));
        let mut task = corrupt_base();
        task.task_id = String::new();
        cases.push(("empty_task_id", task));
        let mut task = corrupt_base();
        task.symbol_mode = "bogus".into();
        cases.push(("unknown_symbol_mode", task));
        // No-rules is not in this list: it is not gateable, but
        // a layout transform of it is representable (pinned in
        // the positive-control test below).
        assert_all_corrupt(cases);
    }

    #[test]
    fn corrupt_rules_rejected_without_panic() {
        // Declaration order, not canonical sorted storage: the
        // exact 2026-12-20 audit reproduction. Rule::try_new
        // normalises a copy and accepts; the stored rule is
        // still unsorted and check_rules panics on it.
        let unsorted = raw_rule(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("op", "=="),
                ("n", "1"),
            ],
        );
        let rule_cases: Vec<(&str, Rule)> = vec![
            ("unsorted_params", unsorted),
            (
                "duplicate_param",
                raw_rule(
                    "count",
                    &[
                        ("n", "1"),
                        ("n", "1"),
                        ("op", "=="),
                        ("target", "color"),
                        ("value", "red"),
                    ],
                ),
            ),
            (
                "missing_param",
                raw_rule("count", &[("n", "1"), ("op", "=="), ("target", "color")]),
            ),
            (
                "extra_param",
                raw_rule(
                    "count",
                    &[
                        ("extra", "x"),
                        ("n", "1"),
                        ("op", "=="),
                        ("target", "color"),
                        ("value", "red"),
                    ],
                ),
            ),
            ("unknown_kind", raw_rule("bogus", &[("x", "1")])),
            (
                "count_target_banana",
                rule(
                    "count",
                    &[
                        ("target", "banana"),
                        ("value", "red"),
                        ("n", "1"),
                        ("op", "=="),
                    ],
                ),
            ),
            (
                "count_op_not_equal",
                rule(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "1"),
                        ("op", "!="),
                    ],
                ),
            ),
            (
                "count_n_leading_zero",
                rule(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "01"),
                        ("op", "=="),
                    ],
                ),
            ),
            (
                "count_n_not_integer",
                rule(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "abc"),
                        ("op", "=="),
                    ],
                ),
            ),
            (
                "symmetry_axis_diagonal",
                rule("symmetry", &[("axis", "diagonal")]),
            ),
            (
                "adjacency_direction_up",
                rule(
                    "adjacency_ban",
                    &[
                        ("first", "color:red"),
                        ("second", "color:blue"),
                        ("direction", "up"),
                        ("radius", "1"),
                    ],
                ),
            ),
            (
                "adjacency_radius_3",
                rule(
                    "adjacency_ban",
                    &[
                        ("first", "color:red"),
                        ("second", "color:blue"),
                        ("direction", "any"),
                        ("radius", "3"),
                    ],
                ),
            ),
            (
                "adjacency_side_bad",
                rule(
                    "adjacency_ban",
                    &[
                        ("first", "banana:red"),
                        ("second", "color:blue"),
                        ("direction", "any"),
                        ("radius", "1"),
                    ],
                ),
            ),
            (
                "construction_shape_cube",
                rule(
                    "construction",
                    &[
                        ("shape", "cube"),
                        ("apex_x", "0"),
                        ("apex_y", "0"),
                        ("rows", "1"),
                    ],
                ),
            ),
            (
                "tiling_period_not_integer",
                rule("tiling", &[("period_x", "abc"), ("period_y", "2")]),
            ),
            (
                "percentage_p_not_integer",
                rule(
                    "percentage",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("p", "x"),
                        ("op", "=="),
                    ],
                ),
            ),
            (
                "equal_division_empty_value",
                rule(
                    "equal_division",
                    &[("target", "color"), ("values", "red,,blue"), ("each", "1")],
                ),
            ),
            (
                "position_negative",
                rule(
                    "position",
                    &[("x", "-1"), ("y", "0"), ("color", "red"), ("symbol", "*")],
                ),
            ),
            (
                "position_out_of_bounds",
                rule(
                    "position",
                    &[("x", "9"), ("y", "0"), ("color", "red"), ("symbol", "*")],
                ),
            ),
        ];
        let cases: Vec<(&str, Task)> = rule_cases
            .into_iter()
            .map(|(label, bad_rule)| {
                let mut task = corrupt_base();
                task.rules = vec![bad_rule];
                (label, task)
            })
            .collect();
        assert_all_corrupt(cases);

        // Equal-division value list past the gate bound: each
        // value is scanned against every filled cell by the
        // checker/prover, so an unbounded list is amplification,
        // not evidence.
        let mut task = corrupt_base();
        let values = vec!["red"; MAX_GATE_ALPHABET_PAIRS + 1].join(",");
        task.rules = vec![rule(
            "equal_division",
            &[("target", "color"), ("values", &values), ("each", "0")],
        )];
        assert_all_corrupt(vec![("equal_division_values_over_bound", task)]);
    }

    #[test]
    fn corrupt_alphabets_and_ideal_rejected_without_panic() {
        let mut cases: Vec<(&str, Task)> = Vec::new();
        let mut task = corrupt_base();
        task.allowed_colors = vec!["a b".into(), "blue".into()];
        cases.push(("alphabet_space_token", task));
        let mut task = corrupt_base();
        task.allowed_colors = vec!["a\u{b}b".into(), "blue".into()];
        cases.push(("alphabet_control_whitespace_token", task));
        let mut task = corrupt_base();
        task.allowed_symbols = vec![String::new(), "#".into()];
        cases.push(("alphabet_empty_token", task));
        let mut task = corrupt_base();
        task.allowed_colors = vec!["red".into(), "red".into()];
        cases.push(("alphabet_duplicate_color", task));
        let mut task = corrupt_base();
        task.allowed_symbols = vec!["*".into(), "*".into()];
        cases.push(("alphabet_duplicate_symbol", task));
        let mut task = corrupt_base();
        task.allowed_colors = Vec::new();
        cases.push(("alphabet_empty_colors", task));
        let mut task = corrupt_base();
        task.allowed_colors = (0..65).map(|i| format!("c{i}")).collect();
        task.allowed_symbols = (0..65).map(|i| format!("s{i}")).collect();
        cases.push(("alphabet_pairs_over_bound", task));
        let mut task = corrupt_base();
        task.ideal = Drawing::from_cells(3, 3, [Block::new(0, 0, "red", "*")]);
        cases.push(("ideal_dims_mismatch", task));
        let mut task = corrupt_base();
        task.ideal.cells.pop();
        cases.push(("ideal_missing_row", task));
        let mut task = corrupt_base();
        task.ideal.cells[0].pop();
        cases.push(("ideal_short_row", task));
        let mut task = corrupt_base();
        task.ideal.cells[0][0] = Some(Block::new(1, 0, "red", "*"));
        cases.push(("ideal_block_position_mismatch", task));
        let mut task = corrupt_base();
        task.ideal.cells[0][0].as_mut().unwrap().color = "a b".into();
        cases.push(("ideal_invalid_token", task));
        let mut task = corrupt_base();
        task.ideal.cells[0][0].as_mut().unwrap().symbol = "a\u{b}b".into();
        cases.push(("ideal_control_whitespace_token", task));
        assert_all_corrupt(cases);
    }

    #[test]
    fn gateable_but_variant_unsafe_tasks_never_panic_variants() {
        use std::panic::{catch_unwind, AssertUnwindSafe};
        // Empty ideal and unknown shape label are gateable
        // (scored and rejected/admitted on the baselines), but
        // relabel/transform construct a fresh Task, whose
        // checked constructor refuses both. Variants must be
        // inapplicable, never a constructor panic.
        let mut empty_ideal = corrupt_base();
        empty_ideal.ideal = Drawing::empty(2, 2);
        empty_ideal.rules = vec![rule(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "0"),
                ("op", "=="),
            ],
        )];
        let mut unknown_shape = corrupt_base();
        unknown_shape.shape_kind = "rectangle".into();
        for (label, task) in [
            ("empty_ideal", empty_ideal),
            ("unknown_shape", unknown_shape),
        ] {
            let gate = catch_unwind(AssertUnwindSafe(|| gate_task(&task)))
                .unwrap_or_else(|_| panic!("{label}: gate panicked"));
            assert_eq!(gate.scores.len(), CHEAP_BASELINE_NAMES.len(), "{label}");
            for transform in [
                LayoutTransform::MirrorHorizontal,
                LayoutTransform::MirrorVertical,
                LayoutTransform::Rotate180,
                LayoutTransform::Transpose,
                LayoutTransform::Rotate90Clockwise,
            ] {
                let outcome = catch_unwind(AssertUnwindSafe(|| transform_task(&task, transform)))
                    .unwrap_or_else(|_| panic!("{label}: transform panicked"));
                assert!(outcome.is_err(), "{label} {} accepted", transform.name());
            }
            let report = catch_unwind(AssertUnwindSafe(|| {
                audit_variants(std::slice::from_ref(&task), &VariantOptions::default())
            }))
            .unwrap_or_else(|_| panic!("{label}: audit_variants panicked"));
            assert_eq!(report.outcomes.len(), 4, "{label}");
            assert!(
                report
                    .outcomes
                    .iter()
                    .all(|o| !o.applicable && o.invalid_reason.is_some()),
                "{label}: {:?}",
                report.outcomes
            );
        }
        // The empty-ideal task is rejected by name (all_empty
        // solves it). The unknown-shape task resists every cheap
        // baseline (no violations) but is still not admitted:
        // since the 2026-12-21 audit, admission additionally
        // requires the uniqueness certificate to re-prove, and
        // this hand-built task carries no valid certificate.
        // Cheap-resistance is violations.is_empty(), never
        // admission by itself.
        let mut empty_ideal = corrupt_base();
        empty_ideal.ideal = Drawing::empty(2, 2);
        empty_ideal.rules = vec![rule(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "0"),
                ("op", "=="),
            ],
        )];
        let gate = gate_task(&empty_ideal);
        assert!(!gate.admitted);
        assert!(gate.violations.contains(&"all_empty"));
        let mut unknown_shape = corrupt_base();
        unknown_shape.shape_kind = "rectangle".into();
        let gate = gate_task(&unknown_shape);
        assert!(gate.violations.is_empty(), "{:?}", gate.violations);
        assert!(!gate.admitted);
    }

    #[test]
    fn inverted_exclusion_transform_is_inapplicable_not_redefined() {
        // Inverted corners are vacuous for the checker; mapping
        // the corners and taking min/max would silently turn
        // the variant into a real exclusion rectangle.
        let mut task = corrupt_base();
        task.rules = vec![rule(
            "exclusion",
            &[("x0", "1"), ("y0", "0"), ("x1", "0"), ("y1", "1")],
        )];
        for transform in [
            LayoutTransform::MirrorHorizontal,
            LayoutTransform::MirrorVertical,
            LayoutTransform::Rotate180,
            LayoutTransform::Transpose,
            LayoutTransform::Rotate90Clockwise,
        ] {
            assert!(
                transform_task(&task, transform).is_err(),
                "{} redefined inverted exclusion",
                transform.name()
            );
        }
        let report = audit_variants(std::slice::from_ref(&task), &VariantOptions::default());
        let relabel = report
            .outcomes
            .iter()
            .find(|o| o.variant == "relabel")
            .unwrap();
        assert!(relabel.applicable, "relabel: {relabel:?}");
        assert!(
            report
                .outcomes
                .iter()
                .filter(|o| o.variant != "relabel")
                .all(|o| !o.applicable),
            "{:?}",
            report.outcomes
        );
    }

    #[test]
    fn valid_task_gate_and_variants_unchanged_positive_control() {
        // Sorted-storage twin of the unsorted corrupt case:
        // cheap-resistant (no violations, best cheap content
        // 3/4) but NOT admitted: the task is genuinely
        // non-unique, so its certificate cannot re-prove
        // (2026-12-21 audit S2).
        let task = corrupt_base();
        let gate = gate_task(&task);
        assert!(!gate.admitted, "{gate:?}");
        assert_eq!(gate.scores.len(), CHEAP_BASELINE_NAMES.len());
        assert_eq!(gate.best_content_score, 0.75);
        assert!(gate.violations.is_empty());
        let drawings = cheap_baseline_drawings(&task);
        assert_eq!(drawings.len(), CHEAP_BASELINE_NAMES.len());
        assert!(drawings.iter().all(|(_, d)| d.width == 2 && d.height == 2));
        let mirrored = transform_task(&task, LayoutTransform::MirrorHorizontal).unwrap();
        assert_eq!(
            mirrored.ideal.filled_cells()[0].position(),
            (1, 0),
            "mirror_h moves the ideal cell"
        );
        let report = audit_variants(std::slice::from_ref(&task), &VariantOptions::default());
        assert_eq!(report.outcomes.len(), 4);
        assert!(
            report
                .outcomes
                .iter()
                .all(|o| o.applicable && o.ideal_satisfies_all),
            "{:?}",
            report.outcomes
        );
        // Rule-free tasks are not gateable (no scores) but a
        // layout transform of one is representable.
        let mut rule_free = corrupt_base();
        rule_free.rules = Vec::new();
        assert!(gate_task(&rule_free).scores.is_empty());
        assert!(cheap_baseline_scores(&rule_free).is_empty());
        assert!(transform_task(&rule_free, LayoutTransform::MirrorHorizontal).is_ok());
        let report = audit_variants(std::slice::from_ref(&rule_free), &VariantOptions::default());
        assert!(report.outcomes.iter().all(|o| !o.applicable));
    }

    #[test]
    fn empty_evidence_is_no_data_not_measured_zero_20261220() {
        // Empty batch: no task scored, so every mean/max is
        // undefined, never a measured 0 shortcut score.
        let empty = gate_batch(&[]);
        assert!(empty.mean_best_content_score.is_nan());
        assert!(empty.max_best_content_score.is_nan());
        assert!(empty.mean_best_rules_share.is_nan());
        assert!(empty.max_best_rules_share.is_nan());
        assert_eq!(empty.per_baseline.len(), CHEAP_BASELINE_NAMES.len());
        for b in &empty.per_baseline {
            assert_eq!(b.solves, 0);
            assert!(
                b.mean_content_score.is_nan()
                    && b.max_content_score.is_nan()
                    && b.mean_rules_share.is_nan()
                    && b.max_rules_share.is_nan()
                    && b.mean_contentful_share.is_nan(),
                "{}",
                b.name
            );
        }
        let s = empty.summary();
        assert!(s.contains("mean_best_content=no_data"), "{s}");
        assert!(s.contains("max_best_rules_share=no_data"), "{s}");
        // All-corrupt batch: tasks exist but none scored; the
        // corrupt task gate itself must not read best=0.
        let mut corrupt = corrupt_base();
        corrupt.width = 0;
        let gate = gate_task(&corrupt);
        assert!(gate.best_content_score.is_nan());
        assert!(gate.best_rules_share.is_nan());
        assert!(gate.best_contentful_share.is_nan());
        let batch = gate_batch(std::slice::from_ref(&corrupt));
        assert_eq!((batch.n_tasks, batch.rejected), (1, 1));
        assert!(batch.mean_best_content_score.is_nan());
        assert!(batch.summary().contains("mean_best_content=no_data"));
        // Empty variant audit: no applicable variant, deltas
        // are no-data in fields and summary, never 0.
        let variants = audit_variants(&[], &VariantOptions::default());
        assert_eq!(variants.aggregates.len(), 4);
        for agg in &variants.aggregates {
            assert_eq!((agg.attempted, agg.applicable), (0, 0));
            assert!(agg.mean_content_delta.is_nan(), "{}", agg.summary());
            assert!(agg.max_content_delta.is_nan(), "{}", agg.summary());
            assert!(agg.mean_rules_share_delta.is_nan(), "{}", agg.summary());
            assert!(agg.max_rules_share_delta.is_nan(), "{}", agg.summary());
            assert!(
                agg.summary().contains("mean_content_delta=no_data"),
                "{}",
                agg.summary()
            );
        }
        // Inapplicable variant outcome: no variant measured.
        let report = audit_variants(std::slice::from_ref(&corrupt), &VariantOptions::default());
        for o in &report.outcomes {
            assert!(!o.applicable);
            assert!(o.best_content_score.is_nan(), "{o:?}");
            assert!(o.best_rules_share.is_nan(), "{o:?}");
            assert!(o.content_delta.is_nan(), "{o:?}");
            assert!(o.rules_share_delta.is_nan(), "{o:?}");
        }
        // Zero-rule baseline score: shares have denominator 0.
        let score = BaselineScore {
            name: "x",
            solves_exact: false,
            all_rules_satisfied: false,
            verdict: 0.0,
            rules_satisfied: 0,
            rules_total: 0,
            contentful_rules_satisfied: 0,
            cells_matching: 0,
            cells_total: 0,
            content_score: f64::NAN,
        };
        assert!(score.rules_share().is_nan());
        assert!(score.contentful_share().is_nan());
        assert_eq!(score.rules_share_opt(), None);
        // Accessors and named denominators carry the absence.
        assert!(empty.no_data);
        assert_eq!((empty.n_tasks, empty.n_scored_tasks), (0, 0));
        assert_eq!(empty.mean_best_content_score_opt(), None);
        assert!(empty
            .per_baseline
            .iter()
            .all(|b| b.no_data && b.n_scored == 0 && b.mean_content_score_opt().is_none()));
        assert!(
            empty.summary().contains("no_data scored_tasks=0/0"),
            "{}",
            empty.summary()
        );
        assert!(gate.no_data);
        assert_eq!(gate.best_content_score_opt(), None);
        assert_eq!((batch.n_tasks, batch.n_scored_tasks), (1, 0));
        assert!(
            batch.summary().contains("scored_tasks=0/1"),
            "{}",
            batch.summary()
        );
        assert!(report.outcomes.iter().all(|o| o.no_data
            && o.content_delta_opt().is_none()
            && o.original_best_content_score_opt().is_none()));
        // Measured values stay measured, denominator named: a
        // mixed batch averages over the scored task only, so
        // the corrupt task cannot dilute the mean toward 0.
        let valid = corrupt_base();
        let mixed = gate_batch(&[valid.clone(), corrupt.clone()]);
        let solo = gate_batch(std::slice::from_ref(&valid));
        assert!(!mixed.no_data);
        assert_eq!((mixed.n_tasks, mixed.n_scored_tasks), (2, 1));
        assert_eq!(mixed.mean_best_content_score, solo.mean_best_content_score);
        assert_eq!(mixed.mean_best_content_score_opt(), Some(0.75));
        assert!(
            mixed.summary().contains("scored_tasks=1/2"),
            "{}",
            mixed.summary()
        );
        assert!(
            !solo.summary().contains("scored_tasks"),
            "{}",
            solo.summary()
        );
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

    fn gate_fixture_20261220() -> BatchGateReport {
        BatchGateReport {
            n_tasks: 4,
            n_scored_tasks: 4,
            no_data: false,
            n_proven_unique_claimed: 3,
            admitted: 3,
            rejected: 1,
            violations: vec![],
            uniqueness_broken: vec![],
            per_baseline: vec![],
            mean_best_content_score: 0.625,
            max_best_content_score: 0.9,
            tasks_best_content_ge_090: 1,
            tasks_best_content_ge_075: 2,
            mean_best_rules_share: 0.5,
            max_best_rules_share: 0.8,
            task_gates: vec![],
        }
    }
    fn variant_fixture_20261220() -> VariantAggregate {
        VariantAggregate {
            variant: "mirror_h".into(),
            attempted: 4,
            applicable: 3,
            inapplicable: 1,
            invalid_reasons: vec![],
            ideal_satisfies_all: 3,
            uniqueness_reproven: 2,
            cheap_solve_tasks: 0,
            new_cheap_solve_tasks: 0,
            mean_content_delta: 0.0125,
            max_content_delta: 0.05,
            content_jumps_gt_010: 0,
            mean_rules_share_delta: -0.025,
            max_rules_share_delta: 0.0,
            no_data: false,
        }
    }
    #[test]
    fn valid_output_fingerprint_20261220() {
        let s = format!(
            "{}\n{}",
            gate_fixture_20261220().summary(),
            variant_fixture_20261220().summary()
        );
        assert_eq!(
            (s.len(), fnv_20261220(&s)),
            (466, 16075477119474224061),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_summary_renders_no_data_20261220() {
        let mut g = gate_fixture_20261220();
        g.mean_best_content_score = f64::NAN;
        g.max_best_rules_share = f64::INFINITY;
        let s = g.summary();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("mean_best_content=no_data"), "{s}");
        let mut v = variant_fixture_20261220();
        v.mean_content_delta = f64::NEG_INFINITY;
        v.max_rules_share_delta = f64::NAN;
        let s = v.summary();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("mean_content_delta=no_data"), "{s}");
    }
}
