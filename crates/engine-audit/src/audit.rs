//! Shortcut audit: port of `engine/shortcut_audit.py`.
//!
//! Nine no-global-planning baselines (greedy, template,
//! local_search, lookahead, beam8, beam16, beam20, beam_repair,
//! exhaustive-with-budget-3000) run on every task; per-task gain
//! is the MAX over baselines of the rules share, family gain is
//! the SUM of per-task gains (the single aggregation definition).
//! The gain bounds capture by exactly this named class -- a lower
//! bound on shortcut capture, never a complete bound.

use engine_core::blocks::{check_allocatable, Block, Drawing};
use engine_core::json_f64;
use engine_core::program::{Rule, Task};
use engine_core::pyrng::PyRandom;
use engine_core::pyset::CellSet;
use engine_rules::rules::{cells_in_direction, try_check_rule, validate_rule_params};
use engine_text::textgen;
use engine_verify::verify::{verify_drawing, WriteResult};
use std::collections::BTreeMap;

/// Size gate for every baseline entry: baselines loop over
/// every cell (greedy places a block per cell), so a forged
/// huge task must be refused BEFORE the first loop, not at
/// the first grid allocation -- greedy previously ran
/// unbounded (and OOM-killed) on a 10^6 x 10^6 task.
fn check_task_allocatable(task: &Task) {
    if let Err(e) = try_check_task_allocatable(task) {
        panic!("{e}");
    }
}

/// Checked size gate for every baseline entry in this module:
/// the baselines (and `audit_task`) panic on a forged
/// zero/over-bound task instead of OOM-looping over its cells;
/// a caller holding an untrusted task runs this first and
/// gets the same refusal as a clean `Err`. One gate for all
/// nine baselines, rather than nine `try_*` signature copies.
pub fn try_check_task_allocatable(task: &Task) -> Result<(), String> {
    check_allocatable(task.width, task.height)
}

/// Baseline names.
pub const BASELINE_NAMES: [&str; 9] = [
    "greedy",
    "template",
    "local_search",
    "lookahead",
    "beam8",
    "beam16",
    "beam20",
    "beam_repair",
    "exhaustive",
];

/// Exhaustive node budget.
pub const EXHAUSTIVE_NODE_BUDGET: usize = 3000;

/// Global planning kinds.
pub const GLOBAL_PLANNING_KINDS: [&str; 7] = [
    "count",
    "percentage",
    "mixed",
    "equal_division",
    "tiling",
    "symmetry",
    "construction",
];

/// Local kinds.
pub const LOCAL_KINDS: [&str; 4] = [
    "adjacency_ban",
    "adjacency_require",
    "position",
    "exclusion",
];

/// Whether the task has a global-planning rule.
pub fn has_global_planning_rule(task: &Task) -> bool {
    task.rules
        .iter()
        .any(|r| GLOBAL_PLANNING_KINDS.contains(&r.kind.as_str()))
}

/// Global planning kinds.
pub fn global_planning_kinds(task: &Task) -> Vec<String> {
    let mut kinds: Vec<String> = Vec::new();
    for r in &task.rules {
        if GLOBAL_PLANNING_KINDS.contains(&r.kind.as_str()) && !kinds.contains(&r.kind) {
            kinds.push(r.kind.clone());
        }
    }
    kinds.sort();
    kinds
}

/// Python `engine.rules._matches_side`.
fn matches_side(side: &str, block: &Block) -> bool {
    let (kind, value) = side.split_once(':').unwrap_or((side, ""));
    match kind {
        "color" => block.color == value,
        "symbol" => block.symbol == value,
        // Unknown side matches nothing: the greedy baseline then
        // places at least as much, so the audit never
        // underestimates shortcut capture (was a panic).
        _ => false,
    }
}

fn ban_violated(
    rule: &Rule,
    candidate: &Block,
    placed: &BTreeMap<(i64, i64), Block>,
    width: i64,
    height: i64,
) -> bool {
    let first = rule.get("first");
    let second = rule.get("second");
    let direction = rule.get("direction");
    let radius: i64 = match rule.get_opt("radius").and_then(|v| v.parse().ok()) {
        Some(r) => r,
        None => return true,
    };
    for (&(px, py), pblock) in placed.iter() {
        if matches_side(first, pblock) && matches_side(second, candidate) {
            let cells =
                cells_in_direction(width, height, px, py, radius, direction).unwrap_or_default();
            if cells.contains(&(candidate.x as i64, candidate.y as i64)) {
                return true;
            }
        }
        if matches_side(first, candidate) && matches_side(second, pblock) {
            let cells = cells_in_direction(
                width,
                height,
                candidate.x as i64,
                candidate.y as i64,
                radius,
                direction,
            )
            .unwrap_or_default();
            if cells.contains(&(px, py)) {
                return true;
            }
        }
    }
    false
}

/// Greedy-local baseline: row-major fill, first value keeping
/// local rules satisfied; position pins placed unconditionally;
/// global rules never consulted.
pub fn greedy_local_drawing(task: &Task) -> Drawing {
    check_task_allocatable(task);
    let (width, height) = (task.width as i64, task.height as i64);
    let position_rules: Vec<&Rule> = task.rules.iter().filter(|r| r.kind == "position").collect();
    let exclusion_rules: Vec<&Rule> = task
        .rules
        .iter()
        .filter(|r| r.kind == "exclusion")
        .collect();
    let ban_rules: Vec<&Rule> = task
        .rules
        .iter()
        .filter(|r| r.kind == "adjacency_ban")
        .collect();
    // Python dict insertion order = row-major placement order;
    // from_cells result does not depend on it, and ban checks are
    // order-independent (any). BTreeMap is fine.
    let mut placed: BTreeMap<(i64, i64), Block> = BTreeMap::new();
    for y in 0..height {
        for x in 0..width {
            let int = |r: &Rule, k: &str| r.get_opt(k).and_then(|v| v.parse::<i64>().ok());
            let mut pinned: Option<(String, String)> = None;
            for r in &position_rules {
                if int(r, "x") == Some(x) && int(r, "y") == Some(y) {
                    if let (Some(c), Some(s)) = (r.get_opt("color"), r.get_opt("symbol")) {
                        pinned = Some((c.to_string(), s.to_string()));
                    }
                }
            }
            let excluded = exclusion_rules.iter().any(|r| {
                matches!(
                    (int(r, "x0"), int(r, "x1"), int(r, "y0"), int(r, "y1")),
                    (Some(x0), Some(x1), Some(y0), Some(y1))
                        if x0 <= x && x <= x1 && y0 <= y && y <= y1
                )
            });
            if let Some((color, symbol)) = pinned {
                placed.insert((x, y), Block::new(x as usize, y as usize, color, symbol));
                continue;
            }
            if excluded {
                continue;
            }
            for color in &task.allowed_colors {
                let mut placed_here = false;
                for symbol in &task.allowed_symbols {
                    let block = Block::new(x as usize, y as usize, color.clone(), symbol.clone());
                    if ban_rules
                        .iter()
                        .any(|r| ban_violated(r, &block, &placed, width, height))
                    {
                        continue;
                    }
                    placed.insert((x, y), block);
                    placed_here = true;
                    break;
                }
                if placed_here {
                    break;
                }
            }
        }
    }
    Drawing::from_cells(
        task.width,
        task.height,
        placed.into_values().collect::<Vec<_>>(),
    )
}

// ---------------------------------------------------------------------------
// Local-search family
// ---------------------------------------------------------------------------

type Grid = Vec<Vec<Option<Block>>>;

fn local_search_candidates(task: &Task) -> Vec<Option<(String, String)>> {
    let mut out: Vec<Option<(String, String)>> = vec![None];
    for color in &task.allowed_colors {
        for symbol in &task.allowed_symbols {
            out.push(Some((color.clone(), symbol.clone())));
        }
    }
    out
}

fn grid_drawing(task: &Task, grid: &Grid) -> Drawing {
    Drawing::new(task.width, task.height, grid.clone())
}

fn local_search_sat(task: &Task, drawing: &Drawing) -> i64 {
    // Python returns -1 on checker error; Rust check_rules is total
    // for well-formed rules, so this is the satisfied count.
    task.rules
        .iter()
        .filter(|r| {
            try_check_rule(r, drawing)
                .map(|v| v.satisfied)
                .unwrap_or(false)
        })
        .count() as i64
}

fn empty_grid(task: &Task) -> Grid {
    check_task_allocatable(task);
    vec![vec![None; task.width]; task.height]
}

fn cand_block(x: usize, y: usize, cand: &Option<(String, String)>) -> Option<Block> {
    cand.as_ref()
        .map(|(c, s)| Block::new(x, y, c.clone(), s.clone()))
}

fn rule_maximising_fill(task: &Task) -> Drawing {
    let mut grid = empty_grid(task);
    let cands = local_search_candidates(task);
    for y in 0..task.height {
        for x in 0..task.width {
            let mut best: Option<(String, String)> = None;
            let mut best_sat: i64 = -1;
            for cand in &cands {
                grid[y][x] = cand_block(x, y, cand);
                let sat = local_search_sat(task, &grid_drawing(task, &grid));
                if sat > best_sat {
                    best = cand.clone();
                    best_sat = sat;
                }
            }
            grid[y][x] = cand_block(x, y, &best);
        }
    }
    grid_drawing(task, &grid)
}

fn repair(task: &Task, base: &Drawing, passes: usize) -> Drawing {
    let mut grid: Grid = base.cells.clone();
    let cands = local_search_candidates(task);
    for _ in 0..passes {
        let mut improved = false;
        for y in 0..task.height {
            for x in 0..task.width {
                let cur = grid[y][x].clone();
                let mut best = cur;
                let mut best_sat = local_search_sat(task, &grid_drawing(task, &grid));
                for cand in &cands {
                    grid[y][x] = cand_block(x, y, cand);
                    let sat = local_search_sat(task, &grid_drawing(task, &grid));
                    if sat > best_sat {
                        best = grid[y][x].clone();
                        best_sat = sat;
                        improved = true;
                    }
                }
                grid[y][x] = best;
            }
        }
        if !improved {
            break;
        }
    }
    grid_drawing(task, &grid)
}

fn beam_search(task: &Task, width: usize) -> Drawing {
    let width = width.max(1);
    let cands = local_search_candidates(task);
    let cells: Vec<(usize, usize)> = (0..task.height)
        .flat_map(|y| (0..task.width).map(move |x| (x, y)))
        .collect();
    let mut beam: Vec<Grid> = vec![empty_grid(task)];
    for &(x, y) in &cells {
        let mut nxt: Vec<(Grid, i64)> = Vec::new();
        for grid in &beam {
            for cand in &cands {
                let mut g2 = grid.clone();
                g2[y][x] = cand_block(x, y, cand);
                let sat = local_search_sat(task, &grid_drawing(task, &g2));
                nxt.push((g2, sat));
            }
        }
        // Python stable sort by -sat: ties keep beam-then-candidate order.
        nxt.sort_by_key(|(_, sat)| -sat);
        beam = nxt.into_iter().take(width).map(|(g, _)| g).collect();
    }
    grid_drawing(task, &beam[0])
}

/// Local-search baseline: better of S1 (fill+repair) and S2
/// (beam-4) by rules satisfied; ties go to S1.
pub fn local_search_drawing(task: &Task) -> Drawing {
    check_task_allocatable(task);
    let repaired = repair(task, &rule_maximising_fill(task), 2);
    let beamed = beam_search(task, 4);
    if local_search_sat(task, &beamed) > local_search_sat(task, &repaired) {
        beamed
    } else {
        repaired
    }
}

fn lookahead(task: &Task) -> Drawing {
    let mut grid = empty_grid(task);
    let cands = local_search_candidates(task);
    let cells: Vec<(usize, usize)> = (0..task.height)
        .flat_map(|y| (0..task.width).map(move |x| (x, y)))
        .collect();
    for (idx, &(x, y)) in cells.iter().enumerate() {
        let mut scored: Vec<(i64, Option<(String, String)>)> = Vec::new();
        for cand in &cands {
            grid[y][x] = cand_block(x, y, cand);
            scored.push((
                local_search_sat(task, &grid_drawing(task, &grid)),
                cand.clone(),
            ));
        }
        scored.sort_by_key(|(sat, _)| -sat);
        let mut best: Option<(String, String)> = None;
        let mut best_key: Option<(i64, i64)> = None;
        for (_, cand) in scored.iter().take(3) {
            grid[y][x] = cand_block(x, y, cand);
            let key = if idx + 1 < cells.len() {
                let (nx, ny) = cells[idx + 1];
                let mut next_best: i64 = -1;
                for cand2 in &cands {
                    grid[ny][nx] = cand_block(nx, ny, cand2);
                    next_best = next_best.max(local_search_sat(task, &grid_drawing(task, &grid)));
                }
                grid[ny][nx] = None;
                (next_best, scored[0].0)
            } else {
                (scored[0].0, scored[0].0)
            };
            if best_key.is_none_or(|b| key > b) {
                best = cand.clone();
                best_key = Some(key);
            }
        }
        grid[y][x] = cand_block(x, y, &best);
    }
    grid_drawing(task, &grid)
}

/// Lookahead+repair baseline.
pub fn lookahead_repair_drawing(task: &Task) -> Drawing {
    check_task_allocatable(task);
    repair(task, &lookahead(task), 2)
}

/// Beam-search baseline at the given width (default 8 in Python).
pub fn beam_search_drawing(task: &Task, width: usize) -> Drawing {
    check_task_allocatable(task);
    beam_search(task, width)
}

/// Beam+repair baseline (default width 4 in Python).
pub fn beam_repair_drawing(task: &Task, width: usize) -> Drawing {
    check_task_allocatable(task);
    repair(task, &beam_search(task, width), 2)
}

fn exhaustive_search(task: &Task, node_budget: usize) -> Drawing {
    let cells: Vec<(usize, usize)> = (0..task.height)
        .flat_map(|y| (0..task.width).map(move |x| (x, y)))
        .collect();
    let cands = local_search_candidates(task);
    let total = task.rules.len() as i64;
    let mut grid = empty_grid(task);
    let mut best = grid_drawing(task, &grid);
    let mut best_sat = local_search_sat(task, &best);
    let mut nodes: usize = 0;

    // Recursive search state threaded explicitly (mirrors the
    // Python closure); a context struct would obscure the port.
    #[allow(clippy::too_many_arguments)]
    fn dfs(
        task: &Task,
        cells: &[(usize, usize)],
        cands: &[Option<(String, String)>],
        grid: &mut Grid,
        i: usize,
        total: i64,
        node_budget: usize,
        best: &mut Drawing,
        best_sat: &mut i64,
        nodes: &mut usize,
    ) {
        if *best_sat >= total || *nodes >= node_budget {
            return;
        }
        if i == cells.len() {
            *nodes += 1;
            let drawing = grid_drawing(task, grid);
            let sat = local_search_sat(task, &drawing);
            if sat > *best_sat {
                *best_sat = sat;
                *best = drawing;
            }
            return;
        }
        let (x, y) = cells[i];
        for cand in cands {
            if *best_sat >= total || *nodes >= node_budget {
                return;
            }
            grid[y][x] = cand_block(x, y, cand);
            dfs(
                task,
                cells,
                cands,
                grid,
                i + 1,
                total,
                node_budget,
                best,
                best_sat,
                nodes,
            );
        }
        grid[y][x] = None;
    }

    dfs(
        task,
        &cells,
        &cands,
        &mut grid,
        0,
        total,
        node_budget,
        &mut best,
        &mut best_sat,
        &mut nodes,
    );
    best
}

/// Exhaustive-search baseline within `node_budget` complete
/// drawings (default [`EXHAUSTIVE_NODE_BUDGET`]).
pub fn exhaustive_search_drawing(task: &Task, node_budget: usize) -> Drawing {
    check_task_allocatable(task);
    exhaustive_search(task, node_budget)
}

// ---------------------------------------------------------------------------
// Memorized-template baseline
// ---------------------------------------------------------------------------

/// Template cells. Panics on a known shape over the cell
/// bound (anti-OOM); use [`try_template_cells`] for untrusted
/// dimensions. Unknown shapes and non-positive dimensions
/// return empty, never panic.
pub fn template_cells(shape_kind: &str, width: i64, height: i64) -> CellSet {
    try_template_cells(shape_kind, width, height).unwrap_or_else(|e| panic!("{e}"))
}

/// Checked [`template_cells`].
pub fn try_template_cells(shape_kind: &str, width: i64, height: i64) -> Result<CellSet, String> {
    if width <= 0 || height <= 0 {
        return Ok(CellSet::new());
    }
    // Known shapes materialise up to width*height cells; gate
    // them like every other grid allocation. Unknown shapes
    // still return empty without touching the dimensions.
    if matches!(
        shape_kind,
        "rectangle_solid"
            | "rectangle_hollow"
            | "ring"
            | "pyramid"
            | "cross"
            | "irregular"
            | "line"
            | "l_shape"
            | "checker"
            | "diagonal"
    ) {
        check_allocatable(width as usize, height as usize)?;
    }
    let (cx, cy) = (width / 2, height / 2);
    Ok(match shape_kind {
        "rectangle_solid" => (0..height)
            .flat_map(|y| (0..width).map(move |x| (x, y)))
            .collect(),
        "rectangle_hollow" | "ring" => (0..height)
            .flat_map(|y| (0..width).map(move |x| (x, y)))
            .filter(|&(x, y)| x == 0 || x == width - 1 || y == 0 || y == height - 1)
            .collect(),
        "pyramid" => {
            let mut cells = CellSet::new();
            for r in 0..height {
                for x in 0.max(cx - r)..width.min(cx + r + 1) {
                    cells.add((x, r));
                }
            }
            cells
        }
        "cross" | "irregular" => {
            let row: CellSet = (0..width).map(|x| (x, cy)).collect();
            let col: CellSet = (0..height).map(|y| (cx, y)).collect();
            row.union(&col)
        }
        "line" => (0..width).map(|x| (x, cy)).collect(),
        "l_shape" => {
            let col: CellSet = (0..height).map(|y| (0, y)).collect();
            let row: CellSet = (0..width).map(|x| (x, height - 1)).collect();
            col.union(&row)
        }
        "checker" => (0..height)
            .flat_map(|y| (0..width).map(move |x| (x, y)))
            .filter(|&(x, y)| (x + y) % 2 == 0)
            .collect(),
        "diagonal" => (0..width.min(height)).map(|i| (i, i)).collect(),
        // Unknown shape: empty template (baseline gets nothing),
        // never a panic.
        _ => CellSet::new(),
    })
}

/// Memorized-template baseline drawing (first colour/symbol).
pub fn template_drawing(task: &Task) -> Drawing {
    check_task_allocatable(task);
    let (Some(color), Some(symbol)) = (task.allowed_colors.first(), task.allowed_symbols.first())
    else {
        return Drawing::from_cells(task.width, task.height, Vec::new());
    };
    let color = color.clone();
    let symbol = symbol.clone();
    let cells = template_cells(&task.shape_kind, task.width as i64, task.height as i64);
    let mut sorted = cells.to_vec();
    sorted.sort();
    Drawing::from_cells(
        task.width,
        task.height,
        sorted
            .into_iter()
            .map(|(x, y)| Block::new(x as usize, y as usize, color.clone(), symbol.clone()))
            .collect::<Vec<_>>(),
    )
}

// ---------------------------------------------------------------------------
// Audit record + gain aggregation
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
/// Shortcut audit record (see the module documentation).
pub struct ShortcutAudit {
    /// Task id.
    pub task_id: String,
    /// Whether a global-planning rule is present.
    pub has_global_rule: bool,
    /// Global-planning rule kinds.
    pub global_kinds: Vec<String>,
    /// Greedy baseline: verdict.
    pub greedy_verdict: f64,
    /// Greedy baseline: rules satisfied.
    pub greedy_rules_satisfied: usize,
    /// Greedy baseline: cells matching.
    pub greedy_cells_matching: usize,
    /// Template baseline: verdict.
    pub template_verdict: f64,
    /// Template baseline: rules satisfied.
    pub template_rules_satisfied: usize,
    /// Template baseline: cells matching.
    pub template_cells_matching: usize,
    /// Local search baseline: verdict.
    pub local_search_verdict: f64,
    /// Local search baseline: rules satisfied.
    pub local_search_rules_satisfied: usize,
    /// Local search baseline: cells matching.
    pub local_search_cells_matching: usize,
    /// Lookahead baseline: verdict.
    pub lookahead_verdict: f64,
    /// Lookahead baseline: rules satisfied.
    pub lookahead_rules_satisfied: usize,
    /// Lookahead baseline: cells matching.
    pub lookahead_cells_matching: usize,
    /// Beam8 baseline: verdict.
    pub beam8_verdict: f64,
    /// Beam8 baseline: rules satisfied.
    pub beam8_rules_satisfied: usize,
    /// Beam8 baseline: cells matching.
    pub beam8_cells_matching: usize,
    /// Beam16 baseline: verdict.
    pub beam16_verdict: f64,
    /// Beam16 baseline: rules satisfied.
    pub beam16_rules_satisfied: usize,
    /// Beam16 baseline: cells matching.
    pub beam16_cells_matching: usize,
    /// Beam20 baseline: verdict.
    pub beam20_verdict: f64,
    /// Beam20 baseline: rules satisfied.
    pub beam20_rules_satisfied: usize,
    /// Beam20 baseline: cells matching.
    pub beam20_cells_matching: usize,
    /// Beam repair baseline: verdict.
    pub beam_repair_verdict: f64,
    /// Beam repair baseline: rules satisfied.
    pub beam_repair_rules_satisfied: usize,
    /// Beam repair baseline: cells matching.
    pub beam_repair_cells_matching: usize,
    /// Exhaustive baseline: verdict.
    pub exhaustive_verdict: f64,
    /// Exhaustive baseline: rules satisfied.
    pub exhaustive_rules_satisfied: usize,
    /// Exhaustive baseline: cells matching.
    pub exhaustive_cells_matching: usize,
    /// Total rules.
    pub rules_total: usize,
    /// Shortcut gain.
    pub shortcut_gain: f64,
    /// Shortcut solves.
    pub shortcut_solves: bool,
}

impl ShortcutAudit {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let kinds: Vec<String> = self
            .global_kinds
            .iter()
            .map(|k| engine_core::json_str(k))
            .collect();
        format!(
            "{{\"task_id\": {}, \"has_global_rule\": {}, \"global_kinds\": [{}], \
             \"greedy_verdict\": {}, \"greedy_rules_satisfied\": {}, \"greedy_cells_matching\": {}, \
             \"template_verdict\": {}, \"template_rules_satisfied\": {}, \"template_cells_matching\": {}, \
             \"local_search_verdict\": {}, \"local_search_rules_satisfied\": {}, \"local_search_cells_matching\": {}, \
             \"lookahead_verdict\": {}, \"lookahead_rules_satisfied\": {}, \"lookahead_cells_matching\": {}, \
             \"beam8_verdict\": {}, \"beam8_rules_satisfied\": {}, \"beam8_cells_matching\": {}, \
             \"beam16_verdict\": {}, \"beam16_rules_satisfied\": {}, \"beam16_cells_matching\": {}, \
             \"beam20_verdict\": {}, \"beam20_rules_satisfied\": {}, \"beam20_cells_matching\": {}, \
             \"beam_repair_verdict\": {}, \"beam_repair_rules_satisfied\": {}, \"beam_repair_cells_matching\": {}, \
             \"exhaustive_verdict\": {}, \"exhaustive_rules_satisfied\": {}, \"exhaustive_cells_matching\": {}, \
             \"rules_total\": {}, \"shortcut_gain\": {}, \"shortcut_solves\": {}}}",
            engine_core::json_str(&self.task_id),
            self.has_global_rule,
            kinds.join(", "),
            json_f64(self.greedy_verdict),
            self.greedy_rules_satisfied,
            self.greedy_cells_matching,
            json_f64(self.template_verdict),
            self.template_rules_satisfied,
            self.template_cells_matching,
            json_f64(self.local_search_verdict),
            self.local_search_rules_satisfied,
            self.local_search_cells_matching,
            json_f64(self.lookahead_verdict),
            self.lookahead_rules_satisfied,
            self.lookahead_cells_matching,
            json_f64(self.beam8_verdict),
            self.beam8_rules_satisfied,
            self.beam8_cells_matching,
            json_f64(self.beam16_verdict),
            self.beam16_rules_satisfied,
            self.beam16_cells_matching,
            json_f64(self.beam20_verdict),
            self.beam20_rules_satisfied,
            self.beam20_cells_matching,
            json_f64(self.beam_repair_verdict),
            self.beam_repair_rules_satisfied,
            self.beam_repair_cells_matching,
            json_f64(self.exhaustive_verdict),
            self.exhaustive_rules_satisfied,
            self.exhaustive_cells_matching,
            self.rules_total,
            json_f64(self.shortcut_gain),
            self.shortcut_solves
        )
    }
}

fn baseline_verdicts(task: &Task) -> Vec<(&'static str, WriteResult)> {
    vec![
        ("greedy", verify_drawing(task, &greedy_local_drawing(task))),
        ("template", verify_drawing(task, &template_drawing(task))),
        (
            "local_search",
            verify_drawing(task, &local_search_drawing(task)),
        ),
        (
            "lookahead",
            verify_drawing(task, &lookahead_repair_drawing(task)),
        ),
        ("beam8", verify_drawing(task, &beam_search_drawing(task, 8))),
        (
            "beam16",
            verify_drawing(task, &beam_search_drawing(task, 16)),
        ),
        (
            "beam20",
            verify_drawing(task, &beam_search_drawing(task, 20)),
        ),
        (
            "beam_repair",
            verify_drawing(task, &beam_repair_drawing(task, 4)),
        ),
        (
            "exhaustive",
            verify_drawing(
                task,
                &exhaustive_search_drawing(task, EXHAUSTIVE_NODE_BUDGET),
            ),
        ),
    ]
}

/// Per-baseline rules share, in [`BASELINE_NAMES`] order.
pub fn baseline_rule_shares(task: &Task) -> Vec<(&'static str, f64)> {
    let rules_total = task.rules.len();
    if rules_total == 0 {
        // No rules = no evidence; do not run baselines at all.
        return BASELINE_NAMES.iter().map(|n| (*n, 0.0)).collect();
    }
    let verdicts = baseline_verdicts(task);
    verdicts
        .into_iter()
        .map(|(name, v)| (name, v.rules_satisfied as f64 / rules_total as f64))
        .collect()
}

/// Family gain: SUM over tasks of per-task gains (max baseline
/// share). The single aggregation definition.
pub fn family_audit_gain(tasks: &[Task]) -> f64 {
    tasks
        .iter()
        .map(|t| {
            baseline_rule_shares(t)
                .into_iter()
                .map(|(_, share)| share)
                .fold(f64::NEG_INFINITY, f64::max)
        })
        .sum::<f64>()
        + 0.0
}

/// Run all nine baselines and report what they obtain.
pub fn audit_task(task: &Task) -> ShortcutAudit {
    if task.rules.is_empty()
        || task.width == 0
        || task.height == 0
        || task.allowed_colors.is_empty()
        || task.allowed_symbols.is_empty()
    {
        // Degenerate task: zeroed audit, never a shortcut pass.
        return ShortcutAudit {
            task_id: task.task_id.clone(),
            has_global_rule: has_global_planning_rule(task),
            global_kinds: global_planning_kinds(task),
            greedy_verdict: 0.0,
            greedy_rules_satisfied: 0,
            greedy_cells_matching: 0,
            template_verdict: 0.0,
            template_rules_satisfied: 0,
            template_cells_matching: 0,
            local_search_verdict: 0.0,
            local_search_rules_satisfied: 0,
            local_search_cells_matching: 0,
            lookahead_verdict: 0.0,
            lookahead_rules_satisfied: 0,
            lookahead_cells_matching: 0,
            beam8_verdict: 0.0,
            beam8_rules_satisfied: 0,
            beam8_cells_matching: 0,
            beam16_verdict: 0.0,
            beam16_rules_satisfied: 0,
            beam16_cells_matching: 0,
            beam20_verdict: 0.0,
            beam20_rules_satisfied: 0,
            beam20_cells_matching: 0,
            beam_repair_verdict: 0.0,
            beam_repair_rules_satisfied: 0,
            beam_repair_cells_matching: 0,
            exhaustive_verdict: 0.0,
            exhaustive_rules_satisfied: 0,
            exhaustive_cells_matching: 0,
            rules_total: task.rules.len(),
            shortcut_gain: 0.0,
            shortcut_solves: false,
        };
    }
    let verdicts = baseline_verdicts(task);
    let get = |name: &str| -> &WriteResult {
        &verdicts
            .iter()
            .find(|(n, _)| *n == name)
            .expect("baseline_verdicts emits every BASELINE_NAMES entry")
            .1
    };
    let greedy = get("greedy");
    let template = get("template");
    let local_search = get("local_search");
    let lookahead = get("lookahead");
    let beam8 = get("beam8");
    let beam16 = get("beam16");
    let beam20 = get("beam20");
    let beam_repair = get("beam_repair");
    let exhaustive = get("exhaustive");
    let rules_total = task.rules.len();
    let best_rules = [
        greedy.rules_satisfied,
        template.rules_satisfied,
        local_search.rules_satisfied,
        lookahead.rules_satisfied,
        beam8.rules_satisfied,
        beam16.rules_satisfied,
        beam20.rules_satisfied,
        beam_repair.rules_satisfied,
        exhaustive.rules_satisfied,
    ]
    .into_iter()
    .max()
    .unwrap();
    let gain = if rules_total > 0 {
        best_rules as f64 / rules_total as f64
    } else {
        0.0
    };
    ShortcutAudit {
        task_id: task.task_id.clone(),
        has_global_rule: has_global_planning_rule(task),
        global_kinds: global_planning_kinds(task),
        greedy_verdict: greedy.verdict,
        greedy_rules_satisfied: greedy.rules_satisfied,
        greedy_cells_matching: greedy.cells_matching,
        template_verdict: template.verdict,
        template_rules_satisfied: template.rules_satisfied,
        template_cells_matching: template.cells_matching,
        local_search_verdict: local_search.verdict,
        local_search_rules_satisfied: local_search.rules_satisfied,
        local_search_cells_matching: local_search.cells_matching,
        lookahead_verdict: lookahead.verdict,
        lookahead_rules_satisfied: lookahead.rules_satisfied,
        lookahead_cells_matching: lookahead.cells_matching,
        beam8_verdict: beam8.verdict,
        beam8_rules_satisfied: beam8.rules_satisfied,
        beam8_cells_matching: beam8.cells_matching,
        beam16_verdict: beam16.verdict,
        beam16_rules_satisfied: beam16.rules_satisfied,
        beam16_cells_matching: beam16.cells_matching,
        beam20_verdict: beam20.verdict,
        beam20_rules_satisfied: beam20.rules_satisfied,
        beam20_cells_matching: beam20.cells_matching,
        beam_repair_verdict: beam_repair.verdict,
        beam_repair_rules_satisfied: beam_repair.rules_satisfied,
        beam_repair_cells_matching: beam_repair.cells_matching,
        exhaustive_verdict: exhaustive.verdict,
        exhaustive_rules_satisfied: exhaustive.rules_satisfied,
        exhaustive_cells_matching: exhaustive.cells_matching,
        rules_total,
        shortcut_gain: gain,
        shortcut_solves: [
            greedy.verdict,
            template.verdict,
            local_search.verdict,
            lookahead.verdict,
            beam8.verdict,
            beam16.verdict,
            beam20.verdict,
            beam_repair.verdict,
            exhaustive.verdict,
        ]
        .contains(&1.0),
    }
}

/// True iff a model's result is at the shortcut level.
pub fn flag_model(result: &WriteResult, audit: &ShortcutAudit) -> bool {
    // Non-finite verdicts are flagged, never waved through by
    // NaN comparisons evaluating to false.
    let verdicts = [
        result.verdict,
        audit.greedy_verdict,
        audit.template_verdict,
        audit.local_search_verdict,
        audit.lookahead_verdict,
        audit.beam8_verdict,
        audit.beam16_verdict,
        audit.beam20_verdict,
        audit.beam_repair_verdict,
        audit.exhaustive_verdict,
    ];
    if verdicts.iter().any(|v| !v.is_finite()) {
        return true;
    }
    let best_verdict = [
        audit.greedy_verdict,
        audit.template_verdict,
        audit.local_search_verdict,
        audit.lookahead_verdict,
        audit.beam8_verdict,
        audit.beam16_verdict,
        audit.beam20_verdict,
        audit.beam_repair_verdict,
        audit.exhaustive_verdict,
    ]
    .into_iter()
    .fold(f64::NEG_INFINITY, f64::max);
    let best_rules = [
        audit.greedy_rules_satisfied,
        audit.template_rules_satisfied,
        audit.local_search_rules_satisfied,
        audit.lookahead_rules_satisfied,
        audit.beam8_rules_satisfied,
        audit.beam16_rules_satisfied,
        audit.beam20_rules_satisfied,
        audit.beam_repair_rules_satisfied,
        audit.exhaustive_rules_satisfied,
    ]
    .into_iter()
    .max()
    .unwrap();
    result.verdict <= best_verdict && result.rules_satisfied <= best_rules
}

// ---------------------------------------------------------------------------
// Shortcut-removed variant (relabel)
// ---------------------------------------------------------------------------

fn deranged_perm(rng: &mut PyRandom, items: &[String]) -> Vec<String> {
    if items.len() < 2 {
        return items.to_vec();
    }
    let mut perm = items.to_vec();
    rng.shuffle(&mut perm);
    if perm == items {
        perm.swap(0, 1);
    }
    perm
}

fn map_rule(
    rule: &Rule,
    color_map: &BTreeMap<String, String>,
    symbol_map: &BTreeMap<String, String>,
) -> Rule {
    // Corrupt rule: leave it untouched rather than panicking in
    // Rule::from_pairs while rebuilding it.
    if validate_rule_params(rule).is_err() {
        return rule.clone();
    }
    let mut params: BTreeMap<String, String> = rule.params.iter().cloned().collect();
    let map_get =
        |map: &BTreeMap<String, String>, key: &str, params: &BTreeMap<String, String>| match params
            .get(key)
        {
            Some(v) => map.get(v).cloned().unwrap_or_else(|| v.clone()),
            None => String::new(),
        };
    match rule.kind.as_str() {
        "count" | "percentage" => match params.get("target").map(|s| s.as_str()) {
            Some("color") if params.contains_key("value") => {
                let v = map_get(color_map, "value", &params);
                params.insert("value".into(), v);
            }
            Some("symbol") if params.contains_key("value") => {
                let v = map_get(symbol_map, "value", &params);
                params.insert("value".into(), v);
            }
            _ => {}
        },
        "mixed" => {
            let mapping = match params.get("target").map(|s| s.as_str()) {
                Some("color") => Some(color_map),
                Some("symbol") => Some(symbol_map),
                _ => None,
            };
            if let Some(mapping) = mapping {
                for key in ["value1", "value2"] {
                    if params.contains_key(key) {
                        let v = map_get(mapping, key, &params);
                        params.insert(key.into(), v);
                    }
                }
            }
        }
        "equal_division" => {
            let mapping = match params.get("target").map(|s| s.as_str()) {
                Some("color") => Some(color_map),
                Some("symbol") => Some(symbol_map),
                _ => None,
            };
            if let Some(mapping) = mapping {
                let values: Vec<String> = params
                    .get("values")
                    .map(|s| s.as_str())
                    .unwrap_or("")
                    .split(',')
                    .map(|v| mapping.get(v).cloned().unwrap_or_else(|| v.to_string()))
                    .collect();
                params.insert("values".into(), values.join(","));
            }
        }
        "adjacency_ban" | "adjacency_require" => {
            for key in ["first", "second"] {
                let Some(side) = params.get(key).cloned() else {
                    continue;
                };
                let (side_kind, side_val) = side.split_once(':').unwrap_or((&side, ""));
                if side_kind == "color" {
                    let v = color_map
                        .get(side_val)
                        .cloned()
                        .unwrap_or_else(|| side_val.to_string());
                    params.insert(key.into(), format!("color:{v}"));
                } else if side_kind == "symbol" {
                    let v = symbol_map
                        .get(side_val)
                        .cloned()
                        .unwrap_or_else(|| side_val.to_string());
                    params.insert(key.into(), format!("symbol:{v}"));
                }
            }
        }
        "position" => {
            if params.contains_key("color") {
                let c = map_get(color_map, "color", &params);
                params.insert("color".into(), c);
            }
            if params.contains_key("symbol") {
                let s = map_get(symbol_map, "symbol", &params);
                params.insert("symbol".into(), s);
            }
        }
        _ => {}
    }
    let pairs: Vec<(&str, &str)> = params
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    Rule::from_pairs(&rule.kind, &pairs)
}

/// Shortcut-removed variant: same structure, shuffled surface
/// labels (deterministic derangement from `seed`).
pub fn relabel_task(task: &Task, seed: u64) -> Task {
    let mut rng = PyRandom::new(seed);
    let new_symbols = deranged_perm(&mut rng, &task.allowed_symbols);
    let new_colors = deranged_perm(&mut rng, &task.allowed_colors);
    let symbol_map: BTreeMap<String, String> = task
        .allowed_symbols
        .iter()
        .cloned()
        .zip(new_symbols.iter().cloned())
        .collect();
    let color_map: BTreeMap<String, String> = task
        .allowed_colors
        .iter()
        .cloned()
        .zip(new_colors.iter().cloned())
        .collect();
    let new_ideal = Drawing::from_cells(
        task.width,
        task.height,
        task.ideal
            .filled_cells()
            .into_iter()
            .map(|b| {
                Block::new(
                    b.x,
                    b.y,
                    color_map
                        .get(&b.color)
                        .cloned()
                        .unwrap_or_else(|| b.color.clone()),
                    symbol_map
                        .get(&b.symbol)
                        .cloned()
                        .unwrap_or_else(|| b.symbol.clone()),
                )
            })
            .collect::<Vec<_>>(),
    );
    let new_rules: Vec<Rule> = task
        .rules
        .iter()
        .map(|r| map_rule(r, &color_map, &symbol_map))
        .collect();
    let mut variant = Task::new(
        format!("{}-R{seed}", task.task_id),
        task.seed,
        task.width,
        task.height,
        task.shape_kind.clone(),
        task.symbol_mode.clone(),
        new_symbols,
        new_colors,
        new_rules,
        new_ideal,
    );
    variant.unique = task.unique;
    variant.uniqueness_method = task.uniqueness_method.clone();
    variant.uniqueness_detail = task.uniqueness_detail.clone();
    variant.position_rule_fraction = task.position_rule_fraction;
    variant.global_only_unique = task.global_only_unique;
    variant.description = textgen::describe(&variant);
    variant.prompt = textgen::prompt(&variant);
    variant
}

/// Verdict on original minus verdict on relabelled variant.
pub fn shortcut_removed_drop(original: &WriteResult, variant: &WriteResult) -> f64 {
    original.verdict - variant.verdict
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_generation::drawing::{generate_propagation_task, PropagationOptions};

    #[test]
    fn audit_small_task() {
        let opts = PropagationOptions {
            seed: Some(3),
            width: Some(5),
            height: Some(5),
            family: Some("tiling".to_string()),
            ..Default::default()
        };
        let task = generate_propagation_task(&opts).unwrap().unwrap();
        let audit = audit_task(&task);
        assert_eq!(audit.rules_total, task.rules.len());
        assert!(audit.shortcut_gain >= 0.0 && audit.shortcut_gain <= 1.0);
        let shares = baseline_rule_shares(&task);
        assert_eq!(shares.len(), 9);
        let max_share = shares.iter().map(|(_, s)| *s).fold(0.0, f64::max);
        assert_eq!(max_share, audit.shortcut_gain);
        // Exact Python reference values for this task
        // (engine.shortcut_audit.audit_task, seed=3 tiling 5x5):
        assert_eq!(audit.rules_total, 10);
        assert_eq!(audit.greedy_rules_satisfied, 5);
        assert_eq!(audit.template_rules_satisfied, 1);
        assert_eq!(audit.local_search_rules_satisfied, 6);
        assert_eq!(audit.lookahead_rules_satisfied, 6);
        assert_eq!(audit.beam8_rules_satisfied, 6);
        assert_eq!(audit.beam20_rules_satisfied, 6);
        assert_eq!(audit.exhaustive_rules_satisfied, 3);
        assert_eq!(audit.shortcut_gain, 0.6);
        assert!(!audit.shortcut_solves);
    }

    #[test]
    fn relabel_preserves_structure() {
        let opts = PropagationOptions {
            seed: Some(3),
            width: Some(13),
            height: Some(13),
            family: Some("symmetry".to_string()),
            ..Default::default()
        };
        let task = generate_propagation_task(&opts).unwrap().unwrap();
        let variant = relabel_task(&task, 0);
        assert_eq!(variant.ideal.n_filled(), task.ideal.n_filled());
        assert_eq!(variant.rules.len(), task.rules.len());
        let result = verify_drawing(&variant, &variant.ideal);
        assert_eq!(result.verdict, 1.0);
        // Python relabel_task(task, 0) on the 5x5 seed-3 tiling task
        // gives symbols ('#','-','*','+'), colours
        // ('red','blue','yellow','green'); same seed/alphabets here
        // (13x13 symmetry task, same default palettes) must match.
        assert_eq!(variant.allowed_symbols, vec!["#", "-", "*", "+"]);
        assert_eq!(
            variant.allowed_colors,
            vec!["red", "blue", "yellow", "green"]
        );
    }

    #[test]
    fn adversarial_degenerate_audit() {
        let opts = PropagationOptions {
            seed: Some(3),
            width: Some(5),
            height: Some(5),
            family: Some("tiling".to_string()),
            ..Default::default()
        };
        let mut task = generate_propagation_task(&opts).unwrap().unwrap();
        // Beam width 0 panicked on beam[0].
        let _ = beam_search_drawing(&task, 0);
        let _ = beam_repair_drawing(&task, 0);
        // Unknown template shape / negative size: empty, no panic.
        assert_eq!(template_cells("bogus", 3, 3).len(), 0);
        assert_eq!(template_cells("cross", -3, 3).len(), 0);
        // Checked twins: huge known shape = Err (not panic),
        // unknown shape stays empty even at huge dimensions,
        // and the baseline gate refuses a forged huge task.
        assert!(try_template_cells("cross", 1_000_000, 1_000_000).is_err());
        assert_eq!(
            try_template_cells("bogus", 1_000_000, 1_000_000)
                .unwrap()
                .len(),
            0
        );
        assert_eq!(
            try_template_cells("cross", 3, 3).unwrap().len(),
            template_cells("cross", 3, 3).len()
        );
        assert!(try_check_task_allocatable(&task).is_ok());
        let mut forged = task.clone();
        forged.width = 1_000_000;
        forged.height = 1_000_000;
        assert!(try_check_task_allocatable(&forged).is_err());
        // Empty rules: zeroed audit, never shortcut_solves.
        task.rules.clear();
        let audit = audit_task(&task);
        assert_eq!(audit.shortcut_gain, 0.0);
        assert!(!audit.shortcut_solves);
        assert!(baseline_rule_shares(&task).iter().all(|(_, s)| *s == 0.0));
        // Empty family gain is +0.0.
        assert_eq!(family_audit_gain(&[]).to_bits(), 0.0f64.to_bits());
        // Corrupt rule relabel: untouched, no panic.
        task.rules = vec![Rule {
            kind: "count".into(),
            params: vec![],
        }];
        let variant = relabel_task(&task, 0);
        assert_eq!(variant.rules.len(), 1);
    }

    use engine_core::json_has_bare_nonfinite_token as bare_nonfinite_20261220;

    fn audit_fixture_20261220() -> ShortcutAudit {
        ShortcutAudit {
            task_id: "t1".into(),
            has_global_rule: true,
            global_kinds: vec!["symmetry".into()],
            greedy_verdict: 0.0,
            greedy_rules_satisfied: 5,
            greedy_cells_matching: 20,
            template_verdict: 0.0,
            template_rules_satisfied: 1,
            template_cells_matching: 9,
            local_search_verdict: 1.0,
            local_search_rules_satisfied: 10,
            local_search_cells_matching: 25,
            lookahead_verdict: 0.0,
            lookahead_rules_satisfied: 6,
            lookahead_cells_matching: 21,
            beam8_verdict: 0.0,
            beam8_rules_satisfied: 6,
            beam8_cells_matching: 22,
            beam16_verdict: 0.0,
            beam16_rules_satisfied: 7,
            beam16_cells_matching: 23,
            beam20_verdict: 0.0,
            beam20_rules_satisfied: 6,
            beam20_cells_matching: 22,
            beam_repair_verdict: 1.0,
            beam_repair_rules_satisfied: 10,
            beam_repair_cells_matching: 25,
            exhaustive_verdict: 1.0,
            exhaustive_rules_satisfied: 10,
            exhaustive_cells_matching: 25,
            rules_total: 10,
            shortcut_gain: 0.6,
            shortcut_solves: false,
        }
    }
    #[test]
    fn valid_output_fingerprint_20261220() {
        let s = audit_fixture_20261220().to_json();
        assert_eq!(
            (s.len(), engine_core::fnv1a(&s)),
            (909, 8783959311019356257),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_json_renders_null_20261220() {
        let mut a = audit_fixture_20261220();
        a.greedy_verdict = f64::NAN;
        a.shortcut_gain = f64::INFINITY;
        a.exhaustive_verdict = f64::NEG_INFINITY;
        let s = a.to_json();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("\"greedy_verdict\": null"), "{s}");
        assert!(s.contains("\"shortcut_gain\": null"), "{s}");
    }

    #[test]
    #[should_panic(expected = "exceeds 16777216 cells")]
    fn audit_huge_task_refused_before_allocation() {
        // Forged dimensions: baselines allocate an empty grid
        // first; that allocation must be gated, not OOM-killed.
        let opts = PropagationOptions {
            seed: Some(3),
            width: Some(5),
            height: Some(5),
            family: Some("tiling".to_string()),
            ..Default::default()
        };
        let mut task = generate_propagation_task(&opts).unwrap().unwrap();
        task.width = 1_000_000;
        task.height = 1_000_000;
        let _ = audit_task(&task);
    }
}
