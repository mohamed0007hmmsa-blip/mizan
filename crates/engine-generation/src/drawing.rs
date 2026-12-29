//! Drawing generation: port of `engine/drawing.py` (propagation
//! path) -- the headline confirmed-task generator.
//!
//! `generate_propagation_task` builds candidates witness-first
//! (ideal + rules together) for the families symmetry / tiling /
//! pyramid / irregular / symmetry_tiling / symmetry_irregular,
//! single- and multi-content, and issues a task ONLY when
//! `propagate::prove_unique` certifies exactly one satisfying
//! drawing. Opt-in `extra_rule_kinds` additionally emits the
//! three kinds candidates never emit (percentage / mixed /
//! adjacency_require) where non-vacuously derivable, substituted
//! for redundant count rules; the default path is unchanged.
//! Same seed = same task as Python: RNG call order is
//! preserved exactly, including candidate lists built from Python
//! set iteration order (see [`PySet`], a CPython-3.12 set-table
//! emulation -- without it, `rng.choice` over a set-derived list
//! picks a different cell and the ruler changes).
//!
//! The legacy exhaustive path `generate_task` /
//! `generate_full_task` / `generate_tasks` (shape cells ->
//! fill -> derived rules -> `engine_uniqueness::uniqueness` GENERATE ->
//! CHECK -> ADD RULE loop -> difficulty floor) is ported
//! below with the same exact RNG call order, including
//! CPython set iteration order wherever a candidate list or a
//! `next(...)` over a set decides an outcome.

use engine_core::blocks::{is_valid_token, Block, Drawing, COLORS, LETTERS, SYMBOLS};
use engine_core::program::{rule_sort_key, Rule, Task, RULE_KINDS, SHAPE_KINDS};
use engine_core::pyrng::PyRandom;
use engine_rules::rules::{percent_to_count, try_check_rule, try_pyramid_cells, validate_rule_set};
use engine_text::prompt_ast::check_correspondence;
use engine_text::textgen;
use engine_uniqueness::propagate::prove_unique;
use engine_uniqueness::uniqueness::{
    check_uniqueness, check_uniqueness_expanded, difficulty_floor_ok, enforce_uniqueness,
    enforce_uniqueness_expanded, find_discriminators, fresh_novel_symbol, position_add_allowed,
    position_rule_fraction as uniq_position_rule_fraction, rule_mentions_symbol, symmetry_classes,
    DEFAULT_NODE_BUDGET, DEFAULT_TIME_BUDGET_S, MAX_DISCRIMINATORS, MIN_RULES,
};
use engine_verify::verify::validate_task_complete;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

/// CPython set-table emulation, moved to `engine-core` so that
/// `engine-text` / `engine-audit` can use [`CellSet`] without
/// depending on this generation crate (that would be a cycle:
/// generation depends on text for task descriptions).
/// Re-exported here so `drawing::PySet` / `drawing::CellSet`
/// keep working.
pub use engine_core::pyset::{py_int_hash, Cell, CellSet, PyHashKey, PySet};

/// Minimum filled cells.
pub const MIN_FILLED_CELLS: usize = 3;
/// Propagation maximum attempts.
pub const PROPAGATION_MAX_ATTEMPTS: usize = 12;
/// Propagation families.
pub const PROPAGATION_FAMILIES: [&str; 6] = [
    "symmetry",
    "tiling",
    "pyramid",
    "irregular",
    "symmetry_tiling",
    "symmetry_irregular",
];
const PROP_COMBINED_FAMILIES: [&str; 2] = ["symmetry_tiling", "symmetry_irregular"];

fn default_colors() -> Vec<String> {
    COLORS[..4].iter().map(|s| s.to_string()).collect()
}
fn default_symbols() -> Vec<String> {
    SYMBOLS[..4].iter().map(|s| s.to_string()).collect()
}

/// Alphabets are sets: a duplicated colour/symbol must be
/// rejected at generation, not issued in a task claiming
/// uniqueness (duplicates create phantom freedom downstream).
/// Every palette token must also be usable in a block, a rule
/// parameter and a printed prompt sentence: a token failing
/// [`is_valid_token`] (empty, ASCII whitespace, a canonical
/// delimiter) used to panic inside `Block::new` during
/// candidate construction, and a token carrying other Unicode
/// whitespace, a control character or a bidi/zero-width format
/// character panicked or silently spoofed the prompt text.
/// A colour ending in `.` cannot end a prompt sentence
/// unambiguously (it was refused only later, by the prompt
/// correspondence gate, with an internal error); symbols are
/// quoted in prompts, so a trailing dot stays legal there.
/// Valid palettes (colour words, multi-character tokens, emoji
/// including ZWJ sequences) are unaffected.
fn check_palette(name: &str, values: &Option<Vec<String>>) -> Result<(), String> {
    if let Some(values) = values {
        for value in values {
            let unusable = !is_valid_token(value)
                || value.chars().any(|ch| {
                    ch.is_whitespace()
                        || ch.is_control()
                        || matches!(
                            ch,
                            '\u{200b}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}'
                                | '\u{feff}'
                        )
                })
                || (name == "colours" && value.ends_with('.'));
            if unusable {
                return Err(format!(
                    "{name} palette contains unusable token {}",
                    engine_core::py_repr_str(value)
                ));
            }
        }
        let mut sorted = values.clone();
        sorted.sort();
        sorted.dedup();
        if sorted.len() != values.len() {
            return Err(format!("{name} must not contain duplicates"));
        }
    }
    Ok(())
}

/// Fresh random seed (Python `secrets.randbits(31)`).
pub fn fresh_seed() -> u64 {
    use std::io::Read;
    let mut buf = [0u8; 4];
    if let Ok(mut f) = std::fs::File::open("/dev/urandom") {
        if f.read_exact(&mut buf).is_ok() {
            return (u32::from_le_bytes(buf) >> 1) as u64;
        }
    }
    // Fallback: time-based (only if /dev/urandom is unavailable).
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0);
    (nanos >> 16) & ((1u64 << 31) - 1)
}

fn rng_for(seed: Option<u64>) -> (PyRandom, u64) {
    let effective = seed.unwrap_or_else(fresh_seed);
    (PyRandom::new(effective), effective)
}

fn cell_set(cells: impl IntoIterator<Item = Cell>) -> CellSet {
    cells.into_iter().collect()
}

fn sorted_cells(set: &CellSet) -> Vec<Cell> {
    let mut v = set.to_vec();
    v.sort();
    v
}

// ---------------------------------------------------------------------------
// Shared candidate helpers
// ---------------------------------------------------------------------------

type Meta = BTreeMap<String, i64>;
type Candidate = Option<(Drawing, Vec<Rule>, Meta)>;

fn rule(kind: &str, pairs: &[(&str, &str)]) -> Rule {
    Rule::from_pairs(kind, pairs)
}

fn prop_content_rules(color: &str, symbol: &str, total: usize) -> Vec<Rule> {
    let total_s = total.to_string();
    vec![
        rule(
            "equal_division",
            &[("target", "color"), ("values", color), ("each", &total_s)],
        ),
        rule(
            "equal_division",
            &[("target", "symbol"), ("values", symbol), ("each", &total_s)],
        ),
        rule(
            "count",
            &[
                ("target", "color"),
                ("value", color),
                ("n", &total_s),
                ("op", "=="),
            ],
        ),
        rule(
            "count",
            &[
                ("target", "symbol"),
                ("value", symbol),
                ("n", &total_s),
                ("op", "=="),
            ],
        ),
    ]
}

/// Drop exact duplicate rules (same kind and same params),
/// keeping the first occurrence and the relative order of the
/// rest. A rule list with no duplicates is returned unchanged,
/// and no RNG is consumed, so clean tasks keep their seed,
/// ideal, rule order, description and prompt byte-for-byte.
/// Removing an exact copy never changes the solution set, so a
/// uniqueness proof over the deduplicated set (which the
/// propagation path re-runs before issuing) proves the same
/// claim the duplicated set would have. This is the issuance
/// backstop for every candidate constructor in this file; the
/// known source was the tiling seed-cell list, whose fixed
/// probes coincide on a dimension of 2 (e.g. width 2 gives
/// `(width / 2, 0) == (width - 1, 0)`), emitting the same
/// position pin twice (seed 1907042637, tiling 2x7 multi).
fn dedupe_rules(rules: Vec<Rule>) -> Vec<Rule> {
    let mut out: Vec<Rule> = Vec::with_capacity(rules.len());
    for rule in rules {
        if !out.contains(&rule) {
            out.push(rule);
        }
    }
    out
}

fn prop_position_rules(drawing: &Drawing, cells: &[Cell]) -> Vec<Rule> {
    let mut rules = Vec::new();
    let mut seen: Vec<Cell> = Vec::new();
    for &(x, y) in cells {
        // Fixed probe lists can repeat a cell on tiny grids
        // (tiling probes at dimension 2); pin each cell once.
        if seen.contains(&(x, y)) {
            continue;
        }
        seen.push((x, y));
        if let Some(block) = drawing.at(x as usize, y as usize) {
            rules.push(rule(
                "position",
                &[
                    ("x", &x.to_string()),
                    ("y", &y.to_string()),
                    ("color", &block.color.clone()),
                    ("symbol", &block.symbol.clone()),
                ],
            ));
        }
    }
    rules
}

fn exclusion_rule(x0: i64, y0: i64, x1: i64, y1: i64) -> Rule {
    rule(
        "exclusion",
        &[
            ("x0", &x0.to_string()),
            ("y0", &y0.to_string()),
            ("x1", &x1.to_string()),
            ("y1", &y1.to_string()),
        ],
    )
}

fn shape_is_symmetric(cells: &CellSet, width: i64, height: i64, axis: &str) -> bool {
    match axis {
        "vertical" => cells
            .iter()
            .all(|&(x, y)| cells.contains(&(width - 1 - x, y))),
        "horizontal" => cells
            .iter()
            .all(|&(x, y)| cells.contains(&(x, height - 1 - y))),
        _ => {
            shape_is_symmetric(cells, width, height, "vertical")
                && shape_is_symmetric(cells, width, height, "horizontal")
        }
    }
}

fn prop_connected(filled: &CellSet) -> bool {
    if filled.is_empty() {
        return false;
    }
    let start = *filled.iter().next().unwrap();
    let mut seen: CellSet = cell_set([start]);
    let mut stack = vec![start];
    while let Some((x, y)) = stack.pop() {
        for nb in [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)] {
            if filled.contains(&nb) && !seen.contains(&nb) {
                seen.add(nb);
                stack.push(nb);
            }
        }
    }
    seen.len() == filled.len()
}

fn parity_diff(filled: &CellSet) -> i64 {
    filled
        .iter()
        .map(|&(x, y)| if (x + y) % 2 == 0 { 1 } else { -1 })
        .sum()
}

// ---------------------------------------------------------------------------
// Single-content candidates
// ---------------------------------------------------------------------------

fn prop_symmetry_candidate(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
) -> Candidate {
    let axis = rng.choice(&["vertical", "horizontal"]).to_string();
    let color = rng.choice(colors).clone();
    let symbol = rng.choice(symbols).clone();
    let n_rect = rng.randint(2, 4);
    let mut rects: Vec<(i64, i64, i64, i64)> = Vec::new();
    let mut excluded: CellSet = CellSet::new();
    for _ in 0..60 {
        if rects.len() as i64 >= n_rect {
            break;
        }
        let x0 = rng.randrange(width);
        let y0 = rng.randrange(height);
        let x1 = (width - 1).min(x0 + rng.randint(0, 2));
        let y1 = (height - 1).min(y0 + rng.randint(0, 2));
        let rect = (x0, y0, x1, y1);
        let mirror = if axis == "vertical" {
            (width - 1 - x1, y0, width - 1 - x0, y1)
        } else {
            (x0, height - 1 - y1, x1, height - 1 - y0)
        };
        let mut new_cells: CellSet =
            cell_set((y0..=y1).flat_map(|y| (x0..=x1).map(move |x| (x, y))));
        // Python: new_cells |= {(x,y) for y in range(mirror[1],mirror[3]+1)
        //                      for x in range(mirror[0],mirror[2]+1)}
        let mirror_cells: CellSet = cell_set(
            (mirror.1..=mirror.3).flat_map(|y| (mirror.0..=mirror.2).map(move |x| (x, y))),
        );
        new_cells.merge(&mirror_cells);
        if excluded.union(&new_cells).len() as i64 > (width * height) / 4 {
            continue;
        }
        if new_cells.iter().any(|c| excluded.contains(c)) {
            continue;
        }
        rects.push(rect);
        excluded.merge(&new_cells);
    }
    if rects.is_empty() {
        return None;
    }
    let total = (width * height) as usize - excluded.len();
    if total < MIN_FILLED_CELLS {
        return None;
    }
    let blocks: Vec<Block> = (0..height)
        .flat_map(|y| (0..width).map(move |x| (x, y)))
        .filter(|c| !excluded.contains(c))
        .map(|(x, y)| Block::new(x as usize, y as usize, color.clone(), symbol.clone()))
        .collect();
    let ideal = Drawing::from_cells(width as usize, height as usize, blocks);
    let filled_cells: CellSet = cell_set(
        (0..height)
            .flat_map(|y| (0..width).map(move |x| (x, y)))
            .filter(|c| !excluded.contains(c)),
    );
    let mut side: Vec<Cell> = if axis == "vertical" {
        filled_cells
            .iter()
            .filter(|&&(x, _)| 2 * x < width - 1)
            .cloned()
            .collect()
    } else {
        filled_cells
            .iter()
            .filter(|&&(_, y)| 2 * y < height - 1)
            .cloned()
            .collect()
    };
    side.sort();
    if side.len() < 3 {
        side = sorted_cells(&filled_cells);
    }
    let seed_cells = rng.sample(&side, 3.min(side.len()));
    let mut rules = vec![rule("symmetry", &[("axis", &axis)])];
    rules.extend(prop_content_rules(&color, &symbol, total));
    rules.extend(prop_position_rules(&ideal, &seed_cells));
    for &(x0, y0, x1, y1) in &rects {
        rules.push(exclusion_rule(x0, y0, x1, y1));
    }
    Some((ideal, rules, Meta::new()))
}

fn prop_tiling_candidate(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
) -> Candidate {
    let color = rng.choice(colors).clone();
    let symbol = rng.choice(symbols).clone();
    let vertical = rng.random() < 0.5;
    let span = if vertical { width } else { height };
    let mut period = rng.randint(3, 6);
    if period >= span {
        period = 2.max(span / 2);
    }
    if period < 2 {
        return None;
    }
    let filled_width = rng.randint(1, period - 1);
    let filled: CellSet = if vertical {
        cell_set(
            (0..height)
                .flat_map(|y| (0..width).map(move |x| (x, y)))
                .filter(|&(x, _)| x % period < filled_width),
        )
    } else {
        cell_set(
            (0..height)
                .flat_map(|y| (0..width).map(move |x| (x, y)))
                .filter(|&(_, y)| y % period < filled_width),
        )
    };
    let total = filled.len();
    if total < MIN_FILLED_CELLS || total as i64 >= width * height {
        return None;
    }
    let blocks: Vec<Block> = sorted_cells(&filled)
        .into_iter()
        .map(|(x, y)| Block::new(x as usize, y as usize, color.clone(), symbol.clone()))
        .collect();
    let ideal = Drawing::from_cells(width as usize, height as usize, blocks);
    let mut rules: Vec<Rule> = Vec::new();
    if vertical {
        rules.push(rule(
            "tiling",
            &[("period_x", &period.to_string()), ("period_y", "1")],
        ));
    } else {
        rules.push(rule(
            "tiling",
            &[("period_x", "1"), ("period_y", &period.to_string())],
        ));
    }
    rules.extend(prop_content_rules(&color, &symbol, total));
    let mut seed_cells: Vec<Cell> = if vertical {
        vec![(0, 0), (0, height / 2), (0, height - 1)]
    } else {
        vec![(0, 0), (width / 2, 0), (width - 1, 0)]
    };
    seed_cells.retain(|c| filled.contains(c));
    if seed_cells.len() < 3 {
        seed_cells = sorted_cells(&filled)[..3].to_vec();
    }
    rules.extend(prop_position_rules(&ideal, &seed_cells));
    if vertical {
        let mut x = filled_width;
        while x < width {
            let x1 = (width - 1).min(x + (period - filled_width) - 1);
            rules.push(exclusion_rule(x, 0, x1, height - 1));
            x += period;
        }
    } else {
        let mut y = filled_width;
        while y < height {
            let y1 = (height - 1).min(y + (period - filled_width) - 1);
            rules.push(exclusion_rule(0, y, width - 1, y1));
            y += period;
        }
    }
    Some((ideal, rules, Meta::new()))
}

fn prop_pyramid_candidate(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
) -> Candidate {
    let color = rng.choice(colors).clone();
    let symbol = rng.choice(symbols).clone();
    let max_rows = height.min((width + 1) / 2);
    if max_rows < 2 {
        return None;
    }
    let rows = rng.randint(2, max_rows);
    let apex_y = rng.randrange(height - rows + 1);
    let apex_x = if width - rows + 1 > rows - 1 {
        rng.randrange_range(rows - 1, width - rows + 1, 1)
    } else {
        (width - 1) / 2
    };
    // Checked twin: rows fit the gated grid, so this cannot
    // error today (rows^2 <= width*height <= engine bound);
    // if it ever did, discarding the candidate is fail-safe.
    let cells: Vec<Cell> = try_pyramid_cells(apex_x, apex_y, rows)
        .ok()?
        .into_iter()
        .filter(|&(x, y)| 0 <= x && x < width && 0 <= y && y < height)
        .collect();
    let total = cells.len();
    if total < MIN_FILLED_CELLS {
        return None;
    }
    let blocks: Vec<Block> = cells
        .iter()
        .map(|&(x, y)| Block::new(x as usize, y as usize, color.clone(), symbol.clone()))
        .collect();
    let ideal = Drawing::from_cells(width as usize, height as usize, blocks);
    let mut rules = vec![rule(
        "construction",
        &[
            ("shape", "pyramid"),
            ("apex_x", &apex_x.to_string()),
            ("apex_y", &apex_y.to_string()),
            ("rows", &rows.to_string()),
        ],
    )];
    rules.extend(prop_content_rules(&color, &symbol, total));
    let cell_set_pyramid: CellSet = cell_set(cells.iter().cloned());
    let seed_cells: Vec<Cell> = vec![
        (apex_x, apex_y),
        (apex_x - rows + 1, apex_y + rows - 1),
        (apex_x + rows - 1, apex_y + rows - 1),
    ]
    .into_iter()
    .filter(|c| cell_set_pyramid.contains(c))
    .collect();
    rules.extend(prop_position_rules(&ideal, &seed_cells));
    Some((ideal, rules, Meta::new()))
}

fn prop_irregular_candidate(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
    deviations: i64,
) -> Candidate {
    // Small heights (4-5) at width >= 5 generated nothing
    // before the distinct-heights fix below; retrying inside
    // the candidate only in that previously-empty regime
    // keeps every previously issued task byte-identical while
    // making the small regime reliably issuable within the
    // caller's attempt budget.
    let tries = if width >= 5 && (4..=5).contains(&height) {
        16
    } else {
        1
    };
    for _ in 0..tries {
        if let Some(candidate) =
            prop_irregular_candidate_once(rng, width, height, colors, symbols, deviations)
        {
            return Some(candidate);
        }
    }
    None
}

fn prop_irregular_candidate_once(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
    deviations: i64,
) -> Candidate {
    if colors.len() < 2 || symbols.is_empty() || width < 3 || height < 4 {
        return None;
    }
    let sampled = rng.sample(colors, 2);
    let (color_a, color_b) = (sampled[0].clone(), sampled[1].clone());
    let symbol = rng.choice(symbols).clone();
    let lo = 2.max(height / 4);
    let mut hi = (lo + 1).max((3 * height) / 4);
    if width >= 5 && hi - lo < 2 {
        // Heights are drawn from [lo, hi] and width >= 5
        // requires 3 distinct heights; at height 4-5 the
        // range held only 2 values, so every candidate was
        // rejected (irregular@5 generated 0). Widening only
        // where 3 distinct values were impossible leaves all
        // previously issuable sizes unchanged.
        hi = lo + 2;
    }
    let step = 2.max(height / 5);
    let mut heights: Vec<i64> = Vec::new();
    let mut cur = rng.randint(lo, hi);
    for _ in 0..width {
        heights.push(cur);
        cur = lo.max(hi.min(cur + rng.randint(-step, step)));
    }
    {
        let distinct: PySet<i64> = heights.iter().cloned().collect();
        if width >= 5 && distinct.len() < 3 {
            return None;
        }
    }
    let filled_of = |hs: &[i64]| -> CellSet {
        cell_set((0..width).flat_map(|x| {
            let top = height - hs[x as usize];
            (top..height).map(move |y| (x, y))
        }))
    };
    let mut filled = filled_of(&heights);
    for _guard in 0..(4 * width + 40) {
        let diff = parity_diff(&filled);
        if diff == 0 {
            break;
        }
        let mut xs: Vec<i64> = (0..width).collect();
        rng.shuffle(&mut xs);
        let mut done = false;
        for &x in &xs {
            let top = height - heights[x as usize];
            let s_top = if (x + top) % 2 == 0 { 1 } else { -1 };
            if heights[x as usize] > 2 && ((diff > 0 && s_top > 0) || (diff < 0 && s_top < 0)) {
                heights[x as usize] -= 1;
                done = true;
                break;
            }
        }
        if !done {
            for &x in &xs {
                let top = height - heights[x as usize];
                if top >= 1 {
                    let s_new = if (x + top - 1) % 2 == 0 { 1 } else { -1 };
                    if (diff > 0 && s_new < 0) || (diff < 0 && s_new > 0) {
                        heights[x as usize] += 1;
                        done = true;
                        break;
                    }
                }
            }
        }
        if !done {
            return None;
        }
        filled = filled_of(&heights);
    }
    if parity_diff(&filled) != 0 || filled.len() < MIN_FILLED_CELLS {
        return None;
    }

    let mut holes: CellSet = CellSet::new();
    let mut prots: CellSet = CellSet::new();

    // find_hole / find_prot as closures over rng+filled+holes:
    // implemented inline below via helper fns taking &mut rng.
    fn find_hole(
        rng: &mut PyRandom,
        filled: &CellSet,
        holes: &CellSet,
        parity: i64,
        exclude: &CellSet,
    ) -> Option<Cell> {
        let base = filled.difference(holes);
        let cands: Vec<Cell> = base
            .iter()
            .filter(|&&(x, y)| {
                (x + y) % 2 == parity
                    && !exclude.contains(&(x, y))
                    && [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)]
                        .iter()
                        .filter(|nb| filled.contains(nb))
                        .count()
                        >= 3
            })
            .cloned()
            .collect();
        if cands.is_empty() {
            None
        } else {
            Some(*rng.choice(&cands))
        }
    }
    fn find_prot(
        rng: &mut PyRandom,
        filled: &CellSet,
        width: i64,
        parity: i64,
        exclude: &CellSet,
    ) -> Option<Cell> {
        let mut cands: Vec<Cell> = Vec::new();
        for x in 0..width {
            let ys: Vec<i64> = filled
                .iter()
                .filter(|&&(xx, _)| xx == x)
                .map(|&(_, y)| y)
                .collect();
            if ys.is_empty() {
                continue;
            }
            let c = (x, *ys.iter().min().unwrap() - 1);
            if c.1 >= 0
                && !filled.contains(&c)
                && !exclude.contains(&c)
                && (c.0 + c.1) % 2 == parity
            {
                cands.push(c);
            }
        }
        if cands.is_empty() {
            None
        } else {
            Some(*rng.choice(&cands))
        }
    }

    // Saturating, not `(deviations + 1) / 2`: the latter
    // overflowed (panic in debug, wrap in release) at
    // `deviations == i64::MAX`.
    let n_pairs = deviations.saturating_add(1) / 2;
    for _pair in 0..n_pairs {
        let mut applied = false;
        for _try in 0..200 {
            let kind = rng
                .choice(&["hole+prot", "hole+hole", "prot+prot"])
                .to_string();
            let p = rng.randint(0, 1);
            let empty = CellSet::new();
            let ops: Vec<(&str, Option<Cell>)> = if kind == "hole+prot" {
                vec![
                    ("hole", find_hole(rng, &filled, &holes, p, &empty)),
                    ("prot", find_prot(rng, &filled, width, p, &empty)),
                ]
            } else if kind == "hole+hole" {
                let first = find_hole(rng, &filled, &holes, p, &empty);
                let excl: CellSet = match first {
                    Some(c) => cell_set([c]),
                    None => CellSet::new(),
                };
                vec![
                    ("hole", first),
                    ("hole", find_hole(rng, &filled, &holes, 1 - p, &excl)),
                ]
            } else {
                let first = find_prot(rng, &filled, width, p, &empty);
                let excl: CellSet = match first {
                    Some(c) => cell_set([c]),
                    None => CellSet::new(),
                };
                vec![
                    ("prot", first),
                    ("prot", find_prot(rng, &filled, width, 1 - p, &excl)),
                ]
            };
            if ops.iter().any(|(_, c)| c.is_none()) {
                continue;
            }
            let mut new_filled = filled.copy();
            for (typ, c) in &ops {
                let c = c.unwrap();
                if *typ == "hole" {
                    new_filled.discard(&c);
                } else {
                    new_filled.add(c);
                }
            }
            if new_filled.len() < MIN_FILLED_CELLS || !prop_connected(&new_filled) {
                continue;
            }
            for (typ, c) in &ops {
                if *typ == "hole" {
                    holes.add(c.unwrap());
                } else {
                    prots.add(c.unwrap());
                }
            }
            filled = new_filled;
            applied = true;
            break;
        }
        if !applied {
            return None;
        }
    }
    if parity_diff(&filled) != 0 || !prop_connected(&filled) {
        return None;
    }
    if shape_is_symmetric(&filled, width, height, "vertical")
        || shape_is_symmetric(&filled, width, height, "horizontal")
    {
        return None;
    }

    let total = filled.len();
    let each = total / 2;
    let blocks: Vec<Block> = sorted_cells(&filled)
        .into_iter()
        .map(|(x, y)| {
            Block::new(
                x as usize,
                y as usize,
                if (x + y) % 2 == 0 {
                    color_a.clone()
                } else {
                    color_b.clone()
                },
                symbol.clone(),
            )
        })
        .collect();
    let ideal = Drawing::from_cells(width as usize, height as usize, blocks);
    let each_s = each.to_string();
    let total_s = total.to_string();
    let mut rules: Vec<Rule> = vec![
        rule(
            "equal_division",
            &[
                ("target", "color"),
                ("values", &format!("{color_a},{color_b}")),
                ("each", &each_s),
            ],
        ),
        rule(
            "equal_division",
            &[
                ("target", "symbol"),
                ("values", &symbol),
                ("each", &total_s),
            ],
        ),
        rule(
            "count",
            &[
                ("target", "color"),
                ("value", &color_a),
                ("n", &each_s),
                ("op", "=="),
            ],
        ),
        rule(
            "count",
            &[
                ("target", "color"),
                ("value", &color_b),
                ("n", &each_s),
                ("op", "=="),
            ],
        ),
        rule(
            "count",
            &[
                ("target", "symbol"),
                ("value", &symbol),
                ("n", &total_s),
                ("op", "=="),
            ],
        ),
        rule(
            "adjacency_ban",
            &[
                ("first", &format!("color:{color_a}")),
                ("second", &format!("color:{color_a}")),
                ("direction", "any"),
                ("radius", "1"),
            ],
        ),
        rule(
            "adjacency_ban",
            &[
                ("first", &format!("color:{color_b}")),
                ("second", &format!("color:{color_b}")),
                ("direction", "any"),
                ("radius", "1"),
            ],
        ),
    ];
    let (cover, n_rects) = prop_exclusion_cover_rules(&filled, width, height);
    rules.extend(cover);
    let seed_cells = rng.sample(&sorted_cells(&filled), 3);
    rules.extend(prop_position_rules(&ideal, &seed_cells));
    let distinct_heights: PySet<i64> = heights.iter().cloned().collect();
    let mut meta = Meta::new();
    meta.insert(
        "deviations_applied".into(),
        (holes.len() + prots.len()) as i64,
    );
    meta.insert("holes".into(), holes.len() as i64);
    meta.insert("protrusions".into(), prots.len() as i64);
    meta.insert("exclusion_rects".into(), n_rects as i64);
    meta.insert("distinct_heights".into(), distinct_heights.len() as i64);
    Some((ideal, rules, meta))
}

// ---------------------------------------------------------------------------
// Multi-content candidates + combined couplings
// ---------------------------------------------------------------------------

type Tokens = (String, String, String, String);

fn prop_multi_tokens(rng: &mut PyRandom, colors: &[String], symbols: &[String]) -> Option<Tokens> {
    if colors.len() < 2 || symbols.len() < 2 {
        return None;
    }
    let cs = rng.sample(colors, 2);
    let ss = rng.sample(symbols, 2);
    Some((cs[0].clone(), cs[1].clone(), ss[0].clone(), ss[1].clone()))
}

fn prop_checkerboard_ideal(width: i64, height: i64, filled: &CellSet, tokens: &Tokens) -> Drawing {
    let (color_a, color_b, symbol_a, symbol_b) = tokens;
    let blocks: Vec<Block> = sorted_cells(filled)
        .into_iter()
        .map(|(x, y)| {
            let even = (x + y) % 2 == 0;
            Block::new(
                x as usize,
                y as usize,
                if even {
                    color_a.clone()
                } else {
                    color_b.clone()
                },
                if even {
                    symbol_a.clone()
                } else {
                    symbol_b.clone()
                },
            )
        })
        .collect();
    Drawing::from_cells(width as usize, height as usize, blocks)
}

/// Folded-checkerboard parity for a symmetry axis: the
/// checkerboard parity of the cell's distance from the nearer
/// edge along the axis, plus the other coordinate. When the
/// axis dimension is odd this is exactly `(x + y) % 2` for
/// every cell (mirror preserves checkerboard parity), so
/// existing odd-axis tasks are unchanged. When it is even,
/// plain checkerboard parity flips across the mirror, so a
/// checkerboard ideal can never satisfy the symmetry rule
/// (which requires mirrored cells to carry the same colour
/// and symbol) -- that is why both-even symmetry_tiling and
/// even-width symmetry_irregular generated nothing. Folded
/// parity is mirror-invariant, flips between orthogonal
/// neighbours everywhere except across the centre seam
/// (the two centre lines, which even-axis candidates leave
/// empty and exclude by rule), and is invariant under a
/// period-2 tiling shift on the filled cells.
fn prop_folded_parity(cell: Cell, width: i64, height: i64, axis: &str) -> i64 {
    if axis == "vertical" {
        (cell.0.min(width - 1 - cell.0) + cell.1) % 2
    } else {
        (cell.0 + cell.1.min(height - 1 - cell.1)) % 2
    }
}

fn prop_folded_diff(filled: &CellSet, width: i64, height: i64, axis: &str) -> i64 {
    filled
        .iter()
        .map(|&c| {
            if prop_folded_parity(c, width, height, axis) == 0 {
                1
            } else {
                -1
            }
        })
        .sum()
}

fn prop_folded_ideal(
    width: i64,
    height: i64,
    filled: &CellSet,
    tokens: &Tokens,
    axis: &str,
) -> Drawing {
    let (color_a, color_b, symbol_a, symbol_b) = tokens;
    let blocks: Vec<Block> = sorted_cells(filled)
        .into_iter()
        .map(|(x, y)| {
            let even = prop_folded_parity((x, y), width, height, axis) == 0;
            Block::new(
                x as usize,
                y as usize,
                if even {
                    color_a.clone()
                } else {
                    color_b.clone()
                },
                if even {
                    symbol_a.clone()
                } else {
                    symbol_b.clone()
                },
            )
        })
        .collect();
    Drawing::from_cells(width as usize, height as usize, blocks)
}

/// Connectivity for an even-axis candidate: the centre seam
/// is empty, so the filled cells form two mirrored sides;
/// each side must be non-empty and connected on its own.
fn prop_connected_sides(filled: &CellSet, width: i64, height: i64, axis: &str) -> bool {
    let (mut first, mut second): (CellSet, CellSet) = (CellSet::new(), CellSet::new());
    for &c in filled.iter() {
        let (coord, dim) = if axis == "vertical" {
            (c.0, width)
        } else {
            (c.1, height)
        };
        if coord < dim / 2 - 1 {
            first.add(c);
        } else if coord > dim / 2 {
            second.add(c);
        } else {
            return false;
        }
    }
    prop_connected(&first) && prop_connected(&second)
}

fn prop_multi_content_rules(tokens: &Tokens, total: usize) -> Vec<Rule> {
    let (color_a, color_b, symbol_a, symbol_b) = tokens;
    let each = (total / 2).to_string();
    let mut rules: Vec<Rule> = vec![
        rule(
            "equal_division",
            &[
                ("target", "color"),
                ("values", &format!("{color_a},{color_b}")),
                ("each", &each),
            ],
        ),
        rule(
            "equal_division",
            &[
                ("target", "symbol"),
                ("values", &format!("{symbol_a},{symbol_b}")),
                ("each", &each),
            ],
        ),
    ];
    for (target, value) in [
        ("color", color_a),
        ("color", color_b),
        ("symbol", symbol_a),
        ("symbol", symbol_b),
    ] {
        rules.push(rule(
            "count",
            &[
                ("target", target),
                ("value", value),
                ("n", &each),
                ("op", "=="),
            ],
        ));
    }
    for side in [
        format!("color:{color_a}"),
        format!("color:{color_b}"),
        format!("symbol:{symbol_a}"),
        format!("symbol:{symbol_b}"),
    ] {
        rules.push(rule(
            "adjacency_ban",
            &[
                ("first", &side),
                ("second", &side),
                ("direction", "any"),
                ("radius", "1"),
            ],
        ));
    }
    rules
}

fn prop_cascade_connected(filled: &CellSet, extra_offsets: &[Cell]) -> bool {
    if filled.is_empty() {
        return false;
    }
    let mut offsets: Vec<Cell> = vec![(1, 0), (-1, 0), (0, 1), (0, -1)];
    offsets.extend(extra_offsets.iter().cloned());
    let start = *filled.iter().next().unwrap();
    let mut seen: CellSet = cell_set([start]);
    let mut stack = vec![start];
    while let Some((x, y)) = stack.pop() {
        for &(dx, dy) in &offsets {
            let nb = (x + dx, y + dy);
            if filled.contains(&nb) && !seen.contains(&nb) {
                seen.add(nb);
                stack.push(nb);
            }
        }
    }
    seen.len() == filled.len()
}

fn prop_exclusion_cover_rules(filled: &CellSet, width: i64, height: i64) -> (Vec<Rule>, usize) {
    // Column-indexed Vec, like the engine-text cover: the
    // BTreeMap keyed by column paid a tree lookup per column
    // step for an index that is already dense in 0..width.
    let mut comp: Vec<Vec<(i64, i64)>> = Vec::new();
    for x in 0..width {
        let mut intervals: Vec<(i64, i64)> = Vec::new();
        for y in 0..height {
            if filled.contains(&(x, y)) {
                continue;
            }
            if let Some(last) = intervals.last_mut() {
                if y == last.1 + 1 {
                    last.1 = y;
                    continue;
                }
            }
            intervals.push((y, y));
        }
        comp.push(intervals);
    }
    let mut rules: Vec<Rule> = Vec::new();
    let mut x = 0;
    while x < width {
        let mut x1 = x;
        while x1 + 1 < width && comp[(x1 + 1) as usize] == comp[x as usize] {
            x1 += 1;
        }
        for &(y0, y1) in &comp[x as usize] {
            rules.push(exclusion_rule(x, y0, x1, y1));
        }
        x = x1 + 1;
    }
    let n = rules.len();
    (rules, n)
}

fn prop_symmetry_multi_candidate(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
    tiling_period: Option<i64>,
) -> Candidate {
    // Both-even grids generated nothing before the folded-
    // parity fix below; internal retries only there keep
    // every previously issued task byte-identical.
    let tries = if width % 2 == 0 && height % 2 == 0 {
        16
    } else {
        1
    };
    for _ in 0..tries {
        if let Some(candidate) =
            prop_symmetry_multi_candidate_once(rng, width, height, colors, symbols, tiling_period)
        {
            return Some(candidate);
        }
    }
    None
}

fn prop_symmetry_multi_candidate_once(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
    tiling_period: Option<i64>,
) -> Candidate {
    let tokens = prop_multi_tokens(rng, colors, symbols)?;
    let mut axes: Vec<&str> = Vec::new();
    if width % 2 == 1 {
        axes.push("vertical");
    }
    if height % 2 == 1 {
        axes.push("horizontal");
    }
    if axes.is_empty() {
        // Both dimensions even: the axis falls between the
        // two centre lines. Plain checkerboard content flips
        // across such a mirror and can never satisfy the
        // symmetry rule; folded parity (see
        // prop_folded_parity) with the centre seam left empty
        // can. Mixed-parity grids keep choosing only the odd
        // axis, exactly as before.
        axes = vec!["vertical", "horizontal"];
    }
    let axis = rng.choice(&axes).to_string();
    let even_axis =
        (axis == "vertical" && width % 2 == 0) || (axis == "horizontal" && height % 2 == 0);
    let connected_ok = |filled: &CellSet| -> bool {
        if even_axis {
            prop_connected_sides(filled, width, height, &axis)
        } else {
            prop_connected(filled)
        }
    };
    let mirror = |cell: Cell| -> Cell {
        if axis == "vertical" {
            (width - 1 - cell.0, cell.1)
        } else {
            (cell.0, height - 1 - cell.1)
        }
    };
    let n_rect = rng.randint(2, 4);
    let mut rects: Vec<(i64, i64, i64, i64)> = Vec::new();
    let mut excluded: CellSet = CellSet::new();
    for _ in 0..60 {
        if rects.len() as i64 >= n_rect {
            break;
        }
        let (x0, y0, x1, y1);
        if axis == "vertical" {
            let half = (width - 1) / 2;
            if half < 1 {
                break;
            }
            x0 = rng.randrange(half);
            x1 = (half - 1).min(x0 + rng.randint(0, 2));
            y0 = rng.randrange(height);
            y1 = (height - 1).min(y0 + rng.randint(0, 2));
        } else {
            let half = (height - 1) / 2;
            if half < 1 {
                break;
            }
            y0 = rng.randrange(half);
            y1 = (half - 1).min(y0 + rng.randint(0, 2));
            x0 = rng.randrange(width);
            x1 = (width - 1).min(x0 + rng.randint(0, 2));
        }
        let mut cells: CellSet = cell_set((y0..=y1).flat_map(|y| (x0..=x1).map(move |x| (x, y))));
        let mirrored: CellSet = cells.iter().map(|&c| mirror(c)).collect();
        cells.merge(&mirrored);
        if excluded.union(&cells).len() as i64 > (width * height) / 4 {
            continue;
        }
        if !cells.intersection(&excluded).is_empty() {
            continue;
        }
        rects.push((x0, y0, x1, y1));
        excluded.merge(&cells);
    }
    if rects.is_empty() {
        return None;
    }
    let mut filled: CellSet = cell_set(
        (0..height)
            .flat_map(|y| (0..width).map(move |x| (x, y)))
            .filter(|c| !excluded.contains(c)),
    );
    if even_axis {
        // Leave the two centre lines empty: folded parity
        // does not flip across the seam, so filled seam
        // neighbours would break the adjacency bans. The
        // seam is excluded by an explicit rule below.
        filled = cell_set(filled.iter().cloned().filter(|c| {
            if axis == "vertical" {
                c.0 != width / 2 - 1 && c.0 != width / 2
            } else {
                c.1 != height / 2 - 1 && c.1 != height / 2
            }
        }));
    }
    let mut balance_rects: Vec<(i64, i64, i64, i64)> = Vec::new();
    for _guard in 0..(width * height) {
        // Folded diff equals parity_diff on odd axes.
        let diff = prop_folded_diff(&filled, width, height, &axis);
        if diff == 0 {
            break;
        }
        let parity = if diff > 0 { 0 } else { 1 };
        let mut removed = false;
        if diff.abs() >= 2 {
            let mut cands: Vec<Cell> = filled
                .iter()
                .filter(|&&c| {
                    prop_folded_parity(c, width, height, &axis) == parity
                        && mirror(c) != c
                        && filled.contains(&mirror(c))
                        && c < mirror(c)
                })
                .cloned()
                .collect();
            rng.shuffle(&mut cands);
            for &c in cands.iter().take(40) {
                let excl: CellSet = cell_set([c, mirror(c)]);
                let new_filled = filled.difference(&excl);
                if connected_ok(&new_filled) {
                    filled = new_filled;
                    balance_rects.push((c.0, c.1, c.0, c.1));
                    removed = true;
                    break;
                }
            }
        } else {
            let mut cands: Vec<Cell> = filled
                .iter()
                .filter(|&&c| {
                    prop_folded_parity(c, width, height, &axis) == parity && mirror(c) == c
                })
                .cloned()
                .collect();
            rng.shuffle(&mut cands);
            for &c in cands.iter().take(40) {
                let excl: CellSet = cell_set([c]);
                let new_filled = filled.difference(&excl);
                if connected_ok(&new_filled) {
                    filled = new_filled;
                    balance_rects.push((c.0, c.1, c.0, c.1));
                    removed = true;
                    break;
                }
            }
        }
        if !removed {
            return None;
        }
    }
    let total = filled.len();
    if prop_folded_diff(&filled, width, height, &axis) != 0
        || total < MIN_FILLED_CELLS
        || !connected_ok(&filled)
    {
        return None;
    }
    let ideal = prop_folded_ideal(width, height, &filled, &tokens, &axis);
    let mut side: Vec<Cell> = if axis == "vertical" {
        filled
            .iter()
            .filter(|&&c| 2 * c.0 < width - 1)
            .cloned()
            .collect()
    } else {
        filled
            .iter()
            .filter(|&&c| 2 * c.1 < height - 1)
            .cloned()
            .collect()
    };
    side.sort();
    if side.len() < 3 {
        side = sorted_cells(&filled);
    }
    let seed_cells = rng.sample(&side, 3.min(side.len()));
    let mut rules = vec![rule("symmetry", &[("axis", &axis)])];
    if let Some(period) = tiling_period {
        // Folded parity is invariant under a period-2 shift
        // on filled cells, but not under the odd-axis period
        // 4 across an even seam; the printed tiling rule
        // states the period the ideal actually satisfies.
        let period = if even_axis { 2 } else { period };
        rules.push(rule(
            "tiling",
            &[
                ("period_x", &period.to_string()),
                ("period_y", &period.to_string()),
            ],
        ));
    }
    rules.extend(prop_multi_content_rules(&tokens, total));
    rules.extend(prop_position_rules(&ideal, &seed_cells));
    for &(x0, y0, x1, y1) in rects.iter().chain(balance_rects.iter()) {
        rules.push(exclusion_rule(x0, y0, x1, y1));
    }
    if even_axis {
        if axis == "vertical" {
            rules.push(exclusion_rule(width / 2 - 1, 0, width / 2, height - 1));
        } else {
            rules.push(exclusion_rule(0, height / 2 - 1, width - 1, height / 2));
        }
    }
    let mut meta = Meta::new();
    meta.insert("balance_exclusions".into(), balance_rects.len() as i64);
    meta.insert(
        "exclusion_rects".into(),
        (rects.len() + balance_rects.len() + usize::from(even_axis)) as i64,
    );
    if even_axis {
        meta.insert("folded_even_axis".into(), 1);
    }
    Some((ideal, rules, meta))
}

fn prop_tiling_multi_candidate(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
) -> Candidate {
    let tokens = prop_multi_tokens(rng, colors, symbols)?;
    let vertical = rng.random() < 0.5;
    let span = if vertical { width } else { height };
    let periods: Vec<i64> = [4, 6].into_iter().filter(|p| *p < span).collect();
    if periods.is_empty() {
        return None;
    }
    let period = *rng.choice(&periods);
    let width_choices: Vec<i64> = [2, 4].into_iter().filter(|w| *w < period).collect();
    let filled_width = *rng.choice(&width_choices);
    let (mut filled, shift_offsets): (CellSet, Vec<Cell>) = if vertical {
        (
            cell_set(
                (0..height)
                    .flat_map(|y| (0..width).map(move |x| (x, y)))
                    .filter(|&(x, _)| x % period < filled_width),
            ),
            vec![
                (period, 0),
                (-period, 0),
                (period, 1),
                (-period, -1),
                (period, -1),
                (-period, 1),
            ],
        )
    } else {
        (
            cell_set(
                (0..height)
                    .flat_map(|y| (0..width).map(move |x| (x, y)))
                    .filter(|&(_, y)| y % period < filled_width),
            ),
            vec![
                (0, period),
                (0, -period),
                (1, period),
                (-1, -period),
                (-1, period),
                (1, -period),
            ],
        )
    };
    let mut holes: CellSet = CellSet::new();
    for _guard in 0..(width * height) {
        let diff = parity_diff(&filled);
        if diff == 0 {
            break;
        }
        let parity = if diff > 0 { 0 } else { 1 };
        let mut cands: Vec<Cell> = filled
            .iter()
            .filter(|&&(x, y)| {
                (x + y) % 2 == parity
                    && [(1, 0), (-1, 0), (0, 1), (0, -1)]
                        .iter()
                        .all(|&(dx, dy)| !holes.contains(&(x + dx, y + dy)))
            })
            .cloned()
            .collect();
        rng.shuffle(&mut cands);
        let mut removed = false;
        for &c in cands.iter().take(40) {
            let excl: CellSet = cell_set([c]);
            let new_filled = filled.difference(&excl);
            if prop_cascade_connected(&new_filled, &shift_offsets) {
                filled = new_filled;
                holes.add(c);
                removed = true;
                break;
            }
        }
        if !removed {
            return None;
        }
    }
    let total = filled.len();
    if parity_diff(&filled) != 0
        || total < MIN_FILLED_CELLS
        || total as i64 >= width * height
        || !prop_cascade_connected(&filled, &shift_offsets)
    {
        return None;
    }
    let ideal = prop_checkerboard_ideal(width, height, &filled, &tokens);
    let mut seed_cells: Vec<Cell> = if vertical {
        vec![(0, 0), (0, height / 2), (0, height - 1)]
    } else {
        vec![(0, 0), (width / 2, 0), (width - 1, 0)]
    };
    seed_cells.retain(|c| filled.contains(c));
    if seed_cells.len() < 3 {
        seed_cells = rng.sample(&sorted_cells(&filled), 3);
    }
    let mut rules: Vec<Rule> = Vec::new();
    if vertical {
        rules.push(rule(
            "tiling",
            &[("period_x", &period.to_string()), ("period_y", "2")],
        ));
    } else {
        rules.push(rule(
            "tiling",
            &[("period_x", "2"), ("period_y", &period.to_string())],
        ));
    }
    rules.extend(prop_multi_content_rules(&tokens, total));
    rules.extend(prop_position_rules(&ideal, &seed_cells));
    if vertical {
        let mut x = filled_width;
        while x < width {
            let x1 = (width - 1).min(x + (period - filled_width) - 1);
            rules.push(exclusion_rule(x, 0, x1, height - 1));
            x += period;
        }
    } else {
        let mut y = filled_width;
        while y < height {
            let y1 = (height - 1).min(y + (period - filled_width) - 1);
            rules.push(exclusion_rule(0, y, width - 1, y1));
            y += period;
        }
    }
    for (x, y) in sorted_cells(&holes) {
        rules.push(exclusion_rule(x, y, x, y));
    }
    let mut meta = Meta::new();
    meta.insert("balance_exclusions".into(), holes.len() as i64);
    meta.insert("period".into(), period);
    meta.insert("filled_width".into(), filled_width);
    Some((ideal, rules, meta))
}

fn prop_pyramid_multi_candidate(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
) -> Candidate {
    let tokens = prop_multi_tokens(rng, colors, symbols)?;
    let max_rows = (height - 1).min((width + 1) / 2);
    let row_choices: Vec<i64> = (4..=max_rows).filter(|r| r % 2 == 0).collect();
    if row_choices.is_empty() {
        return None;
    }
    let rows = *rng.choice(&row_choices);
    if width - rows < rows - 1 {
        return None;
    }
    let apex_x = rng.randrange_range(rows - 1, width - rows + 1, 1);
    let apex_y = rng.randrange(height - rows);
    // Checked twin: rows fit the gated grid, so this cannot
    // error today (rows^2 <= width*height <= engine bound);
    // if it ever did, discarding the candidate is fail-safe.
    let cells: Vec<Cell> = try_pyramid_cells(apex_x, apex_y, rows)
        .ok()?
        .into_iter()
        .filter(|&(x, y)| 0 <= x && x < width && 0 <= y && y < height)
        .collect();
    if cells.len() as i64 != rows * rows {
        return None;
    }
    let apex_parity = (apex_x + apex_y) % 2;
    let teeth_y = apex_y + rows;
    let teeth: Vec<Cell> = (apex_x - rows + 1..apex_x + rows)
        .filter(|&x| (x + teeth_y) % 2 != apex_parity)
        .map(|x| (x, teeth_y))
        .collect();
    let filled: CellSet = cell_set(cells.iter().cloned()).union(&cell_set(teeth.iter().cloned()));
    let total = filled.len();
    if teeth.len() as i64 != rows
        || parity_diff(&filled) != 0
        || total < MIN_FILLED_CELLS
        || !prop_connected(&filled)
    {
        return None;
    }
    let ideal = prop_checkerboard_ideal(width, height, &filled, &tokens);
    let mut rules = vec![rule(
        "construction",
        &[
            ("shape", "pyramid"),
            ("apex_x", &apex_x.to_string()),
            ("apex_y", &apex_y.to_string()),
            ("rows", &rows.to_string()),
        ],
    )];
    rules.extend(prop_multi_content_rules(&tokens, total));
    let seed_cells: Vec<Cell> = vec![
        (apex_x, apex_y),
        (apex_x - rows + 1, apex_y + rows - 1),
        (apex_x + rows - 1, apex_y + rows - 1),
    ]
    .into_iter()
    .filter(|c| filled.contains(c))
    .collect();
    rules.extend(prop_position_rules(&ideal, &seed_cells));
    let (cover, n_rects) = prop_exclusion_cover_rules(&filled, width, height);
    rules.extend(cover);
    let mut meta = Meta::new();
    meta.insert("rows".into(), rows);
    meta.insert("teeth".into(), teeth.len() as i64);
    meta.insert("exclusion_rects".into(), n_rects as i64);
    Some((ideal, rules, meta))
}

fn prop_symmetry_irregular_candidate(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
    deviations: i64,
) -> Candidate {
    // Even widths and heights 4-5 generated nothing before
    // the fixes below; internal retries only in those
    // previously-empty regimes keep every previously issued
    // task byte-identical.
    let tries = if width % 2 == 0 || (4..=5).contains(&height) {
        16
    } else {
        1
    };
    for _ in 0..tries {
        if let Some(candidate) =
            prop_symmetry_irregular_candidate_once(rng, width, height, colors, symbols, deviations)
        {
            return Some(candidate);
        }
    }
    None
}

fn prop_symmetry_irregular_candidate_once(
    rng: &mut PyRandom,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
    deviations: i64,
) -> Candidate {
    let tokens = prop_multi_tokens(rng, colors, symbols)?;
    if width < 5 || height < 4 {
        return None;
    }
    let center = width / 2;
    // Independent skyline columns: odd width includes the
    // centre column; even width leaves the two centre
    // columns empty (folded-parity seam, see
    // prop_folded_parity), so the left side stops one column
    // earlier. Odd-width RNG call order is unchanged.
    let independent = if width % 2 == 1 {
        center + 1
    } else {
        width / 2 - 1
    };
    let connected_ok = |filled: &CellSet| -> bool {
        if width % 2 == 0 {
            prop_connected_sides(filled, width, height, "vertical")
        } else {
            prop_connected(filled)
        }
    };
    let lo = 2.max(height / 4);
    let mut hi = (lo + 1).max((3 * height) / 4);
    if hi - lo < 2 {
        // 3 distinct heights were impossible from a 2-value
        // range at height 4-5 (symmetry_irregular@5
        // generated 0); widen only there.
        hi = lo + 2;
    }
    let step = 2.max(height / 5);
    let mut heights = vec![0i64; width as usize];
    let mut cur = rng.randint(lo, hi);
    for x in 0..independent {
        heights[x as usize] = cur;
        heights[(width - 1 - x) as usize] = cur;
        cur = lo.max(hi.min(cur + rng.randint(-step, step)));
    }
    {
        let distinct: PySet<i64> = heights[..independent as usize].iter().cloned().collect();
        if distinct.len() < 3.min(independent as usize) {
            return None;
        }
    }
    let filled_of = |hs: &[i64]| -> CellSet {
        cell_set((0..width).flat_map(|x| {
            let top = height - hs[x as usize];
            (top..height).map(move |y| (x, y))
        }))
    };
    let mut filled = filled_of(&heights);
    for _guard in 0..(4 * width + 40) {
        // Folded diff equals parity_diff at odd width.
        let diff = prop_folded_diff(&filled, width, height, "vertical");
        if diff == 0 {
            break;
        }
        let mut xs: Vec<i64> = (0..independent).collect();
        rng.shuffle(&mut xs);
        let mut done = false;
        for &x in &xs {
            let mv = if x == center { 1 } else { 2 };
            if diff.abs() < mv {
                continue;
            }
            let top = height - heights[x as usize];
            let s_top = if (x + top) % 2 == 0 { 1 } else { -1 };
            if heights[x as usize] > 2 && ((diff > 0 && s_top > 0) || (diff < 0 && s_top < 0)) {
                heights[x as usize] -= 1;
                heights[(width - 1 - x) as usize] -= 1;
                done = true;
                break;
            }
        }
        if !done {
            for &x in &xs {
                let mv = if x == center { 1 } else { 2 };
                if diff.abs() < mv {
                    continue;
                }
                let top = height - heights[x as usize];
                if top >= 1 {
                    let s_new = if (x + top - 1) % 2 == 0 { 1 } else { -1 };
                    if (diff > 0 && s_new < 0) || (diff < 0 && s_new > 0) {
                        heights[x as usize] += 1;
                        heights[(width - 1 - x) as usize] += 1;
                        done = true;
                        break;
                    }
                }
            }
        }
        if !done {
            return None;
        }
        filled = filled_of(&heights);
    }
    if prop_folded_diff(&filled, width, height, "vertical") != 0 || filled.len() < MIN_FILLED_CELLS
    {
        return None;
    }

    let mut holes: CellSet = CellSet::new();
    let mut prots: CellSet = CellSet::new();
    let mirror = |cell: Cell| -> Cell { (width - 1 - cell.0, cell.1) };

    fn find_hole_pair(
        rng: &mut PyRandom,
        filled: &CellSet,
        holes: &CellSet,
        center: i64,
        width: i64,
        parity: i64,
        exclude: &CellSet,
    ) -> Option<(Cell, Cell)> {
        let base = filled.difference(holes);
        let mut cands: Vec<(Cell, Cell)> = Vec::new();
        for &c in base.iter() {
            if c.0 >= center || (c.0 + c.1) % 2 != parity {
                continue;
            }
            let m = (width - 1 - c.0, c.1);
            if exclude.contains(&c) || exclude.contains(&m) || !filled.contains(&m) {
                continue;
            }
            let ok = [c, m].iter().all(|&(cx, cy)| {
                [(cx + 1, cy), (cx - 1, cy), (cx, cy + 1), (cx, cy - 1)]
                    .iter()
                    .filter(|nb| filled.contains(nb))
                    .count()
                    >= 3
            });
            if ok {
                cands.push((c, m));
            }
        }
        if cands.is_empty() {
            None
        } else {
            Some(*rng.choice(&cands))
        }
    }
    fn find_prot_pair(
        rng: &mut PyRandom,
        filled: &CellSet,
        center: i64,
        width: i64,
        parity: i64,
        exclude: &CellSet,
    ) -> Option<(Cell, Cell)> {
        let mut tops: BTreeMap<i64, i64> = BTreeMap::new();
        for &(x, y) in filled.iter() {
            let entry = tops.entry(x).or_insert(y);
            if y < *entry {
                *entry = y;
            }
        }
        let mut cands: Vec<(Cell, Cell)> = Vec::new();
        for x in 0..center {
            if let Some(&top) = tops.get(&x) {
                let c = (x, top - 1);
                let m = (width - 1 - c.0, c.1);
                if c.1 >= 0
                    && !filled.contains(&c)
                    && !filled.contains(&m)
                    && !exclude.contains(&c)
                    && !exclude.contains(&m)
                    && (c.0 + c.1) % 2 == parity
                {
                    cands.push((c, m));
                }
            }
        }
        if cands.is_empty() {
            None
        } else {
            Some(*rng.choice(&cands))
        }
    }
    let _ = mirror;

    // Saturating, not `(deviations + 3) / 4` (overflow at
    // `deviations` near `i64::MAX`).
    let n_groups = if deviations > 0 {
        deviations.saturating_add(3) / 4
    } else {
        0
    };
    for _group in 0..n_groups {
        let mut applied = false;
        for _try in 0..200 {
            let kind = rng
                .choice(&["hole+prot", "hole+hole", "prot+prot"])
                .to_string();
            let p = rng.randint(0, 1);
            let empty = CellSet::new();
            let pairs: Vec<(&str, Option<(Cell, Cell)>)> = if kind == "hole+prot" {
                vec![
                    (
                        "hole",
                        find_hole_pair(rng, &filled, &holes, center, width, p, &empty),
                    ),
                    (
                        "prot",
                        find_prot_pair(rng, &filled, center, width, p, &empty),
                    ),
                ]
            } else if kind == "hole+hole" {
                let first = find_hole_pair(rng, &filled, &holes, center, width, p, &empty);
                let excl: CellSet = match first {
                    Some((a, b)) => cell_set([a, b]),
                    None => CellSet::new(),
                };
                vec![
                    ("hole", first),
                    (
                        "hole",
                        find_hole_pair(rng, &filled, &holes, center, width, 1 - p, &excl),
                    ),
                ]
            } else {
                let first = find_prot_pair(rng, &filled, center, width, p, &empty);
                let excl: CellSet = match first {
                    Some((a, b)) => cell_set([a, b]),
                    None => CellSet::new(),
                };
                vec![
                    ("prot", first),
                    (
                        "prot",
                        find_prot_pair(rng, &filled, center, width, 1 - p, &excl),
                    ),
                ]
            };
            if pairs.iter().any(|(_, pair)| pair.is_none()) {
                continue;
            }
            let mut new_filled = filled.copy();
            for (typ, pair) in &pairs {
                let (a, b) = pair.unwrap();
                for c in [a, b] {
                    if *typ == "hole" {
                        new_filled.discard(&c);
                    } else {
                        new_filled.add(c);
                    }
                }
            }
            if new_filled.len() < MIN_FILLED_CELLS || !connected_ok(&new_filled) {
                continue;
            }
            for (typ, pair) in &pairs {
                let (a, b) = pair.unwrap();
                let pair_set: CellSet = cell_set([a, b]);
                if *typ == "hole" {
                    holes.merge(&pair_set);
                } else {
                    prots.merge(&pair_set);
                }
            }
            filled = new_filled;
            applied = true;
            break;
        }
        if !applied {
            return None;
        }
    }
    if prop_folded_diff(&filled, width, height, "vertical") != 0 || !connected_ok(&filled) {
        return None;
    }
    let total = filled.len();
    let ideal = prop_folded_ideal(width, height, &filled, &tokens, "vertical");
    let mut rules = vec![rule("symmetry", &[("axis", "vertical")])];
    rules.extend(prop_multi_content_rules(&tokens, total));
    let (cover, n_rects) = prop_exclusion_cover_rules(&filled, width, height);
    rules.extend(cover);
    let seed_cells = rng.sample(&sorted_cells(&filled), 3);
    rules.extend(prop_position_rules(&ideal, &seed_cells));
    let distinct_heights: PySet<i64> = heights[..independent as usize].iter().cloned().collect();
    let mut meta = Meta::new();
    meta.insert(
        "deviations_applied".into(),
        (holes.len() + prots.len()) as i64,
    );
    meta.insert("holes".into(), holes.len() as i64);
    meta.insert("protrusions".into(), prots.len() as i64);
    meta.insert("exclusion_rects".into(), n_rects as i64);
    meta.insert("distinct_heights".into(), distinct_heights.len() as i64);
    if width % 2 == 0 {
        meta.insert("folded_even_axis".into(), 1);
    }
    Some((ideal, rules, meta))
}

// ---------------------------------------------------------------------------
// generate_propagation_task
// ---------------------------------------------------------------------------

/// The percentage `p` in `1..=100` that is EXACT for `n` of
/// `total` (`p * total` divisible by 100, so the ideal does not
/// depend on the checker's half-up rounding), if one exists.
fn exact_percent(n: usize, total: usize) -> Option<i64> {
    if total == 0 || n == 0 || n > total {
        return None;
    }
    (1..=100)
        .find(|&p| (p * total as i64) % 100 == 0 && percent_to_count(p, total as i64) == n as i64)
}

/// Derive `percentage` / `mixed` / `adjacency_require` rules
/// from a finished ideal -- the three rule kinds the propagation
/// candidates never emit on their own (they emit only symmetry,
/// tiling, construction, equal_division, count, adjacency_ban,
/// position, exclusion). Deterministic, consumes no RNG, so the
/// ideal for a seed is unchanged; only the rule set grows.
///
/// Honesty constraints, by construction:
/// * every derived rule is checked satisfied by the ideal and
///   has a witness cell (non-vacuous: no percentage of an unused
///   value, no mixed over an empty remainder, no adjacency
///   requirement whose first side never occurs);
/// * percentages are exact on the ideal (see [`exact_percent`]):
///   50 for the balanced two-value contents, 100 for
///   single-value contents, 100 for the mixed remainder;
/// * `mixed` needs two used values of one target, so it is
///   impossible -- not faked -- for single content;
/// * `adjacency_require` is emitted only when some first-side
///   value's every occurrence really has a second-side neighbour
///   (an isolated filled cell makes it underivable);
/// * a kind already present in `existing` is never duplicated,
///   and an adjacency requirement opposite an existing ban on
///   the same pair is never emitted.
///
/// Proof status, stated plainly: `percentage` and `mixed` have
/// no propagator (`Compiled::Nop` in engine-uniqueness) and
/// `adjacency_require`, though propagated, is not needed by the
/// existing proof. Uniqueness of the enlarged rule set still
/// follows soundly -- any drawing satisfying it satisfies the
/// propagated subset, whose forced assignment is the ideal, and
/// `prove_unique` re-checks every rule (these included) on that
/// assignment -- but these kinds are prompt/scoring coverage,
/// not proof load. They replace redundant `count` rules (see
/// [`substitute_extra_rule_kinds`]) rather than piling on top of
/// them, and the position-fraction gate is applied to the
/// pre-substitution rule set so they cannot dilute it.
fn derive_extra_rule_kinds(ideal: &Drawing, existing: &[Rule]) -> Vec<Rule> {
    let total = ideal.n_filled();
    let mut out: Vec<Rule> = Vec::new();
    let has_kind = |kind: &str| existing.iter().any(|r| r.kind == kind);
    let targets: [(&str, Vec<String>); 2] = [
        ("color", ideal.colors_used()),
        ("symbol", ideal.symbols_used()),
    ];
    let count_of = |target: &str, value: &str| -> usize {
        if target == "color" {
            ideal.count_by_color(value)
        } else {
            ideal.count_by_symbol(value)
        }
    };

    if !has_kind("percentage") {
        'percentage: for (target, values) in &targets {
            for value in values {
                if let Some(p) = exact_percent(count_of(target, value), total) {
                    out.push(rule(
                        "percentage",
                        &[
                            ("target", target),
                            ("value", value),
                            ("p", &p.to_string()),
                            ("op", "=="),
                        ],
                    ));
                    break 'percentage;
                }
            }
        }
    }

    if !has_kind("mixed") {
        'mixed: for (target, values) in &targets {
            for value1 in values {
                let n1 = count_of(target, value1);
                let rest = total - n1;
                if n1 == 0 || rest == 0 {
                    continue;
                }
                for value2 in values {
                    if value2 == value1 {
                        continue;
                    }
                    if let Some(p2) = exact_percent(count_of(target, value2), rest) {
                        out.push(rule(
                            "mixed",
                            &[
                                ("target", target),
                                ("value1", value1),
                                ("n1", &n1.to_string()),
                                ("value2", value2),
                                ("p2", &p2.to_string()),
                            ],
                        ));
                        break 'mixed;
                    }
                }
            }
        }
    }

    if !has_kind("adjacency_require") {
        // Candidate (first, second) sides, most informative
        // first: cross-value within a target (checkerboard
        // contents), then same-side (single contents).
        let mut candidates: Vec<(String, String)> = Vec::new();
        for (target, values) in &targets {
            for first in values {
                for second in values {
                    if first != second {
                        candidates
                            .push((format!("{target}:{first}"), format!("{target}:{second}")));
                    }
                }
            }
        }
        for (target, values) in &targets {
            for value in values {
                candidates.push((format!("{target}:{value}"), format!("{target}:{value}")));
            }
        }
        candidates.dedup();
        for (first, second) in candidates {
            let opposed = existing.iter().any(|r| {
                r.kind == "adjacency_ban"
                    && r.get("first") == first
                    && r.get("second") == second
                    && r.get("direction") == "any"
                    && r.get("radius") == "1"
            });
            if opposed {
                continue;
            }
            let candidate = rule(
                "adjacency_require",
                &[
                    ("first", &first),
                    ("second", &second),
                    ("direction", "any"),
                    ("radius", "1"),
                ],
            );
            if try_check_rule(&candidate, ideal)
                .map(|r| r.satisfied)
                .unwrap_or(false)
            {
                out.push(candidate);
                break;
            }
        }
    }
    out
}

/// Substitute derived extra-kind rules for redundant `count`
/// rules: the first `count` rule is kept (so the kind stays
/// covered), up to one further `count` rule per extra rule is
/// dropped. The dropped counts are implied by the retained
/// `equal_division` rules; if that ever stops being true for a
/// candidate, `prove_unique` simply fails and the attempt is
/// discarded -- issuance is never weakened to fit the extras.
fn substitute_extra_rule_kinds(rules: Vec<Rule>, extras: Vec<Rule>) -> Vec<Rule> {
    if extras.is_empty() {
        return rules;
    }
    let count_indices: Vec<usize> = rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.kind == "count")
        .map(|(i, _)| i)
        .collect();
    let drop_budget = extras.len().min(count_indices.len().saturating_sub(1));
    let drop: Vec<usize> = count_indices[1..]
        .iter()
        .rev()
        .take(drop_budget)
        .copied()
        .collect();
    let mut out: Vec<Rule> = rules
        .into_iter()
        .enumerate()
        .filter(|(i, _)| !drop.contains(i))
        .map(|(_, r)| r)
        .collect();
    out.extend(extras);
    out
}

#[derive(Clone, Debug)]
/// Propagation options record (see the module documentation).
pub struct PropagationOptions {
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: Option<u64>,
    /// Grid width in cells.
    pub width: Option<usize>,
    /// Grid height in cells.
    pub height: Option<usize>,
    /// Task family tag.
    pub family: Option<String>,
    /// Colours. `None` or an empty list means the default
    /// palette (Python truthiness, as in [`GenerateOptions`]);
    /// every given token must be a usable palette token (see
    /// `check_palette`), and duplicates are refused.
    pub colors: Option<Vec<String>>,
    /// Symbols; same empty-means-default rule as `colors`.
    pub symbols: Option<Vec<String>>,
    /// Maximum generation attempts. `0` issues nothing and
    /// returns `Ok(None)` -- no attempt, no task, never a
    /// vacuous success.
    pub max_attempts: usize,
    /// Number of deviations.
    pub deviations: Option<i64>,
    /// Content.
    pub content: Option<String>,
    /// Emit the rule kinds propagation candidates never emit
    /// (`percentage`, `mixed`, `adjacency_require`) when they
    /// are non-vacuously derivable from the ideal, substituted
    /// for redundant `count` rules. Default `false`: the
    /// default path (and its task ids/prompts for a seed) is
    /// unchanged, preserving the fixed ruler; flagged tasks
    /// carry an `-extra-kinds` id suffix so the two variants
    /// never collide. See `derive_extra_rule_kinds` for the
    /// exact semantics and proof-status disclosure.
    pub extra_rule_kinds: bool,
}

impl Default for PropagationOptions {
    fn default() -> Self {
        PropagationOptions {
            seed: None,
            width: None,
            height: None,
            family: None,
            colors: None,
            symbols: None,
            max_attempts: PROPAGATION_MAX_ATTEMPTS,
            deviations: None,
            content: None,
            extra_rule_kinds: false,
        }
    }
}

/// Process-wide count of propagation saturation events: calls
/// to [`generate_propagation_task`] that exhausted `max_attempts`
/// without a proven candidate and returned `Ok(None)`.
/// Scope, per call: exactly one increment per saturated call
/// (including `max_attempts == 0`), never per failed attempt,
/// never on `Err` (invalid options) and never on success. The
/// counter is process-global and monotonic (wrapping only at
/// `u64` overflow); it is a diagnostic saturation signal, not a
/// per-task or per-family rate -- callers needing a rate must
/// snapshot it around their own call window and divide by
/// their own call count.
static PROPAGATION_SATURATION_COUNT: AtomicU64 = AtomicU64::new(0);

/// Current value of the propagation saturation counter; see
/// the counter's documentation for the exact per-call scope.
pub fn propagation_saturation_count() -> u64 {
    PROPAGATION_SATURATION_COUNT.load(Ordering::Relaxed)
}

/// Generate one propagation-unique task at ANY size. Returns
/// `Ok(None)` when no attempt proves within `max_attempts` -- a
/// non-unique task is never issued from this path; that
/// exhaustion path increments [`propagation_saturation_count`]
/// by exactly one per call. Err mirrors
/// Python `ValueError` for invalid family/content/deviations/size.
pub fn generate_propagation_task(opts: &PropagationOptions) -> Result<Option<Task>, String> {
    let (mut rng, effective_seed) = rng_for(opts.seed);
    let family = opts.family.as_deref();
    if let Some(fam) = family {
        if !PROPAGATION_FAMILIES.contains(&fam) {
            return Err(format!(
                "unknown propagation family {}",
                engine_core::py_repr_str(fam)
            ));
        }
    }
    let content = opts.content.as_deref();
    if let Some(c) = content {
        if c != "single" && c != "multi" {
            return Err(format!("unknown content {}", engine_core::py_repr_str(c)));
        }
    }
    if let Some(fam) = family.filter(|f| PROP_COMBINED_FAMILIES.contains(f)) {
        if content == Some("single") {
            return Err(format!(
                "family={} is always multi content; content='single' cannot be honoured",
                engine_core::py_repr_str(fam)
            ));
        }
    }
    if family == Some("irregular") && content == Some("multi") {
        return Err(
            "family='irregular' is two-colour/one-symbol by design; content='multi' is not defined for it"
                .into(),
        );
    }
    let eff_content = if family
        .map(|f| PROP_COMBINED_FAMILIES.contains(&f))
        .unwrap_or(false)
        || content == Some("multi")
    {
        "multi"
    } else {
        "single"
    };
    if opts.deviations.is_some()
        && !matches!(family, Some("irregular") | Some("symmetry_irregular"))
    {
        return Err(format!(
            "deviations is only meaningful for family='irregular'/'symmetry_irregular', got family={}",
            match family {
                Some(f) => engine_core::py_repr_str(f),
                None => "None".to_string(),
            }
        ));
    }
    if let Some(d) = opts.deviations {
        if d < 0 {
            return Err(format!("deviations must be >= 0, got {d}"));
        }
    }
    check_palette("colours", &opts.colors)?;
    check_palette("symbols", &opts.symbols)?;
    // Validate in `usize` before casting: `width as i64` wrapped
    // a huge width to a negative number, so the error message
    // reported a size the caller never asked for.
    let w_usize = opts.width.unwrap_or(13);
    let h_usize = opts.height.unwrap_or(13);
    if w_usize == 0 || h_usize == 0 {
        return Err(format!(
            "grid size must be positive, got {w_usize}x{h_usize}"
        ));
    }
    if w_usize > 16_777_216 || h_usize > 16_777_216 {
        return Err(format!("grid size too large, got {w_usize}x{h_usize}"));
    }
    let w = w_usize as i64;
    let h = h_usize as i64;
    let cells = w * h;
    if cells > 16_777_216 {
        return Err(format!("grid size too large, got {w}x{h}"));
    }
    if (cells as usize) < MIN_FILLED_CELLS {
        return Err(format!(
            "a {w}x{h} grid cannot hold the minimum {MIN_FILLED_CELLS} filled cells"
        ));
    }
    // More deviations than cells can never be applied (each
    // deviation flips one cell); refuse up front instead of
    // burning every attempt, and never let the candidate
    // arithmetic see an absurd count.
    if let Some(d) = opts.deviations {
        if d > cells {
            return Err(format!(
                "deviations={d} cannot be applied on a {w}x{h} grid ({cells} cells)"
            ));
        }
    }
    let palette_colors = match &opts.colors {
        Some(c) if !c.is_empty() => c.clone(),
        _ => default_colors(),
    };
    let palette_symbols = match &opts.symbols {
        Some(s) if !s.is_empty() => s.clone(),
        _ => default_symbols(),
    };
    let families: Vec<&str> = match family {
        Some(f) => vec![f],
        None => vec!["symmetry", "tiling"],
    };
    let eff_deviations = opts.deviations.unwrap_or_else(|| 2 * 1.max(w.min(h) / 10));

    for _attempt in 0..opts.max_attempts {
        let fam = *rng.choice(&families);
        let candidate: Candidate = if fam == "irregular" {
            prop_irregular_candidate(
                &mut rng,
                w,
                h,
                &palette_colors,
                &palette_symbols,
                eff_deviations,
            )
        } else if fam == "symmetry_irregular" {
            prop_symmetry_irregular_candidate(
                &mut rng,
                w,
                h,
                &palette_colors,
                &palette_symbols,
                eff_deviations,
            )
        } else if fam == "symmetry_tiling" {
            prop_symmetry_multi_candidate(
                &mut rng,
                w,
                h,
                &palette_colors,
                &palette_symbols,
                Some(4),
            )
        } else if eff_content == "multi" {
            match fam {
                "symmetry" => prop_symmetry_multi_candidate(
                    &mut rng,
                    w,
                    h,
                    &palette_colors,
                    &palette_symbols,
                    None,
                ),
                "tiling" => {
                    prop_tiling_multi_candidate(&mut rng, w, h, &palette_colors, &palette_symbols)
                }
                _ => {
                    prop_pyramid_multi_candidate(&mut rng, w, h, &palette_colors, &palette_symbols)
                }
            }
        } else {
            match fam {
                "symmetry" => {
                    prop_symmetry_candidate(&mut rng, w, h, &palette_colors, &palette_symbols)
                }
                "tiling" => {
                    prop_tiling_candidate(&mut rng, w, h, &palette_colors, &palette_symbols)
                }
                _ => prop_pyramid_candidate(&mut rng, w, h, &palette_colors, &palette_symbols),
            }
        };
        let (ideal, base_rules, meta) = match candidate {
            Some(c) => c,
            None => continue,
        };
        // No issued task may carry an exact duplicate rule.
        // Dedupe before the fraction gate and the uniqueness
        // proof, so both judge the exact rule set that will be
        // printed and scored; clean candidates are unchanged.
        let base_rules = dedupe_rules(base_rules);
        // Position-fraction gate on the candidate's own rule
        // set, BEFORE any extra-kind substitution: extra rules
        // must never dilute the fraction past the gate.
        if position_rule_fraction(&base_rules) >= 0.5 {
            continue;
        }
        let (rules, extra_kinds): (Vec<Rule>, Vec<String>) = if opts.extra_rule_kinds {
            let extras = derive_extra_rule_kinds(&ideal, &base_rules);
            let kinds = extras.iter().map(|r| r.kind.clone()).collect();
            (
                dedupe_rules(substitute_extra_rule_kinds(base_rules, extras)),
                kinds,
            )
        } else {
            (base_rules, Vec::new())
        };
        if validate_rule_set(
            &rules,
            w as usize,
            h as usize,
            &palette_symbols,
            &palette_colors,
            Some(&ideal),
            200000,
        )
        .is_err()
        {
            continue;
        }
        let t0 = Instant::now();
        let result = prove_unique(
            &rules,
            &ideal,
            w as usize,
            h as usize,
            &palette_colors,
            &palette_symbols,
            true,
        );
        let elapsed = t0.elapsed().as_secs_f64();
        if result.status != "proven" {
            continue;
        }
        let global_rules: Vec<Rule> = rules
            .iter()
            .filter(|r| r.kind != "position")
            .cloned()
            .collect();
        let global_only = if !global_rules.is_empty() && global_rules.len() < rules.len() {
            prove_unique(
                &global_rules,
                &ideal,
                w as usize,
                h as usize,
                &palette_colors,
                &palette_symbols,
                true,
            )
            .status
                == "proven"
        } else {
            !global_rules.is_empty()
        };
        let frac = position_rule_fraction(&rules);
        if frac >= 0.5 {
            continue;
        }
        let shape_kind = if fam == "pyramid" {
            "pyramid"
        } else if fam == "irregular" || fam == "symmetry_irregular" {
            "irregular"
        } else {
            "rectangle_solid"
        };
        let meta_get = |key: &str| -> String {
            match meta.get(key) {
                Some(v) => v.to_string(),
                None => "None".to_string(),
            }
        };
        let mut detail_suffix = if fam == "irregular" {
            format!(
                "; family=irregular bounded-irregularity skyline, deviations_applied={} (holes={}, protrusions={}), exclusion_rects={}, distinct_heights={}",
                meta_get("deviations_applied"),
                meta_get("holes"),
                meta_get("protrusions"),
                meta_get("exclusion_rects"),
                meta_get("distinct_heights")
            )
        } else if eff_content == "multi" {
            let meta_text: Vec<String> = meta.iter().map(|(k, v)| format!("{k}={v}")).collect();
            format!(
                "; family={fam} content=multi correlated checkerboard (>=2 colours, >=2 symbols){}",
                if meta_text.is_empty() {
                    String::new()
                } else {
                    format!(", {}", meta_text.join(", "))
                }
            )
        } else {
            String::new()
        };
        if opts.extra_rule_kinds {
            detail_suffix.push_str(&format!(
                "; extra_rule_kinds={} substituted for redundant count rules \
                 (percentage/mixed not propagated; proof via remaining rules \
                 + final all-rules check)",
                if extra_kinds.is_empty() {
                    "none-derivable".to_string()
                } else {
                    extra_kinds.join(",")
                }
            ));
        }
        let mut task = Task::new(
            format!(
                "PROP{effective_seed:08x}-{fam}-{w}x{h}{}{}",
                if eff_content == "multi" { "-multi" } else { "" },
                if opts.extra_rule_kinds {
                    "-extra-kinds"
                } else {
                    ""
                }
            ),
            effective_seed,
            w as usize,
            h as usize,
            shape_kind,
            "constrained",
            palette_symbols.clone(),
            palette_colors.clone(),
            rules,
            ideal,
        );
        task.unique = true;
        task.uniqueness_method = "propagation".to_string();
        task.uniqueness_detail = format!(
            "confirmed: exactly one satisfying drawing, proven by deterministic forced propagation in {} steps, {elapsed:.2}s; ideal proven correct by the feasibility gate + same-checker verification + never-asks-without-ideal gate{detail_suffix}",
            result.n_steps
        );
        task.position_rule_fraction = frac;
        task.global_only_unique = global_only;
        task.description = textgen::describe(&task);
        task.prompt = textgen::prompt(&task);
        let correspondence = check_correspondence(&task);
        if !correspondence.passed() {
            return Err(format!(
                "prompt correspondence gate: refusing unique task whose printed prompt does not exactly state its scored rules: mismatches={:?} gaps={:?}",
                correspondence.mismatches,
                correspondence.gaps.iter().map(|g| g.label()).collect::<Vec<_>>()
            ));
        }
        if validate_task_complete(&task).is_err() {
            continue;
        }
        return Ok(Some(task));
    }
    PROPAGATION_SATURATION_COUNT.fetch_add(1, Ordering::Relaxed);
    Ok(None)
}

/// Share of the rule set that is per-cell `position` rules
/// (Python `engine.uniqueness.position_rule_fraction`). The
/// empty set's share is `0.0` by definition here; it is a
/// share, not an issuance gate -- empty rule sets are refused
/// by `validate_rule_set` / `prove_unique`, never by this
/// fraction alone.
pub fn position_rule_fraction(rules: &[Rule]) -> f64 {
    // One definition, in engine-uniqueness (already imported
    // above for the legacy path); this was an identical copy.
    uniq_position_rule_fraction(rules)
}

/// Rebuild a task from its canonical description.
pub fn generate_from_description(text: &str) -> Result<Task, String> {
    textgen::parse_description(text)
}

// ---------------------------------------------------------------------------
// Legacy exhaustive path: generate_task / generate_full_task /
// generate_tasks. Faithful port of engine/drawing.py lines
// 106-1083 + 2521-2535 (the _shape_cells / _fill / rule
// derivation / _try_generate_task path), on top of
// engine_uniqueness::uniqueness. Exact RNG call order, including CPython
// set construction/iteration order via PySet wherever Python
// builds or iterates a set of cells.
// ---------------------------------------------------------------------------

/// How many fills are tried per generation attempt before the
/// attempt is abandoned (Python `_MAX_FILL_ATTEMPTS`).
const MAX_FILL_ATTEMPTS: usize = 20;
/// How many whole generation attempts are tried before a
/// request is declared unbuildable (Python `_MAX_ATTEMPTS`).
const MAX_ATTEMPTS: usize = 100;
/// Exhaustive uniqueness attemptability bounds (Python
/// `_UNIQUENESS_MAX_CELLS` etc.).
const UNIQUENESS_MAX_CELLS: usize = 25;
const UNIQUENESS_MAX_CELLS_TILING: usize = 49;
const UNIQUENESS_MAX_CLASSES: usize = 12;

/// Options for [`generate_task`] / [`generate_full_task`],
/// mirroring the Python keyword arguments and defaults.
/// `width`/`height`/`n_rules` are `i64` so invalid values
/// produce Python's exact error messages. Empty
/// `rule_kinds`/`colors`/`symbols` lists mean "not given",
/// exactly as Python's truthiness checks do.
#[derive(Clone, Debug)]
pub struct GenerateOptions {
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: Option<u64>,
    /// Grid width in cells.
    pub width: Option<i64>,
    /// Grid height in cells.
    pub height: Option<i64>,
    /// Shape kind tag.
    pub shape_kind: Option<String>,
    /// Rule kinds.
    pub rule_kinds: Option<Vec<String>>,
    /// Number of rules.
    pub n_rules: Option<i64>,
    /// Symbol mode (constrained/unconstrained).
    pub symbol_mode: Option<String>,
    /// Colours.
    pub colors: Option<Vec<String>>,
    /// Symbols.
    pub symbols: Option<Vec<String>>,
    /// Whether the uniqueness loop runs.
    pub unique_loop: bool,
    /// Node budget for the exhaustive counter.
    pub node_budget: u64,
    /// Time budget in seconds (accepted for compatibility; never cuts a search).
    pub time_budget_s: f64,
    /// Maximum discriminators.
    pub max_discriminators: usize,
    /// Loop time budget in seconds (accepted for compatibility; never cuts the loop).
    pub loop_time_budget_s: f64,
}

impl Default for GenerateOptions {
    fn default() -> Self {
        GenerateOptions {
            seed: None,
            width: None,
            height: None,
            shape_kind: None,
            rule_kinds: None,
            n_rules: None,
            symbol_mode: None,
            colors: None,
            symbols: None,
            unique_loop: true,
            node_budget: DEFAULT_NODE_BUDGET,
            time_budget_s: DEFAULT_TIME_BUDGET_S,
            max_discriminators: MAX_DISCRIMINATORS,
            loop_time_budget_s: 30.0,
        }
    }
}

/// The filled positions of a shape of family `kind` (Python
/// `_shape_cells`). Set construction order is preserved
/// exactly (comprehension iteration order, add sequences,
/// `|=` merges), because later `next(...)`/iteration over
/// the set is part of the ruler.
fn shape_cells(rng: &mut PyRandom, width: i64, height: i64, kind: &str) -> Result<CellSet, String> {
    if kind == "rectangle_solid" {
        let x0 = rng.randrange(width);
        let x1 = rng.randrange_range(x0, width, 1);
        let y0 = rng.randrange(height);
        let y1 = rng.randrange_range(y0, height, 1);
        // {(x, y) for x in range(x0, x1+1) for y in range(y0, y1+1)}
        let mut cells = CellSet::new();
        for x in x0..=x1 {
            for y in y0..=y1 {
                cells.add((x, y));
            }
        }
        return Ok(cells);
    }
    if width == 1 && height == 1 {
        return Ok(cell_set([(0, 0)]));
    }
    if kind == "rectangle_hollow" || kind == "ring" {
        if width < 2 || height < 2 {
            let mut cells = CellSet::new();
            for x in 0..width {
                for y in 0..height {
                    cells.add((x, y));
                }
            }
            return Ok(cells);
        }
        let x0 = rng.randrange((width - 1).max(1));
        let x1 = rng.randrange_range(x0 + 1, width, 1);
        let y0 = rng.randrange((height - 1).max(1));
        let y1 = rng.randrange_range(y0 + 1, height, 1);
        let mut cells = CellSet::new();
        for x in x0..=x1 {
            cells.add((x, y0));
            cells.add((x, y1));
        }
        for y in y0..=y1 {
            cells.add((x0, y));
            cells.add((x1, y));
        }
        return Ok(cells);
    }
    if kind == "pyramid" {
        let rows = if height >= 2 {
            rng.randint(2, height)
        } else {
            1
        };
        let apex_x = rng.randrange(width);
        let y0 = rng.randrange(height - rows + 1);
        let mut cells = CellSet::new();
        for i in 0..rows {
            let y = y0 + i;
            for x in (apex_x - i)..=(apex_x + i) {
                if x >= 0 && x < width {
                    cells.add((x, y));
                }
            }
        }
        return Ok(cells);
    }
    if kind == "cross" {
        let cx = rng.randrange(width);
        let cy = rng.randrange(height);
        let mut cells: CellSet = (0..height).map(|y| (cx, y)).collect();
        let row: CellSet = (0..width).map(|x| (x, cy)).collect();
        cells.merge(&row);
        return Ok(cells);
    }
    if kind == "line" {
        if rng.random() < 0.5 {
            let y = rng.randrange(height);
            let x0 = rng.randrange(width);
            let x1 = rng.randrange_range(x0, width, 1);
            return Ok((x0..=x1).map(|x| (x, y)).collect());
        }
        let x = rng.randrange(width);
        let y0 = rng.randrange(height);
        let y1 = rng.randrange_range(y0, height, 1);
        return Ok((y0..=y1).map(|y| (x, y)).collect());
    }
    if kind == "l_shape" {
        let cx = rng.randrange(width);
        let cy = rng.randrange(height);
        let mut cells: CellSet = (cy..height).map(|y| (cx, y)).collect();
        let row: CellSet = (cx..width).map(|x| (x, cy)).collect();
        cells.merge(&row);
        return Ok(cells);
    }
    if kind == "irregular" {
        // Random connected blob by side-step growth.
        let target = rng.randint(3, (width * height / 2).max(3));
        let start = (rng.randrange(width), rng.randrange(height));
        let mut cells = cell_set([start]);
        let mut frontier: Vec<Cell> = vec![start];
        while (cells.len() as i64) < target && !frontier.is_empty() {
            let (cx, cy) = frontier[rng.randrange(frontier.len() as i64) as usize];
            let (dx, dy) = *rng.choice(&[(1, 0), (-1, 0), (0, 1), (0, -1)]);
            let nxt = (cx + dx, cy + dy);
            if nxt.0 >= 0 && nxt.0 < width && nxt.1 >= 0 && nxt.1 < height && !cells.contains(&nxt)
            {
                cells.add(nxt);
                frontier.push(nxt);
            }
            if rng.random() < 0.25 {
                if let Some(pos) = frontier.iter().position(|c| *c == (cx, cy)) {
                    frontier.remove(pos);
                }
            }
        }
        return Ok(cells);
    }
    if kind == "checker" {
        let x0 = rng.randrange(width);
        let x1 = rng.randrange_range(x0, width, 1);
        let y0 = rng.randrange(height);
        let y1 = rng.randrange_range(y0, height, 1);
        let mut cells = CellSet::new();
        for x in x0..=x1 {
            for y in y0..=y1 {
                if (x + y) % 2 == 0 {
                    cells.add((x, y));
                }
            }
        }
        return Ok(cells);
    }
    if kind == "diagonal" {
        let band = rng.randint(1, 2);
        let offset = rng.randrange_range(-height, width, 1);
        let mut cells = CellSet::new();
        for x in 0..width {
            for y in 0..height {
                if (0..band).contains(&(x - y - offset)) {
                    cells.add((x, y));
                }
            }
        }
        return Ok(cells);
    }
    // Typed, not a panic: `shape_cells` is private and its
    // only caller (`try_generate_task`, itself `Result`)
    // passes a kind drawn from `SHAPE_KINDS`, the literal
    // "rectangle_solid"/"pyramid", or `opts.shape_kind`,
    // which the public generation entry validates against
    // `SHAPE_KINDS` (clean `Err`) before any attempt runs.
    // Every `SHAPE_KINDS` entry is handled above, so this
    // `Err` means the lists drifted apart; it propagates
    // loudly instead of panicking, and an empty-cells
    // default (which would silently turn a generator bug
    // into a failed attempt) is still refused.
    Err(format!(
        "unknown shape kind {}",
        engine_core::py_repr_str(kind)
    ))
}

/// The cell set mirrored on both axes (Python
/// `_mirror_both_axes`): copy, then three `|=` merges of
/// comprehensions over the original set, in order.
fn mirror_both_axes(cells: &CellSet, width: i64, height: i64) -> CellSet {
    let mut out = cells.copy();
    let v: CellSet = cells.iter().map(|&(x, y)| (width - 1 - x, y)).collect();
    out.merge(&v);
    let h: CellSet = cells.iter().map(|&(x, y)| (x, height - 1 - y)).collect();
    out.merge(&h);
    let b: CellSet = cells
        .iter()
        .map(|&(x, y)| (width - 1 - x, height - 1 - y))
        .collect();
    out.merge(&b);
    out
}

/// One random fill of `cells`, honouring the structural rules
/// by construction (Python `_fill`). None if the fill cannot
/// meet a structural rule. Assignment iteration order is the
/// sorted-cell insertion order of Python's dict.
fn fill(
    rng: &mut PyRandom,
    cells: &CellSet,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
    structural: &[Rule],
) -> Option<Drawing> {
    let cells_sorted = sorted_cells(cells);
    // assign: insertion-ordered (sorted cells) cell -> (color, symbol)
    let mut assign: Vec<(Cell, (String, String))> = Vec::new();
    let equal: Vec<&Rule> = structural
        .iter()
        .filter(|r| r.kind == "equal_division")
        .collect();
    if let Some(rule) = equal.first() {
        let target = rule.get("target");
        let values: Vec<&str> = rule.get("values").split(',').collect();
        // Corrupt hand-built rule (pub fields bypass try_new):
        // fail through the existing None channel, never panic.
        let Ok(each) = rule.get("each").parse::<i64>() else {
            return None;
        };
        if values.len() as i64 * each != cells_sorted.len() as i64 {
            return None;
        }
        let mut bag: Vec<String> = Vec::new();
        for v in &values {
            for _ in 0..each {
                bag.push(v.to_string());
            }
        }
        rng.shuffle(&mut bag);
        for (cell, v) in cells_sorted.iter().zip(bag.iter()) {
            if target == "color" {
                assign.push((*cell, (v.clone(), rng.choice(symbols).clone())));
            } else {
                assign.push((*cell, (rng.choice(colors).clone(), v.clone())));
            }
        }
    } else {
        for cell in &cells_sorted {
            assign.push((
                *cell,
                (rng.choice(colors).clone(), rng.choice(symbols).clone()),
            ));
        }
    }
    let index_of = |assign: &[(Cell, (String, String))], cell: Cell| -> Option<usize> {
        assign.iter().position(|(c, _)| *c == cell)
    };

    for rule in structural {
        if rule.kind == "symmetry" {
            let axis = rule.get("axis");
            let axes: Vec<&str> = if axis == "both" {
                vec!["vertical", "horizontal"]
            } else {
                vec![axis]
            };
            // for (x, y) in list(assign): snapshot of keys, in order
            let keys: Vec<Cell> = assign.iter().map(|(c, _)| *c).collect();
            for (x, y) in keys {
                for ax in &axes {
                    let mx = if *ax == "vertical" { width - 1 - x } else { x };
                    let my = if *ax == "horizontal" {
                        height - 1 - y
                    } else {
                        y
                    };
                    if let Some(mi) = index_of(&assign, (mx, my)) {
                        let src = index_of(&assign, (x, y)).unwrap();
                        let value = assign[src].1.clone();
                        assign[mi].1 = value;
                    } else if cells_sorted.contains(&(mx, my)) {
                        let src = index_of(&assign, (x, y)).unwrap();
                        let value = assign[src].1.clone();
                        assign.push(((mx, my), value));
                    }
                }
            }
            if !shape_is_symmetric(cells, width, height, axis) {
                return None;
            }
        }
        if rule.kind == "tiling" {
            let (Ok(px), Ok(py)) = (
                rule.get("period_x").parse::<i64>(),
                rule.get("period_y").parse::<i64>(),
            ) else {
                return None;
            };
            let keys: Vec<Cell> = assign.iter().map(|(c, _)| *c).collect();
            for (x, y) in keys {
                for (ox, oy) in [(px, 0), (0, py), (px, py)] {
                    if let Some(pi) = index_of(&assign, (x + ox, y + oy)) {
                        let src = index_of(&assign, (x, y)).unwrap();
                        let value = assign[src].1.clone();
                        assign[pi].1 = value;
                    }
                }
            }
        }
    }
    let blocks: Vec<Block> = assign
        .iter()
        .map(|((x, y), (c, s))| Block::new(*x as usize, *y as usize, c.clone(), s.clone()))
        .collect();
    let drawing = Drawing::from_cells(width as usize, height as usize, blocks);
    for rule in structural {
        if !try_check_rule(rule, &drawing)
            .map(|r| r.satisfied)
            .unwrap_or(false)
        {
            return None;
        }
    }
    Some(drawing)
}

/// The percentage p (1..99) whose half-up required count for
/// `total` filled cells is exactly `n` (Python
/// `_exact_percentage`).
fn exact_percentage(n: i64, total: i64) -> Option<i64> {
    if total <= 0 || n <= 0 || n >= total {
        return None;
    }
    (1..100).find(|&p| percent_to_count(p, total) == n)
}

fn derive_count_rule(
    rng: &mut PyRandom,
    drawing: &Drawing,
    colors: &[String],
    symbols: &[String],
) -> Rule {
    let target = rng.choice(&["color", "symbol"]).to_string();
    let (value, n) = if target == "color" {
        let used = drawing.colors_used();
        let pool = if used.is_empty() {
            colors.to_vec()
        } else {
            used
        };
        let value = rng.choice(&pool).clone();
        let n = drawing.count_by_color(&value);
        (value, n)
    } else {
        let used = drawing.symbols_used();
        let pool = if used.is_empty() {
            symbols.to_vec()
        } else {
            used
        };
        let value = rng.choice(&pool).clone();
        let n = drawing.count_by_symbol(&value);
        (value, n)
    };
    rule(
        "count",
        &[
            ("target", &target),
            ("value", &value),
            ("n", &n.to_string()),
            ("op", "=="),
        ],
    )
}

fn derive_percentage_rule(
    rng: &mut PyRandom,
    drawing: &Drawing,
    colors: &[String],
    symbols: &[String],
) -> Option<Rule> {
    if drawing.n_filled() < 2 {
        return None;
    }
    let target = rng.choice(&["color", "symbol"]).to_string();
    let (value, n) = if target == "color" {
        let used = drawing.colors_used();
        let pool = if used.is_empty() {
            colors.to_vec()
        } else {
            used
        };
        let value = rng.choice(&pool).clone();
        let n = drawing.count_by_color(&value);
        (value, n)
    } else {
        let used = drawing.symbols_used();
        let pool = if used.is_empty() {
            symbols.to_vec()
        } else {
            used
        };
        let value = rng.choice(&pool).clone();
        let n = drawing.count_by_symbol(&value);
        (value, n)
    };
    let p = exact_percentage(n as i64, drawing.n_filled() as i64)?;
    Some(rule(
        "percentage",
        &[
            ("target", &target),
            ("value", &value),
            ("p", &p.to_string()),
            ("op", "=="),
        ],
    ))
}

fn derive_mixed_rule(rng: &mut PyRandom, drawing: &Drawing) -> Option<Rule> {
    let target = rng.choice(&["color", "symbol"]).to_string();
    let pool_vals = if target == "color" {
        drawing.colors_used()
    } else {
        drawing.symbols_used()
    };
    if pool_vals.len() < 2 {
        return None;
    }
    let sampled = rng.sample(&pool_vals, 2);
    let (val_a, val_b) = (sampled[0].clone(), sampled[1].clone());
    let pick = |v: &str| -> usize {
        if target == "color" {
            drawing.count_by_color(v)
        } else {
            drawing.count_by_symbol(v)
        }
    };
    let n1 = pick(&val_a);
    let rest = drawing.n_filled() as i64 - n1 as i64;
    let p2 = if rest != 0 {
        exact_percentage(pick(&val_b) as i64, rest)
    } else {
        None
    }?;
    Some(rule(
        "mixed",
        &[
            ("target", &target),
            ("value1", &val_a),
            ("n1", &n1.to_string()),
            ("value2", &val_b),
            ("p2", &p2.to_string()),
        ],
    ))
}

fn derive_equal_division_rule(
    rng: &mut PyRandom,
    drawing: &Drawing,
    _colors: &[String],
    _symbols: &[String],
) -> Option<Rule> {
    let target = rng.choice(&["color", "symbol"]).to_string();
    let used = if target == "color" {
        drawing.colors_used()
    } else {
        drawing.symbols_used()
    };
    let pick = |v: &str| -> usize {
        if target == "color" {
            drawing.count_by_color(v)
        } else {
            drawing.count_by_symbol(v)
        }
    };
    for n_values in [2usize, 3] {
        if used.len() < n_values || !drawing.n_filled().is_multiple_of(n_values) {
            continue;
        }
        let each = drawing.n_filled() / n_values;
        if each < 1 {
            continue;
        }
        let mut values = rng.sample(&used, n_values);
        values.sort();
        if values.iter().all(|v| pick(v) == each) {
            return Some(rule(
                "equal_division",
                &[
                    ("target", &target),
                    ("values", &values.join(",")),
                    ("each", &each.to_string()),
                ],
            ));
        }
    }
    None
}

fn derive_position_rule(rng: &mut PyRandom, drawing: &Drawing) -> Rule {
    let filled = drawing.filled_cells();
    let block = filled[rng.choice_index(filled.len())];
    rule(
        "position",
        &[
            ("x", &block.x.to_string()),
            ("y", &block.y.to_string()),
            ("color", &block.color),
            ("symbol", &block.symbol),
        ],
    )
}

fn derive_exclusion_rule(
    rng: &mut PyRandom,
    drawing: &Drawing,
    width: i64,
    height: i64,
) -> Option<Rule> {
    for _ in 0..30 {
        let x0 = rng.randrange(width);
        let y0 = rng.randrange(height);
        let x1 = rng.randrange_range(x0, width, 1);
        let y1 = rng.randrange_range(y0, height, 1);
        let empty =
            (x0..=x1).all(|x| (y0..=y1).all(|y| drawing.at(x as usize, y as usize).is_none()));
        if empty {
            return Some(exclusion_rule(x0, y0, x1, y1));
        }
    }
    None
}

fn find_adjacency_ban(rng: &mut PyRandom, drawing: &Drawing) -> Option<Rule> {
    let mut sides: Vec<String> = drawing
        .colors_used()
        .iter()
        .map(|c| format!("color:{c}"))
        .collect();
    sides.extend(drawing.symbols_used().iter().map(|s| format!("symbol:{s}")));
    let mut tries: Vec<(String, String, &str, i64)> = Vec::new();
    for a in &sides {
        for b in &sides {
            for d in ["any", "left", "right"] {
                for r in [1i64, 2] {
                    tries.push((a.clone(), b.clone(), d, r));
                }
            }
        }
    }
    rng.shuffle(&mut tries);
    for (a, b, direction, radius) in tries.iter().take(40) {
        let candidate = rule(
            "adjacency_ban",
            &[
                ("first", a),
                ("second", b),
                ("direction", direction),
                ("radius", &radius.to_string()),
            ],
        );
        if try_check_rule(&candidate, drawing)
            .map(|r| r.satisfied)
            .unwrap_or(false)
        {
            return Some(candidate);
        }
    }
    None
}

fn find_adjacency_require(rng: &mut PyRandom, drawing: &Drawing) -> Option<Rule> {
    let filled = drawing.filled_cells();
    if filled.is_empty() {
        return None;
    }
    for _ in 0..40 {
        let b = filled[rng.choice_index(filled.len())];
        let (bx, by) = (b.x as i64, b.y as i64);
        let neighbours: Vec<Option<&Block>> =
            [(bx + 1, by), (bx - 1, by), (bx, by + 1), (bx, by - 1)]
                .iter()
                .filter(|&&(nx, ny)| {
                    nx >= 0 && nx < drawing.width as i64 && ny >= 0 && ny < drawing.height as i64
                })
                .map(|&(nx, ny)| drawing.at(nx as usize, ny as usize))
                .collect();
        let others: Vec<&Block> = neighbours.into_iter().flatten().collect();
        if others.is_empty() {
            continue;
        }
        let o = others[rng.choice_index(others.len())];
        let first = if rng.random() < 0.5 {
            format!("color:{}", b.color)
        } else {
            format!("symbol:{}", b.symbol)
        };
        let second = if rng.random() < 0.5 {
            format!("color:{}", o.color)
        } else {
            format!("symbol:{}", o.symbol)
        };
        let candidate = rule(
            "adjacency_require",
            &[
                ("first", &first),
                ("second", &second),
                ("direction", "any"),
                ("radius", "1"),
            ],
        );
        if try_check_rule(&candidate, drawing)
            .map(|r| r.satisfied)
            .unwrap_or(false)
        {
            return Some(candidate);
        }
    }
    None
}

/// Derive one rule of `kind` from the finished drawing
/// (Python `_derive_rule`); None when no rule of that kind
/// can be derived from this drawing.
fn derive_rule(
    kind: &str,
    rng: &mut PyRandom,
    drawing: &Drawing,
    width: i64,
    height: i64,
    colors: &[String],
    symbols: &[String],
) -> Option<Rule> {
    match kind {
        "count" => Some(derive_count_rule(rng, drawing, colors, symbols)),
        "percentage" => derive_percentage_rule(rng, drawing, colors, symbols),
        "mixed" => derive_mixed_rule(rng, drawing),
        "equal_division" => derive_equal_division_rule(rng, drawing, colors, symbols),
        "adjacency_ban" => find_adjacency_ban(rng, drawing),
        "adjacency_require" => find_adjacency_require(rng, drawing),
        "position" => Some(derive_position_rule(rng, drawing)),
        "exclusion" => derive_exclusion_rule(rng, drawing, width, height),
        _ => None,
    }
}

/// Kinds whose rules constrain the fill (Python
/// `_STRUCTURAL_KINDS`).
const STRUCTURAL_KINDS: [&str; 4] = ["symmetry", "tiling", "equal_division", "construction"];
/// Kinds derived from the finished drawing (Python
/// `_DERIVABLE_KINDS`).
const DERIVABLE_KINDS: [&str; 8] = [
    "count",
    "percentage",
    "mixed",
    "equal_division",
    "adjacency_ban",
    "adjacency_require",
    "position",
    "exclusion",
];

fn structural_cap(kind_name: &str) -> usize {
    match kind_name {
        "symmetry" => 3,
        "tiling" => 2,
        "equal_division" => 1,
        "construction" => 1,
        _ => 0,
    }
}

/// Distinct candidate rules of structural kind `kind_name`
/// that this shape could support (Python
/// `_structural_candidates`).
// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
fn structural_candidates(
    kind_name: &str,
    rng: &mut PyRandom,
    cells: &CellSet,
    width: i64,
    height: i64,
    kind: &str,
    palette_colors: &[String],
    palette_symbols: &[String],
) -> Vec<Rule> {
    if kind_name == "construction" {
        if kind != "pyramid" {
            return Vec::new();
        }
        let top_y = cells.iter().map(|c| c.1).min().unwrap();
        let rows = cells.iter().map(|c| c.1).max().unwrap() - top_y + 1;
        // next(x for (x, y) in cells if y == top_y): set order.
        let apex_x = cells.iter().find(|c| c.1 == top_y).unwrap().0;
        return vec![rule(
            "construction",
            &[
                ("shape", "pyramid"),
                ("apex_x", &apex_x.to_string()),
                ("apex_y", &top_y.to_string()),
                ("rows", &rows.to_string()),
            ],
        )];
    }
    if kind_name == "symmetry" {
        if cells.len() < 2 {
            return Vec::new();
        }
        let mut out = Vec::new();
        for axis in ["vertical", "horizontal", "both"] {
            if shape_is_symmetric(cells, width, height, axis) {
                out.push(rule("symmetry", &[("axis", axis)]));
            }
        }
        return out;
    }
    if kind_name == "tiling" {
        let mut out: Vec<Rule> = Vec::new();
        let mut seen: Vec<(i64, i64)> = Vec::new();
        for _ in 0..8 {
            let px = rng.randint(1, 2);
            let py = rng.randint(1, 2);
            if seen.contains(&(px, py)) {
                continue;
            }
            seen.push((px, py));
            let has_partner = cells.iter().any(|&(x, y)| {
                cells.contains(&(x + px, y))
                    || cells.contains(&(x, y + py))
                    || cells.contains(&(x + px, y + py))
            });
            if has_partner {
                out.push(rule(
                    "tiling",
                    &[("period_x", &px.to_string()), ("period_y", &py.to_string())],
                ));
            }
            if out.len() >= structural_cap("tiling") {
                break;
            }
        }
        return out;
    }
    if kind_name == "equal_division" {
        for n_values in rng.sample(&[2usize, 3], 2) {
            if !cells.len().is_multiple_of(n_values) || cells.len() / n_values < 1 {
                continue;
            }
            let target = rng.choice(&["color", "symbol"]).to_string();
            let values = if target == "color" {
                palette_colors
            } else {
                palette_symbols
            };
            let chosen = rng.sample(values, n_values.min(values.len()));
            if chosen.len() != n_values {
                continue;
            }
            return vec![rule(
                "equal_division",
                &[
                    ("target", &target),
                    ("values", &chosen.join(",")),
                    ("each", &(cells.len() / n_values).to_string()),
                ],
            )];
        }
        return Vec::new();
    }
    Vec::new()
}

/// Whether the exhaustive uniqueness check is worth attempting
/// on this grid + rule set (Python `_uniqueness_attemptable`).
fn uniqueness_attemptable(rules: &[Rule], width: usize, height: usize) -> (bool, String) {
    let n_cells = width * height;
    if n_cells <= UNIQUENESS_MAX_CELLS {
        return (true, String::new());
    }
    let n_classes = symmetry_classes(rules, width, height).len();
    if n_classes <= UNIQUENESS_MAX_CLASSES {
        return (true, String::new());
    }
    if n_cells <= UNIQUENESS_MAX_CELLS_TILING && rules.iter().any(|r| r.kind == "tiling") {
        return (true, String::new());
    }
    (
        false,
        format!(
            "exhaustive check infeasible at {width}x{height} ({n_cells} \
             cells, {n_classes} symmetry classes): size boundary is \
             {UNIQUENESS_MAX_CELLS} cells, or {UNIQUENESS_MAX_CELLS_TILING} \
             cells with a tiling rule, or at most {UNIQUENESS_MAX_CLASSES} \
             symmetry classes"
        ),
    )
}

/// One generation attempt (Python `_try_generate_task`).
/// Ok(None) when this attempt cannot honour the request;
/// Err mirrors Python raising out of the uniqueness loop.
// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
fn try_generate_task(
    rng: &mut PyRandom,
    effective_seed: u64,
    width: Option<i64>,
    height: Option<i64>,
    shape_kind: Option<&str>,
    wanted: Option<&[String]>,
    n_wanted: i64,
    symbol_mode: Option<&str>,
    colors: Option<&[String]>,
    symbols: Option<&[String]>,
    opts: &GenerateOptions,
) -> Result<Option<Task>, String> {
    let w = width.unwrap_or_else(|| rng.randint(3, 13));
    let h = height.unwrap_or_else(|| rng.randint(3, 13));
    // The cell cap must hold for the EFFECTIVE grid, not only
    // when both dimensions were given: `width=16_777_216` with
    // a random height used to enter shape generation on a grid
    // far above the cap (tens of millions of cells, effectively
    // a hang/OOM) instead of failing the attempt. Attempts
    // whose drawn grid fits proceed exactly as before.
    if w.checked_mul(h).map(|n| n > 16_777_216).unwrap_or(true) {
        return Ok(None);
    }
    let mut kind: String = match shape_kind {
        Some(k) => k.to_string(),
        None => rng.choice(&SHAPE_KINDS).to_string(),
    };
    let mode: String = match symbol_mode {
        Some(m) => m.to_string(),
        None => rng.choice(&["constrained", "unconstrained"]).to_string(),
    };
    let palette_colors: Vec<String> = match colors {
        Some(c) if !c.is_empty() => c.to_vec(),
        _ => default_colors(),
    };
    let mut palette_symbols: Vec<String> = match symbols {
        Some(s) if !s.is_empty() => s.to_vec(),
        _ => default_symbols(),
    };
    if mode == "unconstrained" {
        // dict.fromkeys(palette + LETTERS[:4])
        for letter in &LETTERS[..4] {
            if !palette_symbols.iter().any(|s| s == letter) {
                palette_symbols.push(letter.to_string());
            }
        }
    }

    if let Some(wanted) = wanted {
        if wanted.iter().any(|k| k == "construction") {
            kind = "pyramid".to_string();
        }
    }
    let mut cells = shape_cells(rng, w, h, &kind)?;
    if cells.is_empty() {
        return Ok(None);
    }
    if cells.len() < MIN_FILLED_CELLS {
        return Ok(None);
    }
    if let Some(wanted) = wanted {
        if wanted.iter().any(|k| k == "symmetry") {
            cells = mirror_both_axes(&cells, w, h);
        } else if rng.random() < 0.35 {
            let mirrored: CellSet = cells.iter().map(|&(x, y)| (w - 1 - x, y)).collect();
            cells = cells.union(&mirrored);
        }
    } else if rng.random() < 0.35 {
        let mirrored: CellSet = cells.iter().map(|&(x, y)| (w - 1 - x, y)).collect();
        cells = cells.union(&mirrored);
    }
    if let Some(wanted) = wanted {
        if wanted.iter().any(|k| k == "tiling") && shape_kind.is_none() && kind != "pyramid" {
            cells = shape_cells(rng, w, h, "rectangle_solid")?;
            if cells.is_empty() {
                return Ok(None);
            }
        }
    }

    // Structural rules constrain the fill, chosen before filling.
    let mut structural: Vec<Rule> = Vec::new();
    // structural_extras: insertion-ordered (kind -> rules)
    let mut structural_extras: Vec<(String, Vec<Rule>)> = Vec::new();
    match wanted {
        None => {
            let mut order: Vec<&str> = STRUCTURAL_KINDS.to_vec();
            rng.shuffle(&mut order);
            for kind_name in order {
                let candidates = structural_candidates(
                    kind_name,
                    rng,
                    &cells,
                    w,
                    h,
                    &kind,
                    &palette_colors,
                    &palette_symbols,
                );
                if !candidates.is_empty() {
                    structural = vec![candidates[0].clone()];
                    break;
                }
            }
        }
        Some(wanted) => {
            let structural_wanted: Vec<&str> = wanted
                .iter()
                .map(|k| k.as_str())
                .filter(|k| STRUCTURAL_KINDS.contains(k))
                .collect();
            for kind_name in &structural_wanted {
                let candidates = structural_candidates(
                    kind_name,
                    rng,
                    &cells,
                    w,
                    h,
                    &kind,
                    &palette_colors,
                    &palette_symbols,
                );
                if candidates.is_empty() {
                    return Ok(None);
                }
                if !structural.contains(&candidates[0]) {
                    structural.push(candidates[0].clone());
                }
            }
            for kind_name in &structural_wanted {
                let candidates = structural_candidates(
                    kind_name,
                    rng,
                    &cells,
                    w,
                    h,
                    &kind,
                    &palette_colors,
                    &palette_symbols,
                );
                let rest: Vec<Rule> = candidates
                    .into_iter()
                    .filter(|c| !structural.contains(c))
                    .collect();
                let cap = structural_cap(kind_name);
                let have = structural.iter().filter(|r| r.kind == *kind_name).count();
                let extras: Vec<Rule> = rest.into_iter().take(cap.saturating_sub(have)).collect();
                structural_extras.push((kind_name.to_string(), extras));
            }
        }
    }

    let mut drawing: Option<Drawing> = None;
    for _ in 0..MAX_FILL_ATTEMPTS {
        if let Some(candidate) = fill(
            rng,
            &cells,
            w,
            h,
            &palette_colors,
            &palette_symbols,
            &structural,
        ) {
            drawing = Some(candidate);
            break;
        }
    }
    let Some(drawing) = drawing else {
        return Ok(None);
    };

    let mut rules: Vec<Rule> = structural.clone();
    let mut allowed: Vec<String> = match wanted {
        Some(wanted) => wanted
            .iter()
            .filter(|k| DERIVABLE_KINDS.contains(&k.as_str()))
            .cloned()
            .collect(),
        None => DERIVABLE_KINDS.iter().map(|k| k.to_string()).collect(),
    };
    for _pass in 0..12 {
        if rules.len() as i64 >= n_wanted {
            break;
        }
        let mut progressed = false;
        for (_, extras) in structural_extras.iter_mut() {
            if rules.len() as i64 >= n_wanted {
                break;
            }
            while !extras.is_empty() && (rules.len() as i64) < n_wanted {
                let cand = extras.remove(0);
                if !rules.contains(&cand) {
                    rules.push(cand);
                    progressed = true;
                }
            }
        }
        rng.shuffle(&mut allowed);
        for k in allowed.clone() {
            if rules.len() as i64 >= n_wanted {
                break;
            }
            if let Some(rule) =
                derive_rule(&k, rng, &drawing, w, h, &palette_colors, &palette_symbols)
            {
                if !rules.contains(&rule) {
                    rules.push(rule);
                    progressed = true;
                }
            }
        }
        if !progressed {
            break;
        }
    }
    if (rules.len() as i64) < n_wanted {
        return Ok(None);
    }
    if let Some(wanted) = wanted {
        if wanted.iter().any(|k| !rules.iter().any(|r| &r.kind == k)) {
            return Ok(None);
        }
        if rules.iter().any(|r| !wanted.contains(&r.kind)) {
            return Ok(None);
        }
    }
    if rules.len() as i64 != n_wanted {
        return Ok(None);
    }
    if uniq_position_rule_fraction(&rules) >= 0.5 {
        return Ok(None);
    }
    for rule in &rules {
        if !try_check_rule(rule, &drawing)
            .map(|r| r.satisfied)
            .unwrap_or(false)
        {
            return Ok(None);
        }
    }
    if validate_rule_set(
        &rules,
        w as usize,
        h as usize,
        &palette_symbols,
        &palette_colors,
        Some(&drawing),
        200000,
    )
    .is_err()
    {
        return Ok(None);
    }

    // Engineered uniqueness: GENERATE -> CHECK -> ADD RULE.
    // Unconstrained mode counts over the EXPANDED domain (one
    // fresh novel-symbol representative): the prompt/scorer
    // allow any symbol, so palette-only uniqueness would be a
    // false claim (see engine-uniqueness module docs).
    let mut unique = false;
    let mut uniqueness_method = "not-checked".to_string();
    let mut uniqueness_detail = "uniqueness loop skipped by caller".to_string();
    let position_fraction: f64;
    let mut global_only = false;
    if opts.unique_loop {
        let (attemptable, reason) = uniqueness_attemptable(&rules, w as usize, h as usize);
        if attemptable {
            let enforce = if mode == "unconstrained" {
                enforce_uniqueness_expanded
            } else {
                enforce_uniqueness
            };
            let (new_rules, report) = enforce(
                &rules,
                &drawing,
                w as usize,
                h as usize,
                &palette_symbols,
                &palette_colors,
                &kind,
                opts.max_discriminators,
                opts.node_budget,
                opts.time_budget_s,
                opts.loop_time_budget_s,
            )?;
            rules = new_rules;
            unique = report.unique;
            uniqueness_method = report.method;
            uniqueness_detail = report.detail;
            position_fraction = report.position_rule_fraction;
            global_only = report.global_only_unique;
        } else {
            uniqueness_method = "unproven".to_string();
            uniqueness_detail = reason;
            position_fraction = uniq_position_rule_fraction(&rules);
        }
    } else {
        position_fraction = uniq_position_rule_fraction(&rules);
    }

    let task_id_for = |issued_rules: &[Rule], unique_flag: bool| -> String {
        let mut kinds: Vec<&str> = issued_rules.iter().map(|r| r.kind.as_str()).collect();
        kinds.sort();
        kinds.dedup();
        let uniq_part = if unique_flag { "U" } else { "N" };
        format!(
            "T{effective_seed:08x}-{kind}-{}-{uniq_part}",
            kinds.join("-")
        )
    };

    let mut task = Task::new(
        task_id_for(&rules, unique),
        effective_seed,
        w as usize,
        h as usize,
        kind.clone(),
        mode,
        palette_symbols.clone(),
        palette_colors.clone(),
        rules,
        drawing.clone(),
    );
    task.unique = unique;
    task.uniqueness_method = uniqueness_method;
    task.uniqueness_detail = uniqueness_detail;
    task.position_rule_fraction = position_fraction;
    task.global_only_unique = global_only;

    // Minimum task strength: the measured difficulty floor,
    // repaired with discriminating rules (bounded at 4).
    let mut repaired = false;
    for _repair in 0..4 {
        let (floor_ok, _reason, _n, mutant) = difficulty_floor_ok(&task);
        if floor_ok {
            break;
        }
        let Some(mutant) = mutant else {
            return Ok(None);
        };
        let mut disc: Option<Rule> = None;
        for cand in find_discriminators(
            &drawing,
            &mutant,
            &task.rules,
            w as usize,
            h as usize,
            &palette_symbols,
            &palette_colors,
            &kind,
        ) {
            if task.rules.contains(&cand) {
                continue;
            }
            if cand.kind == "position" && !position_add_allowed(&task.rules) {
                continue;
            }
            // A repair rule must not mention the fresh novel
            // representative: it has to stay fresh for the
            // expanded uniqueness domain.
            if task.symbol_mode == "unconstrained"
                && rule_mentions_symbol(&cand, &fresh_novel_symbol(&palette_symbols, &task.rules))
            {
                continue;
            }
            disc = Some(cand);
            break;
        }
        let Some(disc) = disc else {
            return Ok(None);
        };
        repaired = true;
        let mut new_rules = task.rules.clone();
        new_rules.push(disc);
        new_rules.sort_by_key(rule_sort_key);
        task.rules = new_rules;
        task.task_id = task_id_for(&task.rules, task.unique);
        task.position_rule_fraction = uniq_position_rule_fraction(&task.rules);
    }
    let (floor_ok, _reason, _n, _mutant) = difficulty_floor_ok(&task);
    if !floor_ok {
        return Ok(None);
    }
    if repaired && !task.unique {
        let check = if task.symbol_mode == "unconstrained" {
            check_uniqueness_expanded
        } else {
            check_uniqueness
        };
        let refresh = check(
            &task.rules,
            &drawing,
            w as usize,
            h as usize,
            &palette_symbols,
            &palette_colors,
            2,
            opts.node_budget,
            opts.time_budget_s,
        )?;
        if refresh.unique {
            task.unique = true;
            task.uniqueness_method = refresh.method;
            task.uniqueness_detail = refresh.detail + " (verdict refreshed after floor repair)";
            task.global_only_unique = refresh.global_only_unique;
            task.position_rule_fraction = refresh.position_rule_fraction;
            task.task_id = task_id_for(&task.rules, true);
        }
    }
    if uniq_position_rule_fraction(&task.rules) >= 0.5 {
        return Ok(None);
    }
    // Issuance backstop (see `dedupe_rules`): the derive loop,
    // structural extras and discriminator search already refuse
    // exact duplicates, but no path out of this file may issue
    // one. Removing an exact copy leaves the solution set --
    // and therefore any uniqueness verdict -- unchanged; the
    // position fraction is recomputed on the issued set.
    let deduped = dedupe_rules(task.rules.clone());
    if deduped.len() != task.rules.len() {
        task.rules = deduped;
        task.position_rule_fraction = uniq_position_rule_fraction(&task.rules);
        if task.position_rule_fraction >= 0.5 {
            return Ok(None);
        }
    }
    Ok(Some(task))
}

fn fmt_opt_i64(v: Option<i64>) -> String {
    match v {
        Some(n) => n.to_string(),
        None => "None".to_string(),
    }
}

/// Generate one fresh task (drawing + rules + ideal drawing),
/// Python `generate_task`. `seed=None` uses a fresh random
/// seed every run. The issued task honours the request
/// exactly (shape family, exactly `n_rules` rules PLUS any
/// discriminating rules the uniqueness loop adds, every
/// requested kind present); a request that cannot be built
/// within the attempt budget is `Err` (Python RuntimeError),
/// never a silently different task. Bad parameters are `Err`
/// with Python's ValueError messages. The returned task is
/// complete: description + prompt filled in by the text
/// engine, never-asks-without-ideal gate passed.
pub fn generate_task(opts: &GenerateOptions) -> Result<Task, String> {
    let (mut rng, effective_seed) = rng_for(opts.seed);
    if opts.width.map(|w| w > 16_777_216).unwrap_or(false)
        || opts.height.map(|h| h > 16_777_216).unwrap_or(false)
    {
        return Err(format!(
            "grid size too large, got {}x{}",
            fmt_opt_i64(opts.width),
            fmt_opt_i64(opts.height)
        ));
    }
    if let Some(width) = opts.width {
        if width <= 0 {
            return Err(format!(
                "grid size must be positive, got {}x{}",
                fmt_opt_i64(opts.width),
                fmt_opt_i64(opts.height)
            ));
        }
    }
    if let Some(height) = opts.height {
        if height <= 0 {
            return Err(format!(
                "grid size must be positive, got {}x{}",
                fmt_opt_i64(opts.width),
                fmt_opt_i64(opts.height)
            ));
        }
    }
    check_palette("colours", &opts.colors)?;
    check_palette("symbols", &opts.symbols)?;
    if let (Some(width), Some(height)) = (opts.width, opts.height) {
        if width
            .checked_mul(height)
            .map(|n| n > 16_777_216)
            .unwrap_or(true)
        {
            return Err(format!("grid size too large, got {width}x{height}"));
        }
        if width * height < MIN_FILLED_CELLS as i64 {
            return Err(format!(
                "a {width}x{height} grid cannot hold the minimum \
                 {MIN_FILLED_CELLS} filled cells"
            ));
        }
    }
    if let Some(shape_kind) = &opts.shape_kind {
        if !SHAPE_KINDS.contains(&shape_kind.as_str()) {
            return Err(format!(
                "unknown shape kind {}",
                engine_core::py_repr_str(shape_kind)
            ));
        }
    }
    if let Some(symbol_mode) = &opts.symbol_mode {
        if symbol_mode != "constrained" && symbol_mode != "unconstrained" {
            return Err(format!(
                "unknown symbol mode {}",
                engine_core::py_repr_str(symbol_mode)
            ));
        }
    }
    let wanted: Option<Vec<String>> = match &opts.rule_kinds {
        Some(kinds) if !kinds.is_empty() => Some(kinds.clone()),
        _ => None,
    };
    if let Some(wanted) = &wanted {
        for k in wanted {
            if !RULE_KINDS.contains(&k.as_str()) {
                return Err(format!("unknown rule kind {}", engine_core::py_repr_str(k)));
            }
        }
        let mut deduped = wanted.clone();
        deduped.sort();
        deduped.dedup();
        if deduped.len() != wanted.len() {
            return Err(format!(
                "rule_kinds must not repeat a kind: {}",
                engine_core::py_repr_str_list(wanted)
            ));
        }
    }
    let n_wanted: i64 = match opts.n_rules {
        Some(n) => n,
        None => rng.randint(MIN_RULES as i64, 4),
    };
    if n_wanted < MIN_RULES as i64 {
        return Err(format!(
            "a task needs at least {MIN_RULES} rules (minimum task \
             strength); got n_rules={n_wanted}"
        ));
    }
    if let Some(wanted) = &wanted {
        let mut deduped = wanted.clone();
        deduped.sort();
        deduped.dedup();
        if n_wanted < deduped.len() as i64 {
            return Err(format!(
                "n_rules={n_wanted} cannot cover the {} requested rule \
                 kinds {}",
                deduped.len(),
                engine_core::py_repr_str_list(wanted)
            ));
        }
        if wanted.iter().any(|k| k == "construction") {
            if let Some(shape_kind) = &opts.shape_kind {
                if shape_kind != "pyramid" {
                    return Err(format!(
                        "a construction rule needs a pyramid shape, but \
                         shape_kind was requested as {}",
                        engine_core::py_repr_str(shape_kind)
                    ));
                }
            }
        }
    }

    for _attempt in 0..MAX_ATTEMPTS {
        let task = try_generate_task(
            &mut rng,
            effective_seed,
            opts.width,
            opts.height,
            opts.shape_kind.as_deref(),
            wanted.as_deref(),
            n_wanted,
            opts.symbol_mode.as_deref(),
            opts.colors.as_deref(),
            opts.symbols.as_deref(),
            opts,
        )?;
        if let Some(mut task) = task {
            task.description = textgen::describe(&task);
            task.prompt = textgen::prompt(&task);
            let correspondence = check_correspondence(&task);
            if !correspondence.passed() {
                return Err(format!(
                    "prompt correspondence gate: refusing task whose printed prompt does not exactly state its scored rules: mismatches={:?} gaps={:?}",
                    correspondence.mismatches,
                    correspondence.gaps.iter().map(|g| g.label()).collect::<Vec<_>>()
                ));
            }
            validate_task_complete(&task)?;
            return Ok(task);
        }
    }
    Err(format!(
        "could not build a task honouring the request (shape={}, \
         rule_kinds={}, n_rules={n_wanted}) within {MAX_ATTEMPTS} \
         attempts; the request may be unbuildable on this grid",
        match &opts.shape_kind {
            Some(s) => engine_core::py_repr_str(s),
            None => "None".to_string(),
        },
        match &wanted {
            Some(w) => engine_core::py_repr_str_list(w),
            None => "None".to_string(),
        }
    ))
}

/// Generate one task with its texts filled in (Python
/// `generate_full_task`, an alias: `generate_task` itself
/// returns a complete, gated task).
pub fn generate_full_task(opts: &GenerateOptions) -> Result<Task, String> {
    generate_task(opts)
}

/// Generate `n` fresh tasks (Python `generate_tasks`). With
/// `seed=None` every task gets its own fresh random seed;
/// with an explicit seed the sequence is reproducible (each
/// task seed is `rng.randrange(2**31)` from the master RNG).
/// `opts.seed` is ignored here, as Python's `seed` parameter
/// is separate from `**kwargs`.
pub fn generate_tasks(
    n: i64,
    seed: Option<u64>,
    opts: &GenerateOptions,
) -> Result<Vec<Task>, String> {
    if n < 0 {
        return Err(format!("cannot generate {n} tasks"));
    }
    let mut out: Vec<Task> = Vec::new();
    match seed {
        None => {
            for _ in 0..n {
                let mut o = opts.clone();
                o.seed = None;
                out.push(generate_full_task(&o)?);
            }
        }
        Some(seed) => {
            let mut rng = PyRandom::new(seed);
            for _ in 0..n {
                let mut o = opts.clone();
                o.seed = Some(rng.randrange(1 << 31) as u64);
                out.push(generate_full_task(&o)?);
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_rules::rules::check_rule;

    #[test]
    fn shape_cells_unknown_kind_is_typed_err() {
        let mut rng = PyRandom::new(7);
        assert!(shape_cells(&mut rng, 5, 5, "bogus_kind")
            .unwrap_err()
            .contains("unknown shape kind"));
        let mut rng = PyRandom::new(7);
        assert!(shape_cells(&mut rng, 5, 5, "rectangle_solid").is_ok());
    }

    #[test]
    fn pyset_iteration_order_matches_cpython_sample() {
        // CPython 3.12: list({(3,5),(10,19),(13,38)} added in order)
        // == [(10,19),(13,38),(3,5)]
        let s: CellSet = cell_set([(3, 5), (10, 19), (13, 38)]);
        assert_eq!(s.to_vec(), vec![(10, 19), (13, 38), (3, 5)]);
        // Resize + linear-probe case from validation:
        let seq = [
            (54, 24),
            (48, 56),
            (26, 2),
            (16, 32),
            (31, 25),
            (58, 50),
            (53, 19),
        ];
        let s: CellSet = cell_set(seq);
        assert_eq!(
            s.to_vec(),
            vec![
                (58, 50),
                (48, 56),
                (16, 32),
                (31, 25),
                (53, 19),
                (54, 24),
                (26, 2)
            ]
        );
    }

    #[test]
    fn propagation_task_generates_and_is_unique() {
        for family in PROPAGATION_FAMILIES {
            let opts = PropagationOptions {
                seed: Some(42),
                width: Some(13),
                height: Some(13),
                family: Some(family.to_string()),
                ..Default::default()
            };
            let task = generate_propagation_task(&opts)
                .unwrap()
                .unwrap_or_else(|| panic!("no task for {family}"));
            assert!(task.unique);
            assert_eq!(task.uniqueness_method, "propagation");
            // Round-trip through the canonical description.
            let back = textgen::parse_description(&task.description).unwrap();
            assert_eq!(back, task);
        }
    }

    #[test]
    fn propagation_saturation_counter_increments_per_exhausted_call() {
        // max_attempts=0 is the deterministic exhaustion path.
        // Other tests run in parallel and may also saturate, so
        // assert at-least-one increment, never exact equality.
        let before = propagation_saturation_count();
        let opts = PropagationOptions {
            max_attempts: 0,
            ..Default::default()
        };
        assert!(generate_propagation_task(&opts).unwrap().is_none());
        assert!(propagation_saturation_count() > before);
        // Invalid options are Err, not saturation: no increment
        // is attributable to this call (parallel tests may still
        // move the global counter, so only the Err is asserted).
        let bad = PropagationOptions {
            family: Some("no-such-family".to_string()),
            max_attempts: 0,
            ..Default::default()
        };
        assert!(generate_propagation_task(&bad).is_err());
    }

    #[test]
    fn multi_content_generates() {
        for family in ["symmetry", "tiling", "pyramid"] {
            let opts = PropagationOptions {
                seed: Some(7),
                width: Some(13),
                height: Some(13),
                family: Some(family.to_string()),
                content: Some("multi".to_string()),
                ..Default::default()
            };
            let task = generate_propagation_task(&opts).unwrap().unwrap();
            assert!(task.ideal.colors_used().len() >= 2);
            assert!(task.ideal.symbols_used().len() >= 2);
        }
    }

    #[test]
    fn extra_rule_kinds_emit_without_weakening_the_gate() {
        // (family, content, mixed expected): mixed needs two used
        // values of one target, so single content cannot carry it
        // non-vacuously; irregular is two-colour, multi is both.
        for (family, content, mixed_expected) in [
            ("symmetry", "single", false),
            ("tiling", "single", false),
            ("pyramid", "single", false),
            ("symmetry", "multi", true),
            ("tiling", "multi", true),
            ("pyramid", "multi", true),
            ("irregular", "single", true),
            ("symmetry_tiling", "multi", true),
            ("symmetry_irregular", "multi", true),
        ] {
            let base = PropagationOptions {
                seed: Some(42),
                width: Some(13),
                height: Some(13),
                family: Some(family.to_string()),
                content: Some(content.to_string()),
                ..Default::default()
            };
            let plain = generate_propagation_task(&base)
                .unwrap()
                .unwrap_or_else(|| panic!("no plain task for {family}/{content}"));
            let flagged = generate_propagation_task(&PropagationOptions {
                extra_rule_kinds: true,
                ..base.clone()
            })
            .unwrap()
            .unwrap_or_else(|| panic!("no flagged task for {family}/{content}"));
            // Same seed, same ideal; only the rule set (and id)
            // differ, and the default path emits none of the three.
            assert_eq!(flagged.ideal, plain.ideal, "{family}/{content}");
            assert_ne!(flagged.task_id, plain.task_id);
            assert!(flagged.task_id.ends_with("-extra-kinds"));
            for kind in ["percentage", "mixed", "adjacency_require"] {
                assert!(
                    !plain.rules.iter().any(|r| r.kind == kind),
                    "default path emitted {kind} for {family}/{content}"
                );
            }
            let kinds: Vec<&str> = flagged.rules.iter().map(|r| r.kind.as_str()).collect();
            assert!(
                kinds.contains(&"percentage"),
                "{family}/{content}: {kinds:?}"
            );
            assert_eq!(
                kinds.contains(&"mixed"),
                mixed_expected,
                "{family}/{content}: {kinds:?}"
            );
            // count kind retained (first count rule kept).
            assert!(kinds.contains(&"count"), "{family}/{content}: {kinds:?}");
            // Gate, re-checked on the issued task.
            assert!(flagged.unique);
            assert_eq!(flagged.uniqueness_method, "propagation");
            assert!(flagged.position_rule_fraction < 0.5);
            assert!(validate_task_complete(&flagged).is_ok());
            for r in &flagged.rules {
                assert!(check_rule(r, &flagged.ideal).satisfied, "{r:?}");
            }
            // Percentages exact on the ideal (no rounding reliance).
            let total = flagged.ideal.n_filled() as i64;
            for r in &flagged.rules {
                if r.kind == "percentage" {
                    let p: i64 = r.get("p").parse().unwrap();
                    assert_eq!((p * total) % 100, 0, "{r:?} total={total}");
                }
                if r.kind == "mixed" {
                    let p2: i64 = r.get("p2").parse().unwrap();
                    let n1: i64 = r.get("n1").parse().unwrap();
                    assert_eq!((p2 * (total - n1)) % 100, 0, "{r:?} total={total}");
                }
            }
            // No TASK/SEED/id leak into the model-facing prompt.
            assert!(!flagged.prompt.contains(&flagged.task_id));
            assert!(!flagged.prompt.contains("TASK "));
            assert!(!flagged.prompt.contains("SEED "));
            // Canonical description still round-trips.
            let back = textgen::parse_description(&flagged.description).unwrap();
            assert_eq!(back, flagged);
        }
    }

    #[test]
    fn extra_rule_kinds_are_never_vacuous() {
        // Single value: percentage 100 only; mixed impossible;
        // adjacency_require only if no filled cell is isolated.
        let pair = Drawing::from_cells(
            3,
            3,
            [Block::new(0, 0, "red", "*"), Block::new(1, 0, "red", "*")],
        );
        let kinds: Vec<String> = derive_extra_rule_kinds(&pair, &[])
            .iter()
            .map(|r| r.kind.clone())
            .collect();
        assert_eq!(kinds, ["percentage", "adjacency_require"]);
        let isolated = Drawing::from_cells(
            3,
            3,
            [Block::new(0, 0, "red", "*"), Block::new(2, 2, "red", "*")],
        );
        let kinds: Vec<String> = derive_extra_rule_kinds(&isolated, &[])
            .iter()
            .map(|r| r.kind.clone())
            .collect();
        assert_eq!(
            kinds,
            ["percentage"],
            "isolated cells: no adjacency_require"
        );
        // Empty drawing: nothing derivable, nothing faked.
        let empty = Drawing::from_cells(3, 3, Vec::new());
        assert!(derive_extra_rule_kinds(&empty, &[]).is_empty());
        // Exact-percent arithmetic: half-up-only values rejected.
        assert_eq!(exact_percent(1, 2), Some(50));
        assert_eq!(exact_percent(2, 2), Some(100));
        assert_eq!(exact_percent(1, 3), None);
        assert_eq!(exact_percent(0, 3), None);
    }

    #[test]
    fn legacy_generate_task_deterministic_and_gated() {
        let opts = GenerateOptions {
            seed: Some(3),
            width: Some(4),
            height: Some(4),
            shape_kind: Some("pyramid".to_string()),
            ..Default::default()
        };
        let a = generate_task(&opts).unwrap();
        let b = generate_full_task(&opts).unwrap();
        assert_eq!(a, b);
        assert_eq!(a.prompt, b.prompt);
        assert!(!a.description.is_empty() && !a.prompt.is_empty());
        assert!(a.rules.len() >= MIN_RULES);
        assert!(a.ideal.n_filled() >= MIN_FILLED_CELLS);
        assert!(position_rule_fraction(&a.rules) < 0.5);
        for rule in &a.rules {
            assert!(check_rule(rule, &a.ideal).satisfied);
        }
        let (floor_ok, _, _, _) = difficulty_floor_ok(&a);
        assert!(floor_ok);
    }

    #[test]
    fn legacy_generate_tasks_and_errors() {
        let opts = GenerateOptions {
            width: Some(4),
            height: Some(4),
            ..Default::default()
        };
        let tasks = generate_tasks(3, Some(11), &opts).unwrap();
        assert_eq!(tasks.len(), 3);
        let again = generate_tasks(3, Some(11), &opts).unwrap();
        assert_eq!(tasks, again);
        assert!(generate_tasks(-1, Some(11), &opts).is_err());
        let bad = GenerateOptions {
            seed: Some(1),
            n_rules: Some(1),
            ..Default::default()
        };
        assert!(generate_task(&bad)
            .unwrap_err()
            .contains("at least 2 rules"));
        let bad_shape = GenerateOptions {
            seed: Some(1),
            shape_kind: Some("blob".to_string()),
            ..Default::default()
        };
        assert!(generate_task(&bad_shape)
            .unwrap_err()
            .contains("unknown shape kind"));
    }

    #[test]
    fn adversarial_generation_inputs() {
        // Duplicate palettes issued unique tasks before.
        let opts = PropagationOptions {
            seed: Some(3),
            width: Some(5),
            height: Some(5),
            family: Some("tiling".to_string()),
            colors: Some(vec!["red".to_string(), "red".to_string()]),
            ..Default::default()
        };
        assert!(generate_propagation_task(&opts).is_err());
        let opts = GenerateOptions {
            seed: Some(1),
            width: Some(5),
            height: Some(5),
            colors: Some(vec!["red".to_string(), "red".to_string()]),
            ..Default::default()
        };
        assert!(generate_task(&opts).is_err());
        // Huge dimensions overflowed w*h before.
        let opts = PropagationOptions {
            seed: Some(1),
            width: Some(1usize << 32),
            height: Some(1usize << 32),
            ..Default::default()
        };
        assert!(generate_propagation_task(&opts).is_err());
        let opts = GenerateOptions {
            seed: Some(1),
            width: Some(1i64 << 32),
            height: Some(1i64 << 32),
            ..Default::default()
        };
        assert!(generate_task(&opts).is_err());
    }

    #[test]
    fn adversarial_palette_deviations_and_dimensions() {
        // Unusable palette tokens panicked inside candidate
        // construction (Block::new) or the prompt parser before
        // the 2026-12-20 blocks/drawing audit; now a clean Err
        // on both generation paths, before any attempt.
        for bad in [
            "a b",
            "=",
            "",
            "a,b",
            "color:red",
            " ",
            "a\u{a0}b",
            "a\u{1}b",
            "a\u{202e}b",
        ] {
            let opts = PropagationOptions {
                seed: Some(42),
                width: Some(13),
                height: Some(13),
                family: Some("symmetry".into()),
                colors: Some(vec![bad.to_string()]),
                ..Default::default()
            };
            assert!(generate_propagation_task(&opts).is_err(), "colour {bad:?}");
            let opts = PropagationOptions {
                seed: Some(42),
                width: Some(13),
                height: Some(13),
                family: Some("symmetry".into()),
                symbols: Some(vec![bad.to_string()]),
                ..Default::default()
            };
            assert!(generate_propagation_task(&opts).is_err(), "symbol {bad:?}");
            let legacy = GenerateOptions {
                seed: Some(1),
                width: Some(5),
                height: Some(5),
                colors: Some(vec![bad.to_string()]),
                ..Default::default()
            };
            assert!(generate_task(&legacy).is_err(), "legacy colour {bad:?}");
        }
        // A colour ending in '.' was refused only by the prompt
        // correspondence gate with an internal error; now the
        // palette gate refuses it up front. A '.' symbol is
        // quoted in prompts and stays legal, as do multi-char
        // and emoji palette tokens.
        let opts = PropagationOptions {
            seed: Some(42),
            width: Some(13),
            height: Some(13),
            family: Some("symmetry".into()),
            colors: Some(vec!["red.".into()]),
            ..Default::default()
        };
        let err = generate_propagation_task(&opts).unwrap_err();
        assert!(err.contains("palette"), "{err}");
        let opts = PropagationOptions {
            seed: Some(42),
            width: Some(13),
            height: Some(13),
            family: Some("symmetry".into()),
            colors: Some(vec!["crimson".into(), "azure".into()]),
            symbols: Some(vec![".".into(), "🙂".into()]),
            ..Default::default()
        };
        assert!(generate_propagation_task(&opts).unwrap().is_some());
        // Deviations at i64::MAX overflowed (deviations + 1) /
        // (deviations + 3); now refused up front (more
        // deviations than cells can never be applied).
        for family in ["irregular", "symmetry_irregular"] {
            let opts = PropagationOptions {
                seed: Some(42),
                width: Some(13),
                height: Some(13),
                family: Some(family.into()),
                deviations: Some(i64::MAX),
                ..Default::default()
            };
            assert!(generate_propagation_task(&opts).is_err(), "{family}");
        }
        // Huge usize dimensions wrapped through `as i64` and
        // the error reported a negative size never requested.
        let opts = PropagationOptions {
            seed: Some(1),
            width: Some(usize::MAX),
            height: Some(13),
            ..Default::default()
        };
        let err = generate_propagation_task(&opts).unwrap_err();
        assert!(err.contains(&format!("{}x13", usize::MAX)), "{err}");
        // Legacy: one huge dimension with the other random
        // entered shape generation far above the cell cap
        // (effective hang); now every attempt fails cleanly
        // and the request is Err.
        let legacy = GenerateOptions {
            seed: Some(1),
            width: Some(16_777_216),
            height: None,
            shape_kind: Some("rectangle_solid".into()),
            ..Default::default()
        };
        assert!(generate_task(&legacy).is_err());
    }

    fn assert_no_duplicate_rules(task: &Task) {
        for (i, rule) in task.rules.iter().enumerate() {
            assert!(
                !task.rules[..i].contains(rule),
                "duplicate rule {rule:?} in {}",
                task.task_id
            );
        }
    }

    /// FNV-1a fingerprint over id, dims, rules in issued order,
    /// ideal cells, description, prompt and position fraction
    /// (uniqueness detail excluded: it carries elapsed time).
    /// Pins below were captured BEFORE the duplicate-rule fix
    /// on tasks that had no duplicates; they must not move.
    fn clean_task_fingerprint(task: &Task) -> u64 {
        let mut parts: Vec<Vec<u8>> = Vec::new();
        let mut mix = |bytes: &[u8]| parts.push(bytes.to_vec());
        mix(task.task_id.as_bytes());
        mix(format!("{}x{}", task.width, task.height).as_bytes());
        for r in &task.rules {
            mix(r.kind.as_bytes());
            for (k, v) in &r.params {
                mix(k.as_bytes());
                mix(v.as_bytes());
            }
        }
        for cell in task.ideal.filled_cells() {
            mix(format!("{},{},{},{}", cell.x, cell.y, cell.color, cell.symbol).as_bytes());
        }
        mix(task.description.as_bytes());
        // The answer-format sentence appended 2026-12-20
        // (prompt/scorer audit) is wording, not task identity:
        // strip it so these pre-duplicate-fix pins keep
        // proving seeds/rules/ideals/specification did not move.
        let spec = task
            .prompt
            .strip_suffix(&format!(
                " {}",
                textgen::answer_format_sentence(task.width, task.height)
            ))
            .unwrap_or(&task.prompt);
        mix(spec.as_bytes());
        mix(format!("{:.17}", task.position_rule_fraction).as_bytes());
        engine_core::fnv1a_of(parts.iter().flat_map(|p| p.iter().copied().chain([0xff])))
    }

    #[test]
    fn dedupe_rules_preserves_clean_lists_and_order() {
        let a = rule(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "3"),
                ("op", "=="),
            ],
        );
        let b = rule("symmetry", &[("axis", "vertical")]);
        assert_eq!(
            dedupe_rules(vec![a.clone(), b.clone()]),
            vec![a.clone(), b.clone()]
        );
        assert_eq!(
            dedupe_rules(vec![a.clone(), b.clone(), a.clone(), b.clone(), a.clone()]),
            vec![a, b]
        );
        assert!(dedupe_rules(Vec::new()).is_empty());
    }

    #[test]
    fn named_duplicate_position_pin_seed_is_fixed_and_reproven() {
        // Incident 2026-12-20: seed 1907042637, tiling 2x7
        // multi issued 15 rules with the (1, 0) position pin
        // twice. The fixed task carries it once (14 rules),
        // same seed/ideal, and the certificate re-proves.
        let opts = PropagationOptions {
            seed: Some(1907042637),
            width: Some(2),
            height: Some(7),
            family: Some("tiling".to_string()),
            content: Some("multi".to_string()),
            ..Default::default()
        };
        let task = generate_propagation_task(&opts).unwrap().unwrap();
        assert_no_duplicate_rules(&task);
        assert_eq!(task.rules.len(), 14);
        assert_eq!(
            task.rules.iter().filter(|r| r.kind == "position").count(),
            2
        );
        assert!(task.unique);
        let proof = prove_unique(
            &task.rules,
            &task.ideal,
            task.width,
            task.height,
            &default_colors(),
            &default_symbols(),
            true,
        );
        assert_eq!(proof.status, "proven");
    }

    #[test]
    fn no_family_issues_duplicate_rules_on_small_grids() {
        // Dimension 2 is where the tiling probes coincide;
        // sweep every family/content there plus a normal size.
        let combos: [(&str, Option<&str>); 9] = [
            ("symmetry", Some("single")),
            ("symmetry", Some("multi")),
            ("tiling", Some("single")),
            ("tiling", Some("multi")),
            ("pyramid", Some("single")),
            ("pyramid", Some("multi")),
            ("irregular", Some("single")),
            ("symmetry_tiling", None),
            ("symmetry_irregular", None),
        ];
        let mut issued = 0usize;
        for (family, content) in combos {
            for (w, h) in [(2usize, 7usize), (7, 2), (2, 13), (13, 2), (5, 5)] {
                for seed in 0..20u64 {
                    for extra in [false, true] {
                        let opts = PropagationOptions {
                            seed: Some(seed),
                            width: Some(w),
                            height: Some(h),
                            family: Some(family.to_string()),
                            content: content.map(|c| c.to_string()),
                            extra_rule_kinds: extra,
                            ..Default::default()
                        };
                        if let Some(task) = generate_propagation_task(&opts).unwrap() {
                            issued += 1;
                            assert_no_duplicate_rules(&task);
                        }
                    }
                }
            }
        }
        assert!(issued > 500, "sweep issued only {issued} tasks");
    }

    #[test]
    fn read_locked_empty_combos_generate() {
        // Blue B6 flip test: these four family/size combos
        // generated 0 tasks on the READ locked-400 IDs
        // (irregular@5 and symmetry_irregular@5 could never
        // draw 3 distinct heights from a 2-value range;
        // symmetry_tiling@8 and symmetry_irregular@8 had no
        // odd axis for checkerboard content). Every seed here
        // returned None before the fix.
        for (family, size) in [
            ("irregular", 5usize),
            ("symmetry_tiling", 8),
            ("symmetry_irregular", 5),
            ("symmetry_irregular", 8),
        ] {
            for seed in 0..8u64 {
                let opts = PropagationOptions {
                    seed: Some(seed),
                    width: Some(size),
                    height: Some(size),
                    family: Some(family.to_string()),
                    ..Default::default()
                };
                let task = generate_propagation_task(&opts)
                    .unwrap()
                    .unwrap_or_else(|| panic!("no task for {family}@{size} seed={seed}"));
                assert!(task.unique, "{family}@{size} seed={seed}");
                assert!(task.ideal.n_filled() > 0);
                assert_no_duplicate_rules(&task);
                let proof = prove_unique(
                    &task.rules,
                    &task.ideal,
                    task.width,
                    task.height,
                    &default_colors(),
                    &default_symbols(),
                    true,
                );
                assert_eq!(proof.status, "proven", "{family}@{size} seed={seed}");
                if family.starts_with("symmetry") {
                    assert!(
                        task.ideal.is_symmetric("vertical")
                            || task.ideal.is_symmetric("horizontal"),
                        "{family}@{size} seed={seed} ideal not symmetric"
                    );
                }
            }
        }
    }

    #[test]
    fn clean_tasks_unchanged_by_duplicate_rule_fix() {
        // Fingerprints captured pre-fix (see helper doc).
        for (family, content, w, h, seed, expected) in [
            (
                "tiling",
                "multi",
                13usize,
                13usize,
                97u64,
                0x27735c85ddd84315u64,
            ),
            ("symmetry", "single", 5, 5, 97, 0xb7392b981881fb27),
            ("irregular", "single", 13, 13, 97, 0xcdf9b48ed51b58fb),
        ] {
            let opts = PropagationOptions {
                seed: Some(seed),
                width: Some(w),
                height: Some(h),
                family: Some(family.to_string()),
                content: Some(content.to_string()),
                ..Default::default()
            };
            let task = generate_propagation_task(&opts).unwrap().unwrap();
            assert_no_duplicate_rules(&task);
            assert_eq!(
                clean_task_fingerprint(&task),
                expected,
                "{family}/{content} {w}x{h} seed={seed} moved"
            );
        }
        let legacy = generate_task(&GenerateOptions {
            seed: Some(11),
            width: Some(5),
            height: Some(5),
            shape_kind: Some("rectangle_solid".to_string()),
            ..Default::default()
        })
        .unwrap();
        assert_no_duplicate_rules(&legacy);
        assert_eq!(clean_task_fingerprint(&legacy), 0x99ff96209a3b27ea);
    }
}
