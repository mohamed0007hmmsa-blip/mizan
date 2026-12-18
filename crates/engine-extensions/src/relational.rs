//! Dynamic relational-rules tasks (Mohamed, 2026-12-18).
//!
//! The rules themselves are generated per seed: which symbols
//! exist, where each may/must sit relative to others (direction,
//! distance in cells/"rulers", allowed and forbidden sides),
//! row/column counts, neighbour counts, betweenness, and a
//! colour law interlocked with the shape law. Enlarging the
//! board alone is not the difficulty: the model must internally
//! represent the whole text/shape, infer a plan satisfying every
//! interacting constraint, and execute it without violating the
//! colour law or the shape law.
//!
//! Construction is witness-first and simultaneous: the same
//! algorithm produces the question and its solution in one
//! moment. A board is generated, dynamic constraints true of it
//! are derived around an anchor + exact-relative spanning
//! skeleton, and deterministic propagation from the anchor
//! certifies uniqueness by construction — no brute-force search
//! is needed or used in generation. The colour of every
//! occupied cell is forced by the stated colour law, so exactly
//! one board can score verdict 1. Exact CSP counting exists
//! only as a labelled audit/fallback check in tests, never as
//! the headline uniqueness mechanism.
//!
//! Modes separate plan inference from execution:
//! `board` (rules -> board), `plan` (rules -> placement plan),
//! `plan-board` (plan lines, then board), `oracle-plan`
//! (verified plan given -> render board), and `repair`
//! (violating board given -> corrected board). Diagnostics are
//! reported separately and never change the headline verdict:
//! verdict 1 iff the answer is exactly the unique ideal.

use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use engine_core::pyrng::PyRandom;
use std::collections::HashSet;

/// Shape glyphs available to dynamic rules. Each task uses a
/// seed-shuffled prefix, so symbol identity itself varies.
/// No artificial cap on interlocking (Mohamed, 2026-12-18):
/// the glyph pool is wide, and the only limits left are
/// mathematical feasibility (distinct rules that can exist)
/// and loud safety bounds against computational explosion.
const GLYPHS: [char; 64] = [
    '+', '#', '@', '%', '&', '*', '=', '~', '^', 'x', 'o', 'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H',
    'K', 'L', 'M', 'N', 'Q', 'S', 'T', 'U', 'V', 'X', 'Z', 'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h',
    'k', 'm', 'n', 'q', 's', 't', 'u', 'v', 'z', '0', '1', '2', '3', '4', '5', '6', '7', '8', '9',
    '!', '?', '$', ':', ';', '/', '\\',
];
/// Loud safety bound: board cells per task (allocation guard,
/// not a difficulty cap; levels keep growing past it via
/// symbols/rules/interlocking, and asking beyond fails loudly).
pub const MAX_BOARD_SIZE: usize = 128;
/// Colour letters available to the colour law.
const COLOURS: [char; 12] = ['R', 'G', 'B', 'Y', 'P', 'W', 'O', 'C', 'M', 'L', 'N', 'S'];
/// Cardinal and diagonal directions: (name, drow, dcol).
const DIRS: [(&str, i32, i32); 8] = [
    ("above", -1, 0),
    ("below", 1, 0),
    ("left of", 0, -1),
    ("right of", 0, 1),
    ("above-left of", -1, -1),
    ("above-right of", -1, 1),
    ("below-left of", 1, -1),
    ("below-right of", 1, 1),
];

/// Parsed, validated relational options.
#[derive(Clone, Debug)]
struct Options {
    level: usize,
    mode: String,
    size: Option<usize>,
    symbols: Option<usize>,
    rules: Option<usize>,
}

impl Options {
    fn parse(params: &ExtensionParams) -> Result<Options, String> {
        reject_unknown_params(
            params,
            &["level", "mode", "size", "symbols", "rules"],
            "relational-rules",
        )?;
        let num = |key: &str, lo: usize, hi: usize| -> Result<Option<usize>, String> {
            match param(params, key) {
                None => Ok(None),
                Some(text) => {
                    let value: usize = text
                        .parse()
                        .map_err(|_| format!("{key} must be an integer in {lo}..={hi}"))?;
                    if !(lo..=hi).contains(&value) {
                        return Err(format!("{key} {value} out of range {lo}..={hi}"));
                    }
                    Ok(Some(value))
                }
            }
        };
        let mode = param(params, "mode").unwrap_or("board").to_string();
        if !matches!(
            mode.as_str(),
            "board" | "plan" | "plan-board" | "oracle-plan" | "repair"
        ) {
            return Err(format!(
                "unknown mode {mode:?} (expected board|plan|plan-board|oracle-plan|repair)"
            ));
        }
        Ok(Options {
            level: num("level", 0, 1_000_000)?.unwrap_or(8),
            mode,
            size: num("size", 4, MAX_BOARD_SIZE)?,
            symbols: num("symbols", 3, GLYPHS.len())?,
            rules: num("rules", 1, usize::MAX / 4)?,
        })
    }

    /// Adaptive difficulty: level drives board size, symbol
    /// count, rule count and colour-law complexity together.
    /// Explicit parameters override the ladder per axis.
    fn dims(&self) -> (usize, usize, usize) {
        // Level grows without an artificial ceiling: size,
        // symbols and rules keep rising with it until the loud
        // safety/feasibility bounds in `build` speak.
        let size = self
            .size
            .unwrap_or_else(|| 5usize.saturating_add(self.level / 3));
        let symbols = self.symbols.unwrap_or_else(|| {
            4usize
                .saturating_add(self.level / 2)
                .min(size.saturating_mul(size) / 2)
                .min(GLYPHS.len())
        });
        let rules = self
            .rules
            .unwrap_or_else(|| 6usize.saturating_add(self.level.saturating_mul(2)));
        (size, symbols, rules)
    }
}

/// One dynamic constraint over symbol placements.
/// Indices refer to the task's symbol list.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Constraint {
    /// Symbol sits at an exact cell (the anchor).
    Anchor(usize, usize, usize),
    /// a is exactly (dr, dc) from b.
    Relative(usize, usize, i32, i32),
    /// a is `dist` cells in direction `dir` from b.
    DirectionDistance(usize, usize, usize, i32),
    /// Manhattan distance between a and b equals d.
    Distance(usize, usize, i32),
    /// a and b share a row / column.
    SameRow(usize, usize),
    SameCol(usize, usize),
    /// Row of a minus row of b equals dr (likewise columns).
    RowOffset(usize, usize, i32),
    ColOffset(usize, usize, i32),
    /// b must NOT be on side `dir` of a within `dist` cells.
    ForbiddenSide(usize, usize, usize, i32),
    /// Every occupied neighbour of a (8-neighbourhood) lies on
    /// one of the allowed cardinal sides (bitmask over 4 dirs).
    AllowedSides(usize, u8),
    /// Exactly k occupied cells neighbour a (8-neighbourhood).
    NeighbourCount(usize, usize),
    /// Exactly k occupied cells in row r / column c.
    RowCount(usize, usize),
    ColCount(usize, usize),
    /// b lies strictly between a and c on a straight line.
    Between(usize, usize, usize),
    /// a is strictly closer (Manhattan) to b than to c.
    Closer(usize, usize, usize),
}

impl Constraint {
    fn describe(&self, glyphs: &[char]) -> String {
        let g = |i: usize| glyphs[i];
        match *self {
            Constraint::Anchor(a, r, c) => {
                format!("{} is at row {}, column {}", g(a), r + 1, c + 1)
            }
            Constraint::Relative(a, b, dr, dc) => format!(
                "{} is {} row(s) {} and {} column(s) {} {}",
                g(a),
                dr.abs(),
                if dr < 0 {
                    "above"
                } else if dr > 0 {
                    "below"
                } else {
                    "level with"
                },
                dc.abs(),
                if dc < 0 {
                    "left of"
                } else if dc > 0 {
                    "right of"
                } else {
                    "aligned with"
                },
                g(b)
            ),
            Constraint::DirectionDistance(a, b, dir, dist) => format!(
                "{} is exactly {} cell(s) {} {}",
                g(a),
                dist,
                DIRS[dir].0,
                g(b)
            ),
            Constraint::Distance(a, b, d) => {
                format!(
                    "the Manhattan distance between {} and {} is {}",
                    g(a),
                    g(b),
                    d
                )
            }
            Constraint::SameRow(a, b) => format!("{} and {} are in the same row", g(a), g(b)),
            Constraint::SameCol(a, b) => {
                format!("{} and {} are in the same column", g(a), g(b))
            }
            Constraint::RowOffset(a, b, dr) => format!(
                "{} is {} row(s) {} {}",
                g(a),
                dr.abs(),
                if dr < 0 { "above" } else { "below" },
                g(b)
            ),
            Constraint::ColOffset(a, b, dc) => format!(
                "{} is {} column(s) {} {}",
                g(a),
                dc.abs(),
                if dc < 0 { "left of" } else { "right of" },
                g(b)
            ),
            Constraint::ForbiddenSide(a, b, dir, dist) => format!(
                "{} must NOT be within {} cell(s) {} {}",
                g(b),
                dist,
                DIRS[dir].0,
                g(a)
            ),
            Constraint::AllowedSides(a, mask) => {
                let sides: Vec<&str> = (0..4)
                    .filter(|d| mask & (1 << d) != 0)
                    .map(|d| DIRS[d].0)
                    .collect();
                if sides.is_empty() {
                    format!("{} has no occupied cardinal neighbour", g(a))
                } else {
                    format!(
                        "every occupied neighbour of {} is on an allowed side: {}",
                        g(a),
                        sides.join(", ")
                    )
                }
            }
            Constraint::NeighbourCount(a, k) => format!(
                "{} has exactly {} occupied neighbour(s) in its 8 surrounding cells",
                g(a),
                k
            ),
            Constraint::RowCount(r, k) => {
                format!("row {} contains exactly {} occupied cell(s)", r + 1, k)
            }
            Constraint::ColCount(c, k) => {
                format!("column {} contains exactly {} occupied cell(s)", c + 1, k)
            }
            Constraint::Between(a, b, c) => format!(
                "{} lies strictly between {} and {} on one straight line",
                g(b),
                g(a),
                g(c)
            ),
            Constraint::Closer(a, b, c) => format!(
                "{} is strictly closer to {} than to {} (Manhattan distance)",
                g(a),
                g(b),
                g(c)
            ),
        }
    }

    /// Evaluate under a (possibly partial) placement. Returns
    /// None when undecidable yet, Some(ok) otherwise. Global
    /// counts are decidable only on complete placements here;
    /// the counter prunes them separately by bounds.
    fn check(&self, pos: &[Option<(i32, i32)>]) -> Option<bool> {
        let p = |i: usize| pos[i];
        let pair = |a: usize, b: usize| match (p(a), p(b)) {
            (Some(x), Some(y)) => Some((x, y)),
            _ => None,
        };
        match *self {
            Constraint::Anchor(a, r, c) => p(a).map(|x| x == (r as i32, c as i32)),
            Constraint::Relative(a, b, dr, dc) => {
                pair(a, b).map(|(x, y)| x.0 - y.0 == dr && x.1 - y.1 == dc)
            }
            Constraint::DirectionDistance(a, b, dir, dist) => pair(a, b)
                .map(|(x, y)| x.0 - y.0 == DIRS[dir].1 * dist && x.1 - y.1 == DIRS[dir].2 * dist),
            Constraint::Distance(a, b, d) => {
                pair(a, b).map(|(x, y)| (x.0 - y.0).abs() + (x.1 - y.1).abs() == d)
            }
            Constraint::SameRow(a, b) => pair(a, b).map(|(x, y)| x.0 == y.0),
            Constraint::SameCol(a, b) => pair(a, b).map(|(x, y)| x.1 == y.1),
            Constraint::RowOffset(a, b, dr) => pair(a, b).map(|(x, y)| x.0 - y.0 == dr),
            Constraint::ColOffset(a, b, dc) => pair(a, b).map(|(x, y)| x.1 - y.1 == dc),
            Constraint::ForbiddenSide(a, b, dir, dist) => pair(a, b).map(|(x, y)| {
                !(1..=dist).any(|k| y.0 - x.0 == DIRS[dir].1 * k && y.1 - x.1 == DIRS[dir].2 * k)
            }),
            Constraint::AllowedSides(a, mask) => {
                let centre = p(a)?;
                if pos.iter().any(|q| q.is_none()) {
                    // Only a definite violation is decidable early.
                    for (i, q) in pos.iter().enumerate() {
                        if i == a {
                            continue;
                        }
                        if let Some(y) = q {
                            if neighbour_side(centre, *y).is_some_and(|d| mask & (1 << d) == 0) {
                                return Some(false);
                            }
                        }
                    }
                    return None;
                }
                Some(pos.iter().enumerate().all(|(i, q)| {
                    i == a
                        || q.is_none_or(|y| {
                            neighbour_side(centre, y).is_none_or(|d| mask & (1 << d) != 0)
                        })
                }))
            }
            Constraint::NeighbourCount(a, k) => {
                let centre = p(a)?;
                let placed = pos
                    .iter()
                    .enumerate()
                    .filter(|(i, q)| *i != a && q.is_some_and(|y| adjacent(centre, y)))
                    .count();
                let unplaced = pos.iter().filter(|q| q.is_none()).count();
                if placed > k || placed + unplaced < k {
                    Some(false)
                } else if unplaced == 0 {
                    Some(placed == k)
                } else {
                    None
                }
            }
            Constraint::RowCount(r, k) => {
                let placed = pos
                    .iter()
                    .filter(|q| q.is_some_and(|y| y.0 == r as i32))
                    .count();
                let unplaced = pos.iter().filter(|q| q.is_none()).count();
                if placed > k || placed + unplaced < k {
                    Some(false)
                } else if unplaced == 0 {
                    Some(placed == k)
                } else {
                    None
                }
            }
            Constraint::ColCount(c, k) => {
                let placed = pos
                    .iter()
                    .filter(|q| q.is_some_and(|y| y.1 == c as i32))
                    .count();
                let unplaced = pos.iter().filter(|q| q.is_none()).count();
                if placed > k || placed + unplaced < k {
                    Some(false)
                } else if unplaced == 0 {
                    Some(placed == k)
                } else {
                    None
                }
            }
            Constraint::Between(a, b, c) => {
                let (x, y, z) = (p(a)?, p(b)?, p(c)?);
                Some(between(x, y, z))
            }
            Constraint::Closer(a, b, c) => {
                let (x, y, z) = (p(a)?, p(b)?, p(c)?);
                let d = |u: (i32, i32), v: (i32, i32)| (u.0 - v.0).abs() + (u.1 - v.1).abs();
                Some(d(x, y) < d(x, z))
            }
        }
    }
}

fn adjacent(x: (i32, i32), y: (i32, i32)) -> bool {
    (x.0 - y.0).abs() <= 1 && (x.1 - y.1).abs() <= 1 && x != y
}

/// Cardinal side of neighbour y relative to centre x, if y is a
/// cardinal neighbour; diagonal neighbours have no cardinal side
/// and are governed by NeighbourCount, not AllowedSides.
fn neighbour_side(x: (i32, i32), y: (i32, i32)) -> Option<usize> {
    (0..4).find(|&d| y.0 - x.0 == DIRS[d].1 && y.1 - x.1 == DIRS[d].2)
}

fn between(a: (i32, i32), b: (i32, i32), c: (i32, i32)) -> bool {
    let cross = (b.0 - a.0) * (c.1 - a.1) - (b.1 - a.1) * (c.0 - a.0);
    if cross != 0 || b == a || b == c {
        return false;
    }
    let dot = (b.0 - a.0) * (b.0 - c.0) + (b.1 - a.1) * (b.1 - c.1);
    dot < 0
}

/// Colour law: colour forced by position and symbol class.
/// Interlocked with the shape law: moving a symbol changes its
/// required colour, so neither law can be solved in isolation.
#[derive(Clone, Debug)]
struct ColourLaw {
    kind: usize,
    colours: Vec<char>,
}

impl ColourLaw {
    fn colour(&self, symbol: usize, row: usize, col: usize) -> char {
        let n = self.colours.len();
        let index = match self.kind {
            0 => (row + col) % n,
            1 => (row + symbol) % n,
            2 => (col + symbol) % n,
            3 => (row * 2 + col + symbol) % n,
            _ => (row + col * 2 + symbol * 3) % n,
        };
        self.colours[index]
    }

    fn describe(&self, glyphs: &[char]) -> String {
        let palette: Vec<String> = self.colours.iter().map(|c| c.to_string()).collect();
        let order: Vec<String> = glyphs.iter().map(|g| g.to_string()).collect();
        let formula = match self.kind {
            0 => "(row + column)",
            1 => "(row + symbol index)",
            2 => "(column + symbol index)",
            3 => "(2*row + column + symbol index)",
            _ => "(row + 2*column + 3*symbol index)",
        };
        format!(
            "COLOUR LAW: rows and columns count from 0. Symbol index is the position in this list: {}. The colour of a symbol at (row, column) is palette[{} mod {}], palette = [{}]. Colour letters: R=red G=green B=blue Y=yellow P=purple W=white.",
            order.join(" "),
            formula,
            self.colours.len(),
            palette.join(" ")
        )
    }
}

/// AUDIT ONLY: count placements satisfying every constraint,
/// capped at `cap`, by exact search. This is not the headline
/// uniqueness mechanism (that is propagation from the anchor +
/// spanning skeleton, by construction); it exists so tests can
/// independently audit the certificate.
#[cfg(test)]
fn audit_count_solutions(
    size: usize,
    symbols: usize,
    constraints: &[Constraint],
    cap: usize,
) -> usize {
    fn rec(
        size: usize,
        constraints: &[Constraint],
        pos: &mut Vec<Option<(i32, i32)>>,
        used: &mut HashSet<(i32, i32)>,
        cap: usize,
        found: &mut usize,
    ) {
        if *found >= cap {
            return;
        }
        // MRV: choose the unplaced symbol with fewest legal cells.
        let mut best: Option<(usize, Vec<(i32, i32)>)> = None;
        for i in 0..pos.len() {
            if pos[i].is_some() {
                continue;
            }
            let mut cells = Vec::new();
            for r in 0..size as i32 {
                for c in 0..size as i32 {
                    if used.contains(&(r, c)) {
                        continue;
                    }
                    pos[i] = Some((r, c));
                    let ok = constraints.iter().all(|k| k.check(pos) != Some(false));
                    pos[i] = None;
                    if ok {
                        cells.push((r, c));
                    }
                }
            }
            if cells.is_empty() {
                return;
            }
            if best.as_ref().is_none_or(|(_, b)| cells.len() < b.len()) {
                best = Some((i, cells));
            }
        }
        let Some((symbol, cells)) = best else {
            if constraints.iter().all(|k| k.check(pos) == Some(true)) {
                *found += 1;
            }
            return;
        };
        for cell in cells {
            pos[symbol] = Some(cell);
            used.insert(cell);
            rec(size, constraints, pos, used, cap, found);
            used.remove(&cell);
            pos[symbol] = None;
            if *found >= cap {
                return;
            }
        }
    }
    let mut pos = vec![None; symbols];
    let mut used = HashSet::new();
    let mut found = 0;
    rec(size, constraints, &mut pos, &mut used, cap, &mut found);
    found
}

/// Deterministic propagation certificate: start from the
/// anchor, repeatedly place symbols fixed exactly relative to a
/// placed symbol. Returns the full placement iff every symbol
/// is forced; this is the headline uniqueness proof, by
/// construction, with no search.
fn propagate(
    size: usize,
    symbols: usize,
    constraints: &[Constraint],
) -> Option<Vec<(usize, usize)>> {
    let mut pos: Vec<Option<(i32, i32)>> = vec![None; symbols];
    for c in constraints {
        if let Constraint::Anchor(a, r, col) = *c {
            pos[a] = Some((r as i32, col as i32));
        }
    }
    loop {
        let mut progress = false;
        for c in constraints {
            let (target, base, dr, dc) = match *c {
                Constraint::Relative(a, b, dr, dc) => (a, b, dr, dc),
                Constraint::DirectionDistance(a, b, dir, dist) => {
                    (a, b, DIRS[dir].1 * dist, DIRS[dir].2 * dist)
                }
                _ => continue,
            };
            if pos[target].is_none() {
                if let Some((r, col)) = pos[base] {
                    pos[target] = Some((r + dr, col + dc));
                    progress = true;
                }
            }
        }
        if pos.iter().all(|q| q.is_some()) {
            break;
        }
        if !progress {
            return None;
        }
    }
    let mut out = Vec::with_capacity(symbols);
    for q in pos {
        let (r, c) = q?;
        if r < 0 || c < 0 || r >= size as i32 || c >= size as i32 {
            return None;
        }
        out.push((r as usize, c as usize));
    }
    // Distinct cells: two symbols forced onto one cell would
    // contradict the occupied-cell semantics.
    let mut seen = HashSet::new();
    if out.iter().any(|cell| !seen.insert(*cell)) {
        return None;
    }
    Some(out)
}

/// A generated relational task before rendering.
struct Built {
    size: usize,
    glyphs: Vec<char>,
    positions: Vec<(usize, usize)>,
    constraints: Vec<Constraint>,
    law: ColourLaw,
    certificate: String,
}

/// Hard feasibility ceiling on distinct stated rules for a
/// board/symbol count: every rule kind has finitely many
/// instances (ordered symbol pairs, directions, distances,
/// rows/columns, triples). Small shapes therefore have a real
/// maximum; asking beyond it is a loud error, never silent
/// duplication. This bounds one task's rule list, while the
/// task *space* grows explosively with each added rule choice
/// (see lean/RelationalRules.lean: at least doubling per binary
/// rule choice, 2^k for k choices).
pub fn max_feasible_rules(size: usize, symbols: usize) -> usize {
    let pairs = symbols * symbols.saturating_sub(1);
    let triples = pairs * symbols.saturating_sub(2);
    // anchor + relative/distance/same-row/same-col/row-off/col-off
    // per ordered pair + direction-distance/forbidden per pair
    // and direction + allowed/neighbour per symbol + row/col
    // counts + between/closer triples.
    // The ONLY ceiling is mathematical: distinct rule instances
    // that can exist. No practical/artificial cap on top of it
    // (Mohamed: do not hold the interlocking back).
    symbols
        .saturating_add(pairs.saturating_mul(6))
        .saturating_add(pairs.saturating_mul(32))
        .saturating_add(symbols.saturating_mul(2))
        .saturating_add(size.saturating_mul(2))
        .saturating_add(triples.saturating_mul(2))
}

/// Nonlinear interaction metrics of a rule set: how densely the
/// rules couple symbols (graph edges, cycles, mean degree).
/// Dozens of interacting rules are not dozens of independent
/// facts; cycles are where inference must be joint.
#[derive(Clone, Debug, PartialEq)]
pub struct InteractionMetrics {
    /// Stated rules.
    pub rules: usize,
    /// Distinct rule kinds present.
    pub kinds: usize,
    /// Symbol-pair couplings (graph edges, deduplicated).
    pub edges: usize,
    /// Independent cycles: edges - symbols + components.
    pub cycles: usize,
    /// Mean symbol degree x1000 (integer, exact reporting).
    pub mean_degree_milli: usize,
}

fn interaction_metrics(built: &Built) -> InteractionMetrics {
    let n = built.glyphs.len();
    let mut edges = HashSet::new();
    let mut kinds = HashSet::new();
    for c in &built.constraints {
        kinds.insert(format!("{:?}", std::mem::discriminant(c)));
        let syms: Vec<usize> = match *c {
            Constraint::Anchor(a, _, _)
            | Constraint::AllowedSides(a, _)
            | Constraint::NeighbourCount(a, _) => vec![a],
            Constraint::RowCount(_, _) | Constraint::ColCount(_, _) => Vec::new(),
            Constraint::Between(a, b, cc) | Constraint::Closer(a, b, cc) => vec![a, b, cc],
            Constraint::Relative(a, b, _, _)
            | Constraint::DirectionDistance(a, b, _, _)
            | Constraint::Distance(a, b, _)
            | Constraint::SameRow(a, b)
            | Constraint::SameCol(a, b)
            | Constraint::RowOffset(a, b, _)
            | Constraint::ColOffset(a, b, _)
            | Constraint::ForbiddenSide(a, b, _, _) => vec![a, b],
        };
        for i in 0..syms.len() {
            for j in i + 1..syms.len() {
                edges.insert((syms[i].min(syms[j]), syms[i].max(syms[j])));
            }
        }
    }
    // Components via union-find over coupled symbols.
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    for &(a, b) in &edges {
        let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
        if ra != rb {
            parent[ra] = rb;
        }
    }
    let components = (0..n).filter(|&i| find(&mut parent, i) == i).count();
    let cycles = edges.len() + components - n.min(edges.len() + components);
    InteractionMetrics {
        rules: built.constraints.len(),
        kinds: kinds.len(),
        edges: edges.len(),
        cycles,
        mean_degree_milli: (edges.len() * 2000).checked_div(n).unwrap_or(0),
    }
}

fn build(seed: u64, options: &Options) -> Result<Built, String> {
    let (size, symbols, rule_target) = options.dims();
    if size > MAX_BOARD_SIZE {
        return Err(format!(
            "size {size} exceeds loud safety bound {MAX_BOARD_SIZE} (allocation guard, not a difficulty cap; raise symbols/rules/interlocking instead)"
        ));
    }
    if symbols > size * size {
        return Err("symbols exceed board cells".into());
    }
    let max_rules = max_feasible_rules(size, symbols);
    if rule_target > max_rules {
        return Err(format!(
            "rules {rule_target} exceeds feasible maximum {max_rules} for {size}x{size} board with {symbols} symbols; small shapes have a hard rule limit"
        ));
    }
    let mut rng = PyRandom::new(seed ^ 0x5245_4C41_5449_4F4E);
    // Retry witness layouts deterministically until one can be
    // certified unique with a diverse rule set.
    for attempt in 0..64u64 {
        let mut rng = PyRandom::new(
            seed.wrapping_add(attempt.wrapping_mul(0x9E37_79B9_7F4A_7C15)) ^ 0x5245_4C41_5449_4F4E,
        );
        let mut glyphs: Vec<char> = GLYPHS.to_vec();
        rng.shuffle(&mut glyphs);
        glyphs.truncate(symbols);
        let mut cells: Vec<(usize, usize)> = (0..size)
            .flat_map(|r| (0..size).map(move |c| (r, c)))
            .collect();
        rng.shuffle(&mut cells);
        let positions: Vec<(usize, usize)> = cells[..symbols].to_vec();
        let palette_len = (2 + options.level / 5).min(COLOURS.len());
        let mut palette: Vec<char> = COLOURS.to_vec();
        rng.shuffle(&mut palette);
        palette.truncate(palette_len);
        let law = ColourLaw {
            kind: rng.randbelow(5) as usize,
            colours: palette,
        };
        let mut constraints = derive_constraints(&mut rng, size, &positions, rule_target);
        rng.shuffle(&mut constraints);
        // Uniqueness by construction: deterministic propagation
        // from the anchor through the spanning skeleton must
        // reproduce the witness exactly. No search.
        if propagate(size, symbols, &constraints).as_deref() == Some(positions.as_slice()) {
            return Ok(Built {
                size,
                glyphs,
                positions,
                constraints,
                law,
                certificate: format!(
                    "propagation-certificate attempt={} rules={}",
                    attempt, rule_target
                ),
            });
        }
    }
    let _ = &mut rng;
    Err("could not certify a unique relational task for this seed/level; try another seed or lower level".into())
}

/// Derive diverse true constraints around the anchor + exact-
/// relative spanning skeleton. Uniqueness is by construction:
/// propagation from the anchor forces every placement.
fn derive_constraints(
    rng: &mut PyRandom,
    size: usize,
    positions: &[(usize, usize)],
    rule_target: usize,
) -> Vec<Constraint> {
    let n = positions.len();
    let p = |i: usize| (positions[i].0 as i32, positions[i].1 as i32);
    let mut pool: Vec<Constraint> = Vec::new();
    // Anchor one symbol: breaks translation symmetry.
    let anchor = rng.randbelow(n as u64) as usize;
    let anchor_constraint = Constraint::Anchor(anchor, positions[anchor].0, positions[anchor].1);
    for a in 0..n {
        for b in 0..n {
            if a == b {
                continue;
            }
            let (x, y) = (p(a), p(b));
            let (dr, dc) = (x.0 - y.0, x.1 - y.1);
            pool.push(Constraint::Distance(a, b, dr.abs() + dc.abs()));
            if dr == 0 {
                pool.push(Constraint::SameRow(a, b));
            }
            if dc == 0 {
                pool.push(Constraint::SameCol(a, b));
            }
            pool.push(Constraint::RowOffset(a, b, dr));
            pool.push(Constraint::ColOffset(a, b, dc));
            for (dir, ddr, dcc) in DIRS.iter().enumerate().map(|(i, d)| (i, d.1, d.2)) {
                if ddr != 0 && dr.signum() == ddr && dc == dcc * dr.abs() && dr != 0 {
                    pool.push(Constraint::DirectionDistance(a, b, dir, dr.abs()));
                }
                if ddr == 0 && dc.signum() == dcc && dr == 0 && dc != 0 {
                    pool.push(Constraint::DirectionDistance(a, b, dir, dc.abs()));
                }
                // True forbidden-side facts: b is not on that
                // side of a within 1..=3 cells.
                for dist in 1..=3 {
                    let hit = (1..=dist).any(|k| y.0 - x.0 == ddr * k && y.1 - x.1 == dcc * k);
                    if !hit {
                        pool.push(Constraint::ForbiddenSide(a, b, dir, dist));
                    }
                }
            }
        }
    }
    for a in 0..n {
        let mut mask = 0u8;
        for b in 0..n {
            if b != a {
                if let Some(d) = neighbour_side(p(a), p(b)) {
                    mask |= 1 << d;
                }
            }
        }
        // Allowed sides = exactly the sides actually used, or a
        // superset missing at least one side when possible: the
        // Mohamed form "accepts from three sides, forbidden
        // below" is mask with three bits.
        if mask != 0b1111 {
            pool.push(Constraint::AllowedSides(a, mask));
        }
        let neighbours = (0..n).filter(|&b| b != a && adjacent(p(a), p(b))).count();
        pool.push(Constraint::NeighbourCount(a, neighbours));
    }
    for r in 0..size {
        pool.push(Constraint::RowCount(
            r,
            positions.iter().filter(|q| q.0 == r).count(),
        ));
    }
    for c in 0..size {
        pool.push(Constraint::ColCount(
            c,
            positions.iter().filter(|q| q.1 == c).count(),
        ));
    }
    for a in 0..n {
        for b in 0..n {
            for c in 0..n {
                if a != b && b != c && a != c {
                    if between(p(a), p(b), p(c)) {
                        pool.push(Constraint::Between(a, b, c));
                    }
                    let d = |u: (i32, i32), v: (i32, i32)| (u.0 - v.0).abs() + (u.1 - v.1).abs();
                    if d(p(a), p(b)) < d(p(a), p(c)) {
                        pool.push(Constraint::Closer(a, b, c));
                    }
                }
            }
        }
    }
    rng.shuffle(&mut pool);
    // Certificate skeleton: anchor + a random exact-relative
    // spanning tree. This makes uniqueness provable by
    // propagation (lean/RelationalRules.lean) and needs no search; the diverse weak rules around it are what
    // force interacting inference rather than copying.
    let mut chosen: Vec<Constraint> = vec![anchor_constraint];
    let mut order: Vec<usize> = (0..n).filter(|&i| i != anchor).collect();
    rng.shuffle(&mut order);
    let mut placed = vec![anchor];
    for b in order {
        let parent = placed[rng.randbelow(placed.len() as u64) as usize];
        chosen.push(Constraint::Relative(
            b,
            parent,
            p(b).0 - p(parent).0,
            p(b).1 - p(parent).1,
        ));
        placed.push(b);
    }
    let kind = |c: &Constraint| std::mem::discriminant(c);
    let mut kinds_seen: Vec<_> = chosen.iter().map(kind).collect();
    for candidate in pool.iter() {
        if chosen.len() >= rule_target {
            break;
        }
        if !kinds_seen.contains(&kind(candidate)) && !chosen.contains(candidate) {
            kinds_seen.push(kind(candidate));
            chosen.push(candidate.clone());
        }
    }
    for candidate in pool.iter() {
        if chosen.len() >= rule_target {
            break;
        }
        if !chosen.contains(candidate) {
            chosen.push(candidate.clone());
        }
    }
    chosen
}

impl Built {
    fn token(&self, symbol: usize) -> String {
        let (r, c) = self.positions[symbol];
        format!("{}{}", self.law.colour(symbol, r, c), self.glyphs[symbol])
    }

    fn board(&self) -> String {
        let mut grid = vec![vec!["..".to_string(); self.size]; self.size];
        for (symbol, &(r, c)) in self.positions.iter().enumerate() {
            grid[r][c] = self.token(symbol);
        }
        grid.iter()
            .map(|row| row.join(" "))
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn plan(&self) -> String {
        self.positions
            .iter()
            .enumerate()
            .map(|(symbol, &(r, c))| format!("{} {} {}", self.glyphs[symbol], r + 1, c + 1))
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// A board violating at least one rule, for repair mode:
    /// swap two occupied cells deterministically.
    fn violating_board(&self) -> String {
        let mut positions = self.positions.clone();
        if positions.len() >= 2 {
            positions.swap(0, 1);
        }
        let mut grid = vec![vec!["..".to_string(); self.size]; self.size];
        for (symbol, &(r, c)) in positions.iter().enumerate() {
            grid[r][c] = format!("{}{}", self.law.colour(symbol, r, c), self.glyphs[symbol]);
        }
        grid.iter()
            .map(|row| row.join(" "))
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn rules_text(&self) -> String {
        self.constraints
            .iter()
            .enumerate()
            .map(|(i, c)| format!("{}. {}", i + 1, c.describe(&self.glyphs)))
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn prompt(&self, mode: &str) -> String {
        let symbols: Vec<String> = self.glyphs.iter().map(|g| g.to_string()).collect();
        let head = format!(
            "RELATIONAL RULES TASK. Board {}x{} (rows and columns numbered from 1 in the rules). Exactly {} occupied cells, one per symbol: {}. Every other cell is empty (..). Each occupied cell is written as colour letter + symbol, e.g. R+. The rules below were generated for this task only; they all hold at once, and exactly one board satisfies every rule together with the colour law.\n{}\nSHAPE LAW (all rules must hold):\n{}",
            self.size,
            self.size,
            self.glyphs.len(),
            symbols.join(" "),
            self.law.describe(&self.glyphs),
            self.rules_text()
        );
        match mode {
            "plan" => format!(
                "{head}\nReply with the placement plan only: one line per symbol, 'symbol row column' (1-based), in any order. No board, no explanation."
            ),
            "plan-board" => format!(
                "{head}\nReply first with the placement plan (one line per symbol, 'symbol row column', 1-based), then a line containing only BOARD, then the board: {} lines, cells separated by single spaces, .. for empty. No explanation.",
                self.size
            ),
            "oracle-plan" => format!(
                "{head}\nA verified placement plan is given:\n{}\nReply with the board only: {} lines, cells separated by single spaces, .. for empty, colour from the colour law. No explanation.",
                self.plan(),
                self.size
            ),
            "repair" => format!(
                "{head}\nThis candidate board violates at least one rule:\n{}\nReply with the corrected board only: {} lines, cells separated by single spaces, .. for empty. No explanation.",
                self.violating_board(),
                self.size
            ),
            _ => format!(
                "{head}\nReply with the board only: {} lines, cells separated by single spaces, .. for empty. No explanation.",
                self.size
            ),
        }
    }

    fn ideal(&self, mode: &str) -> String {
        match mode {
            "plan" => self.plan(),
            "plan-board" => format!("{}\nBOARD\n{}", self.plan(), self.board()),
            _ => self.board(),
        }
    }
}

/// Parse a board answer into symbol placements + colours.
/// Returns None on any form defect.
type Placement = Vec<Option<(i32, i32)>>;

fn parse_board(answer: &str, built: &Built) -> Option<(Placement, Vec<Option<char>>)> {
    let lines: Vec<&str> = answer.trim().lines().collect();
    if lines.len() != built.size {
        return None;
    }
    let mut pos = vec![None; built.glyphs.len()];
    let mut colours = vec![None; built.glyphs.len()];
    for (r, line) in lines.iter().enumerate() {
        let cells: Vec<&str> = line.split_whitespace().collect();
        if cells.len() != built.size {
            return None;
        }
        for (c, cell) in cells.iter().enumerate() {
            if *cell == ".." {
                continue;
            }
            let mut chars = cell.chars();
            let (colour, glyph) = (chars.next()?, chars.next()?);
            if chars.next().is_some() {
                return None;
            }
            let symbol = built.glyphs.iter().position(|g| *g == glyph)?;
            if pos[symbol].is_some() || !COLOURS.contains(&colour) {
                return None;
            }
            pos[symbol] = Some((r as i32, c as i32));
            colours[symbol] = Some(colour);
        }
    }
    if pos.iter().any(|q| q.is_none()) {
        return None;
    }
    Some((pos, colours))
}

fn parse_plan(answer: &str, built: &Built) -> Option<Vec<Option<(i32, i32)>>> {
    let mut pos = vec![None; built.glyphs.len()];
    for line in answer.trim().lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() != 3 {
            return None;
        }
        let glyph = parts[0].chars().next()?;
        let symbol = built.glyphs.iter().position(|g| *g == glyph)?;
        let row: i32 = parts[1].parse().ok()?;
        let col: i32 = parts[2].parse().ok()?;
        if !(1..=built.size as i32).contains(&row) || !(1..=built.size as i32).contains(&col) {
            return None;
        }
        if pos[symbol].is_some() {
            return None;
        }
        pos[symbol] = Some((row - 1, col - 1));
    }
    if pos.iter().any(|q| q.is_none()) {
        return None;
    }
    Some(pos)
}

/// Violation report for a placement: which stated rules break.
fn violations(
    built_glyphs: &[char],
    constraints_text: &[String],
    pos: &[Option<(i32, i32)>],
    constraints: &[Constraint],
) -> Vec<String> {
    let _ = (built_glyphs, constraints_text);
    constraints
        .iter()
        .filter(|c| c.check(pos) == Some(false))
        .map(|c| c.describe(built_glyphs))
        .collect()
}

/// Plan/execution diagnosis, separate from the headline verdict.
#[derive(Clone, Debug, PartialEq)]
pub struct Diagnosis {
    /// Plan satisfies every shape rule.
    pub plan_valid: bool,
    /// Board matches the plan placement exactly.
    pub board_matches_plan: bool,
    /// Board satisfies shape rules and colour law.
    pub board_valid: bool,
    /// Diagnostic class naming the bottleneck.
    pub classification: String,
    /// Rules the plan violates.
    pub plan_violations: Vec<String>,
    /// Rules the board violates.
    pub board_violations: Vec<String>,
}

/// Diagnose a plan+board pair for a generated task. Rebuilds the
/// task from seed+params, so diagnosis needs no stored state.
pub fn diagnose(
    seed: u64,
    params: &ExtensionParams,
    plan: &str,
    board: &str,
) -> Result<Diagnosis, String> {
    let options = Options::parse(params)?;
    let built = build(seed, &options)?;
    let plan_pos = parse_plan(plan, &built);
    let board_parsed = parse_board(board, &built);
    let plan_violations = plan_pos
        .as_ref()
        .map(|pos| violations(&built.glyphs, &[], pos, &built.constraints))
        .unwrap_or_default();
    let board_violations = board_parsed
        .as_ref()
        .map(|(pos, _)| violations(&built.glyphs, &[], pos, &built.constraints))
        .unwrap_or_default();
    let plan_valid = plan_pos.is_some() && plan_violations.is_empty();
    let board_valid = board.trim() == built.board();
    let board_matches_plan = match (&plan_pos, &board_parsed) {
        (Some(a), Some((b, _))) => a == b,
        _ => false,
    };
    let classification = if plan_valid && board_valid {
        "plan_and_execution_correct"
    } else if plan_valid && !board_matches_plan {
        "plan_correct_execution_failed"
    } else if !plan_valid && board_valid {
        "board_correct_plan_invalid"
    } else if plan_pos.is_none() {
        "plan_unparseable"
    } else {
        "plan_inference_failed"
    }
    .to_string();
    Ok(Diagnosis {
        plan_valid,
        board_matches_plan,
        board_valid,
        classification,
        plan_violations,
        board_violations,
    })
}

/// Adversarial weakness-hunting plan (Mohamed, 2026-12-18,
/// general direction): the engine itself raises difficulty,
/// searches seeds manually or automatically, and targets the
/// diagnosed flaw until the model fails or the bounded attack
/// budget is exhausted. Fairness: fresh seeds only, the ideal
/// never enters the prompt, budget is explicit and bounded,
/// and a successful attack is bounded failure evidence — it
/// proves the model failed these certified tasks, not that it
/// is absolutely weaker than the engine in all intelligence
/// (refuted in lean/RelationalRules.lean).
#[derive(Clone, Debug, PartialEq)]
pub struct HuntPlan {
    /// Attempts consumed (outcomes supplied).
    pub attempts: usize,
    /// Failures observed.
    pub failures: usize,
    /// First failing seed, if the flaw was caught.
    pub flaw_seed: Option<u64>,
    /// Next seed to try (auto search) or the flaw seed.
    pub next_seed: u64,
    /// Escalated/targeted parameters for the next task.
    pub next_params: ExtensionParams,
    /// flaw_found | continue | budget_exhausted_all_pass
    pub status: String,
}

/// Plan the next attack step. `outcomes` is one char per past
/// attempt ('1' pass, '0' fail) at seeds seed_start..; `flaw`
/// is the diagnosed axis: plan|execution|colour|form|unknown.
/// Manual control: caller fixes seed_start, budget and any
/// base params (level/size/symbols/rules/mode); auto control:
/// level/rules escalate per pass and mode retargets the flaw.
pub fn hunt_plan(
    seed_start: u64,
    budget: usize,
    base_params: &ExtensionParams,
    outcomes: &str,
    flaw: &str,
) -> Result<HuntPlan, String> {
    if budget == 0 || budget > 1000 {
        return Err("hunt budget must be in 1..=1000".into());
    }
    if outcomes.len() > budget {
        return Err("outcomes exceed hunt budget".into());
    }
    if !outcomes.chars().all(|c| c == '0' || c == '1') {
        return Err("outcomes must be 0/1 characters".into());
    }
    if !matches!(flaw, "plan" | "execution" | "colour" | "form" | "unknown") {
        return Err(format!(
            "unknown flaw {flaw:?} (expected plan|execution|colour|form|unknown)"
        ));
    }
    let base = Options::parse(base_params)?;
    let attempts = outcomes.len();
    let failures = outcomes.chars().filter(|c| *c == '0').count();
    let flaw_seed = outcomes
        .chars()
        .position(|c| c == '0')
        .map(|i| seed_start + i as u64);
    let passes = attempts - failures;
    // Escalate difficulty with every pass; retarget the flaw.
    let level = base.level.saturating_add(passes);
    let mut next_params: ExtensionParams = base_params
        .iter()
        .filter(|(k, _)| k != "level" && k != "mode" && k != "rules")
        .cloned()
        .collect();
    next_params.push(("level".into(), level.to_string()));
    let mode = match flaw {
        "plan" => "plan-board",
        "execution" => "oracle-plan",
        "colour" => "board",
        "form" => "plan",
        _ => base.mode.as_str(),
    };
    next_params.push(("mode".into(), mode.to_string()));
    if flaw == "plan" || flaw == "unknown" {
        let (_, _, base_rules) = base.dims();
        next_params.push((
            "rules".into(),
            base_rules.saturating_add(2 * passes).to_string(),
        ));
    }
    // Validate the escalated parameter set is feasible.
    let _ = Options::parse(&next_params)?;
    let status = if flaw_seed.is_some() {
        "flaw_found"
    } else if attempts >= budget {
        "budget_exhausted_all_pass"
    } else {
        "continue"
    }
    .to_string();
    Ok(HuntPlan {
        attempts,
        failures,
        flaw_seed,
        next_seed: flaw_seed.unwrap_or(seed_start + attempts as u64),
        next_params,
        status,
    })
}

/// Inference-breaking test (Mohamed, 2026-12-18): 50 questions
/// by default, target zero — find the smallest area / least
/// complexity at which the model's inference breaks (sustained
/// zero), then reverse-engineer an intelligence score from that
/// threshold. Manual control: count, level range, mode, seed;
/// auto control: adaptive allocation concentrates questions
/// near the suspected threshold (binary-search staircase).
/// The score is a threshold index inside this engine, not a
/// proof of general intelligence (refuted identification in
/// lean/RelationalRules.lean).
#[derive(Clone, Debug, PartialEq)]
pub struct BreakReport {
    /// Questions attempted.
    pub attempted: usize,
    /// Passes observed.
    pub passes: usize,
    /// Smallest level with sustained zero at/above it, if found.
    pub breaking_level: Option<usize>,
    /// Highest level with at least one pass, if any.
    pub last_pass_level: Option<usize>,
    /// Reverse-engineered threshold score in \[0,100\]:
    /// breaking level mapped linearly over the 0..=20 ladder,
    /// reported with its uncertainty interval below.
    pub threshold_score: f64,
    /// Uncertainty interval \[low, high\] for the score: between
    /// last-pass level and breaking level.
    pub score_interval: (f64, f64),
    /// broken | not_broken_within_range | breaks_at_floor
    pub status: String,
}

/// Allocate `count` questions over levels lo..=hi, concentrated
/// by adaptive staircase: equal base allocation, remainder to
/// middle levels where thresholds are likeliest. Deterministic.
pub fn break_allocation(count: usize, lo: usize, hi: usize) -> Vec<usize> {
    if count == 0 || lo > hi {
        return Vec::new();
    }
    let levels: Vec<usize> = (lo..=hi).collect();
    let mut out = Vec::with_capacity(count);
    // Round-robin from the middle outward: adaptive focus.
    let mid = levels.len() / 2;
    let mut order: Vec<usize> = Vec::new();
    for d in 0..levels.len() {
        if mid + d < levels.len() {
            order.push(levels[mid + d]);
        }
        if d > 0 && mid >= d {
            order.push(levels[mid - d]);
        }
    }
    while out.len() < count {
        for &level in &order {
            if out.len() >= count {
                break;
            }
            out.push(level);
        }
    }
    out.sort_unstable();
    out
}

/// Analyse (level, passed) results: breaking threshold is the
/// smallest level L such that every attempt at level >= L
/// failed and at least one attempt was made at L. Score is
/// reverse-engineered from the threshold with an interval.
pub fn break_report(results: &[(usize, bool)]) -> BreakReport {
    let attempted = results.len();
    let passes = results.iter().filter(|(_, p)| *p).count();
    let last_pass_level = results.iter().filter(|(_, p)| *p).map(|(l, _)| *l).max();
    let mut levels: Vec<usize> = results.iter().map(|(l, _)| *l).collect();
    levels.sort_unstable();
    levels.dedup();
    let breaking_level = levels.iter().copied().find(|&l| {
        results.iter().any(|(x, _)| *x == l)
            && results.iter().filter(|(x, _)| *x >= l).all(|(_, p)| !p)
    });
    let score_of = |level: usize| (level * 5) as f64;
    let (threshold_score, score_interval, status) = match (breaking_level, last_pass_level) {
        (Some(b), Some(last)) if last < b => (
            score_of(b),
            (score_of(last), score_of(b)),
            "broken".to_string(),
        ),
        (Some(b), None) => (
            score_of(b),
            (0.0, score_of(b)),
            "breaks_at_floor".to_string(),
        ),
        (Some(b), Some(_)) => (
            score_of(b),
            (score_of(b), score_of(b)),
            "broken".to_string(),
        ),
        (None, _) => (
            100.0,
            (last_pass_level.map(score_of).unwrap_or(0.0), 100.0),
            "not_broken_within_range".to_string(),
        ),
    };
    BreakReport {
        attempted,
        passes,
        breaking_level,
        last_pass_level,
        threshold_score,
        score_interval,
        status,
    }
}

/// The relational-rules extension.
pub struct RelationalRules;

impl TaskExtension for RelationalRules {
    fn name(&self) -> &str {
        "relational-rules"
    }

    fn description(&self) -> &str {
        "dynamic per-seed relational rules between symbols (direction/distance/allowed+forbidden sides/counts/betweenness) interlocked with a colour law; one propagation-certified unique board"
    }

    fn uniqueness_obligation(&self) -> &str {
        "constructive witness-first generation: question and solution produced simultaneously; anchor + exact-relative spanning skeleton certifies uniqueness by deterministic propagation (no brute-force search in generation; exact counting is audit-only in tests), and the colour law forces every cell colour from position+symbol, so exactly one board scores verdict 1 (lean/RelationalRules.lean)"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = Options::parse(params)?;
        let built = build(seed, &options)?;
        let kinds: HashSet<String> = built
            .constraints
            .iter()
            .map(|c| format!("{:?}", std::mem::discriminant(c)))
            .collect();
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.to_vec(),
            prompt: built.prompt(&options.mode),
            ideal: built.ideal(&options.mode),
            unique: true,
            metadata: vec![
                ("track".into(), "relational-rules".into()),
                ("mode".into(), options.mode.clone()),
                ("level".into(), options.level.to_string()),
                ("size".into(), built.size.to_string()),
                ("symbols".into(), built.glyphs.len().to_string()),
                ("rules".into(), built.constraints.len().to_string()),
                ("rule_kinds".into(), kinds.len().to_string()),
                (
                    "interaction_edges".into(),
                    interaction_metrics(&built).edges.to_string(),
                ),
                (
                    "interaction_cycles".into(),
                    interaction_metrics(&built).cycles.to_string(),
                ),
                (
                    "mean_degree_milli".into(),
                    interaction_metrics(&built).mean_degree_milli.to_string(),
                ),
                (
                    "max_feasible_rules".into(),
                    max_feasible_rules(built.size, built.glyphs.len()).to_string(),
                ),
                ("certificate".into(), built.certificate.clone()),
                ("plan".into(), built.plan().replace('\n', "; ")),
            ],
        })
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let options = Options::parse(&task.params)?;
        let built = build(task.seed, &options)?;
        let exact = answer.trim() == task.ideal.trim();
        // Content: placement correctness; form: exact rendering.
        let (content, classification) = match options.mode.as_str() {
            "plan" => match parse_plan(answer, &built) {
                Some(pos) => {
                    let right = pos
                        .iter()
                        .enumerate()
                        .filter(|(i, q)| {
                            q.is_some_and(|y| {
                                y == (built.positions[*i].0 as i32, built.positions[*i].1 as i32)
                            })
                        })
                        .count();
                    let frac = right as f64 / built.glyphs.len() as f64;
                    let broken = violations(&built.glyphs, &[], &pos, &built.constraints).len();
                    (
                        frac,
                        if exact {
                            "exact"
                        } else if broken == 0 {
                            "valid_plan_wrong_order_or_form"
                        } else {
                            "plan_violates_rules"
                        },
                    )
                }
                None => (0.0, "malformed_plan"),
            },
            "plan-board" => {
                let mut parts = answer.splitn(2, "\nBOARD\n");
                let plan = parts.next().unwrap_or("");
                let board = parts.next().unwrap_or("");
                match diagnose(task.seed, &task.params, plan, board) {
                    Ok(d) => {
                        let frac = if d.board_valid {
                            1.0
                        } else if d.plan_valid {
                            0.5
                        } else {
                            0.0
                        };
                        (
                            frac,
                            match d.classification.as_str() {
                                "plan_and_execution_correct" => "plan_and_execution_correct",
                                "plan_correct_execution_failed" => "plan_correct_execution_failed",
                                "board_correct_plan_invalid" => "board_correct_plan_invalid",
                                "plan_unparseable" => "plan_unparseable",
                                _ => "plan_inference_failed",
                            },
                        )
                    }
                    Err(_) => (0.0, "malformed"),
                }
            }
            _ => match parse_board(answer, &built) {
                Some((pos, colours)) => {
                    let right_pos = pos
                        .iter()
                        .enumerate()
                        .filter(|(i, q)| {
                            q.is_some_and(|y| {
                                y == (built.positions[*i].0 as i32, built.positions[*i].1 as i32)
                            })
                        })
                        .count();
                    let right_colour = colours
                        .iter()
                        .enumerate()
                        .filter(|(i, c)| {
                            c.is_some_and(|colour| {
                                let (r, col) = built.positions[*i];
                                colour == built.law.colour(*i, r, col)
                            })
                        })
                        .count();
                    let n = built.glyphs.len() as f64;
                    let frac = (right_pos + right_colour) as f64 / (2.0 * n);
                    let broken = violations(&built.glyphs, &[], &pos, &built.constraints).len();
                    (
                        frac,
                        if exact {
                            "exact"
                        } else if right_pos as f64 == n && right_colour as f64 != n {
                            "right_shape_wrong_colour"
                        } else if broken > 0 {
                            "board_violates_rules"
                        } else {
                            "wrong_board"
                        },
                    )
                }
                None => (0.0, "malformed_board"),
            },
        };
        Ok(ExtensionScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: content,
            form_score: if exact { 1.0 } else { content.min(0.99) },
            classification: classification.to_string(),
            decoded_answer: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;

    fn params(pairs: &[(&str, &str)]) -> ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn ideal_passes_and_mutations_fail_across_levels() {
        for level in [0usize, 4, 8, 12, 16, 20] {
            for seed in [1u64, 7, 42] {
                let task = RelationalRules
                    .generate(seed, &params(&[("level", &level.to_string())]))
                    .unwrap();
                assert!(task.unique);
                let score = RelationalRules.score(&task, &task.ideal).unwrap();
                assert_eq!(score.verdict, 1.0, "level {level} seed {seed}");
                let mutated = task.ideal.replacen("..", "R+", 1);
                if mutated != task.ideal {
                    assert_eq!(RelationalRules.score(&task, &mutated).unwrap().verdict, 0.0);
                }
            }
        }
    }

    #[test]
    fn propagation_certificate_and_audit_agree() {
        // Rebuild internals and recount: exactly one placement.
        for seed in 0..12u64 {
            let options = Options::parse(&params(&[("level", "10")])).unwrap();
            let built = build(seed, &options).unwrap();
            // Headline certificate: propagation, no search.
            assert_eq!(
                propagate(built.size, built.glyphs.len(), &built.constraints).as_deref(),
                Some(built.positions.as_slice()),
                "seed {seed}"
            );
            // Audit only: exact counting agrees.
            assert_eq!(
                audit_count_solutions(built.size, built.glyphs.len(), &built.constraints, 2),
                1,
                "seed {seed}"
            );
            // Witness satisfies every stated rule.
            let pos: Vec<Option<(i32, i32)>> = built
                .positions
                .iter()
                .map(|&(r, c)| Some((r as i32, c as i32)))
                .collect();
            assert!(built
                .constraints
                .iter()
                .all(|c| c.check(&pos) == Some(true)));
        }
    }

    #[test]
    fn rules_are_dynamic_and_diverse() {
        let a = RelationalRules
            .generate(11, &params(&[("level", "12")]))
            .unwrap();
        let b = RelationalRules
            .generate(12, &params(&[("level", "12")]))
            .unwrap();
        assert_ne!(a.prompt, b.prompt);
        let kinds: usize = a.meta("rule_kinds").unwrap().parse().unwrap();
        assert!(kinds >= 5, "rule kinds {kinds}");
        assert!(a.prompt.contains("COLOUR LAW"));
        assert!(a.prompt.contains("SHAPE LAW"));
    }

    #[test]
    fn modes_separate_plan_from_execution() {
        for mode in ["plan", "plan-board", "oracle-plan", "repair"] {
            let task = RelationalRules
                .generate(5, &params(&[("level", "8"), ("mode", mode)]))
                .unwrap();
            assert_eq!(
                RelationalRules.score(&task, &task.ideal).unwrap().verdict,
                1.0,
                "{mode}"
            );
        }
        let task = RelationalRules
            .generate(5, &params(&[("level", "8"), ("mode", "plan-board")]))
            .unwrap();
        let (plan, board) = task.ideal.split_once("\nBOARD\n").unwrap();
        let good = diagnose(5, &task.params, plan, board).unwrap();
        assert_eq!(good.classification, "plan_and_execution_correct");
        let bad_board = board.replacen("..", "R+", 1);
        let exec_fail = diagnose(5, &task.params, plan, &bad_board).unwrap();
        assert!(exec_fail.plan_valid);
        assert!(!exec_fail.board_valid);
    }

    #[test]
    fn registry_validates_relational_rules() {
        let registry = Registry::with_builtins();
        let report = registry.validate("relational-rules", 100, 6).unwrap();
        assert!(report.valid, "{:?}", report.violations);
    }

    #[test]
    fn rule_count_control_and_feasibility_limit() {
        let task = RelationalRules
            .generate(3, &params(&[("level", "8"), ("rules", "25")]))
            .unwrap();
        let rules: usize = task.meta("rules").unwrap().parse().unwrap();
        assert!(rules >= 25);
        // Small shape, absurd rule demand: loud error.
        assert!(RelationalRules
            .generate(
                3,
                &params(&[("size", "4"), ("symbols", "3"), ("rules", "100000")])
            )
            .is_err());
        assert!(max_feasible_rules(4, 3) < max_feasible_rules(9, 10));
        assert!(max_feasible_rules(9, 10) < max_feasible_rules(15, 18));
    }

    #[test]
    fn interaction_metrics_show_nonlinear_coupling() {
        let options = Options::parse(&params(&[("level", "16")])).unwrap();
        let built = build(9, &options).unwrap();
        let m = interaction_metrics(&built);
        assert!(m.rules >= 30, "{m:?}");
        assert!(m.kinds >= 5, "{m:?}");
        assert!(m.edges >= built.glyphs.len(), "{m:?}");
        assert!(m.cycles >= 1, "{m:?}");
    }

    #[test]
    fn hunt_escalates_targets_and_bounds() {
        let plan = hunt_plan(100, 10, &params(&[("level", "8")]), "111", "plan").unwrap();
        assert_eq!(plan.status, "continue");
        assert_eq!(plan.next_seed, 103);
        assert!(plan.next_params.contains(&("level".into(), "11".into())));
        assert!(plan
            .next_params
            .contains(&("mode".into(), "plan-board".into())));
        let caught = hunt_plan(100, 10, &params(&[("level", "8")]), "110", "execution").unwrap();
        assert_eq!(caught.status, "flaw_found");
        assert_eq!(caught.flaw_seed, Some(102));
        assert!(caught
            .next_params
            .contains(&("mode".into(), "oracle-plan".into())));
        let exhausted = hunt_plan(7, 3, &params(&[]), "111", "unknown").unwrap();
        assert_eq!(exhausted.status, "budget_exhausted_all_pass");
        assert!(hunt_plan(7, 0, &params(&[]), "", "unknown").is_err());
        assert!(hunt_plan(7, 3, &params(&[]), "1111", "unknown").is_err());
        assert!(hunt_plan(7, 3, &params(&[]), "1x", "unknown").is_err());
    }

    #[test]
    fn break_test_finds_smallest_zero_threshold_and_scores_it() {
        // 50 questions: pass up to level 9, zero from 10 up.
        let allocation = break_allocation(50, 0, 20);
        assert_eq!(allocation.len(), 50);
        let results: Vec<(usize, bool)> = allocation.iter().map(|&l| (l, l <= 9)).collect();
        let report = break_report(&results);
        assert_eq!(report.attempted, 50);
        assert_eq!(report.breaking_level, Some(10));
        assert_eq!(report.last_pass_level, Some(9));
        assert_eq!(report.threshold_score, 50.0);
        assert_eq!(report.score_interval, (45.0, 50.0));
        assert_eq!(report.status, "broken");
        // Never breaks: score ceiling, honest status.
        let strong: Vec<(usize, bool)> = allocation.iter().map(|&l| (l, true)).collect();
        assert_eq!(break_report(&strong).status, "not_broken_within_range");
        // Breaks at floor.
        let weak: Vec<(usize, bool)> = allocation.iter().map(|&l| (l, false)).collect();
        let weak_report = break_report(&weak);
        assert_eq!(weak_report.breaking_level, Some(0));
        assert_eq!(weak_report.status, "breaks_at_floor");
        // Non-monotone noise: a stray pass above zero region
        // moves the sustained-zero threshold above it.
        let mut noisy = results.clone();
        noisy.push((15, true));
        assert_eq!(break_report(&noisy).breaking_level, Some(16));
    }

    #[test]
    fn invalid_params_are_loud() {
        // No artificial level cap: 99 is valid now; only the
        // loud safety bound speaks.
        assert!(RelationalRules
            .generate(
                1,
                &params(&[("level", "40"), ("size", "20"), ("symbols", "30")])
            )
            .is_ok());
        assert!(RelationalRules
            .generate(1, &params(&[("level", "1000001")]))
            .is_err());
        assert!(RelationalRules
            .generate(1, &params(&[("mode", "nope")]))
            .is_err());
        assert!(RelationalRules
            .generate(1, &params(&[("bogus", "1")]))
            .is_err());
    }
}
