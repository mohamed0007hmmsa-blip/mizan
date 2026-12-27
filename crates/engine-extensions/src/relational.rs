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
//! Correspondence audit (vs `lean/RelationalRules.lean`): the
//! Lean file proves the abstract certificate — one anchor plus
//! spanning exact-relative steps determine every position
//! (`certified_full_unique`), and a colour law then determines
//! colours; it explicitly does NOT prove that this generator's
//! richer rule language (counts, betweenness, closer-than,
//! allowed/forbidden sides, row/column offsets, diagonal
//! direction-distance) coincides with the Lean constraint
//! language, nor existence for any generated rule set. Extra
//! stated rules only shrink the solution set, so uniqueness
//! still follows from the certificate; existence is the
//! witness. `verify_correspondence` below closes the executable
//! gap before `unique: true` is ever emitted: it re-derives the
//! placement from the stated anchor + exact steps by graph
//! reachability (a separate path from construction), checks
//! every stated rule with an independently written evaluator,
//! and fails loudly on any mismatch. It is a checker, not a
//! proof of the Rust binary; the Lean theorems remain the
//! abstract guarantee and this bounds the correspondence.
//!
//! Modes separate plan inference from execution:
//! `board` (rules -> board), `plan` (rules -> placement plan),
//! `plan-board` (plan lines, then board), `oracle-plan`
//! (verified plan given -> render board), and `repair`
//! (violating board given -> corrected board). Diagnostics are
//! reported separately and never change the headline verdict:
//! verdict 1 iff the answer is exactly the unique ideal.
//! Content and form are separate scores (see
//! `score_board_recovery`): content credits recoverable
//! position+colour even in a malformed rendering, with a
//! duplicate-occurrence cost that bounds hedging/spam; form
//! measures rendering shape/token validity only, so a
//! well-formed wrong board has form 1 and low content.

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
        // Panic-safe: describe is also used in checker error
        // messages for malformed rules.
        let g = |i: usize| glyphs.get(i).copied().unwrap_or('?');
        let dir_name = |dir: usize| DIRS.get(dir).map(|d| d.0).unwrap_or("unknown direction");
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
                dir_name(dir),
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
                if dr < 0 {
                    "above"
                } else if dr > 0 {
                    "below"
                } else {
                    "level with"
                },
                g(b)
            ),
            Constraint::ColOffset(a, b, dc) => format!(
                "{} is {} column(s) {} {}",
                g(a),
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
            Constraint::ForbiddenSide(a, b, dir, dist) => format!(
                "{} must NOT lie on the exact ray {} {} at any distance from 1 to {} cell(s) (same line only; cells off that ray are not governed by this rule)",
                g(b),
                dir_name(dir),
                g(a),
                dist
            ),
            Constraint::AllowedSides(a, mask) => {
                let sides: Vec<&str> = (0..4)
                    .filter(|d| mask & (1 << d) != 0)
                    .map(|d| DIRS[d].0)
                    .collect();
                if sides.is_empty() {
                    format!(
                    "{} has no occupied cardinal neighbour (diagonal neighbours are not governed by this rule)",
                    g(a)
                )
                } else {
                    format!(
                        "every occupied cardinal neighbour of {} is on an allowed side: {} (diagonal neighbours are not governed by this rule)",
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

/// Stable small index per rule kind (avoids formatting
/// discriminants for kind counting / diversity selection).
fn constraint_kind_index(c: &Constraint) -> usize {
    match c {
        Constraint::Anchor(..) => 0,
        Constraint::Relative(..) => 1,
        Constraint::DirectionDistance(..) => 2,
        Constraint::Distance(..) => 3,
        Constraint::SameRow(..) => 4,
        Constraint::SameCol(..) => 5,
        Constraint::RowOffset(..) => 6,
        Constraint::ColOffset(..) => 7,
        Constraint::ForbiddenSide(..) => 8,
        Constraint::AllowedSides(..) => 9,
        Constraint::NeighbourCount(..) => 10,
        Constraint::RowCount(..) => 11,
        Constraint::ColCount(..) => 12,
        Constraint::Between(..) => 13,
        Constraint::Closer(..) => 14,
    }
}

/// Number of distinct rule kinds in the language above.
const RULE_KINDS: usize = 15;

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
            "COLOUR LAW: rows and columns count from 0. Symbol index counts from 0 in this list: {}. The colour of a symbol at (row, column) is palette[{} mod {}], palette = [{}], with palette indices counting from 0. Use exactly these palette letters as the colour letter of each occupied cell.",
            order.join(" "),
            formula,
            self.colours.len(),
            palette.join(" ")
        )
    }
}

/// Node budget for one exact multiplicity audit count
/// (next33 red/blue). Exhaustion is an explicit refusal
/// ([`crate::drawing_anticheat::CountOutcome::OverBudget`]),
/// never a certified guarantee.
pub const MULTIPLICITY_NODE_BUDGET: u64 = 5_000;

/// Count placements satisfying every constraint, capped at
/// `cap`, by exact MRV search under a node budget. Returns
/// the outcome and nodes consumed. This is not the headline
/// uniqueness mechanism (that is propagation from the anchor +
/// spanning skeleton, by construction); it is the anti-cheat
/// multiplicity audit: how many completions remain when part
/// of the prompt is ignored.
fn count_solutions_budgeted(
    size: usize,
    symbols: usize,
    constraints: &[Constraint],
    cap: usize,
    budget: u64,
) -> (crate::drawing_anticheat::CountOutcome, u64) {
    #[allow(clippy::too_many_arguments)] // recursive CSP counter state
    fn rec(
        size: usize,
        constraints: &[Constraint],
        pos: &mut Vec<Option<(i32, i32)>>,
        used: &mut HashSet<(i32, i32)>,
        cap: usize,
        found: &mut usize,
        nodes: &mut u64,
        budget: u64,
    ) {
        if *found >= cap || *nodes > budget {
            return;
        }
        *nodes += 1;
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
                    // Only constraints mentioning i (or global
                    // count/side constraints, affected by any
                    // placement) can change truth value here.
                    let ok = constraints
                        .iter()
                        .filter(|k| constraint_affected_by(k, i))
                        .all(|k| k.check(pos) != Some(false));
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
            rec(size, constraints, pos, used, cap, found, nodes, budget);
            used.remove(&cell);
            pos[symbol] = None;
            if *found >= cap || *nodes > budget {
                return;
            }
        }
    }
    let mut pos = vec![None; symbols];
    let mut used = HashSet::new();
    let mut found = 0;
    let mut nodes = 0u64;
    rec(
        size,
        constraints,
        &mut pos,
        &mut used,
        cap,
        &mut found,
        &mut nodes,
        budget,
    );
    if nodes > budget && found < cap {
        (
            crate::drawing_anticheat::CountOutcome::OverBudget { nodes, budget },
            nodes,
        )
    } else {
        (crate::drawing_anticheat::CountOutcome::Exact(found), nodes)
    }
}

/// True iff placing symbol `i` can change this constraint's
/// truth value (global count/side constraints: always).
fn constraint_affected_by(c: &Constraint, i: usize) -> bool {
    match *c {
        Constraint::Anchor(a, ..) => a == i,
        Constraint::Relative(a, b, ..) | Constraint::DirectionDistance(a, b, ..) => {
            a == i || b == i
        }
        Constraint::Distance(a, b, _)
        | Constraint::SameRow(a, b)
        | Constraint::SameCol(a, b)
        | Constraint::RowOffset(a, b, _)
        | Constraint::ColOffset(a, b, _)
        | Constraint::ForbiddenSide(a, b, ..) => a == i || b == i,
        Constraint::AllowedSides(..)
        | Constraint::NeighbourCount(..)
        | Constraint::RowCount(..)
        | Constraint::ColCount(..) => true,
        Constraint::Between(a, b, d) | Constraint::Closer(a, b, d) => a == i || b == i || d == i,
    }
}

/// Test-side audit wrapper (unbudgeted cap count).
#[cfg(test)]
fn audit_count_solutions(
    size: usize,
    symbols: usize,
    constraints: &[Constraint],
    cap: usize,
) -> usize {
    match count_solutions_budgeted(size, symbols, constraints, cap, u64::MAX).0 {
        crate::drawing_anticheat::CountOutcome::Exact(n) => n,
        crate::drawing_anticheat::CountOutcome::OverBudget { .. } => {
            unreachable!("unbounded budget cannot be exceeded")
        }
    }
}

/// Anti-cheat multiplicity certificate for one relational
/// task (next33 red/blue blue2 bounds): exact unique count,
/// minimum completions dropping any single clue (capped at
/// the per-clue floor), and minimum completions dropping any
/// clue type or the weak/strong group (capped at the
/// per-component floor). Strong = anchor/exact-relative/
/// direction-distance skeleton kinds; weak = every other
/// kind. Any audit count over budget is an explicit refusal
/// (`Err`), never a passed guarantee.
pub fn multiplicity_certificate(
    seed: u64,
    params: &ExtensionParams,
) -> Result<crate::drawing_anticheat::MultiplicityCertificate, String> {
    let options = Options::parse(params)?;
    let built = build(seed, &options)?;
    multiplicity_certificate_built(&built)
}

fn multiplicity_certificate_built(
    built: &Built,
) -> Result<crate::drawing_anticheat::MultiplicityCertificate, String> {
    use crate::drawing_anticheat::{
        require_floor, CountOutcome, MultiplicityCertificate, PER_CLUE_FLOOR, PER_COMPONENT_FLOOR,
    };
    let symbols = built.glyphs.len();
    let mut budget_used = 0u64;
    let mut count = |constraints: &[Constraint], cap: usize, label: &str| {
        let (outcome, nodes) = count_solutions_budgeted(
            built.size,
            symbols,
            constraints,
            cap,
            MULTIPLICITY_NODE_BUDGET,
        );
        budget_used += nodes;
        // Over-budget refuses here; below-floor is recorded
        // exactly in the certificate (diagnostic verdict),
        // not hidden and not rounded up to the floor.
        match outcome {
            CountOutcome::OverBudget { .. } => require_floor(outcome, 0, label),
            CountOutcome::Exact(n) => Ok(n),
        }
    };
    let unique_exact = count(&built.constraints, 2, "relational unique count")?;
    let mut per_clue_min = PER_CLUE_FLOOR;
    for drop in 0..built.constraints.len() {
        let subset: Vec<Constraint> = built
            .constraints
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != drop)
            .map(|(_, c)| c.clone())
            .collect();
        let n = count(&subset, PER_CLUE_FLOOR, "relational drop-one-clue")?;
        per_clue_min = per_clue_min.min(n);
        if per_clue_min == 0 {
            break; // exact minimum cannot go below zero
        }
    }
    let strong = |c: &Constraint| constraint_kind_index(c) <= 2;
    let mut per_component_min = PER_COMPONENT_FLOOR;
    let mut subsets: Vec<Vec<Constraint>> = Vec::new();
    let kinds: HashSet<usize> = built
        .constraints
        .iter()
        .map(constraint_kind_index)
        .collect();
    for kind in kinds {
        subsets.push(
            built
                .constraints
                .iter()
                .filter(|c| constraint_kind_index(c) != kind)
                .cloned()
                .collect(),
        );
    }
    // Weak-only and strong-only solvers (red2's winning class).
    subsets.push(
        built
            .constraints
            .iter()
            .filter(|c| !strong(c))
            .cloned()
            .collect(),
    );
    subsets.push(
        built
            .constraints
            .iter()
            .filter(|c| strong(c))
            .cloned()
            .collect(),
    );
    for subset in &subsets {
        let n = count(subset, PER_COMPONENT_FLOOR, "relational drop-component")?;
        per_component_min = per_component_min.min(n);
        if per_component_min == 0 {
            break;
        }
    }
    Ok(MultiplicityCertificate {
        branch: "relational-rules".into(),
        unique_exact,
        per_clue_min,
        per_component_min,
        gate_baselines: crate::extension_gate::baseline_names("relational-rules")
            .map_or(0, |names| names.len()),
        budget_used,
        budget: MULTIPLICITY_NODE_BUDGET * (1 + built.constraints.len() + subsets.len()) as u64,
    })
}

/// Deterministic propagation certificate: start from the
/// anchor, repeatedly place symbols fixed exactly relative to a
/// placed symbol. Returns the full placement iff every symbol
/// is forced, with no search. Retained as a test-side audit
/// path: generation itself is gated by the independent
/// `verify_correspondence` checker, and tests require the two
/// forced-reconstruction paths to agree.
#[cfg(test)]
fn propagate(
    size: usize,
    symbols: usize,
    constraints: &[Constraint],
) -> Option<Vec<(usize, usize)>> {
    let mut pos: Vec<Option<(i32, i32)>> = vec![None; symbols];
    for c in constraints {
        if let Constraint::Anchor(a, r, col) = *c {
            if a >= symbols {
                return None;
            }
            // A second, disagreeing anchor is an inconsistent
            // certificate, never a silent overwrite.
            match pos[a] {
                Some(existing) if existing != (r as i32, col as i32) => return None,
                _ => pos[a] = Some((r as i32, col as i32)),
            }
        }
    }
    loop {
        let mut progress = false;
        for c in constraints {
            let (target, base, dr, dc) = match *c {
                Constraint::Relative(a, b, dr, dc) => (a, b, dr, dc),
                Constraint::DirectionDistance(a, b, dir, dist) => {
                    let (_, ddr, dcc) = *DIRS.get(dir)?;
                    (a, b, ddr * dist, dcc * dist)
                }
                _ => continue,
            };
            if target >= symbols || base >= symbols {
                return None;
            }
            if let Some((r, col)) = pos[base] {
                let forced = (r + dr, col + dc);
                match pos[target] {
                    None => {
                        pos[target] = Some(forced);
                        progress = true;
                    }
                    // An exact step disagreeing with an already
                    // forced cell refutes the certificate
                    // (Lean: certificate gives at-most-one, and
                    // an inconsistent one gives none).
                    Some(existing) if existing != forced => return None,
                    _ => {}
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
#[derive(Clone)]
struct Built {
    size: usize,
    glyphs: Vec<char>,
    positions: Vec<(usize, usize)>,
    constraints: Vec<Constraint>,
    law: ColourLaw,
    certificate: String,
}

/// Result of the independent correspondence check: what was
/// re-derived from the stated rules alone, without trusting
/// the construction path that produced the witness.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Correspondence {
    /// The single anchor symbol.
    anchor: usize,
    /// Exact-relative / direction-distance steps in the stated
    /// rules (the spanning certificate edges).
    exact_steps: usize,
    /// Stated rules independently evaluated and satisfied.
    rules_checked: usize,
    /// Distinct rule kinds present.
    kinds: usize,
    /// Placement forced by anchor + exact steps alone.
    forced: Vec<(usize, usize)>,
}

impl Correspondence {
    fn summary(&self) -> String {
        format!(
            "correspondence-verified anchor_symbol={} exact_steps={} rules_checked={} rule_kinds={}",
            self.anchor, self.exact_steps, self.rules_checked, self.kinds
        )
    }
}

/// Independently written evaluator for one stated rule on a
/// complete placement. Deliberately does not call
/// `Constraint::check` (the scoring/audit path): agreement
/// between the two evaluators is itself tested, so a semantic
/// slip in one cannot silently certify itself. Semantics are
/// those of `Constraint::describe`, i.e. what the prompt says.
fn constraint_holds_independent(c: &Constraint, pos: &[(i32, i32)], size: usize) -> bool {
    let at = |i: usize| pos[i];
    let manhattan = |x: (i32, i32), y: (i32, i32)| (x.0 - y.0).abs() + (x.1 - y.1).abs();
    match *c {
        Constraint::Anchor(a, r, col) => at(a) == (r as i32, col as i32),
        Constraint::Relative(a, b, dr, dc) => at(a).0 - at(b).0 == dr && at(a).1 - at(b).1 == dc,
        Constraint::DirectionDistance(a, b, dir, dist) => {
            dir < DIRS.len()
                && at(a).0 - at(b).0 == DIRS[dir].1 * dist
                && at(a).1 - at(b).1 == DIRS[dir].2 * dist
        }
        Constraint::Distance(a, b, d) => manhattan(at(a), at(b)) == d,
        Constraint::SameRow(a, b) => at(a).0 == at(b).0,
        Constraint::SameCol(a, b) => at(a).1 == at(b).1,
        Constraint::RowOffset(a, b, dr) => at(a).0 - at(b).0 == dr,
        Constraint::ColOffset(a, b, dc) => at(a).1 - at(b).1 == dc,
        Constraint::ForbiddenSide(a, b, dir, dist) => {
            dir < DIRS.len()
                && !(1..=dist).any(|k| {
                    at(b).0 - at(a).0 == DIRS[dir].1 * k && at(b).1 - at(a).1 == DIRS[dir].2 * k
                })
        }
        Constraint::AllowedSides(a, mask) => pos.iter().enumerate().all(|(i, &y)| {
            if i == a {
                return true;
            }
            // Only cardinal neighbours have a side; diagonal
            // neighbours are outside this rule (as stated).
            let delta = (y.0 - at(a).0, y.1 - at(a).1);
            match (0..4).find(|&d| delta == (DIRS[d].1, DIRS[d].2)) {
                Some(d) => mask & (1u8 << d) != 0,
                None => true,
            }
        }),
        Constraint::NeighbourCount(a, k) => {
            pos.iter()
                .enumerate()
                .filter(|(i, &y)| {
                    *i != a
                        && (y.0 - at(a).0).abs() <= 1
                        && (y.1 - at(a).1).abs() <= 1
                        && y != at(a)
                })
                .count()
                == k
        }
        Constraint::RowCount(r, k) => {
            r < size && pos.iter().filter(|y| y.0 == r as i32).count() == k
        }
        Constraint::ColCount(col, k) => {
            col < size && pos.iter().filter(|y| y.1 == col as i32).count() == k
        }
        Constraint::Between(a, b, cc) => {
            // b strictly between a and cc on one straight line:
            // collinear, distinct from both ends, and on the
            // opposite side of each end from the other end.
            let (x, y, z) = (at(a), at(b), at(cc));
            let cross = (y.0 - x.0) * (z.1 - x.1) - (y.1 - x.1) * (z.0 - x.0);
            cross == 0
                && y != x
                && y != z
                && (y.0 - x.0) * (y.0 - z.0) + (y.1 - x.1) * (y.1 - z.1) < 0
        }
        Constraint::Closer(a, b, cc) => manhattan(at(a), at(b)) < manhattan(at(a), at(cc)),
    }
}

/// Colour re-derived from the stated law formula, separately
/// from `ColourLaw::colour`. Note the Rust law may depend on
/// symbol index as well as position; the Lean `ColorLawOn`
/// is position-only, so this is the (trivial) generalisation:
/// colour is still a function of the forced placement.
fn colour_independent(law: &ColourLaw, symbol: usize, row: usize, col: usize) -> Option<char> {
    if law.colours.is_empty() || law.kind >= 5 {
        return None;
    }
    let n = law.colours.len();
    let index = match law.kind {
        0 => (row + col) % n,
        1 => (row + symbol) % n,
        2 => (col + symbol) % n,
        3 => (row * 2 + col + symbol) % n,
        _ => (row + col * 2 + symbol * 3) % n,
    };
    Some(law.colours[index])
}

/// Symbol indices a constraint mentions (for range checking
/// before any indexing into the placement).
fn constraint_symbols(c: &Constraint) -> [Option<usize>; 3] {
    match *c {
        Constraint::Anchor(a, _, _)
        | Constraint::AllowedSides(a, _)
        | Constraint::NeighbourCount(a, _) => [Some(a), None, None],
        Constraint::RowCount(_, _) | Constraint::ColCount(_, _) => [None, None, None],
        Constraint::Between(a, b, cc) | Constraint::Closer(a, b, cc) => {
            [Some(a), Some(b), Some(cc)]
        }
        Constraint::Relative(a, b, _, _)
        | Constraint::DirectionDistance(a, b, _, _)
        | Constraint::Distance(a, b, _)
        | Constraint::SameRow(a, b)
        | Constraint::SameCol(a, b)
        | Constraint::RowOffset(a, b, _)
        | Constraint::ColOffset(a, b, _)
        | Constraint::ForbiddenSide(a, b, _, _) => [Some(a), Some(b), None],
    }
}

/// Independent correspondence checker. Re-derives the solution
/// from the stated rules alone — exactly one anchor, forced
/// reconstruction over the exact-step graph by reachability
/// (Lean `Determined`/`Spanning`), every stated rule checked
/// by the independent evaluator, colour law re-derived, and
/// the rendered board/plan parsed back — and compares it with
/// the constructed witness (existence). Any disagreement is a
/// loud `Err`, never a silently emitted `unique: true`.
///
/// What this does not do: prove the Rust binary correct, or
/// that the prompt text means what `describe` intends beyond
/// the wording fixes audited here. Extra rule kinds beyond
/// the Lean language are checked for satisfaction on the
/// witness; uniqueness needs only the certificate, since
/// extra rules shrink the solution set.
fn verify_correspondence(built: &Built) -> Result<Correspondence, String> {
    let fail = |msg: String| Err(format!("relational correspondence check failed: {msg}"));
    let n = built.glyphs.len();
    if built.size == 0 || built.size > MAX_BOARD_SIZE {
        return fail(format!("board size {} out of bounds", built.size));
    }
    if n == 0 || built.positions.len() != n {
        return fail(format!(
            "glyph/position count mismatch: {} glyphs, {} positions",
            n,
            built.positions.len()
        ));
    }
    let mut glyphs_seen = HashSet::new();
    for &g in &built.glyphs {
        if !GLYPHS.contains(&g) || !glyphs_seen.insert(g) {
            return fail(format!("glyph {g:?} unknown or duplicated"));
        }
    }
    let mut cells_seen = HashSet::new();
    for &(r, c) in &built.positions {
        if r >= built.size || c >= built.size || !cells_seen.insert((r, c)) {
            return fail(format!(
                "witness cell ({r},{c}) out of bounds or duplicated"
            ));
        }
    }
    // Colour law well-formed: known kind, distinct palette
    // letters from the declared pool.
    if built.law.kind >= 5 || built.law.colours.is_empty() {
        return fail("colour law kind/palette malformed".into());
    }
    let mut palette_seen = HashSet::new();
    for &colour in &built.law.colours {
        if !COLOURS.contains(&colour) || !palette_seen.insert(colour) {
            return fail(format!("palette colour {colour:?} unknown or duplicated"));
        }
    }
    // Stated rules well-formed and duplicate-free.
    let mut rules_seen = HashSet::new();
    let mut kinds_seen = HashSet::new();
    for c in &built.constraints {
        kinds_seen.insert(constraint_kind_index(c));
        if !rules_seen.insert(c.clone()) {
            return fail(format!(
                "duplicate stated rule: {}",
                c.describe(&built.glyphs)
            ));
        }
        for symbol in constraint_symbols(c).into_iter().flatten() {
            if symbol >= n {
                return fail(format!("rule mentions symbol {symbol} of {n}"));
            }
        }
        let malformed = match *c {
            Constraint::Anchor(_, r, col) => r >= built.size || col >= built.size,
            Constraint::DirectionDistance(_, _, dir, dist) => dir >= DIRS.len() || dist <= 0,
            Constraint::ForbiddenSide(_, _, dir, dist) => dir >= DIRS.len() || dist <= 0,
            Constraint::Distance(_, _, d) => d < 0,
            Constraint::AllowedSides(_, mask) => mask & !0b1111 != 0,
            Constraint::NeighbourCount(_, k) => k > 8 || k >= n.max(1),
            Constraint::RowCount(r, k) | Constraint::ColCount(r, k) => {
                r >= built.size || k > built.size
            }
            _ => false,
        };
        if malformed {
            return fail(format!(
                "malformed stated rule: {}",
                c.describe(&built.glyphs)
            ));
        }
    }
    // Exactly one anchor (Lean certificate root).
    let anchors: Vec<(usize, usize, usize)> = built
        .constraints
        .iter()
        .filter_map(|c| match *c {
            Constraint::Anchor(a, r, col) => Some((a, r, col)),
            _ => None,
        })
        .collect();
    if anchors.len() != 1 {
        return fail(format!(
            "expected exactly one anchor rule, found {}",
            anchors.len()
        ));
    }
    let (anchor, anchor_r, anchor_c) = anchors[0];
    // Forced reconstruction: exact steps as a graph, reachability
    // from the anchor (separate from construction and from the
    // repeated-scan `propagate`). Conflicting forced cells and
    // unreached symbols both refute the certificate.
    let mut edges: Vec<Vec<(usize, i32, i32)>> = vec![Vec::new(); n];
    let mut exact_steps = 0usize;
    for c in &built.constraints {
        let (a, b, dr, dc) = match *c {
            Constraint::Relative(a, b, dr, dc) => (a, b, dr, dc),
            Constraint::DirectionDistance(a, b, dir, dist) => {
                (a, b, DIRS[dir].1 * dist, DIRS[dir].2 * dist)
            }
            _ => continue,
        };
        exact_steps += 1;
        edges[b].push((a, dr, dc));
        edges[a].push((b, -dr, -dc));
    }
    let mut forced: Vec<Option<(i32, i32)>> = vec![None; n];
    forced[anchor] = Some((anchor_r as i32, anchor_c as i32));
    let mut stack = vec![anchor];
    while let Some(base) = stack.pop() {
        let (br, bc) = forced[base].expect("stack holds forced symbols");
        for &(target, dr, dc) in &edges[base] {
            let cell = (br + dr, bc + dc);
            match forced[target] {
                None => {
                    forced[target] = Some(cell);
                    stack.push(target);
                }
                Some(existing) if existing != cell => {
                    return fail(format!(
                        "inconsistent exact steps force symbol {} to both {existing:?} and {cell:?}",
                        built.glyphs[target]
                    ));
                }
                _ => {}
            }
        }
    }
    let mut forced_cells: Vec<(usize, usize)> = Vec::with_capacity(n);
    for (symbol, cell) in forced.iter().enumerate() {
        let Some((r, c)) = *cell else {
            return fail(format!(
                "symbol {} is not reached by exact steps from the anchor (certificate does not span)",
                built.glyphs[symbol]
            ));
        };
        if r < 0 || c < 0 || r >= built.size as i32 || c >= built.size as i32 {
            return fail(format!(
                "forced cell ({r},{c}) for symbol {} is off the board",
                built.glyphs[symbol]
            ));
        }
        forced_cells.push((r as usize, c as usize));
    }
    if forced_cells != built.positions {
        return fail(format!(
            "forced reconstruction {forced_cells:?} != constructed witness {:?}",
            built.positions
        ));
    }
    // Existence: the witness satisfies every stated rule, by
    // the independent evaluator.
    let pos: Vec<(i32, i32)> = built
        .positions
        .iter()
        .map(|&(r, c)| (r as i32, c as i32))
        .collect();
    for c in &built.constraints {
        if !constraint_holds_independent(c, &pos, built.size) {
            return fail(format!(
                "witness violates stated rule: {}",
                c.describe(&built.glyphs)
            ));
        }
    }
    // Colour law: independent formula agrees with the law used
    // for rendering, for every symbol at its forced cell.
    for (symbol, &(r, c)) in built.positions.iter().enumerate() {
        let expected = colour_independent(&built.law, symbol, r, c)
            .ok_or_else(|| "relational correspondence check failed: colour law".to_string())?;
        if built.law.colour(symbol, r, c) != expected
            || built.token(symbol) != format!("{expected}{}", built.glyphs[symbol])
        {
            return fail(format!(
                "colour mismatch for symbol {} at ({r},{c})",
                built.glyphs[symbol]
            ));
        }
    }
    // Rendering round-trip: the ideal board and plan parse back
    // to exactly the forced placement and colours.
    let (board_pos, board_colours) = parse_board(&built.board(), built).ok_or_else(|| {
        "relational correspondence check failed: ideal board unparseable".to_string()
    })?;
    let plan_pos = parse_plan(&built.plan(), built).ok_or_else(|| {
        "relational correspondence check failed: ideal plan unparseable".to_string()
    })?;
    for symbol in 0..n {
        let cell = (
            built.positions[symbol].0 as i32,
            built.positions[symbol].1 as i32,
        );
        if board_pos[symbol] != Some(cell)
            || plan_pos[symbol] != Some(cell)
            || board_colours[symbol]
                != colour_independent(
                    &built.law,
                    symbol,
                    built.positions[symbol].0,
                    built.positions[symbol].1,
                )
        {
            return fail(format!(
                "rendered ideal does not round-trip for symbol {}",
                built.glyphs[symbol]
            ));
        }
    }
    if kinds_seen.len() > RULE_KINDS {
        return fail(format!(
            "{} rule kinds exceeds language size",
            kinds_seen.len()
        ));
    }
    Ok(Correspondence {
        anchor,
        exact_steps,
        rules_checked: built.constraints.len(),
        kinds: kinds_seen.len(),
        forced: forced_cells,
    })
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
    let pairs = symbols.saturating_mul(symbols.saturating_sub(1));
    let triples = pairs.saturating_mul(symbols.saturating_sub(2));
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
        kinds.insert(constraint_kind_index(c));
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
    let cycles = (edges.len() + components).saturating_sub(n);
    InteractionMetrics {
        rules: built.constraints.len(),
        kinds: kinds.len(),
        edges: edges.len(),
        cycles,
        mean_degree_milli: edges.len().saturating_mul(2000).checked_div(n).unwrap_or(0),
    }
}

fn build(seed: u64, options: &Options) -> Result<Built, String> {
    let (size, symbols, rule_target) = options.dims();
    if size > MAX_BOARD_SIZE {
        return Err(format!(
            "size {size} exceeds loud safety bound {MAX_BOARD_SIZE} (allocation guard, not a difficulty cap; raise symbols/rules/interlocking instead)"
        ));
    }
    if symbols > size.saturating_mul(size) {
        return Err("symbols exceed board cells".into());
    }
    if symbols < 3 {
        return Err(format!(
            "symbols {symbols} too few for a relational task (need at least 3)"
        ));
    }
    // The certificate itself is `symbols` stated rules (one
    // anchor + a spanning exact step per other symbol); asking
    // for fewer cannot be honoured without dropping the
    // uniqueness certificate, so fail loudly instead of
    // silently emitting more rules than requested.
    if rule_target < symbols {
        return Err(format!(
            "rules {rule_target} below the uniqueness-certificate minimum {symbols} for {symbols} symbols (1 anchor + {} spanning exact steps); raise rules or lower symbols",
            symbols - 1
        ));
    }
    let max_rules = max_feasible_rules(size, symbols);
    if rule_target > max_rules {
        return Err(format!(
            "rules {rule_target} exceeds feasible maximum {max_rules} for {size}x{size} board with {symbols} symbols; small shapes have a hard rule limit"
        ));
    }
    // Retry witness layouts deterministically until one can be
    // certified unique with a diverse rule set. A layout whose
    // true-rule pool cannot reach the requested rule count is
    // retried; exhausting attempts is a loud error naming the
    // best count seen, never a silently shorter rule list.
    let mut best_rules_seen = 0usize;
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
        if constraints.len() != rule_target {
            best_rules_seen = best_rules_seen.max(constraints.len());
            continue;
        }
        rng.shuffle(&mut constraints);
        let mut built = Built {
            size,
            glyphs,
            positions,
            constraints,
            law,
            certificate: String::new(),
        };
        // Uniqueness is not claimed on construction alone: the
        // independent correspondence checker must re-derive
        // the witness from the stated rules (anchor + spanning
        // exact steps, every rule, colour law, rendering)
        // before this task may carry `unique: true`. A checker
        // failure is a generator bug, so it is loud at once,
        // not retried into a different task.
        let correspondence = verify_correspondence(&built)?;
        built.certificate = format!(
            "propagation-certificate attempt={} rules={} {}",
            attempt,
            rule_target,
            correspondence.summary()
        );
        return Ok(built);
    }
    Err(format!(
        "could not build a relational task with {rule_target} distinct true rules for {size}x{size} board with {symbols} symbols (best layout offered {best_rules_seen}); lower rules or raise size/symbols"
    ))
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
    // Membership via hash sets: same pool order and same
    // selection as a linear scan (distribution unchanged),
    // without the O(pool x rules) `contains` cost.
    let mut chosen_set: HashSet<Constraint> = chosen.iter().cloned().collect();
    let mut kinds_seen: HashSet<usize> = chosen.iter().map(constraint_kind_index).collect();
    for candidate in pool.iter() {
        if chosen.len() >= rule_target {
            break;
        }
        if !kinds_seen.contains(&constraint_kind_index(candidate))
            && chosen_set.insert(candidate.clone())
        {
            kinds_seen.insert(constraint_kind_index(candidate));
            chosen.push(candidate.clone());
        }
    }
    for candidate in pool.iter() {
        if chosen.len() >= rule_target {
            break;
        }
        if chosen_set.insert(candidate.clone()) {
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
                "{head}\nReply with the placement plan only: one line per symbol, 'symbol row column' (1-based), in the symbol order listed above. No board, no explanation."
            ),
            "plan-board" => format!(
                "{head}\nReply first with the placement plan (one line per symbol, 'symbol row column', 1-based, in the symbol order listed above), then a line containing only BOARD, then the board: {} lines, cells separated by single spaces, .. for empty. No explanation.",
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
        let mut glyph_chars = parts[0].chars();
        let glyph = glyph_chars.next()?;
        if glyph_chars.next().is_some() {
            return None;
        }
        let symbol = built.glyphs.iter().position(|g| *g == glyph)?;
        let row: i32 = parts[1].parse().ok()?;
        let col: i32 = parts[2].parse().ok()?;
        if !(1..=built.size as i32).contains(&row) || !(1..=built.size as i32).contains(&col) {
            return None;
        }
        if pos[symbol].is_some() || pos.contains(&Some((row - 1, col - 1))) {
            // Duplicate symbol, or two symbols on one cell:
            // not a placement of distinct occupied cells.
            return None;
        }
        pos[symbol] = Some((row - 1, col - 1));
    }
    if pos.iter().any(|q| q.is_none()) {
        return None;
    }
    Some(pos)
}

/// Separate content/form recovery scoring (Mohamed's rule:
/// verdict strict, but content and form are separate scores
/// and closeness is prominent). Definitions, board mode:
///
/// Content credits what is recoverable, per symbol at most 1:
/// 0.5 for an occurrence at the ideal cell, plus 0.5 more if
/// that occurrence also carries the ideal colour (colour is
/// only credited at the ideal cell: the colour law is a
/// function of position, so a colour detached from its cell
/// is not half a solution). Occurrences are recovered even
/// when the rendering is malformed — wrong row width/count,
/// a missing/invalid colour letter, a bare glyph, or cells
/// glued without spaces (unambiguous fixed-width 2-char
/// chunks) — because position+colour are still determined.
/// Anti-gaming: every occurrence beyond the one chosen per
/// symbol costs 0.5 (half a symbol). Hence k guesses for one
/// symbol net at most `1 - 0.5*(k-1)`: two guesses cap at
/// 0.5, and filling the board with repeated symbols (spam)
/// clamps to 0. Adding a duplicate can never raise content
/// above the honest single placement it hedges. Missing
/// symbols earn 0; extra empty cells and prose lines outside
/// the board earn and cost no content (they are form defects,
/// below). Unknown ink is not prose: a cell-shaped token
/// whose glyph is not one of the configured symbols (an
/// absent-alphabet glyph, a wholly unknown symbol, a lone
/// `.`, glued chunks with an unknown glyph, or a multi-char
/// token occupying a board cell) collapses to a sentinel
/// bucket distinct from every configured glyph and every
/// ideal token, and every sentinel occurrence costs the same
/// 0.5 as one extra duplicate occurrence. Extra unknown ink
/// on the background therefore costs exactly as much content
/// as extra configured ink, and unknown ink over ideal ink
/// costs the missing symbol plus that half — the same total
/// as overwriting it with a duplicate of another symbol.
/// Collapsing distinct unknown symbols to one sentinel loses
/// nothing: no unknown cell can match the ideal, whatever
/// the symbol. The sentinel never earns credit and is
/// excluded from the form factors, so form, verdict and
/// classification are unchanged; content only tightens.
///
/// Form measures rendering only, never correctness: the
/// product of shape (fraction of rows of exactly the right
/// width, over max(rows, size)), token validity (valid cell
/// tokens over claimed cell slots), a bounded completeness
/// factor `(1 + exactly-once symbols/n)/2`, and a bounded
/// spacing factor `(1 + canonically spaced lines/lines)/2`.
/// Bounded factors keep one defect class from zeroing an
/// otherwise rendered board, while shape/token collapse can.
/// A well-formed but wrong board therefore scores form 1,
/// content low; a mostly-correct board with one wrong-width
/// row scores content high, form `(size-1)/size`; empty or
/// garbage scores 0/0; only the exact ideal scores 1/1 with
/// verdict 1 (content 1 alone, e.g. an extra empty row,
/// still has verdict 0).
struct Recovery {
    content: f64,
    form: f64,
    /// Symbols whose chosen occurrence sits at the ideal cell.
    right_pos: usize,
    /// Symbols whose chosen occurrence is ideal cell+colour.
    right_colour: usize,
}

fn clamp01(x: f64) -> f64 {
    x.clamp(0.0, 1.0)
}

fn score_board_recovery(answer: &str, built: &Built) -> Recovery {
    let n = built.glyphs.len();
    let trimmed = answer.trim();
    if trimmed.is_empty() {
        return Recovery {
            content: 0.0,
            form: 0.0,
            right_pos: 0,
            right_colour: 0,
        };
    }
    let lines: Vec<&str> = trimmed.lines().collect();
    // Per symbol: (row, col, colour if a valid colour letter).
    // Index `n` is the unknown-ink sentinel: distinct from
    // every configured glyph (indices 0..n) and from every
    // ideal token, never credited, always extra cost below.
    let sentinel = n;
    let mut occurrences: Vec<Vec<(i32, i32, Option<char>)>> = vec![Vec::new(); n + 1];
    let mut valid_slots = 0usize;
    let mut total_slots = 0usize;
    let mut correct_width_rows = 0usize;
    for (r, line) in lines.iter().enumerate() {
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if tokens.len() == built.size {
            correct_width_rows += 1;
        }
        let mut col = 0i32;
        for token in tokens {
            let chars: Vec<char> = token.chars().collect();
            // Glued cells: fixed-width chunks, each ".." or a
            // valid colour+glyph pair, are unambiguous content
            // but invalid form (missing separators).
            let glued = chars.len() > 2
                && chars.len().is_multiple_of(2)
                && chars.chunks(2).all(|pair| {
                    pair == ['.', '.']
                        || (COLOURS.contains(&pair[0]) && built.glyphs.contains(&pair[1]))
                });
            if glued {
                for pair in chars.chunks(2) {
                    total_slots += 1;
                    if pair != ['.', '.'] {
                        let symbol = built.glyphs.iter().position(|g| *g == pair[1]).unwrap();
                        occurrences[symbol].push((r as i32, col, Some(pair[0])));
                    }
                    col += 1;
                }
                continue;
            }
            total_slots += 1;
            // A token inside the board rectangle occupies a
            // cell whatever it says; outside it, only
            // cell-shaped unknown ink counts (prose lines
            // stay form-only). Column advance is exactly as
            // before for every non-glued token, so configured
            // credits cannot change: the sentinel only adds
            // extra cost, never recovers or drops a symbol.
            let inside = r < built.size && col >= 0 && (col as usize) < built.size;
            if token == ".." {
                valid_slots += 1;
            } else if chars.len() == 2 {
                match built.glyphs.iter().position(|g| *g == chars[1]) {
                    Some(symbol) => {
                        let colour = COLOURS.contains(&chars[0]).then_some(chars[0]);
                        if colour.is_some() {
                            valid_slots += 1;
                        }
                        occurrences[symbol].push((r as i32, col, colour));
                    }
                    // Unknown/absent glyph in the glyph slot
                    // (including `R.`): one sentinel cell.
                    None => occurrences[sentinel].push((r as i32, col, None)),
                }
            } else if chars.len() == 1 {
                match built.glyphs.iter().position(|g| *g == chars[0]) {
                    Some(symbol) => occurrences[symbol].push((r as i32, col, None)),
                    // Bare unknown symbol (including a lone
                    // `.`, which is not the `..` empty cell).
                    None => occurrences[sentinel].push((r as i32, col, None)),
                }
            } else if chars.len().is_multiple_of(2)
                && chars.chunks(2).all(|pair| {
                    pair[0].is_uppercase() || pair[0] == '.' || !pair[0].is_alphanumeric()
                })
            {
                // Cell-shaped glued token that is not valid
                // glued (handled above): each chunk whose
                // glyph is unknown is one sentinel cell.
                // Chunks with a configured glyph stay dropped
                // exactly as before (no new credit).
                let mut unknown_chunks = 0usize;
                for (chunk, pair) in chars.chunks(2).enumerate() {
                    if pair != ['.', '.'] && !built.glyphs.contains(&pair[1]) {
                        unknown_chunks += 1;
                        occurrences[sentinel].push((r as i32, col + chunk as i32, None));
                    }
                }
                if unknown_chunks == 0 {
                    // Invalid-colour glued known glyphs: wrong
                    // cell content, once per token (spaced
                    // duplicates would cost more; glued form
                    // must not be free).
                    occurrences[sentinel].push((r as i32, col, None));
                }
            } else if inside
                || (chars.iter().all(|c| !c.is_alphanumeric()) && chars.iter().any(|c| *c != '.'))
                || (chars[0].is_uppercase()
                    && chars[1..].iter().all(|c| !c.is_alphanumeric())
                    && chars[1..].iter().any(|c| *c != '.'))
            {
                // Multi-char token occupying a board cell, or
                // symbol-only / colour+symbol multi-char ink
                // outside it: one sentinel cell. Alphanumeric
                // prose outside the board remains form-only.
                occurrences[sentinel].push((r as i32, col, None));
            }
            col += 1;
        }
    }
    let total_occurrences: usize = occurrences.iter().map(|o| o.len()).sum();
    let mut credits = Vec::with_capacity(n);
    let (mut right_pos, mut right_colour) = (0usize, 0usize);
    // Credits only for configured symbols; the sentinel
    // bucket (index n) can never match the ideal.
    for (symbol, occ) in occurrences[..n].iter().enumerate() {
        let (ir, ic) = built.positions[symbol];
        let ideal_colour = built.law.colour(symbol, ir, ic);
        let credit = occ
            .iter()
            .map(|&(r, c, colour)| {
                if (r, c) != (ir as i32, ic as i32) {
                    0.0
                } else if colour == Some(ideal_colour) {
                    1.0
                } else {
                    0.5
                }
            })
            .fold(0.0f64, f64::max);
        if credit >= 0.5 {
            right_pos += 1;
        }
        if credit >= 1.0 {
            right_colour += 1;
        }
        credits.push(credit);
    }
    // Chosen occurrences = configured symbols with at least
    // one occurrence (a wrong-cell occurrence earns 0 credit
    // but is chosen, so only further occurrences are duplicate
    // cost). Sentinel occurrences are never chosen: each one
    // is extra cost, exactly like a duplicate occurrence.
    let chosen = occurrences[..n].iter().filter(|o| !o.is_empty()).count();
    let extra = total_occurrences.saturating_sub(chosen);
    let content = clamp01((credits.iter().sum::<f64>() - 0.5 * extra as f64) / n.max(1) as f64);
    let shape = correct_width_rows as f64 / lines.len().max(built.size) as f64;
    let token_validity = if total_slots == 0 {
        0.0
    } else {
        valid_slots as f64 / total_slots as f64
    };
    // Form factors count configured symbols only, exactly as
    // before the sentinel existed.
    let exactly_once = occurrences[..n].iter().filter(|o| o.len() == 1).count();
    let completeness = (1.0 + exactly_once as f64 / n.max(1) as f64) / 2.0;
    let all_lines: Vec<&str> = answer.split('\n').collect();
    let canonical = all_lines
        .iter()
        .filter(|line| {
            !line.is_empty() && **line == line.split_whitespace().collect::<Vec<_>>().join(" ")
        })
        .count();
    let spacing = (1.0 + canonical as f64 / all_lines.len().max(1) as f64) / 2.0;
    Recovery {
        content,
        form: clamp01(shape * token_validity * completeness * spacing),
        right_pos,
        right_colour,
    }
}

/// Plan-mode recovery, same separation: content is per-symbol
/// placement credit (1 at the ideal cell, else 0) minus the
/// same 0.5-per-extra-occurrence duplicate cost, so listing
/// every symbol at every cell clamps to 0 and two guesses for
/// one symbol cap at 0.5. A placement line whose glyph is
/// unknown, absent from the configured alphabet, `.`, or
/// multi-char collapses to the same sentinel bucket as board
/// mode (distinct from every configured glyph, never
/// credited, excluded from form factors) and costs the same
/// 0.5, provided its coordinates parse — exactly the
/// condition under which a configured-glyph line becomes an
/// occurrence. Line order does not affect content
/// (it is form). Form is the product of structure
/// (min/max line count), line validity (glyph + in-range
/// coordinates), and bounded completeness / distinct-cell /
/// order / spacing factors `(1 + fraction)/2` each, so a
/// reordered but otherwise perfect plan scores content 1,
/// form 0.5, verdict 0; empty/garbage scores 0/0.
fn score_plan_recovery(answer: &str, built: &Built) -> Recovery {
    let n = built.glyphs.len();
    let trimmed = answer.trim();
    if trimmed.is_empty() {
        return Recovery {
            content: 0.0,
            form: 0.0,
            right_pos: 0,
            right_colour: 0,
        };
    }
    let lines: Vec<&str> = trimmed.lines().collect();
    // Index `n` is the unknown-ink sentinel, as in board mode.
    let sentinel = n;
    let mut occurrences: Vec<Vec<(i32, i32)>> = vec![Vec::new(); n + 1];
    let mut valid_lines = 0usize;
    let mut in_order = 0usize;
    let mut valid_cells: Vec<(i32, i32)> = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() != 3 {
            continue;
        }
        // Coordinates first: a line becomes an occurrence
        // (configured or sentinel) only when they parse,
        // exactly as configured lines did before.
        let (Ok(row), Ok(col)) = (parts[1].parse::<i32>(), parts[2].parse::<i32>()) else {
            continue;
        };
        let mut glyph_chars = parts[0].chars();
        let symbol = match (glyph_chars.next(), glyph_chars.next()) {
            (Some(glyph), None) => built
                .glyphs
                .iter()
                .position(|g| *g == glyph)
                .unwrap_or(sentinel),
            // Multi-char glyph: unknown ink, one sentinel.
            _ => sentinel,
        };
        occurrences[symbol].push((row - 1, col - 1));
        if symbol == sentinel {
            continue;
        }
        if (1..=built.size as i32).contains(&row) && (1..=built.size as i32).contains(&col) {
            valid_lines += 1;
            valid_cells.push((row - 1, col - 1));
            if symbol == index {
                in_order += 1;
            }
        }
    }
    let total_occurrences: usize = occurrences.iter().map(|o| o.len()).sum();
    let mut credits = Vec::with_capacity(n);
    let mut right_pos = 0usize;
    for (symbol, occ) in occurrences[..n].iter().enumerate() {
        let ideal = (
            built.positions[symbol].0 as i32,
            built.positions[symbol].1 as i32,
        );
        let credit = if occ.contains(&ideal) { 1.0 } else { 0.0 };
        if credit >= 1.0 {
            right_pos += 1;
        }
        credits.push(credit);
    }
    // Sentinel occurrences are never chosen: each is extra
    // cost, exactly like a duplicated plan line.
    let chosen = occurrences[..n].iter().filter(|o| !o.is_empty()).count();
    let extra = total_occurrences.saturating_sub(chosen);
    let content = clamp01((credits.iter().sum::<f64>() - 0.5 * extra as f64) / n.max(1) as f64);
    let structure = lines.len().min(n) as f64 / lines.len().max(n).max(1) as f64;
    let line_validity = valid_lines as f64 / lines.len().max(1) as f64;
    let exactly_once = occurrences[..n].iter().filter(|o| o.len() == 1).count();
    let completeness = (1.0 + exactly_once as f64 / n.max(1) as f64) / 2.0;
    let distinct = {
        let mut seen = HashSet::new();
        valid_cells.iter().filter(|c| seen.insert(**c)).count()
    };
    let distinct_factor = if valid_lines == 0 {
        1.0
    } else {
        (1.0 + distinct as f64 / valid_lines as f64) / 2.0
    };
    let order_factor = if valid_lines == 0 {
        1.0
    } else {
        (1.0 + in_order as f64 / valid_lines as f64) / 2.0
    };
    let all_lines: Vec<&str> = answer.split('\n').collect();
    let canonical = all_lines
        .iter()
        .filter(|line| {
            !line.is_empty() && **line == line.split_whitespace().collect::<Vec<_>>().join(" ")
        })
        .count();
    let spacing = (1.0 + canonical as f64 / all_lines.len().max(1) as f64) / 2.0;
    Recovery {
        content,
        form: clamp01(
            structure * line_validity * completeness * distinct_factor * order_factor * spacing,
        ),
        right_pos,
        right_colour: right_pos,
    }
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
        .map(|i| seed_start.saturating_add(i as u64));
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
        next_seed: flaw_seed.unwrap_or_else(|| seed_start.saturating_add(attempts as u64)),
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
    /// Reverse-engineered threshold score in `0..=100`:
    /// breaking level mapped linearly over the 0..=20 ladder
    /// (levels above 20 clamp to 100), reported with its
    /// uncertainty interval below. `NaN` iff `no_data`: with
    /// zero attempts there is no score, and a numeric default
    /// (the old 100) read as "not broken". The field stays
    /// `f64` because existing callers format it directly;
    /// prefer [`BreakReport::threshold_score_opt`], the
    /// `Option` surface matching the codebase's null pattern.
    pub threshold_score: f64,
    /// Uncertainty interval `(low, high)` for the score:
    /// between last-pass level and breaking level.
    /// `(NaN, NaN)` iff `no_data`.
    pub score_interval: (f64, f64),
    /// no_data | broken | not_broken_within_range |
    /// breaks_at_floor, with `broken`/`not_broken_within_range`
    /// suffixed `_non_monotone` when the evidence contradicts
    /// a single threshold (see `monotonicity_violations`;
    /// `breaks_at_floor` has no pass, so it cannot be
    /// non-monotone). A plain
    /// status therefore never hides contradictory evidence,
    /// and `no_data` never reads as a finding either way.
    pub status: String,
    /// True iff zero attempts were supplied. Then
    /// `breaking_level`/`last_pass_level` are `None`, the
    /// score and interval are `NaN`, and `status` is
    /// `no_data` -- absence of evidence, stated as such.
    pub no_data: bool,
    /// Discordant (failure, pass) pairs with the failure at a
    /// strictly lower level than the pass. Zero exactly when
    /// the evidence is consistent with one threshold (every
    /// pass below every failure, same-level mixtures aside).
    /// Non-zero qualifies `status` with `_non_monotone`; the
    /// sustained-zero `breaking_level` definition is unchanged.
    pub monotonicity_violations: usize,
    /// True iff the input levels arrived in non-decreasing
    /// order. Order never affects any other field; this flag
    /// exists so unsorted input is visible, not silently
    /// normalised away.
    pub input_sorted: bool,
    /// Distinct levels attempted. Duplicate levels are
    /// separate attempts (the allocation repeats levels by
    /// design), so `attempted - distinct_levels` counts
    /// repeat attempts; nothing is deduplicated.
    pub distinct_levels: usize,
}

impl BreakReport {
    /// Threshold score as `Option`: `None` iff `no_data`.
    pub fn threshold_score_opt(&self) -> Option<f64> {
        if self.no_data {
            None
        } else {
            Some(self.threshold_score)
        }
    }

    /// Score interval as `Option`: `None` iff `no_data`.
    pub fn score_interval_opt(&self) -> Option<(f64, f64)> {
        if self.no_data {
            None
        } else {
            Some(self.score_interval)
        }
    }
}

/// Allocate `count` questions over levels lo..=hi, concentrated
/// by adaptive staircase: equal base allocation, remainder to
/// middle levels where thresholds are likeliest. Deterministic.
pub fn break_allocation(count: usize, lo: usize, hi: usize) -> Vec<usize> {
    if count == 0 || lo > hi {
        return Vec::new();
    }
    // Round-robin from the middle outward: adaptive focus.
    // Only the first `count` offsets of that order are ever
    // materialised, so a huge level range with a small count
    // costs O(count), not O(range).
    // u128 span arithmetic (fuzz class 2026-12-23): hi-lo+1 and
    // lo+mid+d overflowed for lo=0, hi=usize::MAX. Values pushed
    // are always within lo..=hi, so the casts back are exact.
    // Initial capacities are capped: with_capacity(count) aborted
    // on huge counts before any element existed; the vectors now
    // grow as elements are actually produced.
    let span = (hi as u128) - (lo as u128) + 1;
    let mid = span / 2;
    let order_len = (count as u128).min(span) as usize;
    let mut order: Vec<usize> = Vec::with_capacity(order_len.min(1 << 20));
    let mut d = 0u128;
    while order.len() < order_len {
        if mid + d < span {
            order.push((lo as u128 + mid + d) as usize);
        }
        if order.len() < order_len && d > 0 && mid >= d {
            order.push((lo as u128 + mid - d) as usize);
        }
        d += 1;
    }
    let mut out = Vec::with_capacity(count.min(1 << 20));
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
///
/// Input contract (explicit; previously implicit): any order
/// is accepted and never changes the result (`input_sorted`
/// reports the order as given); duplicate levels are separate
/// attempts and are never deduplicated, so a level with both
/// a pass and a failure cannot be the breaking level; and
/// non-monotone evidence (a failure below a pass) keeps the
/// same sustained-zero threshold but qualifies `status` with
/// `_non_monotone` and counts the discordant pairs in
/// `monotonicity_violations`, so e.g. fail-at-0/pass-at-5 can
/// no longer read as plain `not_broken_within_range` at
/// score 100. Empty input is `no_data` with `NaN` score and
/// interval: no attempts is not evidence of not breaking.
pub fn break_report(results: &[(usize, bool)]) -> BreakReport {
    let attempted = results.len();
    let passes = results.iter().filter(|(_, p)| *p).count();
    let last_pass_level = results.iter().filter(|(_, p)| *p).map(|(l, _)| *l).max();
    let input_sorted = results.windows(2).all(|w| w[0].0 <= w[1].0);
    let mut levels: Vec<usize> = results.iter().map(|(l, _)| *l).collect();
    levels.sort_unstable();
    levels.dedup();
    let distinct_levels = levels.len();
    // Discordant pairs: failures strictly below a pass.
    let mut pass_levels: Vec<usize> = results
        .iter()
        .filter(|(_, p)| *p)
        .map(|(l, _)| *l)
        .collect();
    pass_levels.sort_unstable();
    let monotonicity_violations: usize = results
        .iter()
        .filter(|(_, p)| !p)
        .map(|(l, _)| pass_levels.len() - pass_levels.partition_point(|&p| p <= *l))
        .sum();
    let breaking_level = levels.iter().copied().find(|&l| {
        results.iter().any(|(x, _)| *x == l)
            && results.iter().filter(|(x, _)| *x >= l).all(|(_, p)| !p)
    });
    // Clamp to the documented 0..=100 range (ladder 0..=20).
    let score_of = |level: usize| (level.min(20) * 5) as f64;
    let no_data = attempted == 0;
    let (threshold_score, score_interval, status) = if no_data {
        (f64::NAN, (f64::NAN, f64::NAN), "no_data".to_string())
    } else {
        let (score, interval, base) = match (breaking_level, last_pass_level) {
            (Some(b), Some(last)) if last < b => {
                (score_of(b), (score_of(last), score_of(b)), "broken")
            }
            (Some(b), None) => (score_of(b), (0.0, score_of(b)), "breaks_at_floor"),
            (Some(b), Some(_)) => (score_of(b), (score_of(b), score_of(b)), "broken"),
            (None, _) => (
                100.0,
                (last_pass_level.map(score_of).unwrap_or(0.0), 100.0),
                "not_broken_within_range",
            ),
        };
        let status = if monotonicity_violations > 0 {
            format!("{base}_non_monotone")
        } else {
            base.to_string()
        };
        (score, interval, status)
    };
    BreakReport {
        attempted,
        passes,
        breaking_level,
        last_pass_level,
        threshold_score,
        score_interval,
        status,
        no_data,
        monotonicity_violations,
        input_sorted,
        distinct_levels,
    }
}

/// The relational-rules extension.
pub struct RelationalRules;

impl RelationalRules {
    /// Layer generation for nested composition: identical
    /// prompt/ideal, but no multiplicity audit — nested tasks
    /// carry no per-layer anticheat certificate, and auditing
    /// every layer on every nested score/verify would tax
    /// scoring for metadata nobody reads. Standalone
    /// relational issuance always audits.
    pub(crate) fn generate_layer(
        &self,
        seed: u64,
        params: &ExtensionParams,
    ) -> Result<ExtensionTask, String> {
        self.generate_inner(seed, params, false)
    }
}

impl RelationalRules {
    fn generate_inner(
        &self,
        seed: u64,
        params: &ExtensionParams,
        audit: bool,
    ) -> Result<ExtensionTask, String> {
        let options = Options::parse(params)?;
        // `build` returns only after the independent
        // correspondence checker has re-derived the witness
        // from the stated rules; that gate is what licenses
        // `unique: true` below.
        let built = build(seed, &options)?;
        // Anti-cheat multiplicity certificate (next33 red/blue):
        // exact drop-one-clue / drop-component counts under a
        // node budget. Over-budget is an explicit refusal of
        // this attempt, never a passed guarantee. Below-floor
        // counts are recorded exactly and the verdict metadata
        // stays diagnostic (declared generator-knowledge
        // residual 200/200, blue2) — never headline by default.
        let anticheat_label = if audit {
            match multiplicity_certificate_built(&built) {
                Ok(cert) => cert.label(),
                Err(e) => format!("refused-over-budget:{e}"),
            }
        } else {
            "not-audited:nested-layer".to_string()
        };
        let metrics = interaction_metrics(&built);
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
                ("rule_kinds".into(), metrics.kinds.to_string()),
                ("interaction_edges".into(), metrics.edges.to_string()),
                ("interaction_cycles".into(), metrics.cycles.to_string()),
                (
                    "mean_degree_milli".into(),
                    metrics.mean_degree_milli.to_string(),
                ),
                (
                    "max_feasible_rules".into(),
                    max_feasible_rules(built.size, built.glyphs.len()).to_string(),
                ),
                ("certificate".into(), built.certificate.clone()),
                ("anticheat_certificate".into(), anticheat_label),
                (
                    "anticheat_verdict".into(),
                    "diagnostic:declared-residual-generator-knowledge-200/200".into(),
                ),
                ("plan".into(), built.plan().replace('\n', "; ")),
            ],
        })
    }
}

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
        self.generate_inner(seed, params, true)
    }
    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let options = Options::parse(&task.params)?;
        let built = build(task.seed, &options)?;
        // Verdict 1 iff the answer is exactly the ideal
        // rendering (extension contract): leading/trailing
        // blank lines are a form defect, scored in content/form
        // diagnostics below, never silently trimmed into a pass.
        let exact = answer == task.ideal;
        // Content and form are scored separately by recovery
        // (see score_board_recovery / score_plan_recovery):
        // content credits recoverable position+colour even
        // when malformed, form measures rendering only. The
        // strict parsers still decide the classification
        // names, which are unchanged.
        let (content, form, classification) = match options.mode.as_str() {
            "plan" => {
                let rec = score_plan_recovery(answer, &built);
                let classification = if exact {
                    "exact"
                } else {
                    match parse_plan(answer, &built) {
                        Some(pos)
                            if violations(&built.glyphs, &[], &pos, &built.constraints)
                                .is_empty() =>
                        {
                            "valid_plan_wrong_order_or_form"
                        }
                        Some(_) => "plan_violates_rules",
                        None => "malformed_plan",
                    }
                };
                (rec.content, rec.form, classification)
            }
            "plan-board" => {
                // Recover the two parts around a BOARD line
                // (exact separator is form; a trimmed variant
                // still separates, at bounded form cost).
                let lines: Vec<&str> = answer.split('\n').collect();
                let sep = lines.iter().position(|line| line.trim() == "BOARD");
                let (plan, board, separator_factor) = match sep {
                    Some(i) => (
                        lines[..i].join("\n"),
                        lines[i + 1..].join("\n"),
                        if lines[i] == "BOARD" { 1.0 } else { 0.5 },
                    ),
                    None => (answer.to_string(), String::new(), 1.0),
                };
                match diagnose(task.seed, &task.params, &plan, &board) {
                    Ok(d) => {
                        let plan_rec = score_plan_recovery(&plan, &built);
                        let board_rec = score_board_recovery(&board, &built);
                        // Half plan placement, half board
                        // position+colour: each half keeps its
                        // own closeness instead of the old
                        // 1 / 0.5 / 0 coarse steps.
                        let content = (plan_rec.content + board_rec.content) / 2.0;
                        let form = (plan_rec.form + board_rec.form) / 2.0 * separator_factor;
                        (
                            content,
                            form,
                            match d.classification.as_str() {
                                "plan_and_execution_correct" => "plan_and_execution_correct",
                                "plan_correct_execution_failed" => "plan_correct_execution_failed",
                                "board_correct_plan_invalid" => "board_correct_plan_invalid",
                                "plan_unparseable" => "plan_unparseable",
                                _ => "plan_inference_failed",
                            },
                        )
                    }
                    Err(_) => (0.0, 0.0, "malformed"),
                }
            }
            _ => {
                let rec = score_board_recovery(answer, &built);
                let classification = if exact {
                    "exact"
                } else {
                    match parse_board(answer, &built) {
                        Some((pos, _)) => {
                            let n = built.glyphs.len();
                            if rec.right_pos == n && rec.right_colour != n {
                                "right_shape_wrong_colour"
                            } else if !violations(&built.glyphs, &[], &pos, &built.constraints)
                                .is_empty()
                            {
                                "board_violates_rules"
                            } else {
                                "wrong_board"
                            }
                        }
                        // Name preserved; content/form are no
                        // longer zeroed by malformation.
                        None => "malformed_board",
                    }
                };
                (rec.content, rec.form, classification)
            }
        };
        Ok(ExtensionScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: if exact { 1.0 } else { content },
            form_score: if exact { 1.0 } else { form },
            classification: classification.to_string(),
            decoded_answer: None,
        })
    }

    /// Independent certificate check (registry admission):
    /// rebuild the task from seed+params, re-derive the
    /// solution from the stated rules through
    /// `verify_correspondence` (not the construction path),
    /// and require the presented task to match that certified
    /// task exactly — prompt, ideal, uniqueness claim and
    /// certificate metadata. A tampered or merely claimed
    /// certificate verifies as `false`.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if task.extension != self.name() || !task.unique || task.ideal.is_empty() {
            return Ok(false);
        }
        let options = Options::parse(&task.params)?;
        let built = build(task.seed, &options)?;
        // Explicit re-check on the rebuilt stated rules, so
        // this entry point does not merely trust `build`.
        let correspondence = verify_correspondence(&built)?;
        let anticheat_label = match multiplicity_certificate_built(&built) {
            Ok(cert) => cert.label(),
            Err(e) => format!("refused-over-budget:{e}"),
        };
        Ok(
            crate::fairness::raw_task(task).prompt == built.prompt(&options.mode)
                && task.ideal == built.ideal(&options.mode)
                && task.meta("certificate") == Some(built.certificate.as_str())
                && task.meta("anticheat_certificate") == Some(anticheat_label.as_str())
                && task.meta("anticheat_verdict")
                    == Some("diagnostic:declared-residual-generator-knowledge-200/200")
                && task.meta("rules") == Some(built.constraints.len().to_string().as_str())
                && task.meta("size") == Some(built.size.to_string().as_str())
                && task.meta("symbols") == Some(built.glyphs.len().to_string().as_str())
                && correspondence.forced == built.positions
                && correspondence.rules_checked == built.constraints.len(),
        )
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
    #[test]
    fn correspondence_checker_rejects_tampering() {
        let options = Options::parse(&params(&[("level", "10")])).unwrap();
        let built = build(17, &options).unwrap();
        let ok = verify_correspondence(&built).unwrap();
        assert_eq!(ok.forced, built.positions);
        assert_eq!(ok.rules_checked, built.constraints.len());
        assert!(ok.exact_steps >= built.glyphs.len() - 1);

        // No anchor: spanning steps alone do not pin positions
        // (Lean: spanning_without_anchor_not_unique).
        let mut no_anchor = built.clone();
        no_anchor
            .constraints
            .retain(|c| !matches!(c, Constraint::Anchor(..)));
        assert!(verify_correspondence(&no_anchor).is_err());

        // Second anchor elsewhere: inconsistent certificate.
        let mut two_anchors = built.clone();
        let other = (0..built.glyphs.len()).find(|&i| i != ok.anchor).unwrap();
        two_anchors.constraints.push(Constraint::Anchor(
            other,
            built.positions[other].0,
            built.positions[other].1,
        ));
        assert!(verify_correspondence(&two_anchors).is_err());

        // Skeleton removed: exact steps no longer span.
        let mut no_skeleton = built.clone();
        no_skeleton
            .constraints
            .retain(|c| !matches!(c, Constraint::Relative(..)));
        assert!(verify_correspondence(&no_skeleton).is_err());

        // Inconsistent exact step added (certificate with no
        // solution, Lean: certificate_not_existence).
        let mut inconsistent = built.clone();
        inconsistent
            .constraints
            .push(Constraint::Relative(0, 0, 1, 0));
        assert!(verify_correspondence(&inconsistent).is_err());

        // A stated rule the witness violates.
        let mut false_rule = built.clone();
        false_rule.constraints.push(Constraint::Distance(0, 1, 999));
        assert!(verify_correspondence(&false_rule).is_err());

        // Duplicate stated rule.
        let mut duplicate = built.clone();
        duplicate.constraints.push(built.constraints[0].clone());
        assert!(verify_correspondence(&duplicate).is_err());

        // Witness moved: forced reconstruction disagrees.
        let mut moved = built.clone();
        moved.positions.swap(0, 1);
        assert!(verify_correspondence(&moved).is_err());

        // Malformed rule (direction out of range) is loud,
        // never a panic.
        let mut malformed = built.clone();
        malformed
            .constraints
            .push(Constraint::DirectionDistance(0, 1, 99, 1));
        assert!(verify_correspondence(&malformed).is_err());
    }

    #[test]
    fn verify_certificate_rejects_tampered_tasks() {
        let task = RelationalRules
            .generate(23, &params(&[("level", "8")]))
            .unwrap();
        assert!(RelationalRules.verify_certificate(&task).unwrap());
        let mut tampered = task.clone();
        tampered.ideal = tampered.ideal.replacen("..", "R+", 1);
        assert!(!RelationalRules.verify_certificate(&tampered).unwrap());
        let mut tampered = task.clone();
        tampered.prompt.push_str("\nextra rule");
        assert!(!RelationalRules.verify_certificate(&tampered).unwrap());
        let mut tampered = task.clone();
        tampered.unique = false;
        assert!(!RelationalRules.verify_certificate(&tampered).unwrap());
        let mut tampered = task.clone();
        tampered.metadata.retain(|(k, _)| k != "certificate");
        assert!(!RelationalRules.verify_certificate(&tampered).unwrap());
    }

    #[test]
    fn property_grid_seeds_levels_modes_all_certified() {
        // Deterministic fuzz grid: every generated task is
        // unique-claimed only with a verified certificate, the
        // ideal scores verdict 1, and form mutations score 0.
        let modes = ["board", "plan", "plan-board", "oracle-plan", "repair"];
        for (i, seed) in (0..40u64).enumerate() {
            let level = [0usize, 2, 5, 8, 13, 20][i % 6];
            let mode = modes[i % modes.len()];
            let task = RelationalRules
                .generate(
                    seed,
                    &params(&[("level", &level.to_string()), ("mode", mode)]),
                )
                .unwrap();
            assert!(task.unique, "seed {seed} level {level} mode {mode}");
            assert!(
                RelationalRules.verify_certificate(&task).unwrap(),
                "seed {seed} level {level} mode {mode}"
            );
            assert_eq!(
                RelationalRules.score(&task, &task.ideal).unwrap().verdict,
                1.0
            );
            for mutation in [
                format!("{}\n", task.ideal),
                format!("\n{}", task.ideal),
                format!("{}!", task.ideal),
                task.ideal.replacen("..", "R+", 1),
            ] {
                if mutation != task.ideal {
                    let score = RelationalRules.score(&task, &mutation).unwrap();
                    assert_eq!(score.verdict, 0.0, "seed {seed} mode {mode}");
                    assert!((0.0..=1.0).contains(&score.content_score));
                    assert!((0.0..=1.0).contains(&score.form_score));
                }
            }
            // Exact requested rule count (ladder default here).
            let options = Options::parse(&task.params).unwrap();
            let (_, _, rule_target) = options.dims();
            assert_eq!(
                task.meta("rules").unwrap().parse::<usize>().unwrap(),
                rule_target,
                "seed {seed} level {level}"
            );
        }
    }

    #[test]
    fn rule_kind_coverage_and_evaluator_agreement() {
        // Across seeds, the dynamic language really exercises
        // its kinds, and the two independent evaluators agree
        // on witness and on permuted (mostly violating)
        // placements.
        let mut kinds_seen = HashSet::new();
        for seed in 0..60u64 {
            let options = Options::parse(&params(&[("level", "14")])).unwrap();
            let built = build(seed, &options).unwrap();
            for c in &built.constraints {
                kinds_seen.insert(constraint_kind_index(c));
            }
            let mut placements: Vec<Vec<(i32, i32)>> = vec![built
                .positions
                .iter()
                .map(|&(r, c)| (r as i32, c as i32))
                .collect()];
            let mut rotated = placements[0].clone();
            rotated.rotate_left(1);
            placements.push(rotated);
            let mut swapped = placements[0].clone();
            swapped.swap(0, 1);
            placements.push(swapped);
            for pos in placements {
                let partial: Vec<Option<(i32, i32)>> = pos.iter().map(|&cell| Some(cell)).collect();
                for c in &built.constraints {
                    assert_eq!(
                        constraint_holds_independent(c, &pos, built.size),
                        c.check(&partial) == Some(true),
                        "seed {seed} rule {}",
                        c.describe(&built.glyphs)
                    );
                }
            }
        }
        assert!(
            kinds_seen.len() == RULE_KINDS,
            "only {} of {RULE_KINDS} rule kinds exercised: {kinds_seen:?}",
            kinds_seen.len()
        );
    }

    #[test]
    fn audit_count_agrees_on_small_grid() {
        // Exact counting (audit only) confirms exactly one
        // placement on small boards across seeds/rule counts.
        for seed in 0..16u64 {
            for rules in ["6", "12", "20"] {
                let options = Options::parse(&params(&[
                    ("size", "5"),
                    ("symbols", "5"),
                    ("rules", rules),
                ]))
                .unwrap();
                let built = build(seed, &options).unwrap();
                assert_eq!(built.constraints.len(), rules.parse::<usize>().unwrap());
                assert_eq!(
                    audit_count_solutions(built.size, built.glyphs.len(), &built.constraints, 2),
                    1,
                    "seed {seed} rules {rules}"
                );
                assert_eq!(
                    propagate(built.size, built.glyphs.len(), &built.constraints).as_deref(),
                    Some(built.positions.as_slice())
                );
            }
        }
    }

    #[test]
    fn adversarial_replies_never_score_verdict_one() {
        // Board mode: swap occupied cells, recolour, duplicate
        // a symbol, move a symbol onto an empty cell.
        let task = RelationalRules
            .generate(31, &params(&[("level", "8")]))
            .unwrap();
        let options = Options::parse(&task.params).unwrap();
        let built = build(task.seed, &options).unwrap();
        let mut swapped_positions = built.positions.clone();
        swapped_positions.swap(0, 1);
        let render = |positions: &[(usize, usize)], recolour: bool| {
            let mut grid = vec![vec!["..".to_string(); built.size]; built.size];
            for (symbol, &(r, c)) in positions.iter().enumerate() {
                let colour = if recolour && symbol == 0 {
                    COLOURS
                        .iter()
                        .copied()
                        .find(|&x| x != built.law.colour(symbol, r, c))
                        .unwrap()
                } else {
                    built.law.colour(symbol, r, c)
                };
                grid[r][c] = format!("{colour}{}", built.glyphs[symbol]);
            }
            grid.iter()
                .map(|row| row.join(" "))
                .collect::<Vec<_>>()
                .join("\n")
        };
        for reply in [
            render(&swapped_positions, false),
            render(&built.positions, true),
            task.ideal.replacen(&built.token(0), &built.token(1), 1),
        ] {
            assert_ne!(reply, task.ideal);
            assert_eq!(RelationalRules.score(&task, &reply).unwrap().verdict, 0.0);
        }

        // Plan mode: reordered lines are content-perfect but
        // not the canonical rendering the prompt requires;
        // duplicate cell and multi-char glyph are malformed.
        let plan_task = RelationalRules
            .generate(31, &params(&[("level", "8"), ("mode", "plan")]))
            .unwrap();
        let mut lines: Vec<&str> = plan_task.ideal.lines().collect();
        lines.reverse();
        let reordered = lines.join("\n");
        let score = RelationalRules.score(&plan_task, &reordered).unwrap();
        assert_eq!(score.verdict, 0.0);
        assert_eq!(score.content_score, 1.0);
        let first = plan_task.ideal.lines().next().unwrap().to_string();
        let mut dup_lines: Vec<String> = plan_task.ideal.lines().map(|l| l.to_string()).collect();
        let first_cell: Vec<&str> = first.split_whitespace().collect();
        let second_glyph = dup_lines[1].split_whitespace().next().unwrap().to_string();
        dup_lines[1] = format!("{second_glyph} {} {}", first_cell[1], first_cell[2]);
        assert_eq!(
            RelationalRules
                .score(&plan_task, &dup_lines.join("\n"))
                .unwrap()
                .verdict,
            0.0
        );
        let multi_char = plan_task.ideal.replacen(
            &built.glyphs[0].to_string(),
            &format!("{}{}", built.glyphs[0], built.glyphs[0]),
            1,
        );
        assert_eq!(
            RelationalRules
                .score(&plan_task, &multi_char)
                .unwrap()
                .verdict,
            0.0
        );
    }

    #[test]
    fn content_and_form_are_separate_and_recoverable() {
        // Refutations of the old conflation (form = content,
        // malformed = content 0): each case below would have
        // failed under it.
        let approx = |a: f64, b: f64| (a - b).abs() < 1e-9;
        let task = RelationalRules
            .generate(31, &params(&[("level", "8")]))
            .unwrap();
        let options = Options::parse(&task.params).unwrap();
        let built = build(task.seed, &options).unwrap();
        let (n, size) = (built.glyphs.len(), built.size);
        let score = |t: &ExtensionTask, a: &str| RelationalRules.score(t, a).unwrap();

        // Exact: verdict/content/form all 1, every mode.
        for mode in ["board", "plan", "plan-board"] {
            let t = RelationalRules
                .generate(31, &params(&[("level", "8"), ("mode", mode)]))
                .unwrap();
            let s = score(&t, &t.ideal);
            assert_eq!(
                (s.verdict, s.content_score, s.form_score),
                (1.0, 1.0, 1.0),
                "{mode}"
            );
        }

        // Malformed but mostly correct: one row too wide.
        // Content fully recoverable, form drops by the shape
        // factor, verdict stays 0, name preserved.
        let mut lines: Vec<String> = task.ideal.lines().map(|l| l.to_string()).collect();
        lines[0].push_str(" ..");
        let s = score(&task, &lines.join("\n"));
        assert_eq!(s.verdict, 0.0);
        assert!(approx(s.content_score, 1.0), "content {}", s.content_score);
        assert!(
            approx(s.form_score, (size - 1) as f64 / size as f64),
            "form {}",
            s.form_score
        );
        assert_eq!(s.classification, "malformed_board");

        // Glued row (no spaces): positions still recoverable.
        let mut lines: Vec<String> = task.ideal.lines().map(|l| l.to_string()).collect();
        lines[0] = lines[0].replace(' ', "");
        let s = score(&task, &lines.join("\n"));
        assert_eq!(s.verdict, 0.0);
        assert!(
            approx(s.content_score, 1.0),
            "glued content {}",
            s.content_score
        );
        assert!(s.form_score < 0.8, "glued form {}", s.form_score);

        // Invalid colour letter at the right cell: half credit
        // for that symbol, near-perfect form.
        let bad_colour = task
            .ideal
            .replacen(&built.token(0), &format!("Z{}", built.glyphs[0]), 1);
        let s = score(&task, &bad_colour);
        assert!(
            approx(s.content_score, 1.0 - 0.5 / n as f64),
            "{}",
            s.content_score
        );
        assert!(s.form_score < 1.0 && s.form_score > 0.9, "{}", s.form_score);

        // Missing one symbol: content loses exactly that symbol.
        let missing = task.ideal.replacen(&built.token(0), "..", 1);
        let s = score(&task, &missing);
        assert!(
            approx(s.content_score, (n - 1) as f64 / n as f64),
            "{}",
            s.content_score
        );
        assert_eq!(s.classification, "malformed_board");

        // Well-formed but wrong: swap two symbols (colours
        // recomputed by law at the rendered cells). Form 1,
        // content loses exactly the two moved symbols.
        let mut swapped = built.positions.clone();
        swapped.swap(0, 1);
        let mut grid = vec![vec!["..".to_string(); size]; size];
        for (symbol, &(r, c)) in swapped.iter().enumerate() {
            grid[r][c] = format!("{}{}", built.law.colour(symbol, r, c), built.glyphs[symbol]);
        }
        let wrong = grid
            .iter()
            .map(|row| row.join(" "))
            .collect::<Vec<_>>()
            .join("\n");
        let s = score(&task, &wrong);
        assert_eq!(s.verdict, 0.0);
        assert!(approx(s.form_score, 1.0), "wrong form {}", s.form_score);
        assert!(
            approx(s.content_score, (n - 2) as f64 / n as f64),
            "{}",
            s.content_score
        );

        // Right shape, one wrong colour: form 1, half a symbol
        // of content lost, classification preserved.
        let other = COLOURS
            .iter()
            .copied()
            .find(|&c| {
                c != built
                    .law
                    .colour(0, built.positions[0].0, built.positions[0].1)
            })
            .unwrap();
        let recoloured =
            task.ideal
                .replacen(&built.token(0), &format!("{other}{}", built.glyphs[0]), 1);
        let s = score(&task, &recoloured);
        assert!(approx(s.form_score, 1.0));
        assert!(approx(s.content_score, 1.0 - 0.5 / n as f64));
        assert_eq!(s.classification, "right_shape_wrong_colour");

        // Duplicate hedging is bounded: duplicating every
        // symbol once nets exactly half content, never more
        // than the honest placement; full spam clamps to 0.
        let dup_row = (0..n).map(|i| built.token(i)).collect::<Vec<_>>().join(" ");
        let s = score(&task, &format!("{}\n{dup_row}", task.ideal));
        assert_eq!(s.verdict, 0.0);
        assert!(approx(s.content_score, 0.5), "hedge {}", s.content_score);
        let spam = (0..size)
            .map(|r| {
                (0..size)
                    .map(|c| built.token((r * size + c) % n))
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .collect::<Vec<_>>()
            .join("\n");
        let s = score(&task, &spam);
        assert_eq!((s.verdict, s.content_score), (0.0, 0.0), "spam {s:?}");
        assert!(s.form_score <= 0.5, "spam form {}", s.form_score);

        // Empty / garbage / all-empty board.
        for reply in ["", "hello world\nfoo bar baz"] {
            let s = score(&task, reply);
            assert_eq!(
                (s.verdict, s.content_score, s.form_score),
                (0.0, 0.0, 0.0),
                "{reply:?}"
            );
        }
        let empty_board = vec![vec![".."; size].join(" "); size].join("\n");
        let s = score(&task, &empty_board);
        assert_eq!(s.content_score, 0.0);
        assert!(approx(s.form_score, 0.5), "empty form {}", s.form_score);

        // Plan: reordered is content-perfect, form halved;
        // a duplicated line costs half a symbol of content;
        // listing every symbol everywhere clamps to 0.
        let plan_task = RelationalRules
            .generate(31, &params(&[("level", "8"), ("mode", "plan")]))
            .unwrap();
        let mut plan_lines: Vec<&str> = plan_task.ideal.lines().collect();
        plan_lines.reverse();
        let s = score(&plan_task, &plan_lines.join("\n"));
        assert_eq!((s.verdict, s.content_score), (0.0, 1.0));
        assert!(approx(s.form_score, 0.5), "reordered form {}", s.form_score);
        let dup_plan = format!(
            "{}\n{}",
            plan_task.ideal,
            plan_task.ideal.lines().next().unwrap()
        );
        let s = score(&plan_task, &dup_plan);
        assert!(
            approx(s.content_score, 1.0 - 0.5 / n as f64),
            "{}",
            s.content_score
        );
        assert!(s.form_score < 1.0);
        assert_eq!(s.classification, "malformed_plan");
        let mut spam_lines = Vec::new();
        for glyph in built.glyphs.iter().take(n) {
            for r in 0..size {
                for c in 0..size {
                    spam_lines.push(format!("{} {} {}", glyph, r + 1, c + 1));
                }
            }
        }
        let plan_spam = spam_lines.join("\n");
        let s = score(&plan_task, &plan_spam);
        assert_eq!((s.verdict, s.content_score), (0.0, 0.0), "plan spam {s:?}");
        let s = score(&plan_task, "garbage");
        assert_eq!((s.content_score, s.form_score), (0.0, 0.0));

        // Plan-board: halves keep separate closeness. Exact
        // plan + wrong-width board row: content 1, form the
        // mean of the halves; exact plan + well-formed wrong
        // board: form 1, content the mean of 1 and (n-2)/n.
        let pb_task = RelationalRules
            .generate(31, &params(&[("level", "8"), ("mode", "plan-board")]))
            .unwrap();
        let (plan, board) = pb_task.ideal.split_once("\nBOARD\n").unwrap();
        let mut board_lines: Vec<String> = board.lines().map(|l| l.to_string()).collect();
        board_lines[0].push_str(" ..");
        let s = score(
            &pb_task,
            &format!("{plan}\nBOARD\n{}", board_lines.join("\n")),
        );
        assert_eq!(s.verdict, 0.0);
        assert!(
            approx(s.content_score, 1.0),
            "pb content {}",
            s.content_score
        );
        assert!(
            approx(s.form_score, (1.0 + (size - 1) as f64 / size as f64) / 2.0),
            "pb form {}",
            s.form_score
        );
        let s = score(&pb_task, &format!("{plan}\nBOARD\n{wrong}"));
        assert!(approx(s.form_score, 1.0), "pb wrong form {}", s.form_score);
        assert!(
            approx(s.content_score, (1.0 + (n - 2) as f64 / n as f64) / 2.0),
            "pb wrong content {}",
            s.content_score
        );
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        // Adversarial audit (2026-12-20): unknown ink used to be
        // dropped from content recovery, so extra unknown ink on
        // the background scored content 1. It now collapses to a
        // sentinel distinct from every configured glyph, costing
        // the same 0.5 as one extra (duplicate) occurrence.
        let approx = |a: f64, b: f64| (a - b).abs() < 1e-9;
        let task = RelationalRules
            .generate(31, &params(&[("level", "8")]))
            .unwrap();
        let options = Options::parse(&task.params).unwrap();
        let built = build(task.seed, &options).unwrap();
        let (n, size) = (built.glyphs.len(), built.size);
        assert_eq!((n, size), (8, 7));
        let score = |t: &ExtensionTask, a: &str| RelationalRules.score(t, a).unwrap();
        let absent = GLYPHS
            .iter()
            .copied()
            .find(|g| !built.glyphs.contains(g))
            .unwrap();
        let unknown_tokens = [
            "R\u{20ac}".to_string(),
            "\u{20ac}".to_string(),
            "R.".to_string(),
            ".".to_string(),
            "\u{20ac}\u{20ac}".to_string(),
            format!("R{absent}"),
            absent.to_string(),
            "R\u{e9}".to_string(),
            "\u{2605}".to_string(),
        ];

        // Exact ideal stays clean in every mode.
        for mode in ["board", "plan", "plan-board"] {
            let t = RelationalRules
                .generate(31, &params(&[("level", "8"), ("mode", mode)]))
                .unwrap();
            let s = score(&t, &t.ideal);
            assert_eq!(
                (s.verdict, s.content_score, s.form_score),
                (1.0, 1.0, 1.0),
                "{mode}"
            );
        }

        // One unknown cell on the background: half a symbol of
        // content (exactly one duplicate occurrence), form the
        // pre-existing token-validity 48/49, verdict 0. Over
        // ideal ink: the missing symbol plus the same half.
        for token in &unknown_tokens {
            let on_bg = task.ideal.replacen("..", token, 1);
            assert_ne!(on_bg, task.ideal);
            let s = score(&task, &on_bg);
            assert_eq!(s.verdict, 0.0, "bg {token:?}");
            assert!(
                approx(s.content_score, 1.0 - 0.5 / n as f64),
                "bg {token:?} content {}",
                s.content_score
            );
            assert!(
                approx(s.form_score, 48.0 / 49.0),
                "bg {token:?} form {}",
                s.form_score
            );
            assert_eq!(s.classification, "malformed_board", "bg {token:?}");

            let over_ink = task.ideal.replacen(&built.token(0), token, 1);
            let s = score(&task, &over_ink);
            assert_eq!(s.verdict, 0.0, "over ink {token:?}");
            assert!(
                approx(s.content_score, (n as f64 - 1.5) / n as f64),
                "over ink {token:?} content {}",
                s.content_score
            );
            // Token validity 48/49 x completeness 15/16.
            assert!(
                approx(s.form_score, 45.0 / 49.0),
                "over ink {token:?} form {}",
                s.form_score
            );
        }

        // Parity with extra configured ink, and additivity:
        // duplicate alone = unknown alone; both together cost
        // a full symbol. Duplicate-spam penalty is preserved.
        let dup_bg = task.ideal.replacen("..", &built.token(0), 1);
        let s_dup = score(&task, &dup_bg);
        assert!(approx(s_dup.content_score, 1.0 - 0.5 / n as f64));
        let both = dup_bg.replacen("..", "R\u{20ac}", 1);
        let s = score(&task, &both);
        assert!(
            approx(s.content_score, 1.0 - 1.0 / n as f64),
            "dup+unknown content {}",
            s.content_score
        );
        let dup_row = (0..n).map(|i| built.token(i)).collect::<Vec<_>>().join(" ");
        let s = score(&task, &format!("{}\n{dup_row}", task.ideal));
        assert!(approx(s.content_score, 0.5), "dup row {}", s.content_score);
        let unknown_row = vec!["R\u{20ac}"; n].join(" ");
        let s = score(&task, &format!("{}\n{unknown_row}", task.ideal));
        assert!(
            approx(s.content_score, 0.5),
            "unknown row {}",
            s.content_score
        );

        // Unknown ink in every background cell clamps content
        // to 0 (41 background cells x 0.5 against 8 symbols);
        // unknown over every ideal ink is likewise 0.
        let all_bg = task.ideal.replace("..", "R\u{20ac}");
        let s = score(&task, &all_bg);
        assert_eq!((s.verdict, s.content_score), (0.0, 0.0), "all bg {s:?}");
        assert!(
            approx(s.form_score, 8.0 / 49.0),
            "all bg form {}",
            s.form_score
        );
        let mut grid = vec![vec!["..".to_string(); size]; size];
        for &(r, c) in &built.positions {
            grid[r][c] = "R\u{20ac}".to_string();
        }
        let all_ink = grid
            .iter()
            .map(|row| row.join(" "))
            .collect::<Vec<_>>()
            .join("\n");
        let s = score(&task, &all_ink);
        assert_eq!((s.verdict, s.content_score), (0.0, 0.0), "all ink {s:?}");

        // Glued unknown chunks count per chunk; an odd
        // multi-char unknown token in (or appended as) a cell
        // counts once; prose inside a cell counts once, while
        // prose lines outside the board stay form-only.
        for reply in [
            task.ideal.replacen("..", "R\u{20ac}R\u{20ac}", 1),
            format!("{} R\u{20ac}R\u{20ac}", task.ideal),
        ] {
            let s = score(&task, &reply);
            assert!(
                approx(s.content_score, 1.0 - 1.0 / n as f64),
                "glued unknown content {}",
                s.content_score
            );
        }
        // Invalid-colour glued known glyphs are not free
        // either, inside or outside the board.
        let invalid_glued = format!("Z{0}Z{0}", built.glyphs[0]);
        for reply in [
            task.ideal.replacen("..", &invalid_glued, 1),
            format!("{} {invalid_glued}", task.ideal),
        ] {
            let s = score(&task, &reply);
            assert!(
                approx(s.content_score, 1.0 - 0.5 / n as f64),
                "invalid-colour glued content {}",
                s.content_score
            );
        }
        for reply in [
            task.ideal.replacen("..", "\u{20ac}\u{20ac}\u{20ac}", 1),
            task.ideal.replacen("..", "R\u{20ac}\u{20ac}", 1),
            task.ideal.replacen("..", "hello", 1),
            format!("{} \u{20ac}\u{20ac}\u{20ac}", task.ideal),
        ] {
            let s = score(&task, &reply);
            assert_eq!(s.verdict, 0.0);
            assert!(
                approx(s.content_score, 1.0 - 0.5 / n as f64),
                "multi-char/prose cell content {}",
                s.content_score
            );
        }
        let s = score(&task, &format!("{}\nhello world", task.ideal));
        assert_eq!((s.verdict, s.content_score), (0.0, 1.0), "prose {s:?}");
        assert!(s.form_score < 1.0);

        // Plan mode: an extra unknown-glyph line costs the
        // same half symbol as a duplicated line (form the
        // pre-existing 64/81); replacing a glyph costs the
        // missing symbol plus the half; all-unknown is 0.
        let plan_task = RelationalRules
            .generate(31, &params(&[("level", "8"), ("mode", "plan")]))
            .unwrap();
        for glyph in ["\u{20ac}", ".", "\u{20ac}\u{20ac}", "\u{e9}"] {
            let extra = format!("{}\n{glyph} 1 1", plan_task.ideal);
            let s = score(&plan_task, &extra);
            assert_eq!(s.verdict, 0.0, "plan extra {glyph:?}");
            assert!(
                approx(s.content_score, 1.0 - 0.5 / n as f64),
                "plan extra {glyph:?} content {}",
                s.content_score
            );
            assert!(
                approx(s.form_score, 64.0 / 81.0),
                "plan extra {glyph:?} form {}",
                s.form_score
            );
        }
        let absent_line = format!("{}\n{absent} 1 1", plan_task.ideal);
        let s = score(&plan_task, &absent_line);
        assert!(approx(s.content_score, 1.0 - 0.5 / n as f64));
        let mut plan_lines: Vec<String> = plan_task.ideal.lines().map(|l| l.to_string()).collect();
        let first: Vec<&str> = plan_lines[0].split_whitespace().collect();
        plan_lines[0] = format!("\u{20ac} {} {}", first[1], first[2]);
        let s = score(&plan_task, &plan_lines.join("\n"));
        assert!(
            approx(s.content_score, (n as f64 - 1.5) / n as f64),
            "plan over ink content {}",
            s.content_score
        );
        assert!(
            approx(s.form_score, 105.0 / 128.0),
            "plan over ink form {}",
            s.form_score
        );
        let all_unknown_plan = plan_task
            .ideal
            .lines()
            .map(|line| {
                let parts: Vec<&str> = line.split_whitespace().collect();
                format!("\u{20ac} {} {}", parts[1], parts[2])
            })
            .collect::<Vec<_>>()
            .join("\n");
        let s = score(&plan_task, &all_unknown_plan);
        assert_eq!((s.verdict, s.content_score), (0.0, 0.0));
        // Out-of-range unknown placement counts, exactly like
        // an out-of-range duplicated configured line.
        let s = score(&plan_task, &format!("{}\n\u{20ac} 99 99", plan_task.ideal));
        assert!(approx(s.content_score, 1.0 - 0.5 / n as f64));
        assert!(approx(s.form_score, 64.0 / 81.0));
        // Unknown glyph with unparseable coordinates is not a
        // placement claim, exactly like a configured glyph
        // with unparseable coordinates: form-only.
        let s = score(&plan_task, &format!("{}\n\u{20ac} x y", plan_task.ideal));
        assert_eq!((s.verdict, s.content_score), (0.0, 1.0));
        assert!(s.form_score < 1.0);

        // Plan-board: either half carrying one unknown cell
        // loses half of that half's half-symbol cost.
        let pb_task = RelationalRules
            .generate(31, &params(&[("level", "8"), ("mode", "plan-board")]))
            .unwrap();
        let (plan, board) = pb_task.ideal.split_once("\nBOARD\n").unwrap();
        let expected = (1.0 + (1.0 - 0.5 / n as f64)) / 2.0;
        let s = score(
            &pb_task,
            &format!("{plan}\nBOARD\n{}", board.replacen("..", "R\u{20ac}", 1)),
        );
        assert!(
            approx(s.content_score, expected),
            "pb board unknown {}",
            s.content_score
        );
        let s = score(&pb_task, &format!("{plan}\n\u{20ac} 1 1\nBOARD\n{board}"));
        assert!(
            approx(s.content_score, expected),
            "pb plan unknown {}",
            s.content_score
        );

        // Seed sweep: exact ideal clean, one background
        // unknown cell costs exactly half a symbol everywhere.
        for seed in 0..20u64 {
            let t = RelationalRules
                .generate(seed, &params(&[("level", "8")]))
                .unwrap();
            let s = score(&t, &t.ideal);
            assert_eq!(
                (s.verdict, s.content_score, s.form_score),
                (1.0, 1.0, 1.0),
                "seed {seed} exact"
            );
            let s = score(&t, &t.ideal.replacen("..", "R\u{20ac}", 1));
            assert_eq!(s.verdict, 0.0, "seed {seed}");
            assert!(
                approx(s.content_score, 1.0 - 0.5 / n as f64),
                "seed {seed} unknown bg content {}",
                s.content_score
            );
        }
    }

    #[test]
    fn unrepresentable_symbols_rejected_at_construction() {
        // '.' / space / multi-char symbols cannot be configured:
        // glyphs come only from the fixed pool (single chars,
        // no '.' empty marker, no whitespace, distinct), the
        // `symbols` parameter is a count, unknown parameters
        // are loud, and a directly tampered glyph list is
        // rejected by the correspondence checker.
        let mut glyphs_seen = HashSet::new();
        for g in GLYPHS {
            assert!(g != '.' && !g.is_whitespace(), "pool glyph {g:?}");
            assert!(glyphs_seen.insert(g), "pool glyph {g:?} duplicated");
        }
        let mut colours_seen = HashSet::new();
        for c in COLOURS {
            assert!(c != '.' && !c.is_whitespace(), "colour {c:?}");
            assert!(colours_seen.insert(c), "colour {c:?} duplicated");
        }
        for pairs in [
            vec![("glyph", ".")],
            vec![("glyph", " ")],
            vec![("glyph", "++")],
            vec![("symbols", ".")],
            vec![("symbols", " ")],
            vec![("symbols", "++")],
            vec![("symbols", "\u{20ac}")],
            vec![("level", "..")],
        ] {
            assert!(
                Options::parse(&params(&pairs)).is_err(),
                "params {pairs:?} must be rejected"
            );
            assert!(
                RelationalRules.generate(3, &params(&pairs)).is_err(),
                "generate {pairs:?} must be rejected"
            );
        }
        let options = Options::parse(&params(&[("level", "8")])).unwrap();
        let built = build(31, &options).unwrap();
        for bad in ['.', ' ', '\t', '\u{20ac}'] {
            let mut tampered = built.clone();
            tampered.glyphs[0] = bad;
            assert!(
                verify_correspondence(&tampered).is_err(),
                "glyph {bad:?} must be rejected"
            );
        }
        let mut duplicated = built.clone();
        duplicated.glyphs[0] = duplicated.glyphs[1];
        assert!(verify_correspondence(&duplicated).is_err());
    }

    #[test]
    fn rule_count_is_exact_or_loud() {
        // Below the certificate minimum: loud, not silently more.
        assert!(RelationalRules
            .generate(
                3,
                &params(&[("size", "6"), ("symbols", "6"), ("rules", "5")])
            )
            .is_err());
        // Within the coarse feasible bound but beyond the true
        // distinct-rule pool of a tiny board: loud, not fewer.
        assert!(RelationalRules
            .generate(
                3,
                &params(&[("size", "4"), ("symbols", "3"), ("rules", "200")])
            )
            .is_err());
        // Exact counts honoured.
        for rules in [10usize, 25, 60] {
            let task = RelationalRules
                .generate(
                    9,
                    &params(&[("level", "12"), ("rules", &rules.to_string())]),
                )
                .unwrap();
            assert_eq!(task.meta("rules").unwrap().parse::<usize>().unwrap(), rules);
        }
        // Extreme level parameter: loud bound, no overflow panic.
        assert!(RelationalRules
            .generate(1, &params(&[("level", "1000000")]))
            .is_err());
    }

    #[test]
    fn wording_matches_semantics() {
        let glyphs = ['+', '#'];
        assert!(Constraint::RowOffset(0, 1, 0)
            .describe(&glyphs)
            .contains("level with"));
        assert!(Constraint::ColOffset(0, 1, 0)
            .describe(&glyphs)
            .contains("aligned with"));
        assert!(Constraint::AllowedSides(0, 0b0111)
            .describe(&glyphs)
            .contains("cardinal neighbour"));
        let forbidden = Constraint::ForbiddenSide(0, 1, 0, 3).describe(&glyphs);
        assert!(forbidden.contains("exact ray above +"), "{forbidden}");
        assert!(forbidden.contains("distance from 1 to 3"), "{forbidden}");
        assert!(!forbidden.contains("within 3 cell(s) above"), "{forbidden}");
        let law = ColourLaw {
            kind: 0,
            colours: vec!['O', 'S'],
        };
        let text = law.describe(&glyphs);
        assert!(text.contains("palette = [O S]"));
        assert!(!text.contains("R=red"));
    }

    #[test]
    fn break_score_clamped_to_documented_range() {
        let report = break_report(&[(25, false), (30, false)]);
        assert_eq!(report.threshold_score, 100.0);
        assert!(report.score_interval.1 <= 100.0);
        // Huge range, small count: allocation stays bounded.
        let allocation = break_allocation(5, 0, usize::MAX / 2);
        assert_eq!(allocation.len(), 5);
        // Full-range span: hi-lo+1 overflowed before the u128 fix.
        let full = break_allocation(5, 0, usize::MAX);
        assert_eq!(full.len(), 5);
        // Middle-outward over the full range: centre is MAX/2.
        assert!(full.contains(&(usize::MAX / 2)), "{full:?}");
    }

    #[test]
    fn break_report_empty_is_no_data_never_not_broken() {
        // Regression (2026-12-20 audit): zero attempts used to
        // report not_broken_within_range, score 100, interval
        // (0, 100) -- no evidence reading as a positive finding.
        let report = break_report(&[]);
        assert!(report.no_data);
        assert_eq!(report.status, "no_data");
        assert_eq!(report.attempted, 0);
        assert_eq!(report.passes, 0);
        assert_eq!(report.breaking_level, None);
        assert_eq!(report.last_pass_level, None);
        assert!(report.threshold_score.is_nan());
        assert!(report.score_interval.0.is_nan() && report.score_interval.1.is_nan());
        assert_eq!(report.threshold_score_opt(), None);
        assert_eq!(report.score_interval_opt(), None);
        assert_eq!(report.monotonicity_violations, 0);
        assert_eq!(report.distinct_levels, 0);
        assert!(report.input_sorted);
    }

    #[test]
    fn break_report_non_monotone_evidence_is_loudly_qualified() {
        // Fail at the floor, pass above, nothing above the pass:
        // sustained-zero threshold is absent, but the plain
        // not_broken label at score 100 hid the floor failure.
        let report = break_report(&[(0, false), (5, true)]);
        assert_eq!(report.status, "not_broken_within_range_non_monotone");
        assert_eq!(report.monotonicity_violations, 1);
        assert_eq!(report.breaking_level, None);
        assert!(!report.no_data);
        assert_eq!(report.threshold_score_opt(), Some(100.0));
        // Stray pass inside the zero region: same sustained-zero
        // breaking level as before (16), now qualified, with
        // the discordant pairs counted (fails at 10..=14 below
        // the pass at 15).
        let mut results: Vec<(usize, bool)> = (0..=20).map(|l| (l, l < 10)).collect();
        results.push((15, true));
        let report = break_report(&results);
        assert_eq!(report.breaking_level, Some(16));
        assert_eq!(report.status, "broken_non_monotone");
        assert_eq!(report.monotonicity_violations, 5);
        // Same-level pass+failure mixture is not a violation
        // (no failure strictly below a pass), and the mixed
        // level cannot be the breaking level.
        let report = break_report(&[(5, true), (5, false), (6, false)]);
        assert_eq!(report.monotonicity_violations, 0);
        assert_eq!(report.status, "broken");
        assert_eq!(report.breaking_level, Some(6));
        assert_eq!(report.distinct_levels, 2);
        assert_eq!(report.attempted, 3);
    }

    #[test]
    fn break_report_order_and_duplicates_are_explicit_not_silent() {
        // Any order, duplicates as separate attempts: every
        // field except input_sorted/attempted/passes is
        // invariant, and the flags say what arrived.
        let monotone: Vec<(usize, bool)> = (0..=12).map(|l| (l, l < 8)).collect();
        let base = break_report(&monotone);
        assert!(base.input_sorted);
        assert_eq!(base.distinct_levels, 13);
        let mut shuffled = monotone.clone();
        shuffled.reverse();
        shuffled.extend(monotone.iter().copied());
        let report = break_report(&shuffled);
        assert!(!report.input_sorted);
        assert_eq!(report.attempted, 26);
        assert_eq!(report.passes, 16);
        assert_eq!(report.distinct_levels, 13);
        assert_eq!(report.breaking_level, base.breaking_level);
        assert_eq!(report.last_pass_level, base.last_pass_level);
        assert_eq!(report.threshold_score, base.threshold_score);
        assert_eq!(report.score_interval, base.score_interval);
        assert_eq!(report.status, base.status);
        assert_eq!(report.monotonicity_violations, 0);
        // Permutations of non-monotone evidence agree on every
        // field except input_sorted.
        let evidence = [(0, false), (3, true), (3, false), (7, true), (9, false)];
        let reference = break_report(&evidence);
        for shift in 0..evidence.len() {
            let rotated: Vec<(usize, bool)> = (0..evidence.len())
                .map(|i| evidence[(i + shift) % evidence.len()])
                .collect();
            let report = break_report(&rotated);
            assert_eq!(report.breaking_level, reference.breaking_level);
            assert_eq!(report.status, reference.status);
            assert_eq!(
                report.monotonicity_violations,
                reference.monotonicity_violations
            );
            assert_eq!(report.threshold_score, reference.threshold_score);
        }
        assert_eq!(reference.status, "broken_non_monotone");
        assert!(reference.monotonicity_violations > 0);
    }

    #[test]
    fn break_report_monotone_fingerprint_unchanged() {
        // Byte-identical pre-existing fields for valid monotone
        // evidence, fingerprinted before the no_data change
        // (2026-12-20): FNV-1a over the formatted fields of
        // five monotone reports.
        let mut text = String::new();
        for results in [
            (0..=12usize).map(|l| (l, l < 8)).collect::<Vec<_>>(),
            vec![(0, true), (5, true), (10, true)],
            vec![(2, false), (3, false)],
            vec![(25, false), (30, false)],
            (0..=20usize).map(|l| (l, l <= 9)).collect::<Vec<_>>(),
        ] {
            let r = break_report(&results);
            assert!(!r.no_data && r.monotonicity_violations == 0);
            text.push_str(&format!(
                "{:?}|{}|{}|{:?}|{:?}|{}|{};",
                r.attempted,
                r.passes,
                r.status,
                r.breaking_level,
                r.last_pass_level,
                r.threshold_score,
                r.score_interval.0
            ));
            text.push_str(&format!("{};", r.score_interval.1));
        }
        let hash = engine_core::fnv1a(&text);
        assert_eq!(hash, 0xb55e_45d7_d794_0174);
    }
}
