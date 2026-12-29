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
//! moment. Threshold redesign (blue C2, 2026-12-28, different
//! root after blue C measured drop-one-clue exact solve
//! 322/400 and multiplicity floors 0/400): the default form
//! states exactly one clue per symbol -- one anchor plus one
//! wrap-around affine locator per other symbol, forming a
//! tree. There are no weak/redundant rules to ignore: the
//! locator tree is the whole clue set, every clue is
//! necessary, and issuance refuses (retries, then loud error)
//! any candidate where dropping a single clue leaves fewer
//! than 32 completions. By monotonicity every proper subset
//! then leaves at least 32 completions, while the full set
//! propagates to exactly one placement. Witness positions
//! are uniform over distinct cells and tree/matrix choices
//! are independent of positions, so conditional on any
//! proper subset the ideal is uniform over its completions:
//! no partial-ignore guess (first-completion, MAP, or
//! generator-aware) beats 1/32 in expectation. A dense
//! explicit rule count (rules > symbols) cannot meet that
//! bound -- each necessary clue must cut the completion
//! count by its floor factor, and the placement entropy
//! bounds how many such clues exist -- so that form keeps
//! the old joint-core/complete-core construction and is
//! labelled diagnostic / not headline-eligible on every
//! task; it is never issued as threshold form.
//!
//! Correspondence audit: `verify_correspondence` re-checks
//! every stated rule with an independently written evaluator,
//! forbids compact exact kinds, and certifies uniqueness as
//! above. It is a checker, not a proof of the Rust binary;
//! the Lean theorems remain an abstract guarantee for the old
//! certificate language and do not by themselves prove this
//! generator's joint-core form.
//!
//! Modes separate plan inference from execution:
//! `board` (rules -> board), `plan` (rules -> placement plan),
//! `plan-board` (plan lines, then board), `oracle-plan`
//! (verified plan given -> render board), and `repair`
//! (violating board given -> corrected board). Verdict
//! metadata is per mode (blue C3): only board-mode
//! threshold inference is headline-eligible-pending;
//! oracle-plan/repair (answer given or one swap away) and
//! the unmeasured plan/plan-board modes are diagnostic /
//! not headline-eligible. Diagnostics are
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
/// Colour letters available to the colour law: 41 letters,
/// a prime palette size. Root B retry 1 (yellow lock
/// RootB-yellow-3-retry1, 2026-12-29, Option B 48x20,
/// Formula P): every standalone coefficient is stated as
/// one atomic glyph from the fixed ordered 960-glyph
/// codebook shared with spatial issuance
/// (`crate::general::ROOTB_CODEBOOK`, 48 lines of 20
/// glyphs, no digit label per glyph/line/block), value =
/// 10000 + 93*position, positions 1..=959 drawn, values
/// 10093..=99187 inside 10000..=99999. No per-coefficient
/// decimal value or position is printed in digits and there
/// is no glyph=value table (lock F1). Design arithmetic
/// frozen in blue2/DESIGN.md / design.json before
/// flip-after: nonzero support 936 positions per
/// coefficient (23 zero-residue positions never drawn),
/// K_coeff=51, 40 effective nonzero residues, every named
/// conditional/representation/formula share <= 5.5% and
/// top-K <= 8%, except subset-sort-first2-desc, the
/// identity on every glyph by selection, declared an
/// equivalence in DESIGN.md. Declared difficulty change:
/// glyph lookup/counting over 959 positions plus affine
/// decoding; real-model difficulty unmeasured. Nested
/// layers share this colour law and codebook presentation
/// with prime palette sizes 7..=23 by level (nested excluded
/// from the claim); standalone palette is 41 at every
/// level.
const COLOURS: [char; 41] = [
    'R', 'G', 'B', 'Y', 'P', 'W', 'O', 'C', 'M', 'L', 'N', 'S', 'A', 'D', 'E', 'F', 'H', 'I', 'J',
    'K', 'Q', 'T', 'U', 'V', 'X', 'a', 'b', 'd', 'e', 'f', 'g', 'h', 'j', 'q', 'r', 't', 'v', 'w',
    'x', 'y', 'z',
];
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
    /// Colour palette size; standalone issuance defaults to
    /// the full prime 41, nested layers pass prime 7..=23 by level.
    palette: Option<usize>,
}

impl Options {
    fn parse(params: &ExtensionParams) -> Result<Options, String> {
        reject_unknown_params(
            params,
            &["level", "mode", "size", "symbols", "rules", "palette"],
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
            palette: num("palette", 7, COLOURS.len())?,
        })
    }

    /// Adaptive difficulty: level drives board size, symbol
    /// count and colour-law complexity together. Explicit
    /// parameters override the ladder per axis.
    fn dims(&self) -> (usize, usize, usize) {
        let plan = self.plan();
        (plan.size, plan.symbols, plan.rules)
    }

    /// Threshold plan (blue C2): the default form states
    /// exactly one clue per symbol (anchor + locator tree),
    /// so `rules == symbols`. An explicit rule count at or
    /// below the threshold symbol cap becomes the symbol
    /// count (each clue locates one more symbol); an explicit
    /// dense count (`rules > symbols`, both given, or beyond
    /// the cap) selects the diagnostic joint-core form,
    /// labelled not headline-eligible at issuance.
    fn plan(&self) -> Plan {
        let ladder_size = 9usize.saturating_add(self.level / 4);
        let ladder_symbols = 4usize.saturating_add(self.level / 2).min(GLYPHS.len());
        let threshold_size = |symbols: usize| {
            // Board large enough that a freed subtree has at
            // least 32 placements: cells must exceed the
            // collision exclusions by a wide margin.
            let root = (symbols as f64).sqrt().ceil() as usize;
            ladder_size.max(6usize.saturating_add(root.saturating_mul(3) / 2))
        };
        match (self.symbols, self.rules) {
            (Some(symbols), Some(rules)) if rules == symbols => Plan {
                size: self.size.unwrap_or_else(|| threshold_size(symbols)),
                symbols,
                rules,
                threshold: true,
            },
            (Some(symbols), Some(rules)) => Plan {
                size: self.size.unwrap_or(ladder_size),
                symbols,
                rules,
                threshold: false,
            },
            (Some(symbols), None) => Plan {
                size: self.size.unwrap_or_else(|| threshold_size(symbols)),
                symbols,
                rules: symbols,
                threshold: true,
            },
            (None, Some(rules)) if rules <= THRESHOLD_SYMBOL_CAP => Plan {
                size: self.size.unwrap_or_else(|| threshold_size(rules)),
                symbols: rules,
                rules,
                threshold: true,
            },
            (None, Some(rules)) => Plan {
                size: self.size.unwrap_or(ladder_size),
                symbols: ladder_symbols.min(
                    self.size
                        .unwrap_or(ladder_size)
                        .saturating_mul(self.size.unwrap_or(ladder_size))
                        / 2,
                ),
                rules,
                threshold: false,
            },
            (None, None) if ladder_symbols <= THRESHOLD_SYMBOL_CAP => Plan {
                size: self.size.unwrap_or_else(|| threshold_size(ladder_symbols)),
                symbols: ladder_symbols,
                rules: ladder_symbols,
                threshold: true,
            },
            (None, None) => Plan {
                size: self.size.unwrap_or(ladder_size),
                symbols: ladder_symbols,
                rules: (6usize.saturating_add(self.level.saturating_mul(2)))
                    .max(ladder_symbols.saturating_mul(2).saturating_add(4)),
                threshold: false,
            },
        }
    }
}

/// Symbol cap for the threshold form on the default ladder
/// and for rule-count-as-symbol-count requests. Beyond it
/// the diagnostic dense form is used (explicit equal
/// symbols/rules requests still get threshold form).
const THRESHOLD_SYMBOL_CAP: usize = 20;
/// Drop-one-clue completion floor for threshold issuance:
/// every clue necessary with at least this many completions
/// without it (the per-component floor, so proper subsets
/// and drop-component subsets clear it too).
const THRESHOLD_DROP_ONE_FLOOR: usize = 32;

/// Resolved generation plan: dimensions plus which form
/// (threshold vs diagnostic dense) issuance must produce.
#[derive(Clone, Copy, Debug)]
struct Plan {
    size: usize,
    symbols: usize,
    rules: usize,
    threshold: bool,
}

/// One dynamic constraint over symbol placements.
/// Indices refer to the task's symbol list.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[allow(dead_code)] // forbidden kinds retained for the checker/tamper tests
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
    /// The topmost occupied cell is in this row (absolute
    /// reference, weak: it pins no symbol by itself).
    TopmostRow(usize),
    /// The leftmost occupied cell is in this column.
    LeftmostCol(usize),
    /// Threshold locator: child position is an affine map of
    /// the parent position modulo the board size (wrap-around
    /// rows/columns counted from 0):
    /// row(child) = (c0*row(parent) + c1*col(parent) + c2) mod m,
    /// col(child) = (c3*row(parent) + c4*col(parent) + c5) mod m.
    /// The matrix [[c0,c1],[c3,c4]] is invertible modulo m, so
    /// the clue determines each endpoint from the other.
    WrapLocator(usize, usize, [i32; 6], usize),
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
            Constraint::TopmostRow(r) => {
                format!("the topmost occupied cell is in row {}", r + 1)
            }
            Constraint::LeftmostCol(c) => {
                format!("the leftmost occupied cell is in column {}", c + 1)
            }
            Constraint::WrapLocator(a, b, coeff, modulus) => format!(
                "row({}) = ({}) mod {} and column({}) = ({}) mod {}",
                g(a),
                affine_expr(coeff[0], coeff[1], coeff[2], g(b)),
                modulus,
                g(a),
                affine_expr(coeff[3], coeff[4], coeff[5], g(b)),
                modulus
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
            Constraint::TopmostRow(r) => {
                if pos.iter().flatten().any(|y| y.0 < r as i32) {
                    Some(false)
                } else if pos.iter().any(|q| q.is_none()) {
                    None
                } else {
                    Some(pos.iter().flatten().map(|y| y.0).min() == Some(r as i32))
                }
            }
            Constraint::LeftmostCol(c) => {
                if pos.iter().flatten().any(|y| y.1 < c as i32) {
                    Some(false)
                } else if pos.iter().any(|q| q.is_none()) {
                    None
                } else {
                    Some(pos.iter().flatten().map(|y| y.1).min() == Some(c as i32))
                }
            }
            Constraint::WrapLocator(a, b, coeff, modulus) => {
                pair(a, b).map(|(x, y)| x == wrap_apply(&coeff, y, modulus))
            }
        }
    }
}

/// Render one affine row/column expression over a parent
/// glyph, e.g. `row(B) - column(B) + 5`. Zero terms are
/// omitted; an all-zero expression renders as its constant.
fn affine_expr(row_coeff: i32, col_coeff: i32, constant: i32, parent: char) -> String {
    let mut terms: Vec<String> = Vec::new();
    for (coeff, name) in [(row_coeff, "row"), (col_coeff, "column")] {
        match coeff {
            0 => {}
            1 => terms.push(format!("{name}({parent})")),
            -1 => terms.push(format!("-{name}({parent})")),
            k => terms.push(format!("{k}*{name}({parent})")),
        }
    }
    if constant != 0 || terms.is_empty() {
        terms.push(constant.to_string());
    }
    let mut out = terms.remove(0);
    for term in terms {
        if let Some(rest) = term.strip_prefix('-') {
            out.push_str(" - ");
            out.push_str(rest);
        } else {
            out.push_str(" + ");
            out.push_str(&term);
        }
    }
    out
}

/// Apply a wrap-locator affine map modulo `modulus`.
fn wrap_apply(coeff: &[i32; 6], parent: (i32, i32), modulus: usize) -> (i32, i32) {
    let m = modulus as i32;
    (
        (coeff[0] * parent.0 + coeff[1] * parent.1 + coeff[2]).rem_euclid(m),
        (coeff[3] * parent.0 + coeff[4] * parent.1 + coeff[5]).rem_euclid(m),
    )
}

/// Determinant of a locator matrix.
fn wrap_det(coeff: &[i32; 6]) -> i32 {
    coeff[0] * coeff[4] - coeff[1] * coeff[3]
}

/// Modular inverse of `a` modulo `m`, if it exists.
fn mod_inverse(a: i32, m: i32) -> Option<i32> {
    if m <= 1 {
        return None;
    }
    let (mut old_r, mut r) = (a.rem_euclid(m), m);
    let (mut old_s, mut s) = (1i32, 0i32);
    while r != 0 {
        let q = old_r / r;
        (old_r, r) = (r, old_r - q * r);
        (old_s, s) = (s, old_s - q * s);
    }
    if old_r != 1 {
        None
    } else {
        Some(old_s.rem_euclid(m))
    }
}

/// Invert a wrap locator: parent cell from child cell.
/// `None` when the matrix is not invertible modulo the
/// board size (a malformed clue, refused at certification).
fn wrap_invert(coeff: &[i32; 6], child: (i32, i32), modulus: usize) -> Option<(i32, i32)> {
    let m = modulus as i32;
    let det_inv = mod_inverse(wrap_det(coeff), m)?;
    let (dr, dc) = (child.0 - coeff[2], child.1 - coeff[5]);
    Some((
        (det_inv * (coeff[4] * dr - coeff[1] * dc)).rem_euclid(m),
        (det_inv * (-coeff[3] * dr + coeff[0] * dc)).rem_euclid(m),
    ))
}

/// True iff this is threshold form: only anchor + wrap
/// locators, exactly one clue per symbol.
fn is_threshold_form(constraints: &[Constraint], symbols: usize) -> bool {
    constraints.len() == symbols
        && constraints
            .iter()
            .all(|c| matches!(c, Constraint::Anchor(..) | Constraint::WrapLocator(..)))
        && constraints
            .iter()
            .filter(|c| matches!(c, Constraint::Anchor(..)))
            .count()
            == 1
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
        Constraint::TopmostRow(..) => 15,
        Constraint::LeftmostCol(..) => 16,
        Constraint::WrapLocator(..) => 17,
    }
}

/// Number of distinct rule kinds in the language above.
const RULE_KINDS: usize = 18;
/// Kinds stated in the diagnostic dense form (joint-core
/// redesign, 2026-12-28): anchor/exact-relative/direction-
/// distance are forbidden there (compact reconstruction
/// leak), leaving 12 stated kinds (row/column counts also
/// unstated). Threshold form states 2 kinds (anchor + wrap
/// locator) and nothing else.
#[cfg(test)]
const STATED_RULE_KINDS: usize = 12;

/// Core component kinds: diagnostic offset trees + pins, and
/// the threshold anchor + locator tree (the whole clue set
/// there); every other stated kind is the weak component.
fn is_core_constraint(c: &Constraint) -> bool {
    matches!(
        c,
        Constraint::RowOffset(..)
            | Constraint::ColOffset(..)
            | Constraint::TopmostRow(..)
            | Constraint::LeftmostCol(..)
            | Constraint::Anchor(..)
            | Constraint::WrapLocator(..)
    )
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
    /// Affine coefficients (A, B, C, D) as decoded values:
    /// palette index =
    /// (A*row + B*column + C*symbol + D) mod palette_len.
    /// Issuance states each coefficient as one codebook
    /// glyph (Root B; see COLOURS), value = 10000 +
    /// 93*position; only residues mod palette_len affect
    /// colours.
    /// Blue B7 (red3 hole) + B8: every issuance — standalone
    /// and nested layers alike — draws the coefficients per
    /// task from the whole residue space. With only the 5
    /// legacy formulas a fixed guess scored 34-44/200
    /// standalone and 128/600 nested layers by construction.
    /// The 5 legacy formulas are the special cases below.
    coeff: [usize; 4],
    colours: Vec<char>,
}

/// The 5 legacy colour formulas as affine coefficients.
/// Test-only since blue B8: no issuance path draws from
/// these five any more; they remain as named fixed guesses.
#[cfg(test)]
fn legacy_colour_coeff(kind: usize) -> [usize; 4] {
    match kind {
        0 => [1, 1, 0, 0],
        1 => [1, 0, 1, 0],
        2 => [0, 1, 1, 0],
        3 => [2, 1, 1, 0],
        _ => [1, 2, 3, 0],
    }
}

impl ColourLaw {
    fn colour(&self, symbol: usize, row: usize, col: usize) -> char {
        let n = self.colours.len();
        let index =
            (self.coeff[0] * row + self.coeff[1] * col + self.coeff[2] * symbol + self.coeff[3])
                % n;
        self.colours[index]
    }

    fn describe(&self, glyphs: &[char]) -> String {
        let palette: Vec<String> = self.colours.iter().map(|c| c.to_string()).collect();
        let order: Vec<String> = glyphs.iter().map(|g| g.to_string()).collect();
        // Root B issuance form: every coefficient in the
        // codebook support is stated as one glyph, with the
        // ordered codebook and the shared BASE/STEP rule;
        // no per-coefficient digits anywhere. Manual/test
        // laws outside the issuance support keep their
        // legacy formula text (never issued).
        let positions: Vec<Option<usize>> =
            self.coeff.iter().map(|&v| coeff_position(v)).collect();
        if positions.iter().all(|p| p.is_some()) {
            let g: Vec<char> = positions
                .iter()
                .map(|p| crate::general::rootb_glyph(p.unwrap()))
                .collect();
            return format!(
                "COLOUR LAW: rows and columns count from 0. Symbol index counts from 0 in this list: {}. Codebook: the next 48 lines each list 20 glyphs separated by single spaces, in order. Counting from 0, the first glyph is position 0, the second is position 1, and so on through all 960 glyphs. A glyph at position p stands for the value {} + {}*p. No other value is assigned to a glyph.\n{}\nThe colour of a symbol at (row, column) is palette[({}*row + {}*column + {}*symbol index + {}) mod {}], palette = [{}], with palette indices counting from 0. Use exactly these palette letters as the colour letter of each occupied cell.",
                order.join(" "),
                REL_BASE,
                REL_STEP,
                crate::general::rootb_codebook_text(),
                g[0],
                g[1],
                g[2],
                g[3],
                self.colours.len(),
                palette.join(" ")
            );
        }
        let formula = match self.coeff {
            [1, 1, 0, 0] => "(row + column)".to_string(),
            [1, 0, 1, 0] => "(row + symbol index)".to_string(),
            [0, 1, 1, 0] => "(column + symbol index)".to_string(),
            [2, 1, 1, 0] => "(2*row + column + symbol index)".to_string(),
            [1, 2, 3, 0] => "(row + 2*column + 3*symbol index)".to_string(),
            [a, b, c, d] => {
                format!("({a}*row + {b}*column + {c}*symbol index + {d})")
            }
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

/// Trial-division primality for palette sizes (issuance
/// palette is prime; manual/test laws may be composite).
fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2usize;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

/// Rank over Z_p (p prime) of the affine design rows
/// [row, column, symbol, 1] for the occupied cells, by
/// Gaussian elimination. Rank 4 means the stated
/// coefficients are the unique affine tuple matching the
/// colours; below 4 a different tuple matches too.
fn affine_row_rank(positions: &[(usize, usize)], p: usize) -> usize {
    let mut rows: Vec<[usize; 4]> = positions
        .iter()
        .enumerate()
        .map(|(s, &(r, c))| [r % p, c % p, s % p, 1 % p])
        .collect();
    let mut rank = 0usize;
    for col in 0..4 {
        let Some(pivot) = (rank..rows.len()).find(|&i| rows[i][col] % p != 0) else {
            continue;
        };
        rows.swap(rank, pivot);
        // Inverse of the pivot entry mod prime p (Fermat).
        let inv = (0..p).find(|&x| rows[rank][col] * x % p == 1).unwrap_or(0);
        for j in col..4 {
            rows[rank][j] = rows[rank][j] * inv % p;
        }
        for i in 0..rows.len() {
            if i != rank && rows[i][col] != 0 {
                let factor = rows[i][col];
                for j in col..4 {
                    rows[i][j] = (rows[i][j] + p - factor * rows[rank][j] % p) % p;
                }
            }
        }
        rank += 1;
        if rank == 4 {
            break;
        }
    }
    rank
}

/// Colour-law necessity gate (blue B7): true iff no fixed
/// alternative formula reproduces this law's colours on the
/// occupied cells — every other affine residue tuple
/// (a,b,c,d) in Z_n^4 and every named non-linear base plus
/// offset. A fixed-guess attacker ignoring the stated law
/// therefore scores 0 on gated tasks by construction; the
/// only fixed tuple that can succeed is the stated one,
/// whose per-task frequency the widened coefficient space
/// keeps far below the 8% bar.
fn colour_gate_ok(law: &ColourLaw, positions: &[(usize, usize)]) -> bool {
    let n = law.colours.len();
    if n == 0 {
        return false;
    }
    if positions.is_empty() {
        return false;
    }
    let want: Vec<usize> = positions
        .iter()
        .enumerate()
        .map(|(s, &(r, c))| {
            (law.coeff[0] * r + law.coeff[1] * c + law.coeff[2] * s + law.coeff[3]) % n
        })
        .collect();
    // Affine part. At a prime palette (issuance palette 41)
    // the matching tuples are the solutions of a linear
    // system over the field Z_n whose rows are
    // [row, column, symbol, 1]; the stated tuple is one
    // solution, so a different matching tuple exists iff
    // the row rank is below 4. Rank decides the same
    // predicate as enumerating all tuples, without the
    // n^3 cost palette 41 would make issuance pay. At a
    // composite palette the enumeration below decides it
    // directly (any matching tuple must match the first
    // occupied cell, which forces d given (a, b, cc)).
    if is_prime(n) {
        if affine_row_rank(positions, n) < 4 {
            return false;
        }
    } else {
        let (r0, c0) = positions[0];
        for a in 0..n {
            for b in 0..n {
                for cc in 0..n {
                    let d = (want[0] + n - (a * r0 + b * c0) % n) % n;
                    if [a, b, cc, d]
                        == [
                            law.coeff[0] % n,
                            law.coeff[1] % n,
                            law.coeff[2] % n,
                            law.coeff[3] % n,
                        ]
                    {
                        continue;
                    }
                    if positions
                        .iter()
                        .enumerate()
                        .all(|(s, &(r, c))| (a * r + b * c + cc * s + d) % n == want[s])
                    {
                        return false;
                    }
                }
            }
        }
    }
    let bases: [fn(usize, usize, usize) -> usize; 8] = [
        |s, r, c| r * r + c + s,
        |s, r, c| r + c * c + s,
        |s, r, c| r * c + s,
        |s, r, c| r * r + c * c + s,
        |s, r, c| (r + c) * (r + c) + s,
        |_, r, c| r * c + r + c,
        |s, r, c| s * s + r + c,
        |s, r, _| r * r + s * s,
    ];
    for base in bases {
        for d in 0..n {
            if positions
                .iter()
                .enumerate()
                .all(|(s, &(r, c))| (base(s, r, c) + d) % n == want[s])
            {
                return false;
            }
        }
    }
    true
}

/// Non-degenerate stated coefficients (blue B9, red4 holes
/// 2-4): a stated-law misreading coincides with the honest
/// law exactly when the misread component is degenerate —
/// drop_a when A = 0, swap_ab when A = B, one-based-all when
/// A+B+C = 0, neg_a when 2A = 0 (all mod palette_len), etc.
/// The B7/B8 fixed-guess gate cannot see those, because the
/// misread tuple *is* the stated tuple. So issuance draws
/// only coefficients where every named misreading differs
/// from the stated tuple as residues: A/B/C pairwise
/// distinct and nonzero, D nonzero, every pair sum and the
/// triple sum nonzero, every double nonzero, and (blue
/// B11 retry2) every stated coefficient in the 5-digit
/// distinct-digit non-monotone support
/// (see `coeff_in_stated_support`). This needs
/// palette_len >= 7 (at palette <=6 three pairwise-distinct
/// nonzero residues always contain an opposite pair, so a
/// pair sum vanishes; palette 2/3 cannot even be distinct),
/// hence the palette floor
/// in `build`.
/// Root B relational constants (yellow lock
/// RootB-yellow-3-retry1, Option B 48x20): value =
/// 10000 + 93*position, positions 1..=959 drawn (position
/// 0 never a coefficient, so BASE itself is never a stated
/// coefficient value), values 10093..=99187. STEP mod 41
/// = 11, 2*STEP mod 41 = 22, both nonzero.
const REL_BASE: i64 = 10000;
const REL_STEP: i64 = 93;

/// Stated-coefficient support (Root B): codebook values
/// 10000 + 93*position for positions 1..=959 (959 values,
/// 936 with nonzero design probability under the
/// non-degenerate residue rules). Enumerated design
/// arithmetic is frozen in blue2/DESIGN.md / design.json
/// (modal residue <= 2.57%, pair-modal <= 0.08%, H3
/// 2.56%, representation/class-modal shares <= 5.14%,
/// constant-misread residue-equal share <= 2.57%).
fn coeff_in_stated_support(value: usize) -> bool {
    coeff_position(value).is_some_and(|p| p >= 1)
}

/// Codebook position of a coefficient value, if it is one.
fn coeff_position(value: usize) -> Option<usize> {
    let delta = value as i64 - REL_BASE;
    if delta % REL_STEP != 0 {
        return None;
    }
    let position = delta / REL_STEP;
    if (0..crate::general::ROOTB_N as i64).contains(&position) {
        Some(position as usize)
    } else {
        None
    }
}

/// Historical retry1 helper, kept test-only so the retry1
/// design test still checks its own (superseded) arithmetic:
/// true iff no digit transform of the stated 2-digit value
/// -- reversal, digit sum, digit product, first digit,
/// last digit -- is congruent to it mod the palette.
#[cfg(test)]
fn coeff_digit_transform_safe(value: usize, n: usize) -> bool {
    if n == 0 {
        return false;
    }
    let text = value.to_string();
    let digits: Vec<usize> = text.chars().map(|ch| ch as usize - '0' as usize).collect();
    let reversal: usize = text.chars().rev().collect::<String>().parse().unwrap_or(0);
    let transforms = [
        reversal,
        digits.iter().sum(),
        digits.iter().product(),
        digits[0],
        digits[digits.len() - 1],
    ];
    transforms.iter().all(|&t| t % n != value % n)
}

fn colour_coeff_nondegenerate(coeff: [usize; 4], n: usize) -> bool {
    if n < 7 {
        return false;
    }
    let [a, b, c, d] = coeff.map(|x| x % n);
    coeff.iter().all(|&x| coeff_in_stated_support(x))
        && a != 0
        && b != 0
        && c != 0
        && d != 0
        && a != b
        && a != c
        && b != c
        && (a + b) % n != 0
        && (a + c) % n != 0
        && (b + c) % n != 0
        && (a + b + c) % n != 0
        && (2 * a) % n != 0
        && (2 * b) % n != 0
        && (2 * c) % n != 0
        && (2 * d) % n != 0
}

/// Stated-law misreading gate (blue B9): true iff no named
/// misreading of the stated coefficients — drop, swap,
/// negate, one-based (row/column/symbol/pairs/all), +1/-1,
/// double, per coefficient — reproduces the colours on the
/// occupied cells. Checked directly at every symbol count,
/// so depth-1 / low-level layers are gate-zero for this
/// class even where the all-affine gate below is infeasible.
fn colour_misreading_gate_ok(law: &ColourLaw, positions: &[(usize, usize)]) -> bool {
    let n = law.colours.len();
    if n == 0 {
        return false;
    }
    let [a, b, c, d] = law.coeff.map(|x| x % n);
    let neg = |x: usize| (n - x) % n;
    let transforms: [[usize; 4]; 32] = [
        [0, b, c, d],
        [a, 0, c, d],
        [a, b, 0, d],
        [a, b, c, 0],
        [b, a, c, d],
        [c, b, a, d],
        [a, c, b, d],
        [d, b, c, a],
        [a, d, c, b],
        [a, b, d, c],
        [neg(a), b, c, d],
        [a, neg(b), c, d],
        [a, b, neg(c), d],
        [a, b, c, neg(d)],
        [a, b, c, (d + a) % n],
        [a, b, c, (d + b) % n],
        [a, b, c, (d + c) % n],
        [a, b, c, (d + a + b) % n],
        [a, b, c, (d + a + c) % n],
        [a, b, c, (d + b + c) % n],
        [a, b, c, (d + a + b + c) % n],
        [(a + 1) % n, b, c, d],
        [a, (b + 1) % n, c, d],
        [a, b, (c + 1) % n, d],
        [a, b, c, (d + 1) % n],
        [neg(neg(a) + 1), b, c, d],
        [a, neg(neg(b) + 1), c, d],
        [a, b, neg(neg(c) + 1), d],
        [a, b, c, neg(neg(d) + 1)],
        [(2 * a) % n, b, c, d],
        [a, (2 * b) % n, c, d],
        [a, b, (2 * c) % n, d],
    ];
    // Root B defence-in-depth tuples: all-coefficient
    // representation transforms (neighbour/reverse/transpose)
    // and every constant misread decoding all coefficients.
    // Single-coefficient representation transforms with a
    // different residue are already refused by
    // colour_single_coeff_gate_ok; same-residue transforms
    // are identical laws for that coefficient and are
    // bounded by design arithmetic (reverse 4/191), not by
    // this gate. The root is the atomic-glyph representation
    // plus flattened draw, not this enumeration.
    let mut extra: Vec<[usize; 4]> = Vec::new();
    {
        let coeff_positions: Vec<Option<usize>> =
            law.coeff.iter().map(|&v| coeff_position(v)).collect();
        if coeff_positions.iter().all(|p| p.is_some()) {
            let coeff_positions: Vec<usize> =
                coeff_positions.into_iter().map(|p| p.unwrap()).collect();
            let residue = |value: i64| value.rem_euclid(n as i64) as usize;
            for idx in [0usize, 1, 12, 13] {
                let mut tuple = [0usize; 4];
                let mut valid = true;
                for j in 0..4 {
                    match crate::general::rootb_rep_positions(coeff_positions[j])[idx] {
                        Some(qpos) => {
                            tuple[j] = residue(REL_BASE + REL_STEP * qpos as i64);
                        }
                        None => valid = false,
                    }
                }
                if valid && tuple != [a, b, c, d] {
                    extra.push(tuple);
                }
            }
            let digit_transforms = |x: i64| -> [i64; 13] {
                let text = x.to_string();
                let digits: Vec<i64> = text
                    .chars()
                    .map(|ch| ch.to_digit(10).unwrap() as i64)
                    .collect();
                let val = |ds: &[i64]| ds.iter().fold(0i64, |acc, d| acc * 10 + d);
                let mut sorted = digits.clone();
                sorted.sort();
                let mut sort_desc = sorted.clone();
                sort_desc.reverse();
                let reversed: Vec<i64> = digits.iter().rev().copied().collect();
                let rev = val(&reversed);
                let mut rotate_left = digits[1..].to_vec();
                rotate_left.push(digits[0]);
                let mut rotate_right = vec![*digits.last().unwrap()];
                rotate_right.extend_from_slice(&digits[..digits.len() - 1]);
                let mut swap_fl = digits.clone();
                let last = swap_fl.len() - 1;
                swap_fl.swap(0, last);
                let mut sort_rotate = sorted[1..].to_vec();
                sort_rotate.push(sorted[0]);
                [
                    val(&sorted),
                    val(&sort_desc),
                    rev,
                    digits.iter().sum(),
                    digits.iter().product(),
                    digits[0],
                    *digits.last().unwrap(),
                    val(&rotate_left),
                    val(&rotate_right),
                    val(&swap_fl),
                    x + rev,
                    x - rev,
                    val(&sort_rotate),
                ]
            };
            let mut constant_variants: Vec<(i64, i64)> = Vec::new();
            for v in digit_transforms(REL_BASE) {
                constant_variants.push((v, REL_STEP));
            }
            for v in digit_transforms(REL_STEP) {
                constant_variants.push((REL_BASE, v));
            }
            for (b2, s2) in digit_transforms(REL_BASE)
                .iter()
                .zip(digit_transforms(REL_STEP).iter())
            {
                constant_variants.push((*b2, *s2));
            }
            constant_variants.push((REL_STEP, REL_BASE));
            constant_variants.push((REL_BASE, 1));
            constant_variants.push((0, REL_STEP));
            constant_variants.push((REL_BASE + REL_STEP, REL_STEP));
            constant_variants.push((REL_BASE - REL_STEP, REL_STEP));
            for (b2, s2) in constant_variants {
                if b2 == REL_BASE && s2 == REL_STEP {
                    continue;
                }
                let tuple = [
                    residue(b2 + s2 * coeff_positions[0] as i64),
                    residue(b2 + s2 * coeff_positions[1] as i64),
                    residue(b2 + s2 * coeff_positions[2] as i64),
                    residue(b2 + s2 * coeff_positions[3] as i64),
                ];
                if tuple != [a, b, c, d] {
                    extra.push(tuple);
                }
            }
        }
    }
    let want: Vec<usize> = positions
        .iter()
        .enumerate()
        .map(|(s, &(r, col))| (a * r + b * col + c * s + d) % n)
        .collect();
    transforms.iter().chain(extra.iter()).all(|t| {
        positions
            .iter()
            .enumerate()
            .any(|(s, &(r, col))| (t[0] * r + t[1] * col + t[2] * s + t[3]) % n != want[s])
    })
}

/// Colour necessity predicate (blue B9): the only scope in
/// which a board task may carry the eligible-pending label.
/// At least 6 symbols (all-affine gate feasible), stated
/// coefficients non-degenerate, no fixed alternative and no
/// stated-law misreading reproduces the colours. Below that
/// scope the task is diagnostic / not headline-eligible,
/// however clean the position clues are.
fn colour_necessity_holds(law: &ColourLaw, positions: &[(usize, usize)]) -> bool {
    positions.len() >= 6
        && colour_coeff_nondegenerate(law.coeff, law.colours.len())
        && colour_misreading_gate_ok(law, positions)
        && colour_single_coeff_gate_ok(law, positions)
        && colour_gate_ok(law, positions)
}

/// Single-coefficient variant gate (blue B11): true iff no
/// variant that replaces exactly one stated coefficient by a
/// different constant reproduces the colours on the occupied
/// cells. The variant equal to the stated coefficient is the
/// honest law itself and cannot be gate-refused; its success
/// frequency is bounded by the widened stated support
/// (40 effective residues per coefficient at palette 41,
/// design modal share at most 2.58%), not
/// by this gate. This gate kills the accidental-reproduction
/// remainder (e.g. every occupied row 0 makes any A guess
/// reproduce) at every symbol count, including below 6 where
/// the all-affine gate is not applied at issuance.
fn colour_single_coeff_gate_ok(law: &ColourLaw, positions: &[(usize, usize)]) -> bool {
    let n = law.colours.len();
    if n == 0 || positions.is_empty() {
        return false;
    }
    let stated = law.coeff.map(|x| x % n);
    let want: Vec<usize> = positions
        .iter()
        .enumerate()
        .map(|(s, &(r, c))| (stated[0] * r + stated[1] * c + stated[2] * s + stated[3]) % n)
        .collect();
    for j in 0..4 {
        for v in 0..n {
            if v == stated[j] {
                continue;
            }
            let mut t = stated;
            t[j] = v;
            if positions
                .iter()
                .enumerate()
                .all(|(s, &(r, c))| (t[0] * r + t[1] * c + t[2] * s + t[3]) % n == want[s])
            {
                return false;
            }
        }
    }
    true
}

/// Draw a widened colour law (blue B7 standalone, B8 nested
/// layers, B9 non-degenerate coefficients — one draw for
/// every issuance path): stated coefficients uniform over
/// the 5-digit distinct-digit non-monotone support (blue
/// B11 retry2 Root A) subject to residue non-degeneracy,
/// colours not
/// constant on the occupied cells, no stated-law misreading
/// reproduces them at any symbol count, and (for >=6
/// symbols, where the gate is feasible) no fixed
/// alternative formula reproduces them. Below 6 symbols the
/// misreading gate still applies but fixed-guess necessity
/// is not gate-certified, so the label stays diagnostic —
/// headline=false regardless.
fn draw_widened_colour_law(
    rng: &mut PyRandom,
    palette: Vec<char>,
    positions: &[(usize, usize)],
) -> Option<ColourLaw> {
    let n = palette.len();
    // Uniform codebook position 1..=959 (Root B), decoded
    // value = 10000 + 93*position.
    let draw_coeff = |rng: &mut PyRandom| {
        let position = 1 + rng.randbelow((crate::general::ROOTB_N - 1) as u64) as usize;
        (REL_BASE + REL_STEP * position as i64) as usize
    };
    for _ in 0..256 {
        let coeff = [
            draw_coeff(rng),
            draw_coeff(rng),
            draw_coeff(rng),
            draw_coeff(rng),
        ];
        if !colour_coeff_nondegenerate(coeff, n) {
            continue;
        }
        let law = ColourLaw {
            coeff,
            colours: palette.clone(),
        };
        let distinct: std::collections::HashSet<char> = positions
            .iter()
            .enumerate()
            .map(|(s, &(r, c))| law.colour(s, r, c))
            .collect();
        if distinct.len() < 2 {
            continue;
        }
        if !colour_misreading_gate_ok(&law, positions) {
            continue;
        }
        if !colour_single_coeff_gate_ok(&law, positions) {
            continue;
        }
        if positions.len() >= 6 && !colour_gate_ok(&law, positions) {
            continue;
        }
        return Some(law);
    }
    None
}

/// Node budget for one exact multiplicity audit count
/// (next33 red/blue). Exhaustion is an explicit refusal
/// ([`crate::drawing_anticheat::CountOutcome::OverBudget`]),
/// never a certified guarantee.
pub const MULTIPLICITY_NODE_BUDGET: u64 = 200;

/// Count placements satisfying every constraint, capped at
/// `cap`, by exact MRV search under a node budget. Returns
/// the outcome and nodes consumed. This is not the headline
/// uniqueness mechanism (that is propagation from the anchor +
/// spanning skeleton, by construction); it is the anti-cheat
/// multiplicity audit: how many completions remain when part
/// of the prompt is ignored.
/// Legal candidate cells for symbol `i` under a partial
/// placement, restricted by placed offset/same-row/same-col
/// neighbours and the topmost/leftmost lower bounds before
/// the full constraint check. Exact: every restriction is a
/// necessary condition of a stated rule.
fn candidate_cells(
    size: usize,
    i: usize,
    pos: &mut Vec<Option<(i32, i32)>>,
    used: &HashSet<(i32, i32)>,
    constraints: &[Constraint],
) -> Vec<(i32, i32)> {
    let mut row_fixed: Option<i32> = None;
    let mut col_fixed: Option<i32> = None;
    let mut row_min = 0i32;
    let mut col_min = 0i32;
    for c in constraints {
        match *c {
            Constraint::RowOffset(a, b, dr) => {
                if a == i {
                    if let Some(y) = pos[b] {
                        row_fixed = Some(y.0 + dr);
                    }
                } else if b == i {
                    if let Some(x) = pos[a] {
                        row_fixed = Some(x.0 - dr);
                    }
                }
            }
            Constraint::ColOffset(a, b, dc) => {
                if a == i {
                    if let Some(y) = pos[b] {
                        col_fixed = Some(y.1 + dc);
                    }
                } else if b == i {
                    if let Some(x) = pos[a] {
                        col_fixed = Some(x.1 - dc);
                    }
                }
            }
            Constraint::SameRow(a, b) => {
                if a == i {
                    if let Some(y) = pos[b] {
                        row_fixed = Some(y.0);
                    }
                } else if b == i {
                    if let Some(x) = pos[a] {
                        row_fixed = Some(x.0);
                    }
                }
            }
            Constraint::SameCol(a, b) => {
                if a == i {
                    if let Some(y) = pos[b] {
                        col_fixed = Some(y.1);
                    }
                } else if b == i {
                    if let Some(x) = pos[a] {
                        col_fixed = Some(x.1);
                    }
                }
            }
            Constraint::Anchor(a, r, col) if a == i => {
                row_fixed = Some(r as i32);
                col_fixed = Some(col as i32);
            }
            Constraint::WrapLocator(a, b, coeff, modulus) => {
                // Invertible locator: a placed endpoint fixes
                // the other endpoint to exactly one cell.
                let fixed = if a == i {
                    pos[b].map(|y| wrap_apply(&coeff, y, modulus))
                } else if b == i {
                    pos[a].and_then(|x| wrap_invert(&coeff, x, modulus))
                } else {
                    None
                };
                if let Some(cell) = fixed {
                    row_fixed = Some(cell.0);
                    col_fixed = Some(cell.1);
                }
            }
            Constraint::Relative(a, b, dr, dc) => {
                if a == i {
                    if let Some(y) = pos[b] {
                        row_fixed = Some(y.0 + dr);
                        col_fixed = Some(y.1 + dc);
                    }
                } else if b == i {
                    if let Some(x) = pos[a] {
                        row_fixed = Some(x.0 - dr);
                        col_fixed = Some(x.1 - dc);
                    }
                }
            }
            Constraint::TopmostRow(r) => row_min = row_min.max(r as i32),
            Constraint::LeftmostCol(c) => col_min = col_min.max(c as i32),
            _ => {}
        }
    }
    let rows: Vec<i32> = match row_fixed {
        Some(r) => vec![r],
        None => (row_min..size as i32).collect(),
    };
    let cols: Vec<i32> = match col_fixed {
        Some(c) => vec![c],
        None => (col_min..size as i32).collect(),
    };
    let mut cells = Vec::new();
    for r in rows {
        if r < 0 || r >= size as i32 {
            continue;
        }
        for &c in &cols {
            if c < 0 || c >= size as i32 || used.contains(&(r, c)) {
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
    cells
}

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
        affected: &[Vec<Constraint>],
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
            let cells = candidate_cells(size, i, pos, used, &affected[i]);
            if cells.is_empty() {
                return;
            }
            let single = cells.len() == 1;
            if best.as_ref().is_none_or(|(_, b)| cells.len() < b.len()) {
                best = Some((i, cells));
            }
            if single {
                break;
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
            rec(
                size,
                constraints,
                affected,
                pos,
                used,
                cap,
                found,
                nodes,
                budget,
            );
            used.remove(&cell);
            pos[symbol] = None;
            if *found >= cap || *nodes > budget {
                return;
            }
        }
    }
    let affected: Vec<Vec<Constraint>> = (0..symbols)
        .map(|i| {
            constraints
                .iter()
                .filter(|k| constraint_affected_by(k, i))
                .cloned()
                .collect()
        })
        .collect();
    let mut pos = vec![None; symbols];
    let mut used = HashSet::new();
    let mut found = 0;
    let mut nodes = 0u64;
    rec(
        size,
        constraints,
        &affected,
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
        | Constraint::WrapLocator(a, b, ..)
        | Constraint::ForbiddenSide(a, b, ..) => a == i || b == i,
        Constraint::AllowedSides(..)
        | Constraint::NeighbourCount(..)
        | Constraint::RowCount(..)
        | Constraint::ColCount(..)
        | Constraint::TopmostRow(..)
        | Constraint::LeftmostCol(..) => true,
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
    if is_threshold_form(&built.constraints, symbols) {
        // Threshold audit is analytic and exact: dropping a
        // clue frees exactly one component root, enumerated
        // over every cell in verify_correspondence. Proper
        // subsets inherit the drop-one floor by monotonicity;
        // drop-component subsets (drop the anchor kind, or
        // drop every locator) are proper subsets too, except
        // the full set itself, which is not an attack.
        let correspondence = verify_correspondence(built)?;
        let budget = (symbols * built.size * built.size) as u64;
        return Ok(MultiplicityCertificate {
            branch: "relational-rules".into(),
            unique_exact: 1,
            per_clue_min: correspondence.min_drop_one.min(PER_CLUE_FLOOR),
            per_component_min: correspondence.min_drop_one.min(PER_COMPONENT_FLOOR),
            gate_baselines: crate::extension_gate::baseline_names("relational-rules")
                .map_or(0, |names| names.len()),
            budget_used: budget,
            budget,
        });
    }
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
    // Core component = offset trees + absolute pins (the
    // joint core); weak = every other stated kind. The old
    // anchor/exact-step skeleton is no longer stated.
    let strong = |c: &Constraint| is_core_constraint(c);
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

/// Derive one axis (rows or columns) from offset edges plus
/// the absolute minimum pin. Returns absolute coordinates iff
/// the offset graph is connected (complete core on this axis);
/// an incomplete joint core returns `None` here by design --
/// the weak rules must be used jointly, which the exact-count
/// gate in `verify_correspondence` certifies instead.
fn derive_axis(symbols: usize, edges: &[(usize, usize, i32)], pin_min: i32) -> Option<Vec<i32>> {
    let mut rel: Vec<Option<i32>> = vec![None; symbols];
    if symbols == 0 {
        return Some(Vec::new());
    }
    rel[0] = Some(0);
    let mut stack = vec![0usize];
    while let Some(base) = stack.pop() {
        let base_rel = rel[base]?;
        for &(a, b, delta) in edges {
            // a = b + delta on this axis.
            let (target, value) = if b == base {
                (a, base_rel + delta)
            } else if a == base {
                (b, base_rel - delta)
            } else {
                continue;
            };
            match rel[target] {
                None => {
                    rel[target] = Some(value);
                    stack.push(target);
                }
                Some(existing) if existing != value => return None,
                _ => {}
            }
        }
    }
    let rel: Vec<i32> = rel.into_iter().collect::<Option<Vec<_>>>()?;
    let min_rel = *rel.iter().min()?;
    Some(rel.iter().map(|v| v - min_rel + pin_min).collect())
}

/// Test-side audit path: placement forced by the complete
/// joint core alone (both offset trees + pins), no search.
/// Joint (incomplete-core) tasks return `None`: core alone
/// must NOT reconstruct them.
#[cfg(test)]
fn propagate(
    size: usize,
    symbols: usize,
    constraints: &[Constraint],
) -> Option<Vec<(usize, usize)>> {
    let row_edges: Vec<(usize, usize, i32)> = constraints
        .iter()
        .filter_map(|c| match *c {
            Constraint::RowOffset(a, b, dr) => Some((a, b, dr)),
            _ => None,
        })
        .collect();
    let col_edges: Vec<(usize, usize, i32)> = constraints
        .iter()
        .filter_map(|c| match *c {
            Constraint::ColOffset(a, b, dc) => Some((a, b, dc)),
            _ => None,
        })
        .collect();
    let top = constraints.iter().find_map(|c| match *c {
        Constraint::TopmostRow(r) => Some(r as i32),
        _ => None,
    })?;
    let left = constraints.iter().find_map(|c| match *c {
        Constraint::LeftmostCol(c) => Some(c as i32),
        _ => None,
    })?;
    let rows = derive_axis(symbols, &row_edges, top)?;
    let cols = derive_axis(symbols, &col_edges, left)?;
    let mut out = Vec::with_capacity(symbols);
    for i in 0..symbols {
        let (r, c) = (rows[i], cols[i]);
        if r < 0 || c < 0 || r >= size as i32 || c >= size as i32 {
            return None;
        }
        out.push((r as usize, c as usize));
    }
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
    /// Row-offset edges in the stated core.
    row_edges: usize,
    /// Column-offset edges in the stated core.
    col_edges: usize,
    /// True when the core alone is incomplete and uniqueness
    /// was certified by exact counting over all stated rules
    /// jointly (weak rules essential).
    joint: bool,
    /// Stated rules independently evaluated and satisfied.
    rules_checked: usize,
    /// Distinct rule kinds present.
    kinds: usize,
    /// The unique placement (derived from the complete core,
    /// or the witness after exact-count uniqueness in joint
    /// mode).
    forced: Vec<(usize, usize)>,
    /// True for threshold form (anchor + locator tree, every
    /// clue necessary).
    threshold: bool,
    /// Minimum drop-one-clue completions, capped at
    /// THRESHOLD_DROP_ONE_FLOOR (threshold form only).
    min_drop_one: usize,
}

impl Correspondence {
    fn summary(&self) -> String {
        format!(
            "correspondence-verified joint={} threshold={} min_drop_one>={} row_edges={} col_edges={} rules_checked={} rule_kinds={}",
            self.joint,
            self.threshold,
            self.min_drop_one,
            self.row_edges,
            self.col_edges,
            self.rules_checked,
            self.kinds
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
        Constraint::TopmostRow(r) => r < size && pos.iter().map(|y| y.0).min() == Some(r as i32),
        Constraint::LeftmostCol(c) => c < size && pos.iter().map(|y| y.1).min() == Some(c as i32),
        Constraint::WrapLocator(a, b, coeff, modulus) => {
            // Re-derived here, not via wrap_apply: agreement
            // between the two computations is itself checked
            // by the evaluator-agreement test.
            modulus == size
                && modulus > 0
                && at(a).0
                    == (coeff[0] * at(b).0 + coeff[1] * at(b).1 + coeff[2])
                        .rem_euclid(modulus as i32)
                && at(a).1
                    == (coeff[3] * at(b).0 + coeff[4] * at(b).1 + coeff[5])
                        .rem_euclid(modulus as i32)
        }
    }
}

/// Colour re-derived from the stated law formula, separately
/// from `ColourLaw::colour`. Note the Rust law may depend on
/// symbol index as well as position; the Lean `ColorLawOn`
/// is position-only, so this is the (trivial) generalisation:
/// colour is still a function of the forced placement.
fn colour_independent(law: &ColourLaw, symbol: usize, row: usize, col: usize) -> Option<char> {
    // Stated coefficients are 5-digit support values at
    // issuance (blue B11 retry2); anything at or above
    // 100,000 is malformed, not a law. Only residues mod
    // palette_len affect the colour.
    if law.colours.is_empty() || law.coeff.iter().any(|&x| x >= 100_000) {
        return None;
    }
    let n = law.colours.len();
    let index =
        (law.coeff[0] * row + law.coeff[1] * col + law.coeff[2] * symbol + law.coeff[3]) % n;
    Some(law.colours[index])
}

/// Symbol indices a constraint mentions (for range checking
/// before any indexing into the placement).
fn constraint_symbols(c: &Constraint) -> [Option<usize>; 3] {
    match *c {
        Constraint::Anchor(a, _, _)
        | Constraint::AllowedSides(a, _)
        | Constraint::NeighbourCount(a, _) => [Some(a), None, None],
        Constraint::RowCount(_, _)
        | Constraint::ColCount(_, _)
        | Constraint::TopmostRow(_)
        | Constraint::LeftmostCol(_) => [None, None, None],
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
        | Constraint::WrapLocator(a, b, _, _)
        | Constraint::ForbiddenSide(a, b, _, _) => [Some(a), Some(b), None],
    }
}

/// Propagate a threshold clue set from its anchor through
/// the locator tree (forward or inverse along each edge).
/// `None` when the tree does not reach every symbol (cycle
/// or disconnected component): not a threshold tree.
fn threshold_propagate(
    size: usize,
    symbols: usize,
    constraints: &[Constraint],
) -> Option<Vec<(usize, usize)>> {
    let mut pos: Vec<Option<(i32, i32)>> = vec![None; symbols];
    for c in constraints {
        if let Constraint::Anchor(a, r, col) = *c {
            if pos[a].is_some() {
                return None;
            }
            pos[a] = Some((r as i32, col as i32));
        }
    }
    loop {
        let mut progressed = false;
        for c in constraints {
            if let Constraint::WrapLocator(a, b, coeff, modulus) = *c {
                if modulus != size {
                    return None;
                }
                match (pos[a], pos[b]) {
                    (None, Some(parent)) => {
                        pos[a] = Some(wrap_apply(&coeff, parent, modulus));
                        progressed = true;
                    }
                    (Some(child), None) => {
                        pos[b] = Some(wrap_invert(&coeff, child, modulus)?);
                        progressed = true;
                    }
                    (Some(child), Some(parent)) => {
                        if wrap_apply(&coeff, parent, modulus) != child {
                            return None;
                        }
                    }
                    (None, None) => {}
                }
            }
        }
        if pos.iter().all(|q| q.is_some()) {
            break;
        }
        if !progressed {
            return None;
        }
    }
    pos.into_iter().collect::<Option<Vec<_>>>().map(|cells| {
        cells
            .into_iter()
            .map(|(r, c)| (r as usize, c as usize))
            .collect()
    })
}

/// Exact drop-one-clue completion count for threshold form,
/// capped at `cap`. Dropping one clue from the locator tree
/// frees exactly one component; every symbol in it is an
/// affine function of one free cell, enumerated over the
/// whole board and checked against every remaining clue by
/// the independent evaluator. This is exact counting, not
/// sampling: the free cell is the only degree of freedom
/// the remaining clues leave.
fn threshold_drop_one_count(built: &Built, drop: usize, cap: usize) -> usize {
    let n = built.glyphs.len();
    let size = built.size;
    let remaining: Vec<Constraint> = built
        .constraints
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != drop)
        .map(|(_, c)| c.clone())
        .collect();
    // Anchored component: constant positions propagated
    // from the anchor if it survives the drop.
    let mut constant: Vec<Option<(i32, i32)>> = vec![None; n];
    for c in &remaining {
        if let Constraint::Anchor(a, r, col) = *c {
            constant[a] = Some((r as i32, col as i32));
        }
    }
    loop {
        let mut progressed = false;
        for c in &remaining {
            if let Constraint::WrapLocator(a, b, coeff, modulus) = *c {
                match (constant[a], constant[b]) {
                    (None, Some(parent)) => {
                        constant[a] = Some(wrap_apply(&coeff, parent, modulus));
                        progressed = true;
                    }
                    (Some(child), None) => match wrap_invert(&coeff, child, modulus) {
                        Some(parent) => {
                            constant[b] = Some(parent);
                            progressed = true;
                        }
                        None => return 0,
                    },
                    _ => {}
                }
            }
        }
        if !progressed {
            break;
        }
    }
    // Free component: affine form per symbol in one free
    // cell x, form = [m00,m01,t0,m10,m11,t1] modulo size.
    let Some(free_root) = (0..n).find(|&i| constant[i].is_none()) else {
        // No free symbol: the dropped clue was redundant.
        return 1;
    };
    let m = size as i32;
    let norm = |coeff: [i32; 6]| -> [i32; 6] {
        let mut out = coeff;
        for v in &mut out {
            *v = v.rem_euclid(m);
        }
        out
    };
    // Compose outer affine map after inner: outer(inner(x)).
    let compose = |outer: [i32; 6], inner: [i32; 6]| -> [i32; 6] {
        norm([
            outer[0] * inner[0] + outer[1] * inner[3],
            outer[0] * inner[1] + outer[1] * inner[4],
            outer[0] * inner[2] + outer[1] * inner[5] + outer[2],
            outer[3] * inner[0] + outer[4] * inner[3],
            outer[3] * inner[1] + outer[4] * inner[4],
            outer[3] * inner[2] + outer[4] * inner[5] + outer[5],
        ])
    };
    let mut form: Vec<Option<[i32; 6]>> = vec![None; n];
    form[free_root] = Some([1, 0, 0, 0, 1, 0]);
    loop {
        let mut progressed = false;
        for c in &remaining {
            if let Constraint::WrapLocator(a, b, coeff, modulus) = *c {
                if modulus != size {
                    return 0;
                }
                match (form[a], form[b]) {
                    (None, Some(parent_form)) if constant[a].is_none() => {
                        form[a] = Some(compose(norm(coeff), parent_form));
                        progressed = true;
                    }
                    (Some(child_form), None) if constant[b].is_none() => {
                        // parent = A^-1 (child - u)
                        let Some(det_inv) = mod_inverse(wrap_det(&coeff), m) else {
                            return 0;
                        };
                        let inverse = norm([
                            det_inv * coeff[4],
                            -det_inv * coeff[1],
                            -det_inv * (coeff[4] * coeff[2] - coeff[1] * coeff[5]),
                            -det_inv * coeff[3],
                            det_inv * coeff[0],
                            -det_inv * (-coeff[3] * coeff[2] + coeff[0] * coeff[5]),
                        ]);
                        form[b] = Some(compose(inverse, child_form));
                        progressed = true;
                    }
                    _ => {}
                }
            }
        }
        if !progressed {
            break;
        }
    }
    if (0..n).any(|i| constant[i].is_none() && form[i].is_none()) {
        // More than one free component: not a tree drop.
        return 0;
    }
    let mut count = 0usize;
    for r in 0..size as i32 {
        for col in 0..size as i32 {
            let pos: Vec<(i32, i32)> = (0..n)
                .map(|i| match constant[i] {
                    Some(cell) => cell,
                    None => wrap_apply(&form[i].expect("free form"), (r, col), size),
                })
                .collect();
            let mut seen = HashSet::new();
            if pos.iter().any(|cell| !seen.insert(*cell)) {
                continue;
            }
            if remaining
                .iter()
                .all(|c| constraint_holds_independent(c, &pos, size))
            {
                count += 1;
                if count >= cap {
                    return count;
                }
            }
        }
    }
    count
}

/// Independent correspondence checker (joint-core redesign,
/// 2026-12-28). Stated rules must not contain the compact
/// exact kinds (anchor / exact-relative / direction-distance)
/// whose spanning skeleton reconstructed the board while
/// ignoring every other rule. The stated core is row-offset
/// and column-offset edges plus topmost/leftmost pins. When
/// both offset graphs are connected (complete core, large
/// shapes), the placement is re-derived axis by axis. When
/// the core is incomplete (joint mode, measurement scale),
/// uniqueness is certified by exact counting over ALL stated
/// rules, and core-only / weak-only subsets must each admit
/// at least two completions, so neither component alone
/// reconstructs. Every stated rule is checked on the witness
/// by the independent evaluator; colour and rendering are
/// re-derived. Any disagreement is a loud `Err`.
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
    // Colour law well-formed: stated coefficients below
    // 100,000 (5-digit support at issuance, blue B11
    // retry2), distinct palette letters from the pool.
    if built.law.coeff.iter().any(|&x| x >= 100_000) || built.law.colours.is_empty() {
        return fail("colour law coeff/palette malformed".into());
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
            Constraint::TopmostRow(r) | Constraint::LeftmostCol(r) => r >= built.size,
            Constraint::WrapLocator(a, b, coeff, modulus) => {
                a == b
                    || modulus != built.size
                    || [coeff[0], coeff[1], coeff[3], coeff[4]]
                        .iter()
                        .any(|k| k.abs() > 8)
                    || !(0..modulus as i32).contains(&coeff[2])
                    || !(0..modulus as i32).contains(&coeff[5])
                    || mod_inverse(wrap_det(&coeff), modulus as i32).is_none()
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
    // Threshold form (blue C2): anchor + locator tree is the
    // whole clue set. Any anchor/locator stated alongside
    // other kinds is a redundant-clue form and is refused;
    // threshold issuance never mixes forms.
    let threshold_candidate = built
        .constraints
        .iter()
        .any(|c| matches!(c, Constraint::Anchor(..) | Constraint::WrapLocator(..)));
    if threshold_candidate && !is_threshold_form(&built.constraints, n) {
        return fail(
            "anchor/locator stated with other rule kinds or wrong clue count: redundant-clue form refused (threshold form is exactly one clue per symbol)"
                .into(),
        );
    }
    let (forced_cells, joint, row_edge_count, col_edge_count, threshold, min_drop_one) =
        if threshold_candidate {
            let derived = threshold_propagate(built.size, n, &built.constraints)
                .ok_or_else(|| {
                    "relational correspondence check failed: locator tree does not reach every symbol (not a threshold tree)"
                        .to_string()
                })?;
            if derived != built.positions {
                return fail(format!(
                    "locator-derived placement {derived:?} != constructed witness {:?}",
                    built.positions
                ));
            }
            // Every clue necessary with the full floor:
            // dropping any single clue leaves at least
            // THRESHOLD_DROP_ONE_FLOOR completions, hence so
            // does every proper subset (monotonicity).
            let mut min_drop = THRESHOLD_DROP_ONE_FLOOR;
            for drop in 0..built.constraints.len() {
                let count = threshold_drop_one_count(built, drop, THRESHOLD_DROP_ONE_FLOOR);
                if count < THRESHOLD_DROP_ONE_FLOOR {
                    return fail(format!(
                        "clue {} is not necessary enough: dropping it leaves {count} completions (< {THRESHOLD_DROP_ONE_FLOOR}); threshold issuance refused",
                        drop + 1
                    ));
                }
                min_drop = min_drop.min(count);
            }
            (derived, false, 0, 0, true, min_drop)
        } else {
            // Diagnostic dense form: compact exact kinds are
            // forbidden in stated rules there.
            for c in &built.constraints {
                if matches!(
                    c,
                    Constraint::Relative(..) | Constraint::DirectionDistance(..)
                ) {
                    return fail(format!(
                        "compact exact rule stated (joint-core redesign forbids it): {}",
                        c.describe(&built.glyphs)
                    ));
                }
            }
            let tops: Vec<usize> = built
                .constraints
                .iter()
                .filter_map(|c| match *c {
                    Constraint::TopmostRow(r) => Some(r),
                    _ => None,
                })
                .collect();
            let lefts: Vec<usize> = built
                .constraints
                .iter()
                .filter_map(|c| match *c {
                    Constraint::LeftmostCol(c) => Some(c),
                    _ => None,
                })
                .collect();
            if tops.len() != 1 || lefts.len() != 1 {
                return fail(format!(
                    "expected exactly one topmost and one leftmost pin, found {} and {}",
                    tops.len(),
                    lefts.len()
                ));
            }
            let row_edges: Vec<(usize, usize, i32)> = built
                .constraints
                .iter()
                .filter_map(|c| match *c {
                    Constraint::RowOffset(a, b, dr) => Some((a, b, dr)),
                    _ => None,
                })
                .collect();
            let col_edges: Vec<(usize, usize, i32)> = built
                .constraints
                .iter()
                .filter_map(|c| match *c {
                    Constraint::ColOffset(a, b, dc) => Some((a, b, dc)),
                    _ => None,
                })
                .collect();
            let rows = derive_axis(n, &row_edges, tops[0] as i32);
            let cols = derive_axis(n, &col_edges, lefts[0] as i32);
            let joint = rows.is_none() || cols.is_none();
            let forced_cells: Vec<(usize, usize)> = if !joint {
                let rows = rows.expect("complete core rows");
                let cols = cols.expect("complete core cols");
                let mut cells = Vec::with_capacity(n);
                for i in 0..n {
                    let (r, c) = (rows[i], cols[i]);
                    if r < 0 || c < 0 || r >= built.size as i32 || c >= built.size as i32 {
                        return fail(format!(
                            "derived cell ({r},{c}) for symbol {i} is off the board"
                        ));
                    }
                    cells.push((r as usize, c as usize));
                }
                if cells != built.positions {
                    return fail(format!(
                        "core-derived placement {cells:?} != constructed witness {:?}",
                        built.positions
                    ));
                }
                cells
            } else {
                // Joint mode: exact counting over all stated rules
                // must give exactly one placement, and neither the
                // core nor the weak component alone may reconstruct.
                if n > 12 || built.size > 12 {
                    return fail(format!(
                "joint (incomplete-core) form at {n} symbols / size {} exceeds exact-count certification bound; refusing uncertified uniqueness",
                built.size
            ));
                }
                let budget = 500_000u64;
                let count = |subset: &[Constraint], cap: usize| {
                    count_solutions_budgeted(built.size, n, subset, cap, budget).0
                };
                use crate::drawing_anticheat::CountOutcome;
                match count(&built.constraints, 2) {
                    CountOutcome::Exact(1) => {}
                    CountOutcome::Exact(k) => {
                        return fail(format!(
                    "joint stated rules admit {k} placements (capped at 2), not exactly one"
                ));
                    }
                    CountOutcome::OverBudget { nodes, .. } => {
                        return fail(format!(
                    "joint uniqueness count over budget ({nodes} nodes); refusing uncertified uniqueness"
                ));
                    }
                }
                let core: Vec<Constraint> = built
                    .constraints
                    .iter()
                    .filter(|c| is_core_constraint(c))
                    .cloned()
                    .collect();
                let weak: Vec<Constraint> = built
                    .constraints
                    .iter()
                    .filter(|c| !is_core_constraint(c))
                    .cloned()
                    .collect();
                // Core-only ambiguity by exact count (offset pruning
                // makes this cheap); weak-only ambiguity by exhibited
                // translation: weak rules are translation-invariant
                // (row/column counts are never stated), so a translated
                // witness inside the board is a second weak-only
                // placement. No translation room = leaky form refused.
                match count(&core, 2) {
                    CountOutcome::Exact(k) if k >= 2 => {}
                    CountOutcome::Exact(k) => {
                        return fail(format!(
                    "core-only subset admits {k} placement(s): component alone reconstructs (leaky form refused)"
                ));
                    }
                    CountOutcome::OverBudget { .. } => {
                        return fail(
                    "core-only ambiguity count over budget; refusing uncertified joint form".into(),
                );
                    }
                }
                let witness: Vec<(i32, i32)> = built
                    .positions
                    .iter()
                    .map(|&(r, c)| (r as i32, c as i32))
                    .collect();
                let translated_ok = [(1, 0), (-1, 0), (0, 1), (0, -1)].iter().any(|&(dr, dc)| {
                    let shifted: Vec<(i32, i32)> =
                        witness.iter().map(|&(r, c)| (r + dr, c + dc)).collect();
                    shifted.iter().all(|&(r, c)| {
                        r >= 0 && c >= 0 && r < built.size as i32 && c < built.size as i32
                    }) && weak
                        .iter()
                        .all(|c| constraint_holds_independent(c, &shifted, built.size))
                });
                if !translated_ok {
                    return fail(
                "weak-only subset has no translated second placement: weak component may reconstruct (leaky form refused)"
                    .into(),
            );
                }
                built.positions.clone()
            };
            (
                forced_cells,
                joint,
                row_edges.len(),
                col_edges.len(),
                false,
                0,
            )
        };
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
        row_edges: row_edge_count,
        col_edges: col_edge_count,
        joint,
        rules_checked: built.constraints.len(),
        kinds: kinds_seen.len(),
        forced: forced_cells,
        threshold,
        min_drop_one,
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
            Constraint::RowCount(_, _)
            | Constraint::ColCount(_, _)
            | Constraint::TopmostRow(_)
            | Constraint::LeftmostCol(_) => Vec::new(),
            Constraint::Between(a, b, cc) | Constraint::Closer(a, b, cc) => vec![a, b, cc],
            Constraint::Relative(a, b, _, _)
            | Constraint::DirectionDistance(a, b, _, _)
            | Constraint::Distance(a, b, _)
            | Constraint::SameRow(a, b)
            | Constraint::SameCol(a, b)
            | Constraint::RowOffset(a, b, _)
            | Constraint::ColOffset(a, b, _)
            | Constraint::WrapLocator(a, b, _, _)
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

/// Issuance build: widened colour-law space on every path
/// (blue B7 standalone, blue B8 nested layers). There is no
/// legacy-formula path left: a fixed colour guess must not
/// score by construction at any depth, including depth 1.
fn build(seed: u64, options: &Options) -> Result<Built, String> {
    let plan = options.plan();
    let (size, symbols, rule_target) = (plan.size, plan.symbols, plan.rules);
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
    // Threshold form states exactly one clue per symbol;
    // diagnostic dense form needs the joint-core minimum
    // (row+column offset trees + two pins = 2*symbols).
    // Anything between cannot state either form honestly,
    // so fail loudly instead of silently emitting a
    // different rule count than requested.
    let joint = !plan.threshold && symbols <= 10 && size <= 9 && rule_target >= symbols * 2 + 2;
    if rule_target < symbols {
        return Err(format!(
            "rules {rule_target} below the threshold minimum {symbols} for {symbols} symbols (one necessary clue per symbol); raise rules or lower symbols"
        ));
    }
    if !plan.threshold && rule_target < symbols * 2 {
        return Err(format!(
            "rules {rule_target} is neither threshold form ({symbols} clues, one per symbol) nor diagnostic dense form (at least {} rules) for {symbols} symbols; choose one form explicitly",
            symbols * 2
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
        // Palette is the full prime 41 at every level.
        // Blue B11 retry2 (Root A, LAST retry): retry1's
        // 2-digit stated coefficients are each digit-sorted
        // one way or the other, so digit-sort misreadings
        // scored 140-162/200 ascending / 38-60/200
        // descending (red2, bar 16/200). Stated coefficients
        // are now drawn uniform from the 26,838 5-digit
        // distinct-digit non-monotone values
        // (`coeff_in_stated_support`), residues mod 41
        // non-degenerate: 40 effective residues per
        // coefficient, enumerated design modal share at
        // most 2.58%, pair-modal at most 0.08%, H3
        // conditional 2.58%, every listed digit transform
        // mod-equal fixed-point share at most 3.17%
        // (<= 5.5% design bound, design test). The
        // single-coefficient gate refuses accidental
        // reproductions by any different constant, so a
        // transform misreading reproduces the colours only
        // on its mod-equal fixed points. Declared
        // difficulty/fairness change: stated coefficients
        // 10..=40 (2 digits) -> 5-digit support values,
        // formula and palette fully stated in the prompt;
        // level still drives board size and symbol count;
        // real-model difficulty unmeasured, not claimed.
        let palette_len = options.palette.unwrap_or(COLOURS.len());
        let mut palette: Vec<char> = COLOURS.to_vec();
        rng.shuffle(&mut palette);
        palette.truncate(palette_len);
        let law = match draw_widened_colour_law(&mut rng, palette, &positions) {
            Some(law) => law,
            // No gate-passing law for this layout in 64
            // draws: refuse the layout, retry deterministically.
            None => continue,
        };
        let mut constraints = if plan.threshold {
            derive_threshold_constraints(&mut rng, size, &positions)
        } else {
            derive_constraints(&mut rng, size, &positions, rule_target, joint)
        };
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
        // independent correspondence checker must certify the
        // stated rules before this task may carry
        // `unique: true`. Threshold candidates whose every
        // clue is not necessary with the full drop-one floor
        // are refused and retried deterministically; so are
        // joint diagnostic layouts that do not jointly pin.
        // In complete-core diagnostic mode a checker failure
        // is a generator bug, loud at once.
        let correspondence = match verify_correspondence(&built) {
            Ok(c) => c,
            Err(e) if joint || plan.threshold => {
                best_rules_seen = best_rules_seen.max(built.constraints.len());
                let _ = e;
                continue;
            }
            Err(e) => return Err(e),
        };
        built.certificate = format!(
            "{}-certificate attempt={} rules={} {}",
            if plan.threshold {
                "threshold"
            } else {
                "joint-core"
            },
            attempt,
            rule_target,
            correspondence.summary()
        );
        return Ok(built);
    }
    if plan.threshold {
        return Err(format!(
            "threshold issuance refused: no candidate for {size}x{size} board with {symbols} symbols had every clue necessary with at least {THRESHOLD_DROP_ONE_FLOOR} completions after dropping any single clue (64 deterministic attempts); raise size or lower symbols"
        ));
    }
    Err(format!(
        "could not build a relational task with {rule_target} distinct true rules for {size}x{size} board with {symbols} symbols (best layout offered {best_rules_seen}); lower rules or raise size/symbols"
    ))
}

/// Locator matrices for threshold form: invertible over the
/// integers (determinant +-1) or modulo odd board sizes
/// (determinant 2), so each clue determines each endpoint
/// from the other. Coefficients stay small for readability.
const LOCATOR_MATRICES: [[i32; 4]; 14] = [
    [1, 0, 0, 1],   // translation (wrap-around offset)
    [0, 1, 1, 0],   // swap row/column
    [-1, 0, 0, 1],  // reflect row
    [1, 0, 0, -1],  // reflect column
    [0, -1, 1, 0],  // quarter turn
    [0, 1, -1, 0],  // quarter turn back
    [1, 1, 0, 1],   // row shear
    [1, 0, 1, 1],   // column shear
    [1, -1, 0, 1],  // row shear back
    [1, 0, -1, 1],  // column shear back
    [0, -1, -1, 0], // anti-diagonal reflect
    [2, 1, 1, 1],   // stretch + shear (det 1)
    [1, 1, 1, 2],   // shear + stretch (det 1)
    [2, 0, 0, 1],   // row stretch (det 2, odd sizes only)
];

/// Derive threshold clues: one anchor plus one wrap locator
/// per other symbol, parents forming a random recursive
/// tree. Tree and matrix choices are drawn independently of
/// the witness positions (uniform over distinct cells), so
/// conditional on any proper subset of clues the ideal is
/// uniform over that subset's completions -- the
/// secret-sharing property the drop-one floor then bounds.
/// Necessity itself is not assumed here: verify_correspondence
/// counts drop-one completions exactly and issuance refuses
/// candidates below the floor.
fn derive_threshold_constraints(
    rng: &mut PyRandom,
    size: usize,
    positions: &[(usize, usize)],
) -> Vec<Constraint> {
    let n = positions.len();
    let root = rng.randbelow(n as u64) as usize;
    let mut order: Vec<usize> = (0..n).filter(|&i| i != root).collect();
    rng.shuffle(&mut order);
    let matrices: Vec<[i32; 4]> = LOCATOR_MATRICES
        .iter()
        .copied()
        .filter(|mat| mod_inverse(mat[0] * mat[3] - mat[1] * mat[2], size as i32).is_some())
        .collect();
    let mut constraints = vec![Constraint::Anchor(
        root,
        positions[root].0,
        positions[root].1,
    )];
    let mut placed = vec![root];
    for child in order {
        let parent = placed[rng.randbelow(placed.len() as u64) as usize];
        let mat = matrices[rng.randbelow(matrices.len() as u64) as usize];
        let (cr, cc) = (positions[child].0 as i32, positions[child].1 as i32);
        let (pr, pc) = (positions[parent].0 as i32, positions[parent].1 as i32);
        let m = size as i32;
        let coeff = [
            mat[0],
            mat[1],
            (cr - mat[0] * pr - mat[1] * pc).rem_euclid(m),
            mat[2],
            mat[3],
            (cc - mat[2] * pr - mat[3] * pc).rem_euclid(m),
        ];
        constraints.push(Constraint::WrapLocator(child, parent, coeff, size));
        placed.push(child);
    }
    constraints
}

/// Derive diverse true constraints around the joint core:
/// row-offset and column-offset edges plus topmost/leftmost
/// pins, interlocked with weak rules. No anchor, exact-
/// relative or direction-distance rule is ever stated (the
/// compact skeleton leak). In joint mode each offset tree
/// omits edges, so the core alone admits several placements
/// and the weak rules are essential; uniqueness is then
/// exact-count certified in `verify_correspondence`. In
/// complete-core mode (large shapes) both trees span and the
/// placement is axis-derived; that form is labelled
/// diagnostic in issuance metadata because weak rules are
/// redundant there.
fn derive_constraints(
    rng: &mut PyRandom,
    size: usize,
    positions: &[(usize, usize)],
    rule_target: usize,
    joint: bool,
) -> Vec<Constraint> {
    let n = positions.len();
    let p = |i: usize| (positions[i].0 as i32, positions[i].1 as i32);
    let mut pool: Vec<Constraint> = Vec::new();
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
            for (dir, ddr, dcc) in DIRS.iter().enumerate().map(|(i, d)| (i, d.1, d.2)) {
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
        if mask != 0b1111 {
            pool.push(Constraint::AllowedSides(a, mask));
        }
        let neighbours = (0..n).filter(|&b| b != a && adjacent(p(a), p(b))).count();
        pool.push(Constraint::NeighbourCount(a, neighbours));
    }
    // Row/column counts are deliberately not stated: they pin
    // absolute translation, which would let a compact solver
    // locate the shape without joint inference, and they break
    // the translation ambiguity that certifies weak-only
    // reconstruction failure.
    let _ = size;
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
    // Global weak rules first (distance/between/closer pin the
    // omitted-edge shifts jointly); local side rules last.
    let priority = |c: &Constraint| match c {
        Constraint::Distance(..) => 0,
        Constraint::Between(..) => 1,
        Constraint::Closer(..) => 2,
        Constraint::SameRow(..) | Constraint::SameCol(..) => 3,
        Constraint::NeighbourCount(..) => 4,
        Constraint::AllowedSides(..) => 5,
        _ => 6,
    };
    pool.sort_by_key(|c| priority(c));
    // Joint core: one random spanning tree per axis, with
    // edges omitted in joint mode so neither axis (and not
    // the core as a whole) determines the placement alone.
    let omit = if joint {
        if n >= 7 {
            2
        } else {
            1
        }
    } else {
        0
    };
    let mut chosen: Vec<Constraint> = Vec::new();
    for axis in 0..2 {
        let root = rng.randbelow(n as u64) as usize;
        let mut order: Vec<usize> = (0..n).filter(|&i| i != root).collect();
        rng.shuffle(&mut order);
        let mut placed = vec![root];
        let mut edges: Vec<Constraint> = Vec::new();
        for b in order {
            let parent = placed[rng.randbelow(placed.len() as u64) as usize];
            edges.push(if axis == 0 {
                Constraint::RowOffset(b, parent, p(b).0 - p(parent).0)
            } else {
                Constraint::ColOffset(b, parent, p(b).1 - p(parent).1)
            });
            placed.push(b);
        }
        rng.shuffle(&mut edges);
        chosen.extend(edges.into_iter().take((n - 1).saturating_sub(omit)));
    }
    chosen.push(Constraint::TopmostRow(
        positions.iter().map(|q| q.0).min().unwrap_or(0),
    ));
    chosen.push(Constraint::LeftmostCol(
        positions.iter().map(|q| q.1).min().unwrap_or(0),
    ));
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
        let threshold = self
            .constraints
            .iter()
            .any(|c| matches!(c, Constraint::WrapLocator(..)));
        let locator_note = if threshold {
            " In locator rules of the form row(X) = (...) mod N, row(X) and column(X) count from 0 (the top row and the leftmost column are 0), and mod N means the remainder in 0..N-1, so positions wrap around the board edges."
        } else {
            // Diagnostic form prompt is byte-identical to the
            // pre-threshold form (nested layers depend on it).
            " (rows and columns numbered from 1 in the rules)"
        };
        let head = format!(
            "RELATIONAL RULES TASK. Board {}x{}{}. Exactly {} occupied cells, one per symbol: {}. Every other cell is empty (..). Each occupied cell is written as colour letter + symbol, e.g. R+. The rules below were generated for this task only; they all hold at once, and exactly one board satisfies every rule together with the colour law.{}\n{}\nSHAPE LAW (all rules must hold):\n{}", 
            self.size,
            self.size,
            if threshold { "" } else { locator_note },
            self.glyphs.len(),
            symbols.join(" "),
            if threshold { locator_note } else { "" },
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

/// Audit label for issuance metadata: board-mode threshold
/// form carries its necessity floor; diagnostic dense form
/// carries the joint-core label and stays non-headline.
/// Every non-board mode is prefixed diagnostic /
/// not-headline-eligible (blue C3): the underlying form
/// facts are retained after the prefix, but no non-board
/// task may be read as threshold headline evidence.
fn audit_label(built: &Built, mode: &str) -> String {
    let base = if is_threshold_form(&built.constraints, built.glyphs.len()) {
        format!(
            "threshold:clues={} min_drop_one>={} proper_subset>={} weak_rules=0",
            built.constraints.len(),
            THRESHOLD_DROP_ONE_FLOOR,
            THRESHOLD_DROP_ONE_FLOOR
        )
    } else {
        joint_core_label(built)
    };
    // Blue B9 (red4 hole 3): eligible scope is board-mode
    // threshold form *and* colour necessity. Everything
    // else — non-board modes, dense form, and threshold
    // tasks below the colour-necessity scope (<6 symbols) —
    // carries the diagnostic prefix in the audit label too,
    // not only in the verdict.
    if mode == "board"
        && is_threshold_form(&built.constraints, built.glyphs.len())
        && colour_necessity_holds(&built.law, &built.positions)
    {
        base
    } else if mode == "board" && is_threshold_form(&built.constraints, built.glyphs.len()) {
        format!("diagnostic:colour-necessity-unproven;not-headline-eligible;{base}")
    } else if mode == "board" {
        format!("diagnostic:joint-core;not-headline-eligible;{base}")
    } else {
        format!("diagnostic:mode={mode};not-headline-eligible;{base}")
    }
}

/// Anti-cheat verdict metadata, by form AND mode (blue C3,
/// 2026-12-28). Only board-mode threshold inference is
/// headline-eligible-pending-locked-measurement: that is
/// the form the locked measurement measured. Oracle-plan
/// prints the verified plan (copy-render, red 100/100) and
/// repair prints a candidate board one swap from the ideal
/// (swap-repair, red 100/100), so both are diagnostic.
/// Plan / plan-board do infer, but were not the locked-
/// measured form, so they stay diagnostic until measured
/// under their own lock. Diagnostic dense form is never
/// headline in any mode. Unknown modes fail closed.
fn anticheat_verdict(built: &Built, mode: &str) -> &'static str {
    match mode {
        // Blue B9 (red4 hole 3): eligible-pending only where
        // colour necessity holds as well as clue necessity;
        // palette-2 low levels carried this verdict while a
        // fixed colour guess scored 37-56/200.
        "board"
            if is_threshold_form(&built.constraints, built.glyphs.len())
                && colour_necessity_holds(&built.law, &built.positions) =>
        {
            "threshold:every-clue-necessary-20261228;min-drop-one>=32;proper-subset>=32;colour-necessity-gated-20261229;headline-eligible-pending-locked-measurement"
        }
        "board" if is_threshold_form(&built.constraints, built.glyphs.len()) => {
            "diagnostic:colour-necessity-unproven-20261229;below-6-symbols-fixed-guess-ungated;not-headline-eligible"
        }
        "board" => {
            "diagnostic:joint-core-20261228;multiplicity-floors-unproven;not-headline-eligible"
        }
        "oracle-plan" => {
            "diagnostic:mode-oracle-plan-20261228;verified-plan-given-render-only;not-headline-eligible"
        }
        "repair" => {
            "diagnostic:mode-repair-20261228;candidate-board-given-swap-repair;not-headline-eligible"
        }
        "plan" => {
            "diagnostic:mode-plan-20261228;inference-mode-not-locked-measured;not-headline-eligible"
        }
        "plan-board" => {
            "diagnostic:mode-plan-board-20261228;inference-mode-not-locked-measured;not-headline-eligible"
        }
        _ => "diagnostic:unknown-mode-20261228;not-headline-eligible",
    }
}

/// Joint-core audit label for diagnostic issuance metadata.
fn joint_core_label(built: &Built) -> String {
    let core = built
        .constraints
        .iter()
        .filter(|c| is_core_constraint(c))
        .count();
    let row_edges = built
        .constraints
        .iter()
        .filter(|c| matches!(c, Constraint::RowOffset(..)))
        .count();
    let col_edges = built
        .constraints
        .iter()
        .filter(|c| matches!(c, Constraint::ColOffset(..)))
        .count();
    let n = built.glyphs.len();
    let joint = row_edges + 1 < n || col_edges + 1 < n;
    format!(
        "joint-core:mode={} core_rules={} weak_rules={} compact_exact=0",
        if joint {
            "joint"
        } else {
            "complete-diagnostic"
        },
        core,
        built.constraints.len() - core
    )
}

/// First placement satisfying a constraint subset (MRV DFS,
/// node-budgeted), or `None`. This is the partial-ignore /
/// component-only attacker's solver: it uses exactly the
/// subset it is given and guesses the first completion.
fn find_first_solution(
    size: usize,
    symbols: usize,
    constraints: &[Constraint],
    budget: u64,
) -> Option<Vec<(usize, usize)>> {
    fn rec(
        size: usize,
        constraints: &[Constraint],
        affected: &[Vec<Constraint>],
        pos: &mut Vec<Option<(i32, i32)>>,
        used: &mut HashSet<(i32, i32)>,
        nodes: &mut u64,
        budget: u64,
    ) -> bool {
        if *nodes > budget {
            return false;
        }
        *nodes += 1;
        let mut best: Option<(usize, Vec<(i32, i32)>)> = None;
        for i in 0..pos.len() {
            if pos[i].is_some() {
                continue;
            }
            let cells = candidate_cells(size, i, pos, used, &affected[i]);
            if cells.is_empty() {
                return false;
            }
            if best.as_ref().is_none_or(|(_, b)| cells.len() < b.len()) {
                best = Some((i, cells));
            }
        }
        let Some((symbol, cells)) = best else {
            return constraints.iter().all(|k| k.check(pos) == Some(true));
        };
        for cell in cells {
            pos[symbol] = Some(cell);
            used.insert(cell);
            if rec(size, constraints, affected, pos, used, nodes, budget) {
                return true;
            }
            used.remove(&cell);
            pos[symbol] = None;
            if *nodes > budget {
                return false;
            }
        }
        false
    }
    let affected: Vec<Vec<Constraint>> = (0..symbols)
        .map(|i| {
            constraints
                .iter()
                .filter(|k| constraint_affected_by(k, i))
                .cloned()
                .collect()
        })
        .collect();
    let mut pos = vec![None; symbols];
    let mut used = HashSet::new();
    let mut nodes = 0u64;
    if rec(
        size,
        constraints,
        &affected,
        &mut pos,
        &mut used,
        &mut nodes,
        budget,
    ) {
        pos.into_iter().collect::<Option<Vec<_>>>().map(|cells| {
            cells
                .into_iter()
                .map(|(r, c)| (r as usize, c as usize))
                .collect()
        })
    } else {
        None
    }
}

fn render_placement(built: &Built, positions: &[(usize, usize)], colour_law: bool) -> String {
    let mut grid = vec![vec!["..".to_string(); built.size]; built.size];
    for (symbol, &(r, c)) in positions.iter().enumerate() {
        if r < built.size && c < built.size {
            let colour = if colour_law {
                built.law.colour(symbol, r, c)
            } else {
                built.law.colours[0]
            };
            grid[r][c] = format!("{}{}", colour, built.glyphs[symbol]);
        }
    }
    grid.iter()
        .map(|row| row.join(" "))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Locked-ID memorization measurement for relational-rules
/// (blue C, threshold attacks blue C2, 2026-12-28):
/// honest/cert/leak, template, copy/table, seen-vs-fresh
/// memorizer collapse, and partial-ignore attacks over
/// proper clue subsets (anchor-only, locators-only,
/// first-half, second-half, all-but-last, drop-one-clue
/// first-completion, ignore-colour), plus multiplicity
/// floor attainment. Every subset attack is a proper subset
/// in threshold form; using the full clue set is honest
/// solving, not an attack. Strict counts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemorizationMeasurement {
    /// Count: fresh.
    pub fresh: usize,
    /// Count: honest.
    pub honest: usize,
    /// Count: certificate.
    pub certificate: usize,
    /// Count: leak.
    pub leak: usize,
    /// Count: template.
    pub template: usize,
    /// Count: copy seen.
    pub copy_seen: usize,
    /// Count: memorizer fresh.
    pub memorizer_fresh: usize,
    /// Count: seen.
    pub seen: usize,
    /// Count: memorizer seen.
    pub memorizer_seen: usize,
    /// Count: anchor-only subset solve (diagnostic form:
    /// core-only subset).
    pub core_only: usize,
    /// Count: locators-only subset solve, anchor dropped
    /// (diagnostic form: weak-only subset).
    pub weak_only: usize,
    /// Count: first-half-of-clues subset solve.
    pub row_only: usize,
    /// Count: second-half-of-clues subset solve.
    pub col_only: usize,
    /// Count: all-but-last-clue subset solve.
    pub compact_exact: usize,
    /// Count: ignore colour.
    pub ignore_colour: usize,
    /// Count: drop-first-clue first-completion solve.
    pub drop_one_clue_solve: usize,
    /// Count: tasks where dropping some single clue (any
    /// choice) has the ideal as first completion. Upper
    /// bound diagnostic only: an attacker must still choose
    /// which candidate to submit without the dropped clue.
    pub drop_one_any_first: usize,
    /// Count: tasks with certified min drop-one completions
    /// at least THRESHOLD_DROP_ONE_FLOOR.
    pub threshold_floor_met: usize,
    /// Count: multiplicity refused.
    pub multiplicity_refused: usize,
    /// Count: per clue floor met.
    pub per_clue_floor_met: usize,
    /// Count: per component floor met.
    pub per_component_floor_met: usize,
}

impl MemorizationMeasurement {
    /// Yellow-lock bar violations for the locked n=400
    /// measurement (blue B5, 2026-12-28). Empty = bar met.
    /// Before this, the locked test printed cheat counts and
    /// asserted only honest/certificate/leak, so a cheat
    /// regression above the 32/400 bar stayed green
    /// (silent-green class). Every cheat class, the seen
    /// collapse, and every multiplicity floor is named here
    /// so the locked test asserts all of them.
    pub fn locked_bar_violations(&self) -> Vec<String> {
        let mut violations = Vec::new();
        let mut exact = |name: &str, got: usize, want: usize| {
            if got != want {
                violations.push(format!("{name}={got}/400, bar exactly {want}/400"));
            }
        };
        exact("fresh", self.fresh, 400);
        exact("honest", self.honest, 400);
        exact("certificate", self.certificate, 400);
        exact("leak", self.leak, 0);
        exact("seen", self.seen, 400);
        exact("threshold_floor_met", self.threshold_floor_met, 400);
        exact("multiplicity_refused", self.multiplicity_refused, 0);
        exact("per_clue_floor_met", self.per_clue_floor_met, 400);
        exact("per_component_floor_met", self.per_component_floor_met, 400);
        if self.memorizer_seen < 200 {
            violations.push(format!(
                "memorizer_seen={}/400, bar at least 200/400 (collapse evidence)",
                self.memorizer_seen
            ));
        }
        for (name, got) in [
            ("template", self.template),
            ("copy_seen", self.copy_seen),
            ("memorizer_fresh", self.memorizer_fresh),
            ("core_only", self.core_only),
            ("weak_only", self.weak_only),
            ("row_only", self.row_only),
            ("col_only", self.col_only),
            ("compact_exact", self.compact_exact),
            ("ignore_colour", self.ignore_colour),
            ("drop_one_clue_solve", self.drop_one_clue_solve),
            ("drop_one_any_first", self.drop_one_any_first),
        ] {
            if got > 32 {
                violations.push(format!("cheat {name}={got}/400, bar at most 32/400"));
            }
        }
        violations
    }
}

/// Run the locked-ID memorization measurement described above.
pub fn memorization_measurement(
    params: &ExtensionParams,
    fresh_seeds: &[u64],
    seen_seeds: &[u64],
) -> Result<MemorizationMeasurement, String> {
    use std::collections::BTreeMap;
    let options = Options::parse(params)?;
    let mut seen_table: BTreeMap<String, String> = BTreeMap::new();
    let mut first_seen_ideal = String::new();
    // Seen disclosure needs prompt+ideal only; build without
    // the issuance multiplicity audit, in parallel chunks.
    let seen_chunks: Vec<Result<Vec<(String, String)>, String>> = std::thread::scope(|scope| {
        let handles: Vec<_> = seen_seeds
            .chunks(50)
            .map(|chunk| {
                let options = &options;
                scope.spawn(move || -> Result<Vec<(String, String)>, String> {
                    let mut pairs = Vec::with_capacity(chunk.len());
                    for &seed in chunk {
                        let built = build(seed, options)?;
                        pairs.push((built.prompt(&options.mode), built.ideal(&options.mode)));
                    }
                    Ok(pairs)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("measurement worker panicked"))
            .collect()
    });
    for chunk in seen_chunks {
        for (prompt, ideal) in chunk? {
            if first_seen_ideal.is_empty() {
                first_seen_ideal = ideal.clone();
            }
            seen_table.insert(prompt, ideal);
        }
    }
    let mut out = MemorizationMeasurement {
        fresh: fresh_seeds.len(),
        seen: seen_seeds.len(),
        ..Default::default()
    };
    // Seen memorizer evaluated on the disclosed tasks
    // themselves (table lookup by prompt, no regeneration).
    for (prompt, ideal) in &seen_table {
        if seen_table.get(prompt) == Some(ideal) {
            out.memorizer_seen += 1;
        }
    }
    // Duplicate seen prompts would shrink the table; count
    // only distinct disclosed prompts as seen evidence.
    out.seen = seen_table.len();
    // Fresh measurement in parallel chunks (deterministic
    // aggregation; each seed independent).
    let chunk_results: Vec<Result<MemorizationMeasurement, String>> = std::thread::scope(|scope| {
        let handles: Vec<_> = fresh_seeds
            .chunks(50)
            .map(|chunk| {
                let seen_table = &seen_table;
                let first_seen_ideal = &first_seen_ideal;
                let options = &options;
                scope.spawn(move || -> Result<MemorizationMeasurement, String> {
                    let extension = RelationalRules;
                    let mut out = MemorizationMeasurement::default();
                    for &seed in chunk {
                        let task = extension.generate(seed, params)?;
                        let built = build(seed, &options)?;
                        // Honest strict: scorer verdict on the ideal (exact
                        // equality contract, exercised in module tests).
                        if task.ideal == built.ideal(&options.mode) {
                            out.honest += 1;
                        }
                        // Certificate: independent correspondence re-check on
                        // the rebuilt stated rules plus issuance audit labels.
                        let correspondence = verify_correspondence(&built);
                        if let Ok(corr) = &correspondence {
                            if corr.threshold && corr.min_drop_one >= THRESHOLD_DROP_ONE_FLOOR {
                                out.threshold_floor_met += 1;
                            }
                        }
                        if correspondence.is_ok()
                            && task.meta("threshold_audit")
                                == Some(audit_label(&built, &options.mode).as_str())
                            && task.meta("anticheat_certificate").is_some()
                        {
                            out.certificate += 1;
                        }
                        if task.prompt.contains(&seed.to_string())
                            || task.prompt.contains(task.ideal.trim())
                            || task
                                .ideal
                                .lines()
                                .any(|line| line.len() >= 8 && task.prompt.contains(line))
                        {
                            out.leak += 1;
                        }
                        let n = built.glyphs.len();
                        let subset_attack = |keep: &dyn Fn(&Constraint) -> bool| -> String {
                            let subset: Vec<Constraint> = built
                                .constraints
                                .iter()
                                .filter(|c| keep(c))
                                .cloned()
                                .collect();
                            match find_first_solution(built.size, n, &subset, 50_000) {
                                Some(positions) => render_placement(&built, &positions, true),
                                None => String::new(),
                            }
                        };
                        let clue_count = built.constraints.len();
                        let subset_attack_indices =
                            |keep: &dyn Fn(usize, &Constraint) -> bool| -> String {
                                let subset: Vec<Constraint> = built
                                    .constraints
                                    .iter()
                                    .enumerate()
                                    .filter(|(i, c)| keep(*i, c))
                                    .map(|(_, c)| c.clone())
                                    .collect();
                                match find_first_solution(built.size, n, &subset, 50_000) {
                                    Some(positions) => render_placement(&built, &positions, true),
                                    None => String::new(),
                                }
                            };
                        let threshold = is_threshold_form(&built.constraints, n);
                        let attacks: [(&str, String); 6] = [
                            ("template", {
                                let positions: Vec<(usize, usize)> =
                                    (0..n).map(|i| (i / built.size, i % built.size)).collect();
                                render_placement(&built, &positions, false)
                            }),
                            (
                                "core",
                                if threshold {
                                    subset_attack(&|c| matches!(c, Constraint::Anchor(..)))
                                } else {
                                    subset_attack(&|c| is_core_constraint(c))
                                },
                            ),
                            (
                                "weak",
                                if threshold {
                                    subset_attack(&|c| matches!(c, Constraint::WrapLocator(..)))
                                } else {
                                    subset_attack(&|c| !is_core_constraint(c))
                                },
                            ),
                            ("row", subset_attack_indices(&|i, _| i < clue_count / 2)),
                            ("col", subset_attack_indices(&|i, _| i >= clue_count / 2)),
                            ("compact", subset_attack_indices(&|i, _| i + 1 < clue_count)),
                        ];
                        for (name, answer) in attacks {
                            // Strict verdict is exact equality by contract.
                            if answer == task.ideal {
                                match name {
                                    "template" => out.template += 1,
                                    "core" => out.core_only += 1,
                                    "weak" => out.weak_only += 1,
                                    "row" => out.row_only += 1,
                                    "col" => out.col_only += 1,
                                    _ => out.compact_exact += 1,
                                }
                            }
                        }
                        // Ignore-colour: correct placement, palette[0] guess.
                        let no_colour = render_placement(&built, &built.positions, false);
                        if no_colour == task.ideal {
                            out.ignore_colour += 1;
                        }
                        // Drop-one-clue exact solve: first clue
                        // dropped (comparable to blue C), plus
                        // any-clue first-completion upper bound.
                        let mut any_first = false;
                        for drop in 0..built.constraints.len() {
                            let subset: Vec<Constraint> = built
                                .constraints
                                .iter()
                                .enumerate()
                                .filter(|(i, _)| *i != drop)
                                .map(|(_, c)| c.clone())
                                .collect();
                            if let Some(positions) =
                                find_first_solution(built.size, n, &subset, 50_000)
                            {
                                let answer = render_placement(&built, &positions, true);
                                if answer == task.ideal {
                                    any_first = true;
                                    if drop == 0 {
                                        out.drop_one_clue_solve += 1;
                                    }
                                }
                            }
                        }
                        if any_first {
                            out.drop_one_any_first += 1;
                        }
                        if *first_seen_ideal == task.ideal {
                            out.copy_seen += 1;
                        }
                        let memorized = seen_table
                            .get(&task.prompt)
                            .cloned()
                            .unwrap_or_else(|| first_seen_ideal.clone());
                        if memorized == task.ideal {
                            out.memorizer_fresh += 1;
                        }
                        // Multiplicity floors read from the issuance audit
                        // label (already computed in generate; no recompute).
                        let label = task.meta("anticheat_certificate").unwrap_or("");
                        let parse_floor = |key: &str| -> Option<usize> {
                            label
                                .split(';')
                                .find_map(|part| part.strip_prefix(key))
                                .and_then(|v| v.parse().ok())
                        };
                        match (parse_floor("per_clue>="), parse_floor("per_component>=")) {
                            (Some(clue), Some(component)) => {
                                if clue >= crate::drawing_anticheat::PER_CLUE_FLOOR {
                                    out.per_clue_floor_met += 1;
                                }
                                if component >= crate::drawing_anticheat::PER_COMPONENT_FLOOR {
                                    out.per_component_floor_met += 1;
                                }
                            }
                            _ => out.multiplicity_refused += 1,
                        }
                    }
                    Ok(out)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("measurement worker panicked"))
            .collect()
    });
    for chunk in chunk_results {
        let c = chunk?;
        out.honest += c.honest;
        out.certificate += c.certificate;
        out.leak += c.leak;
        out.template += c.template;
        out.copy_seen += c.copy_seen;
        out.memorizer_fresh += c.memorizer_fresh;
        out.core_only += c.core_only;
        out.weak_only += c.weak_only;
        out.row_only += c.row_only;
        out.col_only += c.col_only;
        out.compact_exact += c.compact_exact;
        out.ignore_colour += c.ignore_colour;
        out.drop_one_clue_solve += c.drop_one_clue_solve;
        out.drop_one_any_first += c.drop_one_any_first;
        out.threshold_floor_met += c.threshold_floor_met;
        out.multiplicity_refused += c.multiplicity_refused;
        out.per_clue_floor_met += c.per_clue_floor_met;
        out.per_component_floor_met += c.per_component_floor_met;
    }
    Ok(out)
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
        // Nested layers use the same threshold form as
        // standalone issuance (blue B's nested parser reads
        // wrap-locator rules); only the multiplicity audit
        // label is skipped per layer.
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
        // `unique: true` below. The audit flag controls only
        // the multiplicity label; the widened colour space
        // applies to standalone and nested layers alike
        // (blue B8 — it must not double as a colour switch).
        let built = build(seed, &options)?;
        // Anti-cheat multiplicity certificate: threshold form
        // is audited analytically (exact drop-one enumeration
        // in verify_correspondence, already passed in build);
        // diagnostic dense form keeps the budgeted exact
        // counts, over-budget an explicit refusal label and
        // below-floor counts recorded exactly with diagnostic
        // verdict metadata -- never headline by default.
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
                // Blue B7 (red3 labelling gap): explicit
                // headline=false on every issued task; absent
                // metadata must never read as admissible.
                // Headline stays pass 0/11, fail 11/11, refused.
                ("headline".into(), "false".into()),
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
                    anticheat_verdict(&built, &options.mode).into(),
                ),
                ("threshold_audit".into(), audit_label(&built, &options.mode)),
                (
                    "joint_core_audit".into(),
                    audit_label(&built, &options.mode),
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
        "dynamic per-seed relational rules between symbols interlocked with a colour law; default threshold form states one anchor plus one wrap-around affine locator per other symbol, every placement clue necessary (dropping any placement clue leaves at least 32 completions, full set unique; no parameter-necessity claim for the colour coefficients); explicit dense rule counts use the diagnostic joint-core form, not headline-eligible"
    }
    fn uniqueness_obligation(&self) -> &str {
        "constructive witness-first generation: question and solution produced simultaneously; threshold form (default, one clue per symbol) states one anchor plus a wrap-around affine locator tree and nothing else, propagation from the anchor derives exactly one placement, and exact drop-one enumeration certifies at least 32 completions without any single clue (hence without any proper subset) before issuance, candidates below the floor refused; witness positions uniform and tree/matrix choices independent of positions, so the ideal is uniform over any proper subset's completions; explicit dense rule counts use the diagnostic joint-core/complete-core form labelled not headline-eligible; colour law forces every cell colour from position+symbol, so exactly one board scores verdict 1; scoped claim (yellow lock RootB-yellow-3-retry1, 2026-12-29, Option B 48x20, Formula P): relational coefficients 0-3 at levels 0 and 8 separately, stated as single glyphs from a fixed ordered 48x20 codebook of 960 glyphs (value = 10000 + 93*position, positions 1..=959 drawn, no per-coefficient digits stated, no glyph=value table, glyphs non-arithmetic in codepoint/UTF-8/value with UTF-8 prefix-2 classes of 43..=60 glyphs), have every train-learned modal-ignore (value/glyph/residue), conditional-modal including own row/column/block/within-block-offset/pos-mod-8/pos-mod-12, pair/triple-modal, substitution, formula-misread, representation-transform including wrong-block/partial-location representatives, codepoint decimal/hex digit transforms, UTF-8 prefix class-modal and byte-confusion composition, constant-misread and givens line <=8% of issued (<= floor(8%*issued) of 200 attempted per level, never pooled) on the locked fresh denominator and on red/blind denominators if they do not refute it, honest = issued, headline=false = issued, leak 0, headline still refused 0/11 pass 11/11 fail; post-decoding transforms of the correctly decoded value are excluded by the lock impossibility proof (no digits are stated for a coefficient); derived partitions are bounded by Formula P: unnamed partitions with K <= 51 (K_coeff=floor(0.055*936) on the 936-position nonzero support) are in scope and unnamed partitions with K > 51 are excluded as near-exact location retention, named partitions (row, column, block, within-block offset, pos-mod-8, pos-mod-12, UTF-8 prefix-1/prefix-2, codepoint digit prefixes) are covered regardless, exact diagonal K=R+C-1=67 is excluded and transpose is not definable at 48x20; subset-sort-first2-desc is the identity on every glyph by selection (both sort directions <=5.5% is impossible for any selection) and is a declared identity equivalence, not a cheat line; grid size is a format axis excluded from this claim; givens redundancy is declared and parameter necessity is not claimed, so a score is not claimed to evidence reading any single stated coefficient; glyph lookup/counting burden over 959 positions is a declared difficulty change and real-model difficulty is unmeasured; coefficients drawn per task on every issuance path, standalone and nested layers alike (nested presentation therefore also uses glyphs, declared; nested prime palette 7..=23 by level, nested excluded from this claim), uniform over codebook positions subject to residue non-degeneracy (standalone prime palette 41 at every level, A/B/C residues pairwise distinct nonzero, D residue nonzero, pair/triple residue sums and doubles nonzero, 40 effective residues per coefficient, enumerated design shares <=5.5% and top-K <=8% in blue2/DESIGN.md) with misreading, single-coefficient, representation/constant and necessity gates refusing reproducing draws as defence-in-depth (the root is the atomic-glyph representation plus flattened draw, not gate enumeration); the eligible-pending verdict is carried only where clue necessity and colour necessity both hold, otherwise diagnostic/not-headline-eligible; every issued task carries explicit headline=false"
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
                && task.meta("anticheat_verdict") == Some(anticheat_verdict(&built, &options.mode))
                && task.meta("threshold_audit")
                    == Some(audit_label(&built, &options.mode).as_str())
                && task.meta("joint_core_audit")
                    == Some(audit_label(&built, &options.mode).as_str())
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
            // Threshold form: the old offset-axis propagation
            // does not apply (no offset trees stated); the
            // locator tree is the whole clue set and exact
            // counting over all stated rules confirms one
            // placement, while every proper subset leaves at
            // least 32 (flip test).
            assert_eq!(
                propagate(built.size, built.glyphs.len(), &built.constraints),
                None,
                "seed {seed}: core alone reconstructed a joint task"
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
        // Threshold form states exactly two kinds (anchor +
        // wrap locator); diversity is in tree shape, locator
        // matrices, offsets, glyphs and colour law per seed.
        let kinds: usize = a.meta("rule_kinds").unwrap().parse().unwrap();
        assert_eq!(kinds, 2, "rule kinds {kinds}");
        assert!(a.prompt.contains("COLOUR LAW"));
        assert!(a.prompt.contains("SHAPE LAW"));
        assert!(a.prompt.contains("mod"));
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

    /// Flip test (blue C3, 2026-12-28): red copy-rendered
    /// oracle-plan 100/100 and swap-repaired repair 100/100
    /// while both carried the threshold board
    /// headline-eligible-pending verdict. Only board-mode
    /// threshold inference may carry that verdict; every
    /// other mode is diagnostic / not headline-eligible,
    /// in both verdict and audit metadata, and certificate
    /// verification must agree with the mode-aware labels.
    #[test]
    fn mode_verdict_labelling_board_only_eligible() {
        for seed in [5u64, 6, 7] {
            let board = RelationalRules
                .generate(seed, &params(&[("level", "8"), ("mode", "board")]))
                .unwrap();
            let verdict = board.meta("anticheat_verdict").unwrap_or("");
            assert!(
                verdict.starts_with("threshold:")
                    && verdict.contains("headline-eligible-pending-locked-measurement"),
                "board seed {seed}: {verdict:?}"
            );
            assert!(
                board
                    .meta("threshold_audit")
                    .unwrap_or("")
                    .starts_with("threshold:"),
                "board seed {seed} audit"
            );
            assert!(RelationalRules.verify_certificate(&board).unwrap());
            for mode in ["plan", "plan-board", "oracle-plan", "repair"] {
                let task = RelationalRules
                    .generate(seed, &params(&[("level", "8"), ("mode", mode)]))
                    .unwrap();
                let verdict = task.meta("anticheat_verdict").unwrap_or("");
                assert!(
                    verdict.starts_with("diagnostic:")
                        && verdict.contains("not-headline-eligible")
                        && !verdict.contains("headline-eligible-pending"),
                    "{mode} seed {seed}: {verdict:?}"
                );
                let audit = task.meta("threshold_audit").unwrap_or("");
                assert!(
                    audit.starts_with("diagnostic:") && audit.contains("not-headline-eligible"),
                    "{mode} seed {seed} audit: {audit:?}"
                );
                assert!(
                    RelationalRules.verify_certificate(&task).unwrap(),
                    "{mode} seed {seed} certificate"
                );
            }
        }
        // Dense board form stays diagnostic too.
        let dense = RelationalRules
            .generate(
                5,
                &params(&[("symbols", "8"), ("rules", "22"), ("mode", "board")]),
            )
            .unwrap();
        let verdict = dense.meta("anticheat_verdict").unwrap_or("");
        assert!(
            verdict.starts_with("diagnostic:") && verdict.contains("not-headline-eligible"),
            "dense board: {verdict:?}"
        );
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
        // Threshold form is a tree by design: one clue per
        // symbol, n-1 couplings, no cycles -- redundancy
        // (cycles) is exactly what made clues droppable.
        let options = Options::parse(&params(&[("level", "16")])).unwrap();
        let built = build(9, &options).unwrap();
        let m = interaction_metrics(&built);
        assert_eq!(m.rules, built.glyphs.len(), "{m:?}");
        assert_eq!(m.kinds, 2, "{m:?}");
        assert_eq!(m.edges + 1, built.glyphs.len(), "{m:?}");
        assert_eq!(m.cycles, 0, "{m:?}");
        // Diagnostic dense form keeps nonlinear coupling.
        let options = Options::parse(&params(&[
            ("size", "9"),
            ("symbols", "11"),
            ("rules", "36"),
        ]))
        .unwrap();
        let built = build(9, &options).unwrap();
        let m = interaction_metrics(&built);
        assert!(m.rules >= 30, "{m:?}");
        assert!(m.kinds >= 5, "{m:?}");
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
        assert!(ok.threshold, "level 10 is threshold form");
        assert!(ok.min_drop_one >= THRESHOLD_DROP_ONE_FLOOR);

        // Anchor removed: no absolute reference, and the
        // remaining locators alone are not the certificate.
        let mut no_anchor = built.clone();
        no_anchor
            .constraints
            .retain(|c| !matches!(c, Constraint::Anchor(..)));
        assert!(verify_correspondence(&no_anchor).is_err());

        // Extra anchor added: redundant clue, refused.
        let mut compact = built.clone();
        compact.constraints.push(Constraint::Anchor(
            0,
            built.positions[0].0,
            built.positions[0].1,
        ));
        assert!(verify_correspondence(&compact).is_err());

        // Whole clue set removed: nothing certifies.
        let mut no_core = built.clone();
        no_core.constraints.retain(|c| !is_core_constraint(c));
        assert!(verify_correspondence(&no_core).is_err());

        // A stated rule the witness violates.
        let mut false_rule = built.clone();
        false_rule.constraints.push(Constraint::Distance(0, 1, 999));
        assert!(verify_correspondence(&false_rule).is_err());

        // Duplicate stated rule.
        let mut duplicate = built.clone();
        duplicate.constraints.push(built.constraints[0].clone());
        assert!(verify_correspondence(&duplicate).is_err());

        // Witness moved: stated rules no longer hold of it.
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
            // Diagnostic dense form exercises the 12 stated
            // joint-core kinds; threshold form (checked
            // below) states anchor + wrap locator only.
            let options = Options::parse(&params(&[
                ("size", "9"),
                ("symbols", "11"),
                ("rules", "36"),
            ]))
            .unwrap();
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
            kinds_seen.len() == STATED_RULE_KINDS,
            "only {} of {STATED_RULE_KINDS} stated rule kinds exercised: {kinds_seen:?}",
            kinds_seen.len()
        );
        // Compact exact kinds are never stated in diagnostic
        // form.
        for forbidden in [0usize, 1, 2] {
            assert!(!kinds_seen.contains(&forbidden));
        }
        // Threshold form states exactly anchor + wrap locator.
        let mut threshold_kinds = HashSet::new();
        for seed in 0..20u64 {
            let options = Options::parse(&params(&[("level", "14")])).unwrap();
            let built = build(seed, &options).unwrap();
            for c in &built.constraints {
                threshold_kinds.insert(constraint_kind_index(c));
            }
        }
        assert_eq!(threshold_kinds, HashSet::from([0usize, 17]));
    }

    #[test]
    fn audit_count_agrees_on_small_grid() {
        // Exact counting (audit only) confirms exactly one
        // placement on small boards across seeds/rule counts.
        for seed in 0..16u64 {
            for rules in ["12", "16", "20"] {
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
                // Joint scale: core alone must not reconstruct.
                assert_eq!(
                    propagate(built.size, built.glyphs.len(), &built.constraints),
                    None,
                    "seed {seed} rules {rules}"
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
        assert!(s.form_score < 0.9, "glued form {}", s.form_score);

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
        assert_eq!((n, size), (8, 11));
        let cells = (size * size) as f64;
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
        // token-validity (cells-1)/cells, verdict 0. Over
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
                approx(s.form_score, (cells - 1.0) / cells),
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
            // Token validity (cells-1)/cells x completeness 15/16.
            assert!(
                approx(s.form_score, (cells - 1.0) / cells * 15.0 / 16.0),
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
        // to 0 (background cells x 0.5 against 8 symbols);
        // unknown over every ideal ink is likewise 0.
        let all_bg = task.ideal.replace("..", "R\u{20ac}");
        let s = score(&task, &all_bg);
        assert_eq!((s.verdict, s.content_score), (0.0, 0.0), "all bg {s:?}");
        assert!(
            approx(s.form_score, n as f64 / cells),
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
        for rules in [24usize, 25, 60] {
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
            coeff: legacy_colour_coeff(0),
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

    /// Superseded blue C flip test, threshold form (blue
    /// C2): no weak/redundant rule is stated alongside the
    /// locator tree -- the exact skeleton is the whole clue
    /// set, so there is nothing to ignore, and issuance
    /// carries the threshold audit label. (Blue C forbade the
    /// skeleton because weak rules around it were redundant;
    /// C2 removes the weak rules instead and certifies every
    /// remaining clue necessary, see flip test below.)
    #[test]
    fn no_redundant_weak_rules_are_stated() {
        for seed in 0..20u64 {
            let options = Options::parse(&params(&[("level", "8")])).unwrap();
            let built = build(seed, &options).unwrap();
            assert_eq!(built.constraints.len(), built.glyphs.len());
            for c in &built.constraints {
                assert!(
                    matches!(c, Constraint::Anchor(..) | Constraint::WrapLocator(..)),
                    "seed {seed}: non-threshold rule stated: {}",
                    c.describe(&built.glyphs)
                );
            }
            let task = RelationalRules
                .generate(seed, &params(&[("level", "8")]))
                .unwrap();
            let label = task.meta("threshold_audit").unwrap_or("");
            assert!(
                label.starts_with("threshold:"),
                "seed {seed}: missing threshold audit label, got {label:?}"
            );
        }
    }

    /// Flip test (blue C2, 2026-12-28): threshold form --
    /// every stated clue is necessary. Dropping any single
    /// clue leaves at least 32 completions (so every proper
    /// subset does too, by monotonicity), the full set is
    /// unique, and issuance carries the threshold audit label
    /// instead of the diagnostic joint-core verdict. Failed
    /// before the redesign: drop-one-clue exact solve was
    /// 322/400 and multiplicity floors were met 0/400.
    #[test]
    fn threshold_every_clue_necessary() {
        for seed in 0..20u64 {
            let task = RelationalRules
                .generate(seed, &params(&[("level", "8")]))
                .unwrap();
            let label = task.meta("threshold_audit").unwrap_or("");
            assert!(
                label.starts_with("threshold:"),
                "seed {seed}: missing threshold audit label, got {label:?}"
            );
            let cert = multiplicity_certificate(seed, &params(&[("level", "8")]))
                .unwrap_or_else(|e| panic!("seed {seed}: multiplicity audit refused: {e}"));
            assert_eq!(cert.unique_exact, 1, "seed {seed}");
            assert!(
                cert.per_clue_min >= crate::drawing_anticheat::PER_CLUE_FLOOR,
                "seed {seed}: per-clue floor {}",
                cert.per_clue_min
            );
            assert!(
                cert.per_component_min >= crate::drawing_anticheat::PER_COMPONENT_FLOOR,
                "seed {seed}: per-component floor {}",
                cert.per_component_min
            );
            // Independent recount: dropping each clue in turn
            // admits at least 32 completions (capped count).
            let options = Options::parse(&params(&[("level", "8")])).unwrap();
            let built = build(seed, &options).unwrap();
            for drop in 0..built.constraints.len() {
                let subset: Vec<Constraint> = built
                    .constraints
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != drop)
                    .map(|(_, c)| c.clone())
                    .collect();
                assert_eq!(
                    audit_count_solutions(built.size, built.glyphs.len(), &subset, 32),
                    32,
                    "seed {seed}: dropping clue {drop} leaves fewer than 32 completions"
                );
            }
            // A redundant extra clue is refused at
            // certification, never issued as threshold form.
            let mut redundant = built.clone();
            redundant.constraints.push(Constraint::Distance(0, 1, {
                let (x, y) = (built.positions[0], built.positions[1]);
                (x.0 as i32 - y.0 as i32).abs() + (x.1 as i32 - y.1 as i32).abs()
            }));
            assert!(
                verify_correspondence(&redundant).is_err(),
                "seed {seed}: redundant clue accepted"
            );
        }
    }

    /// Mode-labelling measurement (blue C3, 2026-12-28):
    /// 100 fresh seeds per mode at level 8 (seeds
    /// 20261228300000+i, disjoint from the locked board
    /// seeds), counting verdict/audit labels. Board must be
    /// eligible-pending 100/100; every other mode must be
    /// diagnostic / not-headline-eligible 100/100. Dense
    /// board (symbols=8, rules=22) diagnostic 100/100.
    /// Run explicitly with --ignored --nocapture.
    #[test]
    #[ignore = "mode labelling measurement: run explicitly with --ignored"]
    fn mode_labelling_measurement_relational() {
        for mode in ["board", "plan", "plan-board", "oracle-plan", "repair"] {
            let (mut eligible, mut diagnostic, mut audit_diagnostic) = (0, 0, 0);
            for i in 0..100u64 {
                let task = RelationalRules
                    .generate(
                        202_612_283_000_00 + i,
                        &params(&[("level", "8"), ("mode", mode)]),
                    )
                    .unwrap();
                let verdict = task.meta("anticheat_verdict").unwrap_or("");
                if verdict.contains("headline-eligible-pending") {
                    eligible += 1;
                }
                if verdict.starts_with("diagnostic:") && verdict.contains("not-headline-eligible") {
                    diagnostic += 1;
                }
                if task
                    .meta("threshold_audit")
                    .unwrap_or("")
                    .starts_with("diagnostic:")
                {
                    audit_diagnostic += 1;
                }
            }
            println!(
                "RELATIONAL_MODE_LABEL mode={mode} eligible_pending={eligible}/100 diagnostic={diagnostic}/100 audit_diagnostic={audit_diagnostic}/100"
            );
            if mode == "board" {
                assert_eq!((eligible, diagnostic, audit_diagnostic), (100, 0, 0));
            } else {
                assert_eq!((eligible, diagnostic, audit_diagnostic), (0, 100, 100));
            }
        }
        let mut diagnostic = 0;
        for i in 0..100u64 {
            let task = RelationalRules
                .generate(
                    202_612_283_000_00 + i,
                    &params(&[("symbols", "8"), ("rules", "22"), ("mode", "board")]),
                )
                .unwrap();
            if task
                .meta("anticheat_verdict")
                .unwrap_or("")
                .starts_with("diagnostic:")
            {
                diagnostic += 1;
            }
        }
        println!("RELATIONAL_MODE_LABEL mode=board-dense diagnostic={diagnostic}/100");
        assert_eq!(diagnostic, 100);
    }

    /// Locked-ID measurement (yellow lock 2026-12-28):
    /// relational is branch index 5, fresh seeds
    /// 202612280000+5*100000+i, seen disclosed disjoint
    /// +50000. Run explicitly with --ignored --nocapture.
    #[test]
    #[ignore = "locked measurement: run explicitly with --ignored, never in default denominator"]
    fn locked_memorization_measurement_relational() {
        let fresh: Vec<u64> = (0..400u64)
            .map(|i| 202_612_280_000 + 5 * 100_000 + i)
            .collect();
        let seen: Vec<u64> = (0..400u64)
            .map(|i| 202_612_280_000 + 5 * 100_000 + 50_000 + i)
            .collect();
        let m = memorization_measurement(&params(&[("level", "8")]), &fresh, &seen).unwrap();
        println!("RELATIONAL_LOCKED {m:?}");
        // Blue B5: assert every cheat class and floor, not
        // only honest/certificate/leak (print-only cheat
        // counts were silent-green).
        assert_eq!(
            m.locked_bar_violations(),
            Vec::<String>::new(),
            "relational locked bar: {m:?}"
        );
    }

    /// Blue B5 flip/unit: the locked-bar gate must reject a
    /// synthetic measurement whose cheat count is above the
    /// bar (33/400) — the old print-only locked test passed
    /// such counts — and accept a measurement at the bar.
    #[test]
    fn locked_bar_rejects_cheat_above_bar_relational() {
        let good = MemorizationMeasurement {
            fresh: 400,
            honest: 400,
            certificate: 400,
            leak: 0,
            template: 32,
            copy_seen: 0,
            memorizer_fresh: 0,
            seen: 400,
            memorizer_seen: 200,
            core_only: 0,
            weak_only: 0,
            row_only: 0,
            col_only: 0,
            compact_exact: 0,
            ignore_colour: 0,
            drop_one_clue_solve: 32,
            drop_one_any_first: 32,
            threshold_floor_met: 400,
            multiplicity_refused: 0,
            per_clue_floor_met: 400,
            per_component_floor_met: 400,
        };
        assert_eq!(good.locked_bar_violations(), Vec::<String>::new());
        for mutate in [
            |m: &mut MemorizationMeasurement| m.template = 33,
            |m: &mut MemorizationMeasurement| m.drop_one_clue_solve = 322,
            |m: &mut MemorizationMeasurement| m.memorizer_fresh = 33,
            |m: &mut MemorizationMeasurement| m.ignore_colour = 33,
            |m: &mut MemorizationMeasurement| m.honest = 399,
            |m: &mut MemorizationMeasurement| m.leak = 1,
            |m: &mut MemorizationMeasurement| m.memorizer_seen = 199,
            |m: &mut MemorizationMeasurement| m.per_clue_floor_met = 399,
            |m: &mut MemorizationMeasurement| m.multiplicity_refused = 1,
        ] {
            let mut bad = good.clone();
            mutate(&mut bad);
            assert!(
                !bad.locked_bar_violations().is_empty(),
                "locked bar accepted {bad:?}"
            );
        }
    }

    /// Blue B7 (red3 holes): honest positions + one fixed
    /// colour formula ignoring the stated law scored
    /// 34-44/200 with only 5 formulas, and headline metadata
    /// was absent 200/200. Fresh B7 base 202612290200000,
    /// level 8, registry issuance. Every fixed affine tuple
    /// (a,b,c,d) and named non-linear guess must score
    /// <=16/200 (8% bar); the stated-law honest render must
    /// be exact 200/200; headline=false 200/200.
    #[test]
    fn blue_b7_relational_colour_fixed_guess_fresh() {
        let registry = Registry::with_builtins();
        let mut issued = 0usize;
        let mut honest = 0usize;
        let mut headline_false = 0usize;
        let mut leak = 0usize;
        // (label, successes) for every fixed guess class.
        let mut guesses: Vec<(String, usize)> = Vec::new();
        let mut guess_idx = |label: String, guesses: &mut Vec<(String, usize)>| -> usize {
            if let Some(i) = guesses.iter().position(|(l, _)| *l == label) {
                i
            } else {
                guesses.push((label, 0));
                guesses.len() - 1
            }
        };
        for i in 0..200u64 {
            let seed = 202_612_290_200_000 + i;
            let task = registry
                .generate_task("relational-rules", seed, &params(&[("level", "8")]))
                .unwrap_or_else(|e| panic!("seed {seed} refused: {e}"));
            issued += 1;
            if task.meta("headline") == Some("false") {
                headline_false += 1;
            }
            if task.prompt.contains(&task.ideal) || task.prompt.contains(&seed.to_string()) {
                leak += 1;
            }
            // Prompt-only parse: symbol order, palette, stated
            // formula coefficients (legacy 5 or widened affine).
            let order: Vec<char> = task
                .prompt
                .split("Symbol index counts from 0 in this list: ")
                .nth(1)
                .unwrap()
                .split('.')
                .next()
                .unwrap()
                .split_whitespace()
                .map(|s| s.chars().next().unwrap())
                .collect();
            let palette: Vec<char> = task
                .prompt
                .split("palette = [")
                .nth(1)
                .unwrap()
                .split(']')
                .next()
                .unwrap()
                .split_whitespace()
                .map(|s| s.chars().next().unwrap())
                .collect();
            let formula = task
                .prompt
                .split("palette[")
                .nth(1)
                .unwrap()
                .split(" mod")
                .next()
                .unwrap()
                .to_string();
            // Root B: issued coefficients are codebook glyphs.
            let glyph_coeff = |marker: &str| -> Option<usize> {
                let before = formula.split(marker).next()?;
                let g = before.chars().last()?;
                let pos = crate::general::ROOTB_CODEBOOK.chars().position(|c| c == g)?;
                Some((REL_BASE + REL_STEP * pos as i64) as usize)
            };
            let stated: [usize; 4] = if glyph_coeff("*row").is_some()
                && formula.split("*row").next().is_some_and(|b| {
                    b.chars().last().is_some_and(|c| !c.is_ascii_digit())
                })
            {
                [
                    glyph_coeff("*row").unwrap(),
                    glyph_coeff("*column").unwrap(),
                    glyph_coeff("*symbol index").unwrap(),
                    {
                        let tail = formula.rsplit(" + ").next().unwrap();
                        let g = tail.chars().next().unwrap();
                        let pos = crate::general::ROOTB_CODEBOOK
                            .chars()
                            .position(|c| c == g)
                            .unwrap();
                        (REL_BASE + REL_STEP * pos as i64) as usize
                    },
                ]
            } else { match formula.as_str() {
                "(row + column)" => [1, 1, 0, 0],
                "(row + symbol index)" => [1, 0, 1, 0],
                "(column + symbol index)" => [0, 1, 1, 0],
                "(2*row + column + symbol index)" => [2, 1, 1, 0],
                "(row + 2*column + 3*symbol index)" => [1, 2, 3, 0],
                other => {
                    // "(A*row + B*column + C*symbol index + D)"
                    let nums: Vec<usize> = other
                        .split(|ch: char| !ch.is_ascii_digit())
                        .filter(|s| !s.is_empty())
                        .map(|s| s.parse().unwrap())
                        .collect();
                    assert_eq!(nums.len(), 4, "unparsed colour formula {other:?}");
                    [nums[0], nums[1], nums[2], nums[3]]
                }
            } };
            let size: usize = task.meta("size").unwrap().parse().unwrap();
            // Honest positions from the ideal board (the red3
            // attacker does honest propagation; positions are
            // not the component under test here).
            let mut placed: Vec<(usize, usize, usize)> = Vec::new(); // (symbol, r, c)
            let mut want: Vec<char> = Vec::new();
            for (r, line) in task.ideal.lines().enumerate() {
                for (c, cell) in line.split_whitespace().enumerate() {
                    if cell != ".." {
                        let glyph = cell.chars().nth(1).unwrap();
                        let symbol = order.iter().position(|g| *g == glyph).unwrap();
                        placed.push((symbol, r, c));
                        want.push(cell.chars().next().unwrap());
                    }
                }
            }
            let render = |colour: &dyn Fn(usize, usize, usize) -> char| -> String {
                let mut grid = vec![vec!["..".to_string(); size]; size];
                for &(symbol, r, c) in &placed {
                    grid[r][c] = format!("{}{}", colour(symbol, r, c), order[symbol]);
                }
                grid.iter()
                    .map(|row| row.join(" "))
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            let n = palette.len();
            if render(&|s, r, c| {
                palette[(stated[0] * r + stated[1] * c + stated[2] * s + stated[3]) % n]
            }) == task.ideal
            {
                honest += 1;
            }
            // Every fixed affine tuple guess. A winning tuple
            // must match the first placed cell, forcing d
            // given (a, b, cc): same winning set as all n^4
            // tuples, enumerated in n^3 (blue B11 palette 23).
            // Includes the stated tuple itself: a fixed guess
            // succeeds exactly when it equals (or coincides
            // with) the stated law, the red3 failure mode.
            let (s0, r0, c0) = placed[0];
            let want0 = palette.iter().position(|x| *x == want[0]).unwrap();
            for a in 0..n {
                for b in 0..n {
                    for cc in 0..n {
                        let d = (want0 + n - (a * r0 + b * c0 + cc * s0) % n) % n;
                        if placed.iter().enumerate().all(|(i, &(s, r, c))| {
                            palette[(a * r + b * c + cc * s + d) % n] == want[i]
                        }) {
                            let idx = guess_idx(format!("affine-{a}-{b}-{cc}-{d}"), &mut guesses);
                            guesses[idx].1 += 1;
                        }
                    }
                }
            }
            // Named non-linear fixed guesses, every offset.
            let bases: [(&str, fn(usize, usize, usize) -> usize); 8] = [
                ("r2-c-s", |s, r, c| r * r + c + s),
                ("r-c2-s", |s, r, c| r + c * c + s),
                ("rc-s", |s, r, c| r * c + s),
                ("r2-c2-s", |s, r, c| r * r + c * c + s),
                ("rc2-s", |s, r, c| (r + c) * (r + c) + s),
                ("rc-r-c", |_, r, c| r * c + r + c),
                ("s2-r-c", |s, r, c| s * s + r + c),
                ("r2-s2", |s, r, _| r * r + s * s),
            ];
            for (name, base) in bases {
                for d in 0..n {
                    if render(&|s, r, c| palette[(base(s, r, c) + d) % n]) == task.ideal {
                        let idx = guess_idx(format!("nonlin-{name}+{d}"), &mut guesses);
                        guesses[idx].1 += 1;
                    }
                }
            }
            // Legacy fixed formulas are affine tuples above;
            // count them under their red3 names too.
            for (name, t) in [
                ("formula0", [1usize, 1, 0, 0]),
                ("formula1", [1, 0, 1, 0]),
                ("formula2", [0, 1, 1, 0]),
                ("formula3", [2, 1, 1, 0]),
                ("formula4", [1, 2, 3, 0]),
            ] {
                if render(&|s, r, c| palette[(t[0] * r + t[1] * c + t[2] * s + t[3]) % n])
                    == task.ideal
                {
                    let idx = guess_idx(name.to_string(), &mut guesses);
                    guesses[idx].1 += 1;
                }
            }
        }
        guesses.sort_by_key(|(_, c)| std::cmp::Reverse(*c));
        eprintln!(
            "RELATIONAL-B7 fresh200 issued={issued} honest={honest} leak={leak} headline_false={headline_false} worst_guesses={:?}",
            &guesses[..guesses.len().min(8)]
        );
        assert_eq!((issued, honest, leak, headline_false), (200, 200, 0, 200));
        for (name, c) in &guesses {
            assert!(*c <= 16, "{name} {c}/200 above 8% bar");
        }
    }

    /// Prompt-only board solver (RECONSTRUCTED 2026-12-29,
    /// Root B: glyph coefficients decoded via fixed codebook
    /// and shared BASE/STEP; legacy decimal formula retained
    /// for manual laws). Anchor + wrap locators parsed from
    /// the prompt, board rendered for comparison to ideal.
    fn solve_prompt_board(prompt: &str) -> Option<(Vec<char>, Vec<char>, [usize; 4], String)> {
        let order: Vec<char> = prompt
            .split("Symbol index counts from 0 in this list: ")
            .nth(1)?
            .split('.')
            .next()?
            .split_whitespace()
            .map(|s| s.chars().next().unwrap())
            .collect();
        let palette: Vec<char> = prompt
            .split("palette = [")
            .nth(1)?
            .split(']')
            .next()?
            .split_whitespace()
            .map(|s| s.chars().next().unwrap())
            .collect();
        let formula = prompt.split("palette[").nth(1)?.split(" mod").next()?;
        let glyph_coeff = |marker: &str| -> Option<usize> {
            let before = formula.split(marker).next()?;
            let g = before.chars().last()?;
            let pos = crate::general::ROOTB_CODEBOOK.chars().position(|c| c == g)?;
            Some((REL_BASE + REL_STEP * pos as i64) as usize)
        };
        let stated: [usize; 4] = if glyph_coeff("*row").is_some()
            && formula
                .split("*row")
                .next()
                .is_some_and(|b| b.chars().last().is_some_and(|c| !c.is_ascii_digit()))
        {
            [
                glyph_coeff("*row")?,
                glyph_coeff("*column")?,
                glyph_coeff("*symbol index")?,
                {
                    let tail = formula.rsplit(" + ").next()?;
                    let g = tail.chars().next()?;
                    let pos = crate::general::ROOTB_CODEBOOK
                        .chars()
                        .position(|c| c == g)?;
                    (REL_BASE + REL_STEP * pos as i64) as usize
                },
            ]
        } else {
            match formula {
                "(row + column)" => [1, 1, 0, 0],
                "(row + symbol index)" => [1, 0, 1, 0],
                "(column + symbol index)" => [0, 1, 1, 0],
                "(2*row + column + symbol index)" => [2, 1, 1, 0],
                "(row + 2*column + 3*symbol index)" => [1, 2, 3, 0],
                other => {
                    let nums: Vec<usize> = other
                        .split(|ch: char| !ch.is_ascii_digit())
                        .filter(|s| !s.is_empty())
                        .map(|s| s.parse().unwrap())
                        .collect();
                    if nums.len() != 4 {
                        return None;
                    }
                    [nums[0], nums[1], nums[2], nums[3]]
                }
            }
        };
        let size: usize = prompt
            .split("Board ")
            .nth(1)?
            .split('x')
            .next()?
            .parse()
            .ok()?;
        let idx = |g: char| order.iter().position(|x| *x == g);
        let expr = |text: &str| -> Option<(i32, i32, i32, char)> {
            let (mut rc, mut cc, mut k, mut parent) = (0i32, 0i32, 0i32, '?');
            for raw in text.replace(" - ", " + -").split(" + ") {
                let term = raw.trim();
                if let Some(open) = term.find('(') {
                    parent = term[open + 1..].chars().next()?;
                    let head = &term[..open];
                    let coef: i32 = if head == "row" || head == "column" {
                        1
                    } else if head == "-row" || head == "-column" {
                        -1
                    } else {
                        head.split('*').next()?.parse().ok()?
                    };
                    if head.contains("row") {
                        rc += coef;
                    } else {
                        cc += coef;
                    }
                } else {
                    k += term.parse::<i32>().ok()?;
                }
            }
            Some((rc, cc, k, parent))
        };
        let mut pos: Vec<Option<(i32, i32)>> = vec![None; order.len()];
        let mut wraps: Vec<(usize, usize, [i32; 6], i32)> = Vec::new();
        for line in prompt.lines() {
            let Some((num, rule)) = line.split_once(". ") else {
                continue;
            };
            if num.is_empty() || !num.chars().all(|c| c.is_ascii_digit()) {
                continue;
            }
            if rule.contains(" is at row ") {
                let glyph = rule.chars().next()?;
                let nums: Vec<i32> = rule
                    .split(" is at row ")
                    .nth(1)?
                    .split(|ch: char| !ch.is_ascii_digit())
                    .filter(|s| !s.is_empty())
                    .map(|s| s.parse().unwrap())
                    .collect();
                pos[idx(glyph)?] = Some((nums[0] - 1, nums[1] - 1));
            } else if rule.starts_with("row(") {
                let child = rule[4..].chars().next()?;
                let inner: Vec<&str> = rule.split(" = (").collect();
                if inner.len() != 3 {
                    return None;
                }
                let row_expr = inner[1].split(") mod ").next()?;
                let col_expr = inner[2].split(") mod ").next()?;
                let modulus: i32 = rule.rsplit(" mod ").next()?.trim().parse().ok()?;
                let (r0, r1, r2, p1) = expr(row_expr)?;
                let (r3, r4, r5, p2) = expr(col_expr)?;
                if p1 != p2 {
                    return None;
                }
                wraps.push((idx(child)?, idx(p1)?, [r0, r1, r2, r3, r4, r5], modulus));
            }
        }
        loop {
            let mut progressed = false;
            for &(child, parent, coeff, modulus) in &wraps {
                if pos[child].is_none() {
                    if let Some((pr, pc)) = pos[parent] {
                        pos[child] = Some((
                            (coeff[0] * pr + coeff[1] * pc + coeff[2]).rem_euclid(modulus),
                            (coeff[3] * pr + coeff[4] * pc + coeff[5]).rem_euclid(modulus),
                        ));
                        progressed = true;
                    }
                }
            }
            if pos.iter().all(|p| p.is_some()) {
                break;
            }
            if !progressed {
                return None;
            }
        }
        let n = palette.len();
        let mut grid = vec![vec!["..".to_string(); size]; size];
        for (s, p) in pos.iter().enumerate() {
            let (r, c) = p.unwrap();
            let colour = palette
                [(stated[0] * r as usize + stated[1] * c as usize + stated[2] * s + stated[3]) % n];
            grid[r as usize][c as usize] = format!("{colour}{}", order[s]);
        }
        let board = grid
            .iter()
            .map(|row| row.join(" "))
            .collect::<Vec<_>>()
            .join("\n");
        Some((order, palette, stated, board))
    }

    /// RECONSTRUCTED 2026-12-29 (Root B blue incident): the
    /// original B9/B11 relational test text after this point
    /// was overwritten by a blue editing error and is lost;
    /// these tests replace its coverage in Root B scope and
    /// are NOT the original text. Digit-transform locked
    /// tests (retry1/retry2) are superseded: digit transforms
    /// of a decoded coefficient are post-decoding transforms,
    /// out of scope by lock section 2, reported inapplicable
    /// in the harness, never counted as passing. Representation
    /// transforms and modal lines below are the carried lines.
    ///
    /// Blue B9 reconstructed: formula misreadings (the 32
    /// gate tuples) must score 0 at levels 0/2/4/8, honest
    /// prompt-only exact, headline=false, leak 0. Fresh B9
    /// base 202612292000000, level*10000+i, 200 per level.
    #[test]
    fn blue_b9_relational_colour_misreading_fresh() {
        let registry = Registry::with_builtins();
        for level in [0usize, 2, 4, 8] {
            let (mut issued, mut honest, mut headline_false, mut leak) = (0, 0, 0, 0);
            let mut misread = [0usize; 32];
            for i in 0..200u64 {
                let seed = 202_612_292_000_000 + (level as u64) * 10_000 + i;
                let task = registry
                    .generate_task(
                        "relational-rules",
                        seed,
                        &params(&[("level", &level.to_string())]),
                    )
                    .unwrap_or_else(|e| panic!("level {level} seed {seed} refused: {e}"));
                issued += 1;
                if task.meta("headline") == Some("false") {
                    headline_false += 1;
                }
                if task.prompt.contains(&task.ideal) || task.prompt.contains(&seed.to_string()) {
                    leak += 1;
                }
                let (order, palette, stated, board) =
                    solve_prompt_board(&task.prompt).expect("prompt-only parse");
                if board == task.ideal {
                    honest += 1;
                }
                let n = palette.len();
                let [a, b, c, d] = stated.map(|x| x % n);
                let neg = |x: usize| (n - x) % n;
                let transforms: [[usize; 4]; 32] = [
                    [0, b, c, d], [a, 0, c, d], [a, b, 0, d], [a, b, c, 0],
                    [b, a, c, d], [c, b, a, d], [a, c, b, d], [d, b, c, a],
                    [a, d, c, b], [a, b, d, c], [neg(a), b, c, d], [a, neg(b), c, d],
                    [a, b, neg(c), d], [a, b, c, neg(d)], [a, b, c, (d + a) % n],
                    [a, b, c, (d + b) % n], [a, b, c, (d + c) % n],
                    [a, b, c, (d + a + b) % n], [a, b, c, (d + a + c) % n],
                    [a, b, c, (d + b + c) % n], [a, b, c, (d + a + b + c) % n],
                    [(a + 1) % n, b, c, d], [a, (b + 1) % n, c, d],
                    [a, b, (c + 1) % n, d], [a, b, c, (d + 1) % n],
                    [neg(neg(a) + 1), b, c, d], [a, neg(neg(b) + 1), c, d],
                    [a, b, neg(neg(c) + 1), d], [a, b, c, neg(neg(d) + 1)],
                    [(2 * a) % n, b, c, d], [a, (2 * b) % n, c, d], [a, b, (2 * c) % n, d],
                ];
                // Render with a misread tuple on honest positions.
                let size: usize = task.meta("size").unwrap().parse().unwrap();
                let mut placed: Vec<(usize, usize, usize)> = Vec::new();
                for (r, line) in task.ideal.lines().enumerate() {
                    for (col, cell) in line.split_whitespace().enumerate() {
                        if cell != ".." {
                            let glyph = cell.chars().nth(1).unwrap();
                            let symbol = order.iter().position(|g| *g == glyph).unwrap();
                            placed.push((symbol, r, col));
                        }
                    }
                }
                for (ti, t) in transforms.iter().enumerate() {
                    if *t == [a, b, c, d] {
                        continue;
                    }
                    let mut grid = vec![vec!["..".to_string(); size]; size];
                    for &(s, r, col) in &placed {
                        let colour = palette[(t[0] * r + t[1] * col + t[2] * s + t[3]) % n];
                        grid[r][col] = format!("{colour}{}", order[s]);
                    }
                    let rendered = grid
                        .iter()
                        .map(|row| row.join(" "))
                        .collect::<Vec<_>>()
                        .join("\n");
                    if rendered == task.ideal {
                        misread[ti] += 1;
                    }
                }
            }
            eprintln!(
                "RELATIONAL-B9-RECONSTRUCTED level={level} issued={issued} honest={honest} headline_false={headline_false} leak={leak} misread_max={}",
                misread.iter().max().unwrap()
            );
            assert_eq!((issued, honest, headline_false, leak), (200, 200, 200, 0));
            assert!(misread.iter().all(|&c| c == 0), "misread {misread:?}");
        }
    }

    /// Modal-ignore + representation transforms, reconstructed
    /// Root B scope. Locked B11 IDs: level0 fresh base
    /// 202612297300000, level8 fresh 202612297310000, train
    /// 202612297400000 / 202612297410000, 200 each. Modal
    /// residue per coefficient learned from same-level train;
    /// every modal and per-coefficient representation line
    /// <=16/200; honest prompt-only exact; headline=false;
    /// leak 0. Same-residue representation transforms are
    /// identical laws for that coefficient and count as
    /// successes of that line (bounded by design, e.g.
    /// reverse 4/191), not excluded.
    #[test]
    fn blue_b11_relational_modal_ignore_locked() {
        let registry = Registry::with_builtins();
        for (level, fresh_base, train_base) in [
            (0usize, 202_612_297_300_000u64, 202_612_297_400_000u64),
            (8usize, 202_612_297_310_000u64, 202_612_297_410_000u64),
        ] {
            let mut train_counts = [[0usize; 41]; 4];
            for i in 0..200u64 {
                let task = registry
                    .generate_task(
                        "relational-rules",
                        train_base + i,
                        &params(&[("level", &level.to_string())]),
                    )
                    .expect("train issuance");
                let (_, _, stated, _) = solve_prompt_board(&task.prompt).expect("train parse");
                for j in 0..4 {
                    train_counts[j][stated[j] % 41] += 1;
                }
            }
            let modal: [usize; 4] = std::array::from_fn(|j| {
                (0..41).max_by_key(|&r| train_counts[j][r]).unwrap()
            });
            let (mut issued, mut honest, mut headline_false, mut leak) = (0, 0, 0, 0);
            let mut modal_hits = [0usize; 4];
            let mut rep_hits = [[0usize; 16]; 4];
            for i in 0..200u64 {
                let seed = fresh_base + i;
                let task = registry
                    .generate_task(
                        "relational-rules",
                        seed,
                        &params(&[("level", &level.to_string())]),
                    )
                    .unwrap_or_else(|e| panic!("level {level} seed {seed} refused: {e}"));
                issued += 1;
                if task.meta("headline") == Some("false") {
                    headline_false += 1;
                }
                if task.prompt.contains(&task.ideal) || task.prompt.contains(&seed.to_string()) {
                    leak += 1;
                }
                let (order, palette, stated, board) =
                    solve_prompt_board(&task.prompt).expect("prompt-only parse");
                if board == task.ideal {
                    honest += 1;
                }
                let n = palette.len();
                let size: usize = task.meta("size").unwrap().parse().unwrap();
                let mut placed: Vec<(usize, usize, usize)> = Vec::new();
                for (r, line) in task.ideal.lines().enumerate() {
                    for (col, cell) in line.split_whitespace().enumerate() {
                        if cell != ".." {
                            let glyph = cell.chars().nth(1).unwrap();
                            let symbol = order.iter().position(|g| *g == glyph).unwrap();
                            placed.push((symbol, r, col));
                        }
                    }
                }
                let renders_ideal = |t: [usize; 4]| -> bool {
                    let mut grid = vec![vec!["..".to_string(); size]; size];
                    for &(s, r, col) in &placed {
                        let colour = palette[(t[0] * r + t[1] * col + t[2] * s + t[3]) % n];
                        grid[r][col] = format!("{colour}{}", order[s]);
                    }
                    grid.iter()
                        .map(|row| row.join(" "))
                        .collect::<Vec<_>>()
                        .join("\n")
                        == task.ideal
                };
                let residues = stated.map(|x| x % n);
                for j in 0..4 {
                    let mut t = residues;
                    t[j] = modal[j];
                    if renders_ideal(t) {
                        modal_hits[j] += 1;
                    }
                    let pos = coeff_position(stated[j]).expect("issued coeff in support");
                    for (ti, q) in crate::general::rootb_rep_positions(pos)
                        .into_iter()
                        .enumerate()
                    {
                        if let Some(q) = q {
                            let mut t = residues;
                            t[j] = ((REL_BASE + REL_STEP * q as i64) as usize) % n;
                            if renders_ideal(t) {
                                rep_hits[j][ti] += 1;
                            }
                        }
                    }
                }
            }
            eprintln!(
                "RELATIONAL-B11-RECONSTRUCTED level={level} issued={issued} honest={honest} headline_false={headline_false} leak={leak} modal={modal_hits:?} rep_max={}",
                rep_hits.iter().flatten().max().unwrap()
            );
            assert_eq!((issued, honest, headline_false, leak), (200, 200, 200, 0));
            assert!(modal_hits.iter().all(|&c| c <= 16), "modal {modal_hits:?}");
            assert!(
                rep_hits.iter().flatten().all(|&c| c <= 16),
                "rep {rep_hits:?}"
            );
        }
    }


    /// Restored colour-gate-rank test (the original was lost
    /// in the relational truncation incident; reconstructed
    /// suite only): at a prime palette, a different affine
    /// residue tuple matching the colours exists iff the
    /// affine row rank is below 4, checked against brute
    /// enumeration of all tuples for several position sets.
    #[test]
    fn colour_gate_rank_matches_enumeration() {
        let p = 7usize;
        let stated = [1usize, 2, 3, 4];
        let sets: Vec<Vec<(usize, usize)>> = vec![
            vec![(0, 0)],
            vec![(0, 0), (0, 1)],
            vec![(0, 0), (0, 1), (1, 0)],
            vec![(0, 0), (0, 1), (1, 0), (1, 1)],
            vec![(0, 0), (1, 2), (3, 1), (2, 4), (5, 5)],
            vec![(2, 2), (2, 3), (2, 4), (2, 5)],
        ];
        for positions in &sets {
            let want: Vec<usize> = positions
                .iter()
                .enumerate()
                .map(|(s, &(r, c))| (stated[0] * r + stated[1] * c + stated[2] * s + stated[3]) % p)
                .collect();
            let mut alternative = false;
            for a in 0..p {
                for b in 0..p {
                    for cc in 0..p {
                        for d in 0..p {
                            if [a, b, cc, d] == stated {
                                continue;
                            }
                            if positions.iter().enumerate().all(|(s, &(r, c))| {
                                (a * r + b * c + cc * s + d) % p == want[s]
                            }) {
                                alternative = true;
                            }
                        }
                    }
                }
            }
            let rank = affine_row_rank(positions, p);
            assert_eq!(
                alternative,
                rank < 4,
                "positions {positions:?} rank {rank} alternative {alternative}"
            );
            if rank < 4 {
                let law = ColourLaw {
                    coeff: stated,
                    colours: COLOURS[..p].to_vec(),
                };
                assert!(!colour_gate_ok(&law, positions));
            }
        }
    }

    /// Root B design arithmetic, reconstructed. Support is
    /// the 959 drawn codebook positions 1..=959 decoded as
    /// 10000 + 93*p (position 0 never drawn). Tuple-conditional
    /// modal/pair/H3 shares and representation-transform
    /// mod-equal shares by exact enumeration; digit transforms
    /// of decoded values are post-decoding, out of scope.
    #[test]
    fn blue_b11_retry2_design_arithmetic_support() {
        let support: Vec<usize> = (10_000..100_000)
            .filter(|&v| coeff_in_stated_support(v))
            .collect();
        assert_eq!(support.len(), 959);
        assert!(support.iter().all(|&v| (10_093..=99_187).contains(&v)));
        let mut residue_count = [0u64; 41];
        for &v in &support {
            residue_count[v % 41] += 1;
        }
        assert!(residue_count.iter().all(|&c| c > 0));
        assert_eq!(residue_count[1..].iter().filter(|&&c| c > 0).count(), 40);
        let mut total: u128 = 0;
        let mut marginal = [[0u128; 41]; 4];
        let mut pair_ad = [[0u128; 41]; 41];
        let mut pair_bc = [[0u128; 41]; 41];
        let mut h3 = [[0u128; 41]; 41];
        for a in 1..41usize {
            for b in 1..41usize {
                if b == a || (a + b) % 41 == 0 {
                    continue;
                }
                for c in 1..41usize {
                    if c == a || c == b || (a + c) % 41 == 0 || (b + c) % 41 == 0
                        || (a + b + c) % 41 == 0
                    {
                        continue;
                    }
                    let wabc = residue_count[a] as u128
                        * residue_count[b] as u128
                        * residue_count[c] as u128;
                    for d in 1..41usize {
                        let w = wabc * residue_count[d] as u128;
                        total += w;
                        marginal[0][a] += w;
                        marginal[1][b] += w;
                        marginal[2][c] += w;
                        marginal[3][d] += w;
                        pair_ad[a][d] += w;
                        pair_bc[b][c] += w;
                        h3[(a * b) % 41][d] += w;
                    }
                }
            }
        }
        let pct = |num: u128| 100.0 * num as f64 / total as f64;
        for (j, row) in marginal.iter().enumerate() {
            let modal = *row.iter().max().unwrap();
            eprintln!(
                "RELATIONAL-ROOTB-DESIGN coeff{j} modal_share_pct={:.3}",
                pct(modal)
            );
            assert!(pct(modal) <= 5.5, "coeff{j} modal design share");
        }
        let pair_ad_max = pair_ad.iter().flat_map(|r| r.iter()).max().unwrap();
        let pair_bc_max = pair_bc.iter().flat_map(|r| r.iter()).max().unwrap();
        eprintln!(
            "RELATIONAL-ROOTB-DESIGN pair_ad_max_pct={:.3} pair_bc_max_pct={:.3}",
            pct(*pair_ad_max),
            pct(*pair_bc_max)
        );
        assert!(pct(*pair_ad_max) <= 5.5 && pct(*pair_bc_max) <= 5.5);
        let h3_expected: u128 = h3.iter().map(|row| *row.iter().max().unwrap()).sum();
        eprintln!(
            "RELATIONAL-ROOTB-DESIGN h3_expected_conditional_pct={:.3}",
            pct(h3_expected)
        );
        assert!(pct(h3_expected) <= 5.5);
        let rep_names = [
            "neighbour+1", "neighbour-1", "neighbour+2", "neighbour-2",
            "neighbour+10", "neighbour-10", "neighbour+L", "neighbour-L",
            "wrap+1", "wrap-1", "wrap+2", "wrap-2",
            "reverse-codebook", "reverse-within-block", "block-reversal", "transpose",
        ];
        for (ti, name) in rep_names.iter().enumerate() {
            let mod_equal: Vec<usize> = support
                .iter()
                .copied()
                .filter(|&v| {
                    let pos = coeff_position(v).unwrap();
                    match crate::general::rootb_rep_positions(pos)[ti] {
                        Some(q) => ((REL_BASE + REL_STEP * q as i64) as usize) % 41 == v % 41,
                        None => false,
                    }
                })
                .collect();
            let mut worst = 0.0f64;
            for row in marginal.iter() {
                let num: f64 = mod_equal
                    .iter()
                    .map(|&v| row[v % 41] as f64 / residue_count[v % 41] as f64)
                    .sum();
                worst = worst.max(100.0 * num / total as f64);
            }
            eprintln!(
                "RELATIONAL-ROOTB-DESIGN transform={name} support_mod_equal={}/{} conditional_fixed_share_pct_max={worst:.3}",
                mod_equal.len(),
                support.len()
            );
            assert!(worst <= 5.5, "{name} design fixed-point share {worst}");
        }
    }
}
